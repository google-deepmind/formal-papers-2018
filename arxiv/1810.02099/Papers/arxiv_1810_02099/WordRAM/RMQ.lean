module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorraine A. K Ayad, Giulia Bernardini,
   Roberto Grossi, Costas S. Iliopoulos, Nadia Pisanti, Solon P. Pissis, Giovanna Rosone,
   "Longest Property-Preserved Common Factor", arXiv:1810.02099,
   https://arxiv.org/abs/1810.02099. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_02099.WordRAM.Primitives

import CslibFrontier.Tactic.Realize
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Preprocessing, Constant-Time Query RMQ on the Word RAM

Implements the Fischer–Heun (2006) lazy monotone-stack block RMQ structure on `Memory.Prog`:

* **Pure combinatorics (`ballotStep`, `blockSig`, `leftmostArgmin`)**: proves that two arrays
  of length `b` with identical `2 * b`-bit monotone-stack push/pop signatures have identical
  leftmost-minimum indices on every subinterval `[i, j]`.
* **`rmqBuildProg`**: builds the block-signature table, lazy in-block RMQ lookup table
  (`b = max 1 ((Nat.log 2 n) / 6)`, `2 ^ (2 * b) * b ^ 2 ≤ n + 4`), `floorLog`, `pow2`, and
  block-minima sparse table (`≤ 26 * n` entries) in `O(n)` memory ops and `O(n)` space.
* **`rmqQueryProg`**: answers any query `[l, r]` (`l ≤ r < n`) in at most `18` read-only memory
  operations, returning the exact leftmost minimum index in `[l, r]`.
-/

public section

namespace Papers.arxiv_1810_02099

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ## Pure monotone-stack signature equivalence theorem -/

/-- Leftmost minimum specification on a half-open / closed index interval `[l, r]`:
`m ∈ [l, r]`, `f m ≤ f t` for all `t ∈ [l, r]`, and `f m < f t` for all `t ∈ [l, m)`. -/
structure IsLeftmostMin (f : ℕ → ℕ) (l r m : ℕ) : Prop where
  /-- Lower bound `l ≤ m`. -/
  le_m : l ≤ m
  /-- Upper bound `m ≤ r`. -/
  m_le : m ≤ r
  /-- `f m` is minimum on `[l, r]`. -/
  min_le : ∀ t, l ≤ t → t ≤ r → f m ≤ f t
  /-- Strict minimality to the left of `m` (leftmost tie-breaking). -/
  strict_left : ∀ t, l ≤ t → t < m → f m < f t

/-- Two leftmost minima on the same interval `[l, r]` are equal. -/
theorem IsLeftmostMin.unique {f : ℕ → ℕ} {l r m₁ m₂ : ℕ}
    (h₁ : IsLeftmostMin f l r m₁) (h₂ : IsLeftmostMin f l r m₂) : m₁ = m₂ := by
  rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
  · have h1 := h₂.strict_left m₁ h₁.le_m hlt
    have h2 := h₁.min_le m₂ h₂.le_m h₂.m_le
    omega
  · exact heq
  · have h1 := h₁.strict_left m₂ h₂.le_m hgt
    have h2 := h₂.min_le m₁ h₁.le_m h₁.m_le
    omega

/-- Combining leftmost minima of two contiguous intervals `[l, mid]` and `[mid + 1, r]`. -/
theorem IsLeftmostMin.combine_adj {f : ℕ → ℕ} {l mid r m₁ m₂ : ℕ}
    (h₁ : IsLeftmostMin f l mid m₁) (h₂ : IsLeftmostMin f (mid + 1) r m₂) :
    IsLeftmostMin f l r (if f m₂ < f m₁ then m₂ else m₁) := by
  split_ifs with hlt
  · refine ⟨by have := h₁.le_m; have := h₁.m_le; have := h₂.le_m; omega, h₂.m_le,
      fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_⟩
    · by_cases htm : t ≤ mid
      · exact le_trans (le_of_lt hlt) (h₁.min_le t ht1 htm)
      · exact h₂.min_le t (by omega) ht2
    · by_cases htm : t ≤ mid
      · exact lt_of_lt_of_le hlt (h₁.min_le t ht1 htm)
      · exact h₂.strict_left t (by omega) ht2
  · refine ⟨h₁.le_m, by have := h₁.m_le; have := h₂.le_m; have := h₂.m_le; omega,
      fun t ht1 ht2 => ?_, fun t ht1 ht2 => h₁.strict_left t ht1 ht2⟩
    by_cases htm : t ≤ mid
    · exact h₁.min_le t ht1 htm
    · exact le_trans (by omega : f m₁ ≤ f m₂) (h₂.min_le t (by omega) ht2)

/-- Combining leftmost minima of two overlapping intervals `[l₁, r₁]` and `[l₂, r₂]` with
`l₁ ≤ l₂`, `l₂ ≤ r₁ + 1`, `r₁ ≤ r₂`. -/
theorem IsLeftmostMin.combine_overlap {f : ℕ → ℕ} {l₁ r₁ l₂ r₂ m₁ m₂ : ℕ}
    (hl : l₁ ≤ l₂) (hov : l₂ ≤ r₁ + 1) (hr : r₁ ≤ r₂)
    (h₁ : IsLeftmostMin f l₁ r₁ m₁) (h₂ : IsLeftmostMin f l₂ r₂ m₂) :
    IsLeftmostMin f l₁ r₂ (if f m₂ < f m₁ then m₂ else m₁) := by
  split_ifs with hlt
  · refine ⟨by have := h₂.le_m; omega, h₂.m_le, fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_⟩
    · by_cases ht : t ≤ r₁
      · exact le_trans (le_of_lt hlt) (h₁.min_le t ht1 ht)
      · exact h₂.min_le t (by omega) ht2
    · by_cases ht : t < l₂
      · exact lt_of_lt_of_le hlt (h₁.min_le t ht1 (by omega))
      · exact h₂.strict_left t (by omega) ht2
  · refine ⟨h₁.le_m, by have := h₁.m_le; omega, fun t ht1 ht2 => ?_,
      fun t ht1 ht2 => h₁.strict_left t ht1 ht2⟩
    by_cases ht : t ≤ r₁
    · exact h₁.min_le t ht1 ht
    · exact le_trans (by omega : f m₁ ≤ f m₂) (h₂.min_le t (by omega) ht2)

/-- Monotone-stack trace for an array `v : ℕ → WithTop ℕ` of length `b`: returns the final
`2 * b`-bit push/pop ballot code (push = `1`, pop = `0`) and the `prevLe` array
(`prevLe[j] = some p` iff `p` is the rightmost index `< j` with `v p ≤ v j`). -/
@[expose] def stackStep (v : ℕ → WithTop ℕ) (j : ℕ) : List ℕ → List Bool → List ℕ × List Bool
  | [], bits => ([j], bits ++ [true])
  | p :: stk, bits =>
    if v j < v p then stackStep v j stk (bits ++ [false])
    else (j :: p :: stk, bits ++ [true])

/-- Iterative monotone-stack ballot trace over `rem` remaining positions of `[0, b)`. -/
@[expose] def stackTraceGo (v : ℕ → WithTop ℕ) (b : ℕ) :
    ℕ → List ℕ → List Bool → List ℕ × List Bool
  | 0, stk, bits => (stk, bits ++ List.replicate stk.length false)
  | rem + 1, stk, bits =>
    let j := b - (rem + 1)
    let (stk', bits') := stackStep v j stk bits
    stackTraceGo v b rem stk' bits'

/-- Complete `2 * b`-bit ballot bit-sequence of `v` on `[0, b)`. -/
@[expose] def ballotBits (v : ℕ → WithTop ℕ) (b : ℕ) : List Bool :=
  (stackTraceGo v b b [] []).2

/-- Base case of `stackStep` on an empty stack: pushes `j` and appends `true`. -/
theorem stackStep_nil (v : ℕ → WithTop ℕ) (j : ℕ) (bits : List Bool) :
    stackStep v j [] bits = ([j], bits ++ [true]) := rfl

/-- Popping step of `stackStep` when `v j < v p`. -/
theorem stackStep_cons_lt {v : ℕ → WithTop ℕ} {j p : ℕ} {tl : List ℕ} {bits : List Bool}
    (h : v j < v p) :
    stackStep v j (p :: tl) bits = stackStep v j tl (bits ++ [false]) :=
  ite_eq_left h

/-- Pushing step of `stackStep` when `¬ v j < v p`. -/
theorem stackStep_cons_ge {v : ℕ → WithTop ℕ} {j p : ℕ} {tl : List ℕ} {bits : List Bool}
    (h : ¬ v j < v p) :
    stackStep v j (p :: tl) bits = (j :: p :: tl, bits ++ [true]) :=
  ite_eq_right h

/-- One `stackStep` increases stack length by at most `1`. -/
theorem stackStep_length_le (v : ℕ → WithTop ℕ) (j : ℕ) (s0 : List ℕ) (bs0 : List Bool) :
    (stackStep v j s0 bs0).1.length ≤ s0.length + 1 := by
  induction s0 generalizing bs0 with
  | nil => simp [stackStep]
  | cons _ tl iht =>
    rw [stackStep]; split_ifs
    · exact (iht _).trans (by simp)
    · simp

/-- Step equation for `stackTraceGo` at `rem + 1`. -/
theorem stackTraceGo_succ (v : ℕ → WithTop ℕ) (b rem : ℕ) (stk : List ℕ) (bits : List Bool) :
    stackTraceGo v b (rem + 1) stk bits =
      let res := stackStep v (b - (rem + 1)) stk bits
      stackTraceGo v b rem res.1 res.2 := rfl

/-- Finalizing `stackTraceGo` at `rem = 0` yields `ballotBits v b`. -/
theorem ballotBits_eq_of_stackTraceGo_zero {v : ℕ → WithTop ℕ} {b : ℕ}
    {stkF : List ℕ} {bitsF : List Bool}
    (h : stackTraceGo v b 0 stkF bitsF = stackTraceGo v b b [] []) :
    ballotBits v b = bitsF ++ List.replicate stkF.length false := by
  unfold ballotBits; rw [← h]; rfl

/-- Binary encoding of a bit list (MSB first: `acc ↦ 2 * acc + bit`). -/
@[expose] def bitsToNat (bits : List Bool) : ℕ :=
  bits.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0

/-- Appending one bit shifts `bitsToNat` left by one bit. -/
theorem bitsToNat_append_singleton (xs : List Bool) (b : Bool) :
    bitsToNat (xs ++ [b]) = 2 * bitsToNat xs + if b then 1 else 0 := by
  simp [bitsToNat, List.foldl_append]

/-- Appending a bit list shifts `bitsToNat` by `2 ^ l₂.length`. -/
theorem bitsToNat_append (l₁ l₂ : List Bool) :
    bitsToNat (l₁ ++ l₂) = bitsToNat l₁ * 2 ^ l₂.length + bitsToNat l₂ := by
  induction l₂ using List.reverseRecOn with
  | nil => simp [bitsToNat]
  | append_singleton xs b ih =>
    rw [← List.append_assoc, bitsToNat_append_singleton, bitsToNat_append_singleton, ih,
      List.length_append, List.length_singleton, Nat.pow_succ]
    ring

/-- Upper bound `bitsToNat bits < 2 ^ bits.length`. -/
theorem bitsToNat_lt_two_pow (bits : List Bool) : bitsToNat bits < 2 ^ bits.length := by
  induction bits using List.reverseRecOn with
  | nil => simp [bitsToNat]
  | append_singleton xs b ih =>
    rw [bitsToNat_append_singleton, List.length_append, List.length_singleton, Nat.pow_succ]
    split_ifs <;> omega

private theorem bitsToNat_inj {l₁ l₂ : List Bool} (hlen : l₁.length = l₂.length)
    (heq : bitsToNat l₁ = bitsToNat l₂) : l₁ = l₂ := by
  induction l₁ using List.reverseRecOn generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | append_singleton xs b ih =>
    induction l₂ using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton ys c _ =>
      simp only [List.length_append, List.length_singleton] at hlen
      rw [bitsToNat_append_singleton, bitsToNat_append_singleton] at heq
      have hbc : b = c := by cases b <;> cases c <;> simp at heq ⊢ <;> omega
      subst hbc
      have hxy : bitsToNat xs = bitsToNat ys := by omega
      rw [ih (by omega) hxy]

/-- Replay a ballot bit-sequence to recover `prevLe[j]`: the index below `j` on the stack
immediately before `j` is pushed (independent of the values `v`!). -/
private def replayPrevLe : List Bool → ℕ → List ℕ → (ℕ → Option ℕ) → (ℕ → Option ℕ)
  | [], _, _, prev => prev
  | false :: bs, nextJ, _ :: stk, prev => replayPrevLe bs nextJ stk prev
  | false :: bs, nextJ, [], prev => replayPrevLe bs nextJ [] prev
  | true :: bs, nextJ, stk, prev =>
    replayPrevLe bs (nextJ + 1) (nextJ :: stk) (Function.update prev nextJ stk.head?)

private theorem replayPrevLe_append (bs₁ bs₂ : List Bool) (j : ℕ) (stk : List ℕ)
    (prev : ℕ → Option ℕ) :
    ∃ j' stk',
      replayPrevLe (bs₁ ++ bs₂) j stk prev =
        replayPrevLe bs₂ j' stk' (replayPrevLe bs₁ j stk prev) := by
  induction bs₁ generalizing j stk prev with
  | nil => exact ⟨j, stk, rfl⟩
  | cons b bs ih =>
    cases b with
    | false =>
      cases stk with
      | nil => exact ih j [] prev
      | cons _ stk' => exact ih j stk' prev
    | true => exact ih (j + 1) (j :: stk) (Function.update prev j stk.head?)

/-- Right-endpoint gap invariant for a monotone stack `stk` after processing indices `[0, j)`:
indices are strictly decreasing `< j`, values are non-decreasing along indices, and every gap
between adjacent stack elements (or below the bottom element) has values strictly greater than
its right endpoint. -/
private def RightGapInv (v : ℕ → WithTop ℕ) (j : ℕ) (stk : List ℕ) : Prop :=
  (∀ x ∈ stk, x < j) ∧
  stk.Pairwise (· > ·) ∧
  stk.Pairwise (fun a b => v b ≤ v a) ∧
  (∀ idx (hidx : idx < stk.length),
    ∀ t, (if h : idx + 1 < stk.length then stk[idx + 1] < t else True) →
      t < stk[idx] → v stk[idx] < v t)

/-- Every index `k < n` satisfies the `prevLe` specification:
- if `prev k = none`, then `∀ t < k, v k < v t`;
- if `prev k = some p`, then `p < k`, `v p ≤ v k`, and `∀ t ∈ (p, k), v k < v t`. -/
private def PrevLeSpec (v : ℕ → WithTop ℕ) (n : ℕ) (prev : ℕ → Option ℕ) : Prop :=
  ∀ k < n, match prev k with
    | none => ∀ t < k, v k < v t
    | some p => p < k ∧ v p ≤ v k ∧ ∀ t, p < t → t < k → v k < v t

private theorem stackStep_replay_and_inv (v : ℕ → WithTop ℕ) (j : ℕ) (stk : List ℕ)
    (bits : List Bool) (prev : ℕ → Option ℕ)
    (hinv : RightGapInv v j stk)
    (habove : ∀ t, (match stk.head? with | none => True | some p => p < t) → t < j → v j < v t) :
    let (stk', bits') := stackStep v j stk bits
    ∃ suffix : List Bool, bits' = bits ++ suffix ∧
      suffix.length + stk'.length = stk.length + 2 ∧
      (∀ bs', replayPrevLe (suffix ++ bs') j stk prev =
        replayPrevLe bs' (j + 1) stk' (Function.update prev j stk'.tail.head?)) ∧
      (match stk'.tail.head? with
        | none => ∀ t < j, v j < v t
        | some p => p < j ∧ v p ≤ v j ∧ ∀ t, p < t → t < j → v j < v t) ∧
      stk'.head? = some j ∧
      RightGapInv v (j + 1) stk' := by
  induction stk generalizing bits with
  | nil =>
    refine ⟨[true], rfl, by simp, fun bs' => rfl, ?_, rfl, ?_⟩
    · intro t ht; exact habove t trivial ht
    · refine ⟨by simp, by simp, by simp, fun idx hidx t _ ht => ?_⟩
      have h0 : idx = 0 := by simp at hidx; omega
      subst h0
      simp only [List.getElem_cons_zero] at ht ⊢
      exact habove t trivial ht
  | cons p rest ih =>
    obtain ⟨hlt_j, hdec, hmono, hgap⟩ := hinv
    unfold stackStep
    split_ifs with hlt
    · have hrest_inv : RightGapInv v j rest :=
        ⟨fun x hx => hlt_j x (List.mem_cons_of_mem p hx),
         (List.pairwise_cons.mp hdec).2,
         (List.pairwise_cons.mp hmono).2,
         fun idx hidx t hlo hhi =>
           hgap (idx + 1) (by simp; omega) t (by simpa using hlo) (by simpa using hhi)⟩
      have hrest_above : ∀ t,
          (match rest.head? with | none => True | some q => q < t) → t < j → v j < v t := by
        intro t hlo htj
        rcases lt_trichotomy t p with htp | rfl | hpt
        · have h0 := hgap 0 (by simp) t
          have hlo' : if h : 1 < (p :: rest).length then (p :: rest)[1] < t else True := by
            cases rest with
            | nil => simp
            | cons q qs => simpa using hlo
          exact lt_trans hlt (h0 hlo' (by simpa using htp))
        · exact hlt
        · exact habove t hpt htj
      obtain ⟨suf, hbits, hlen, hrep, hprev, hhead, hinv'⟩ :=
        ih (bits ++ [false]) hrest_inv hrest_above
      refine ⟨false :: suf, by simpa [List.append_assoc] using hbits, by simp at hlen ⊢; omega,
        fun bs' => by simpa [replayPrevLe] using hrep bs', hprev, hhead, hinv'⟩
    · have hp_le : v p ≤ v j := not_lt.mp hlt
      have hp_lt_j : p < j := hlt_j p List.mem_cons_self
      refine ⟨[true], rfl, by simp; omega, fun bs' => rfl,
        ⟨hp_lt_j, hp_le, fun t ht1 ht2 => habove t ht1 ht2⟩, rfl, ?_⟩
      refine ⟨fun x hx => ?_, List.pairwise_cons.mpr ⟨fun x hx => hlt_j x hx, hdec⟩,
        List.pairwise_cons.mpr ⟨fun x hx => ?_, hmono⟩, fun idx hidx t hlo hhi => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · exact Nat.lt_succ_of_lt (hlt_j x hx)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hp_le
        · exact le_trans ((List.pairwise_cons.mp hmono).1 x hx) hp_le
      · cases idx with
        | zero =>
          simp only [List.getElem_cons_zero] at hhi ⊢
          have hpt : p < t := by simpa using hlo
          exact habove t hpt hhi
        | succ k =>
          have hk : k < (p :: rest).length := by simp only [List.length_cons] at hidx ⊢; omega
          exact hgap k hk t (by simpa using hlo) (by simpa using hhi)

private theorem stackTraceGo_spec (v : ℕ → WithTop ℕ) (b : ℕ) :
    ∀ (rem : ℕ) (stk : List ℕ) (bits : List Bool) (prev : ℕ → Option ℕ),
      rem ≤ b →
      (let j := b - rem; RightGapInv v j stk ∧
        (0 < j → stk.head? = some (j - 1)) ∧
        PrevLeSpec v j prev) →
      let (_stk', bits') := stackTraceGo v b rem stk bits
      bits'.length = bits.length + stk.length + 2 * rem ∧
      PrevLeSpec v b (replayPrevLe (bits'.drop bits.length) (b - rem) stk prev) := by
  intro rem
  induction rem with
  | zero =>
    intro stk bits prev _ ⟨_, _, hprev⟩
    simp only [stackTraceGo, Nat.sub_zero, Nat.mul_zero, Nat.add_zero]
    refine ⟨by simp, ?_⟩
    rw [List.drop_left' rfl]
    have hflush : ∀ k (s : List ℕ) (j : ℕ) (p : ℕ → Option ℕ),
        replayPrevLe (List.replicate k false) j s p = p := by
      intro k
      induction k with
      | zero => intro _ _ _; rfl
      | succ k ih =>
        intro s j p
        cases s with
        | nil => exact ih [] j p
        | cons _ tl => exact ih tl j p
    rw [hflush]
    exact hprev
  | succ rem ih =>
    intro stk bits prev hle ⟨hinv, hhead, hprev⟩
    set j := b - (rem + 1)
    have habove : ∀ t, (match stk.head? with | none => True | some p => p < t) →
        t < j → v j < v t := by
      intro t hlo htj
      have hjpos : 0 < j := by omega
      rw [hhead hjpos] at hlo
      omega
    have hstep := stackStep_replay_and_inv v j stk bits prev hinv habove
    rcases hst : stackStep v j stk bits with ⟨stk1, bits1⟩
    rw [hst] at hstep
    obtain ⟨suf, hbits1, hlen1, hrep1, hprev_j, hhead1, hinv1⟩ := hstep
    have hj1 : b - rem = j + 1 := by omega
    have hprev1 : PrevLeSpec v (j + 1) (Function.update prev j stk1.tail.head?) := by
      intro k hk
      by_cases hkj : k = j
      · subst hkj; rw [Function.update_self]; exact hprev_j
      · rw [Function.update_of_ne hkj]; exact hprev k (by omega)
    have hih := ih stk1 bits1 (Function.update prev j stk1.tail.head?) (by omega)
      (by rw [hj1]; exact ⟨hinv1, fun _ => by simpa using hhead1, hprev1⟩)
    unfold stackTraceGo
    dsimp only
    rw [hst]
    dsimp only at hih ⊢
    rcases hgo : stackTraceGo v b rem stk1 bits1 with ⟨stk2, bits2⟩
    have hih' : bits2.length = bits1.length + stk1.length + 2 * rem ∧
        PrevLeSpec v b (replayPrevLe (bits2.drop bits1.length) (b - rem) stk1
          (Function.update prev j stk1.tail.head?)) := by
      simpa [hgo] using hih
    have hlen2 : bits2.length = bits.length + stk.length + 2 * (rem + 1) := by
      rw [hih'.1, hbits1, List.length_append]
      omega
    have hdrop : bits2.drop bits.length = suf ++ bits2.drop bits1.length := by
      have hsub : ∀ r (s : List ℕ) (bs : List Bool),
          ∃ tail, (stackTraceGo v b r s bs).2 = bs ++ tail := by
        intro r
        induction r with
        | zero => intro s bs; exact ⟨List.replicate s.length false, rfl⟩
        | succ r ihr =>
          intro s bs
          unfold stackTraceGo
          rcases hst' : stackStep v (b - (r + 1)) s bs with ⟨s', bs'⟩
          have hstep_app : ∀ st0 bs0, ∃ t0, (stackStep v (b - (r + 1)) st0 bs0).2 = bs0 ++ t0 := by
            intro st0
            induction st0 with
            | nil => intro bs0; exact ⟨[true], rfl⟩
            | cons p tl ihtl =>
              intro bs0; unfold stackStep; split_ifs
              · obtain ⟨t0, ht0⟩ := ihtl (bs0 ++ [false])
                exact ⟨false :: t0, by simpa [List.append_assoc] using ht0⟩
              · exact ⟨[true], rfl⟩
          obtain ⟨t0, ht0⟩ := hstep_app s bs
          rw [hst'] at ht0
          dsimp only at ht0
          obtain ⟨t1, ht1⟩ := ihr s' bs'
          exact ⟨t0 ++ t1, by dsimp only; rw [hst']; dsimp only; rw [ht1, ht0, List.append_assoc]⟩
      obtain ⟨tail, htail⟩ := hsub rem stk1 bits1
      have htail' : bits2 = bits1 ++ tail := by
        simpa [hgo] using htail
      rw [htail', List.drop_left, hbits1, List.append_assoc, List.drop_left]
    refine ⟨hlen2, ?_⟩
    rw [hdrop, hrep1, ← hj1]
    exact hih'.2

/-- The ballot bit-sequence of a block of length `b` has length `2 * b`. -/
theorem ballotBits_length (v : ℕ → WithTop ℕ) (b : ℕ) :
    (ballotBits v b).length = 2 * b := by
  have h := (stackTraceGo_spec v b b [] [] (fun _ => none) le_rfl
    ⟨⟨by simp, by simp, by simp, by simp⟩, fun h => by omega, fun k hk => by omega⟩).1
  simpa [ballotBits] using h

private theorem replayPrevLe_ballotBits_spec (v : ℕ → WithTop ℕ) (b : ℕ) :
    PrevLeSpec v b (replayPrevLe (ballotBits v b) 0 [] (fun _ => none)) := by
  have h := (stackTraceGo_spec v b b [] [] (fun _ => none) le_rfl
    ⟨⟨by simp, by simp, by simp, by simp⟩, fun h => by omega, fun k hk => by omega⟩).2
  simpa [ballotBits] using h

/-- Walk backwards via `prev` from `r` while staying `≥ l`: recovers the exact leftmost minimum
index on `[l, r]` purely from `prev` (independent of `v`). -/
private def walkPrev (prev : ℕ → Option ℕ) (l : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | fuel + 1, r =>
    match prev r with
    | some p => if l ≤ p then walkPrev prev l fuel p else r
    | none => r

private theorem walkPrev_isLeftmostMin {v : ℕ → WithTop ℕ} {b : ℕ} {prev : ℕ → Option ℕ}
    (hspec : PrevLeSpec v b prev) {l r fuel : ℕ} (hlr : l ≤ r) (hrb : r < b) (hfuel : r ≤ fuel) :
    let m := walkPrev prev l fuel r
    l ≤ m ∧ m ≤ r ∧ (∀ t, l ≤ t → t ≤ r → v m ≤ v t) ∧ (∀ t, l ≤ t → t < m → v m < v t) := by
  induction fuel generalizing r with
  | zero =>
    dsimp only [walkPrev]
    have hr0 : r = 0 := by omega
    have hl0 : l = 0 := by omega
    subst hr0; subst hl0
    exact ⟨le_rfl, le_rfl, fun t ht1 ht2 => by obtain rfl : t = 0 := (by omega); exact le_rfl,
      fun t ht1 ht2 => by omega⟩
  | succ fuel ih =>
    dsimp only [walkPrev]
    have hk := hspec r hrb
    cases hp : prev r with
    | none =>
      rw [hp] at hk
      refine ⟨hlr, le_rfl, fun t ht1 ht2 => ?_, fun t _ ht2 => hk t ht2⟩
      rcases eq_or_lt_of_le ht2 with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (hk t hlt)
    | some p =>
      rw [hp] at hk
      obtain ⟨hpr, hvpr, hgap⟩ := hk
      dsimp only
      split_ifs with hlp
      · obtain ⟨hm1, hm2, hmin, hstr⟩ := ih hlp (by omega) (by omega)
        refine ⟨hm1, by omega, fun t ht1 ht2 => ?_, fun t ht1 ht2 => hstr t ht1 ht2⟩
        by_cases htp : t ≤ p
        · exact hmin t ht1 htp
        · rcases eq_or_lt_of_le ht2 with rfl | htr
          · exact le_trans (hmin p hlp le_rfl) hvpr
          · exact le_of_lt (lt_of_le_of_lt (le_trans (hmin p hlp le_rfl) hvpr)
              (hgap t (by omega) htr))
      · refine ⟨hlr, le_rfl, fun t ht1 ht2 => ?_, fun t ht1 ht2 => hgap t (by omega) ht2⟩
        rcases eq_or_lt_of_le ht2 with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (hgap t (by omega) hlt)

/-- **Fischer–Heun monotone-stack signature equivalence theorem**: if two `WithTop ℕ`-valued arrays
of length `b` have equal `2 * b`-bit ballot signatures (`bitsToNat (ballotBits _ b)`),
then for every subinterval `[i, j] ⊆ [0, b)` and every `m`, `m` is the leftmost minimum of `v₁` on
`[i, j]` if and only if `m` is the leftmost minimum of `v₂` on `[i, j]`. -/
theorem ballotSig_eq_implies_argmin_eq {v₁ v₂ : ℕ → WithTop ℕ} {b i j m₁ m₂ : ℕ}
    (hsig : bitsToNat (ballotBits v₁ b) = bitsToNat (ballotBits v₂ b))
    (hij : i ≤ j) (hjb : j < b)
    (hm₁ : i ≤ m₁ ∧ m₁ ≤ j ∧ (∀ t, i ≤ t → t ≤ j → v₁ m₁ ≤ v₁ t) ∧
      (∀ t, i ≤ t → t < m₁ → v₁ m₁ < v₁ t))
    (hm₂ : i ≤ m₂ ∧ m₂ ≤ j ∧ (∀ t, i ≤ t → t ≤ j → v₂ m₂ ≤ v₂ t) ∧
      (∀ t, i ≤ t → t < m₂ → v₂ m₂ < v₂ t)) :
    m₁ = m₂ := by
  have hbits : ballotBits v₁ b = ballotBits v₂ b :=
    bitsToNat_inj ((ballotBits_length v₁ b).trans (ballotBits_length v₂ b).symm) hsig
  set prev := replayPrevLe (ballotBits v₁ b) 0 [] (fun _ => none)
  have hspec₁ : PrevLeSpec v₁ b prev := replayPrevLe_ballotBits_spec v₁ b
  have hspec₂ : PrevLeSpec v₂ b prev := by
    dsimp only [prev]; rw [hbits]; exact replayPrevLe_ballotBits_spec v₂ b
  have hw₁ := walkPrev_isLeftmostMin hspec₁ hij hjb le_rfl
  have hw₂ := walkPrev_isLeftmostMin hspec₂ hij hjb le_rfl
  set m := walkPrev prev i j j
  have uniq : ∀ (v : ℕ → WithTop ℕ) (a c : ℕ),
      (i ≤ a ∧ a ≤ j ∧ (∀ t, i ≤ t → t ≤ j → v a ≤ v t) ∧ (∀ t, i ≤ t → t < a → v a < v t)) →
      (i ≤ c ∧ c ≤ j ∧ (∀ t, i ≤ t → t ≤ j → v c ≤ v t) ∧ (∀ t, i ≤ t → t < c → v c < v t)) →
      a = c := by
    intro v a c ⟨ha1, ha2, hamin, hastr⟩ ⟨hc1, hc2, hcmin, hcstr⟩
    rcases lt_trichotomy a c with hlt | heq | hgt
    · exact absurd (lt_of_lt_of_le (hcstr a ha1 hlt) (hamin c hc1 hc2)) (lt_irrefl _)
    · exact heq
    · exact absurd (lt_of_lt_of_le (hastr c hc1 hgt) (hcmin a ha1 ha2)) (lt_irrefl _)
  exact (uniq v₁ m₁ m hm₁ hw₁).trans (uniq v₂ m₂ m hm₂ hw₂).symm

/-! ## Block parameters and arithmetic space/time bounds -/

/-- Block size `b = max 1 (⌊log₂ n⌋ / 6)`. -/
@[expose] def rmqBlockSize (n : ℕ) : ℕ := max 1 (Nat.log 2 n / 6)

/-- Number of blocks `M = ⌈n / b⌉ = (n - 1) / b + 1` (for `n ≥ 1`). -/
@[expose] def rmqNumBlocks (n : ℕ) : ℕ := (n - 1) / rmqBlockSize n + 1

/-- Number of sparse-table levels `K = ⌊log₂ M⌋ + 1`. -/
@[expose] def rmqLevels (n : ℕ) : ℕ := Nat.log 2 (rmqNumBlocks n) + 1

/-- Number of possible `2 * b`-bit block ballot signatures `S = 2 ^ (2 * b)`. -/
@[expose] def rmqNumSigs (n : ℕ) : ℕ := 2 ^ (2 * rmqBlockSize n)

/-- Padded block value function: entries inside `[0, n)` carry `↑(f (blk * b + d))` and
out-of-bounds tail entries carry `⊤`. -/
@[expose] def blockVal (f : ℕ → ℕ) (n b blk d : ℕ) : WithTop ℕ :=
  if blk * b + d < n then ↑(f (blk * b + d)) else ⊤

/-- In-bounds evaluation of `blockVal`. -/
theorem blockVal_of_lt {f : ℕ → ℕ} {n b blk d : ℕ} (h : blk * b + d < n) :
    blockVal f n b blk d = ↑(f (blk * b + d)) :=
  ite_eq_left h

/-- Out-of-bounds evaluation of `blockVal` yields `⊤`. -/
theorem blockVal_of_ge {f : ℕ → ℕ} {n b blk d : ℕ} (h : n ≤ blk * b + d) :
    blockVal f n b blk d = ⊤ :=
  ite_eq_right (not_lt.mpr h)

/-- Congruence for `blockVal` when two underlying arrays agree on `[0, n)`. -/
theorem blockVal_congr {f g : ℕ → ℕ} {n b blk : ℕ} (h : ∀ k < n, f k = g k) :
    blockVal f n b blk = blockVal g n b blk := by
  funext k; unfold blockVal; split_ifs with hk
  · rw [h _ hk]
  · rfl

/-- Branching characterization of `rmqBlockSize` matching the Word-RAM program. -/
theorem rmqBlockSize_eq_ite (n : ℕ) :
    (if Nat.log 2 n / 6 = 0 then 1 else Nat.log 2 n / 6) = rmqBlockSize n := by
  unfold rmqBlockSize; split_ifs <;> omega

/-- Positive-quotient formula for `rmqBlockSize`. -/
theorem rmqBlockSize_eq_of_pos {n : ℕ} (h : 0 < Nat.log 2 n / 6) :
    Nat.log 2 n / 6 = rmqBlockSize n := by
  unfold rmqBlockSize; omega

/-- `rmqLevels n` is always at least `1`. -/
theorem rmqLevels_pos (n : ℕ) : 1 ≤ rmqLevels n := by
  unfold rmqLevels; omega

/-- `2 ^ rmqBlockSize n ≤ rmqNumSigs n`. -/
theorem two_pow_rmqBlockSize_le_rmqNumSigs (n : ℕ) : 2 ^ rmqBlockSize n ≤ rmqNumSigs n := by
  unfold rmqNumSigs; exact Nat.pow_le_pow_right (by omega) (by omega)

/-- `2 ^ (b + b) = rmqNumSigs n` where `b = rmqBlockSize n`. -/
theorem two_pow_add_rmqBlockSize_eq_rmqNumSigs (n : ℕ) :
    2 ^ (rmqBlockSize n + rmqBlockSize n) = rmqNumSigs n := by
  unfold rmqNumSigs; rw [show rmqBlockSize n + rmqBlockSize n = 2 * rmqBlockSize n by omega]

/-- Every ballot signature of width `rmqBlockSize n` is strictly below `rmqNumSigs n`. -/
theorem bitsToNat_ballotBits_lt_rmqNumSigs (v : ℕ → WithTop ℕ) (n : ℕ) :
    bitsToNat (ballotBits v (rmqBlockSize n)) < rmqNumSigs n := by
  unfold rmqNumSigs
  rw [← ballotBits_length v (rmqBlockSize n)]
  exact bitsToNat_lt_two_pow _

theorem sq_le_two_pow_two_mul (b : ℕ) (hb : 1 ≤ b) : b * b ≤ 2 ^ (2 * b) := by
  induction b with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; decide
    · have hk1 : 1 ≤ k := by omega
      have h1 := ih hk1
      have h2 : (k + 1) * (k + 1) ≤ 4 * (k * k) := by nlinarith
      have h3 : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
        rw [show 2 * (k + 1) = 2 * k + 2 from by omega, Nat.pow_add]; ring
      omega

theorem rmqBlockSize_pos (n : ℕ) : 1 ≤ rmqBlockSize n := le_max_left _ _

theorem rmqBlockSize_le {n : ℕ} (hn : 1 ≤ n) : rmqBlockSize n ≤ n := by
  unfold rmqBlockSize
  have hlog : Nat.log 2 n < n :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_log_le_self 2 (by omega))
  omega

theorem rmqNumBlocks_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ rmqNumBlocks n ∧ rmqNumBlocks n ≤ n ∧
    (rmqNumBlocks n - 1) * rmqBlockSize n < n ∧
    n ≤ rmqNumBlocks n * rmqBlockSize n ∧
    rmqNumBlocks n * rmqBlockSize n ≤ 2 * n := by
  have hb := rmqBlockSize_pos n
  have hbn := rmqBlockSize_le hn
  unfold rmqNumBlocks
  set b := rmqBlockSize n
  have hq : (n - 1) / b ≤ n - 1 := Nat.div_le_self _ _
  have hmul1 : (n - 1) / b * b ≤ n - 1 := Nat.div_mul_le_self _ _
  have hmul2 : n - 1 < ((n - 1) / b + 1) * b := by
    have := Nat.lt_mul_div_succ (n - 1) (by omega : 0 < b)
    rwa [Nat.mul_comm] at this
  have hmul3 : ((n - 1) / b + 1) * b = (n - 1) / b * b + b := by ring
  have hsub : ((n - 1) / b + 1 - 1) * b = (n - 1) / b * b := by simp
  refine ⟨Nat.succ_pos _, by omega, by rw [hsub]; omega, by omega, by omega⟩

/-- Number of sparse-table levels never exceeds the number of blocks (`rmqLevels n ≤ M`). -/
theorem rmqLevels_le_numBlocks {n : ℕ} (hn : 1 ≤ n) : rmqLevels n ≤ rmqNumBlocks n := by
  have hM1 := (rmqNumBlocks_bounds hn).1
  unfold rmqLevels
  exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_log_le_self 2 (by omega))

/-- `Nat.log 2 (rmqNumBlocks n + 1) ≤ rmqLevels n` for `1 ≤ n`. -/
theorem log_rmqNumBlocks_succ_le_rmqLevels {n : ℕ} (hn : 1 ≤ n) :
    Nat.log 2 (rmqNumBlocks n + 1) ≤ rmqLevels n := by
  have hM1 := (rmqNumBlocks_bounds hn).1
  unfold rmqLevels
  have h1 : rmqNumBlocks n + 1 ≤ 2 * rmqNumBlocks n := by omega
  have h2 := Nat.log_mono_right (b := 2) h1
  have h3 : Nat.log 2 (2 * rmqNumBlocks n) = Nat.log 2 (rmqNumBlocks n) + 1 := by
    rw [Nat.mul_comm 2, Nat.log_mul_base (by omega) (by omega)]
  omega

/-- Every valid sparse-table level `k < rmqLevels n` satisfies `2 ^ k ≤ rmqNumBlocks n`. -/
theorem two_pow_le_rmqNumBlocks_of_lt_rmqLevels {n k : ℕ} (hn : 1 ≤ n) (hk : k < rmqLevels n) :
    2 ^ k ≤ rmqNumBlocks n := by
  have hM1 := (rmqNumBlocks_bounds hn).1
  have hk_log : k ≤ Nat.log 2 (rmqNumBlocks n) := by unfold rmqLevels at hk; omega
  exact le_trans (Nat.pow_le_pow_right (by decide) hk_log) (Nat.pow_log_le_self 2 (by omega))

/-- `2 ^ (rmqLevels n - 1) ≤ rmqNumBlocks n` for `1 ≤ n`. -/
theorem two_pow_rmqLevels_sub_one_le {n : ℕ} (hn : 1 ≤ n) :
    2 ^ (rmqLevels n - 1) ≤ rmqNumBlocks n :=
  two_pow_le_rmqNumBlocks_of_lt_rmqLevels hn (by have := rmqLevels_pos n; omega)

theorem rmqLevels_mul_numBlocks_le {n : ℕ} (hn : 1 ≤ n) :
    rmqLevels n * rmqNumBlocks n ≤ 24 * n := by
  have hb := rmqBlockSize_pos n
  have ⟨hM1, hMn, _, _, hMb⟩ := rmqNumBlocks_bounds hn
  have hlogM : Nat.log 2 (rmqNumBlocks n) ≤ Nat.log 2 n := Nat.log_mono_right hMn
  by_cases hlt : Nat.log 2 n < 6
  · have hK : rmqLevels n ≤ 6 := by unfold rmqLevels; omega
    nlinarith
  · have hb_eq : rmqBlockSize n = Nat.log 2 n / 6 := by
      unfold rmqBlockSize; omega
    have hK_le : rmqLevels n ≤ 12 * rmqBlockSize n := by
      unfold rmqLevels; omega
    calc rmqLevels n * rmqNumBlocks n
        ≤ (12 * rmqBlockSize n) * rmqNumBlocks n := Nat.mul_le_mul_right _ hK_le
      _ = 12 * (rmqNumBlocks n * rmqBlockSize n) := by ring
      _ ≤ 12 * (2 * n) := Nat.mul_le_mul_left _ hMb
      _ = 24 * n := by ring

theorem rmqNumSigs_mul_sq_le {n : ℕ} (hn : 1 ≤ n) :
    rmqNumSigs n * (rmqBlockSize n * rmqBlockSize n) ≤ n + 4 := by
  have hb := rmqBlockSize_pos n
  by_cases hlt : Nat.log 2 n < 6
  · have hb1 : rmqBlockSize n = 1 := by unfold rmqBlockSize; omega
    unfold rmqNumSigs; rw [hb1]; omega
  · have hb_eq : rmqBlockSize n = Nat.log 2 n / 6 := by unfold rmqBlockSize; omega
    have h4b : 4 * rmqBlockSize n ≤ Nat.log 2 n := by omega
    have hsq := sq_le_two_pow_two_mul (rmqBlockSize n) hb
    have h1 : rmqNumSigs n * (rmqBlockSize n * rmqBlockSize n) ≤ 2 ^ (4 * rmqBlockSize n) := by
      unfold rmqNumSigs
      calc 2 ^ (2 * rmqBlockSize n) * (rmqBlockSize n * rmqBlockSize n)
          ≤ 2 ^ (2 * rmqBlockSize n) * 2 ^ (2 * rmqBlockSize n) := Nat.mul_le_mul_left _ hsq
        _ = 2 ^ (4 * rmqBlockSize n) := by rw [← Nat.pow_add]; ring_nf
    have h2 : 2 ^ (4 * rmqBlockSize n) ≤ 2 ^ (Nat.log 2 n) :=
      Nat.pow_le_pow_right (by decide) h4b
    have h3 : 2 ^ (Nat.log 2 n) ≤ n := Nat.pow_log_le_self 2 (by omega)
    omega

theorem rmqNumSigs_le {n : ℕ} (hn : 1 ≤ n) : rmqNumSigs n ≤ n + 4 := by
  have hb := rmqBlockSize_pos n
  have h := rmqNumSigs_mul_sq_le hn
  have h1 : rmqNumSigs n ≤ rmqNumSigs n * (rmqBlockSize n * rmqBlockSize n) :=
    Nat.le_mul_of_pos_right _ (by nlinarith)
  omega

/-- Translates a `WithTop`-argmin on `[i, j]` of `blockVal f n b blk` (with `blk * b + i < n`)
into a finite `IsLeftmostMin` on `[blk * b + i, min (blk * b + j) (n - 1)]`. -/
theorem blockVal_argmin_to_isLeftmostMin {f : ℕ → ℕ} {n b blk i j d : ℕ}
    (hbi : blk * b + i < n) (hij : i ≤ j)
    (hd : i ≤ d ∧ d ≤ j ∧
      (∀ t, i ≤ t → t ≤ j → blockVal f n b blk d ≤ blockVal f n b blk t) ∧
      (∀ t, i ≤ t → t < d → blockVal f n b blk d < blockVal f n b blk t)) :
    blk * b + d < n ∧
    IsLeftmostMin f (blk * b + i) (min (blk * b + j) (n - 1)) (blk * b + d) := by
  obtain ⟨h1, h2, hmin, hstr⟩ := hd
  have hdn : blk * b + d < n := by
    by_contra hge
    have hle := hmin i le_rfl hij
    unfold blockVal at hle
    simp only [hge, ↓reduceIte, hbi] at hle
    exact not_lt_of_ge hle (WithTop.coe_lt_top _)
  refine ⟨hdn, by omega, by omega, fun t ht1 ht2 => ?_, fun t ht1 ht2 => ?_⟩
  · have htn : t < n := by omega
    have hle := hmin (t - blk * b) (by omega) (by omega)
    unfold blockVal at hle
    have heq : blk * b + (t - blk * b) = t := by omega
    rw [heq] at hle
    simp only [hdn, htn, ↓reduceIte] at hle
    exact WithTop.coe_le_coe.mp hle
  · have htn : t < n := by omega
    have hlt := hstr (t - blk * b) (by omega) (by omega)
    unfold blockVal at hlt
    have heq : blk * b + (t - blk * b) = t := by omega
    rw [heq] at hlt
    simp only [hdn, htn, ↓reduceIte] at hlt
    exact WithTop.coe_lt_coe.mp hlt

/-! ## `RMQMeta`, `RMQValid`, and constant-time `rmqQueryProg` -/

/-- Metadata descriptor for a built Fischer–Heun RMQ data structure in Word-RAM memory. -/
structure RMQMeta where
  /-- Base address of the underlying array `A[0..n)`. -/
  arrBase : ℕ
  /-- Length `n` of the underlying array (`1 ≤ n`). -/
  n : ℕ
  /-- Block size `b = rmqBlockSize n`. -/
  b : ℕ
  /-- Number of blocks `M = rmqNumBlocks n`. -/
  M : ℕ
  /-- Number of sparse-table levels `K = rmqLevels n`. -/
  K : ℕ
  /-- Number of ballot signatures `S = rmqNumSigs n`. -/
  S : ℕ
  /-- Base address of `blkSig[0..M)`. -/
  blkSigBase : ℕ
  /-- Base address of `microSeen[0..S)`. -/
  microSeenBase : ℕ
  /-- Base address of `microTbl[0..S * b * b)`. -/
  microTblBase : ℕ
  /-- Base address of `st[0..K * M)`. -/
  stBase : ℕ
  /-- Base address of `floorLog[0..M + 1)`. -/
  logBase : ℕ
  /-- Base address of `pow2[0..K)`. -/
  powBase : ℕ

/-- Encoding equivalence for `RMQMeta`. -/
@[expose] def rmqMetaEquiv :
    RMQMeta ≃ ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ((ℕ × ℕ) × (ℕ × ℕ))) where
  toFun m :=
    ((((m.arrBase, m.n), (m.b, m.M)), ((m.K, m.S), (m.blkSigBase, m.microSeenBase))),
     ((m.microTblBase, m.stBase), (m.logBase, m.powBase)))
  invFun x :=
    ⟨x.1.1.1.1, x.1.1.1.2, x.1.1.2.1, x.1.1.2.2, x.1.2.1.1, x.1.2.1.2,
     x.1.2.2.1, x.1.2.2.2, x.2.1.1, x.2.1.2, x.2.2.1, x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding RMQMeta := WordEncoding.ofEquiv rmqMetaEquiv

/-- Semantic validity of an initialized Fischer–Heun RMQ structure in memory `mem`. -/
structure RMQValid (rmq : RMQMeta) (mem : ℕ → ℕ) : Prop where
  /-- Array length is positive. -/
  n_pos : 1 ≤ rmq.n
  /-- Block size matches `rmqBlockSize`. -/
  b_eq : rmq.b = rmqBlockSize rmq.n
  /-- Block count matches `rmqNumBlocks`. -/
  M_eq : rmq.M = rmqNumBlocks rmq.n
  /-- Sparse-table level count matches `rmqLevels`. -/
  K_eq : rmq.K = rmqLevels rmq.n
  /-- Signature count matches `rmqNumSigs`. -/
  S_eq : rmq.S = rmqNumSigs rmq.n
  /-- Each block signature equals the `2 * b`-bit ballot encoding of that block. -/
  blkSig_spec : ∀ blk < rmq.M,
    mem (rmq.blkSigBase + blk) =
      bitsToNat (ballotBits (blockVal (fun t => mem (rmq.arrBase + t)) rmq.n rmq.b blk) rmq.b)
  /-- For every block `blk < M` and subinterval `[i, j] ⊆ [0, b)`, `microTbl` stores the exact
  in-block leftmost minimum offset `d ∈ [i, j]` of `blockVal`. -/
  microTbl_spec : ∀ blk < rmq.M, ∀ i j, i ≤ j → j < rmq.b →
    let d := mem (rmq.microTblBase + mem (rmq.blkSigBase + blk) * (rmq.b * rmq.b) +
      i * rmq.b + j)
    let v := blockVal (fun t => mem (rmq.arrBase + t)) rmq.n rmq.b blk
    i ≤ d ∧ d ≤ j ∧ (∀ t, i ≤ t → t ≤ j → v d ≤ v t) ∧ (∀ t, i ≤ t → t < d → v d < v t)
  /-- Sparse table entries store exact leftmost minima over `2 ^ k` consecutive blocks. -/
  st_spec : ∀ k < rmq.K, ∀ blk, blk + 2 ^ k ≤ rmq.M →
    IsLeftmostMin (fun t => mem (rmq.arrBase + t))
      (blk * rmq.b) (min ((blk + 2 ^ k) * rmq.b - 1) (rmq.n - 1))
      (mem (rmq.stBase + k * rmq.M + blk))
  /-- Floor log table entries for `1 ≤ d ≤ M`. -/
  log_spec : ∀ d, 1 ≤ d → d ≤ rmq.M → mem (rmq.logBase + d) = Nat.log 2 d
  /-- Power-of-two table entries for `k < K`. -/
  pow_spec : ∀ k < rmq.K, mem (rmq.powBase + k) = 2 ^ k

private theorem microIdx_lt {sig S i j b : ℕ} (hsig : sig < S) (hi : i < b) (hj : j < b) :
    sig * (b * b) + i * b + j < S * (b * b) := by
  have h1 : i * b + j < b * b := by
    have : (i + 1) * b ≤ b * b := Nat.mul_le_mul_right b hi
    nlinarith
  have h2 : (sig + 1) * (b * b) ≤ S * (b * b) := Nat.mul_le_mul_right (b * b) hsig
  nlinarith

/-- In-block RMQ lookup (`2` reads): leftmost minimum global index in block `blk`, `[i, j]`. -/
private def rmqMicroProg (d : RMQMeta × ℕ × ℕ × ℕ) : Memory.Prog ℕ := do
  let rmq := d.1
  let blk := d.2.1
  let i := d.2.2.1
  let j := d.2.2.2
  let sig ← Memory.read (rmq.blkSigBase + blk)
  let off ← Memory.read (rmq.microTblBase + sig * (rmq.b * rmq.b) + i * rmq.b + j)
  pure (blk * rmq.b + off)

private theorem rmqMicroProg_realizes :
    Realizes .exact rmqMicroProg (WordEncoding.encode (α := RMQMeta × ℕ × ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s =>
        let rmq := d.1; let blk := d.2.1; let i := d.2.2.1; let j := d.2.2.2
        1 ≤ rmq.b ∧ blk < rmq.M ∧ i ≤ j ∧ j < rmq.b ∧
        s.mem (rmq.blkSigBase + blk) < rmq.S ∧
        s.mem (rmq.microTblBase + s.mem (rmq.blkSigBase + blk) * (rmq.b * rmq.b) + i * rmq.b + j) <
          rmq.b ∧
        Fits w (rmq.blkSigBase + rmq.M) ∧
        Fits w (rmq.microTblBase + rmq.S * (rmq.b * rmq.b)) ∧
        Fits w (rmq.M * rmq.b))
      (fun _ _ => 0) := by
  unfold rmqMicroProg
  realize
  all_goals
    obtain ⟨hb, hblk, hij, hjb, hsig, hoff, hfbs, hfmt, hfmb⟩ := h
    have hmic := microIdx_lt hsig (lt_of_le_of_lt hij hjb) hjb
    have hbb : d.1.b * d.1.b ≤ d.1.S * (d.1.b * d.1.b) := Nat.le_mul_of_pos_left _ (by omega)
    first
    | exact hfbs.of_le (by omega)
    | exact hfmt.of_le (by nlinarith)
    | exact hfmb.of_le (by
        have : (d.2.1 + 1) * d.1.b ≤ d.1.M * d.1.b := Nat.mul_le_mul_right _ hblk
        nlinarith)

/-- Sparse-table query over full blocks `[bL, bR)` (`bL < bR ≤ M`, `6` reads). -/
private def rmqMidProg (d : RMQMeta × ℕ × ℕ) : Memory.Prog ℕ := do
  let rmq := d.1
  let bL := d.2.1
  let bR := d.2.2
  let span := bR - bL
  let k ← Memory.read (rmq.logBase + span)
  let p2 ← Memory.read (rmq.powBase + k)
  let m1 ← Memory.read (rmq.stBase + k * rmq.M + bL)
  let m2 ← Memory.read (rmq.stBase + k * rmq.M + (bR - p2))
  let v1 ← Memory.read (rmq.arrBase + m1)
  let v2 ← Memory.read (rmq.arrBase + m2)
  pure (if v2 < v1 then m2 else m1)

private theorem rmqMidProg_realizes :
    Realizes .exact rmqMidProg (WordEncoding.encode (α := RMQMeta × ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s =>
        let rmq := d.1; let bL := d.2.1; let bR := d.2.2
        RMQValid rmq s.mem ∧ bL < bR ∧ bR ≤ rmq.M ∧
        Fits w (rmq.arrBase + rmq.n) ∧
        Fits w (rmq.stBase + rmq.K * rmq.M) ∧
        Fits w (rmq.logBase + rmq.M + 1) ∧
        Fits w (rmq.powBase + rmq.K))
      (fun _ _ => 0) := by
  unfold rmqMidProg
  realize
  all_goals
    obtain ⟨hv, hLR, hRM, hfarr, hfst, hflog, hfpow⟩ := h
    have hn : 1 ≤ d.1.n := hv.n_pos
    have hspan : 1 ≤ d.2.2 - d.2.1 ∧ d.2.2 - d.2.1 ≤ d.1.M := by omega
    have hk := hv.log_spec (d.2.2 - d.2.1) hspan.1 hspan.2
    have hk_lt : Nat.log 2 (d.2.2 - d.2.1) < d.1.K := by
      rw [hv.K_eq]; unfold rmqLevels; rw [← hv.M_eq]
      exact Nat.lt_succ_of_le (Nat.log_mono_right hspan.2)
    have hp2 := hv.pow_spec _ hk_lt
    have hp2_le : 2 ^ Nat.log 2 (d.2.2 - d.2.1) ≤ d.2.2 - d.2.1 :=
      Nat.pow_log_le_self 2 (by omega)
    have hst1 := hv.st_spec _ hk_lt d.2.1 (by omega)
    have hst2 := hv.st_spec _ hk_lt (d.2.2 - 2 ^ Nat.log 2 (d.2.2 - d.2.1)) (by omega)
    have h1lt : s.mem (d.1.stBase + Nat.log 2 (d.2.2 - d.2.1) * d.1.M + d.2.1) < d.1.n := by
      have := hst1.m_le; omega
    have h2lt : s.mem (d.1.stBase + Nat.log 2 (d.2.2 - d.2.1) * d.1.M +
        (d.2.2 - 2 ^ Nat.log 2 (d.2.2 - d.2.1))) < d.1.n := by
      have := hst2.m_le; omega
    have hst_bd : Nat.log 2 (d.2.2 - d.2.1) * d.1.M + d.2.2 ≤ d.1.K * d.1.M := by
      have hmul := Nat.mul_le_mul_right d.1.M (Nat.succ_le_of_lt hk_lt)
      rw [Nat.succ_mul] at hmul; omega
    try rw [hk]
    try rw [hp2]
    first
    | omega
    | exact hflog.of_le (by omega)
    | exact hfpow.of_le (by omega)
    | exact hfst.of_le (by omega)
    | exact hfarr.of_le (by omega)

/-- Compare two array positions `i`, `j` and return `j` iff `A[j] < A[i]` (`2` reads). -/
private def rmqMinIdxProg (d : ℕ × ℕ × ℕ) : Memory.Prog ℕ := do
  let arrBase := d.1
  let i := d.2.1
  let j := d.2.2
  let vi ← Memory.read (arrBase + i)
  let vj ← Memory.read (arrBase + j)
  pure (if vj < vi then j else i)

private theorem rmqMinIdxProg_realizes :
    Realizes .exact rmqMinIdxProg (WordEncoding.encode (α := ℕ × ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Fits w (d.1 + d.2.1) ∧ Fits w (d.1 + d.2.2)) (fun _ _ => 0) := by
  unfold rmqMinIdxProg
  realize
  · exact h.1
  · exact h.2

/-- Constant-time RMQ query (`≤ 14` read-only memory operations) returning the leftmost minimum
index in `[l, r]` (`l ≤ r < rmq.n`). -/
def rmqQueryProg (d : RMQMeta × ℕ × ℕ) : Memory.Prog ℕ := do
  let rmq := d.1
  let l := d.2.1
  let r := d.2.2
  let bl := l / rmq.b
  let br := r / rmq.b
  let ol := l % rmq.b
  let or_ := r % rmq.b
  if bl = br then
    rmqMicroProg (rmq, bl, ol, or_)
  else
    let mL ← rmqMicroProg (rmq, bl, ol, rmq.b - 1)
    let mR ← rmqMicroProg (rmq, br, 0, or_)
    if bl + 1 < br then
      let mMid ← rmqMidProg (rmq, bl + 1, br)
      let mLM ← rmqMinIdxProg (rmq.arrBase, mL, mMid)
      rmqMinIdxProg (rmq.arrBase, mLM, mR)
    else
      rmqMinIdxProg (rmq.arrBase, mL, mR)

private theorem clientState_rmqMicroProg (d : RMQMeta × ℕ × ℕ × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (rmqMicroProg d) = s := by
  unfold rmqMicroProg; simp only [StateTransitionSpec.clientState, client_simps]

private theorem clientState_rmqMidProg (d : RMQMeta × ℕ × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (rmqMidProg d) = s := by
  unfold rmqMidProg; simp only [StateTransitionSpec.clientState, client_simps]

private theorem clientResult_rmqMidProg (rmq : RMQMeta) (bL bR : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (rmqMidProg (rmq, bL, bR)) =
      let span := bR - bL
      let k := s.mem (rmq.logBase + span)
      let p2 := s.mem (rmq.powBase + k)
      let m1 := s.mem (rmq.stBase + k * rmq.M + bL)
      let m2 := s.mem (rmq.stBase + k * rmq.M + (bR - p2))
      if s.mem (rmq.arrBase + m2) < s.mem (rmq.arrBase + m1) then m2 else m1 := by
  unfold rmqMidProg
  rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
    clientResult_bind_read, clientResult_bind_read, clientResult_bind_read, clientResult_pure]

private theorem clientResult_rmqMinIdxProg (arrBase i j : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (rmqMinIdxProg (arrBase, i, j)) =
      if s.mem (arrBase + j) < s.mem (arrBase + i) then j else i := by
  unfold rmqMinIdxProg
  rw [clientResult_bind_read, clientResult_bind_read, clientResult_pure]

private theorem clientState_rmqMinIdxProg (d : ℕ × ℕ × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (rmqMinIdxProg d) = s := by
  unfold rmqMinIdxProg; simp only [StateTransitionSpec.clientState, client_simps]

/-- `rmqQueryProg` is read-only and leaves memory state unchanged. -/
theorem clientState_rmqQueryProg (d : RMQMeta × ℕ × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (rmqQueryProg d) = s := by
  unfold rmqQueryProg; dsimp only
  split_ifs
  · exact clientState_rmqMicroProg _ s
  · rw [clientState_bind, clientState_rmqMicroProg, clientState_bind, clientState_rmqMicroProg,
      clientState_bind, clientState_rmqMidProg, clientState_bind, clientState_rmqMinIdxProg,
      clientState_rmqMinIdxProg]
  · rw [clientState_bind, clientState_rmqMicroProg, clientState_bind, clientState_rmqMicroProg,
      clientState_rmqMinIdxProg]

/-- `rmqQueryProg` performs at most `14` memory reads. -/
theorem memoryCost_rmqQueryProg_le (d : RMQMeta × ℕ × ℕ) (s : Memory.State) :
    memoryCost (rmqQueryProg d) s ≤ 14 := by
  have hmic : ∀ x t, memoryCost (rmqMicroProg x) t ≤ 2 := fun x t => by
    unfold rmqMicroProg
    exact (memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
      (memoryCost_pure _ _).le).trans (by omega)
  have hmid : ∀ x t, memoryCost (rmqMidProg x) t ≤ 6 := fun x t => by
    unfold rmqMidProg
    exact (memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
      memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
      memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
      (memoryCost_pure _ _).le).trans (by omega)
  have hmin : ∀ x t, memoryCost (rmqMinIdxProg x) t ≤ 2 := fun x t => by
    unfold rmqMinIdxProg
    exact (memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
      (memoryCost_pure _ _).le).trans (by omega)
  unfold rmqQueryProg; dsimp only
  refine memoryCost_ite_le ((hmic _ s).trans (by omega)) ?_
  refine (memoryCost_bind_le (hmic _ s) fun _ t1 =>
    memoryCost_bind_le (hmic _ t1) fun _ t2 =>
    memoryCost_ite_le (k := 10)
      ((memoryCost_bind_le (hmid _ t2) fun _ t3 =>
        memoryCost_bind_le (hmin _ t3) fun _ t4 => hmin _ t4).trans (by omega))
      ((hmin _ t2).trans (by omega))).trans (by omega)

/-- Functional correctness of `rmqQueryProg`: returns the exact leftmost minimum index on
`[l, r]` whenever `RMQValid rmq s.mem` and `l ≤ r < rmq.n`. -/
theorem rmqQueryProg_spec {rmq : RMQMeta} {l r : ℕ} {s : Memory.State}
    (hv : RMQValid rmq s.mem) (hlr : l ≤ r) (hrn : r < rmq.n) :
    IsLeftmostMin (fun t => s.mem (rmq.arrBase + t)) l r
      ((Memory.spec 0).clientResult s (rmqQueryProg (rmq, l, r))) := by
  have hb : 1 ≤ rmq.b := hv.b_eq ▸ rmqBlockSize_pos rmq.n
  have ⟨hM1, hMn, hMlo, hMhi, _⟩ := hv.b_eq ▸ hv.M_eq ▸ rmqNumBlocks_bounds hv.n_pos
  have hl_eq : l / rmq.b * rmq.b + l % rmq.b = l := by
    have := Nat.div_add_mod l rmq.b; rw [Nat.mul_comm]; exact this
  have hr_eq : r / rmq.b * rmq.b + r % rmq.b = r := by
    have := Nat.div_add_mod r rmq.b; rw [Nat.mul_comm]; exact this
  have hol : l % rmq.b < rmq.b := Nat.mod_lt l (by omega)
  have hor : r % rmq.b < rmq.b := Nat.mod_lt r (by omega)
  have hbl_le_br : l / rmq.b ≤ r / rmq.b := Nat.div_le_div_right hlr
  have hbr_lt_M : r / rmq.b < rmq.M := by
    by_contra hge
    have : rmq.M * rmq.b ≤ r / rmq.b * rmq.b := Nat.mul_le_mul_right _ (by omega)
    omega
  have hbl_lt_M : l / rmq.b < rmq.M := lt_of_le_of_lt hbl_le_br hbr_lt_M
  have hmic_res : ∀ blk i j t,
      (Memory.spec 0).clientResult t (rmqMicroProg (rmq, blk, i, j)) =
        blk * rmq.b + t.mem (rmq.microTblBase + t.mem (rmq.blkSigBase + blk) * (rmq.b * rmq.b) +
          i * rmq.b + j) := fun blk i j t => by
    unfold rmqMicroProg
    simp only [StateTransitionSpec.clientResult, StateTransitionSpec.clientState, client_simps]
  have hmin_res : ∀ i j t,
      (Memory.spec 0).clientResult t (rmqMinIdxProg (rmq.arrBase, i, j)) =
        if t.mem (rmq.arrBase + j) < t.mem (rmq.arrBase + i) then j else i := fun i j t => by
    unfold rmqMinIdxProg
    simp only [StateTransitionSpec.clientResult, StateTransitionSpec.clientState, client_simps]
    rfl
  unfold rmqQueryProg; dsimp only
  by_cases hsame : l / rmq.b = r / rmq.b
  · simp only [hsame, ↓reduceIte, hmic_res]
    have hol_le : l % rmq.b ≤ r % rmq.b := by
      have : r / rmq.b * rmq.b + l % rmq.b = l := by rw [← hsame]; exact hl_eq
      omega
    have hmic := hv.microTbl_spec (r / rmq.b) hbr_lt_M (l % rmq.b) (r % rmq.b) hol_le hor
    have hres := blockVal_argmin_to_isLeftmostMin (by rw [← hsame, hl_eq]; omega) hol_le hmic
    have h1 : r / rmq.b * rmq.b + l % rmq.b = l := by rw [← hsame]; exact hl_eq
    have h2 : min (r / rmq.b * rmq.b + r % rmq.b) (rmq.n - 1) = r := by rw [hr_eq]; omega
    rw [h1, h2] at hres
    exact hres.2
  · simp only [hsame, ↓reduceIte]
    have hbl_lt_br : l / rmq.b < r / rmq.b := lt_of_le_of_ne hbl_le_br hsame
    have hmicL := hv.microTbl_spec (l / rmq.b) hbl_lt_M (l % rmq.b) (rmq.b - 1)
      (by omega) (by omega)
    have hL := (blockVal_argmin_to_isLeftmostMin (by rw [hl_eq]; omega) (by omega) hmicL).2
    have hL_hi : min (l / rmq.b * rmq.b + (rmq.b - 1)) (rmq.n - 1) =
        (l / rmq.b + 1) * rmq.b - 1 := by
      have : (l / rmq.b + 1) * rmq.b ≤ r / rmq.b * rmq.b := Nat.mul_le_mul_right _ hbl_lt_br
      have : l / rmq.b * rmq.b + (rmq.b - 1) = (l / rmq.b + 1) * rmq.b - 1 := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      omega
    rw [hl_eq, hL_hi] at hL
    have hmicR := hv.microTbl_spec (r / rmq.b) hbr_lt_M 0 (r % rmq.b) (Nat.zero_le _) hor
    have hbr0_lt : r / rmq.b * rmq.b + 0 < rmq.n := by omega
    have hR := (blockVal_argmin_to_isLeftmostMin hbr0_lt (Nat.zero_le _) hmicR).2
    have hR_hi : min (r / rmq.b * rmq.b + r % rmq.b) (rmq.n - 1) = r := by rw [hr_eq]; omega
    simp only [Nat.add_zero] at hR
    rw [hR_hi] at hR
    rw [clientResult_bind, clientState_rmqMicroProg, hmic_res,
      clientResult_bind, clientState_rmqMicroProg, hmic_res]
    by_cases hmid : l / rmq.b + 1 < r / rmq.b
    · simp only [hmid, ↓reduceIte]
      rw [clientResult_bind, clientState_rmqMidProg, clientResult_bind,
        clientState_rmqMinIdxProg, hmin_res, hmin_res]
      have hmid_res : (Memory.spec 0).clientResult s (rmqMidProg (rmq, l / rmq.b + 1, r / rmq.b)) =
          let span := r / rmq.b - (l / rmq.b + 1)
          let k := s.mem (rmq.logBase + span)
          let p2 := s.mem (rmq.powBase + k)
          let m1 := s.mem (rmq.stBase + k * rmq.M + (l / rmq.b + 1))
          let m2 := s.mem (rmq.stBase + k * rmq.M + (r / rmq.b - p2))
          if s.mem (rmq.arrBase + m2) < s.mem (rmq.arrBase + m1) then m2 else m1 := by
        unfold rmqMidProg
        simp only [StateTransitionSpec.clientResult, StateTransitionSpec.clientState, client_simps]
        rfl
      rw [hmid_res]; dsimp only
      have hbL0 : 0 ≤ l / rmq.b := Nat.zero_le _
      have hbR0 : 0 ≤ r / rmq.b := Nat.zero_le _
      set span := r / rmq.b - (l / rmq.b + 1)
      have hspan_pos : 1 ≤ span := by dsimp only [span]; omega
      have hspan_le : span ≤ rmq.M := le_trans (Nat.sub_le _ _) (le_of_lt hbr_lt_M)
      have hk_eq : s.mem (rmq.logBase + span) = Nat.log 2 span :=
        hv.log_spec span hspan_pos hspan_le
      set k := Nat.log 2 span
      have hk_lt_K : k < rmq.K := by
        rw [hv.K_eq]; unfold rmqLevels; rw [← hv.M_eq]
        exact Nat.lt_succ_of_le (Nat.log_mono_right hspan_le)
      have hp2_eq : s.mem (rmq.powBase + k) = 2 ^ k := hv.pow_spec k hk_lt_K
      have hp2_le : 2 ^ k ≤ span := Nat.pow_log_le_self 2 (by omega)
      have hspan_lt : span < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) span
      have h2k_eq : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      have hsub_add : r / rmq.b - 2 ^ k + 2 ^ k = r / rmq.b := by
        have : 2 ^ k ≤ r / rmq.b := le_trans hp2_le (Nat.sub_le _ _)
        exact Nat.sub_add_cancel this
      have hst1 := hv.st_spec k hk_lt_K (l / rmq.b + 1) (by
        have : l / rmq.b + 1 + 2 ^ k ≤ r / rmq.b := by dsimp only [span] at hp2_le; omega
        exact le_trans this (le_of_lt hbr_lt_M))
      have hst2 := hv.st_spec k hk_lt_K (r / rmq.b - 2 ^ k) (by
        rw [hsub_add]; exact le_of_lt hbr_lt_M)
      have hst1_hi : min ((l / rmq.b + 1 + 2 ^ k) * rmq.b - 1) (rmq.n - 1) =
          (l / rmq.b + 1 + 2 ^ k) * rmq.b - 1 := by
        have h1 : l / rmq.b + 1 + 2 ^ k ≤ r / rmq.b := by dsimp only [span] at hp2_le; omega
        have : (l / rmq.b + 1 + 2 ^ k) * rmq.b ≤ r / rmq.b * rmq.b :=
          Nat.mul_le_mul_right _ h1
        omega
      have hst2_hi : min ((r / rmq.b - 2 ^ k + 2 ^ k) * rmq.b - 1) (rmq.n - 1) =
          r / rmq.b * rmq.b - 1 := by
        rw [hsub_add]; omega
      rw [hst1_hi] at hst1
      rw [hst2_hi] at hst2
      have hle_blk1 : l / rmq.b + 1 ≤ r / rmq.b - 2 ^ k := by
        dsimp only [span] at hp2_le; omega
      have hle_blk2 : r / rmq.b - 2 ^ k ≤ l / rmq.b + 1 + 2 ^ k := by
        dsimp only [span] at hp2_le hspan_lt; omega
      have hle_blk3 : l / rmq.b + 1 + 2 ^ k ≤ r / rmq.b := by
        dsimp only [span] at hp2_le; omega
      have hMid := IsLeftmostMin.combine_overlap
        (Nat.mul_le_mul_right _ hle_blk1)
        (by
          have : (r / rmq.b - 2 ^ k) * rmq.b ≤ (l / rmq.b + 1 + 2 ^ k) * rmq.b :=
            Nat.mul_le_mul_right _ hle_blk2
          have hpos : 1 ≤ (l / rmq.b + 1 + 2 ^ k) * rmq.b :=
            Nat.mul_pos (Nat.add_pos_left (Nat.succ_pos _) _) hb
          omega)
        (by
          have : (l / rmq.b + 1 + 2 ^ k) * rmq.b ≤ r / rmq.b * rmq.b :=
            Nat.mul_le_mul_right _ hle_blk3
          omega)
        hst1 hst2
      have hLM := IsLeftmostMin.combine_adj (mid := (l / rmq.b + 1) * rmq.b - 1) hL (by
        have hpos : 1 ≤ (l / rmq.b + 1) * rmq.b := Nat.mul_pos (Nat.succ_pos _) hb
        rwa [Nat.sub_add_cancel hpos])
      have hLMR := IsLeftmostMin.combine_adj (mid := r / rmq.b * rmq.b - 1) hLM (by
        have hpos : 1 ≤ r / rmq.b * rmq.b := Nat.mul_pos (by omega) hb
        rwa [Nat.sub_add_cancel hpos])
      simpa only [hk_eq, hp2_eq] using hLMR
    · simp only [hmid, ↓reduceIte, hmin_res]
      have hbr_eq : r / rmq.b = l / rmq.b + 1 := by omega
      have hpos : 1 ≤ (l / rmq.b + 1) * rmq.b := Nat.mul_pos (Nat.succ_pos _) hb
      have hR' : IsLeftmostMin (fun t => s.mem (rmq.arrBase + t))
          ((l / rmq.b + 1) * rmq.b - 1 + 1) r
          (r / rmq.b * rmq.b + s.mem (rmq.microTblBase +
            s.mem (rmq.blkSigBase + r / rmq.b) * (rmq.b * rmq.b) + 0 * rmq.b + r % rmq.b)) := by
        rwa [Nat.sub_add_cancel hpos, ← hbr_eq]
      exact IsLeftmostMin.combine_adj hL hR'

private theorem rmqMidProg_result_lt {rmq : RMQMeta} {bL bR : ℕ} {s : Memory.State}
    (hv : RMQValid rmq s.mem) (hbL_lt : bL < bR) (hbR_lt : bR < rmq.M) :
    (Memory.spec 0).clientResult s (rmqMidProg (rmq, bL, bR)) < rmq.n := by
  rw [clientResult_rmqMidProg]; dsimp only
  have hn : 1 ≤ rmq.n := hv.n_pos
  have hspan_pos : 1 ≤ bR - bL := by omega
  have hspan_le : bR - bL ≤ rmq.M := le_trans (Nat.sub_le _ _) (le_of_lt hbR_lt)
  have hk := hv.log_spec (bR - bL) hspan_pos hspan_le
  have hk_lt : Nat.log 2 (bR - bL) < rmq.K := by
    rw [hv.K_eq]; unfold rmqLevels; rw [← hv.M_eq]
    exact Nat.lt_succ_of_le (Nat.log_mono_right hspan_le)
  have hp2 := hv.pow_spec _ hk_lt
  have hp2_le : 2 ^ Nat.log 2 (bR - bL) ≤ bR - bL := Nat.pow_log_le_self 2 (by omega)
  split_ifs
  · rw [hk, hp2]
    have hst2 := hv.st_spec _ hk_lt (bR - 2 ^ Nat.log 2 (bR - bL)) (by
      have hsub : 2 ^ Nat.log 2 (bR - bL) ≤ bR := le_trans hp2_le (Nat.sub_le _ _)
      rw [Nat.sub_add_cancel hsub]; exact le_of_lt hbR_lt)
    have h2lt := hst2.m_le; omega
  · rw [hk]
    have hst1 := hv.st_spec _ hk_lt bL (by
      have : bL + 2 ^ Nat.log 2 (bR - bL) ≤ bR := by omega
      exact le_trans this (le_of_lt hbR_lt))
    have h1lt := hst1.m_le; omega

/-- Exact Word-RAM realization of `rmqQueryProg` with zero local work. -/
theorem rmqQueryProg_realizes :
    Realizes .exact rmqQueryProg (WordEncoding.encode (α := RMQMeta × ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s =>
        let rmq := d.1; let l := d.2.1; let r := d.2.2
        RMQValid rmq s.mem ∧ l ≤ r ∧ r < rmq.n ∧
        Fits w (rmq.arrBase + rmq.n) ∧
        Fits w (rmq.blkSigBase + rmq.M) ∧
        Fits w (rmq.microTblBase + rmq.S * (rmq.b * rmq.b)) ∧
        Fits w (rmq.stBase + rmq.K * rmq.M) ∧
        Fits w (rmq.logBase + rmq.M + 1) ∧
        Fits w (rmq.powBase + rmq.K) ∧
        Fits w (rmq.M * rmq.b))
      (fun _ _ => 0) := by
  unfold rmqQueryProg
  realize [rmqMicroProg_realizes, rmqMidProg_realizes, rmqMinIdxProg_realizes]
  all_goals
    obtain ⟨hv, hlr, hrn, hfarr, hfbs, hfmt, hfst, hflog, hfpow, hfmb⟩ := h
    have hb : 1 ≤ d.1.b := hv.b_eq ▸ rmqBlockSize_pos d.1.n
    have ⟨hM1, hMn, hMlo, hMhi, _⟩ := hv.b_eq ▸ hv.M_eq ▸ rmqNumBlocks_bounds hv.n_pos
    have hbl_lt : d.2.1 / d.1.b < d.1.M := by
      by_contra hge
      have : d.1.M * d.1.b ≤ d.2.1 / d.1.b * d.1.b := Nat.mul_le_mul_right _ (by omega)
      have := Nat.div_mul_le_self d.2.1 d.1.b; omega
    have hbr_lt : d.2.2 / d.1.b < d.1.M := by
      by_contra hge
      have : d.1.M * d.1.b ≤ d.2.2 / d.1.b * d.1.b := Nat.mul_le_mul_right _ (by omega)
      have := Nat.div_mul_le_self d.2.2 d.1.b; omega
    have hbl_le_br : d.2.1 / d.1.b ≤ d.2.2 / d.1.b := Nat.div_le_div_right hlr
    have hsig_lt : ∀ blk < d.1.M, s.mem (d.1.blkSigBase + blk) < d.1.S := fun blk hblk => by
      rw [hv.blkSig_spec blk hblk, hv.S_eq]; unfold rmqNumSigs
      rw [← hv.b_eq, ← ballotBits_length
        (blockVal (fun t => s.mem (d.1.arrBase + t)) d.1.n d.1.b blk) d.1.b]
      exact bitsToNat_lt_two_pow _
    have hol : d.2.1 % d.1.b < d.1.b := Nat.mod_lt _ (by omega)
    have hor : d.2.2 % d.1.b < d.1.b := Nat.mod_lt _ (by omega)
    try omega
    try exact hv
    try exact hsig_lt _ hbl_lt
    try exact hsig_lt _ hbr_lt
    try exact hfbs.of_le (by omega)
    try
      have h1 := Nat.div_add_mod d.2.1 d.1.b
      have h2 := Nat.div_add_mod d.2.2 d.1.b
      have hmic := hv.microTbl_spec (d.2.1 / d.1.b) hbl_lt (d.2.1 % d.1.b) (d.2.2 % d.1.b)
        (by rw [hc] at h1; omega) hor
      omega
    try
      have hmic := hv.microTbl_spec (d.2.1 / d.1.b) hbl_lt (d.2.1 % d.1.b) (d.1.b - 1)
        (by omega) (by omega)
      omega
    try
      rw [clientState_rmqMicroProg]
      have hmic := hv.microTbl_spec (d.2.2 / d.1.b) hbr_lt 0 (d.2.2 % d.1.b) (Nat.zero_le _) hor
      omega
    try
      have hL := hv.microTbl_spec (d.2.1 / d.1.b) hbl_lt (d.2.1 % d.1.b) (d.1.b - 1)
        (by omega) (by omega)
      have hLlt := (blockVal_argmin_to_isLeftmostMin (by
        have := Nat.div_add_mod d.2.1 d.1.b; rw [Nat.mul_comm] at this; omega) (by omega) hL).1
      unfold rmqMicroProg
      simp only [StateTransitionSpec.clientResult, StateTransitionSpec.clientState, client_simps]
      exact hfarr.of_le (by omega)
    try
      rw [clientState_rmqMicroProg]
      have hR := hv.microTbl_spec (d.2.2 / d.1.b) hbr_lt 0 (d.2.2 % d.1.b) (Nat.zero_le _) hor
      have hRlt := (blockVal_argmin_to_isLeftmostMin (by
        have := Nat.div_add_mod d.2.2 d.1.b; rw [Nat.mul_comm] at this; omega)
        (Nat.zero_le _) hR).1
      unfold rmqMicroProg
      simp only [StateTransitionSpec.clientResult, StateTransitionSpec.clientState, client_simps]
      exact hfarr.of_le (by omega)
  · rw [clientState_rmqMicroProg, clientState_rmqMicroProg]
    have hmid_lt := rmqMidProg_result_lt hv hc hbr_lt
    exact hfarr.of_le (by omega)
  · rw [clientState_rmqMicroProg, clientState_rmqMicroProg, clientState_rmqMidProg,
      clientResult_rmqMinIdxProg]
    have hmid_lt := rmqMidProg_result_lt hv hc hbr_lt
    have hL := hv.microTbl_spec (d.2.1 / d.1.b) hbl_lt (d.2.1 % d.1.b) (d.1.b - 1)
      (by omega) (by omega)
    have hLlt := (blockVal_argmin_to_isLeftmostMin (by
      have := Nat.div_add_mod d.2.1 d.1.b; rw [Nat.mul_comm] at this; omega) (by omega) hL).1
    have hmL_lt : (Memory.spec 0).clientResult s
        (rmqMicroProg (d.1, d.2.1 / d.1.b, d.2.1 % d.1.b, d.1.b - 1)) < d.1.n := by
      unfold rmqMicroProg
      rw [clientResult_bind_read, clientResult_bind_read, clientResult_pure]; exact hLlt
    exact hfarr.of_le (by split_ifs <;> omega)

/-- Admissibility of `rmqQueryProg`. -/
theorem validHistory_rmqQueryProg {w : ℕ} {rmq : RMQMeta} {l r : ℕ} {s : Memory.State}
    (hv : RMQValid rmq s.mem) (hlr : l ≤ r) (hrn : r < rmq.n)
    (harr : rmq.arrBase + rmq.n ≤ s.frontier)
    (hbs : rmq.blkSigBase + rmq.M ≤ s.frontier)
    (hmt : rmq.microTblBase + rmq.S * (rmq.b * rmq.b) ≤ s.frontier)
    (hst : rmq.stBase + rmq.K * rmq.M ≤ s.frontier)
    (hlog : rmq.logBase + rmq.M + 1 ≤ s.frontier)
    (hpow : rmq.powBase + rmq.K ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (rmqQueryProg (rmq, l, r))) := by
  have hn : 1 ≤ rmq.n := hv.n_pos
  have hb : 1 ≤ rmq.b := hv.b_eq ▸ rmqBlockSize_pos rmq.n
  have ⟨hM1, hMn, hMlo, hMhi, _⟩ := hv.b_eq ▸ hv.M_eq ▸ rmqNumBlocks_bounds hv.n_pos
  have hbl_lt : l / rmq.b < rmq.M := by
    by_contra hge
    have : rmq.M * rmq.b ≤ l / rmq.b * rmq.b := Nat.mul_le_mul_right _ (by omega)
    have := Nat.div_mul_le_self l rmq.b; omega
  have hbr_lt : r / rmq.b < rmq.M := by
    by_contra hge
    have : rmq.M * rmq.b ≤ r / rmq.b * rmq.b := Nat.mul_le_mul_right _ (by omega)
    have := Nat.div_mul_le_self r rmq.b; omega
  have hbl_le_br : l / rmq.b ≤ r / rmq.b := Nat.div_le_div_right hlr
  have hsig_lt : ∀ blk < rmq.M, s.mem (rmq.blkSigBase + blk) < rmq.S := fun blk hblk => by
    rw [hv.blkSig_spec blk hblk, hv.S_eq]; unfold rmqNumSigs
    rw [← hv.b_eq, ← ballotBits_length
      (blockVal (fun t => s.mem (rmq.arrBase + t)) rmq.n rmq.b blk) rmq.b]
    exact bitsToNat_lt_two_pow _
  have hol : l % rmq.b < rmq.b := Nat.mod_lt _ (by omega)
  have hor : r % rmq.b < rmq.b := Nat.mod_lt _ (by omega)
  have hmic_v : ∀ blk i j, blk < rmq.M → i < rmq.b → j < rmq.b →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (rmqMicroProg (rmq, blk, i, j))) :=
    fun blk i j hblk hi hj => by
      unfold rmqMicroProg; dsimp only
      refine validHistory_read_bind (by omega) ?_
      have := microIdx_lt (hsig_lt blk hblk) hi hj
      exact validHistory_read_bind (by omega) (validHistory_pure _ _ _)
  have hmin_v : ∀ i j, i < rmq.n → j < rmq.n →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (rmqMinIdxProg (rmq.arrBase, i, j))) :=
    fun i j hi hj => by
    unfold rmqMinIdxProg; dsimp only
    exact validHistory_read_bind (by omega) (validHistory_read_bind (by omega)
      (validHistory_pure _ _ _))
  unfold rmqQueryProg; dsimp only
  refine validHistory_ite (fun _ => hmic_v _ _ _ hbl_lt hol hor) (fun hsame => ?_)
  refine validHistory_bind_step (hmic_v _ _ _ hbl_lt hol (by omega)) ?_
  rw [clientState_rmqMicroProg]
  refine validHistory_bind_step (hmic_v _ _ _ hbr_lt (by omega) hor) ?_
  rw [clientState_rmqMicroProg]
  set mL := (Memory.spec 0).clientResult s (rmqMicroProg (rmq, l / rmq.b, l % rmq.b, rmq.b - 1))
  set mR := (Memory.spec 0).clientResult s (rmqMicroProg (rmq, r / rmq.b, 0, r % rmq.b))
  have hL := hv.microTbl_spec (l / rmq.b) hbl_lt (l % rmq.b) (rmq.b - 1) (by omega) (by omega)
  have hR := hv.microTbl_spec (r / rmq.b) hbr_lt 0 (r % rmq.b) (Nat.zero_le _) hor
  have hLlt := (blockVal_argmin_to_isLeftmostMin (by
    have := Nat.div_add_mod l rmq.b; rw [Nat.mul_comm] at this; omega) (by omega) hL).1
  have hRlt := (blockVal_argmin_to_isLeftmostMin (by
    have := Nat.div_add_mod r rmq.b; rw [Nat.mul_comm] at this; omega) (Nat.zero_le _) hR).1
  have hresL : mL < rmq.n := by
    dsimp only [mL]; unfold rmqMicroProg
    simp only [StateTransitionSpec.clientResult, StateTransitionSpec.clientState, client_simps]
    exact hLlt
  have hresR : mR < rmq.n := by
    dsimp only [mR]; unfold rmqMicroProg
    simp only [StateTransitionSpec.clientResult, StateTransitionSpec.clientState, client_simps]
    exact hRlt
  refine validHistory_ite (fun hmid => ?_) (fun _ => hmin_v mL mR hresL hresR)
  have hspan_pos : 1 ≤ r / rmq.b - (l / rmq.b + 1) := by omega
  have hspan_le : r / rmq.b - (l / rmq.b + 1) ≤ rmq.M :=
    le_trans (Nat.sub_le _ _) (le_of_lt hbr_lt)
  have hk := hv.log_spec _ hspan_pos hspan_le
  have hk_lt : Nat.log 2 (r / rmq.b - (l / rmq.b + 1)) < rmq.K := by
    rw [hv.K_eq]; unfold rmqLevels; rw [← hv.M_eq]
    exact Nat.lt_succ_of_le (Nat.log_mono_right hspan_le)
  have hp2 := hv.pow_spec _ hk_lt
  have hp2_le : 2 ^ Nat.log 2 (r / rmq.b - (l / rmq.b + 1)) ≤
      r / rmq.b - (l / rmq.b + 1) := Nat.pow_log_le_self 2 (by omega)
  have hsub_le : 2 ^ Nat.log 2 (r / rmq.b - (l / rmq.b + 1)) ≤ r / rmq.b :=
    le_trans hp2_le (Nat.sub_le _ _)
  have hst1 := hv.st_spec _ hk_lt (l / rmq.b + 1) (by
    have : l / rmq.b + 1 + 2 ^ Nat.log 2 (r / rmq.b - (l / rmq.b + 1)) ≤ r / rmq.b := by omega
    exact le_trans this (le_of_lt hbr_lt))
  have hst2 := hv.st_spec _ hk_lt
    (r / rmq.b - 2 ^ Nat.log 2 (r / rmq.b - (l / rmq.b + 1))) (by
    rw [Nat.sub_add_cancel hsub_le]; exact le_of_lt hbr_lt)
  have h1lt : s.mem (rmq.stBase + Nat.log 2 (r / rmq.b - (l / rmq.b + 1)) * rmq.M +
      (l / rmq.b + 1)) < rmq.n := by have := hst1.m_le; omega
  have h2lt : s.mem (rmq.stBase + Nat.log 2 (r / rmq.b - (l / rmq.b + 1)) * rmq.M +
      (r / rmq.b - 2 ^ Nat.log 2 (r / rmq.b - (l / rmq.b + 1)))) < rmq.n := by
    have := hst2.m_le; omega
  have hst_bd : Nat.log 2 (r / rmq.b - (l / rmq.b + 1)) * rmq.M + rmq.M ≤ rmq.K * rmq.M := by
    have hmul := Nat.mul_le_mul_right rmq.M (Nat.succ_le_of_lt hk_lt)
    rw [Nat.succ_mul] at hmul; exact hmul
  have hmid_v : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (rmqMidProg (rmq, l / rmq.b + 1, r / rmq.b))) := by
    unfold rmqMidProg; dsimp only
    refine validHistory_read_bind (by omega) ?_
    rw [hk]
    refine validHistory_read_bind (by omega) ?_
    rw [hp2]
    refine validHistory_read_bind (by omega) ?_
    refine validHistory_read_bind (by omega) ?_
    exact validHistory_read_bind (by omega) (validHistory_read_bind (by omega)
      (validHistory_pure _ _ _))
  set mMid := (Memory.spec 0).clientResult s (rmqMidProg (rmq, l / rmq.b + 1, r / rmq.b))
  have hresM : mMid < rmq.n := by
    dsimp only [mMid]; rw [clientResult_rmqMidProg]; dsimp only
    rw [hk, hp2]; split_ifs <;> omega
  refine validHistory_bind_step hmid_v ?_
  rw [clientState_rmqMidProg]
  refine validHistory_bind_step (hmin_v mL mMid hresL hresM) ?_
  rw [clientState_rmqMinIdxProg]
  set mLM := (Memory.spec 0).clientResult s (rmqMinIdxProg (rmq.arrBase, mL, mMid))
  have hresLM : mLM < rmq.n := by
    dsimp only [mLM]; rw [clientResult_rmqMinIdxProg]
    split_ifs <;> omega
  exact hmin_v mLM mR hresLM hresR

/-- `RMQValid` is preserved when all array and auxiliary RMQ table cells are unchanged. -/
theorem rmqValid_of_mem_eq {rmq : RMQMeta} {m1 m2 : ℕ → ℕ} (hv : RMQValid rmq m1)
    (harr : ∀ k < rmq.n, m2 (rmq.arrBase + k) = m1 (rmq.arrBase + k))
    (hbs : ∀ k < rmq.M, m2 (rmq.blkSigBase + k) = m1 (rmq.blkSigBase + k))
    (hmt : ∀ k < rmq.S * (rmq.b * rmq.b), m2 (rmq.microTblBase + k) = m1 (rmq.microTblBase + k))
    (hst : ∀ k < rmq.K * rmq.M, m2 (rmq.stBase + k) = m1 (rmq.stBase + k))
    (hlog : ∀ k ≤ rmq.M, m2 (rmq.logBase + k) = m1 (rmq.logBase + k))
    (hpow : ∀ k < rmq.K, m2 (rmq.powBase + k) = m1 (rmq.powBase + k)) :
    RMQValid rmq m2 := by
  have hbv : ∀ blk, blockVal (fun t => m2 (rmq.arrBase + t)) rmq.n rmq.b blk =
      blockVal (fun t => m1 (rmq.arrBase + t)) rmq.n rmq.b blk := fun blk => by
    funext t; unfold blockVal; split_ifs with hlt
    · exact congrArg WithTop.some (harr _ hlt)
    · rfl
  refine ⟨hv.n_pos, hv.b_eq, hv.M_eq, hv.K_eq, hv.S_eq, ?_, ?_, ?_, ?_, ?_⟩
  · intro blk hblk
    rw [hbs blk hblk, hv.blkSig_spec blk hblk, hbv blk]
  · intro blk hblk i j hij hj
    have hsig_lt : m1 (rmq.blkSigBase + blk) < rmq.S := by
      rw [hv.blkSig_spec blk hblk, hv.S_eq]; unfold rmqNumSigs
      rw [← hv.b_eq, ← ballotBits_length
        (blockVal (fun t => m1 (rmq.arrBase + t)) rmq.n rmq.b blk) rmq.b]
      exact bitsToNat_lt_two_pow _
    have hidx : m1 (rmq.blkSigBase + blk) * (rmq.b * rmq.b) + i * rmq.b + j <
        rmq.S * (rmq.b * rmq.b) := microIdx_lt hsig_lt (by omega) hj
    rw [hbs blk hblk]
    have hm_eq : m2 (rmq.microTblBase + m1 (rmq.blkSigBase + blk) * (rmq.b * rmq.b) +
        i * rmq.b + j) =
        m1 (rmq.microTblBase + m1 (rmq.blkSigBase + blk) * (rmq.b * rmq.b) +
          i * rmq.b + j) := by
      have := hmt (m1 (rmq.blkSigBase + blk) * (rmq.b * rmq.b) + i * rmq.b + j) hidx
      simpa only [Nat.add_assoc] using this
    rw [hm_eq, hbv blk]
    exact hv.microTbl_spec blk hblk i j hij hj
  · intro k hk blk hblk
    have hidx : k * rmq.M + blk < rmq.K * rmq.M := by
      have h1 : (k + 1) * rmq.M ≤ rmq.K * rmq.M := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hk)
      rw [Nat.add_mul, Nat.one_mul] at h1
      have h2 : blk < rmq.M := lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.two_pow_pos k)) hblk
      omega
    have hm_eq : m2 (rmq.stBase + k * rmq.M + blk) = m1 (rmq.stBase + k * rmq.M + blk) := by
      have := hst (k * rmq.M + blk) hidx
      simpa only [Nat.add_assoc] using this
    rw [hm_eq]
    have hspec := hv.st_spec k hk blk hblk
    refine ⟨hspec.le_m, hspec.m_le, fun u hu1 hu2 => ?_, fun u hu1 hu2 => ?_⟩
    · have hm_lt : m1 (rmq.stBase + k * rmq.M + blk) < rmq.n := by
        have := hspec.m_le; have := hv.n_pos; omega
      have hu_lt : u < rmq.n := by have := hv.n_pos; omega
      rw [harr _ hm_lt, harr _ hu_lt]; exact hspec.min_le u hu1 hu2
    · have hm_lt : m1 (rmq.stBase + k * rmq.M + blk) < rmq.n := by
        have := hspec.m_le; have := hv.n_pos; omega
      have hu_lt : u < rmq.n := by omega
      rw [harr _ hm_lt, harr _ hu_lt]; exact hspec.strict_left u hu1 hu2
  · intro k hk1 hk2; rw [hlog k hk2]; exact hv.log_spec k hk1 hk2
  · intro k hk; rw [hpow k hk]; exact hv.pow_spec k hk

end Papers.arxiv_1810_02099
