module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, Nikita Sivukhin,
   "Compressed Multiple Pattern Matching", arXiv:1811.01248, https://arxiv.org/abs/1811.01248.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1811_01248.TrieXBW
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Vector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Worst-Case Fuss–Catalan Space Lower Bound for Multiple Pattern Matching (`main.tex:349`)

This module proves the information-theoretic worst-case space lower bound of Dmitry Kosolobov
and Nikita Sivukhin, *Compressed Multiple Pattern Matching* (`arXiv:1811.01248`, `main.tex:349`)
completely unconditionally on standard Lean axioms:

* Using Raney's cyclic-shift lemma on length-`(σ(m + 1) + 1)` bitstrings of popcount `m + 1`
  together with an explicit injective Łukasiewicz preorder stack parser into prefix-closed
  `σ`-ary tries of `m + 1` nodes (`m` edges), we prove that the number of `σ`-ary tries with
  `m` edges is at least the Fuss–Catalan number
  `Nat.choose (σ * (m + 1) + 1) (m + 1) / (σ * (m + 1) + 1) = Nat.choose (σ * (m + 1)) m / (m + 1)`.
* Using the exact black-box reduction of `main.tex:349`, we prove that every encoding of
  `m`-edge dictionaries over `Fin σ` supporting exact multiple pattern matching requires at least
  `trieLowerBound σ m = log₂ C(σ(m + 1), m) - log₂(m + 1) - 1` bits in the worst case.

## Main definitions

* `Papers.arxiv_1811_01248.trieLowerBound`: the worst-case Fuss–Catalan bit lower bound
  `L(σ, m) = log₂ C(σ(m + 1), m) - log₂(m + 1) - 1`.
* `Papers.arxiv_1811_01248.IsValidTrie`: prefix-closed finite set of strings over `Fin σ`
  containing `[]` of cardinality `m + 1`.

## Main results

* `Papers.arxiv_1811_01248.trie_count_lower_bound`: Raney / Fuss–Catalan lower bound on the
  cardinality of valid `σ`-ary tries with `m` edges.
* `Papers.arxiv_1811_01248.trie_mpm_space_lower_bound`: black-box worst-case space lower bound
  `trieLowerBound σ m ≤ B` for any multiple-pattern-matching encoding (`main.tex:349`).
-/

public section

namespace Papers.arxiv_1811_01248

open Finset Cslib.Algorithms.Lean.AhoCorasick

/-! ## Worst-case Fuss–Catalan lower bound function -/

/-- Worst-case Fuss–Catalan bit lower bound `L(σ, m) = log₂ C(σ(m + 1), m) - log₂(m + 1) - 1`
for multiple pattern matching over alphabet `Fin σ` on tries with `m` edges (`main.tex:349`). -/
noncomputable def trieLowerBound (σ m : ℕ) : ℝ :=
  Real.logb 2 (Nat.choose (σ * (m + 1)) m : ℝ) - Real.logb 2 ((m + 1 : ℕ) : ℝ) - 1

theorem trieLowerBound_eq (σ m : ℕ) :
    trieLowerBound σ m =
      Real.logb 2 (Nat.choose (σ * (m + 1)) m : ℝ) - Real.logb 2 ((m + 1 : ℕ) : ℝ) - 1 := by
  rfl

/-- Prefix-closed `σ`-ary trie of `m` edges (`m + 1` vertices, including the root `[]`). -/
def IsValidTrie (σ m : ℕ) (T : Finset (List (Fin σ))) : Prop :=
  [] ∈ T ∧ T.card = m + 1 ∧ ∀ u ∈ T, ∀ p, p <+: u → p ∈ T

/-- Canonical dictionary `D_T` realizing any valid trie `T` (`trieNodes D_T = T`). -/
noncomputable def dictOfTrie {σ : ℕ} (T : Finset (List (Fin σ))) : List (List (Fin σ)) :=
  (T.erase []).toList

theorem trieNodes_dictOfTrie {σ m : ℕ} {T : Finset (List (Fin σ))} (hT : IsValidTrie σ m T) :
    trieNodes (dictOfTrie T) = T := by
  ext u
  rw [mem_trieNodes_iff]
  simp only [IsNode]
  constructor
  · rintro (rfl | ⟨p, hpD, hpre⟩)
    · exact hT.1
    · have hpT : p ∈ T := (Finset.mem_erase.mp (Finset.mem_toList.mp hpD)).2
      exact hT.2.2 p hpT u hpre
  · intro hu
    by_cases hnil : u = []
    · exact Or.inl hnil
    · exact Or.inr ⟨u, Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hnil, hu⟩), List.prefix_refl u⟩

theorem trieEdgeCount_dictOfTrie {σ m : ℕ} {T : Finset (List (Fin σ))} (hT : IsValidTrie σ m T) :
    trieEdgeCount (dictOfTrie T) = m := by
  have hcard := card_trieNodes_eq_succ (dictOfTrie T)
  rw [trieNodes_dictOfTrie hT, hT.2.1] at hcard
  omega

theorem mem_trie_iff_mem_occurrences_dictOfTrie {σ : ℕ} {T : Finset (List (Fin σ))}
    {u : List (Fin σ)} (hu : u ≠ []) :
    u ∈ T ↔ (u.length, u) ∈ occurrences (dictOfTrie T) u := by
  rw [mem_occurrences_iff]
  constructor
  · intro huT
    refine ⟨le_rfl, hu, Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hu, huT⟩),
      by rw [List.take_length]⟩
  · rintro ⟨_, _, huD, _⟩
    exact (Finset.mem_erase.mp (Finset.mem_toList.mp huD)).2

/-! ## Raney's cyclic-shift lemma and Łukasiewicz words -/

private def lukWeight (σ : ℕ) (b : Bool) : ℤ :=
  if b then (σ : ℤ) - 1 else -1

private def lukPrefSum {N : ℕ} (σ : ℕ) (v : Fin N → Bool) (r : ℕ) : ℤ :=
  ∑ i : Fin N, if i.val < r then lukWeight σ (v i) else 0

private def IsLukasiewicz (σ m : ℕ) (v : Fin (σ * (m + 1) + 1) → Bool) : Prop :=
  popcount v = m + 1 ∧ ∀ r < σ * (m + 1) + 1, 0 ≤ lukPrefSum σ v r

private theorem lukPrefSum_zero {N : ℕ} (σ : ℕ) (v : Fin N → Bool) :
    lukPrefSum σ v 0 = 0 := by
  simp [lukPrefSum]

private theorem lukPrefSum_succ {N : ℕ} (σ : ℕ) (v : Fin N → Bool) {r : ℕ} (hr : r < N) :
    lukPrefSum σ v (r + 1) = lukPrefSum σ v r + lukWeight σ (v ⟨r, hr⟩) := by
  unfold lukPrefSum
  have hsplit : ∀ i : Fin N,
      (if i.val < r + 1 then lukWeight σ (v i) else 0) =
        (if i.val < r then lukWeight σ (v i) else 0) +
        (if i = ⟨r, hr⟩ then lukWeight σ (v i) else 0) := fun i => by
    by_cases hlt : i.val < r
    · have hne : i ≠ ⟨r, hr⟩ := fun h => by rw [h] at hlt; exact lt_irrefl r hlt
      simp [hlt, Nat.lt_succ_of_lt hlt, hne]
    · by_cases heq : i.val = r
      · have hi : i = ⟨r, hr⟩ := Fin.ext heq
        simp [hi]
      · have hne : i ≠ ⟨r, hr⟩ := fun h => heq (congrArg Fin.val h)
        have hnot : ¬ i.val < r + 1 := by omega
        simp [hlt, hnot, hne]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem lukPrefSum_full {σ m : ℕ} (v : Fin (σ * (m + 1) + 1) → Bool)
    (hpop : popcount v = m + 1) :
    lukPrefSum σ v (σ * (m + 1) + 1) = -1 := by
  let N := σ * (m + 1) + 1
  have hall : lukPrefSum σ v N = ∑ i : Fin N, lukWeight σ (v i) := by
    unfold lukPrefSum
    refine Finset.sum_congr rfl fun i _ => ite_eq_left i.isLt
  rw [hall]
  have hrew : ∀ i : Fin N,
      lukWeight σ (v i) = (if v i = true then (σ : ℤ) else 0) - 1 := fun i => by
    unfold lukWeight; cases v i <;> simp
  simp_rw [hrew]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun i : Fin N => v i = true).card = m + 1 := by
    rw [← popcount_eq_card_filter]; exact hpop
  rw [hcard]
  dsimp only [N]
  push_cast; ring

private def cyclicShift {N : ℕ} (hN : 0 < N) (k : Fin N) (v : Fin N → Bool) : Fin N → Bool :=
  fun i => v ⟨(i.val + k.val) % N, Nat.mod_lt _ hN⟩

private theorem cyclicShift_inj {N : ℕ} (hN : 0 < N) (k : Fin N) :
    Function.Injective (cyclicShift hN k) := by
  intro v₁ v₂ heq
  funext j
  let i : Fin N := ⟨(j.val + (N - k.val)) % N, Nat.mod_lt _ hN⟩
  have hi := congrFun heq i
  have hmod : (i.val + k.val) % N = j.val := by
    dsimp only [i]
    rw [Nat.mod_add_mod]
    have hadd : j.val + (N - k.val) + k.val = j.val + N := by have := k.isLt; omega
    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  have hfin : (⟨(i.val + k.val) % N, Nat.mod_lt _ hN⟩ : Fin N) = j := Fin.ext hmod
  simpa only [cyclicShift, hfin] using hi

private theorem popcount_cyclicShift {N : ℕ} (hN : 0 < N) (k : Fin N) (v : Fin N → Bool) :
    popcount (cyclicShift hN k v) = popcount v := by
  rw [popcount_eq_card_filter, popcount_eq_card_filter]
  refine Finset.card_bij (fun i _ => ⟨(i.val + k.val) % N, Nat.mod_lt _ hN⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ heq
    have hv := congrArg Fin.val heq
    dsimp only at hv
    apply Fin.ext
    have h1 := i₁.isLt; have h2 := i₂.isLt; have hk := k.isLt
    by_cases c1 : i₁.val + k.val < N <;> by_cases c2 : i₂.val + k.val < N
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv; omega
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt c2] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  · intro j hj
    refine ⟨⟨(j.val + (N - k.val)) % N, Nat.mod_lt _ hN⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hmod : ((j.val + (N - k.val)) % N + k.val) % N = j.val := by
        rw [Nat.mod_add_mod, show j.val + (N - k.val) + k.val = j.val + N by have := k.isLt; omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      have hfin : (⟨((j.val + (N - k.val)) % N + k.val) % N, Nat.mod_lt _ hN⟩ : Fin N) = j :=
        Fin.ext hmod
      unfold cyclicShift; rw [hfin]; exact hj
    · apply Fin.ext
      dsimp only
      rw [Nat.mod_add_mod, show j.val + (N - k.val) + k.val = j.val + N by have := k.isLt; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

private theorem lukPrefSum_cyclicShift {σ m : ℕ} (k : Fin (σ * (m + 1) + 1))
    (v : Fin (σ * (m + 1) + 1) → Bool) (hpop : popcount v = m + 1) {r : ℕ}
    (hr : r ≤ σ * (m + 1) + 1) :
    let N := σ * (m + 1) + 1
    lukPrefSum σ (cyclicShift (Nat.succ_pos _) k v) r =
      if k.val + r ≤ N then
        lukPrefSum σ v (k.val + r) - lukPrefSum σ v k.val
      else
        -1 + lukPrefSum σ v (k.val + r - N) - lukPrefSum σ v k.val := by
  intro N
  induction r with
  | zero =>
    have hle : k.val ≤ N := k.isLt.le
    simp only [Nat.add_zero, lukPrefSum_zero, hle, ↓reduceIte, sub_self]
  | succ r ih =>
    have hr_lt : r < N := by omega
    rw [lukPrefSum_succ σ _ hr_lt, ih (by omega)]
    unfold cyclicShift
    by_cases h1 : k.val + (r + 1) ≤ N
    · have h0 : k.val + r ≤ N := by omega
      have hkr_lt : k.val + r < N := by omega
      simp only [h1, h0, ↓reduceIte]
      have hmod : (r + k.val) % N = k.val + r := by rw [Nat.add_comm]; exact Nat.mod_eq_of_lt hkr_lt
      have hfin : (⟨(r + k.val) % N, Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin N) =
          ⟨k.val + r, hkr_lt⟩ := Fin.ext hmod
      rw [hfin, show k.val + (r + 1) = (k.val + r) + 1 by omega, lukPrefSum_succ σ v hkr_lt]
      ring
    · by_cases h0 : k.val + r ≤ N
      · have hkr_eq : k.val + r = N := by omega
        simp only [h1, h0, ↓reduceIte]
        have hmod : (r + k.val) % N = 0 := by rw [Nat.add_comm, hkr_eq, Nat.mod_self]
        have hfin : (⟨(r + k.val) % N, Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin N) =
            ⟨0, Nat.succ_pos _⟩ := Fin.ext hmod
        rw [hfin, hkr_eq, lukPrefSum_full v hpop,
          show k.val + (r + 1) - N = 1 by omega, lukPrefSum_succ σ v (Nat.succ_pos _),
          lukPrefSum_zero]
        ring
      · have hkr_gt : N < k.val + r := by omega
        have hsub_lt : k.val + r - N < N := by have := k.isLt; omega
        simp only [h1, h0, ↓reduceIte]
        have hmod : (r + k.val) % N = k.val + r - N := by
          rw [Nat.add_comm, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub_lt]
        have hfin : (⟨(r + k.val) % N, Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin N) =
            ⟨k.val + r - N, hsub_lt⟩ := Fin.ext hmod
        rw [hfin, show k.val + (r + 1) - N = (k.val + r - N) + 1 by omega,
          lukPrefSum_succ σ v hsub_lt]
        ring

/-- Raney's Lemma: every bitstring `v` of length `N = σ(m + 1) + 1` with `m + 1` ones admits a
cyclic shift `cyclicShift k₀ v` satisfying the Łukasiewicz prefix-sum condition. -/
private theorem exists_lukasiewicz_shift {σ m : ℕ} (v : Fin (σ * (m + 1) + 1) → Bool)
    (hpop : popcount v = m + 1) :
    ∃ k₀ : Fin (σ * (m + 1) + 1),
      IsLukasiewicz σ m (cyclicShift (Nat.succ_pos _) k₀ v) := by
  let N := σ * (m + 1) + 1
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩
  obtain ⟨k_any, _, hk_min⟩ :=
    Finset.exists_min_image Finset.univ (fun k : Fin N => lukPrefSum σ v k.val) hne
  set minVal := lukPrefSum σ v k_any.val
  let mins : Finset (Fin N) := Finset.univ.filter fun k => lukPrefSum σ v k.val = minVal
  have hmins_ne : mins.Nonempty := ⟨k_any, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  let k₀ : Fin N := mins.min' hmins_ne
  have hk₀_eq : lukPrefSum σ v k₀.val = minVal :=
    (Finset.mem_filter.mp (Finset.min'_mem mins hmins_ne)).2
  have hk₀_le : ∀ j : Fin N, lukPrefSum σ v k₀.val ≤ lukPrefSum σ v j.val := fun j => by
    rw [hk₀_eq]; exact hk_min j (Finset.mem_univ j)
  have hk₀_lt : ∀ j : Fin N, j.val < k₀.val → lukPrefSum σ v k₀.val < lukPrefSum σ v j.val := by
    intro j hj
    refine lt_of_le_of_ne (hk₀_le j) fun heq => ?_
    have hj_mem : j ∈ mins := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm.trans hk₀_eq⟩
    have hle : k₀ ≤ j := Finset.min'_le mins j hj_mem
    have : k₀.val ≤ j.val := hle
    omega
  refine ⟨k₀, (popcount_cyclicShift (Nat.succ_pos _) k₀ v).trans hpop, fun r hr => ?_⟩
  rw [lukPrefSum_cyclicShift k₀ v hpop hr.le]
  split_ifs with hle
  · by_cases heq : k₀.val + r = N
    · have hk0_pos : 0 < k₀.val := by omega
      have hstrict := hk₀_lt ⟨0, Nat.succ_pos _⟩ hk0_pos
      have h0 : lukPrefSum σ v 0 = 0 := lukPrefSum_zero σ v
      have hfull : lukPrefSum σ v N = -1 := lukPrefSum_full v hpop
      rw [heq, hfull]; linarith
    · have hlt : k₀.val + r < N := by omega
      have := hk₀_le ⟨k₀.val + r, hlt⟩
      linarith
  · have hlt_k0 : k₀.val + r - N < k₀.val := by omega
    have hlt_N : k₀.val + r - N < N := by omega
    have := hk₀_lt ⟨k₀.val + r - N, hlt_N⟩ hlt_k0
    linarith

/-! ## Injective Łukasiewicz preorder stack parser into valid `σ`-ary tries -/

private def parseStep {σ : ℕ} (st : Finset (List (Fin σ)) × List (List (Fin σ))) (b : Bool) :
    Finset (List (Fin σ)) × List (List (Fin σ)) :=
  match st.2 with
  | [] => st
  | cur :: rest =>
    if b then
      (insert cur st.1, (List.finRange σ).map (fun c => cur ++ [c]) ++ rest)
    else
      (st.1, rest)

private def parseBits {σ : ℕ} (bs : List Bool) : Finset (List (Fin σ)) × List (List (Fin σ)) :=
  bs.foldl parseStep (∅, [[]])

private def StackInv {σ : ℕ} (T : Finset (List (Fin σ))) (stk : List (List (Fin σ))) : Prop :=
  (∀ y ∈ stk, ∀ x ∈ T, ¬ (y <+: x)) ∧
  (∀ i j (hi : i < stk.length) (hj : j < stk.length), i ≠ j → ¬ (stk[i] <+: stk[j])) ∧
  (∀ u ∈ T, ∀ p, p <+: u → p ∈ T) ∧
  (∀ y ∈ stk, y = [] ∨ ∃ p ∈ T, ∃ c : Fin σ, y = p ++ [c])

private theorem stackInv_init (σ : ℕ) : StackInv (σ := σ) ∅ [[]] := by
  refine ⟨fun _ _ _ hx => absurd hx (Finset.notMem_empty _),
    fun i j hi hj hne => by simp only [List.length_singleton] at hi hj; omega,
    fun _ hx => absurd hx (Finset.notMem_empty _),
    fun y hy => Or.inl (List.mem_singleton.mp hy)⟩

private theorem parseStep_preserves {σ : ℕ} {T : Finset (List (Fin σ))} {cur : List (Fin σ)}
    {rest : List (List (Fin σ))} (hInv : StackInv T (cur :: rest)) (b : Bool) :
    let res := parseStep (T, cur :: rest) b
    StackInv res.1 res.2 ∧
    (res.2.length : ℤ) = ((cur :: rest).length : ℤ) + lukWeight σ b ∧
    res.1.card = T.card + (if b then 1 else 0) ∧
    (∀ x ∈ res.1, x ∈ T ∨ x = cur) ∧
    (∀ z ∈ res.2, ∃ y ∈ cur :: rest, y <+: z) := by
  rcases hInv with ⟨hno_pre, hincomp, hclosed, hpar⟩
  cases b
  · -- `b = false`: pop `cur`
    simp only [parseStep, Bool.false_eq_true, ↓reduceIte, lukWeight, List.length_cons, Nat.cast_add,
      Nat.cast_one, add_zero]
    refine ⟨⟨fun y hy x hx => hno_pre y (List.mem_cons_of_mem cur hy) x hx,
      fun i j hi hj hne => ?_, hclosed,
      fun y hy => hpar y (List.mem_cons_of_mem cur hy)⟩, by ring, trivial,
      fun x hx => Or.inl hx, fun z hz => ⟨z, List.mem_cons_of_mem cur hz, List.prefix_refl z⟩⟩
    have h := hincomp (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (by omega)
    simpa only [List.getElem_cons_succ] using h
  · -- `b = true`: emit `cur`, push `σ` children
    simp only [parseStep, ↓reduceIte, lukWeight, List.length_append, List.length_map,
      List.length_finRange, List.length_cons]
    have hcur_not_T : cur ∉ T := fun h => hno_pre cur List.mem_cons_self cur h (List.prefix_refl _)
    let kids := (List.finRange σ).map (fun c => cur ++ [c])
    have hkids_len : kids.length = σ := by simp [kids]
    have hkids_get : ∀ i (hi : i < kids.length),
        kids[i]'hi = cur ++ [⟨i, by omega⟩] := fun i hi => by
      simp [kids]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, by push_cast; ring, Finset.card_insert_of_notMem hcur_not_T,
      fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact Or.inr rfl
        · exact Or.inl hxT,
      fun z hz => by
        rcases List.mem_append.mp hz with hzK | hzR
        · rcases List.mem_map.mp hzK with ⟨c, _, rfl⟩
          exact ⟨cur, List.mem_cons_self, List.prefix_append cur [c]⟩
        · exact ⟨z, List.mem_cons_of_mem cur hzR, List.prefix_refl z⟩⟩
    · -- No element of `kids ++ rest` is a prefix of any element of `insert cur T`
      intro y hy x hx hpre
      rcases Finset.mem_insert.mp hx with rfl | hxT
      · rcases List.mem_append.mp hy with hyK | hyR
        · rcases List.mem_map.mp hyK with ⟨c, _, rfl⟩
          have := hpre.length_le; simp at this
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hyR
          have h := hincomp (j + 1) 0 (Nat.succ_lt_succ hj) (Nat.zero_lt_succ _) (by omega)
          exact h hpre
      · rcases List.mem_append.mp hy with hyK | hyR
        · rcases List.mem_map.mp hyK with ⟨c, _, rfl⟩
          exact hno_pre cur List.mem_cons_self x hxT ((List.prefix_append cur [c]).trans hpre)
        · exact hno_pre y (List.mem_cons_of_mem cur hyR) x hxT hpre
    · -- Pairwise incomparability of `kids ++ rest`
      intro i j hi hj hne hpre
      by_cases hiK : i < kids.length <;> by_cases hjK : j < kids.length
      · rw [List.getElem_append_left hiK, List.getElem_append_left hjK,
          hkids_get i hiK, hkids_get j hjK] at hpre
        have heq := hpre.eq_of_length (by simp)
        have hlast := List.append_cancel_left heq
        have hfin := List.singleton_inj.mp hlast
        exact hne (congrArg Fin.val hfin)
      · rw [List.getElem_append_left hiK, List.getElem_append_right (Nat.le_of_not_lt hjK),
          hkids_get i hiK] at hpre
        have hjR : j - kids.length < rest.length := by
          have hkj : j < kids.length + rest.length := by
            simpa only [kids, List.length_append] using hj
          omega
        have h := hincomp 0 (j - kids.length + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hjR)
          (by omega)
        exact h ((List.prefix_append cur _).trans hpre)
      · rw [List.getElem_append_right (Nat.le_of_not_lt hiK), List.getElem_append_left hjK,
          hkids_get j hjK] at hpre
        have hiR : i - kids.length < rest.length := by
          have hki : i < kids.length + rest.length := by
            simpa only [kids, List.length_append] using hi
          omega
        by_cases hlen : rest[i - kids.length].length ≤ cur.length
        · have hpre_cur : rest[i - kids.length] <+: cur := by
            rcases hpre with ⟨t, ht⟩
            have h1 := congrArg (List.take rest[i - kids.length].length) ht
            rw [List.take_left, List.take_append_of_le_length hlen] at h1
            exact h1 ▸ List.take_prefix _ cur
          have h := hincomp (i - kids.length + 1) 0 (Nat.succ_lt_succ hiR) (Nat.zero_lt_succ _)
            (by omega)
          exact h hpre_cur
        · have hlen_eq : rest[i - kids.length].length = cur.length + 1 := by
            have := hpre.length_le; simp at this; omega
          have heq := hpre.eq_of_length (by simp [hlen_eq])
          have h := hincomp 0 (i - kids.length + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hiR)
            (by omega)
          exact h (heq ▸ List.prefix_append cur _)
      · rw [List.getElem_append_right (Nat.le_of_not_lt hiK),
          List.getElem_append_right (Nat.le_of_not_lt hjK)] at hpre
        have hiR : i - kids.length < rest.length := by
          have hki : i < kids.length + rest.length := by
            simpa only [kids, List.length_append] using hi
          omega
        have hjR : j - kids.length < rest.length := by
          have hkj : j < kids.length + rest.length := by
            simpa only [kids, List.length_append] using hj
          omega
        have h := hincomp (i - kids.length + 1) (j - kids.length + 1)
          (Nat.succ_lt_succ hiR) (Nat.succ_lt_succ hjR) (by omega)
        exact h hpre
    · -- Prefix-closed `insert cur T`
      intro u hu p hpre
      rcases Finset.mem_insert.mp hu with huc | huT
      · subst huc
        by_cases hpeq : p = u
        · exact hpeq ▸ Finset.mem_insert_self u T
        · rcases hpar u List.mem_cons_self with hnil | ⟨par, hparT, c, hu_eq⟩
          · rw [hnil] at hpre
            exact absurd (List.prefix_nil.mp hpre) (by rwa [hnil] at hpeq)
          · have hp_le : p.length ≤ par.length := by
              have hlt : p.length < u.length :=
                lt_of_le_of_ne hpre.length_le fun heq => hpeq (hpre.eq_of_length heq)
              rw [hu_eq, List.length_append, List.length_singleton] at hlt; omega
            have hp_par : p <+: par := by
              rw [hu_eq] at hpre
              rcases hpre with ⟨t, ht⟩
              have h1 := congrArg (List.take p.length) ht
              rw [List.take_left, List.take_append_of_le_length hp_le] at h1
              exact h1 ▸ List.take_prefix _ par
            exact Finset.mem_insert_of_mem (hclosed par hparT p hp_par)
      · exact Finset.mem_insert_of_mem (hclosed u huT p hpre)
    · -- Parent-in-`insert cur T` for every stack item
      intro y hy
      rcases List.mem_append.mp hy with hyK | hyR
      · rcases List.mem_map.mp hyK with ⟨c, _, rfl⟩
        exact Or.inr ⟨cur, Finset.mem_insert_self cur T, c, rfl⟩
      · rcases hpar y (List.mem_cons_of_mem cur hyR) with hnil | ⟨par, hparT, c, hy_eq⟩
        · exact Or.inl hnil
        · exact Or.inr ⟨par, Finset.mem_insert_of_mem hparT, c, hy_eq⟩

private theorem foldl_parseStep_mem_of_not_prefix {σ : ℕ} (bs : List Bool)
    {T : Finset (List (Fin σ))} {stk : List (List (Fin σ))}
    (hInv : StackInv T stk) {cur : List (Fin σ)} (hcurT : cur ∉ T)
    (hcurS : ∀ y ∈ stk, ¬ (y <+: cur)) :
    cur ∉ (bs.foldl parseStep (T, stk)).1 := by
  induction bs generalizing T stk with
  | nil => exact hcurT
  | cons b bs ih =>
    simp only [List.foldl_cons]
    cases stk with
    | nil => exact ih hInv hcurT hcurS
    | cons hd tl =>
      have hstep := parseStep_preserves hInv b
      refine ih hstep.1 (fun hmem => ?_) (fun z hz hpre => ?_)
      · rcases hstep.2.2.2.1 cur hmem with hT | hcur_hd
        · exact hcurT hT
        · exact hcurS hd List.mem_cons_self (hcur_hd ▸ List.prefix_refl hd)
      · obtain ⟨y, hy, hyz⟩ := hstep.2.2.2.2 z hz
        exact hcurS y hy (hyz.trans hpre)

private theorem parseBits_of_lukasiewicz {σ m : ℕ} {v : Fin (σ * (m + 1) + 1) → Bool}
    (hv : IsLukasiewicz σ m v) :
    let N := σ * (m + 1) + 1
    let bs := List.ofFn v
    (∀ r ≤ N,
      let st := (bs.take r).foldl (parseStep (σ := σ)) (∅, [[]])
      StackInv st.1 st.2 ∧
      (st.2.length : ℤ) = 1 + lukPrefSum σ v r ∧
      st.1.card = (Finset.univ.filter fun i : Fin N => i.val < r ∧ v i = true).card) ∧
    IsValidTrie σ m (parseBits (σ := σ) bs).1 := by
  intro N bs
  have hbs_len : bs.length = N := List.length_ofFn
  have hprefix : ∀ r ≤ N,
      let st := (bs.take r).foldl (parseStep (σ := σ)) (∅, [[]])
      StackInv st.1 st.2 ∧
      (st.2.length : ℤ) = 1 + lukPrefSum σ v r ∧
      st.1.card = (Finset.univ.filter fun i : Fin N => i.val < r ∧ v i = true).card := by
    intro r hr
    induction r with
    | zero =>
      simp only [List.take_zero, List.foldl_nil, lukPrefSum_zero, add_zero, Nat.not_lt_zero,
        false_and, Finset.filter_false, Finset.card_empty]
      exact ⟨stackInv_init σ, by simp, trivial⟩
    | succ r ih =>
      have hr_lt : r < N := by omega
      obtain ⟨hInv, hlen, hcard⟩ := ih (by omega)
      have htake : bs.take (r + 1) = bs.take r ++ [v ⟨r, hr_lt⟩] := by
        have h := List.take_succ_eq_append_getElem (l := bs) (i := r) (by omega)
        simpa only [bs, List.getElem_ofFn] using h
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (bs.take r).foldl parseStep (∅, [[]])
      have hne_stk : st.2 ≠ [] := by
        have hpos := hv.2 r hr_lt
        intro hnil
        rw [hnil, List.length_nil] at hlen
        omega
      rcases List.exists_cons_of_ne_nil hne_stk with ⟨cur, rest, hstk⟩
      have hst_eq : st = (st.1, cur :: rest) := by rw [← hstk]
      rw [hst_eq]
      have hstep := parseStep_preserves (hstk ▸ hInv) (v ⟨r, hr_lt⟩)
      refine ⟨hstep.1, ?_, ?_⟩
      · rw [hstep.2.1, ← hstk, hlen, lukPrefSum_succ σ v hr_lt]; ring
      · rw [hstep.2.2.1, hcard]
        have hsplit : (Finset.univ.filter fun i : Fin N => i.val < r + 1 ∧ v i = true) =
            (Finset.univ.filter fun i : Fin N => i.val < r ∧ v i = true) ∪
            (if v ⟨r, hr_lt⟩ = true then {⟨r, hr_lt⟩} else ∅) := by
          ext i
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hlt : i.val < r
          · have hne : i ≠ ⟨r, hr_lt⟩ := fun h => by rw [h] at hlt; exact lt_irrefl r hlt
            split_ifs <;> simp [hlt, Nat.lt_succ_of_lt hlt, hne]
          · by_cases heq : i.val = r
            · have hi : i = ⟨r, hr_lt⟩ := Fin.ext heq
              subst hi; cases hvr : v ⟨r, hr_lt⟩ <;> simp
            · have hne : i ≠ ⟨r, hr_lt⟩ := fun h => heq (congrArg Fin.val h)
              have hnot : ¬ i.val < r + 1 := by omega
              split_ifs <;> simp [hlt, hnot, hne]
        rw [hsplit]
        cases hvr : v ⟨r, hr_lt⟩
        · simp
        · simp only [↓reduceIte]
          rw [Finset.card_union_of_disjoint]
          · simp
          · rw [Finset.disjoint_singleton_right]
            simp
  refine ⟨hprefix, ?_⟩
  have hfull := hprefix N le_rfl
  have htakeN : bs.take N = bs := by rw [← hbs_len, List.take_length]
  rw [htakeN] at hfull
  have hcard_full : (parseBits (σ := σ) bs).1.card = m + 1 := by
    rw [parseBits, hfull.2.2]
    have heq : (Finset.univ.filter fun i : Fin N => i.val < N ∧ v i = true) =
        (Finset.univ.filter fun i : Fin N => v i = true) := by
      ext i; simp
    rw [heq, ← popcount_eq_card_filter, hv.1]
  have hnil_mem : [] ∈ (parseBits (σ := σ) bs).1 := by
    have hne : (parseBits (σ := σ) bs).1.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, hu⟩ := hne
    exact hfull.1.2.2.1 u hu [] (List.nil_prefix)
  exact ⟨hnil_mem, hcard_full, hfull.1.2.2.1⟩

private theorem parseBits_inj_on_lukasiewicz {σ m : ℕ}
    {v₁ v₂ : Fin (σ * (m + 1) + 1) → Bool}
    (h₁ : IsLukasiewicz σ m v₁)
    (heq : (parseBits (σ := σ) (List.ofFn v₁)).1 = (parseBits (σ := σ) (List.ofFn v₂)).1) :
    v₁ = v₂ := by
  let N := σ * (m + 1) + 1
  by_contra hne
  have hex : ∃ idx : ℕ, ∃ hi : idx < N, v₁ ⟨idx, hi⟩ ≠ v₂ ⟨idx, hi⟩ := by
    by_contra hall
    push Not at hall
    apply hne; funext i; exact hall i.val i.isLt
  classical
  let k := Nat.find hex
  obtain ⟨hk_lt, hk_ne⟩ := Nat.find_spec hex
  have hagree : ∀ (j : ℕ) (hj : j < k),
      v₁ ⟨j, lt_trans hj hk_lt⟩ = v₂ ⟨j, lt_trans hj hk_lt⟩ := by
    intro j hj
    by_contra hneq
    exact Nat.find_min hex hj ⟨lt_trans hj hk_lt, hneq⟩
  have htake_eq : (List.ofFn v₁).take k = (List.ofFn v₂).take k := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_ofFn]
    · intro j hj1 _
      simp only [List.length_take, List.length_ofFn] at hj1
      have hjk : j < k := lt_of_lt_of_le hj1 (Nat.min_le_left _ _)
      simp only [List.getElem_take, List.getElem_ofFn]
      exact hagree j hjk
  have hp1 := (parseBits_of_lukasiewicz h₁).1 k hk_lt.le
  set st := ((List.ofFn v₁).take k).foldl (parseStep (σ := σ)) (∅, [[]])
  have hne_stk : st.2 ≠ [] := by
    have hpos := h₁.2 k hk_lt
    intro hnil
    have hlen : (st.2.length : ℤ) = 1 + lukPrefSum σ v₁ k := hp1.2.1
    rw [hnil, List.length_nil] at hlen; omega
  rcases List.exists_cons_of_ne_nil hne_stk with ⟨cur, rest, hstk⟩
  have hsplit_fold : ∀ (v : Fin N → Bool),
      (parseBits (σ := σ) (List.ofFn v)).1 =
        (((List.ofFn v).drop (k + 1)).foldl (parseStep (σ := σ))
          (parseStep (((List.ofFn v).take k).foldl parseStep (∅, [[]])) (v ⟨k, hk_lt⟩))).1 := by
    intro v
    have hcat : List.ofFn v =
        (List.ofFn v).take k ++ v ⟨k, hk_lt⟩ :: (List.ofFn v).drop (k + 1) := by
      have h1 := List.take_append_getElem (l := List.ofFn v) (i := k)
        (by rw [List.length_ofFn]; exact hk_lt)
      have h2 := List.take_append_drop (k + 1) (List.ofFn v)
      rw [← h1, List.append_assoc, List.singleton_append] at h2
      simpa only [List.getElem_ofFn] using h2.symm
    conv_lhs => rw [parseBits, hcat]
    rw [List.foldl_append, List.foldl_cons]
  have hmono : ∀ (bs : List Bool) (A : Finset (List (Fin σ))) (s : List (List (Fin σ)))
      (x : List (Fin σ)), x ∈ A → x ∈ (bs.foldl parseStep (A, s)).1 := by
    intro bs
    induction bs with
    | nil => intro _ _ _ hx; exact hx
    | cons b bs ih =>
      intro A s x hx
      simp only [List.foldl_cons]
      refine ih _ _ x ?_
      cases s with
      | nil => exact hx
      | cons hd tl =>
        cases b
        · exact hx
        · exact Finset.mem_insert_of_mem hx
  have hcur_not_st : cur ∉ st.1 := fun h =>
    hp1.1.1 cur (hstk ▸ List.mem_cons_self) cur h (List.prefix_refl _)
  have hrest_incomp : ∀ y ∈ rest, ¬ (y <+: cur) := fun y hy => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    have h := hp1.1.2.1 (j + 1) 0 (by rw [hstk]; exact Nat.succ_lt_succ hj)
      (by rw [hstk]; exact Nat.zero_lt_succ _) (by omega)
    simpa only [hstk, List.getElem_cons_succ, List.getElem_cons_zero] using h
  have hst_def : ((List.ofFn v₁).take k).foldl (parseStep (σ := σ)) (∅, [[]]) =
      (st.1, cur :: rest) := by rw [← hstk]
  cases hv1 : v₁ ⟨k, hk_lt⟩ <;> cases hv2 : v₂ ⟨k, hk_lt⟩
  · exact hk_ne (hv1.trans hv2.symm)
  · -- `v₁[k] = false`, `v₂[k] = true` → `cur ∈ T₂`, `cur ∉ T₁`
    have hmem2 : cur ∈ (parseBits (σ := σ) (List.ofFn v₂)).1 := by
      rw [hsplit_fold v₂, ← htake_eq, hv2, hst_def]
      refine hmono _ _ _ cur ?_
      simp
    have hnot1 : cur ∉ (parseBits (σ := σ) (List.ofFn v₁)).1 := by
      rw [hsplit_fold v₁, hv1, hst_def]
      have hstep := parseStep_preserves (hstk ▸ hp1.1) false
      exact foldl_parseStep_mem_of_not_prefix _ hstep.1 hcur_not_st hrest_incomp
    exact hnot1 (heq ▸ hmem2)
  · -- `v₁[k] = true`, `v₂[k] = false` → `cur ∈ T₁`, `cur ∉ T₂`
    have hmem1 : cur ∈ (parseBits (σ := σ) (List.ofFn v₁)).1 := by
      rw [hsplit_fold v₁, hv1, hst_def]
      refine hmono _ _ _ cur ?_
      simp
    have hnot2 : cur ∉ (parseBits (σ := σ) (List.ofFn v₂)).1 := by
      rw [hsplit_fold v₂, ← htake_eq, hv2, hst_def]
      have hstep := parseStep_preserves (hstk ▸ hp1.1) false
      exact foldl_parseStep_mem_of_not_prefix _ hstep.1 hcur_not_st hrest_incomp
    exact hnot2 (heq ▸ hmem1)
  · exact hk_ne (hv1.trans hv2.symm)

/-! ## Fuss–Catalan trie count and black-box lower bound (`main.tex:349`) -/

/-- Exact finite set of valid `σ`-ary tries with `m` edges, represented as the image of
Łukasiewicz words under `parseBits`. -/
noncomputable def validTrieFamily (σ m : ℕ) : Finset (Finset (List (Fin σ))) := by
  classical
  let N := σ * (m + 1) + 1
  let L : Finset (Fin N → Bool) := Finset.univ.filter (IsLukasiewicz σ m)
  exact L.image (fun v => (parseBits (List.ofFn v)).1)

theorem validTrieFamily_spec (σ m : ℕ) :
    (∀ T ∈ validTrieFamily σ m, IsValidTrie σ m T) ∧
    Nat.choose (σ * (m + 1) + 1) (m + 1) ≤ (σ * (m + 1) + 1) * (validTrieFamily σ m).card := by
  classical
  let N := σ * (m + 1) + 1
  let L : Finset (Fin N → Bool) := Finset.univ.filter (IsLukasiewicz σ m)
  let Ω : Finset (Fin N → Bool) := Finset.univ.filter fun v => popcount v = m + 1
  have hvalid : ∀ T ∈ validTrieFamily σ m, IsValidTrie σ m T := by
    intro T hT
    rcases Finset.mem_image.mp hT with ⟨v, hv, rfl⟩
    exact (parseBits_of_lukasiewicz (Finset.mem_filter.mp hv).2).2
  have hinj : Set.InjOn (fun v : Fin N → Bool => (parseBits (σ := σ) (List.ofFn v)).1)
      (L : Set _) := by
    intro v₁ hv₁ v₂ _ heq
    exact parseBits_inj_on_lukasiewicz (Finset.mem_filter.mp hv₁).2 heq
  have hcard_fam : (validTrieFamily σ m).card = L.card := Finset.card_image_of_injOn hinj
  have hcard_Ω : Ω.card = Nat.choose N (m + 1) := by
    let e1 : {v : Fin N → Bool // popcount v = m + 1} ≃
        {s : Finset (Fin N) // s.card = m + 1} :=
      { toFun := fun v => ⟨Finset.univ.filter (fun i => v.1 i = true), by
          rw [← popcount_eq_card_filter]; exact v.2⟩
        invFun := fun s => ⟨fun i => decide (i ∈ s.1), by
          rw [popcount_eq_card_filter]
          have : (Finset.univ.filter fun i : Fin N => decide (i ∈ s.1) = true) = s.1 := by
            ext i; simp
          rw [this]; exact s.2⟩
        left_inv := fun v => by
          apply Subtype.ext; funext i; simp
        right_inv := fun s => by
          apply Subtype.ext; ext i; simp }
    have h1 : Ω.card = Fintype.card {v : Fin N → Bool // popcount v = m + 1} := by
      rw [Fintype.card_subtype]
    have h2 : Fintype.card {s : Finset (Fin N) // s.card = m + 1} =
        ((Finset.univ : Finset (Fin N)).powersetCard (m + 1)).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun s => ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
          invFun := fun s => ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [h1, Fintype.card_congr e1, h2, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  -- Map each `v ∈ Ω` injectively into `L ×ˢ Finset.univ` via Raney's Lemma
  have hΩ_le : Ω.card ≤ L.card * N := by
    let f : (Fin N → Bool) → (Fin N → Bool) × Fin N := fun v =>
      if h : popcount v = m + 1 then
        let k₀ := Classical.choose (exists_lukasiewicz_shift v h)
        (cyclicShift (Nat.succ_pos _) k₀ v, k₀)
      else (v, ⟨0, Nat.succ_pos _⟩)
    have hmaps : ∀ v ∈ Ω, f v ∈ L ×ˢ (Finset.univ : Finset (Fin N)) := by
      intro v hv
      have hpop : popcount v = m + 1 := (Finset.mem_filter.mp hv).2
      simp only [f, hpop, ↓reduceDIte, Finset.mem_product, Finset.mem_univ, and_true, L,
        Finset.mem_filter, true_and]
      exact Classical.choose_spec (exists_lukasiewicz_shift v hpop)
    have hfinj : Set.InjOn f (Ω : Set _) := by
      intro v₁ hv₁ v₂ hv₂ heq
      have hp1 : popcount v₁ = m + 1 := (Finset.mem_filter.mp hv₁).2
      have hp2 : popcount v₂ = m + 1 := (Finset.mem_filter.mp hv₂).2
      simp only [f, hp1, hp2, ↓reduceDIte, Prod.mk.injEq] at heq
      rcases heq with ⟨hsh, hk⟩
      rw [hk] at hsh
      exact cyclicShift_inj (Nat.succ_pos _) _ hsh
    have hle := Finset.card_le_card_of_injOn f hmaps hfinj
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  refine ⟨hvalid, ?_⟩
  rw [hcard_fam]
  calc Nat.choose N (m + 1)
      = Ω.card := hcard_Ω.symm
    _ ≤ L.card * N := hΩ_le
    _ = N * L.card := Nat.mul_comm _ _

private theorem succ_mul_choose_succ (n k : ℕ) :
    (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => exact Nat.choose_eq_zero_of_lt (show 1 < k + 1 + 1 by omega)
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_succ_succ (n + 1) (k + 1), Nat.mul_add, ih (k + 1)]
      have h1 : (k + 2) * Nat.choose (n + 1) (k + 1) =
          (k + 1) * Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 1) := by ring
      rw [h1, ih k, Nat.choose_succ_succ n k]
      ring

/-- Fuss–Catalan identity and trie count lower bound:
`Nat.choose (σ * (m + 1)) m ≤ (m + 1) * (validTrieFamily σ m).card`. -/
theorem trie_count_lower_bound (σ m : ℕ) :
    Nat.choose (σ * (m + 1)) m ≤ (m + 1) * (validTrieFamily σ m).card := by
  have hfc := (validTrieFamily_spec σ m).2
  have hid := succ_mul_choose_succ (σ * (m + 1)) m
  have hmul : (σ * (m + 1) + 1) * Nat.choose (σ * (m + 1)) m ≤
      (σ * (m + 1) + 1) * ((m + 1) * (validTrieFamily σ m).card) := by
    rw [← hid]
    calc (m + 1) * Nat.choose (σ * (m + 1) + 1) (m + 1)
        ≤ (m + 1) * ((σ * (m + 1) + 1) * (validTrieFamily σ m).card) :=
          Nat.mul_le_mul_left (m + 1) hfc
      _ = (σ * (m + 1) + 1) * ((m + 1) * (validTrieFamily σ m).card) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos _)

private def listBoolLeEquiv (B : ℕ) :
    { bs : List Bool // bs.length ≤ B } ≃ Σ k : Fin (B + 1), List.Vector Bool k.val where
  toFun x := ⟨⟨x.1.length, Nat.lt_succ_of_le x.2⟩, ⟨x.1, rfl⟩⟩
  invFun y := ⟨y.2.1, by rw [y.2.2]; exact Nat.le_of_lt_succ y.1.isLt⟩
  left_inv _ := rfl
  right_inv y := by
    rcases y with ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
    cases hl; rfl

private theorem card_sigma_vector_lt (B : ℕ) :
    Fintype.card (Σ k : Fin (B + 1), List.Vector Bool k.val) < 2 ^ (B + 1) := by
  rw [Fintype.card_sigma]
  have hvec : ∀ k : Fin (B + 1), Fintype.card (List.Vector Bool k.val) = 2 ^ k.val := fun k => by
    rw [card_vector, Fintype.card_bool]
  simp_rw [hvec]
  rw [Fin.sum_univ_eq_sum_range (fun k => 2 ^ k) (B + 1)]
  have hgeom : ∀ n : ℕ, ∑ k ∈ Finset.range n, 2 ^ k + 1 = 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.pow_succ]; omega
  have := hgeom (B + 1)
  omega

/-- **Worst-Case Space Lower Bound for Multiple Pattern Matching (`main.tex:349`)**:
For every alphabet size `σ ≥ 1`, edge count `m : ℕ`, bit budget `B : ℕ`, and any encoding
`enc : List (List (Fin σ)) → List Bool` that maps every `m`-edge dictionary to a bitstring of
length `≤ B` and uniquely determines `Cslib.Algorithms.Lean.AhoCorasick.occurrences D`,
the bit budget satisfies `trieLowerBound σ m ≤ (B : ℝ)`. -/
theorem trie_mpm_space_lower_bound {σ m B : ℕ} (hσ : 1 ≤ σ)
    (enc : List (List (Fin σ)) → List Bool)
    (hlen : ∀ D : List (List (Fin σ)), trieEdgeCount D = m → (enc D).length ≤ B)
    (hdet : ∀ D₁ D₂ : List (List (Fin σ)),
      trieEdgeCount D₁ = m → trieEdgeCount D₂ = m →
      enc D₁ = enc D₂ → ∀ T : List (Fin σ), occurrences D₁ T = occurrences D₂ T) :
    trieLowerBound σ m ≤ (B : ℝ) := by
  have hspec := validTrieFamily_spec σ m
  have hcnt := trie_count_lower_bound σ m
  have hcard_le : (validTrieFamily σ m).card < 2 ^ (B + 1) := by
    let f : { T // T ∈ validTrieFamily σ m } → Σ k : Fin (B + 1), List.Vector Bool k.val :=
      fun T => listBoolLeEquiv B
        ⟨enc (dictOfTrie T.1), hlen _ (trieEdgeCount_dictOfTrie (hspec.1 T.1 T.2))⟩
    have hfinj : Function.Injective f := by
      intro T₁ T₂ heq
      have hsub := (listBoolLeEquiv B).injective heq
      have henc : enc (dictOfTrie T₁.1) = enc (dictOfTrie T₂.1) := congrArg Subtype.val hsub
      have hv1 := hspec.1 T₁.1 T₁.2
      have hv2 := hspec.1 T₂.1 T₂.2
      have hocc := hdet _ _ (trieEdgeCount_dictOfTrie hv1) (trieEdgeCount_dictOfTrie hv2) henc
      apply Subtype.ext
      ext u
      by_cases hu : u = []
      · subst hu; exact ⟨fun _ => hv2.1, fun _ => hv1.1⟩
      · rw [mem_trie_iff_mem_occurrences_dictOfTrie hu,
          mem_trie_iff_mem_occurrences_dictOfTrie hu, hocc u]
    have h1 := Fintype.card_le_of_injective f hfinj
    rw [Fintype.card_coe] at h1
    exact lt_of_le_of_lt h1 (card_sigma_vector_lt B)
  have hm_le : m ≤ σ * (m + 1) := by nlinarith
  have hch_pos : (0 : ℝ) < (Nat.choose (σ * (m + 1)) m : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hm_le)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hineq : (Nat.choose (σ * (m + 1)) m : ℝ) ≤
      ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (B + 1) := by
    have hnat : Nat.choose (σ * (m + 1)) m ≤ (m + 1) * 2 ^ (B + 1) :=
      hcnt.trans (Nat.mul_le_mul_left (m + 1) hcard_le.le)
    exact_mod_cast hnat
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hch_pos hineq
  rw [Real.logb_mul hm1_pos.ne' (by positivity), Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  unfold trieLowerBound
  push_cast at hlog ⊢
  linarith

end Papers.arxiv_1811_01248
