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
public import CslibFrontier.Algorithms.Lean.Palindrome.Manacher
public import CslibFrontier.Algorithms.Lean.SuffixArray.Basic

import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Word-RAM String Subroutines: Kasai LCP and Manacher Radii

`Memory.Prog` implementations (with `Realizes .exact`, zero local work, linear `memoryCost`,
`ValidHistory`, and exact functional specs linked to `CslibFrontier`) of:

* `kasaiProg`: Kasai et al.'s (2001) linear-time LCP array and inverse-rank construction from
  a text and its suffix array (`≤ 14 * n` memory ops).
* `manacherProg`: Manacher's (1975) linear-time all-centers maximal palindromic radii algorithm
  (`≤ 15 * n + 1` memory ops).
-/

public section

namespace Papers.arxiv_1810_02099

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.Lean.SuffixArray
open Cslib.Algorithms.Lean.Palindrome
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ## `kasaiProg`: linear-time Kasai LCP array construction -/

/-- Arguments for `kasaiProg`: text of length `n` at `txtBase`, suffix array at `saBase`,
output inverse rank array at `rankBase`, and output LCP array at `lcpBase`. -/
structure KasaiArgs where
  /-- Length of the text and suffix array. -/
  n : ℕ
  /-- Base address of the text array `T[0..n)`. -/
  txtBase : ℕ
  /-- Base address of the suffix array `SA[0..n)`. -/
  saBase : ℕ
  /-- Base address of the output inverse-rank array `Rank[0..n)`. -/
  rankBase : ℕ
  /-- Base address of the output LCP array `LCP[0..n)`. -/
  lcpBase : ℕ

/-- Tuple encoding of `KasaiArgs` for `WordEncoding`. -/
@[expose] def KasaiArgs.equiv : KasaiArgs ≃ ℕ × ℕ × ℕ × ℕ × ℕ where
  toFun a := (a.n, a.txtBase, a.saBase, a.rankBase, a.lcpBase)
  invFun := fun (n, txtBase, saBase, rankBase, lcpBase) => ⟨n, txtBase, saBase, rankBase, lcpBase⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding KasaiArgs := .ofEquiv KasaiArgs.equiv

/-- Disjointness preconditions for `kasaiProg`. -/
structure KasaiDisj (a : KasaiArgs) : Prop where
  /-- Text and rank array do not overlap. -/
  txt_rank : a.txtBase + a.n ≤ a.rankBase ∨ a.rankBase + a.n ≤ a.txtBase
  /-- Text and LCP array do not overlap. -/
  txt_lcp : a.txtBase + a.n ≤ a.lcpBase ∨ a.lcpBase + a.n ≤ a.txtBase
  /-- Suffix array and rank array do not overlap. -/
  sa_rank : a.saBase + a.n ≤ a.rankBase ∨ a.rankBase + a.n ≤ a.saBase
  /-- Suffix array and LCP array do not overlap. -/
  sa_lcp : a.saBase + a.n ≤ a.lcpBase ∨ a.lcpBase + a.n ≤ a.saBase
  /-- Rank array and LCP array do not overlap. -/
  rank_lcp : a.rankBase + a.n ≤ a.lcpBase ∨ a.lcpBase + a.n ≤ a.rankBase

private def kasaiRankStep (d : KasaiArgs × ℕ) : Memory.Prog ℕ := do
  let pos ← Memory.read (d.1.saBase + d.2)
  Memory.write (d.1.rankBase + pos) d.2
  pure (d.2 + 1)

private def kasaiExtStep (d : (KasaiArgs × ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let a := d.1.1
  let i := d.1.2.1
  let j := d.1.2.2
  let h := d.2.1
  let _ ← Memory.read a.txtBase
  if i + h < a.n ∧ j + h < a.n then do
    let c1 ← Memory.read (a.txtBase + (i + h))
    let c2 ← Memory.read (a.txtBase + (j + h))
    if c1 = c2 then pure (h + 1, 1) else pure (h, 0)
  else
    pure (h, 0)

private def kasaiOuterStep (d : KasaiArgs × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let a := d.1
  let i := d.2.1
  let h := d.2.2
  let r ← Memory.read (a.rankBase + i)
  if r = 0 then do
    Memory.write a.lcpBase 0
    pure (i + 1, 0)
  else do
    let j ← Memory.read (a.saBase + (r - 1))
    let st ← boundedWhile (fun (_ : KasaiArgs × ℕ × ℕ) (p : ℕ × ℕ) => p.2 ≠ 0)
      kasaiExtStep (a, i, j) (a.n + 1) (h, 1)
    Memory.write (a.lcpBase + r) st.1
    if st.1 = 0 then pure (i + 1, 0) else pure (i + 1, st.1 - 1)

/-- Kasai's linear-time LCP array and inverse-rank construction on `Memory.Prog`. -/
def kasaiProg (a : KasaiArgs) : Memory.Prog Unit := do
  let _ ← iterate kasaiRankStep a a.n 0
  let _ ← iterate kasaiOuterStep a a.n (0, 0)
  pure ()

private theorem kasaiRankStep_realizes :
    Realizes .exact kasaiRankStep (WordEncoding.encode (α := KasaiArgs × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s =>
        Fits w (d.1.saBase + d.2) ∧ Fits w (d.1.rankBase + s.mem (d.1.saBase + d.2)) ∧
        Fits w (d.2 + 1)) (fun _ _ => 0) := by
  unfold kasaiRankStep
  realize
  · exact h.1
  · exact h.2.1
  · exact h.2.2

private theorem kasaiExtStep_realizes :
    Realizes .exact kasaiExtStep (WordEncoding.encode (α := (KasaiArgs × ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        let a := d.1.1; let i := d.1.2.1; let j := d.1.2.2; let h := d.2.1
        Fits w (i + h) ∧ Fits w (j + h) ∧ Fits w (a.txtBase + a.n) ∧ Fits w (h + 1))
      (fun _ _ => 0) := by
  unfold kasaiExtStep
  realize
  all_goals
    first
    | exact h.1
    | exact h.2.1
    | exact h.2.2.1.of_le (by omega)

private theorem getElem_eq_of_lt_lcpLen {u v : List ℕ} {k : ℕ} (hk : k < List.lcpLen u v) :
    u[k]'(lt_of_lt_of_le hk (List.lcpLen_le_length_left u v)) =
      v[k]'(lt_of_lt_of_le hk (List.lcpLen_le_length_right u v)) := by
  have h := (List.le_lcpLen_iff.mp (Nat.succ_le_of_lt hk)).2.2
  have := congrArg (fun l => l[k]?) h
  simp only [List.getElem?_take_of_lt (Nat.lt_succ_self k),
    List.getElem?_eq_getElem (lt_of_lt_of_le hk (List.lcpLen_le_length_left u v)),
    List.getElem?_eq_getElem (lt_of_lt_of_le hk (List.lcpLen_le_length_right u v)),
    Option.some.injEq] at this
  exact this

private theorem kasaiExtStep_state (d : (KasaiArgs × ℕ × ℕ) × (ℕ × ℕ)) (t : Memory.State) :
    (Memory.spec 0).clientState t (kasaiExtStep d) = t := by
  unfold kasaiExtStep
  rw [clientState_bind_read]; dsimp only
  split_ifs
  · rw [clientState_bind_read, clientState_bind_read]; split_ifs <;> rfl
  · rfl

private theorem kasaiExt_spec {a : KasaiArgs} {T : List ℕ} {s : Memory.State}
    (hTlen : T.length = a.n) (hTmem : ∀ k (hk : k < a.n), s.mem (a.txtBase + k) = T[k]'(by omega))
    {i j h : ℕ} (hi : i < a.n) (hj : j < a.n)
    (hh : h ≤ List.lcpLen (T.drop i) (T.drop j)) :
    let prog := boundedWhile (fun (_ : KasaiArgs × ℕ × ℕ) (p : ℕ × ℕ) => p.2 ≠ 0)
      kasaiExtStep (a, i, j) (a.n + 1) (h, 1)
    ((Memory.spec 0).clientResult s prog).1 = List.lcpLen (T.drop i) (T.drop j) ∧
    (Memory.spec 0).clientState s prog = s ∧
    memoryCost prog s ≤ 3 * (List.lcpLen (T.drop i) (T.drop j) - h + 1) := by
  set L := List.lcpLen (T.drop i) (T.drop j)
  have hL_le_i : L ≤ a.n - i := by
    have := List.lcpLen_le_length_left (T.drop i) (T.drop j)
    simp only [List.length_drop, hTlen] at this; exact this
  have hL_le_j : L ≤ a.n - j := by
    have := List.lcpLen_le_length_right (T.drop i) (T.drop j)
    simp only [List.length_drop, hTlen] at this; exact this
  have hstep_match : ∀ p : ℕ × ℕ, p.1 ≤ L →
      let r := (Memory.spec 0).clientResult s (kasaiExtStep ((a, i, j), p))
      (p.1 < L → r = (p.1 + 1, 1)) ∧ (p.1 = L → r = (L, 0)) := by
    intro p hp
    unfold kasaiExtStep; rw [clientResult_bind_read]; dsimp only
    constructor
    · intro hlt
      have h1 : i + p.1 < a.n := by omega
      have h2 : j + p.1 < a.n := by omega
      simp only [h1, h2, and_self, ↓reduceIte, clientResult_bind_read]
      rw [hTmem (i + p.1) h1, hTmem (j + p.1) h2]
      have heq := getElem_eq_of_lt_lcpLen (u := T.drop i) (v := T.drop j) hlt
      simp only [List.getElem_drop] at heq
      simp only [heq, ↓reduceIte, clientResult_pure]
    · intro heq
      rw [heq]
      by_cases hbd : i + L < a.n ∧ j + L < a.n
      · simp only [hbd.1, hbd.2, and_self, ↓reduceIte, clientResult_bind_read]
        rw [hTmem (i + L) hbd.1, hTmem (j + L) hbd.2]
        have hne : T[i + L]'(by omega) ≠ T[j + L]'(by omega) := by
          intro hchar
          have hge : L + 1 ≤ List.lcpLen (T.drop i) (T.drop j) := by
            rw [List.le_lcpLen_iff]
            refine ⟨by simp [hTlen]; omega, by simp [hTlen]; omega, ?_⟩
            apply List.ext_getElem (by simp [hTlen]; omega)
            intro k hk1 _
            simp only [List.getElem_take, List.getElem_drop]
            have hk_lt : k < L + 1 := by simp [hTlen] at hk1; omega
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk_lt) with hkl | rfl
            · have := getElem_eq_of_lt_lcpLen (u := T.drop i) (v := T.drop j) hkl
              simpa [List.getElem_drop] using this
            · exact hchar
          omega
        simp only [hne, ↓reduceIte, clientResult_pure]
      · simp only [hbd, ↓reduceIte, clientResult_pure]
  have hro := clientState_boundedWhile_eq_of
    (guard := fun (_ : KasaiArgs × ℕ × ℕ) (p : ℕ × ℕ) => p.2 ≠ 0)
    kasaiExtStep (a, i, j) (fun p t _ => kasaiExtStep_state ((a, i, j), p) t) (a.n + 1) (h, 1) s
  have hinv := boundedWhile_invariant_of
    (guard := fun (_ : KasaiArgs × ℕ × ℕ) (p : ℕ × ℕ) => p.2 ≠ 0)
    kasaiExtStep (a, i, j)
    (I := fun p t => t = s ∧ p.1 ≤ L ∧ (p.2 = 0 → p.1 = L))
    (fun p t ⟨ht, hp, _⟩ _ => by
      subst ht; refine ⟨kasaiExtStep_state _ t, ?_⟩
      rcases lt_or_eq_of_le hp with hlt | heq
      · rw [(hstep_match p hp).1 hlt]; exact ⟨by omega, fun h0 => by omega⟩
      · rw [(hstep_match p hp).2 heq]; exact ⟨le_rfl, fun _ => rfl⟩)
    (a.n + 1) (h, 1) s ⟨rfl, hh, fun h0 => by omega⟩
  have hstop := boundedWhile_stops_of_measure
    (guard := fun (_ : KasaiArgs × ℕ × ℕ) (p : ℕ × ℕ) => p.2 ≠ 0)
    kasaiExtStep (a, i, j)
    (I := fun p t => t = s ∧ p.1 ≤ L)
    (rank := fun p _ => if p.2 = 0 then 0 else L - p.1 + 1)
    (fun p _ _ hr => by
      by_cases h0 : p.2 = 0
      · exact not_not.mpr h0
      · simp [h0] at hr)
    (fun p t ⟨ht, hp⟩ hg => by
      subst ht; rw [kasaiExtStep_state]
      have h0 : ¬ (p.2 = 0) := hg
      rcases lt_or_eq_of_le hp with hlt | heq
      · rw [(hstep_match p hp).1 hlt]; refine ⟨⟨rfl, by omega⟩, ?_⟩
        simp only [one_ne_zero, ↓reduceIte, h0]; omega
      · rw [(hstep_match p hp).2 heq]; refine ⟨⟨rfl, le_rfl⟩, ?_⟩
        simp only [↓reduceIte, h0]; omega)
    (fuel := a.n + 1) (a := (h, 1)) (s := s) ⟨rfl, hh⟩ (by simp; omega)
  have hcost : memoryCost (boundedWhile (fun (_ : KasaiArgs × ℕ × ℕ) (p : ℕ × ℕ) => p.2 ≠ 0)
      kasaiExtStep (a, i, j) (a.n + 1) (h, 1)) s ≤ 3 * (L - h + 1) :=
    (memoryCost_boundedWhile_le_potential
      (guard := fun (_ : KasaiArgs × ℕ × ℕ) (p : ℕ × ℕ) => p.2 ≠ 0)
      kasaiExtStep (a, i, j)
      (I := fun p t => t = s ∧ p.1 ≤ L)
      (Φ := fun p _ => if p.2 = 0 then 0 else 3 * (L - p.1 + 1))
      (fun p t ⟨ht, hp⟩ hg => by
        subst ht
        have hc : memoryCost (kasaiExtStep ((a, i, j), p)) t ≤ 3 := by
          unfold kasaiExtStep
          exact memoryCost_read_bind_le fun _ _ => memoryCost_ite_le
            (memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
              memoryCost_ite_le (by simp) (by simp))
            (by simp)
        rw [kasaiExtStep_state]
        have h0 : ¬ (p.2 = 0) := hg
        rcases lt_or_eq_of_le hp with hlt | heq
        · rw [(hstep_match p hp).1 hlt]; refine ⟨⟨rfl, by omega⟩, ?_⟩
          simp only [one_ne_zero, ↓reduceIte, h0]; omega
        · rw [(hstep_match p hp).2 heq]; refine ⟨⟨rfl, le_rfl⟩, ?_⟩
          simp only [↓reduceIte, h0]; omega)
      (a.n + 1) (h, 1) s ⟨rfl, hh⟩).trans (by simp)
  exact ⟨hinv.2.2 (not_not.mp hstop), hro, hcost⟩

private theorem kasaiOuterStep_realizes :
    Realizes .exact kasaiOuterStep (WordEncoding.encode (α := KasaiArgs × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s =>
        let a := d.1; let i := d.2.1; let h := d.2.2
        i < a.n ∧ h ≤ a.n ∧
        Fits w (a.txtBase + a.n) ∧ Fits w (a.saBase + a.n) ∧
        Fits w (a.rankBase + a.n) ∧ Fits w (a.lcpBase + a.n) ∧
        Fits w (2 * a.n + 2) ∧
        s.mem (a.rankBase + i) < a.n ∧
        (0 < s.mem (a.rankBase + i) → s.mem (a.saBase + (s.mem (a.rankBase + i) - 1)) < a.n))
      (fun _ _ => 0) := by
  unfold kasaiOuterStep
  realize [kasaiExtStep_realizes]
  all_goals
    obtain ⟨hi, hh, hft, hfs, hfr, hfl, hfn, hrlt, hjlt⟩ := h
    try exact hfr.of_le (by omega)
    try exact hfs.of_le (by omega)
    try exact hfl.of_le (by omega)
    try omega
  · intro _
    have hj : s.mem (d.1.saBase + (s.mem (d.1.rankBase + d.2.1) - 1)) < d.1.n := hjlt (by omega)
    refine whileSafe_of_measure_pure _ _ _ w _
      (I := fun (p : ℕ × ℕ) t => t = s ∧ p.1 ≤ d.1.n)
      (rank := fun (p : ℕ × ℕ) _ => if p.2 = 0 then 0 else d.1.n - p.1 + 1)
      ?_ ?_ (fuel := d.1.n + 1) (a := (d.2.2, 1)) ⟨rfl, hh⟩ (by simp)
    · intro p _ _ hr
      by_cases h0 : p.2 = 0
      · exact not_not.mpr h0
      · simp [h0] at hr
    · intro p t ⟨ht, hp⟩ hg
      subst ht
      dsimp only
      refine ⟨⟨hfn.of_le (by omega), hfn.of_le (by omega), hft, hfn.of_le (by omega)⟩, ?_⟩
      rw [kasaiExtStep_state]
      unfold kasaiExtStep; rw [clientResult_bind_read]; dsimp only
      have h0 : ¬ (p.2 = 0) := hg
      by_cases hbd : d.2.1 + p.1 < d.1.n ∧
          t.mem (d.1.saBase + (t.mem (d.1.rankBase + d.2.1) - 1)) + p.1 < d.1.n
      · rw [ite_eq_left hbd, clientResult_bind_read, clientResult_bind_read]
        by_cases hc : t.mem (d.1.txtBase + (d.2.1 + p.1)) =
            t.mem (d.1.txtBase + (t.mem (d.1.saBase + (t.mem (d.1.rankBase + d.2.1) - 1)) + p.1))
        · rw [ite_eq_left hc, clientResult_pure]
          exact ⟨⟨rfl, by omega⟩, by simp only [one_ne_zero, ↓reduceIte, h0]; omega⟩
        · rw [ite_eq_right hc, clientResult_pure]
          exact ⟨⟨rfl, hp⟩, by simp only [↓reduceIte, h0]; omega⟩
      · rw [ite_eq_right hbd, clientResult_pure]
        exact ⟨⟨rfl, hp⟩, by simp only [↓reduceIte, h0]; omega⟩

private theorem kasai_rank_spec {a : KasaiArgs} {T sa : List ℕ} {s : Memory.State}
    (hdisj : KasaiDisj a) (hTlen : T.length = a.n) (hsa : IsSuffixArray T sa)
    (hsa_mem : ∀ r (hr : r < a.n),
      s.mem (a.saBase + r) = sa[r]'(by rw [hsa.length_eq, hTlen]; exact hr)) :
    let s1 := (Memory.spec 0).clientState s (iterate kasaiRankStep a a.n 0)
    (∀ r (hr : r < a.n), s1.mem (a.rankBase + sa[r]'(by rw [hsa.length_eq, hTlen]; exact hr)) = r) ∧
    (∀ i < a.n, s1.mem (a.rankBase + i) < a.n) ∧
    (∀ addr, (addr < a.rankBase ∨ a.rankBase + a.n ≤ addr) → s1.mem addr = s.mem addr) ∧
    s1.frontier = s.frontier := by
  have hsa_len : sa.length = a.n := by rw [hsa.length_eq, hTlen]
  have hinv := iterate_invariant_of kasaiRankStep a
    (fun rem (idx : ℕ) t => idx + rem = a.n ∧
      (∀ r (hr : r < idx) (hrn : r < a.n), t.mem (a.rankBase + sa[r]'(by omega)) = r) ∧
      (∀ addr, (addr < a.rankBase ∨ a.rankBase + a.n ≤ addr) → t.mem addr = s.mem addr) ∧
      t.frontier = s.frontier)
    (fun rem idx t ⟨hsum, hrk, hpres, hfr⟩ => by
      have hsa_t : t.mem (a.saBase + idx) = sa[idx]'(by omega) :=
        (hpres _ (by rcases hdisj.sa_rank with h | h <;> omega)).trans (hsa_mem idx (by omega))
      have hpos_lt : sa[idx]'(by omega) < a.n := by
        have := hsa.getElem_lt (r := idx) (by omega); omega
      unfold kasaiRankStep
      simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult, client_simps,
        hsa_t]
      refine ⟨by omega, fun r hr hrn => ?_, fun addr haddr => ?_, hfr⟩
      · rcases eq_or_ne r idx with rfl | hne
        · rw [Function.update_self]
        · have hne_sa : sa[r]'(by omega) ≠ sa[idx]'(by omega) := fun heq =>
            hne ((hsa.getElem_eq_getElem_iff (by omega) (by omega)).mp heq)
          rw [Function.update_of_ne (by omega)]
          exact hrk r (by omega) hrn
      · rw [Function.update_of_ne (by omega)]; exact hpres addr haddr)
    (n := a.n) (a := 0) (s := s)
    ⟨Nat.zero_add _, fun _ h _ => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, rfl⟩
  refine ⟨fun r hr => hinv.2.1 r (by omega) hr, fun i hi => ?_, hinv.2.2.1, hinv.2.2.2⟩
  obtain ⟨r, hr, hsar⟩ := hsa.exists_getElem_eq (i := i) (by omega)
  have hr' : r < a.n := by omega
  have := hinv.2.1 r (by omega) hr'
  rw [hsar] at this
  rw [this]; exact hr'

/-- Full functional specification and linear cost bound of `kasaiProg`: writes inverse ranks
to `a.rankBase[0..a.n)` and `lcpArray T sa` to `a.lcpBase[0..a.n)`, preserving memory outside
`rankBase` and `lcpBase`, in at most `14 * a.n` memory operations. -/
theorem kasaiProg_spec {a : KasaiArgs} {T sa : List ℕ} {s : Memory.State}
    (hdisj : KasaiDisj a) (hTlen : T.length = a.n) (hsa : IsSuffixArray T sa)
    (hTmem : ∀ k (hk : k < a.n), s.mem (a.txtBase + k) = T[k]'(by omega))
    (hsa_mem : ∀ r (hr : r < a.n),
      s.mem (a.saBase + r) = sa[r]'(by rw [hsa.length_eq, hTlen]; exact hr)) :
    let s' := (Memory.spec 0).clientState s (kasaiProg a)
    (∀ r (hr : r < a.n),
      s'.mem (a.rankBase + sa[r]'(by rw [hsa.length_eq, hTlen]; exact hr)) = r) ∧
    (∀ r (hr : r < a.n),
      s'.mem (a.lcpBase + r) =
        (lcpArray T sa)[r]'(by rw [length_lcpArray, hsa.length_eq, hTlen]; exact hr)) ∧
    (∀ addr, (addr < a.rankBase ∨ a.rankBase + a.n ≤ addr) →
      (addr < a.lcpBase ∨ a.lcpBase + a.n ≤ addr) → s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost (kasaiProg a) s ≤ 14 * a.n := by
  have hsa_len : sa.length = a.n := by rw [hsa.length_eq, hTlen]
  have hlcp_len : (lcpArray T sa).length = a.n := by rw [length_lcpArray, hsa_len]
  set s1 := (Memory.spec 0).clientState s (iterate kasaiRankStep a a.n 0)
  have ⟨hs1_rk, hs1_rk_lt, hs1_pres, hs1_fr⟩ := kasai_rank_spec hdisj hTlen hsa hsa_mem
  have hs1_T : ∀ k (hk : k < a.n), s1.mem (a.txtBase + k) = T[k]'(by omega) := fun k hk =>
    (hs1_pres _ (by rcases hdisj.txt_rank with h | h <;> omega)).trans (hTmem k hk)
  have hs1_sa : ∀ r (hr : r < a.n), s1.mem (a.saBase + r) = sa[r]'(by omega) := fun r hr =>
    (hs1_pres _ (by rcases hdisj.sa_rank with h | h <;> omega)).trans (hsa_mem r hr)
  have hs1_sa_rk : ∀ i (hi : i < a.n),
      sa[s1.mem (a.rankBase + i)]'(by rw [hsa_len]; exact hs1_rk_lt i hi) = i := by
    intro i hi
    obtain ⟨r, hr, hsar⟩ := hsa.exists_getElem_eq (i := i) (by omega)
    have h1 := hs1_rk r (by omega)
    rw [hsar] at h1
    have hcongr : sa[s1.mem (a.rankBase + i)]'(by rw [hsa_len]; exact hs1_rk_lt i hi) =
        sa[r]'hr := by congr 1
    exact hcongr.trans hsar
  -- Step lemma for `kasaiOuterStep`
  have houter_step : ∀ i h (t : Memory.State) (hi : i < a.n),
      (h ≤ (lcpArray T sa)[s1.mem (a.rankBase + i)]'(by rw [hlcp_len]; exact hs1_rk_lt i hi)) →
      (∀ addr, (addr < a.lcpBase ∨ a.lcpBase + a.n ≤ addr) → t.mem addr = s1.mem addr) →
      let r := s1.mem (a.rankBase + i)
      let L := (lcpArray T sa)[r]'(by rw [hlcp_len]; exact hs1_rk_lt i hi)
      (Memory.spec 0).clientResult t (kasaiOuterStep (a, (i, h))) = (i + 1, L - 1) ∧
      (Memory.spec 0).clientState t (kasaiOuterStep (a, (i, h))) =
        ⟨Function.update t.mem (a.lcpBase + r) L, t.frontier⟩ ∧
      memoryCost (kasaiOuterStep (a, (i, h))) t ≤ 6 + 3 * (L - h) := by
    intro i h t hi hh hpres
    set r := s1.mem (a.rankBase + i)
    have hr_lt : r < a.n := hs1_rk_lt i hi
    have hr_t : t.mem (a.rankBase + i) = r :=
      hpres _ (by rcases hdisj.rank_lcp with h' | h' <;> omega)
    have ht_T : ∀ k (hk : k < a.n), t.mem (a.txtBase + k) = T[k]'(by omega) := fun k hk =>
      (hpres _ (by rcases hdisj.txt_lcp with h' | h' <;> omega)).trans (hs1_T k hk)
    unfold kasaiOuterStep
    dsimp only
    by_cases hr0 : r = 0
    · have hL0 : (lcpArray T sa)[r]'(by omega) = 0 := by
        simpa [hr0] using getElem_lcpArray_zero T sa (by omega)
      refine ⟨?_, ?_, ?_⟩
      · rw [clientResult_bind_read, hr_t, ite_eq_left hr0, hL0]
        simp only [StateTransitionSpec.clientResult, client_simps, Nat.zero_sub]
      · rw [clientState_bind_read, hr_t, ite_eq_left hr0, hL0]
        change _ = Memory.State.mk (Function.update t.mem (a.lcpBase + r) 0) t.frontier
        rw [hr0]; simp only [StateTransitionSpec.clientState, client_simps, Nat.add_zero]
      · rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hr_t,
          ite_eq_left hr0, memoryCost_bind', memoryCost_write, clientState_write, memoryCost_pure]
        omega
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
      have hj_t : t.mem (a.saBase + (r - 1)) = sa[r - 1]'(by omega) :=
        (hpres _ (by rcases hdisj.sa_lcp with h' | h' <;> omega)).trans (hs1_sa (r - 1) (by omega))
      set j := sa[r - 1]'(by omega)
      have hj_lt : j < a.n := by have := hsa.getElem_lt (r := r - 1) (by omega); omega
      have hL_eq : (lcpArray T sa)[r]'(by omega) = List.lcpLen (T.drop i) (T.drop j) := by
        rw [getElem_lcpArray_of_pos T sa (by omega) hr_pos, hs1_sa_rk i hi, List.lcpLen_comm]
      have hext := kasaiExt_spec hTlen ht_T hi hj_lt (hL_eq ▸ hh)
      refine ⟨?_, ?_, ?_⟩
      · rw [clientResult_bind_read, hr_t, ite_eq_right hr0, clientResult_bind_read, hj_t,
          clientResult_bind, hext.1, hext.2.1, ← hL_eq, clientResult_bind_write]
        by_cases h0 : (lcpArray T sa)[r]'(by omega) = 0
        · rw [ite_eq_left h0, clientResult_pure, h0]
        · rw [ite_eq_right h0, clientResult_pure]
      · rw [clientState_bind_read, hr_t, ite_eq_right hr0, clientState_bind_read, hj_t,
          clientState_bind, hext.1, hext.2.1, ← hL_eq, clientState_bind, clientState_write]
        split_ifs <;> rfl
      · rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hr_t,
          ite_eq_right hr0, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          hj_t, memoryCost_bind', hext.1, hext.2.1, ← hL_eq, memoryCost_bind', memoryCost_write,
          clientState_write]
        have htail : memoryCost (if (lcpArray T sa)[r]'(by omega) = 0 then pure (i + 1, 0)
            else pure (i + 1, (lcpArray T sa)[r]'(by omega) - 1))
            ⟨Function.update t.mem (a.lcpBase + r) ((lcpArray T sa)[r]'(by omega)),
              t.frontier⟩ = 0 := by
          split_ifs <;> rfl
        rw [htail]
        rw [← hL_eq] at hext
        dsimp only [r] at hext
        omega
  -- Main invariant over `kasaiOuterStep`
  have houter_inv := iterate_invariant_of kasaiOuterStep a
    (fun rem (st : ℕ × ℕ) t => st.1 + rem = a.n ∧
      (∀ hi : st.1 < a.n,
        st.2 ≤ (lcpArray T sa)[s1.mem (a.rankBase + st.1)]'(by
          rw [hlcp_len]; exact hs1_rk_lt st.1 hi)) ∧
      (∀ i (hi : i < st.1) (hin : i < a.n),
        t.mem (a.lcpBase + s1.mem (a.rankBase + i)) =
          (lcpArray T sa)[s1.mem (a.rankBase + i)]'(by
            rw [hlcp_len]; exact hs1_rk_lt i hin)) ∧
      (∀ addr, (addr < a.lcpBase ∨ a.lcpBase + a.n ≤ addr) → t.mem addr = s1.mem addr) ∧
      t.frontier = s1.frontier)
    (fun rem st t ⟨hsum, hh_inv, hdone, hpres, hfr⟩ => by
      rcases st with ⟨i0, h0⟩
      dsimp only at hsum hh_inv hdone ⊢
      have hi : i0 < a.n := by omega
      have hst := houter_step i0 h0 t hi (hh_inv hi) hpres
      rw [hst.1, hst.2.1]
      refine ⟨by omega, fun hi1 => ?_, fun i hi' hin => ?_, fun addr haddr => ?_, hfr⟩
      · have hheight := hsa.getElem_lcpArray_sub_one_le
          (r := s1.mem (a.rankBase + i0)) (r' := s1.mem (a.rankBase + (i0 + 1)))
          (by rw [hsa_len]; exact hs1_rk_lt i0 hi)
          (by rw [hsa_len]; exact hs1_rk_lt (i0 + 1) hi1)
          (by rw [hs1_sa_rk i0 hi, hs1_sa_rk (i0 + 1) hi1])
        exact hheight
      · dsimp only
        rcases eq_or_ne i i0 with rfl | hne
        · rw [Function.update_self]
        · have hr_ne : s1.mem (a.rankBase + i) ≠ s1.mem (a.rankBase + i0) := fun heq => by
            have h1 := hs1_sa_rk i hin
            have h2 := hs1_sa_rk i0 hi
            have h3 : sa[s1.mem (a.rankBase + i)]'(by rw [hsa_len]; exact hs1_rk_lt i hin) =
                sa[s1.mem (a.rankBase + i0)]'(by rw [hsa_len]; exact hs1_rk_lt i0 hi) := by
              congr 1
            omega
          rw [Function.update_of_ne (by omega)]
          exact hdone i (by omega) hin
      · have hr_lt : s1.mem (a.rankBase + i0) < a.n := hs1_rk_lt i0 hi
        dsimp only
        rw [Function.update_of_ne (by omega)]; exact hpres addr haddr)
    (n := a.n) (a := (0, 0)) (s := s1)
    ⟨Nat.zero_add _, fun _ => Nat.zero_le _, fun _ h _ => absurd h (Nat.not_lt_zero _),
      fun _ _ => rfl, rfl⟩
  -- Amortized cost of `kasaiOuterStep`
  have houter_cost : memoryCost (iterate kasaiOuterStep a a.n (0, 0)) s1 ≤ 12 * a.n := by
    have hpot := memoryCost_iterate_le_potential kasaiOuterStep a
      (I := fun rem (st : ℕ × ℕ) t => st.1 + rem = a.n ∧
        (∀ hi : st.1 < a.n,
          st.2 ≤ (lcpArray T sa)[s1.mem (a.rankBase + st.1)]'(by
            rw [hlcp_len]; exact hs1_rk_lt st.1 hi)) ∧
        (∀ addr, (addr < a.lcpBase ∨ a.lcpBase + a.n ≤ addr) → t.mem addr = s1.mem addr))
      (Φ := fun st _ => 3 * (a.n - st.2)) (c := 9)
      (fun rem st t ⟨hsum, hh_inv, hpres⟩ => by
        rcases st with ⟨i0, h0⟩
        dsimp only at hsum hh_inv ⊢
        have hi : i0 < a.n := by omega
        have hst := houter_step i0 h0 t hi (hh_inv hi) hpres
        set r := s1.mem (a.rankBase + i0)
        have hr_lt : r < a.n := hs1_rk_lt i0 hi
        set L := (lcpArray T sa)[r]'(by rw [hlcp_len]; exact hr_lt)
        have hL_le : L ≤ a.n := by
          by_cases hr0 : r = 0
          · have : L = 0 := by simpa [L, hr0] using getElem_lcpArray_zero T sa (by omega)
            omega
          · have h1 := getElem_lcpArray_of_pos T sa (r := r) (by omega) (Nat.pos_of_ne_zero hr0)
            have h2 := List.lcpLen_le_length_left (T.drop (sa[r - 1]'(by omega)))
              (T.drop (sa[r]'(by omega)))
            simp only [List.length_drop, hTlen] at h2
            dsimp only [L]; rw [h1]; omega
        rw [hst.1, hst.2.1]
        refine ⟨⟨by omega, fun hi1 => ?_, fun addr haddr => ?_⟩, ?_⟩
        · have hheight := hsa.getElem_lcpArray_sub_one_le
            (r := s1.mem (a.rankBase + i0)) (r' := s1.mem (a.rankBase + (i0 + 1)))
            (by rw [hsa_len]; exact hs1_rk_lt i0 hi)
            (by rw [hsa_len]; exact hs1_rk_lt (i0 + 1) hi1)
            (by rw [hs1_sa_rk i0 hi, hs1_sa_rk (i0 + 1) hi1])
          exact hheight
        · dsimp only
          rw [Function.update_of_ne (by omega)]; exact hpres addr haddr
        · have hh_le : h0 ≤ L := hh_inv hi
          have hcost := hst.2.2
          dsimp only [L, r] at hL_le hh_le hcost ⊢; omega)
      a.n (0, 0) s1 ⟨Nat.zero_add _, fun _ => Nat.zero_le _, fun _ _ => rfl⟩
    dsimp only at hpot
    omega
  have hrank_cost : memoryCost (iterate kasaiRankStep a a.n 0) s ≤ 2 * a.n :=
    memoryCost_iterate_le_of kasaiRankStep 2 a (fun _ _ => by
      unfold kasaiRankStep
      exact memoryCost_read_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ =>
        (memoryCost_pure _ _).le) a.n 0 s
  dsimp only
  unfold kasaiProg
  rw [clientState_bind, clientState_bind, clientState_pure]
  refine ⟨fun r hr => ?_, fun r hr => ?_, fun addr h1 h2 => ?_,
    houter_inv.2.2.2.2.trans hs1_fr, ?_⟩
  · have hpos_lt : sa[r]'(by omega) < a.n := by
      have := hsa.getElem_lt (r := r) (by omega); omega
    exact (houter_inv.2.2.2.1 _
      (by rcases hdisj.rank_lcp with h | h <;> omega)).trans (hs1_rk r hr)
  · set i := sa[r]'(by omega)
    have hi : i < a.n := by have := hsa.getElem_lt (r := r) (by omega); omega
    have hdone := houter_inv.2.2.1 i (by have := houter_inv.1; omega) hi
    have hrk : s1.mem (a.rankBase + i) = r := hs1_rk r hr
    simpa only [hrk] using hdone
  · exact (houter_inv.2.2.2.1 addr h2).trans (hs1_pres addr h1)
  · rw [memoryCost_bind', memoryCost_bind', memoryCost_pure]
    dsimp only [s1] at houter_cost
    omega

/-- Exact Word-RAM realization of `kasaiProg` with zero local work. -/
theorem kasaiProg_realizes :
    Realizes .exact kasaiProg (WordEncoding.encode (α := KasaiArgs))
      (WordEncoding.encode (α := Unit))
      (fun w a s =>
        KasaiDisj a ∧
        (∃ (T sa : List ℕ) (hT : T.length = a.n) (hsa : IsSuffixArray T sa),
          (∀ k (hk : k < a.n), s.mem (a.txtBase + k) = T[k]'(by omega)) ∧
          (∀ r (hr : r < a.n),
            s.mem (a.saBase + r) = sa[r]'(by rw [hsa.length_eq, hT]; exact hr))) ∧
        Fits w (a.txtBase + a.n) ∧ Fits w (a.saBase + a.n) ∧
        Fits w (a.rankBase + a.n) ∧ Fits w (a.lcpBase + a.n) ∧
        Fits w (2 * a.n + 2))
      (fun _ _ => 0) := by
  unfold kasaiProg
  realize [kasaiRankStep_realizes, kasaiOuterStep_realizes]
  · obtain ⟨hdisj, ⟨T, sa, hTlen, hsa, hTmem, hsa_mem⟩, hft, hfs, hfr, hfl, _⟩ := h
    have hsa_len : sa.length = d.n := by rw [hsa.length_eq, hTlen]
    refine iterationSafe_of_stepInv _ _ w _
      (fun rem (idx : ℕ) t => idx + rem = d.n ∧
        (∀ addr, (addr < d.rankBase ∨ d.rankBase + d.n ≤ addr) → t.mem addr = s.mem addr))
      ?_ ⟨Nat.zero_add _, fun _ _ => rfl⟩
    intro rem idx t ⟨hsum, hpres⟩
    have hsa_t : t.mem (d.saBase + idx) = sa[idx]'(by omega) :=
      (hpres _ (by rcases hdisj.sa_rank with h | h <;> omega)).trans (hsa_mem idx (by omega))
    have hpos_lt : sa[idx]'(by omega) < d.n := by
      have := hsa.getElem_lt (r := idx) (by omega); omega
    dsimp only
    refine ⟨⟨hfs.of_le (by omega), hfr.of_le (by omega), hfs.of_le (by omega)⟩, ?_⟩
    unfold kasaiRankStep
    simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult, client_simps,
      hsa_t]
    exact ⟨by omega, fun addr haddr => by
      rw [Function.update_of_ne (by omega)]; exact hpres addr haddr⟩
  · obtain ⟨hdisj, ⟨T, sa, hTlen, hsa, hTmem, hsa_mem⟩, hft, hfs, hfr, hfl, hfn⟩ := h
    have hsa_len : sa.length = d.n := by rw [hsa.length_eq, hTlen]
    set s1 := (Memory.spec 0).clientState s (iterate kasaiRankStep d d.n 0)
    have ⟨hs1_rk, hs1_rk_lt, hs1_pres, _⟩ := kasai_rank_spec hdisj hTlen hsa hsa_mem
    have hs1_sa : ∀ r (hr : r < d.n), s1.mem (d.saBase + r) = sa[r]'(by omega) := fun r hr =>
      (hs1_pres _ (by rcases hdisj.sa_rank with h | h <;> omega)).trans (hsa_mem r hr)
    refine iterationSafe_of_stepInv _ _ w _
      (fun rem (st : ℕ × ℕ) t => st.1 + rem = d.n ∧ st.2 ≤ d.n ∧
        (∀ addr, (addr < d.lcpBase ∨ d.lcpBase + d.n ≤ addr) → t.mem addr = s1.mem addr))
      ?_ ⟨Nat.zero_add _, Nat.zero_le _, fun _ _ => rfl⟩
    intro rem st t ⟨hsum, hh_le, hpres⟩
    have hr_t : t.mem (d.rankBase + st.1) = s1.mem (d.rankBase + st.1) :=
      hpres _ (by rcases hdisj.rank_lcp with h | h <;> omega)
    have hr_lt : t.mem (d.rankBase + st.1) < d.n := hr_t.symm ▸ hs1_rk_lt st.1 (by omega)
    have hj_lt : 0 < t.mem (d.rankBase + st.1) →
        t.mem (d.saBase + (t.mem (d.rankBase + st.1) - 1)) < d.n := fun hrpos => by
      rw [hpres _ (by rcases hdisj.sa_lcp with h | h <;> omega), hs1_sa _ (by omega)]
      have := hsa.getElem_lt (r := t.mem (d.rankBase + st.1) - 1) (by omega); omega
    dsimp only
    refine ⟨⟨by omega, hh_le, hft, hfs, hfr, hfl, hfn, hr_lt, hj_lt⟩, ?_⟩
    unfold kasaiOuterStep; dsimp only
    rw [clientResult_bind_read, clientState_bind_read]
    split_ifs with hr0
    · simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult, client_simps]
      exact ⟨by omega, Nat.zero_le _, fun addr haddr => by
        rw [Function.update_of_ne (by omega)]; exact hpres addr haddr⟩
    · rw [clientResult_bind_read, clientState_bind_read, clientResult_bind, clientState_bind]
      have hro := clientState_boundedWhile_eq_of
        (guard := fun (_ : KasaiArgs × ℕ × ℕ) (p : ℕ × ℕ) => p.2 ≠ 0)
        kasaiExtStep (d, st.1, t.mem (d.saBase + (t.mem (d.rankBase + st.1) - 1)))
        (fun p u _ => kasaiExtStep_state _ u) (d.n + 1) (st.2, 1) t
      have hle_ext : ((Memory.spec 0).clientResult t
          (boundedWhile (fun (_ : KasaiArgs × ℕ × ℕ) (p : ℕ × ℕ) => p.2 ≠ 0) kasaiExtStep
            (d, st.1, t.mem (d.saBase + (t.mem (d.rankBase + st.1) - 1))) (d.n + 1) (st.2, 1))).1 ≤
          d.n :=
        boundedWhile_invariant_of
          (guard := fun (_ : KasaiArgs × ℕ × ℕ) (p : ℕ × ℕ) => p.2 ≠ 0)
          kasaiExtStep _ (I := fun p _ => p.1 ≤ d.n)
          (fun p u hp _ => by
            unfold kasaiExtStep; rw [clientResult_bind_read]; dsimp only
            split_ifs
            · rw [clientResult_bind_read, clientResult_bind_read]
              split_ifs <;> simp only [clientResult_pure] <;> omega
            · simp only [clientResult_pure]; exact hp)
          (d.n + 1) (st.2, 1) t hh_le
      rw [hro, clientResult_bind_write, clientState_bind_write]
      split_ifs <;>
        (rw [clientResult_pure, clientState_pure];
          exact ⟨by omega, by omega, fun addr haddr => by
            dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres addr haddr⟩)

/-- Admissibility of `kasaiProg`. -/
theorem validHistory_kasaiProg {w : ℕ} {a : KasaiArgs} {T sa : List ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hdisj : KasaiDisj a) (hTlen : T.length = a.n)
    (hsa : IsSuffixArray T sa)
    (hsa_mem : ∀ r (hr : r < a.n),
      s.mem (a.saBase + r) = sa[r]'(by rw [hsa.length_eq, hTlen]; exact hr))
    (htxt : a.txtBase + a.n ≤ s.frontier) (hsa_fr : a.saBase + a.n ≤ s.frontier)
    (hrk_fr : a.rankBase + a.n ≤ s.frontier) (hlcp_fr : a.lcpBase + a.n ≤ s.frontier) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (kasaiProg a)) := by
  have hsa_len : sa.length = a.n := by rw [hsa.length_eq, hTlen]
  unfold kasaiProg
  have h1 : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (iterate kasaiRankStep a a.n 0)) := by
    have haux : ∀ m idx (t : Memory.State), idx + m = a.n → Memory.WellFormed w t →
        t.frontier = s.frontier →
        (∀ addr, (addr < a.rankBase ∨ a.rankBase + a.n ≤ addr) → t.mem addr = s.mem addr) →
        (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (iterate kasaiRankStep a m idx)) := by
      intro m
      induction m with
      | zero => intro _ _ _ _ _ _; exact validHistory_pure _ _ _
      | succ m ih =>
        intro idx t hsum hwft hfrt hpres
        have hsa_t : t.mem (a.saBase + idx) = sa[idx]'(by omega) :=
          (hpres _ (by rcases hdisj.sa_rank with h | h <;> omega)).trans (hsa_mem idx (by omega))
        have hpos_lt : sa[idx]'(by omega) < a.n := by
          have := hsa.getElem_lt (r := idx) (by omega); omega
        have hv : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (kasaiRankStep (a, idx))) := by
          unfold kasaiRankStep; dsimp only
          refine validHistory_read_bind (by omega) ?_
          rw [hsa_t]
          exact validHistory_write_bind (by omega) (hwft.frontier_fits.of_le (by omega))
            (validHistory_pure _ _ _)
        refine validHistory_bind_step hv ?_
        have hwft' := wellFormed_clientState hwft hv
        unfold kasaiRankStep at hwft' ⊢
        simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult, client_simps,
          hsa_t] at hwft' ⊢
        exact ih (idx + 1) _ (by omega) hwft' hfrt fun addr haddr => by
          dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres addr haddr
    exact haux a.n 0 s (Nat.zero_add _) hwf rfl fun _ _ => rfl
  refine validHistory_bind_step h1 ?_
  set s1 := (Memory.spec 0).clientState s (iterate kasaiRankStep a a.n 0)
  have hwf1 : Memory.WellFormed w s1 := wellFormed_clientState hwf h1
  have ⟨_, hs1_rk_lt, hs1_pres, hs1_fr⟩ := kasai_rank_spec hdisj hTlen hsa hsa_mem
  have hs1_sa : ∀ r (hr : r < a.n), s1.mem (a.saBase + r) = sa[r]'(by omega) := fun r hr =>
    (hs1_pres _ (by rcases hdisj.sa_rank with h | h <;> omega)).trans (hsa_mem r hr)
  have h2 : (Memory.spec w).ValidHistory s1
      ((Memory.spec w).clientHistory s1 (iterate kasaiOuterStep a a.n (0, 0))) := by
    have haux : ∀ m (st : ℕ × ℕ) (t : Memory.State), st.1 + m = a.n → st.2 ≤ a.n →
        Memory.WellFormed w t → t.frontier = s.frontier →
        (∀ addr, (addr < a.lcpBase ∨ a.lcpBase + a.n ≤ addr) → t.mem addr = s1.mem addr) →
        (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (iterate kasaiOuterStep a m st)) := by
      intro m
      induction m with
      | zero => intro _ _ _ _ _ _ _; exact validHistory_pure _ _ _
      | succ m ih =>
        intro st t hsum hh_le hwft hfrt hpres
        have hr_t : t.mem (a.rankBase + st.1) = s1.mem (a.rankBase + st.1) :=
          hpres _ (by rcases hdisj.rank_lcp with h | h <;> omega)
        have hr_lt : t.mem (a.rankBase + st.1) < a.n := hr_t.symm ▸ hs1_rk_lt st.1 (by omega)
        have hstep_v : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (kasaiOuterStep (a, st))) := by
          unfold kasaiOuterStep; dsimp only
          refine validHistory_read_bind (by omega) ?_
          refine validHistory_ite
            (fun _ => validHistory_write_bind (by omega) (fits_zero w) (validHistory_pure _ _ _))
            fun hr0 => ?_
          refine validHistory_read_bind (by omega) ?_
          have hext_v : (Memory.spec w).ValidHistory t
              ((Memory.spec w).clientHistory t
                (boundedWhile (fun (_ : KasaiArgs × ℕ × ℕ) (p : ℕ × ℕ) => p.2 ≠ 0) kasaiExtStep
                  (a, st.1, t.mem (a.saBase + (t.mem (a.rankBase + st.1) - 1))) (a.n + 1)
                  (st.2, 1))) := by
            refine validHistory_boundedWhile_inv
              (Inv := fun u => a.txtBase + a.n ≤ u.frontier) _ _ _
              (fun p u hu _ => by
                unfold kasaiExtStep; dsimp only
                refine validHistory_read_bind (by omega) ?_
                exact validHistory_ite
                  (fun hbd => validHistory_read_bind (by omega)
                    (validHistory_read_bind (by omega) (validHistory_ite
                      (fun _ => validHistory_pure _ _ _) (fun _ => validHistory_pure _ _ _))))
                  (fun _ => validHistory_pure _ _ _))
              (a.n + 1) (st.2, 1) (by omega)
          refine validHistory_bind_step hext_v ?_
          have hro := clientState_boundedWhile_eq_of
            (guard := fun (_ : KasaiArgs × ℕ × ℕ) (p : ℕ × ℕ) => p.2 ≠ 0)
            kasaiExtStep (a, st.1, t.mem (a.saBase + (t.mem (a.rankBase + st.1) - 1)))
            (fun p u _ => kasaiExtStep_state _ u) (a.n + 1) (st.2, 1) t
          have hle_ext : ((Memory.spec 0).clientResult t
              (boundedWhile (fun (_ : KasaiArgs × ℕ × ℕ) (p : ℕ × ℕ) => p.2 ≠ 0) kasaiExtStep
                (a, st.1, t.mem (a.saBase + (t.mem (a.rankBase + st.1) - 1))) (a.n + 1)
                (st.2, 1))).1 ≤ a.n :=
            boundedWhile_invariant_of
              (guard := fun (_ : KasaiArgs × ℕ × ℕ) (p : ℕ × ℕ) => p.2 ≠ 0)
              kasaiExtStep _ (I := fun p _ => p.1 ≤ a.n)
              (fun p u hp _ => by
                unfold kasaiExtStep; rw [clientResult_bind_read]; dsimp only
                split_ifs
                · rw [clientResult_bind_read, clientResult_bind_read]
                  split_ifs <;> simp only [clientResult_pure] <;> omega
                · simp only [clientResult_pure]; exact hp)
              (a.n + 1) (st.2, 1) t hh_le
          rw [hro]
          refine validHistory_write_bind (by omega) (hwft.frontier_fits.of_le (by omega)) ?_
          exact validHistory_ite (fun _ => validHistory_pure _ _ _)
            (fun _ => validHistory_pure _ _ _)
        refine validHistory_bind_step hstep_v ?_
        have hwft' := wellFormed_clientState hwft hstep_v
        unfold kasaiOuterStep at hwft' ⊢; dsimp only at hwft' ⊢
        rw [clientState_bind_read] at hwft' ⊢
        rw [clientResult_bind_read]
        split_ifs at hwft' ⊢ with hr0
        · rw [clientState_bind_write, clientState_pure] at hwft' ⊢
          rw [clientResult_bind_write, clientResult_pure]
          exact ih _ _ (by omega) (Nat.zero_le _) hwft' hfrt fun addr haddr => by
            dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres addr haddr
        · rw [clientState_bind_read, clientState_bind] at hwft' ⊢
          rw [clientResult_bind_read, clientResult_bind]
          have hro := clientState_boundedWhile_eq_of
            (guard := fun (_ : KasaiArgs × ℕ × ℕ) (p : ℕ × ℕ) => p.2 ≠ 0)
            kasaiExtStep (a, st.1, t.mem (a.saBase + (t.mem (a.rankBase + st.1) - 1)))
            (fun p u _ => kasaiExtStep_state _ u) (a.n + 1) (st.2, 1) t
          have hle_ext : ((Memory.spec 0).clientResult t
              (boundedWhile (fun (_ : KasaiArgs × ℕ × ℕ) (p : ℕ × ℕ) => p.2 ≠ 0) kasaiExtStep
                (a, st.1, t.mem (a.saBase + (t.mem (a.rankBase + st.1) - 1))) (a.n + 1)
                (st.2, 1))).1 ≤ a.n :=
            boundedWhile_invariant_of
              (guard := fun (_ : KasaiArgs × ℕ × ℕ) (p : ℕ × ℕ) => p.2 ≠ 0)
              kasaiExtStep _ (I := fun p _ => p.1 ≤ a.n)
              (fun p u hp _ => by
                unfold kasaiExtStep; rw [clientResult_bind_read]; dsimp only
                split_ifs
                · rw [clientResult_bind_read, clientResult_bind_read]
                  split_ifs <;> simp only [clientResult_pure] <;> omega
                · simp only [clientResult_pure]; exact hp)
              (a.n + 1) (st.2, 1) t hh_le
          rw [hro, clientState_bind_write] at hwft' ⊢
          rw [clientResult_bind_write]
          split_ifs at hwft' ⊢ <;>
            (rw [clientState_pure] at hwft' ⊢; rw [clientResult_pure];
              exact ih _ _ (by omega) (by omega) hwft' hfrt fun addr haddr => by
                dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres addr haddr)
    exact haux a.n (0, 0) s1 (Nat.zero_add _) (Nat.zero_le _) hwf1 hs1_fr fun _ _ => rfl
  exact validHistory_bind_step h2 (validHistory_pure _ _ _)

/-! ## `manacherProg`: linear-time Manacher all-centers maximal palindromic radii -/

/-- Arguments for `manacherProg`: text of length `n` at `txtBase` and output radii array of
length `2 * n + 1` at `radBase`. -/
structure ManacherArgs where
  /-- Length of the input string. -/
  n : ℕ
  /-- Base address of the input string `T[0..n)`. -/
  txtBase : ℕ
  /-- Base address of the output radii array `rad[0..2 * n]`. -/
  radBase : ℕ

/-- Tuple encoding of `ManacherArgs` for `WordEncoding`. -/
@[expose] def ManacherArgs.equiv : ManacherArgs ≃ ℕ × ℕ × ℕ where
  toFun a := (a.n, a.txtBase, a.radBase)
  invFun := fun (n, txtBase, radBase) => ⟨n, txtBase, radBase⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding ManacherArgs := .ofEquiv ManacherArgs.equiv

private def manacherExtStep (d : ManacherArgs × (ℕ × ℕ × ℕ)) : Memory.Prog (ℕ × ℕ × ℕ) := do
  let a := d.1
  let l := d.2.1
  let r := d.2.2.1
  let _ ← Memory.read a.radBase
  if 0 < l ∧ r < a.n then do
    let c1 ← Memory.read (a.txtBase + (l - 1))
    let c2 ← Memory.read (a.txtBase + r)
    if c1 = c2 then pure (l - 1, r + 1, 1) else pure (l, r, 0)
  else
    pure (l, r, 0)

private def manacherStep (d : ManacherArgs × (ℕ × ℕ × ℕ)) : Memory.Prog (ℕ × ℕ × ℕ) := do
  let a := d.1
  let c := d.2.1
  let C := d.2.2.1
  let R := d.2.2.2
  let halfUp := (c + 1) / 2
  let halfDn := c / 2
  if halfUp < R then do
    let b := R - halfUp
    let m ← Memory.read (a.radBase + (2 * C - c))
    if m < b then do
      Memory.write (a.radBase + c) m
      pure (c + 1, C, R)
    else do
      let st ← boundedWhile (fun (_ : ManacherArgs) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0)
        manacherExtStep a (a.n + 1) (halfDn - b, halfUp + b, 1)
      Memory.write (a.radBase + c) (st.2.1 - halfUp)
      pure (c + 1, c, st.2.1)
  else do
    let st ← boundedWhile (fun (_ : ManacherArgs) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0)
      manacherExtStep a (a.n + 1) (halfDn, halfUp, 1)
    Memory.write (a.radBase + c) (st.2.1 - halfUp)
    pure (c + 1, c, st.2.1)

/-- Manacher's linear-time algorithm on `Memory.Prog`: computes all `2 * a.n + 1` maximal
palindromic radii `radius T c` into `a.radBase[0..2 * a.n]` in `≤ 15 * a.n + 1` memory ops. -/
def manacherProg (a : ManacherArgs) : Memory.Prog Unit := do
  Memory.write a.radBase 0
  let _ ← iterate manacherStep a (2 * a.n) (1, 0, 0)
  pure ()

private theorem manacherExtStep_realizes :
    Realizes .exact manacherExtStep (WordEncoding.encode (α := ManacherArgs × (ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ × ℕ))
      (fun w d _ =>
        d.2.1 ≤ d.1.n ∧ d.2.2.1 ≤ d.1.n ∧
        Fits w (d.1.txtBase + d.1.n) ∧ Fits w (d.1.radBase + 2 * d.1.n + 1))
      (fun _ _ => 0) := by
  unfold manacherExtStep
  realize
  all_goals
    obtain ⟨hl, hr, hft, hfr⟩ := h
    first
    | exact hft.of_le (by omega)
    | omega

private theorem manacherExtStep_state (a : ManacherArgs) (p : ℕ × ℕ × ℕ) (t : Memory.State) :
    (Memory.spec 0).clientState t (manacherExtStep (a, p)) = t := by
  unfold manacherExtStep
  rw [clientState_bind_read]; dsimp only
  split_ifs
  · rw [clientState_bind_read, clientState_bind_read]; split_ifs <;> rfl
  · rfl

private theorem manacherExt_spec {a : ManacherArgs} {T : List ℕ} {s : Memory.State}
    (hTlen : T.length = a.n) (hTmem : ∀ k (hk : k < a.n), s.mem (a.txtBase + k) = T[k]'(by omega))
    {l r : ℕ} (hl : l ≤ a.n) (hr : r ≤ a.n) :
    let prog := boundedWhile (fun (_ : ManacherArgs) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0)
      manacherExtStep a (a.n + 1) (l, r, 1)
    ((Memory.spec 0).clientResult s prog).2.1 = r + extend T.toArray l r ∧
    (Memory.spec 0).clientState s prog = s ∧
    memoryCost prog s ≤ 3 * (extend T.toArray l r + 1) := by
  have hro := clientState_boundedWhile_eq_of
    (guard := fun (_ : ManacherArgs) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0)
    manacherExtStep a (fun p t _ => manacherExtStep_state a p t) (a.n + 1) (l, r, 1) s
  have hstep : ∀ (p : ℕ × ℕ × ℕ), p.1 ≤ a.n → p.2.1 ≤ a.n →
      let q := (Memory.spec 0).clientResult s (manacherExtStep (a, p))
      (extend T.toArray p.1 p.2.1 = 0 → q = (p.1, p.2.1, 0)) ∧
      (0 < extend T.toArray p.1 p.2.1 →
        0 < p.1 ∧ p.2.1 < a.n ∧ q = (p.1 - 1, p.2.1 + 1, 1) ∧
        extend T.toArray (p.1 - 1) (p.2.1 + 1) + 1 = extend T.toArray p.1 p.2.1) := by
    intro p hp1 hp2
    unfold manacherExtStep; rw [clientResult_bind_read]; dsimp only
    cases hpl : p.1 with
    | zero =>
      simp only [extend, lt_self_iff_false, false_and, ↓reduceIte]
      rw [clientResult_pure]
      exact ⟨fun _ => rfl, fun h => by omega⟩
    | succ l' =>
      by_cases hbd : p.2.1 < a.n
      · have hbd' : p.2.1 < T.toArray.size ∧ l' < T.toArray.size := by simp [hTlen]; omega
        simp only [Nat.succ_pos, hbd, and_self, ↓reduceIte, clientResult_bind_read,
          Nat.add_sub_cancel, hTmem l' (by omega), hTmem p.2.1 hbd]
        simp only [extend, hbd', and_self, ↓reduceDIte]
        have heq_arr : (T.toArray[l']'hbd'.2 = T.toArray[p.2.1]'hbd'.1) ↔
            (T[l']'(by omega) = T[p.2.1]'(by omega)) := Iff.rfl
        by_cases heq : T[l']'(by omega) = T[p.2.1]'(by omega)
        · have heq' : T.toArray[l']'hbd'.2 = T.toArray[p.2.1]'hbd'.1 := heq_arr.mpr heq
          simp only [heq, heq', ↓reduceIte]
          rw [clientResult_pure]
          exact ⟨fun h => by omega, fun _ => ⟨trivial, trivial, rfl, trivial⟩⟩
        · have heq' : ¬ T.toArray[l']'hbd'.2 = T.toArray[p.2.1]'hbd'.1 := heq_arr.not.mpr heq
          simp only [heq, heq', ↓reduceIte]
          rw [clientResult_pure]
          exact ⟨fun _ => rfl, fun h => by omega⟩
      · have hbd' : ¬ (p.2.1 < T.toArray.size ∧ l' < T.toArray.size) := by simp [hTlen]; omega
        simp only [hbd, and_false, ↓reduceIte, extend, hbd', ↓reduceDIte]
        rw [clientResult_pure]
        exact ⟨fun _ => rfl, fun h => by omega⟩
  have hinv := boundedWhile_invariant_of
    (guard := fun (_ : ManacherArgs) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0)
    manacherExtStep a
    (I := fun p t => t = s ∧ p.1 ≤ a.n ∧ p.2.1 ≤ a.n ∧
      p.2.1 + extend T.toArray p.1 p.2.1 = r + extend T.toArray l r ∧
      (p.2.2 = 0 → extend T.toArray p.1 p.2.1 = 0))
    (fun p t ⟨ht, hp1, hp2, hsum, _⟩ _ => by
      subst ht; rw [manacherExtStep_state]
      by_cases he0 : extend T.toArray p.1 p.2.1 = 0
      · rw [(hstep p hp1 hp2).1 he0]
        exact ⟨rfl, hp1, hp2, hsum, fun _ => he0⟩
      · obtain ⟨hlp, hrp, hq, he_dec⟩ := (hstep p hp1 hp2).2 (Nat.pos_of_ne_zero he0)
        rw [hq]; dsimp only
        exact ⟨rfl, by omega, by omega, by omega, fun h => by omega⟩)
    (a.n + 1) (l, r, 1) s ⟨rfl, hl, hr, rfl, fun h => by dsimp only at h; omega⟩
  have hext_le : extend T.toArray l r ≤ a.n := (extend_le T.toArray l r).trans hl
  have hstop := boundedWhile_stops_of_measure
    (guard := fun (_ : ManacherArgs) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0)
    manacherExtStep a
    (I := fun p t => t = s ∧ p.1 ≤ a.n ∧ p.2.1 ≤ a.n)
    (rank := fun p _ => if p.2.2 = 0 then 0 else extend T.toArray p.1 p.2.1 + 1)
    (fun p _ _ hrank => by
      by_cases h0 : p.2.2 = 0
      · exact not_not.mpr h0
      · simp [h0] at hrank)
    (fun p t ⟨ht, hp1, hp2⟩ hg => by
      subst ht; rw [manacherExtStep_state]
      have h0 : ¬ (p.2.2 = 0) := hg
      by_cases he0 : extend T.toArray p.1 p.2.1 = 0
      · rw [(hstep p hp1 hp2).1 he0]
        refine ⟨⟨rfl, hp1, hp2⟩, ?_⟩
        simp only [↓reduceIte, h0]; omega
      · obtain ⟨hlp, hrp, hq, he_dec⟩ := (hstep p hp1 hp2).2 (Nat.pos_of_ne_zero he0)
        rw [hq]; dsimp only
        refine ⟨⟨rfl, by omega, by omega⟩, ?_⟩
        simp only [one_ne_zero, ↓reduceIte, h0]; omega)
    (fuel := a.n + 1) (a := (l, r, 1)) (s := s) ⟨rfl, hl, hr⟩ (by simp; omega)
  have hcost : memoryCost (boundedWhile (fun (_ : ManacherArgs) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0)
      manacherExtStep a (a.n + 1) (l, r, 1)) s ≤ 3 * (extend T.toArray l r + 1) :=
    (memoryCost_boundedWhile_le_potential
      (guard := fun (_ : ManacherArgs) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0)
      manacherExtStep a
      (I := fun p t => t = s ∧ p.1 ≤ a.n ∧ p.2.1 ≤ a.n)
      (Φ := fun p _ => if p.2.2 = 0 then 0 else 3 * (extend T.toArray p.1 p.2.1 + 1))
      (fun p t ⟨ht, hp1, hp2⟩ hg => by
        subst ht
        have hc : memoryCost (manacherExtStep (a, p)) t ≤ 3 := by
          unfold manacherExtStep
          exact memoryCost_read_bind_le fun _ _ => memoryCost_ite_le
            (memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
              memoryCost_ite_le (by simp) (by simp))
            (by simp)
        rw [manacherExtStep_state]
        have h0 : ¬ (p.2.2 = 0) := hg
        by_cases he0 : extend T.toArray p.1 p.2.1 = 0
        · rw [(hstep p hp1 hp2).1 he0]
          refine ⟨⟨rfl, hp1, hp2⟩, ?_⟩
          simp only [↓reduceIte, h0]; omega
        · obtain ⟨hlp, hrp, hq, he_dec⟩ := (hstep p hp1 hp2).2 (Nat.pos_of_ne_zero he0)
          rw [hq]; dsimp only
          refine ⟨⟨rfl, by omega, by omega⟩, ?_⟩
          simp only [one_ne_zero, ↓reduceIte, h0]; omega)
      (a.n + 1) (l, r, 1) s ⟨rfl, hl, hr⟩).trans (by simp)
  have he0 := hinv.2.2.2.2 (not_not.mp hstop)
  exact ⟨by have := hinv.2.2.2.1; omega, hro, hcost⟩

private theorem manacherStep_realizes :
    Realizes .exact manacherStep (WordEncoding.encode (α := ManacherArgs × (ℕ × ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ × ℕ))
      (fun w d _ =>
        let a := d.1; let c := d.2.1; let C := d.2.2.1; let R := d.2.2.2
        1 ≤ c ∧ c ≤ 2 * a.n ∧ C < c ∧ R ≤ C ∧ R ≤ a.n ∧
        Fits w (a.txtBase + a.n) ∧ Fits w (a.radBase + 2 * a.n + 1) ∧ Fits w (4 * a.n + 4))
      (fun _ _ => 0) := by
  unfold manacherStep
  realize [manacherExtStep_realizes]
  all_goals
    obtain ⟨hc1, hc2, hCc, hRC, hRn, hft, hfr, hfn⟩ := h
    try exact hfn.of_le (by omega)
    try exact hfr.of_le (by omega)
    try omega
  · intro _
    refine whileSafe_of_measure_pure _ _ _ w _
      (I := fun (p : ℕ × ℕ × ℕ) t => t = s ∧ p.1 ≤ d.1.n ∧ p.2.1 ≤ d.1.n)
      (rank := fun (p : ℕ × ℕ × ℕ) _ => if p.2.2 = 0 then 0 else p.1 + 1)
      ?_ ?_ (fuel := d.1.n + 1)
      (a := (d.2.1 / 2 - (d.2.2.2 - (d.2.1 + 1) / 2),
        (d.2.1 + 1) / 2 + (d.2.2.2 - (d.2.1 + 1) / 2), 1))
      ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩ (by simp; omega)
    · intro p _ _ hr
      by_cases h0 : p.2.2 = 0
      · exact not_not.mpr h0
      · simp [h0] at hr
    · intro p t ⟨ht, hp1, hp2⟩ hg
      subst ht
      refine ⟨⟨hp1, hp2, hft, hfr⟩, ?_⟩
      rw [manacherExtStep_state]
      unfold manacherExtStep; rw [clientResult_bind_read]; dsimp only
      have h0 : ¬ (p.2.2 = 0) := hg
      by_cases hbd : 0 < p.1 ∧ p.2.1 < d.1.n
      · rw [ite_eq_left hbd, clientResult_bind_read, clientResult_bind_read]
        by_cases hc : t.mem (d.1.txtBase + (p.1 - 1)) = t.mem (d.1.txtBase + p.2.1)
        · rw [ite_eq_left hc, clientResult_pure]
          exact ⟨⟨rfl, by dsimp only; omega, by dsimp only; omega⟩,
            by simp only [one_ne_zero, ↓reduceIte, h0]; omega⟩
        · rw [ite_eq_right hc, clientResult_pure]
          exact ⟨⟨rfl, hp1, hp2⟩, by simp only [↓reduceIte, h0]; omega⟩
      · rw [ite_eq_right hbd, clientResult_pure]
        exact ⟨⟨rfl, hp1, hp2⟩, by simp only [↓reduceIte, h0]; omega⟩
  · have hge := boundedWhile_invariant_of
      (guard := fun (_ : ManacherArgs) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0)
      manacherExtStep d.1
      (I := fun p _ => (d.2.1 + 1) / 2 ≤ p.2.1)
      (fun p t hp _ => by
        unfold manacherExtStep; rw [clientResult_bind_read]; dsimp only
        split_ifs
        · rw [clientResult_bind_read, clientResult_bind_read]
          split_ifs <;> simp only [clientResult_pure] <;> omega
        · simp only [clientResult_pure]; exact hp)
      (d.1.n + 1) (d.2.1 / 2 - (d.2.2.2 - (d.2.1 + 1) / 2),
        (d.2.1 + 1) / 2 + (d.2.2.2 - (d.2.1 + 1) / 2), 1) s (by dsimp only; omega)
    exact hge
  · intro _
    refine whileSafe_of_measure_pure _ _ _ w _
      (I := fun (p : ℕ × ℕ × ℕ) t => t = s ∧ p.1 ≤ d.1.n ∧ p.2.1 ≤ d.1.n)
      (rank := fun (p : ℕ × ℕ × ℕ) _ => if p.2.2 = 0 then 0 else p.1 + 1)
      ?_ ?_ (fuel := d.1.n + 1) (a := (d.2.1 / 2, (d.2.1 + 1) / 2, 1))
      ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩ (by simp; omega)
    · intro p _ _ hr
      by_cases h0 : p.2.2 = 0
      · exact not_not.mpr h0
      · simp [h0] at hr
    · intro p t ⟨ht, hp1, hp2⟩ hg
      subst ht
      refine ⟨⟨hp1, hp2, hft, hfr⟩, ?_⟩
      rw [manacherExtStep_state]
      unfold manacherExtStep; rw [clientResult_bind_read]; dsimp only
      have h0 : ¬ (p.2.2 = 0) := hg
      by_cases hbd : 0 < p.1 ∧ p.2.1 < d.1.n
      · rw [ite_eq_left hbd, clientResult_bind_read, clientResult_bind_read]
        by_cases hc : t.mem (d.1.txtBase + (p.1 - 1)) = t.mem (d.1.txtBase + p.2.1)
        · rw [ite_eq_left hc, clientResult_pure]
          exact ⟨⟨rfl, by dsimp only; omega, by dsimp only; omega⟩,
            by simp only [one_ne_zero, ↓reduceIte, h0]; omega⟩
        · rw [ite_eq_right hc, clientResult_pure]
          exact ⟨⟨rfl, hp1, hp2⟩, by simp only [↓reduceIte, h0]; omega⟩
      · rw [ite_eq_right hbd, clientResult_pure]
        exact ⟨⟨rfl, hp1, hp2⟩, by simp only [↓reduceIte, h0]; omega⟩
  · have hge := boundedWhile_invariant_of
      (guard := fun (_ : ManacherArgs) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0)
      manacherExtStep d.1
      (I := fun p _ => (d.2.1 + 1) / 2 ≤ p.2.1)
      (fun p t hp _ => by
        unfold manacherExtStep; rw [clientResult_bind_read]; dsimp only
        split_ifs
        · rw [clientResult_bind_read, clientResult_bind_read]
          split_ifs <;> simp only [clientResult_pure] <;> omega
        · simp only [clientResult_pure]; exact hp)
      (d.1.n + 1) (d.2.1 / 2, (d.2.1 + 1) / 2, 1) s (le_rfl)
    exact hge

/-- Full functional specification and linear cost bound of `manacherProg`: writes
`radius T c` into `a.radBase + c` for every `0 ≤ c ≤ 2 * a.n`, preserves all other memory cells,
leaves the frontier unchanged, and costs at most `15 * a.n + 1` memory ops. -/
theorem manacherProg_spec {a : ManacherArgs} {T : List ℕ} {s : Memory.State}
    (hdisj : a.txtBase + a.n ≤ a.radBase ∨ a.radBase + 2 * a.n + 1 ≤ a.txtBase)
    (hTlen : T.length = a.n)
    (hTmem : ∀ k (hk : k < a.n), s.mem (a.txtBase + k) = T[k]'(by omega)) :
    let s' := (Memory.spec 0).clientState s (manacherProg a)
    (∀ c ≤ 2 * a.n, s'.mem (a.radBase + c) = radius T c) ∧
    (∀ addr, (addr < a.radBase ∨ a.radBase + 2 * a.n + 1 ≤ addr) → s'.mem addr = s.mem addr) ∧
    s'.frontier = s.frontier ∧
    memoryCost (manacherProg a) s ≤ 15 * a.n + 1 := by
  have hrad0 : radius T 0 = 0 := Nat.eq_zero_of_le_zero (radius_le_half T 0)
  set s0 : Memory.State := ⟨Function.update s.mem a.radBase 0, s.frontier⟩
  have hstep_core : ∀ (st : ℕ × ℕ × ℕ) (t : Memory.State),
      1 ≤ st.1 → st.1 ≤ 2 * a.n → st.2.1 < st.1 →
      st.2.2 = (st.2.1 + 1) / 2 + radius T st.2.1 →
      (∀ i < st.1, t.mem (a.radBase + i) = radius T i) →
      (∀ addr, (addr < a.radBase ∨ a.radBase + 2 * a.n + 1 ≤ addr) → t.mem addr = s.mem addr) →
      let res := (Memory.spec 0).clientResult t (manacherStep (a, st))
      let t' := (Memory.spec 0).clientState t (manacherStep (a, st))
      res.1 = st.1 + 1 ∧ res.2.1 < st.1 + 1 ∧
      res.2.2 = (res.2.1 + 1) / 2 + radius T res.2.1 ∧
      st.2.2 ≤ res.2.2 ∧
      t' = ⟨Function.update t.mem (a.radBase + st.1) (radius T st.1), t.frontier⟩ ∧
      memoryCost (manacherStep (a, st)) t + 3 * (a.n - res.2.2) ≤ 6 + 3 * (a.n - st.2.2) := by
    intro st t hc1 hc2 hCc hR hrad hpres
    rcases st with ⟨c, C, R⟩
    dsimp only at hc1 hc2 hCc hR hrad ⊢
    have hRn : R ≤ a.n := by
      have := add_radius_le_length T (c := C) (by omega); omega
    have hRC : R ≤ C := by
      have := radius_le_half T C; omega
    have ht_T : ∀ k (hk : k < a.n), t.mem (a.txtBase + k) = T[k]'(by omega) := fun k hk =>
      (hpres _ (by rcases hdisj with h | h <;> omega)).trans (hTmem k hk)
    have hmirror := min_radius_mirror (w := T) (c := c) (C := C) (by omega) hR (by omega)
    unfold manacherStep; dsimp only
    set stepBody := (if (c + 1) / 2 < R then do
      let m ← Memory.read (a.radBase + (2 * C - c))
      if m < R - (c + 1) / 2 then do
        Memory.write (a.radBase + c) m
        pure (c + 1, C, R)
      else do
        let st ← boundedWhile (fun (_ : ManacherArgs) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0)
          manacherExtStep a (a.n + 1) (c / 2 - (R - (c + 1) / 2),
            (c + 1) / 2 + (R - (c + 1) / 2), 1)
        Memory.write (a.radBase + c) (st.2.1 - (c + 1) / 2)
        pure (c + 1, c, st.2.1)
    else do
      let st ← boundedWhile (fun (_ : ManacherArgs) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0)
        manacherExtStep a (a.n + 1) (c / 2, (c + 1) / 2, 1)
      Memory.write (a.radBase + c) (st.2.1 - (c + 1) / 2)
      pure (c + 1, c, st.2.1))
    by_cases hltR : (c + 1) / 2 < R
    · have hmir_lt : 2 * C - c < c := by omega
      have hm_eq : t.mem (a.radBase + (2 * C - c)) = radius T (2 * C - c) := hrad _ hmir_lt
      by_cases hmb : radius T (2 * C - c) < R - (c + 1) / 2
      · have hrad_c : radius T c = radius T (2 * C - c) := by omega
        have hres_eq : (Memory.spec 0).clientResult t stepBody = (c + 1, C, R) := by
          dsimp only [stepBody]
          rw [ite_eq_left hltR, clientResult_bind_read, hm_eq, ite_eq_left hmb,
            clientResult_bind_write, clientResult_pure]
        have hst_eq : (Memory.spec 0).clientState t stepBody =
            ⟨Function.update t.mem (a.radBase + c) (radius T c), t.frontier⟩ := by
          dsimp only [stepBody]
          rw [ite_eq_left hltR, clientState_bind_read, hm_eq, ite_eq_left hmb,
            clientState_bind_write, clientState_pure, hrad_c]
        refine ⟨by rw [hres_eq], by rw [hres_eq]; dsimp only; omega, by rw [hres_eq]; exact hR,
          by rw [hres_eq], hst_eq, ?_⟩
        rw [hres_eq]; dsimp only [stepBody]
        rw [ite_eq_left hltR, memoryCost_bind', memoryCost_read, clientResult_read,
          clientState_read, hm_eq, ite_eq_left hmb, memoryCost_bind', memoryCost_write,
          clientState_write, memoryCost_pure]
        omega
      · have hb_le : R - (c + 1) / 2 ≤ radius T c := by omega
        have hext := manacherExt_spec hTlen ht_T (l := c / 2 - (R - (c + 1) / 2))
          (r := (c + 1) / 2 + (R - (c + 1) / 2)) (by omega) (by omega)
        have hadd := add_extend (w := T.toArray) (c := c) (k := R - (c + 1) / 2)
          (by simpa using hb_le)
        rw [List.toList_toArray] at hadd
        have hr'_eq : (c + 1) / 2 + (R - (c + 1) / 2) +
            extend T.toArray (c / 2 - (R - (c + 1) / 2)) ((c + 1) / 2 + (R - (c + 1) / 2)) =
            (c + 1) / 2 + radius T c := by omega
        have hr'_le : (c + 1) / 2 + radius T c ≤ a.n := by
          have := add_radius_le_length T (c := c) (by omega); omega
        have hres_eq : (Memory.spec 0).clientResult t stepBody =
            (c + 1, c, (c + 1) / 2 + radius T c) := by
          dsimp only [stepBody]
          rw [ite_eq_left hltR, clientResult_bind_read, hm_eq, ite_eq_right hmb,
            clientResult_bind, hext.1, hr'_eq, clientResult_bind_write, clientResult_pure]
        have hst_eq : (Memory.spec 0).clientState t stepBody =
            ⟨Function.update t.mem (a.radBase + c) (radius T c), t.frontier⟩ := by
          dsimp only [stepBody]
          rw [ite_eq_left hltR, clientState_bind_read, hm_eq, ite_eq_right hmb,
            clientState_bind, hext.1, hext.2.1, hr'_eq, Nat.add_sub_cancel_left,
            clientState_bind_write, clientState_pure]
        refine ⟨by rw [hres_eq], by rw [hres_eq]; dsimp only; omega, by rw [hres_eq],
          by rw [hres_eq]; dsimp only; omega, hst_eq, ?_⟩
        rw [hres_eq]; dsimp only [stepBody]
        rw [ite_eq_left hltR, memoryCost_bind', memoryCost_read, clientResult_read,
          clientState_read, hm_eq, ite_eq_right hmb, memoryCost_bind', hext.1, hext.2.1,
          memoryCost_bind', memoryCost_write, clientState_write, memoryCost_pure]
        have hcost := hext.2.2; omega
    · have hext := manacherExt_spec hTlen ht_T (l := c / 2) (r := (c + 1) / 2)
        (by omega) (by omega)
      have hadd := add_extend (w := T.toArray) (c := c) (k := 0) (Nat.zero_le _)
      simp only [Nat.sub_zero, Nat.add_zero, Nat.zero_add] at hadd
      have hr'_eq : (c + 1) / 2 + extend T.toArray (c / 2) ((c + 1) / 2) =
          (c + 1) / 2 + radius T c := by rw [hadd]
      have hr'_le : (c + 1) / 2 + radius T c ≤ a.n := by
        have := add_radius_le_length T (c := c) (by omega); omega
      have hres_eq : (Memory.spec 0).clientResult t stepBody =
          (c + 1, c, (c + 1) / 2 + radius T c) := by
        dsimp only [stepBody]
        rw [ite_eq_right hltR, clientResult_bind, hext.1, hr'_eq, clientResult_bind_write,
          clientResult_pure]
      have hst_eq : (Memory.spec 0).clientState t stepBody =
          ⟨Function.update t.mem (a.radBase + c) (radius T c), t.frontier⟩ := by
        dsimp only [stepBody]
        rw [ite_eq_right hltR, clientState_bind, hext.1, hext.2.1, hr'_eq,
          Nat.add_sub_cancel_left, clientState_bind_write, clientState_pure]
      refine ⟨by rw [hres_eq], by rw [hres_eq]; dsimp only; omega, by rw [hres_eq],
        by rw [hres_eq]; dsimp only; omega, hst_eq, ?_⟩
      rw [hres_eq]; dsimp only [stepBody]
      rw [ite_eq_right hltR, memoryCost_bind', hext.1, hext.2.1, memoryCost_bind',
        memoryCost_write, clientState_write, memoryCost_pure]
      have hcost := hext.2.2; omega
  have hinv := iterate_invariant_of manacherStep a
    (fun rem (st : ℕ × ℕ × ℕ) t =>
      st.1 + rem = 2 * a.n + 1 ∧ 1 ≤ st.1 ∧ st.2.1 < st.1 ∧
      st.2.2 = (st.2.1 + 1) / 2 + radius T st.2.1 ∧
      (∀ i < st.1, t.mem (a.radBase + i) = radius T i) ∧
      (∀ addr, (addr < a.radBase ∨ a.radBase + 2 * a.n + 1 ≤ addr) → t.mem addr = s.mem addr) ∧
      t.frontier = s.frontier)
    (fun rem st t ⟨hsum, hc1, hCc, hR, hrad, hpres, hfr⟩ => by
      have hst := hstep_core st t hc1 (by omega) hCc hR hrad hpres
      refine ⟨by omega, by omega, by rw [hst.1]; exact hst.2.1, hst.2.2.1, fun i hi => ?_,
        fun addr haddr => ?_, ?_⟩
      · rw [hst.2.2.2.2.1]; dsimp only
        rcases eq_or_ne i st.1 with rfl | hne
        · rw [Function.update_self]
        · rw [Function.update_of_ne (by omega)]; exact hrad i (by omega)
      · rw [hst.2.2.2.2.1]; dsimp only
        rw [Function.update_of_ne (by omega)]; exact hpres addr haddr
      · rw [hst.2.2.2.2.1]; exact hfr)
    (n := 2 * a.n) (a := (1, 0, 0)) (s := s0)
    ⟨by omega, le_rfl, Nat.zero_lt_one, by simp [hrad0],
      fun i hi => by obtain rfl : i = 0 := (by omega); simp [s0, hrad0],
      fun addr haddr => by dsimp only [s0]; exact Function.update_of_ne (by omega) _ _, rfl⟩
  have hcost_loop : memoryCost (iterate manacherStep a (2 * a.n) (1, 0, 0)) s0 ≤ 15 * a.n := by
    have hpot := memoryCost_iterate_le_potential manacherStep a
      (I := fun rem (st : ℕ × ℕ × ℕ) t =>
        st.1 + rem = 2 * a.n + 1 ∧ 1 ≤ st.1 ∧ st.2.1 < st.1 ∧
        st.2.2 = (st.2.1 + 1) / 2 + radius T st.2.1 ∧
        (∀ i < st.1, t.mem (a.radBase + i) = radius T i) ∧
        (∀ addr, (addr < a.radBase ∨ a.radBase + 2 * a.n + 1 ≤ addr) → t.mem addr = s.mem addr))
      (Φ := fun st _ => 3 * (a.n - st.2.2)) (c := 6)
      (fun rem st t ⟨hsum, hc1, hCc, hR, hrad, hpres⟩ => by
        have hst := hstep_core st t hc1 (by omega) hCc hR hrad hpres
        refine ⟨⟨by omega, by omega, by rw [hst.1]; exact hst.2.1, hst.2.2.1, fun i hi => ?_,
          fun addr haddr => ?_⟩, hst.2.2.2.2.2⟩
        · rw [hst.2.2.2.2.1]; dsimp only
          rcases eq_or_ne i st.1 with rfl | hne
          · rw [Function.update_self]
          · rw [Function.update_of_ne (by omega)]; exact hrad i (by omega)
        · rw [hst.2.2.2.2.1]; dsimp only; rw [Function.update_of_ne (by omega)]
          exact hpres addr haddr)
      (2 * a.n) (1, 0, 0) s0
      ⟨by omega, le_rfl, Nat.zero_lt_one, by simp [hrad0],
        fun i hi => by obtain rfl : i = 0 := (by omega); simp [s0, hrad0],
        fun addr haddr => by dsimp only [s0]; exact Function.update_of_ne (by omega) _ _⟩
    dsimp only at hpot; omega
  dsimp only
  unfold manacherProg
  rw [clientState_bind, clientState_write, clientState_bind, clientState_pure]
  refine ⟨fun c hc => hinv.2.2.2.2.1 c (by have := hinv.1; omega),
    hinv.2.2.2.2.2.1, hinv.2.2.2.2.2.2, ?_⟩
  rw [memoryCost_bind', memoryCost_write, clientState_write, memoryCost_bind', memoryCost_pure]
  dsimp only [s0] at hcost_loop
  omega

/-- Exact Word-RAM realization of `manacherProg` with `2 * a.n` loop-overhead work. -/
theorem manacherProg_realizes :
    Realizes .exact manacherProg (WordEncoding.encode (α := ManacherArgs))
      (WordEncoding.encode (α := Unit))
      (fun w a _ =>
        (a.txtBase + a.n ≤ a.radBase ∨ a.radBase + 2 * a.n + 1 ≤ a.txtBase) ∧
        Fits w (a.txtBase + a.n) ∧ Fits w (a.radBase + 2 * a.n + 1) ∧ Fits w (4 * a.n + 4))
      (fun a _ => 2 * a.n) := by
  unfold manacherProg
  realize [manacherStep_realizes]
  all_goals
    obtain ⟨hdisj, hft, hfr, hfn⟩ := h
    try exact hfn.of_le (by omega)
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem (st : ℕ × ℕ × ℕ) _ =>
        st.1 + rem = 2 * d.n + 1 ∧ 1 ≤ st.1 ∧ st.2.1 < st.1 ∧ st.2.2 ≤ st.2.1 ∧ st.2.2 ≤ d.n)
      ?_ ⟨by omega, le_rfl, Nat.zero_lt_one, le_rfl, Nat.zero_le _⟩
    intro rem st t ⟨hsum, hc1, hCc, hRC, hRn⟩
    dsimp only
    refine ⟨⟨hc1, by omega, hCc, hRC, hRn, hft, hfr, hfn⟩, ?_⟩
    unfold manacherStep; dsimp only
    have hbound : ∀ l r, l ≤ d.n → r ≤ d.n →
        ((Memory.spec 0).clientResult t
          (boundedWhile (fun (_ : ManacherArgs) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0)
            manacherExtStep d (d.n + 1) (l, r, 1))).2.1 ≤ d.n := fun l r hl hr =>
      (boundedWhile_invariant_of
        (guard := fun (_ : ManacherArgs) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0)
        manacherExtStep d (I := fun p _ => p.1 ≤ d.n ∧ p.2.1 ≤ d.n)
        (fun p u ⟨hp1, hp2⟩ _ => by
          unfold manacherExtStep; rw [clientResult_bind_read]; dsimp only
          split_ifs
          · rw [clientResult_bind_read, clientResult_bind_read]
            split_ifs <;> simp only [clientResult_pure] <;> omega
          · simp only [clientResult_pure]; exact ⟨hp1, hp2⟩)
        (d.n + 1) (l, r, 1) t ⟨hl, hr⟩).2
    have hsum_le : ∀ l r, l + r = st.1 →
        ((Memory.spec 0).clientResult t
          (boundedWhile (fun (_ : ManacherArgs) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0)
            manacherExtStep d (d.n + 1) (l, r, 1))).2.1 ≤ st.1 := fun l r hlr =>
      (boundedWhile_invariant_of
        (guard := fun (_ : ManacherArgs) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0)
        manacherExtStep d (I := fun p _ => p.1 + p.2.1 = st.1)
        (fun p u hlr' _ => by
          unfold manacherExtStep; rw [clientResult_bind_read]; dsimp only
          split_ifs
          · rw [clientResult_bind_read, clientResult_bind_read]
            split_ifs <;> simp only [clientResult_pure] <;> omega
          · simp only [clientResult_pure]; exact hlr')
        (d.n + 1) (l, r, 1) t hlr) |> fun h => by omega
    split_ifs with hltR
    · rw [clientResult_bind_read]
      split_ifs
      · simp only [clientResult_bind, clientResult_pure]
        exact ⟨by omega, by omega, by omega, hRC, hRn⟩
      · simp only [clientResult_bind, clientResult_pure]
        exact ⟨by omega, by omega, by omega, hsum_le _ _ (by omega),
          hbound _ _ (by omega) (by omega)⟩
    · simp only [clientResult_bind, clientResult_pure]
      exact ⟨by omega, by omega, by omega, hsum_le _ _ (by omega),
        hbound _ _ (by omega) (by omega)⟩
  · have hwork : ∀ k (st : ℕ × ℕ × ℕ) (t : Memory.State),
        iterationWork manacherStep (fun _ _ => 0) d k st t = k := by
      intro k; induction k with
      | zero => intro _ _; rfl
      | succ k ih => intro st t; simp [iterationWork, ih]
    rw [hwork]

/-- Admissibility of `manacherProg`. -/
theorem validHistory_manacherProg {w : ℕ} {a : ManacherArgs} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (htxt : a.txtBase + a.n ≤ s.frontier) (hrad : a.radBase + 2 * a.n + 1 ≤ s.frontier) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (manacherProg a)) := by
  unfold manacherProg
  refine validHistory_write_bind (by omega) (fits_zero w) ?_
  set s0 : Memory.State := ⟨Function.update s.mem a.radBase 0, s.frontier⟩
  have hwf0 : Memory.WellFormed w s0 := by
    refine ⟨hwf.frontier_fits, fun addr => ?_⟩
    by_cases h : addr = a.radBase
    · subst h; simp [s0, fits_zero]
    · simp [s0, Function.update_of_ne h, hwf.mem_fits]
  have hloop : (Memory.spec w).ValidHistory s0
      ((Memory.spec w).clientHistory s0 (iterate manacherStep a (2 * a.n) (1, 0, 0))) := by
    have haux : ∀ m (st : ℕ × ℕ × ℕ) (t : Memory.State),
        st.1 + m = 2 * a.n + 1 → 1 ≤ st.1 → st.2.1 < st.1 → st.2.2 ≤ st.2.1 → st.2.2 ≤ a.n →
        Memory.WellFormed w t → t.frontier = s.frontier →
        (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (iterate manacherStep a m st)) := by
      intro m
      induction m with
      | zero => intro _ _ _ _ _ _ _ _ _; exact validHistory_pure _ _ _
      | succ m ih =>
        intro st t hsum hc1 hCc hRC hRn hwft hfrt
        have hext_v : ∀ l r, l ≤ a.n → r ≤ a.n →
            (Memory.spec w).ValidHistory t
              ((Memory.spec w).clientHistory t
                (boundedWhile (fun (_ : ManacherArgs) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0)
                  manacherExtStep a (a.n + 1) (l, r, 1))) := by
          intro l r hl hr
          have hgo : ∀ fuel (p : ℕ × ℕ × ℕ), p.1 ≤ a.n → p.2.1 ≤ a.n →
              (Memory.spec w).ValidHistory t
                ((Memory.spec w).clientHistory t
                  (boundedWhile (fun (_ : ManacherArgs) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0)
                    manacherExtStep a fuel p)) := by
            intro fuel
            induction fuel with
            | zero => intro _ _ _; exact validHistory_pure _ _ _
            | succ fuel ihf =>
              intro p hp1 hp2
              unfold boundedWhile
              refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
              have hsv : (Memory.spec w).ValidHistory t
                  ((Memory.spec w).clientHistory t (manacherExtStep (a, p))) := by
                unfold manacherExtStep; dsimp only
                refine validHistory_read_bind (by omega) ?_
                exact validHistory_ite
                  (fun hbd => validHistory_read_bind (by omega)
                    (validHistory_read_bind (by omega) (validHistory_ite
                      (fun _ => validHistory_pure _ _ _) (fun _ => validHistory_pure _ _ _))))
                  (fun _ => validHistory_pure _ _ _)
              refine validHistory_bind_step hsv ?_
              rw [manacherExtStep_state]
              have hnext : ((Memory.spec 0).clientResult t (manacherExtStep (a, p))).1 ≤ a.n ∧
                  ((Memory.spec 0).clientResult t (manacherExtStep (a, p))).2.1 ≤ a.n := by
                unfold manacherExtStep; rw [clientResult_bind_read]; dsimp only
                split_ifs
                · rw [clientResult_bind_read, clientResult_bind_read]
                  split_ifs <;> simp only [clientResult_pure] <;> omega
                · simp only [clientResult_pure]; exact ⟨hp1, hp2⟩
              exact ihf _ hnext.1 hnext.2
          exact hgo (a.n + 1) (l, r, 1) hl hr
        have hext_ro : ∀ l r, (Memory.spec 0).clientState t
            (boundedWhile (fun (_ : ManacherArgs) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0)
              manacherExtStep a (a.n + 1) (l, r, 1)) = t := fun l r =>
          clientState_boundedWhile_eq_of _ _ _ (fun p u _ => manacherExtStep_state a p u) _ _ t
        have hext_bd : ∀ l r, l ≤ a.n → r ≤ a.n →
            ((Memory.spec 0).clientResult t
              (boundedWhile (fun (_ : ManacherArgs) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0)
                manacherExtStep a (a.n + 1) (l, r, 1))).2.1 ≤ a.n := fun l r hl hr =>
          (boundedWhile_invariant_of
            (guard := fun (_ : ManacherArgs) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0)
            manacherExtStep a (I := fun p _ => p.1 ≤ a.n ∧ p.2.1 ≤ a.n)
            (fun p u ⟨hp1, hp2⟩ _ => by
              unfold manacherExtStep; rw [clientResult_bind_read]; dsimp only
              split_ifs
              · rw [clientResult_bind_read, clientResult_bind_read]
                split_ifs <;> simp only [clientResult_pure] <;> omega
              · simp only [clientResult_pure]; exact ⟨hp1, hp2⟩)
            (a.n + 1) (l, r, 1) t ⟨hl, hr⟩).2
        have hext_sum : ∀ l r, l + r = st.1 →
            ((Memory.spec 0).clientResult t
              (boundedWhile (fun (_ : ManacherArgs) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0)
                manacherExtStep a (a.n + 1) (l, r, 1))).2.1 ≤ st.1 := fun l r hlr =>
          (boundedWhile_invariant_of
            (guard := fun (_ : ManacherArgs) (p : ℕ × ℕ × ℕ) => p.2.2 ≠ 0)
            manacherExtStep a (I := fun p _ => p.1 + p.2.1 = st.1)
            (fun p u hlr' _ => by
              unfold manacherExtStep; rw [clientResult_bind_read]; dsimp only
              split_ifs
              · rw [clientResult_bind_read, clientResult_bind_read]
                split_ifs <;> simp only [clientResult_pure] <;> omega
              · simp only [clientResult_pure]; exact hlr')
            (a.n + 1) (l, r, 1) t hlr) |> fun h => by omega
        have hstep_v : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (manacherStep (a, st))) := by
          unfold manacherStep; dsimp only
          refine validHistory_ite (fun hltR => ?_) (fun _ => ?_)
          · refine validHistory_read_bind (by omega) ?_
            refine validHistory_ite
              (fun _ => validHistory_write_bind (by omega) (hwft.mem_fits _)
                (validHistory_pure _ _ _))
              (fun _ => validHistory_bind_step (hext_v _ _ (by omega) (by omega)) ?_)
            rw [hext_ro]
            have := hext_bd (st.1 / 2 - (st.2.2 - (st.1 + 1) / 2))
              ((st.1 + 1) / 2 + (st.2.2 - (st.1 + 1) / 2)) (by omega) (by omega)
            exact validHistory_write_bind (by omega) (hwft.frontier_fits.of_le (by omega))
              (validHistory_pure _ _ _)
          · refine validHistory_bind_step (hext_v _ _ (by omega) (by omega)) ?_
            rw [hext_ro]
            have := hext_bd (st.1 / 2) ((st.1 + 1) / 2) (by omega) (by omega)
            exact validHistory_write_bind (by omega) (hwft.frontier_fits.of_le (by omega))
              (validHistory_pure _ _ _)
        refine validHistory_bind_step hstep_v ?_
        have hwft' := wellFormed_clientState hwft hstep_v
        unfold manacherStep at hwft' ⊢; dsimp only at hwft' ⊢
        split_ifs at hwft' ⊢ with hltR
        · rw [clientState_bind_read] at hwft' ⊢
          rw [clientResult_bind_read]
          split_ifs at hwft' ⊢
          · rw [clientState_bind_write, clientState_pure] at hwft' ⊢
            rw [clientResult_bind_write, clientResult_pure]
            exact ih _ _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
              hRC hRn hwft' hfrt
          · rw [clientState_bind, hext_ro, clientState_bind_write, clientState_pure] at hwft' ⊢
            rw [clientResult_bind, hext_ro, clientResult_bind_write, clientResult_pure]
            exact ih _ _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
              (hext_sum _ _ (by omega)) (hext_bd _ _ (by omega) (by omega)) hwft' hfrt
        · rw [clientState_bind, hext_ro, clientState_bind_write, clientState_pure] at hwft' ⊢
          rw [clientResult_bind, hext_ro, clientResult_bind_write, clientResult_pure]
          exact ih _ _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
            (hext_sum _ _ (by omega)) (hext_bd _ _ (by omega) (by omega)) hwft' hfrt
    exact haux (2 * a.n) (1, 0, 0) s0 (by omega) le_rfl Nat.zero_lt_one le_rfl (Nat.zero_le _)
      hwf0 rfl
  exact validHistory_bind_step hloop (validHistory_pure _ _ _)

end Papers.arxiv_1810_02099
