module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Jose Besa, William E. Devanny, David
   Eppstein, Michael T. Goodrich, Timothy Johnson, "Optimally Sorting Evolving Data",
   arXiv:1805.03350, https://arxiv.org/abs/1805.03350. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1805_03350.Defs
public import Papers.arxiv_1805_03350.InsertionBasics
public import Papers.arxiv_1805_03350.Probability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Good Swaps During Repeated Insertion Sort (Lemma 4)

This module proves Lemma 4 (`lem:swap-prob`, Appendix A `app:swap-prob` in
`main.tex`, `arXiv:1805.03350`): a constant fraction `ε > 0` of
random adjacent swaps decrease the inversion count `I` with exponentially high probability.

## Main definitions

* `touchedSet`: deterministic set of indices in `l` (of size `≤ 4 * L + 3`) that insertion sort
  can possibly compare or move during the next `L` steps from state `s₀` (even across round
  boundaries).
* `untouchableTuples`: disjoint 4-tuples `(4a, 4a+1, 4a+2, 4a+3)` in `l'` none of whose elements
  lie in `touchedSet s₀ L`.
* `goodTupleCount`: number of untouchable 4-tuples whose swap counts satisfy
  `(z_{4a}, z_{4a+1}, z_{4a+2}) = (0, 2, 0)`.

## Main results

* `untouched_l_eq`: elements outside `touchedSet s₀ L` never move in `l` over `L` steps.
* `goodTupleCount_le_goodSwapCount`: every untouchable 4-tuple with swap counts `(0, 2, 0)`
  contributes at least one good swap, and distinct 4-tuples yield disjoint good-swap steps.
* `good_swaps_epoch_whp`: over any deterministic epoch of `L = n / 32` steps (`n ≥ 64`), at least
  `n / 320000` random swaps are good swaps with failure probability `≤ e * √n * exp(-c * n)`.
* `good_swaps_round_whp`: **Lemma 4 (`lem:swap-prob`)**, proving that over a complete round of
  insertion sort taking random time `t*`, at least `ε * t*` random swaps are good swaps with
  exponentially high probability.
-/

public section

namespace Papers.arxiv_1805_03350

open Finset MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-! ### Deterministic Touched-Index Bound and Untouchable 4-Tuples -/

/-- Indices in `l` that insertion sort can possibly compare or swap during the next `L` steps
starting from `s₀` (including possible wrap-around to a new round). -/
def touchedSet {n : ℕ} (s₀ : InsState n) (L : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦
    (s₀.j ≤ x.val + L ∧ x.val ≤ s₀.j) ∨
    (s₀.i ≤ x.val + L ∧ x.val ≤ s₀.i + L) ∨
    x.val ≤ L

theorem card_touchedSet_le {n : ℕ} (s₀ : InsState n) (L : ℕ) :
    (touchedSet s₀ L).card ≤ 4 * L + 3 := by
  let A : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ s₀.j ≤ x.val + L ∧ x.val ≤ s₀.j
  let B : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ s₀.i ≤ x.val + L ∧ x.val ≤ s₀.i + L
  let C : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ x.val ≤ L
  have hsub : touchedSet s₀ L ⊆ A ∪ B ∪ C := by
    intro x hx
    simp only [touchedSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_union, A, B, C, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hA : A.card ≤ L + 1 := by
    calc A.card = (A.image Fin.val).card :=
          (Finset.card_image_of_injective A Fin.val_injective).symm
      _ ≤ (Finset.Icc (s₀.j - L) s₀.j).card := Finset.card_le_card fun k hk ↦ by
          rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
          have hx' := (Finset.mem_filter.mp hx).2
          rw [Finset.mem_Icc]
          omega
      _ = s₀.j + 1 - (s₀.j - L) := Nat.card_Icc _ _
      _ ≤ L + 1 := by omega
  have hB : B.card ≤ 2 * L + 1 := by
    calc B.card = (B.image Fin.val).card :=
          (Finset.card_image_of_injective B Fin.val_injective).symm
      _ ≤ (Finset.Icc (s₀.i - L) (s₀.i + L)).card := Finset.card_le_card fun k hk ↦ by
          rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
          have hx' := (Finset.mem_filter.mp hx).2
          rw [Finset.mem_Icc]
          omega
      _ = (s₀.i + L) + 1 - (s₀.i - L) := Nat.card_Icc _ _
      _ ≤ 2 * L + 1 := by omega
  have hC : C.card ≤ L + 1 := by
    calc C.card = (C.image Fin.val).card :=
          (Finset.card_image_of_injective C Fin.val_injective).symm
      _ ≤ (Finset.Icc 0 L).card := Finset.card_le_card fun k hk ↦ by
          rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
          have hx' := (Finset.mem_filter.mp hx).2
          rw [Finset.mem_Icc]
          omega
      _ = L + 1 := by simp [Nat.card_Icc]
  have hu1 := Finset.card_union_le (A ∪ B) C
  have hu2 := Finset.card_union_le A B
  have hle := Finset.card_le_card hsub
  omega

/-- Loop-position invariant over `r` steps from `s₀` (accounting for wrap-around). -/
private def phaseInv {n : ℕ} (s₀ : InsState n) (ω : ℕ → Fin (n - 1)) (r : ℕ) : Prop :=
  let s := s₀.run ω r
  (s.i = s₀.i ∧ s₀.j ≤ s.j + r ∧ s.j ≤ s₀.j) ∨
  (s₀.i + 1 ≤ s.i ∧ s.i ≤ s₀.i + r ∧ s₀.i + 1 ≤ s.j + r) ∨
  (s.i ≤ r)

private lemma phaseInv_holds {n : ℕ} (s₀ : InsState n) (ω : ℕ → Fin (n - 1)) (r : ℕ) :
    phaseInv s₀ ω r := by
  induction r with
  | zero =>
    left
    simp
  | succ r ih =>
    unfold phaseInv at ih ⊢
    dsimp only at ih ⊢
    rw [InsState.run_succ, InsState.step_i, InsState.step_j]
    set s := s₀.run ω r
    by_cases hfin : s.compFinishesRound = true
    · have hst := (InsState.atRoundStart_iff _).mp
        (InsState.compStep_atRoundStart_of_finishes s hfin)
      right; right; rw [hst.1]; omega
    · have hnf : s.compFinishesRound = false := by
        cases h : s.compFinishesRound <;> simp_all
      have hnf' := (InsState.compFinishesRound_eq_false_iff s).mp hnf
      have hj_pos := s.hj_pos
      rcases hnf' with ⟨hf, h2 | hnext⟩ | ⟨hf, hnext⟩
      · rcases InsState.compStep_ij_of_fixes_two_le s hf h2 with ⟨hi', hj'⟩
        rw [hi', hj']
        rcases ih with ⟨hi, hj1, hj2⟩ | ⟨h1, h2', hj⟩ | h3
        · left; omega
        · right; left; omega
        · right; right; omega
      · by_cases h2 : 2 ≤ s.j
        · rcases InsState.compStep_ij_of_fixes_two_le s hf h2 with ⟨hi', hj'⟩
          rw [hi', hj']
          rcases ih with ⟨hi, hj1, hj2⟩ | ⟨h1, h2', hj⟩ | h3
          · left; omega
          · right; left; omega
          · right; right; omega
        · rcases InsState.compStep_ij_of_fixes_one_lt s hf (by omega) hnext with ⟨hi', hj'⟩
          rw [hi', hj']
          rcases ih with ⟨hi, _, _⟩ | ⟨h1, h2', _⟩ | h3
          · right; left; omega
          · right; left; omega
          · right; right; omega
      · rcases InsState.compStep_ij_of_not_fixes_lt s hf hnext with ⟨hi', hj'⟩
        rw [hi', hj']
        rcases ih with ⟨hi, _, _⟩ | ⟨h1, h2', _⟩ | h3
        · right; left; omega
        · right; left; omega
        · right; right; omega

/-- At every step `r < L`, both indices `j - 1` and `j` compared at step `r` lie in
`touchedSet s₀ L`. -/
theorem compared_mem_touchedSet {n : ℕ} (s₀ : InsState n) (ω : ℕ → Fin (n - 1))
    {L r : ℕ} (hr : r < L) :
    let s := s₀.run ω r
    (⟨s.j - 1, by have := s.hj_le; have := s.hi_lt; omega⟩ : Fin n) ∈ touchedSet s₀ L ∧
    (⟨s.j, by have := s.hj_le; have := s.hi_lt; omega⟩ : Fin n) ∈ touchedSet s₀ L := by
  have hinv := phaseInv_holds s₀ ω r
  unfold phaseInv at hinv
  dsimp only at hinv ⊢
  have hj_pos := (s₀.run ω r).hj_pos
  have hj_le := (s₀.run ω r).hj_le
  simp only [touchedSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hinv with ⟨hi, hj1, hj2⟩ | ⟨h1, h2, hj⟩ | h3
  · constructor <;> left <;> omega
  · constructor <;> right <;> left <;> omega
  · constructor <;> right <;> right <;> omega

/-- Every index `x ∉ touchedSet s₀ L` keeps the exact same element in `l` throughout the first `L`
steps (and after `compStep` at any step `r < L`). -/
theorem untouched_l_eq {n : ℕ} (s₀ : InsState n) (ω : ℕ → Fin (n - 1))
    {L : ℕ} {x : Fin n} (hx : x ∉ touchedSet s₀ L) :
    ∀ r ≤ L, (s₀.run ω r).l x = s₀.l x := by
  intro r hr
  induction r with
  | zero => rw [InsState.run_zero]
  | succ r ih =>
    rw [InsState.run_succ, InsState.step_l]
    have hprev := ih (by omega)
    have hcomp := compared_mem_touchedSet s₀ ω (show r < L by omega)
    dsimp only at hcomp
    set s := s₀.run ω r
    have hne1 : x.val ≠ s.j - 1 := fun hv ↦
      hx (by convert hcomp.1 using 1; exact Fin.ext hv)
    have hne2 : x.val ≠ s.j := fun hv ↦
      hx (by convert hcomp.2 using 1; exact Fin.ext hv)
    have hadj : adjSwap ⟨s.j - 1, by have := s.hj_pos; have := s.hj_le; have := s.hi_lt; omega⟩ x =
        x :=
      InsState.adjSwap_apply_of_ne _ (by dsimp; omega) (by have := s.hj_pos; dsimp; omega)
    cases hf : s.compFixesInv
    · rw [InsState.compStep_l_of_not_fixes s hf]
      exact hprev
    · rw [InsState.compStep_l_of_fixes s hf, Equiv.Perm.mul_apply, hadj, hprev]

theorem untouched_compStep_l_eq {n : ℕ} (s₀ : InsState n) (ω : ℕ → Fin (n - 1))
    {L r : ℕ} (hr : r < L) {x : Fin n} (hx : x ∉ touchedSet s₀ L) :
    (s₀.run ω r).compStep.l x = s₀.l x := by
  have h := untouched_l_eq s₀ ω hx (r + 1) (by omega)
  simpa [InsState.run_succ, InsState.step_l] using h

/-- Disjoint 4-tuples `a ∈ [0, n / 4)` in `l'` whose four elements `{4a, 4a+1, 4a+2, 4a+3}` are
all outside `touchedSet s₀ L` in `l`. -/
def untouchableTuples {n : ℕ} (s₀ : InsState n) (L : ℕ) : Finset ℕ :=
  (Finset.range (n / 4)).filter fun a ↦
    ∀ d : Fin 4, ∀ (h : 4 * a + d.val < n),
      s₀.l.symm (s₀.l' ⟨4 * a + d.val, h⟩) ∉ touchedSet s₀ L

/-- Lower bound on the number of untouchable 4-tuples: at least `n / 4 - (4 * L + 3)`. -/
theorem card_untouchableTuples_ge {n : ℕ} (s₀ : InsState n) (L : ℕ) :
    n / 4 - (4 * L + 3) ≤ (untouchableTuples s₀ L).card := by
  let bad : Finset ℕ := (Finset.range (n / 4)).filter fun a ↦
    ∃ d : Fin 4, ∃ (h : 4 * a + d.val < n),
      s₀.l.symm (s₀.l' ⟨4 * a + d.val, h⟩) ∈ touchedSet s₀ L
  have hbad_sub : bad ⊆ (touchedSet s₀ L).image (fun x : Fin n ↦ (s₀.perm x).val / 4) := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rcases ha.2 with ⟨d, hd, hmem⟩
    rw [Finset.mem_image]
    refine ⟨s₀.l.symm (s₀.l' ⟨4 * a + d.val, hd⟩), hmem, ?_⟩
    have hperm : s₀.perm (s₀.l.symm (s₀.l' ⟨4 * a + d.val, hd⟩)) = ⟨4 * a + d.val, hd⟩ := by
      rw [InsState.perm_apply]
      simp
    rw [hperm]
    have hd4 : d.val < 4 := d.isLt
    dsimp only
    omega
  have hbad_card : bad.card ≤ 4 * L + 3 :=
    (Finset.card_le_card hbad_sub).trans
      ((Finset.card_image_le).trans (card_touchedSet_le s₀ L))
  have hdisj : Disjoint (untouchableTuples s₀ L) bad := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    rw [untouchableTuples, Finset.mem_filter] at h1
    rw [Finset.mem_filter] at h2
    rcases h2.2 with ⟨d, hd, hmem⟩
    exact h1.2 d hd hmem
  have hunion : untouchableTuples s₀ L ∪ bad = Finset.range (n / 4) := by
    ext a
    simp only [Finset.mem_union, untouchableTuples, bad, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro ha
      by_cases h : ∃ d : Fin 4, ∃ (hd : 4 * a + d.val < n),
          s₀.l.symm (s₀.l' ⟨4 * a + d.val, hd⟩) ∈ touchedSet s₀ L
      · exact Or.inr ⟨ha, h⟩
      · left
        refine ⟨ha, fun d hd hmem ↦ h ⟨d, hd, hmem⟩⟩
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_range] at hsum
  omega

/-- Number of untouchable 4-tuples with bin-count pattern
`(z_{4a}, z_{4a+1}, z_{4a+2}) = (0, 2, 0)`. -/
def goodTupleCount {n : ℕ} (s₀ : InsState n) (L : ℕ) (z : Fin (n - 1) → ℕ) : ℕ :=
  ((untouchableTuples s₀ L).filter fun a ↦
    ∃ (h0 : 4 * a < n - 1) (h1 : 4 * a + 1 < n - 1) (h2 : 4 * a + 2 < n - 1),
      z ⟨4 * a, h0⟩ = 0 ∧ z ⟨4 * a + 1, h1⟩ = 2 ∧ z ⟨4 * a + 2, h2⟩ = 0).card

/-- Helper: if `l'` evolves under `ω : Fin L → Fin (n - 1)` with no swaps at `4a` or `4a + 2`,
then at any time `r ≤ L`, positions `4a + 1` and `4a + 2` in `l'` hold `(u, v)` or `(v, u)`
according to the parity of how many times `4a + 1` was swapped before `r`. -/
private lemma l'_pair_parity {n L : ℕ} (s₀ : InsState n) (ω : Fin L → Fin (n - 1))
    {a : ℕ} (ha : 4 * a + 3 < n)
    (h0 : binCount ω ⟨4 * a, by omega⟩ = 0)
    (h2 : binCount ω ⟨4 * a + 2, by omega⟩ = 0) :
    let u := s₀.l' ⟨4 * a + 1, by omega⟩
    let v := s₀.l' ⟨4 * a + 2, by omega⟩
    let cnt : ℕ → ℕ := fun r ↦
      ((Finset.univ : Finset (Fin L)).filter fun k ↦
        k.val < r ∧ ω k = ⟨4 * a + 1, by omega⟩).card
    ∀ r ≤ L,
      ((s₀.runFin ω r).l' ⟨4 * a + 1, by omega⟩ = if cnt r % 2 = 0 then u else v) ∧
      ((s₀.runFin ω r).l' ⟨4 * a + 2, by omega⟩ = if cnt r % 2 = 0 then v else u) := by
  intro u v cnt r hr
  induction r with
  | zero =>
    have hc0 : cnt 0 = 0 := by simp [cnt]
    simp [hc0, u, v, InsState.runFin_eq]
  | succ r ih =>
    have ih' := ih (by omega)
    let k : Fin L := ⟨r, by omega⟩
    have hstep_l' : (s₀.runFin ω (r + 1)).l' = (s₀.runFin ω r).l' * adjSwap (ω k) := by
      rw [InsState.runFin_eq, InsState.runFin_eq, InsState.run_succ, InsState.step_l',
        InsState.extendSwaps_of_lt s₀.two_le ω (show r < L by omega)]
    have hne0 : (ω k).val ≠ 4 * a := by
      intro heq
      have hpos := binCount_pos_of_eq (ω := ω) (j := k) (i := ⟨4 * a, by omega⟩) (Fin.ext heq)
      omega
    have hne2 : (ω k).val ≠ 4 * a + 2 := by
      intro heq
      have hpos := binCount_pos_of_eq (ω := ω) (j := k) (i := ⟨4 * a + 2, by omega⟩) (Fin.ext heq)
      omega
    have hcnt_step : cnt (r + 1) = cnt r + if ω k = ⟨4 * a + 1, by omega⟩ then 1 else 0 := by
      unfold cnt
      have hunion : (Finset.univ.filter fun m : Fin L ↦
            m.val < r + 1 ∧ ω m = ⟨4 * a + 1, by omega⟩) =
          (Finset.univ.filter fun m : Fin L ↦ m.val < r ∧ ω m = ⟨4 * a + 1, by omega⟩) ∪
          (if ω k = ⟨4 * a + 1, by omega⟩ then {k} else ∅) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        by_cases hmk : m = k
        · subst hmk
          simp only [k, Nat.lt_succ_self, true_and, lt_self_iff_false, false_and, false_or]
          split_ifs with h <;> simp [h]
        · have hmv : m.val ≠ r := fun hv ↦ hmk (Fin.ext hv)
          split_ifs with h
          · simp only [Finset.mem_singleton, hmk, or_false]; omega
          · simp only [Finset.notMem_empty, or_false]; omega
      rw [hunion, Finset.card_union_of_disjoint]
      · split_ifs <;> simp
      · rw [Finset.disjoint_left]
        intro m hm1 hm2
        have hlt := (Finset.mem_filter.mp hm1).2.1
        split_ifs at hm2
        · have heq := Finset.mem_singleton.mp hm2
          subst heq
          exact lt_irrefl r hlt
        · exact Finset.notMem_empty _ hm2
    rw [hstep_l', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hcnt_step]
    by_cases h1 : ω k = ⟨4 * a + 1, by omega⟩
    · simp only [h1, ↓reduceIte]
      have hsw1 : adjSwap ⟨4 * a + 1, by omega⟩ ⟨4 * a + 1, by omega⟩ =
          (⟨4 * a + 2, by omega⟩ : Fin n) :=
        InsState.adjSwap_apply_left ⟨4 * a + 1, by omega⟩
      have hsw2 : adjSwap ⟨4 * a + 1, by omega⟩ ⟨4 * a + 2, by omega⟩ =
          (⟨4 * a + 1, by omega⟩ : Fin n) :=
        InsState.adjSwap_apply_right ⟨4 * a + 1, by omega⟩
      rw [hsw1, hsw2, ih'.1, ih'.2]
      by_cases hp : cnt r % 2 = 0
      · have hp' : (cnt r + 1) % 2 ≠ 0 := by omega
        simp [hp, hp']
      · have hp' : (cnt r + 1) % 2 = 0 := by omega
        simp [hp, hp']
    · simp only [h1, ↓reduceIte, add_zero]
      have hne1 : (ω k).val ≠ 4 * a + 1 := fun hv ↦ h1 (Fin.ext hv)
      have hsw1 : adjSwap (ω k) ⟨4 * a + 1, by omega⟩ = ⟨4 * a + 1, by omega⟩ :=
        InsState.adjSwap_apply_of_ne (ω k) (by dsimp; omega) (by dsimp; omega)
      have hsw2 : adjSwap (ω k) ⟨4 * a + 2, by omega⟩ = ⟨4 * a + 2, by omega⟩ :=
        InsState.adjSwap_apply_of_ne (ω k) (by dsimp; omega) (by dsimp; omega)
      rw [hsw1, hsw2, ih'.1, ih'.2]
      exact ⟨rfl, rfl⟩

/-- Deterministic heart of Lemma 4: every untouchable 4-tuple whose swap counts equal `(0, 2, 0)`
produces a good swap at one of the two times `4a + 1` is swapped; hence `goodTupleCount ≤ G`. -/
theorem goodTupleCount_le_goodSwapCount {n L : ℕ} (s₀ : InsState n)
    (ω : Fin L → Fin (n - 1)) :
    goodTupleCount s₀ L (binCount ω) ≤
      s₀.goodSwapCount (InsState.extendSwaps s₀.two_le ω) 0 L := by
  classical
  let goodA : Finset ℕ := (untouchableTuples s₀ L).filter fun a ↦
    ∃ (h0 : 4 * a < n - 1) (h1 : 4 * a + 1 < n - 1) (h2 : 4 * a + 2 < n - 1),
      binCount ω ⟨4 * a, h0⟩ = 0 ∧ binCount ω ⟨4 * a + 1, h1⟩ = 2 ∧
      binCount ω ⟨4 * a + 2, h2⟩ = 0
  have hex_good : ∀ a ∈ goodA, ∃ t ∈ Finset.Ico 0 L,
      (s₀.run (InsState.extendSwaps s₀.two_le ω) t).isGoodSwap
        (InsState.extendSwaps s₀.two_le ω t) = true ∧
      (InsState.extendSwaps s₀.two_le ω t).val = 4 * a + 1 := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rcases ha with ⟨hunt, h0, h1, h2, hz0, hz1, hz2⟩
    have ha_lt : a < n / 4 := Finset.mem_range.mp (Finset.mem_filter.mp hunt).1
    have ha4 : 4 * a + 3 < n := by omega
    have hunt_pred := (Finset.mem_filter.mp hunt).2
    let idx1 : Fin (n - 1) := ⟨4 * a + 1, h1⟩
    let S1 : Finset (Fin L) := Finset.univ.filter fun k : Fin L ↦ ω k = idx1
    have hS1_card : S1.card = 2 := by rw [← binCount_eq_card]; exact hz1
    obtain ⟨k₁, k₂, hne, hS1_eq⟩ := Finset.card_eq_two.mp hS1_card
    have hk₁_mem : k₁ ∈ S1 := by rw [hS1_eq]; simp
    have hk₂_mem : k₂ ∈ S1 := by rw [hS1_eq]; simp
    have hω₁ : ω k₁ = idx1 := (Finset.mem_filter.mp hk₁_mem).2
    have hω₂ : ω k₂ = idx1 := (Finset.mem_filter.mp hk₂_mem).2
    -- Order `t₁ < t₂` so `cnt t₁ = 0` and `cnt t₂ = 1`.
    let t₁ : Fin L := if k₁ < k₂ then k₁ else k₂
    let t₂ : Fin L := if k₁ < k₂ then k₂ else k₁
    have ht_lt : t₁ < t₂ := by
      dsimp only [t₁, t₂]
      rcases lt_or_gt_of_ne hne with h | h
      · simp [h]
      · simp [not_lt.mpr (le_of_lt h), h]
    have hωt₁ : ω t₁ = idx1 := by dsimp only [t₁]; split_ifs <;> assumption
    have hωt₂ : ω t₂ = idx1 := by dsimp only [t₂]; split_ifs <;> assumption
    have hS1_t : S1 = {t₁, t₂} := by
      rw [hS1_eq]; dsimp only [t₁, t₂]; split_ifs
      · rfl
      · exact Finset.pair_comm k₁ k₂
    let cnt : ℕ → ℕ := fun r ↦
      ((Finset.univ : Finset (Fin L)).filter fun k ↦
        k.val < r ∧ ω k = ⟨4 * a + 1, by omega⟩).card
    have hcnt₁ : cnt t₁.val = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro m hm
      have hm' := (Finset.mem_filter.mp hm).2
      have hmS : m ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'.2⟩
      rw [hS1_t, Finset.mem_insert, Finset.mem_singleton] at hmS
      rcases hmS with rfl | rfl
      · exact lt_irrefl _ hm'.1
      · exact lt_asymm ht_lt hm'.1
    have hcnt₂ : cnt t₂.val = 1 := by
      have hset : (Finset.univ.filter fun m : Fin L ↦ m.val < t₂.val ∧ ω m = idx1) = {t₁} := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro ⟨hlt, hωm⟩
          have hmS : m ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hωm⟩
          rw [hS1_t, Finset.mem_insert, Finset.mem_singleton] at hmS
          rcases hmS with rfl | rfl
          · rfl
          · exact absurd hlt (lt_irrefl _)
        · rintro rfl
          exact ⟨ht_lt, hωt₁⟩
      exact (congrArg Finset.card hset).trans (Finset.card_singleton t₁)
    have hpar := l'_pair_parity s₀ ω ha4 hz0 hz2
    have hpar₁ := hpar t₁.val (le_of_lt t₁.isLt)
    have hpar₂ := hpar t₂.val (le_of_lt t₂.isLt)
    dsimp only [cnt] at hcnt₁ hcnt₂
    dsimp only at hpar₁ hpar₂
    simp only [hcnt₁, Nat.zero_mod, ↓reduceIte] at hpar₁
    simp only [hcnt₂, Nat.one_mod, one_ne_zero, ↓reduceIte] at hpar₂
    let u := s₀.l' ⟨4 * a + 1, by omega⟩
    let v := s₀.l' ⟨4 * a + 2, by omega⟩
    let xu := s₀.l.symm u
    let xv := s₀.l.symm v
    have hxu_not : xu ∉ touchedSet s₀ L := hunt_pred ⟨1, by omega⟩ (by omega)
    have hxv_not : xv ∉ touchedSet s₀ L := hunt_pred ⟨2, by omega⟩ (by omega)
    have hl_symm_eq : ∀ (r : ℕ) (hr : r < L),
        ((s₀.run (InsState.extendSwaps s₀.two_le ω) r).compStep.l).symm u = xu ∧
        ((s₀.run (InsState.extendSwaps s₀.two_le ω) r).compStep.l).symm v = xv := by
      intro r hr
      have hu := untouched_compStep_l_eq s₀ (InsState.extendSwaps s₀.two_le ω) hr hxu_not
      have hv := untouched_compStep_l_eq s₀ (InsState.extendSwaps s₀.two_le ω) hr hxv_not
      simp only [xu, xv, Equiv.apply_symm_apply] at hu hv
      exact ⟨((s₀.run _ r).compStep.l).symm_apply_eq.mpr hu.symm,
        ((s₀.run _ r).compStep.l).symm_apply_eq.mpr hv.symm⟩
    have hperm_symm : ∀ (r : ℕ) (y : Fin n),
        (s₀.run (InsState.extendSwaps s₀.two_le ω) r).compStep.perm.symm y =
        (s₀.run (InsState.extendSwaps s₀.two_le ω) r).compStep.l.symm
          ((s₀.runFin ω r).l' y) := by
      intro r y
      rw [InsState.perm_symm_apply, InsState.compStep_l', InsState.runFin_eq]
    have hne_uv : xu ≠ xv := by
      intro heq
      have huv : u = v := s₀.l.symm.injective heq
      have hfin : (⟨4 * a + 1, by omega⟩ : Fin n) = ⟨4 * a + 2, by omega⟩ := s₀.l'.injective huv
      have := congrArg Fin.val hfin
      dsimp at this
      omega
    rcases lt_or_gt_of_ne hne_uv with hlt_uv | hgt_uv
    · -- `xu < xv`: step `t₂` is a good swap!
      refine ⟨t₂.val, Finset.mem_Ico.mpr ⟨Nat.zero_le _, t₂.isLt⟩, ?_, ?_⟩
      · have hext : InsState.extendSwaps s₀.two_le ω t₂.val = idx1 := by
          rw [InsState.extendSwaps_of_lt _ _ t₂.isLt]; exact hωt₂
        rw [hext, InsState.isGoodSwap_eq_true_iff, hperm_symm, hperm_symm]
        have h1' : (s₀.runFin ω t₂.val).l' ⟨idx1.val + 1, by omega⟩ = u := by
          simpa [idx1] using hpar₂.2
        have h2' : (s₀.runFin ω t₂.val).l' ⟨idx1.val, by omega⟩ = v := by
          simpa [idx1] using hpar₂.1
        rw [h1', h2', (hl_symm_eq t₂.val t₂.isLt).1, (hl_symm_eq t₂.val t₂.isLt).2]
        exact hlt_uv
      · rw [InsState.extendSwaps_of_lt _ _ t₂.isLt, hωt₂]
    · -- `xv < xu`: step `t₁` is a good swap!
      refine ⟨t₁.val, Finset.mem_Ico.mpr ⟨Nat.zero_le _, t₁.isLt⟩, ?_, ?_⟩
      · have hext : InsState.extendSwaps s₀.two_le ω t₁.val = idx1 := by
          rw [InsState.extendSwaps_of_lt _ _ t₁.isLt]; exact hωt₁
        rw [hext, InsState.isGoodSwap_eq_true_iff, hperm_symm, hperm_symm]
        have h1' : (s₀.runFin ω t₁.val).l' ⟨idx1.val + 1, by omega⟩ = v := by
          simpa [idx1] using hpar₁.2
        have h2' : (s₀.runFin ω t₁.val).l' ⟨idx1.val, by omega⟩ = u := by
          simpa [idx1] using hpar₁.1
        rw [h1', h2', (hl_symm_eq t₁.val t₁.isLt).1, (hl_symm_eq t₁.val t₁.isLt).2]
        exact hgt_uv
      · rw [InsState.extendSwaps_of_lt _ _ t₁.isLt, hωt₁]
  -- Injection from `goodA` into the good-swap steps in `[0, L)`.
  let pick : ℕ → ℕ := fun a ↦ if ha : a ∈ goodA then (hex_good a ha).choose else 0
  rw [InsState.goodSwapCount_eq_card]
  have hcard : goodA.card ≤
      ((Finset.Ico 0 L).filter fun t ↦
        (s₀.run (InsState.extendSwaps s₀.two_le ω) t).isGoodSwap
          (InsState.extendSwaps s₀.two_le ω t) = true).card := by
    refine Finset.card_le_card_of_injOn pick ?_ ?_
    · intro a ha
      have ha' : a ∈ goodA := ha
      have hspec := (hex_good a ha').choose_spec
      simp only [Finset.mem_coe, Finset.mem_filter, pick, ha', ↓reduceDIte]
      exact ⟨hspec.1, hspec.2.1⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      have ha₁' : a₁ ∈ goodA := ha₁
      have ha₂' : a₂ ∈ goodA := ha₂
      have h1 := (hex_good a₁ ha₁').choose_spec
      have h2 := (hex_good a₂ ha₂').choose_spec
      simp only [pick, ha₁', ha₂', ↓reduceDIte] at heq
      have hv1 := h1.2.2
      have hv2 := h2.2.2
      rw [heq] at hv1
      omega
  exact hcard

/-! ### Single-Epoch Exponential Probability Bound -/

/-- Under `poissonPiMeasure (n - 1) r`, disjoint coordinate blocks `(4a, 4a+1, 4a+2)` give
mutually independent indicator random variables, each having probability `e^{-3r} * r^2 / 2`. -/
private lemma goodTupleCount_poisson_tail {n L : ℕ} (hn : 64 ≤ n) (hL : L = n / 32)
    (s₀ : InsState n) :
    let r : ℝ≥0 := ⟨(L : ℝ) / ((n - 1 : ℕ) : ℝ), by positivity⟩
    (poissonPiMeasure (n - 1) r).real
      {y | ((goodTupleCount s₀ L y : ℕ) : ℝ) ≤ (n : ℝ) / 400000} ≤
      Real.exp (-((n : ℝ) / 4000000000)) := by
  intro r
  have hU_card : n / 16 ≤ (untouchableTuples s₀ L).card := by
    have hge := card_untouchableTuples_ge s₀ L
    omega
  let U : Finset ℕ := untouchableTuples s₀ L
  let k := U.card
  have hk_ge : n / 16 ≤ k := hU_card
  have hk_pos : 0 < k := by omega
  let e : Fin k ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  -- For each `j : Fin k`, the tuple index `a = (e j).val` satisfies `4*a + 2 < n - 1`.
  have ha_lt : ∀ j : Fin k, 4 * (e j).val + 2 < n - 1 := by
    intro j
    have hmem : (e j).val ∈ Finset.range (n / 4) := (Finset.mem_filter.mp (e j).property).1
    have hlt := Finset.mem_range.mp hmem
    omega
  let A : Fin k → Set (Fin (n - 1) → ℕ) := fun j ↦
    {y | y ⟨4 * (e j).val, by have := ha_lt j; omega⟩ = 0 ∧
         y ⟨4 * (e j).val + 1, by have := ha_lt j; omega⟩ = 2 ∧
         y ⟨4 * (e j).val + 2, by have := ha_lt j; omega⟩ = 0}
  -- Each `A j` is a measurable rectangle in `Measure.pi`, with measure `exp (-3r) * r^2 / 2`.
  have hA_rect : ∀ j : Fin k, A j = Set.univ.pi (fun i : Fin (n - 1) ↦
      if i.val = 4 * (e j).val then ({0} : Set ℕ)
      else if i.val = 4 * (e j).val + 1 then ({2} : Set ℕ)
      else if i.val = 4 * (e j).val + 2 then ({0} : Set ℕ)
      else Set.univ) := by
    intro j
    ext y
    simp only [A, Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · rintro ⟨h0, h1, h2⟩ i
      split_ifs with c0 c1 c2
      · exact Set.mem_singleton_iff.mpr (by
          rw [show i = ⟨4 * (e j).val, by have := ha_lt j; omega⟩ from Fin.ext c0]; exact h0)
      · exact Set.mem_singleton_iff.mpr (by
          rw [show i = ⟨4 * (e j).val + 1, by have := ha_lt j; omega⟩ from Fin.ext c1]; exact h1)
      · exact Set.mem_singleton_iff.mpr (by
          rw [show i = ⟨4 * (e j).val + 2, by have := ha_lt j; omega⟩ from Fin.ext c2]; exact h2)
      · exact Set.mem_univ _
    · intro hall
      refine ⟨?_, ?_, ?_⟩
      · have := hall ⟨4 * (e j).val, by have := ha_lt j; omega⟩
        simpa using this
      · have := hall ⟨4 * (e j).val + 1, by have := ha_lt j; omega⟩
        simp only [Nat.add_eq_left, one_ne_zero, ↓reduceIte, Set.mem_singleton_iff] at this
        exact this
      · have := hall ⟨4 * (e j).val + 2, by have := ha_lt j; omega⟩
        simp only [Nat.add_eq_left, OfNat.ofNat_ne_zero, ↓reduceIte,
          show 4 * (e j).val + 2 ≠ 4 * (e j).val + 1 by omega, Set.mem_singleton_iff] at this
        exact this
  let μ := poissonPiMeasure (n - 1) r
  have hA_meas : ∀ j : Fin k, μ (A j) =
      ProbabilityTheory.poissonMeasure r {0} *
      ProbabilityTheory.poissonMeasure r {2} *
      ProbabilityTheory.poissonMeasure r {0} := by
    intro j
    rw [hA_rect j]
    exact (poissonPiMeasure_pi (n - 1) r _).trans (by
      let i0 : Fin (n - 1) := ⟨4 * (e j).val, by have := ha_lt j; omega⟩
      let i1 : Fin (n - 1) := ⟨4 * (e j).val + 1, by have := ha_lt j; omega⟩
      let i2 : Fin (n - 1) := ⟨4 * (e j).val + 2, by have := ha_lt j; omega⟩
      have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
      have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
      have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
      have hrest : ∀ i ∈ (Finset.univ : Finset (Fin (n - 1))),
          i ∉ ({i0, i1, i2} : Finset (Fin (n - 1))) →
          ProbabilityTheory.poissonMeasure r
            (if i.val = 4 * (e j).val then {0}
             else if i.val = 4 * (e j).val + 1 then {2}
             else if i.val = 4 * (e j).val + 2 then {0}
             else Set.univ) = 1 := by
        intro i _ hni
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hni
        have c0 : i.val ≠ 4 * (e j).val := fun h ↦ hni.1 (Fin.ext h)
        have c1 : i.val ≠ 4 * (e j).val + 1 := fun h ↦ hni.2.1 (Fin.ext h)
        have c2 : i.val ≠ 4 * (e j).val + 2 := fun h ↦ hni.2.2 (Fin.ext h)
        simp [c0, c1, c2]
      rw [← Finset.prod_subset (Finset.subset_univ {i0, i1, i2}) hrest]
      rw [Finset.prod_insert (by simp [h01, h02]), Finset.prod_insert (by simp [h12]),
        Finset.prod_singleton]
      have c10 : i1.val ≠ 4 * (e j).val := by simp [i1]
      have c20 : i2.val ≠ 4 * (e j).val := by simp [i2]
      have c21 : i2.val ≠ 4 * (e j).val + 1 := by simp [i2]
      simp only [i0, i1, i2, ↓reduceIte, c10, c20, c21]
      ring)
  -- Mutual independence of `{A j}` via `Measure.pi_pi` on disjoint blocks.
  have hA_indep : ProbabilityTheory.iIndepSet A μ := by
    rw [ProbabilityTheory.iIndepSet_iff]
    intro s f hf
    -- Each `f j` is in `generateFrom {A j}`, so it is `∅`, `A j`, `(A j)ᶜ`, or `Set.univ`.
    -- Even simpler: show `iIndepFun` of the triple-projections `(y (4a), y (4a+1), y (4a+2))`!
    -- Actually prove `iIndepSet` directly from `Measure.pi_pi` on the finite subset `s`!
    have hgen : ∀ j ∈ s, f j = ∅ ∨ f j = Set.univ ∨ f j = A j ∨ f j = (A j)ᶜ := by
      intro j hj
      have hmj : MeasurableSet[MeasurableSpace.generateFrom {A j}] (f j) := hf j hj
      generalize hS : f j = S at hmj ⊢
      clear hS
      induction hmj with
      | basic u hu =>
        rw [Set.mem_singleton_iff] at hu
        exact Or.inr (Or.inr (Or.inl hu))
      | empty => exact Or.inl rfl
      | compl u _ ih =>
        rcases ih with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl Set.compl_empty)
        · exact Or.inl Set.compl_univ
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inr (Or.inl (compl_compl _)))
      | iUnion g _ ih =>
        by_cases hA : ∃ m, g m = Set.univ
        · rcases hA with ⟨m, hm⟩
          right; left
          exact Set.eq_univ_of_univ_subset (hm ▸ Set.subset_iUnion g m)
        · by_cases hboth : (∃ m, g m = A j) ∧ (∃ m, g m = (A j)ᶜ)
          · rcases hboth with ⟨⟨m1, hm1⟩, ⟨m2, hm2⟩⟩
            right; left
            ext y
            simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
            by_cases hy : y ∈ A j
            · exact ⟨m1, hm1 ▸ hy⟩
            · exact ⟨m2, hm2 ▸ hy⟩
          · by_cases h1 : ∃ m, g m = A j
            · right; right; left
              ext y
              simp only [Set.mem_iUnion]
              constructor
              · rintro ⟨m, hm⟩
                rcases ih m with h | h | h | h
                · rw [h] at hm; exact False.elim hm
                · exact absurd ⟨m, h⟩ hA
                · rwa [h] at hm
                · exact absurd ⟨h1, ⟨m, h⟩⟩ hboth
              · intro hy
                rcases h1 with ⟨m, hm⟩
                exact ⟨m, hm ▸ hy⟩
            · by_cases h2 : ∃ m, g m = (A j)ᶜ
              · right; right; right
                ext y
                simp only [Set.mem_iUnion]
                constructor
                · rintro ⟨m, hm⟩
                  rcases ih m with h | h | h | h
                  · rw [h] at hm; exact False.elim hm
                  · exact absurd ⟨m, h⟩ hA
                  · exact absurd ⟨m, h⟩ h1
                  · rwa [h] at hm
                · intro hy
                  rcases h2 with ⟨m, hm⟩
                  exact ⟨m, hm ▸ hy⟩
              · left
                ext y
                simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
                intro m hm
                rcases ih m with h | h | h | h
                · rw [h] at hm; exact hm
                · exact hA ⟨m, h⟩
                · exact h1 ⟨m, h⟩
                · exact h2 ⟨m, h⟩
    -- Prove by induction on `s` using inclusion-exclusion for complements, starting from the base
    -- intersection of `A j` sets (which factors directly by `Measure.pi_pi`!).
    have hbiInter_A : ∀ t : Finset (Fin k), μ (⋂ j ∈ t, A j) = ∏ j ∈ t, μ (A j) := by
      intro t
      have hrect_t : (⋂ j ∈ t, A j) = Set.univ.pi (fun i : Fin (n - 1) ↦
          if ∃ j ∈ t, i.val = 4 * (e j).val then ({0} : Set ℕ)
          else if ∃ j ∈ t, i.val = 4 * (e j).val + 1 then ({2} : Set ℕ)
          else if ∃ j ∈ t, i.val = 4 * (e j).val + 2 then ({0} : Set ℕ)
          else Set.univ) := by
        ext y
        simp only [Set.mem_iInter, Set.mem_univ_pi]
        constructor
        · intro hall i
          split_ifs with h0 h1 h2
          · rcases h0 with ⟨j, hj, hij⟩
            have := hall j hj; rw [hA_rect j] at this
            have hi := this i (Set.mem_univ i)
            simpa [hij] using hi
          · rcases h1 with ⟨j, hj, hij⟩
            have := hall j hj; rw [hA_rect j] at this
            have hi := this i (Set.mem_univ i)
            have c0 : i.val ≠ 4 * (e j).val := by omega
            simpa [c0, hij] using hi
          · rcases h2 with ⟨j, hj, hij⟩
            have := hall j hj; rw [hA_rect j] at this
            have hi := this i (Set.mem_univ i)
            have c0 : i.val ≠ 4 * (e j).val := by omega
            have c1 : i.val ≠ 4 * (e j).val + 1 := by omega
            simpa [c0, c1, hij] using hi
          · exact Set.mem_univ _
        · intro hpi j hj
          rw [hA_rect j]
          intro i _
          have hi := hpi i
          dsimp only
          split_ifs with c0 c1 c2
          · have hex : ∃ j' ∈ t, i.val = 4 * (e j').val := ⟨j, hj, c0⟩
            simpa [hex] using hi
          · have hex1 : ∃ j' ∈ t, i.val = 4 * (e j').val + 1 := ⟨j, hj, c1⟩
            have hnot0 : ¬ ∃ j' ∈ t, i.val = 4 * (e j').val := by
              rintro ⟨j', _, hj'⟩; omega
            simpa [hnot0, hex1] using hi
          · have hex2 : ∃ j' ∈ t, i.val = 4 * (e j').val + 2 := ⟨j, hj, c2⟩
            have hnot0 : ¬ ∃ j' ∈ t, i.val = 4 * (e j').val := by
              rintro ⟨j', _, hj'⟩; omega
            have hnot1 : ¬ ∃ j' ∈ t, i.val = 4 * (e j').val + 1 := by
              rintro ⟨j', _, hj'⟩; omega
            simpa [hnot0, hnot1, hex2] using hi
          · exact Set.mem_univ _
      rw [hrect_t, poissonPiMeasure_pi]
      let block : Fin k → Finset (Fin (n - 1)) := fun j ↦
        {⟨4 * (e j).val, by have := ha_lt j; omega⟩,
         ⟨4 * (e j).val + 1, by have := ha_lt j; omega⟩,
         ⟨4 * (e j).val + 2, by have := ha_lt j; omega⟩}
      have hdisj_blk : Set.PairwiseDisjoint (t : Set (Fin k)) block := by
        intro j₁ _ j₂ _ hne
        change Disjoint (block j₁) (block j₂)
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        have hene : (e j₁).val ≠ (e j₂).val := fun h ↦ hne (e.injective (Subtype.ext h))
        simp only [block, Finset.mem_insert, Finset.mem_singleton] at hi1 hi2
        rcases hi1 with rfl | rfl | rfl <;> rcases hi2 with h | h | h <;>
          (have := congrArg Fin.val h; dsimp at this; omega)
      have hrest : ∀ i ∈ (Finset.univ : Finset (Fin (n - 1))), i ∉ t.biUnion block →
          ProbabilityTheory.poissonMeasure r
            (if ∃ j ∈ t, i.val = 4 * (e j).val then {0}
             else if ∃ j ∈ t, i.val = 4 * (e j).val + 1 then {2}
             else if ∃ j ∈ t, i.val = 4 * (e j).val + 2 then {0}
             else Set.univ) = 1 := by
        intro i _ hni
        have hnot0 : ¬ ∃ j ∈ t, i.val = 4 * (e j).val := by
          rintro ⟨j, hj, hij⟩
          apply hni
          exact Finset.mem_biUnion.mpr ⟨j, hj, by simp [block, Fin.ext_iff, hij]⟩
        have hnot1 : ¬ ∃ j ∈ t, i.val = 4 * (e j).val + 1 := by
          rintro ⟨j, hj, hij⟩
          apply hni
          exact Finset.mem_biUnion.mpr ⟨j, hj, by simp [block, Fin.ext_iff, hij]⟩
        have hnot2 : ¬ ∃ j ∈ t, i.val = 4 * (e j).val + 2 := by
          rintro ⟨j, hj, hij⟩
          apply hni
          exact Finset.mem_biUnion.mpr ⟨j, hj, by simp [block, Fin.ext_iff, hij]⟩
        simp [hnot0, hnot1, hnot2]
      rw [← Finset.prod_subset (Finset.subset_univ (t.biUnion block)) hrest,
        Finset.prod_biUnion hdisj_blk]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [hA_meas j]
      let i0 : Fin (n - 1) := ⟨4 * (e j).val, by have := ha_lt j; omega⟩
      let i1 : Fin (n - 1) := ⟨4 * (e j).val + 1, by have := ha_lt j; omega⟩
      let i2 : Fin (n - 1) := ⟨4 * (e j).val + 2, by have := ha_lt j; omega⟩
      have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
      have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
      have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
      change (∏ i ∈ ({i0, i1, i2} : Finset (Fin (n - 1))), _) = _
      rw [Finset.prod_insert (by simp [h01, h02]), Finset.prod_insert (by simp [h12]),
        Finset.prod_singleton]
      have hex0 : ∃ j' ∈ t, i0.val = 4 * (e j').val := ⟨j, hj, rfl⟩
      have hnot10 : ¬ ∃ j' ∈ t, i1.val = 4 * (e j').val := by
        rintro ⟨j', _, h⟩; simp [i1] at h; omega
      have hex1 : ∃ j' ∈ t, i1.val = 4 * (e j').val + 1 := ⟨j, hj, rfl⟩
      have hnot20 : ¬ ∃ j' ∈ t, i2.val = 4 * (e j').val := by
        rintro ⟨j', _, h⟩; simp [i2] at h; omega
      have hnot21 : ¬ ∃ j' ∈ t, i2.val = 4 * (e j').val + 1 := by
        rintro ⟨j', _, h⟩; simp [i2] at h; omega
      have hex2 : ∃ j' ∈ t, i2.val = 4 * (e j').val + 2 := ⟨j, hj, rfl⟩
      simp only [hex0, hnot10, hex1, hnot20, hnot21, hex2, ↓reduceIte]
      ring
    -- Induct on `s` using `hgen` and `hbiInter_A` via `μ (S ∩ (A j)ᶜ) = μ S - μ (S ∩ A j)`.
    -- Actually generalize to arbitrary finite subset `s` and any `t` disjoint from `s`:
    suffices hcompl : ∀ (s t : Finset (Fin k)), Disjoint s t →
        (∀ j ∈ s, f j = ∅ ∨ f j = Set.univ ∨ f j = A j ∨ f j = (A j)ᶜ) →
        μ ((⋂ j ∈ s, f j) ∩ ⋂ j ∈ t, A j) = (∏ j ∈ s, μ (f j)) * ∏ j ∈ t, μ (A j) by
      simpa using hcompl s ∅ (Finset.disjoint_empty_right s) hgen
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro t _ _
      simp [hbiInter_A t]
    | insert j s hjs ih =>
      intro t hdisj hgen'
      have hj_notin_t : j ∉ t := fun hjt ↦
        Finset.disjoint_left.mp hdisj (Finset.mem_insert_self j s) hjt
      have hdisj_s : Disjoint s t := Disjoint.mono_left (Finset.subset_insert j s) hdisj
      have hdisj_st : Disjoint s (insert j t) := by
        rw [Finset.disjoint_insert_right]
        exact ⟨hjs, hdisj_s⟩
      have hgen_s : ∀ j' ∈ s, f j' = ∅ ∨ f j' = Set.univ ∨ f j' = A j' ∨ f j' = (A j')ᶜ :=
        fun j' hj' ↦ hgen' j' (Finset.mem_insert_of_mem hj')
      rw [Finset.prod_insert hjs]
      have hInter : (⋂ j' ∈ insert j s, f j') ∩ (⋂ j' ∈ t, A j') =
          f j ∩ ((⋂ j' ∈ s, f j') ∩ (⋂ j' ∈ t, A j')) := by
        ext y; simp [and_assoc]
      rw [hInter]
      rcases hgen' j (Finset.mem_insert_self j s) with hfj | hfj | hfj | hfj
      · rw [hfj]; simp
      · rw [hfj, Set.univ_inter, measure_univ, one_mul]
        exact ih t hdisj_s hgen_s
      · rw [hfj]
        have hrew : A j ∩ ((⋂ j' ∈ s, f j') ∩ ⋂ j' ∈ t, A j') =
            (⋂ j' ∈ s, f j') ∩ ⋂ j' ∈ insert j t, A j' := by
          ext y; simp; tauto
        rw [hrew, ih (insert j t) hdisj_st hgen_s, Finset.prod_insert hj_notin_t]
        ring
      · rw [hfj]
        let S : Set (Fin (n - 1) → ℕ) := (⋂ j' ∈ s, f j') ∩ ⋂ j' ∈ t, A j'
        have hS_eq : (A j)ᶜ ∩ S = S \ A j := by ext y; simp [and_comm]
        have hS_inter : S ∩ A j = (⋂ j' ∈ s, f j') ∩ ⋂ j' ∈ insert j t, A j' := by
          ext y; simp [S]; tauto
        have hS_meas := ih t hdisj_s hgen_s
        have hSA_meas : μ (S ∩ A j) = (∏ j' ∈ s, μ (f j')) * (μ (A j) * ∏ j' ∈ t, μ (A j')) := by
          rw [hS_inter, ih (insert j t) hdisj_st hgen_s, Finset.prod_insert hj_notin_t]
        have hadd := measure_inter_add_sdiff (μ := μ) S (show MeasurableSet (A j) from .of_discrete)
        have hfin : μ (S ∩ A j) ≠ ⊤ := measure_ne_top _ _
        have hcompl_Aj : μ (A j)ᶜ = 1 - μ (A j) := by
          rw [measure_compl .of_discrete (measure_ne_top _ _), measure_univ]
        have hsub_eq : μ (S \ A j) = μ S - μ (S ∩ A j) := by
          rw [← hadd, ENNReal.add_sub_cancel_left hfin]
        rw [hS_eq, hsub_eq, hS_meas, hSA_meas, hcompl_Aj]
        have hfin1 : ∏ j' ∈ s, μ (f j') ≠ ⊤ := by
          refine ENNReal.prod_ne_top fun j' _ ↦ measure_ne_top _ _
        have hfin2 : ∏ j' ∈ t, μ (A j') ≠ ⊤ := by
          refine ENNReal.prod_ne_top fun j' _ ↦ measure_ne_top _ _
        have hle1 : μ (A j) ≤ 1 := by
          calc μ (A j) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
            _ = 1 := measure_univ
        -- Arithmetic in `ℝ≥0∞`: `(1 - a) * P = P - a * P`
        set P := (∏ j' ∈ s, μ (f j')) * ∏ j' ∈ t, μ (A j')
        have hP : P ≠ ⊤ := ENNReal.mul_ne_top hfin1 hfin2
        have hrhs : (∏ j' ∈ s, μ (f j')) * (μ (A j) * ∏ j' ∈ t, μ (A j')) = μ (A j) * P := by
          dsimp only [P]; ring
        have hlhs : (1 - μ (A j)) * (∏ j' ∈ s, μ (f j')) * ∏ j' ∈ t, μ (A j') =
            (1 - μ (A j)) * P := by
          dsimp only [P]; ring
        rw [hrhs, hlhs, ENNReal.sub_mul (fun _ _ ↦ hP), one_mul]
  -- Apply Lemma 2 (`hoeffding_inequality_lower`) to the indicators `X j = (A j).indicator 1`.
  let X : Fin k → (Fin (n - 1) → ℕ) → ℝ := fun j ↦ (A j).indicator (fun _ ↦ (1 : ℝ))
  have hX_indep : ProbabilityTheory.iIndepFun X μ := hA_indep.iIndepFun_indicator
  have hX_meas : ∀ j, AEMeasurable (X j) μ := fun _ ↦ Measurable.aemeasurable .of_discrete
  have hX_bdd : ∀ j, ∀ᵐ y ∂μ, X j y ∈ Set.Icc (0 : ℝ) 1 := by
    intro j
    refine Filter.Eventually.of_forall fun y ↦ ?_
    by_cases hy : y ∈ A j <;> simp [X, hy]
  -- Compute `E[X j] = μ.real (A j) = exp (-3r) * r^2 / 2 ≥ 1 / 10000`.
  have hr_ge : (1 : ℝ) / 64 ≤ (r : ℝ) := by
    change (1 : ℝ) / 64 ≤ (L : ℝ) / ((n - 1 : ℕ) : ℝ)
    have hden : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ (by norm_num) hden]
    have hL_ge : n ≤ 64 * L := by omega
    have hL_real : (n : ℝ) ≤ 64 * (L : ℝ) := by exact_mod_cast hL_ge
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
    rw [hn1]
    linarith
  have hr_le : (r : ℝ) ≤ 1 / 31 := by
    change (L : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ 1 / 31
    have hden : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ hden (by norm_num)]
    have hL_le : 32 * L ≤ n := by omega
    have hL_real : 32 * (L : ℝ) ≤ (n : ℝ) := by exact_mod_cast hL_le
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
    rw [hn1]
    have hn64 : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hEX_ge : ∀ j : Fin k, (1 : ℝ) / 10000 ≤ ∫ y, X j y ∂μ := by
    intro j
    have hint : ∫ y, X j y ∂μ = μ.real (A j) := by
      rw [integral_indicator .of_discrete, setIntegral_const, smul_eq_mul, mul_one]
    rw [hint, measureReal_def, hA_meas j]
    simp only [ProbabilityTheory.poissonMeasure_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, mul_one, div_one, Nat.factorial_two, Nat.cast_ofNat]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    have hexp_ge : 28 / 31 ≤ Real.exp (-(3 * (r : ℝ))) := by
      have h1 := Real.add_one_le_exp (-(3 * (r : ℝ)))
      linarith
    have hprod : Real.exp (-(r : ℝ)) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ 2 / 2) *
        Real.exp (-(r : ℝ)) = Real.exp (-(3 * (r : ℝ))) * (r : ℝ) ^ 2 / 2 := by
      have he3 : Real.exp (-(r : ℝ)) * Real.exp (-(r : ℝ)) * Real.exp (-(r : ℝ)) =
          Real.exp (-(3 * (r : ℝ))) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc Real.exp (-(r : ℝ)) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ 2 / 2) *
            Real.exp (-(r : ℝ))
        _ = (Real.exp (-(r : ℝ)) * Real.exp (-(r : ℝ)) * Real.exp (-(r : ℝ))) *
            (r : ℝ) ^ 2 / 2 := by ring
        _ = Real.exp (-(3 * (r : ℝ))) * (r : ℝ) ^ 2 / 2 := by rw [he3]
    rw [hprod]
    have hr2 : (1 / 64 : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hsum_int : (k : ℝ) / 10000 ≤ ∫ y, (∑ j : Fin k, X j y) ∂μ := by
    have hX_int : ∀ j : Fin k, Integrable (X j) μ := fun j ↦
      Integrable.of_mem_Icc 0 1 (hX_meas j) (hX_bdd j)
    have hint_sum : ∀ s : Finset (Fin k),
        ∫ y, (∑ j ∈ s, X j y) ∂μ = ∑ j ∈ s, ∫ y, X j y ∂μ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        have hsum_int_s : Integrable (fun y ↦ ∑ j ∈ s, X j y) μ := by
          clear ih ha
          induction s using Finset.induction_on with
          | empty => simp
          | insert b t hb iht =>
            simp_rw [Finset.sum_insert hb]
            exact (hX_int b).add iht
        rw [integral_add (hX_int a) hsum_int_s, ih]
    rw [hint_sum Finset.univ]
    calc (k : ℝ) / 10000 = ∑ _j : Fin k, (1 : ℝ) / 10000 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ j : Fin k, ∫ y, X j y ∂μ := Finset.sum_le_sum fun j _ ↦ hEX_ge j
  -- Pointwise: `∑ j, X j y = goodTupleCount s₀ L y`.
  have hsum_eq : ∀ y : Fin (n - 1) → ℕ, (∑ j : Fin k, X j y) = (goodTupleCount s₀ L y : ℝ) := by
    intro y
    unfold goodTupleCount
    have h1 : ∑ j : Fin k, X j y =
        ((Finset.univ.filter fun j : Fin k ↦ y ∈ A j).card : ℝ) := by
      simp only [X, Set.indicator_apply]
      rw [Finset.sum_boole]
    rw [h1]
    congr 1
    refine Finset.card_bij (fun j _ ↦ (e j).val) ?_ ?_ ?_
    · intro j hj
      have hyA := (Finset.mem_filter.mp hj).2
      rw [Finset.mem_filter]
      exact ⟨(e j).property, ⟨by have := ha_lt j; omega, by have := ha_lt j; omega,
        ha_lt j, hyA.1, hyA.2.1, hyA.2.2⟩⟩
    · intro j₁ _ j₂ _ heq
      exact e.injective (Subtype.ext heq)
    · intro a ha
      rw [Finset.mem_filter] at ha
      refine ⟨e.symm ⟨a, ha.1⟩, ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases ha.2 with ⟨_, _, _, hz0, hz1, hz2⟩
      simp only [A, Set.mem_ofPred_eq, Equiv.apply_symm_apply]
      exact ⟨hz0, hz1, hz2⟩
  -- Apply lower-tail Hoeffding with `t = 1 / 20000`.
  have hhoeff := hoeffding_inequality_lower hX_indep hX_meas hX_bdd
    (t := 1 / 20000) (by positivity)
  have hk_n20 : (n : ℝ) ≤ 20 * (k : ℝ) := by
    have hnat : n ≤ 20 * (n / 16) := by omega
    have h1 : (n : ℝ) ≤ 20 * ((n / 16 : ℕ) : ℝ) := by exact_mod_cast hnat
    have h2 : ((n / 16 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
    linarith
  have hsub_ev : {y : Fin (n - 1) → ℕ | ((goodTupleCount s₀ L y : ℕ) : ℝ) ≤ (n : ℝ) / 400000} ⊆
      {y | (∑ j : Fin k, X j y) ≤ (∫ y', (∑ j : Fin k, X j y') ∂μ) - (1 / 20000) * (k : ℝ)} := by
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy ⊢
    rw [hsum_eq y]
    linarith
  have hmeas_le : μ.real {y | ((goodTupleCount s₀ L y : ℕ) : ℝ) ≤ (n : ℝ) / 400000} ≤
      μ.real {y | (∑ j : Fin k, X j y) ≤
        (∫ y', (∑ j : Fin k, X j y') ∂μ) - (1 / 20000) * (k : ℝ)} :=
    measureReal_mono hsub_ev (measure_ne_top _ _)
  refine hmeas_le.trans (hhoeff.trans ?_)
  apply Real.exp_le_exp.mpr
  have hden : ∑ _j : Fin k, ((1 : ℝ) - 0) ^ 2 = (k : ℝ) := by
    simp
  rw [hden]
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hsimp : -2 * (k : ℝ) ^ 2 * (1 / 20000 : ℝ) ^ 2 / (k : ℝ) = -(k : ℝ) / 200000000 := by
    field_simp
    ring
  rw [hsimp]
  linarith

/-- Single-epoch exponential tail bound: starting from any state `s₀` (`n ≥ 64`), during an epoch
of `L = n / 32` random swaps, fewer than `n / 400000` swaps are good with probability at most
`e * √L * exp(-n / 4000000000)`. -/
theorem good_swaps_epoch_whp {n L : ℕ} (hn : 64 ≤ n) (hL : L = n / 32) (s₀ : InsState n) :
    swapProb n L (by omega)
      (fun ω ↦ ((s₀.goodSwapCount (InsState.extendSwaps s₀.two_le ω) 0 L : ℕ) : ℝ) ≤
        (n : ℝ) / 400000) ≤
      Real.exp 1 * Real.sqrt L * Real.exp (-((n : ℝ) / 4000000000)) := by
  have hLpos : 1 ≤ L := by omega
  have hn1 : 1 ≤ n - 1 := by omega
  have hmono : swapProb n L (by omega)
      (fun ω ↦ ((s₀.goodSwapCount (InsState.extendSwaps s₀.two_le ω) 0 L : ℕ) : ℝ) ≤
        (n : ℝ) / 400000) ≤
      ((ballsBinsPMF L (n - 1) hn1).toOuterMeasure
        {ω | ((goodTupleCount s₀ L (binCount ω) : ℕ) : ℝ) ≤ (n : ℝ) / 400000}).toReal := by
    rw [swapProb_eq_toOuterMeasure]
    have hpmf : swapSpacePMF n L (by omega) = ballsBinsPMF L (n - 1) hn1 := by
      let _ : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
      rw [swapSpacePMF_eq_uniformOfFintype, ballsBinsPMF_eq_uniformOfFintype]
    rw [hpmf]
    have hne : (ballsBinsPMF L (n - 1) hn1).toOuterMeasure
        {ω | ((goodTupleCount s₀ L (binCount ω) : ℕ) : ℝ) ≤ (n : ℝ) / 400000} ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt ?_ ENNReal.one_lt_top)
      calc (ballsBinsPMF L (n - 1) hn1).toOuterMeasure _
        _ ≤ (ballsBinsPMF L (n - 1) hn1).toOuterMeasure Set.univ :=
            (ballsBinsPMF L (n - 1) hn1).toOuterMeasure.mono (Set.subset_univ _)
        _ = 1 := by rw [PMF.toOuterMeasure_apply]; simpa using (ballsBinsPMF L (n - 1) hn1).tsum_coe
    refine ENNReal.toReal_mono hne ((ballsBinsPMF L (n - 1) hn1).toOuterMeasure.mono fun ω hω ↦ ?_)
    have hdet : ((goodTupleCount s₀ L (binCount ω) : ℕ) : ℝ) ≤
        ((s₀.goodSwapCount (InsState.extendSwaps s₀.two_le ω) 0 L : ℕ) : ℝ) := by
      exact_mod_cast goodTupleCount_le_goodSwapCount s₀ ω
    exact hdet.trans hω
  refine hmono.trans ?_
  have hpois := poisson_approximation hLpos hn1
    (fun z : Fin (n - 1) → ℕ ↦ ((goodTupleCount s₀ L z : ℕ) : ℝ) ≤ (n : ℝ) / 400000)
  refine hpois.trans ?_
  have htail := goodTupleCount_poisson_tail hn hL s₀
  exact mul_le_mul_of_nonneg_left htail (by positivity)

/-- Grid-epoch good-swap theorem: over a horizon of `T` steps partitioned into `K = T / L`
consecutive `L`-step epochs (`L = n / 32`, `n ≥ 64`), the probability that ANY epoch has
`≤ n / 400000` good swaps is at most `K * e * √L * exp(-n / 4000000000)`. -/
theorem good_swaps_grid_whp {n T : ℕ} (hn : 64 ≤ n) (s₀ : InsState n) :
    let L := n / 32
    let K := T / L
    swapProb n T (by omega)
      (fun ω ↦ ∃ g ∈ Finset.range K,
        ((s₀.goodSwapCount (InsState.extendSwaps s₀.two_le ω) (g * L) ((g + 1) * L) : ℕ) : ℝ) ≤
          (n : ℝ) / 400000) ≤
      (K : ℝ) * (Real.exp 1 * Real.sqrt L * Real.exp (-((n : ℝ) / 4000000000))) := by
  intro L K
  refine (swapProb_exists_finset_le (Finset.range K) _).trans ?_
  have hsum : ∑ g ∈ Finset.range K,
      swapProb n T (by omega)
        (fun ω ↦ ((s₀.goodSwapCount (InsState.extendSwaps s₀.two_le ω)
          (g * L) ((g + 1) * L) : ℕ) : ℝ) ≤ (n : ℝ) / 400000) ≤
      ∑ _g ∈ Finset.range K,
        (Real.exp 1 * Real.sqrt L * Real.exp (-((n : ℝ) / 4000000000))) := by
    refine Finset.sum_le_sum fun g hg ↦ ?_
    have hgK : g < K := Finset.mem_range.mp hg
    have hLpos : 0 < L := by omega
    have hleT : g * L + L ≤ T := by
      have h1 : (g + 1) * L ≤ K * L := Nat.mul_le_mul_right L (by omega)
      have h2 : K * L ≤ T := Nat.div_mul_le_self T L
      linarith
    have hstep_eq : ∀ (ω : Fin T → Fin (n - 1)),
        s₀.goodSwapCount (InsState.extendSwaps s₀.two_le ω) (g * L) ((g + 1) * L) =
        (s₀.runFin ω (g * L)).goodSwapCount
          (InsState.extendSwaps s₀.two_le fun k : Fin L ↦ ω ⟨g * L + k.val, by omega⟩) 0 L := by
      intro ω
      have hg1 : (g + 1) * L = g * L + L := by ring
      rw [InsState.goodSwapCount_eq_card, InsState.goodSwapCount_eq_card]
      refine Finset.card_bij (fun t _ ↦ t - g * L) ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_filter, Finset.mem_Ico] at ht
        rw [Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨Nat.zero_le _, by omega⟩, ?_⟩
        have hrun : s₀.run (InsState.extendSwaps s₀.two_le ω) t =
            (s₀.runFin ω (g * L)).run
              (InsState.extendSwaps s₀.two_le fun k : Fin L ↦ ω ⟨g * L + k.val, by omega⟩)
              (t - g * L) := by
          have hadd : t = g * L + (t - g * L) := by omega
          conv_lhs => rw [hadd, InsState.run_add]
          rw [InsState.runFin_eq]
          refine InsState.run_congr _ _ fun k hk ↦ ?_
          rw [InsState.extendSwaps_of_lt _ _ (show g * L + k < T by omega),
            InsState.extendSwaps_of_lt _ _ (show k < L by omega)]
        have hsw : InsState.extendSwaps s₀.two_le ω t =
            InsState.extendSwaps s₀.two_le (fun k : Fin L ↦ ω ⟨g * L + k.val, by omega⟩)
              (t - g * L) := by
          rw [InsState.extendSwaps_of_lt _ _ (show t < T by omega),
            InsState.extendSwaps_of_lt _ _ (show t - g * L < L by omega)]
          congr 1; apply Fin.ext; dsimp; omega
        rw [← hrun, ← hsw]
        exact ht.2
      · intro t₁ ht₁ t₂ ht₂ heq
        have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp ht₁).1).1
        have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp ht₂).1).1
        omega
      · intro k hk
        rw [Finset.mem_filter, Finset.mem_Ico] at hk
        refine ⟨g * L + k, ?_, by omega⟩
        rw [Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hrun : s₀.run (InsState.extendSwaps s₀.two_le ω) (g * L + k) =
            (s₀.runFin ω (g * L)).run
              (InsState.extendSwaps s₀.two_le fun j : Fin L ↦ ω ⟨g * L + j.val, by omega⟩) k := by
          rw [InsState.run_add, InsState.runFin_eq]
          refine InsState.run_congr _ _ fun j hj ↦ ?_
          rw [InsState.extendSwaps_of_lt _ _ (show g * L + j < T by omega),
            InsState.extendSwaps_of_lt _ _ (show j < L by omega)]
        have hsw : InsState.extendSwaps s₀.two_le ω (g * L + k) =
            InsState.extendSwaps s₀.two_le (fun j : Fin L ↦ ω ⟨g * L + j.val, by omega⟩) k := by
          rw [InsState.extendSwaps_of_lt _ _ (show g * L + k < T by omega),
            InsState.extendSwaps_of_lt _ _ (show k < L by omega)]
        rw [hrun, hsw]
        exact hk.2
    -- Restrict to prefix `g * L + L ≤ T` and condition on prefix `g * L`.
    let Q : (Fin (g * L + L) → Fin (n - 1)) → Prop := fun ω' ↦
      (((s₀.runFin ω' (g * L)).goodSwapCount
        (InsState.extendSwaps s₀.two_le fun k : Fin L ↦ ω' ⟨g * L + k.val, by omega⟩)
          0 L : ℕ) : ℝ) ≤
        (n : ℝ) / 400000
    have hrew : swapProb n T (by omega)
        (fun ω ↦ ((s₀.goodSwapCount (InsState.extendSwaps s₀.two_le ω)
          (g * L) ((g + 1) * L) : ℕ) : ℝ) ≤ (n : ℝ) / 400000) =
        swapProb n (g * L + L) (by omega) Q := by
      rw [← swapProb_restrict (by omega) hleT Q]
      congr 1; funext ω
      rw [hstep_eq ω]
      have hrun_eq : s₀.runFin ω (g * L) =
          s₀.runFin (fun k : Fin (g * L + L) ↦ ω ⟨k.val, by omega⟩) (g * L) := by
        rw [InsState.runFin_eq, InsState.runFin_eq]
        refine InsState.run_congr _ _ fun k hk ↦ ?_
        rw [InsState.extendSwaps_of_lt _ _ (show k < T by omega),
          InsState.extendSwaps_of_lt _ _ (show k < g * L + L by omega)]
      rw [hrun_eq]
    rw [hrew]
    refine swapProb_le_of_prefix_cond (by omega) Q fun ω₁ ↦ ?_
    let s₁ := s₀.runFin ω₁ (g * L)
    have heq_cond : (fun ω₂ : Fin L → Fin (n - 1) ↦ Q fun k ↦
        if hk : k.val < g * L then ω₁ ⟨k.val, hk⟩ else ω₂ ⟨k.val - g * L, by omega⟩) =
        (fun ω₂ : Fin L → Fin (n - 1) ↦
          ((s₁.goodSwapCount (InsState.extendSwaps s₁.two_le ω₂) 0 L : ℕ) : ℝ) ≤
            (n : ℝ) / 400000) := by
      funext ω₂
      dsimp only [Q]
      have hrun1 : s₀.runFin (fun k : Fin (g * L + L) ↦
          if hk : k.val < g * L then ω₁ ⟨k.val, hk⟩ else ω₂ ⟨k.val - g * L, by omega⟩) (g * L) =
          s₁ := by
        dsimp only [s₁]
        rw [InsState.runFin_eq, InsState.runFin_eq]
        refine InsState.run_congr _ _ fun k hk ↦ ?_
        rw [InsState.extendSwaps_of_lt _ _ (show k < g * L + L by omega),
          InsState.extendSwaps_of_lt _ _ hk]
        simp [hk]
      have hfun2 : (fun k : Fin L ↦
          (if hk : g * L + k.val < g * L then ω₁ ⟨g * L + k.val, hk⟩
           else ω₂ ⟨g * L + k.val - g * L, by omega⟩)) = ω₂ := by
        funext k
        have hnot : ¬ (g * L + k.val < g * L) := by omega
        simp only [hnot, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp; omega
      rw [hrun1, hfun2]
    rw [heq_cond]
    exact good_swaps_epoch_whp hn rfl s₁
  refine hsum.trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Deterministic consequence of all grid epochs having `> n / 400000` good swaps:
any subinterval `[a, b) ⊆ [0, K * L]` of length `b - a ≥ 3 * L` contains at least
`(1 / 40000) * (b - a)` good swaps! -/
theorem goodSwapCount_ge_of_grid {n L K a b : ℕ} (hn : 64 ≤ n) (hL : L = n / 32)
    (s₀ : InsState n) (ω : ℕ → Fin (n - 1))
    (hgrid : ∀ g ∈ Finset.range K,
      (n : ℝ) / 400000 < ((s₀.goodSwapCount ω (g * L) ((g + 1) * L) : ℕ) : ℝ))
    (hab : a + 3 * L ≤ b) (hbK : b ≤ K * L) :
    (1 / 40000 : ℝ) * ((b - a : ℕ) : ℝ) ≤ ((s₀.goodSwapCount ω a b : ℕ) : ℝ) := by
  have hLpos : 0 < L := by omega
  let g₁ := (a + L - 1) / L
  let g₂ := b / L
  have hg₁ : a ≤ g₁ * L := by
    have hmod := Nat.div_add_mod (a + L - 1) L
    have hlt := Nat.mod_lt (a + L - 1) hLpos
    have hmul : g₁ * L = L * g₁ := mul_comm _ _
    dsimp only [g₁] at hmul ⊢
    omega
  have hg₁_ub : g₁ * L ≤ a + L - 1 := Nat.div_mul_le_self (a + L - 1) L
  have hg₂ : g₂ * L ≤ b := Nat.div_mul_le_self b L
  have hg₂_lb : b < (g₂ + 1) * L := by
    have hmod := Nat.div_add_mod b L
    have hlt := Nat.mod_lt b hLpos
    have hmul : (g₂ + 1) * L = L * g₂ + L := by ring
    dsimp only [g₂] at hmul ⊢
    omega
  have hg₂_le_K : g₂ ≤ K := by
    have : g₂ * L ≤ K * L := hg₂.trans hbK
    exact Nat.le_of_mul_le_mul_right this hLpos
  have hg_diff : b - a ≤ 3 * ((g₂ - g₁) * L) := by
    have hg₂_eq : (g₂ + 1) * L = g₂ * L + L := by ring
    have h1 : g₁ * L ≤ g₂ * L := by omega
    have h2 : (g₂ - g₁) * L = g₂ * L - g₁ * L := Nat.mul_sub_right_distrib g₂ g₁ L
    omega
  -- Sum good swaps over disjoint complete grid epochs `g ∈ [g₁, g₂)`.
  have hsum_le : ∑ g ∈ Finset.Ico g₁ g₂, s₀.goodSwapCount ω (g * L) ((g + 1) * L) ≤
      s₀.goodSwapCount ω a b := by
    simp_rw [InsState.goodSwapCount_eq_card]
    rw [← Finset.card_biUnion]
    · refine Finset.card_le_card fun t ht ↦ ?_
      rcases Finset.mem_biUnion.mp ht with ⟨g, hg, htg⟩
      rw [Finset.mem_Ico] at hg
      rw [Finset.mem_filter, Finset.mem_Ico] at htg ⊢
      refine ⟨⟨?_, ?_⟩, htg.2⟩
      · have : g₁ * L ≤ g * L := Nat.mul_le_mul_right L hg.1
        omega
      · have : (g + 1) * L ≤ g₂ * L := Nat.mul_le_mul_right L (by omega)
        omega
    · intro x _ y _ hxy
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp ht1).1
      have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp ht2).1
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · have : (x + 1) * L ≤ y * L := Nat.mul_le_mul_right L (by omega)
        omega
      · have : (y + 1) * L ≤ x * L := Nat.mul_le_mul_right L (by omega)
        omega
  have hsum_real : ((g₂ - g₁ : ℕ) : ℝ) * ((n : ℝ) / 400000) ≤
      ((s₀.goodSwapCount ω a b : ℕ) : ℝ) := by
    have h1 : ∑ _g ∈ Finset.Ico g₁ g₂, ((n : ℝ) / 400000) ≤
        ∑ g ∈ Finset.Ico g₁ g₂, ((s₀.goodSwapCount ω (g * L) ((g + 1) * L) : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun g hg ↦ ?_
      have hg' := Finset.mem_Ico.mp hg
      exact le_of_lt (hgrid g (Finset.mem_range.mpr (by omega)))
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h1
    have h2 : (∑ g ∈ Finset.Ico g₁ g₂, ((s₀.goodSwapCount ω (g * L) ((g + 1) * L) : ℕ) : ℝ)) ≤
        ((s₀.goodSwapCount ω a b : ℕ) : ℝ) := by
      exact_mod_cast hsum_le
    exact h1.trans h2
  have hn_ge_32L : 32 * (L : ℝ) ≤ (n : ℝ) := by
    have : 32 * L ≤ n := by omega
    exact_mod_cast this
  have hdiff_real : ((b - a : ℕ) : ℝ) ≤ 3 * ((g₂ - g₁ : ℕ) : ℝ) * (L : ℝ) := by
    have h : ((b - a : ℕ) : ℝ) ≤ ((3 * ((g₂ - g₁) * L) : ℕ) : ℝ) := by exact_mod_cast hg_diff
    push_cast at h
    linarith
  have hstep : (1 / 40000 : ℝ) * ((b - a : ℕ) : ℝ) ≤
      ((g₂ - g₁ : ℕ) : ℝ) * ((n : ℝ) / 400000) := by
    have hLnn : (0 : ℝ) ≤ (L : ℝ) := by positivity
    have hgnn : (0 : ℝ) ≤ ((g₂ - g₁ : ℕ) : ℝ) := by positivity
    have h32 : (32 : ℝ) / 400000 * (((g₂ - g₁ : ℕ) : ℝ) * (L : ℝ)) ≤
        ((g₂ - g₁ : ℕ) : ℝ) * ((n : ℝ) / 400000) := by
      nlinarith
    linarith
  exact hstep.trans hsum_real

/-! ### Elementary Exponential-Decay Absorption Helper -/

/-- For any positive constants `A, c > 0`, there exists `N₀` such that for all `n ≥ N₀`,
`A * n^2 * exp(-c * n) ≤ exp(-(c / 2) * n)`. -/
theorem poly_sq_mul_exp_le_exp {A c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      A * (n : ℝ) ^ 2 * Real.exp (-c * (n : ℝ)) ≤ Real.exp (-(c / 2) * (n : ℝ)) := by
  have hc2 : 0 < c / 2 := by linarith
  -- Use `exp(x) ≥ x^3 / 6` for `x ≥ 0`:
  -- `(c/2)^3 * n^3 / 6 ≥ A * n^2` once `n ≥ 6 * A / (c/2)^3 + 1`.
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (6 * A / (c / 2) ^ 3)
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx : 0 ≤ (c / 2) * (n : ℝ) := by positivity
  have hexp3 : ((c / 2) * (n : ℝ)) ^ 3 / 6 ≤ Real.exp ((c / 2) * (n : ℝ)) := by
    have h := Real.pow_div_factorial_le_exp ((c / 2) * (n : ℝ)) hx 3
    simpa [Nat.factorial] using h
  have hpoly : A * (n : ℝ) ^ 2 ≤ ((c / 2) * (n : ℝ)) ^ 3 / 6 := by
    have hn_ge : 6 * A / (c / 2) ^ 3 < (n : ℝ) :=
      lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hn))
    have hc3 : 0 < (c / 2) ^ 3 := by positivity
    have h1 : 6 * A < (c / 2) ^ 3 * (n : ℝ) := by
      rw [div_lt_iff₀ hc3] at hn_ge
      linarith
    have h2 : 6 * A * (n : ℝ) ^ 2 ≤ (c / 2) ^ 3 * (n : ℝ) ^ 3 := by nlinarith
    linarith [show ((c / 2) * (n : ℝ)) ^ 3 = (c / 2) ^ 3 * (n : ℝ) ^ 3 by ring]
  have hle : A * (n : ℝ) ^ 2 ≤ Real.exp ((c / 2) * (n : ℝ)) := hpoly.trans hexp3
  calc A * (n : ℝ) ^ 2 * Real.exp (-c * (n : ℝ))
    _ ≤ Real.exp ((c / 2) * (n : ℝ)) * Real.exp (-c * (n : ℝ)) := by
        exact mul_le_mul_of_nonneg_right hle (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-(c / 2) * (n : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring

/-! ### Lemma 4 (`lem:swap-prob`) -/

/-- **Lemma 4 (`lem:swap-prob`)**:
There exist constants `0 < ε < 1` (`ε = 1 / 40000`) and `c₁ > 0` such that for all sufficiently
large `n` and any initial round-start state `s₀ : InsState n`, during the complete round of
insertion sort taking random time `t* = s₀.nextRoundEnd ω 0`, at least `ε * t*` of the random
adjacent swaps in `l'` decrease `I`, with exponentially high probability (`1 - exp(-c₁ * n)`). -/
theorem good_swaps_round_whp :
    ∃ (ε : ℝ), 0 < ε ∧ ε < 1 ∧
      ∃ (c₁ : ℝ), 0 < c₁ ∧ ∃ (N₀ : ℕ), ∀ (n : ℕ), N₀ ≤ n → ∀ (s₀ : InsState n),
        s₀.atRoundStart →
        swapProb n (n * n) s₀.two_le
          (fun ω ↦
            let ω' := InsState.extendSwaps s₀.two_le ω
            let t_e := s₀.nextRoundEnd ω' 0
            ((s₀.goodSwapCount ω' 0 t_e : ℕ) : ℝ) < ε * (t_e : ℝ)) ≤
          Real.exp (-c₁ * (n : ℝ)) := by
  obtain ⟨N₁, hN₁⟩ := poly_sq_mul_exp_le_exp (A := 64 * Real.exp 1) (c := 1 / 4000000000)
    (by positivity)
  refine ⟨1 / 40000, by norm_num, by norm_num, 1 / 8000000000, by norm_num, max N₁ 64, ?_⟩
  intro n hn s₀ hstart
  have hn64 : 64 ≤ n := le_trans (le_max_right _ _) hn
  have hnN1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  let L := n / 32
  let K := (n * n) / L
  have hLpos : 0 < L := by omega
  -- If all `K` grid epochs in `[0, n * n)` succeed, then `goodSwapCount 0 t_e ≥ (1/40000) * t_e`.
  have hmono : swapProb n (n * n) s₀.two_le
      (fun ω ↦
        let ω' := InsState.extendSwaps s₀.two_le ω
        let t_e := s₀.nextRoundEnd ω' 0
        ((s₀.goodSwapCount ω' 0 t_e : ℕ) : ℝ) < (1 / 40000 : ℝ) * (t_e : ℝ)) ≤
      swapProb n (n * n) s₀.two_le
        (fun ω ↦ ∃ g ∈ Finset.range K,
          ((s₀.goodSwapCount (InsState.extendSwaps s₀.two_le ω)
            (g * L) ((g + 1) * L) : ℕ) : ℝ) ≤ (n : ℝ) / 400000) := by
    refine swapProb_mono fun ω hlt ↦ ?_
    by_contra hall
    push Not at hall
    let ω' := InsState.extendSwaps s₀.two_le ω
    let t_e := s₀.nextRoundEnd ω' 0
    have hround : s₀.IsRound ω' 0 t_e :=
      InsState.isRound_nextRoundEnd s₀ ω' (by rwa [InsState.run_zero])
    have hte_ge : n - 1 ≤ t_e := by
      have := InsState.round_steps_ge_pred hround; omega
    have hte_le : t_e ≤ n * (n - 1) / 2 := by
      have := InsState.round_steps_le_half_tri hround; omega
    have h3L : 0 + 3 * L ≤ t_e := by omega
    have hbK : t_e ≤ K * L := by
      have hmod : n * n - L < K * L := by
        have h1 := Nat.div_add_mod (n * n) L
        have h2 := Nat.mod_lt (n * n) hLpos
        have hmul : K * L = L * K := mul_comm _ _
        have hLle : L ≤ n * n := le_trans (show L ≤ n by omega) (Nat.le_mul_self n)
        dsimp only [K] at hmul ⊢
        omega
      have hhalf : n * (n - 1) / 2 ≤ n * n - L := by
        have h1 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
        have hLn : L ≤ n := by omega
        have h2 : 2 * L ≤ n * n := by nlinarith
        omega
      omega
    have hge := goodSwapCount_ge_of_grid hn64 rfl s₀ ω' hall h3L hbK
    simp only [Nat.sub_zero] at hge
    exact not_le_of_gt hlt hge
  refine le_trans hmono ?_
  have hgrid := good_swaps_grid_whp (T := n * n) hn64 s₀
  refine le_trans hgrid ?_
  have hK_le : (K : ℝ) ≤ 64 * (n : ℝ) := by
    have hL_ge : n ≤ 64 * L := by omega
    have hKL : K * L ≤ n * n := Nat.div_mul_le_self (n * n) L
    have h1 : K * n ≤ 64 * (n * n) := by
      calc K * n ≤ K * (64 * L) := Nat.mul_le_mul_left K hL_ge
        _ = 64 * (K * L) := by ring
        _ ≤ 64 * (n * n) := Nat.mul_le_mul_left 64 hKL
    have hKn : K ≤ 64 * n := Nat.le_of_mul_le_mul_right (by linarith : K * n ≤ (64 * n) * n)
      (by omega : 0 < n)
    exact_mod_cast hKn
  have hsqrt_le : Real.sqrt L ≤ (n : ℝ) := by
    have hLn : (L : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show L ≤ n by omega)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have h1 : (L : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    calc Real.sqrt L ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
      _ = (n : ℝ) := Real.sqrt_sq (Nat.cast_nonneg n)
  have hbound : (K : ℝ) * (Real.exp 1 * Real.sqrt L * Real.exp (-((n : ℝ) / 4000000000))) ≤
      64 * Real.exp 1 * (n : ℝ) ^ 2 * Real.exp (-(1 / 4000000000 : ℝ) * (n : ℝ)) := by
    have hrew : -((n : ℝ) / 4000000000) = -(1 / 4000000000 : ℝ) * (n : ℝ) := by ring
    rw [hrew]
    have hexp_pos : 0 ≤ Real.exp (-(1 / 4000000000 : ℝ) * (n : ℝ)) := le_of_lt (Real.exp_pos _)
    have h1 : (K : ℝ) * (Real.exp 1 * Real.sqrt L) ≤ 64 * Real.exp 1 * (n : ℝ) ^ 2 := by
      have hsqnn : 0 ≤ Real.sqrt L := Real.sqrt_nonneg _
      have hepos : 0 ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
      calc (K : ℝ) * (Real.exp 1 * Real.sqrt L)
        _ = Real.exp 1 * ((K : ℝ) * Real.sqrt L) := by ring
        _ ≤ Real.exp 1 * ((64 * (n : ℝ)) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hK_le hsqrt_le hsqnn (by positivity)) hepos
        _ = 64 * Real.exp 1 * (n : ℝ) ^ 2 := by ring
    calc (K : ℝ) * (Real.exp 1 * Real.sqrt L * Real.exp (-(1 / 4000000000 : ℝ) * (n : ℝ)))
      _ = ((K : ℝ) * (Real.exp 1 * Real.sqrt L)) * Real.exp (-(1 / 4000000000 : ℝ) * (n : ℝ)) := by
          ring
      _ ≤ (64 * Real.exp 1 * (n : ℝ) ^ 2) * Real.exp (-(1 / 4000000000 : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 hexp_pos
  have habs := hN₁ n hnN1
  have hc_half : -(1 / 4000000000 / 2 : ℝ) * (n : ℝ) = -(1 / 8000000000 : ℝ) * (n : ℝ) := by ring
  rw [hc_half] at habs
  exact hbound.trans habs

end Papers.arxiv_1805_03350

