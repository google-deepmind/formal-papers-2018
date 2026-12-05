module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Making Change in 2048",
   arXiv:1804.07396, https://arxiv.org/abs/1804.07396. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1804_07396.EagerAndSingleFirst
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Finite.Basic

/-!
# Optimal Strategy, Reachable Positions, Recurrences, and Termination

This module formalizes the main theorems of Section 3 of David Eppstein,
*"Making Change in 2048"* (`arXiv:1804.07396`):

* Lemma `lem:step-by-step` (`main.tex:186-195`): step-by-step reachability for single tiles
  (`step_by_step_reachability`).
* Corollary (`main.tex:216-219`): threshold of single-tile reachability (`single_threshold`).
* Observation `obs:monsgg` (`main.tex:221-224`): monotonicity of single-tile thresholds
  (`single_mono`, `single_ge_pred`).
* Theorem `thm:xreach` (`main.tex:230-233`): characterization of reachable positions
  (`reachable_iff_sortedValues_le_single`).
* Theorem `thm:2048-recur` (`main.tex:262-275`): recurrences for `Single(n, A)` and `Total(n, A)`
  (`total_eq_sum_single`, `total_recurrence`, `single_recurrence`).
* Corollary (`main.tex:285-287`): termination if and only if gaps are unbounded
  (`finite_iff_unbounded_gaps`, `finite_iff_unbounded_consecutive_gaps`,
  `play_length_bounded_iff_unbounded_gaps`).
-/

public section

namespace Papers.arxiv_1804_07396

/-! ### Downward closure and Lemma `lem:step-by-step` -/

/-- If value `x` is reachable as a single tile in `AGG(n, A)`, then any smaller value `z ∈ A`
with `z ≤ x` is also reachable as a single tile in `AGG(n, A)`. -/
theorem reachableSingle_downward_closed {n : ℕ} {A : Set ℕ} (hpos : ∀ w ∈ A, 0 < w)
    {x z : ℕ} (hx : ReachableSingle n A x) (hz : z ∈ A) (hzx : z ≤ x) :
    ReachableSingle n A z := by
  rw [reachableSingle_iff] at hx
  rcases hx with ⟨c, hxA, hRx⟩
  have hle : z ≤ (Position.singleTile c x hxA).totalValue := by
    rwa [Position.singleTile_totalValue]
  rcases reachable_totalValue_le hRx hle with ⟨Q, hRQ, hQt⟩
  have hQne : Q ≠ Position.empty n A := by
    intro hEq
    have h0 := (Position.totalValue_eq_zero_iff hpos Q).mpr hEq
    have hzpos : 0 < z := hpos z hz
    omega
  have hex : ∃ c' : Fin n, Q.cells c' ≠ none := by
    by_contra hnone
    push Not at hnone
    apply hQne
    ext i : 2
    rw [Position.empty_cells]
    exact hnone i
  rcases hex with ⟨c', hc'⟩
  have hmem : Q.totalValue ∈ A := hQt ▸ hz
  have hsingle := reachable_compLastMerge hpos hRQ hQne (MergeOp.allToCell Q c' hc' hmem)
  rw [reachableSingle_iff]
  refine ⟨c', hz, ?_⟩
  have heq : Position.singleTile c' Q.totalValue hmem = Position.singleTile c' z hz := by
    ext i : 2
    by_cases hic : i = c'
    · subst hic; simp [hQt]
    · simp [hic]
  exact heq ▸ hsingle

/-- Lemma `lem:step-by-step` (`main.tex:186-195`, step-by-step reachability for single tiles):
for `x ∈ A` with `x > 1`, `y` the largest member of `A` less than `x`, and `n > 0`, `P_x` is
reachable in `AGG(n, A)` iff (1) `P_y` is reachable in `AGG(n, A)` and (2) `AGG(n - 1, A)` can
reach a position of total value `x - y`. -/
theorem step_by_step_reachability {n : ℕ} {A : Set ℕ} (h1 : 1 ∈ A) (hpos : ∀ w ∈ A, 0 < w)
    (hn : 0 < n) {x y : ℕ} (hx : x ∈ A) (hx1 : 1 < x) (hy : IsGreatest {z ∈ A | z < x} y) :
    ReachableSingle n A x ↔
      ReachableSingle n A y ∧
      ∃ Q : Position (n - 1) A, Reachable (n - 1) A 1 Q ∧ Q.totalValue = x - y := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m =>
    change ReachableSingle (m + 1) A x ↔
      ReachableSingle (m + 1) A y ∧
      ∃ Q : Position m A, Reachable m A 1 Q ∧ Q.totalValue = x - y
    have hyA : y ∈ A := hy.1.1
    have hyx : y < x := hy.1.2
    constructor
    · intro hRx
      refine ⟨reachableSingle_downward_closed hpos hRx hyA (le_of_lt hyx), ?_⟩
      -- Take a play reaching `P_x` at cell `0` and split off its final step.
      have hRx0 : Reachable (m + 1) A 1 (Position.singleTile 0 x hx) :=
        (reachableSingle_iff_forall_cell hx 0).mp hRx
      rw [reachable_iff] at hRx0
      rcases hRx0 with ⟨p⟩
      have hplen : p.length = x := by
        have htv := p.totalValue_eq
        rw [Position.empty_totalValue, Position.singleTile_totalValue, zero_add, one_mul] at htv
        exact htv.symm
      rcases p.split_last (by omega) with ⟨P', p', s, hp'len, _⟩
      have hP'tv : P'.totalValue = x - 1 := by
        have htv := p'.totalValue_eq
        rw [Position.empty_totalValue, zero_add, one_mul] at htv
        omega
      have hP'ne : P' ≠ Position.empty (m + 1) A := by
        intro hEq
        have := (Position.totalValue_eq_zero_iff hpos P').mpr hEq
        omega
      rcases single_tile_first_strategy ((reachable_iff _ _ _ _).mpr ⟨p'⟩) hP'ne with
        ⟨c, z, hzA, hP'c, _, hRem⟩
      have hz_tv : P'.tileVal c = z := Position.tileVal_of_some hP'c
      have hrem_tv : z + (P'.removeCell c).totalValue = x - 1 := by
        have := P'.totalValue_eq_add_removeCell c
        omega
      have hzx : z < x := by omega
      have hzy : z ≤ y := hy.2 ⟨hzA, hzx⟩
      have hplace_ne : s.place ≠ c := by
        rintro rfl
        rw [s.place_empty] at hP'c
        cases hP'c
      by_cases hzeq : z = y
      · -- Place one more tile of value `1` in the empty cell of `P'.removeCell c`.
        let eCell : Fin m := finRemove hplace_ne
        have he_empty : (P'.removeCell c).cells eCell = none := by
          rw [Position.removeCell_cells, succAbove_finRemove hplace_ne]
          exact s.place_empty
        let sExtra := Step.placeOnly (P'.removeCell c) eCell he_empty 1 h1
        refine ⟨(P'.removeCell c).placeTile eCell 1 h1, reachable_step hRem sExtra, ?_⟩
        rw [Position.placeTile_totalValue (P'.removeCell c) he_empty 1 h1]
        omega
      · -- `z < y`, so `x - y ≤ x - 1 - z = (P'.removeCell c).totalValue`.
        have hle : x - y ≤ (P'.removeCell c).totalValue := by omega
        exact reachable_totalValue_le hRem hle
    · rintro ⟨hRy, Q, hRQ, hQtv⟩
      have hRy0 : Reachable (m + 1) A 1 (Position.singleTile 0 y hyA) :=
        (reachableSingle_iff_forall_cell hyA 0).mp hRy
      rw [reachable_iff] at hRy0 hRQ
      rcases hRy0 with ⟨p₁⟩
      rcases hRQ with ⟨p₂⟩
      let ho : ∀ v, some y = some v → v ∈ A := fun _ h ↦ Option.some.inj h ▸ hyA
      let R : Position (m + 1) A := Q.insertCell 0 (some y) ho
      have h1_eq : (Position.empty m A).insertCell 0 (some y) ho = Position.singleTile 0 y hyA :=
        Position.insertCell_empty_some 0 y hyA
      let p₂' : Play (m + 1) A 1 (Position.singleTile 0 y hyA) R := h1_eq ▸ p₂.embed 0 (some y) ho
      have hRR : Reachable (m + 1) A 1 R := by
        rw [reachable_iff]
        exact ⟨p₁.append p₂'⟩
      have hRtv : R.totalValue = x := by
        have hadd := R.totalValue_eq_add_removeCell 0
        have h0 : R.tileVal 0 = y :=
          Position.tileVal_of_some (Position.insertCell_cells_same _ _ _ _)
        have hrem : R.removeCell 0 = Q := Position.removeCell_insertCell Q 0 (some y) ho
        rw [h0, hrem, hQtv] at hadd
        omega
      have hRne : R ≠ Position.empty (m + 1) A := by
        intro hEq
        have := (Position.totalValue_eq_zero_iff hpos R).mpr hEq
        omega
      have hR0 : R.cells 0 ≠ none := by
        rw [Position.insertCell_cells_same]
        simp
      have hmem : R.totalValue ∈ A := hRtv ▸ hx
      have hRx0 := reachable_compLastMerge hpos hRR hRne (MergeOp.allToCell R 0 hR0 hmem)
      rw [reachableSingle_iff]
      refine ⟨(0 : Fin (m + 1)), hx, ?_⟩
      have heq : Position.singleTile (0 : Fin (m + 1)) R.totalValue hmem =
          Position.singleTile (0 : Fin (m + 1)) x hx := by
        ext i : 2
        by_cases hi : i = 0
        · subst hi; simp [hRtv]
        · simp [hi]
      exact heq ▸ hRx0

/-! ### Corollary (threshold of single-tile reachability) & Observation `obs:monsgg` -/

/-- A tile value `x ∈ A` is reachable as a single tile in `AGG(n, A)` iff `x ≤ single n A`. -/
theorem reachableSingle_iff_le_single {n : ℕ} {A : Set ℕ} (hpos : ∀ w ∈ A, 0 < w)
    {x : ℕ} (hx : x ∈ A) :
    ReachableSingle n A x ↔ (x : ℕ∞) ≤ single n A := by
  constructor
  · exact le_single_of_reachableSingle
  · intro hle
    have hxpos : 0 < x := hpos x hx
    have hex : ∃ y, ReachableSingle n A y ∧ x ≤ y := by
      by_contra hnone
      push Not at hnone
      have hbound : single n A ≤ ((x - 1 : ℕ) : ℕ∞) := by
        rw [single_le_iff]
        intro y hy
        have hlt := hnone y hy
        exact_mod_cast (show y ≤ x - 1 by omega)
      have hcontra : (x : ℕ∞) ≤ ((x - 1 : ℕ) : ℕ∞) := le_trans hle hbound
      have hcontra' : x ≤ x - 1 := by exact_mod_cast hcontra
      omega
    rcases hex with ⟨y, hy, hxy⟩
    exact reachableSingle_downward_closed hpos hy hx hxy

/-- For `n > 0` and `1 ∈ A`, `single n A` is either a finite member of `A` or `⊤`. -/
theorem single_mem_or_top {n : ℕ} {A : Set ℕ} (h1 : 1 ∈ A) (hn : 0 < n) :
    (∃ m ∈ A, single n A = (m : ℕ∞)) ∨ single n A = ⊤ := by
  cases hs : single n A with
  | top => exact Or.inr rfl
  | coe m =>
    left
    have h1le : (1 : ℕ∞) ≤ single n A := by
      simpa using le_single_of_reachableSingle (reachableSingle_one hn h1)
    rw [hs] at h1le
    have hmpos : 0 < m := by
      have : 1 ≤ m := by exact_mod_cast h1le
      omega
    have hex : ∃ y, ReachableSingle n A y ∧ m ≤ y := by
      by_contra hnone
      push Not at hnone
      have hbound : single n A ≤ ((m - 1 : ℕ) : ℕ∞) := by
        rw [single_le_iff]
        intro y hy
        have hlt := hnone y hy
        exact_mod_cast (show y ≤ m - 1 by omega)
      rw [hs] at hbound
      have hcontra : m ≤ m - 1 := by exact_mod_cast hbound
      omega
    rcases hex with ⟨y, hy, hmy⟩
    have hym : y ≤ m := by
      have hle := le_single_of_reachableSingle hy
      rw [hs] at hle
      exact_mod_cast hle
    have hyeq : y = m := le_antisymm hym hmy
    rw [reachableSingle_iff] at hy
    rcases hy with ⟨_, hyA, _⟩
    exact ⟨m, hyeq ▸ hyA, rfl⟩

/-- Corollary (`main.tex:216-219`, threshold of single-tile reachability): for every `n > 0` and
allowable tile value set `A` containing `1`, `single n A ∈ A ∪ {∞}` and `P_x` is reachable in
`AGG(n, A)` iff `x ∈ A` and `x ≤ single n A`. -/
theorem single_threshold {n : ℕ} {A : Set ℕ} (h1 : 1 ∈ A) (hpos : ∀ w ∈ A, 0 < w) (hn : 0 < n) :
    ((∃ m ∈ A, single n A = (m : ℕ∞)) ∨ single n A = ⊤) ∧
      ∀ x : ℕ, ReachableSingle n A x ↔ x ∈ A ∧ (x : ℕ∞) ≤ single n A := by
  refine ⟨single_mem_or_top h1 hn, fun x ↦ ?_⟩
  constructor
  · intro h
    have hxA : x ∈ A := by
      rw [reachableSingle_iff] at h
      rcases h with ⟨_, hxA, _⟩
      exact hxA
    exact ⟨hxA, le_single_of_reachableSingle h⟩
  · rintro ⟨hxA, hle⟩
    exact (reachableSingle_iff_le_single hpos hxA).mpr hle

/-- Ignoring an extra empty cell preserves single-tile reachability. -/
theorem reachableSingle_succ {n : ℕ} {A : Set ℕ} {x : ℕ} (h : ReachableSingle n A x) :
    ReachableSingle (n + 1) A x := by
  rw [reachableSingle_iff] at h ⊢
  rcases h with ⟨c, hx, hR⟩
  rw [reachable_iff] at hR
  rcases hR with ⟨p⟩
  let ho : ∀ v, (none : Option ℕ) = some v → v ∈ A := fun _ h ↦ by cases h
  let p' := p.embed (Fin.last n) none ho
  have hempty :
      (Position.empty n A).insertCell (Fin.last n) none ho = Position.empty (n + 1) A := by
    ext i : 2
    by_cases hi : i = Fin.last n
    · subst hi; simp
    · rcases Fin.exists_succAbove_eq hi with ⟨j, rfl⟩
      rw [Position.insertCell_cells_succAbove, Position.empty_cells, Position.empty_cells]
  have hsingle : (Position.singleTile c x hx).insertCell (Fin.last n) none ho =
      Position.singleTile ((Fin.last n).succAbove c) x hx := by
    ext i : 2
    by_cases hi : i = Fin.last n
    · subst hi
      rw [Position.insertCell_cells_same, Position.singleTile_cells_ne (Fin.succAbove_ne _ _).symm]
    · rcases Fin.exists_succAbove_eq hi with ⟨j, rfl⟩
      rw [Position.insertCell_cells_succAbove]
      by_cases hjc : j = c
      · subst hjc; simp
      · simp [hjc]
  refine ⟨(Fin.last n).succAbove c, hx, ?_⟩
  rw [reachable_iff]
  exact ⟨hempty ▸ hsingle ▸ p'⟩

/-- Observation `obs:monsgg` (`main.tex:221-224`, monotonicity of single-tile thresholds):
`Single(n, A)` is monotonically non-decreasing in `n`. -/
theorem single_mono (A : Set ℕ) : Monotone (fun n ↦ single n A) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [single_le_iff]
  intro x hx
  exact le_single_of_reachableSingle (reachableSingle_succ hx)

/-- Observation `obs:monsgg` (`main.tex:221-224`) in predecessor form: for all `n`,
`Single(n - 1, A) ≤ Single(n, A)`. -/
theorem single_ge_pred (n : ℕ) (A : Set ℕ) :
    single (n - 1) A ≤ single n A :=
  single_mono A (Nat.sub_le n 1)

/-! ### Theorem `thm:xreach`: Characterization of reachable positions -/

/-- Theorem `thm:xreach` (`main.tex:230-233`, characterization of reachable positions):
a position `P` of `AGG(n, A)` is reachable from the initial position iff its ascending-sorted
tile values `v_1 ≤ ⋯ ≤ v_n` (padded with `0` for empty cells) satisfy `v_i ≤ Single(i, A)`
for all `1 ≤ i ≤ n`. -/
theorem reachable_iff_sortedValues_le_single {n : ℕ} {A : Set ℕ} (hpos : ∀ w ∈ A, 0 < w)
    (P : Position n A) :
    Reachable n A 1 P ↔ ∀ i : Fin n, (P.sortedValues i : ℕ∞) ≤ single (i.1 + 1) A := by
  induction n with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _
      have hP : P = Position.empty 0 A := by ext i; exact Fin.elim0 i
      exact hP ▸ reachable_empty 0 A 1
  | succ n ih =>
    constructor
    · intro hP
      by_cases hE : P = Position.empty (n + 1) A
      · subst hE
        intro i
        rw [Position.sortedValues_empty]
        exact bot_le
      · rcases single_tile_first_strategy hP hE with ⟨c, v, hvA, hPc, hRv, hRem⟩
        have hRem_le := (ih (P.removeCell c)).mp hRem
        have hv_le : (v : ℕ∞) ≤ single (n + 1) A :=
          le_single_of_reachableSingle ((reachableSingle_iff _ _ _).mpr ⟨c, hvA, hRv⟩)
        -- Construct a permutation `σ` placing the sorted tiles of `P.removeCell c` in positions
        -- `0, ..., n - 1` and cell `c` in position `n`.
        let τ := Tuple.sort (P.removeCell c).tileVal
        let σ : Equiv.Perm (Fin (n + 1)) :=
          { toFun := fun j ↦
              if h : j = Fin.last n then c
              else c.succAbove (τ (j.castPred h))
            invFun := fun i ↦
              if h : i = c then Fin.last n
              else (τ.symm (finRemove h)).castSucc
            left_inv := by
              intro j
              by_cases hj : j = Fin.last n
              · subst hj; simp
              · simp only [hj, ↓reduceDIte, Fin.succAbove_ne c, finRemove_succAbove,
                  Equiv.symm_apply_apply, Fin.castSucc_castPred]
            right_inv := by
              intro i
              by_cases hi : i = c
              · subst hi; simp
              · simp only [hi, ↓reduceDIte, Fin.castSucc_ne_last, Fin.castPred_castSucc,
                  Equiv.apply_symm_apply, succAbove_finRemove hi] }
        let u : Fin (n + 1) → ℕ := P.tileVal ∘ σ
        have hu_le : ∀ j : Fin (n + 1), (u j : ℕ∞) ≤ single (j.1 + 1) A := by
          intro j
          by_cases hj : j = Fin.last n
          · subst hj
            have hσ : σ (Fin.last n) = c := by simp [σ]
            change (P.tileVal (σ (Fin.last n)) : ℕ∞) ≤ single (n + 1) A
            rw [hσ, Position.tileVal_of_some hPc]
            exact hv_le
          · have hσ : σ j = c.succAbove (τ (j.castPred hj)) := by simp [σ, hj]
            have hval : u j = (P.removeCell c).sortedValues (j.castPred hj) := by
              change P.tileVal (σ j) = _
              rw [hσ, ← Position.removeCell_tileVal, Position.sortedValues_apply]
            rw [hval]
            have hidx : (j.castPred hj).1 = j.1 := Fin.coe_castPred j hj
            rw [← hidx]
            exact hRem_le (j.castPred hj)
        have hg_mono : Monotone (fun j : Fin (n + 1) ↦ single (j.1 + 1) A) := fun j₁ j₂ hle ↦
          single_mono A (Nat.add_le_add_right hle 1)
        have hrearr := Position.rearrange_le_of_monotone u
          (fun j : Fin (n + 1) ↦ single (j.1 + 1) A) hg_mono hu_le
        have hsort_eq : ∀ i : Fin (n + 1), u (Tuple.sort u i) = P.sortedValues i := by
          intro i
          have hcomp :=
            congrFun (Tuple.comp_perm_comp_sort_eq_comp_sort (f := P.tileVal) (σ := σ)) i
          rw [Position.sortedValues_apply]
          exact hcomp
        intro i
        rw [← hsort_eq i]
        exact hrearr i
    · intro hle
      set c := Tuple.sort P.tileVal (Fin.last n)
      set v := P.tileVal c
      have hv_eq : v = P.sortedValues (Fin.last n) := (Position.sortedValues_apply P _).symm
      by_cases hv0 : v = 0
      · have hall0 : ∀ i : Fin (n + 1), P.sortedValues i = 0 := by
          intro i
          have hmono := P.sortedValues_monotone (Fin.le_last i)
          omega
        have htv0 : P.totalValue = 0 := by
          rw [← P.sortedValues_sum]
          exact Finset.sum_eq_zero fun i _ ↦ hall0 i
        rw [(Position.totalValue_eq_zero_iff hpos P).mp htv0]
        exact reachable_empty (n + 1) A 1
      · have hvpos : 0 < v := Nat.pos_of_ne_zero hv0
        have hcne : P.cells c ≠ none := Position.ne_none_of_tileVal_pos hvpos
        have hvA : v ∈ A := P.tileVal_mem_of_ne_none hcne
        have hv_le : (v : ℕ∞) ≤ single (n + 1) A := by
          rw [hv_eq]
          exact hle (Fin.last n)
        have hRv : Reachable (n + 1) A 1 (Position.singleTile c v hvA) :=
          (reachableSingle_iff_forall_cell hvA c).mp
            ((reachableSingle_iff_le_single hpos hvA).mpr hv_le)
        have hRem_le :
            ∀ i : Fin n, ((P.removeCell c).sortedValues i : ℕ∞) ≤ single (i.1 + 1) A := by
          intro i
          rw [Position.sortedValues_removeCell_max P]
          exact hle i.castSucc
        have hRem : Reachable n A 1 (P.removeCell c) := (ih (P.removeCell c)).mpr hRem_le
        rw [reachable_iff] at hRv hRem ⊢
        rcases hRv with ⟨p₁⟩
        rcases hRem with ⟨p₂⟩
        exact ⟨playConcatSingleThenRest hvA (P.cells_eq_some_tileVal hcne) p₁ p₂⟩

/-! ### Theorem `thm:2048-recur`: Recurrences for `Single` and `Total` -/

private theorem natCast_sum_enat {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ((∑ i ∈ s, f i : ℕ) : ℕ∞) = ∑ i ∈ s, (f i : ℕ∞) := by
  classical
  refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.cast_add, ih]

/-- Theorem `thm:2048-recur` (`main.tex:273`), sum identity:
`Total(n, A) = ∑_{i=1}^n Single(i, A)` in `ℕ∞`. -/
theorem total_eq_sum_single (n : ℕ) {A : Set ℕ} (h1 : 1 ∈ A) (hpos : ∀ w ∈ A, 0 < w) :
    total n A = ∑ i ∈ Finset.Icc 1 n, single i A := by
  have hsum_fin : ∑ i ∈ Finset.Icc 1 n, single i A = ∑ j : Fin n, single (j.1 + 1) A := by
    refine Finset.sum_bij (fun i hi ↦ ⟨i - 1, by simp only [Finset.mem_Icc] at hi; omega⟩)
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_Icc] at hi₁ hi₂
      have := congrArg Fin.val heq
      dsimp at this
      omega
    · intro j _
      refine ⟨j.1 + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, j.2⟩, ?_⟩
      ext; simp
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      dsimp only
      congr 1; omega
  rw [hsum_fin]
  apply le_antisymm
  · rw [total_le_iff]
    intro P hP
    have hsorted := (reachable_iff_sortedValues_le_single hpos P).mp hP
    rw [← P.sortedValues_sum, natCast_sum_enat]
    exact Finset.sum_le_sum fun j _ ↦ hsorted j
  · by_cases htop : ∃ j : Fin n, single (j.1 + 1) A = ⊤
    · rcases htop with ⟨j, hj⟩
      have hsn : single n A = ⊤ := by
        have hle : single (j.1 + 1) A ≤ single n A := single_mono A j.2
        rw [hj] at hle
        exact top_unique hle
      have htot : total n A = ⊤ := by
        apply top_unique
        rw [top_le_iff]
        by_contra hne
        cases ht : total n A with
        | top => exact hne ht
        | coe T =>
          have hT1 : ((T + 1 : ℕ) : ℕ∞) ≤ single n A := by rw [hsn]; exact le_top
          have hex : ∃ y, ReachableSingle n A y ∧ T + 1 ≤ y := by
            by_contra hnone
            push Not at hnone
            have hbound : single n A ≤ (T : ℕ∞) := by
              rw [single_le_iff]
              intro y hy
              have := hnone y hy
              exact_mod_cast (show y ≤ T by omega)
            rw [hsn] at hbound
            exact (ENat.natCast_lt_top T).not_ge hbound
          rcases hex with ⟨y, hy, hTy⟩
          rw [reachableSingle_iff] at hy
          rcases hy with ⟨c, hyA, hRy⟩
          have hle := le_total_of_reachable hRy
          rw [Position.singleTile_totalValue, ht] at hle
          have hyT : y ≤ T := by exact_mod_cast hle
          omega
      rw [htot]
      exact le_top
    · push Not at htop
      -- Every `single (j.1 + 1) A` is finite, hence equals a member `m j ∈ A`.
      have hfin : ∀ j : Fin n, ∃ m ∈ A, single (j.1 + 1) A = (m : ℕ∞) := by
        intro j
        rcases single_mem_or_top h1 (Nat.succ_pos j.1) with h | h
        · exact h
        · exact absurd h (htop j)
      choose m hmA hmeq using hfin
      let P : Position n A := Position.ofValues m (fun j ↦ Or.inr (hmA j))
      have hm_mono : Monotone m := by
        intro j₁ j₂ hle
        have h1' : (m j₁ : ℕ∞) ≤ (m j₂ : ℕ∞) := by
          rw [← hmeq j₁, ← hmeq j₂]
          exact single_mono A (Nat.add_le_add_right hle 1)
        exact_mod_cast h1'
      have hP_tileVal : P.tileVal = m := funext fun j ↦ Position.ofValues_tileVal m _ j
      have hP_sort : P.sortedValues = m := by
        funext j
        rw [Position.sortedValues_apply, hP_tileVal,
            Tuple.sort_eq_refl_iff_monotone.mpr hm_mono]
        rfl
      have hPR : Reachable n A 1 P := by
        rw [reachable_iff_sortedValues_le_single hpos P]
        intro j
        rw [hP_sort, hmeq j]
      have hPtv : (P.totalValue : ℕ∞) = ∑ j : Fin n, single (j.1 + 1) A := by
        rw [Position.totalValue_eq_sum, natCast_sum_enat]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hP_tileVal, hmeq j]
      rw [← hPtv]
      exact le_total_of_reachable hPR

/-- Theorem `thm:2048-recur` (`main.tex:273`), recurrence for `Total`:
`Total(n + 1, A) = Single(n + 1, A) + Total(n, A)`. -/
theorem total_recurrence (n : ℕ) {A : Set ℕ} (h1 : 1 ∈ A) (hpos : ∀ w ∈ A, 0 < w) :
    total (n + 1) A = single (n + 1) A + total n A := by
  rw [total_eq_sum_single (n + 1) h1 hpos, total_eq_sum_single n h1 hpos]
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp)]

/-- A total value `k : ℕ` is achievable in `AGG(n, A)` iff `k ≤ Total(n, A)`. -/
theorem exists_reachable_totalValue_iff_le_total {n : ℕ} {A : Set ℕ} {k : ℕ} :
    (∃ Q : Position n A, Reachable n A 1 Q ∧ Q.totalValue = k) ↔ (k : ℕ∞) ≤ total n A := by
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    exact le_total_of_reachable hQ
  · intro hle
    by_cases hk0 : k = 0
    · subst hk0
      exact ⟨Position.empty n A, reachable_empty n A 1, Position.empty_totalValue⟩
    · have hex : ∃ P : Position n A, Reachable n A 1 P ∧ k ≤ P.totalValue := by
        by_contra hnone
        push Not at hnone
        have hbound : total n A ≤ ((k - 1 : ℕ) : ℕ∞) := by
          rw [total_le_iff]
          intro P hP
          have hlt := hnone P hP
          exact_mod_cast (show P.totalValue ≤ k - 1 by omega)
        have hcontra : (k : ℕ∞) ≤ ((k - 1 : ℕ) : ℕ∞) := le_trans hle hbound
        have hcontra' : k ≤ k - 1 := by exact_mod_cast hcontra
        omega
      rcases hex with ⟨P, hP, hPk⟩
      exact reachable_totalValue_le hP hPk

/-- Characterization of single-tile reachability in terms of gaps: `x ∈ A` is reachable as a
single tile in `AGG(n + 1, A)` iff every `z ∈ A` strictly below `x` has `gap A z ≤ Total(n, A)`. -/
private theorem reachableSingle_succ_iff_forall_gap_le {n : ℕ} {A : Set ℕ}
    (h1 : 1 ∈ A) (hpos : ∀ w ∈ A, 0 < w) {x : ℕ} (hx : x ∈ A) :
    ReachableSingle (n + 1) A x ↔ ∀ z ∈ A, z < x → gap A z ≤ total n A := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    have hxpos : 0 < x := hpos x hx
    by_cases hx1 : x = 1
    · subst hx1
      constructor
      · intro _ z hz hlt
        have := hpos z hz
        omega
      · intro _
        exact reachableSingle_one (Nat.succ_pos n) h1
    · have hxgt : 1 < x := by omega
      -- Find the largest `y ∈ A` strictly less than `x`.
      classical
      let S : Finset ℕ := (Finset.range x).filter (· ∈ A)
      have hS_ne : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxgt, h1⟩⟩
      let y := S.max' hS_ne
      have hy_mem : y ∈ S := Finset.max'_mem S hS_ne
      have hyA : y ∈ A := (Finset.mem_filter.mp hy_mem).2
      have hyx : y < x := Finset.mem_range.mp (Finset.mem_filter.mp hy_mem).1
      have hy_greatest : IsGreatest {z ∈ A | z < x} y := by
        refine ⟨⟨hyA, hyx⟩, fun z hz ↦ ?_⟩
        exact Finset.le_max' S z (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hz.2, hz.1⟩)
      have hx_least : IsLeast {w ∈ A | y < w} x := by
        refine ⟨⟨hx, hyx⟩, fun w hw ↦ ?_⟩
        by_contra hlt
        have hwx : w < x := Nat.lt_of_not_ge hlt
        have hwy := hy_greatest.2 ⟨hw.1, hwx⟩
        have hyw : y < w := hw.2
        omega
      have hgap_y : gap A y = ((x - y : ℕ) : ℕ∞) := gap_eq_of_isLeast hx_least
      have hstep := step_by_step_reachability h1 hpos (Nat.succ_pos n) hx hxgt hy_greatest
      change ReachableSingle (n + 1) A x ↔
        ReachableSingle (n + 1) A y ∧
        ∃ Q : Position n A, Reachable n A 1 Q ∧ Q.totalValue = x - y at hstep
      rw [hstep, exists_reachable_totalValue_iff_le_total, ← hgap_y, ih y hyx hyA]
      constructor
      · rintro ⟨hall, hgy⟩ z hz hzx
        have hzy : z ≤ y := hy_greatest.2 ⟨hz, hzx⟩
        rcases eq_or_lt_of_le hzy with rfl | hlt
        · exact hgy
        · exact hall z hz hlt
      · intro hall
        exact ⟨fun z hz hzy ↦ hall z hz (lt_trans hzy hyx), hall y hyA hyx⟩

/-- Theorem `thm:2048-recur` (`main.tex:262-275`), recurrence for `Single`:
`Single(n + 1, A)` is the smallest member of `A` whose gap to the next larger member of `A`
strictly exceeds `Total(n, A)`, or `⊤` if no such member exists. -/
theorem single_recurrence (n : ℕ) {A : Set ℕ} (h1 : 1 ∈ A) (hpos : ∀ w ∈ A, 0 < w) :
    single (n + 1) A = minGapExceeding A (total n A) := by
  apply le_antisymm
  · rw [single_le_iff]
    intro x hx
    have hxA : x ∈ A := by
      rw [reachableSingle_iff] at hx
      rcases hx with ⟨_, hxA, _⟩
      exact hxA
    have hall := (reachableSingle_succ_iff_forall_gap_le h1 hpos hxA).mp hx
    rw [le_minGapExceeding_iff]
    intro z hz hgap
    by_contra hlt
    have hzx : z < x := by
      have : (z : ℕ∞) < (x : ℕ∞) := lt_of_not_ge hlt
      exact_mod_cast this
    exact (hall z hz hzx).not_gt hgap
  · cases hs : single (n + 1) A with
    | top => exact le_top
    | coe m =>
      have hm_mem : m ∈ A := by
        rcases single_mem_or_top h1 (Nat.succ_pos n) with ⟨m', hm', hm'eq⟩ | htop
        · rw [hs] at hm'eq
          have : m = m' := by exact_mod_cast hm'eq
          exact this ▸ hm'
        · rw [hs] at htop; cases htop
      have htot_lt_top : total n A < ⊤ := by
        rw [total_eq_sum_single n h1 hpos]
        have hle : ∑ i ∈ Finset.Icc 1 n, single i A ≤ ∑ _i ∈ Finset.Icc 1 n, (m : ℕ∞) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          simp only [Finset.mem_Icc] at hi
          rw [← hs]
          exact single_mono A (by omega)
        refine lt_of_le_of_lt hle ?_
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [← Nat.cast_mul]
        exact ENat.natCast_lt_top _
      by_cases habove : ({w ∈ A | m < w} : Set ℕ).Nonempty
      · classical
        let m' := Nat.find habove
        have hm'_spec : m' ∈ A ∧ m < m' := Nat.find_spec habove
        have hm'_not : ¬ ReachableSingle (n + 1) A m' := by
          rw [reachableSingle_iff_le_single hpos hm'_spec.1, hs]
          intro hle
          have : m' ≤ m := by exact_mod_cast hle
          omega
        rw [reachableSingle_succ_iff_forall_gap_le h1 hpos hm'_spec.1] at hm'_not
        push Not at hm'_not
        rcases hm'_not with ⟨z, hzA, hzm', hgap⟩
        have hzm : z ≤ m := by
          by_contra hgt
          have hmz : m < z := Nat.lt_of_not_ge hgt
          have := Nat.find_min' habove ⟨hzA, hmz⟩
          omega
        exact le_trans (minGapExceeding_le_of_mem hzA hgap) (by exact_mod_cast hzm)
      · rw [Set.not_nonempty_iff_eq_empty] at habove
        have hmax : ∀ w ∈ A, w ≤ m := by
          intro w hw
          by_contra hlt
          have hmem : w ∈ ({u ∈ A | m < u} : Set ℕ) := ⟨hw, Nat.lt_of_not_ge hlt⟩
          rw [habove] at hmem
          exact hmem
        have hgap_m : gap A m = ⊤ := gap_eq_top_of_forall_le hmax
        exact minGapExceeding_le_of_mem hm_mem (hgap_m ▸ htot_lt_top)

/-! ### Corollary: Termination if and only if gaps are unbounded -/

/-- `Total(n, A) ≥ n` for every allowable set `A` containing `1`. -/
theorem natCast_le_total (n : ℕ) {A : Set ℕ} (h1 : 1 ∈ A) (hpos : ∀ w ∈ A, 0 < w) :
    (n : ℕ∞) ≤ total n A := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [total_recurrence n h1 hpos, Nat.cast_add, Nat.cast_one, add_comm (n : ℕ∞) 1]
    have h1s : (1 : ℕ∞) ≤ single (n + 1) A := by
      simpa using le_single_of_reachableSingle (reachableSingle_one (Nat.succ_pos n) h1)
    exact add_le_add h1s ih

/-- Corollary (`main.tex:285-287`, termination iff gaps are unbounded — general `ℕ∞`-gap form
valid for both finite and infinite `A`): `Single(n, A)` and `Total(n, A)` are finite for all `n`
iff the gaps `gap A x` in `A` are unbounded. -/
theorem finite_iff_unbounded_gaps {A : Set ℕ} (h1 : 1 ∈ A) (hpos : ∀ w ∈ A, 0 < w) :
    (∀ n : ℕ, single n A < ⊤ ∧ total n A < ⊤) ↔ ∀ B : ℕ, ∃ x ∈ A, (B : ℕ∞) < gap A x := by
  constructor
  · intro hfin B
    have hs := (hfin (B + 1)).1
    rw [single_recurrence B h1 hpos] at hs
    have hne : minGapExceeding A (total B A) ≠ ⊤ := ne_of_lt hs
    rw [ne_eq, minGapExceeding_eq_top_iff] at hne
    push Not at hne
    rcases hne with ⟨x, hxA, hgap⟩
    exact ⟨x, hxA, lt_of_le_of_lt (natCast_le_total B h1 hpos) hgap⟩
  · intro hunb n
    induction n with
    | zero => simp
    | succ n ih =>
      have htot_fin : total n A < ⊤ := ih.2
      cases ht : total n A with
      | top => rw [ht] at htot_fin; exact absurd htot_fin (lt_irrefl _)
      | coe T =>
        rcases hunb T with ⟨x, hxA, hgap⟩
        have hs_le : single (n + 1) A ≤ (x : ℕ∞) := by
          rw [single_recurrence n h1 hpos, ht]
          exact minGapExceeding_le_of_mem hxA hgap
        have hs_lt : single (n + 1) A < ⊤ := lt_of_le_of_lt hs_le (ENat.natCast_lt_top x)
        refine ⟨hs_lt, ?_⟩
        rw [total_recurrence n h1 hpos]
        exact WithTop.add_lt_top.mpr ⟨hs_lt, htot_fin⟩

/-- Corollary (`main.tex:285-287`, consecutive-pair form for infinite `A`): for an infinite set
`A` of positive integers containing `1`, `Single(n, A)` and `Total(n, A)` are finite for all `n`
iff the differences `y - x` between consecutive members `x < y` of `A` are unbounded. -/
theorem finite_iff_unbounded_consecutive_gaps {A : Set ℕ} (h1 : 1 ∈ A) (hpos : ∀ w ∈ A, 0 < w)
    (hinf : A.Infinite) :
    (∀ n : ℕ, single n A < ⊤ ∧ total n A < ⊤) ↔
      ∀ B : ℕ, ∃ x ∈ A, ∃ y ∈ A, IsLeast {z ∈ A | x < z} y ∧ B < y - x := by
  rw [finite_iff_unbounded_gaps h1 hpos]
  constructor
  · intro h B
    rcases h B with ⟨x, hxA, hgap⟩
    have hne : ({z ∈ A | x < z} : Set ℕ).Nonempty := by
      rcases hinf.exists_gt x with ⟨z, hzA, hxz⟩
      exact ⟨z, hzA, hxz⟩
    classical
    let y := Nat.find hne
    have hy_mem : y ∈ {z ∈ A | x < z} := Nat.find_spec hne
    have hy_least : IsLeast {z ∈ A | x < z} y := ⟨hy_mem, fun z hz ↦ Nat.find_min' hne hz⟩
    rw [gap_eq_of_isLeast hy_least] at hgap
    exact ⟨x, hxA, y, hy_mem.1, hy_least, by exact_mod_cast hgap⟩
  · intro h B
    rcases h B with ⟨x, hxA, y, _, hy_least, hBy⟩
    refine ⟨x, hxA, ?_⟩
    rw [gap_eq_of_isLeast hy_least]
    exact_mod_cast hBy

/-- Corollary (`main.tex:285-287`, game-termination form): the length of every play in
`AGG(n, A)` is uniformly bounded for every `n` iff `A` has unbounded gaps. -/
theorem play_length_bounded_iff_unbounded_gaps {A : Set ℕ} (h1 : 1 ∈ A) (hpos : ∀ w ∈ A, 0 < w) :
    (∀ n : ℕ, ∃ N : ℕ, ∀ (P : Position n A) (p : Play n A 1 (Position.empty n A) P),
      p.length ≤ N) ↔ ∀ B : ℕ, ∃ x ∈ A, (B : ℕ∞) < gap A x := by
  rw [← finite_iff_unbounded_gaps h1 hpos]
  constructor
  · intro hbound n
    rcases hbound n with ⟨N, hN⟩
    have htot_le : total n A ≤ (N : ℕ∞) := by
      rw [total_le_iff]
      intro P hP
      rw [reachable_iff] at hP
      rcases hP with ⟨p⟩
      have htv := p.totalValue_eq
      rw [Position.empty_totalValue, zero_add, one_mul] at htv
      rw [htv]
      exact_mod_cast hN P p
    have htot_lt : total n A < ⊤ := lt_of_le_of_lt htot_le (ENat.natCast_lt_top N)
    have hsing_le : single n A ≤ total n A := by
      cases n with
      | zero => simp
      | succ m =>
        rw [total_recurrence m h1 hpos]
        exact le_self_add
    exact ⟨lt_of_le_of_lt hsing_le htot_lt, htot_lt⟩
  · intro hfin n
    have htot := (hfin n).2
    cases ht : total n A with
    | top => rw [ht] at htot; exact absurd htot (lt_irrefl _)
    | coe N =>
      refine ⟨N, fun P p ↦ ?_⟩
      have hle : (P.totalValue : ℕ∞) ≤ (N : ℕ∞) :=
        ht ▸ le_total_of_reachable ((reachable_iff n A 1 P).mpr ⟨p⟩)
      have htv := p.totalValue_eq
      rw [Position.empty_totalValue, zero_add, one_mul] at htv
      rw [htv] at hle
      exact_mod_cast hle

end Papers.arxiv_1804_07396
