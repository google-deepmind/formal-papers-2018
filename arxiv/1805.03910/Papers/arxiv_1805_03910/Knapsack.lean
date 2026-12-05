module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Herzet, M. Diallo, P. Héas, "A
   Mathematical Characterization of the Performance of the 'Multi-Slice' Projector",
   arXiv:1805.03910v1 (submitted 2018-05-10), https://arxiv.org/abs/1805.03910v1. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases

/-!
# Constrained Ellipsoid-Box Quadratic Maximization

This module formalizes the closed-form solution of the constrained quadratic maximization problem
arising in the worst-case performance analysis of the multi-slice projector:
$$\sup_{\beta \in \mathbb{R}^n} \sum_{j=0}^{n-1} \beta_j^2 \quad\text{subject to}\quad
\sum_{j=0}^{n-1} \sigma_j^2 \beta_j^2 \le C, \quad |\beta_j| \le \delta_j.$$

We define the feasibility predicate `Papers.arxiv_1805_03910.IsBoxEllipsoidFeasible`, the
strict-tail cutoff index `Papers.arxiv_1805_03910.knapsackCutoffIndex`, the fractional
interpolation coefficient `Papers.arxiv_1805_03910.knapsackCutoffCoeff`, and the piecewise
value `Papers.arxiv_1805_03910.boxEllipsoidMax`. We prove attainment and global optimality via
`Papers.arxiv_1805_03910.isGreatest_boxEllipsoidMax`, tail-window bounds, agreement with the
source paper's non-strict cutoff characterization away from zero-weight degeneracies, and concrete
`Fin 3` sharpness and counterexample witnesses.

## Main declarations

* `Papers.arxiv_1805_03910.IsBoxEllipsoidFeasible`: ellipsoid and box feasibility predicate on
  `Fin n → ℝ`.
* `Papers.arxiv_1805_03910.knapsackCutoffIndex`: largest index `ℓ : Fin n` with
  `C < ∑ j with ℓ ≤ j, σ j ^ 2 * δ j ^ 2`.
* `Papers.arxiv_1805_03910.knapsackCutoffCoeff`: fractional cutoff weight in `[0, 1)`.
* `Papers.arxiv_1805_03910.boxEllipsoidMax`: closed-form maximum value.
* `Papers.arxiv_1805_03910.isGreatest_boxEllipsoidMax`: `IsGreatest` attainment and optimality
  theorem under `0 ≤ C`, `∀ j, 0 ≤ σ j`, `Antitone σ`, and `∀ j, 0 ≤ δ j`.
* `Papers.arxiv_1805_03910.sum_sq_le_boxEllipsoidMax`: feasibility upper bound corollary.
* `Papers.arxiv_1805_03910.boxEllipsoidMax_le_sum_tail_of_lt` /
  `Papers.arxiv_1805_03910.boxEllipsoidMax_le_sum_tail_of_le`: tail-window upper bounds.
* `Papers.arxiv_1805_03910.boxEllipsoidMax_eq_ge_cutoff`: equivalence with the paper's `≥`-cutoff
  formula under `0 < C ∨ ∀ j, 0 < σ j`.

## Source correspondence

* `CRM_MSROM.tex` (`arXiv:1805.03910v1`, submitted 2018-05-10), Section 3.2, lines 547–578,
  Eqs. (45)–(49): problem formulation and closed-form supremum (with trial dimension `n`, true
  distance `ε_n`, `C = 4 γ^2 ε_n^2`, and 1-based indexing `1 ... n` mapped to `Fin n`).
* `CRM_MSROM.tex`, Theorem 2, lines 141–162, Eqs. (13)–(15): worst-case bound depending on this
  supremum.

## Formalization notes

* **Zero-weight / zero-budget cutoff degeneracy (Eqs. (13)–(15) and (47)–(49))**:
  The source paper selects `ℓ` as the largest integer with
  `∑_{j=ℓ}^n σ_j^2 δ_j^2 ≥ C` whenever `∑_{j=1}^n σ_j^2 δ_j^2 ≥ C`. When `C = 0` and `σ_n = 0`
  (or `δ_n = 0`), this gives `ℓ = n`, leaving `ρ ∈ [0, 1]` underdetermined (`ρ · 0 = 0`) and
  omitting intermediate terms `δ_j^2` where `σ_j = 0` and `δ_j > 0` (see the `Fin 3` witness
  `C = 0`, `σ = ![2, 0, 0]`, `δ = ![2, 2, 2]`, where the true maximum is `8` while
  `ρ' δ_2^2 ≤ 4`). Using strict inequality `C < ∑_{j ≥ ℓ} ...` on the branch
  `C < ∑_j σ_j^2 δ_j^2` guarantees `0 < σ_ℓ^2 δ_ℓ^2` and unconditional optimality for all
  `C ≥ 0`, `Antitone σ`, `σ ≥ 0`, `δ ≥ 0`.
* **Ordering and positivity hypotheses**: Section 3.2 omits explicit `0 ≤ σ_j`, `Antitone σ`, and
  `0 ≤ δ_j` hypotheses (inherited from singular-value ordering). For the tail-window bound
  `boxEllipsoidMax σ δ C ≤ ∑_{j ≥ k} δ_j^2`, the strict condition `C < ∑_{j ≥ k} σ_j^2 δ_j^2`
  requires no ordering or strict positivity, whereas the non-strict condition
  `C ≤ ∑_{j ≥ k} σ_j^2 δ_j^2` requires both `Antitone σ` and `0 < C ∨ ∀ j, 0 < σ j`.
-/

@[expose] public section

namespace Papers.arxiv_1805_03910

section Feasibility

/-- A vector `β : Fin n → ℝ` is feasible for the ellipsoid-box problem with singular-value
weights `σ`, box half-widths `δ`, and budget `C` when `∑ j, σ j ^ 2 * β j ^ 2 ≤ C` and
`|β j| ≤ δ j` for every coordinate `j`. -/
def IsBoxEllipsoidFeasible {n : ℕ} (σ δ : Fin n → ℝ) (C : ℝ) (β : Fin n → ℝ) : Prop :=
  (∑ j : Fin n, σ j ^ 2 * β j ^ 2 ≤ C) ∧ ∀ j : Fin n, |β j| ≤ δ j

/-- Definitional equality for `IsBoxEllipsoidFeasible`. -/
theorem isBoxEllipsoidFeasible_def {n : ℕ} (σ δ : Fin n → ℝ) (C : ℝ) (β : Fin n → ℝ) :
    IsBoxEllipsoidFeasible σ δ C β =
      ((∑ j : Fin n, σ j ^ 2 * β j ^ 2 ≤ C) ∧ ∀ j : Fin n, |β j| ≤ δ j) :=
  rfl

/-- Characterization of `IsBoxEllipsoidFeasible` as a conjunction of the ellipsoid and box
constraints. -/
@[simp, grind =]
theorem isBoxEllipsoidFeasible_iff {n : ℕ} (σ δ : Fin n → ℝ) (C : ℝ) (β : Fin n → ℝ) :
    IsBoxEllipsoidFeasible σ δ C β ↔
      (∑ j : Fin n, σ j ^ 2 * β j ^ 2 ≤ C) ∧ ∀ j : Fin n, |β j| ≤ δ j :=
  Iff.rfl

end Feasibility

section Cutoff

/-- Nonemptiness of the strict-tail cutoff candidate set when `0 ≤ C` and
`C < ∑ j, σ j ^ 2 * δ j ^ 2`. -/
theorem nonempty_cutoff_filter {n : ℕ} (σ δ : Fin n → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hgt : C < ∑ j : Fin n, σ j ^ 2 * δ j ^ 2) :
    (@Finset.filter (Fin n)
      (fun ℓ : Fin n ↦ C < ∑ j : Fin n with ℓ ≤ j, σ j ^ 2 * δ j ^ 2)
      (Classical.decPred _) Finset.univ).Nonempty := by
  classical
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hgt
    linarith
  refine ⟨⟨0, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have hle : ∀ j : Fin n, (⟨0, hn⟩ : Fin n) ≤ j := fun j ↦ Nat.zero_le j.val
  simpa [Finset.filter_true_of_mem (fun j _ ↦ hle j)] using hgt

/-- The strict-tail cutoff index `ℓ : Fin n` for the ellipsoid-box maximization problem: the
largest index `ℓ` such that `C < ∑ j with ℓ ≤ j, σ j ^ 2 * δ j ^ 2`. Requiring `0 ≤ C` alongside
`C < ∑ j, σ j ^ 2 * δ j ^ 2` guarantees `0 < n` and nonemptiness of the filtered index set. -/
noncomputable def knapsackCutoffIndex {n : ℕ} (σ δ : Fin n → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hgt : C < ∑ j : Fin n, σ j ^ 2 * δ j ^ 2) : Fin n :=
  (@Finset.filter (Fin n)
    (fun ℓ : Fin n ↦ C < ∑ j : Fin n with ℓ ≤ j, σ j ^ 2 * δ j ^ 2)
    (Classical.decPred _) Finset.univ).max'
    (nonempty_cutoff_filter σ δ C hC hgt)

/-- Definitional equality for `knapsackCutoffIndex`. -/
theorem knapsackCutoffIndex_def {n : ℕ} (σ δ : Fin n → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hgt : C < ∑ j : Fin n, σ j ^ 2 * δ j ^ 2) :
    knapsackCutoffIndex σ δ C hC hgt =
      (@Finset.filter (Fin n)
        (fun ℓ : Fin n ↦ C < ∑ j : Fin n with ℓ ≤ j, σ j ^ 2 * δ j ^ 2)
        (Classical.decPred _) Finset.univ).max'
        (nonempty_cutoff_filter σ δ C hC hgt) :=
  rfl

/-- The inclusive tail sum from `knapsackCutoffIndex` strictly exceeds `C`. -/
theorem lt_sum_tail_knapsackCutoffIndex {n : ℕ} (σ δ : Fin n → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hgt : C < ∑ j : Fin n, σ j ^ 2 * δ j ^ 2) :
    C < ∑ j : Fin n with knapsackCutoffIndex σ δ C hC hgt ≤ j, σ j ^ 2 * δ j ^ 2 := by
  classical
  have hmem := Finset.max'_mem _ (nonempty_cutoff_filter σ δ C hC hgt)
  exact (Finset.mem_filter.mp hmem).2

/-- The strict tail sum strictly above `knapsackCutoffIndex` is at most `C`. -/
theorem sum_strictTail_knapsackCutoffIndex_le {n : ℕ} (σ δ : Fin n → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hgt : C < ∑ j : Fin n, σ j ^ 2 * δ j ^ 2) :
    ∑ j : Fin n with knapsackCutoffIndex σ δ C hC hgt < j, σ j ^ 2 * δ j ^ 2 ≤ C := by
  classical
  set ℓ := knapsackCutoffIndex σ δ C hC hgt
  by_contra! hlt
  have hne : ∃ j : Fin n, ℓ < j := by
    by_contra hnone
    have hnone' : ∀ j : Fin n, ¬ (ℓ < j) := fun j h ↦ hnone ⟨j, h⟩
    have hfilt : (Finset.univ.filter fun j : Fin n ↦ ℓ < j) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun j _ ↦ hnone' j
    rw [hfilt, Finset.sum_empty] at hlt
    linarith
  rcases hne with ⟨j₀, hj₀⟩
  have hsucc : ℓ.val + 1 < n := lt_of_le_of_lt hj₀ j₀.isLt
  let ℓ' : Fin n := ⟨ℓ.val + 1, hsucc⟩
  have hfilter_eq :
      (Finset.univ.filter fun j : Fin n ↦ ℓ' ≤ j) =
        Finset.univ.filter fun j : Fin n ↦ ℓ < j := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ℓ', Fin.le_def, Fin.lt_def]
    omega
  have hmem' :
      ℓ' ∈ @Finset.filter (Fin n)
        (fun m : Fin n ↦ C < ∑ j : Fin n with m ≤ j, σ j ^ 2 * δ j ^ 2)
        (Classical.decPred _) Finset.univ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa [hfilter_eq] using hlt
  have hle : ℓ' ≤ ℓ := Finset.le_max' _ ℓ' hmem'
  have : ℓ.val + 1 ≤ ℓ.val := hle
  omega

private theorem sum_tail_eq_self_add_strictTail {n : ℕ} (f : Fin n → ℝ) (ℓ : Fin n) :
    ∑ j : Fin n with ℓ ≤ j, f j = f ℓ + ∑ j : Fin n with ℓ < j, f j := by
  have hmem : ℓ ∈ Finset.univ.filter fun j : Fin n ↦ ℓ ≤ j := by simp
  rw [← Finset.add_sum_erase _ _ hmem]
  congr 1
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext j
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  constructor
  · rintro ⟨hne, hle⟩
    exact lt_of_le_of_ne hle (Ne.symm hne)
  · intro hlt
    exact ⟨ne_of_gt hlt, le_of_lt hlt⟩

/-- The cutoff coordinate weight `σ ℓ ^ 2 * δ ℓ ^ 2` is strictly positive. -/
theorem knapsackCutoffIndex_weight_pos {n : ℕ} (σ δ : Fin n → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hgt : C < ∑ j : Fin n, σ j ^ 2 * δ j ^ 2) :
    0 < σ (knapsackCutoffIndex σ δ C hC hgt) ^ 2 *
      δ (knapsackCutoffIndex σ δ C hC hgt) ^ 2 := by
  have hlt := lt_sum_tail_knapsackCutoffIndex σ δ C hC hgt
  have hle := sum_strictTail_knapsackCutoffIndex_le σ δ C hC hgt
  rw [sum_tail_eq_self_add_strictTail] at hlt
  linarith

/-- Under `0 ≤ σ ℓ`, the singular value `σ ℓ` at `ℓ = knapsackCutoffIndex` is positive. -/
theorem knapsackCutoffIndex_sigma_pos {n : ℕ} (σ δ : Fin n → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hgt : C < ∑ j : Fin n, σ j ^ 2 * δ j ^ 2)
    (hσ : 0 ≤ σ (knapsackCutoffIndex σ δ C hC hgt)) :
    0 < σ (knapsackCutoffIndex σ δ C hC hgt) := by
  have hw := knapsackCutoffIndex_weight_pos σ δ C hC hgt
  refine lt_of_le_of_ne hσ ?_
  intro h0
  rw [← h0] at hw
  simp at hw

/-- Under `0 ≤ δ ℓ`, the half-width `δ ℓ` at `ℓ = knapsackCutoffIndex` is positive. -/
theorem knapsackCutoffIndex_delta_pos {n : ℕ} (σ δ : Fin n → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hgt : C < ∑ j : Fin n, σ j ^ 2 * δ j ^ 2)
    (hδ : 0 ≤ δ (knapsackCutoffIndex σ δ C hC hgt)) :
    0 < δ (knapsackCutoffIndex σ δ C hC hgt) := by
  have hw := knapsackCutoffIndex_weight_pos σ δ C hC hgt
  refine lt_of_le_of_ne hδ ?_
  intro h0
  rw [← h0] at hw
  simp at hw

/-- The fractional coefficient `ρ ∈ [0, 1)` scaling the cutoff coordinate `δ ℓ ^ 2` so that
`ρ * σ ℓ ^ 2 * δ ℓ ^ 2 + ∑ j with ℓ < j, σ j ^ 2 * δ j ^ 2 = C`. -/
noncomputable def knapsackCutoffCoeff {n : ℕ} (σ δ : Fin n → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hgt : C < ∑ j : Fin n, σ j ^ 2 * δ j ^ 2) : ℝ :=
  (C - ∑ j : Fin n with knapsackCutoffIndex σ δ C hC hgt < j, σ j ^ 2 * δ j ^ 2) /
    (σ (knapsackCutoffIndex σ δ C hC hgt) ^ 2 *
      δ (knapsackCutoffIndex σ δ C hC hgt) ^ 2)

/-- Definitional equality for `knapsackCutoffCoeff`. -/
theorem knapsackCutoffCoeff_def {n : ℕ} (σ δ : Fin n → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hgt : C < ∑ j : Fin n, σ j ^ 2 * δ j ^ 2) :
    knapsackCutoffCoeff σ δ C hC hgt =
      (C - ∑ j : Fin n with knapsackCutoffIndex σ δ C hC hgt < j, σ j ^ 2 * δ j ^ 2) /
        (σ (knapsackCutoffIndex σ δ C hC hgt) ^ 2 *
          δ (knapsackCutoffIndex σ δ C hC hgt) ^ 2) :=
  rfl

/-- The cutoff coefficient `knapsackCutoffCoeff` is nonnegative. -/
theorem knapsackCutoffCoeff_nonneg {n : ℕ} (σ δ : Fin n → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hgt : C < ∑ j : Fin n, σ j ^ 2 * δ j ^ 2) :
    0 ≤ knapsackCutoffCoeff σ δ C hC hgt := by
  unfold knapsackCutoffCoeff
  have hle := sum_strictTail_knapsackCutoffIndex_le σ δ C hC hgt
  have hw := knapsackCutoffIndex_weight_pos σ δ C hC hgt
  exact div_nonneg (sub_nonneg.mpr hle) (le_of_lt hw)

/-- The cutoff coefficient `knapsackCutoffCoeff` is strictly less than `1`. -/
theorem knapsackCutoffCoeff_lt_one {n : ℕ} (σ δ : Fin n → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hgt : C < ∑ j : Fin n, σ j ^ 2 * δ j ^ 2) :
    knapsackCutoffCoeff σ δ C hC hgt < 1 := by
  unfold knapsackCutoffCoeff
  have hlt := lt_sum_tail_knapsackCutoffIndex σ δ C hC hgt
  rw [sum_tail_eq_self_add_strictTail] at hlt
  have hw := knapsackCutoffIndex_weight_pos σ δ C hC hgt
  exact (div_lt_one hw).mpr (by linarith)

/-- Budget-balance identity at `ℓ = knapsackCutoffIndex` and `ρ = knapsackCutoffCoeff`. -/
theorem knapsackCutoffCoeff_mul_add {n : ℕ} (σ δ : Fin n → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hgt : C < ∑ j : Fin n, σ j ^ 2 * δ j ^ 2) :
    knapsackCutoffCoeff σ δ C hC hgt *
        σ (knapsackCutoffIndex σ δ C hC hgt) ^ 2 *
        δ (knapsackCutoffIndex σ δ C hC hgt) ^ 2 +
      ∑ j : Fin n with knapsackCutoffIndex σ δ C hC hgt < j, σ j ^ 2 * δ j ^ 2 = C := by
  unfold knapsackCutoffCoeff
  have hw := ne_of_gt (knapsackCutoffIndex_weight_pos σ δ C hC hgt)
  rw [mul_assoc, div_mul_cancel₀ _ hw, sub_add_cancel]

end Cutoff

section BoxEllipsoidMax

/-- Closed-form optimal objective value of the ellipsoid-box quadratic maximization problem with
weights `σ`, box half-widths `δ`, and budget `C`. -/
noncomputable def boxEllipsoidMax {n : ℕ} (σ δ : Fin n → ℝ) (C : ℝ) : ℝ :=
  @dite ℝ (0 ≤ C ∧ C < ∑ j : Fin n, σ j ^ 2 * δ j ^ 2) (Classical.dec _)
    (fun h ↦
      (∑ j : Fin n with knapsackCutoffIndex σ δ C h.1 h.2 < j, δ j ^ 2) +
        knapsackCutoffCoeff σ δ C h.1 h.2 * δ (knapsackCutoffIndex σ δ C h.1 h.2) ^ 2)
    (fun _ ↦ ∑ j : Fin n, δ j ^ 2)

/-- Definitional equality for `boxEllipsoidMax`. -/
theorem boxEllipsoidMax_def {n : ℕ} (σ δ : Fin n → ℝ) (C : ℝ) :
    boxEllipsoidMax σ δ C =
      @dite ℝ (0 ≤ C ∧ C < ∑ j : Fin n, σ j ^ 2 * δ j ^ 2) (Classical.dec _)
        (fun h ↦
          (∑ j : Fin n with knapsackCutoffIndex σ δ C h.1 h.2 < j, δ j ^ 2) +
            knapsackCutoffCoeff σ δ C h.1 h.2 * δ (knapsackCutoffIndex σ δ C h.1 h.2) ^ 2)
        (fun _ ↦ ∑ j : Fin n, δ j ^ 2) :=
  rfl

/-- When the box corner `δ` fits inside the ellipsoid budget (`∑ j, σ j ^ 2 * δ j ^ 2 ≤ C`),
`boxEllipsoidMax` simplifies to the unconstrained box sum `∑ j, δ j ^ 2`. -/
theorem boxEllipsoidMax_of_le {n : ℕ} (σ δ : Fin n → ℝ) (C : ℝ)
    (hle : ∑ j : Fin n, σ j ^ 2 * δ j ^ 2 ≤ C) :
    boxEllipsoidMax σ δ C = ∑ j : Fin n, δ j ^ 2 := by
  classical
  rw [boxEllipsoidMax_def]
  split_ifs with h
  · exact absurd h.2 (not_lt_of_ge hle)
  · rfl

/-- When `0 ≤ C` and `C < ∑ j, σ j ^ 2 * δ j ^ 2`, `boxEllipsoidMax` equals the cutoff tail sum
plus `knapsackCutoffCoeff * δ ℓ ^ 2`. -/
theorem boxEllipsoidMax_of_lt {n : ℕ} (σ δ : Fin n → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hgt : C < ∑ j : Fin n, σ j ^ 2 * δ j ^ 2) :
    boxEllipsoidMax σ δ C =
      (∑ j : Fin n with knapsackCutoffIndex σ δ C hC hgt < j, δ j ^ 2) +
        knapsackCutoffCoeff σ δ C hC hgt * δ (knapsackCutoffIndex σ δ C hC hgt) ^ 2 := by
  classical
  rw [boxEllipsoidMax_def]
  split_ifs with h
  · rfl
  · exact absurd ⟨hC, hgt⟩ h

/-- `boxEllipsoidMax σ δ C` is always nonnegative. -/
theorem boxEllipsoidMax_nonneg {n : ℕ} (σ δ : Fin n → ℝ) (C : ℝ) :
    0 ≤ boxEllipsoidMax σ δ C := by
  classical
  by_cases h : 0 ≤ C ∧ C < ∑ j : Fin n, σ j ^ 2 * δ j ^ 2
  · rw [boxEllipsoidMax_of_lt σ δ C h.1 h.2]
    refine add_nonneg (Finset.sum_nonneg fun j _ ↦ sq_nonneg _) ?_
    exact mul_nonneg (knapsackCutoffCoeff_nonneg σ δ C h.1 h.2) (sq_nonneg _)
  · rw [boxEllipsoidMax_def]
    split_ifs
    exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _

end BoxEllipsoidMax

section Optimality

private theorem sum_univ_split_cutoff {n : ℕ} (f : Fin n → ℝ) (ℓ : Fin n) :
    ∑ j : Fin n, f j =
      (∑ j : Fin n with j ≤ ℓ, f j) + ∑ j : Fin n with ℓ < j, f j := by
  have hd : Disjoint (Finset.univ.filter fun j : Fin n ↦ j ≤ ℓ)
      (Finset.univ.filter fun j : Fin n ↦ ℓ < j) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    exact not_lt_of_ge hj1 hj2
  have hu : (Finset.univ.filter fun j : Fin n ↦ j ≤ ℓ) ∪
      (Finset.univ.filter fun j : Fin n ↦ ℓ < j) = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_or_gt j ℓ
  rw [← Finset.sum_union hd, hu]

private theorem sum_le_cutoff_eq_add {n : ℕ} (f : Fin n → ℝ) (ℓ : Fin n) :
    ∑ j : Fin n with j ≤ ℓ, f j = (∑ j : Fin n with j < ℓ, f j) + f ℓ := by
  have hmem : ℓ ∈ Finset.univ.filter fun j : Fin n ↦ j ≤ ℓ := by simp
  rw [← Finset.add_sum_erase _ _ hmem, add_comm]
  congr 1
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext j
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  constructor
  · rintro ⟨hne, hle⟩
    exact lt_of_le_of_ne hle hne
  · intro hlt
    exact ⟨ne_of_lt hlt, le_of_lt hlt⟩

private theorem exists_feasible_of_cutoff {n : ℕ} (σ δ : Fin n → ℝ) (C : ℝ)
    (hδ : ∀ j, 0 ≤ δ j) (ℓ : Fin n) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hbal : ρ * σ ℓ ^ 2 * δ ℓ ^ 2 + ∑ j : Fin n with ℓ < j, σ j ^ 2 * δ j ^ 2 ≤ C) :
    ∃ β : Fin n → ℝ, IsBoxEllipsoidFeasible σ δ C β ∧
      ∑ j : Fin n, β j ^ 2 = (∑ j : Fin n with ℓ < j, δ j ^ 2) + ρ * δ ℓ ^ 2 := by
  let β : Fin n → ℝ := fun j ↦ if ℓ < j then δ j else if j = ℓ then Real.sqrt ρ * δ ℓ else 0
  refine ⟨β, ⟨?_, ?_⟩, ?_⟩
  · have hterm : ∀ j : Fin n,
        σ j ^ 2 * β j ^ 2 =
          if ℓ < j then σ j ^ 2 * δ j ^ 2
          else if j = ℓ then ρ * σ ℓ ^ 2 * δ ℓ ^ 2
          else 0 := by
      intro j
      by_cases hj1 : ℓ < j
      · simp [β, hj1]
      · by_cases hj2 : j = ℓ
        · subst hj2
          simp only [β, lt_irrefl, ↓reduceIte]
          rw [mul_pow, Real.sq_sqrt hρ.1]
          ring
        · simp [β, hj1, hj2]
    have hsum :
        ∑ j : Fin n, σ j ^ 2 * β j ^ 2 =
          ρ * σ ℓ ^ 2 * δ ℓ ^ 2 + ∑ j : Fin n with ℓ < j, σ j ^ 2 * δ j ^ 2 := by
      rw [Finset.sum_congr rfl (fun j _ ↦ hterm j)]
      rw [sum_univ_split_cutoff _ ℓ, sum_le_cutoff_eq_add _ ℓ]
      have hlt_zero :
          ∑ j : Fin n with j < ℓ,
            (if ℓ < j then σ j ^ 2 * δ j ^ 2
             else if j = ℓ then ρ * σ ℓ ^ 2 * δ ℓ ^ 2 else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjlt : j < ℓ := (Finset.mem_filter.mp hj).2
        simp [not_lt_of_gt hjlt, ne_of_lt hjlt]
      have hgt_sum :
          ∑ j : Fin n with ℓ < j,
            (if ℓ < j then σ j ^ 2 * δ j ^ 2
             else if j = ℓ then ρ * σ ℓ ^ 2 * δ ℓ ^ 2 else 0) =
            ∑ j : Fin n with ℓ < j, σ j ^ 2 * δ j ^ 2 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjgt : ℓ < j := (Finset.mem_filter.mp hj).2
        simp [hjgt]
      rw [hlt_zero, hgt_sum, zero_add]
      simp only [lt_irrefl, ↓reduceIte]
    linarith
  · intro j
    by_cases hj1 : ℓ < j
    · simp [β, hj1, abs_of_nonneg (hδ j)]
    · by_cases hj2 : j = ℓ
      · subst hj2
        simp only [β, lt_irrefl, ↓reduceIte, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
          abs_of_nonneg (hδ _)]
        calc
          Real.sqrt ρ * δ j ≤ 1 * δ j :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr hρ.2) (hδ j)
          _ = δ j := one_mul _
      · simp [β, hj1, hj2, hδ j]
  · have hterm : ∀ j : Fin n,
        β j ^ 2 = if ℓ < j then δ j ^ 2 else if j = ℓ then ρ * δ ℓ ^ 2 else 0 := by
      intro j
      by_cases hj1 : ℓ < j
      · simp [β, hj1]
      · by_cases hj2 : j = ℓ
        · subst hj2
          simp only [β, lt_irrefl, ↓reduceIte]
          rw [mul_pow, Real.sq_sqrt hρ.1]
        · simp [β, hj1, hj2]
    rw [Finset.sum_congr rfl (fun j _ ↦ hterm j)]
    rw [sum_univ_split_cutoff _ ℓ, sum_le_cutoff_eq_add _ ℓ]
    have hlt_zero :
        ∑ j : Fin n with j < ℓ,
          (if ℓ < j then δ j ^ 2 else if j = ℓ then ρ * δ ℓ ^ 2 else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjlt : j < ℓ := (Finset.mem_filter.mp hj).2
      simp [not_lt_of_gt hjlt, ne_of_lt hjlt]
    have hgt_sum :
        ∑ j : Fin n with ℓ < j,
          (if ℓ < j then δ j ^ 2 else if j = ℓ then ρ * δ ℓ ^ 2 else 0) =
          ∑ j : Fin n with ℓ < j, δ j ^ 2 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjgt : ℓ < j := (Finset.mem_filter.mp hj).2
      simp [hjgt]
    rw [hlt_zero, hgt_sum, zero_add]
    simp only [lt_irrefl, ↓reduceIte]
    ring

private theorem sum_sq_le_of_cutoff {n : ℕ} (σ δ : Fin n → ℝ) (C : ℝ)
    (hσ : ∀ j, 0 ≤ σ j) (hσ_anti : Antitone σ) (hδ : ∀ j, 0 ≤ δ j)
    {ℓ : Fin n} (hσℓ : 0 < σ ℓ) {ρ : ℝ}
    (hbal : ρ * σ ℓ ^ 2 * δ ℓ ^ 2 + ∑ j : Fin n with ℓ < j, σ j ^ 2 * δ j ^ 2 = C)
    {β : Fin n → ℝ} (hβ : IsBoxEllipsoidFeasible σ δ C β) :
    ∑ j : Fin n, β j ^ 2 ≤ (∑ j : Fin n with ℓ < j, δ j ^ 2) + ρ * δ ℓ ^ 2 := by
  have hβ_sq : ∀ j : Fin n, β j ^ 2 ≤ δ j ^ 2 := fun j ↦ by
    have habs : |β j| ≤ |δ j| := by simpa [abs_of_nonneg (hδ j)] using hβ.2 j
    exact sq_le_sq.mpr habs
  have h1 :
      σ ℓ ^ 2 * ∑ j : Fin n with j ≤ ℓ, β j ^ 2 ≤
        ∑ j : Fin n with j ≤ ℓ, σ j ^ 2 * β j ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjle : j ≤ ℓ := (Finset.mem_filter.mp hj).2
    have hσj : σ ℓ ≤ σ j := hσ_anti hjle
    have hσj_sq : σ ℓ ^ 2 ≤ σ j ^ 2 := sq_le_sq' (by linarith [hσ ℓ, hσ j]) hσj
    exact mul_le_mul_of_nonneg_right hσj_sq (sq_nonneg _)
  have h2 :
      (∑ j : Fin n with j ≤ ℓ, σ j ^ 2 * β j ^ 2) +
          ∑ j : Fin n with ℓ < j, σ j ^ 2 * β j ^ 2 ≤
        ρ * σ ℓ ^ 2 * δ ℓ ^ 2 + ∑ j : Fin n with ℓ < j, σ j ^ 2 * δ j ^ 2 := by
    rw [← sum_univ_split_cutoff (fun j ↦ σ j ^ 2 * β j ^ 2) ℓ, hbal]
    exact hβ.1
  have h3 :
      ∑ j : Fin n with ℓ < j, σ j ^ 2 * (δ j ^ 2 - β j ^ 2) ≤
        ∑ j : Fin n with ℓ < j, σ ℓ ^ 2 * (δ j ^ 2 - β j ^ 2) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjgt : ℓ < j := (Finset.mem_filter.mp hj).2
    have hσj : σ j ≤ σ ℓ := hσ_anti (le_of_lt hjgt)
    have hσj_sq : σ j ^ 2 ≤ σ ℓ ^ 2 := sq_le_sq' (by linarith [hσ ℓ, hσ j]) hσj
    exact mul_le_mul_of_nonneg_right hσj_sq (sub_nonneg.mpr (hβ_sq j))
  have hsum_diff1 :
      ∑ j : Fin n with ℓ < j, σ j ^ 2 * (δ j ^ 2 - β j ^ 2) =
        (∑ j : Fin n with ℓ < j, σ j ^ 2 * δ j ^ 2) -
          ∑ j : Fin n with ℓ < j, σ j ^ 2 * β j ^ 2 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hsum_diff2 :
      ∑ j : Fin n with ℓ < j, σ ℓ ^ 2 * (δ j ^ 2 - β j ^ 2) =
        σ ℓ ^ 2 * (∑ j : Fin n with ℓ < j, δ j ^ 2) -
          σ ℓ ^ 2 * ∑ j : Fin n with ℓ < j, β j ^ 2 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h4 :
      σ ℓ ^ 2 * ∑ j : Fin n, β j ^ 2 ≤
        σ ℓ ^ 2 * ((∑ j : Fin n with ℓ < j, δ j ^ 2) + ρ * δ ℓ ^ 2) := by
    rw [sum_univ_split_cutoff (fun j ↦ β j ^ 2) ℓ, mul_add]
    rw [hsum_diff1, hsum_diff2] at h3
    linarith
  exact le_of_mul_le_mul_left h4 (sq_pos_of_pos hσℓ)

/-- Any feasible vector `β` satisfies `∑ j, β j ^ 2 ≤ boxEllipsoidMax σ δ C` under
nonnegativity of `C`, `σ`, `δ` and antitone monotonicity of `σ`. -/
theorem sum_sq_le_boxEllipsoidMax {n : ℕ} (σ δ : Fin n → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hσ : ∀ j, 0 ≤ σ j) (hσ_anti : Antitone σ) (hδ : ∀ j, 0 ≤ δ j)
    {β : Fin n → ℝ} (hβ : IsBoxEllipsoidFeasible σ δ C β) :
    ∑ j : Fin n, β j ^ 2 ≤ boxEllipsoidMax σ δ C := by
  classical
  by_cases hlt : C < ∑ j : Fin n, σ j ^ 2 * δ j ^ 2
  · rw [boxEllipsoidMax_of_lt σ δ C hC hlt]
    exact sum_sq_le_of_cutoff σ δ C hσ hσ_anti hδ
      (knapsackCutoffIndex_sigma_pos σ δ C hC hlt (hσ _))
      (knapsackCutoffCoeff_mul_add σ δ C hC hlt) hβ
  · have hle : ∑ j : Fin n, σ j ^ 2 * δ j ^ 2 ≤ C := not_lt.mp hlt
    rw [boxEllipsoidMax_of_le σ δ C hle]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have habs : |β j| ≤ |δ j| := by simpa [abs_of_nonneg (hδ j)] using hβ.2 j
    exact sq_le_sq.mpr habs

/-- Main optimality theorem: `boxEllipsoidMax σ δ C` is the greatest element of
`(fun β ↦ ∑ j, β j ^ 2) '' {β | IsBoxEllipsoidFeasible σ δ C β}` whenever `0 ≤ C`,
`∀ j, 0 ≤ σ j`, `Antitone σ`, and `∀ j, 0 ≤ δ j`. -/
theorem isGreatest_boxEllipsoidMax {n : ℕ} (σ δ : Fin n → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hσ : ∀ j, 0 ≤ σ j) (hσ_anti : Antitone σ) (hδ : ∀ j, 0 ≤ δ j) :
    IsGreatest ((fun β : Fin n → ℝ ↦ ∑ j : Fin n, β j ^ 2) ''
      {β | IsBoxEllipsoidFeasible σ δ C β}) (boxEllipsoidMax σ δ C) := by
  classical
  refine ⟨?_, ?_⟩
  · by_cases hlt : C < ∑ j : Fin n, σ j ^ 2 * δ j ^ 2
    · rw [boxEllipsoidMax_of_lt σ δ C hC hlt]
      have hρ : knapsackCutoffCoeff σ δ C hC hlt ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨knapsackCutoffCoeff_nonneg σ δ C hC hlt,
          le_of_lt (knapsackCutoffCoeff_lt_one σ δ C hC hlt)⟩
      rcases exists_feasible_of_cutoff σ δ C hδ (knapsackCutoffIndex σ δ C hC hlt) hρ
          (le_of_eq (knapsackCutoffCoeff_mul_add σ δ C hC hlt)) with ⟨β, hβ, hsum⟩
      exact ⟨β, hβ, hsum⟩
    · have hle : ∑ j : Fin n, σ j ^ 2 * δ j ^ 2 ≤ C := not_lt.mp hlt
      rw [boxEllipsoidMax_of_le σ δ C hle]
      refine ⟨δ, ⟨hle, fun j ↦ by simp [abs_of_nonneg (hδ j)]⟩, rfl⟩
  · rintro _ ⟨β, hβ, rfl⟩
    exact sum_sq_le_boxEllipsoidMax σ δ C hC hσ hσ_anti hδ hβ

end Optimality

section TailAndAgreement

/-- Strict tail-window bound: if `C < ∑ j with k ≤ j, σ j ^ 2 * δ j ^ 2`, then
`boxEllipsoidMax σ δ C ≤ ∑ j with k ≤ j, δ j ^ 2` without needing `Antitone σ` or `0 < σ`. -/
theorem boxEllipsoidMax_le_sum_tail_of_lt {n : ℕ} (σ δ : Fin n → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (k : Fin n) (hk : C < ∑ j : Fin n with k ≤ j, σ j ^ 2 * δ j ^ 2) :
    boxEllipsoidMax σ δ C ≤ ∑ j : Fin n with k ≤ j, δ j ^ 2 := by
  classical
  have hgt : C < ∑ j : Fin n, σ j ^ 2 * δ j ^ 2 := by
    refine lt_of_lt_of_le hk ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun j _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [boxEllipsoidMax_of_lt σ δ C hC hgt]
  set ℓ := knapsackCutoffIndex σ δ C hC hgt
  set ρ := knapsackCutoffCoeff σ δ C hC hgt
  have hmem :
      k ∈ @Finset.filter (Fin n)
        (fun m : Fin n ↦ C < ∑ j : Fin n with m ≤ j, σ j ^ 2 * δ j ^ 2)
        (Classical.decPred _) Finset.univ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
  have hkℓ : k ≤ ℓ := Finset.le_max' _ k hmem
  have h1 :
      (∑ j : Fin n with ℓ < j, δ j ^ 2) + ρ * δ ℓ ^ 2 ≤
        (∑ j : Fin n with ℓ < j, δ j ^ 2) + δ ℓ ^ 2 := by
    have hρ1 : ρ ≤ 1 := le_of_lt (knapsackCutoffCoeff_lt_one σ δ C hC hgt)
    linarith [mul_le_mul_of_nonneg_right hρ1 (sq_nonneg (δ ℓ))]
  have h2 :
      (∑ j : Fin n with ℓ < j, δ j ^ 2) + δ ℓ ^ 2 = ∑ j : Fin n with ℓ ≤ j, δ j ^ 2 := by
    rw [sum_tail_eq_self_add_strictTail (fun j ↦ δ j ^ 2) ℓ, add_comm]
  have h3 :
      ∑ j : Fin n with ℓ ≤ j, δ j ^ 2 ≤ ∑ j : Fin n with k ≤ j, δ j ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ ↦ sq_nonneg _)
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact le_trans hkℓ hj
  exact le_trans h1 (h2 ▸ h3)

private theorem sigma_pos_le_of_tail_le {n : ℕ} (σ δ : Fin n → ℝ) (C : ℝ)
    (hσ : ∀ j, 0 ≤ σ j) (hσ_anti : Antitone σ)
    (hpos : 0 < C ∨ ∀ j, 0 < σ j) {k : Fin n}
    (hk : C ≤ ∑ j : Fin n with k ≤ j, σ j ^ 2 * δ j ^ 2) :
    ∀ j : Fin n, j ≤ k → 0 < σ j := by
  intro j hjk
  rcases hpos with hCpos | hσpos
  · have htail_pos : 0 < ∑ m : Fin n with k ≤ m, σ m ^ 2 * δ m ^ 2 :=
      lt_of_lt_of_le hCpos hk
    have hex : ∃ m ∈ Finset.univ.filter (fun m : Fin n ↦ k ≤ m),
        0 < σ m ^ 2 * δ m ^ 2 := by
      by_contra hnone
      push Not at hnone
      have hle0 : ∑ m : Fin n with k ≤ m, σ m ^ 2 * δ m ^ 2 ≤ 0 :=
        Finset.sum_nonpos fun m hm ↦ hnone m hm
      exact not_lt_of_ge hle0 htail_pos
    rcases hex with ⟨m, hm, hmpos⟩
    have hkm : k ≤ m := (Finset.mem_filter.mp hm).2
    have hσm : 0 < σ m := by
      refine lt_of_le_of_ne (hσ m) ?_
      intro h0
      rw [← h0] at hmpos
      simp at hmpos
    exact lt_of_lt_of_le hσm (hσ_anti (le_trans hjk hkm))
  · exact hσpos j

/-- Non-strict tail-window bound: under `0 ≤ C`, `∀ j, 0 ≤ σ j`, `Antitone σ`, and
`hpos : 0 < C ∨ ∀ j, 0 < σ j`, if `C ≤ ∑ j with k ≤ j, σ j ^ 2 * δ j ^ 2`, then
`boxEllipsoidMax σ δ C ≤ ∑ j with k ≤ j, δ j ^ 2`. Both `Antitone σ` and `hpos` are necessary for
the non-strict inequality. -/
theorem boxEllipsoidMax_le_sum_tail_of_le {n : ℕ} (σ δ : Fin n → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hσ : ∀ j, 0 ≤ σ j) (hσ_anti : Antitone σ)
    (hpos : 0 < C ∨ ∀ j, 0 < σ j) (k : Fin n)
    (hk : C ≤ ∑ j : Fin n with k ≤ j, σ j ^ 2 * δ j ^ 2) :
    boxEllipsoidMax σ δ C ≤ ∑ j : Fin n with k ≤ j, δ j ^ 2 := by
  classical
  have hσ_pos_le := sigma_pos_le_of_tail_le σ δ C hσ hσ_anti hpos hk
  by_cases hk_lt : C < ∑ j : Fin n with k ≤ j, σ j ^ 2 * δ j ^ 2
  · exact boxEllipsoidMax_le_sum_tail_of_lt σ δ C hC k hk_lt
  · have hk_eq : ∑ j : Fin n with k ≤ j, σ j ^ 2 * δ j ^ 2 = C :=
      le_antisymm (not_lt.mp hk_lt) hk
    by_cases hgt : C < ∑ j : Fin n, σ j ^ 2 * δ j ^ 2
    · rw [boxEllipsoidMax_of_lt σ δ C hC hgt]
      set ℓ := knapsackCutoffIndex σ δ C hC hgt
      set ρ := knapsackCutoffCoeff σ δ C hC hgt
      have hℓ_lt_k : ℓ < k := by
        by_contra hkle
        have hk_le_ℓ : k ≤ ℓ := not_lt.mp hkle
        have htail_le :
            ∑ j : Fin n with ℓ ≤ j, σ j ^ 2 * δ j ^ 2 ≤
              ∑ j : Fin n with k ≤ j, σ j ^ 2 * δ j ^ 2 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_
            (fun j _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact le_trans hk_le_ℓ hj
        have hlt_ℓ := lt_sum_tail_knapsackCutoffIndex σ δ C hC hgt
        linarith
      have hsub :
          (Finset.univ.filter fun j : Fin n ↦ k ≤ j) ⊆
            Finset.univ.filter fun j : Fin n ↦ ℓ < j := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact lt_of_lt_of_le hℓ_lt_k hj
      have hstrict_le := sum_strictTail_knapsackCutoffIndex_le σ δ C hC hgt
      have hk_le_strict :
          ∑ j : Fin n with k ≤ j, σ j ^ 2 * δ j ^ 2 ≤
            ∑ j : Fin n with ℓ < j, σ j ^ 2 * δ j ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun j _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      have hstrict_eq :
          ∑ j : Fin n with ℓ < j, σ j ^ 2 * δ j ^ 2 = C := by
        linarith
      have hρ_zero : ρ = 0 := by
        change knapsackCutoffCoeff σ δ C hC hgt = 0
        unfold knapsackCutoffCoeff
        rw [hstrict_eq, sub_self, zero_div]
      have hdiff_zero :
          ∑ j ∈ (Finset.univ.filter fun j : Fin n ↦ ℓ < j) \
              (Finset.univ.filter fun j : Fin n ↦ k ≤ j),
            σ j ^ 2 * δ j ^ 2 = 0 := by
        have hsplit := Finset.sum_sdiff hsub (f := fun j ↦ σ j ^ 2 * δ j ^ 2)
        linarith
      have hdelta_zero :
          ∀ j ∈ (Finset.univ.filter fun j : Fin n ↦ ℓ < j) \
              (Finset.univ.filter fun j : Fin n ↦ k ≤ j),
            δ j ^ 2 = 0 := by
        intro j hj
        have hj_term : σ j ^ 2 * δ j ^ 2 = 0 := by
          refine le_antisymm ?_ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          calc
            σ j ^ 2 * δ j ^ 2 ≤
                ∑ m ∈ (Finset.univ.filter fun m : Fin n ↦ ℓ < m) \
                    (Finset.univ.filter fun m : Fin n ↦ k ≤ m),
                  σ m ^ 2 * δ m ^ 2 :=
              Finset.single_le_sum (fun m _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) hj
            _ = 0 := hdiff_zero
        have hj_not_k : ¬ k ≤ j := by
          intro hkj
          exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩)
        have hj_pos : 0 < σ j := hσ_pos_le j (le_of_lt (not_le.mp hj_not_k))
        have hsq_pos : σ j ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hj_pos)
        exact (mul_eq_zero.mp hj_term).resolve_left hsq_pos
      have hsum_δ_sdiff :
          ∑ j ∈ (Finset.univ.filter fun j : Fin n ↦ ℓ < j) \
              (Finset.univ.filter fun j : Fin n ↦ k ≤ j),
            δ j ^ 2 = 0 :=
        Finset.sum_eq_zero hdelta_zero
      have hsplit_δ := Finset.sum_sdiff hsub (f := fun j ↦ δ j ^ 2)
      rw [hρ_zero, zero_mul, add_zero, ← hsplit_δ, hsum_δ_sdiff, zero_add]
    · have hle_all : ∑ j : Fin n, σ j ^ 2 * δ j ^ 2 ≤ C := not_lt.mp hgt
      rw [boxEllipsoidMax_of_le σ δ C hle_all]
      have hsub : (Finset.univ.filter fun j : Fin n ↦ k ≤ j) ⊆ Finset.univ :=
        Finset.subset_univ _
      have hdiff_zero :
          ∑ j ∈ Finset.univ \ (Finset.univ.filter fun j : Fin n ↦ k ≤ j),
            σ j ^ 2 * δ j ^ 2 = 0 := by
        have hsplit := Finset.sum_sdiff hsub (f := fun j ↦ σ j ^ 2 * δ j ^ 2)
        have hdiff_nonneg :
            0 ≤ ∑ j ∈ Finset.univ \ (Finset.univ.filter fun j : Fin n ↦ k ≤ j),
              σ j ^ 2 * δ j ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
        linarith
      have hdelta_zero :
          ∀ j ∈ Finset.univ \ (Finset.univ.filter fun j : Fin n ↦ k ≤ j), δ j ^ 2 = 0 := by
        intro j hj
        have hj_term : σ j ^ 2 * δ j ^ 2 = 0 := by
          refine le_antisymm ?_ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          calc
            σ j ^ 2 * δ j ^ 2 ≤
                ∑ m ∈ Finset.univ \ (Finset.univ.filter fun m : Fin n ↦ k ≤ m),
                  σ m ^ 2 * δ m ^ 2 :=
              Finset.single_le_sum (fun m _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) hj
            _ = 0 := hdiff_zero
        have hj_not_k : ¬ k ≤ j := by
          intro hkj
          exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩)
        have hj_pos : 0 < σ j := hσ_pos_le j (le_of_lt (not_le.mp hj_not_k))
        have hsq_pos : σ j ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hj_pos)
        exact (mul_eq_zero.mp hj_term).resolve_left hsq_pos
      have hsum_δ_sdiff :
          ∑ j ∈ Finset.univ \ (Finset.univ.filter fun j : Fin n ↦ k ≤ j), δ j ^ 2 = 0 :=
        Finset.sum_eq_zero hdelta_zero
      have hsplit_δ := Finset.sum_sdiff hsub (f := fun j ↦ δ j ^ 2)
      linarith

/-- Agreement between `boxEllipsoidMax` and the non-strict `≥`-cutoff formulation whenever
`0 < C ∨ ∀ j, 0 < σ j` holds alongside `0 ≤ C`, `∀ j, 0 ≤ σ j`, `Antitone σ`, `∀ j, 0 ≤ δ j`,
and `C ≤ ∑ j with ℓ' ≤ j, σ j ^ 2 * δ j ^ 2`. -/
theorem boxEllipsoidMax_eq_ge_cutoff {n : ℕ} (σ δ : Fin n → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hσ : ∀ j, 0 ≤ σ j) (hσ_anti : Antitone σ) (hδ : ∀ j, 0 ≤ δ j)
    (hpos : 0 < C ∨ ∀ j, 0 < σ j)
    {ℓ' : Fin n} (hℓ' : C ≤ ∑ j : Fin n with ℓ' ≤ j, σ j ^ 2 * δ j ^ 2)
    {ρ' : ℝ} (hρ' : ρ' ∈ Set.Icc (0 : ℝ) 1)
    (hρ'_eq : ρ' * σ ℓ' ^ 2 * δ ℓ' ^ 2 + ∑ j : Fin n with ℓ' < j, σ j ^ 2 * δ j ^ 2 = C) :
    boxEllipsoidMax σ δ C = (∑ j : Fin n with ℓ' < j, δ j ^ 2) + ρ' * δ ℓ' ^ 2 := by
  have hσℓ' : 0 < σ ℓ' := sigma_pos_le_of_tail_le σ δ C hσ hσ_anti hpos hℓ' ℓ' le_rfl
  have hle1 :
      (∑ j : Fin n with ℓ' < j, δ j ^ 2) + ρ' * δ ℓ' ^ 2 ≤ boxEllipsoidMax σ δ C := by
    rcases exists_feasible_of_cutoff σ δ C hδ ℓ' hρ' (le_of_eq hρ'_eq) with ⟨β, hβ, hsum⟩
    rw [← hsum]
    exact sum_sq_le_boxEllipsoidMax σ δ C hC hσ hσ_anti hδ hβ
  have hle2 :
      boxEllipsoidMax σ δ C ≤ (∑ j : Fin n with ℓ' < j, δ j ^ 2) + ρ' * δ ℓ' ^ 2 := by
    rcases (isGreatest_boxEllipsoidMax σ δ C hC hσ hσ_anti hδ).1 with ⟨β, hβ, hsum⟩
    rw [← hsum]
    exact sum_sq_le_of_cutoff σ δ C hσ hσ_anti hδ hσℓ' hρ'_eq hβ
  exact le_antisymm hle2 hle1

end TailAndAgreement

section Witnesses

/-- Concrete `Fin 3` interior attainment witness: for `σ = ![2, 1, 0]`, `δ = ![2, 2, 2]`, and
`C = 1`, `boxEllipsoidMax σ δ 1 = 5`, attained by `β = ![0, 1, 2]`. -/
theorem boxEllipsoidMax_fin3_interior_witness :
    let σ : Fin 3 → ℝ := ![2, 1, 0]
    let δ : Fin 3 → ℝ := ![2, 2, 2]
    let β : Fin 3 → ℝ := ![0, 1, 2]
    IsBoxEllipsoidFeasible σ δ 1 β ∧
      ∑ j : Fin 3, β j ^ 2 = 5 ∧
      boxEllipsoidMax σ δ 1 = 5 := by
  classical
  intro σ δ β
  have hfeas : IsBoxEllipsoidFeasible σ δ 1 β := by
    refine ⟨?_, fun j ↦ ?_⟩
    · norm_num [Fin.sum_univ_three, σ, β]
    · fin_cases j <;> norm_num [β, δ]
  have hsum : ∑ j : Fin 3, β j ^ 2 = 5 := by
    norm_num [Fin.sum_univ_three, β]
  have hgt : (1 : ℝ) < ∑ j : Fin 3, σ j ^ 2 * δ j ^ 2 := by
    norm_num [Fin.sum_univ_three, σ, δ]
  have hℓ : knapsackCutoffIndex σ δ 1 (by norm_num) hgt = 1 := by
    set ℓ := knapsackCutoffIndex σ δ 1 (by norm_num) hgt
    have h1_mem :
        (1 : Fin 3) ∈ @Finset.filter (Fin 3)
          (fun m : Fin 3 ↦ (1 : ℝ) < ∑ j : Fin 3 with m ≤ j, σ j ^ 2 * δ j ^ 2)
          (Classical.decPred _) Finset.univ := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [Finset.sum_filter, Fin.sum_univ_three]
      norm_num [σ, δ]
    have h1_le : (1 : Fin 3) ≤ ℓ := Finset.le_max' _ 1 h1_mem
    have hne2 : ℓ ≠ 2 := by
      intro h2
      have hlt := lt_sum_tail_knapsackCutoffIndex σ δ 1 (by norm_num) hgt
      change (1 : ℝ) < ∑ j : Fin 3 with ℓ ≤ j, σ j ^ 2 * δ j ^ 2 at hlt
      rw [h2, Finset.sum_filter, Fin.sum_univ_three] at hlt
      norm_num [σ, δ] at hlt
    have hcases : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 := by
      simp only [Fin.ext_iff]
      omega
    rcases hcases with h0 | h1 | h2
    · rw [h0] at h1_le
      exact absurd h1_le (by decide)
    · exact h1
    · exact absurd h2 hne2
  have hmax : boxEllipsoidMax σ δ 1 = 5 := by
    rw [boxEllipsoidMax_of_lt σ δ 1 (by norm_num) hgt]
    unfold knapsackCutoffCoeff
    rw [hℓ]
    simp only [Finset.sum_filter, Fin.sum_univ_three]
    norm_num [σ, δ]
  exact ⟨hfeas, hsum, hmax⟩

/-- Concrete `Fin 3` witness exhibiting the zero-budget / zero-weight degeneracy of the non-strict
`≥`-cutoff formula: for `C = 0`, `σ = ![2, 0, 0]`, `δ = ![2, 2, 2]`, `boxEllipsoidMax σ δ 0 = 8`
(attained at `![0, 2, 2]`), whereas the largest `ℓ'` with `0 ≤ ∑ j with ℓ' ≤ j, σ j ^ 2 * δ j ^ 2`
is `ℓ' = 2`, giving `(∑ j with 2 < j, δ j ^ 2) + ρ' * δ 2 ^ 2 = 4 * ρ' ≤ 4 < 8` for all
`ρ' ∈ [0, 1]`. -/
theorem boxEllipsoidMax_fin3_zero_cutoff_counterexample :
    let σ : Fin 3 → ℝ := ![2, 0, 0]
    let δ : Fin 3 → ℝ := ![2, 2, 2]
    let β : Fin 3 → ℝ := ![0, 2, 2]
    IsBoxEllipsoidFeasible σ δ 0 β ∧
      ∑ j : Fin 3, β j ^ 2 = 8 ∧
      boxEllipsoidMax σ δ 0 = 8 ∧
      (0 : ℝ) ≤ ∑ j : Fin 3 with (2 : Fin 3) ≤ j, σ j ^ 2 * δ j ^ 2 ∧
      ∀ ρ' ∈ Set.Icc (0 : ℝ) 1,
        ρ' * σ 2 ^ 2 * δ 2 ^ 2 + ∑ j : Fin 3 with (2 : Fin 3) < j, σ j ^ 2 * δ j ^ 2 = 0 ∧
        (∑ j : Fin 3 with (2 : Fin 3) < j, δ j ^ 2) + ρ' * δ 2 ^ 2 ≤ 4 ∧
        (∑ j : Fin 3 with (2 : Fin 3) < j, δ j ^ 2) + ρ' * δ 2 ^ 2 < boxEllipsoidMax σ δ 0 := by
  classical
  intro σ δ β
  have hfeas : IsBoxEllipsoidFeasible σ δ 0 β := by
    refine ⟨?_, fun j ↦ ?_⟩
    · norm_num [Fin.sum_univ_three, σ, β]
    · fin_cases j <;> norm_num [β, δ]
  have hsum : ∑ j : Fin 3, β j ^ 2 = 8 := by
    norm_num [Fin.sum_univ_three, β]
  have hgt : (0 : ℝ) < ∑ j : Fin 3, σ j ^ 2 * δ j ^ 2 := by
    norm_num [Fin.sum_univ_three, σ, δ]
  have hℓ : knapsackCutoffIndex σ δ 0 le_rfl hgt = 0 := by
    set ℓ := knapsackCutoffIndex σ δ 0 le_rfl hgt
    have hlt := lt_sum_tail_knapsackCutoffIndex σ δ 0 le_rfl hgt
    change (0 : ℝ) < ∑ j : Fin 3 with ℓ ≤ j, σ j ^ 2 * δ j ^ 2 at hlt
    have hcases : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 := by
      simp only [Fin.ext_iff]
      omega
    rcases hcases with h0 | h1 | h2
    · exact h0
    · rw [h1, Finset.sum_filter, Fin.sum_univ_three] at hlt
      norm_num [σ, δ] at hlt
    · rw [h2, Finset.sum_filter, Fin.sum_univ_three] at hlt
      norm_num [σ, δ] at hlt
  have hmax : boxEllipsoidMax σ δ 0 = 8 := by
    rw [boxEllipsoidMax_of_lt σ δ 0 le_rfl hgt]
    unfold knapsackCutoffCoeff
    rw [hℓ]
    simp only [Finset.sum_filter, Fin.sum_univ_three]
    norm_num [σ, δ]
  refine ⟨hfeas, hsum, hmax, ?_, ?_⟩
  · rw [Finset.sum_filter, Fin.sum_univ_three]
    norm_num [σ, δ]
  · intro ρ' hρ'
    rw [hmax]
    have hlt2 : (∑ j : Fin 3 with (2 : Fin 3) < j, δ j ^ 2) + ρ' * δ 2 ^ 2 ≤ 4 := by
      have hsum_empty : ∑ j : Fin 3 with (2 : Fin 3) < j, δ j ^ 2 = 0 := by
        rw [Finset.sum_filter, Fin.sum_univ_three]
        norm_num [δ]
      rw [hsum_empty, zero_add]
      have hδ2 : δ 2 ^ 2 = 4 := by norm_num [δ]
      rw [hδ2]
      linarith [hρ'.2]
    refine ⟨?_, hlt2, by linarith⟩
    rw [Finset.sum_filter, Fin.sum_univ_three]
    norm_num [σ, δ]

end Witnesses

end Papers.arxiv_1805_03910
