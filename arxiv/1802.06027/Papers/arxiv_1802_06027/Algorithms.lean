module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guido Cavraro and Vassilis Kekatos, "Inverter Probing for Power Distribution Network Topology
Processing", arXiv:1802.06027v3 (2019-02-20), https://arxiv.org/abs/1802.06027. Original paper
copyright (c) 2018 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_1802_06027.LaplacianRelaxation

import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.Analysis.Matrix.PosDef

/-!
# ADMM and Projected Gradient Descent Algorithms for Grid Topology Processing

Closed-form subproblem optimality characterizations and gradient identities for the topology
identification ADMM algorithm (`arXiv:1802.06027v3`, Section III-D) and topology verification
projected gradient descent (PGD) algorithm (Section IV-C):

1. **Euclidean projections (Eq. (27), Lemma 5, Eq. (26))**:
   `negPart`, `halfspaceProj`, `subspaceProj`, `substationPriorProj`,
   and `offDiagPriorProj` with global optimality and uniqueness.
2. **ADMM Sylvester and `log det` proximal updates (Eq. (25))**:
   `admmTheta1Obj`, `admmTheta1SumObj`, `existsUnique_sylvester_solution`,
   `sylvester_eq_iff_inv_mul`, `logDetProxEig`, and `logDetProx` optimality.
3. **Topology verification PGD gradient (Eq. (29), Eq. (32), Eq. (33))**:
   `paramLaplacian`, `verificationRelaxedObj`, convexity on the
   positive-definite region, and exact coordinate derivatives.

## Main declarations

All declarations live in `namespace Papers.arxiv_1802_06027`:

- `negPart`, `halfspaceProj`, `subspaceProj`, `isMinOn_halfspaceProj`,
  `sum_sq_sub_eq_halfspaceProj_iff`, `isMinOn_subspaceProj`, `sum_sq_sub_eq_subspaceProj_iff`,
  `substationPriorProj`, `isMinOn_substationPriorProj`, `offDiagPriorProj`,
  `isMinOn_offDiagPriorProj`.
- `admmTheta1Obj`, `admmTheta1SumObj`, `isMinOn_admmTheta1Obj_iff`,
  `isMinOn_admmTheta1SumObj_iff`, `sylvester_eq_iff_inv_mul`, `existsUnique_sylvester_solution`,
  `logDetProxEig`, `logDetProx`, `logDetProx_posDef`, `logDetProx_mul_sub_eq`,
  `isMinOn_logDetProx`, `logDetProx_obj_eq_iff`.
- `paramLaplacian`, `verificationRelaxedObj`, `convexOn_verificationRelaxedObj`,
  `hasDerivAt_verificationRelaxedObj_update`, `hasDerivAt_verificationRelaxedObj_update'`.
- Discrepancy witnesses: `paperOffDiagPriorProj`, `erratum2_paperOffDiagPriorProj_counterexample`,
  `erratum2_admm_multiplier_swap_counterexample`.

## Source correspondence

- `Final_main.tex` (`arXiv:1802.06027v3`):
  - Section III-D (Eq. (25), Eq. (26), Eq. (27), Lemma 5, Eq. (28)): `negPart*`, `halfspaceProj*`,
    `subspaceProj*`, `substationPriorProj*`, `offDiagPriorProj*`, `admmTheta1*`,
    `sylvester_eq_iff_inv_mul`, `existsUnique_sylvester_solution`, `logDetProx*`.
  - Section IV-A (Eq. (29)) and Section IV-C (Eq. (32), Eq. (33)): `paramLaplacian*`,
    `verificationRelaxedObj*`, `hasDerivAt_verificationRelaxedObj_update*`.

## Formalization notes

1. In Section III-D, the primal updates for `\Theta_2^{k+1}` and `\Theta_3^{k+1}` swap the
   Lagrange multiplier indices `M_3^k` and `M_2^k` relative to the dual updates Eq. (28) (witnessed
   by `erratum2_admm_multiplier_swap_counterexample`).
2. In the piecewise formula following Eq. (26), the `\Gamma_{mn} = 0` branch omits `m \neq n`,
   overwriting diagonal entries whenever `\Gamma_{mm} = 0` (witnessed by
   `erratum2_paperOffDiagPriorProj_counterexample`).
3. In Eq. (32) and Eq. (33) of Section IV-C, the box constraint is printed as `b \in [0, 1]^N`
   rather than `[0, 1]^{L_e}` matching Eq. (30b).
-/

@[expose] public section

namespace Papers.arxiv_1802_06027

open Matrix

private lemma isHermitian_iff_isSymm_real {ι : Type*} {A : Matrix ι ι ℝ} :
    A.IsHermitian ↔ A.IsSymm := by
  rw [IsHermitian, IsSymm, conjTranspose_eq_transpose_of_trivial]

/-! ### Closed-Form ADMM Projections -/

section NegPart

/-- Nonpositive truncation operator `[x]_- = min x 0`. -/
def negPart (x : ℝ) : ℝ := min x 0

/-- Definitional expansion of `Matrix.negPart`. -/
theorem negPart_def (x : ℝ) : negPart x = min x 0 := rfl

/-- `negPart x` is always nonpositive. -/
theorem negPart_le_zero (x : ℝ) : negPart x ≤ 0 := min_le_right x 0

/-- `negPart x` is bounded above by `x`. -/
theorem negPart_le_self (x : ℝ) : negPart x ≤ x := min_le_left x 0

@[simp, grind =] theorem negPart_eq_self_of_nonpos {x : ℝ} (hx : x ≤ 0) : negPart x = x :=
  min_eq_left hx

@[simp, grind =] theorem negPart_eq_zero_of_nonneg {x : ℝ} (hx : 0 ≤ x) : negPart x = 0 :=
  min_eq_right hx

@[grind =] theorem negPart_zero : negPart 0 = 0 := min_self 0

private lemma sq_sub_negPart_le {x y : ℝ} (hx : x ≤ 0) :
    (negPart y - y) ^ 2 + (x - negPart y) ^ 2 ≤ (x - y) ^ 2 := by
  have hexp : (x - y) ^ 2 - (negPart y - y) ^ 2 - (x - negPart y) ^ 2 =
      2 * (x - negPart y) * (negPart y - y) := by ring
  have hcross : 0 ≤ 2 * (x - negPart y) * (negPart y - y) := by
    rcases le_total y 0 with hy | hy
    · simp [negPart_eq_self_of_nonpos hy]
    · rw [negPart_eq_zero_of_nonneg hy]; nlinarith
  linarith

end NegPart

section HalfspaceSubspaceProjections

variable {N : Type*} [Fintype N]

/-- Closed-form Euclidean projection of `y : N → ℝ` onto `{x | 0 ≤ ∑ i, x i}`. -/
noncomputable def halfspaceProj (y : N → ℝ) : N → ℝ :=
  fun i ↦ y i - (1 / (Fintype.card N : ℝ)) * negPart (∑ j : N, y j)

/-- Definitional expansion of `Matrix.halfspaceProj`. -/
theorem halfspaceProj_def (y : N → ℝ) :
    halfspaceProj y = fun i ↦ y i - (1 / (Fintype.card N : ℝ)) * negPart (∑ j : N, y j) := rfl

@[simp, grind =] theorem halfspaceProj_apply (y : N → ℝ) (i : N) :
    halfspaceProj y i = y i - (1 / (Fintype.card N : ℝ)) * negPart (∑ j : N, y j) := rfl

/-- Closed-form Euclidean projection of `y : N → ℝ` onto `{x | ∑ i, x i = 0}`. -/
noncomputable def subspaceProj (y : N → ℝ) : N → ℝ :=
  fun i ↦ y i - (1 / (Fintype.card N : ℝ)) * (∑ j : N, y j)

/-- Definitional expansion of `Matrix.subspaceProj`. -/
theorem subspaceProj_def (y : N → ℝ) :
    subspaceProj y = fun i ↦ y i - (1 / (Fintype.card N : ℝ)) * (∑ j : N, y j) := rfl

@[simp, grind =] theorem subspaceProj_apply (y : N → ℝ) (i : N) :
    subspaceProj y i = y i - (1 / (Fintype.card N : ℝ)) * (∑ j : N, y j) := rfl

/-- Coordinate sum of `halfspaceProj y` for nonempty finite `N`. -/
theorem sum_halfspaceProj [Nonempty N] (y : N → ℝ) :
    ∑ i : N, halfspaceProj y i = (∑ j : N, y j) - negPart (∑ j : N, y j) := by
  have hcard : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [halfspaceProj_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp [hcard]

/-- Feasibility of `halfspaceProj y` in `{x | 0 ≤ ∑ i, x i}`. -/
theorem sum_halfspaceProj_nonneg [Nonempty N] (y : N → ℝ) : 0 ≤ ∑ i : N, halfspaceProj y i := by
  rw [sum_halfspaceProj]; exact sub_nonneg.mpr (negPart_le_self _)

private lemma sum_sq_const_shift (y p x : N → ℝ) (c : ℝ) (hp : ∀ i, p i - y i = -c) :
    ∑ i : N, (x i - y i) ^ 2 =
      (∑ i : N, (p i - y i) ^ 2) + (∑ i : N, (x i - p i) ^ 2) -
        2 * c * ((∑ i : N, x i) - ∑ i : N, p i) := by
  calc ∑ i : N, (x i - y i) ^ 2
      = ∑ i : N, ((p i - y i) ^ 2 + (x i - p i) ^ 2 + 2 * (x i - p i) * (p i - y i)) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (∑ i : N, (p i - y i) ^ 2) + (∑ i : N, (x i - p i) ^ 2) +
          ∑ i : N, 2 * (x i - p i) * (-c) := by simp_rw [hp, Finset.sum_add_distrib]
    _ = (∑ i : N, (p i - y i) ^ 2) + (∑ i : N, (x i - p i) ^ 2) -
          2 * c * ((∑ i : N, x i) - ∑ i : N, p i) := by
        have h3 : ∑ i : N, 2 * (x i - p i) * (-c) =
            -(2 * c * ((∑ i : N, x i) - ∑ i : N, p i)) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        linarith

private lemma sum_sq_sub_halfspaceProj_ge [Nonempty N] (y x : N → ℝ) (hx : 0 ≤ ∑ i : N, x i) :
    (∑ i : N, (halfspaceProj y i - y i) ^ 2) + (∑ i : N, (x i - halfspaceProj y i) ^ 2) ≤
      ∑ i : N, (x i - y i) ^ 2 := by
  set c : ℝ := (1 / (Fintype.card N : ℝ)) * negPart (∑ j : N, y j)
  have hexp := sum_sq_const_shift y (halfspaceProj y) x c fun i ↦ by simp [c, halfspaceProj_apply]
  have hcross : 0 ≤ -2 * c * ((∑ i : N, x i) - ∑ i : N, halfspaceProj y i) := by
    rcases le_total (∑ j : N, y j) 0 with hsy | hsy
    · have hp0 : ∑ i : N, halfspaceProj y i = 0 := by
        rw [sum_halfspaceProj, negPart_eq_self_of_nonpos hsy, sub_self]
      have hc : c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (negPart_le_zero _)
      rw [hp0, sub_zero]; nlinarith
    · have hc0 : c = 0 := by simp [c, negPart_eq_zero_of_nonneg hsy]
      simp [hc0]
  linarith

/-- Global optimality of `halfspaceProj y` over `{x | 0 ≤ ∑ i, x i}`. -/
theorem isMinOn_halfspaceProj [Nonempty N] (y : N → ℝ) {x : N → ℝ} (hx : 0 ≤ ∑ i : N, x i) :
    ∑ i : N, (halfspaceProj y i - y i) ^ 2 ≤ ∑ i : N, (x i - y i) ^ 2 := by
  linarith [sum_sq_sub_halfspaceProj_ge y x hx,
    Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg (x i - halfspaceProj y i)]

/-- Uniqueness of the Euclidean halfspace projection `halfspaceProj y`. -/
theorem sum_sq_sub_eq_halfspaceProj_iff [Nonempty N] (y : N → ℝ) {x : N → ℝ}
    (hx : 0 ≤ ∑ i : N, x i) :
    ∑ i : N, (x i - y i) ^ 2 = ∑ i : N, (halfspaceProj y i - y i) ^ 2 ↔ x = halfspaceProj y := by
  refine ⟨fun heq ↦ ?_, by rintro rfl; rfl⟩
  have h0 : ∑ i : N, (x i - halfspaceProj y i) ^ 2 = 0 :=
    le_antisymm (by linarith [sum_sq_sub_halfspaceProj_ge y x hx])
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  ext i; exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0 i (Finset.mem_univ i)))

/-- Feasibility of `subspaceProj y` in `{x | ∑ i, x i = 0}`. -/
theorem sum_subspaceProj_eq_zero [Nonempty N] (y : N → ℝ) : ∑ i : N, subspaceProj y i = 0 := by
  have hcard : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [subspaceProj_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp [hcard]; ring

private lemma sum_sq_sub_subspaceProj_eq [Nonempty N] (y x : N → ℝ) (hx : ∑ i : N, x i = 0) :
    ∑ i : N, (x i - y i) ^ 2 =
      (∑ i : N, (subspaceProj y i - y i) ^ 2) + ∑ i : N, (x i - subspaceProj y i) ^ 2 := by
  have hexp := sum_sq_const_shift y (subspaceProj y) x
    ((1 / (Fintype.card N : ℝ)) * (∑ j : N, y j)) fun i ↦ by simp [subspaceProj_apply]
  rw [hx, sum_subspaceProj_eq_zero] at hexp; linarith

/-- Global optimality of `subspaceProj y` over `{x | ∑ i, x i = 0}`. -/
theorem isMinOn_subspaceProj [Nonempty N] (y : N → ℝ) {x : N → ℝ} (hx : ∑ i : N, x i = 0) :
    ∑ i : N, (subspaceProj y i - y i) ^ 2 ≤ ∑ i : N, (x i - y i) ^ 2 := by
  rw [sum_sq_sub_subspaceProj_eq y x hx]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Uniqueness of the Euclidean hyperplane projection `subspaceProj y`. -/
theorem sum_sq_sub_eq_subspaceProj_iff [Nonempty N] (y : N → ℝ) {x : N → ℝ}
    (hx : ∑ i : N, x i = 0) :
    ∑ i : N, (x i - y i) ^ 2 = ∑ i : N, (subspaceProj y i - y i) ^ 2 ↔ x = subspaceProj y := by
  refine ⟨fun heq ↦ ?_, by rintro rfl; rfl⟩
  have h0 : ∑ i : N, (x i - subspaceProj y i) ^ 2 = 0 := by
    linarith [sum_sq_sub_subspaceProj_eq y x hx]
  ext i; exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0 i (Finset.mem_univ i)))

/-- Rowwise Frobenius projection of `Y : Matrix N N ℝ` onto `substationPriorSet Γ`. -/
noncomputable def substationPriorProj (Γ : Matrix (Option N) (Option N) ℝ)
    (Y : Matrix N N ℝ) : Matrix N N ℝ := by
  classical
  exact Matrix.of fun n m ↦
    if Γ none (some n) = 0 then subspaceProj (Y n) m
    else if Γ none (some n) = 1 then halfspaceProj (Y n) m
    else Y n m

/-- Definitional expansion of `Matrix.substationPriorProj`. -/
theorem substationPriorProj_def (Γ : Matrix (Option N) (Option N) ℝ) (Y : Matrix N N ℝ)
    [DecidablePred fun n : N ↦ Γ none (some n) = 0]
    [DecidablePred fun n : N ↦ Γ none (some n) = 1] :
    substationPriorProj Γ Y = Matrix.of fun n m ↦
      if Γ none (some n) = 0 then subspaceProj (Y n) m
      else if Γ none (some n) = 1 then halfspaceProj (Y n) m
      else Y n m := by dsimp [substationPriorProj]; congr!

/-- Feasibility of `substationPriorProj Γ Y` in `substationPriorSet Γ`. -/
theorem substationPriorProj_mem [Nonempty N] (Γ : Matrix (Option N) (Option N) ℝ)
    (Y : Matrix N N ℝ) : substationPriorProj Γ Y ∈ substationPriorSet Γ := by
  classical
  intro n; refine ⟨fun h1 ↦ ?_, fun h0 ↦ ?_⟩
  · have hr : (fun m ↦ substationPriorProj Γ Y n m) = halfspaceProj (Y n) := by
      ext m; simp [substationPriorProj, h1]
    simp_rw [hr]; exact sum_halfspaceProj_nonneg (Y n)
  · have hr : (fun m ↦ substationPriorProj Γ Y n m) = subspaceProj (Y n) := by
      ext m; simp [substationPriorProj, h0]
    simp_rw [hr]; exact sum_subspaceProj_eq_zero (Y n)

private lemma row_sq_substationPriorProj_le [Nonempty N] (Γ : Matrix (Option N) (Option N) ℝ)
    (Y : Matrix N N ℝ) {Θ : Matrix N N ℝ} (hΘ : Θ ∈ substationPriorSet Γ) (n : N) :
    ∑ m : N, (substationPriorProj Γ Y n m - Y n m) ^ 2 ≤ ∑ m : N, (Θ n m - Y n m) ^ 2 := by
  classical
  by_cases h0 : Γ none (some n) = 0
  · have hr : ∀ m, substationPriorProj Γ Y n m = subspaceProj (Y n) m := fun m ↦ by
      simp [substationPriorProj, h0]
    simp_rw [hr]; exact isMinOn_subspaceProj (Y n) ((hΘ n).2 h0)
  · by_cases h1 : Γ none (some n) = 1
    · have hr : ∀ m, substationPriorProj Γ Y n m = halfspaceProj (Y n) m := fun m ↦ by
        simp [substationPriorProj, h1]
      simp_rw [hr]; exact isMinOn_halfspaceProj (Y n) ((hΘ n).1 h1)
    · have hr : ∀ m, substationPriorProj Γ Y n m = Y n m := fun m ↦ by
        simp [substationPriorProj, h0, h1]
      simp_rw [hr, sub_self, zero_pow two_ne_zero, Finset.sum_const_zero]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Global optimality of `substationPriorProj Γ Y` over `substationPriorSet Γ`. -/
theorem isMinOn_substationPriorProj [Nonempty N] (Γ : Matrix (Option N) (Option N) ℝ)
    (Y : Matrix N N ℝ) {Θ : Matrix N N ℝ} (hΘ : Θ ∈ substationPriorSet Γ) :
    ∑ n : N, ∑ m : N, (substationPriorProj Γ Y n m - Y n m) ^ 2 ≤
      ∑ n : N, ∑ m : N, (Θ n m - Y n m) ^ 2 :=
  Finset.sum_le_sum fun n _ ↦ row_sq_substationPriorProj_le Γ Y hΘ n

/-- Uniqueness of the rowwise Frobenius projection `substationPriorProj Γ Y`. -/
theorem eq_substationPriorProj_iff [Nonempty N] (Γ : Matrix (Option N) (Option N) ℝ)
    (Y : Matrix N N ℝ) {Θ : Matrix N N ℝ} (hΘ : Θ ∈ substationPriorSet Γ) :
    (∑ n : N, ∑ m : N, (Θ n m - Y n m) ^ 2 =
      ∑ n : N, ∑ m : N, (substationPriorProj Γ Y n m - Y n m) ^ 2) ↔
      Θ = substationPriorProj Γ Y := by
  classical
  refine ⟨fun heq ↦ ?_, by rintro rfl; rfl⟩
  have hrow_eq : ∀ n : N, ∑ m : N, (Θ n m - Y n m) ^ 2 =
      ∑ m : N, (substationPriorProj Γ Y n m - Y n m) ^ 2 := fun n ↦ by
    have hdiff : ∑ k : N, ((∑ m : N, (Θ k m - Y k m) ^ 2) -
        ∑ m : N, (substationPriorProj Γ Y k m - Y k m) ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, heq, sub_self]
    exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      sub_nonneg.mpr (row_sq_substationPriorProj_le Γ Y hΘ k)).mp hdiff n (Finset.mem_univ n))
  ext n m; have hr := hrow_eq n
  by_cases h0 : Γ none (some n) = 0
  · have hrow : ∀ j, substationPriorProj Γ Y n j = subspaceProj (Y n) j := fun j ↦ by
      simp [substationPriorProj, h0]
    simp_rw [hrow] at hr ⊢
    exact congrFun ((sum_sq_sub_eq_subspaceProj_iff (Y n) ((hΘ n).2 h0)).mp hr) m
  · by_cases h1 : Γ none (some n) = 1
    · have hrow : ∀ j, substationPriorProj Γ Y n j = halfspaceProj (Y n) j := fun j ↦ by
        simp [substationPriorProj, h1]
      simp_rw [hrow] at hr ⊢
      exact congrFun ((sum_sq_sub_eq_halfspaceProj_iff (Y n) ((hΘ n).1 h1)).mp hr) m
    · have hrow : ∀ j, substationPriorProj Γ Y n j = Y n j := fun j ↦ by
        simp [substationPriorProj, h0, h1]
      simp_rw [hrow] at hr ⊢
      simp only [sub_self, zero_pow two_ne_zero, Finset.sum_const_zero] at hr
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hr m (Finset.mem_univ m)))

end HalfspaceSubspaceProjections

section OffDiagPriorProj

variable {N : Type*} [DecidableEq N]

/-- Entrywise Frobenius projection of `Y : Matrix N N ℝ` onto `offDiagPriorSet Γ`, preserving
diagonal entries and projecting off-diagonal entries according to `Γ`. -/
noncomputable def offDiagPriorProj (Γ : Matrix (Option N) (Option N) ℝ)
    (Y : Matrix N N ℝ) : Matrix N N ℝ := by
  classical
  exact Matrix.of fun m n ↦
    if m = n then Y m n
    else if Γ (some m) (some n) = 0 then 0
    else if Γ (some m) (some n) = 1 then negPart (Y m n)
    else Y m n

/-- Definitional entrywise expansion of `Matrix.offDiagPriorProj`. -/
theorem offDiagPriorProj_apply (Γ : Matrix (Option N) (Option N) ℝ) (Y : Matrix N N ℝ) (m n : N)
    [Decidable (Γ (some m) (some n) = 0)] [Decidable (Γ (some m) (some n) = 1)] :
    offDiagPriorProj Γ Y m n =
      if m = n then Y m n
      else if Γ (some m) (some n) = 0 then 0
      else if Γ (some m) (some n) = 1 then negPart (Y m n)
      else Y m n := by dsimp [offDiagPriorProj]; congr!

/-- Feasibility of `offDiagPriorProj Γ Y` in `offDiagPriorSet Γ`. -/
theorem offDiagPriorProj_mem (Γ : Matrix (Option N) (Option N) ℝ) (Y : Matrix N N ℝ) :
    offDiagPriorProj Γ Y ∈ offDiagPriorSet Γ := by
  classical
  intro m n hmn
  exact ⟨fun h1 ↦ by simp [offDiagPriorProj, hmn, h1, negPart_le_zero],
    fun h0 ↦ by simp [offDiagPriorProj, hmn, h0]⟩

private lemma entry_sq_offDiagPriorProj_le (Γ : Matrix (Option N) (Option N) ℝ)
    (Y : Matrix N N ℝ) {Θ : Matrix N N ℝ} (hΘ : Θ ∈ offDiagPriorSet Γ) (m n : N) :
    (offDiagPriorProj Γ Y m n - Y m n) ^ 2 + (Θ m n - offDiagPriorProj Γ Y m n) ^ 2 ≤
      (Θ m n - Y m n) ^ 2 := by
  classical
  by_cases hmn : m = n
  · simp [offDiagPriorProj, hmn]
  · by_cases h0 : Γ (some m) (some n) = 0
    · simp [offDiagPriorProj, hmn, h0, (hΘ m n hmn).2 h0]
    · by_cases h1 : Γ (some m) (some n) = 1
      · have hval : offDiagPriorProj Γ Y m n = negPart (Y m n) := by
          simp [offDiagPriorProj, hmn, h1]
        rw [hval]; exact sq_sub_negPart_le ((hΘ m n hmn).1 h1)
      · simp [offDiagPriorProj, hmn, h0, h1]

/-- Global optimality of `offDiagPriorProj Γ Y` over `offDiagPriorSet Γ`. -/
theorem isMinOn_offDiagPriorProj [Fintype N] (Γ : Matrix (Option N) (Option N) ℝ)
    (Y : Matrix N N ℝ) {Θ : Matrix N N ℝ} (hΘ : Θ ∈ offDiagPriorSet Γ) :
    ∑ m : N, ∑ n : N, (offDiagPriorProj Γ Y m n - Y m n) ^ 2 ≤
      ∑ m : N, ∑ n : N, (Θ m n - Y m n) ^ 2 :=
  Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦ by
    linarith [entry_sq_offDiagPriorProj_le Γ Y hΘ m n,
      sq_nonneg (Θ m n - offDiagPriorProj Γ Y m n)]

/-- Uniqueness of the entrywise Frobenius projection `offDiagPriorProj Γ Y`. -/
theorem eq_offDiagPriorProj_iff [Fintype N] (Γ : Matrix (Option N) (Option N) ℝ)
    (Y : Matrix N N ℝ) {Θ : Matrix N N ℝ} (hΘ : Θ ∈ offDiagPriorSet Γ) :
    (∑ m : N, ∑ n : N, (Θ m n - Y m n) ^ 2 =
      ∑ m : N, ∑ n : N, (offDiagPriorProj Γ Y m n - Y m n) ^ 2) ↔
      Θ = offDiagPriorProj Γ Y := by
  refine ⟨fun heq ↦ ?_, by rintro rfl; rfl⟩
  have hsum : (∑ m : N, ∑ n : N, (offDiagPriorProj Γ Y m n - Y m n) ^ 2) +
        (∑ m : N, ∑ n : N, (Θ m n - offDiagPriorProj Γ Y m n) ^ 2) ≤
      ∑ m : N, ∑ n : N, (Θ m n - Y m n) ^ 2 := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦
      entry_sq_offDiagPriorProj_le Γ Y hΘ m n
  have h0 : ∑ m : N, ∑ n : N, (Θ m n - offDiagPriorProj Γ Y m n) ^ 2 = 0 :=
    le_antisymm (by linarith)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  ext m n
  have hm := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp h0 m (Finset.mem_univ m)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hm n (Finset.mem_univ n)))

/-- Piecewise off-diagonal projection update omitting the `m ≠ n` guard on the
`Γ (some m) (some n) = 0` branch. -/
noncomputable def paperOffDiagPriorProj (Γ : Matrix (Option N) (Option N) ℝ)
    (Y : Matrix N N ℝ) : Matrix N N ℝ := by
  classical
  exact Matrix.of fun m n ↦
    if Γ (some m) (some n) = 0 then 0
    else if m ≠ n then negPart (Y m n)
    else Y m n

/-- Counterexample for the unguarded `Γ_{mn} = 0` branch in `paperOffDiagPriorProj`: for a
symmetric `{0, 1}`-valued prior matrix `Γ` with zero diagonal (`Γ u u = 0`) and ones
off-diagonal (`Γ u v = 1` for `u ≠ v`), and target `Y = 1`, `paperOffDiagPriorProj Γ 1 = 0`
strictly fails to minimize the Frobenius objective over `offDiagPriorSet Γ`. -/
theorem erratum2_paperOffDiagPriorProj_counterexample :
    let Γ : Matrix (Option (Fin 2)) (Option (Fin 2)) ℝ :=
      Matrix.of fun u v ↦ if u = v then 0 else 1
    let Y : Matrix (Fin 2) (Fin 2) ℝ := 1
    (∀ u v, Γ u v = 0 ∨ Γ u v = 1) ∧ Γ.IsSymm ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ offDiagPriorSet Γ ∧
      ∑ m : Fin 2, ∑ n : Fin 2, ((1 : Matrix (Fin 2) (Fin 2) ℝ) m n - Y m n) ^ 2 <
        ∑ m : Fin 2, ∑ n : Fin 2, (paperOffDiagPriorProj Γ Y m n - Y m n) ^ 2 := by
  classical
  intro Γ Y
  refine ⟨fun u v ↦ by by_cases h : u = v <;> simp [Γ, h],
    by ext u v; simp [Γ, eq_comm], ?_, ?_⟩
  · intro m n hmn
    exact ⟨fun _ ↦ by simp [hmn], fun h0 ↦ by simp [Γ, hmn] at h0⟩
  · have hzero : paperOffDiagPriorProj Γ Y = 0 := by
      ext m n; by_cases hmn : m = n
      · subst hmn; simp [paperOffDiagPriorProj, Γ]
      · simp [paperOffDiagPriorProj, Γ, Y, hmn, Matrix.one_apply]
    rw [hzero]
    simp [Y, Fin.sum_univ_two]

end OffDiagPriorProj

/-! ### ADMM Sylvester and `log det` Proximal Subproblems -/

section ADMMSylvester

variable {N T : Type*} [Fintype N] [Fintype T]

private lemma dataFit_sub_expand {W : Matrix N N ℝ} (hW : W.IsSymm) (V B : Matrix N T ℝ)
    (Θ H : Matrix N N ℝ) :
    (1 / 2 : ℝ) * weightedFrobSq W ((Θ + H) * V - B) -
      (1 / 2 : ℝ) * weightedFrobSq W (Θ * V - B) =
    (Hᵀ * (W * (Θ * V - B) * Vᵀ)).trace + (1 / 2 : ℝ) * weightedFrobSq W (H * V) := by
  have hrew : (Θ + H) * V - B = (Θ * V - B) + H * V := by rw [Matrix.add_mul]; abel
  rw [hrew, weightedFrobSq_add hW]
  have htr : ((Θ * V - B)ᵀ * W * (H * V)).trace = (Hᵀ * (W * (Θ * V - B) * Vᵀ)).trace := by
    calc ((Θ * V - B)ᵀ * W * (H * V)).trace
        = (((Θ * V - B)ᵀ * W * (H * V))ᵀ).trace := (trace_transpose _).symm
      _ = (Vᵀ * (Hᵀ * (W * (Θ * V - B)))).trace := by
          simp only [transpose_mul, transpose_transpose, hW.eq, Matrix.mul_assoc]
      _ = (Hᵀ * (W * (Θ * V - B)) * Vᵀ).trace := trace_mul_comm Vᵀ _
      _ = (Hᵀ * (W * (Θ * V - B) * Vᵀ)).trace := by simp only [Matrix.mul_assoc]
  rw [htr]; ring

/-- Existence and uniqueness of the solution to the `Θ₁`-update Sylvester linear system for any
positive-semidefinite `W` and `0 < ρ`. -/
theorem existsUnique_sylvester_solution {W : Matrix N N ℝ} (hW : W.PosSemidef) (V : Matrix N T ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (C : Matrix N N ℝ) :
    ∃! Θ₁ : Matrix N N ℝ, W * Θ₁ * (V * Vᵀ) + (3 * ρ) • Θ₁ = C := by
  classical
  let L : Matrix N N ℝ →ₗ[ℝ] Matrix N N ℝ :=
    { toFun := fun X ↦ W * X * (V * Vᵀ) + (3 * ρ) • X
      map_add' := fun X Y ↦ by simp only [Matrix.mul_add, Matrix.add_mul, smul_add]; abel
      map_smul' := fun c X ↦ by
        simp only [RingHom.id_apply, smul_add, Matrix.mul_smul, Matrix.smul_mul,
          smul_comm c (3 * ρ)] }
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]; intro X hX
    have htr : (Xᵀ * (L X)).trace = 0 := by rw [hX, mul_zero, trace_zero]
    have hquad : (Xᵀ * (L X)).trace =
        weightedFrobSq W (X * V) + (3 * ρ) * weightedFrobSq 1 X := by
      have h1 : (Xᵀ * (W * X * (V * Vᵀ))).trace = weightedFrobSq W (X * V) := by
        calc (Xᵀ * (W * X * (V * Vᵀ))).trace
            = (Xᵀ * W * X * V * Vᵀ).trace := by simp only [Matrix.mul_assoc]
          _ = (Vᵀ * (Xᵀ * W * X * V)).trace := trace_mul_comm _ Vᵀ
          _ = ((X * V)ᵀ * W * (X * V)).trace := by simp only [transpose_mul, Matrix.mul_assoc]
      have h2 : (Xᵀ * ((3 * ρ) • X)).trace = (3 * ρ) * weightedFrobSq 1 X := by
        rw [weightedFrobSq_def, mul_one, mul_smul_comm, trace_smul, smul_eq_mul]
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_add, trace_add, h1, h2]
    have h1nn := weightedFrobSq_nonneg hW (X * V)
    have h2nn := weightedFrobSq_nonneg PosSemidef.one X
    exact (weightedFrobSq_eq_zero_iff PosDef.one X).mp (by nlinarith)
  obtain ⟨Θ₁, hΘ₁⟩ := (LinearMap.injective_iff_surjective.mp hinj) C
  exact ⟨Θ₁, hΘ₁, fun Θ₂ hΘ₂ ↦ hinj (hΘ₂.trans hΘ₁.symm)⟩

variable [DecidableEq N]

/-- Aggregated quadratic objective for the ADMM `Θ₁`-update. -/
noncomputable def admmTheta1Obj (W : Matrix N N ℝ) (V B : Matrix N T ℝ) (S : Matrix N N ℝ)
    (lam ρ : ℝ) (Θ : Matrix N N ℝ) : ℝ :=
  (1 / 2 : ℝ) * weightedFrobSq W (Θ * V - B) +
    lam * (Θ * oneAddAllOnes N).trace + (ρ / 6 : ℝ) * weightedFrobSq 1 ((3 : ℝ) • Θ - S)

/-- Definitional expansion of `Matrix.admmTheta1Obj`. -/
theorem admmTheta1Obj_def (W : Matrix N N ℝ) (V B : Matrix N T ℝ) (S : Matrix N N ℝ)
    (lam ρ : ℝ) (Θ : Matrix N N ℝ) :
    admmTheta1Obj W V B S lam ρ Θ =
      (1 / 2 : ℝ) * weightedFrobSq W (Θ * V - B) +
        lam * (Θ * oneAddAllOnes N).trace + (ρ / 6 : ℝ) * weightedFrobSq 1 ((3 : ℝ) • Θ - S) := rfl

/-- Sum-of-three-squares augmented Lagrangian objective for the ADMM `Θ₁`-update. -/
noncomputable def admmTheta1SumObj (W : Matrix N N ℝ) (V B : Matrix N T ℝ)
    (A₂ A₃ A₄ : Matrix N N ℝ) (lam ρ : ℝ) (Θ : Matrix N N ℝ) : ℝ :=
  (1 / 2 : ℝ) * weightedFrobSq W (Θ * V - B) + lam * (Θ * oneAddAllOnes N).trace +
    (ρ / 2 : ℝ) * (weightedFrobSq 1 (Θ - A₂) + weightedFrobSq 1 (Θ - A₃) +
      weightedFrobSq 1 (Θ - A₄))

/-- Definitional expansion of `Matrix.admmTheta1SumObj`. -/
theorem admmTheta1SumObj_def (W : Matrix N N ℝ) (V B : Matrix N T ℝ) (A₂ A₃ A₄ : Matrix N N ℝ)
    (lam ρ : ℝ) (Θ : Matrix N N ℝ) :
    admmTheta1SumObj W V B A₂ A₃ A₄ lam ρ Θ =
      (1 / 2 : ℝ) * weightedFrobSq W (Θ * V - B) + lam * (Θ * oneAddAllOnes N).trace +
        (ρ / 2 : ℝ) * (weightedFrobSq 1 (Θ - A₂) + weightedFrobSq 1 (Θ - A₃) +
          weightedFrobSq 1 (Θ - A₄)) := rfl

private lemma grad_residual_combine (W : Matrix N N ℝ) (V B : Matrix N T ℝ) (S : Matrix N N ℝ)
    (lam ρ : ℝ) (Θ₁ H : Matrix N N ℝ) :
    (Hᵀ * (W * (Θ₁ * V - B) * Vᵀ)).trace + (Hᵀ * (lam • oneAddAllOnes N)).trace +
      (Hᵀ * ((3 * ρ) • Θ₁ - ρ • S)).trace =
    (Hᵀ * (W * Θ₁ * (V * Vᵀ) + (3 * ρ) • Θ₁ -
      (W * B * Vᵀ - lam • oneAddAllOnes N + ρ • S))).trace := by
  rw [← trace_add, ← trace_add, ← Matrix.mul_add, ← Matrix.mul_add]
  congr 2
  have h1 : W * (Θ₁ * V - B) * Vᵀ = W * Θ₁ * (V * Vᵀ) - W * B * Vᵀ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [h1]; abel

private lemma trace_oneAddAllOnes_sub (lam : ℝ) (Θ₁ H : Matrix N N ℝ) :
    lam * ((Θ₁ + H) * oneAddAllOnes N).trace - lam * (Θ₁ * oneAddAllOnes N).trace =
      (Hᵀ * (lam • oneAddAllOnes N)).trace := by
  have htr : (H * oneAddAllOnes N).trace = (Hᵀ * oneAddAllOnes N).trace := by
    rw [← trace_transpose, transpose_mul, oneAddAllOnes_transpose, trace_mul_comm]
  simp only [add_mul, trace_add, mul_smul_comm, trace_smul, smul_eq_mul, htr]; ring

/-- Exact second-order expansion of `admmTheta1Obj` around `Θ₁` in direction `H`. -/
theorem admmTheta1Obj_sub_eq {W : Matrix N N ℝ} (hW : W.IsSymm) (V B : Matrix N T ℝ)
    (S : Matrix N N ℝ) (lam ρ : ℝ) (Θ₁ H : Matrix N N ℝ) :
    admmTheta1Obj W V B S lam ρ (Θ₁ + H) - admmTheta1Obj W V B S lam ρ Θ₁ =
      (Hᵀ * (W * Θ₁ * (V * Vᵀ) + (3 * ρ) • Θ₁ -
        (W * B * Vᵀ - lam • oneAddAllOnes N + ρ • S))).trace +
      (1 / 2 : ℝ) * weightedFrobSq W (H * V) + (3 * ρ / 2 : ℝ) * weightedFrobSq 1 H := by
  have hfit := dataFit_sub_expand hW V B Θ₁ H
  have hpi := trace_oneAddAllOnes_sub lam Θ₁ H
  have hpen : (ρ / 6 : ℝ) * weightedFrobSq 1 ((3 : ℝ) • (Θ₁ + H) - S) -
        (ρ / 6 : ℝ) * weightedFrobSq 1 ((3 : ℝ) • Θ₁ - S) =
      (Hᵀ * ((3 * ρ) • Θ₁ - ρ • S)).trace + (3 * ρ / 2 : ℝ) * weightedFrobSq 1 H := by
    have hrew : (3 : ℝ) • (Θ₁ + H) - S = ((3 : ℝ) • Θ₁ - S) + (3 : ℝ) • H := by module
    rw [hrew, weightedFrobSq_add isSymm_one, weightedFrobSq_smul]
    have hcross : (((3 : ℝ) • Θ₁ - S)ᵀ * 1 * ((3 : ℝ) • H)).trace =
        3 * (Hᵀ * ((3 : ℝ) • Θ₁ - S)).trace := by
      rw [mul_one, ← trace_transpose, transpose_mul, transpose_smul, transpose_transpose,
        smul_mul, trace_smul, smul_eq_mul]
    have hsc : (Hᵀ * ((3 * ρ) • Θ₁ - ρ • S)).trace = ρ * (Hᵀ * ((3 : ℝ) • Θ₁ - S)).trace := by
      rw [show (3 * ρ) • Θ₁ - ρ • S = ρ • ((3 : ℝ) • Θ₁ - S) by module,
        mul_smul_comm, trace_smul, smul_eq_mul]
    rw [hcross, hsc]; ring
  have hgrad := grad_residual_combine W V B S lam ρ Θ₁ H
  simp only [admmTheta1Obj_def] at *; linarith

/-- Exact second-order expansion of `admmTheta1SumObj` around `Θ₁` in direction `H`. -/
theorem admmTheta1SumObj_sub_eq {W : Matrix N N ℝ} (hW : W.IsSymm) (V B : Matrix N T ℝ)
    (A₂ A₃ A₄ : Matrix N N ℝ) (lam ρ : ℝ) (Θ₁ H : Matrix N N ℝ) :
    admmTheta1SumObj W V B A₂ A₃ A₄ lam ρ (Θ₁ + H) -
        admmTheta1SumObj W V B A₂ A₃ A₄ lam ρ Θ₁ =
      (Hᵀ * (W * Θ₁ * (V * Vᵀ) + (3 * ρ) • Θ₁ -
        (W * B * Vᵀ - lam • oneAddAllOnes N + ρ • (A₂ + A₃ + A₄)))).trace +
      (1 / 2 : ℝ) * weightedFrobSq W (H * V) + (3 * ρ / 2 : ℝ) * weightedFrobSq 1 H := by
  have hsq : ∀ A : Matrix N N ℝ, weightedFrobSq 1 (Θ₁ + H - A) - weightedFrobSq 1 (Θ₁ - A) =
      2 * (Hᵀ * (Θ₁ - A)).trace + weightedFrobSq 1 H := fun A ↦ by
    rw [show Θ₁ + H - A = (Θ₁ - A) + H by abel, weightedFrobSq_add isSymm_one]
    have hc : ((Θ₁ - A)ᵀ * 1 * H).trace = (Hᵀ * (Θ₁ - A)).trace := by
      rw [mul_one, ← trace_transpose, transpose_mul, transpose_transpose]
    rw [hc]; ring
  have hfit := dataFit_sub_expand hW V B Θ₁ H
  have hpi := trace_oneAddAllOnes_sub lam Θ₁ H
  have hpen : (ρ / 2 : ℝ) * (weightedFrobSq 1 (Θ₁ + H - A₂) + weightedFrobSq 1 (Θ₁ + H - A₃) +
          weightedFrobSq 1 (Θ₁ + H - A₄)) -
        (ρ / 2 : ℝ) * (weightedFrobSq 1 (Θ₁ - A₂) + weightedFrobSq 1 (Θ₁ - A₃) +
          weightedFrobSq 1 (Θ₁ - A₄)) =
      (Hᵀ * ((3 * ρ) • Θ₁ - ρ • (A₂ + A₃ + A₄))).trace + (3 * ρ / 2 : ℝ) * weightedFrobSq 1 H := by
    have hsum : (Hᵀ * (Θ₁ - A₂)).trace + (Hᵀ * (Θ₁ - A₃)).trace + (Hᵀ * (Θ₁ - A₄)).trace =
        (Hᵀ * ((3 : ℝ) • Θ₁ - (A₂ + A₃ + A₄))).trace := by
      rw [← trace_add, ← trace_add, ← Matrix.mul_add, ← Matrix.mul_add]; congr 2; module
    have hsc : (Hᵀ * ((3 * ρ) • Θ₁ - ρ • (A₂ + A₃ + A₄))).trace =
        ρ * (Hᵀ * ((3 : ℝ) • Θ₁ - (A₂ + A₃ + A₄))).trace := by
      rw [show (3 * ρ) • Θ₁ - ρ • (A₂ + A₃ + A₄) = ρ • ((3 : ℝ) • Θ₁ - (A₂ + A₃ + A₄)) by module,
        mul_smul_comm, trace_smul, smul_eq_mul]
    have hcomb : (weightedFrobSq 1 (Θ₁ + H - A₂) - weightedFrobSq 1 (Θ₁ - A₂)) +
        (weightedFrobSq 1 (Θ₁ + H - A₃) - weightedFrobSq 1 (Θ₁ - A₃)) +
        (weightedFrobSq 1 (Θ₁ + H - A₄) - weightedFrobSq 1 (Θ₁ - A₄)) =
        2 * (Hᵀ * ((3 : ℝ) • Θ₁ - (A₂ + A₃ + A₄))).trace + 3 * weightedFrobSq 1 H := by
      rw [hsq A₂, hsq A₃, hsq A₄]; linarith
    calc _ = (ρ / 2 : ℝ) * ((weightedFrobSq 1 (Θ₁ + H - A₂) - weightedFrobSq 1 (Θ₁ - A₂)) +
            (weightedFrobSq 1 (Θ₁ + H - A₃) - weightedFrobSq 1 (Θ₁ - A₃)) +
            (weightedFrobSq 1 (Θ₁ + H - A₄) - weightedFrobSq 1 (Θ₁ - A₄))) := by ring
      _ = (ρ / 2 : ℝ) * (2 * (Hᵀ * ((3 : ℝ) • Θ₁ - (A₂ + A₃ + A₄))).trace +
            3 * weightedFrobSq 1 H) := by rw [hcomb]
      _ = _ := by rw [hsc]; ring
  have hgrad := grad_residual_combine W V B (A₂ + A₃ + A₄) lam ρ Θ₁ H
  simp only [admmTheta1SumObj_def] at *; linarith

private lemma quad_opt_iff_residual_eq_zero {W : Matrix N N ℝ} (hW : W.PosSemidef)
    (V : Matrix N T ℝ) {ρ : ℝ} (hρ : 0 < ρ) (f : Matrix N N ℝ → ℝ) (Θ₁ R : Matrix N N ℝ)
    (hexp : ∀ H : Matrix N N ℝ,
      f (Θ₁ + H) - f Θ₁ = (Hᵀ * R).trace + (1 / 2 : ℝ) * weightedFrobSq W (H * V) +
        (3 * ρ / 2 : ℝ) * weightedFrobSq 1 H) :
    (∀ Θ : Matrix N N ℝ, f Θ₁ ≤ f Θ) ↔ R = 0 := by
  constructor
  · intro hmin; by_contra hR
    have hR2 : 0 < weightedFrobSq 1 R :=
      lt_of_le_of_ne (weightedFrobSq_nonneg PosSemidef.one R)
        (Ne.symm (mt (weightedFrobSq_eq_zero_iff PosDef.one R).mp hR))
    set q : ℝ := (1 / 2 : ℝ) * weightedFrobSq W (R * V) + (3 * ρ / 2 : ℝ) * weightedFrobSq 1 R
    have hq : 0 < q := add_pos_of_nonneg_of_pos
      (mul_nonneg (by norm_num) (weightedFrobSq_nonneg hW (R * V))) (by positivity)
    set t : ℝ := weightedFrobSq 1 R / (2 * q)
    have hstep := hexp ((-t) • R)
    have htr : (((-t) • R)ᵀ * R).trace = -t * weightedFrobSq 1 R := by
      rw [weightedFrobSq_def, mul_one, transpose_smul, smul_mul, trace_smul, smul_eq_mul]
    have hquad : (1 / 2 : ℝ) * weightedFrobSq W (((-t) • R) * V) +
        (3 * ρ / 2 : ℝ) * weightedFrobSq 1 ((-t) • R) = t ^ 2 * q := by
      rw [smul_mul, weightedFrobSq_smul, weightedFrobSq_smul]; simp only [q]; ring
    have hle : 0 ≤ f (Θ₁ + (-t) • R) - f Θ₁ := sub_nonneg.mpr (hmin _)
    have hneg : -t * weightedFrobSq 1 R + t ^ 2 * q =
        -(weightedFrobSq 1 R ^ 2 / (4 * q)) := by dsimp only [t]; field_simp [hq.ne']; ring
    have hpos : 0 < weightedFrobSq 1 R ^ 2 / (4 * q) := by positivity
    linarith
  · intro hR Θ
    have hstep := hexp (Θ - Θ₁)
    rw [add_sub_cancel, hR, mul_zero, trace_zero, zero_add] at hstep
    have h1 : 0 ≤ (1 / 2 : ℝ) * weightedFrobSq W ((Θ - Θ₁) * V) :=
      mul_nonneg (by norm_num) (weightedFrobSq_nonneg hW _)
    have h2 : 0 ≤ (3 * ρ / 2 : ℝ) * weightedFrobSq 1 (Θ - Θ₁) :=
      mul_nonneg (by positivity) (weightedFrobSq_nonneg PosSemidef.one _)
    linarith

/-- Global optimality characterization for `admmTheta1Obj`: for `W.PosSemidef` and `0 < ρ`, `Θ₁`
minimizes `admmTheta1Obj W V B S lam ρ` iff
`W * Θ₁ * (V * Vᵀ) + (3 * ρ) • Θ₁ = W * B * Vᵀ - lam • oneAddAllOnes N + ρ • S`. -/
theorem isMinOn_admmTheta1Obj_iff {W : Matrix N N ℝ} (hW : W.PosSemidef) (V B : Matrix N T ℝ)
    (S : Matrix N N ℝ) (lam : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (Θ₁ : Matrix N N ℝ) :
    (∀ Θ : Matrix N N ℝ, admmTheta1Obj W V B S lam ρ Θ₁ ≤ admmTheta1Obj W V B S lam ρ Θ) ↔
      W * Θ₁ * (V * Vᵀ) + (3 * ρ) • Θ₁ = W * B * Vᵀ - lam • oneAddAllOnes N + ρ • S := by
  rw [quad_opt_iff_residual_eq_zero hW V hρ _ Θ₁ _
    (admmTheta1Obj_sub_eq (isHermitian_iff_isSymm_real.mp hW.isHermitian) V B S lam ρ Θ₁),
    sub_eq_zero]

/-- Global optimality characterization for `admmTheta1SumObj`: for `W.PosSemidef` and `0 < ρ`, `Θ₁`
minimizes `admmTheta1SumObj W V B A₂ A₃ A₄ lam ρ` iff it satisfies the same linear equation with
`S = A₂ + A₃ + A₄`. -/
theorem isMinOn_admmTheta1SumObj_iff {W : Matrix N N ℝ} (hW : W.PosSemidef) (V B : Matrix N T ℝ)
    (A₂ A₃ A₄ : Matrix N N ℝ) (lam : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (Θ₁ : Matrix N N ℝ) :
    (∀ Θ : Matrix N N ℝ,
      admmTheta1SumObj W V B A₂ A₃ A₄ lam ρ Θ₁ ≤ admmTheta1SumObj W V B A₂ A₃ A₄ lam ρ Θ) ↔
      W * Θ₁ * (V * Vᵀ) + (3 * ρ) • Θ₁ =
        W * B * Vᵀ - lam • oneAddAllOnes N + ρ • (A₂ + A₃ + A₄) := by
  rw [quad_opt_iff_residual_eq_zero hW V hρ _ Θ₁ _
    (admmTheta1SumObj_sub_eq (isHermitian_iff_isSymm_real.mp hW.isHermitian) V B A₂ A₃ A₄ lam ρ Θ₁),
    sub_eq_zero]

/-- For positive-definite `W`, `W * Θ₁ * (V * Vᵀ) + (3 * ρ) • Θ₁ = C` is equivalent to the
Sylvester equation `Θ₁ * (V * Vᵀ) + (3 * ρ) • (W⁻¹ * Θ₁) = W⁻¹ * C`. -/
theorem sylvester_eq_iff_inv_mul {W : Matrix N N ℝ} (hW : W.PosDef) (V : Matrix N T ℝ) (ρ : ℝ)
    (Θ₁ C : Matrix N N ℝ) :
    W * Θ₁ * (V * Vᵀ) + (3 * ρ) • Θ₁ = C ↔
      Θ₁ * (V * Vᵀ) + (3 * ρ) • (W⁻¹ * Θ₁) = W⁻¹ * C := by
  have hunit : IsUnit W.det := isUnit_iff_ne_zero.mpr hW.det_pos.ne'
  constructor
  · intro h
    calc Θ₁ * (V * Vᵀ) + (3 * ρ) • (W⁻¹ * Θ₁)
        = (W⁻¹ * W) * Θ₁ * (V * Vᵀ) + (3 * ρ) • (W⁻¹ * Θ₁) := by
            rw [nonsing_inv_mul W hunit, one_mul]
      _ = W⁻¹ * (W * Θ₁ * (V * Vᵀ) + (3 * ρ) • Θ₁) := by
            rw [Matrix.mul_add, mul_smul_comm]; simp only [Matrix.mul_assoc]
      _ = W⁻¹ * C := by rw [h]
  · intro h
    calc W * Θ₁ * (V * Vᵀ) + (3 * ρ) • Θ₁
        = W * Θ₁ * (V * Vᵀ) + (3 * ρ) • ((W * W⁻¹) * Θ₁) := by
            rw [mul_nonsing_inv W hunit, one_mul]
      _ = W * (Θ₁ * (V * Vᵀ) + (3 * ρ) • (W⁻¹ * Θ₁)) := by
            rw [Matrix.mul_add, mul_smul_comm]; simp only [Matrix.mul_assoc]
      _ = W * (W⁻¹ * C) := by rw [h]
      _ = C := by rw [← Matrix.mul_assoc, mul_nonsing_inv W hunit, one_mul]

end ADMMSylvester

section LogDetProx

/-- Scalar eigenvalue update `(1 / 2) * (x + √(x² + 4 μ / ρ))` for the `log det` proximal map. -/
noncomputable def logDetProxEig (ρ μ x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x + Real.sqrt (x ^ 2 + 4 * μ / ρ))

/-- Definitional expansion of `Matrix.logDetProxEig`. -/
theorem logDetProxEig_def (ρ μ x : ℝ) :
    logDetProxEig ρ μ x = (1 / 2 : ℝ) * (x + Real.sqrt (x ^ 2 + 4 * μ / ρ)) := rfl

/-- Strict positivity of `logDetProxEig ρ μ x` whenever `0 < ρ` and `0 < μ`. -/
theorem logDetProxEig_pos {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (x : ℝ) :
    0 < logDetProxEig ρ μ x := by
  have hsq : |x| < Real.sqrt (x ^ 2 + 4 * μ / ρ) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg x) (lt_add_of_pos_right _ (by positivity))
  rw [logDetProxEig_def]; linarith [neg_le_abs x]

/-- First-order scalar optimality identity
`ρ * (logDetProxEig ρ μ x - x) = μ * (logDetProxEig ρ μ x)⁻¹` for `0 < ρ` and `0 < μ`. -/
theorem logDetProxEig_opt_eq {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (x : ℝ) :
    ρ * (logDetProxEig ρ μ x - x) = μ * (logDetProxEig ρ μ x)⁻¹ := by
  have hpos := logDetProxEig_pos hρ hμ x
  have hsq : (Real.sqrt (x ^ 2 + 4 * μ / ρ)) ^ 2 = x ^ 2 + 4 * μ / ρ :=
    Real.sq_sqrt (by positivity)
  have hmul : ρ * (logDetProxEig ρ μ x - x) * logDetProxEig ρ μ x = μ := by
    rw [logDetProxEig_def]
    have halg : ρ * ((1 / 2 : ℝ) * (x + Real.sqrt (x ^ 2 + 4 * μ / ρ)) - x) *
        ((1 / 2 : ℝ) * (x + Real.sqrt (x ^ 2 + 4 * μ / ρ))) =
        (ρ / 4) * ((Real.sqrt (x ^ 2 + 4 * μ / ρ)) ^ 2 - x ^ 2) := by ring
    rw [halg, hsq]; field_simp [hρ.ne']; ring
  rw [← div_eq_mul_inv]; exact (eq_div_iff hpos.ne').mpr hmul

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Spectral closed-form proximal operator of `-μ log det` with quadratic parameter `ρ` at a
Hermitian real matrix `S`. -/
noncomputable def logDetProx (ρ μ : ℝ) (S : Matrix N N ℝ) (hS : S.IsHermitian) : Matrix N N ℝ :=
  (hS.eigenvectorUnitary : Matrix N N ℝ) *
    diagonal (fun i ↦ logDetProxEig ρ μ (hS.eigenvalues i)) *
    (hS.eigenvectorUnitary : Matrix N N ℝ)ᵀ

/-- Definitional expansion of `Matrix.logDetProx`. -/
theorem logDetProx_def (ρ μ : ℝ) (S : Matrix N N ℝ) (hS : S.IsHermitian) :
    logDetProx ρ μ S hS =
      (hS.eigenvectorUnitary : Matrix N N ℝ) *
        diagonal (fun i ↦ logDetProxEig ρ μ (hS.eigenvalues i)) *
        (hS.eigenvectorUnitary : Matrix N N ℝ)ᵀ := rfl

private lemma eigenvectorUnitary_mul_transpose {S : Matrix N N ℝ} (hS : S.IsHermitian) :
    (hS.eigenvectorUnitary : Matrix N N ℝ) * (hS.eigenvectorUnitary : Matrix N N ℝ)ᵀ = 1 := by
  simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_mul_star_self hS.eigenvectorUnitary

private lemma eigenvectorUnitary_transpose_mul {S : Matrix N N ℝ} (hS : S.IsHermitian) :
    (hS.eigenvectorUnitary : Matrix N N ℝ)ᵀ * (hS.eigenvectorUnitary : Matrix N N ℝ) = 1 := by
  simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_star_mul_self hS.eigenvectorUnitary

private lemma spectral_eq_mul_diagonal_mul_transpose {S : Matrix N N ℝ} (hS : S.IsHermitian) :
    S = (hS.eigenvectorUnitary : Matrix N N ℝ) *
      diagonal hS.eigenvalues * (hS.eigenvectorUnitary : Matrix N N ℝ)ᵀ := by
  simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hS.spectral_theorem

/-- `logDetProx ρ μ S hS` is positive definite whenever `0 < ρ` and `0 < μ`. -/
theorem logDetProx_posDef {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (S : Matrix N N ℝ)
    (hS : S.IsHermitian) : (logDetProx ρ μ S hS).PosDef := by
  have hD : (diagonal (fun i ↦ logDetProxEig ρ μ (hS.eigenvalues i))).PosDef :=
    posDef_diagonal_iff.mpr fun i ↦ logDetProxEig_pos hρ hμ (hS.eigenvalues i)
  set U : Matrix N N ℝ := (hS.eigenvectorUnitary : Matrix N N ℝ)
  have hU_inj : Function.Injective (fun v : N → ℝ ↦ v ᵥ* U) := by
    intro x y hxy; dsimp only at hxy
    calc x = x ᵥ* (U * Uᵀ) := by rw [eigenvectorUnitary_mul_transpose hS, vecMul_one]
      _ = (x ᵥ* U) ᵥ* Uᵀ := by rw [vecMul_vecMul]
      _ = (y ᵥ* U) ᵥ* Uᵀ := by rw [hxy]
      _ = y ᵥ* (U * Uᵀ) := by rw [← vecMul_vecMul]
      _ = y := by rw [eigenvectorUnitary_mul_transpose hS, vecMul_one]
  simpa [logDetProx_def, U, conjTranspose_eq_transpose_of_trivial] using
    hD.mul_mul_conjTranspose_same (B := U) hU_inj

/-- Explicit spectral formula for `(logDetProx ρ μ S hS)⁻¹`. -/
theorem logDetProx_inv {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (S : Matrix N N ℝ)
    (hS : S.IsHermitian) :
    (logDetProx ρ μ S hS)⁻¹ =
      (hS.eigenvectorUnitary : Matrix N N ℝ) *
        diagonal (fun i ↦ (logDetProxEig ρ μ (hS.eigenvalues i))⁻¹) *
        (hS.eigenvectorUnitary : Matrix N N ℝ)ᵀ := by
  set U : Matrix N N ℝ := (hS.eigenvectorUnitary : Matrix N N ℝ)
  refine inv_eq_right_inv ?_
  calc logDetProx ρ μ S hS *
        (U * diagonal (fun i ↦ (logDetProxEig ρ μ (hS.eigenvalues i))⁻¹) * Uᵀ)
      = U * (diagonal (fun i ↦ logDetProxEig ρ μ (hS.eigenvalues i)) *
          ((Uᵀ * U) * diagonal (fun i ↦ (logDetProxEig ρ μ (hS.eigenvalues i))⁻¹))) * Uᵀ := by
        simp only [logDetProx_def, U, Matrix.mul_assoc]
    _ = U * diagonal (fun i ↦ logDetProxEig ρ μ (hS.eigenvalues i) *
          (logDetProxEig ρ μ (hS.eigenvalues i))⁻¹) * Uᵀ := by
        rw [eigenvectorUnitary_transpose_mul hS, one_mul, diagonal_mul_diagonal]
    _ = U * 1 * Uᵀ := by
        congr 2
        rw [show (fun i ↦ logDetProxEig ρ μ (hS.eigenvalues i) *
            (logDetProxEig ρ μ (hS.eigenvalues i))⁻¹) = fun _ ↦ (1 : ℝ) from
          funext fun i ↦ mul_inv_cancel₀ (logDetProxEig_pos hρ hμ _).ne']
        exact diagonal_one
    _ = 1 := by rw [mul_one]; exact eigenvectorUnitary_mul_transpose hS

/-- First-order matrix optimality identity `ρ • (X* - S) = μ • (X*)⁻¹` for `logDetProx`. -/
theorem logDetProx_mul_sub_eq {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (S : Matrix N N ℝ)
    (hS : S.IsHermitian) :
    ρ • (logDetProx ρ μ S hS - S) = μ • (logDetProx ρ μ S hS)⁻¹ := by
  set U : Matrix N N ℝ := (hS.eigenvectorUnitary : Matrix N N ℝ)
  have hsub : logDetProx ρ μ S hS - S =
      U * diagonal (fun i ↦ logDetProxEig ρ μ (hS.eigenvalues i) - hS.eigenvalues i) * Uᵀ := by
    calc logDetProx ρ μ S hS - S
        = U * diagonal (fun i ↦ logDetProxEig ρ μ (hS.eigenvalues i)) * Uᵀ -
            U * diagonal hS.eigenvalues * Uᵀ := by
          rw [logDetProx_def]; exact congrArg (_ - ·) (spectral_eq_mul_diagonal_mul_transpose hS)
      _ = U * diagonal (fun i ↦ logDetProxEig ρ μ (hS.eigenvalues i) - hS.eigenvalues i) * Uᵀ := by
          rw [← sub_mul, ← mul_sub, diagonal_sub]
  rw [logDetProx_inv hρ hμ S hS, hsub, ← smul_mul_assoc, ← mul_smul_comm,
    ← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul, ← diagonal_smul]
  congr 2
  refine congrArg diagonal (funext fun i ↦ ?_)
  simpa only [Pi.smul_apply, smul_eq_mul] using logDetProxEig_opt_eq hρ hμ (hS.eigenvalues i)

private lemma logDetProx_obj_diff {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) {Y S : Matrix N N ℝ}
    (hS : S.IsHermitian) (hSY : S = (1 / 2 : ℝ) • (Y + Yᵀ)) {X : Matrix N N ℝ} (hX : X.PosDef) :
    ((ρ / 2 : ℝ) * weightedFrobSq 1 (Y - X) - μ * Real.log X.det) -
      ((ρ / 2 : ℝ) * weightedFrobSq 1 (Y - logDetProx ρ μ S hS) -
        μ * Real.log (logDetProx ρ μ S hS).det) =
      (ρ / 2 : ℝ) * weightedFrobSq 1 (X - logDetProx ρ μ S hS) +
      μ * (Real.log (logDetProx ρ μ S hS).det +
        ((logDetProx ρ μ S hS)⁻¹ * (X - logDetProx ρ μ S hS)).trace - Real.log X.det) := by
  set X0 := logDetProx ρ μ S hS
  have hX0_pd : X0.PosDef := logDetProx_posDef hρ hμ S hS
  have hX_symm : X.IsSymm := isHermitian_iff_isSymm_real.mp hX.isHermitian
  have hX0_symm : X0.IsSymm := isHermitian_iff_isSymm_real.mp hX0_pd.isHermitian
  have hdiff_symm : (X - X0).IsSymm := by rw [IsSymm, transpose_sub, hX_symm, hX0_symm]
  have htrY : ((X - X0)ᵀ * Y).trace = ((X - X0)ᵀ * S).trace := by
    have htrYt : ((X - X0)ᵀ * Yᵀ).trace = ((X - X0)ᵀ * Y).trace := by
      rw [← trace_transpose, transpose_mul, transpose_transpose, transpose_transpose,
        trace_mul_comm, hdiff_symm.eq]
    rw [hSY, mul_smul_comm, mul_add, trace_smul, trace_add, htrYt, smul_eq_mul]; ring
  have hfrob : weightedFrobSq 1 (Y - X) - weightedFrobSq 1 (Y - X0) =
      weightedFrobSq 1 (X - X0) + 2 * ((X - X0)ᵀ * (X0 - S)).trace := by
    rw [show Y - X = (Y - X0) - (X - X0) by abel, weightedFrobSq_sub isSymm_one]
    have hcross : ((Y - X0)ᵀ * 1 * (X - X0)).trace = ((X - X0)ᵀ * (Y - X0)).trace := by
      rw [mul_one, ← trace_transpose, transpose_mul, transpose_transpose]
    have hsign : ((X - X0)ᵀ * (Y - X0)).trace = -((X - X0)ᵀ * (X0 - S)).trace := by
      simp only [mul_sub, trace_sub, htrY]; ring
    rw [hcross, hsign]; ring
  have hopt : ρ * ((X - X0)ᵀ * (X0 - S)).trace = μ * (X0⁻¹ * (X - X0)).trace := by
    calc ρ * ((X - X0)ᵀ * (X0 - S)).trace
        = ((X - X0)ᵀ * (ρ • (X0 - S))).trace := by rw [mul_smul_comm, trace_smul, smul_eq_mul]
      _ = ((X - X0)ᵀ * (μ • X0⁻¹)).trace := by rw [logDetProx_mul_sub_eq hρ hμ S hS]
      _ = μ * ((X - X0)ᵀ * X0⁻¹).trace := by rw [mul_smul_comm, trace_smul, smul_eq_mul]
      _ = μ * (X0⁻¹ * (X - X0)).trace := by rw [hdiff_symm.eq, trace_mul_comm]
  calc _ = (ρ / 2 : ℝ) * (weightedFrobSq 1 (Y - X) - weightedFrobSq 1 (Y - X0)) +
          μ * (Real.log X0.det - Real.log X.det) := by ring
    _ = (ρ / 2 : ℝ) * weightedFrobSq 1 (X - X0) + ρ * ((X - X0)ᵀ * (X0 - S)).trace +
          μ * (Real.log X0.det - Real.log X.det) := by rw [hfrob]; ring
    _ = _ := by rw [hopt]; ring

/-- Global optimality of `logDetProx ρ μ S hS` for the ADMM `Θ₂`-subproblem over
`{X | X.PosDef}`. -/
theorem isMinOn_logDetProx {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) {Y S : Matrix N N ℝ}
    (hS : S.IsHermitian) (hSY : S = (1 / 2 : ℝ) • (Y + Yᵀ)) {X : Matrix N N ℝ} (hX : X.PosDef) :
    (ρ / 2 : ℝ) * weightedFrobSq 1 (Y - logDetProx ρ μ S hS) -
        μ * Real.log (logDetProx ρ μ S hS).det ≤
      (ρ / 2 : ℝ) * weightedFrobSq 1 (Y - X) - μ * Real.log X.det := by
  have hdiff := logDetProx_obj_diff hρ hμ hS hSY hX
  have h1 : 0 ≤ (ρ / 2 : ℝ) * weightedFrobSq 1 (X - logDetProx ρ μ S hS) :=
    mul_nonneg (by positivity) (weightedFrobSq_nonneg PosSemidef.one _)
  have h2 : 0 ≤ μ * (Real.log (logDetProx ρ μ S hS).det +
      ((logDetProx ρ μ S hS)⁻¹ * (X - logDetProx ρ μ S hS)).trace - Real.log X.det) :=
    mul_nonneg hμ.le (sub_nonneg.mpr (log_det_le_add_trace_mul_sub
      (logDetProx_posDef hρ hμ S hS) hX))
  linarith

/-- Uniqueness of the `log det` proximal minimizer over the positive-definite cone. -/
theorem logDetProx_obj_eq_iff {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) {Y S : Matrix N N ℝ}
    (hS : S.IsHermitian) (hSY : S = (1 / 2 : ℝ) • (Y + Yᵀ)) {X : Matrix N N ℝ} (hX : X.PosDef) :
    ((ρ / 2 : ℝ) * weightedFrobSq 1 (Y - X) - μ * Real.log X.det =
      (ρ / 2 : ℝ) * weightedFrobSq 1 (Y - logDetProx ρ μ S hS) -
        μ * Real.log (logDetProx ρ μ S hS).det) ↔
      X = logDetProx ρ μ S hS := by
  refine ⟨fun heq ↦ ?_, by rintro rfl; rfl⟩
  have hdiff := logDetProx_obj_diff hρ hμ hS hSY hX
  have h1 : 0 ≤ weightedFrobSq 1 (X - logDetProx ρ μ S hS) :=
    weightedFrobSq_nonneg PosSemidef.one _
  have h2 : 0 ≤ μ * (Real.log (logDetProx ρ μ S hS).det +
      ((logDetProx ρ μ S hS)⁻¹ * (X - logDetProx ρ μ S hS)).trace - Real.log X.det) :=
    mul_nonneg hμ.le (sub_nonneg.mpr (log_det_le_add_trace_mul_sub
      (logDetProx_posDef hρ hμ S hS) hX))
  exact sub_eq_zero.mp ((weightedFrobSq_eq_zero_iff PosDef.one _).mp (by nlinarith))

/-- Counterexample for swapping the multipliers `M₃` and `M₂` in the ADMM `Θ₂`-update: at
`Θ₁ = 1`, `M₂ = 0`, `M₃ = 1`, `ρ = 2`, `μ = 1`, using `M₃` in `logDetProx` yields
`logDetProx 2 1 (2 • 1)`, which strictly exceeds the minimum of the `Θ₂`-subproblem
`‖Θ₁ - Θ₂ + M₂‖_F² - log det Θ₂`. -/
theorem erratum2_admm_multiplier_swap_counterexample :
    let Θ₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let M₂ : Matrix (Fin 2) (Fin 2) ℝ := 0
    let M₃ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Y₂ : Matrix (Fin 2) (Fin 2) ℝ := Θ₁ + M₂
    let Y₂_swap : Matrix (Fin 2) (Fin 2) ℝ := Θ₁ + M₃
    let hS : Y₂.IsHermitian := by simp [Y₂, Θ₁, M₂]
    let hS_swap : Y₂_swap.IsHermitian :=
      (Matrix.isHermitian_one (n := Fin 2) (α := ℝ)).add
        (Matrix.isHermitian_one (n := Fin 2) (α := ℝ))
    let X_true := logDetProx 2 1 Y₂ hS
    let X_swap := logDetProx 2 1 Y₂_swap hS_swap
    X_true.PosDef ∧ X_swap.PosDef ∧ X_swap ≠ X_true ∧
      ((2 / 2 : ℝ) * weightedFrobSq 1 (Y₂ - X_true) - 1 * Real.log X_true.det <
        (2 / 2 : ℝ) * weightedFrobSq 1 (Y₂ - X_swap) - 1 * Real.log X_swap.det) := by
  intro Θ₁ M₂ M₃ Y₂ Y₂_swap hS hS_swap X_true X_swap
  have hSY : Y₂ = (1 / 2 : ℝ) • (Y₂ + Y₂ᵀ) := by
    have hYt : Y₂ᵀ = Y₂ := by simp [Y₂, Θ₁, M₂]
    rw [hYt]; module
  have hpd_true : X_true.PosDef := logDetProx_posDef (by norm_num) one_pos Y₂ hS
  have hpd_swap : X_swap.PosDef := logDetProx_posDef (by norm_num) one_pos Y₂_swap hS_swap
  have hne : X_swap ≠ X_true := by
    intro heq
    have hopt1 := logDetProx_mul_sub_eq (by norm_num : (0 : ℝ) < 2) one_pos Y₂ hS
    have hopt2 := logDetProx_mul_sub_eq (by norm_num : (0 : ℝ) < 2) one_pos Y₂_swap hS_swap
    change (2 : ℝ) • (X_true - Y₂) = (1 : ℝ) • X_true⁻¹ at hopt1
    change (2 : ℝ) • (X_swap - Y₂_swap) = (1 : ℝ) • X_swap⁻¹ at hopt2
    rw [heq, ← hopt1] at hopt2
    have hY : Y₂ = Y₂_swap := by
      have h0 : Y₂_swap - Y₂ = 0 := by
        calc Y₂_swap - Y₂
            = (2⁻¹ : ℝ) • ((2 : ℝ) • (X_true - Y₂) - (2 : ℝ) • (X_true - Y₂_swap)) := by module
          _ = 0 := by rw [hopt2, sub_self, smul_zero]
      exact (sub_eq_zero.mp h0).symm
    have h00 := congrFun (congrFun hY 0) 0
    simp [Y₂, Y₂_swap, Θ₁, M₂, M₃] at h00
  have hle := isMinOn_logDetProx (by norm_num : (0 : ℝ) < 2) one_pos hS hSY hpd_swap
  have hne_obj :
      (2 / 2 : ℝ) * weightedFrobSq 1 (Y₂ - X_swap) - 1 * Real.log X_swap.det ≠
      (2 / 2 : ℝ) * weightedFrobSq 1 (Y₂ - X_true) - 1 * Real.log X_true.det :=
    mt (logDetProx_obj_eq_iff (by norm_num : (0 : ℝ) < 2) one_pos hS hSY hpd_swap).mp hne
  exact ⟨hpd_true, hpd_swap, hne, lt_of_le_of_ne hle hne_obj.symm⟩

end LogDetProx

/-! ### Topology Verification PGD Gradient Formula -/

section ParamLaplacian

variable {N L : Type*} [Fintype L] [DecidableEq L]

/-- Parameterized reduced Laplacian `Θ(b) = Aᵀ * diag(b / r) * A`. -/
noncomputable def paramLaplacian (A : Matrix L N ℝ) (r b : L → ℝ) : Matrix N N ℝ :=
  Aᵀ * diagonal (fun ℓ ↦ b ℓ / r ℓ) * A

/-- Definitional expansion of `Matrix.paramLaplacian`. -/
theorem paramLaplacian_def (A : Matrix L N ℝ) (r b : L → ℝ) :
    paramLaplacian A r b = Aᵀ * diagonal (fun ℓ ↦ b ℓ / r ℓ) * A := rfl

/-- Rank-one sum representation `paramLaplacian A r b = ∑ ℓ, (b ℓ / r ℓ) • vecMulVec (A ℓ) (A ℓ)`.
-/
theorem paramLaplacian_eq_sum_vecMulVec (A : Matrix L N ℝ) (r b : L → ℝ) :
    paramLaplacian A r b = ∑ ℓ : L, (b ℓ / r ℓ) • vecMulVec (A ℓ) (A ℓ) := by
  ext i j
  rw [paramLaplacian_def, Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [mul_diagonal, transpose_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]; ring

/-- `paramLaplacian A r b` is always symmetric. -/
theorem paramLaplacian_isSymm (A : Matrix L N ℝ) (r b : L → ℝ) :
    (paramLaplacian A r b).IsSymm := by
  rw [IsSymm, paramLaplacian_def, transpose_mul, transpose_mul, diagonal_transpose,
    transpose_transpose, Matrix.mul_assoc]

@[simp, grind =] theorem paramLaplacian_add (A : Matrix L N ℝ) (r b₁ b₂ : L → ℝ) :
    paramLaplacian A r (b₁ + b₂) = paramLaplacian A r b₁ + paramLaplacian A r b₂ := by
  simp only [paramLaplacian_eq_sum_vecMulVec, Pi.add_apply, add_div, add_smul,
    Finset.sum_add_distrib]

@[simp, grind =] theorem paramLaplacian_smul (A : Matrix L N ℝ) (r : L → ℝ) (c : ℝ) (b : L → ℝ) :
    paramLaplacian A r (c • b) = c • paramLaplacian A r b := by
  simp only [paramLaplacian_eq_sum_vecMulVec, Pi.smul_apply, smul_eq_mul, mul_div_assoc,
    mul_smul, Finset.smul_sum]

private lemma paramLaplacian_update (A : Matrix L N ℝ) (r b : L → ℝ) (ℓ : L) (t : ℝ) :
    paramLaplacian A r (Function.update b ℓ t) =
      paramLaplacian A r b + ((t - b ℓ) / r ℓ) • vecMulVec (A ℓ) (A ℓ) := by
  rw [paramLaplacian_eq_sum_vecMulVec, paramLaplacian_eq_sum_vecMulVec,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ),
    ← Finset.add_sum_erase Finset.univ (fun k ↦ (b k / r k) • vecMulVec (A k) (A k))
      (Finset.mem_univ ℓ)]
  have herase :
      ∑ k ∈ Finset.univ.erase ℓ, (Function.update b ℓ t k / r k) • vecMulVec (A k) (A k) =
        ∑ k ∈ Finset.univ.erase ℓ, (b k / r k) • vecMulVec (A k) (A k) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [herase, Function.update_self, sub_div, sub_smul]; abel

end ParamLaplacian

section VerificationPGDGradient

variable {N T L : Type*} [Fintype N] [Fintype T] [Fintype L]

private lemma trace_vecMulVec_mul (M : Matrix N N ℝ) (a : N → ℝ) :
    ((vecMulVec a a)ᵀ * M).trace = a ⬝ᵥ (M *ᵥ a) := by
  have hsymm : (vecMulVec a a)ᵀ = vecMulVec a a := by ext i j; simp [vecMulVec_apply, mul_comm]
  rw [hsymm, trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

variable [DecidableEq L] [DecidableEq N]

/-- Convexly relaxed topology-verification objective
`(1 / 2) * ‖Θ(b) * V - B‖_W² - μ * log det Θ(b)`. -/
noncomputable def verificationRelaxedObj (A : Matrix L N ℝ) (r : L → ℝ) (W : Matrix N N ℝ)
    (V B : Matrix N T ℝ) (μ : ℝ) (b : L → ℝ) : ℝ :=
  (1 / 2 : ℝ) * weightedFrobSq W (paramLaplacian A r b * V - B) -
    μ * Real.log (paramLaplacian A r b).det

/-- Definitional expansion of `Matrix.verificationRelaxedObj`. -/
theorem verificationRelaxedObj_def (A : Matrix L N ℝ) (r : L → ℝ) (W : Matrix N N ℝ)
    (V B : Matrix N T ℝ) (μ : ℝ) (b : L → ℝ) :
    verificationRelaxedObj A r W V B μ b =
      (1 / 2 : ℝ) * weightedFrobSq W (paramLaplacian A r b * V - B) -
        μ * Real.log (paramLaplacian A r b).det := rfl

/-- Convexity of `verificationRelaxedObj A r W V B μ` on `{b | (paramLaplacian A r b).PosDef}`
when `W.PosSemidef` and `0 ≤ μ`. -/
theorem convexOn_verificationRelaxedObj (A : Matrix L N ℝ) (r : L → ℝ) {W : Matrix N N ℝ}
    (hW : W.PosSemidef) (V B : Matrix N T ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    ConvexOn ℝ {b : L → ℝ | (paramLaplacian A r b).PosDef}
      (verificationRelaxedObj A r W V B μ) := by
  have hconv_set : Convex ℝ {b : L → ℝ | (paramLaplacian A r b).PosDef} := fun _ hb₁ _ hb₂ _ _ ha₁
    ha₂ hab ↦ by
      change (paramLaplacian A r _).PosDef
      rw [paramLaplacian_add, paramLaplacian_smul, paramLaplacian_smul]
      exact TauCeti.convex_setOfPred_posDef hb₁ hb₂ ha₁ ha₂ hab
  refine ⟨hconv_set, fun b₁ hb₁ b₂ hb₂ a₁ a₂ ha₁ ha₂ hab ↦ ?_⟩
  have h1 := (convexOn_weightedFrobSq_left hW V B).2
    (Set.mem_univ (paramLaplacian A r b₁)) (Set.mem_univ (paramLaplacian A r b₂)) ha₁ ha₂ hab
  have h2 := ((convexOn_neg_log_det_posDef (ι := N)).smul hμ).2 hb₁ hb₂ ha₁ ha₂ hab
  simp only [verificationRelaxedObj_def, paramLaplacian_add, paramLaplacian_smul,
    smul_eq_mul] at h1 h2 ⊢; linarith

/-- Equivalence between the two transpose-related quadratic forms in the PGD gradient. -/
theorem verificationPGDGrad_eq_transpose_form {W Θ : Matrix N N ℝ}
    (hW : W.IsSymm) (hΘ : Θ.IsSymm) (V B : Matrix N T ℝ) (μ : ℝ) (a : N → ℝ) :
    a ⬝ᵥ ((W * (Θ * V - B) * Vᵀ - μ • Θ⁻¹) *ᵥ a) =
      a ⬝ᵥ ((V * (Θ * V - B)ᵀ * W - μ • Θ⁻¹) *ᵥ a) := by
  have hΘinv : Θ⁻¹ᵀ = Θ⁻¹ := by rw [transpose_nonsing_inv, hΘ.eq]
  have htr : (W * (Θ * V - B) * Vᵀ - μ • Θ⁻¹)ᵀ = V * (Θ * V - B)ᵀ * W - μ • Θ⁻¹ := by
    simp only [transpose_sub, transpose_mul, transpose_smul, transpose_transpose, hW.eq, hΘinv,
      Matrix.mul_assoc]
  rw [← htr, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

/-- Coordinate derivative of `verificationRelaxedObj A r W V B μ` with respect to line status `b ℓ`
when `(paramLaplacian A r b).PosDef` and `W.IsSymm`. -/
theorem hasDerivAt_verificationRelaxedObj_update (A : Matrix L N ℝ) (r : L → ℝ)
    {W : Matrix N N ℝ} (hW : W.IsSymm) (V B : Matrix N T ℝ) (μ : ℝ) (b : L → ℝ) (ℓ : L)
    (hpd : (paramLaplacian A r b).PosDef) :
    HasDerivAt (fun t : ℝ ↦ verificationRelaxedObj A r W V B μ (Function.update b ℓ t))
      ((A ℓ ⬝ᵥ ((W * (paramLaplacian A r b * V - B) * Vᵀ -
          μ • (paramLaplacian A r b)⁻¹) *ᵥ A ℓ)) / r ℓ) (b ℓ) := by
  set Θ := paramLaplacian A r b
  set E := vecMulVec (A ℓ) (A ℓ)
  have hs : HasDerivAt (fun t : ℝ ↦ (t - b ℓ) / r ℓ) (1 / r ℓ) (b ℓ) :=
    ((hasDerivAt_id (b ℓ)).sub_const (b ℓ)).div_const (r ℓ)
  have hquad_eq :
      (fun t : ℝ ↦ (1 / 2 : ℝ) * weightedFrobSq W
          (paramLaplacian A r (Function.update b ℓ t) * V - B)) =
      fun t : ℝ ↦
        (1 / 2 : ℝ) * weightedFrobSq W (Θ * V - B) +
          ((t - b ℓ) / r ℓ) * (A ℓ ⬝ᵥ ((W * (Θ * V - B) * Vᵀ) *ᵥ A ℓ)) +
          ((t - b ℓ) / r ℓ) ^ 2 * ((1 / 2 : ℝ) * weightedFrobSq W (E * V)) := by
    funext t
    have hupd := paramLaplacian_update A r b ℓ t
    have hdiff := dataFit_sub_expand hW V B Θ (((t - b ℓ) / r ℓ) • E)
    have htr : ((((t - b ℓ) / r ℓ) • E)ᵀ * (W * (Θ * V - B) * Vᵀ)).trace =
        ((t - b ℓ) / r ℓ) * (A ℓ ⬝ᵥ ((W * (Θ * V - B) * Vᵀ) *ᵥ A ℓ)) := by
      rw [transpose_smul, smul_mul, trace_smul, smul_eq_mul, trace_vecMulVec_mul]
    have hsq : (1 / 2 : ℝ) * weightedFrobSq W ((((t - b ℓ) / r ℓ) • E) * V) =
        ((t - b ℓ) / r ℓ) ^ 2 * ((1 / 2 : ℝ) * weightedFrobSq W (E * V)) := by
      rw [smul_mul, weightedFrobSq_smul]; ring
    rw [hupd]; linarith
  have hderiv_quad :
      HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * weightedFrobSq W
          (paramLaplacian A r (Function.update b ℓ t) * V - B))
        ((A ℓ ⬝ᵥ ((W * (Θ * V - B) * Vᵀ) *ᵥ A ℓ)) / r ℓ) (b ℓ) := by
    rw [hquad_eq]
    have h1 := (hasDerivAt_const (b ℓ) ((1 / 2 : ℝ) * weightedFrobSq W (Θ * V - B))).add
      (hs.mul_const (A ℓ ⬝ᵥ ((W * (Θ * V - B) * Vᵀ) *ᵥ A ℓ)))
    refine (h1.add ((hs.pow 2).mul_const ((1 / 2 : ℝ) * weightedFrobSq W (E * V)))).congr_deriv ?_
    simp [div_eq_mul_inv]; ring
  have hlog_eq : (fun t : ℝ ↦ Real.log (paramLaplacian A r (Function.update b ℓ t)).det) =
      fun t : ℝ ↦ Real.log (Θ + ((t - b ℓ) / r ℓ) • E).det := funext fun t ↦ by
    rw [paramLaplacian_update]
  have hderiv_log :
      HasDerivAt (fun t : ℝ ↦ Real.log (paramLaplacian A r (Function.update b ℓ t)).det)
        ((A ℓ ⬝ᵥ (Θ⁻¹ *ᵥ A ℓ)) / r ℓ) (b ℓ) := by
    rw [hlog_eq]
    exact ((hasDerivAt_log_det_add_smul_vecMulVec hpd (A ℓ)).comp_of_eq (b ℓ) hs
      (by simp)).congr_deriv (by ring)
  refine (hderiv_quad.sub (hderiv_log.const_mul μ)).congr_deriv ?_
  rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring

/-- Coordinate derivative of `verificationRelaxedObj A r W V B μ` in the transpose quadratic form
`a_ℓᵀ (V (Θ(b) V - B)ᵀ W - μ Θ(b)⁻¹) a_ℓ / r_ℓ`. -/
theorem hasDerivAt_verificationRelaxedObj_update' (A : Matrix L N ℝ) (r : L → ℝ)
    {W : Matrix N N ℝ} (hW : W.IsSymm) (V B : Matrix N T ℝ) (μ : ℝ) (b : L → ℝ) (ℓ : L)
    (hpd : (paramLaplacian A r b).PosDef) :
    HasDerivAt (fun t : ℝ ↦ verificationRelaxedObj A r W V B μ (Function.update b ℓ t))
      ((A ℓ ⬝ᵥ ((V * (paramLaplacian A r b * V - B)ᵀ * W -
          μ • (paramLaplacian A r b)⁻¹) *ᵥ A ℓ)) / r ℓ) (b ℓ) := by
  have h := hasDerivAt_verificationRelaxedObj_update A r hW V B μ b ℓ hpd
  rwa [verificationPGDGrad_eq_transpose_form hW (paramLaplacian_isSymm A r b)] at h

end VerificationPGDGradient

end Papers.arxiv_1802_06027
