module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meurig T. Gallagher, Debajyoti Choudhuri,
   David J. Smith, "Sharp quadrature error bounds for the nearest-neighbor discretization of the
   regularized stokeslet boundary integral equation", arXiv:1806.01560 (v1),
   https://arxiv.org/abs/1806.01560. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_1806_01560.Defs
public import Papers.arxiv_1806_01560.QuadratureError

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Condition-Number Analysis and Gershgorin Eigenvalue Bounds

This module formalizes the linear-system perturbation analysis, nearest-neighbor diagonal lower
bounds, Gershgorin real-eigenvalue localization and ratio expansions, concrete matrix
instantiation, combined general-case linear-system error bound, and discrepancy counterexamples
for Section 3 of Gallagher, Choudhuri, and Smith:

1. **Euclidean condition number and off-diagonal row sums**: `l2CondNumber` and `offDiagRowSum`
   using Mathlib's `Matrix.Norms.L2Operator` and `eigenvalue_mem_ball`.
2. **Linear-system relative error and Banach perturbation bounds**:
   `linear_system_perturbed_rel_error` and `linear_system_banach_rel_error` in the Euclidean
   `ℓ₂` operator and vector norms (Equation (15)), together with
   `erratum_eq15_unperturbed_denom_counterexample`.
3. **Nearest-neighbor diagonal lower bounds**: `nearestNeighborMatrix_diag_ge_of_assigned` and
   `nearestNeighborMatrix_diag_ge_contained` (Equation (16)), together with
   `disjoint_diag_global_min_dist_counterexample`.
4. **Gershgorin real-eigenvalue localization and asymptotic ratio expansions**:
   `gershgorin_real_eigenvalue_bounds`, `gershgorin_eigenvalue_ratio_le`,
   `contained_gershgorin_cond_eq_and_bound` (Equation (17)), and
   `disjoint_gershgorin_cond_eq_and_bound` (Equation (18)).
5. **General-case coupled linear-system error bound and concrete witness**:
   `general_mixed_linear_system_error_bound` (Section 3, line 215) and
   `nearestNeighborMatrix_one_point_gershgorin_witness`.

## Main declarations

- `Papers.arxiv_1806_01560.l2CondNumber`, `Papers.arxiv_1806_01560.offDiagRowSum`.
- `Papers.arxiv_1806_01560.linear_system_perturbed_rel_error`,
  `Papers.arxiv_1806_01560.linear_system_banach_rel_error`,
  `Papers.arxiv_1806_01560.erratum_eq15_unperturbed_denom_counterexample`.
- `Papers.arxiv_1806_01560.nearestNeighborMatrix_diag_ge_of_assigned`,
  `Papers.arxiv_1806_01560.nearestNeighborMatrix_diag_ge_contained`,
  `Papers.arxiv_1806_01560.disjoint_diag_global_min_dist_counterexample`.
- `Papers.arxiv_1806_01560.gershgorin_real_eigenvalue_bounds`,
  `Papers.arxiv_1806_01560.gershgorin_eigenvalue_ratio_le`,
  `Papers.arxiv_1806_01560.contained_gershgorin_cond_eq_and_bound`,
  `Papers.arxiv_1806_01560.disjoint_gershgorin_cond_eq_and_bound`.
- `Papers.arxiv_1806_01560.general_mixed_linear_system_error_bound`,
  `Papers.arxiv_1806_01560.nearestNeighborMatrix_one_point_gershgorin_witness`.

## Source correspondence

- `main_v4.tex` (`arXiv:1806.01560v1`), Section 3 (lines 172–216):
  - Equation (15) (line 177): `l2CondNumber`, `linear_system_perturbed_rel_error`,
    `linear_system_banach_rel_error`, and `erratum_eq15_unperturbed_denom_counterexample`.
  - Equation (16) (lines 199–203): `nearestNeighborMatrix_diag_ge_of_assigned`,
    `nearestNeighborMatrix_diag_ge_contained`, and
    `disjoint_diag_global_min_dist_counterexample`.
  - Lines 205–208 and Equation (17) (line 207): `offDiagRowSum`,
    `gershgorin_real_eigenvalue_bounds`, `gershgorin_eigenvalue_ratio_le`, and
    `contained_gershgorin_cond_eq_and_bound`.
  - Lines 209–212 and Equation (18) (line 211): `disjoint_gershgorin_cond_eq_and_bound`.
  - Line 215 (mixed disjoint/contained linear system error):
    `general_mixed_linear_system_error_bound`.
-/

public section

noncomputable section

namespace Papers.arxiv_1806_01560

/-! ### Euclidean `ℓ₂` condition number and off-diagonal row sums -/

section MatrixDefinitions
open scoped Matrix.Norms.L2Operator

/-- The Euclidean `ℓ₂` condition number `cond₂(A) = ‖A‖ * ‖A⁻¹‖` (Equation (15)) with respect to
Mathlib's `Matrix.Norms.L2Operator` norm. -/
def l2CondNumber {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) : ℝ :=
  ‖A‖ * ‖A⁻¹‖

/-- Definitional expansion of `l2CondNumber`. -/
theorem l2CondNumber_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    l2CondNumber A = ‖A‖ * ‖A⁻¹‖ := by
  rfl

/-- `l2CondNumber A` is nonnegative for every square real matrix `A`. -/
theorem l2CondNumber_nonneg {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    0 ≤ l2CondNumber A :=
  mul_nonneg (norm_nonneg A) (norm_nonneg A⁻¹)

/-- The `i`-th off-diagonal row `ℓ₁` sum `∑ j ∈ Finset.univ.erase i, |A i j|` (`C_Q` row radius
in Section 3, line 205). -/
def offDiagRowSum {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (i : n) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, |A i j|

/-- Definitional expansion of `offDiagRowSum`. -/
theorem offDiagRowSum_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (i : n) :
    offDiagRowSum A i = ∑ j ∈ Finset.univ.erase i, |A i j| := by
  rfl

/-- Every off-diagonal row sum is nonnegative. -/
theorem offDiagRowSum_nonneg {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (i : n) :
    0 ≤ offDiagRowSum A i :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

end MatrixDefinitions

/-! ### Linear-system perturbation bounds and Equation (15) counterexample -/

section LinearPerturbation
open scoped Matrix.Norms.L2Operator InnerProductSpace

private lemma l2_opNorm_mulVec_le {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (v : EuclideanSpace ℝ n) :
    ‖WithLp.toLp 2 (Matrix.mulVec M v.ofLp)‖ ≤ ‖M‖ * ‖v‖ := by
  let equiv : Matrix n n ℝ ≃⋆ₐ[ℝ] EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n :=
    Matrix.toEuclideanCLM
  have hclm : WithLp.toLp 2 (Matrix.mulVec M v.ofLp) = equiv M v := by
    apply WithLp.ofLp_injective 2
    rw [Matrix.ofLp_toEuclideanCLM]
  rw [hclm, Matrix.cstar_norm_def]
  exact ContinuousLinearMap.le_opNorm (equiv M) v

private lemma l2_opNorm_one_of_nonempty {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    ‖(1 : Matrix n n ℝ)‖ = 1 := by
  rw [Matrix.cstar_norm_def]
  have hid : (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := n) (1 : Matrix n n ℝ)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n) := by
    ext v i
    simp
  rw [hid]
  exact ContinuousLinearMap.norm_id

/-- On any nonempty finite index type, the identity matrix has Euclidean condition number `1`. -/
theorem l2CondNumber_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    l2CondNumber (1 : Matrix n n ℝ) = 1 := by
  rw [l2CondNumber_def, inv_one, l2_opNorm_one_of_nonempty, mul_one]

/-- Scaling by any nonzero scalar `c : ℝ` preserves `l2CondNumber`. -/
theorem l2CondNumber_smul_of_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {c : ℝ} (hc : c ≠ 0) :
    l2CondNumber (c • A) = l2CondNumber A := by
  have hinv : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
    by_cases hA : IsUnit A
    · exact Matrix.inv_eq_right_inv (by
        rw [smul_mul_smul_comm, mul_inv_cancel₀ hc,
          Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA), one_smul])
    · have hnotA : ¬ IsUnit A.det := mt A.isUnit_iff_isUnit_det.mpr hA
      have hdet0 : A.det = 0 := by
        by_contra hne
        exact hnotA (Ne.isUnit hne)
      have hnotcA : ¬ IsUnit (c • A).det := by
        rw [Matrix.det_smul, hdet0, mul_zero]
        exact not_isUnit_zero
      rw [Matrix.nonsing_inv_apply_not_isUnit A hnotA,
        Matrix.nonsing_inv_apply_not_isUnit (c • A) hnotcA, smul_zero]
  rw [l2CondNumber_def, l2CondNumber_def, hinv, norm_smul, norm_smul, norm_inv]
  calc
    ‖c‖ * ‖A‖ * (‖c‖⁻¹ * ‖A⁻¹‖) = (‖c‖ * ‖c‖⁻¹) * (‖A‖ * ‖A⁻¹‖) := by ring
    _ = ‖A‖ * ‖A⁻¹‖ := by rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul]

private lemma isUnit_add_and_l2_opNorm_inv_le {n : Type*} [Fintype n] [DecidableEq n]
    {A E : Matrix n n ℝ} (hA : IsUnit A) (hAE : ‖A⁻¹‖ * ‖E‖ < 1) :
    IsUnit (A + E) ∧ ‖(A + E)⁻¹‖ ≤ ‖A⁻¹‖ / (1 - ‖A⁻¹‖ * ‖E‖) := by
  have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hnorm : ‖-(A⁻¹ * E)‖ < 1 := by
    rw [norm_neg]
    exact (norm_mul_le A⁻¹ E).trans_lt hAE
  have hu1 : IsUnit (1 - -(A⁻¹ * E)) := isUnit_one_sub_of_norm_lt_one hnorm
  have hfac : A * (1 - -(A⁻¹ * E)) = A + E := by
    rw [sub_neg_eq_add, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv A hdetA, Matrix.one_mul]
  have hunit : IsUnit (A + E) := hfac ▸ hA.mul hu1
  have hdetAE : IsUnit (A + E).det := (A + E).isUnit_iff_isUnit_det.mp hunit
  have hid : (A + E)⁻¹ = A⁻¹ - A⁻¹ * E * (A + E)⁻¹ := by
    have h1 : A⁻¹ * (A + E) * (A + E)⁻¹ = A⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv (A + E) hdetAE, Matrix.mul_one]
    have h2 : A⁻¹ * (A + E) * (A + E)⁻¹ = (A + E)⁻¹ + A⁻¹ * E * (A + E)⁻¹ := by
      rw [Matrix.mul_add, Matrix.nonsing_inv_mul A hdetA, Matrix.add_mul, Matrix.one_mul]
    exact eq_sub_of_add_eq (h2.symm.trans h1)
  refine ⟨hunit, (le_div_iff₀ (sub_pos.mpr hAE)).mpr ?_⟩
  have htri : ‖(A + E)⁻¹‖ ≤ ‖A⁻¹‖ + ‖A⁻¹‖ * ‖E‖ * ‖(A + E)⁻¹‖ :=
    calc
      ‖(A + E)⁻¹‖ = ‖A⁻¹ - A⁻¹ * E * (A + E)⁻¹‖ := congr_arg norm hid
      _ ≤ ‖A⁻¹‖ + ‖A⁻¹ * E * (A + E)⁻¹‖ := norm_sub_le _ _
      _ ≤ ‖A⁻¹‖ + ‖A⁻¹ * E‖ * ‖(A + E)⁻¹‖ := add_le_add_right (norm_mul_le _ _) _
      _ ≤ ‖A⁻¹‖ + ‖A⁻¹‖ * ‖E‖ * ‖(A + E)⁻¹‖ :=
        add_le_add_right (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)) _
  linarith

/-- Relative perturbation bound with perturbed solution norm `‖χ + Δχ‖` in the Euclidean `ℓ₂`
norm (Equation (15)): if `A χ = b` and `(A + ΔA)(χ + Δχ) = b` with `A` invertible and `A ≠ 0`,
then `‖Δχ‖ ≤ l2CondNumber A * (‖ΔA‖ / ‖A‖) * ‖χ + Δχ‖`. -/
theorem linear_system_perturbed_rel_error {n : Type*} [Fintype n] [DecidableEq n]
    {A ΔA : Matrix n n ℝ} {χ Δχ b : EuclideanSpace ℝ n}
    (hA : IsUnit A) (hA_ne : A ≠ 0)
    (hsys : Matrix.mulVec A χ.ofLp = b.ofLp)
    (hpert : Matrix.mulVec (A + ΔA) (χ + Δχ).ofLp = b.ofLp) :
    ‖Δχ‖ ≤ l2CondNumber A * (‖ΔA‖ / ‖A‖) * ‖χ + Δχ‖ := by
  have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA_ne
  have hdiff : Matrix.mulVec A Δχ.ofLp = -Matrix.mulVec ΔA (χ + Δχ).ofLp := by
    have h1 : Matrix.mulVec A χ.ofLp + (Matrix.mulVec A Δχ.ofLp +
        Matrix.mulVec ΔA (χ + Δχ).ofLp) = Matrix.mulVec A χ.ofLp + 0 := by
      calc
        Matrix.mulVec A χ.ofLp + (Matrix.mulVec A Δχ.ofLp + Matrix.mulVec ΔA (χ + Δχ).ofLp)
            = Matrix.mulVec A (χ.ofLp + Δχ.ofLp) + Matrix.mulVec ΔA (χ + Δχ).ofLp := by
              rw [← add_assoc, Matrix.mulVec_add]
        _ = Matrix.mulVec (A + ΔA) (χ + Δχ).ofLp := by
              rw [Matrix.add_mulVec]; rfl
        _ = b.ofLp := hpert
        _ = Matrix.mulVec A χ.ofLp + 0 := by rw [hsys, add_zero]
    exact eq_neg_of_add_eq_zero_left (add_left_cancel h1)
  have hΔχ_eq : Δχ = -(WithLp.toLp 2 (Matrix.mulVec A⁻¹
      (WithLp.toLp 2 (Matrix.mulVec ΔA (χ + Δχ).ofLp)).ofLp)) := by
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_neg, ← Matrix.one_mulVec Δχ.ofLp, ← Matrix.nonsing_inv_mul A hdetA,
      ← Matrix.mulVec_mulVec, hdiff, Matrix.mulVec_neg]
  have hbound : ‖Δχ‖ ≤ ‖A⁻¹‖ * (‖ΔA‖ * ‖χ + Δχ‖) := by
    calc
      ‖Δχ‖ = ‖WithLp.toLp 2 (Matrix.mulVec A⁻¹
          (WithLp.toLp 2 (Matrix.mulVec ΔA (χ + Δχ).ofLp)).ofLp)‖ := by
            conv_lhs => rw [hΔχ_eq, norm_neg]
      _ ≤ ‖A⁻¹‖ * ‖WithLp.toLp 2 (Matrix.mulVec ΔA (χ + Δχ).ofLp)‖ :=
            l2_opNorm_mulVec_le A⁻¹ _
      _ ≤ ‖A⁻¹‖ * (‖ΔA‖ * ‖χ + Δχ‖) :=
            mul_le_mul_of_nonneg_left (l2_opNorm_mulVec_le ΔA (χ + Δχ)) (norm_nonneg A⁻¹)
  have hcond : l2CondNumber A * (‖ΔA‖ / ‖A‖) = ‖A⁻¹‖ * ‖ΔA‖ := by
    rw [l2CondNumber_def]
    field_simp [hA_pos.ne']
  rw [hcond, mul_assoc]
  exact hbound

/-- Banach relative perturbation bound with unperturbed solution norm `‖χ‖` in the denominator
(Equation (15)): under `l2CondNumber A * (‖ΔA‖ / ‖A‖) < 1` and `b ≠ 0`,
`‖Δχ‖ / ‖χ‖ ≤ (l2CondNumber A / (1 - l2CondNumber A * (‖ΔA‖ / ‖A‖))) * (‖ΔA‖ / ‖A‖)`. -/
theorem linear_system_banach_rel_error {n : Type*} [Fintype n] [DecidableEq n]
    {A ΔA : Matrix n n ℝ} {χ Δχ b : EuclideanSpace ℝ n}
    (hA : IsUnit A) (hA_ne : A ≠ 0) (hb : b ≠ 0)
    (hsmall : l2CondNumber A * (‖ΔA‖ / ‖A‖) < 1)
    (hsys : Matrix.mulVec A χ.ofLp = b.ofLp)
    (hpert : Matrix.mulVec (A + ΔA) (χ + Δχ).ofLp = b.ofLp) :
    ‖Δχ‖ / ‖χ‖ ≤
      (l2CondNumber A / (1 - l2CondNumber A * (‖ΔA‖ / ‖A‖))) * (‖ΔA‖ / ‖A‖) := by
  have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA_ne
  have hχ_ne : χ ≠ 0 := fun hχ0 ↦ hb (by
    apply WithLp.ofLp_injective 2
    rw [← hsys, hχ0, WithLp.ofLp_zero, Matrix.mulVec_zero])
  have hχ_pos : 0 < ‖χ‖ := norm_pos_iff.mpr hχ_ne
  obtain ⟨i₀, -⟩ := Function.ne_iff.mp (fun h0 ↦ hb (WithLp.ofLp_injective 2 h0))
  have hnonempty : Nonempty n := ⟨i₀⟩
  have hcond_eq : l2CondNumber A * (‖ΔA‖ / ‖A‖) = ‖A⁻¹‖ * ‖ΔA‖ := by
    rw [l2CondNumber_def]
    field_simp [hA_pos.ne']
  have hprod_lt : ‖A⁻¹‖ * ‖ΔA‖ < 1 := hcond_eq ▸ hsmall
  have h1_lt : ‖(1 : Matrix n n ℝ)⁻¹‖ * ‖A⁻¹ * ΔA‖ < 1 := by
    rw [inv_one, l2_opNorm_one_of_nonempty, one_mul]
    exact (norm_mul_le A⁻¹ ΔA).trans_lt hprod_lt
  obtain ⟨hunit_pert, hinv_pert⟩ :=
    isUnit_add_and_l2_opNorm_inv_le (isUnit_one (M := Matrix n n ℝ)) h1_lt
  have hdet_pert : IsUnit (1 + A⁻¹ * ΔA).det :=
    (1 + A⁻¹ * ΔA).isUnit_iff_isUnit_det.mp hunit_pert
  have hrel_eq : Matrix.mulVec (1 + A⁻¹ * ΔA) (χ + Δχ).ofLp = χ.ofLp := by
    calc
      Matrix.mulVec (1 + A⁻¹ * ΔA) (χ + Δχ).ofLp
          = Matrix.mulVec 1 (χ + Δχ).ofLp + Matrix.mulVec (A⁻¹ * ΔA) (χ + Δχ).ofLp :=
            Matrix.add_mulVec _ _ _
      _ = Matrix.mulVec (A⁻¹ * A) (χ + Δχ).ofLp +
            Matrix.mulVec (A⁻¹ * ΔA) (χ + Δχ).ofLp := by
            rw [Matrix.nonsing_inv_mul A hdetA]
      _ = Matrix.mulVec A⁻¹ (Matrix.mulVec A (χ + Δχ).ofLp) +
            Matrix.mulVec A⁻¹ (Matrix.mulVec ΔA (χ + Δχ).ofLp) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = Matrix.mulVec A⁻¹ (Matrix.mulVec (A + ΔA) (χ + Δχ).ofLp) := by
            rw [← Matrix.mulVec_add, Matrix.add_mulVec]
      _ = Matrix.mulVec A⁻¹ (Matrix.mulVec A χ.ofLp) := by
            rw [hpert, hsys]
      _ = χ.ofLp := by
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdetA, Matrix.one_mulVec]
  have hsol_eq : χ + Δχ = WithLp.toLp 2 (Matrix.mulVec (1 + A⁻¹ * ΔA)⁻¹ χ.ofLp) := by
    apply WithLp.ofLp_injective 2
    rw [← hrel_eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_pert, Matrix.one_mulVec]
  have hinv_le : ‖(1 + A⁻¹ * ΔA)⁻¹‖ ≤ 1 / (1 - ‖A⁻¹‖ * ‖ΔA‖) := by
    have hinv_pert' : ‖(1 + A⁻¹ * ΔA)⁻¹‖ ≤ 1 / (1 - ‖A⁻¹ * ΔA‖) := by
      simpa [inv_one, l2_opNorm_one_of_nonempty] using hinv_pert
    refine hinv_pert'.trans ?_
    exact one_div_le_one_div_of_le (sub_pos.mpr hprod_lt)
      (sub_le_sub_left (norm_mul_le A⁻¹ ΔA) 1)
  have hsol_bound : ‖χ + Δχ‖ ≤ (1 / (1 - ‖A⁻¹‖ * ‖ΔA‖)) * ‖χ‖ := by
    calc
      ‖χ + Δχ‖ = ‖WithLp.toLp 2 (Matrix.mulVec (1 + A⁻¹ * ΔA)⁻¹ χ.ofLp)‖ := by
            rw [hsol_eq]
      _ ≤ ‖(1 + A⁻¹ * ΔA)⁻¹‖ * ‖χ‖ := l2_opNorm_mulVec_le _ χ
      _ ≤ (1 / (1 - ‖A⁻¹‖ * ‖ΔA‖)) * ‖χ‖ :=
            mul_le_mul_of_nonneg_right hinv_le (norm_nonneg χ)
  have hstep1 := linear_system_perturbed_rel_error hA hA_ne hsys hpert
  have hmain : ‖Δχ‖ ≤
      (l2CondNumber A / (1 - l2CondNumber A * (‖ΔA‖ / ‖A‖))) * (‖ΔA‖ / ‖A‖) * ‖χ‖ := by
    calc
      ‖Δχ‖ ≤ l2CondNumber A * (‖ΔA‖ / ‖A‖) * ‖χ + Δχ‖ := hstep1
      _ ≤ l2CondNumber A * (‖ΔA‖ / ‖A‖) * ((1 / (1 - ‖A⁻¹‖ * ‖ΔA‖)) * ‖χ‖) :=
            mul_le_mul_of_nonneg_left hsol_bound
              (mul_nonneg (l2CondNumber_nonneg A) (div_nonneg (norm_nonneg ΔA) hA_pos.le))
      _ = (l2CondNumber A * (‖ΔA‖ / ‖A‖)) *
            (1 - l2CondNumber A * (‖ΔA‖ / ‖A‖))⁻¹ * ‖χ‖ := by
            rw [hcond_eq, one_div]; ring
      _ = (l2CondNumber A / (1 - l2CondNumber A * (‖ΔA‖ / ‖A‖))) * (‖ΔA‖ / ‖A‖) * ‖χ‖ := by
            rw [div_eq_mul_inv]; ring
  exact (div_le_iff₀ hχ_pos).mpr hmain

/-- Counterexample showing that `main_v4.tex:177` (Equation (15)), written with unperturbed `‖χ‖`
in the denominator and without `(1 - cond(A) ‖ΔA‖ / ‖A‖)⁻¹`, fails even for `2 × 2` diagonal
systems with `‖ΔA‖ / ‖A‖ = 1 / 2 < 1`. -/
theorem erratum_eq15_unperturbed_denom_counterexample :
    ∃ (A ΔA : Matrix (Fin 2) (Fin 2) ℝ) (χ Δχ b : EuclideanSpace ℝ (Fin 2)),
      IsUnit A ∧ A ≠ 0 ∧ b ≠ 0 ∧ ‖ΔA‖ / ‖A‖ < 1 ∧
      Matrix.mulVec A χ.ofLp = b.ofLp ∧
      Matrix.mulVec (A + ΔA) (χ + Δχ).ofLp = b.ofLp ∧
      l2CondNumber A * (‖ΔA‖ / ‖A‖) < ‖Δχ‖ / ‖χ‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let ΔA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1 / 2, 0]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let χ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let Δχ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hA_norm : ‖A‖ = 1 := l2_opNorm_one_of_nonempty
  have hχ_norm : ‖χ‖ = 1 := by
    have hsq : ‖χ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [χ, Fin.sum_univ_two]
    nlinarith [norm_nonneg χ]
  have hΔA_norm : ‖ΔA‖ = 1 / 2 := by
    rw [Matrix.cstar_norm_def]
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
      have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ΔA v‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖v‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
        have h0 : Matrix.toEuclideanCLM (𝕜 := ℝ) ΔA v 0 = -(1 / 2 : ℝ) * v 0 := by
          rw [Matrix.ofLp_toEuclideanCLM]
          simp [ΔA, Matrix.mulVec_diagonal]
          ring
        have h1 : Matrix.toEuclideanCLM (𝕜 := ℝ) ΔA v 1 = 0 := by
          rw [Matrix.ofLp_toEuclideanCLM]
          simp [ΔA, Matrix.mulVec_diagonal]
        rw [h0, h1]
        nlinarith [sq_nonneg (v 1)]
      nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) ΔA v), norm_nonneg v]
    · have hle := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (𝕜 := ℝ) ΔA) χ
      rw [hχ_norm, mul_one] at hle
      have hval : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ΔA χ‖ = 1 / 2 := by
        have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ΔA χ‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
          have h0 : Matrix.toEuclideanCLM (𝕜 := ℝ) ΔA χ 0 = -(1 / 2 : ℝ) := by
            rw [Matrix.ofLp_toEuclideanCLM]
            simp [ΔA, χ, Matrix.mulVec_diagonal]
            norm_num
          have h1 : Matrix.toEuclideanCLM (𝕜 := ℝ) ΔA χ 1 = 0 := by
            rw [Matrix.ofLp_toEuclideanCLM]
            simp [ΔA, χ, Matrix.mulVec_diagonal]
          rw [h0, h1]
          norm_num
        nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) ΔA χ)]
      linarith
  refine ⟨A, ΔA, χ, Δχ, b, isUnit_one, one_ne_zero, ?_, ?_, ?_, ?_, ?_⟩
  · intro hb0
    have h0 := congr_arg WithLp.ofLp hb0
    have h00 := congr_fun h0 0
    simp [b] at h00
  · rw [hΔA_norm, hA_norm]; norm_num
  · simp [A, χ, b]
  · ext i
    fin_cases i <;> simp [A, ΔA, χ, Δχ, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  · have hcond : l2CondNumber A = 1 := l2CondNumber_one
    rw [hcond, hΔA_norm, hA_norm, hχ_norm]
    norm_num

/-- General/mixed linear-system relative perturbation bound (Section 3, line 215): if the relative
matrix perturbation `‖ΔA‖ / ‖A‖` is bounded by the combined disjoint and contained full-disk
`[0, 1]` quadrature errors, then
`‖Δχ‖ ≤ l2CondNumber A * (2π (E_1 + E_2)) * ‖χ + Δχ‖`. -/
theorem general_mixed_linear_system_error_bound {n : Type*} [Fintype n] [DecidableEq n]
    {A ΔA : Matrix n n ℝ} {χ Δχ b : EuclideanSpace ℝ n}
    (hA : IsUnit A) (hA_ne : A ≠ 0)
    (hsys : Matrix.mulVec A χ.ofLp = b.ofLp)
    (hpert : Matrix.mulVec (A + ΔA) (χ + Δχ).ofLp = b.ofLp)
    {ε hf hq δ e_reg₁ e_force₁ e_reg₂ e_force₂ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (hδq : δ < hq) (hhq1 : hq < 1) (hhq_cont : ε / 2 < hq) (hεhq : ε * hq < 1)
    {P m₁ m₂ : ℕ} (hP : 3 < P)
    (hreg₁ : |e_reg₁| ≤ ε) (hforce₁ : |e_force₁| ≤ hf)
    (hreg₂ : |e_reg₂| ≤ ε) (hforce₂ : |e_force₂| ≤ hf)
    (p₁ : ℕ → ℝ) (hp₁_mono : Monotone p₁)
    (idx₁ : ℕ → ℕ) (hidx₁_mono : Monotone idx₁) (hidx₁0 : idx₁ 0 = 0) (hidx₁P : idx₁ (P + 1) = m₁)
    (halign₁ : ∀ j ≤ P + 1, p₁ (idx₁ j) = disjointAnnulusRadius hq δ P j)
    (r₁ : ℕ → ℝ) (hr₁ : ∀ k ∈ Finset.range m₁, r₁ k ∈ Set.Icc (p₁ k) (p₁ (k + 1)))
    (hhq₁ : ∀ k ∈ Finset.range m₁, p₁ (k + 1) - p₁ k ≤ hq)
    (w₁ : ℕ → ℝ) (hw₁ : ∀ k ∈ Finset.range m₁, w₁ k = 2 * Real.pi * ∫ u in p₁ k..p₁ (k + 1), u)
    (p₂ : ℕ → ℝ) (hp₂_mono : Monotone p₂)
    (idx₂ : ℕ → ℕ) (hidx₂_mono : Monotone idx₂) (hidx₂0 : idx₂ 0 = 0) (hidx₂P : idx₂ (P + 1) = m₂)
    (halign₂ : ∀ j ≤ P + 1, p₂ (idx₂ j) = containedAnnulusRadius (Real.sqrt (ε * hq)) P j)
    (r₂ : ℕ → ℝ) (hr₂ : ∀ k ∈ Finset.range m₂, r₂ k ∈ Set.Icc (p₂ k) (p₂ (k + 1)))
    (hhq₂ : ∀ k ∈ Finset.range m₂, p₂ (k + 1) - p₂ k ≤ hq)
    (w₂ : ℕ → ℝ) (hw₂ : ∀ k ∈ Finset.range m₂, w₂ k = 2 * Real.pi * ∫ u in p₂ k..p₂ (k + 1), u)
    (hΔA : ‖ΔA‖ / ‖A‖ ≤
      |(e_reg₁ + e_force₁ +
          (∑ k ∈ Finset.range m₁, w₁ k * nearSingularKernel ε (r₁ k) -
            ∫ _θ in (0 : ℝ)..(2 * Real.pi),
              ∫ u in (0 : ℝ)..(1 : ℝ), nearSingularKernel ε u * u)) +
        (e_reg₂ + e_force₂ +
          (∑ k ∈ Finset.range m₂, w₂ k * nearSingularKernel ε (r₂ k) -
            ∫ _θ in (0 : ℝ)..(2 * Real.pi),
              ∫ u in (0 : ℝ)..(1 : ℝ), nearSingularKernel ε u * u))|) :
    ‖Δχ‖ ≤ l2CondNumber A *
      (2 * Real.pi * (disjointErrorBound ε hf hq δ P + containedErrorBound ε hf hq P)) *
      ‖χ + Δχ‖ := by
  have hrel := linear_system_perturbed_rel_error hA hA_ne hsys hpert
  have hmix := general_mixed_error_bound hε hδ hδq hhq1 hhq_cont hεhq hP hreg₁ hforce₁ hreg₂ hforce₂
    p₁ hp₁_mono idx₁ hidx₁_mono hidx₁0 hidx₁P halign₁ r₁ hr₁ hhq₁ w₁ hw₁
    p₂ hp₂_mono idx₂ hidx₂_mono hidx₂0 hidx₂P halign₂ r₂ hr₂ hhq₂ w₂ hw₂
  have hΔA_bound : ‖ΔA‖ / ‖A‖ ≤
      2 * Real.pi * (disjointErrorBound ε hf hq δ P + containedErrorBound ε hf hq P) :=
    hΔA.trans hmix
  calc
    ‖Δχ‖ ≤ l2CondNumber A * (‖ΔA‖ / ‖A‖) * ‖χ + Δχ‖ := hrel
    _ ≤ l2CondNumber A *
          (2 * Real.pi * (disjointErrorBound ε hf hq δ P + containedErrorBound ε hf hq P)) *
          ‖χ + Δχ‖ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hΔA_bound (l2CondNumber_nonneg A)) (norm_nonneg _)

end LinearPerturbation

/-! ### Nearest-neighbor matrix diagonal lower bounds -/

section DiagonalLowerBounds

private lemma regStokesletKernel_diag_ge_inv_sqrt {ε : ℝ} (hε : 0 < ε)
    (x y : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    (Real.sqrt (‖x - y‖ ^ 2 + ε ^ 2))⁻¹ ≤ regStokesletKernel ε x y j j := by
  rw [regStokesletKernel_diag]
  set r2 : ℝ := ‖x - y‖ ^ 2
  set s : ℝ := Real.sqrt (r2 + ε ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = r2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hnum : s ^ 2 ≤ r2 + 2 * ε ^ 2 + (x j - y j) ^ 2 := by
    rw [hs_sq]
    nlinarith [sq_nonneg ε, sq_nonneg (x j - y j)]
  calc
    s⁻¹ = s ^ 2 / s ^ 3 := by field_simp [hs_pos.ne']
    _ ≤ (r2 + 2 * ε ^ 2 + (x j - y j) ^ 2) / s ^ 3 :=
          div_le_div_of_nonneg_right hnum (by positivity)

/-- Diagonal lower bound (Equation (16)) for `nearestNeighborMatrix`: if quadrature point `qstar`
is assigned to force point `m` (`ν qstar m = 1`), then
`(8π)⁻¹ (‖x m - X qstar‖^2 + ε^2)^{-1/2} ≤ A_{(m,j),(m,j)}`. -/
theorem nearestNeighborMatrix_diag_ge_of_assigned {ε : ℝ} (hε : 0 < ε) {N Q : ℕ}
    {x : Fin N → EuclideanSpace ℝ (Fin 3)} {X : Fin Q → EuclideanSpace ℝ (Fin 3)}
    {ν : Matrix (Fin Q) (Fin N) ℝ} (hν : IsNearestNeighborProj x X ν)
    (m : Fin N) (j : Fin 3) (qstar : Fin Q) (hq : ν qstar m = 1) :
    (8 * Real.pi)⁻¹ * (Real.sqrt (‖x m - X qstar‖ ^ 2 + ε ^ 2))⁻¹ ≤
      nearestNeighborMatrix ε x X ν (m, j) (m, j) := by
  rw [nearestNeighborMatrix_apply]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hterm : regStokesletKernel ε (x m) (X qstar) j j * ν qstar m ≤
      ∑ q : Fin Q, regStokesletKernel ε (x m) (X q) j j * ν q m := by
    refine Finset.single_le_sum
      (f := fun q ↦ regStokesletKernel ε (x m) (X q) j j * ν q m)
      (fun q _ ↦ ?_) (Finset.mem_univ qstar)
    have hk_nonneg : 0 ≤ regStokesletKernel ε (x m) (X q) j j :=
      (inv_nonneg.mpr (Real.sqrt_nonneg _)).trans
        (regStokesletKernel_diag_ge_inv_sqrt hε (x m) (X q) j)
    exact mul_nonneg hk_nonneg (hν.nonneg q m)
  rw [hq, mul_one] at hterm
  exact (regStokesletKernel_diag_ge_inv_sqrt hε (x m) (X qstar) j).trans hterm

/-- Contained-case diagonal lower bound (Equation (16)): when `X qstar = x m` and `ν qstar m = 1`,
`(8π)⁻¹ ε⁻¹ ≤ A_{(m,j),(m,j)}`. -/
theorem nearestNeighborMatrix_diag_ge_contained {ε : ℝ} (hε : 0 < ε) {N Q : ℕ}
    {x : Fin N → EuclideanSpace ℝ (Fin 3)} {X : Fin Q → EuclideanSpace ℝ (Fin 3)}
    {ν : Matrix (Fin Q) (Fin N) ℝ} (hν : IsNearestNeighborProj x X ν)
    (m : Fin N) (j : Fin 3) (qstar : Fin Q) (hq : ν qstar m = 1) (hxq : X qstar = x m) :
    (8 * Real.pi)⁻¹ * ε⁻¹ ≤ nearestNeighborMatrix ε x X ν (m, j) (m, j) := by
  have h := nearestNeighborMatrix_diag_ge_of_assigned hε hν m j qstar hq
  have h0 : ‖x m - X qstar‖ ^ 2 + ε ^ 2 = ε ^ 2 := by
    rw [hxq, sub_self, norm_zero]
    ring
  rw [h0, Real.sqrt_sq hε.le] at h
  exact h

/-- Counterexample showing that the uniform lower bound `(8π)⁻¹ (δ² + ε²)^{-1/2}` using the global
minimum distance `δ = minSetDist x X` (Equation (16)) can fail on a non-uniform disjoint
discretization, motivating the per-row assigned distance `‖x m - X qstar‖` in
`nearestNeighborMatrix_diag_ge_of_assigned`. -/
theorem disjoint_diag_global_min_dist_counterexample :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 3)) (X : Fin 2 → EuclideanSpace ℝ (Fin 3))
      (ν : Matrix (Fin 2) (Fin 2) ℝ),
      IsDisjointDiscretization x X ∧
      IsNearestNeighborProj x X ν ∧
      nearestNeighborMatrix 1 x X ν (1, 0) (1, 0) <
        (8 * Real.pi)⁻¹ * (Real.sqrt ((minSetDist x X) ^ 2 + 1 ^ 2))⁻¹ := by
  let v3 : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun a b c ↦ WithLp.toLp 2 ![a, b, c]
  let x : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![v3 0 0 0, v3 10 0 0]
  let X : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![v3 (1 / 10) 0 0, v3 12 0 0]
  let ν : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hdisj : IsDisjointDiscretization x X := by
    rw [isDisjointDiscretization_iff]
    intro n q hnq
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) hnq
    fin_cases n <;> fin_cases q <;> norm_num [x, X, v3] at h0
  have hν : IsNearestNeighborProj x X ν := by
    rw [isNearestNeighborProj_def]
    refine ⟨fun q n ↦ by fin_cases q <;> fin_cases n <;> simp [ν],
      fun q ↦ by fin_cases q <;> simp [ν, Fin.sum_univ_two], ?_⟩
    intro q n hqn m
    have hsq : ∀ u v : EuclideanSpace ℝ (Fin 3), ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 → ‖u‖ ≤ ‖v‖ :=
      fun u v h ↦ by nlinarith [norm_nonneg u, norm_nonneg v]
    fin_cases q <;> fin_cases n <;> fin_cases m
    all_goals simp [ν] at hqn
    all_goals try exact le_rfl
    all_goals
      apply hsq
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [x, X, v3, Fin.sum_univ_three]
      norm_num
  refine ⟨x, X, ν, hdisj, hν, ?_⟩
  have hnorm00 : ‖x 0 - X 0‖ = 1 / 10 := by
    have hsq : ‖x 0 - X 0‖ ^ 2 = (1 / 10 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [x, X, v3, Fin.sum_univ_three]
    nlinarith [norm_nonneg (x 0 - X 0)]
  have hnorm11 : ‖x 1 - X 1‖ = 2 := by
    have hsq : ‖x 1 - X 1‖ ^ 2 = (2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [x, X, v3, Fin.sum_univ_three]
      norm_num
    nlinarith [norm_nonneg (x 1 - X 1)]
  have hδ_le : minSetDist x X ≤ 1 / 10 := hnorm00 ▸ minSetDist_le x X 0 0
  have hδ_nonneg : 0 ≤ minSetDist x X := minSetDist_nonneg x X
  have hdiag_eq : nearestNeighborMatrix 1 x X ν (1, 0) (1, 0) =
      (8 * Real.pi)⁻¹ * (10 / (Real.sqrt 5) ^ 3) := by
    rw [nearestNeighborMatrix_apply, Fin.sum_univ_two]
    simp only [ν, Matrix.one_apply, Fin.isValue, zero_ne_one, ↓reduceIte, mul_zero,
      mul_one, zero_add, regStokesletKernel_diag, hnorm11]
    have hx : x 1 0 - X 1 0 = -2 := by norm_num [x, X, v3]
    rw [hx]
    norm_num
  rw [hdiag_eq]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have hsqrt_δ_le : Real.sqrt ((minSetDist x X) ^ 2 + 1 ^ 2) ≤ 11 / 10 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith
  have h1 : (10 : ℝ) / (Real.sqrt 5) ^ 3 < 10 / 11 := by
    have h5 : (Real.sqrt 5) ^ 3 = 5 * Real.sqrt 5 := by
      calc
        (Real.sqrt 5) ^ 3 = (Real.sqrt 5) ^ 2 * Real.sqrt 5 := by ring
        _ = 5 * Real.sqrt 5 := by rw [Real.sq_sqrt (by norm_num)]
    rw [h5, div_lt_div_iff₀ (by positivity) (by norm_num)]
    have h5lt : (11 : ℝ) / 5 < Real.sqrt 5 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  have h2 : (10 : ℝ) / 11 ≤ (Real.sqrt ((minSetDist x X) ^ 2 + 1 ^ 2))⁻¹ := by
    rw [show (10 : ℝ) / 11 = (11 / 10 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt_δ_le
  linarith

end DiagonalLowerBounds

/-! ### Gershgorin eigenvalue localization and condition-number expansions -/

section GershgorinAndCondition

/-- Gershgorin real eigenvalue interval bound (Section 3, line 205): if every diagonal entry of
`A : Matrix n n ℝ` lies in `[Dmin, Dmax]` and every off-diagonal row sum is at most `CQ`, then
every real eigenvalue `μ` of `Matrix.toLin' A` satisfies `Dmin - CQ ≤ μ ≤ Dmax + CQ`. -/
theorem gershgorin_real_eigenvalue_bounds {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {Dmin Dmax CQ : ℝ}
    (hdiag : ∀ i : n, Dmin ≤ A i i ∧ A i i ≤ Dmax)
    (hoff : ∀ i : n, offDiagRowSum A i ≤ CQ)
    {μ : ℝ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) :
    Dmin - CQ ≤ μ ∧ μ ≤ Dmax + CQ := by
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball hμ
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hi
  have hrow_eq : ∑ j ∈ Finset.univ.erase i, ‖A i j‖ = offDiagRowSum A i := by
    simp [offDiagRowSum_def, Real.norm_eq_abs]
  rw [hrow_eq] at hi
  obtain ⟨hd_lo, hd_hi⟩ := hdiag i
  have hrow := hoff i
  constructor <;> linarith

/-- Gershgorin real-eigenvalue ratio upper bound (Section 3, lines 205–212): if `0 < Dmin - CQ`,
then for any real eigenvalues `μmin, μmax` of `Matrix.toLin' A`,
`μmax / μmin ≤ (Dmax + CQ) / (Dmin - CQ)`. -/
theorem gershgorin_eigenvalue_ratio_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {Dmin Dmax CQ μmin μmax : ℝ}
    (hpos : 0 < Dmin - CQ)
    (hdiag : ∀ i : n, Dmin ≤ A i i ∧ A i i ≤ Dmax)
    (hoff : ∀ i : n, offDiagRowSum A i ≤ CQ)
    (hμmin : Module.End.HasEigenvalue (Matrix.toLin' A) μmin)
    (hμmax : Module.End.HasEigenvalue (Matrix.toLin' A) μmax) :
    μmax / μmin ≤ (Dmax + CQ) / (Dmin - CQ) := by
  obtain ⟨i₀, _⟩ := eigenvalue_mem_ball hμmin
  have hCQ_nonneg : 0 ≤ CQ := (offDiagRowSum_nonneg A i₀).trans (hoff i₀)
  have hDmax_nonneg : 0 ≤ Dmax + CQ := by
    have hd := (hdiag i₀).1
    have hd2 := (hdiag i₀).2
    linarith
  obtain ⟨hmin_lo, _⟩ := gershgorin_real_eigenvalue_bounds hdiag hoff hμmin
  obtain ⟨_, hmax_hi⟩ := gershgorin_real_eigenvalue_bounds hdiag hoff hμmax
  have hμmin_pos : 0 < μmin := hpos.trans_le hmin_lo
  rw [div_le_div_iff₀ hμmin_pos hpos]
  nlinarith

/-- Contained-case Gershgorin eigenvalue-ratio identity and first-order expansion (Equation (17)):
`(ε⁻¹ + CQ) / (ε⁻¹ - CQ) = (1 + CQ * ε) / (1 - CQ * ε) = 1 + 2 * CQ * ε + 2 * (CQ * ε)^2 /
(1 - CQ * ε) ≥ 1 + 2 * CQ * ε`. -/
theorem contained_gershgorin_cond_eq_and_bound {ε CQ : ℝ}
    (hε : 0 < ε) (hCQ : 0 ≤ CQ) (hsmall : CQ * ε < 1) :
    (ε⁻¹ + CQ) / (ε⁻¹ - CQ) = (1 + CQ * ε) / (1 - CQ * ε) ∧
    0 ≤ (1 + CQ * ε) / (1 - CQ * ε) - (1 + 2 * CQ * ε) ∧
    (1 + CQ * ε) / (1 - CQ * ε) - (1 + 2 * CQ * ε) = 2 * (CQ * ε) ^ 2 / (1 - CQ * ε) := by
  have hden1 : 0 < 1 - CQ * ε := sub_pos.mpr hsmall
  have hden2 : ε⁻¹ - CQ ≠ 0 := by
    have hmul : 0 < (1 - CQ * ε) * ε⁻¹ := mul_pos hden1 (inv_pos.mpr hε)
    have heq : (1 - CQ * ε) * ε⁻¹ = ε⁻¹ - CQ := by field_simp [hε.ne']
    linarith
  have hrem : (1 + CQ * ε) / (1 - CQ * ε) - (1 + 2 * CQ * ε) =
      2 * (CQ * ε) ^ 2 / (1 - CQ * ε) := by
    field_simp [hden1.ne']
    ring
  refine ⟨?_, ?_, hrem⟩
  · field_simp [hε.ne', hden1.ne', hden2]
  · rw [hrem]
    exact div_nonneg (by positivity) hden1.le

/-- Disjoint-case Gershgorin eigenvalue-ratio identity and asymptotic expansion (Equation (18)):
`(δmin⁻¹ + CQ) / (δmax⁻¹ - CQ) = (δmax / δmin) * ((1 + CQ * δmin) / (1 - CQ * δmax))`
and the excess over `(δmax / δmin) * (1 + CQ * (δmin + δmax))` equals
`(δmax / δmin) * (CQ^2 * δmax * (δmin + δmax) / (1 - CQ * δmax)) ≥ 0`. -/
theorem disjoint_gershgorin_cond_eq_and_bound {δmin δmax CQ : ℝ}
    (hδmin : 0 < δmin) (hδle : δmin ≤ δmax) (hCQ : 0 ≤ CQ) (hsmall : CQ * δmax < 1) :
    (δmin⁻¹ + CQ) / (δmax⁻¹ - CQ) =
      (δmax / δmin) * ((1 + CQ * δmin) / (1 - CQ * δmax)) ∧
    0 ≤ (δmax / δmin) * ((1 + CQ * δmin) / (1 - CQ * δmax)) -
      (δmax / δmin) * (1 + CQ * (δmin + δmax)) ∧
    (δmax / δmin) * ((1 + CQ * δmin) / (1 - CQ * δmax)) -
      (δmax / δmin) * (1 + CQ * (δmin + δmax)) =
      (δmax / δmin) * (CQ ^ 2 * δmax * (δmin + δmax) / (1 - CQ * δmax)) := by
  have hδmax : 0 < δmax := hδmin.trans_le hδle
  have hden1 : 0 < 1 - CQ * δmax := sub_pos.mpr hsmall
  have hden2 : δmax⁻¹ - CQ ≠ 0 := by
    have hmul : 0 < (1 - CQ * δmax) * δmax⁻¹ := mul_pos hden1 (inv_pos.mpr hδmax)
    have heq : (1 - CQ * δmax) * δmax⁻¹ = δmax⁻¹ - CQ := by field_simp [hδmax.ne']
    linarith
  have hrem : (δmax / δmin) * ((1 + CQ * δmin) / (1 - CQ * δmax)) -
      (δmax / δmin) * (1 + CQ * (δmin + δmax)) =
      (δmax / δmin) * (CQ ^ 2 * δmax * (δmin + δmax) / (1 - CQ * δmax)) := by
    apply mul_left_cancel₀ hden1.ne'
    field_simp [hδmin.ne', hδmax.ne', hden1.ne']
    ring
  refine ⟨?_, ?_, hrem⟩
  · field_simp [hδmin.ne', hδmax.ne', hden1.ne', hden2]
  · rw [hrem]
    exact mul_nonneg (div_nonneg hδmax.le hδmin.le) (div_nonneg (by positivity) hden1.le)

end GershgorinAndCondition

/-! ### Concrete non-vacuous one-point instantiation -/

section ConcreteWitness

/-- Non-vacuous `N = 1, Q = 1` instantiation of `nearestNeighborMatrix` with `x 0 = 0`,
`X 0 = (1, 0, 0)`, `ν = 1`, and `ε = 1`: verifies `IsNearestNeighborProj x X 1`, vanishing
off-diagonal row sums `offDiagRowSum A i = 0`, and strictly positive Gershgorin eigenvalue
localization `(8π)⁻¹ (√2)⁻¹ ≤ μ ≤ 1`. -/
theorem nearestNeighborMatrix_one_point_gershgorin_witness :
    let x : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
    let X : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ WithLp.toLp 2 ![1, 0, 0]
    let A := nearestNeighborMatrix 1 x X (1 : Matrix (Fin 1) (Fin 1) ℝ)
    IsNearestNeighborProj x X (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
    (∀ i : Fin 1 × Fin 3, offDiagRowSum A i = 0) ∧
    (∀ i : Fin 1 × Fin 3, (8 * Real.pi)⁻¹ * (Real.sqrt 2)⁻¹ ≤ A i i ∧ A i i ≤ 1) ∧
    (∃ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' A) μ) ∧
    (∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' A) μ →
      (8 * Real.pi)⁻¹ * (Real.sqrt 2)⁻¹ ≤ μ ∧ μ ≤ 1) := by
  dsimp only
  let x : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
  let X : Fin 1 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ WithLp.toLp 2 ![1, 0, 0]
  let A := nearestNeighborMatrix 1 x X (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hν : IsNearestNeighborProj x X (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [isNearestNeighborProj_def]
    refine ⟨fun q n ↦ ?_, fun q ↦ ?_, fun q n _ m ↦ ?_⟩
    · fin_cases q; fin_cases n; right; simp
    · fin_cases q; simp [Matrix.one_apply]
    · rw [Subsingleton.elim n m]
  have hnorm_sq : ‖x 0 - X 0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [x, X, Fin.sum_univ_three]
  have hoff_entry : ∀ i j : Fin 1 × Fin 3, j ≠ i → A i j = 0 := by
    rintro ⟨m, j⟩ ⟨n, k⟩ hne
    fin_cases m; fin_cases n
    have hjk : j ≠ k := fun h ↦ hne (by subst h; rfl)
    dsimp only [A]
    rw [nearestNeighborMatrix_apply, Finset.univ_unique, Finset.sum_singleton,
      regStokesletKernel_offDiag 1 (x 0) (X 0) hjk]
    have hcoord : (x 0 j - X 0 j) * (x 0 k - X 0 k) = 0 := by
      fin_cases j <;> fin_cases k <;> simp [x, X] at hjk ⊢
    rw [hcoord, zero_div, zero_mul, mul_zero]
  have hoff : ∀ i : Fin 1 × Fin 3, offDiagRowSum A i = 0 := by
    intro i
    rw [offDiagRowSum_def]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [hoff_entry i j (Finset.ne_of_mem_erase hj), abs_zero]
  have hdiag : ∀ i : Fin 1 × Fin 3,
      (8 * Real.pi)⁻¹ * (Real.sqrt 2)⁻¹ ≤ A i i ∧ A i i ≤ 1 := by
    rintro ⟨m, j⟩
    fin_cases m
    refine ⟨?_, ?_⟩
    · have hlo := nearestNeighborMatrix_diag_ge_of_assigned zero_lt_one hν 0 j 0 (by simp)
      rw [hnorm_sq] at hlo
      norm_num at hlo
      simpa [A] using hlo
    · dsimp only [A]
      rw [nearestNeighborMatrix_apply, Finset.univ_unique, Finset.sum_singleton,
        regStokesletKernel_diag, hnorm_sq]
      simp only [mul_one, one_pow]
      have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ) default ⟨0, by omega⟩ = 1 := rfl
      have hx0 : x ⟨0, by omega⟩ = x 0 := rfl
      have hX0 : X default = X 0 := rfl
      rw [h1, mul_one, hx0, hX0]
      have hs_ge : (1 : ℝ) ≤ Real.sqrt (1 + 1) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hcoord_j : (x 0 j - X 0 j) ^ 2 ≤ 1 := by
        fin_cases j <;> simp [x, X]
      have hnum_le : 1 + 2 + (x 0 j - X 0 j) ^ 2 ≤ 4 := by linarith
      have hdiv_le : (1 + 2 + (x 0 j - X 0 j) ^ 2) / Real.sqrt (1 + 1) ^ 3 ≤ 4 := by
        calc
          (1 + 2 + (x 0 j - X 0 j) ^ 2) / Real.sqrt (1 + 1) ^ 3
              ≤ 4 / Real.sqrt (1 + 1) ^ 3 :=
                div_le_div_of_nonneg_right hnum_le (by positivity)
          _ ≤ 4 / 1 ^ 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
                (pow_le_pow_left₀ (by norm_num) hs_ge 3)
          _ = 4 := by norm_num
      have hpi_ge : (2 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
      calc
        (8 * Real.pi)⁻¹ * ((1 + 2 + (x 0 j - X 0 j) ^ 2) / Real.sqrt (1 + 1) ^ 3)
            ≤ (8 * Real.pi)⁻¹ * 4 := mul_le_mul_of_nonneg_left hdiv_le (by positivity)
        _ ≤ (8 * 2)⁻¹ * 4 := mul_le_mul_of_nonneg_right
              (inv_anti₀ (by norm_num) (by linarith)) (by norm_num)
        _ ≤ 1 := by norm_num
  have heig : Module.End.HasEigenvalue (Matrix.toLin' A) (A (0, 0) (0, 0)) := by
    let v : (Fin 1 × Fin 3) → ℝ := Pi.single (0, 0) 1
    have hv_ne : v ≠ 0 := fun h ↦ by
      have h0 := congr_fun h (0, 0)
      simp [v] at h0
    have hv_eig : Matrix.toLin' A v = A (0, 0) (0, 0) • v := by
      ext i
      rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Finset.univ_unique, Finset.sum_singleton]
      simp only [v, Pi.smul_apply, smul_eq_mul]
      have h0 : (default : Fin 1) = 0 := rfl
      rw [h0]
      rcases i with ⟨m, j⟩
      fin_cases m
      fin_cases j
      · simp [Fin.sum_univ_three, mul_comm]
      · simp [Fin.sum_univ_three, hoff_entry (0, 1) (0, 0) (by decide)]
      · simp [Fin.sum_univ_three, hoff_entry (0, 2) (0, 0) (by decide)]
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr hv_eig, hv_ne⟩
  refine ⟨hν, hoff, hdiag, ⟨A (0, 0) (0, 0), heig⟩, fun μ hμ ↦ ?_⟩
  simpa only [sub_zero, add_zero] using
    gershgorin_real_eigenvalue_bounds hdiag (fun i ↦ (hoff i).le) hμ

end ConcreteWitness

end Papers.arxiv_1806_01560
