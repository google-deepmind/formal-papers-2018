module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John N. Jomo, Frits de Prenter, Mohamed
   Elhaddad, Davide D'Angella, Clemens V. Verhoosel, Stefan Kollmannsberger, Jan S. Kirschke,
   Vera Nübel, Harald van Brummelen, Ernst Rank, "Robust and parallel scalable iterative
   solutions for large-scale finite cell analyses", arXiv:1809.00828,
   https://arxiv.org/abs/1809.00828, DOI: https://doi.org/10.1016/j.finel.2019.01.009. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Cell Linear Elasticity Weak Form and Range Compatibility

Section 2.1 (Eq. (1)) and Section 3.2 Remark 2
of Jomo et al. (`arXiv:1809.00828v2`):

## Main declarations

- **Weak form**: `fcmStrain`, `fcmStrain_def`, `fcmStrain_apply`, `isSymm_fcmStrain`,
  `fcmStrain_add`, `fcmStrain_smul`, `fcmStrain_sum`,
  `inner_applyMatrix_isotropicElasticity_of_isSymm`, `coercive_isotropicElasticity`,
  `fcmLoadEval`, `fcmLoadEval_def`, `fcmLoadVec`, `fcmLoadVec_apply`, `fcmLoadFunctional`,
  `fcmLoadFunctional_apply`, `fcmBilinearEval`, `fcmBilinearEval_def`, `fcmBilinearForm`,
  `fcmBilinearForm_apply`, `fcmStiffnessMatrix`, `fcmStiffnessMatrix_def`,
  `fcmStiffnessMatrix_apply`, `fcmStiffness_mulVec_eq_loadVec_iff`, `isSymm_fcmStiffness`,
  `posSemidef_fcmStiffness`, `posDef_fcmStiffness_of_energy_pos`,
  `exists_posDef_isotropic_fcmStiffness_witness`.
- **Range compatibility (Remark 2)**: `fcmLoadVec_eq_zero_of_exterior`,
  `mem_range_toEuclideanLin_iff_of_isSymm`, `fcmStiffness_mulVec_single_eq_zero_of_exterior`,
  `fcmLoadVec_mem_range_of_ker_orthogonal`, `fcmLoadVec_mem_range_of_zero_energy_vanishes`.

## Source correspondence

- `problemformulation/problemformulation.tex` (`arXiv:1809.00828v2`):
  Section 2.1, Eq. (1) (lines 35–39).
- `preconditioning/preconditioning.tex` (`arXiv:1809.00828v2`):
  Section 3.2, Remark 2 (lines 84–86).
-/

public section
namespace Papers.arxiv_1809_00828
open MeasureTheory
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Finite Cell Method Weak Form for Linear Elasticity -/
section StrainCalculus
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Infinitesimal strain field `ε(u)(x) = 1/2 (∇u(x) + ∇u(x)ᵀ)` of `u` at `x`. -/
noncomputable def fcmStrain (u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.infinitesimalStrain (Matrix.deformationMatrix u x)
/-- Definitional expansion of `fcmStrain`. -/
theorem fcmStrain_def (u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    fcmStrain u x = Matrix.infinitesimalStrain (Matrix.deformationMatrix u x) := by rfl
/-- Entrywise expansion of `fcmStrain`. -/
@[simp, grind =] theorem fcmStrain_apply (u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) (i j : ι) : fcmStrain u x i j =
      (1 / 2 : ℝ) * (Matrix.deformationMatrix u x i j + Matrix.deformationMatrix u x j i) := by
  simp [fcmStrain_def]
/-- Symmetry of `fcmStrain u x`. -/
theorem isSymm_fcmStrain (u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    (fcmStrain u x).IsSymm := Matrix.isSymm_infinitesimalStrain _
/-- Additivity of `fcmStrain` at differentiable points. -/
theorem fcmStrain_add {u v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    fcmStrain (u + v) x = fcmStrain u x + fcmStrain v x := by
  rw [fcmStrain_def, show Matrix.deformationMatrix (u + v) x = Matrix.deformationMatrix u x +
    Matrix.deformationMatrix v x by simp only [Matrix.deformationMatrix_def, fderiv_add hu hv,
    ContinuousLinearMap.toLinearMap_add, map_add], Matrix.infinitesimalStrain_add, fcmStrain_def,
    fcmStrain_def]
/-- Scalar homogeneity of `fcmStrain` at differentiable points. -/
theorem fcmStrain_smul {c : ℝ} {u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {x : EuclideanSpace ℝ ι} (hu : DifferentiableAt ℝ u x) :
    fcmStrain (c • u) x = c • fcmStrain u x := by
  have h : Matrix.deformationMatrix (c • u) x = c • Matrix.deformationMatrix u x := by
    simp only [Matrix.deformationMatrix_def, fderiv_const_smul hu,
      ContinuousLinearMap.toLinearMap_smul, map_smul]
  ext i j; simp only [fcmStrain_apply, h, Matrix.smul_apply, smul_eq_mul]; ring
/-- Linearity of `fcmStrain` over finite linear combinations of differentiable fields. -/
theorem fcmStrain_sum {κ : Type*} (s : Finset κ)
    {Φ : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι}
    (hΦ : ∀ i ∈ s, DifferentiableAt ℝ (Φ i) x) (c : κ → ℝ) :
    fcmStrain (∑ i ∈ s, c i • Φ i) x = ∑ i ∈ s, c i • fcmStrain (Φ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fcmStrain_def, Matrix.deformationMatrix_def]
  | insert a s ha ih =>
    have hsd : DifferentiableAt ℝ (∑ i ∈ s, c i • Φ i) x := by
      convert DifferentiableAt.fun_sum fun i hi ↦
        (hΦ i (Finset.mem_insert_of_mem hi)).const_smul (c i) using 1; ext y; simp
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      fcmStrain_add ((hΦ a (Finset.mem_insert_self a s)).const_smul (c a)) hsd,
      fcmStrain_smul (hΦ a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hΦ i (Finset.mem_insert_of_mem hi)]
end StrainCalculus

section WeakForm
private lemma frob_smul_left {ι : Type*} [Fintype ι] (r : ℝ) (A B : Matrix ι ι ℝ) :
    ⟪r • A, B⟫_ℝ = r * ⟪A, B⟫_ℝ := by rw [Matrix.frobenius_inner_smul_left, RCLike.conj_to_real]
private lemma frob_smul_right {ι : Type*} [Fintype ι] (r : ℝ) (A B : Matrix ι ι ℝ) :
    ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by rw [real_inner_comm, frob_smul_left, real_inner_comm]
private lemma applyMatrix_finsetSum {ι I : Type*} [Fintype ι] (C₀ : Elasticity.FourthOrderTensor ι)
    (s : Finset I) (u : I → ℝ) (M : I → Matrix ι ι ℝ) : Elasticity.applyMatrix C₀
      (∑ j ∈ s, u j • M j) = ∑ j ∈ s, u j • Elasticity.applyMatrix C₀ (M j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Elasticity.applyMatrix_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha,
      Elasticity.applyMatrix_add_right, Elasticity.applyMatrix_smul_right, ih]
private lemma integral_finsetSum_mul {E I : Type*} [MeasurableSpace E] [Fintype I]
    (m : Measure E) (c : I → ℝ) (f : I → E → ℝ) (hf : ∀ i, Integrable (f i) m) :
    ∫ x, (∑ i : I, c i * f i x) ∂m = ∑ i : I, c i * ∫ x, f i x ∂m := by
  rw [integral_finsetSum _ fun i _ ↦ (hf i).const_mul (c i)]
  exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
private lemma integral_finsetSum₂_mul {E I : Type*} [MeasurableSpace E] [Fintype I]
    (m : Measure E) (c : I → I → ℝ) (f : I → I → E → ℝ) (hf : ∀ i j, Integrable (f i j) m) :
    ∫ x, (∑ i : I, ∑ j : I, c i j * f i j x) ∂m = ∑ i : I, ∑ j : I, c i j * ∫ x, f i j x ∂m := by
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (hf i j).const_mul (c i j)]
  exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum_mul m (c i) (f i) (hf i)
/-- Walpole-projector energy identity for `Elasticity.isotropicElasticity κ μ` on symmetric `M`.
-/
theorem inner_applyMatrix_isotropicElasticity_of_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (κ μ : ℝ) {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    ⟪M, Elasticity.applyMatrix (Elasticity.isotropicElasticity κ μ) M⟫_ℝ =
      ((Fintype.card ι : ℝ) * κ) * ((Fintype.card ι : ℝ)⁻¹ * M.trace ^ 2) +
        (2 * μ) * ‖Elasticity.deviatoric M‖ ^ 2 := by
  rw [Elasticity.isotropicElasticity_def, Elasticity.applyMatrix_isotropicTensor_of_isSymm _ _ hM,
    inner_add_right, frob_smul_right, frob_smul_right, show ⟪M, (1 : Matrix ι ι ℝ)⟫_ℝ = M.trace by
    rw [real_inner_comm, Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [Ne.symm h])
        (fun h ↦ (h (Finset.mem_univ i)).elim)]; simp,
    Elasticity.frobenius_inner_deviatoric_right, real_inner_self_eq_norm_sq]; ring
/-- Coercivity of `Elasticity.isotropicElasticity κ μ` (`0 < κ`, `0 < μ`, `Nonempty ι`). -/
theorem coercive_isotropicElasticity {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {κ μ : ℝ} (hκ : 0 < κ) (hμ : 0 < μ) {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    0 < min ((Fintype.card ι : ℝ) * κ) (2 * μ) ∧ min ((Fintype.card ι : ℝ) * κ) (2 * μ) *
      ‖M‖ ^ 2 ≤ ⟪M, Elasticity.applyMatrix (Elasticity.isotropicElasticity κ μ) M⟫_ℝ := by
  refine ⟨lt_min (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hκ) (mul_pos two_pos hμ), ?_⟩
  rw [inner_applyMatrix_isotropicElasticity_of_isSymm κ μ hM,
    Elasticity.frobenius_norm_sq_eq_trace_add_deviatoric, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))

section LoadEvalDefs
variable {ι I : Type*} [Fintype ι] (μΩ μN μD : Measure (EuclideanSpace ℝ ι))
  (α : EuclideanSpace ℝ ι → ℝ) (β : ℝ)
  (b_body f_trac g_dir : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
/-- Pointwise evaluation of the FCM linear load functional (Section 2.1, Eq. (1)). -/
noncomputable def fcmLoadEval (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) : ℝ :=
  (∫ x, α x * ⟪v x, b_body x⟫_ℝ ∂μΩ) + (∫ x, ⟪v x, f_trac x⟫_ℝ ∂μN) +
    ∫ x, β * ⟪v x, g_dir x⟫_ℝ ∂μD
/-- Definitional expansion of `fcmLoadEval`. -/
theorem fcmLoadEval_def (v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    fcmLoadEval μΩ μN μD α β b_body f_trac g_dir v = (∫ x, α x * ⟪v x, b_body x⟫_ℝ ∂μΩ) +
      (∫ x, ⟪v x, f_trac x⟫_ℝ ∂μN) + ∫ x, β * ⟪v x, g_dir x⟫_ℝ ∂μD := by rfl
/-- The **FCM load vector** `b_i = L(Φ_i)`. -/
noncomputable def fcmLoadVec (Φ : I → (EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)) (i : I) : ℝ :=
  fcmLoadEval μΩ μN μD α β b_body f_trac g_dir (Φ i)
/-- Entry formula `b_i = L(Φ_i)`. -/
@[simp, grind =] theorem fcmLoadVec_apply (Φ : I → (EuclideanSpace ℝ ι → EuclideanSpace ℝ ι))
    (i : I) : fcmLoadVec μΩ μN μD α β b_body f_trac g_dir Φ i =
      fcmLoadEval μΩ μN μD α β b_body f_trac g_dir (Φ i) := by rfl
private lemma fcmLoadEval_expansion [Fintype I]
    (Φ : I → (EuclideanSpace ℝ ι → EuclideanSpace ℝ ι))
    (hΦ_b : ∀ i, Integrable (fun x ↦ α x * ⟪Φ i x, b_body x⟫_ℝ) μΩ)
    (hΦ_t : ∀ i, Integrable (fun x ↦ ⟪Φ i x, f_trac x⟫_ℝ) μN)
    (hΦ_d : ∀ i, Integrable (fun x ↦ β * ⟪Φ i x, g_dir x⟫_ℝ) μD) (v : I → ℝ) :
    fcmLoadEval μΩ μN μD α β b_body f_trac g_dir (∑ i, v i • Φ i) =
      ∑ i : I, v i * fcmLoadEval μΩ μN μD α β b_body f_trac g_dir (Φ i) := by
  have hs : ∀ (m : Measure (EuclideanSpace ℝ ι)) (c : EuclideanSpace ℝ ι → ℝ)
      (h : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι),
      (∀ i, Integrable (fun x ↦ c x * ⟪Φ i x, h x⟫_ℝ) m) →
      ∫ x, c x * ⟪(∑ i, v i • Φ i) x, h x⟫_ℝ ∂m = ∑ i : I, v i * ∫ x, c x * ⟪Φ i x, h x⟫_ℝ ∂m :=
    fun m c h hi ↦ by
      simp_rw [show ∀ x, c x * ⟪(∑ i, v i • Φ i) x, h x⟫_ℝ =
        ∑ i : I, v i * (c x * ⟪Φ i x, h x⟫_ℝ) from fun x ↦ by
        simp only [Finset.sum_apply, Pi.smul_apply, sum_inner, real_inner_smul_left, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      exact integral_finsetSum_mul m v _ hi
  have hb := hs μΩ α b_body hΦ_b; have hg := hs μD (fun _ ↦ β) g_dir hΦ_d
  have hf : ∫ x, ⟪(∑ i, v i • Φ i) x, f_trac x⟫_ℝ ∂μN =
      ∑ i : I, v i * ∫ x, ⟪Φ i x, f_trac x⟫_ℝ ∂μN := by
    simpa only [one_mul] using hs μN (fun _ ↦ 1) f_trac (by simpa only [one_mul] using hΦ_t)
  rw [fcmLoadEval_def, hb, hf, hg, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [fcmLoadEval_def]; ring
section LoadFunctional
variable [Fintype I] (Φ : I → (EuclideanSpace ℝ ι → EuclideanSpace ℝ ι))
  (hΦ_body : ∀ i, Integrable (fun x ↦ α x * ⟪Φ i x, b_body x⟫_ℝ) μΩ)
  (hΦ_trac : ∀ i, Integrable (fun x ↦ ⟪Φ i x, f_trac x⟫_ℝ) μN)
  (hΦ_dirLoad : ∀ i, Integrable (fun x ↦ β * ⟪Φ i x, g_dir x⟫_ℝ) μD)
/-- The discrete FCM **linear load functional** `L(v)` on coefficient vectors `I → ℝ`. -/
noncomputable def fcmLoadFunctional : (I → ℝ) →ₗ[ℝ] ℝ :=
  { toFun := fun v ↦ fcmLoadEval μΩ μN μD α β b_body f_trac g_dir (∑ i, v i • Φ i)
    map_add' := fun _ _ ↦ by simp only [fcmLoadEval_expansion μΩ μN μD α β b_body f_trac g_dir Φ
      hΦ_body hΦ_trac hΦ_dirLoad, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    map_smul' := fun _ _ ↦ by simp only [fcmLoadEval_expansion μΩ μN μD α β b_body f_trac g_dir Φ
      hΦ_body hΦ_trac hΦ_dirLoad, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum,
      RingHom.id_apply] }
/-- Evaluation formula for `fcmLoadFunctional`. -/
@[simp, grind =] theorem fcmLoadFunctional_apply (v : I → ℝ) :
    fcmLoadFunctional μΩ μN μD α β b_body f_trac g_dir Φ hΦ_body hΦ_trac hΦ_dirLoad v =
      fcmLoadEval μΩ μN μD α β b_body f_trac g_dir (∑ i, v i • Φ i) := by rfl
end LoadFunctional
end LoadEvalDefs

section BilinearAndStiffness
variable {ι I : Type*} [Fintype ι] [DecidableEq ι]
  (μΩ μD : Measure (EuclideanSpace ℝ ι)) (α : EuclideanSpace ℝ ι → ℝ) (β : ℝ)
  (C : EuclideanSpace ℝ ι → Elasticity.FourthOrderTensor ι)
/-- Pointwise evaluation of the FCM bilinear form (Section 2.1, Eq. (1)). -/
noncomputable def fcmBilinearEval (v u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) : ℝ :=
  (∫ x, α x * ⟪fcmStrain v x, Elasticity.applyMatrix (C x) (fcmStrain u x)⟫_ℝ ∂μΩ) +
    ∫ x, β * ⟪v x, u x⟫_ℝ ∂μD
/-- Definitional expansion of `fcmBilinearEval`. -/
theorem fcmBilinearEval_def (v u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    fcmBilinearEval μΩ μD α β C v u = (∫ x, α x * ⟪fcmStrain v x,
      Elasticity.applyMatrix (C x) (fcmStrain u x)⟫_ℝ ∂μΩ) + ∫ x, β * ⟪v x, u x⟫_ℝ ∂μD := by rfl
private lemma strain_quad_pt [Fintype I]
    (Φ : I → (EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)) {x : EuclideanSpace ℝ ι}
    (hΦ_diff : ∀ i, DifferentiableAt ℝ (Φ i) x) (v u : I → ℝ) :
    α x * ⟪fcmStrain (∑ i, v i • Φ i) x,
      Elasticity.applyMatrix (C x) (fcmStrain (∑ j, u j • Φ j) x)⟫_ℝ = ∑ i : I, ∑ j : I,
      (v i * u j) *
        (α x * ⟪fcmStrain (Φ i) x, Elasticity.applyMatrix (C x) (fcmStrain (Φ j) x)⟫_ℝ) := by
  rw [fcmStrain_sum Finset.univ (fun i _ ↦ hΦ_diff i), fcmStrain_sum Finset.univ
    (fun j _ ↦ hΦ_diff j), applyMatrix_finsetSum, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [frob_smul_left, inner_sum, Finset.mul_sum,
    Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [frob_smul_right]; ring
private lemma fcmBilinearEval_expansion [Fintype I]
    (Φ : I → (EuclideanSpace ℝ ι → EuclideanSpace ℝ ι))
    (hΦ_diff : ∀ i, ∀ᵐ x ∂μΩ, DifferentiableAt ℝ (Φ i) x)
    (hΦ_vol : ∀ i j, Integrable (fun x ↦
      α x * ⟪fcmStrain (Φ i) x, Elasticity.applyMatrix (C x) (fcmStrain (Φ j) x)⟫_ℝ) μΩ)
    (hΦ_dir : ∀ i j, Integrable (fun x ↦ β * ⟪Φ i x, Φ j x⟫_ℝ) μD) (v u : I → ℝ) :
    fcmBilinearEval μΩ μD α β C (∑ i, v i • Φ i) (∑ j, u j • Φ j) =
      ∑ i : I, ∑ j : I, (v i * u j) * fcmBilinearEval μΩ μD α β C (Φ i) (Φ j) := by
  have hvol := integral_finsetSum₂_mul μΩ (fun i j ↦ v i * u j) _ hΦ_vol
  have hdir := integral_finsetSum₂_mul μD (fun i j ↦ v i * u j) _ hΦ_dir
  have hvol_eq : (∫ x, α x * ⟪fcmStrain (∑ i, v i • Φ i) x,
      Elasticity.applyMatrix (C x) (fcmStrain (∑ j, u j • Φ j) x)⟫_ℝ ∂μΩ) =
      ∫ x, (∑ i : I, ∑ j : I, (v i * u j) *
        (α x * ⟪fcmStrain (Φ i) x, Elasticity.applyMatrix (C x) (fcmStrain (Φ j) x)⟫_ℝ)) ∂μΩ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr hΦ_diff] with x hx
    exact strain_quad_pt α C Φ hx v u
  rw [← hvol_eq] at hvol
  simp_rw [← show ∀ x, β * ⟪(∑ i, v i • Φ i) x, (∑ j, u j • Φ j) x⟫_ℝ =
    ∑ i : I, ∑ j : I, (v i * u j) * (β * ⟪Φ i x, Φ j x⟫_ℝ) from fun x ↦ by
    simp only [Finset.sum_apply, Pi.smul_apply]; rw [sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [real_inner_smul_left, inner_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_smul_right]; ring] at hdir
  rw [fcmBilinearEval_def, hvol, hdir, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [fcmBilinearEval_def]; ring

section StiffnessForm
private lemma sum_single_basis [Fintype I] [DecidableEq I] (v : I → ℝ) :
    (∑ i : I, v i • (fun j : I ↦ (Pi.single i (1 : ℝ) : I → ℝ) j)) = v := by
  ext j; rw [Finset.sum_apply, Finset.sum_eq_single j (fun _ _ h ↦ by
    simp [Pi.single_eq_of_ne h.symm]) (fun h ↦ (h (Finset.mem_univ j)).elim)]; simp
variable [Fintype I] (Φ : I → (EuclideanSpace ℝ ι → EuclideanSpace ℝ ι))
  (hΦ_diff : ∀ i, ∀ᵐ x ∂μΩ, DifferentiableAt ℝ (Φ i) x)
  (hΦ_vol : ∀ i j, Integrable (fun x ↦
    α x * ⟪fcmStrain (Φ i) x, Elasticity.applyMatrix (C x) (fcmStrain (Φ j) x)⟫_ℝ) μΩ)
  (hΦ_dir : ∀ i j, Integrable (fun x ↦ β * ⟪Φ i x, Φ j x⟫_ℝ) μD)
/-- The discrete FCM **bilinear form** `a(v, u)` on coefficient vectors `I → ℝ`. -/
noncomputable def fcmBilinearForm : (I → ℝ) →ₗ[ℝ] (I → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v u ↦ fcmBilinearEval μΩ μD α β C (∑ i, v i • Φ i) (∑ j, u j • Φ j))
    (fun _ _ _ ↦ by simp only [fcmBilinearEval_expansion μΩ μD α β C Φ hΦ_diff hΦ_vol hΦ_dir,
      Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [fcmBilinearEval_expansion μΩ μD α β C Φ hΦ_diff hΦ_vol hΦ_dir,
      Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun _ _ _ ↦ by simp only [fcmBilinearEval_expansion μΩ μD α β C Φ hΦ_diff hΦ_vol hΦ_dir,
      Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [fcmBilinearEval_expansion μΩ μD α β C Φ hΦ_diff hΦ_vol hΦ_dir,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring)
/-- Evaluation formula for `fcmBilinearForm`. -/
@[simp, grind =] theorem fcmBilinearForm_apply (v u : I → ℝ) :
    fcmBilinearForm μΩ μD α β C Φ hΦ_diff hΦ_vol hΦ_dir v u =
      fcmBilinearEval μΩ μD α β C (∑ i, v i • Φ i) (∑ j, u j • Φ j) := by
  simp [fcmBilinearForm, LinearMap.mk₂_apply]
variable [DecidableEq I]
/-- Galerkin **FCM stiffness matrix** `A_{ij} = a(Φ_i, Φ_j)` via `Matrix.galerkinStiffness`. -/
noncomputable def fcmStiffnessMatrix : Matrix I I ℝ :=
  Matrix.galerkinStiffness (fcmBilinearForm μΩ μD α β C Φ hΦ_diff hΦ_vol hΦ_dir).flip
    (fun i ↦ Pi.single i (1 : ℝ))
/-- Definitional expansion of `fcmStiffnessMatrix`. -/
theorem fcmStiffnessMatrix_def : fcmStiffnessMatrix μΩ μD α β C Φ hΦ_diff hΦ_vol hΦ_dir =
    Matrix.galerkinStiffness (fcmBilinearForm μΩ μD α β C Φ hΦ_diff hΦ_vol hΦ_dir).flip
      (fun i ↦ Pi.single i (1 : ℝ)) := by rfl
/-- Entry formula `A_{ij} = a(Φ_i, Φ_j)` for `fcmStiffnessMatrix`. -/
@[simp, grind =] theorem fcmStiffnessMatrix_apply (i j : I) :
    fcmStiffnessMatrix μΩ μD α β C Φ hΦ_diff hΦ_vol hΦ_dir i j =
      fcmBilinearEval μΩ μD α β C (Φ i) (Φ j) := by
  simp [fcmStiffnessMatrix_def, Matrix.galerkinStiffness_apply]
/-- Equivalence between `A *ᵥ u = b` and `∀ v, a(v, u) = L(v)` (Section 2.1, Eq. (1)). -/
theorem fcmStiffness_mulVec_eq_loadVec_iff (μN : Measure (EuclideanSpace ℝ ι))
    (b_body f_trac g_dir : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hΦ_body : ∀ i, Integrable (fun x ↦ α x * ⟪Φ i x, b_body x⟫_ℝ) μΩ)
    (hΦ_trac : ∀ i, Integrable (fun x ↦ ⟪Φ i x, f_trac x⟫_ℝ) μN)
    (hΦ_dirLoad : ∀ i, Integrable (fun x ↦ β * ⟪Φ i x, g_dir x⟫_ℝ) μD) (u : I → ℝ) :
    fcmStiffnessMatrix μΩ μD α β C Φ hΦ_diff hΦ_vol hΦ_dir *ᵥ u =
        fcmLoadVec μΩ μN μD α β b_body f_trac g_dir Φ ↔
      ∀ v : I → ℝ, fcmBilinearForm μΩ μD α β C Φ hΦ_diff hΦ_vol hΦ_dir v u =
        fcmLoadFunctional μΩ μN μD α β b_body f_trac g_dir Φ hΦ_body hΦ_trac hΦ_dirLoad v := by
  let a := fcmBilinearForm μΩ μD α β C Φ hΦ_diff hΦ_vol hΦ_dir
  let L := fcmLoadFunctional μΩ μN μD α β b_body f_trac g_dir Φ hΦ_body hΦ_trac hΦ_dirLoad
  have hm : ∀ i : I, (fcmStiffnessMatrix μΩ μD α β C Φ hΦ_diff hΦ_vol hΦ_dir *ᵥ u) i =
      a (Pi.single i 1) u := fun i ↦ by
    rw [fcmStiffnessMatrix_def, Matrix.mulVec_galerkinStiffness_apply, sum_single_basis u]; rfl
  have hL : ∀ i : I, fcmLoadVec μΩ μN μD α β b_body f_trac g_dir Φ i = L (Pi.single i 1) :=
    fun i ↦ by simp [L]
  constructor
  · intro h v; calc a v u = a (∑ i : I, v i • Pi.single i (1 : ℝ)) u := by rw [sum_single_basis v]
      _ = ∑ i : I, v i * L (Pi.single i 1) := by
          simp only [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, map_smul, smul_eq_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [← hm i, ← hL i, congr_fun h i]
      _ = L v := by
          conv_rhs => rw [← sum_single_basis v]; simp only [map_sum, map_smul, smul_eq_mul]
  · intro h; ext i; rw [hm i, hL i]; exact h (Pi.single i 1)
/-- Symmetry of `fcmStiffnessMatrix` when `C x` has major symmetry everywhere. -/
theorem isSymm_fcmStiffness (hC_maj : ∀ x, Elasticity.HasMajorSymm (C x)) :
    (fcmStiffnessMatrix μΩ μD α β C Φ hΦ_diff hΦ_vol hΦ_dir).IsSymm := by
  refine Matrix.isSymm_galerkinStiffness _ fun u v ↦ ?_
  simp only [LinearMap.flip_apply, fcmBilinearForm_apply, fcmBilinearEval_def]; congr 1
  · exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp
      rw [Elasticity.frobenius_inner_applyMatrix_of_hasMajorSymm (hC_maj x), real_inner_comm])
  · exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp; rw [real_inner_comm])
/-- Positive semidefiniteness of `fcmStiffnessMatrix` (`α ≥ 0`, `β ≥ 0`, major symm & PSD `C`).
-/
theorem posSemidef_fcmStiffness (hα : ∀ x, 0 ≤ α x) (hβ : 0 ≤ β)
    (hC_maj : ∀ x, Elasticity.HasMajorSymm (C x))
    (hC_psd : ∀ x (M : Matrix ι ι ℝ), M.IsSymm → 0 ≤ ⟪M, Elasticity.applyMatrix (C x) M⟫_ℝ) :
    (fcmStiffnessMatrix μΩ μD α β C Φ hΦ_diff hΦ_vol hΦ_dir).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_fcmStiffness μΩ μD α β C Φ hΦ_diff hΦ_vol hΦ_dir hC_maj)) fun c ↦ ?_
  rw [star_trivial, fcmStiffnessMatrix_def, Matrix.dotProduct_mulVec_galerkinStiffness,
    sum_single_basis c]
  simp only [LinearMap.flip_apply, fcmBilinearForm_apply, fcmBilinearEval_def]
  exact add_nonneg (integral_nonneg fun x ↦ mul_nonneg (hα x) (hC_psd x _ (isSymm_fcmStrain _ x)))
    (integral_nonneg fun _ ↦ mul_nonneg hβ real_inner_self_nonneg)
/-- Positive definiteness of `fcmStiffnessMatrix` under coercivity and discrete energy positivity.
-/
theorem posDef_fcmStiffness_of_energy_pos (hli : LinearIndependent ℝ Φ)
    (hΦ_s : ∀ i j, Integrable (fun x ↦ ⟪fcmStrain (Φ i) x, fcmStrain (Φ j) x⟫_ℝ) μΩ)
    {α_min c_E : ℝ} (hα_min : 0 < α_min) (hα_ge : ∀ x, α_min ≤ α x) (hcE : 0 < c_E)
    (hC_maj : ∀ x, Elasticity.HasMajorSymm (C x))
    (hC_coer : ∀ x (M : Matrix ι ι ℝ), M.IsSymm →
      c_E * ‖M‖ ^ 2 ≤ ⟪M, Elasticity.applyMatrix (C x) M⟫_ℝ) (hβ : 0 ≤ β)
    (hen : ∀ u ∈ Submodule.span ℝ (Set.range Φ), u ≠ 0 →
      0 < (∫ x, ‖fcmStrain u x‖ ^ 2 ∂μΩ) + ∫ x, β * ‖u x‖ ^ 2 ∂μD) :
    (fcmStiffnessMatrix μΩ μD α β C Φ hΦ_diff hΦ_vol hΦ_dir).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_fcmStiffness μΩ μD α β C Φ hΦ_diff hΦ_vol hΦ_dir hC_maj)) fun c hc ↦ ?_
  rw [star_trivial, fcmStiffnessMatrix_def, Matrix.dotProduct_mulVec_galerkinStiffness,
    sum_single_basis c]
  simp only [LinearMap.flip_apply, fcmBilinearForm_apply, fcmBilinearEval_def]
  let u := ∑ i : I, c i • Φ i
  have hdiff_all := ae_all_iff.mpr hΦ_diff
  have hu_int : Integrable (fun x ↦ (α_min * c_E) * ‖fcmStrain u x‖ ^ 2) μΩ := by
    have hsum_int : Integrable (fun x ↦ (α_min * c_E) * ∑ i : I, ∑ j : I,
        (c i * c j) * ⟪fcmStrain (Φ i) x, fcmStrain (Φ j) x⟫_ℝ) μΩ :=
      (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        (hΦ_s i j).const_mul (c i * c j)).const_mul _
    refine hsum_int.congr ?_
    filter_upwards [hdiff_all] with x hx
    rw [← real_inner_self_eq_norm_sq, fcmStrain_sum Finset.univ (fun i _ ↦ hx i),
      sum_inner]
    congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [frob_smul_left, inner_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [frob_smul_right]; ring
  have hvol_int : Integrable (fun x ↦
      α x * ⟪fcmStrain u x, Elasticity.applyMatrix (C x) (fcmStrain u x)⟫_ℝ) μΩ := by
    have hvol_sum : Integrable (fun x ↦ ∑ i : I, ∑ j : I, (c i * c j) *
        (α x * ⟪fcmStrain (Φ i) x, Elasticity.applyMatrix (C x) (fcmStrain (Φ j) x)⟫_ℝ)) μΩ :=
      integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
        (hΦ_vol i j).const_mul (c i * c j)
    refine hvol_sum.congr ?_
    filter_upwards [hdiff_all] with x hx
    exact (strain_quad_pt α C Φ hx c c).symm
  have hmono : (α_min * c_E) * ∫ x, ‖fcmStrain u x‖ ^ 2 ∂μΩ ≤
      ∫ x, α x * ⟪fcmStrain u x, Elasticity.applyMatrix (C x) (fcmStrain u x)⟫_ℝ ∂μΩ := by
    rw [← integral_const_mul]; refine integral_mono hu_int hvol_int fun x ↦ ?_
    exact (mul_le_mul_of_nonneg_left (hC_coer x _ (isSymm_fcmStrain u x)) hα_min.le).trans'
      (by rw [mul_assoc]) |>.trans (mul_le_mul_of_nonneg_right (hα_ge x)
        ((mul_nonneg hcE.le (sq_nonneg _)).trans (hC_coer x _ (isSymm_fcmStrain u x))))
  have hlow : min (α_min * c_E) 1 * ((∫ x, ‖fcmStrain u x‖ ^ 2 ∂μΩ) + ∫ x, β * ‖u x‖ ^ 2 ∂μD) ≤
      (∫ x, α x * ⟪fcmStrain u x, Elasticity.applyMatrix (C x) (fcmStrain u x)⟫_ℝ ∂μΩ) +
        ∫ x, β * ‖u x‖ ^ 2 ∂μD := by
    rw [mul_add]; exact add_le_add ((mul_le_mul_of_nonneg_right (min_le_left _ _)
      (integral_nonneg fun _ ↦ sq_nonneg _)).trans hmono) (mul_le_of_le_one_left
        (integral_nonneg fun _ ↦ mul_nonneg hβ (sq_nonneg _)) (min_le_right _ _))
  rw [show (∫ x, β * ⟪u x, u x⟫_ℝ ∂μD) = ∫ x, β * ‖u x‖ ^ 2 ∂μD from
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp; rw [real_inner_self_eq_norm_sq])]
  exact lt_of_lt_of_le (mul_pos (lt_min (mul_pos hα_min hcE) one_pos) (hen u
    (Submodule.sum_mem _ fun _ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    fun h0 ↦ hc (funext fun i ↦ Fintype.linearIndependent_iff.mp hli c h0 i))) hlow
end StiffnessForm
end BilinearAndStiffness

/-- Concrete 2D isotropic elasticity non-vacuity witness on cut domain
`[0, 1/2] × [0, 1] ⊂ [0, 1]^2` with nonzero Dirichlet penalty on `{0} × [0, 1]`. -/
theorem exists_posDef_isotropic_fcmStiffness_witness {κ μ α₀ β₀ : ℝ} (hκ : 0 < κ) (hμ : 0 < μ)
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) :
    let Ω_cut : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ x 1 ∈ Set.Icc (0 : ℝ) 1}
    let μΩ : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict Ω_cut
    let μD : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun y ↦ !₂[(0 : ℝ), y])
    let Φ : Fin 2 → (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
      fun i x ↦ (x i) • EuclideanSpace.single i (1 : ℝ)
    let C : EuclideanSpace ℝ (Fin 2) → Elasticity.FourthOrderTensor (Fin 2) :=
      fun _ ↦ Elasticity.isotropicElasticity κ μ
    ∃ (hΦ_diff : ∀ i, ∀ᵐ x ∂μΩ, DifferentiableAt ℝ (Φ i) x)
      (hΦ_vol : ∀ i j, Integrable (fun x ↦
        α₀ * ⟪fcmStrain (Φ i) x, Elasticity.applyMatrix (C x) (fcmStrain (Φ j) x)⟫_ℝ) μΩ)
      (hΦ_dir : ∀ i j, Integrable (fun x ↦ β₀ * ⟪Φ i x, Φ j x⟫_ℝ) μD),
      (fcmStiffnessMatrix μΩ μD (fun _ ↦ α₀) β₀ C Φ hΦ_diff hΦ_vol hΦ_dir).PosDef := by
  intro Ω_cut μΩ μD Φ C
  have hΦ_diff_all : ∀ i : Fin 2, Differentiable ℝ (Φ i) := fun i ↦
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i).differentiable).smul_const _
  have hΦ_diff : ∀ i : Fin 2, ∀ᵐ x ∂μΩ, DifferentiableAt ℝ (Φ i) x := fun i ↦
    Filter.Eventually.of_forall fun x ↦ hΦ_diff_all i x
  have hstrain : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)),
      fcmStrain (Φ i) x = Matrix.of fun r s ↦ if r = i ∧ s = i then 1 else 0 := fun i x ↦ by
    let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun r s ↦ if r = i ∧ s = i then 1 else 0
    have hf : Matrix.deformationMatrix (Φ i) x = E := by
      rw [show Φ i = fun y ↦ E.toEuclideanLin y + 0 by
        ext y r; fin_cases i <;> fin_cases r <;> simp [Φ, E, Matrix.toLpLin_apply, Matrix.mulVec,
          dotProduct]]; exact Matrix.deformationMatrix_affine E 0 x
    ext r s; rw [fcmStrain_apply, hf]
    fin_cases r <;> fin_cases s <;> fin_cases i <;> simp [E] <;> norm_num
  have hvol_Ω : μΩ Set.univ = 1 / 2 := by
    rw [Measure.restrict_apply_univ, show Ω_cut = (WithLp.ofLp) ⁻¹'
        (Set.univ.pi fun k : Fin 2 ↦ if k = 0 then Set.Icc (0 : ℝ) (1 / 2) else Set.Icc 0 1) by
        ext x; simp only [Ω_cut, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
          forall_true_left, Fin.forall_fin_two, Fin.isValue, ↓reduceIte, one_ne_zero],
      (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
        (MeasurableSet.univ_pi fun k ↦ by split_ifs <;> exact measurableSet_Icc).nullMeasurableSet,
      MeasureTheory.volume_pi, Measure.pi_pi, Fin.prod_univ_two]
    simp [Real.volume_Icc]
  have hfin : IsFiniteMeasure μΩ :=
    ⟨by rw [hvol_Ω]; exact ENNReal.div_lt_top ENNReal.one_ne_top two_ne_zero⟩
  have hΦ_vol : ∀ i j, Integrable (fun x ↦ α₀ * ⟪fcmStrain (Φ i) x, Elasticity.applyMatrix (C x)
      (fcmStrain (Φ j) x)⟫_ℝ) μΩ := fun i j ↦ by
    dsimp [C]; simp_rw [hstrain]; exact integrable_const _
  have hΦ_s : ∀ i j, Integrable (fun x ↦ ⟪fcmStrain (Φ i) x, fcmStrain (Φ j) x⟫_ℝ) μΩ :=
    fun i j ↦ by simp_rw [hstrain]; exact integrable_const _
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun y ↦ !₂[(0 : ℝ), y]
  have hγ_cont : Continuous γ := Continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ))
    (continuous_pi fun k ↦ by fin_cases k <;> [exact continuous_const; exact continuous_id])
  have hγ_meas : Measurable γ := hγ_cont.measurable
  have hΦ_dir : ∀ i j, Integrable (fun x ↦ β₀ * ⟪Φ i x, Φ j x⟫_ℝ) μD := fun i j ↦ by
    dsimp only [μD]
    have hcont : Continuous (fun x ↦ β₀ * ⟪Φ i x, Φ j x⟫_ℝ) :=
      continuous_const.mul ((hΦ_diff_all i).continuous.inner (hΦ_diff_all j).continuous)
    rw [integrable_map_measure hcont.aestronglyMeasurable hγ_meas.aemeasurable]
    exact ((hcont.comp hγ_cont).continuousOn).integrableOn_Icc
  have hli : LinearIndependent ℝ Φ := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have he := congr_fun (congrArg WithLp.ofLp (congr_fun hc (EuclideanSpace.single i (1 : ℝ)))) i
    fin_cases i <;> simpa [Φ, Fin.sum_univ_two, PiLp.single_apply] using he
  have h_korn : ∀ u ∈ Submodule.span ℝ (Set.range Φ), u ≠ 0 →
      0 < (∫ x, ‖fcmStrain u x‖ ^ 2 ∂μΩ) + ∫ x, β₀ * ‖u x‖ ^ 2 ∂μD := by
    intro u hu hu_ne
    rw [Submodule.mem_span_range_iff_exists_fun] at hu; obtain ⟨c, rfl⟩ := hu
    obtain ⟨k, hk⟩ := Function.ne_iff.mp (fun h0 ↦ hu_ne (by rw [h0]; simp) : c ≠ 0)
    have hc : ∀ x, ‖fcmStrain (∑ i : Fin 2, c i • Φ i) x‖ ^ 2 = c 0 ^ 2 + c 1 ^ 2 := fun x ↦ by
      rw [fcmStrain_sum Finset.univ (fun i _ ↦ hΦ_diff_all i x), ← real_inner_self_eq_norm_sq,
        Matrix.frobenius_real_inner_eq_sum_mul]; simp_rw [hstrain]; simp [Fin.sum_univ_two]; ring
    have hvol_pos : 0 < ∫ x, ‖fcmStrain (∑ i : Fin 2, c i • Φ i) x‖ ^ 2 ∂μΩ := by
      simp_rw [hc, integral_const, smul_eq_mul, Measure.real_def, hvol_Ω]
      have hpos_sum : 0 < c 0 ^ 2 + c 1 ^ 2 := by
        fin_cases k <;> [exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hk) (sq_nonneg _);
          exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hk)]
      exact mul_pos (by norm_num) hpos_sum
    have hdir_nonneg : 0 ≤ ∫ x, β₀ * ‖(∑ i : Fin 2, c i • Φ i) x‖ ^ 2 ∂μD :=
      integral_nonneg fun _ ↦ mul_nonneg hβ₀.le (sq_nonneg _)
    exact add_pos_of_pos_of_nonneg hvol_pos hdir_nonneg
  exact ⟨hΦ_diff, hΦ_vol, hΦ_dir,
    posDef_fcmStiffness_of_energy_pos μΩ μD (fun _ ↦ α₀) β₀ C Φ hΦ_diff hΦ_vol hΦ_dir hli hΦ_s
      hα₀ (fun _ ↦ le_rfl) (coercive_isotropicElasticity hκ hμ Matrix.isSymm_zero).1
      (fun _ ↦ by dsimp [C]; rw [Elasticity.isotropicElasticity_def]
                  exact Elasticity.hasMajorSymm_isotropicTensor _ _)
      (fun _ _ hM ↦ (coercive_isotropicElasticity hκ hμ hM).2) hβ₀.le h_korn⟩
end WeakForm

/-! ### 2. Range Compatibility at `α = 0` (Remark 2) -/
section RangeCompatibility
/-- **Exterior-DOF load vanishing (Remark 2)**: if `α = 0` outside `Ω_phys`, `μN (Ω_physᶜ) = 0`,
`μD (Ω_physᶜ) = 0`, and `Φ k = 0` on `Ω_phys`, then `fcmLoadVec ... k = 0`. -/
theorem fcmLoadVec_eq_zero_of_exterior {ι I : Type*} [Fintype ι]
    (μΩ μN μD : Measure (EuclideanSpace ℝ ι)) (α : EuclideanSpace ℝ ι → ℝ) (β : ℝ)
    (b_body f_trac g_dir : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (Φ : I → (EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)) (Ω_phys : Set (EuclideanSpace ℝ ι))
    (hα_out : ∀ x ∉ Ω_phys, α x = 0) (hμN : μN Ω_physᶜ = 0) (hμD : μD Ω_physᶜ = 0)
    (k : I) (hΦk : ∀ x ∈ Ω_phys, Φ k x = 0) :
    fcmLoadVec μΩ μN μD α β b_body f_trac g_dir Φ k = 0 := by
  rw [fcmLoadVec_apply, fcmLoadEval_def, integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦
    by by_cases hx : x ∈ Ω_phys <;> simp [hx, hΦk, hα_out]),
    integral_eq_zero_of_ae (by filter_upwards [ae_iff.mpr hμN] with x hx; simp [hΦk x hx]),
    integral_eq_zero_of_ae (by filter_upwards [ae_iff.mpr hμD] with x hx; simp [hΦk x hx]),
    add_zero, add_zero]
/-- Fredholm range characterization for real symmetric matrices. -/
theorem mem_range_toEuclideanLin_iff_of_isSymm {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.IsSymm) (b : EuclideanSpace ℝ I) :
    b ∈ LinearMap.range A.toEuclideanLin ↔
      ∀ z : EuclideanSpace ℝ I, A.toEuclideanLin z = 0 → ⟪z, b⟫_ℝ = 0 := by
  have hadj : LinearMap.adjoint A.toEuclideanLin = A.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, (Matrix.isHermitian_iff_isSymm.mpr hA).eq]
  constructor
  · rintro ⟨x, rfl⟩ z hz; rw [← LinearMap.adjoint_inner_left, hadj, hz, inner_zero_left]
  · intro hb; have hk : (LinearMap.ker A.toEuclideanLin)ᗮ = LinearMap.range A.toEuclideanLin := by
      rw [LinearMap.orthogonal_ker, hadj]
    exact hk ▸ fun z hz ↦ hb z hz
section RangeStiffness
variable {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
  (μΩ μD : Measure (EuclideanSpace ℝ ι)) (α : EuclideanSpace ℝ ι → ℝ) (β : ℝ)
  (C : EuclideanSpace ℝ ι → Elasticity.FourthOrderTensor ι)
  (Φ : I → (EuclideanSpace ℝ ι → EuclideanSpace ℝ ι))
  (hΦ_diff : ∀ i, ∀ᵐ x ∂μΩ, DifferentiableAt ℝ (Φ i) x)
  (hΦ_vol : ∀ i j, Integrable (fun x ↦
    α x * ⟪fcmStrain (Φ i) x, Elasticity.applyMatrix (C x) (fcmStrain (Φ j) x)⟫_ℝ) μΩ)
  (hΦ_dir : ∀ i j, Integrable (fun x ↦ β * ⟪Φ i x, Φ j x⟫_ℝ) μD)
/-- **Exterior-DOF kernel (Remark 2)**: if `α = 0` outside `Ω_phys`, `μD (Ω_physᶜ) = 0`, and
`Φ k`, `fcmStrain (Φ k)` vanish on `Ω_phys`, then `A *ᵥ Pi.single k 1 = 0`. -/
theorem fcmStiffness_mulVec_single_eq_zero_of_exterior (Ω_phys : Set (EuclideanSpace ℝ ι))
    (hα_out : ∀ x ∉ Ω_phys, α x = 0) (hμD : μD Ω_physᶜ = 0) (k : I)
    (hΦk : ∀ x ∈ Ω_phys, Φ k x = 0) (hεk : ∀ x ∈ Ω_phys, fcmStrain (Φ k) x = 0) :
    fcmStiffnessMatrix μΩ μD α β C Φ hΦ_diff hΦ_vol hΦ_dir *ᵥ Pi.single k (1 : ℝ) = 0 := by
  ext i; simp only [Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply, fcmStiffnessMatrix_apply,
    fcmBilinearEval_def, Pi.zero_apply]
  rw [integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ Ω_phys <;> simp [hx, hεk, hα_out]),
    integral_eq_zero_of_ae (by filter_upwards [ae_iff.mpr hμD] with x hx; simp [hΦk x hx]),
    add_zero, smul_zero]
/-- If every discrete kernel mode `z` (`A *ᵥ z = 0`) is orthogonal to `b`, then `b ∈ range A`. -/
theorem fcmLoadVec_mem_range_of_ker_orthogonal (μN : Measure (EuclideanSpace ℝ ι))
    (b_body f_trac g_dir : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hC_maj : ∀ x, Elasticity.HasMajorSymm (C x))
    (horth : ∀ z : I → ℝ, fcmStiffnessMatrix μΩ μD α β C Φ hΦ_diff hΦ_vol hΦ_dir *ᵥ z = 0 →
      dotProduct z (fcmLoadVec μΩ μN μD α β b_body f_trac g_dir Φ) = 0) :
    WithLp.toLp 2 (fcmLoadVec μΩ μN μD α β b_body f_trac g_dir Φ) ∈
      LinearMap.range (fcmStiffnessMatrix μΩ μD α β C Φ hΦ_diff hΦ_vol hΦ_dir).toEuclideanLin := by
  rw [mem_range_toEuclideanLin_iff_of_isSymm
    (isSymm_fcmStiffness μΩ μD α β C Φ hΦ_diff hΦ_vol hΦ_dir hC_maj)]
  intro z hz; rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  exact horth z.ofLp (congrArg WithLp.ofLp hz)
/-- **Range compatibility under physical-domain rigidity (Remark 2)**: if `α = 0` outside
`Ω_phys` and every zero-energy mode vanishes on `Ω_phys`, `μN`, `μD`, then `fcmLoadVec ∈ range A`.
-/
theorem fcmLoadVec_mem_range_of_zero_energy_vanishes (μN : Measure (EuclideanSpace ℝ ι))
    (b_body f_trac g_dir : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hC_maj : ∀ x, Elasticity.HasMajorSymm (C x))
    (hΦ_body : ∀ i, Integrable (fun x ↦ α x * ⟪Φ i x, b_body x⟫_ℝ) μΩ)
    (hΦ_trac : ∀ i, Integrable (fun x ↦ ⟪Φ i x, f_trac x⟫_ℝ) μN)
    (hΦ_dirLoad : ∀ i, Integrable (fun x ↦ β * ⟪Φ i x, g_dir x⟫_ℝ) μD)
    (Ω_phys : Set (EuclideanSpace ℝ ι)) (hα_out : ∀ x ∉ Ω_phys, α x = 0)
    (hrigid : ∀ z : I → ℝ, fcmBilinearEval μΩ μD α β C (∑ i, z i • Φ i) (∑ i, z i • Φ i) = 0 →
      (∀ᵐ x ∂μΩ, x ∈ Ω_phys → (∑ i, z i • Φ i) x = 0) ∧
      (∀ᵐ x ∂μN, (∑ i, z i • Φ i) x = 0) ∧ (∀ᵐ x ∂μD, (∑ i, z i • Φ i) x = 0)) :
    WithLp.toLp 2 (fcmLoadVec μΩ μN μD α β b_body f_trac g_dir Φ) ∈
      LinearMap.range (fcmStiffnessMatrix μΩ μD α β C Φ hΦ_diff hΦ_vol hΦ_dir).toEuclideanLin := by
  refine fcmLoadVec_mem_range_of_ker_orthogonal μΩ μD α β C Φ hΦ_diff hΦ_vol hΦ_dir μN b_body
    f_trac g_dir hC_maj fun z hz ↦ ?_
  have he : fcmBilinearEval μΩ μD α β C (∑ i, z i • Φ i) (∑ i, z i • Φ i) = 0 := by
    have hd : dotProduct z (fcmStiffnessMatrix μΩ μD α β C Φ hΦ_diff hΦ_vol hΦ_dir *ᵥ z) = 0 := by
      rw [hz, dotProduct_zero]
    rwa [fcmStiffnessMatrix_def, Matrix.dotProduct_mulVec_galerkinStiffness,
      sum_single_basis z] at hd
  obtain ⟨hΩ, hN, hD⟩ := hrigid z he
  rw [show dotProduct z (fcmLoadVec μΩ μN μD α β b_body f_trac g_dir Φ) =
      fcmLoadEval μΩ μN μD α β b_body f_trac g_dir (∑ i, z i • Φ i) by
    rw [fcmLoadEval_expansion μΩ μN μD α β b_body f_trac g_dir Φ hΦ_body hΦ_trac hΦ_dirLoad z]; rfl,
    fcmLoadEval_def, integral_eq_zero_of_ae (by
      filter_upwards [hΩ] with x hx; by_cases hxΩ : x ∈ Ω_phys <;> simp [hxΩ, hx, hα_out]),
    integral_eq_zero_of_ae (by filter_upwards [hN] with x hx; simp [hx]),
    integral_eq_zero_of_ae (by filter_upwards [hD] with x hx; simp [hx]), add_zero, add_zero]
end RangeStiffness
end RangeCompatibility

end Papers.arxiv_1809_00828
