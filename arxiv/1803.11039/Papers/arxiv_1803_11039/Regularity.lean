module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongmin Qian, Xingcheng Xu, "Lévy Area
   Analysis and Parameter Estimation for fOU Processes via Non-Geometric Rough Path Theory",
   arXiv:1803.11039, https://arxiv.org/abs/1803.11039, DOI:
   https://doi.org/10.1007/s10473-024-0501-8. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.RoughPath.GaussianLift
public import Papers.arxiv_1803_11039.ItoRoughPath

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Zero Expectation Property of Fractional Ornstein–Uhlenbeck Rough Integrals

This module formalizes Section 2.4 (`fOU_ActaMS.tex:349–397`) and the
`IsGaussianRoughProcess` instance for `IsMultiDimTwoSidedFBM` from Zhongmin Qian and Xingcheng Xu,
*"Lévy Area Analysis and Parameter Estimation for fOU Processes via Non-Geometric Rough Path
Theory"* (`arXiv:1803.11039v3`), proved under standard Lean axioms.

## Source correspondence

* `arXiv:1803.11039v3`, Section 2.4 (`fOU_ActaMS.tex:349–397`):
  `isGaussianRoughProcess_of_isMultiDimTwoSidedFBM`, `integrable_fouRoughIntegralXDB_entry`,
  `integral_fouRoughIntegralXDB_entry_eq`, `integral_fouRoughIntegralXDB_eq`,
  `integral_fouRoughIntegralXDB_fbmItoStepTwo_entry_eq`,
  `integral_fouRoughIntegralXDB_fbmItoStepTwo_eq`, and `IsMultiDimTwoSidedFBM.*` corollaries.

-/

@[expose] public section

namespace Papers.arxiv_1803_11039

open Filter Finset Matrix MeasureTheory ProbabilityTheory RoughPath Set
open scoped ENNReal NNReal Real Topology

/-! ### 1. Section 2.4 Zero Expectation Property (`fOU_ActaMS.tex:349–397`) -/

section FrobeniusExtract

open scoped Matrix.Norms.Frobenius

private noncomputable local instance instFrobENormed {d : ℕ} :
    ENormedAddCommMonoid (Matrix (Fin d) (Fin d) ℝ) :=
  @NormedAddCommGroup.toENormedAddCommMonoid (Matrix (Fin d) (Fin d) ℝ)
    Matrix.frobeniusNormedAddCommGroup

private noncomputable local instance (priority := low) instFrobContENorm {d : ℕ} :
    ContinuousENorm (Matrix (Fin d) (Fin d) ℝ) :=
  (instFrobENormed (d := d)).toContinuousENorm

private noncomputable local instance instFrobComplete {d : ℕ} :
    @CompleteSpace (Matrix (Fin d) (Fin d) ℝ)
      (Matrix.frobeniusNormedAddCommGroup (m := Fin d) (n := Fin d) (α := ℝ)).toUniformSpace :=
  inferInstanceAs (CompleteSpace (Fin d → Fin d → ℝ))

private noncomputable local instance instFrobPseudoMetr {d : ℕ} :
    TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))

private noncomputable local instance instFrobNormable {d : ℕ} :
    IsNormableSpace ℝ (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (IsNormableSpace ℝ (Fin d → Fin d → ℝ))

private noncomputable def frobExp {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  NormedSpace.exp M

private lemma frobExp_series_hasSum_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (M ^ k) i j) (frobExp M i j) := by
  let e := Matrix.entryLinearMap ℚ ℝ i j
  have he : Continuous e := continuous_id.matrix_elem i j
  have hs := (@NormedSpace.exp_series_hasSum_exp' ℚ (Matrix (Fin d) (Fin d) ℝ) _ _ _
    Matrix.frobeniusNormedRing Matrix.frobeniusNormedAlgebra instFrobComplete M).map
    e.toAddMonoidHom he
  exact hs.congr fun k ↦ by simp [e]

private lemma frob_intervalIntegral_apply {d : ℕ} {a b : ℝ}
    {f : ℝ → Matrix (Fin d) (Fin d) ℝ} (hf : IntervalIntegrable f volume a b) (i j : Fin d) :
    (∫ r in a..b, f r) i j = ∫ r in a..b, f r i j :=
  let L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  (L.intervalIntegral_comp_comm hf).symm

private lemma fouCrossDB_entry_eq_integral {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : Fin d → ℝ) {b : ℝ → (Fin d → ℝ)} (hb : Continuous b) (hb0 : b 0 = 0)
    (t : ℝ) (i j : Fin d) :
    fouCrossDB Γ S x₀ b (0, t) i j =
      ∫ u in (0 : ℝ)..t,
        Γ.mulVec (fouProcess Γ S x₀ (fun r _ ↦ b r) u ()) i * (b u j - b t j) := by
  let x (u : ℝ) := fouProcess Γ S x₀ (fun r _ ↦ b r) u ()
  have hx : Continuous x := continuous_fouProcess Γ S x₀ hb
  have hΓx : Continuous (fun u ↦ Γ.mulVec (x u)) :=
    (Matrix.mulVecLin Γ).toContinuousLinearMap.continuous.comp hx
  have hdiff : Continuous (fun u ↦ b u - b 0) := hb.sub continuous_const
  have hout : Continuous (fun u ↦ matrixOuterProd (Fin d) (Γ.mulVec (x u)) (b u - b 0)) :=
    (matrixOuterProdCLM d).continuous₂.comp (hΓx.prodMk hdiff)
  have h0 : fouProcess Γ S x₀ (fun r _ ↦ b r) 0 () - S.mulVec (b 0) = x₀ := by
    simp [fouProcess_apply]
  have htop : (x t - S.mulVec (b t)) - (x 0 - S.mulVec (b 0)) =
      -(∫ u in (0 : ℝ)..t, Γ.mulVec (x u)) := by
    have hs := fouProcess_integral_sde Γ S x₀ (B := fun r (_ : Unit) ↦ b r) (ω := ()) hb t
    have h0k : ∀ k : Fin d,
        fouProcess Γ S x₀ (fun r _ ↦ b r) 0 () k - S.mulVec (b 0) k = x₀ k :=
      fun k ↦ congrFun h0 k
    ext k; have hk := congrFun hs k
    simp only [x, h0k, Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at hk ⊢; linarith
  have hbu_int : IntervalIntegrable (fun u ↦ Γ.mulVec (x u) i * (b u j - b 0 j)) volume 0 t :=
    (((continuous_apply i).comp hΓx).mul
      (((continuous_apply j).comp hb).sub continuous_const)).intervalIntegrable 0 t
  have hbt_int : IntervalIntegrable (fun u ↦ Γ.mulVec (x u) i * b t j) volume 0 t :=
    (((continuous_apply i).comp hΓx).mul continuous_const).intervalIntegrable 0 t
  have hpt_1 : -(∫ u in (0 : ℝ)..t, Γ.mulVec (x u)) i * (b t j - b 0 j) =
      -(∫ u in (0 : ℝ)..t, Γ.mulVec (x u) i * b t j) := by
    have hcomp :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).intervalIntegral_comp_comm
        (hΓx.intervalIntegrable (μ := volume) 0 t)).symm
    change -(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i
      (∫ u in (0 : ℝ)..t, Γ.mulVec (x u))) * (b t j - b 0 j) = _
    rw [hcomp]; simp only [ContinuousLinearMap.proj_apply]
    rw [hb0, Pi.zero_apply, sub_zero, intervalIntegral.integral_mul_const]; ring
  rw [fouCrossDB_apply, Matrix.add_apply, htop, matrixOuterProd_apply, Pi.neg_apply,
    frob_intervalIntegral_apply (hout.intervalIntegrable 0 t) i j]
  simp only [matrixOuterProd_apply, Pi.sub_apply] at *
  rw [hpt_1, neg_add_eq_sub, ← intervalIntegral.integral_sub hbu_int hbt_int]
  exact intervalIntegral.integral_congr fun u _ ↦ by rw [hb0, Pi.zero_apply, sub_zero]; ring

end FrobeniusExtract

section OperatorExtract

open scoped Matrix.Norms.Operator

private noncomputable local instance instOpENormed {d : ℕ} :
    ENormedAddCommMonoid (Matrix (Fin d) (Fin d) ℝ) :=
  @NormedAddCommGroup.toENormedAddCommMonoid (Matrix (Fin d) (Fin d) ℝ)
    Matrix.linftyOpNormedAddCommGroup

private noncomputable local instance (priority := low) instOpContENorm {d : ℕ} :
    ContinuousENorm (Matrix (Fin d) (Fin d) ℝ) :=
  (instOpENormed (d := d)).toContinuousENorm

private noncomputable local instance instOpPseudoMetr {d : ℕ} :
    TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))

private lemma exp_operator_eq_frobenius {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    NormedSpace.exp M = frobExp M := by
  ext i j
  have h_op : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (M ^ k) i j) (NormedSpace.exp M i j) :=
    Matrix.exp_series_hasSum_exp_apply M i j
  exact h_op.unique (frobExp_series_hasSum_apply M i j)

private lemma continuous_exp_neg_smul_mat {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (fun v : ℝ ↦ NormedSpace.exp (-v • Γ)) :=
  NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const)

private lemma intervalIntegrable_rpow_smul_op {d : ℕ} {r : ℝ} (hr : -1 < r)
    {G : ℝ → Matrix (Fin d) (Fin d) ℝ} (hG : Continuous G) (a b : ℝ) :
    IntervalIntegrable (fun v : ℝ ↦ v ^ r • G v) volume a b := by
  obtain ⟨C, hC⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn hG.continuousOn
  have hrpow := intervalIntegral.intervalIntegrable_rpow' hr (a := a) (b := b)
  have hm := ((measurable_id.pow_const r).aestronglyMeasurable (μ := volume)).smul
    (hG.aestronglyMeasurable (μ := volume))
  exact ⟨(hrpow.1.norm.mul_const C).mono' hm.restrict
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
          rw [norm_smul]; exact mul_le_mul_of_nonneg_left
            (hC v (Ioc_subset_Icc_self.trans Icc_subset_uIcc hv)) (norm_nonneg _)),
    (hrpow.2.norm.mul_const C).mono' hm.restrict
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
          rw [norm_smul]; exact mul_le_mul_of_nonneg_left
            (hC v (Ioc_subset_Icc_self.trans Icc_subset_uIcc' hv)) (norm_nonneg _))⟩

private lemma fouDriftU_entry_eq {d : ℕ} {H : ℝ} (hH : 0 < H) (Γ S : Matrix (Fin d) (Fin d) ℝ)
    {t : ℝ} (_ht : 0 ≤ t) (i j : Fin d) :
    (S * fouDriftU H Γ t) i j =
      H * ∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s,
        (s ^ (2 * H - 1) - r ^ (2 * H - 1)) * (S * Γ * frobExp (-r • Γ)) i j := by
  let L₁ := ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) ℝ) (S * Γ)
  let L₂ := LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    { toFun := fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let F (s : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
    ∫ u in (0 : ℝ)..s, (s ^ (2 * H - 1) - (s - u) ^ (2 * H - 1)) • NormedSpace.exp (-(s - u) • Γ)
  have hF_eq (s : ℝ) : F s =
      s ^ (2 * H - 1) • (∫ r in (0 : ℝ)..s, NormedSpace.exp (-r • Γ)) -
        ∫ r in (0 : ℝ)..s, r ^ (2 * H - 1) • NormedSpace.exp (-r • Γ) := by
    dsimp [F]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun r : ℝ ↦ (s ^ (2 * H - 1) - r ^ (2 * H - 1)) • NormedSpace.exp (-r • Γ)) s
      (a := 0) (b := s)
    rw [sub_zero, sub_self] at hsub; rw [hsub]
    rw [intervalIntegral.integral_congr fun _ _ ↦ sub_smul _ _ _,
      ← intervalIntegral.integral_smul (s ^ (2 * H - 1)) (fun r ↦ NormedSpace.exp (-r • Γ))]
    exact intervalIntegral.integral_sub
      (((continuous_const (y := s ^ (2 * H - 1))).smul (continuous_exp_neg_smul_mat Γ)
        ).intervalIntegrable 0 s)
      (intervalIntegrable_rpow_smul_op (by linarith) (continuous_exp_neg_smul_mat Γ) 0 s)
  have hF_int : IntervalIntegrable F volume 0 t := by
    have h1 := intervalIntegrable_rpow_smul_op (r := 2 * H - 1) (by linarith)
      (intervalIntegral.continuous_primitive (μ := volume)
        (fun a b ↦ (continuous_exp_neg_smul_mat Γ).intervalIntegrable (μ := volume) a b) 0) 0 t
    have h2 := (intervalIntegral.continuous_primitive (μ := volume)
      (fun a b ↦ intervalIntegrable_rpow_smul_op (r := 2 * H - 1) (by linarith)
        (continuous_exp_neg_smul_mat Γ) a b) 0).intervalIntegrable (μ := volume) 0 t
    have h12 : IntervalIntegrable (fun s ↦
        s ^ (2 * H - 1) • (∫ r in (0 : ℝ)..s, NormedSpace.exp (-r • Γ)) -
          ∫ r in (0 : ℝ)..s, r ^ (2 * H - 1) • NormedSpace.exp (-r • Γ)) volume 0 t := h1.sub h2
    exact h12.congr_ae (.of_forall fun s ↦ (hF_eq s).symm)
  have hL1F_int : IntervalIntegrable (fun s ↦ L₁ (F s)) volume 0 t :=
    ⟨L₁.integrable_comp hF_int.1, L₁.integrable_comp hF_int.2⟩
  have houter₁ := L₁.intervalIntegral_comp_comm hF_int
  have houter₂ := L₂.intervalIntegral_comp_comm hL1F_int
  rw [fouDriftU_apply, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.smul_apply, smul_eq_mul]
  have hL1_eq : (S * Γ) * ∫ s in (0 : ℝ)..t, F s = ∫ s in (0 : ℝ)..t, L₁ (F s) := houter₁.symm
  have hL2_eq : (∫ s in (0 : ℝ)..t, L₁ (F s)) i j = ∫ s in (0 : ℝ)..t, L₂ (L₁ (F s)) :=
    houter₂.symm
  rw [show (∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..s,
      (s ^ (2 * H - 1) - (s - u) ^ (2 * H - 1)) • NormedSpace.exp (-(s - u) • Γ)) =
    ∫ s in (0 : ℝ)..t, F s from rfl, hL1_eq, hL2_eq]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hs_int : IntervalIntegrable (fun r : ℝ ↦
      (s ^ (2 * H - 1) - r ^ (2 * H - 1)) • NormedSpace.exp (-r • Γ)) volume 0 s := by
    have h1 := ((continuous_exp_neg_smul_mat Γ).const_smul
      (s ^ (2 * H - 1))).intervalIntegrable (μ := volume) 0 s
    have h2 := intervalIntegrable_rpow_smul_op (r := 2 * H - 1) (by linarith)
      (continuous_exp_neg_smul_mat Γ) 0 s
    exact (h1.sub h2).congr_ae (.of_forall fun r ↦ by dsimp; rw [sub_smul])
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun r : ℝ ↦ (s ^ (2 * H - 1) - r ^ (2 * H - 1)) • NormedSpace.exp (-r • Γ)) s
    (a := 0) (b := s)
  rw [sub_zero, sub_self] at hsub
  have hL1s_int : IntervalIntegrable (fun r ↦ L₁
      ((s ^ (2 * H - 1) - r ^ (2 * H - 1)) • NormedSpace.exp (-r • Γ))) volume 0 s :=
    ⟨L₁.integrable_comp hs_int.1, L₁.integrable_comp hs_int.2⟩
  have hin₁ := L₁.intervalIntegral_comp_comm hs_int
  have hin₂ := L₂.intervalIntegral_comp_comm hL1s_int
  have hin1_eq : L₁ (F s) = ∫ r in (0 : ℝ)..s,
      L₁ ((s ^ (2 * H - 1) - r ^ (2 * H - 1)) • NormedSpace.exp (-r • Γ)) := by
    dsimp [F]; rw [hsub, ← hin₁]
  have hin2_eq : (∫ r in (0 : ℝ)..s,
      L₁ ((s ^ (2 * H - 1) - r ^ (2 * H - 1)) • NormedSpace.exp (-r • Γ))) i j =
    ∫ r in (0 : ℝ)..s, L₂ (L₁ ((s ^ (2 * H - 1) - r ^ (2 * H - 1)) • NormedSpace.exp (-r • Γ))) :=
    hin₂.symm
  change (L₁ (F s)) i j = _
  rw [hin1_eq, hin2_eq]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  change (S * Γ * ((s ^ (2 * H - 1) - r ^ (2 * H - 1)) • NormedSpace.exp (-r • Γ))) i j = _
  rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, exp_operator_eq_frobenius]

end OperatorExtract

/-- Any `IsMultiDimTwoSidedFBM` with `1 / 3 < H ≤ 1 / 2` satisfies `IsGaussianRoughProcess`. -/
theorem isGaussianRoughProcess_of_isMultiDimTwoSidedFBM {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {H : ℝ} {B : ℝ → Ω → Fin d → ℝ} {P : Measure Ω} (hH3 : 1 / 3 < H) (hH1 : H ≤ 1 / 2)
    (hB : IsMultiDimTwoSidedFBM d H B P) : IsGaussianRoughProcess d H B P :=
  isGaussianRoughProcess_fbm hH3 hH1 hB.isGaussianProcess hB.measurable_eval hB.continuous_paths
    hB.integral_eval (fun s t {_ _} hij ↦ by simp [hB.cov_eval s t, hij])
    (fun {s t} hs ht i ↦ by simp [hB.cov_eval s t, twoSidedFBMCov_of_nonneg H hs ht])

private lemma hasGaussianLaw_eval_coord {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {B : ℝ → Ω → Fin d → ℝ} {P : Measure Ω} (hB : IsMultiDimFBM d H (fun r : ℝ≥0 ↦ B r) P)
    (r : ℝ≥0) (k : Fin d) : HasGaussianLaw (fun ω ↦ B r ω k) P :=
  (hB.isGaussianProcess.comp_left (fun _ ↦ ContinuousLinearMap.proj k)).hasGaussianLaw_eval r

private lemma memLp_two_coord_eval {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {B : ℝ → Ω → Fin d → ℝ} {P : Measure Ω} (hB : IsMultiDimFBM d H (fun r : ℝ≥0 ↦ B r) P)
    (r : ℝ≥0) (k : Fin d) : MemLp (fun ω ↦ B r ω k) 2 P :=
  (hasGaussianLaw_eval_coord hB r k).memLp_two

private lemma ae_zero_at_zero_of_isMultiDimFBM {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {B : ℝ → Ω → Fin d → ℝ} {P : Measure Ω} (hB : IsMultiDimFBM d H (fun r : ℝ≥0 ↦ B r) P) :
    ∀ᵐ ω ∂P, B 0 ω = 0 := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hcoord (k : Fin d) : ∀ᵐ ω ∂P, B 0 ω k = 0 := by
    have hm := memLp_two_coord_eval hB 0 k
    have hsq : ∫ ω, B 0 ω k ^ 2 ∂P = 0 := by
      have hcov := covariance_eq_sub hm hm
      have hint0 := hB.integral_eval 0 k
      rw [hB.covariance_eval 0 0 k k] at hcov
      simp only [↓reduceIte, fbmCov_self hB.hurst_pos.ne', NNReal.coe_zero,
        Real.zero_rpow (mul_ne_zero two_ne_zero hB.hurst_pos.ne')] at hcov hint0
      rw [hint0, mul_zero, sub_zero] at hcov
      simpa only [Pi.mul_apply, sq] using hcov.symm
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hm.integrable_sq).mp hsq
    filter_upwards [hae] with ω hω
    exact sq_eq_zero_iff.mp hω
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω
  exact funext hω

private lemma integral_coord_mul_of_isMultiDimFBM {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    {B : ℝ → Ω → Fin d → ℝ} {P : Measure Ω} (hB : IsMultiDimFBM d H (fun r : ℝ≥0 ↦ B r) P)
    (r s : ℝ≥0) (i j : Fin d) :
    ∫ ω, B r ω i * B s ω j ∂P = if i = j then fbmCov H r s else 0 := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hc := covariance_eq_sub (memLp_two_coord_eval hB r i) (memLp_two_coord_eval hB s j)
  rw [hB.covariance_eval r s i j, hB.integral_eval r i, hB.integral_eval s j,
    mul_zero, sub_zero] at hc
  exact hc.symm

private lemma aestronglyMeasurable_isMultiDimFBM_prod_Ioc {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {H : ℝ} {B : ℝ → Ω → Fin d → ℝ} {P : Measure Ω}
    (hB : IsMultiDimFBM d H (fun r : ℝ≥0 ↦ B r) P) {t : ℝ} (ht : 0 ≤ t) (k : Fin d) :
    AEStronglyMeasurable (fun p : ℝ × Ω ↦ B p.1.toNNReal p.2 k)
      ((volume.restrict (Ioc 0 t)).prod P) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  let μ := (volume.restrict (Ioc 0 t)).prod P
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [show (volume.restrict (Ioc (0 : ℝ) 0)).prod P = 0 by simp]
    exact aestronglyMeasurable_zero_measure _
  let idx (n : ℕ) (r : ℝ) : ℕ := min (2 ^ n) ⌊(r / t) * (2 : ℝ) ^ n⌋₊
  let gpt (n m : ℕ) : ℝ := t * ((m : ℝ) / (2 : ℝ) ^ n)
  let F (n : ℕ) (p : ℝ × Ω) : ℝ :=
    ∑ m ∈ Finset.range (2 ^ n + 1),
      ((if idx n p.1 = m then (1 : ℝ) else 0) * B (gpt n m).toNNReal p.2 k)
  have hF_meas (n : ℕ) : AEStronglyMeasurable (F n) μ := by
    refine Finset.aestronglyMeasurable_fun_sum _ fun m _ ↦ ?_
    have hidx : Measurable (idx n) := measurable_const.min
      ((Nat.floor_mono : Monotone (Nat.floor : ℝ → ℕ)).measurable.comp
        ((measurable_id.div_const t).mul_const _))
    have h1 : AEStronglyMeasurable (fun p : ℝ × Ω ↦ if idx n p.1 = m then (1 : ℝ) else 0) μ :=
      ((Measurable.ite (hidx measurableSet_eq) measurable_const measurable_const).comp
        measurable_fst).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun p : ℝ × Ω ↦ B (gpt n m).toNNReal p.2 k) μ :=
      ((hasGaussianLaw_eval_coord hB (gpt n m).toNNReal k).aemeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).aestronglyMeasurable
    exact h1.mul h2
  have hae_cont : ∀ᵐ p ∂μ, Continuous (fun r : ℝ≥0 ↦ B r p.2) :=
    Measure.quasiMeasurePreserving_snd.ae hB.ae_continuous
  have hae_mem : ∀ᵐ p ∂μ, p.1 ∈ Ioc 0 t :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  refine aestronglyMeasurable_of_tendsto_ae atTop hF_meas ?_
  filter_upwards [hae_cont, hae_mem] with p hp_cont hp_mem
  have hgrid : Tendsto (fun n : ℕ ↦ (gpt n (idx n p.1)).toNNReal) atTop (𝓝 p.1.toNNReal) := by
    refine continuous_real_toNNReal.continuousAt.tendsto.comp ?_
    refine (tendsto_iff_norm_sub_tendsto_zero.mpr ?_)
    have hdiv_mem : p.1 / t ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hp_mem.1.le ht_pos.le, (div_le_one ht_pos).mpr hp_mem.2⟩
    have h0 : Tendsto (fun n : ℕ ↦ t * (1 / (2 : ℝ) ^ n)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).congr fun n ↦ by rw [_root_.one_div_pow, one_div]).const_mul t
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h0
    have hp_nn : 0 ≤ p.1 := hp_mem.1.le
    have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hfl_le : ⌊(p.1 / t) * (2 : ℝ) ^ n⌋₊ ≤ 2 ^ n :=
      Nat.floor_le_of_le (by rw [Nat.cast_pow, Nat.cast_ofNat]; nlinarith [hdiv_mem.2])
    have hidx_eq : idx n p.1 = ⌊(p.1 / t) * (2 : ℝ) ^ n⌋₊ := min_eq_right hfl_le
    have h1 := Nat.floor_le (show 0 ≤ (p.1 / t) * (2 : ℝ) ^ n by positivity)
    have h2' := Nat.lt_floor_add_one ((p.1 / t) * (2 : ℝ) ^ n)
    rw [hidx_eq, Real.norm_eq_abs, abs_le]
    dsimp only [gpt]
    have h1' : (⌊(p.1 / t) * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n ≤ p.1 / t := (div_le_iff₀ h2).mpr h1
    have hle1 : t * ((⌊(p.1 / t) * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n) ≤ p.1 :=
      (mul_le_mul_of_nonneg_left h1' ht_pos.le).trans_eq (by field_simp [ht_pos.ne'])
    have hle2 : p.1 - t * ((⌊(p.1 / t) * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n) ≤
        t * (1 / (2 : ℝ) ^ n) := by
      have hp1 : p.1 / t - (⌊(p.1 / t) * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n ≤ 1 / (2 : ℝ) ^ n := by
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ h2]; linarith
      calc p.1 - t * ((⌊(p.1 / t) * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n)
          = t * (p.1 / t - (⌊(p.1 / t) * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n) := by
            field_simp [ht_pos.ne']
        _ ≤ t * (1 / (2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left hp1 ht_pos.le
    constructor <;> linarith
  have hFeq : ∀ n : ℕ, F n p = B (gpt n (idx n p.1)).toNNReal p.2 k := fun n ↦ by
    have hmem : idx n p.1 ∈ Finset.range (2 ^ n + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _))
    simp only [F, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, hmem, ↓reduceIte]
  simp_rw [hFeq]
  exact ((continuous_apply k).comp hp_cont).continuousAt.tendsto.comp hgrid

private lemma qmp_prod_fst_snd {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (P : Measure γ)
    [SFinite ν] [SFinite P] :
    MeasureTheory.QuasiMeasurePreserving (fun q : (α × β) × γ ↦ (q.1.1, q.2))
      ((μ.prod ν).prod P) (μ.prod P) := by
  refine ⟨by fun_prop, Measure.AbsolutelyContinuous.mk fun S hS hS0 ↦ ?_⟩
  rw [Measure.prod_apply hS] at hS0
  rw [Measure.map_apply (by fun_prop) hS, Measure.prod_apply (hS.preimage (by fun_prop)),
    MeasureTheory.lintegral_prod _
      (measurable_measure_prodMk_left (hS.preimage (by fun_prop))).aemeasurable]
  have hinner (a : α) :
      (∫⁻ b, P (Prod.mk (a, b) ⁻¹' ((fun q : (α × β) × γ ↦ (q.1.1, q.2)) ⁻¹' S)) ∂ν) =
        P (Prod.mk a ⁻¹' S) * ν univ := by
    change (∫⁻ _ : β, P (Prod.mk a ⁻¹' S) ∂ν) = _
    rw [lintegral_const]
  simp_rw [hinner]
  rw [lintegral_mul_const _ (measurable_measure_prodMk_left hS), hS0, zero_mul]

private lemma qmp_prod_snd_snd {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (P : Measure γ)
    [SFinite ν] [SFinite P] :
    MeasureTheory.QuasiMeasurePreserving (fun q : (α × β) × γ ↦ (q.1.2, q.2))
      ((μ.prod ν).prod P) (ν.prod P) := by
  refine ⟨by fun_prop, Measure.AbsolutelyContinuous.mk fun S hS hS0 ↦ ?_⟩
  rw [Measure.prod_apply hS] at hS0
  rw [Measure.map_apply (by fun_prop) hS, Measure.prod_apply (hS.preimage (by fun_prop)),
    MeasureTheory.lintegral_prod _
      (measurable_measure_prodMk_left (hS.preimage (by fun_prop))).aemeasurable]
  have hinner (_ : α) :
      (∫⁻ b, P (Prod.mk (‹α›, b) ⁻¹' ((fun q : (α × β) × γ ↦ (q.1.2, q.2)) ⁻¹' S)) ∂ν) =
        ∫⁻ b, P (Prod.mk b ⁻¹' S) ∂ν :=
    lintegral_congr fun _ ↦ rfl
  simp_rw [hinner, hS0, lintegral_zero]

private lemma integral_coord_sub_sq_of_isMultiDimFBM {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {H : ℝ} {B : ℝ → Ω → Fin d → ℝ} {P : Measure Ω}
    (hB : IsMultiDimFBM d H (fun r : ℝ≥0 ↦ B r) P) (r s : ℝ≥0) (j : Fin d) :
    ∫ ω, (B r ω j - B s ω j) ^ 2 ∂P = |(r : ℝ) - (s : ℝ)| ^ (2 * H) := by
  have hm := memLp_two_coord_eval hB
  have hrr : Integrable (fun ω ↦ B r ω j * B r ω j) P := (hm r j).integrable_mul (hm r j)
  have hss : Integrable (fun ω ↦ B s ω j * B s ω j) P := (hm s j).integrable_mul (hm s j)
  have h1 : Integrable (fun ω ↦ B r ω j * B r ω j + B s ω j * B s ω j) P := hrr.add hss
  have h2 : Integrable (fun ω ↦ 2 * (B r ω j * B s ω j)) P :=
    ((hm r j).integrable_mul (hm s j)).const_mul 2
  have hexp : (fun ω ↦ (B r ω j - B s ω j) ^ 2) =
      fun ω ↦ (B r ω j * B r ω j + B s ω j * B s ω j) - 2 * (B r ω j * B s ω j) := by
    ext ω; ring
  rw [hexp, integral_sub h1 h2, integral_add hrr hss, integral_const_mul,
    integral_coord_mul_of_isMultiDimFBM hB r r j j,
    integral_coord_mul_of_isMultiDimFBM hB s s j j,
    integral_coord_mul_of_isMultiDimFBM hB r s j j]
  simp only [↓reduceIte, ← twoSidedFBMCov_coe_nnreal]
  rw [add_comm (twoSidedFBMCov H (r : ℝ) (r : ℝ)) _, abs_sub_comm (r : ℝ) (s : ℝ)]
  exact twoSidedFBMCov_increment_sq hB.hurst_pos.ne' r s

private lemma integral_coord_mul_sub_of_isMultiDimFBM {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {H : ℝ} {B : ℝ → Ω → Fin d → ℝ} {P : Measure Ω}
    (hB : IsMultiDimFBM d H (fun r : ℝ≥0 ↦ B r) P) {r u t : ℝ}
    (hr : 0 ≤ r) (hru : r ≤ u) (hut : u ≤ t) (k j : Fin d) :
    ∫ ω, B r ω k * (B u ω j - B t ω j) ∂P =
      if k = j then (1 / 2 : ℝ) * (u ^ (2 * H) - t ^ (2 * H) + (t - r) ^ (2 * H) -
        (u - r) ^ (2 * H)) else 0 := by
  have hm := memLp_two_coord_eval hB
  have hu : 0 ≤ u := hr.trans hru
  have ht : 0 ≤ t := hu.trans hut
  let r₀ : ℝ≥0 := ⟨r, hr⟩; let u₀ : ℝ≥0 := ⟨u, hu⟩; let t₀ : ℝ≥0 := ⟨t, ht⟩
  have hru_int := integral_coord_mul_of_isMultiDimFBM hB r₀ u₀ k j
  have hrt_int := integral_coord_mul_of_isMultiDimFBM hB r₀ t₀ k j
  change ∫ ω, B r ω k * B u ω j ∂P = if k = j then fbmCov H r₀ u₀ else 0 at hru_int
  change ∫ ω, B r ω k * B t ω j ∂P = if k = j then fbmCov H r₀ t₀ else 0 at hrt_int
  have hru_f : Integrable (fun ω ↦ B r ω k * B u ω j) P := (hm r₀ k).integrable_mul (hm u₀ j)
  have hrt_f : Integrable (fun ω ↦ B r ω k * B t ω j) P := (hm r₀ k).integrable_mul (hm t₀ j)
  rw [show (fun ω ↦ B r ω k * (B u ω j - B t ω j)) =
      fun ω ↦ B r ω k * B u ω j - B r ω k * B t ω j by ext ω; ring,
    integral_sub hru_f hrt_f, hru_int, hrt_int]
  split_ifs with hkj
  · rw [← twoSidedFBMCov_coe_nnreal, ← twoSidedFBMCov_coe_nnreal,
      twoSidedFBMCov_apply, twoSidedFBMCov_apply]
    have hr₀ : (r₀ : ℝ) = r := rfl
    have hu₀ : (u₀ : ℝ) = u := rfl
    have ht₀ : (t₀ : ℝ) = t := rfl
    rw [hr₀, hu₀, ht₀, abs_of_nonneg hr, abs_of_nonneg hu, abs_of_nonneg ht,
      abs_of_nonneg (sub_nonneg.mpr hru), abs_of_nonneg (sub_nonneg.mpr (hru.trans hut))]
    ring
  · simp

private lemma lintegral_enorm_const_mul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {c : ℝ} (hc : 0 ≤ c) {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫⁻ ω, ‖c * (f ω * g ω)‖ₑ ∂P ≤
      ENNReal.ofReal (c * ((∫ ω, f ω ^ 2 ∂P + ∫ ω, g ω ^ 2 ∂P) / 2)) := by
  have hdom : Integrable (fun ω ↦ c * ((f ω ^ 2 + g ω ^ 2) / 2)) P :=
    ((hf.integrable_sq.add hg.integrable_sq).div_const 2).const_mul c
  calc ∫⁻ ω, ‖c * (f ω * g ω)‖ₑ ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (c * ((f ω ^ 2 + g ω ^ 2) / 2)) ∂P := lintegral_mono fun ω ↦ by
        rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc, abs_mul]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (by nlinarith [sq_nonneg (|f ω| - |g ω|), sq_abs (f ω), sq_abs (g ω)]) hc)
    _ = ENNReal.ofReal (c * ((∫ ω, f ω ^ 2 ∂P + ∫ ω, g ω ^ 2 ∂P) / 2)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hdom (.of_forall fun _ ↦ by positivity),
          integral_const_mul, integral_div, integral_add hf.integrable_sq hg.integrable_sq]

section FrobeniusMain

open scoped Matrix.Norms.Frobenius

private noncomputable local instance instFrobMainENormed {d : ℕ} :
    ENormedAddCommMonoid (Matrix (Fin d) (Fin d) ℝ) :=
  @NormedAddCommGroup.toENormedAddCommMonoid (Matrix (Fin d) (Fin d) ℝ)
    Matrix.frobeniusNormedAddCommGroup

private noncomputable local instance (priority := low) instFrobMainContENorm {d : ℕ} :
    ContinuousENorm (Matrix (Fin d) (Fin d) ℝ) :=
  (instFrobMainENormed (d := d)).toContinuousENorm

private noncomputable local instance instFrobMainComplete {d : ℕ} :
    @CompleteSpace (Matrix (Fin d) (Fin d) ℝ)
      (Matrix.frobeniusNormedAddCommGroup (m := Fin d) (n := Fin d) (α := ℝ)).toUniformSpace :=
  inferInstanceAs (CompleteSpace (Fin d → Fin d → ℝ))

private noncomputable local instance instFrobMainPseudoMetr {d : ℕ} :
    TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))

private noncomputable local instance instFrobMainNormable {d : ℕ} :
    IsNormableSpace ℝ (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (IsNormableSpace ℝ (Fin d → Fin d → ℝ))

private lemma continuous_exp_neg_smul_main {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (fun v : ℝ ↦ NormedSpace.exp (-v • Γ)) :=
  NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const)

private lemma integral_exp_sub_kernel_eq {d : ℕ} {H : ℝ} (hH : 0 < H)
    (Γ S : Matrix (Fin d) (Fin d) ℝ) (hcomm : Commute Γ S) {t : ℝ} (ht : 0 ≤ t) (i j : Fin d) :
    (Γ * S) i j *
        (∫ u in (0 : ℝ)..t, (1 / 2 : ℝ) * (u ^ (2 * H) - t ^ (2 * H) + (t - u) ^ (2 * H))) -
      ∫ u in (0 : ℝ)..t, ∫ r in (0 : ℝ)..u,
        (Γ * Γ * NormedSpace.exp (-(u - r) • Γ) * S) i j *
          ((1 / 2 : ℝ) * (u ^ (2 * H) - t ^ (2 * H) + (t - r) ^ (2 * H) - (u - r) ^ (2 * H))) =
      -(S * fouDriftU H Γ t) i j := by
  let g (u r : ℝ) : ℝ :=
    (1 / 2 : ℝ) * (u ^ (2 * H) - t ^ (2 * H) + (t - r) ^ (2 * H) - (u - r) ^ (2 * H))
  let M (u r : ℝ) : ℝ := (Γ * NormedSpace.exp (-(u - r) • Γ) * S) i j
  let dM (u r : ℝ) : ℝ := (Γ * Γ * NormedSpace.exp (-(u - r) • Γ) * S) i j
  let f (u w : ℝ) : ℝ := H * ((u - w) ^ (2 * H - 1) - (t - w) ^ (2 * H - 1))
  have hg_int_eq (u r : ℝ) (hu : 0 ≤ u) (hut : u ≤ t) (hr : 0 ≤ r) (hru : r ≤ u) :
      g u r = ∫ w in (0 : ℝ)..r, f u w := by
    have h2H : (2 * H : ℝ) ≠ 0 := by positivity
    have hint1 : IntervalIntegrable (fun w ↦ (u - w) ^ (2 * H - 1)) volume 0 r := by
      have hi := (intervalIntegral.intervalIntegrable_rpow' (a := u - r) (b := u)
        (r := 2 * H - 1) (by linarith)).comp_sub_left u
      simpa [sub_sub_cancel] using hi.symm
    have hint2 : IntervalIntegrable (fun w ↦ (t - w) ^ (2 * H - 1)) volume 0 r := by
      have hi := (intervalIntegral.intervalIntegrable_rpow' (a := t - r) (b := t)
        (r := 2 * H - 1) (by linarith)).comp_sub_left t
      simpa [sub_sub_cancel] using hi.symm
    have hI1 : ∫ w in (0 : ℝ)..r, (u - w) ^ (2 * H - 1) =
        (u ^ (2 * H) - (u - r) ^ (2 * H)) / (2 * H) := by
      rw [intervalIntegral.integral_comp_sub_left (fun x ↦ x ^ (2 * H - 1)) u (a := 0) (b := r),
        sub_zero, integral_rpow (Or.inl (by linarith)), show 2 * H - 1 + 1 = 2 * H by ring]
    have hI2 : ∫ w in (0 : ℝ)..r, (t - w) ^ (2 * H - 1) =
        (t ^ (2 * H) - (t - r) ^ (2 * H)) / (2 * H) := by
      rw [intervalIntegral.integral_comp_sub_left (fun x ↦ x ^ (2 * H - 1)) t (a := 0) (b := r),
        sub_zero, integral_rpow (Or.inl (by linarith)), show 2 * H - 1 + 1 = 2 * H by ring]
    dsimp [f, g]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint1 hint2, hI1, hI2]
    field_simp [h2H]; ring
  have hdM_deriv (u r : ℝ) : HasDerivAt (M u) (dM u r) r := by
    let L := LinearMap.toContinuousLinearMap (𝕜 := ℝ)
      { toFun := fun A : Matrix (Fin d) (Fin d) ℝ ↦ (Γ * A * S) i j
        map_add' := fun A B ↦ by simp [mul_add, add_mul]
        map_smul' := fun c A ↦ by simp }
    have hL : HasDerivAt (fun v : ℝ ↦ L (NormedSpace.exp (v • Γ)))
        (L (Γ * NormedSpace.exp ((r - u) • Γ))) (r - u) :=
      L.hasFDerivAt.comp_hasDerivAt (r - u) (hasDerivAt_exp_smul_const' Γ (r - u))
    have hd1 : HasDerivAt (fun x : ℝ ↦ x - u) 1 r := (hasDerivAt_id r).sub_const u
    have hd2 := hL.comp r hd1
    have heq : M u = fun x : ℝ ↦ L (NormedSpace.exp ((x - u) • Γ)) := funext fun x ↦ by
      simp [M, L]
    rw [heq]; refine hd2.congr_deriv ?_
    rw [mul_one, show r - u = -(u - r) by ring]
    change (Γ * (Γ * NormedSpace.exp (-(u - r) • Γ)) * S) i j = dM u r
    rw [← Matrix.mul_assoc Γ Γ]
  have hM_ftc (u w : ℝ) : ∫ r in w..u, dM u r = (Γ * S) i j - M u w := by
    have hc : Continuous (dM u) := by
      have : Continuous (fun r : ℝ ↦ NormedSpace.exp (-(u - r) • Γ)) :=
        (continuous_exp_neg_smul_main Γ).comp (continuous_const.sub continuous_id)
      refine (continuous_apply j).comp ((continuous_apply i).comp ?_)
      exact ((continuous_const.mul this).mul continuous_const)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hdM_deriv u r)
      (hc.intervalIntegrable w u)
    simpa [M, sub_self, zero_smul, NormedSpace.exp_zero, Matrix.mul_one] using hftc
  have hinner_eq (u : ℝ) (hu : 0 ≤ u) (hut : u ≤ t) :
      (Γ * S) i j * g u u - ∫ r in (0 : ℝ)..u, dM u r * g u r =
        ∫ w in (0 : ℝ)..u, f u w * M u w := by
    let K : ℝ × ℝ → ℝ := {p : ℝ × ℝ | p.2 ≤ p.1}.indicator fun p ↦ dM u p.1 * f u p.2
    have hdM_cont : Continuous (dM u) :=
      (continuous_apply j).comp ((continuous_apply i).comp ((continuous_const.mul
        ((continuous_exp_neg_smul_main Γ).comp
          (continuous_const.sub continuous_id))).mul continuous_const))
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := u)).exists_bound_of_continuousOn
      hdM_cont.continuousOn
    have hf_int : IntegrableOn (fun w ↦ f u w) (Ioc 0 u) := by
      have hi1 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := u)
        (r := 2 * H - 1) (by linarith)).comp_sub_left u
      have hi2 := (intervalIntegral.intervalIntegrable_rpow' (a := t - u) (b := t)
        (r := 2 * H - 1) (by linarith)).comp_sub_left t
      simp only [sub_zero, sub_self, sub_sub_cancel] at hi1 hi2
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mp
        ((hi1.symm.sub hi2.symm).const_mul H)
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦ dM u p.1 * f u p.2)
        ((volume.restrict (Ioc 0 u)).prod (volume.restrict (Ioc 0 u))) := by
      have h1 : Integrable (fun _ : ℝ ↦ max C 0) (volume.restrict (Ioc 0 u)) :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ dM u p.1 * f u p.2)
          ((volume.restrict (Ioc 0 u)).prod (volume.restrict (Ioc 0 u))) :=
        (hdM_cont.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).mul
          (hf_int.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd)
      refine (h1.mul_prod hf_int.norm).mono hm ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
        with p hp
      rw [Real.norm_eq_abs, abs_mul,
        Real.norm_of_nonneg (mul_nonneg (le_max_right C 0) (norm_nonneg _)), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        ((hC p.1 (Ioc_subset_Icc_self hp)).trans (le_max_left C 0)) (abs_nonneg (f u p.2))
    have hK_int : Integrable K ((volume.restrict (Ioc 0 u)).prod (volume.restrict (Ioc 0 u))) :=
      hprod_int.indicator (measurableSet_le measurable_snd measurable_fst)
    have hlhs : (∫ r in Ioc 0 u, ∫ w in Ioc 0 u, K (r, w)) =
        ∫ r in (0 : ℝ)..u, dM u r * g u r := by
      rw [intervalIntegral.integral_of_le hu]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      have hinter : Iic r ∩ Ioc 0 u = Ioc 0 r := by
        ext w; exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hr.2⟩⟩
      rw [show (fun w ↦ K (r, w)) = (Iic r).indicator (fun w ↦ dM u r * f u w) from
          funext fun w ↦ by simp [K, indicator],
        MeasureTheory.integral_indicator measurableSet_Iic,
        Measure.restrict_restrict measurableSet_Iic, hinter,
        ← intervalIntegral.integral_of_le hr.1.le, intervalIntegral.integral_const_mul,
        hg_int_eq u r hu hut hr.1.le hr.2]
    have hrhs : (∫ w in Ioc 0 u, ∫ r in Ioc 0 u, K (r, w)) =
        ∫ w in (0 : ℝ)..u, ((Γ * S) i j - M u w) * f u w := by
      rw [intervalIntegral.integral_of_le hu]
      refine setIntegral_congr_fun measurableSet_Ioc fun w hw ↦ ?_
      have hinter : Ici w ∩ Ioc 0 u = Icc w u := by
        ext r; exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hw.1.trans_le h.1, h.2⟩⟩
      rw [show (fun r ↦ K (r, w)) = (Ici w).indicator (fun r ↦ dM u r * f u w) from
          funext fun r ↦ by simp [K, indicator],
        MeasureTheory.integral_indicator measurableSet_Ici,
        Measure.restrict_restrict measurableSet_Ici, hinter,
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hw.2,
        intervalIntegral.integral_mul_const, hM_ftc u w]
    have hM_cont : Continuous (M u) :=
      (continuous_apply j).comp ((continuous_apply i).comp ((continuous_const.mul
        ((continuous_exp_neg_smul_main Γ).comp
          (continuous_const.sub continuous_id))).mul continuous_const))
    obtain ⟨CM, hCM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := u)).exists_bound_of_continuousOn
      hM_cont.continuousOn
    have hfM_int : IntervalIntegrable (fun w ↦ f u w * M u w) volume 0 u := by
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mpr ?_
      refine (hf_int.norm.mul_const (max CM 0)).mono'
        (hf_int.aestronglyMeasurable.mul hM_cont.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((hCM w (Ioc_subset_Icc_self hw)).trans (le_max_left CM 0)) (norm_nonneg _)
    have hGSf_int : IntervalIntegrable (fun w ↦ (Γ * S) i j * f u w) volume 0 u :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mpr hf_int).const_mul _
    have hsub_int : (∫ w in (0 : ℝ)..u, ((Γ * S) i j - M u w) * f u w) =
        (Γ * S) i j * g u u - ∫ w in (0 : ℝ)..u, f u w * M u w := by
      rw [intervalIntegral.integral_congr fun w _ ↦ show ((Γ * S) i j - M u w) * f u w =
            (Γ * S) i j * f u w - f u w * M u w by ring,
        intervalIntegral.integral_sub hGSf_int hfM_int, intervalIntegral.integral_const_mul,
        ← hg_int_eq u u hu hut hu le_rfl]
    have hfub := (MeasureTheory.integral_integral_swap (f := fun r w ↦ K (r, w)) hK_int).symm
    rw [hlhs, hrhs, hsub_int] at hfub
    linarith
  let μ := (volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))
  let K₂ : ℝ × ℝ → ℝ := {p : ℝ × ℝ | p.2 ≤ p.1}.indicator fun p ↦ f p.1 p.2 * M p.1 p.2
  have hM₂_cont : Continuous (fun p : ℝ × ℝ ↦ M p.1 p.2) :=
    (continuous_apply j).comp ((continuous_apply i).comp ((continuous_const.mul
      ((continuous_exp_neg_smul_main Γ).comp
        (continuous_fst.sub continuous_snd))).mul continuous_const))
  obtain ⟨CM₂, hCM₂⟩ :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := t)).prod (isCompact_Icc (a := (0 : ℝ)) (b := t)))
      |>.exists_bound_of_continuousOn hM₂_cont.continuousOn
  have hK₂_int : Integrable K₂ μ := by
    have hm_f : Measurable (fun p : ℝ × ℝ ↦ f p.1 p.2) :=
      measurable_const.mul (((measurable_fst.sub measurable_snd).pow_const (2 * H - 1)).sub
        ((measurable_const.sub measurable_snd).pow_const (2 * H - 1)))
    have hm_K₂ : Measurable K₂ :=
      (hm_f.mul hM₂_cont.measurable).indicator (measurableSet_le measurable_snd measurable_fst)
    refine ⟨hm_K₂.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    let C₀ : ℝ := |H| * max CM₂ 0
    have hC₀ : 0 ≤ C₀ := by positivity
    let b₁ : ℝ × ℝ → ℝ≥0∞ := fun p ↦
      ENNReal.ofReal (C₀ * ({p : ℝ × ℝ | p.2 ≤ p.1}.indicator
        (fun q ↦ (q.1 - q.2) ^ (2 * H - 1)) p))
    let b₂ : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (C₀ * (t - p.2) ^ (2 * H - 1))
    have hpt : ∀ᵐ p ∂μ, ‖K₂ p‖ₑ ≤ b₁ p + b₂ p := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with p hp1 hp2
      by_cases hwu : p.2 ≤ p.1
      · have h1_nn : 0 ≤ (p.1 - p.2) ^ (2 * H - 1) := Real.rpow_nonneg (sub_nonneg.mpr hwu) _
        have h2_nn : 0 ≤ (t - p.2) ^ (2 * H - 1) := Real.rpow_nonneg (sub_nonneg.mpr hp2.2) _
        have hM_le : |M p.1 p.2| ≤ max CM₂ 0 :=
          (hCM₂ p ⟨Ioc_subset_Icc_self hp1, Ioc_subset_Icc_self hp2⟩).trans (le_max_left CM₂ 0)
        have hK_eq : K₂ p = f p.1 p.2 * M p.1 p.2 := indicator_of_mem hwu _
        have hind_eq : ({p : ℝ × ℝ | p.2 ≤ p.1}.indicator
            (fun q ↦ (q.1 - q.2) ^ (2 * H - 1)) p) = (p.1 - p.2) ^ (2 * H - 1) :=
          indicator_of_mem hwu _
        rw [Real.eNorm_eq_ofReal_abs, hK_eq]
        dsimp only [b₁, b₂]
        rw [hind_eq, ← ENNReal.ofReal_add (mul_nonneg hC₀ h1_nn) (mul_nonneg hC₀ h2_nn)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc |f p.1 p.2 * M p.1 p.2|
            = |H| * |(p.1 - p.2) ^ (2 * H - 1) - (t - p.2) ^ (2 * H - 1)| * |M p.1 p.2| := by
              dsimp only [f]; rw [abs_mul, abs_mul]
          _ ≤ |H| * ((p.1 - p.2) ^ (2 * H - 1) + (t - p.2) ^ (2 * H - 1)) * max CM₂ 0 := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (abs_nonneg H)) hM_le (abs_nonneg _)
                (by positivity)
              exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg h1_nn, abs_of_nonneg h2_nn])
          _ = C₀ * (p.1 - p.2) ^ (2 * H - 1) + C₀ * (t - p.2) ^ (2 * H - 1) := by
              dsimp only [C₀]; ring
      · simp [K₂, hwu]
    have h2H_ne : (2 * H : ℝ) ≠ 0 := by positivity
    have hinner_pow (w : ℝ) (hw : w ∈ Ioc 0 t) :
        ∫⁻ u in Ioc 0 t, ENNReal.ofReal (C₀ * ({p : ℝ × ℝ | p.2 ≤ p.1}.indicator
          (fun q ↦ (q.1 - q.2) ^ (2 * H - 1)) (u, w))) ≤
          ENNReal.ofReal (C₀ * (t ^ (2 * H) / (2 * H))) := by
      have hinter : Ici w ∩ Ioc 0 t = Icc w t := by
        ext u; exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hw.1.trans_le h.1, h.2⟩⟩
      have hint_u : IntegrableOn (fun u ↦ C₀ * (u - w) ^ (2 * H - 1)) (Ioc w t) := by
        have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t - w)
          (r := 2 * H - 1) (by linarith)).comp_sub_right w
        simp only [zero_add, sub_add_cancel] at hi
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hw.2).mp hi).const_mul C₀
      have hval_u : ∫ u in Ioc w t, C₀ * (u - w) ^ (2 * H - 1) =
          C₀ * ((t - w) ^ (2 * H) / (2 * H)) := by
        rw [← intervalIntegral.integral_of_le hw.2, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_right (fun x ↦ x ^ (2 * H - 1)) w (a := w) (b := t),
          sub_self, integral_rpow (Or.inl (by linarith)), show 2 * H - 1 + 1 = 2 * H by ring,
          Real.zero_rpow h2H_ne, sub_zero]
      have hcongr : ∫⁻ u in Ioc 0 t, ENNReal.ofReal (C₀ * ({p : ℝ × ℝ | p.2 ≤ p.1}.indicator
          (fun q ↦ (q.1 - q.2) ^ (2 * H - 1)) (u, w))) =
          ∫⁻ u in Ioc w t, ENNReal.ofReal (C₀ * (u - w) ^ (2 * H - 1)) := by
        rw [show (fun u ↦ ENNReal.ofReal (C₀ * ({p : ℝ × ℝ | p.2 ≤ p.1}.indicator
              (fun q ↦ (q.1 - q.2) ^ (2 * H - 1)) (u, w)))) =
            (Ici w).indicator (fun u ↦ ENNReal.ofReal (C₀ * (u - w) ^ (2 * H - 1))) from
            funext fun u ↦ by by_cases h : w ≤ u <;> simp [h],
          lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
          hinter, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_u
        ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦
          mul_nonneg hC₀ (Real.rpow_nonneg (sub_nonneg.mpr hu.1.le) _)), hval_u]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (Real.rpow_le_rpow (sub_nonneg.mpr hw.2) (by linarith [hw.1])
          (by positivity)) (by positivity)) hC₀)
    have hb₁_lt : ∫⁻ p, b₁ p ∂μ < ⊤ := by
      have hm_b₁ : Measurable b₁ :=
        (measurable_const.mul (((measurable_fst.sub measurable_snd).pow_const (2 * H - 1)).indicator
          (measurableSet_le measurable_snd measurable_fst))).ennreal_ofReal
      rw [lintegral_prod _ hm_b₁.aemeasurable, lintegral_lintegral_swap hm_b₁.aemeasurable]
      refine (setLIntegral_mono' measurableSet_Ioc hinner_pow).trans_lt ?_
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioc_lt_top
    have hb₂_lt : ∫⁻ p, b₂ p ∂μ < ⊤ := by
      have hm_b₂ : Measurable b₂ :=
        (measurable_const.mul ((measurable_const.sub measurable_snd).pow_const (2 * H - 1)))
          |>.ennreal_ofReal
      rw [lintegral_prod _ hm_b₂.aemeasurable]
      have hconst_u : ∀ u, ∫⁻ w in Ioc 0 t, b₂ (u, w) ≤
          ENNReal.ofReal (C₀ * (t ^ (2 * H) / (2 * H))) := fun _ ↦ by
        have hint_w : IntegrableOn (fun w ↦ C₀ * (t - w) ^ (2 * H - 1)) (Ioc 0 t) := by
          have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
            (r := 2 * H - 1) (by linarith)).comp_sub_left t
          simp only [sub_zero, sub_self] at hi
          exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hi.symm).const_mul C₀
        have hval_w : ∫ w in Ioc 0 t, C₀ * (t - w) ^ (2 * H - 1) =
            C₀ * (t ^ (2 * H) / (2 * H)) := by
          rw [← intervalIntegral.integral_of_le ht, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_comp_sub_left (fun x ↦ x ^ (2 * H - 1)) t (a := 0) (b := t),
            sub_zero, sub_self, integral_rpow (Or.inl (by linarith)),
            show 2 * H - 1 + 1 = 2 * H by ring, Real.zero_rpow h2H_ne, sub_zero]
        rw [← ofReal_integral_eq_lintegral_ofReal hint_w
          ((ae_restrict_mem measurableSet_Ioc).mono fun w hw ↦
            mul_nonneg hC₀ (Real.rpow_nonneg (sub_nonneg.mpr hw.2) _)), hval_w]
      refine (setLIntegral_mono' measurableSet_Ioc fun u _ ↦ hconst_u u).trans_lt ?_
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioc_lt_top
    have hm_b₁ : Measurable b₁ :=
      (measurable_const.mul (((measurable_fst.sub measurable_snd).pow_const (2 * H - 1)).indicator
        (measurableSet_le measurable_snd measurable_fst))).ennreal_ofReal
    exact (lintegral_mono_ae hpt).trans_lt
      ((lintegral_add_left' hm_b₁.aemeasurable _).trans_lt
        (ENNReal.add_lt_top.mpr ⟨hb₁_lt, hb₂_lt⟩))
  have hlhs₂ : (∫ u in Ioc 0 t, ∫ w in Ioc 0 t, K₂ (u, w)) =
      ∫ u in (0 : ℝ)..t, ∫ w in (0 : ℝ)..u, f u w * M u w := by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hinter : Iic u ∩ Ioc 0 t = Ioc 0 u := by
      ext w; exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hu.2⟩⟩
    rw [show (fun w ↦ K₂ (u, w)) = (Iic u).indicator (fun w ↦ f u w * M u w) from
        funext fun w ↦ by simp [K₂, indicator],
      MeasureTheory.integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, hinter,
      ← intervalIntegral.integral_of_le hu.1.le]
  have hrhs₂ : (∫ w in Ioc 0 t, ∫ u in Ioc 0 t, K₂ (u, w)) =
      ∫ w in (0 : ℝ)..t, ∫ u in w..t, f u w * M u w := by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun w hw ↦ ?_
    have hinter : Ici w ∩ Ioc 0 t = Icc w t := by
      ext u; exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hw.1.trans_le h.1, h.2⟩⟩
    rw [show (fun u ↦ K₂ (u, w)) = (Ici w).indicator (fun u ↦ f u w * M u w) from
        funext fun u ↦ by simp [K₂, indicator],
      MeasureTheory.integral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici, hinter,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hw.2]
  have hinner_swap (w : ℝ) : (∫ u in w..t, f u w * M u w) =
      -H * ∫ r in (0 : ℝ)..(t - w),
        ((t - w) ^ (2 * H - 1) - r ^ (2 * H - 1)) * (S * Γ * NormedSpace.exp (-r • Γ)) i j := by
    let φ (r : ℝ) : ℝ :=
      H * (r ^ (2 * H - 1) - (t - w) ^ (2 * H - 1)) * (Γ * NormedSpace.exp (-r • Γ) * S) i j
    have hφ_eq (u : ℝ) : f u w * M u w = φ (u - w) := rfl
    have hsub := intervalIntegral.integral_comp_sub_right φ w (a := w) (b := t)
    rw [sub_self] at hsub
    rw [intervalIntegral.integral_congr fun u _ ↦ hφ_eq u, hsub,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    dsimp only [φ]
    have hSexp : Commute S (NormedSpace.exp (-r • Γ)) := (hcomm.symm.smul_right (-r)).exp_right
    rw [Matrix.mul_assoc Γ, ← hSexp.eq, ← Matrix.mul_assoc, hcomm.eq]
    ring
  have houter_eval : (∫ w in (0 : ℝ)..t, ∫ u in w..t, f u w * M u w) =
      -(S * fouDriftU H Γ t) i j := by
    simp_rw [hinner_swap]
    let ψ (s : ℝ) : ℝ :=
      -H * ∫ r in (0 : ℝ)..s,
        (s ^ (2 * H - 1) - r ^ (2 * H - 1)) * (S * Γ * NormedSpace.exp (-r • Γ)) i j
    have hsub := intervalIntegral.integral_comp_sub_left ψ t (a := 0) (b := t)
    rw [sub_zero, sub_self] at hsub
    change (∫ w in (0 : ℝ)..t, ψ (t - w)) = _
    rw [hsub]
    dsimp only [ψ]
    rw [intervalIntegral.integral_const_mul, fouDriftU_entry_eq hH Γ S ht i j, neg_mul]
    rfl
  have hg_cont : ContinuousOn (fun u ↦ g u u) (Icc 0 t) := by
    have h2H_pos : 0 < 2 * H := by positivity
    have h1 : ContinuousOn (fun u : ℝ ↦ u ^ (2 * H)) (Icc 0 t) :=
      continuousOn_id.rpow_const fun _ _ ↦ Or.inr h2H_pos.le
    have h2 : ContinuousOn (fun u : ℝ ↦ (t - u) ^ (2 * H)) (Icc 0 t) :=
      (continuous_const.sub continuous_id).continuousOn.rpow_const fun _ _ ↦ Or.inr h2H_pos.le
    refine (continuousOn_const.mul (((h1.sub continuousOn_const).add h2).sub ?_))
    exact ((continuous_id.sub continuous_id).continuousOn.rpow_const fun _ _ ↦ Or.inr h2H_pos.le)
  have hGSg_int : IntervalIntegrable (fun u ↦ (Γ * S) i j * g u u) volume 0 t :=
    (hg_cont.intervalIntegrable_of_Icc ht).const_mul _
  have hfwM_int : IntervalIntegrable (fun u ↦ ∫ w in (0 : ℝ)..u, f u w * M u w) volume 0 t := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr ?_
    refine hK₂_int.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hinter : Iic u ∩ Ioc 0 t = Ioc 0 u := by
      ext w; exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hu.2⟩⟩
    rw [show (fun w ↦ K₂ (u, w)) = (Iic u).indicator (fun w ↦ f u w * M u w) from
        funext fun w ↦ by simp [K₂, indicator],
      MeasureTheory.integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, hinter,
      ← intervalIntegral.integral_of_le hu.1.le]
  have hdMg_int : IntervalIntegrable (fun u ↦ ∫ r in (0 : ℝ)..u, dM u r * g u r) volume 0 t := by
    have hsub_int : IntervalIntegrable (fun u ↦
        (Γ * S) i j * g u u - ∫ w in (0 : ℝ)..u, f u w * M u w) volume 0 t :=
      hGSg_int.sub hfwM_int
    refine hsub_int.congr_ae ?_
    rw [uIoc_of_le ht]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    linarith [hinner_eq u hu.1.le hu.2]
  have hfub₂ : (∫ u in (0 : ℝ)..t, ∫ w in (0 : ℝ)..u, f u w * M u w) =
      -(S * fouDriftU H Γ t) i j := by
    rw [← hlhs₂, MeasureTheory.integral_integral_swap (f := fun u w ↦ K₂ (u, w)) hK₂_int,
      hrhs₂, houter_eval]
  have hdiff_int := intervalIntegral.integral_sub hGSg_int hdMg_int
  have hcongr : (∫ u in (0 : ℝ)..t, ((Γ * S) i j * g u u - ∫ r in (0 : ℝ)..u, dM u r * g u r)) =
      ∫ u in (0 : ℝ)..t, ∫ w in (0 : ℝ)..u, f u w * M u w :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le ht] at hu
      exact hinner_eq u hu.1 hu.2
  have hguu : (∫ u in (0 : ℝ)..t, g u u) =
      ∫ u in (0 : ℝ)..t, (1 / 2 : ℝ) * (u ^ (2 * H) - t ^ (2 * H) + (t - u) ^ (2 * H)) :=
    intervalIntegral.integral_congr fun u _ ↦ by
      dsimp only [g]; rw [sub_self, Real.zero_rpow (by positivity), sub_zero]
  rw [← hguu, ← intervalIntegral.integral_const_mul, ← hdiff_int, hcongr, hfub₂]

private lemma exp_neg_sub_mat {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ) (u r : ℝ) :
    NormedSpace.exp (-(u - r) • Γ) = NormedSpace.exp (-u • Γ) * NormedSpace.exp (r • Γ) := by
  rw [show -(u - r) • Γ = -u • Γ + r • Γ by rw [← add_smul]; congr 1; ring]
  exact NormedSpace.exp_add_of_commute ((Commute.refl Γ).smul_left (-u) |>.smul_right r)

private lemma continuous_mat_mulVec {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    {b : ℝ → (Fin d → ℝ)} (hb : Continuous b) : Continuous (fun r ↦ M.mulVec (b r)) :=
  (Matrix.mulVecLin M).toContinuousLinearMap.continuous.comp hb

private lemma continuous_exp_smul_frob {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (fun v : ℝ ↦ NormedSpace.exp (v • Γ)) :=
  NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

private lemma continuous_exp_neg_smul_frob {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (fun v : ℝ ↦ NormedSpace.exp (-v • Γ)) :=
  NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const)

private lemma continuous_exp_mul_mat_mulVec {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (Γ : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) {b : ℝ → (Fin d → ℝ)} (hb : Continuous b) :
    Continuous (fun r : ℝ ↦ (A * NormedSpace.exp ((c * r) • Γ) * B).mulVec (b r)) := by
  refine continuous_pi fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  refine continuous_finsetSum _ fun j _ ↦ Continuous.mul ?_ ((continuous_apply j).comp hb)
  refine continuous_finsetSum _ fun k _ ↦ Continuous.mul ?_ continuous_const
  refine continuous_finsetSum _ fun l _ ↦ continuous_const.mul
    ((continuous_apply k).comp ((continuous_apply l).comp
      ((continuous_exp_smul_frob Γ).comp (continuous_const.mul continuous_id))))

private lemma integrable_and_integral_fouCrossDB_entry {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {H : ℝ} (hH : 0 < H) (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    {B : ℝ → Ω → Fin d → ℝ} {P : Measure Ω}
    (hB : IsMultiDimFBM d H (fun r : ℝ≥0 ↦ B r) P) (hB_cont : ∀ ω : Ω, Continuous (B · ω))
    {t : ℝ} (ht : 0 ≤ t) (i j : Fin d) :
    Integrable (fun ω ↦ fouCrossDB Γ S x₀ (B · ω) (0, t) i j) P ∧
      ∫ ω, fouCrossDB Γ S x₀ (B · ω) (0, t) i j ∂P =
        (Γ * S) i j * (∫ u in (0 : ℝ)..t,
          (1 / 2 : ℝ) * (u ^ (2 * H) - t ^ (2 * H) + (t - u) ^ (2 * H))) -
          ∫ u in (0 : ℝ)..t, ∫ r in (0 : ℝ)..u,
            (Γ * Γ * NormedSpace.exp (-(u - r) • Γ) * S) i j *
              ((1 / 2 : ℝ) *
                (u ^ (2 * H) - t ^ (2 * H) + (t - r) ^ (2 * H) - (u - r) ^ (2 * H))) := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  let μ₁ := volume.restrict (Ioc 0 t)
  let μ₂ := μ₁.prod μ₁
  let c₀ (u : ℝ) : ℝ := (Γ * NormedSpace.exp (-u • Γ)).mulVec x₀ i
  let A_B (u : ℝ) (k : Fin d) : ℝ := (Γ * S) i k
  let A_C (u r : ℝ) (k : Fin d) : ℝ := (Γ * Γ * NormedSpace.exp (-(u - r) • Γ) * S) i k
  let hA_fn (ω : Ω) (u : ℝ) : ℝ := c₀ u * (B u ω j - B t ω j)
  let hB_fn (ω : Ω) (u : ℝ) : ℝ :=
    (∑ k : Fin d, (Γ * S) i k * B u ω k) * (B u ω j - B t ω j)
  let hC_fn (ω : Ω) (u : ℝ) : ℝ :=
    (∫ r in (0 : ℝ)..u, ∑ k : Fin d, A_C u r k * B r ω k) * (B u ω j - B t ω j)
  have hexp_x₀ : Continuous (fun u : ℝ ↦ (NormedSpace.exp (-u • Γ)).mulVec x₀) := by
    refine continuous_pi fun l ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun m _ ↦
      ((continuous_apply m).comp ((continuous_apply l).comp
        (continuous_exp_neg_smul_frob Γ))).mul continuous_const
  have hc₀_cont : Continuous c₀ := by
    refine ((continuous_apply i).comp (continuous_mat_mulVec Γ hexp_x₀)).congr fun u ↦ ?_
    simp [c₀, Matrix.mulVec_mulVec]
  have hpath_split (ω : Ω) (hB0 : B 0 ω = 0) :
      fouCrossDB Γ S x₀ (B · ω) (0, t) i j =
        (∫ u in (0 : ℝ)..t, hA_fn ω u) + (∫ u in (0 : ℝ)..t, hB_fn ω u) -
          (∫ u in (0 : ℝ)..t, hC_fn ω u) := by
    have hb := hB_cont ω
    have hx := continuous_fouProcess Γ S x₀ hb
    have hΓx := continuous_mat_mulVec Γ hx
    have hA_cont : Continuous (hA_fn ω) :=
      hc₀_cont.mul (((continuous_apply j).comp hb).sub continuous_const)
    have hB_cont_u : Continuous (hB_fn ω) :=
      (continuous_finsetSum _ fun k _ ↦ continuous_const.mul ((continuous_apply k).comp hb)).mul
        (((continuous_apply j).comp hb).sub continuous_const)
    have hC_int_cont : Continuous (fun u : ℝ ↦
        ∫ r in (0 : ℝ)..u, ∑ k : Fin d, A_C u r k * B r ω k) := by
      let g_r (r : ℝ) : Fin d → ℝ := (NormedSpace.exp (r • Γ) * S).mulVec (B r ω)
      have hg_r_cont : Continuous g_r := by
        simpa [g_r] using continuous_exp_mul_mat_mulVec 1 S Γ 1 hb
      have hprim : Continuous (fun u : ℝ ↦ ∫ r in (0 : ℝ)..u, g_r r) := continuous_pi fun m ↦ by
        exact (intervalIntegral.continuous_primitive
          (fun a b ↦ ((continuous_apply m).comp hg_r_cont).intervalIntegrable a b) 0).congr
            fun u ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) m
              |>.intervalIntegral_comp_comm (hg_r_cont.intervalIntegrable (μ := volume) 0 u))
      have houter_c : Continuous (fun u : ℝ ↦
          (Γ * Γ * NormedSpace.exp (-u • Γ)).mulVec (∫ r in (0 : ℝ)..u, g_r r) i) := by
        simp only [Matrix.mulVec, dotProduct]
        refine continuous_finsetSum _ fun l _ ↦ Continuous.mul ?_ ((continuous_apply l).comp hprim)
        exact (continuous_apply l).comp ((continuous_apply i).comp
          (continuous_const.mul (continuous_exp_neg_smul_frob Γ)))
      refine houter_c.congr fun u ↦ ?_
      let L_mat := (Matrix.mulVecLin (Γ * Γ * NormedSpace.exp (-u • Γ))).toContinuousLinearMap
      let L_proj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i
      have hL_mat := L_mat.intervalIntegral_comp_comm
        (hg_r_cont.intervalIntegrable (μ := volume) 0 u)
      have hL_proj : L_proj (∫ r in (0 : ℝ)..u, L_mat (g_r r)) =
          ∫ r in (0 : ℝ)..u, L_proj (L_mat (g_r r)) :=
        (L_proj.intervalIntegral_comp_comm
          ((L_mat.continuous.comp hg_r_cont).intervalIntegrable (μ := volume) 0 u)).symm
      change L_proj (L_mat (∫ r in (0 : ℝ)..u, g_r r)) = _
      rw [← hL_mat, hL_proj]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      change ((Γ * Γ * NormedSpace.exp (-u • Γ)).mulVec
        ((NormedSpace.exp (r • Γ) * S).mulVec (B r ω))) i = _
      rw [Matrix.mulVec_mulVec, show Γ * Γ * NormedSpace.exp (-u • Γ) *
          (NormedSpace.exp (r • Γ) * S) = Γ * Γ * NormedSpace.exp (-(u - r) • Γ) * S by
        rw [exp_neg_sub_mat Γ u r]; simp only [Matrix.mul_assoc]]
      simp [A_C, Matrix.mulVec, dotProduct]
    have hC_cont_u : Continuous (hC_fn ω) :=
      hC_int_cont.mul (((continuous_apply j).comp hb).sub continuous_const)
    have hpt_u (u : ℝ) :
        Γ.mulVec (fouProcess Γ S x₀ (fun r _ ↦ B r ω) u ()) i * (B u ω j - B t ω j) =
          hA_fn ω u + hB_fn ω u - hC_fn ω u := by
      have hker_cont : Continuous (fun r : ℝ ↦
          (Γ * NormedSpace.exp (-(u - r) • Γ) * S).mulVec (B r ω)) :=
        (continuous_exp_mul_mat_mulVec (Γ * NormedSpace.exp (-u • Γ)) S Γ 1 hb).congr fun r ↦ by
          rw [one_mul, Matrix.mul_assoc Γ, Matrix.mul_assoc, ← exp_neg_sub_mat Γ u r,
            ← Matrix.mul_assoc]
      let L_Γ := (Matrix.mulVecLin Γ).toContinuousLinearMap
      let L_proj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i
      have hL1 := L_Γ.intervalIntegral_comp_comm
        (hker_cont.intervalIntegrable (μ := volume) 0 u)
      have hL2 : L_proj (∫ r in (0 : ℝ)..u,
            L_Γ ((Γ * NormedSpace.exp (-(u - r) • Γ) * S).mulVec (B r ω))) =
          ∫ r in (0 : ℝ)..u,
            L_proj (L_Γ ((Γ * NormedSpace.exp (-(u - r) • Γ) * S).mulVec (B r ω))) :=
        (L_proj.intervalIntegral_comp_comm
          ((L_Γ.continuous.comp hker_cont).intervalIntegrable (μ := volume) 0 u)).symm
      have hint_eq : Γ.mulVec (∫ r in (0 : ℝ)..u,
            (Γ * NormedSpace.exp (-(u - r) • Γ) * S).mulVec (B r ω)) i =
          ∫ r in (0 : ℝ)..u, ∑ k : Fin d, A_C u r k * B r ω k := by
        change L_proj (L_Γ (∫ r in (0 : ℝ)..u,
          (Γ * NormedSpace.exp (-(u - r) • Γ) * S).mulVec (B r ω))) = _
        rw [← hL1, hL2]
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        change (Γ.mulVec ((Γ * NormedSpace.exp (-(u - r) • Γ) * S).mulVec (B r ω))) i = _
        rw [Matrix.mulVec_mulVec]
        simp [A_C, Matrix.mulVec, dotProduct, Matrix.mul_assoc]
      rw [fouProcess_apply, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Pi.sub_apply, Pi.add_apply, hint_eq]
      dsimp only [hA_fn, hB_fn, hC_fn, c₀]
      simp only [Matrix.mulVec, dotProduct]
      ring
    have hint_sub := intervalIntegral.integral_sub
      ((hA_cont.add hB_cont_u).intervalIntegrable (μ := volume) 0 t)
      (hC_cont_u.intervalIntegrable (μ := volume) 0 t)
    have hint_add := intervalIntegral.integral_add
      (hA_cont.intervalIntegrable (μ := volume) 0 t)
      (hB_cont_u.intervalIntegrable (μ := volume) 0 t)
    dsimp only [Pi.add_apply, Pi.sub_apply] at hint_sub hint_add
    rw [fouCrossDB_entry_eq_integral Γ S x₀ hb hB0 t i j,
      intervalIntegral.integral_congr fun u _ ↦ hpt_u u]
    linarith
  obtain ⟨Cc, hCc⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn
    hc₀_cont.continuousOn
  have hBt_meas : AEStronglyMeasurable (fun p : ℝ × Ω ↦ B t p.2 j) (μ₁.prod P) :=
    ((hasGaussianLaw_eval_coord hB ⟨t, ht⟩ j).aemeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd).aestronglyMeasurable
  have hBu_meas (k : Fin d) : AEStronglyMeasurable (fun p : ℝ × Ω ↦ B p.1.toNNReal p.2 k)
      (μ₁.prod P) :=
    aestronglyMeasurable_isMultiDimFBM_prod_Ioc hB ht k
  have hμ₁_fin : μ₁ univ < ⊤ := by simp [μ₁]
  have hsub_sq_le (u : ℝ) (hu : u ∈ Ioc 0 t) :
      ∫ ω, (B u.toNNReal ω j - B t ω j) ^ 2 ∂P ≤ t ^ (2 * H) := by
    have hsq := integral_coord_sub_sq_of_isMultiDimFBM hB u.toNNReal ⟨t, ht⟩ j
    change ∫ ω, (B u.toNNReal ω j - B t ω j) ^ 2 ∂P = |(u.toNNReal : ℝ) - t| ^ (2 * H) at hsq
    rw [hsq, Real.coe_toNNReal u hu.1.le, show u - t = -(t - u) by ring, abs_neg,
      abs_of_nonneg (sub_nonneg.mpr hu.2)]
    exact Real.rpow_le_rpow (sub_nonneg.mpr hu.2) (by linarith [hu.1]) (by positivity)
  have hcoord_sq_le (u : ℝ) (hu : u ∈ Ioc 0 t) (k : Fin d) :
      ∫ ω, B u.toNNReal ω k ^ 2 ∂P ≤ t ^ (2 * H) := by
    have hsq := integral_coord_mul_of_isMultiDimFBM hB u.toNNReal u.toNNReal k k
    change ∫ ω, B u.toNNReal ω k * B u.toNNReal ω k ∂P =
      if k = k then fbmCov H u.toNNReal u.toNNReal else 0 at hsq
    simp only [← sq, ↓reduceIte, ← twoSidedFBMCov_coe_nnreal,
      Real.coe_toNNReal u hu.1.le, twoSidedFBMCov_self hB.hurst_pos.ne',
      abs_of_nonneg hu.1.le] at hsq
    rw [Real.coe_toNNReal u hu.1.le, hsq]
    exact Real.rpow_le_rpow hu.1.le hu.2 (by positivity : 0 ≤ 2 * H)
  let fA (p : ℝ × Ω) : ℝ := c₀ p.1 * (B p.1.toNNReal p.2 j - B t p.2 j)
  have hA_prod_int : Integrable fA (μ₁.prod P) := by
    have hm : AEStronglyMeasurable fA (μ₁.prod P) :=
      (hc₀_cont.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul ((hBu_meas j).sub hBt_meas)
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm.eNorm]
    have hA_ae : (fun u : ℝ ↦ ∫⁻ ω, ‖fA (u, ω)‖ₑ ∂P) ≤ᵐ[μ₁]
        fun _ ↦ ENNReal.ofReal (max Cc 0 * ((1 + t ^ (2 * H)) / 2)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hc_le : |c₀ u| ≤ max Cc 0 := (hCc u ⟨hu.1.le, hu.2⟩).trans (le_max_left Cc 0)
      have h1 : (fun ω ↦ ‖fA (u, ω)‖ₑ) =
          fun ω ↦ ‖|c₀ u| * ((1 : ℝ) * (B u.toNNReal ω j - B t ω j))‖ₑ := by
        ext ω; simp [fA, Real.eNorm_eq_ofReal_abs]
      rw [h1]
      have hmem_diff : MemLp (fun ω ↦ B u.toNNReal ω j - B t ω j) 2 P :=
        (memLp_two_coord_eval hB u.toNNReal j).sub (memLp_two_coord_eval hB ⟨t, ht⟩ j)
      refine (lintegral_enorm_const_mul_le (abs_nonneg _) (memLp_const 1) hmem_diff).trans ?_
      simp only [one_pow, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
        one_smul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul hc_le (by linarith [hsub_sq_le u hu])
        (by positivity) (le_max_right Cc 0))
    refine (lintegral_mono_ae hA_ae).trans_lt ?_
    rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ₁_fin
  have hA_int_eq (ω : Ω) : (∫ u, fA (u, ω) ∂μ₁) = ∫ u in (0 : ℝ)..t, hA_fn ω u := by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    dsimp only [fA, hA_fn]; rw [Real.coe_toNNReal u hu.1.le]
  have hA_integrable : Integrable (fun ω ↦ ∫ u in (0 : ℝ)..t, hA_fn ω u) P :=
    hA_prod_int.integral_prod_right.congr (.of_forall hA_int_eq)
  have hA_expect : ∫ ω, (∫ u in (0 : ℝ)..t, hA_fn ω u) ∂P = 0 := by
    simp_rw [← hA_int_eq]
    rw [← integral_integral_swap (f := fun u ω ↦ fA (u, ω)) hA_prod_int]
    refine setIntegral_eq_zero_of_forall_eq_zero fun u _ ↦ ?_
    dsimp only [fA]
    have hint_t := hB.integral_eval ⟨t, ht⟩ j
    change ∫ ω, B t ω j ∂P = 0 at hint_t
    have hint_t_int : Integrable (fun ω ↦ B t ω j) P :=
      (hasGaussianLaw_eval_coord hB ⟨t, ht⟩ j).integrable
    rw [integral_const_mul, integral_sub ((hasGaussianLaw_eval_coord hB u.toNNReal j).integrable)
      hint_t_int, hB.integral_eval u.toNNReal j, hint_t, sub_self, mul_zero]
  let fBk (k : Fin d) (p : ℝ × Ω) : ℝ :=
    (Γ * S) i k * (B p.1.toNNReal p.2 k * (B p.1.toNNReal p.2 j - B t p.2 j))
  let fB (p : ℝ × Ω) : ℝ := ∑ k : Fin d, fBk k p
  have hB_prod_int : Integrable fB (μ₁.prod P) := by
    refine integrable_finsetSum _ fun k _ ↦ ?_
    have hm : AEStronglyMeasurable (fBk k) (μ₁.prod P) :=
      aestronglyMeasurable_const.mul ((hBu_meas k).mul ((hBu_meas j).sub hBt_meas))
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm.eNorm]
    have hB_ae : (fun u : ℝ ↦ ∫⁻ ω, ‖fBk k (u, ω)‖ₑ ∂P) ≤ᵐ[μ₁]
        fun _ ↦ ENNReal.ofReal (|(Γ * S) i k| * t ^ (2 * H)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have h1 : (fun ω ↦ ‖fBk k (u, ω)‖ₑ) =
          fun ω ↦ ‖|(Γ * S) i k| * (B u.toNNReal ω k * (B u.toNNReal ω j - B t ω j))‖ₑ := by
        ext ω; simp [fBk, Real.eNorm_eq_ofReal_abs]
      rw [h1]
      have hmem_diff : MemLp (fun ω ↦ B u.toNNReal ω j - B t ω j) 2 P :=
        (memLp_two_coord_eval hB u.toNNReal j).sub (memLp_two_coord_eval hB ⟨t, ht⟩ j)
      refine (lintegral_enorm_const_mul_le (abs_nonneg _)
        (memLp_two_coord_eval hB u.toNNReal k) hmem_diff).trans ?_
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (by linarith [hcoord_sq_le u hu k, hsub_sq_le u hu]) (abs_nonneg _))
    refine (lintegral_mono_ae hB_ae).trans_lt ?_
    rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ₁_fin
  have hB_int_eq (ω : Ω) : (∫ u, fB (u, ω) ∂μ₁) = ∫ u in (0 : ℝ)..t, hB_fn ω u := by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    dsimp only [fB, fBk, hB_fn]
    rw [Real.coe_toNNReal u hu.1.le]
    simp [Finset.sum_mul, mul_assoc]
  have hB_integrable : Integrable (fun ω ↦ ∫ u in (0 : ℝ)..t, hB_fn ω u) P :=
    hB_prod_int.integral_prod_right.congr (.of_forall hB_int_eq)
  have hB_expect : ∫ ω, (∫ u in (0 : ℝ)..t, hB_fn ω u) ∂P =
      (Γ * S) i j * (∫ u in (0 : ℝ)..t,
        (1 / 2 : ℝ) * (u ^ (2 * H) - t ^ (2 * H) + (t - u) ^ (2 * H))) := by
    simp_rw [← hB_int_eq]
    rw [← integral_integral_swap (f := fun u ω ↦ fB (u, ω)) hB_prod_int,
      intervalIntegral.integral_of_le ht, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hfBk_int (k : Fin d) : Integrable (fun ω ↦ fBk k (u, ω)) P :=
      ((memLp_two_coord_eval hB u.toNNReal k).integrable_mul
        ((memLp_two_coord_eval hB u.toNNReal j).sub
          (memLp_two_coord_eval hB ⟨t, ht⟩ j))).const_mul _
    have hsum : ∫ ω, fB (u, ω) ∂P = ∑ k : Fin d, ∫ ω, fBk k (u, ω) ∂P :=
      integral_finsetSum _ fun k _ ↦ hfBk_int k
    rw [hsum]
    have hterm (k : Fin d) : ∫ ω, fBk k (u, ω) ∂P =
        if k = j then (Γ * S) i j * ((1 / 2 : ℝ) * (u ^ (2 * H) - t ^ (2 * H) + (t - u) ^ (2 * H)))
        else 0 := by
      dsimp only [fBk]
      rw [integral_const_mul, Real.coe_toNNReal u hu.1.le]
      have hmul := integral_coord_mul_sub_of_isMultiDimFBM hB hu.1.le le_rfl hu.2 k j
      rw [sub_self, Real.zero_rpow (mul_ne_zero two_ne_zero hH.ne'), sub_zero] at hmul
      rw [hmul]; split_ifs with hkj
      · subst hkj; rfl
      · simp
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hAC_cont (k : Fin d) : Continuous (fun ur : ℝ × ℝ ↦ A_C ur.1 ur.2 k) := by
    refine (continuous_apply k).comp ((continuous_apply i).comp ?_)
    have hexp_ur : Continuous (fun ur : ℝ × ℝ ↦ NormedSpace.exp (-(ur.1 - ur.2) • Γ)) :=
      (continuous_exp_neg_smul_frob Γ).comp (continuous_fst.sub continuous_snd)
    exact ((continuous_const.mul hexp_ur).mul continuous_const)
  have hCA_ex (k : Fin d) : ∃ C : ℝ, ∀ ur ∈ Icc (0 : ℝ) t ×ˢ Icc (0 : ℝ) t, |A_C ur.1 ur.2 k| ≤ C :=
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hAC_cont k).continuousOn
  choose CA hCA using hCA_ex
  let S_le : Set ((ℝ × ℝ) × Ω) := {q : (ℝ × ℝ) × Ω | q.1.2 ≤ q.1.1}
  have hS_le : MeasurableSet S_le :=
    measurableSet_le (measurable_snd.comp measurable_fst) (measurable_fst.comp measurable_fst)
  let fCk (k : Fin d) (q : (ℝ × ℝ) × Ω) : ℝ :=
    S_le.indicator (fun q ↦ A_C q.1.1 q.1.2 k *
      (B q.1.2.toNNReal q.2 k * (B q.1.1.toNNReal q.2 j - B t q.2 j))) q
  let fC (q : (ℝ × ℝ) × Ω) : ℝ := ∑ k : Fin d, fCk k q
  have hC_prod_int : Integrable fC (μ₂.prod P) := by
    have : IsFiniteMeasure μ₁ := ⟨hμ₁_fin⟩
    have hμ₂_fin : μ₂ univ < ⊤ := measure_lt_top μ₂ univ
    refine integrable_finsetSum _ fun k _ ↦ ?_
    have hBr : AEStronglyMeasurable (fun q : (ℝ × ℝ) × Ω ↦ B q.1.2.toNNReal q.2 k) (μ₂.prod P) :=
      (hBu_meas k).comp_quasiMeasurePreserving (qmp_prod_snd_snd μ₁ μ₁ P)
    have hBu2 : AEStronglyMeasurable (fun q : (ℝ × ℝ) × Ω ↦ B q.1.1.toNNReal q.2 j)
        (μ₂.prod P) :=
      (hBu_meas j).comp_quasiMeasurePreserving (qmp_prod_fst_snd μ₁ μ₁ P)
    have hBt2 : AEStronglyMeasurable (fun q : (ℝ × ℝ) × Ω ↦ B t q.2 j) (μ₂.prod P) :=
      ((hasGaussianLaw_eval_coord hB ⟨t, ht⟩ j).aemeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).aestronglyMeasurable
    have hAC_m : AEStronglyMeasurable (fun q : (ℝ × ℝ) × Ω ↦ A_C q.1.1 q.1.2 k) (μ₂.prod P) :=
      (hAC_cont k).aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst
    have hm : AEStronglyMeasurable (fCk k) (μ₂.prod P) :=
      (hAC_m.mul (hBr.mul (hBu2.sub hBt2))).indicator hS_le
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm.eNorm]
    have hC_ae : (fun ur : ℝ × ℝ ↦ ∫⁻ ω, ‖fCk k (ur, ω)‖ₑ ∂P) ≤ᵐ[μ₂]
        fun _ ↦ ENNReal.ofReal (max (CA k) 0 * t ^ (2 * H)) := by
      have hae_ur : ∀ᵐ ur : ℝ × ℝ ∂μ₂, ur.1 ∈ Ioc 0 t ∧ ur.2 ∈ Ioc 0 t :=
        (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).and
          (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc))
      filter_upwards [hae_ur] with ur ⟨hu, hr⟩
      by_cases hru : ur.2 ≤ ur.1
      · have hc_le : |A_C ur.1 ur.2 k| ≤ max (CA k) 0 :=
          (hCA k ur ⟨⟨hu.1.le, hu.2⟩, ⟨hr.1.le, hr.2⟩⟩).trans (le_max_left _ 0)
        have h1 : (fun ω ↦ ‖fCk k (ur, ω)‖ₑ) = fun ω ↦
            ‖|A_C ur.1 ur.2 k| * (B ur.2.toNNReal ω k *
              (B ur.1.toNNReal ω j - B t ω j))‖ₑ := by
          ext ω
          simp [fCk, S_le, indicator_of_mem (show (ur, ω) ∈ S_le from hru),
            Real.eNorm_eq_ofReal_abs]
        rw [h1]
        have hmem_diff : MemLp (fun ω ↦ B ur.1.toNNReal ω j - B t ω j) 2 P :=
          (memLp_two_coord_eval hB ur.1.toNNReal j).sub (memLp_two_coord_eval hB ⟨t, ht⟩ j)
        refine (lintegral_enorm_const_mul_le (abs_nonneg _)
          (memLp_two_coord_eval hB ur.2.toNNReal k) hmem_diff).trans ?_
        exact ENNReal.ofReal_le_ofReal (mul_le_mul hc_le
          (by linarith [hcoord_sq_le ur.2 hr k, hsub_sq_le ur.1 hu])
          (by positivity) (le_max_right _ 0))
      · have h0 : ∀ ω, ‖fCk k (ur, ω)‖ₑ = 0 := fun ω ↦ by
          simp [fCk, S_le, indicator_of_notMem (show (ur, ω) ∉ S_le from hru)]
        simp_rw [h0, lintegral_zero]; exact bot_le
    refine (lintegral_mono_ae hC_ae).trans_lt ?_
    rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ₂_fin
  have hC_int_ae : ∀ᵐ ω ∂P, (∫ ur, fC (ur, ω) ∂μ₂) = ∫ u in (0 : ℝ)..t, hC_fn ω u := by
    filter_upwards [hC_prod_int.prod_left_ae] with ω hω_int
    rw [integral_prod (fun ur ↦ fC (ur, ω)) hω_int, intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hr_eq : (fun r ↦ fC ((u, r), ω)) = (Iic u).indicator
        (fun r ↦ ∑ k : Fin d, A_C u r k * (B r.toNNReal ω k * (B u.toNNReal ω j - B t ω j))) := by
      ext r; by_cases hru : r ≤ u
      · simp [fC, fCk, S_le, indicator_of_mem (show ((u, r), ω) ∈ S_le from hru),
          indicator_of_mem (show r ∈ Iic u from hru)]
      · simp [fC, fCk, S_le, indicator_of_notMem (show ((u, r), ω) ∉ S_le from hru),
          indicator_of_notMem (show r ∉ Iic u from hru)]
    have hinter : Iic u ∩ Ioc 0 t = Ioc 0 u := by
      ext r; exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hu.2⟩⟩
    rw [hr_eq, MeasureTheory.integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, hinter,
      ← intervalIntegral.integral_of_le hu.1.le]
    dsimp only [hC_fn]
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hu.1.le] at hr
    rw [Real.coe_toNNReal r hr.1, Real.coe_toNNReal u hu.1.le]
    simp only [Finset.sum_mul, mul_assoc]
  have hC_integrable : Integrable (fun ω ↦ ∫ u in (0 : ℝ)..t, hC_fn ω u) P :=
    hC_prod_int.integral_prod_right.congr hC_int_ae
  have hC_expect : ∫ ω, (∫ u in (0 : ℝ)..t, hC_fn ω u) ∂P =
      ∫ u in (0 : ℝ)..t, ∫ r in (0 : ℝ)..u,
        (Γ * Γ * NormedSpace.exp (-(u - r) • Γ) * S) i j *
          ((1 / 2 : ℝ) * (u ^ (2 * H) - t ^ (2 * H) + (t - r) ^ (2 * H) - (u - r) ^ (2 * H))) := by
    rw [← integral_congr_ae hC_int_ae,
      ← integral_integral_swap (f := fun ur ω ↦ fC (ur, ω)) hC_prod_int,
      integral_prod _ hC_prod_int.integral_prod_left, intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hr_inner (r : ℝ) : ∫ ω, fC ((u, r), ω) ∂P =
        if r ≤ u then ∑ k : Fin d, A_C u r k *
          (∫ ω, B r.toNNReal ω k * (B u.toNNReal ω j - B t ω j) ∂P) else 0 := by
      by_cases hru : r ≤ u
      · simp only [hru, ↓reduceIte]
        have hfC_eq : (fun ω ↦ fC ((u, r), ω)) = fun ω ↦ ∑ k : Fin d, A_C u r k *
            (B r.toNNReal ω k * (B u.toNNReal ω j - B t ω j)) := by
          ext ω; simp [fC, fCk, S_le, indicator_of_mem (show ((u, r), ω) ∈ S_le from hru)]
        have hk_int (k : Fin d) : Integrable (fun ω ↦
            A_C u r k * (B r.toNNReal ω k * (B u.toNNReal ω j - B t ω j))) P :=
          ((memLp_two_coord_eval hB r.toNNReal k).integrable_mul
            ((memLp_two_coord_eval hB u.toNNReal j).sub
              (memLp_two_coord_eval hB ⟨t, ht⟩ j))).const_mul _
        rw [hfC_eq, integral_finsetSum _ fun k _ ↦ hk_int k]
        exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
      · simp only [hru, ↓reduceIte]
        have hfC_eq : ∀ ω, fC ((u, r), ω) = 0 := fun ω ↦ by
          simp [fC, fCk, S_le, indicator_of_notMem (show ((u, r), ω) ∉ S_le from hru)]
        simp_rw [hfC_eq, integral_zero]
    have hμ₁_eq : (∫ r, (∫ ω, fC ((u, r), ω) ∂P) ∂μ₁) =
        ∫ r in Ioc 0 u, A_C u r j *
          ((1 / 2 : ℝ) * (u ^ (2 * H) - t ^ (2 * H) + (t - r) ^ (2 * H) - (u - r) ^ (2 * H))) := by
      have hinter : Iic u ∩ Ioc 0 t = Ioc 0 u := by
        ext r; exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans hu.2⟩⟩
      have hcon : (fun r ↦ ∫ ω, fC ((u, r), ω) ∂P) = (Iic u).indicator (fun r ↦
          ∑ k : Fin d, A_C u r k *
            (∫ ω, B r.toNNReal ω k * (B u.toNNReal ω j - B t ω j) ∂P)) := by
        ext r; rw [hr_inner r]; by_cases hru : r ≤ u <;> simp [indicator, hru]
      rw [hcon, MeasureTheory.integral_indicator measurableSet_Iic,
        Measure.restrict_restrict measurableSet_Iic, hinter]
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      have hterm (k : Fin d) : A_C u r k *
          (∫ ω, B r.toNNReal ω k * (B u.toNNReal ω j - B t ω j) ∂P) =
          if k = j then A_C u r j *
            ((1 / 2 : ℝ) * (u ^ (2 * H) - t ^ (2 * H) + (t - r) ^ (2 * H) - (u - r) ^ (2 * H)))
          else 0 := by
        rw [Real.coe_toNNReal r hr.1.le, Real.coe_toNNReal u hu.1.le,
          integral_coord_mul_sub_of_isMultiDimFBM hB hr.1.le hr.2 hu.2 k j]
        split_ifs with hkj
        · subst hkj; rfl
        · simp
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hμ₁_eq, ← intervalIntegral.integral_of_le hu.1.le]
  have hcomb_int : Integrable (fun ω ↦ (∫ u in (0 : ℝ)..t, hA_fn ω u) +
      (∫ u in (0 : ℝ)..t, hB_fn ω u) - ∫ u in (0 : ℝ)..t, hC_fn ω u) P :=
    (hA_integrable.add hB_integrable).sub hC_integrable
  have hae_eq : (fun ω ↦ fouCrossDB Γ S x₀ (B · ω) (0, t) i j) =ᵐ[P]
      fun ω ↦ (∫ u in (0 : ℝ)..t, hA_fn ω u) +
        (∫ u in (0 : ℝ)..t, hB_fn ω u) - ∫ u in (0 : ℝ)..t, hC_fn ω u := by
    filter_upwards [ae_zero_at_zero_of_isMultiDimFBM hB] with ω hB0
    exact hpath_split ω hB0
  have hAB_int : Integrable (fun ω ↦ (∫ u in (0 : ℝ)..t, hA_fn ω u) +
      ∫ u in (0 : ℝ)..t, hB_fn ω u) P := hA_integrable.add hB_integrable
  refine ⟨hcomb_int.congr hae_eq.symm, ?_⟩
  rw [integral_congr_ae hae_eq, integral_sub hAB_int hC_integrable,
    integral_add hA_integrable hB_integrable, hA_expect, hB_expect, hC_expect, zero_add]

end FrobeniusMain

/-- **Integrability of `fouRoughIntegralXDB` entries** (`arXiv:1803.11039v3`, Section 2.4). -/
theorem integrable_fouRoughIntegralXDB_entry {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    (hH : 0 < H) (Γ S : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    {B : ℝ → Ω → Fin d → ℝ} {𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω}
    (hB : IsMultiDimFBM d H (fun r : ℝ≥0 ↦ B r) P) (hB_cont : ∀ ω : Ω, Continuous (B · ω))
    (hLift : IsGaussianRoughPathLift d H B 𝔹 P) {t : ℝ} (ht : 0 ≤ t) (i j : Fin d) :
    Integrable (fun ω ↦ fouRoughIntegralXDB Γ S x₀ (B · ω) (𝔹 · ω) t i j) P := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨hDB_int, _⟩ := integrable_and_integral_fouCrossDB_entry hH Γ S x₀ hB hB_cont ht i j
  have h1_int : Integrable (fun ω ↦
      fouProcess Γ S x₀ (fun r _ ↦ B r ω) 0 () i * (B t ω j - B 0 ω j)) P := by
    have h0 : Integrable (fun ω ↦ x₀ i * B t ω j) P :=
      ((hasGaussianLaw_eval_coord hB ⟨t, ht⟩ j).integrable).const_mul (x₀ i)
    refine h0.congr ?_
    filter_upwards [ae_zero_at_zero_of_isMultiDimFBM hB] with ω hB0
    rw [fouProcess_zero_time Γ S x₀ (ω := ()) hB0]
    simp [hB0]
  have h2_int : Integrable (fun ω ↦ ∑ k : Fin d, S i k * 𝔹 (0, t) ω k j) P :=
    integrable_finsetSum _ fun k _ ↦
      ((hLift.inWienerChaos_two le_rfl ht k j).2.1.integrable one_le_two).const_mul _
  have hdecomp : (fun ω ↦ fouRoughIntegralXDB Γ S x₀ (B · ω) (𝔹 · ω) t i j) =
      fun ω ↦ (fouProcess Γ S x₀ (fun r _ ↦ B r ω) 0 () i * (B t ω j - B 0 ω j) +
        ∑ k : Fin d, S i k * 𝔹 (0, t) ω k j) + fouCrossDB Γ S x₀ (B · ω) (0, t) i j := by
    ext ω
    simp [fouRoughIntegralXDB_apply, fouCrossXB_apply, matrixOuterProd_apply, Matrix.mul_apply,
      add_assoc]
    ring
  rw [hdecomp]
  exact (h1_int.add h2_int).add hDB_int

/-- **Exact Stratonovich rough integral expectation (entrywise)** (`arXiv:1803.11039v3`, Sec. 2.4):
`𝔼[(∫_0^t X_s ⊗ ∘ d_{R_1} B^{H,Str})_{ij}] = (Σ φ^γ(t))_{ij}` when `Commute Γ Σ`. -/
theorem integral_fouRoughIntegralXDB_entry_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    (hH : 0 < H) (Γ S : Matrix (Fin d) (Fin d) ℝ) (hcomm : Commute Γ S) (x₀ : Fin d → ℝ)
    {B : ℝ → Ω → Fin d → ℝ} {𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω}
    (hB : IsMultiDimFBM d H (fun r : ℝ≥0 ↦ B r) P) (hB_cont : ∀ ω : Ω, Continuous (B · ω))
    (hLift : IsGaussianRoughPathLift d H B 𝔹 P) {t : ℝ} (ht : 0 ≤ t) (i j : Fin d) :
    ∫ ω, fouRoughIntegralXDB Γ S x₀ (B · ω) (𝔹 · ω) t i j ∂P =
      (S * fouItoCorrection H Γ t) i j := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨hDB_int, hDB_eq⟩ := integrable_and_integral_fouCrossDB_entry hH Γ S x₀ hB hB_cont ht i j
  have h1_ae : (fun ω ↦ fouProcess Γ S x₀ (fun r _ ↦ B r ω) 0 () i * (B t ω j - B 0 ω j)) =ᵐ[P]
      fun ω ↦ x₀ i * B t ω j := by
    filter_upwards [ae_zero_at_zero_of_isMultiDimFBM hB] with ω hB0
    rw [fouProcess_zero_time Γ S x₀ (ω := ()) hB0]
    simp [hB0]
  have h1_int : Integrable (fun ω ↦
      fouProcess Γ S x₀ (fun r _ ↦ B r ω) 0 () i * (B t ω j - B 0 ω j)) P := by
    have h0 : Integrable (fun ω ↦ x₀ i * B t ω j) P :=
      ((hasGaussianLaw_eval_coord hB ⟨t, ht⟩ j).integrable).const_mul (x₀ i)
    exact h0.congr h1_ae.symm
  have h1_eq : ∫ ω, fouProcess Γ S x₀ (fun r _ ↦ B r ω) 0 () i * (B t ω j - B 0 ω j) ∂P = 0 := by
    have hint_t := hB.integral_eval ⟨t, ht⟩ j
    change ∫ ω, B t ω j ∂P = 0 at hint_t
    rw [integral_congr_ae h1_ae, integral_const_mul, hint_t, mul_zero]
  have h2_int : Integrable (fun ω ↦ ∑ k : Fin d, S i k * 𝔹 (0, t) ω k j) P :=
    integrable_finsetSum _ fun k _ ↦
      ((hLift.inWienerChaos_two le_rfl ht k j).2.1.integrable one_le_two).const_mul _
  have h2_eq : ∫ ω, (∑ k : Fin d, S i k * 𝔹 (0, t) ω k j) ∂P =
      S i j * ((1 / 2 : ℝ) * t ^ (2 * H)) := by
    rw [integral_finsetSum _ fun k _ ↦
      ((hLift.inWienerChaos_two le_rfl ht k j).2.1.integrable one_le_two).const_mul _]
    have hterm (k : Fin d) : ∫ ω, S i k * 𝔹 (0, t) ω k j ∂P =
        if k = j then S i j * ((1 / 2 : ℝ) * t ^ (2 * H)) else 0 := by
      rw [integral_const_mul, hLift.integral_eval le_rfl ht k j]
      by_cases hkj : k = j
      · subst hkj
        have hsq := integral_coord_sub_sq_of_isMultiDimFBM hB ⟨t, ht⟩ 0 k
        change ∫ ω, (B t ω k - B 0 ω k) ^ 2 ∂P = |t - 0| ^ (2 * H) at hsq
        rw [sub_zero, abs_of_nonneg ht] at hsq
        simp [hsq]
      · simp [hkj]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hdecomp : (fun ω ↦ fouRoughIntegralXDB Γ S x₀ (B · ω) (𝔹 · ω) t i j) =
      fun ω ↦ (fouProcess Γ S x₀ (fun r _ ↦ B r ω) 0 () i * (B t ω j - B 0 ω j) +
        ∑ k : Fin d, S i k * 𝔹 (0, t) ω k j) + fouCrossDB Γ S x₀ (B · ω) (0, t) i j := by
    ext ω
    simp [fouRoughIntegralXDB_apply, fouCrossXB_apply, matrixOuterProd_apply, Matrix.mul_apply,
      add_assoc]
    ring
  have h12_int : Integrable (fun ω ↦
      fouProcess Γ S x₀ (fun r _ ↦ B r ω) 0 () i * (B t ω j - B 0 ω j) +
        ∑ k : Fin d, S i k * 𝔹 (0, t) ω k j) P := h1_int.add h2_int
  rw [hdecomp, integral_add h12_int hDB_int, integral_add h1_int h2_int,
    h1_eq, h2_eq, zero_add, hDB_eq, integral_exp_sub_kernel_eq hH Γ S hcomm ht i j,
    fouItoCorrection_of_nonneg H Γ ht, mul_sub, Matrix.mul_smul, Matrix.mul_one,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Exact Stratonovich rough integral expectation (matrix-valued)** (`arXiv:1803.11039v3`,
Section 2.4): entrywise expectation matrix of `∫_0^t X_s ⊗ ∘ d_{R_1} B^{H,Str}` equals
`Σ φ^γ(t)`. -/
theorem integral_fouRoughIntegralXDB_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {H : ℝ}
    (hH : 0 < H) (Γ S : Matrix (Fin d) (Fin d) ℝ) (hcomm : Commute Γ S) (x₀ : Fin d → ℝ)
    {B : ℝ → Ω → Fin d → ℝ} {𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω}
    (hB : IsMultiDimFBM d H (fun r : ℝ≥0 ↦ B r) P) (hB_cont : ∀ ω : Ω, Continuous (B · ω))
    (hLift : IsGaussianRoughPathLift d H B 𝔹 P) {t : ℝ} (ht : 0 ≤ t) :
    (Matrix.of fun i j ↦ ∫ ω, fouRoughIntegralXDB Γ S x₀ (B · ω) (𝔹 · ω) t i j ∂P) =
      S * fouItoCorrection H Γ t := by
  ext i j
  exact integral_fouRoughIntegralXDB_entry_eq hH Γ S hcomm x₀ hB hB_cont hLift ht i j

/-- **Zero expectation of the Itô rough integral (entrywise)** (`arXiv:1803.11039v3`, Section
2.4, `fOU_ActaMS.tex:395–397`):
`𝔼[(∫_0^t X_s ⊗ d_{R_1} B^{H,Itô})_{ij}] = 0` for all `t ≥ 0` when `Commute Γ Σ`. -/
theorem integral_fouRoughIntegralXDB_fbmItoStepTwo_entry_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {H : ℝ} (hH : 0 < H) (Γ S : Matrix (Fin d) (Fin d) ℝ) (hcomm : Commute Γ S) (x₀ : Fin d → ℝ)
    {B : ℝ → Ω → Fin d → ℝ} {𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω}
    (hB : IsMultiDimFBM d H (fun r : ℝ≥0 ↦ B r) P) (hB_cont : ∀ ω : Ω, Continuous (B · ω))
    (hLift : IsGaussianRoughPathLift d H B 𝔹 P) {t : ℝ} (ht : 0 ≤ t) (i j : Fin d) :
    ∫ ω, fouRoughIntegralXDB Γ S x₀ (B · ω) (fbmItoStepTwo H Γ (𝔹 · ω)) t i j ∂P = 0 := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hint := integrable_fouRoughIntegralXDB_entry hH Γ S x₀ hB hB_cont hLift ht i j
  have hshift :
      (fun ω ↦ fouRoughIntegralXDB Γ S x₀ (B · ω) (fbmItoStepTwo H Γ (𝔹 · ω)) t i j) =
        fun ω ↦ fouRoughIntegralXDB Γ S x₀ (B · ω) (𝔹 · ω) t i j -
          (S * fouItoCorrection H Γ t) i j := by
    ext ω
    rw [fouRoughIntegralXDB_fbmItoStepTwo hH.ne' Γ S x₀ (B · ω) (𝔹 · ω) t, Matrix.sub_apply]
  rw [hshift, integral_sub hint (integrable_const _),
    integral_fouRoughIntegralXDB_entry_eq hH Γ S hcomm x₀ hB hB_cont hLift ht i j,
    integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, sub_self]

/-- **Zero expectation of the Itô rough integral (matrix-valued)** (`arXiv:1803.11039v3`,
Section 2.4, `fOU_ActaMS.tex:395–397`): entrywise expectation matrix of `∫_0^t X_s ⊗ d_{R_1}
B^{H,Itô}` vanishes for
all `t ≥ 0`. -/
theorem integral_fouRoughIntegralXDB_fbmItoStepTwo_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {H : ℝ} (hH : 0 < H) (Γ S : Matrix (Fin d) (Fin d) ℝ) (hcomm : Commute Γ S) (x₀ : Fin d → ℝ)
    {B : ℝ → Ω → Fin d → ℝ} {𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω}
    (hB : IsMultiDimFBM d H (fun r : ℝ≥0 ↦ B r) P) (hB_cont : ∀ ω : Ω, Continuous (B · ω))
    (hLift : IsGaussianRoughPathLift d H B 𝔹 P) {t : ℝ} (ht : 0 ≤ t) :
    (Matrix.of fun i j ↦
      ∫ ω, fouRoughIntegralXDB Γ S x₀ (B · ω) (fbmItoStepTwo H Γ (𝔹 · ω)) t i j ∂P) = 0 := by
  ext i j
  exact integral_fouRoughIntegralXDB_fbmItoStepTwo_entry_eq hH Γ S hcomm x₀ hB hB_cont hLift ht i j

/-- Two-sided fBM corollary of `integral_fouRoughIntegralXDB_entry_eq`. -/
theorem IsMultiDimTwoSidedFBM.integral_fouRoughIntegralXDB_entry_eq {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {H : ℝ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (hcomm : Commute Γ S) (x₀ : Fin d → ℝ)
    {B : ℝ → Ω → Fin d → ℝ} {𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P) (hLift : IsGaussianRoughPathLift d H B 𝔹 P)
    {t : ℝ} (ht : 0 ≤ t) (i j : Fin d) :
    ∫ ω, fouRoughIntegralXDB Γ S x₀ (B · ω) (𝔹 · ω) t i j ∂P =
      (S * fouItoCorrection H Γ t) i j :=
  Papers.arxiv_1803_11039.integral_fouRoughIntegralXDB_entry_eq hB.hurst_pos Γ S hcomm x₀
    hB.toIsMultiDimFBM hB.continuous_paths hLift ht i j

/-- Two-sided fBM corollary of `integral_fouRoughIntegralXDB_eq`. -/
theorem IsMultiDimTwoSidedFBM.integral_fouRoughIntegralXDB_eq {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {H : ℝ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (hcomm : Commute Γ S) (x₀ : Fin d → ℝ)
    {B : ℝ → Ω → Fin d → ℝ} {𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P) (hLift : IsGaussianRoughPathLift d H B 𝔹 P)
    {t : ℝ} (ht : 0 ≤ t) :
    (Matrix.of fun i j ↦ ∫ ω, fouRoughIntegralXDB Γ S x₀ (B · ω) (𝔹 · ω) t i j ∂P) =
      S * fouItoCorrection H Γ t :=
  Papers.arxiv_1803_11039.integral_fouRoughIntegralXDB_eq hB.hurst_pos Γ S hcomm x₀
    hB.toIsMultiDimFBM hB.continuous_paths hLift ht

/-- Two-sided fBM corollary of `integral_fouRoughIntegralXDB_fbmItoStepTwo_entry_eq`
(Section 2.4, `fOU_ActaMS.tex:395–397`). -/
theorem IsMultiDimTwoSidedFBM.integral_fouRoughIntegralXDB_fbmItoStepTwo_entry_eq {Ω : Type*}
    [MeasurableSpace Ω] {d : ℕ} {H : ℝ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (hcomm : Commute Γ S)
    (x₀ : Fin d → ℝ) {B : ℝ → Ω → Fin d → ℝ} {𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P)
    (hLift : IsGaussianRoughPathLift d H B 𝔹 P) {t : ℝ} (ht : 0 ≤ t) (i j : Fin d) :
    ∫ ω, fouRoughIntegralXDB Γ S x₀ (B · ω) (fbmItoStepTwo H Γ (𝔹 · ω)) t i j ∂P = 0 :=
  Papers.arxiv_1803_11039.integral_fouRoughIntegralXDB_fbmItoStepTwo_entry_eq hB.hurst_pos Γ S
    hcomm x₀ hB.toIsMultiDimFBM hB.continuous_paths hLift ht i j

/-- Two-sided fBM corollary of `integral_fouRoughIntegralXDB_fbmItoStepTwo_eq`
(Section 2.4, `fOU_ActaMS.tex:395–397`). -/
theorem IsMultiDimTwoSidedFBM.integral_fouRoughIntegralXDB_fbmItoStepTwo_eq {Ω : Type*}
    [MeasurableSpace Ω] {d : ℕ} {H : ℝ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (hcomm : Commute Γ S)
    (x₀ : Fin d → ℝ) {B : ℝ → Ω → Fin d → ℝ} {𝔹 : ℝ × ℝ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {P : Measure Ω} (hB : IsMultiDimTwoSidedFBM d H B P)
    (hLift : IsGaussianRoughPathLift d H B 𝔹 P) {t : ℝ} (ht : 0 ≤ t) :
    (Matrix.of fun i j ↦
      ∫ ω, fouRoughIntegralXDB Γ S x₀ (B · ω) (fbmItoStepTwo H Γ (𝔹 · ω)) t i j ∂P) = 0 :=
  Papers.arxiv_1803_11039.integral_fouRoughIntegralXDB_fbmItoStepTwo_eq hB.hurst_pos Γ S hcomm
    x₀ hB.toIsMultiDimFBM hB.continuous_paths hLift ht

end Papers.arxiv_1803_11039
