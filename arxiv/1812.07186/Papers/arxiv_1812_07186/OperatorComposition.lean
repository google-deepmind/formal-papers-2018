module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amritam Das, Sachin Shivakumar, Siep
   Weiland, Matthew Peet, "Representation and Stability Analysis of PDE-ODE Coupled Systems",
   arXiv:1812.07186, https://arxiv.org/abs/1812.07186. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1812_07186.OperatorIdentities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Composition Identity for Partial Integral Operators (Lemma 4)

Proves that the bounded linear partial integral operators `piOp hab K` on `ℝ^m × L₂^n[a, b]`
form an associative operator algebra under composition, with explicit kernel composition law
`piCompose a b K₁ K₂`:
`(piOp hab K₁).comp (piOp hab K₂) = piOp hab (piCompose a b K₁ K₂)`.

## Main declarations

- `piOp_comp`: operator composition identity (Lemma 4, Eqs. (16)–(17)).

## Source correspondence

- Lemma 4 (Eqs. (16)–(17), Appendix C): composition of two partial integral operators
  on `ℝ^m × L₂^n([a, b])`.
-/

namespace Papers.arxiv_1812_07186

open MeasureTheory Set
open scoped Matrix

public section

private noncomputable def toEuclideanCLM'' (p q : ℕ) :
    Matrix (Fin p) (Fin q) ℝ →ₗ[ℝ] (StateVec q →L[ℝ] StateVec p) where
  toFun M := M.toEuclideanLin.toContinuousLinearMap
  map_add' M₁ M₂ :=
    ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2
      (Matrix.add_mulVec M₁ M₂ (WithLp.ofLp x))
  map_smul' c M :=
    ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2
      (Matrix.smul_mulVec c M (WithLp.ofLp x))

private lemma continuous_toEuclideanCLM'' {p q : ℕ} :
    Continuous (fun M : Matrix (Fin p) (Fin q) ℝ ↦ M.toEuclideanLin.toContinuousLinearMap) :=
  (toEuclideanCLM'' p q).continuous_of_finiteDimensional

private lemma toEuclideanLin_mul_apply {p q r : ℕ}
    (A : Matrix (Fin p) (Fin q) ℝ) (B : Matrix (Fin q) (Fin r) ℝ) (v : StateVec r) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) :=
  WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec (WithLp.ofLp v) A B).symm

private lemma toEuclideanLin_add_apply {p q : ℕ}
    (A B : Matrix (Fin p) (Fin q) ℝ) (v : StateVec q) :
    (A + B).toEuclideanLin v = A.toEuclideanLin v + B.toEuclideanLin v :=
  WithLp.ofLp_injective 2 (Matrix.add_mulVec A B (WithLp.ofLp v))

private lemma toEuclideanLin_intervalIntegral {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    {u v : ℝ} {f : ℝ → StateVec q} (hf : IntervalIntegrable f volume u v) :
    A.toEuclideanLin (∫ s in u..v, f s) = ∫ s in u..v, A.toEuclideanLin (f s) :=
  (A.toEuclideanLin.toContinuousLinearMap.intervalIntegral_comp_comm hf).symm

private lemma matrixIntervalIntegral_toEuclideanLin_sub {a b u v : ℝ}
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) {p q : ℕ}
    {M : ℝ → Matrix (Fin p) (Fin q) ℝ} (hM : ContinuousOn M (Icc a b)) (w : StateVec q) :
    (matrixIntervalIntegral u v M).toEuclideanLin w =
      ∫ θ in u..v, (M θ).toEuclideanLin w := by
  refine matrixIntervalIntegral_toEuclideanLin (fun i j ↦ ?_) w
  exact ContinuousOn.intervalIntegrable_of_Icc huv
    (((continuous_apply_apply i j).comp_continuousOn hM).mono (Icc_subset_Icc hau hvb))

private lemma intervalIntegrable_uncurry_slice_left {a b s u v : ℝ} (hs : s ∈ Icc a b)
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) {p q : ℕ}
    {M : ℝ → ℝ → Matrix (Fin p) (Fin q) ℝ}
    (hM : ContinuousOn (Function.uncurry M) (Icc a b ×ˢ Icc a b)) (z : L2State a b q) :
    IntervalIntegrable (fun η ↦ (M s η).toEuclideanLin (z η)) volume u v := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
  have hM' : ContinuousOn (fun η ↦ (M s η).toEuclideanLin.toContinuousLinearMap) (Icc a b) :=
    continuous_toEuclideanCLM''.comp_continuousOn
      (hM.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hη ↦ ⟨hs, hη⟩))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hM'
  set C₀ := max C 0
  have hdom : IntegrableOn (fun η ↦ C₀ * ‖z η‖) (Icc a b) :=
    ((Lp.memLp z).integrable one_le_two).norm.const_mul C₀
  refine (hdom.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc hau hvb))).mono' ?_ ?_
  · exact (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((hM'.aestronglyMeasurable measurableSet_Icc).prodMk (Lp.aestronglyMeasurable z))).mono_set
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc hau hvb))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with η hη
    have hη_ab : η ∈ Icc a b := ⟨hau.trans hη.1.le, hη.2.trans hvb⟩
    have hle : ‖(M s η).toEuclideanLin.toContinuousLinearMap‖ ≤ C₀ :=
      (hC η hη_ab).trans (le_max_left C 0)
    calc ‖(M s η).toEuclideanLin (z η)‖
        ≤ ‖(M s η).toEuclideanLin.toContinuousLinearMap‖ * ‖z η‖ :=
          ((M s η).toEuclideanLin.toContinuousLinearMap).le_opNorm (z η)
      _ ≤ C₀ * ‖z η‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)

private lemma intervalIntegrable_1d_slice {a b u v : ℝ} (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b)
    {p q : ℕ} {F : ℝ → Matrix (Fin p) (Fin q) ℝ} (hF : ContinuousOn F (Icc a b))
    (z : L2State a b q) :
    IntervalIntegrable (fun η ↦ (F η).toEuclideanLin (z η)) volume u v := by
  have hF2 : ContinuousOn (Function.uncurry fun _ η : ℝ ↦ F η) (Icc a b ×ˢ Icc a b) :=
    hF.comp continuousOn_snd (fun _ hp ↦ (mem_prod.mp hp).2)
  exact intervalIntegrable_uncurry_slice_left ⟨le_rfl, hau.trans (huv.trans hvb)⟩
    hau huv hvb hF2 z

private lemma intervalIntegrable_kernel_inner_r1 {a b s : ℝ} (hs : s ∈ Icc a b) {p q : ℕ}
    {A : ℝ → Matrix (Fin p) (Fin q) ℝ} (hA : ContinuousOn A (Icc a b))
    {R : ℝ → ℝ → Matrix (Fin q) (Fin q) ℝ}
    (hR : ContinuousOn (Function.uncurry R) (Icc a b ×ˢ Icc a b)) (z : L2State a b q) :
    IntervalIntegrable
      (fun θ ↦ (A θ).toEuclideanLin (∫ η in a..θ, (R θ η).toEuclideanLin (z η))) volume a s := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1]
  have hA' : ContinuousOn (fun θ ↦ (A θ).toEuclideanLin.toContinuousLinearMap) (Icc a b) :=
    continuous_toEuclideanCLM''.comp_continuousOn hA
  have hR' : ContinuousOn
      (fun x : ℝ × ℝ ↦ (R x.1 x.2).toEuclideanLin.toContinuousLinearMap) (Icc a b ×ˢ Icc a b) :=
    continuous_toEuclideanCLM''.comp_continuousOn hR
  obtain ⟨CA, hCA⟩ := isCompact_Icc.exists_bound_of_continuousOn hA'
  obtain ⟨CR, hCR⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hR'
  set CA₀ := max CA 0
  set CR₀ := max CR 0
  refine (integrableOn_const (C := CA₀ * (CR₀ * ∫ η in Icc a b, ‖z η‖))
    (hs := measure_Ioc_lt_top.ne)).mono' ?_ ?_
  · have hmeas_in : AEStronglyMeasurable
        (fun θ ↦ ∫ η in a..θ, (R θ η).toEuclideanLin (z η)) (volume.restrict (Ioc a s)) := by
      let S : Set (ℝ × ℝ) := {p | p.2 < p.1}
      have hS : MeasurableSet S := measurableSet_lt measurable_snd measurable_fst
      let Ψ : ℝ × ℝ → StateVec q := S.indicator (fun x ↦ (R x.1 x.2).toEuclideanLin (z x.2))
      have hΨ : Integrable Ψ ((volume.restrict (Ioc a s)).prod (volume.restrict (Ioc a s))) := by
        rw [MeasureTheory.Measure.prod_restrict]
        exact ((integrableOn_uncurry_matVec_Icc hR z).mono_set
          (prod_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2))
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)))).indicator hS
      refine (MeasureTheory.AEStronglyMeasurable.integral_prod_right' hΨ.aestronglyMeasurable).congr
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      have hioc : (Ioc a θ : Set ℝ) =ᵐ[volume] Ioo a θ := by
        rw [ae_eq_set]
        refine ⟨measure_mono_null (fun x hx ↦ ?_) (measure_singleton θ), ?_⟩
        · simp only [Set.mem_sdiff, mem_Ioc, mem_Ioo, not_and_or, not_lt] at hx
          rcases hx.2 with h1 | h2
          · exact absurd hx.1.1 (not_lt.mpr h1)
          · exact le_antisymm hx.1.2 h2
        · rw [Set.sdiff_eq_empty.mpr Ioo_subset_Ioc_self]; simp
      rw [intervalIntegral.integral_of_le hθ.1.le, MeasureTheory.setIntegral_congr_set hioc,
        ← MeasureTheory.integral_indicator measurableSet_Ioo,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      congr 1 with η
      by_cases hη : η ∈ Ioo a θ
      · have hη_s : η ∈ Ioc a s := ⟨hη.1, hη.2.le.trans hθ.2⟩
        simp [Ψ, S, indicator_of_mem hη, indicator_of_mem hη_s,
          indicator_of_mem (show (θ, η) ∈ S from hη.2)]
      · simp only [mem_Ioo, not_and_or, not_lt] at hη
        rcases hη with hle | hge
        · rw [indicator_of_notMem (fun h : η ∈ Ioo a θ ↦ not_lt.mpr hle h.1),
            indicator_of_notMem (fun h : η ∈ Ioc a s ↦ not_lt.mpr hle h.1)]
        · dsimp only [Ψ]
          rw [indicator_of_notMem (fun h : η ∈ Ioo a θ ↦ not_lt.mpr hge h.2)]
          by_cases hη_s : η ∈ Ioc a s
          · rw [indicator_of_mem hη_s,
              indicator_of_notMem (show (θ, η) ∉ S by simp [S]; linarith)]
          · rw [indicator_of_notMem hη_s]
    exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (((hA'.aestronglyMeasurable measurableSet_Icc).mono_set
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2))).prodMk hmeas_in)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    have hθ_ab : θ ∈ Icc a b := ⟨hθ.1.le, hθ.2.trans hs.2⟩
    have hz_int : IntegrableOn (fun η ↦ CR₀ * ‖z η‖) (Icc a b) :=
      ((Lp.memLp z).integrable one_le_two).norm.const_mul CR₀
    have hin : ‖∫ η in a..θ, (R θ η).toEuclideanLin (z η)‖ ≤ CR₀ * ∫ η in Icc a b, ‖z η‖ := by
      calc ‖∫ η in a..θ, (R θ η).toEuclideanLin (z η)‖
          ≤ ∫ η in a..θ, ‖(R θ η).toEuclideanLin (z η)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hθ_ab.1
        _ ≤ ∫ η in a..θ, CR₀ * ‖z η‖ := by
            refine intervalIntegral.integral_mono_on hθ_ab.1 ?_ ?_ fun η hη ↦ ?_
            · exact (intervalIntegrable_uncurry_slice_left hθ_ab le_rfl hθ_ab.1 hθ_ab.2 hR z).norm
            · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hθ_ab.1]
              exact hz_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hθ_ab.2))
            · have hle : ‖(R θ η).toEuclideanLin.toContinuousLinearMap‖ ≤ CR₀ :=
                (hCR (θ, η) ⟨hθ_ab, ⟨hη.1, hη.2.trans hθ_ab.2⟩⟩).trans (le_max_left CR 0)
              calc ‖(R θ η).toEuclideanLin (z η)‖
                  ≤ ‖(R θ η).toEuclideanLin.toContinuousLinearMap‖ * ‖z η‖ :=
                    ((R θ η).toEuclideanLin.toContinuousLinearMap).le_opNorm (z η)
                _ ≤ CR₀ * ‖z η‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
        _ = ∫ η in Ioc a θ, CR₀ * ‖z η‖ := intervalIntegral.integral_of_le hθ_ab.1
        _ ≤ ∫ η in Icc a b, CR₀ * ‖z η‖ :=
            MeasureTheory.setIntegral_mono_set hz_int
              (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (le_max_right CR 0) (norm_nonneg _))
              (Filter.Eventually.of_forall fun _ hη ↦ ⟨hη.1.le, hη.2.trans hθ_ab.2⟩)
        _ = CR₀ * ∫ η in Icc a b, ‖z η‖ := MeasureTheory.integral_const_mul CR₀ (fun η ↦ ‖z η‖)
    have hA_le : ‖(A θ).toEuclideanLin.toContinuousLinearMap‖ ≤ CA₀ :=
      (hCA θ hθ_ab).trans (le_max_left CA 0)
    calc ‖(A θ).toEuclideanLin (∫ η in a..θ, (R θ η).toEuclideanLin (z η))‖
        ≤ ‖(A θ).toEuclideanLin.toContinuousLinearMap‖ *
            ‖∫ η in a..θ, (R θ η).toEuclideanLin (z η)‖ :=
          ((A θ).toEuclideanLin.toContinuousLinearMap).le_opNorm _
      _ ≤ CA₀ * (CR₀ * ∫ η in Icc a b, ‖z η‖) :=
          mul_le_mul hA_le hin (norm_nonneg _) (le_max_right CA 0)

private lemma intervalIntegrable_kernel_inner_r2 {a b s : ℝ} (hs : s ∈ Icc a b) {p q : ℕ}
    {A : ℝ → Matrix (Fin p) (Fin q) ℝ} (hA : ContinuousOn A (Icc a b))
    {R : ℝ → ℝ → Matrix (Fin q) (Fin q) ℝ}
    (hR : ContinuousOn (Function.uncurry R) (Icc a b ×ˢ Icc a b)) (z : L2State a b q) :
    IntervalIntegrable
      (fun θ ↦ (A θ).toEuclideanLin (∫ η in θ..b, (R θ η).toEuclideanLin (z η))) volume s b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2]
  have hA' : ContinuousOn (fun θ ↦ (A θ).toEuclideanLin.toContinuousLinearMap) (Icc a b) :=
    continuous_toEuclideanCLM''.comp_continuousOn hA
  have hR' : ContinuousOn
      (fun x : ℝ × ℝ ↦ (R x.1 x.2).toEuclideanLin.toContinuousLinearMap) (Icc a b ×ˢ Icc a b) :=
    continuous_toEuclideanCLM''.comp_continuousOn hR
  obtain ⟨CA, hCA⟩ := isCompact_Icc.exists_bound_of_continuousOn hA'
  obtain ⟨CR, hCR⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hR'
  set CA₀ := max CA 0
  set CR₀ := max CR 0
  refine (integrableOn_const (C := CA₀ * (CR₀ * ∫ η in Icc a b, ‖z η‖))
    (hs := measure_Ioc_lt_top.ne)).mono' ?_ ?_
  · have hmeas_in : AEStronglyMeasurable
        (fun θ ↦ ∫ η in θ..b, (R θ η).toEuclideanLin (z η)) (volume.restrict (Ioc s b)) := by
      let S : Set (ℝ × ℝ) := {p | p.1 < p.2}
      have hS : MeasurableSet S := measurableSet_lt measurable_fst measurable_snd
      let Ψ : ℝ × ℝ → StateVec q := S.indicator (fun x ↦ (R x.1 x.2).toEuclideanLin (z x.2))
      have hΨ : Integrable Ψ ((volume.restrict (Ioc s b)).prod (volume.restrict (Ioc s b))) := by
        rw [MeasureTheory.Measure.prod_restrict]
        exact ((integrableOn_uncurry_matVec_Icc hR z).mono_set
          (prod_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs.1))
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs.1)))).indicator hS
      refine (MeasureTheory.AEStronglyMeasurable.integral_prod_right' hΨ.aestronglyMeasurable).congr
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      rw [intervalIntegral.integral_of_le hθ.2,
        ← MeasureTheory.integral_indicator measurableSet_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      congr 1 with η
      by_cases hη : η ∈ Ioc θ b
      · have hη_s : η ∈ Ioc s b := ⟨hθ.1.trans hη.1, hη.2⟩
        simp [Ψ, S, indicator_of_mem hη, indicator_of_mem hη_s,
          indicator_of_mem (show (θ, η) ∈ S from hη.1)]
      · simp only [mem_Ioc, not_and_or, not_lt, not_le] at hη
        rcases hη with hle | hgt
        · dsimp only [Ψ]
          rw [indicator_of_notMem (fun h : η ∈ Ioc θ b ↦ not_lt.mpr hle h.1)]
          by_cases hη_s : η ∈ Ioc s b
          · rw [indicator_of_mem hη_s,
              indicator_of_notMem (show (θ, η) ∉ S by simp [S]; linarith)]
          · rw [indicator_of_notMem hη_s]
        · rw [indicator_of_notMem (fun h : η ∈ Ioc θ b ↦ not_le.mpr hgt h.2),
            indicator_of_notMem (fun h : η ∈ Ioc s b ↦ not_le.mpr hgt h.2)]
    exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (((hA'.aestronglyMeasurable measurableSet_Icc).mono_set
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs.1))).prodMk hmeas_in)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    have hθ_ab : θ ∈ Icc a b := ⟨hs.1.trans hθ.1.le, hθ.2⟩
    have hz_int : IntegrableOn (fun η ↦ CR₀ * ‖z η‖) (Icc a b) :=
      ((Lp.memLp z).integrable one_le_two).norm.const_mul CR₀
    have hin : ‖∫ η in θ..b, (R θ η).toEuclideanLin (z η)‖ ≤ CR₀ * ∫ η in Icc a b, ‖z η‖ := by
      calc ‖∫ η in θ..b, (R θ η).toEuclideanLin (z η)‖
          ≤ ∫ η in θ..b, ‖(R θ η).toEuclideanLin (z η)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hθ_ab.2
        _ ≤ ∫ η in θ..b, CR₀ * ‖z η‖ := by
            refine intervalIntegral.integral_mono_on hθ_ab.2 ?_ ?_ fun η hη ↦ ?_
            · exact (intervalIntegrable_uncurry_slice_left hθ_ab hθ_ab.1 hθ_ab.2 le_rfl hR z).norm
            · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hθ_ab.2]
              exact hz_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hθ_ab.1))
            · have hle : ‖(R θ η).toEuclideanLin.toContinuousLinearMap‖ ≤ CR₀ :=
                (hCR (θ, η) ⟨hθ_ab, ⟨hθ_ab.1.trans hη.1, hη.2⟩⟩).trans (le_max_left CR 0)
              calc ‖(R θ η).toEuclideanLin (z η)‖
                  ≤ ‖(R θ η).toEuclideanLin.toContinuousLinearMap‖ * ‖z η‖ :=
                    ((R θ η).toEuclideanLin.toContinuousLinearMap).le_opNorm (z η)
                _ ≤ CR₀ * ‖z η‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
        _ = ∫ η in Ioc θ b, CR₀ * ‖z η‖ := intervalIntegral.integral_of_le hθ_ab.2
        _ ≤ ∫ η in Icc a b, CR₀ * ‖z η‖ :=
            MeasureTheory.setIntegral_mono_set hz_int
              (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (le_max_right CR 0) (norm_nonneg _))
              (Filter.Eventually.of_forall fun _ hη ↦ ⟨hθ_ab.1.trans hη.1.le, hη.2⟩)
        _ = CR₀ * ∫ η in Icc a b, ‖z η‖ := MeasureTheory.integral_const_mul CR₀ (fun η ↦ ‖z η‖)
    have hA_le : ‖(A θ).toEuclideanLin.toContinuousLinearMap‖ ≤ CA₀ :=
      (hCA θ hθ_ab).trans (le_max_left CA 0)
    calc ‖(A θ).toEuclideanLin (∫ η in θ..b, (R θ η).toEuclideanLin (z η))‖
        ≤ ‖(A θ).toEuclideanLin.toContinuousLinearMap‖ *
            ‖∫ η in θ..b, (R θ η).toEuclideanLin (z η)‖ :=
          ((A θ).toEuclideanLin.toContinuousLinearMap).le_opNorm _
      _ ≤ CA₀ * (CR₀ * ∫ η in Icc a b, ‖z η‖) :=
          mul_le_mul hA_le hin (norm_nonneg _) (le_max_right CA 0)

private lemma integrableOn_uncurry_matVec_fst_Icc {a b : ℝ} {p q : ℕ}
    {K : ℝ → ℝ → Matrix (Fin p) (Fin q) ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Icc a b ×ˢ Icc a b)) (z : L2State a b q) :
    IntegrableOn (fun x : ℝ × ℝ ↦ (K x.1 x.2).toEuclideanLin (z x.1)) (Icc a b ×ˢ Icc a b) := by
  have hK_op : ContinuousOn
      (fun x : ℝ × ℝ ↦ (K x.1 x.2).toEuclideanLin.toContinuousLinearMap) (Icc a b ×ˢ Icc a b) :=
    continuous_toEuclideanCLM''.comp_continuousOn hK
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hK_op
  set C₀ := max C 0
  have hz_int : IntegrableOn (⇑z) (Icc a b) := (Lp.memLp z).integrable one_le_two
  have : IsFiniteMeasure (volume.restrict (Icc a b)) := ⟨by simp⟩
  have hbound : IntegrableOn (fun x : ℝ × ℝ ↦ C₀ * ‖z x.1‖) (Icc a b ×ˢ Icc a b) := by
    rw [IntegrableOn, MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict]
    exact (hz_int.norm.comp_fst (volume.restrict (Icc a b))).const_mul C₀
  refine hbound.mono' ?_ ?_
  · have hz_meas : AEStronglyMeasurable (fun x : ℝ × ℝ ↦ z x.1)
        (volume.restrict (Icc a b ×ˢ Icc a b)) := by
      rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict]
      exact (Lp.aestronglyMeasurable z).comp_fst
    exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((hK_op.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)).prodMk hz_meas)
  · filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with x hx
    calc ‖(K x.1 x.2).toEuclideanLin (z x.1)‖
        ≤ ‖(K x.1 x.2).toEuclideanLin.toContinuousLinearMap‖ * ‖z x.1‖ :=
          (K x.1 x.2).toEuclideanLin.toContinuousLinearMap.le_opNorm (z x.1)
      _ ≤ C₀ * ‖z x.1‖ :=
          mul_le_mul_of_nonneg_right ((hC x hx).trans (le_max_left C 0)) (norm_nonneg _)

private lemma piEvalFst_comp_eq {a b : ℝ} (hab : a ≤ b) {m n : ℕ}
    (K₁ K₂ : PIParams a b m n) (x : StateVec m) (z : L2State a b n) :
    piEvalFst a b K₁ (piEvalFst a b K₂ x z) (piEvalSnd a b K₂ x z) =
      piEvalFst a b (piCompose a b K₁ K₂) x z := by
  have hQ2_1 : IntervalIntegrable (fun s ↦ (K₂.Q1 s).toEuclideanLin (z s)) volume a b :=
    intervalIntegrable_1d_slice le_rfl hab le_rfl K₂.continuousOn_Q1 z
  have h1 : IntervalIntegrable
      (fun s ↦ (K₁.Q1 s).toEuclideanLin ((K₂.Q2 s).toEuclideanLin x)) volume a b := by
    refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
    have hc : ContinuousOn (fun s ↦ K₁.Q1 s * K₂.Q2 s) (Icc a b) :=
      continuousOn_matrix_mul K₁.continuousOn_Q1 K₂.continuousOn_Q2
    simp_rw [← toEuclideanLin_mul_apply]
    exact ContinuousOn.clm_apply (continuous_toEuclideanCLM''.comp_continuousOn hc)
      continuousOn_const
  have h2 : IntervalIntegrable
      (fun s ↦ (K₁.Q1 s).toEuclideanLin ((K₂.S s).toEuclideanLin (z s))) volume a b := by
    simp_rw [← toEuclideanLin_mul_apply]
    exact intervalIntegrable_1d_slice le_rfl hab le_rfl
      (continuousOn_matrix_mul K₁.continuousOn_Q1 K₂.continuousOn_S) z
  have h3 := intervalIntegrable_kernel_inner_r1 ⟨hab, le_rfl⟩
    K₁.continuousOn_Q1 K₂.continuousOn_R1 z
  have h4 := intervalIntegrable_kernel_inner_r2 ⟨le_rfl, hab⟩
    K₁.continuousOn_Q1 K₂.continuousOn_R2 z
  have hexp : (∫ s in a..b, (K₁.Q1 s).toEuclideanLin (piEvalSnd a b K₂ x z s)) =
      (∫ s in a..b, (K₁.Q1 s).toEuclideanLin ((K₂.Q2 s).toEuclideanLin x)) +
      (∫ s in a..b, (K₁.Q1 s).toEuclideanLin ((K₂.S s).toEuclideanLin (z s))) +
      (∫ s in a..b, (K₁.Q1 s).toEuclideanLin (∫ η in a..s, (K₂.R1 s η).toEuclideanLin (z η))) +
      (∫ s in a..b, (K₁.Q1 s).toEuclideanLin (∫ η in s..b, (K₂.R2 s η).toEuclideanLin (z η))) := by
    simp_rw [piEvalSnd_def, map_add]
    rw [intervalIntegral.integral_add ((h1.add h2).add h3) h4,
      intervalIntegral.integral_add (h1.add h2) h3,
      intervalIntegral.integral_add h1 h2]
  rw [piEvalFst_def, piEvalFst_def, map_add, toEuclideanLin_intervalIntegral K₁.P hQ2_1, hexp,
    piEvalFst_def, piCompose_P, toEuclideanLin_add_apply, toEuclideanLin_mul_apply,
    matrixIntervalIntegral_toEuclideanLin_sub le_rfl hab le_rfl
      (continuousOn_matrix_mul K₁.continuousOn_Q1 K₂.continuousOn_Q2) x]
  have hterm_q2 : (∫ s in a..b, (K₁.Q1 s).toEuclideanLin ((K₂.Q2 s).toEuclideanLin x)) =
      ∫ s in a..b, (K₁.Q1 s * K₂.Q2 s).toEuclideanLin x :=
    intervalIntegral.integral_congr fun s _ ↦ (toEuclideanLin_mul_apply _ _ _).symm
  have hR1_prod : ContinuousOn (Function.uncurry fun θ η ↦ K₁.Q1 θ * K₂.R1 θ η)
      (Icc a b ×ˢ Icc a b) :=
    continuousOn_matrix_mul
      (K₁.continuousOn_Q1.comp continuousOn_fst (fun _ hp ↦ (mem_prod.mp hp).1))
      K₂.continuousOn_R1
  have hR2_prod : ContinuousOn (Function.uncurry fun θ η ↦ K₁.Q1 θ * K₂.R2 θ η)
      (Icc a b ×ˢ Icc a b) :=
    continuousOn_matrix_mul
      (K₁.continuousOn_Q1.comp continuousOn_fst (fun _ hp ↦ (mem_prod.mp hp).1))
      K₂.continuousOn_R2
  have hterm_r1 :
      (∫ θ in a..b, (K₁.Q1 θ).toEuclideanLin (∫ η in a..θ, (K₂.R1 θ η).toEuclideanLin (z η))) =
        ∫ s in a..b, (matrixIntervalIntegral s b (fun η ↦ K₁.Q1 η * K₂.R1 η s)).toEuclideanLin
          (z s) := by
    have hin : ∀ θ ∈ Icc a b,
        (K₁.Q1 θ).toEuclideanLin (∫ η in a..θ, (K₂.R1 θ η).toEuclideanLin (z η)) =
          ∫ η in a..θ, (K₁.Q1 θ * K₂.R1 θ η).toEuclideanLin (z η) := by
      intro θ hθ
      rw [toEuclideanLin_intervalIntegral (K₁.Q1 θ)
        (intervalIntegrable_uncurry_slice_left hθ le_rfl hθ.1 hθ.2 K₂.continuousOn_R1 z)]
      exact intervalIntegral.integral_congr fun η _ ↦ (toEuclideanLin_mul_apply _ _ _).symm
    have heq : (∫ θ in a..b, (K₁.Q1 θ).toEuclideanLin
          (∫ η in a..θ, (K₂.R1 θ η).toEuclideanLin (z η))) =
        ∫ θ in a..b, ∫ η in a..θ, (K₁.Q1 θ * K₂.R1 θ η).toEuclideanLin (z η) := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le hab] at hθ
      exact hin θ hθ
    rw [heq, intervalIntegral_swap_le hab
      (Φ := fun θ η ↦ (K₁.Q1 θ * K₂.R1 θ η).toEuclideanLin (z η))
      (integrableOn_uncurry_matVec_Icc hR1_prod z)]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hab] at hs
    have hslice : ContinuousOn (fun η ↦ K₁.Q1 η * K₂.R1 η s) (Icc a b) :=
      hR1_prod.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hη ↦ ⟨hη, hs⟩)
    exact (matrixIntervalIntegral_toEuclideanLin_sub hs.1 hs.2 le_rfl hslice (z s)).symm
  have hterm_r2 :
      (∫ θ in a..b, (K₁.Q1 θ).toEuclideanLin (∫ η in θ..b, (K₂.R2 θ η).toEuclideanLin (z η))) =
        ∫ s in a..b, (matrixIntervalIntegral a s (fun η ↦ K₁.Q1 η * K₂.R2 η s)).toEuclideanLin
          (z s) := by
    have hin : ∀ θ ∈ Icc a b,
        (K₁.Q1 θ).toEuclideanLin (∫ η in θ..b, (K₂.R2 θ η).toEuclideanLin (z η)) =
          ∫ η in θ..b, (K₁.Q1 θ * K₂.R2 θ η).toEuclideanLin (z η) := by
      intro θ hθ
      rw [toEuclideanLin_intervalIntegral (K₁.Q1 θ)
        (intervalIntegrable_uncurry_slice_left hθ hθ.1 hθ.2 le_rfl K₂.continuousOn_R2 z)]
      exact intervalIntegral.integral_congr fun η _ ↦ (toEuclideanLin_mul_apply _ _ _).symm
    have heq : (∫ θ in a..b, (K₁.Q1 θ).toEuclideanLin
          (∫ η in θ..b, (K₂.R2 θ η).toEuclideanLin (z η))) =
        ∫ θ in a..b, ∫ η in θ..b, (K₁.Q1 θ * K₂.R2 θ η).toEuclideanLin (z η) := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le hab] at hθ
      exact hin θ hθ
    have hR2_prod' : ContinuousOn (Function.uncurry fun η θ ↦ K₁.Q1 θ * K₂.R2 θ η)
        (Icc a b ×ˢ Icc a b) :=
      hR2_prod.comp (continuous_snd.prodMk continuous_fst).continuousOn (fun _ hp ↦ ⟨hp.2, hp.1⟩)
    rw [heq, ← intervalIntegral_swap_le hab
      (Φ := fun η θ ↦ (K₁.Q1 θ * K₂.R2 θ η).toEuclideanLin (z η))
      (integrableOn_uncurry_matVec_fst_Icc hR2_prod' z)]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hab] at hs
    have hslice : ContinuousOn (fun η ↦ K₁.Q1 η * K₂.R2 η s) (Icc a b) :=
      hR2_prod.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hη ↦ ⟨hη, hs⟩)
    exact (matrixIntervalIntegral_toEuclideanLin_sub le_rfl hs.1 hs.2 hslice (z s)).symm
  rw [hterm_q2, hterm_r1, hterm_r2]
  have j1 : IntervalIntegrable (fun s ↦ (K₁.P * K₂.Q1 s).toEuclideanLin (z s)) volume a b :=
    intervalIntegrable_1d_slice le_rfl hab le_rfl
      (continuousOn_matrix_mul continuousOn_const K₂.continuousOn_Q1) z
  have j2 : IntervalIntegrable (fun s ↦ (K₁.Q1 s * K₂.S s).toEuclideanLin (z s)) volume a b :=
    intervalIntegrable_1d_slice le_rfl hab le_rfl
      (continuousOn_matrix_mul K₁.continuousOn_Q1 K₂.continuousOn_S) z
  have j3 : IntervalIntegrable
      (fun s ↦ (matrixIntervalIntegral s b (fun η ↦ K₁.Q1 η * K₂.R1 η s)).toEuclideanLin (z s))
      volume a b := by
    refine intervalIntegrable_1d_slice le_rfl hab le_rfl ?_ z
    exact continuousOn_param_matrixIntervalIntegral isCompact_Icc continuousOn_id
      continuousOn_const (fun _ hs ↦ ⟨hs.1, hs.2, le_rfl⟩)
      (hR1_prod.comp (continuous_snd.prodMk continuous_fst).continuousOn
        (fun _ hp ↦ ⟨hp.2, hp.1⟩))
  have j4 : IntervalIntegrable
      (fun s ↦ (matrixIntervalIntegral a s (fun η ↦ K₁.Q1 η * K₂.R2 η s)).toEuclideanLin (z s))
      volume a b := by
    refine intervalIntegrable_1d_slice le_rfl hab le_rfl ?_ z
    exact continuousOn_param_matrixIntervalIntegral isCompact_Icc continuousOn_const
      continuousOn_id (fun _ hs ↦ ⟨le_rfl, hs.1, hs.2⟩)
      (hR2_prod.comp (continuous_snd.prodMk continuous_fst).continuousOn
        (fun _ hp ↦ ⟨hp.2, hp.1⟩))
  have hrhs_int :
      (∫ s in a..b, ((piCompose a b K₁ K₂).Q1 s).toEuclideanLin (z s)) =
        (∫ s in a..b, (K₁.P * K₂.Q1 s).toEuclideanLin (z s)) +
        (∫ s in a..b, (K₁.Q1 s * K₂.S s).toEuclideanLin (z s)) +
        (∫ s in a..b, (matrixIntervalIntegral s b
          (fun η ↦ K₁.Q1 η * K₂.R1 η s)).toEuclideanLin (z s)) +
        (∫ s in a..b, (matrixIntervalIntegral a s
          (fun η ↦ K₁.Q1 η * K₂.R2 η s)).toEuclideanLin (z s)) := by
    simp_rw [piCompose_Q1, toEuclideanLin_add_apply]
    rw [intervalIntegral.integral_add ((j1.add j2).add j3) j4,
      intervalIntegral.integral_add (j1.add j2) j3,
      intervalIntegral.integral_add j1 j2]
  rw [hrhs_int]
  have hpq1 : (∫ s in a..b, (K₁.P).toEuclideanLin ((K₂.Q1 s).toEuclideanLin (z s))) =
      ∫ s in a..b, (K₁.P * K₂.Q1 s).toEuclideanLin (z s) :=
    intervalIntegral.integral_congr fun s _ ↦ (toEuclideanLin_mul_apply _ _ _).symm
  have hqs : (∫ s in a..b, (K₁.Q1 s).toEuclideanLin ((K₂.S s).toEuclideanLin (z s))) =
      ∫ s in a..b, (K₁.Q1 s * K₂.S s).toEuclideanLin (z s) :=
    intervalIntegral.integral_congr fun s _ ↦ (toEuclideanLin_mul_apply _ _ _).symm
  rw [hpq1, hqs]
  abel

private lemma congr_matrixIntervalIntegral_eq {a b u v : ℝ} (huv : u ≤ v) {n : ℕ}
    {M : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hM : ContinuousOn (Function.uncurry M) (Icc a b ×ˢ Icc a b)) (z : L2State a b n)
    (α β : ℝ → ℝ) (hbounds : ∀ η ∈ Icc u v, a ≤ α η ∧ α η ≤ β η ∧ β η ≤ b)
    (hη_ab : ∀ η ∈ Icc u v, η ∈ Icc a b) :
    (∫ η in u..v, ∫ θ in (α η)..(β η), (M θ η).toEuclideanLin (z η)) =
      ∫ η in u..v, (matrixIntervalIntegral (α η) (β η) (fun θ ↦ M θ η)).toEuclideanLin (z η) := by
  refine intervalIntegral.integral_congr fun η hη ↦ ?_
  rw [uIcc_of_le huv] at hη
  obtain ⟨haα, hαβ, hβb⟩ := hbounds η hη
  have hslice : ContinuousOn (fun θ ↦ M θ η) (Icc a b) :=
    hM.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hθ ↦ ⟨hθ, hη_ab η hη⟩)
  exact (matrixIntervalIntegral_toEuclideanLin_sub haα hαβ hβb hslice (z η)).symm

private lemma swap_r1_r1 {a b s : ℝ} (hs : s ∈ Icc a b) {n : ℕ}
    {M : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hM : ContinuousOn (Function.uncurry M) (Icc a b ×ˢ Icc a b)) (z : L2State a b n) :
    (∫ θ in a..s, ∫ η in a..θ, (M θ η).toEuclideanLin (z η)) =
      ∫ η in a..s, (matrixIntervalIntegral η s (fun θ ↦ M θ η)).toEuclideanLin (z η) := by
  have hint : IntegrableOn (Function.uncurry fun θ η ↦ (M θ η).toEuclideanLin (z η))
      (Icc a s ×ˢ Icc a s) :=
    (integrableOn_uncurry_matVec_Icc hM z).mono_set
      (prod_mono (Icc_subset_Icc_right hs.2) (Icc_subset_Icc_right hs.2))
  rw [intervalIntegral_swap_le hs.1 hint]
  exact congr_matrixIntervalIntegral_eq hs.1 hM z (fun η ↦ η) (fun _ ↦ s)
    (fun _ hη ↦ ⟨hη.1, hη.2, hs.2⟩) (fun _ hη ↦ ⟨hη.1, hη.2.trans hs.2⟩)

private lemma swap_r2_r2 {a b s : ℝ} (hs : s ∈ Icc a b) {n : ℕ}
    {M : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hM : ContinuousOn (Function.uncurry M) (Icc a b ×ˢ Icc a b)) (z : L2State a b n) :
    (∫ θ in s..b, ∫ η in θ..b, (M θ η).toEuclideanLin (z η)) =
      ∫ η in s..b, (matrixIntervalIntegral s η (fun θ ↦ M θ η)).toEuclideanLin (z η) := by
  have hM' : ContinuousOn (Function.uncurry fun η θ ↦ M θ η) (Icc a b ×ˢ Icc a b) :=
    hM.comp (continuous_snd.prodMk continuous_fst).continuousOn (fun _ hp ↦ ⟨hp.2, hp.1⟩)
  have hint : IntegrableOn (Function.uncurry fun η θ ↦ (M θ η).toEuclideanLin (z η))
      (Icc s b ×ˢ Icc s b) :=
    (integrableOn_uncurry_matVec_fst_Icc hM' z).mono_set
      (prod_mono (Icc_subset_Icc_left hs.1) (Icc_subset_Icc_left hs.1))
  rw [← intervalIntegral_swap_le hs.2 (Φ := fun η θ ↦ (M θ η).toEuclideanLin (z η)) hint]
  exact congr_matrixIntervalIntegral_eq hs.2 hM z (fun _ ↦ s) (fun η ↦ η)
    (fun _ hη ↦ ⟨hs.1, hη.1, hη.2⟩) (fun _ hη ↦ ⟨hs.1.trans hη.1, hη.2⟩)

private lemma swap_r1_r2 {a b s : ℝ} (hs : s ∈ Icc a b) {n : ℕ}
    {M : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hM : ContinuousOn (Function.uncurry M) (Icc a b ×ˢ Icc a b)) (z : L2State a b n) :
    (∫ θ in a..s, ∫ η in θ..b, (M θ η).toEuclideanLin (z η)) =
      (∫ η in a..s, (matrixIntervalIntegral a η (fun θ ↦ M θ η)).toEuclideanLin (z η)) +
      (∫ η in s..b, (matrixIntervalIntegral a s (fun θ ↦ M θ η)).toEuclideanLin (z η)) := by
  have hsplit : ∀ θ ∈ Icc a s,
      (∫ η in θ..b, (M θ η).toEuclideanLin (z η)) =
        (∫ η in θ..s, (M θ η).toEuclideanLin (z η)) +
        (∫ η in s..b, (M θ η).toEuclideanLin (z η)) := by
    intro θ hθ
    have hθ_ab : θ ∈ Icc a b := ⟨hθ.1, hθ.2.trans hs.2⟩
    exact (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_uncurry_slice_left hθ_ab hθ.1 hθ.2 hs.2 hM z)
      (intervalIntegrable_uncurry_slice_left hθ_ab hs.1 hs.2 le_rfl hM z)).symm
  have heq : (∫ θ in a..s, ∫ η in θ..b, (M θ η).toEuclideanLin (z η)) =
      (∫ θ in a..s, ∫ η in θ..s, (M θ η).toEuclideanLin (z η)) +
      (∫ θ in a..s, ∫ η in s..b, (M θ η).toEuclideanLin (z η)) := by
    have hcongr : (∫ θ in a..s, ∫ η in θ..b, (M θ η).toEuclideanLin (z η)) =
        ∫ θ in a..s, ((∫ η in θ..s, (M θ η).toEuclideanLin (z η)) +
          (∫ η in s..b, (M θ η).toEuclideanLin (z η))) := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le hs.1] at hθ
      exact hsplit θ hθ
    have hb : IntervalIntegrable
        (fun θ ↦ ∫ η in s..b, (M θ η).toEuclideanLin (z η)) volume a s := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1]
      have hM' : ContinuousOn
          (fun x : ℝ × ℝ ↦ (M x.1 x.2).toEuclideanLin.toContinuousLinearMap) (Icc a b ×ˢ Icc a b) :=
        continuous_toEuclideanCLM''.comp_continuousOn hM
      obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hM'
      set C₀ := max C 0
      refine (integrableOn_const (C := C₀ * ∫ η in Icc a b, ‖z η‖)
        (hs := measure_Ioc_lt_top.ne)).mono' ?_ ?_
      · let Ψ : ℝ × ℝ → StateVec n := fun x ↦ (M x.1 x.2).toEuclideanLin (z x.2)
        have hΨ : Integrable Ψ ((volume.restrict (Ioc a s)).prod (volume.restrict (Ioc s b))) := by
          rw [MeasureTheory.Measure.prod_restrict]
          exact (integrableOn_uncurry_matVec_Icc hM z).mono_set
            (prod_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2))
              (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs.1)))
        refine (MeasureTheory.AEStronglyMeasurable.integral_prod_right'
          hΨ.aestronglyMeasurable).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ _
        exact (intervalIntegral.integral_of_le hs.2).symm
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
        have hθ_ab : θ ∈ Icc a b := ⟨hθ.1.le, hθ.2.trans hs.2⟩
        have hz_int : IntegrableOn (fun η ↦ C₀ * ‖z η‖) (Icc a b) :=
          ((Lp.memLp z).integrable one_le_two).norm.const_mul C₀
        calc ‖∫ η in s..b, (M θ η).toEuclideanLin (z η)‖
            ≤ ∫ η in s..b, ‖(M θ η).toEuclideanLin (z η)‖ :=
              intervalIntegral.norm_integral_le_integral_norm hs.2
          _ ≤ ∫ η in s..b, C₀ * ‖z η‖ := by
              refine intervalIntegral.integral_mono_on hs.2 ?_ ?_ fun η hη ↦ ?_
              · exact (intervalIntegrable_uncurry_slice_left hθ_ab hs.1 hs.2 le_rfl hM z).norm
              · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2]
                exact hz_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs.1))
              · have hle : ‖(M θ η).toEuclideanLin.toContinuousLinearMap‖ ≤ C₀ :=
                  (hC (θ, η) ⟨hθ_ab, ⟨hs.1.trans hη.1, hη.2⟩⟩).trans (le_max_left C 0)
                calc ‖(M θ η).toEuclideanLin (z η)‖
                    ≤ ‖(M θ η).toEuclideanLin.toContinuousLinearMap‖ * ‖z η‖ :=
                      ((M θ η).toEuclideanLin.toContinuousLinearMap).le_opNorm (z η)
                  _ ≤ C₀ * ‖z η‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
          _ = ∫ η in Ioc s b, C₀ * ‖z η‖ := intervalIntegral.integral_of_le hs.2
          _ ≤ ∫ η in Icc a b, C₀ * ‖z η‖ :=
              MeasureTheory.setIntegral_mono_set hz_int
                (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (le_max_right C 0) (norm_nonneg _))
                (Filter.Eventually.of_forall fun _ hη ↦ ⟨hs.1.trans hη.1.le, hη.2⟩)
          _ = C₀ * ∫ η in Icc a b, ‖z η‖ := MeasureTheory.integral_const_mul C₀ (fun η ↦ ‖z η‖)
    have ha : IntervalIntegrable
        (fun θ ↦ ∫ η in θ..s, (M θ η).toEuclideanLin (z η)) volume a s := by
      have ha_all : IntervalIntegrable
          (fun θ ↦ ∫ η in θ..b, (M θ η).toEuclideanLin (z η)) volume a s := by
        have hsub : uIcc a s ⊆ uIcc a b := by
          rw [uIcc_of_le hs.1, uIcc_of_le (hs.1.trans hs.2)]
          exact Icc_subset_Icc_right hs.2
        have h0 := (intervalIntegrable_kernel_inner_r2 ⟨le_rfl, hs.1.trans hs.2⟩
          (continuousOn_const (c := (1 : Matrix (Fin n) (Fin n) ℝ))) hM z).mono_set hsub
        refine h0.congr fun θ _ ↦ ?_
        simp [Matrix.toEuclideanLin]
      refine (ha_all.sub hb).congr fun θ hθ ↦ ?_
      rw [uIoc_of_le hs.1] at hθ
      rw [hsplit θ (Ioc_subset_Icc_self hθ), add_sub_cancel_right]
    rw [hcongr, intervalIntegral.integral_add ha hb]
  have h1 : (∫ θ in a..s, ∫ η in θ..s, (M θ η).toEuclideanLin (z η)) =
      ∫ η in a..s, (matrixIntervalIntegral a η (fun θ ↦ M θ η)).toEuclideanLin (z η) := by
    have hM' : ContinuousOn (Function.uncurry fun η θ ↦ M θ η) (Icc a b ×ˢ Icc a b) :=
      hM.comp (continuous_snd.prodMk continuous_fst).continuousOn (fun _ hp ↦ ⟨hp.2, hp.1⟩)
    have hint : IntegrableOn (Function.uncurry fun η θ ↦ (M θ η).toEuclideanLin (z η))
        (Icc a s ×ˢ Icc a s) :=
      (integrableOn_uncurry_matVec_fst_Icc hM' z).mono_set
        (prod_mono (Icc_subset_Icc_right hs.2) (Icc_subset_Icc_right hs.2))
    rw [← intervalIntegral_swap_le hs.1
      (Φ := fun η θ ↦ (M θ η).toEuclideanLin (z η)) hint]
    exact congr_matrixIntervalIntegral_eq hs.1 hM z (fun _ ↦ a) (fun η ↦ η)
      (fun _ hη ↦ ⟨le_rfl, hη.1, hη.2.trans hs.2⟩) (fun _ hη ↦ ⟨hη.1, hη.2.trans hs.2⟩)
  have h2 : (∫ θ in a..s, ∫ η in s..b, (M θ η).toEuclideanLin (z η)) =
      ∫ η in s..b, (matrixIntervalIntegral a s (fun θ ↦ M θ η)).toEuclideanLin (z η) := by
    have hint : IntegrableOn (Function.uncurry fun θ η ↦ (M θ η).toEuclideanLin (z η))
        (Icc a s ×ˢ Icc s b) :=
      (integrableOn_uncurry_matVec_Icc hM z).mono_set
        (prod_mono (Icc_subset_Icc_right hs.2) (Icc_subset_Icc_left hs.1))
    rw [intervalIntegral_swap_rect hs.1 hs.2 hint]
    exact congr_matrixIntervalIntegral_eq hs.2 hM z (fun _ ↦ a) (fun _ ↦ s)
      (fun _ _ ↦ ⟨le_rfl, hs.1, hs.2⟩) (fun _ hη ↦ ⟨hs.1.trans hη.1, hη.2⟩)
  rw [heq, h1, h2]

private lemma swap_r2_r1 {a b s : ℝ} (hs : s ∈ Icc a b) {n : ℕ}
    {M : ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hM : ContinuousOn (Function.uncurry M) (Icc a b ×ˢ Icc a b)) (z : L2State a b n) :
    (∫ θ in s..b, ∫ η in a..θ, (M θ η).toEuclideanLin (z η)) =
      (∫ η in a..s, (matrixIntervalIntegral s b (fun θ ↦ M θ η)).toEuclideanLin (z η)) +
      (∫ η in s..b, (matrixIntervalIntegral η b (fun θ ↦ M θ η)).toEuclideanLin (z η)) := by
  have hsplit : ∀ θ ∈ Icc s b,
      (∫ η in a..θ, (M θ η).toEuclideanLin (z η)) =
        (∫ η in a..s, (M θ η).toEuclideanLin (z η)) +
        (∫ η in s..θ, (M θ η).toEuclideanLin (z η)) := by
    intro θ hθ
    have hθ_ab : θ ∈ Icc a b := ⟨hs.1.trans hθ.1, hθ.2⟩
    exact (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_uncurry_slice_left hθ_ab le_rfl hs.1 hs.2 hM z)
      (intervalIntegrable_uncurry_slice_left hθ_ab hs.1 hθ.1 hθ.2 hM z)).symm
  have heq : (∫ θ in s..b, ∫ η in a..θ, (M θ η).toEuclideanLin (z η)) =
      (∫ θ in s..b, ∫ η in a..s, (M θ η).toEuclideanLin (z η)) +
      (∫ θ in s..b, ∫ η in s..θ, (M θ η).toEuclideanLin (z η)) := by
    have hcongr : (∫ θ in s..b, ∫ η in a..θ, (M θ η).toEuclideanLin (z η)) =
        ∫ θ in s..b, ((∫ η in a..s, (M θ η).toEuclideanLin (z η)) +
          (∫ η in s..θ, (M θ η).toEuclideanLin (z η))) := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le hs.2] at hθ
      exact hsplit θ hθ
    have ha : IntervalIntegrable
        (fun θ ↦ ∫ η in a..s, (M θ η).toEuclideanLin (z η)) volume s b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2]
      have hM' : ContinuousOn
          (fun x : ℝ × ℝ ↦ (M x.1 x.2).toEuclideanLin.toContinuousLinearMap) (Icc a b ×ˢ Icc a b) :=
        continuous_toEuclideanCLM''.comp_continuousOn hM
      obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hM'
      set C₀ := max C 0
      refine (integrableOn_const (C := C₀ * ∫ η in Icc a b, ‖z η‖)
        (hs := measure_Ioc_lt_top.ne)).mono' ?_ ?_
      · let Ψ : ℝ × ℝ → StateVec n := fun x ↦ (M x.1 x.2).toEuclideanLin (z x.2)
        have hΨ : Integrable Ψ ((volume.restrict (Ioc s b)).prod (volume.restrict (Ioc a s))) := by
          rw [MeasureTheory.Measure.prod_restrict]
          exact (integrableOn_uncurry_matVec_Icc hM z).mono_set
            (prod_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs.1))
              (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)))
        refine (MeasureTheory.AEStronglyMeasurable.integral_prod_right'
          hΨ.aestronglyMeasurable).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ _
        exact (intervalIntegral.integral_of_le hs.1).symm
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
        have hθ_ab : θ ∈ Icc a b := ⟨hs.1.trans hθ.1.le, hθ.2⟩
        have hz_int : IntegrableOn (fun η ↦ C₀ * ‖z η‖) (Icc a b) :=
          ((Lp.memLp z).integrable one_le_two).norm.const_mul C₀
        calc ‖∫ η in a..s, (M θ η).toEuclideanLin (z η)‖
            ≤ ∫ η in a..s, ‖(M θ η).toEuclideanLin (z η)‖ :=
              intervalIntegral.norm_integral_le_integral_norm hs.1
          _ ≤ ∫ η in a..s, C₀ * ‖z η‖ := by
              refine intervalIntegral.integral_mono_on hs.1 ?_ ?_ fun η hη ↦ ?_
              · exact (intervalIntegrable_uncurry_slice_left hθ_ab le_rfl hs.1 hs.2 hM z).norm
              · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1]
                exact hz_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2))
              · have hle : ‖(M θ η).toEuclideanLin.toContinuousLinearMap‖ ≤ C₀ :=
                  (hC (θ, η) ⟨hθ_ab, ⟨hη.1, hη.2.trans hs.2⟩⟩).trans (le_max_left C 0)
                calc ‖(M θ η).toEuclideanLin (z η)‖
                    ≤ ‖(M θ η).toEuclideanLin.toContinuousLinearMap‖ * ‖z η‖ :=
                      ((M θ η).toEuclideanLin.toContinuousLinearMap).le_opNorm (z η)
                  _ ≤ C₀ * ‖z η‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
          _ = ∫ η in Ioc a s, C₀ * ‖z η‖ := intervalIntegral.integral_of_le hs.1
          _ ≤ ∫ η in Icc a b, C₀ * ‖z η‖ :=
              MeasureTheory.setIntegral_mono_set hz_int
                (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (le_max_right C 0) (norm_nonneg _))
                (Filter.Eventually.of_forall fun _ hη ↦ ⟨hη.1.le, hη.2.trans hs.2⟩)
          _ = C₀ * ∫ η in Icc a b, ‖z η‖ := MeasureTheory.integral_const_mul C₀ (fun η ↦ ‖z η‖)
    have hb : IntervalIntegrable
        (fun θ ↦ ∫ η in s..θ, (M θ η).toEuclideanLin (z η)) volume s b := by
      have hb_all : IntervalIntegrable
          (fun θ ↦ ∫ η in a..θ, (M θ η).toEuclideanLin (z η)) volume s b := by
        have hsub : uIcc s b ⊆ uIcc a b := by
          rw [uIcc_of_le hs.2, uIcc_of_le (hs.1.trans hs.2)]
          exact Icc_subset_Icc_left hs.1
        have h0 := (intervalIntegrable_kernel_inner_r1 ⟨hs.1.trans hs.2, le_rfl⟩
          (continuousOn_const (c := (1 : Matrix (Fin n) (Fin n) ℝ))) hM z).mono_set hsub
        refine h0.congr fun θ _ ↦ ?_
        simp [Matrix.toEuclideanLin]
      refine (hb_all.sub ha).congr fun θ hθ ↦ ?_
      rw [uIoc_of_le hs.2] at hθ
      rw [hsplit θ (Ioc_subset_Icc_self hθ), add_sub_cancel_left]
    rw [hcongr, intervalIntegral.integral_add ha hb]
  have h1 : (∫ θ in s..b, ∫ η in a..s, (M θ η).toEuclideanLin (z η)) =
      ∫ η in a..s, (matrixIntervalIntegral s b (fun θ ↦ M θ η)).toEuclideanLin (z η) := by
    have hint : IntegrableOn (Function.uncurry fun θ η ↦ (M θ η).toEuclideanLin (z η))
        (Icc s b ×ˢ Icc a s) :=
      (integrableOn_uncurry_matVec_Icc hM z).mono_set
        (prod_mono (Icc_subset_Icc_left hs.1) (Icc_subset_Icc_right hs.2))
    rw [intervalIntegral_swap_rect hs.2 hs.1 hint]
    exact congr_matrixIntervalIntegral_eq hs.1 hM z (fun _ ↦ s) (fun _ ↦ b)
      (fun _ _ ↦ ⟨hs.1, hs.2, le_rfl⟩) (fun _ hη ↦ ⟨hη.1, hη.2.trans hs.2⟩)
  have h2 : (∫ θ in s..b, ∫ η in s..θ, (M θ η).toEuclideanLin (z η)) =
      ∫ η in s..b, (matrixIntervalIntegral η b (fun θ ↦ M θ η)).toEuclideanLin (z η) := by
    have hint : IntegrableOn (Function.uncurry fun θ η ↦ (M θ η).toEuclideanLin (z η))
        (Icc s b ×ˢ Icc s b) :=
      (integrableOn_uncurry_matVec_Icc hM z).mono_set
        (prod_mono (Icc_subset_Icc_left hs.1) (Icc_subset_Icc_left hs.1))
    rw [intervalIntegral_swap_le hs.2 hint]
    exact congr_matrixIntervalIntegral_eq hs.2 hM z (fun η ↦ η) (fun _ ↦ b)
      (fun _ hη ↦ ⟨hs.1.trans hη.1, hη.2, le_rfl⟩) (fun _ hη ↦ ⟨hs.1.trans hη.1, hη.2⟩)
  rw [heq, h1, h2]

private lemma piEvalSnd_comp_eq {a b : ℝ} {m n : ℕ}
    (K₁ K₂ : PIParams a b m n) (x : StateVec m) (z : L2State a b n)
    {s : ℝ} (hs : s ∈ Icc a b) :
    piEvalSnd a b K₁ (piEvalFst a b K₂ x z) (piEvalSnd a b K₂ x z) s =
      piEvalSnd a b (piCompose a b K₁ K₂) x z s := by
  have hR1s : ContinuousOn (fun θ ↦ K₁.R1 s θ) (Icc a b) :=
    K₁.continuousOn_R1.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hθ ↦ ⟨hs, hθ⟩)
  have hR2s : ContinuousOn (fun θ ↦ K₁.R2 s θ) (Icc a b) :=
    K₁.continuousOn_R2.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hθ ↦ ⟨hs, hθ⟩)
  have hq1_a_s := intervalIntegrable_1d_slice le_rfl hs.1 hs.2 K₂.continuousOn_Q1 z
  have hq1_s_b := intervalIntegrable_1d_slice hs.1 hs.2 le_rfl K₂.continuousOn_Q1 z
  have hr1_1 : IntervalIntegrable
      (fun θ ↦ (K₁.R1 s θ).toEuclideanLin ((K₂.Q2 θ).toEuclideanLin x)) volume a s := by
    refine ContinuousOn.intervalIntegrable_of_Icc hs.1 ?_
    have hc : ContinuousOn (fun θ ↦ K₁.R1 s θ * K₂.Q2 θ) (Icc a b) :=
      continuousOn_matrix_mul hR1s K₂.continuousOn_Q2
    simp_rw [← toEuclideanLin_mul_apply]
    exact ContinuousOn.clm_apply
      (continuous_toEuclideanCLM''.comp_continuousOn (hc.mono (Icc_subset_Icc_right hs.2)))
      continuousOn_const
  have hr1_2 : IntervalIntegrable
      (fun θ ↦ (K₁.R1 s θ).toEuclideanLin ((K₂.S θ).toEuclideanLin (z θ))) volume a s := by
    simp_rw [← toEuclideanLin_mul_apply]
    exact intervalIntegrable_1d_slice le_rfl hs.1 hs.2
      (continuousOn_matrix_mul hR1s K₂.continuousOn_S) z
  have hr1_3 := intervalIntegrable_kernel_inner_r1 hs hR1s K₂.continuousOn_R1 z
  have hr1_4 : IntervalIntegrable
      (fun θ ↦ (K₁.R1 s θ).toEuclideanLin (∫ η in θ..b, (K₂.R2 θ η).toEuclideanLin (z η)))
      volume a s := by
    have hsub : uIcc a s ⊆ uIcc a b := by
      rw [uIcc_of_le hs.1, uIcc_of_le (hs.1.trans hs.2)]
      exact Icc_subset_Icc_right hs.2
    exact (intervalIntegrable_kernel_inner_r2 ⟨le_rfl, hs.1.trans hs.2⟩
      hR1s K₂.continuousOn_R2 z).mono_set hsub
  have hr2_1 : IntervalIntegrable
      (fun θ ↦ (K₁.R2 s θ).toEuclideanLin ((K₂.Q2 θ).toEuclideanLin x)) volume s b := by
    refine ContinuousOn.intervalIntegrable_of_Icc hs.2 ?_
    have hc : ContinuousOn (fun θ ↦ K₁.R2 s θ * K₂.Q2 θ) (Icc a b) :=
      continuousOn_matrix_mul hR2s K₂.continuousOn_Q2
    simp_rw [← toEuclideanLin_mul_apply]
    exact ContinuousOn.clm_apply
      (continuous_toEuclideanCLM''.comp_continuousOn (hc.mono (Icc_subset_Icc_left hs.1)))
      continuousOn_const
  have hr2_2 : IntervalIntegrable
      (fun θ ↦ (K₁.R2 s θ).toEuclideanLin ((K₂.S θ).toEuclideanLin (z θ))) volume s b := by
    simp_rw [← toEuclideanLin_mul_apply]
    exact intervalIntegrable_1d_slice hs.1 hs.2 le_rfl
      (continuousOn_matrix_mul hR2s K₂.continuousOn_S) z
  have hr2_3 : IntervalIntegrable
      (fun θ ↦ (K₁.R2 s θ).toEuclideanLin (∫ η in a..θ, (K₂.R1 θ η).toEuclideanLin (z η)))
      volume s b := by
    have hsub : uIcc s b ⊆ uIcc a b := by
      rw [uIcc_of_le hs.2, uIcc_of_le (hs.1.trans hs.2)]
      exact Icc_subset_Icc_left hs.1
    exact (intervalIntegrable_kernel_inner_r1 ⟨hs.1.trans hs.2, le_rfl⟩
      hR2s K₂.continuousOn_R1 z).mono_set hsub
  have hr2_4 := intervalIntegrable_kernel_inner_r2 hs hR2s K₂.continuousOn_R2 z
  have hexp_r1 : (∫ θ in a..s, (K₁.R1 s θ).toEuclideanLin (piEvalSnd a b K₂ x z θ)) =
      (∫ θ in a..s, (K₁.R1 s θ).toEuclideanLin ((K₂.Q2 θ).toEuclideanLin x)) +
      (∫ θ in a..s, (K₁.R1 s θ).toEuclideanLin ((K₂.S θ).toEuclideanLin (z θ))) +
      (∫ θ in a..s, (K₁.R1 s θ).toEuclideanLin
        (∫ η in a..θ, (K₂.R1 θ η).toEuclideanLin (z η))) +
      (∫ θ in a..s, (K₁.R1 s θ).toEuclideanLin
        (∫ η in θ..b, (K₂.R2 θ η).toEuclideanLin (z η))) := by
    simp_rw [piEvalSnd_def, map_add]
    rw [intervalIntegral.integral_add ((hr1_1.add hr1_2).add hr1_3) hr1_4,
      intervalIntegral.integral_add (hr1_1.add hr1_2) hr1_3,
      intervalIntegral.integral_add hr1_1 hr1_2]
  have hexp_r2 : (∫ θ in s..b, (K₁.R2 s θ).toEuclideanLin (piEvalSnd a b K₂ x z θ)) =
      (∫ θ in s..b, (K₁.R2 s θ).toEuclideanLin ((K₂.Q2 θ).toEuclideanLin x)) +
      (∫ θ in s..b, (K₁.R2 s θ).toEuclideanLin ((K₂.S θ).toEuclideanLin (z θ))) +
      (∫ θ in s..b, (K₁.R2 s θ).toEuclideanLin
        (∫ η in a..θ, (K₂.R1 θ η).toEuclideanLin (z η))) +
      (∫ θ in s..b, (K₁.R2 s θ).toEuclideanLin
        (∫ η in θ..b, (K₂.R2 θ η).toEuclideanLin (z η))) := by
    simp_rw [piEvalSnd_def, map_add]
    rw [intervalIntegral.integral_add ((hr2_1.add hr2_2).add hr2_3) hr2_4,
      intervalIntegral.integral_add (hr2_1.add hr2_2) hr2_3,
      intervalIntegral.integral_add hr2_1 hr2_2]
  have hq2_exp : (K₁.Q2 s).toEuclideanLin (piEvalFst a b K₂ x z) =
      (K₁.Q2 s * K₂.P).toEuclideanLin x +
      (∫ η in a..s, (K₁.Q2 s * K₂.Q1 η).toEuclideanLin (z η)) +
      (∫ η in s..b, (K₁.Q2 s * K₂.Q1 η).toEuclideanLin (z η)) := by
    rw [piEvalFst_def, map_add, toEuclideanLin_mul_apply,
      ← intervalIntegral.integral_add_adjacent_intervals hq1_a_s hq1_s_b, map_add]
    have hcongr1 : (K₁.Q2 s).toEuclideanLin (∫ η in a..s, (K₂.Q1 η).toEuclideanLin (z η)) =
        ∫ η in a..s, (K₁.Q2 s * K₂.Q1 η).toEuclideanLin (z η) := by
      rw [toEuclideanLin_intervalIntegral (K₁.Q2 s) hq1_a_s]
      exact intervalIntegral.integral_congr fun η _ ↦ (toEuclideanLin_mul_apply _ _ _).symm
    have hcongr2 : (K₁.Q2 s).toEuclideanLin (∫ η in s..b, (K₂.Q1 η).toEuclideanLin (z η)) =
        ∫ η in s..b, (K₁.Q2 s * K₂.Q1 η).toEuclideanLin (z η) := by
      rw [toEuclideanLin_intervalIntegral (K₁.Q2 s) hq1_s_b]
      exact intervalIntegral.integral_congr fun η _ ↦ (toEuclideanLin_mul_apply _ _ _).symm
    rw [hcongr1, hcongr2, add_assoc]
  have hs_exp : (K₁.S s).toEuclideanLin (piEvalSnd a b K₂ x z s) =
      (K₁.S s * K₂.Q2 s).toEuclideanLin x +
      (K₁.S s * K₂.S s).toEuclideanLin (z s) +
      (∫ η in a..s, (K₁.S s * K₂.R1 s η).toEuclideanLin (z η)) +
      (∫ η in s..b, (K₁.S s * K₂.R2 s η).toEuclideanLin (z η)) := by
    rw [piEvalSnd_def, map_add, map_add, map_add,
      toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
      toEuclideanLin_intervalIntegral (K₁.S s)
        (intervalIntegrable_uncurry_slice_left hs le_rfl hs.1 hs.2 K₂.continuousOn_R1 z),
      toEuclideanLin_intervalIntegral (K₁.S s)
        (intervalIntegrable_uncurry_slice_left hs hs.1 hs.2 le_rfl K₂.continuousOn_R2 z)]
    have hc1 : (∫ η in a..s, (K₁.S s).toEuclideanLin ((K₂.R1 s η).toEuclideanLin (z η))) =
        ∫ η in a..s, (K₁.S s * K₂.R1 s η).toEuclideanLin (z η) :=
      intervalIntegral.integral_congr fun η _ ↦ (toEuclideanLin_mul_apply _ _ _).symm
    have hc2 : (∫ η in s..b, (K₁.S s).toEuclideanLin ((K₂.R2 s η).toEuclideanLin (z η))) =
        ∫ η in s..b, (K₁.S s * K₂.R2 s η).toEuclideanLin (z η) :=
      intervalIntegral.integral_congr fun η _ ↦ (toEuclideanLin_mul_apply _ _ _).symm
    rw [hc1, hc2]
  have hM11 : ContinuousOn (Function.uncurry fun θ η ↦ K₁.R1 s θ * K₂.R1 θ η)
      (Icc a b ×ˢ Icc a b) :=
    continuousOn_matrix_mul
      (hR1s.comp continuousOn_fst (fun _ hp ↦ (mem_prod.mp hp).1)) K₂.continuousOn_R1
  have hM12 : ContinuousOn (Function.uncurry fun θ η ↦ K₁.R1 s θ * K₂.R2 θ η)
      (Icc a b ×ˢ Icc a b) :=
    continuousOn_matrix_mul
      (hR1s.comp continuousOn_fst (fun _ hp ↦ (mem_prod.mp hp).1)) K₂.continuousOn_R2
  have hM21 : ContinuousOn (Function.uncurry fun θ η ↦ K₁.R2 s θ * K₂.R1 θ η)
      (Icc a b ×ˢ Icc a b) :=
    continuousOn_matrix_mul
      (hR2s.comp continuousOn_fst (fun _ hp ↦ (mem_prod.mp hp).1)) K₂.continuousOn_R1
  have hM22 : ContinuousOn (Function.uncurry fun θ η ↦ K₁.R2 s θ * K₂.R2 θ η)
      (Icc a b ×ˢ Icc a b) :=
    continuousOn_matrix_mul
      (hR2s.comp continuousOn_fst (fun _ hp ↦ (mem_prod.mp hp).1)) K₂.continuousOn_R2
  have hdouble_11 :
      (∫ θ in a..s, (K₁.R1 s θ).toEuclideanLin (∫ η in a..θ, (K₂.R1 θ η).toEuclideanLin (z η))) =
        ∫ η in a..s, (matrixIntervalIntegral η s (fun θ ↦ K₁.R1 s θ * K₂.R1 θ η)).toEuclideanLin
          (z η) := by
    have heq : (∫ θ in a..s, (K₁.R1 s θ).toEuclideanLin
          (∫ η in a..θ, (K₂.R1 θ η).toEuclideanLin (z η))) =
        ∫ θ in a..s, ∫ η in a..θ, (K₁.R1 s θ * K₂.R1 θ η).toEuclideanLin (z η) := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le hs.1] at hθ
      have hθ_ab : θ ∈ Icc a b := ⟨hθ.1, hθ.2.trans hs.2⟩
      rw [toEuclideanLin_intervalIntegral (K₁.R1 s θ)
        (intervalIntegrable_uncurry_slice_left hθ_ab le_rfl hθ_ab.1 hθ_ab.2 K₂.continuousOn_R1 z)]
      exact intervalIntegral.integral_congr fun η _ ↦ (toEuclideanLin_mul_apply _ _ _).symm
    rw [heq]
    exact swap_r1_r1 hs hM11 z
  have hdouble_12 :
      (∫ θ in a..s, (K₁.R1 s θ).toEuclideanLin (∫ η in θ..b, (K₂.R2 θ η).toEuclideanLin (z η))) =
        (∫ η in a..s, (matrixIntervalIntegral a η (fun θ ↦ K₁.R1 s θ * K₂.R2 θ η)).toEuclideanLin
          (z η)) +
        (∫ η in s..b, (matrixIntervalIntegral a s (fun θ ↦ K₁.R1 s θ * K₂.R2 θ η)).toEuclideanLin
          (z η)) := by
    have heq : (∫ θ in a..s, (K₁.R1 s θ).toEuclideanLin
          (∫ η in θ..b, (K₂.R2 θ η).toEuclideanLin (z η))) =
        ∫ θ in a..s, ∫ η in θ..b, (K₁.R1 s θ * K₂.R2 θ η).toEuclideanLin (z η) := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le hs.1] at hθ
      have hθ_ab : θ ∈ Icc a b := ⟨hθ.1, hθ.2.trans hs.2⟩
      rw [toEuclideanLin_intervalIntegral (K₁.R1 s θ)
        (intervalIntegrable_uncurry_slice_left hθ_ab hθ_ab.1 hθ_ab.2 le_rfl K₂.continuousOn_R2 z)]
      exact intervalIntegral.integral_congr fun η _ ↦ (toEuclideanLin_mul_apply _ _ _).symm
    rw [heq]
    exact swap_r1_r2 hs hM12 z
  have hdouble_21 :
      (∫ θ in s..b, (K₁.R2 s θ).toEuclideanLin (∫ η in a..θ, (K₂.R1 θ η).toEuclideanLin (z η))) =
        (∫ η in a..s, (matrixIntervalIntegral s b (fun θ ↦ K₁.R2 s θ * K₂.R1 θ η)).toEuclideanLin
          (z η)) +
        (∫ η in s..b, (matrixIntervalIntegral η b (fun θ ↦ K₁.R2 s θ * K₂.R1 θ η)).toEuclideanLin
          (z η)) := by
    have heq : (∫ θ in s..b, (K₁.R2 s θ).toEuclideanLin
          (∫ η in a..θ, (K₂.R1 θ η).toEuclideanLin (z η))) =
        ∫ θ in s..b, ∫ η in a..θ, (K₁.R2 s θ * K₂.R1 θ η).toEuclideanLin (z η) := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le hs.2] at hθ
      have hθ_ab : θ ∈ Icc a b := ⟨hs.1.trans hθ.1, hθ.2⟩
      rw [toEuclideanLin_intervalIntegral (K₁.R2 s θ)
        (intervalIntegrable_uncurry_slice_left hθ_ab le_rfl hθ_ab.1 hθ_ab.2 K₂.continuousOn_R1 z)]
      exact intervalIntegral.integral_congr fun η _ ↦ (toEuclideanLin_mul_apply _ _ _).symm
    rw [heq]
    exact swap_r2_r1 hs hM21 z
  have hdouble_22 :
      (∫ θ in s..b, (K₁.R2 s θ).toEuclideanLin (∫ η in θ..b, (K₂.R2 θ η).toEuclideanLin (z η))) =
        ∫ η in s..b, (matrixIntervalIntegral s η (fun θ ↦ K₁.R2 s θ * K₂.R2 θ η)).toEuclideanLin
          (z η) := by
    have heq : (∫ θ in s..b, (K₁.R2 s θ).toEuclideanLin
          (∫ η in θ..b, (K₂.R2 θ η).toEuclideanLin (z η))) =
        ∫ θ in s..b, ∫ η in θ..b, (K₁.R2 s θ * K₂.R2 θ η).toEuclideanLin (z η) := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [uIcc_of_le hs.2] at hθ
      have hθ_ab : θ ∈ Icc a b := ⟨hs.1.trans hθ.1, hθ.2⟩
      rw [toEuclideanLin_intervalIntegral (K₁.R2 s θ)
        (intervalIntegrable_uncurry_slice_left hθ_ab hθ_ab.1 hθ_ab.2 le_rfl K₂.continuousOn_R2 z)]
      exact intervalIntegral.integral_congr fun η _ ↦ (toEuclideanLin_mul_apply _ _ _).symm
    rw [heq]
    exact swap_r2_r2 hs hM22 z
  have hq2_rhs : ((piCompose a b K₁ K₂).Q2 s).toEuclideanLin x =
      (K₁.Q2 s * K₂.P).toEuclideanLin x + (K₁.S s * K₂.Q2 s).toEuclideanLin x +
      (∫ θ in a..s, (K₁.R1 s θ).toEuclideanLin ((K₂.Q2 θ).toEuclideanLin x)) +
      (∫ θ in s..b, (K₁.R2 s θ).toEuclideanLin ((K₂.Q2 θ).toEuclideanLin x)) := by
    simp only [piCompose_Q2, toEuclideanLin_add_apply]
    rw [matrixIntervalIntegral_toEuclideanLin_sub le_rfl hs.1 hs.2
        (continuousOn_matrix_mul hR1s K₂.continuousOn_Q2) x,
      matrixIntervalIntegral_toEuclideanLin_sub hs.1 hs.2 le_rfl
        (continuousOn_matrix_mul hR2s K₂.continuousOn_Q2) x]
    simp_rw [toEuclideanLin_mul_apply]
  have hM12' : ContinuousOn (Function.uncurry fun η θ ↦ K₁.R1 s θ * K₂.R2 θ η)
      (Icc a b ×ˢ Icc a b) :=
    hM12.comp (continuous_snd.prodMk continuous_fst).continuousOn (fun _ hp ↦ ⟨hp.2, hp.1⟩)
  have hM21' : ContinuousOn (Function.uncurry fun η θ ↦ K₁.R2 s θ * K₂.R1 θ η)
      (Icc a b ×ˢ Icc a b) :=
    hM21.comp (continuous_snd.prodMk continuous_fst).continuousOn (fun _ hp ↦ ⟨hp.2, hp.1⟩)
  have hr1_rhs : (∫ η in a..s, ((piCompose a b K₁ K₂).R1 s η).toEuclideanLin (z η)) =
      (∫ η in a..s, (K₁.Q2 s * K₂.Q1 η).toEuclideanLin (z η)) +
      (∫ η in a..s, (K₁.S s * K₂.R1 s η).toEuclideanLin (z η)) +
      (∫ η in a..s, (K₁.R1 s η * K₂.S η).toEuclideanLin (z η)) +
      (∫ η in a..s, (matrixIntervalIntegral a η (fun θ ↦ K₁.R1 s θ * K₂.R2 θ η)).toEuclideanLin
        (z η)) +
      (∫ η in a..s, (matrixIntervalIntegral η s (fun θ ↦ K₁.R1 s θ * K₂.R1 θ η)).toEuclideanLin
        (z η)) +
      (∫ η in a..s, (matrixIntervalIntegral s b (fun θ ↦ K₁.R2 s θ * K₂.R1 θ η)).toEuclideanLin
        (z η)) := by
    have hK2R1s : ContinuousOn (fun η ↦ K₂.R1 s η) (Icc a b) :=
      K₂.continuousOn_R1.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hη ↦ ⟨hs, hη⟩)
    have i1 := intervalIntegrable_1d_slice le_rfl hs.1 hs.2
      (continuousOn_matrix_mul (continuousOn_const (c := K₁.Q2 s)) K₂.continuousOn_Q1) z
    have i2 := intervalIntegrable_1d_slice le_rfl hs.1 hs.2
      (continuousOn_matrix_mul (continuousOn_const (c := K₁.S s)) hK2R1s) z
    have i3 := intervalIntegrable_1d_slice le_rfl hs.1 hs.2
      (continuousOn_matrix_mul hR1s K₂.continuousOn_S) z
    have i4 : IntervalIntegrable
        (fun η ↦ (matrixIntervalIntegral a η (fun θ ↦ K₁.R1 s θ * K₂.R2 θ η)).toEuclideanLin
          (z η)) volume a s :=
      intervalIntegrable_1d_slice le_rfl hs.1 hs.2
        (continuousOn_param_matrixIntervalIntegral isCompact_Icc continuousOn_const
          continuousOn_id (fun _ hη ↦ ⟨le_rfl, hη.1, hη.2⟩) hM12') z
    have i5 : IntervalIntegrable
        (fun η ↦ (matrixIntervalIntegral η s (fun θ ↦ K₁.R1 s θ * K₂.R1 θ η)).toEuclideanLin
          (z η)) volume a s := by
      refine intervalIntegrable_1d_slice le_rfl hs.1 hs.2 ?_ z
      have hM11' : ContinuousOn (Function.uncurry fun η θ ↦ K₁.R1 s θ * K₂.R1 θ η)
          (Icc a b ×ˢ Icc a b) :=
        hM11.comp (continuous_snd.prodMk continuous_fst).continuousOn (fun _ hp ↦ ⟨hp.2, hp.1⟩)
      have ha_s := continuousOn_param_matrixIntervalIntegral isCompact_Icc continuousOn_const
        continuousOn_const (fun _ _ ↦ ⟨le_rfl, hs.1, hs.2⟩) hM11'
      have ha_η := continuousOn_param_matrixIntervalIntegral isCompact_Icc continuousOn_const
        continuousOn_id (fun _ hη ↦ ⟨le_rfl, hη.1, hη.2⟩) hM11'
      refine (ha_s.sub ha_η).congr fun η hη ↦ ?_
      ext i j
      dsimp only [Pi.sub_apply, Matrix.sub_apply, matrixIntervalIntegral_apply]
      have hc : ContinuousOn (fun θ ↦ (K₁.R1 s θ * K₂.R1 θ η) i j) (Icc a b) :=
        (continuous_apply_apply i j).comp_continuousOn
          (hM11'.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hθ ↦ ⟨hη, hθ⟩))
      have h_a_η : IntervalIntegrable (fun θ ↦ (K₁.R1 s θ * K₂.R1 θ η) i j) volume a η :=
        ContinuousOn.intervalIntegrable_of_Icc hη.1 (hc.mono (Icc_subset_Icc_right hη.2))
      have h_η_s : IntervalIntegrable (fun θ ↦ (K₁.R1 s θ * K₂.R1 θ η) i j) volume η s := by
        by_cases hηs : η ≤ s
        · exact ContinuousOn.intervalIntegrable_of_Icc hηs
            (hc.mono (Icc_subset_Icc hη.1 hs.2))
        · push Not at hηs
          exact (ContinuousOn.intervalIntegrable_of_Icc hηs.le
            (hc.mono (Icc_subset_Icc hs.1 hη.2))).symm
      exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals h_a_η h_η_s)
    have i6 : IntervalIntegrable
        (fun η ↦ (matrixIntervalIntegral s b (fun θ ↦ K₁.R2 s θ * K₂.R1 θ η)).toEuclideanLin
          (z η)) volume a s :=
      intervalIntegrable_1d_slice le_rfl hs.1 hs.2
        (continuousOn_param_matrixIntervalIntegral isCompact_Icc continuousOn_const
          continuousOn_const (fun _ _ ↦ ⟨hs.1, hs.2, le_rfl⟩) hM21') z
    simp_rw [piCompose_R1, toEuclideanLin_add_apply]
    rw [intervalIntegral.integral_add (((((i1.add i2).add i3).add i4).add i5)) i6,
      intervalIntegral.integral_add ((((i1.add i2).add i3).add i4)) i5,
      intervalIntegral.integral_add (((i1.add i2).add i3)) i4,
      intervalIntegral.integral_add (i1.add i2) i3,
      intervalIntegral.integral_add i1 i2]
  have hr2_rhs : (∫ η in s..b, ((piCompose a b K₁ K₂).R2 s η).toEuclideanLin (z η)) =
      (∫ η in s..b, (K₁.Q2 s * K₂.Q1 η).toEuclideanLin (z η)) +
      (∫ η in s..b, (K₁.S s * K₂.R2 s η).toEuclideanLin (z η)) +
      (∫ η in s..b, (K₁.R2 s η * K₂.S η).toEuclideanLin (z η)) +
      (∫ η in s..b, (matrixIntervalIntegral a s (fun θ ↦ K₁.R1 s θ * K₂.R2 θ η)).toEuclideanLin
        (z η)) +
      (∫ η in s..b, (matrixIntervalIntegral s η (fun θ ↦ K₁.R2 s θ * K₂.R2 θ η)).toEuclideanLin
        (z η)) +
      (∫ η in s..b, (matrixIntervalIntegral η b (fun θ ↦ K₁.R2 s θ * K₂.R1 θ η)).toEuclideanLin
        (z η)) := by
    have hK2R2s : ContinuousOn (fun η ↦ K₂.R2 s η) (Icc a b) :=
      K₂.continuousOn_R2.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hη ↦ ⟨hs, hη⟩)
    have i1 := intervalIntegrable_1d_slice hs.1 hs.2 le_rfl
      (continuousOn_matrix_mul (continuousOn_const (c := K₁.Q2 s)) K₂.continuousOn_Q1) z
    have i2 := intervalIntegrable_1d_slice hs.1 hs.2 le_rfl
      (continuousOn_matrix_mul (continuousOn_const (c := K₁.S s)) hK2R2s) z
    have i3 := intervalIntegrable_1d_slice hs.1 hs.2 le_rfl
      (continuousOn_matrix_mul hR2s K₂.continuousOn_S) z
    have i4 : IntervalIntegrable
        (fun η ↦ (matrixIntervalIntegral a s (fun θ ↦ K₁.R1 s θ * K₂.R2 θ η)).toEuclideanLin
          (z η)) volume s b :=
      intervalIntegrable_1d_slice hs.1 hs.2 le_rfl
        (continuousOn_param_matrixIntervalIntegral isCompact_Icc continuousOn_const
          continuousOn_const (fun _ _ ↦ ⟨le_rfl, hs.1, hs.2⟩) hM12') z
    have i5 : IntervalIntegrable
        (fun η ↦ (matrixIntervalIntegral s η (fun θ ↦ K₁.R2 s θ * K₂.R2 θ η)).toEuclideanLin
          (z η)) volume s b := by
      refine intervalIntegrable_1d_slice hs.1 hs.2 le_rfl ?_ z
      have hM22' : ContinuousOn (Function.uncurry fun η θ ↦ K₁.R2 s θ * K₂.R2 θ η)
          (Icc a b ×ˢ Icc a b) :=
        hM22.comp (continuous_snd.prodMk continuous_fst).continuousOn (fun _ hp ↦ ⟨hp.2, hp.1⟩)
      have ha_η := continuousOn_param_matrixIntervalIntegral isCompact_Icc continuousOn_const
        continuousOn_id (fun _ hη ↦ ⟨le_rfl, hη.1, hη.2⟩) hM22'
      have ha_s := continuousOn_param_matrixIntervalIntegral isCompact_Icc continuousOn_const
        continuousOn_const (fun _ _ ↦ ⟨le_rfl, hs.1, hs.2⟩) hM22'
      refine (ha_η.sub ha_s).congr fun η hη ↦ ?_
      ext i j
      dsimp only [Pi.sub_apply, Matrix.sub_apply, matrixIntervalIntegral_apply]
      have hc : ContinuousOn (fun θ ↦ (K₁.R2 s θ * K₂.R2 θ η) i j) (Icc a b) :=
        (continuous_apply_apply i j).comp_continuousOn
          (hM22'.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hθ ↦ ⟨hη, hθ⟩))
      have h_a_s : IntervalIntegrable (fun θ ↦ (K₁.R2 s θ * K₂.R2 θ η) i j) volume a s :=
        ContinuousOn.intervalIntegrable_of_Icc hs.1 (hc.mono (Icc_subset_Icc_right hs.2))
      have h_s_η : IntervalIntegrable (fun θ ↦ (K₁.R2 s θ * K₂.R2 θ η) i j) volume s η := by
        by_cases hsη : s ≤ η
        · exact ContinuousOn.intervalIntegrable_of_Icc hsη
            (hc.mono (Icc_subset_Icc hs.1 hη.2))
        · push Not at hsη
          exact (ContinuousOn.intervalIntegrable_of_Icc hsη.le
            (hc.mono (Icc_subset_Icc hη.1 hs.2))).symm
      exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals h_a_s h_s_η)
    have i6 : IntervalIntegrable
        (fun η ↦ (matrixIntervalIntegral η b (fun θ ↦ K₁.R2 s θ * K₂.R1 θ η)).toEuclideanLin
          (z η)) volume s b :=
      intervalIntegrable_1d_slice hs.1 hs.2 le_rfl
        (continuousOn_param_matrixIntervalIntegral isCompact_Icc continuousOn_id
          continuousOn_const (fun _ hη ↦ ⟨hη.1, hη.2, le_rfl⟩) hM21') z
    simp_rw [piCompose_R2, toEuclideanLin_add_apply]
    rw [intervalIntegral.integral_add (((((i1.add i2).add i3).add i4).add i5)) i6,
      intervalIntegral.integral_add ((((i1.add i2).add i3).add i4)) i5,
      intervalIntegral.integral_add (((i1.add i2).add i3)) i4,
      intervalIntegral.integral_add (i1.add i2) i3,
      intervalIntegral.integral_add i1 i2]
  have hr1_s_c : (∫ θ in a..s, (K₁.R1 s θ).toEuclideanLin ((K₂.S θ).toEuclideanLin (z θ))) =
      ∫ η in a..s, (K₁.R1 s η * K₂.S η).toEuclideanLin (z η) :=
    intervalIntegral.integral_congr fun η _ ↦ (toEuclideanLin_mul_apply _ _ _).symm
  have hr2_s_c : (∫ θ in s..b, (K₁.R2 s θ).toEuclideanLin ((K₂.S θ).toEuclideanLin (z θ))) =
      ∫ η in s..b, (K₁.R2 s η * K₂.S η).toEuclideanLin (z η) :=
    intervalIntegral.integral_congr fun η _ ↦ (toEuclideanLin_mul_apply _ _ _).symm
  rw [piEvalSnd_def, hq2_exp, hs_exp, hexp_r1, hexp_r2,
    hr1_s_c, hr2_s_c, hdouble_11, hdouble_12, hdouble_21, hdouble_22,
    piEvalSnd_def, hq2_rhs, piCompose_S, toEuclideanLin_mul_apply, hr1_rhs, hr2_rhs]
  abel

/-- Operator composition identity `𝒫_{K₁} ∘ 𝒫_{K₂} = 𝒫_{K₁ × K₂}` on `ℝ^m × L₂^n([a, b])`
(Lemma 4, Eqs. (16)–(17)). -/
theorem piOp_comp {a b : ℝ} (hab : a ≤ b) {m n : ℕ} (K₁ K₂ : PIParams a b m n) :
    (piOp hab K₁).comp (piOp hab K₂) = piOp hab (piCompose a b K₁ K₂) := by
  refine ContinuousLinearMap.ext fun u ↦ WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · set x := (WithLp.ofLp u).1
    set z := (WithLp.ofLp u).2
    simp only [ContinuousLinearMap.comp_apply, piOp_apply_fst]
    have hae : ∀ᵐ s ∂volume, s ∈ uIoc a b →
        (K₁.Q1 s).toEuclideanLin ((WithLp.ofLp (piOp hab K₂ u)).2 s) =
          (K₁.Q1 s).toEuclideanLin (piEvalSnd a b K₂ x z s) := by
      have h2 := piOp_apply_snd_ae hab K₂ u
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc] at h2
      filter_upwards [h2] with s hs_ae hs_uIoc
      rw [uIoc_of_le hab] at hs_uIoc
      rw [hs_ae (Ioc_subset_Icc_self hs_uIoc)]
    have heq_fst : piEvalFst a b K₁ (piEvalFst a b K₂ x z) (WithLp.ofLp (piOp hab K₂ u)).2 =
        piEvalFst a b K₁ (piEvalFst a b K₂ x z) (piEvalSnd a b K₂ x z) := by
      simp only [piEvalFst_def]
      congr 1
      exact intervalIntegral.integral_congr_ae hae
    rw [heq_fst, piEvalFst_comp_eq hab K₁ K₂ x z]
  · set x := (WithLp.ofLp u).1
    set z := (WithLp.ofLp u).2
    rw [Lp.ext_iff]
    simp only [ContinuousLinearMap.comp_apply]
    have h1 := piOp_apply_snd_ae hab K₁ (piOp hab K₂ u)
    have h2 := piOp_apply_snd_ae hab K₂ u
    have h3 := piOp_apply_snd_ae hab (piCompose a b K₁ K₂) u
    have h2' := h2
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc] at h2'
    filter_upwards [ae_restrict_mem measurableSet_Icc, h1, h2, h3] with s hs hs1 hs2 hs3
    rw [hs1, hs3, piOp_apply_fst]
    have heq_snd :
        piEvalSnd a b K₁ (piEvalFst a b K₂ x z) (WithLp.ofLp (piOp hab K₂ u)).2 s =
          piEvalSnd a b K₁ (piEvalFst a b K₂ x z) (piEvalSnd a b K₂ x z) s := by
      dsimp only [x, z]
      rw [piEvalSnd_def, piEvalSnd_def, hs2]
      congr 1
      · congr 1
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [h2'] with η hη_ae hη_uIoc
        rw [uIoc_of_le hs.1] at hη_uIoc
        rw [hη_ae ⟨hη_uIoc.1.le, hη_uIoc.2.trans hs.2⟩]
      · refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [h2'] with η hη_ae hη_uIoc
        rw [uIoc_of_le hs.2] at hη_uIoc
        rw [hη_ae ⟨hs.1.trans hη_uIoc.1.le, hη_uIoc.2⟩]
    rw [heq_snd, piEvalSnd_comp_eq K₁ K₂ x z hs]

end

end Papers.arxiv_1812_07186
