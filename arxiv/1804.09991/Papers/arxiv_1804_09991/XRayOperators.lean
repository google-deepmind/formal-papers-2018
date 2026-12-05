module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Tovey, Martin Benning, Christoph
   Brune, Marinus J. Lagerwerf, Sean M. Collins, Rowan K. Leary, Paul A. Midgley, Carola-Bibiane
   Schoenlieb, "Directional Sinogram Inpainting for Limited Angle Tomography", arXiv:1804.09991
   (v2), https://arxiv.org/abs/1804.09991, DOI: https://doi.org/10.1088/1361-6420/aaf2fe.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Sets.Opens

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# 2D X-Ray Transform and Bounded Sinogram Operators (Section 2.1 & Section 3)

This module defines the 2D X-ray transform in sinogram coordinates (`xrayTransform2D`,
`xraySinogram`) on `sinoStrip = [0, π) × ℝ`, and
constructs the bounded linear operators used in the joint model (Theorem 3.1):

* `Papers.arxiv_1804_09991.xraySinogramL2CLM`: `ℛ : L²(Ω) →L[ℝ] L²(ℝ²)` on bounded open `Ω`.
* `Papers.arxiv_1804_09991.xraySinogramL1CLM`: `ℛ : L²(Ω) →L[ℝ] L¹(ℝ²)` on bounded open `Ω`.
* `Papers.arxiv_1804_09991.restrictL2CLM`: restriction `L²(ℝ²) →L[ℝ] L²(Ω')`.
* `Papers.arxiv_1804_09991.weightedSinoCLM`: weighted sinogram multiplier `1_{sinoStrip} √α₁`.
-/

namespace Papers.arxiv_1804_09991

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal RealInnerProductSpace Topology

@[expose] public section

/-! ### 1. 2D X-ray Transform in Sinogram Coordinates (Section 2.1, eq. (2.1)) -/

section XRay2D

/-- Unit ray direction `θ(ϑ) = (cos ϑ, sin ϑ) ∈ S¹ ⊂ ℝ²` at angle `ϑ`. -/
noncomputable def unitDir (ϑ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos ϑ, Real.sin ϑ]

/-- Unit detector-axis direction `θ⊥(ϑ) = (-sin ϑ, cos ϑ) ∈ ℝ²` orthogonal to `θ(ϑ)`. -/
noncomputable def unitDirPerp (ϑ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-Real.sin ϑ, Real.cos ϑ]

private lemma continuous_unitDir : Continuous unitDir := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact Real.continuous_cos
  · exact Real.continuous_sin

private lemma continuous_unitDirPerp : Continuous unitDirPerp := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact Real.continuous_sin.neg
  · exact Real.continuous_cos

lemma norm_unitDir (ϑ : ℝ) : ‖unitDir ϑ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [unitDir, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq, Real.sqrt_one]

lemma norm_unitDirPerp (ϑ : ℝ) : ‖unitDirPerp ϑ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [unitDirPerp, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, neg_sq]
  have h : Real.sin ϑ ^ 2 + Real.cos ϑ ^ 2 = 1 := Real.sin_sq_add_cos_sq ϑ
  rw [h, Real.sqrt_one]

lemma inner_unitDirPerp_unitDir (ϑ : ℝ) :
    inner ℝ (unitDirPerp ϑ) (unitDir ϑ) = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, unitDirPerp, unitDir, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]
  ring

/-- **2D X-ray transform in sinogram coordinates** (Section 2.1, eq. (2.1)):
`ℛ u(ϑ, s) = ∫ t : ℝ, u(s θ⊥(ϑ) + t θ(ϑ))`. -/
noncomputable def xrayTransform2D (u : EuclideanSpace ℝ (Fin 2) → ℝ) (ϑ s : ℝ) : ℝ :=
  ∫ t : ℝ, u (s • unitDirPerp ϑ + t • unitDir ϑ)

theorem xrayTransform2D_apply (u : EuclideanSpace ℝ (Fin 2) → ℝ) (ϑ s : ℝ) :
    xrayTransform2D u ϑ s = ∫ t : ℝ, u (s • unitDirPerp ϑ + t • unitDir ϑ) := rfl

theorem xrayTransform2D_nonneg {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ∀ x, 0 ≤ u x)
    (ϑ s : ℝ) : 0 ≤ xrayTransform2D u ϑ s := by
  rw [xrayTransform2D_apply]
  exact integral_nonneg fun t ↦ hu _

theorem xrayTransform2D_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) (ϑ s : ℝ) :
    xrayTransform2D (c • u) ϑ s = c * xrayTransform2D u ϑ s := by
  simp only [xrayTransform2D_apply, Pi.smul_apply, smul_eq_mul, integral_const_mul]

/-- The 180-degree sinogram strip `[0, π) × ℝ ⊂ ℝ²`. -/
def sinoStrip : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 0 ∈ Set.Ico 0 Real.pi}

theorem measurableSet_sinoStrip : MeasurableSet sinoStrip :=
  measurableSet_Ico.preimage
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.measurable)

/-- 2D X-ray sinogram supported on the 180-degree strip `[0, π) × ℝ` and zero outside. -/
noncomputable def xraySinogram (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : ℝ := by
  classical
  exact if y ∈ sinoStrip then xrayTransform2D u (y 0) (y 1) else 0

private lemma norm_sq_ray (ϑ s t : ℝ) :
    ‖s • unitDirPerp ϑ + t • unitDir ϑ‖ ^ 2 = s ^ 2 + t ^ 2 := by
  rw [norm_add_sq_real, inner_smul_left, inner_smul_right, inner_unitDirPerp_unitDir,
    norm_smul, norm_smul, norm_unitDirPerp, norm_unitDir]
  simp only [mul_zero, mul_one, Real.norm_eq_abs, sq_abs]
  ring

theorem xrayTransform2D_eq_zero_of_abs_gt {u : EuclideanSpace ℝ (Fin 2) → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hu : ∀ x, x ∉ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R → u x = 0)
    (ϑ s : ℝ) (hs : R < |s|) : xrayTransform2D u ϑ s = 0 := by
  rw [xrayTransform2D_apply]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun t ↦ hu _ fun hmem ↦ ?_)
  rw [mem_closedBall_zero_iff] at hmem
  have h1 : ‖s • unitDirPerp ϑ + t • unitDir ϑ‖ ^ 2 ≤ R ^ 2 := by
    nlinarith [norm_nonneg (s • unitDirPerp ϑ + t • unitDir ϑ)]
  rw [norm_sq_ray] at h1
  nlinarith [sq_abs s, sq_nonneg t]

theorem xraySinogram_eq_zero_of_notMem_or_abs_gt {u : EuclideanSpace ℝ (Fin 2) → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hu : ∀ x, x ∉ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R → u x = 0)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∉ sinoStrip ∨ R < |y 1|) :
    xraySinogram u y = 0 := by
  unfold xraySinogram
  rcases hy with hy | hy
  · simp [hy]
  · split_ifs
    · exact xrayTransform2D_eq_zero_of_abs_gt hR hu (y 0) (y 1) hy
    · rfl

end XRay2D
end

public section

section XRayOperators

private noncomputable def rotEquiv (ϑ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toFun := fun x ↦ x 0 • unitDirPerp ϑ + x 1 • unitDir ϑ
    invFun := fun y ↦ !₂[inner ℝ (unitDirPerp ϑ) y, inner ℝ (unitDir ϑ) y]
    map_add' := fun x y ↦ by simp only [PiLp.add_apply, add_smul]; abel
    map_smul' := fun c x ↦ by
      simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add]
    left_inv := fun x ↦ by
      have hcomm : inner ℝ (unitDir ϑ) (unitDirPerp ϑ) = 0 := by
        rw [real_inner_comm]; exact inner_unitDirPerp_unitDir ϑ
      ext i; fin_cases i
      · simp [inner_add_right, inner_smul_right, norm_unitDirPerp, inner_unitDirPerp_unitDir]
      · simp [inner_add_right, inner_smul_right, norm_unitDir, hcomm]
    right_inv := fun y ↦ by
      have hsc := Real.sin_sq_add_cos_sq ϑ
      ext i; fin_cases i
      · change inner ℝ (unitDirPerp ϑ) y * -Real.sin ϑ +
            inner ℝ (unitDir ϑ) y * Real.cos ϑ = y.ofLp 0
        simp only [PiLp.inner_apply, Fin.sum_univ_two, unitDirPerp, unitDir,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          RCLike.inner_apply, conj_trivial]
        calc
          _ = y.ofLp 0 * (Real.sin ϑ ^ 2 + Real.cos ϑ ^ 2) := by ring
          _ = y.ofLp 0 := by rw [hsc, mul_one]
      · change inner ℝ (unitDirPerp ϑ) y * Real.cos ϑ +
            inner ℝ (unitDir ϑ) y * Real.sin ϑ = y.ofLp 1
        simp only [PiLp.inner_apply, Fin.sum_univ_two, unitDirPerp, unitDir,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          RCLike.inner_apply, conj_trivial]
        calc
          _ = y.ofLp 1 * (Real.sin ϑ ^ 2 + Real.cos ϑ ^ 2) := by ring
          _ = y.ofLp 1 := by rw [hsc, mul_one]
    norm_map' := fun x ↦ by
      change ‖x 0 • unitDirPerp ϑ + x 1 • unitDir ϑ‖ = ‖x‖
      have hsq : ‖x 0 • unitDirPerp ϑ + x 1 • unitDir ϑ‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sq_ray, EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (x 0 • unitDirPerp ϑ + x 1 • unitDir ϑ), norm_nonneg x] }

private noncomputable def toEuc2Equiv : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  MeasurableEquiv.finTwoArrow.symm.trans
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toHomeomorph.toMeasurableEquiv

private lemma toEuc2Equiv_mp : MeasurePreserving toEuc2Equiv (volume.prod volume) volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm

private noncomputable def rayMapEquiv (ϑ : ℝ) : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  toEuc2Equiv.trans (rotEquiv ϑ).toHomeomorph.toMeasurableEquiv

private lemma rayMapEquiv_apply (ϑ : ℝ) (p : ℝ × ℝ) :
    rayMapEquiv ϑ p = p.1 • unitDirPerp ϑ + p.2 • unitDir ϑ := by
  simp [rayMapEquiv, rotEquiv, toEuc2Equiv]

private lemma rayMapEquiv_mp (ϑ : ℝ) :
    MeasurePreserving (rayMapEquiv ϑ) (volume.prod volume) volume :=
  (rotEquiv ϑ).measurePreserving.comp toEuc2Equiv_mp

private lemma continuous_rayMap_triple :
    Continuous fun q : (ℝ × ℝ) × ℝ ↦ rayMapEquiv q.1.1 (q.1.2, q.2) := by
  simp_rw [rayMapEquiv_apply]
  exact ((continuous_snd.comp continuous_fst).smul
    (continuous_unitDirPerp.comp (continuous_fst.comp continuous_fst))).add
    (continuous_snd.smul (continuous_unitDir.comp (continuous_fst.comp continuous_fst)))

private lemma rayMap_lintegral_zero {N : Set (EuclideanSpace ℝ (Fin 2))}
    (hN_meas : MeasurableSet N) (hN : volume N = 0) :
    ∫⁻ p : ℝ × ℝ, ∫⁻ t : ℝ,
      ({q : (ℝ × ℝ) × ℝ | rayMapEquiv q.1.1 (q.1.2, q.2) ∈ N}.indicator
        (1 : (ℝ × ℝ) × ℝ → ℝ≥0∞) (p, t)) ∂volume ∂(volume.prod volume) = 0 := by
  have hS_meas : MeasurableSet {q : (ℝ × ℝ) × ℝ | rayMapEquiv q.1.1 (q.1.2, q.2) ∈ N} :=
    hN_meas.preimage continuous_rayMap_triple.measurable
  have hindS : Measurable
      ({q : (ℝ × ℝ) × ℝ | rayMapEquiv q.1.1 (q.1.2, q.2) ∈ N}.indicator
        (1 : (ℝ × ℝ) × ℝ → ℝ≥0∞)) :=
    measurable_const.indicator hS_meas
  have houter_meas : Measurable fun p : ℝ × ℝ ↦
      ∫⁻ t : ℝ, ({q : (ℝ × ℝ) × ℝ | rayMapEquiv q.1.1 (q.1.2, q.2) ∈ N}.indicator
        (1 : (ℝ × ℝ) × ℝ → ℝ≥0∞) (p, t)) ∂volume :=
    Measurable.lintegral_prod_right' hindS
  rw [lintegral_prod _ houter_meas.aemeasurable]
  have h1 : ∀ ϑ : ℝ, ∫⁻ s : ℝ, ∫⁻ t : ℝ,
      ({q : (ℝ × ℝ) × ℝ | rayMapEquiv q.1.1 (q.1.2, q.2) ∈ N}.indicator
        (1 : (ℝ × ℝ) × ℝ → ℝ≥0∞) ((ϑ, s), t)) ∂volume ∂volume = 0 := fun ϑ ↦ by
    have hmϑ : Measurable fun st : ℝ × ℝ ↦
        ({q : (ℝ × ℝ) × ℝ | rayMapEquiv q.1.1 (q.1.2, q.2) ∈ N}.indicator
          (1 : (ℝ × ℝ) × ℝ → ℝ≥0∞) ((ϑ, st.1), st.2)) :=
      hindS.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    rw [← lintegral_prod (fun st : ℝ × ℝ ↦
        ({q : (ℝ × ℝ) × ℝ | rayMapEquiv q.1.1 (q.1.2, q.2) ∈ N}.indicator
          (1 : (ℝ × ℝ) × ℝ → ℝ≥0∞) ((ϑ, st.1), st.2))) hmϑ.aemeasurable]
    have hset : (fun st : ℝ × ℝ ↦
        ({q : (ℝ × ℝ) × ℝ | rayMapEquiv q.1.1 (q.1.2, q.2) ∈ N}.indicator
          (1 : (ℝ × ℝ) × ℝ → ℝ≥0∞) ((ϑ, st.1), st.2))) =
        ((rayMapEquiv ϑ) ⁻¹' N).indicator 1 := by
      ext ⟨s, t⟩
      by_cases h : rayMapEquiv ϑ (s, t) ∈ N
      · have h1 : ((ϑ, s), t) ∈ {q : (ℝ × ℝ) × ℝ | rayMapEquiv q.1.1 (q.1.2, q.2) ∈ N} := h
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem (Set.mem_preimage.2 h)]; rfl
      · have h1 : ((ϑ, s), t) ∉ {q : (ℝ × ℝ) × ℝ | rayMapEquiv q.1.1 (q.1.2, q.2) ∈ N} := h
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (mt Set.mem_preimage.1 h)]
    rw [hset, lintegral_indicator_one (hN_meas.preimage (rayMapEquiv ϑ).measurable),
      (rayMapEquiv_mp ϑ).measure_preimage hN_meas.nullMeasurableSet, hN]
  simp only [h1, lintegral_zero]

private lemma rayMap_ae_preimage_null {N : Set (EuclideanSpace ℝ (Fin 2))}
    (hN_meas : MeasurableSet N) (hN : volume N = 0) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin 2) ∂volume,
      ∀ᵐ t : ℝ ∂volume, rayMapEquiv (y 0) (y 1, t) ∉ N := by
  have hS_meas : MeasurableSet {q : (ℝ × ℝ) × ℝ | rayMapEquiv q.1.1 (q.1.2, q.2) ∈ N} :=
    hN_meas.preimage continuous_rayMap_triple.measurable
  have hindS : Measurable
      ({q : (ℝ × ℝ) × ℝ | rayMapEquiv q.1.1 (q.1.2, q.2) ∈ N}.indicator
        (1 : (ℝ × ℝ) × ℝ → ℝ≥0∞)) :=
    measurable_const.indicator hS_meas
  have houter_meas : Measurable fun p : ℝ × ℝ ↦
      ∫⁻ t : ℝ, ({q : (ℝ × ℝ) × ℝ | rayMapEquiv q.1.1 (q.1.2, q.2) ∈ N}.indicator
        (1 : (ℝ × ℝ) × ℝ → ℝ≥0∞) (p, t)) ∂volume :=
    Measurable.lintegral_prod_right' hindS
  have hae_prod : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      ∫⁻ t : ℝ, ({q : (ℝ × ℝ) × ℝ | rayMapEquiv q.1.1 (q.1.2, q.2) ∈ N}.indicator
        (1 : (ℝ × ℝ) × ℝ → ℝ≥0∞) (p, t)) ∂volume = 0 :=
    (lintegral_eq_zero_iff houter_meas).1 (rayMap_lintegral_zero hN_meas hN)
  filter_upwards [toEuc2Equiv_mp.symm.quasiMeasurePreserving.ae hae_prod] with y hy
  have hto : toEuc2Equiv.symm y = (y 0, y 1) := by simp [toEuc2Equiv]
  rw [hto] at hy
  have hm : Measurable fun t : ℝ ↦
      ({q : (ℝ × ℝ) × ℝ | rayMapEquiv q.1.1 (q.1.2, q.2) ∈ N}.indicator
        (1 : (ℝ × ℝ) × ℝ → ℝ≥0∞) ((y 0, y 1), t)) :=
    hindS.comp (measurable_const.prodMk measurable_id)
  filter_upwards [(lintegral_eq_zero_iff hm).1 hy] with t ht hmem
  have h1 : ((y 0, y 1), t) ∈ {q : (ℝ × ℝ) × ℝ | rayMapEquiv q.1.1 (q.1.2, q.2) ∈ N} := hmem
  rw [Set.indicator_of_mem h1] at ht
  simp at ht

theorem xraySinogram_congr_ae {f g : EuclideanSpace ℝ (Fin 2) → ℝ} (hfg : f =ᵐ[volume] g) :
    xraySinogram f =ᵐ[volume] xraySinogram g := by
  obtain ⟨N, hsub, hN_meas, hN⟩ := exists_measurable_superset_of_null hfg
  filter_upwards [rayMap_ae_preimage_null hN_meas hN] with y hy
  unfold xraySinogram; split_ifs
  · simp only [xrayTransform2D_apply]
    refine integral_congr_ae (hy.mono fun t ht ↦ ?_)
    rw [rayMapEquiv_apply] at ht; by_contra hne; exact ht (hsub hne)
  · rfl

private lemma aestronglyMeasurable_xraySinogram {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : AEStronglyMeasurable f volume) : AEStronglyMeasurable (xraySinogram f) volume := by
  set g := hf.mk f
  have hcont : Continuous fun p : (ℝ × ℝ) × ℝ ↦
      p.1.2 • unitDirPerp p.1.1 + p.2 • unitDir p.1.1 := by
    simpa only [rayMapEquiv_apply] using continuous_rayMap_triple
  have hg_comp : Measurable fun p : (ℝ × ℝ) × ℝ ↦
      g (p.1.2 • unitDirPerp p.1.1 + p.2 • unitDir p.1.1) :=
    hf.stronglyMeasurable_mk.measurable.comp hcont.measurable
  have hg_prod : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ xrayTransform2D g p.1 p.2)
      (volume.prod volume) := by
    simpa only [xrayTransform2D_apply] using hg_comp.aestronglyMeasurable.integral_prod_right'
  have hg_int : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ xrayTransform2D g (y 0) (y 1)) volume := by
    have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ xrayTransform2D g (y 0) (y 1)) =
        (fun p : ℝ × ℝ ↦ xrayTransform2D g p.1 p.2) ∘ toEuc2Equiv.symm := by
      ext y; simp [toEuc2Equiv]
    rw [heq]
    exact hg_prod.comp_quasiMeasurePreserving toEuc2Equiv_mp.symm.quasiMeasurePreserving
  have heq : xraySinogram g = sinoStrip.indicator (fun y ↦ xrayTransform2D g (y 0) (y 1)) := by
    ext y; simp [xraySinogram, Set.indicator]
  exact (heq ▸ hg_int.indicator measurableSet_sinoStrip).congr
    (xraySinogram_congr_ae hf.ae_eq_mk.symm)

private lemma ray_lintegral_eNorm_le {g : EuclideanSpace ℝ (Fin 2) → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hg_meas : Measurable g)
    (hg_supp : ∀ x, x ∉ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R → g x = 0) (ϑ s : ℝ) :
    ∫⁻ t : ℝ, ‖g (rayMapEquiv ϑ (s, t))‖ₑ ∂volume ≤
      ENNReal.ofReal (2 * R) ^ (2 : ℝ)⁻¹ *
        (∫⁻ t : ℝ, ‖g (rayMapEquiv ϑ (s, t))‖ₑ ^ (2 : ℝ) ∂volume) ^ (2 : ℝ)⁻¹ := by
  have h1 : ∫⁻ t : ℝ, ‖g (rayMapEquiv ϑ (s, t))‖ₑ ∂volume ≤
      ∫⁻ t in Icc (-R) R, ‖g (rayMapEquiv ϑ (s, t))‖ₑ ∂volume := by
    rw [← lintegral_indicator measurableSet_Icc]
    refine lintegral_mono fun t ↦ ?_
    by_cases ht : t ∈ Icc (-R) R
    · simp [ht]
    · have hgt : R < |t| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hnot : rayMapEquiv ϑ (s, t) ∉ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R := by
        rw [mem_closedBall_zero_iff, not_le, rayMapEquiv_apply]
        have hsq : R ^ 2 < ‖s • unitDirPerp ϑ + t • unitDir ϑ‖ ^ 2 := by
          rw [norm_sq_ray]; nlinarith [sq_abs t, sq_nonneg s]
        nlinarith [norm_nonneg (s • unitDirPerp ϑ + t • unitDir ϑ)]
      rw [hg_supp _ hnot]; simp
  have hmeas_t : Measurable fun t : ℝ ↦ ‖g (rayMapEquiv ϑ (s, t))‖ₑ :=
    (hg_meas.comp ((rayMapEquiv ϑ).measurable.comp (measurable_const.prodMk measurable_id))).eNorm
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Icc (-R) R)) (p := 2) (q := 2)
    (by constructor <;> norm_num) (aemeasurable_const (b := (1 : ℝ≥0∞))) hmeas_t.aemeasurable
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const,
    Measure.restrict_apply_univ, Real.volume_Icc, sub_neg_eq_add, ← two_mul, one_div] at hcs
  refine h1.trans (hcs.trans ?_); gcongr; exact Measure.restrict_le_self

private lemma eLpNorm_two_xraySinogram_le {f : EuclideanSpace ℝ (Fin 2) → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ x, x ∉ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R → f x = 0)
    (hf : MemLp f 2 volume) :
    eLpNorm (xraySinogram f) 2 volume ≤
      ENNReal.ofReal (Real.sqrt (2 * Real.pi * R)) * eLpNorm f 2 volume := by
  set g : EuclideanSpace ℝ (Fin 2) → ℝ :=
    (closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).indicator (hf.aestronglyMeasurable.mk f)
  have hg_meas : Measurable g :=
    hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable.indicator measurableSet_closedBall
  have hfg : f =ᵐ[volume] g := hf.aestronglyMeasurable.ae_eq_mk.mono fun x hx ↦ by
    by_cases hmem : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R
    · simp [g, hmem, hx]
    · simp [g, hmem, hsupp x hmem]
  have hg_supp : ∀ x, x ∉ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R → g x = 0 := fun x hx ↦
    Set.indicator_of_notMem hx _
  rw [eLpNorm_congr_ae (xraySinogram_congr_ae hfg), eLpNorm_congr_ae hfg]
  have hmeas_sino := aestronglyMeasurable_xraySinogram hg_meas.aestronglyMeasurable
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hmeas_sino,
    eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hg_meas.aestronglyMeasurable]
  simp only [eLpNorm', ENNReal.toReal_ofNat, one_div]
  have hinner : ∀ ϑ : ℝ, ∫⁻ s : ℝ, ‖xrayTransform2D g ϑ s‖ₑ ^ (2 : ℝ) ∂volume ≤
      ENNReal.ofReal (2 * R) * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂volume := fun ϑ ↦ by
    have hmp := ((hg_meas.comp (rayMapEquiv ϑ).measurable).eNorm.pow_const (2 : ℝ))
    calc
      ∫⁻ s : ℝ, ‖xrayTransform2D g ϑ s‖ₑ ^ (2 : ℝ) ∂volume
          ≤ ∫⁻ s : ℝ, ENNReal.ofReal (2 * R) *
              ∫⁻ t : ℝ, ‖g (rayMapEquiv ϑ (s, t))‖ₑ ^ (2 : ℝ) ∂volume ∂volume :=
            lintegral_mono fun s ↦ by
              have hle : ‖xrayTransform2D g ϑ s‖ₑ ≤ ENNReal.ofReal (2 * R) ^ (2 : ℝ)⁻¹ *
                  (∫⁻ t : ℝ, ‖g (rayMapEquiv ϑ (s, t))‖ₑ ^ (2 : ℝ) ∂volume) ^ (2 : ℝ)⁻¹ := by
                rw [xrayTransform2D_apply]
                simpa only [rayMapEquiv_apply] using
                  (eNorm_integral_le_lintegral_eNorm _).trans
                    (ray_lintegral_eNorm_le hR hg_meas hg_supp ϑ s)
              calc
                ‖xrayTransform2D g ϑ s‖ₑ ^ (2 : ℝ)
                    ≤ (ENNReal.ofReal (2 * R) ^ (2 : ℝ)⁻¹ *
                        (∫⁻ t : ℝ, ‖g (rayMapEquiv ϑ (s, t))‖ₑ ^ (2 : ℝ) ∂volume) ^ (2 : ℝ)⁻¹) ^
                          (2 : ℝ) := ENNReal.rpow_le_rpow hle (by norm_num)
                _ = ENNReal.ofReal (2 * R) *
                      ∫⁻ t : ℝ, ‖g (rayMapEquiv ϑ (s, t))‖ₑ ^ (2 : ℝ) ∂volume := by
                    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
                      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]; norm_num
      _ = ENNReal.ofReal (2 * R) *
            ∫⁻ s : ℝ, ∫⁻ t : ℝ, ‖g (rayMapEquiv ϑ (s, t))‖ₑ ^ (2 : ℝ) ∂volume ∂volume :=
            lintegral_const_mul _ (Measurable.lintegral_prod_right' hmp)
      _ = ENNReal.ofReal (2 * R) *
            ∫⁻ p : ℝ × ℝ, ‖g (rayMapEquiv ϑ p)‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) := by
            rw [lintegral_prod (fun p : ℝ × ℝ ↦ ‖g (rayMapEquiv ϑ p)‖ₑ ^ (2 : ℝ)) hmp.aemeasurable]
      _ = ENNReal.ofReal (2 * R) * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂volume := by
            rw [(rayMapEquiv_mp ϑ).lintegral_comp_emb (rayMapEquiv ϑ).measurableEmbedding
              (fun x ↦ ‖g x‖ₑ ^ (2 : ℝ))]
  have htotal : ∫⁻ y, ‖xraySinogram g y‖ₑ ^ (2 : ℝ) ∂volume ≤
      ENNReal.ofReal (2 * Real.pi * R) * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂volume := by
    have hmp_sino : AEMeasurable
        (fun p : ℝ × ℝ ↦ ‖xraySinogram g (toEuc2Equiv p)‖ₑ ^ (2 : ℝ))
        (volume.prod volume) :=
      (hmeas_sino.aemeasurable.eNorm.pow_const (2 : ℝ)).comp_quasiMeasurePreserving
        toEuc2Equiv_mp.quasiMeasurePreserving
    rw [← toEuc2Equiv_mp.lintegral_comp_emb toEuc2Equiv.measurableEmbedding
        (fun y ↦ ‖xraySinogram g y‖ₑ ^ (2 : ℝ)),
      lintegral_prod (fun p : ℝ × ℝ ↦ ‖xraySinogram g (toEuc2Equiv p)‖ₑ ^ (2 : ℝ)) hmp_sino]
    have hstrip_eq : ∀ ϑ : ℝ, ∫⁻ s : ℝ, ‖xraySinogram g (toEuc2Equiv (ϑ, s))‖ₑ ^ (2 : ℝ) ∂volume =
        (Ico 0 Real.pi).indicator
          (fun ϑ ↦ ∫⁻ s : ℝ, ‖xrayTransform2D g ϑ s‖ₑ ^ (2 : ℝ) ∂volume) ϑ := fun ϑ ↦ by
      by_cases hϑ : ϑ ∈ Ico 0 Real.pi
      · have hmem : ∀ s : ℝ, toEuc2Equiv (ϑ, s) ∈ sinoStrip := fun s ↦ by
          simpa [sinoStrip, toEuc2Equiv] using hϑ
        rw [Set.indicator_of_mem hϑ]
        congr 1 with s
        simp only [xraySinogram, hmem s, ↓reduceIte]
        simp [toEuc2Equiv]
      · have hnot : ∀ s : ℝ, toEuc2Equiv (ϑ, s) ∉ sinoStrip := fun s ↦ by
          simpa [sinoStrip, toEuc2Equiv] using hϑ
        simp [hϑ, xraySinogram, hnot]
    simp_rw [hstrip_eq]
    rw [lintegral_indicator measurableSet_Ico]
    calc
      ∫⁻ ϑ in Ico 0 Real.pi, ∫⁻ s : ℝ, ‖xrayTransform2D g ϑ s‖ₑ ^ (2 : ℝ) ∂volume ∂volume
          ≤ ∫⁻ _ in Ico 0 Real.pi,
              ENNReal.ofReal (2 * R) * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂volume ∂volume :=
            setLIntegral_mono_ae' measurableSet_Ico (Eventually.of_forall fun ϑ _ ↦ hinner ϑ)
      _ = ENNReal.ofReal (2 * Real.pi * R) * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂volume := by
            simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero]
            rw [mul_comm (ENNReal.ofReal (2 * R) * _), ← mul_assoc,
              ← ENNReal.ofReal_mul Real.pi_pos.le]; congr 2; ring
  calc
    (∫⁻ y, ‖xraySinogram g y‖ₑ ^ (2 : ℝ) ∂volume) ^ (2 : ℝ)⁻¹
        ≤ (ENNReal.ofReal (2 * Real.pi * R) * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂volume) ^ (2 : ℝ)⁻¹ :=
          ENNReal.rpow_le_rpow htotal (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt (2 * Real.pi * R)) *
          (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂volume) ^ (2 : ℝ)⁻¹ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), Real.sqrt_eq_rpow, one_div,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]

private lemma xraySinogram_add_ae {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (h1 : ∀ x, x ∉ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R → f₁ x = 0)
    (h2 : ∀ x, x ∉ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R → f₂ x = 0)
    (hf₁ : MemLp f₁ 2 volume) (hf₂ : MemLp f₂ 2 volume) :
    xraySinogram (f₁ + f₂) =ᵐ[volume] xraySinogram f₁ + xraySinogram f₂ := by
  have hint_ae : ∀ {f : EuclideanSpace ℝ (Fin 2) → ℝ},
      (∀ x, x ∉ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R → f x = 0) → MemLp f 2 volume →
      ∀ᵐ y : EuclideanSpace ℝ (Fin 2) ∂volume,
        y ∈ sinoStrip → Integrable (fun t : ℝ ↦ f (rayMapEquiv (y 0) (y 1, t))) volume := by
    intro f hsupp hf
    set g : EuclideanSpace ℝ (Fin 2) → ℝ :=
      (closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).indicator (hf.aestronglyMeasurable.mk f)
    have hg_meas : Measurable g :=
      hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable.indicator measurableSet_closedBall
    have hfg : f =ᵐ[volume] g := hf.aestronglyMeasurable.ae_eq_mk.mono fun x hx ↦ by
      by_cases hmem : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R
      · simp [g, hmem, hx]
      · simp [g, hmem, hsupp x hmem]
    have hg_supp : ∀ x, x ∉ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R → g x = 0 := fun x hx ↦
      Set.indicator_of_notMem hx _
    obtain ⟨N, hsub, hN_meas, hN⟩ := exists_measurable_superset_of_null hfg
    have hcont : Continuous fun q : (ℝ × ℝ) × ℝ ↦ rayMapEquiv q.1.1 (q.1.2, q.2) :=
      continuous_rayMap_triple
    have hg_l2 : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂volume < ⊤ := by
      have h2 : eLpNorm g 2 volume < ⊤ := (eLpNorm_congr_ae hfg).symm ▸ hf
      rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hg_meas.aestronglyMeasurable] at h2
      simp only [eLpNorm', ENNReal.toReal_ofNat, one_div] at h2
      exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 h2
    have hm_int : Measurable fun p : ℝ × ℝ ↦
        ∫⁻ t : ℝ, ‖g (rayMapEquiv p.1 (p.2, t))‖ₑ ^ (2 : ℝ) ∂volume :=
      Measurable.lintegral_prod_right' ((hg_meas.comp hcont.measurable).eNorm.pow_const (2 : ℝ))
    have hfin_strip : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (Ico 0 Real.pi)).prod volume,
        ∫⁻ t : ℝ, ‖g (rayMapEquiv p.1 (p.2, t))‖ₑ ^ (2 : ℝ) ∂volume < ⊤ := by
      refine ae_lt_top hm_int ?_
      rw [lintegral_prod _ hm_int.aemeasurable]
      have hconst : ∀ ϑ : ℝ,
          ∫⁻ s : ℝ, ∫⁻ t : ℝ, ‖g (rayMapEquiv ϑ (s, t))‖ₑ ^ (2 : ℝ) ∂volume ∂volume =
            ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂volume := fun ϑ ↦ by
        rw [← lintegral_prod (fun p : ℝ × ℝ ↦ ‖g (rayMapEquiv ϑ p)‖ₑ ^ (2 : ℝ))
          ((hg_meas.comp (rayMapEquiv ϑ).measurable).eNorm.pow_const (2 : ℝ)).aemeasurable,
          (rayMapEquiv_mp ϑ).lintegral_comp_emb (rayMapEquiv ϑ).measurableEmbedding
            (fun x ↦ ‖g x‖ₑ ^ (2 : ℝ))]
      simp_rw [hconst]
      simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero]
      exact ENNReal.mul_ne_top hg_l2.ne ENNReal.ofReal_ne_top
    have hfin_sino : ∀ᵐ y : EuclideanSpace ℝ (Fin 2) ∂volume,
        y ∈ sinoStrip → ∫⁻ t : ℝ, ‖g (rayMapEquiv (y 0) (y 1, t))‖ₑ ^ (2 : ℝ) ∂volume < ⊤ := by
      have hprod_eq : (volume.restrict (Ico 0 Real.pi)).prod (volume : Measure ℝ) =
          (volume.prod volume).restrict (Ico 0 Real.pi ×ˢ univ) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      rw [hprod_eq, ae_restrict_iff' (measurableSet_Ico.prod MeasurableSet.univ)] at hfin_strip
      filter_upwards [toEuc2Equiv_mp.symm.quasiMeasurePreserving.ae hfin_strip] with y hy hyS
      have hmem : toEuc2Equiv.symm y ∈ Ico 0 Real.pi ×ˢ (univ : Set ℝ) := by
        simpa [toEuc2Equiv, sinoStrip] using hyS
      simpa [toEuc2Equiv] using hy hmem
    filter_upwards [rayMap_ae_preimage_null hN_meas hN, hfin_sino] with y hyN hyfin hyS
    have hfeqg : (fun t : ℝ ↦ f (rayMapEquiv (y 0) (y 1, t))) =ᵐ[volume]
        fun t : ℝ ↦ g (rayMapEquiv (y 0) (y 1, t)) := hyN.mono fun t ht ↦ by
      by_contra hne; exact ht (hsub hne)
    refine Integrable.congr ?_ hfeqg.symm
    have hm : Measurable fun t : ℝ ↦ g (rayMapEquiv (y 0) (y 1, t)) :=
      hg_meas.comp ((rayMapEquiv (y 0)).measurable.comp (measurable_const.prodMk measurable_id))
    refine ⟨hm.aestronglyMeasurable,
      lt_of_le_of_lt (ray_lintegral_eNorm_le hR hg_meas hg_supp (y 0) (y 1))
        (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
          (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hyfin hyS).ne))⟩
  filter_upwards [hint_ae h1 hf₁, hint_ae h2 hf₂] with y hy₁ hy₂
  simp only [Pi.add_apply, xraySinogram]
  split_ifs with hyS
  · simp only [xrayTransform2D_apply, Pi.add_apply]
    simpa only [rayMapEquiv_apply] using integral_add (hy₁ hyS) (hy₂ hyS)
  · simp

private lemma memLp_xraySinogram_two_of_bdd (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (u : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict Ω)) :
    MemLp (xraySinogram ((Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator (u : _ → ℝ))) 2 volume := by
  obtain ⟨R₀, hR₀⟩ := hΩ.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  let R := max R₀ 0
  have hsub : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ closedBall 0 R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hf : MemLp ((Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator (u : _ → ℝ)) 2 volume :=
    (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).2 (Lp.memLp u)
  exact (eLpNorm_two_xraySinogram_le (le_max_right _ _)
    (fun x hx ↦ Set.indicator_of_notMem (fun h ↦ hx (hsub h)) _) hf).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)

/-- **Bounded linear 2D X-ray operator `ℛ : L²(Ω) →L[ℝ] L²(ℝ²)`** on any bounded open `Ω ⊂ ℝ²`,
mapping `u` to its 180-degree sinogram `xraySinogram (Ω.indicator u)`. -/
noncomputable def xraySinogramL2CLM (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict Ω) →L[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  let R₀ := Classical.choose (hΩ.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2)))
  have hR₀ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ closedBall 0 R₀ :=
    Classical.choose_spec (hΩ.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2)))
  let R := max R₀ 0
  have hsub : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ closedBall 0 R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  let L : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict Ω) →ₗ[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    { toFun := fun u ↦ (memLp_xraySinogram_two_of_bdd Ω hΩ u).toLp _
      map_add' := fun u₁ u₂ ↦ by
        rw [Lp.ext_iff]
        have hf₁ :=
          (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).2 (Lp.memLp u₁)
        have hf₂ :=
          (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).2 (Lp.memLp u₂)
        have hadd_ind : (Ω : Set _).indicator (⇑(u₁ + u₂)) =ᵐ[volume]
            (Ω : Set _).indicator ⇑u₁ + (Ω : Set _).indicator ⇑u₂ :=
          ((ae_restrict_iff' Ω.isOpen.measurableSet).1 (Lp.coeFn_add u₁ u₂)).mono fun x hx ↦ by
            by_cases hxΩ : x ∈ (Ω : Set _)
            · simp only [Set.indicator_of_mem hxΩ, Pi.add_apply]; exact hx hxΩ
            · simp [hxΩ]
        exact ((memLp_xraySinogram_two_of_bdd Ω hΩ (u₁ + u₂)).coeFn_toLp.trans
          ((xraySinogram_congr_ae hadd_ind).trans
            (xraySinogram_add_ae (le_max_right _ _)
              (fun x hx ↦ Set.indicator_of_notMem (fun h ↦ hx (hsub h)) _)
              (fun x hx ↦ Set.indicator_of_notMem (fun h ↦ hx (hsub h)) _) hf₁ hf₂))).trans
          (((memLp_xraySinogram_two_of_bdd Ω hΩ u₁).coeFn_toLp.add
            (memLp_xraySinogram_two_of_bdd Ω hΩ u₂).coeFn_toLp).symm.trans (Lp.coeFn_add _ _).symm)
      map_smul' := fun c u ↦ by
        rw [Lp.ext_iff, RingHom.id_apply]
        have hsmul_ind : (Ω : Set _).indicator (⇑(c • u)) =ᵐ[volume]
            c • (Ω : Set _).indicator ⇑u :=
          ((ae_restrict_iff' Ω.isOpen.measurableSet).1 (Lp.coeFn_smul c u)).mono fun x hx ↦ by
            by_cases hxΩ : x ∈ (Ω : Set _)
            · simp only [Set.indicator_of_mem hxΩ, Pi.smul_apply]; exact hx hxΩ
            · simp [hxΩ]
        have hxs : xraySinogram (c • (Ω : Set _).indicator ⇑u) =
            c • xraySinogram ((Ω : Set _).indicator ⇑u) := by
          ext y; unfold xraySinogram
          by_cases hy : y ∈ sinoStrip <;> simp [hy, xrayTransform2D_smul]
        exact ((memLp_xraySinogram_two_of_bdd Ω hΩ (c • u)).coeFn_toLp.trans
          ((xraySinogram_congr_ae hsmul_ind).trans (EventuallyEq.of_eq hxs))).trans
          (((memLp_xraySinogram_two_of_bdd Ω hΩ u).coeFn_toLp.const_smul c).symm.trans
            (Lp.coeFn_smul c _).symm) }
  refine L.mkContinuous (Real.sqrt (2 * Real.pi * R)) fun u ↦ ?_
  have hf := (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).2 (Lp.memLp u)
  have hbound := eLpNorm_two_xraySinogram_le (le_max_right _ _)
    (fun x hx ↦ Set.indicator_of_notMem (fun h ↦ hx (hsub h)) _) hf
  rw [eLpNorm_indicator_eq_eLpNorm_restrict Ω.isOpen.measurableSet.nullMeasurableSet] at hbound
  change ‖(memLp_xraySinogram_two_of_bdd Ω hΩ u).toLp _‖ ≤ _
  rw [Lp.norm_toLp, Lp.norm_def]
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u)) hbound
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at htoReal

theorem xraySinogramL2CLM_ae_eq (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (u : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict Ω)) :
    (xraySinogramL2CLM Ω hΩ u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume]
      xraySinogram ((Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator (u : _ → ℝ)) :=
  (memLp_xraySinogram_two_of_bdd Ω hΩ u).coeFn_toLp

private lemma eLpNorm_one_indicator_le_two {B : Set (EuclideanSpace ℝ (Fin 2))}
    (hB : MeasurableSet B) (v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    eLpNorm (B.indicator ⇑v) 1 volume ≤ (volume B) ^ (2 : ℝ)⁻¹ * eLpNorm ⇑v 2 volume := by
  have hm := (Lp.aestronglyMeasurable v).indicator hB
  rw [eLpNorm_one_eq_lintegral_eNorm hm,
    eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) (Lp.aestronglyMeasurable v)]
  simp only [eLpNorm', ENNReal.toReal_ofNat, one_div]
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict B) (p := 2) (q := 2)
    (by constructor <;> norm_num) (aemeasurable_const (b := (1 : ℝ≥0∞)))
    (Lp.aestronglyMeasurable v).aemeasurable.eNorm.restrict
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const,
    Measure.restrict_apply_univ, one_div] at hcs
  have heq : ∫⁻ y, ‖B.indicator ⇑v y‖ₑ ∂volume = ∫⁻ y in B, ‖(v : _ → ℝ) y‖ₑ ∂volume := by
    rw [← lintegral_indicator hB]; congr 1 with y; by_cases hy : y ∈ B <;> simp [hy]
  rw [heq]; refine hcs.trans ?_; gcongr; exact Measure.restrict_le_self

private lemma memLp_indicator_one_of_two {B : Set (EuclideanSpace ℝ (Fin 2))}
    (hB : MeasurableSet B) (hBfin : volume B ≠ ⊤)
    (v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    MemLp (B.indicator ⇑v) 1 volume :=
  (eLpNorm_one_indicator_le_two hB v).trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hBfin) (Lp.memLp v))

private noncomputable def indicatorL2ToL1CLM {B : Set (EuclideanSpace ℝ (Fin 2))}
    (hB : MeasurableSet B) (hBfin : volume B ≠ ⊤) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) →L[ℝ]
      Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  let L : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) →ₗ[ℝ]
      Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    { toFun := fun v ↦ (memLp_indicator_one_of_two hB hBfin v).toLp _
      map_add' := fun v₁ v₂ ↦ by
        rw [Lp.ext_iff]
        have hadd : B.indicator ⇑(v₁ + v₂) =ᵐ[volume] B.indicator ⇑v₁ + B.indicator ⇑v₂ :=
          (Lp.coeFn_add v₁ v₂).mono fun y hy ↦ by
            by_cases hy' : y ∈ B
            · simp only [Set.indicator_of_mem hy', Pi.add_apply]; exact hy
            · simp [hy']
        exact ((memLp_indicator_one_of_two hB hBfin (v₁ + v₂)).coeFn_toLp.trans hadd).trans
          (((memLp_indicator_one_of_two hB hBfin v₁).coeFn_toLp.add
            (memLp_indicator_one_of_two hB hBfin v₂).coeFn_toLp).symm.trans
              (Lp.coeFn_add _ _).symm)
      map_smul' := fun c v ↦ by
        rw [Lp.ext_iff, RingHom.id_apply]
        have hsm : B.indicator ⇑(c • v) =ᵐ[volume] c • B.indicator ⇑v :=
          (Lp.coeFn_smul c v).mono fun y hy ↦ by
            by_cases hy' : y ∈ B
            · simp only [Set.indicator_of_mem hy', Pi.smul_apply]; exact hy
            · simp [hy']
        exact ((memLp_indicator_one_of_two hB hBfin (c • v)).coeFn_toLp.trans hsm).trans
          (((memLp_indicator_one_of_two hB hBfin v).coeFn_toLp.const_smul c).symm.trans
            (Lp.coeFn_smul c _).symm) }
  refine L.mkContinuous ((volume B) ^ (2 : ℝ)⁻¹).toReal fun v ↦ ?_
  change ‖(memLp_indicator_one_of_two hB hBfin v).toLp _‖ ≤ _
  rw [Lp.norm_toLp, Lp.norm_def]
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hBfin).ne (Lp.eLpNorm_ne_top v))
    (eLpNorm_one_indicator_le_two hB v)
  rwa [ENNReal.toReal_mul] at hto

private lemma indicatorL2ToL1CLM_ae_eq {B : Set (EuclideanSpace ℝ (Fin 2))}
    (hB : MeasurableSet B) (hBfin : volume B ≠ ⊤)
    (v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    (indicatorL2ToL1CLM hB hBfin v : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume] B.indicator ⇑v :=
  (memLp_indicator_one_of_two hB hBfin v).coeFn_toLp

private def sinoBox (R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  sinoStrip ∩ {y | |y 1| ≤ R}

private lemma measurableSet_sinoBox (R : ℝ) : MeasurableSet (sinoBox R) :=
  measurableSet_sinoStrip.inter
    (measurableSet_le
      (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous).measurable
      measurable_const)

private lemma volume_sinoBox_ne_top (R : ℝ) : volume (sinoBox R) ≠ ⊤ := by
  have hpre : toEuc2Equiv ⁻¹' sinoBox R = Ico 0 Real.pi ×ˢ Icc (-R) R := by
    ext ⟨ϑ, s⟩; simp [sinoBox, sinoStrip, toEuc2Equiv, abs_le]
  rw [← toEuc2Equiv_mp.measure_preimage (measurableSet_sinoBox R).nullMeasurableSet, hpre,
    Measure.prod_prod, Real.volume_Ico, Real.volume_Icc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-- **Bounded linear 2D X-ray operator `ℛ : L²(Ω) →L[ℝ] L¹(ℝ²)`** on any bounded open `Ω ⊂ ℝ²`. -/
noncomputable def xraySinogramL1CLM (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict Ω) →L[ℝ]
      Lp ℝ 1 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  let R := max (Classical.choose (hΩ.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2)))) 0
  (indicatorL2ToL1CLM (measurableSet_sinoBox R) (volume_sinoBox_ne_top R)).comp
    (xraySinogramL2CLM Ω hΩ)

theorem xraySinogramL1CLM_ae_eq (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (u : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict Ω)) :
    (xraySinogramL1CLM Ω hΩ u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume]
      xraySinogram ((Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator (u : _ → ℝ)) := by
  let R₀ := Classical.choose (hΩ.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2)))
  have hR₀ : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ closedBall 0 R₀ :=
    Classical.choose_spec (hΩ.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2)))
  let R := max R₀ 0
  have hsub : (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ closedBall 0 R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  have h1 : (xraySinogramL1CLM Ω hΩ u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume]
      (sinoBox R).indicator (xraySinogramL2CLM Ω hΩ u : _ → ℝ) :=
    indicatorL2ToL1CLM_ae_eq (measurableSet_sinoBox R) (volume_sinoBox_ne_top R)
      (xraySinogramL2CLM Ω hΩ u)
  refine h1.trans ((xraySinogramL2CLM_ae_eq Ω hΩ u).mono fun y hy ↦ ?_)
  by_cases hyB : y ∈ sinoBox R
  · simp [hyB, hy]
  · simp only [Set.indicator_of_notMem hyB]
    have hor : y ∉ sinoStrip ∨ R < |y 1| := by
      simp only [sinoBox, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and_or, not_le] at hyB
      exact hyB
    exact (xraySinogram_eq_zero_of_notMem_or_abs_gt (le_max_right _ _)
      (fun x hx ↦ Set.indicator_of_notMem (fun h ↦ hx (hsub h)) _) hor).symm

private lemma memLp_restrict_two (Ω' : Opens (EuclideanSpace ℝ (Fin 2)))
    (v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    MemLp (v : EuclideanSpace ℝ (Fin 2) → ℝ) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (Ω' : Set _)) :=
  (Lp.memLp v).restrict (Ω' : Set _)

/-- Bounded linear restriction operator `L²(ℝ²) →L[ℝ] L²(Ω')`. -/
noncomputable def restrictL2CLM (Ω' : Opens (EuclideanSpace ℝ (Fin 2))) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) →L[ℝ]
      Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict Ω') := by
  let μ' : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (Ω' : Set _)
  let f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) → Lp ℝ 2 μ' :=
    fun v ↦ (memLp_restrict_two Ω' v).toLp (v : EuclideanSpace ℝ (Fin 2) → ℝ)
  have hf_ae : ∀ v, (f v : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ'] (v : _ → ℝ) :=
    fun v ↦ (memLp_restrict_two Ω' v).coeFn_toLp
  let L : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) →ₗ[ℝ] Lp ℝ 2 μ' :=
    { toFun := f
      map_add' := fun v₁ v₂ ↦ by
        rw [Lp.ext_iff]
        have h1 : (f (v₁ + v₂) : _ → ℝ) =ᵐ[μ'] ⇑(v₁ + v₂) := hf_ae (v₁ + v₂)
        have h2 : (⇑(v₁ + v₂) : _ → ℝ) =ᵐ[μ'] ⇑v₁ + ⇑v₂ := ae_restrict_of_ae (Lp.coeFn_add v₁ v₂)
        have h3 : (⇑v₁ + ⇑v₂ : _ → ℝ) =ᵐ[μ'] ⇑(f v₁) + ⇑(f v₂) :=
          (hf_ae v₁).symm.add (hf_ae v₂).symm
        have h4 : (⇑(f v₁) + ⇑(f v₂) : _ → ℝ) =ᵐ[μ'] ⇑(f v₁ + f v₂) :=
          (Lp.coeFn_add (f v₁) (f v₂)).symm
        exact h1.trans (h2.trans (h3.trans h4))
      map_smul' := fun c v ↦ by
        rw [Lp.ext_iff, RingHom.id_apply]
        have h1 : (f (c • v) : _ → ℝ) =ᵐ[μ'] ⇑(c • v) := hf_ae (c • v)
        have h2 : (⇑(c • v) : _ → ℝ) =ᵐ[μ'] c • ⇑v := ae_restrict_of_ae (Lp.coeFn_smul c v)
        have h3 : (c • ⇑v : _ → ℝ) =ᵐ[μ'] c • ⇑(f v) := (hf_ae v).symm.const_smul c
        have h4 : (c • ⇑(f v) : _ → ℝ) =ᵐ[μ'] ⇑(c • f v) := (Lp.coeFn_smul c (f v)).symm
        exact h1.trans (h2.trans (h3.trans h4)) }
  refine L.mkContinuous 1 fun v ↦ ?_
  change ‖f v‖ ≤ 1 * ‖v‖
  rw [one_mul, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top v) (eLpNorm_restrict_le _ _ _ _)

theorem restrictL2CLM_ae_eq (Ω' : Opens (EuclideanSpace ℝ (Fin 2)))
    (v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    (restrictL2CLM Ω' v : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Ω']
      (v : EuclideanSpace ℝ (Fin 2) → ℝ) :=
  (memLp_restrict_two Ω' v).coeFn_toLp

private lemma eLpNorm_weightedSino_le (α₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hα₁_nonneg : ∀ y, 0 ≤ α₁ y) (hα₁_meas : Measurable α₁) {C : ℝ} (hα₁_bdd : ∀ y, α₁ y ≤ C)
    (w : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    eLpNorm (sinoStrip.indicator fun y ↦ Real.sqrt (α₁ y) * (w : _ → ℝ) y) 2 volume ≤
      ENNReal.ofReal (Real.sqrt C) * eLpNorm (w : _ → ℝ) 2 volume := by
  have hC : 0 ≤ C := (hα₁_nonneg 0).trans (hα₁_bdd 0)
  have hm : AEStronglyMeasurable
      (sinoStrip.indicator fun y ↦ Real.sqrt (α₁ y) * (w : _ → ℝ) y) volume :=
    ((Real.continuous_sqrt.measurable.comp hα₁_meas).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable w)).indicator measurableSet_sinoStrip
  calc
    _ ≤ eLpNorm (Real.sqrt C • fun y ↦ ‖(w : _ → ℝ) y‖) 2 volume := by
        refine eLpNorm_mono_real hm fun y ↦ ?_
        by_cases hy : y ∈ sinoStrip
        · simp only [Set.indicator_of_mem hy, Pi.smul_apply, smul_eq_mul, norm_mul,
            Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hα₁_bdd y)) (abs_nonneg _)
        · simp only [Set.indicator_of_notMem hy, norm_zero, Pi.smul_apply, smul_eq_mul]; positivity
    _ ≤ ‖Real.sqrt C‖ₑ * eLpNorm (fun y ↦ ‖(w : _ → ℝ) y‖) 2 volume := eLpNorm_const_smul_le
    _ = ENNReal.ofReal (Real.sqrt C) * eLpNorm (w : _ → ℝ) 2 volume := by
        rw [Real.eNorm_of_nonneg (Real.sqrt_nonneg _), eLpNorm_norm _ (Lp.aestronglyMeasurable w)]

private lemma memLp_weightedSino (α₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hα₁_nonneg : ∀ y, 0 ≤ α₁ y) (hα₁_meas : Measurable α₁) {C : ℝ} (hα₁_bdd : ∀ y, α₁ y ≤ C)
    (w : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    MemLp (sinoStrip.indicator fun y ↦ Real.sqrt (α₁ y) * (w : _ → ℝ) y) 2 volume :=
  (eLpNorm_weightedSino_le α₁ hα₁_nonneg hα₁_meas hα₁_bdd w).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp w))

/-- Bounded linear multiplication operator `w ↦ 1_{sinoStrip} √α₁ · w` on `L²(ℝ²)`. -/
noncomputable def weightedSinoCLM (α₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hα₁_nonneg : ∀ y, 0 ≤ α₁ y) (hα₁_meas : Measurable α₁) {C : ℝ} (hα₁_bdd : ∀ y, α₁ y ≤ C) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) →L[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  let L : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) →ₗ[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    { toFun := fun w ↦ (memLp_weightedSino α₁ hα₁_nonneg hα₁_meas hα₁_bdd w).toLp _
      map_add' := fun w₁ w₂ ↦ by
        rw [Lp.ext_iff]
        have hadd : (sinoStrip.indicator fun y ↦ Real.sqrt (α₁ y) * ⇑(w₁ + w₂) y) =ᵐ[volume]
            (sinoStrip.indicator fun y ↦ Real.sqrt (α₁ y) * ⇑w₁ y) +
            (sinoStrip.indicator fun y ↦ Real.sqrt (α₁ y) * ⇑w₂ y) :=
          (Lp.coeFn_add w₁ w₂).mono fun y hy ↦ by
            by_cases hy' : y ∈ sinoStrip
            · simp only [Set.indicator_of_mem hy', Pi.add_apply]; rw [hy, Pi.add_apply, mul_add]
            · simp [hy']
        have h1 := (memLp_weightedSino α₁ hα₁_nonneg hα₁_meas hα₁_bdd (w₁ + w₂)).coeFn_toLp
        have h2 := (memLp_weightedSino α₁ hα₁_nonneg hα₁_meas hα₁_bdd w₁).coeFn_toLp
        have h3 := (memLp_weightedSino α₁ hα₁_nonneg hα₁_meas hα₁_bdd w₂).coeFn_toLp
        exact (h1.trans hadd).trans ((h2.add h3).symm.trans (Lp.coeFn_add _ _).symm)
      map_smul' := fun c w ↦ by
        rw [Lp.ext_iff, RingHom.id_apply]
        have hsm : (sinoStrip.indicator fun y ↦ Real.sqrt (α₁ y) * ⇑(c • w) y) =ᵐ[volume]
            c • (sinoStrip.indicator fun y ↦ Real.sqrt (α₁ y) * ⇑w y) :=
          (Lp.coeFn_smul c w).mono fun y hy ↦ by
            by_cases hy' : y ∈ sinoStrip
            · simp only [Set.indicator_of_mem hy', Pi.smul_apply, smul_eq_mul]
              rw [hy, Pi.smul_apply, smul_eq_mul]; ring
            · simp [hy']
        have h1 := (memLp_weightedSino α₁ hα₁_nonneg hα₁_meas hα₁_bdd (c • w)).coeFn_toLp
        have h2 := (memLp_weightedSino α₁ hα₁_nonneg hα₁_meas hα₁_bdd w).coeFn_toLp
        exact (h1.trans hsm).trans ((h2.const_smul c).symm.trans (Lp.coeFn_smul c _).symm) }
  refine L.mkContinuous (Real.sqrt C) fun w ↦ ?_
  change ‖(memLp_weightedSino α₁ hα₁_nonneg hα₁_meas hα₁_bdd w).toLp _‖ ≤ Real.sqrt C * ‖w‖
  rw [Lp.norm_toLp, Lp.norm_def]
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top w))
    (eLpNorm_weightedSino_le α₁ hα₁_nonneg hα₁_meas hα₁_bdd w)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hto

theorem weightedSinoCLM_ae_eq (α₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hα₁_nonneg : ∀ y, 0 ≤ α₁ y) (hα₁_meas : Measurable α₁) {C : ℝ} (hα₁_bdd : ∀ y, α₁ y ≤ C)
    (w : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    (weightedSinoCLM α₁ hα₁_nonneg hα₁_meas hα₁_bdd w : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume]
      sinoStrip.indicator (fun y ↦ Real.sqrt (α₁ y) * (w : _ → ℝ) y) :=
  (memLp_weightedSino α₁ hα₁_nonneg hα₁_meas hα₁_bdd w).coeFn_toLp

/-- Strict positivity of the 2D X-ray transform of the indicator of an open ball `B(x₀, r)`
along every ray intersecting the ball (`|s - ⟪x₀, θ⊥(ϑ)⟫| < r`). -/
theorem xrayTransform2D_indicator_ball_pos (x₀ : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r)
    (ϑ s : ℝ) (hs : |s - inner ℝ x₀ (unitDirPerp ϑ)| < r) :
    0 < xrayTransform2D ((Metric.ball x₀ r).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ)) ϑ s := by
  rw [xrayTransform2D_apply]
  set s₀ : ℝ := inner ℝ x₀ (unitDirPerp ϑ)
  set t₀ : ℝ := inner ℝ x₀ (unitDir ϑ)
  have hx₀ : s₀ • unitDirPerp ϑ + t₀ • unitDir ϑ = x₀ := by
    have h := (rotEquiv ϑ).right_inv x₀
    change inner ℝ (unitDirPerp ϑ) x₀ • unitDirPerp ϑ + inner ℝ (unitDir ϑ) x₀ • unitDir ϑ = x₀
      at h
    simpa only [s₀, t₀, real_inner_comm] using h
  set δ : ℝ := Real.sqrt (r ^ 2 - (s - s₀) ^ 2)
  have hrad_pos : 0 < r ^ 2 - (s - s₀) ^ 2 := by
    nlinarith [sq_abs (s - s₀), abs_nonneg (s - s₀)]
  have hδ_pos : 0 < δ := Real.sqrt_pos.2 hrad_pos
  have hδ_sq : δ ^ 2 = r ^ 2 - (s - s₀) ^ 2 := Real.sq_sqrt hrad_pos.le
  have hfn : (fun t : ℝ ↦ (Metric.ball x₀ r).indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ)
        (s • unitDirPerp ϑ + t • unitDir ϑ)) =
      (Ioo (t₀ - δ) (t₀ + δ)).indicator (fun _ ↦ (1 : ℝ)) := by
    ext t
    have hmem : s • unitDirPerp ϑ + t • unitDir ϑ ∈ Metric.ball x₀ r ↔
        t ∈ Ioo (t₀ - δ) (t₀ + δ) := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : s • unitDirPerp ϑ + t • unitDir ϑ - x₀ =
          (s - s₀) • unitDirPerp ϑ + (t - t₀) • unitDir ϑ := by
        rw [← hx₀, sub_smul, sub_smul]; abel
      rw [hdiff]
      have hnorm_sq : ‖(s - s₀) • unitDirPerp ϑ + (t - t₀) • unitDir ϑ‖ ^ 2 =
          (s - s₀) ^ 2 + (t - t₀) ^ 2 := norm_sq_ray ϑ (s - s₀) (t - t₀)
      constructor
      · intro hlt
        have hsq : (t - t₀) ^ 2 < δ ^ 2 := by
          have : ‖(s - s₀) • unitDirPerp ϑ + (t - t₀) • unitDir ϑ‖ ^ 2 < r ^ 2 := by
            nlinarith [norm_nonneg ((s - s₀) • unitDirPerp ϑ + (t - t₀) • unitDir ϑ)]
          linarith
        have habs : |t - t₀| < δ := by
          nlinarith [sq_abs (t - t₀), abs_nonneg (t - t₀)]
        rw [abs_sub_lt_iff] at habs
        exact ⟨by linarith, by linarith⟩
      · intro ⟨h1, h2⟩
        have hsq : (t - t₀) ^ 2 < δ ^ 2 := by nlinarith
        have : ‖(s - s₀) • unitDirPerp ϑ + (t - t₀) • unitDir ϑ‖ ^ 2 < r ^ 2 := by linarith
        nlinarith [norm_nonneg ((s - s₀) • unitDirPerp ϑ + (t - t₀) • unitDir ϑ)]
    by_cases ht : t ∈ Ioo (t₀ - δ) (t₀ + δ)
    · simp [hmem.2 ht, ht]
    · simp [mt hmem.1 ht, ht]
  rw [hfn, integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
  linarith

end XRayOperators
end

end Papers.arxiv_1804_09991
