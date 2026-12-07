module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joe Klobusicky, "Renewal-scaled solutions
   of the Kolmogorov forward equation for residual times", arXiv:1807.01819,
   https://arxiv.org/abs/1807.01819. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_1807_01819.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Density Measures, Renewal Density, and Expected Renewals (`arXiv:1807.01819v3`)

This module develops density measures, continuity and `C¹` regularity of the renewal density
`α(τ)`, and the delayed renewal expectation identity `A(τ) = E[N(τ)] = ∫₀^τ α(s) ds` (`(1.6)`)
for Sections 1 and 2.2 of Joe Klobusicky (published as Joseph Klobusicky in `v3`),
*"Renewal-scaled solutions of the Kolmogorov forward equation for residual times"*
(`arXiv:1807.01819v3`, `intro.tex:43-54`, `solutions.tex:77-120`).
-/

public section

open MeasureTheory Set Filter Topology TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_1807_01819


/-! ## Private Measure, Triangle Fubini, and Renewal-Convolution Bridges -/

theorem continuous_coe_comp {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) :
    Continuous (fun x : ℝ≥0 ↦ f x) :=
  hf.comp_continuous continuous_subtype_val (fun x ↦ x.2)

private theorem integral_nnvolume_eq_setIntegral {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) :
    ∫ x : ℝ≥0, f x ∂nnvolume = ∫ x in Ici (0 : ℝ), f x := by
  have hae : AEStronglyMeasurable f (nnvolume.map ((↑) : ℝ≥0 → ℝ)) := by
    rw [map_coe_nnvolume]
    exact hf.aestronglyMeasurable measurableSet_Ici
  rw [← map_coe_nnvolume, integral_map measurable_coe_nnreal_real.aemeasurable hae]

private theorem setIntegral_Iic_nnvolume_eq_intervalIntegral {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (t : ℝ≥0) :
    ∫ x in Iic t, f x ∂nnvolume = ∫ x in (0 : ℝ)..(t : ℝ), f x := by
  have hsub : ((↑) : ℝ≥0 → ℝ) ⁻¹' Icc (0 : ℝ) t = Iic t := by
    ext x; simp
  have hres : (nnvolume.map ((↑) : ℝ≥0 → ℝ)).restrict (Icc (0 : ℝ) t) =
      volume.restrict (Icc (0 : ℝ) t) := by
    rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr (fun x (hx : x ∈ Icc (0 : ℝ) t) ↦ hx.1)]
  have hae : AEStronglyMeasurable f (nnvolume.map ((↑) : ℝ≥0 → ℝ)) := by
    rw [map_coe_nnvolume]
    exact hf.aestronglyMeasurable measurableSet_Ici
  rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t), ← integral_Icc_eq_integral_Ioc,
    ← hres, setIntegral_map measurableSet_Icc hae measurable_coe_nnreal_real.aemeasurable, hsub]

private theorem setLIntegral_Icc_nnvolume_eq {f : ℝ → ℝ≥0∞} (hf : Measurable f) (a b : ℝ≥0) :
    ∫⁻ x in Icc a b, f x ∂nnvolume = ∫⁻ x in Icc (a : ℝ) (b : ℝ), f x := by
  have hsub : ((↑) : ℝ≥0 → ℝ) ⁻¹' Icc (a : ℝ) (b : ℝ) = Icc a b := by
    ext x; simp
  have hres : (nnvolume.map ((↑) : ℝ≥0 → ℝ)).restrict (Icc (a : ℝ) (b : ℝ)) =
      volume.restrict (Icc (a : ℝ) (b : ℝ)) := by
    rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr (fun x (hx : x ∈ Icc (a : ℝ) (b : ℝ)) ↦ (NNReal.coe_nonneg a).trans hx.1)]
  rw [← hres, setLIntegral_map measurableSet_Icc hf measurable_coe_nnreal_real, hsub]

private theorem setIntegral_Iic_nnvolume_eq_intervalIntegral_of_aestronglyMeasurable
    {f : ℝ → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (Ici 0))) (t : ℝ≥0) :
    ∫ x in Iic t, f x ∂nnvolume = ∫ x in (0 : ℝ)..(t : ℝ), f x := by
  have hsub : ((↑) : ℝ≥0 → ℝ) ⁻¹' Icc (0 : ℝ) t = Iic t := by
    ext x; simp
  have hres : (nnvolume.map ((↑) : ℝ≥0 → ℝ)).restrict (Icc (0 : ℝ) t) =
      volume.restrict (Icc (0 : ℝ) t) := by
    rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr (fun x (hx : x ∈ Icc (0 : ℝ) t) ↦ hx.1)]
  have hae : AEStronglyMeasurable f (nnvolume.map ((↑) : ℝ≥0 → ℝ)) := by
    rw [map_coe_nnvolume]
    exact hf
  rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t), ← integral_Icc_eq_integral_Ioc,
    ← hres, setIntegral_map measurableSet_Icc hae measurable_coe_nnreal_real.aemeasurable, hsub]

theorem triangle_integral_swap {a : ℝ} (ha : 0 ≤ a) {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc 0 a ×ˢ Icc 0 a)) :
    (∫ r in (0 : ℝ)..a, ∫ w in (0 : ℝ)..r, F r w) =
      ∫ w in (0 : ℝ)..a, ∫ r in w..a, F r w := by
  let S := Icc (0 : ℝ) a
  let G : ℝ → ℝ → ℝ := fun r w ↦ if w ≤ r then F r w else 0
  have hT : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
    (isClosed_le continuous_snd continuous_fst).measurableSet
  have hcomp : IsCompact (S ×ˢ S) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hF
  have hfin_S : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  have hint : Integrable (Function.uncurry G)
      ((volume.restrict S).prod (volume.restrict S)) := by
    have hrew : Function.uncurry G =
        ({p : ℝ × ℝ | p.2 ≤ p.1}).indicator (Function.uncurry F) := by
      ext ⟨r, w⟩; by_cases hwr : w ≤ r <;> simp [G, hwr]
    rw [hrew]
    refine Integrable.indicator ?_ hT
    refine Integrable.of_bound ?_ M ?_
    · rw [Measure.prod_restrict]
      exact hF.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)
    · rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
      exact hM p hp
  have hswap := MeasureTheory.integral_integral_swap hint
  have hlhs : (∫ r in S, ∫ w in S, G r w) = ∫ r in (0 : ℝ)..a, ∫ w in (0 : ℝ)..r, F r w := by
    rw [intervalIntegral.integral_of_le ha, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun r hr ↦ ?_
    have hrew : (fun w ↦ G r w) = (Iic r).indicator (fun w ↦ F r w) := by
      ext w; by_cases hwr : w ≤ r <;> simp [G, hwr]
    have hinter : S ∩ Iic r = Icc (0 : ℝ) r := by
      ext w; constructor
      · rintro ⟨⟨hw0, _⟩, hwr⟩; exact ⟨hw0, hwr⟩
      · rintro ⟨hw0, hwr⟩; exact ⟨⟨hw0, hwr.trans hr.2⟩, hwr⟩
    rw [hrew, setIntegral_indicator measurableSet_Iic, hinter,
      intervalIntegral.integral_of_le hr.1, ← integral_Icc_eq_integral_Ioc]
  have hrhs : (∫ w in S, ∫ r in S, G r w) = ∫ w in (0 : ℝ)..a, ∫ r in w..a, F r w := by
    rw [intervalIntegral.integral_of_le ha, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun w hw ↦ ?_
    have hrew : (fun r ↦ G r w) = (Ici w).indicator (fun r ↦ F r w) := by
      ext r; by_cases hwr : w ≤ r <;> simp [G, hwr]
    have hinter : S ∩ Ici w = Icc w a := by
      ext r; constructor
      · rintro ⟨⟨_, hra⟩, hwr⟩; exact ⟨hwr, hra⟩
      · rintro ⟨hwr, hra⟩; exact ⟨⟨hw.1.trans hwr, hra⟩, hwr⟩
    rw [hrew, setIntegral_indicator measurableSet_Ici, hinter,
      intervalIntegral.integral_of_le hw.2, ← integral_Icc_eq_integral_Ioc]
  rw [← hlhs, ← hrhs, hswap]

theorem continuousOn_bounded_Iic {f : ℝ≥0 → ℝ} (hf : Continuous f) (t : ℝ≥0) :
    ∃ C : ℝ, ∀ s ≤ t, |f s| ≤ C := by
  have hcomp : IsCompact (Iic t) := by
    have : Iic t = Icc (0 : ℝ≥0) t := by ext s; simp
    rw [this]
    exact isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C, fun s hs ↦ by simpa [Real.norm_eq_abs] using hC s hs⟩

theorem renewalConv_densityMeasure_eq_intervalIntegral {p : ℝ → ℝ}
    (hp : p ∈ ContinuousDensitySpace) {g : ℝ≥0 → ℝ} (hg : Continuous g) (t : ℝ≥0) :
    renewalConv g (densityMeasure p) t =
      ∫ s in (0 : ℝ)..(t : ℝ), p ((t : ℝ) - s) * g s.toNNReal := by
  have ⟨hp_cont, _, hp_nn, _⟩ := mem_ContinuousDensitySpace_iff.mp hp
  rw [renewalConv_def, densityMeasure_def, restrict_withDensity measurableSet_Iic,
    integral_withDensity_ofReal (continuous_coe_comp hp_cont).measurable.aemeasurable
      (ae_of_all _ fun x ↦ hp_nn x x.2)]
  have hcont : ContinuousOn (fun s : ℝ ↦ p s * g (t - s.toNNReal)) (Ici 0) :=
    hp_cont.mul ((hg.comp (continuous_const.sub continuous_real_toNNReal)).continuousOn)
  have hrew : (fun s : ℝ≥0 ↦ p s • g (t - s)) =
      fun s : ℝ≥0 ↦ p (s : ℝ) * g (t - (s : ℝ).toNNReal) := by
    ext s; simp [smul_eq_mul]
  rw [hrew, setIntegral_Iic_nnvolume_eq_intervalIntegral hcont t]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun s ↦ p s * g (t - s.toNNReal)) (t : ℝ) (a := 0) (b := (t : ℝ))
  simp only [sub_self, sub_zero] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le (NNReal.coe_nonneg t)] at hs
  have hsub' : t - ((t : ℝ) - s).toNNReal = s.toNNReal := by
    ext
    simp only [NNReal.coe_sub_def, Real.coe_toNNReal ((t : ℝ) - s) (sub_nonneg.mpr hs.2),
      Real.coe_toNNReal s hs.1, sub_sub_cancel, max_eq_left hs.1]
  rw [hsub']

theorem continuous_param_intervalIntegral₂ {F : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) :
    Continuous (fun q : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..q.1, F q.2 s) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a₀, b₀⟩
  let R : ℝ := max |a₀| |b₀| + 1
  have hR_pos : 0 < R := by positivity
  let K : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hF_unif : UniformContinuousOn (Function.uncurry F) K :=
    hK.uniformContinuousOn_of_continuous hF.continuousOn
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg (F 0 0)).trans
    (hM (0, 0) ⟨⟨by linarith, hR_pos.le⟩, ⟨by linarith, hR_pos.le⟩⟩)
  rw [Metric.continuousAt_iff]
  intro ε hε
  let η := ε / (2 * (|a₀| + 1))
  have hη_pos : 0 < η := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp hF_unif η hη_pos
  let δ := min (min 1 δ₁) (ε / (2 * (M + 1)))
  have hδ_pos : 0 < δ := lt_min (lt_min zero_lt_one hδ₁_pos) (div_pos hε (by positivity))
  refine ⟨δ, hδ_pos, fun ⟨a, b⟩ hq ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hq
  rw [Real.dist_eq]
  have ha_1 : |a - a₀| < 1 := lt_of_lt_of_le hq.1 ((min_le_left _ _).trans (min_le_left _ _))
  have hb_1 : |b - b₀| < 1 := lt_of_lt_of_le hq.2 ((min_le_left _ _).trans (min_le_left _ _))
  have hb_δ₁ : |b - b₀| < δ₁ := lt_of_lt_of_le hq.2 ((min_le_left _ _).trans (min_le_right _ _))
  have ha_M : |a - a₀| < ε / (2 * (M + 1)) := lt_of_lt_of_le hq.1 (min_le_right _ _)
  have ha₀_le : |a₀| ≤ max |a₀| |b₀| := le_max_left _ _
  have hb₀_le : |b₀| ≤ max |a₀| |b₀| := le_max_right _ _
  have ha_mem : a ∈ Icc (-R) R := by
    rw [mem_Icc]; constructor <;> linarith [(abs_lt.mp ha_1).1, (abs_lt.mp ha_1).2,
      neg_abs_le a₀, le_abs_self a₀]
  have ha₀_mem : a₀ ∈ Icc (-R) R := by
    rw [mem_Icc]; constructor <;> linarith [neg_abs_le a₀, le_abs_self a₀]
  have hb_mem : b ∈ Icc (-R) R := by
    rw [mem_Icc]; constructor <;> linarith [(abs_lt.mp hb_1).1, (abs_lt.mp hb_1).2,
      neg_abs_le b₀, le_abs_self b₀]
  have hb₀_mem : b₀ ∈ Icc (-R) R := by
    rw [mem_Icc]; constructor <;> linarith [neg_abs_le b₀, le_abs_self b₀]
  have hint_b : ∀ x y, IntervalIntegrable (fun s ↦ F b s) volume x y := fun x y ↦
    (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable x y
  have hint_b₀ : ∀ x y, IntervalIntegrable (fun s ↦ F b₀ s) volume x y := fun x y ↦
    (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable x y
  have hsplit : (∫ s in (0 : ℝ)..a, F b s) - (∫ s in (0 : ℝ)..a₀, F b₀ s) =
      (∫ s in a₀..a, F b s) + (∫ s in (0 : ℝ)..a₀, (F b s - F b₀ s)) := by
    rw [intervalIntegral.integral_sub (hint_b 0 a₀) (hint_b₀ 0 a₀)]
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hint_b 0 a₀) (hint_b a₀ a)
    linarith
  rw [hsplit]
  have h1 : |∫ s in a₀..a, F b s| ≤ M * |a - a₀| := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a₀) (b := a) (C := M)
      (f := fun s ↦ F b s) (fun s hs ↦ by
        have hs_mem : s ∈ Icc (-R) R := by
          rw [mem_uIoc] at hs
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨ha₀_mem.1.trans h1.le, h2.trans ha_mem.2⟩
          · exact ⟨ha_mem.1.trans h1.le, h2.trans ha₀_mem.2⟩
        exact hM (b, s) ⟨hb_mem, hs_mem⟩)
    simpa [Real.norm_eq_abs] using this
  have h2 : |∫ s in (0 : ℝ)..a₀, (F b s - F b₀ s)| ≤ η * |a₀| := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := a₀) (C := η)
      (f := fun s ↦ F b s - F b₀ s) (fun s hs ↦ by
        have hs_mem : s ∈ Icc (-R) R := by
          rw [mem_uIoc] at hs
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨by linarith, h2.trans ha₀_mem.2⟩
          · exact ⟨ha₀_mem.1.trans h1.le, by linarith⟩
        have hdist : dist (b, s) (b₀, s) < δ₁ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
          exact hb_δ₁
        have := hδ₁ (b, s) ⟨hb_mem, hs_mem⟩ (b₀, s) ⟨hb₀_mem, hs_mem⟩ hdist
        simpa [Real.norm_eq_abs, Real.dist_eq] using this.le)
    simpa [Real.norm_eq_abs] using this
  have h1' : M * |a - a₀| < ε / 2 := by
    have : M * |a - a₀| ≤ (M + 1) * |a - a₀| := by nlinarith [abs_nonneg (a - a₀)]
    have hlt : (M + 1) * |a - a₀| < (M + 1) * (ε / (2 * (M + 1))) :=
      mul_lt_mul_of_pos_left ha_M (by positivity)
    have heq : (M + 1) * (ε / (2 * (M + 1))) = ε / 2 := by field_simp
    linarith
  have h2' : η * |a₀| < ε / 2 := by
    have hlt : η * |a₀| < η * (|a₀| + 1) := mul_lt_mul_of_pos_left (by linarith) hη_pos
    have heq : η * (|a₀| + 1) = ε / 2 := by dsimp [η]; field_simp
    linarith
  exact (abs_add_le _ _).trans_lt (by linarith)

theorem continuous_param_intervalIntegral {F : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) :
    Continuous (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, F t s) :=
  (continuous_param_intervalIntegral₂ hF).comp (continuous_id.prodMk continuous_id)

private theorem continuous_renewalConv_densityMeasure {p : ℝ → ℝ}
    (hp : p ∈ ContinuousDensitySpace) {g : ℝ≥0 → ℝ} (hg : Continuous g) :
    Continuous (fun t : ℝ≥0 ↦ renewalConv g (densityMeasure p) t) := by
  have ⟨hp_cont, _, _, _⟩ := mem_ContinuousDensitySpace_iff.mp hp
  let pExt : ℝ → ℝ := fun x ↦ p (max x 0)
  have hpExt : Continuous pExt :=
    hp_cont.comp_continuous (continuous_id.max continuous_const) (fun x ↦ le_max_right x 0)
  let F : ℝ → ℝ → ℝ := fun t s ↦ pExt (t - s) * g s.toNNReal
  have hF : Continuous (Function.uncurry F) :=
    (hpExt.comp (continuous_fst.sub continuous_snd)).mul
      (hg.comp (continuous_real_toNNReal.comp continuous_snd))
  have hcont : Continuous (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, F t s) :=
    continuous_param_intervalIntegral hF
  have heq : (fun t : ℝ≥0 ↦ renewalConv g (densityMeasure p) t) =
      fun t : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(t : ℝ), F (t : ℝ) s := by
    ext t
    rw [renewalConv_densityMeasure_eq_intervalIntegral hp hg t]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (NNReal.coe_nonneg t)] at hs
    simp [F, pExt, max_eq_left (sub_nonneg.mpr hs.2)]
  rw [heq]
  exact hcont.comp continuous_subtype_val

/-! ## Section 1: Density Measure, Renewal Density, and Expected Renewals -/

/-- For a continuous probability density `p ∈ ContinuousDensitySpace`, `densityMeasure p` is a
probability measure on `ℝ≥0`. -/
theorem isProbabilityMeasure_densityMeasure {p : ℝ → ℝ} (hp : p ∈ ContinuousDensitySpace) :
    IsProbabilityMeasure (densityMeasure p) := by
  have ⟨hp_cont, hp_int, hp_nn, hp_one⟩ := mem_ContinuousDensitySpace_iff.mp hp
  constructor
  rw [densityMeasure_apply p MeasurableSet.univ, Measure.restrict_univ]
  have hp_int_nn : Integrable (fun x : ℝ≥0 ↦ p x) nnvolume := by
    have h1 : Integrable p (nnvolume.map ((↑) : ℝ≥0 → ℝ)) := by
      rw [map_coe_nnvolume]
      exact hp_int
    exact (integrable_map_measure h1.aestronglyMeasurable
      measurable_coe_nnreal_real.aemeasurable).mp h1
  rw [← ofReal_integral_eq_lintegral_ofReal hp_int_nn (ae_of_all _ fun x ↦ hp_nn x x.2),
    integral_nnvolume_eq_setIntegral hp_cont, hp_one, ENNReal.ofReal_one]

/-- For an `L¹` probability density `p ∈ L1DensitySpace`, `densityMeasure p` is a
probability measure on `ℝ≥0` (`intro.tex:23`). -/
theorem isProbabilityMeasure_densityMeasure_of_L1 {p : ℝ → ℝ} (hp : p ∈ L1DensitySpace) :
    IsProbabilityMeasure (densityMeasure p) := by
  have ⟨hp_int, hp_nn, hp_one⟩ := mem_L1DensitySpace_iff.mp hp
  constructor
  rw [densityMeasure_apply p MeasurableSet.univ, Measure.restrict_univ]
  have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) nnvolume = volume.restrict (Ici 0) := map_coe_nnvolume
  have hp_int_nn : Integrable (fun x : ℝ≥0 ↦ p x) nnvolume := by
    have h1 : Integrable p (nnvolume.map ((↑) : ℝ≥0 → ℝ)) := hmap ▸ hp_int
    exact (integrable_map_measure h1.aestronglyMeasurable
      measurable_coe_nnreal_real.aemeasurable).mp h1
  have hp_nn_nn : ∀ᵐ x : ℝ≥0 ∂nnvolume, 0 ≤ p x :=
    ae_of_ae_map measurable_coe_nnreal_real.aemeasurable (hmap ▸ hp_nn)
  have hint_eq : ∫ x : ℝ≥0, p x ∂nnvolume = ∫ x in Ici (0 : ℝ), p x := by
    rw [← hmap, integral_map measurable_coe_nnreal_real.aemeasurable
      (hmap ▸ hp_int.aestronglyMeasurable)]
  rw [← ofReal_integral_eq_lintegral_ofReal hp_int_nn hp_nn_nn, hint_eq, hp_one, ENNReal.ofReal_one]

/-- Every `densityMeasure p` has zero mass at the origin `{0}` since `nnvolume {0} = 0`. -/
theorem densityMeasure_singleton_zero (p : ℝ → ℝ) : densityMeasure p {0} = 0 := by
  rw [densityMeasure_def]
  exact withDensity_absolutelyContinuous _ _ (measure_singleton (0 : ℝ≥0))

/-- Every `densityMeasure p` satisfies `densityMeasure p {0} < 1`. -/
theorem densityMeasure_singleton_zero_lt_one (p : ℝ → ℝ) : densityMeasure p {0} < 1 := by
  rw [densityMeasure_singleton_zero]
  exact zero_lt_one

/-- For `p ∈ ContinuousDensitySpace`, the Laplace transform of `densityMeasure p` equals
`∫_{ℝ⁺} e^{-qx} p(x) dx` (`solutions.tex:130`). -/
theorem laplaceTransform_densityMeasure {p : ℝ → ℝ} (hp : p ∈ ContinuousDensitySpace) (q : ℝ) :
    laplaceTransform (densityMeasure p) q = ∫ x in Ici (0 : ℝ), Real.exp (-q * x) * p x := by
  have ⟨hp_cont, _, hp_nn, _⟩ := mem_ContinuousDensitySpace_iff.mp hp
  rw [laplaceTransform_apply, densityMeasure_def,
    integral_withDensity_ofReal (continuous_coe_comp hp_cont).measurable.aemeasurable
      (ae_of_all _ fun x ↦ hp_nn x x.2)]
  have hrew : (fun x : ℝ≥0 ↦ p x • Real.exp (-(q * (x : ℝ)))) =
      fun x : ℝ≥0 ↦ Real.exp (-q * (x : ℝ)) * p x := by
    ext x
    simp only [smul_eq_mul, neg_mul]
    ring
  rw [hrew]
  have hexp_cont : Continuous (fun x : ℝ ↦ Real.exp (-q * x)) := by fun_prop
  exact integral_nnvolume_eq_setIntegral (hexp_cont.continuousOn.mul hp_cont)

/-- For `p ∈ ContinuousDensitySpace` and `q > 0`, the Laplace transform satisfies `p̄(q) < 1`
(`solutions.tex:107`). -/
theorem laplaceTransform_densityMeasure_lt_one {p : ℝ → ℝ} (hp : p ∈ ContinuousDensitySpace)
    {q : ℝ} (hq : 0 < q) : laplaceTransform (densityMeasure p) q < 1 := by
  have hprob : IsProbabilityMeasure (densityMeasure p) := isProbabilityMeasure_densityMeasure hp
  let μ := densityMeasure p
  have hexp_int : Integrable (fun x : ℝ≥0 ↦ Real.exp (-(q * (x : ℝ)))) μ := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq.le (NNReal.coe_nonneg x)))
  have hsub : (1 : ℝ) - laplaceTransform μ q = ∫ x : ℝ≥0, (1 - Real.exp (-(q * (x : ℝ)))) ∂μ := by
    rw [integral_sub (integrable_const 1) hexp_int, integral_const, probReal_univ, one_smul,
      laplaceTransform_apply]
  have hpos : 0 < ∫ x : ℝ≥0, (1 - Real.exp (-(q * (x : ℝ)))) ∂μ := by
    have hnn : 0 ≤ᵐ[μ] fun x : ℝ≥0 ↦ 1 - Real.exp (-(q * (x : ℝ))) :=
      ae_of_all _ fun x ↦ sub_nonneg.mpr
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq.le (NNReal.coe_nonneg x))))
    have hne : μ (Function.support fun x : ℝ≥0 ↦ 1 - Real.exp (-(q * (x : ℝ)))) ≠ 0 := by
      have hsupp : Function.support (fun x : ℝ≥0 ↦ 1 - Real.exp (-(q * (x : ℝ)))) =
          ({0} : Set ℝ≥0)ᶜ := by
        ext x
        simp only [Function.mem_support, ne_eq, sub_eq_zero, mem_compl_iff, mem_singleton_iff]
        constructor
        · intro hx h0; subst h0; simp at hx
        · intro hx heq
          have h0 : -(q * (x : ℝ)) = 0 := Real.exp_injective (by simpa using heq.symm)
          have hx0 : (x : ℝ) = 0 := by nlinarith
          exact hx (NNReal.coe_eq_zero.mp hx0)
      rw [hsupp, prob_compl_eq_one_sub (measurableSet_singleton 0),
        densityMeasure_singleton_zero p, tsub_zero]
      exact one_ne_zero
    exact (integral_pos_iff_support_of_nonneg_ae hnn ((integrable_const 1).sub hexp_int)).mpr
      (pos_iff_ne_zero.mpr hne)
  linarith

theorem continuous_renewalConv_renewalMeasure {p : ℝ → ℝ}
    (hp : p ∈ ContinuousDensitySpace) {h : ℝ≥0 → ℝ} (hh : Continuous h) :
    Continuous (renewalConv h (densityMeasure p).renewalMeasure) := by
  have hprob : IsProbabilityMeasure (densityMeasure p) := isProbabilityMeasure_densityMeasure hp
  let μ := densityMeasure p
  have hloc : IsLocallyFiniteMeasure μ.renewalMeasure :=
    Measure.isLocallyFiniteMeasure_renewalMeasure μ (densityMeasure_singleton_zero_lt_one p)
  have hpow_cont : ∀ n : ℕ, Continuous (renewalConv h (μ.convolutionPower n)) := by
    intro n
    induction n with
    | zero =>
      have : renewalConv h (μ.convolutionPower 0) = h := by
        ext t; simp [Measure.convolutionPower_zero]
      rw [this]
      exact hh
    | succ n ih =>
      have heq : renewalConv h (μ.convolutionPower (n + 1)) =
          renewalConv (renewalConv h (μ.convolutionPower n)) μ := by
        ext t
        obtain ⟨C, hC⟩ := continuousOn_bounded_Iic hh t
        have hfin_n : μ.convolutionPower n (Iic t) ≠ ∞ :=
          ne_top_of_le_ne_top measure_Iic_lt_top.ne
            (Measure.convolutionPower_le_renewalMeasure μ n _)
        rw [Measure.convolutionPower_succ,
          renewalConv_renewalConv hh.measurable hC hfin_n (measure_ne_top μ _)]
      rw [heq]
      exact continuous_renewalConv_densityMeasure hp ih
  rw [continuous_iff_continuousAt]
  intro t₀
  let T : ℝ≥0 := t₀ + 1
  obtain ⟨C, hC⟩ := continuousOn_bounded_Iic hh T
  have hU : μ.renewalMeasure (Iic T) ≠ ∞ := measure_Iic_lt_top.ne
  have hunif := tendstoUniformlyOn_sum_renewalConv_convolutionPower (μ := μ) hC hU
  have hcont_on : ContinuousOn (fun t ↦ ∑' n, renewalConv h (μ.convolutionPower n) t) (Iic T) := by
    refine hunif.continuousOn (Eventually.frequently (Eventually.of_forall fun N ↦ ?_))
    have hsum_cont : Continuous (fun t ↦ ∑ n ∈ Finset.range N,
        renewalConv h (μ.convolutionPower n) t) := by
      induction N with
      | zero => simpa using continuous_const
      | succ k ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add (hpow_cont k)
    exact hsum_cont.continuousOn
  have heq_on : EqOn (renewalConv h μ.renewalMeasure)
      (fun t ↦ ∑' n, renewalConv h (μ.convolutionPower n) t) (Iic T) := by
    intro t ht
    exact renewalConv_renewalMeasure hh.measurable (fun s hs ↦ hC s (hs.trans ht))
      (ne_top_of_le_ne_top hU (measure_mono (Iic_subset_Iic.mpr ht)))
  have hnhds : Iic T ∈ 𝓝 t₀ := by
    refine mem_of_superset (Iio_mem_nhds (by
      change t₀ < t₀ + 1; exact lt_add_of_pos_right t₀ zero_lt_one)) Iio_subset_Iic_self
  have ht₀_mem : t₀ ∈ Iic T := show t₀ ≤ t₀ + 1 from le_self_add
  exact ((hcont_on.congr heq_on).continuousWithinAt ht₀_mem).continuousAt hnhds

/-- **Continuity of the renewal density `α(τ)`** (`solutions.tex:117`):
for `p ∈ ContinuousDensitySpace` and `u₀` continuous on `[0, ∞)`, `renewalDensity p u₀` is
continuous on `[0, ∞)`. -/
theorem continuousOn_renewalDensity {p u₀ : ℝ → ℝ} (hp : p ∈ ContinuousDensitySpace)
    (hu₀ : ContinuousOn u₀ (Ici 0)) : ContinuousOn (renewalDensity p u₀) (Ici 0) := by
  have hcont := continuous_renewalConv_renewalMeasure hp (continuous_coe_comp hu₀)
  refine (hcont.comp continuous_real_toNNReal).continuousOn.congr fun τ hτ ↦ ?_
  exact renewalDensity_of_nonneg p u₀ hτ

/-- **Renewal integral equation `(2.5)` at `x = 0`** (`solutions.tex:77-80`):
for `p ∈ ContinuousDensitySpace`, `u₀` continuous on `[0, ∞)`, and `τ ≥ 0`,
`α(τ) = u₀(τ) + ∫₀^τ p(τ - s) α(s) ds`. -/
theorem renewalDensity_eq_add_integral {p u₀ : ℝ → ℝ} (hp : p ∈ ContinuousDensitySpace)
    (hu₀ : ContinuousOn u₀ (Ici 0)) {τ : ℝ} (hτ : 0 ≤ τ) :
    renewalDensity p u₀ τ = u₀ τ + ∫ s in (0 : ℝ)..τ, p (τ - s) * renewalDensity p u₀ s := by
  have hprob : IsProbabilityMeasure (densityMeasure p) := isProbabilityMeasure_densityMeasure hp
  let μ := densityMeasure p
  have hloc : IsLocallyFiniteMeasure μ.renewalMeasure :=
    Measure.isLocallyFiniteMeasure_renewalMeasure μ (densityMeasure_singleton_zero_lt_one p)
  have hh : Continuous (fun s : ℝ≥0 ↦ u₀ s) := continuous_coe_comp hu₀
  have hα_cont : Continuous (renewalConv (fun s : ℝ≥0 ↦ u₀ s) μ.renewalMeasure) :=
    continuous_renewalConv_renewalMeasure hp hh
  obtain ⟨C, hC⟩ := continuousOn_bounded_Iic hh τ.toNNReal
  have heq := renewalConv_renewalMeasure_eq_add (μ := μ) hh.measurable hC
  rw [renewalDensity_of_nonneg p u₀ hτ, heq,
    renewalConv_densityMeasure_eq_intervalIntegral hp hα_cont τ.toNNReal,
    Real.coe_toNNReal τ hτ]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hτ] at hs
  rw [renewalDensity_of_nonneg p u₀ hs.1]

/-- For nonnegative `u₀`, the renewal density satisfies `α(τ) ≥ 0` for all `τ`. -/
theorem renewalDensity_nonneg {p u₀ : ℝ → ℝ} (hu₀_nn : ∀ x ≥ 0, 0 ≤ u₀ x) (τ : ℝ) :
    0 ≤ renewalDensity p u₀ τ := by
  by_cases hτ : 0 ≤ τ
  · rw [renewalDensity_of_nonneg p u₀ hτ, renewalConv_def]
    exact setIntegral_nonneg measurableSet_Iic fun s _ ↦ hu₀_nn _ (NNReal.coe_nonneg _)
  · rw [renewalDensity_of_neg p u₀ (not_le.mp hτ)]

/-- **Positivity of the renewal density `α(τ)`** (`solutions.tex:136`):
for `p ∈ ContinuousDensitySpace`, `u₀ ∈ ClassicalDensitySpace`, and `τ ≥ 0`, `α(τ) > 0`. -/
theorem renewalDensity_pos {p u₀ : ℝ → ℝ} (hp : p ∈ ContinuousDensitySpace)
    (hu₀ : u₀ ∈ ClassicalDensitySpace) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 < renewalDensity p u₀ τ := by
  have ⟨_, _, hp_nn, _⟩ := mem_ContinuousDensitySpace_iff.mp hp
  have ⟨hu₀_cd, _, hu₀_pos, _, _⟩ := mem_ClassicalDensitySpace_iff.mp hu₀
  rw [renewalDensity_eq_add_integral hp hu₀_cd.continuousOn hτ]
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..τ, p (τ - s) * renewalDensity p u₀ s :=
    intervalIntegral.integral_nonneg hτ fun s hs ↦
      mul_nonneg (hp_nn _ (sub_nonneg.mpr hs.2))
        (renewalDensity_nonneg (fun x hx ↦ (hu₀_pos x hx).le) s)
  linarith [hu₀_pos τ hτ]

/-- **Convolution series `(2.11)`** (`intro.tex:47`, `solutions.tex:115`):
for `p ∈ ContinuousDensitySpace`, `u₀` continuous on `[0, ∞)`, and `τ ≥ 0`,
`α(τ) = ∑_{i=0}^∞ (u₀ ∗ P^{*(i)})(τ)`. -/
theorem renewalDensity_eq_tsum_convolutionPower {p u₀ : ℝ → ℝ} (hp : p ∈ ContinuousDensitySpace)
    (hu₀ : ContinuousOn u₀ (Ici 0)) {τ : ℝ} (hτ : 0 ≤ τ) :
    renewalDensity p u₀ τ =
      ∑' i : ℕ, renewalConv (fun s : ℝ≥0 ↦ u₀ s)
        ((densityMeasure p).convolutionPower i) τ.toNNReal := by
  have hprob : IsProbabilityMeasure (densityMeasure p) := isProbabilityMeasure_densityMeasure hp
  have hh : Continuous (fun s : ℝ≥0 ↦ u₀ s) := continuous_coe_comp hu₀
  obtain ⟨C, hC⟩ := continuousOn_bounded_Iic hh τ.toNNReal
  have hU : (densityMeasure p).renewalMeasure (Iic τ.toNNReal) ≠ ∞ :=
    (Measure.renewalMeasure_Iic_lt_top (densityMeasure p)
      (densityMeasure_singleton_zero_lt_one p) _).ne
  rw [renewalDensity_of_nonneg p u₀ hτ]
  exact renewalConv_renewalMeasure hh.measurable hC hU

/-- **`C¹` regularity of the renewal density `α(τ)`** (`solutions.tex:117, 120`):
for `p ∈ ContinuousDensitySpace` and `u₀ ∈ ClassicalDensitySpace`, `renewalDensity p u₀` is
continuously differentiable on `[0, ∞)`. -/
theorem contDiffOn_renewalDensity {p u₀ : ℝ → ℝ} (hp : p ∈ ContinuousDensitySpace)
    (hu₀ : u₀ ∈ ClassicalDensitySpace) : ContDiffOn ℝ 1 (renewalDensity p u₀) (Ici 0) := by
  have hprob : IsProbabilityMeasure (densityMeasure p) := isProbabilityMeasure_densityMeasure hp
  have ⟨hp_cont, _, _, _⟩ := mem_ContinuousDensitySpace_iff.mp hp
  have ⟨hu₀_cd, _, _, _, _⟩ := mem_ClassicalDensitySpace_iff.mp hu₀
  let μ := densityMeasure p
  have hloc : IsLocallyFiniteMeasure μ.renewalMeasure :=
    Measure.isLocallyFiniteMeasure_renewalMeasure μ (densityMeasure_singleton_zero_lt_one p)
  have hu₀'_cont : ContinuousOn (derivWithin u₀ (Ici 0)) (Ici 0) :=
    hu₀_cd.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  let h₁ : ℝ≥0 → ℝ := fun s ↦ derivWithin u₀ (Ici 0) s + u₀ 0 * p s
  have hh₁ : Continuous h₁ :=
    (continuous_coe_comp hu₀'_cont).add (continuous_const.mul (continuous_coe_comp hp_cont))
  let g : ℝ≥0 → ℝ := renewalConv h₁ μ.renewalMeasure
  have hg_cont : Continuous g := continuous_renewalConv_renewalMeasure hp hh₁
  have hg_real_cont : Continuous (fun r : ℝ ↦ g r.toNNReal) :=
    hg_cont.comp continuous_real_toNNReal
  let f : ℝ → ℝ := fun τ ↦ u₀ 0 + ∫ r in (0 : ℝ)..τ, g r.toNNReal
  have hf_cont_real : Continuous f := by
    refine continuous_const.add ?_
    exact continuous_param_intervalIntegral (F := fun _ r ↦ g r.toNNReal)
      (hg_real_cont.comp continuous_snd)
  have hf_deriv : ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt f (g τ.toNNReal) (Ici 0) τ := by
    intro τ _
    have h1 := (hg_real_cont.integral_hasStrictDerivAt 0 τ).hasDerivAt
    simpa [f] using (h1.const_add (u₀ 0)).hasDerivWithinAt
  have hf_eq : (fun t : ℝ≥0 ↦ f t) = renewalConv (fun s : ℝ≥0 ↦ u₀ s) μ.renewalMeasure := by
    refine eq_renewalConv_renewalMeasure (μ := μ)
      (continuous_coe_comp hu₀_cd.continuousOn).measurable
      (continuousOn_bounded_Iic (continuous_coe_comp hu₀_cd.continuousOn))
      (continuous_coe_comp hf_cont_real.continuousOn).measurable
      (continuousOn_bounded_Iic (continuous_coe_comp hf_cont_real.continuousOn)) ?_
    ext t
    simp only [Pi.add_apply]
    have ht : (0 : ℝ) ≤ t := NNReal.coe_nonneg t
    have hg_eq : ∀ r ∈ Icc (0 : ℝ) t,
        g r.toNNReal = derivWithin u₀ (Ici 0) r + u₀ 0 * p r +
          ∫ w in (0 : ℝ)..r, p w * g (r - w).toNNReal := by
      intro r hr
      obtain ⟨C, hC⟩ := continuousOn_bounded_Iic hh₁ r.toNNReal
      have hrec := renewalConv_renewalMeasure_eq_add (μ := μ) hh₁.measurable hC
      rw [show g r.toNNReal = renewalConv h₁ μ.renewalMeasure r.toNNReal from rfl, hrec,
        renewalConv_densityMeasure_eq_intervalIntegral hp hg_cont r.toNNReal,
        Real.coe_toNNReal r hr.1]
      simp only [h₁, Real.coe_toNNReal r hr.1]
      congr 1
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun w ↦ p w * g (r - w).toNNReal) r (a := 0) (b := r)
      simpa [sub_self, sub_zero, sub_sub_cancel] using hsub
    have hint_u₀' : IntervalIntegrable (derivWithin u₀ (Ici 0)) volume 0 t :=
      (hu₀'_cont.mono fun r hr ↦ by rw [uIcc_of_le ht] at hr; exact hr.1).intervalIntegrable
    have hint_p : IntervalIntegrable (fun r ↦ u₀ 0 * p r) volume 0 t :=
      ((continuousOn_const.mul hp_cont).mono fun r hr ↦ by
        rw [uIcc_of_le ht] at hr; exact hr.1).intervalIntegrable
    let pExt : ℝ → ℝ := fun x ↦ p (max x 0)
    have hpExt : Continuous pExt :=
      hp_cont.comp_continuous (continuous_id.max continuous_const) (fun x ↦ le_max_right x 0)
    have hconv_cont : Continuous (fun r : ℝ ↦ ∫ w in (0 : ℝ)..r, pExt w * g (r - w).toNNReal) :=
      continuous_param_intervalIntegral (F := fun r w ↦ pExt w * g (r - w).toNNReal)
        ((hpExt.comp continuous_snd).mul
          (hg_real_cont.comp (continuous_fst.sub continuous_snd)))
    have hint_conv : IntervalIntegrable
        (fun r ↦ ∫ w in (0 : ℝ)..r, p w * g (r - w).toNNReal) volume 0 t := by
      refine (hconv_cont.intervalIntegrable 0 t).congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
      rw [uIoc_of_le ht] at hr
      refine intervalIntegral.integral_congr fun w hw ↦ ?_
      rw [uIcc_of_le hr.1.le] at hw
      simp [pExt, max_eq_left hw.1]
    have hftc_u₀ : ∫ r in (0 : ℝ)..t, derivWithin u₀ (Ici 0) r = u₀ t - u₀ 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
        (hu₀_cd.continuousOn.mono fun r hr ↦ hr.1) ?_ hint_u₀'
      intro r hr
      have h1 : HasDerivWithinAt u₀ (derivWithin u₀ (Ici 0) r) (Ici 0) r :=
        (hu₀_cd.differentiableOn one_ne_zero r hr.1.le).hasDerivWithinAt
      exact h1.mono fun z hz ↦ hr.1.le.trans hz.le
    have hswap : (∫ r in (0 : ℝ)..t, ∫ w in (0 : ℝ)..r, p w * g (r - w).toNNReal) =
        ∫ w in (0 : ℝ)..t, p w * (∫ u in (0 : ℝ)..((t : ℝ) - w), g u.toNNReal) := by
      have hF_cont : ContinuousOn (Function.uncurry fun r w ↦ p w * g (r - w).toNNReal)
          (Icc (0 : ℝ) t ×ˢ Icc (0 : ℝ) t) :=
        (hp_cont.comp continuous_snd.continuousOn (fun q (hq : q ∈ Icc (0 : ℝ) t ×ˢ Icc (0 : ℝ) t) ↦
          hq.2.1)).mul (hg_real_cont.comp (continuous_fst.sub continuous_snd)).continuousOn
      rw [triangle_integral_swap ht hF_cont]
      refine intervalIntegral.integral_congr fun w hw ↦ ?_
      rw [uIcc_of_le ht] at hw
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun u ↦ g u.toNNReal) w, sub_self]
    have hbody : ∫ r in (0 : ℝ)..t, g r.toNNReal =
        (u₀ t - u₀ 0) + ∫ w in (0 : ℝ)..t, p w * f ((t : ℝ) - w) := by
      have h1 : ∫ r in (0 : ℝ)..t, g r.toNNReal =
          ∫ r in (0 : ℝ)..t, (derivWithin u₀ (Ici 0) r + u₀ 0 * p r +
            ∫ w in (0 : ℝ)..r, p w * g (r - w).toNNReal) :=
        intervalIntegral.integral_congr fun r hr ↦ by rw [uIcc_of_le ht] at hr; exact hg_eq r hr
      rw [h1, intervalIntegral.integral_add (hint_u₀'.add hint_p) hint_conv,
        intervalIntegral.integral_add hint_u₀' hint_p, hftc_u₀, hswap]
      have hint_pw : IntervalIntegrable
          (fun w ↦ p w * ∫ u in (0 : ℝ)..((t : ℝ) - w), g u.toNNReal) volume 0 t := by
        have hcont2 : Continuous (fun w : ℝ ↦ ∫ u in (0 : ℝ)..((t : ℝ) - w), g u.toNNReal) :=
          (continuous_param_intervalIntegral (F := fun _ u ↦ g u.toNNReal)
            (hg_real_cont.comp continuous_snd)).comp (continuous_const.sub continuous_id)
        exact ((hp_cont.mono fun w hw ↦ by rw [uIcc_of_le ht] at hw; exact hw.1).mul
          hcont2.continuousOn).intervalIntegrable
      rw [add_assoc, ← intervalIntegral.integral_add hint_p hint_pw]
      congr 1
      refine intervalIntegral.integral_congr fun w _ ↦ ?_
      simp only [f]; ring
    have hconv_f : renewalConv (fun s : ℝ≥0 ↦ f s) μ t =
        ∫ w in (0 : ℝ)..t, p w * f ((t : ℝ) - w) := by
      rw [renewalConv_densityMeasure_eq_intervalIntegral hp
        (continuous_coe_comp hf_cont_real.continuousOn) t]
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun w ↦ p w * f ((t : ℝ) - w)) (t : ℝ) (a := 0) (b := t)
      simp only [sub_self, sub_zero, sub_sub_cancel] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs
      rw [Real.coe_toNNReal s hs.1]
    simp only [f]
    rw [hbody, hconv_f]
    ring
  have hf_cd : ContDiffOn ℝ 1 f (Ici 0) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
    refine ⟨fun τ hτ ↦ (hf_deriv τ hτ).differentiableWithinAt, ?_⟩
    refine hg_real_cont.continuousOn.congr fun τ hτ ↦ ?_
    exact (hf_deriv τ hτ).derivWithin (uniqueDiffOn_Ici 0 τ hτ)
  refine hf_cd.congr fun τ hτ ↦ ?_
  rw [renewalDensity_of_nonneg p u₀ hτ]
  simpa [Real.coe_toNNReal τ hτ] using (congrFun hf_eq τ.toNNReal).symm

private lemma delayedRenewalMeasure_Iic_le_renewalMeasure_Iic_aux (μ ν : Measure ℝ≥0)
    [IsProbabilityMeasure ν] [SFinite μ.renewalMeasure] (t : ℝ≥0) :
    delayedRenewalMeasure μ ν (Iic t) ≤ μ.renewalMeasure (Iic t) := by
  rw [delayedRenewalMeasure_def, Measure.conv,
    Measure.map_apply measurable_add measurableSet_Iic]
  have hsub : (fun q : ℝ≥0 × ℝ≥0 ↦ q.1 + q.2) ⁻¹' Iic t ⊆ univ ×ˢ Iic t := by
    rintro ⟨x, y⟩ hxy
    exact ⟨mem_univ x, NNReal.coe_le_coe.mp (by
      have h := NNReal.coe_le_coe.mpr hxy
      dsimp only at h; push_cast at h; linarith [x.coe_nonneg])⟩
  calc (ν.prod μ.renewalMeasure) ((fun q : ℝ≥0 × ℝ≥0 ↦ q.1 + q.2) ⁻¹' Iic t)
      ≤ (ν.prod μ.renewalMeasure) (univ ×ˢ Iic t) := measure_mono hsub
    _ = ν univ * μ.renewalMeasure (Iic t) := Measure.prod_prod univ (Iic t)
    _ = μ.renewalMeasure (Iic t) := by simp

private lemma conv_renewalMeasure_absolutelyContinuous_nnvolume {p : ℝ → ℝ}
    (hp : p ∈ L1DensitySpace) {U : Measure ℝ≥0} [SFinite U] :
    densityMeasure p ∗ U ≪ nnvolume := by
  have : IsProbabilityMeasure (densityMeasure p) :=
    isProbabilityMeasure_densityMeasure_of_L1 hp
  intro A hA
  obtain ⟨B, hAB, hB_meas, hB_zero⟩ := exists_measurable_superset_of_null hA
  have hB_conv : (densityMeasure p ∗ U) B = 0 := by
    have h1 : (densityMeasure p ∗ U) B =
        ∫⁻ z : ℝ≥0, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂(densityMeasure p ∗ U) :=
      (lintegral_indicator_one hB_meas).symm
    rw [h1, Measure.lintegral_conv (measurable_const.indicator hB_meas),
      lintegral_lintegral_swap]
    · have hzero : ∀ y : ℝ≥0,
          (∫⁻ x : ℝ≥0, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + y) ∂densityMeasure p) = 0 := by
        intro y
        have hpre_meas : MeasurableSet ((fun x : ℝ≥0 ↦ x + y) ⁻¹' B) :=
          hB_meas.preimage (measurable_id.add_const y)
        have hrew : (∫⁻ x : ℝ≥0, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + y)
              ∂densityMeasure p) =
            densityMeasure p ((fun x : ℝ≥0 ↦ x + y) ⁻¹' B) := by
          rw [← lintegral_indicator_one hpre_meas]
          refine lintegral_congr fun x ↦ ?_
          by_cases hx : x + y ∈ B <;> simp [hx]
        rw [hrew]
        have hnn_pre : nnvolume ((fun x : ℝ≥0 ↦ x + y) ⁻¹' B) = 0 := by
          rw [nnvolume_apply]
          have himg_sub : ((↑) : ℝ≥0 → ℝ) '' ((fun x : ℝ≥0 ↦ x + y) ⁻¹' B) ⊆
              (fun r : ℝ ↦ r + (y : ℝ)) ⁻¹' (((↑) : ℝ≥0 → ℝ) '' B) := by
            rintro r ⟨x, hx, rfl⟩
            exact ⟨x + y, hx, by push_cast; rfl⟩
          have hvol_B : volume (((↑) : ℝ≥0 → ℝ) '' B) = 0 := by
            rwa [← nnvolume_apply]
          have hvol_pre : volume ((fun r : ℝ ↦ r + (y : ℝ)) ⁻¹'
              (((↑) : ℝ≥0 → ℝ) '' B)) = 0 := by
            rw [measure_preimage_add_right, hvol_B]
          exact measure_mono_null himg_sub hvol_pre
        rw [densityMeasure_def]
        exact withDensity_absolutelyContinuous _ _ hnn_pre
      simp_rw [hzero]
      rw [lintegral_zero]
    · exact ((measurable_const.indicator hB_meas).comp measurable_add).aemeasurable
  exact measure_mono_null hAB hB_conv

/-- **Consistency of expected renewals `A(τ)` with the delayed renewal CDF `(1.6)` / `(3.7)`**
(`intro.tex:23, 53`, `solutions.tex:163`):
for `p, u₀ ∈ L1DensitySpace` and `τ ≥ 0`,
`expectedRenewals p u₀ τ = delayedRenewalCDF (densityMeasure p) (densityMeasure u₀) τ`. -/
theorem expectedRenewals_eq_delayedRenewalCDF {p u₀ : ℝ → ℝ}
    (hp : p ∈ L1DensitySpace) (hu₀ : u₀ ∈ L1DensitySpace) {τ : ℝ} (hτ : 0 ≤ τ) :
    expectedRenewals p u₀ τ = delayedRenewalCDF (densityMeasure p) (densityMeasure u₀) τ := by
  have hprob_p : IsProbabilityMeasure (densityMeasure p) :=
    isProbabilityMeasure_densityMeasure_of_L1 hp
  have hprob_u₀ : IsProbabilityMeasure (densityMeasure u₀) :=
    isProbabilityMeasure_densityMeasure_of_L1 hu₀
  have ⟨hu₀_int, hu₀_nn, _⟩ := mem_L1DensitySpace_iff.mp hu₀
  let μ := densityMeasure p
  let ν := densityMeasure u₀
  let U := μ.renewalMeasure
  have hloc : IsLocallyFiniteMeasure U :=
    Measure.isLocallyFiniteMeasure_renewalMeasure μ (densityMeasure_singleton_zero_lt_one p)
  have : SFinite U := inferInstance
  let t : ℝ≥0 := τ.toNNReal
  have ht_coe : (t : ℝ) = τ := Real.coe_toNNReal τ hτ
  let g₀ : ℝ → ℝ := fun x ↦ max (hu₀_int.aestronglyMeasurable.mk u₀ x) 0
  have hg₀_meas : Measurable g₀ :=
    (hu₀_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable).max measurable_const
  have hg₀_nn : ∀ x, 0 ≤ g₀ x := fun x ↦ le_max_right _ _
  have hg₀_ae : g₀ =ᵐ[volume.restrict (Ici 0)] u₀ := by
    filter_upwards [hu₀_int.aestronglyMeasurable.ae_eq_mk, hu₀_nn] with x hx_mk hx_nn
    dsimp [g₀]
    rw [← hx_mk, max_eq_left hx_nn]
  have hν_eq : ν = densityMeasure g₀ := by
    dsimp [ν]
    rw [densityMeasure_def, densityMeasure_def]
    refine withDensity_congr_ae ?_
    have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) nnvolume = volume.restrict (Ici 0) := map_coe_nnvolume
    have hae_nn : ∀ᵐ x : ℝ≥0 ∂nnvolume, g₀ x = u₀ x :=
      ae_of_ae_map measurable_coe_nnreal_real.aemeasurable (hmap ▸ hg₀_ae)
    filter_upwards [hae_nn] with x hx
    rw [hx]
  have hg₀_comp_meas : Measurable (fun x : ℝ≥0 ↦ g₀ x) :=
    hg₀_meas.comp measurable_coe_nnreal_real
  have hconv_apply : (ν ∗ U) (Iic t) =
      ∫⁻ s in Iic t, ∫⁻ y in Iic s, ENNReal.ofReal (g₀ ((s - y : ℝ≥0) : ℝ)) ∂U ∂nnvolume := by
    have h1_ind : (ν ∗ U) (Iic t) =
        ∫⁻ z : ℝ≥0, (Iic t).indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂(ν ∗ U) :=
      (lintegral_indicator_one measurableSet_Iic).symm
    rw [h1_ind,
      Measure.lintegral_conv (measurable_const.indicator measurableSet_Iic),
      lintegral_lintegral_swap]
    · have hinner : ∀ y : ℝ≥0,
          (∫⁻ x : ℝ≥0, (Iic t).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + y) ∂ν) =
            ∫⁻ s in Iic t, (if y ≤ s then ENNReal.ofReal (g₀ ((s - y : ℝ≥0) : ℝ)) else 0)
              ∂nnvolume := by
        intro y
        by_cases hyt : y ≤ t
        · have hset : ∀ x : ℝ≥0, (Iic t).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + y) =
              (Iic (t - y)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
            intro x
            by_cases hx : x ≤ t - y
            · have hxy : x + y ≤ t := add_le_of_le_tsub_right_of_le hyt hx
              simp [hx, hxy]
            · have hxy : ¬ x + y ≤ t := fun h ↦ hx (le_tsub_of_add_le_right h)
              simp [hx, hxy]
          simp_rw [hset]
          rw [lintegral_indicator measurableSet_Iic, setLIntegral_one, hν_eq,
            densityMeasure_apply g₀ measurableSet_Iic]
          have htr : (∫⁻ x in Iic (t - y), ENNReal.ofReal (g₀ x) ∂nnvolume) =
              ∫⁻ s in Icc y t, ENNReal.ofReal (g₀ ((s - y : ℝ≥0) : ℝ)) ∂nnvolume := by
            have h1 : (∫⁻ x in Iic (t - y), ENNReal.ofReal (g₀ x) ∂nnvolume) =
                ∫⁻ x in Icc (0 : ℝ≥0) (t - y), ENNReal.ofReal (g₀ x) ∂nnvolume := by
              rw [show Iic (t - y) = Icc (0 : ℝ≥0) (t - y) by ext x; simp]
            have h2 : (∫⁻ s in Icc y t, ENNReal.ofReal (g₀ ((s - y : ℝ≥0) : ℝ)) ∂nnvolume) =
                ∫⁻ s in Icc y t, ENNReal.ofReal (g₀ ((s : ℝ) - y)) ∂nnvolume := by
              refine setLIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
              rw [NNReal.coe_sub hs.1]
            rw [h1, h2, setLIntegral_Icc_nnvolume_eq (f := fun x : ℝ ↦ ENNReal.ofReal (g₀ x))
                (ENNReal.measurable_ofReal.comp hg₀_meas) 0 (t - y),
              setLIntegral_Icc_nnvolume_eq (f := fun x : ℝ ↦ ENNReal.ofReal (g₀ (x - y)))
                (ENNReal.measurable_ofReal.comp
                  (hg₀_meas.comp (measurable_id.sub_const (y : ℝ)))) y t]
            rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
            have hshift := lintegral_add_right_eq_self (μ := volume)
              (fun x : ℝ ↦ (Icc (y : ℝ) (t : ℝ)).indicator
                (fun s ↦ ENNReal.ofReal (g₀ (s - y))) x) (y : ℝ)
            rw [← hshift]
            congr 1; ext x
            have hty : ((t - y : ℝ≥0) : ℝ) = (t : ℝ) - y := NNReal.coe_sub hyt
            by_cases hx : x ∈ Icc (0 : ℝ) ((t - y : ℝ≥0) : ℝ)
            · have hx' : x + y ∈ Icc (y : ℝ) (t : ℝ) := by
                rw [hty] at hx; constructor <;> linarith [hx.1, hx.2]
              simp [hx, hx', add_sub_cancel_right]
            · have hx' : x + y ∉ Icc (y : ℝ) (t : ℝ) := by
                intro hmem; apply hx; rw [hty]; constructor <;> linarith [hmem.1, hmem.2]
              simp [hx, hx']
          rw [htr, ← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Iic]
          congr 1; ext s
          by_cases hs1 : y ≤ s <;> by_cases hs2 : s ≤ t <;> simp [hs1, hs2]
        · have hzero : ∀ x : ℝ≥0, (Iic t).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + y) = 0 := by
            intro x
            have : ¬ x + y ≤ t := fun h ↦ hyt (le_add_self.trans h)
            simp [this]
          simp_rw [hzero]
          rw [lintegral_zero]
          symm
          refine setLIntegral_eq_zero measurableSet_Iic fun s hs ↦ ?_
          have : ¬ y ≤ s := fun h ↦ hyt (h.trans hs)
          simp [this]
      simp_rw [hinner]
      rw [lintegral_lintegral_swap]
      · refine setLIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
        rw [← lintegral_indicator measurableSet_Iic]
        rfl
      · refine (Measurable.ite (measurableSet_le measurable_fst measurable_snd) ?_
          measurable_const).aemeasurable
        exact ENNReal.measurable_ofReal.comp
          (hg₀_comp_meas.comp (measurable_snd.sub measurable_fst))
    · exact ((measurable_const.indicator measurableSet_Iic).comp
        (measurable_fst.add measurable_snd)).aemeasurable
  let φ : ℝ≥0 → ℝ≥0∞ :=
    fun s ↦ ∫⁻ y in Iic s, ENNReal.ofReal (g₀ ((s - y : ℝ≥0) : ℝ)) ∂U
  have hφ_meas : Measurable φ := by
    let K : ℝ≥0 × ℝ≥0 → ℝ≥0∞ :=
      fun q ↦ if q.2 ≤ q.1 then ENNReal.ofReal (g₀ ((q.1 - q.2 : ℝ≥0) : ℝ)) else 0
    have hK_meas : Measurable K := by
      refine Measurable.ite (measurableSet_le measurable_snd measurable_fst) ?_ measurable_const
      exact ENNReal.measurable_ofReal.comp
        (hg₀_comp_meas.comp (measurable_fst.sub measurable_snd))
    have hrew : φ = fun s : ℝ≥0 ↦ ∫⁻ y : ℝ≥0, K (s, y) ∂U := by
      ext s; dsimp [φ, K]; rw [← lintegral_indicator measurableSet_Iic]; rfl
    rw [hrew]
    exact hK_meas.lintegral_prod_right'
  have hconv_lt_top : (ν ∗ U) (Iic t) < ∞ := by
    change (ν ∗ μ.renewalMeasure) (Iic t) < ∞
    rw [← delayedRenewalMeasure_def]
    exact (delayedRenewalMeasure_Iic_le_renewalMeasure_Iic_aux μ ν t).trans_lt
      (μ.renewalMeasure_Iic_lt_top (densityMeasure_singleton_zero_lt_one p) t)
  have hφ_ae_lt : ∀ᵐ s ∂(nnvolume.restrict (Iic t)), φ s < ∞ := by
    refine ae_lt_top hφ_meas ?_
    change (∫⁻ s in Iic t, φ s ∂nnvolume) ≠ ⊤
    rw [← hconv_apply]
    exact hconv_lt_top.ne
  have hg₀_conv_ae : ∀ᵐ s ∂(nnvolume.restrict (Iic t)),
      ENNReal.ofReal (renewalConv (fun r : ℝ≥0 ↦ g₀ r) U s) = φ s := by
    filter_upwards [hφ_ae_lt] with s hs_lt
    dsimp [φ] at hs_lt ⊢
    rw [renewalConv_def]
    have hint_s : IntegrableOn (fun y : ℝ≥0 ↦ g₀ ((s - y : ℝ≥0) : ℝ)) (Iic s) U := by
      refine ⟨(hg₀_comp_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y ↦ hg₀_nn _)]
      exact hs_lt
    rw [← ofReal_integral_eq_lintegral_ofReal hint_s (ae_of_all _ fun y ↦ hg₀_nn _)]
  let αg : ℝ≥0 → ℝ := renewalConv (fun r : ℝ≥0 ↦ g₀ r) U
  have hαg_meas : Measurable αg := measurable_renewalConv hg₀_comp_meas U
  have hαg_nn : ∀ s : ℝ≥0, 0 ≤ αg s := fun s ↦ by
    dsimp [αg]; rw [renewalConv_def]
    exact setIntegral_nonneg measurableSet_Iic fun y _ ↦ hg₀_nn _
  have hαg_lint : ∫⁻ s in Iic t, ENNReal.ofReal (αg s) ∂nnvolume = (ν ∗ U) (Iic t) := by
    rw [hconv_apply]
    exact lintegral_congr_ae hg₀_conv_ae
  have hαg_int : IntegrableOn αg (Iic t) nnvolume := by
    refine ⟨hαg_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hαg_nn), hαg_lint]
    exact hconv_lt_top
  have hαg_eq_real : ∫ s in Iic t, αg s ∂nnvolume = ((ν ∗ U) (Iic t)).toReal := by
    rw [← hαg_lint, ← ofReal_integral_eq_lintegral_ofReal hαg_int (ae_of_all _ hαg_nn),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun s _ ↦ hαg_nn s)]
  have hN_vol : volume {x : ℝ | 0 ≤ x ∧ g₀ x ≠ u₀ x} = 0 := by
    have h1 : (volume.restrict (Ici (0 : ℝ))) {x : ℝ | g₀ x ≠ u₀ x} = 0 := ae_iff.mp hg₀_ae
    rwa [Measure.restrict_apply' measurableSet_Ici,
      show {x : ℝ | g₀ x ≠ u₀ x} ∩ Ici (0 : ℝ) = {x : ℝ | 0 ≤ x ∧ g₀ x ≠ u₀ x} by
        ext x; simp [and_comm]] at h1
  obtain ⟨M, hNM, hM_meas, hM_vol⟩ := exists_measurable_superset_of_null hN_vol
  let N' : Set ℝ≥0 := ((↑) : ℝ≥0 → ℝ) ⁻¹' M
  have hN'_meas : MeasurableSet N' := hM_meas.preimage measurable_coe_nnreal_real
  have hN'_null : nnvolume N' = 0 := by
    rw [nnvolume_apply]
    exact measure_mono_null (image_preimage_subset _ _) hM_vol
  have hconv_eq_notN : ∀ s : ℝ≥0, s ∉ N' →
      renewalConv (fun r : ℝ≥0 ↦ u₀ r) U s = αg s := by
    intro s hs_not
    dsimp [αg]
    rw [renewalConv_def, renewalConv_def]
    let Bs : Set ℝ≥0 := {y : ℝ≥0 | y ≤ s ∧ s - y ∈ N'}
    have hBs_meas : MeasurableSet Bs :=
      (measurableSet_le measurable_id measurable_const).inter
        (hN'_meas.preimage (measurable_const.sub measurable_id))
    have hBs_nn : nnvolume Bs = 0 := by
      rw [nnvolume_apply]
      have himg : ((↑) : ℝ≥0 → ℝ) '' Bs ⊆ (fun r : ℝ ↦ (s : ℝ) - r) ⁻¹' M := by
        rintro r ⟨y, hy, rfl⟩
        have hsub : ((s - y : ℝ≥0) : ℝ) = (s : ℝ) - (y : ℝ) := NNReal.coe_sub hy.1
        change (s : ℝ) - (y : ℝ) ∈ M
        rw [← hsub]
        exact hy.2
      have hmp := (Measure.measurePreserving_sub_left volume (s : ℝ)).measure_preimage
        hM_meas.nullMeasurableSet
      exact measure_mono_null himg (hmp.trans hM_vol)
    have hBs_conv : (μ ∗ U) Bs = 0 := conv_renewalMeasure_absolutelyContinuous_nnvolume hp hBs_nn
    have hBs_dirac : (Measure.dirac (0 : ℝ≥0)) Bs = 0 := by
      rw [Measure.dirac_apply' _ hBs_meas]
      have h0_not : (0 : ℝ≥0) ∉ Bs := fun h0 ↦ hs_not (by simpa [Bs] using h0.2)
      simp [h0_not]
    have hBs_U : U Bs = 0 := by
      dsimp [U]
      rw [Measure.renewalMeasure_eq_dirac_add_conv, add_apply, hBs_dirac, hBs_conv,
        add_zero]
    refine setIntegral_congr_ae measurableSet_Iic ?_
    have hnotBs : ∀ᵐ y ∂U, y ∉ Bs := by
      rw [ae_iff]; simpa [not_not] using hBs_U
    filter_upwards [hnotBs] with y hy hy_mem
    by_contra hne
    apply hy
    refine ⟨hy_mem, ?_⟩
    apply hNM
    exact ⟨NNReal.coe_nonneg _, fun heq ↦ hne heq.symm⟩
  have hconv_ae_eq : ∀ᵐ s : ℝ≥0 ∂nnvolume,
      renewalConv (fun r : ℝ≥0 ↦ u₀ r) U s = αg s := by
    have hnotN : ∀ᵐ s : ℝ≥0 ∂nnvolume, s ∉ N' := by
      rw [ae_iff]; simpa [not_not] using hN'_null
    filter_upwards [hnotN] with s hs_not
    exact hconv_eq_notN s hs_not
  have hα_aesm : AEStronglyMeasurable (renewalDensity p u₀) (volume.restrict (Ici 0)) := by
    let F : ℝ → ℝ := fun x ↦ αg x.toNNReal
    have hF_meas : Measurable F := hαg_meas.comp measurable_real_toNNReal
    have hnotM : ∀ᵐ x ∂(volume.restrict (Ici (0 : ℝ))), x ∉ M := by
      rw [ae_iff]
      simp only [not_not]
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans hM_vol.le) zero_le
    have hF_ae : renewalDensity p u₀ =ᵐ[volume.restrict (Ici 0)] F := by
      filter_upwards [ae_restrict_mem measurableSet_Ici, hnotM] with x hx hxM
      have hx_notN' : x.toNNReal ∉ N' := by
        intro hmem
        apply hxM
        change (x.toNNReal : ℝ) ∈ M at hmem
        rwa [Real.coe_toNNReal x hx] at hmem
      rw [renewalDensity_of_nonneg p u₀ hx]
      exact hconv_eq_notN x.toNNReal hx_notN'
    exact hF_meas.aestronglyMeasurable.congr hF_ae.symm
  have hα_int_eq :
      ∫ s in Iic t, renewalDensity p u₀ s ∂nnvolume = ∫ s in Iic t, αg s ∂nnvolume := by
    refine setIntegral_congr_ae measurableSet_Iic ?_
    filter_upwards [hconv_ae_eq] with s hs _
    rw [renewalDensity_coe]
    exact hs
  rw [delayedRenewalCDF_of_nonneg _ _ hτ, delayedRenewalMeasure_def, Measure.real_def,
    ← hαg_eq_real, ← hα_int_eq,
    setIntegral_Iic_nnvolume_eq_intervalIntegral_of_aestronglyMeasurable hα_aesm t, ht_coe,
    expectedRenewals_def]

private theorem tsum_prob_arrival_eq_delayedRenewalMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p u₀ : ℝ → ℝ}
    (hp : p ∈ L1DensitySpace) (hu₀ : u₀ ∈ L1DensitySpace)
    {X : ℕ → Ω → ℝ≥0} (hX_meas : ∀ n : ℕ, Measurable (X n))
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hX₀ : ProbabilityTheory.HasLaw (X 0) (densityMeasure u₀) P)
    (hX : ∀ i : ℕ, ProbabilityTheory.HasLaw (X (i + 1)) (densityMeasure p) P)
    (t : ℝ≥0) :
    (∑' k : ℕ, P {ω | ∑ j ∈ Finset.range (k + 1), X j ω ≤ t}) =
      (delayedRenewalMeasure (densityMeasure p) (densityMeasure u₀)) (Iic t) := by
  have hprob_p : IsProbabilityMeasure (densityMeasure p) :=
    isProbabilityMeasure_densityMeasure_of_L1 hp
  have hprob_u₀ : IsProbabilityMeasure (densityMeasure u₀) :=
    isProbabilityMeasure_densityMeasure_of_L1 hu₀
  let μ := densityMeasure p
  let ν := densityMeasure u₀
  have hloc : IsLocallyFiniteMeasure μ.renewalMeasure :=
    Measure.isLocallyFiniteMeasure_renewalMeasure μ (densityMeasure_singleton_zero_lt_one p)
  have hlaw_k : ∀ k : ℕ,
      P.map (fun ω ↦ ∑ j ∈ Finset.range (k + 1), X j ω) = ν ∗ μ.convolutionPower k := by
    intro k
    have hsplit : (fun ω ↦ ∑ j ∈ Finset.range (k + 1), X j ω) =
        fun ω ↦ X 0 ω + ∑ i ∈ Finset.range k, X (i + 1) ω := by
      ext ω; rw [Finset.sum_range_succ', add_comm]
    rw [hsplit]
    have hindep_shift : ProbabilityTheory.iIndepFun (fun i : ℕ ↦ X (i + 1)) P :=
      hindep.precomp Nat.succ_injective
    have hlaw_tail : P.map (fun ω ↦ ∑ i ∈ Finset.range k, X (i + 1) ω) = μ.convolutionPower k := by
      have h1 := (hindep_shift.hasLaw_finset_sum_convolutionPower hX (Finset.range k)).map_eq
      have hfn : (∑ i ∈ Finset.range k, X (i + 1)) =
          fun ω ↦ ∑ i ∈ Finset.range k, X (i + 1) ω := by
        funext ω; exact Finset.sum_apply ω (Finset.range k) (fun i ↦ X (i + 1))
      simpa [hfn] using h1
    have hindep_0_tail : ProbabilityTheory.IndepFun (X 0)
        (fun ω ↦ ∑ i ∈ Finset.range k, X (i + 1) ω) P := by
      let S : Finset ℕ := (Finset.range k).image Nat.succ
      have hdisj : Disjoint ({0} : Finset ℕ) S := Finset.disjoint_singleton_left.mpr (by simp [S])
      have hfin := hindep.indepFun_finset ({0} : Finset ℕ) S hdisj hX_meas
      have hφ : Measurable (fun g : ({0} : Finset ℕ) → ℝ≥0 ↦ g ⟨0, Finset.mem_singleton_self 0⟩) :=
        measurable_pi_apply _
      have hψ : Measurable (fun g : S → ℝ≥0 ↦ ∑ s : S, g s) :=
        Finset.measurable_sum _ fun s _ ↦ measurable_pi_apply s
      have hcomp := hfin.comp hφ hψ
      have heq_rhs : (fun ω ↦ ∑ s : S, X s.1 ω) = fun ω ↦ ∑ i ∈ Finset.range k, X (i + 1) ω := by
        ext ω
        rw [Finset.sum_coe_sort S (fun n ↦ X n ω),
          Finset.sum_image (fun a _ b _ hab ↦ Nat.succ.inj hab)]
      rw [← heq_rhs]
      exact hcomp
    have hmap_prod : P.map (fun ω ↦ (X 0 ω, ∑ i ∈ Finset.range k, X (i + 1) ω)) =
        ν.prod (μ.convolutionPower k) := by
      rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
        (hX_meas 0).aemeasurable
        (Finset.measurable_sum _ fun i _ ↦ hX_meas (i + 1)).aemeasurable).mp hindep_0_tail,
        hX₀.map_eq, hlaw_tail]
    rw [show (fun ω ↦ X 0 ω + ∑ i ∈ Finset.range k, X (i + 1) ω) =
        (fun q : ℝ≥0 × ℝ≥0 ↦ q.1 + q.2) ∘
          (fun ω ↦ (X 0 ω, ∑ i ∈ Finset.range k, X (i + 1) ω)) from rfl,
      ← Measure.map_map measurable_add
        ((hX_meas 0).prodMk (Finset.measurable_sum _ fun i _ ↦ hX_meas (i + 1))),
      hmap_prod]
    rfl
  have hmeas_k : ∀ k : ℕ, P {ω | ∑ j ∈ Finset.range (k + 1), X j ω ≤ t} =
      (ν ∗ μ.convolutionPower k) (Iic t) := by
    intro k
    rw [← hlaw_k k, Measure.map_apply
      (Finset.measurable_sum _ fun j _ ↦ hX_meas j) measurableSet_Iic]
    rfl
  simp_rw [hmeas_k]
  have hind : ∀ ρ : Measure ℝ≥0, ρ (Iic t) =
      ∫⁻ z : ℝ≥0, (Iic t).indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂ρ :=
    fun ρ ↦ (lintegral_indicator_one measurableSet_Iic).symm
  change (∑' k : ℕ, (ν ∗ μ.convolutionPower k) (Iic t)) = (delayedRenewalMeasure μ ν) (Iic t)
  rw [delayedRenewalMeasure_def, Measure.renewalMeasure_def, hind,
    Measure.lintegral_conv (measurable_const.indicator measurableSet_Iic)]
  simp_rw [hind, Measure.lintegral_conv (measurable_const.indicator measurableSet_Iic)]
  have hsum_inner : ∀ x : ℝ≥0,
      (∫⁻ y : ℝ≥0, (Iic t).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + y)
        ∂Measure.sum μ.convolutionPower) =
        ∑' k : ℕ, ∫⁻ y : ℝ≥0, (Iic t).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + y)
          ∂μ.convolutionPower k :=
    fun x ↦ lintegral_sum_measure _ _
  simp_rw [hsum_inner]
  rw [lintegral_tsum]
  intro k
  exact (((measurable_const.indicator measurableSet_Iic).comp
    measurable_add).lintegral_prod_right').aemeasurable

/-- **Delayed renewal count expectation `(1.6)`** (`intro.tex:23, 53`):
for an independent measurable holding-time sequence `X : ℕ → Ω → ℝ≥0` with `X 0` distributed with
`L¹` density `u₀ ∈ L1DensitySpace` and `{X (i + 1)}` i.i.d. with `L¹` density
`p ∈ L1DensitySpace`, the expected number of renewals up to time `τ ≥ 0` equals
`expectedRenewals p u₀ τ = ∫₀^τ α(s) ds`. -/
theorem tsum_probReal_arrival_eq_expectedRenewals {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p u₀ : ℝ → ℝ}
    (hp : p ∈ L1DensitySpace) (hu₀ : u₀ ∈ L1DensitySpace)
    {X : ℕ → Ω → ℝ≥0} (hX_meas : ∀ n : ℕ, Measurable (X n))
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hX₀ : ProbabilityTheory.HasLaw (X 0) (densityMeasure u₀) P)
    (hX : ∀ i : ℕ, ProbabilityTheory.HasLaw (X (i + 1)) (densityMeasure p) P)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    (∑' k : ℕ, P.real {ω | ∑ j ∈ Finset.range (k + 1), X j ω ≤ τ.toNNReal}) =
      expectedRenewals p u₀ τ := by
  have hsum_enn :=
    tsum_prob_arrival_eq_delayedRenewalMeasure hp hu₀ hX_meas hindep hX₀ hX τ.toNNReal
  rw [expectedRenewals_eq_delayedRenewalCDF hp hu₀ hτ,
    delayedRenewalCDF_of_nonneg (densityMeasure p) (densityMeasure u₀) hτ, Measure.real_def,
    ← hsum_enn, ENNReal.tsum_toReal_eq (fun k ↦ measure_ne_top P _)]
  simp_rw [Measure.real_def]

/-- **Expected renewals identity `(1.6)` (`E[N(τ)] = ∫₀^τ α(s) ds`)** (`intro.tex:23, 53`):
for an independent measurable delayed holding-time sequence `X : ℕ → Ω → ℝ≥0` with `X 0`
distributed with `L¹` density `u₀ ∈ L1DensitySpace` and `{X (i + 1)}` i.i.d. with `L¹` density
`p ∈ L1DensitySpace`, the delayed renewal count `N(τ) = renewalCountNat X τ.toNNReal` is integrable
and satisfies `∫ ω, (N(τ)(ω) : ℝ) ∂P = expectedRenewals p u₀ τ = ∫₀^τ α(s) ds`. -/
theorem integral_renewalCountNat_eq_expectedRenewals {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p u₀ : ℝ → ℝ}
    (hp : p ∈ L1DensitySpace) (hu₀ : u₀ ∈ L1DensitySpace)
    {X : ℕ → Ω → ℝ≥0} (hX_meas : ∀ n : ℕ, Measurable (X n))
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hX₀ : ProbabilityTheory.HasLaw (X 0) (densityMeasure u₀) P)
    (hX : ∀ i : ℕ, ProbabilityTheory.HasLaw (X (i + 1)) (densityMeasure p) P)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    Integrable (fun ω ↦ (renewalCountNat X τ.toNNReal ω : ℝ)) P ∧
      (∫ ω, (renewalCountNat X τ.toNNReal ω : ℝ) ∂P) = expectedRenewals p u₀ τ := by
  let t : ℝ≥0 := τ.toNNReal
  have hindep_shift : ProbabilityTheory.iIndepFun (fun i : ℕ ↦ X (i + 1)) P :=
    hindep.precomp Nat.succ_injective
  have hid_shift : ∀ i : ℕ, ProbabilityTheory.IdentDistrib (X (i + 1)) (X 1) P P := fun i ↦
    ⟨(hX_meas (i + 1)).aemeasurable, (hX_meas 1).aemeasurable,
      by rw [(hX i).map_eq, (hX 0).map_eq]⟩
  have hzero_shift : P {ω | X 1 ω = 0} < 1 := by
    have hpre : {ω | X 1 ω = 0} = X 1 ⁻¹' {0} := rfl
    rw [hpre, ← Measure.map_apply (hX_meas 1) (measurableSet_singleton 0), (hX 0).map_eq]
    exact densityMeasure_singleton_zero_lt_one p
  have hae_shift := ae_tendsto_arrival_atTop hindep_shift hid_shift hzero_shift
  have hae_arr : ∀ᵐ ω ∂P, Tendsto (fun n ↦ arrival X n ω) atTop atTop := by
    filter_upwards [hae_shift] with ω hω
    have hcomp : Tendsto (fun n ↦ arrival (fun i ↦ X (i + 1)) (n - 1) ω) atTop atTop :=
      hω.comp (tendsto_sub_atTop_nat 1)
    refine tendsto_atTop_mono' atTop ?_ hcomp
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = 1 + m := ⟨n - 1, by omega⟩
    have hsub : 1 + m - 1 = m := by omega
    rw [hsub, arrival_add]
    have hshift_eq : arrival (fun i ↦ X (1 + i)) m ω = arrival (fun i ↦ X (i + 1)) m ω := by
      simp only [arrival_def, add_comm]
    rw [hshift_eq]
    exact le_add_self
  have hae_eq : ∀ᵐ ω ∂P, (renewalCountNat X t ω : ℝ≥0∞) = renewalCount X t ω := by
    filter_upwards [hae_arr] with ω hω
    exact natCast_renewalCountNat hω t
  have hlint_count : ∫⁻ ω, (renewalCountNat X t ω : ℝ≥0∞) ∂P =
      ∑' k : ℕ, P {ω | ∑ j ∈ Finset.range (k + 1), X j ω ≤ t} := by
    rw [lintegral_congr_ae hae_eq]
    have hrew : ∀ ω : Ω, renewalCount X t ω =
        ∑' k : ℕ, ({ω' | ∑ j ∈ Finset.range (k + 1), X j ω' ≤ t}.indicator
          (1 : Ω → ℝ≥0∞)) ω := fun ω ↦ by
      rw [renewalCount_def]
      congr 1; ext k
      rw [arrival_def]
      by_cases h : ∑ j ∈ Finset.range (k + 1), X j ω ≤ t <;> simp [h]
    simp_rw [hrew]
    rw [lintegral_tsum fun k ↦ by
      have hmeas_set : MeasurableSet {ω | ∑ j ∈ Finset.range (k + 1), X j ω ≤ t} :=
        measurableSet_le (Finset.measurable_sum _ fun j _ ↦ hX_meas j) measurable_const
      exact (measurable_const.indicator hmeas_set).aemeasurable]
    congr 1; ext k
    have hmeas_set : MeasurableSet {ω | ∑ j ∈ Finset.range (k + 1), X j ω ≤ t} :=
      measurableSet_le (Finset.measurable_sum _ fun j _ ↦ hX_meas j) measurable_const
    exact lintegral_indicator_one hmeas_set
  have hprob_p : IsProbabilityMeasure (densityMeasure p) :=
    isProbabilityMeasure_densityMeasure_of_L1 hp
  have hprob_u₀ : IsProbabilityMeasure (densityMeasure u₀) :=
    isProbabilityMeasure_densityMeasure_of_L1 hu₀
  have hsum_enn := tsum_prob_arrival_eq_delayedRenewalMeasure hp hu₀ hX_meas hindep hX₀ hX t
  have hsum_ne_top : (∑' k : ℕ, P {ω | ∑ j ∈ Finset.range (k + 1), X j ω ≤ t}) ≠ ∞ := by
    rw [hsum_enn]
    have hle : delayedRenewalMeasure (densityMeasure p) (densityMeasure u₀) (Iic t) ≤
        (densityMeasure p).renewalMeasure (Iic t) := by
      rw [delayedRenewalMeasure_def, Measure.conv,
        Measure.map_apply measurable_add measurableSet_Iic]
      have hsub : (fun q : ℝ≥0 × ℝ≥0 ↦ q.1 + q.2) ⁻¹' Iic t ⊆ univ ×ˢ Iic t := by
        rintro ⟨x, y⟩ hxy
        exact ⟨mem_univ x, NNReal.coe_le_coe.mp (by
          have h := NNReal.coe_le_coe.mpr hxy
          dsimp only at h; push_cast at h; linarith [x.coe_nonneg])⟩
      calc ((densityMeasure u₀).prod (densityMeasure p).renewalMeasure)
            ((fun q : ℝ≥0 × ℝ≥0 ↦ q.1 + q.2) ⁻¹' Iic t)
          ≤ ((densityMeasure u₀).prod (densityMeasure p).renewalMeasure) (univ ×ˢ Iic t) :=
            measure_mono hsub
        _ = densityMeasure u₀ univ * (densityMeasure p).renewalMeasure (Iic t) :=
            Measure.prod_prod univ (Iic t)
        _ = (densityMeasure p).renewalMeasure (Iic t) := by simp
    exact ne_top_of_le_ne_top
      ((densityMeasure p).renewalMeasure_Iic_lt_top (densityMeasure_singleton_zero_lt_one p) t).ne
      hle
  have hint : Integrable (fun ω ↦ (renewalCountNat X t ω : ℝ)) P := by
    refine ⟨(measurable_from_top.comp
      (measurable_renewalCountNat hX_meas t)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω ↦ Nat.cast_nonneg _)]
    have hof : (fun ω ↦ ENNReal.ofReal (renewalCountNat X t ω : ℝ)) =
        fun ω ↦ (renewalCountNat X t ω : ℝ≥0∞) := by ext ω; simp
    rw [hof, hlint_count]
    exact lt_top_iff_ne_top.mpr hsum_ne_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω ↦ Nat.cast_nonneg _)
    hint.aestronglyMeasurable]
  have hof : (fun ω ↦ ENNReal.ofReal (renewalCountNat X t ω : ℝ)) =
      fun ω ↦ (renewalCountNat X t ω : ℝ≥0∞) := by ext ω; simp
  rw [hof, hlint_count, ENNReal.tsum_toReal_eq (fun k ↦ measure_ne_top P _)]
  simpa [Measure.real_def] using
    tsum_probReal_arrival_eq_expectedRenewals hp hu₀ hX_meas hindep hX₀ hX hτ

end Papers.arxiv_1807_01819
