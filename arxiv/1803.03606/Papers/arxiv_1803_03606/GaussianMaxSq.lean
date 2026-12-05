module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manor Mendel, "A Simple proof of
   Johnson-Lindenstrauss extension theorem", arXiv:1803.03606, https://arxiv.org/abs/1803.03606,
   DOI: https://doi.org/10.1080/00029890.2019.1642071. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Expected Maximum of Arbitrarily Dependent Squared Standard Gaussians

Formalizes the elementary bound
$\mathbb{E}[\max\{G_1^2, \ldots, G_m^2\}] \lesssim \log m$
for $m \ge 2$ standard Gaussian random variables $G_1, \ldots, G_m$ with arbitrary dependence
structure, following the Gaussian tail + union bound + split layercake integral argument.

## Main declarations

* `Papers.arxiv_1803_03606.measureReal_ge_le_of_hasLaw_gaussianReal`,
  `Papers.arxiv_1803_03606.measureReal_sq_ge_le_of_hasLaw_gaussianReal`: Gaussian upper and
  squared tail inequalities $\Pr[G \ge r] \le \frac{1}{2} e^{-r^2/2}$ and
  $\Pr[G^2 \ge t] \le 2 e^{-t/2}$ for $r, t \ge 0$.
* `Papers.arxiv_1803_03606.measureReal_sup'_sq_ge_le`: union bound for the maximum of $m$
  squared standard Gaussians with arbitrary dependence.
* `Papers.arxiv_1803_03606.integral_sup'_sq_le_add_exp`: split layercake bound
  $\mathbb{E}[\max_i G_i^2] \le s + 4 m e^{-s/2}$ for all $s \ge 0$.
* `Papers.arxiv_1803_03606.integral_sup'_sq_le_two_log_add_four`,
  `Papers.arxiv_1803_03606.integral_sup'_sq_le_mul_log`: logarithmic bound
  $\mathbb{E}[\max_i G_i^2] \le 8 \log m$ for $m \ge 2$.

## Source correspondence

* `main.tex` (`arXiv:1803.03606`):
  - Lines 96–117 (Eq. (2) and Proof of Eq. (2)):
    `measureReal_ge_le_of_hasLaw_gaussianReal`,
    `measureReal_sq_ge_le_of_hasLaw_gaussianReal`, `measureReal_sup'_sq_ge_le`,
    `integral_sup'_sq_le_add_exp`, `integral_sup'_sq_le_two_log_add_four`,
    `integral_sup'_sq_le_mul_log`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_1803_03606

section GaussianTailBounds

private lemma gaussianReal_zero_one_singleton (x : ℝ) :
    (gaussianReal 0 1) {x} = 0 := by
  have h1 : (1 : NNReal) ≠ 0 := one_ne_zero
  rw [gaussianReal_of_var_ne_zero 0 h1, withDensity_apply _ (measurableSet_singleton x)]
  simp

private lemma gaussianReal_zero_one_real_Ici_zero :
    (gaussianReal 0 1).real (Ici 0) = 1 / 2 := by
  have hneg : (gaussianReal 0 1).real (Iic 0) = (gaussianReal 0 1).real (Ici 0) := by
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Ici 0 = Iic 0 := by
      ext x
      simp
    rw [← hpre, measureReal_def,
      ← Measure.map_apply measurable_neg measurableSet_Ici,
      gaussianReal_map_neg, neg_zero, ← measureReal_def]
  have hunion : Iic (0 : ℝ) ∪ Ici 0 = univ := Iic_union_Ici
  have hinter : Iic (0 : ℝ) ∩ Ici 0 = {0} := Iic_inter_Ici.trans (by simp [Icc_self])
  have hadd :
      (gaussianReal 0 1).real (Iic 0) + (gaussianReal 0 1).real (Ici 0) =
        (gaussianReal 0 1).real (Iic 0 ∪ Ici 0) +
          (gaussianReal 0 1).real (Iic 0 ∩ Ici 0) :=
    (measureReal_union_add_inter measurableSet_Ici).symm
  simp_rw [hunion, hinter, measureReal_def, measure_univ, ENNReal.toReal_one,
    gaussianReal_zero_one_singleton 0, ENNReal.toReal_zero, add_zero] at hadd
  rw [measureReal_def, measureReal_def] at hneg
  rw [measureReal_def]
  linarith

private lemma gaussianReal_zero_one_real_Ici_le {r : ℝ} (hr : 0 ≤ r) :
    (gaussianReal 0 1).real (Ici r) ≤ (1 / 2) * Real.exp (-r ^ 2 / 2) := by
  have hle_lintegral :
      (gaussianReal 0 1) (Ici r) ≤
        ENNReal.ofReal (Real.exp (-r ^ 2 / 2)) * (gaussianReal 0 1) (Ici 0) := by
    have htrans :
        (∫⁻ a : ℝ, (Ici r).indicator (gaussianPDF 0 1) a) =
          ∫⁻ y : ℝ, (Ici r).indicator (gaussianPDF 0 1) (y + r) :=
      (lintegral_add_right_eq_self (fun a ↦ (Ici r).indicator (gaussianPDF 0 1) a) r).symm
    rw [gaussianReal_apply 0 one_ne_zero (Ici r), gaussianReal_apply 0 one_ne_zero (Ici 0),
      ← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ici,
      htrans, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y ↦ ?_
    by_cases hy : 0 ≤ y
    · have hyr : r ≤ y + r := le_add_of_nonneg_left hy
      simp only [mem_Ici, hy, indicator_of_mem, hyr, gaussianPDF_def]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
      have hexp :
          Real.exp (-(y + r) ^ 2 / 2) ≤ Real.exp (-r ^ 2 / 2) * Real.exp (-y ^ 2 / 2) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hyr_nn : 0 ≤ y * r := mul_nonneg hy hr
        linarith [show -(y + r) ^ 2 / 2 = -r ^ 2 / 2 + (-y ^ 2 / 2) - y * r by ring]
      have hsqrt_nn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
      calc
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y + r) ^ 2 / 2)
            ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-r ^ 2 / 2) * Real.exp (-y ^ 2 / 2)) :=
              mul_le_mul_of_nonneg_left hexp hsqrt_nn
        _ = Real.exp (-r ^ 2 / 2) *
              ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2)) := by ring
    · have hyr : ¬ r ≤ y + r := fun h ↦ hy (by linarith)
      simp [mem_Ici, hy, hyr]
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hle_lintegral
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ← measureReal_def,
    ← measureReal_def, gaussianReal_zero_one_real_Ici_zero] at hreal
  linarith

private lemma hasLaw_neg_gaussianReal_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Ω → ℝ} (hG : HasLaw G (gaussianReal 0 1) μ) :
    HasLaw (-G) (gaussianReal 0 1) μ := by
  simpa using gaussianReal_neg hG

/-- Classical Gaussian upper tail bound: if `G` has law `gaussianReal 0 1` under `μ`, then
`μ.real {ω | r ≤ G ω} ≤ (1 / 2) * Real.exp (-r ^ 2 / 2)` for all `r ≥ 0`. -/
theorem measureReal_ge_le_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Ω → ℝ} (hG : HasLaw G (gaussianReal 0 1) μ) {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | r ≤ G ω} ≤ (1 / 2) * Real.exp (-r ^ 2 / 2) := by
  have hset : {ω | r ≤ G ω} = G ⁻¹' Ici r := rfl
  rw [hset, measureReal_def, ← Measure.map_apply_of_aemeasurable hG.aemeasurable measurableSet_Ici,
    hG.map_eq, ← measureReal_def]
  exact gaussianReal_zero_one_real_Ici_le hr

private lemma le_sq_iff_sqrt_le_abs {t u : ℝ} (ht : 0 ≤ t) : t ≤ u ^ 2 ↔ √t ≤ |u| := by
  constructor
  · intro h
    exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq_eq_abs u)
  · intro h
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg t) h
    rwa [← sq, ← sq, Real.sq_sqrt ht, sq_abs] at hsq

/-- Classical squared Gaussian tail bound: if `G` has law `gaussianReal 0 1` under `μ`, then
`μ.real {ω | t ≤ G ω ^ 2} ≤ 2 * Real.exp (-t / 2)` for all `t ≥ 0`. -/
theorem measureReal_sq_ge_le_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Ω → ℝ} (hG : HasLaw G (gaussianReal 0 1) μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ G ω ^ 2} ≤ 2 * Real.exp (-t / 2) := by
  have hset : {ω | t ≤ G ω ^ 2} = {ω | √t ≤ G ω} ∪ {ω | √t ≤ (-G) ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Pi.neg_apply]
    rw [le_sq_iff_sqrt_le_abs ht]
    constructor
    · intro h
      rcases le_abs.mp h with h1 | h2
      · exact Or.inl h1
      · exact Or.inr h2
    · rintro (h1 | h2)
      · exact le_trans h1 (le_abs_self _)
      · exact le_trans h2 (neg_le_abs _)
  have h1 : μ.real {ω | √t ≤ G ω} ≤ (1 / 2) * Real.exp (-(√t) ^ 2 / 2) :=
    measureReal_ge_le_of_hasLaw_gaussianReal hG (Real.sqrt_nonneg t)
  have h2 : μ.real {ω | √t ≤ (-G) ω} ≤ (1 / 2) * Real.exp (-(√t) ^ 2 / 2) :=
    measureReal_ge_le_of_hasLaw_gaussianReal (hasLaw_neg_gaussianReal_zero hG) (Real.sqrt_nonneg t)
  rw [Real.sq_sqrt ht] at h1 h2
  have hle_one : μ.real {ω | t ≤ G ω ^ 2} ≤ Real.exp (-t / 2) := by
    rw [hset]
    exact (measureReal_union_le _ _).trans (by linarith)
  have hexp : 0 ≤ Real.exp (-t / 2) := (Real.exp_pos _).le
  linarith

end GaussianTailBounds

section MaxSquaredGaussians

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Union tail bound for the maximum of `m` squared standard Gaussians with arbitrary dependence
structure: `μ.real {ω | t ≤ max_i G_i(ω)^2} ≤ 2 * card ι * exp (-t / 2)` for `t ≥ 0`. -/
theorem measureReal_sup'_sq_ge_le [Fintype ι] [Nonempty ι] {G : ι → Ω → ℝ}
    (hG : ∀ i, HasLaw (G i) (gaussianReal 0 1) μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ G i ω ^ 2)} ≤
      2 * (Fintype.card ι : ℝ) * Real.exp (-t / 2) := by
  have : IsProbabilityMeasure μ := (hG (Classical.arbitrary ι)).isProbabilityMeasure
  have hsub : {ω | t ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ G i ω ^ 2)} =
      ⋃ i : ι, {ω | t ≤ G i ω ^ 2} := by
    ext ω
    simp [Finset.le_sup'_iff]
  rw [hsub]
  calc μ.real (⋃ i : ι, {ω | t ≤ G i ω ^ 2})
      ≤ ∑ i : ι, μ.real {ω | t ≤ G i ω ^ 2} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : ι, 2 * Real.exp (-t / 2) :=
        Finset.sum_le_sum fun i _ ↦ measureReal_sq_ge_le_of_hasLaw_gaussianReal (hG i) ht
    _ = 2 * (Fintype.card ι : ℝ) * Real.exp (-t / 2) := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring

private lemma integrable_sq_of_hasLaw_gaussianReal {G : Ω → ℝ}
    (hG : HasLaw G (gaussianReal 0 1) μ) : Integrable (fun ω ↦ G ω ^ 2) μ := by
  have hid : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
    simpa using hid.integrable_sq
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) (Measure.map G μ) := by
    rw [hG.map_eq]
    exact hsq.aestronglyMeasurable
  exact (integrable_map_measure hmeas hG.aemeasurable).mp (by rwa [hG.map_eq])

private lemma integrable_finset_sum_real {s : Finset ι} {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Integrability of the finite maximum `max_i G_i^2` of standard Gaussians. -/
theorem integrable_sup'_sq_of_hasLaw_gaussianReal [Fintype ι] [Nonempty ι] {G : ι → Ω → ℝ}
    (hG : ∀ i, HasLaw (G i) (gaussianReal 0 1) μ) :
    Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ G i ω ^ 2)) μ := by
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ G i ω ^ 2)) μ := by
    have hae : ∀ i : ι, AEStronglyMeasurable (fun ω ↦ G i ω ^ 2) μ := fun i ↦
      ((hG i).aemeasurable.pow_const 2).aestronglyMeasurable
    have hind : ∀ (s : Finset ι) (hs : s.Nonempty),
        AEStronglyMeasurable (fun ω ↦ s.sup' hs (fun i ↦ G i ω ^ 2)) μ := by
      intro s hs
      classical
      induction s using Finset.induction_on with
      | empty => exact absurd hs Finset.not_nonempty_empty
      | @insert i t hi ih =>
        rcases t.eq_empty_or_nonempty with rfl | ht
        · simpa using hae i
        · simp only [Finset.sup'_insert ht]
          exact ((hae i).sup (ih ht) : AEStronglyMeasurable
            ((fun ω ↦ G i ω ^ 2) ⊔ fun ω ↦ t.sup' ht (fun i ↦ G i ω ^ 2)) μ)
    exact hind Finset.univ Finset.univ_nonempty
  have hsum_int : Integrable (fun ω ↦ ∑ i : ι, G i ω ^ 2) μ :=
    integrable_finset_sum_real fun i _ ↦ integrable_sq_of_hasLaw_gaussianReal (hG i)
  refine hsum_int.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hnn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ G i ω ^ 2) := by
    obtain ⟨i₀, hi₀⟩ := Finset.univ_nonempty (α := ι)
    exact le_trans (sq_nonneg _) (Finset.le_sup' (fun i ↦ G i ω ^ 2) hi₀)
  rw [Real.norm_of_nonneg hnn]
  exact Finset.sup'_le _ _ fun i hi ↦
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (G j ω)) hi

private lemma integrableOn_exp_neg_div_two_Ioi (s : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t / 2)) (Ioi s) := by
  simpa [div_eq_inv_mul, neg_mul] using exp_neg_integrableOn_Ioi s (by norm_num : (0 : ℝ) < 1 / 2)

private lemma integral_exp_neg_div_two_Ioi (s : ℝ) :
    ∫ t in Ioi s, Real.exp (-t / 2) = 2 * Real.exp (-s / 2) := by
  have hderiv : ∀ x ∈ Ici s,
      HasDerivAt (fun t : ℝ ↦ -2 * Real.exp (-t / 2)) (Real.exp (-x / 2)) x := fun x _ ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ -t / 2) (-1 / 2) x := by
      simpa [neg_div] using ((hasDerivAt_id' x).neg.div_const 2)
    simpa [mul_comm] using ((hd.exp).const_mul (-2)).congr_deriv (by ring)
  have htend : Tendsto (fun t : ℝ ↦ -2 * Real.exp (-t / 2)) atTop (𝓝 0) := by
    have ht0 : Tendsto (fun t : ℝ ↦ -t / 2) atTop atBot := by
      simpa [neg_div, div_eq_inv_mul] using
        (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-1 / 2 : ℝ) < 0))
    simpa using (Real.tendsto_exp_atBot.comp ht0).const_mul (-2)
  have hint :=
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_exp_neg_div_two_Ioi s) htend
  simpa using hint

/-- Split layercake estimate: for any finite nonempty family of arbitrarily dependent standard
Gaussians `G : ι → Ω → ℝ` and any `s ≥ 0`,
`∫ ω, max_i G_i(ω)^2 ∂μ ≤ s + 4 * card ι * exp (-s / 2)`. -/
theorem integral_sup'_sq_le_add_exp [Fintype ι] [Nonempty ι] {G : ι → Ω → ℝ}
    (hG : ∀ i, HasLaw (G i) (gaussianReal 0 1) μ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ G i ω ^ 2) ∂μ ≤
      s + 4 * (Fintype.card ι : ℝ) * Real.exp (-s / 2) := by
  have : IsProbabilityMeasure μ := (hG (Classical.arbitrary ι)).isProbabilityMeasure
  let Z : Ω → ℝ := fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ G i ω ^ 2)
  have hZ_int : Integrable Z μ := integrable_sup'_sq_of_hasLaw_gaussianReal hG
  have hZ_nn : 0 ≤ᵐ[μ] Z := Filter.Eventually.of_forall fun ω ↦ by
    obtain ⟨i₀, hi₀⟩ := Finset.univ_nonempty (α := ι)
    exact le_trans (sq_nonneg _) (Finset.le_sup' (fun i ↦ G i ω ^ 2) hi₀)
  have hlayer : ∫ ω, Z ω ∂μ = ∫ t in Ioi (0 : ℝ), μ.real {ω | t ≤ Z ω} :=
    hZ_int.integral_eq_integral_meas_le hZ_nn
  let f : ℝ → ℝ := fun t ↦ μ.real {ω | t ≤ Z ω}
  have hf_int : IntegrableOn f (Ioi 0) := by
    have hlt : ∫⁻ (t : ℝ) in Ioi 0, μ {ω | t ≤ Z ω} < ∞ := by
      rw [← lintegral_eq_lintegral_meas_le μ hZ_nn hZ_int.aemeasurable]
      exact hZ_int.lintegral_lt_top
    have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)) := by
      refine Measurable.aestronglyMeasurable (Measurable.ennreal_toReal ?_)
      exact Antitone.measurable fun a b hab ↦ measure_mono fun ω h ↦ le_trans hab h
    refine ⟨hf_meas, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono fun t ↦ ?_) hlt
    dsimp only [f]
    rw [Real.eNorm_eq_ofReal measureReal_nonneg, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hIoc_sub : Ioc 0 s ⊆ Ioi 0 := Ioc_subset_Ioi_self
  have hIoi_sub : Ioi s ⊆ Ioi 0 := Ioi_subset_Ioi hs
  have hf_Ioc : IntegrableOn f (Ioc 0 s) := hf_int.mono_set hIoc_sub
  have hf_Ioi : IntegrableOn f (Ioi s) := hf_int.mono_set hIoi_sub
  have hsplit : ∫ t in Ioi 0, f t = (∫ t in Ioc 0 s, f t) + ∫ t in Ioi s, f t := by
    have hunion : Ioc 0 s ∪ Ioi s = Ioi 0 := Ioc_union_Ioi_eq_Ioi hs
    rw [← hunion]
    exact setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi hf_Ioc hf_Ioi
  have h1 : ∫ t in Ioc 0 s, f t ≤ s := by
    have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc 0 s) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hle : ∫ t in Ioc 0 s, f t ≤ ∫ _t in Ioc 0 s, (1 : ℝ) := by
      refine setIntegral_mono_on hf_Ioc hconst measurableSet_Ioc fun t _ ↦ ?_
      exact measureReal_le_one
    refine hle.trans ?_
    simp [Real.volume_real_Ioc, hs]
  have h2 : ∫ t in Ioi s, f t ≤ 4 * (Fintype.card ι : ℝ) * Real.exp (-s / 2) := by
    let g : ℝ → ℝ := fun t ↦ (2 * (Fintype.card ι : ℝ)) * Real.exp (-t / 2)
    have hg_int : IntegrableOn g (Ioi s) := (integrableOn_exp_neg_div_two_Ioi s).const_mul _
    have hle : ∫ t in Ioi s, f t ≤ ∫ t in Ioi s, g t := by
      refine setIntegral_mono_on hf_Ioi hg_int measurableSet_Ioi fun t ht ↦ ?_
      exact measureReal_sup'_sq_ge_le hG (hs.trans ht.le)
    refine hle.trans_eq ?_
    rw [integral_const_mul, integral_exp_neg_div_two_Ioi s]
    ring
  rw [hlayer, hsplit]
  exact add_le_add h1 h2

/-- Logarithmic-plus-constant bound: for `2 ≤ Fintype.card ι`,
`∫ ω, max_i G_i(ω)^2 ∂μ ≤ 2 * Real.log (Fintype.card ι) + 4`. -/
theorem integral_sup'_sq_le_two_log_add_four [Fintype ι] [Nonempty ι] {G : ι → Ω → ℝ}
    (hG : ∀ i, HasLaw (G i) (gaussianReal 0 1) μ) (hcard : 2 ≤ Fintype.card ι) :
    ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ G i ω ^ 2) ∂μ ≤
      2 * Real.log (Fintype.card ι : ℝ) + 4 := by
  have hm_ge : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by linarith
  have hlog_pos : 0 ≤ Real.log (Fintype.card ι : ℝ) := Real.log_nonneg (by linarith)
  have hs : 0 ≤ 2 * Real.log (Fintype.card ι : ℝ) := by positivity
  have hbound := integral_sup'_sq_le_add_exp hG hs
  have hexp : Real.exp (-(2 * Real.log (Fintype.card ι : ℝ)) / 2) = (Fintype.card ι : ℝ)⁻¹ := by
    have hneg : -(2 * Real.log (Fintype.card ι : ℝ)) / 2 = -Real.log (Fintype.card ι : ℝ) := by
      ring
    rw [hneg, Real.exp_neg, Real.exp_log hm_pos]
  rw [hexp] at hbound
  have hmul : 4 * (Fintype.card ι : ℝ) * (Fintype.card ι : ℝ)⁻¹ = 4 := by
    field_simp [hm_pos.ne']
  linarith

private lemma two_thirds_lt_log_two : (2 / 3 : ℝ) < Real.log 2 := by
  have hexp : Real.exp (2 / 3 : ℝ) < 2 := by
    have h3 : Real.exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hsq : Real.exp 2 < 8 := by
      have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [h2]
      nlinarith [Real.exp_pos (1 : ℝ)]
    have hpow : (Real.exp (2 / 3 : ℝ)) ^ 3 < (2 : ℝ) ^ 3 := by
      have hmul : (Real.exp (2 / 3 : ℝ)) ^ 3 = Real.exp 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [hmul]
      linarith
    exact lt_of_pow_lt_pow_left₀ 3 (by positivity) hpow
  exact (Real.lt_log_iff_exp_lt zero_lt_two).mpr hexp

/-- Logarithmic upper bound on the expected maximum of `m ≥ 2` squared standard Gaussians with
arbitrary dependence structure: `∫ ω, max_i G_i(ω)^2 ∂μ ≤ 8 * Real.log (Fintype.card ι)`. -/
theorem integral_sup'_sq_le_mul_log [Fintype ι] [Nonempty ι] {G : ι → Ω → ℝ}
    (hG : ∀ i, HasLaw (G i) (gaussianReal 0 1) μ) (hcard : 2 ≤ Fintype.card ι) :
    ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ G i ω ^ 2) ∂μ ≤
      8 * Real.log (Fintype.card ι : ℝ) := by
  have hm_ge : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hlog : (2 / 3 : ℝ) < Real.log (Fintype.card ι : ℝ) :=
    lt_of_lt_of_le two_thirds_lt_log_two (Real.log_le_log zero_lt_two hm_ge)
  have h4 : (4 : ℝ) ≤ 6 * Real.log (Fintype.card ι : ℝ) := by linarith
  linarith [integral_sup'_sq_le_two_log_add_four hG hcard]

end MaxSquaredGaussians

end Papers.arxiv_1803_03606
