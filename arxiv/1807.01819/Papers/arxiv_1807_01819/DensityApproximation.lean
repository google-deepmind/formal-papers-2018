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


public import Papers.arxiv_1807_01819.FellerContinuity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Weak Density of `ClassicalDensitySpace` in `ProbabilityMeasure ℝ≥0` (Remark 5)

This module formalizes Remark 5 (`solutions.tex:200-202`) of Joe Klobusicky (published as Joseph
Klobusicky in `v3`), *"Renewal-scaled solutions of the Kolmogorov forward equation for residual
times"* (`arXiv:1807.01819v3`): the classical density space `𝒞` (`ClassicalDensitySpace`) is
weakly dense in `ProbabilityMeasure ℝ≥0` (`exists_seq_classicalDensitySpace_tendsto`).
-/

public section

open MeasureTheory Set Filter Topology TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_1807_01819

/-! ## Section 1: Weak Density of `ClassicalDensitySpace` (Remark 5) -/

/-- Probability measure on `ℝ≥0` associated with a classical density `u ∈ ClassicalDensitySpace`. -/
noncomputable def classicalDensityProbMeasure {u : ℝ → ℝ} (hu : u ∈ ClassicalDensitySpace) :
    ProbabilityMeasure ℝ≥0 :=
  ⟨densityMeasure u, ⟨by
    obtain ⟨hu_diff, hu_int, hu_pos, hu_one, _⟩ := mem_ClassicalDensitySpace_iff.mp hu
    rw [densityMeasure_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hu_meas : AEStronglyMeasurable u (volume.restrict (Ici (0 : ℝ))) :=
      hu_diff.continuousOn.aestronglyMeasurable measurableSet_Ici
    have hu_nn : ∀ᵐ y ∂(volume.restrict (Ici (0 : ℝ))), 0 ≤ u y := by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
      exact (hu_pos y hy).le
    have hmap : ∫⁻ x : ℝ≥0, ENNReal.ofReal (u x) ∂nnvolume =
        ∫⁻ y in Ici (0 : ℝ), ENNReal.ofReal (u y) := by
      rw [← map_coe_nnvolume]
      exact (lintegral_map' (ENNReal.measurable_ofReal.comp_aemeasurable
        (map_coe_nnvolume ▸ hu_meas.aemeasurable))
        NNReal.continuous_coe.measurable.aemeasurable).symm
    rw [hmap, ← ofReal_integral_eq_lintegral_ofReal hu_int hu_nn, hu_one, ENNReal.ofReal_one]⟩⟩

@[simp]
theorem classicalDensityProbMeasure_toMeasure {u : ℝ → ℝ} (hu : u ∈ ClassicalDensitySpace) :
    ((classicalDensityProbMeasure hu : ProbabilityMeasure ℝ≥0) : Measure ℝ≥0) =
      densityMeasure u := by rfl

private lemma laplaceTransform_densityMeasure {u : ℝ → ℝ} (hu : u ∈ ClassicalDensitySpace)
    {q : ℝ} :
    laplaceTransform (densityMeasure u) q = ∫ y in Ici (0 : ℝ), Real.exp (-(q * y)) * u y := by
  obtain ⟨hu_diff, _, hu_pos, _, _⟩ := mem_ClassicalDensitySpace_iff.mp hu
  rw [laplaceTransform_apply, densityMeasure_def]
  have hu_meas_vol : AEStronglyMeasurable u (volume.restrict (Ici (0 : ℝ))) :=
    hu_diff.continuousOn.aestronglyMeasurable measurableSet_Ici
  have hu_meas_nn : AEMeasurable (fun x : ℝ≥0 ↦ u x) nnvolume :=
    (hu_diff.continuousOn.comp_continuous NNReal.continuous_coe
      fun x ↦ x.coe_nonneg).measurable.aemeasurable
  rw [integral_withDensity_ofReal hu_meas_nn
    (Eventually.of_forall fun x ↦ (hu_pos x x.coe_nonneg).le)]
  have hcomm : (fun x : ℝ≥0 ↦ u x • Real.exp (-(q * (x : ℝ)))) =
      fun x : ℝ≥0 ↦ Real.exp (-(q * (x : ℝ))) * u x := by ext x; rw [smul_eq_mul, mul_comm]
  rw [hcomm]
  have hf : AEStronglyMeasurable (fun y : ℝ ↦ Real.exp (-(q * y)) * u y)
      (volume.restrict (Ici (0 : ℝ))) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).aestronglyMeasurable.mul
      hu_meas_vol
  rw [← map_coe_nnvolume] at hf ⊢
  exact (integral_map NNReal.continuous_coe.measurable.aemeasurable hf).symm

private lemma abs_exp_neg_mul_sub_le {q x y : ℝ} (hq : 0 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-(q * y)) - Real.exp (-(q * x))| ≤ q * |y - x| := by
  have hord : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      Real.exp (-(q * a)) - Real.exp (-(q * b)) ≤ q * (b - a) := by
    intro a b ha hab
    have h1 : 1 - q * (b - a) ≤ Real.exp (-(q * (b - a))) := by
      linarith [Real.add_one_le_exp (-(q * (b - a)))]
    have h2 : Real.exp (-(q * a)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h3 : Real.exp (-(q * b)) = Real.exp (-(q * a)) * Real.exp (-(q * (b - a))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h3]
    have h4 : Real.exp (-(q * a)) * (1 - Real.exp (-(q * (b - a)))) ≤ 1 * (q * (b - a)) :=
      mul_le_mul h2 (by linarith)
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) zero_le_one
    linarith
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))),
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hord x y hx hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hord y x hy hyx

private noncomputable def erlangMix (x : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  let r : ℝ := ((k + 1 : ℕ) : ℝ) / x
  let ε : ℝ := 1 / ((k + 2 : ℕ) : ℝ)
  (1 - ε) * (r ^ (k + 1) / (k.factorial : ℝ) * (y ^ k * Real.exp (-(r * y)))) +
    ε * Real.exp (-(1 * y))

private lemma erlangMix_mem_ClassicalDensitySpace {x : ℝ} (hx : 0 < x) (k : ℕ) :
    erlangMix x k ∈ ClassicalDensitySpace := by
  let r : ℝ := ((k + 1 : ℕ) : ℝ) / x
  let ε : ℝ := 1 / ((k + 2 : ℕ) : ℝ)
  have hr : 0 < r := by positivity
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < 1 := by
    dsimp [ε]; rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < k + 2)
  have hi1 : IntegrableOn (fun y : ℝ ↦
      (1 - ε) * (r ^ (k + 1) / (k.factorial : ℝ) * (y ^ k * Real.exp (-(r * y)))))
      (Ioi 0) volume := ((integrableOn_pow_mul_exp_neg_mul_Ioi k hr).const_mul _).const_mul _
  have hi2 : IntegrableOn (fun y : ℝ ↦ ε * Real.exp (-(1 * y))) (Ioi 0) volume :=
    IntegrableOn.congr_fun ((integrableOn_pow_mul_exp_neg_mul_Ioi 0 zero_lt_one).const_mul ε)
      (fun _ _ ↦ by simp) measurableSet_Ioi
  rw [mem_ClassicalDensitySpace_iff]
  refine ⟨?_, (integrableOn_congr_set_ae Ioi_ae_eq_Ici).mp (hi1.add hi2), ?_, ?_, ?_⟩
  · unfold erlangMix
    exact (((contDiff_const.mul (contDiff_const.mul
      ((contDiff_id.pow k).mul (ContDiff.exp (contDiff_const.mul contDiff_id).neg)))).add
      (contDiff_const.mul (ContDiff.exp (contDiff_const.mul contDiff_id).neg)))).contDiffOn
  · intro y hy
    have h1 : 0 ≤ (1 - ε) * (r ^ (k + 1) / (k.factorial : ℝ) *
        (y ^ k * Real.exp (-(r * y)))) := by
      have : 0 ≤ 1 - ε := sub_nonneg.mpr hε_lt.le
      positivity
    exact add_pos_of_nonneg_of_pos h1 (mul_pos hε_pos (Real.exp_pos _))
  · rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm]
    change ∫ y in Ioi (0 : ℝ), ((1 - ε) * (r ^ (k + 1) / (k.factorial : ℝ) *
        (y ^ k * Real.exp (-(r * y)))) + ε * Real.exp (-(1 * y))) = 1
    rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_pow_mul_exp_neg_mul_Ioi k hr]
    have h2 : ∫ y in Ioi (0 : ℝ), Real.exp (-(1 * y)) = 1 := by
      simpa using integral_pow_mul_exp_neg_mul_Ioi 0 zero_lt_one
    rw [h2]
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hr.ne', hfac]
    ring
  · have hlim1 : Tendsto (fun y : ℝ ↦ y ^ k * Real.exp (-(r * y))) atTop (𝓝 0) := by
      have hcomp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
        (tendsto_id.const_mul_atTop hr)
      have hrew : (fun y : ℝ ↦ y ^ k * Real.exp (-(r * y))) =
          fun y ↦ (r ^ k)⁻¹ * ((r * y) ^ k * Real.exp (-(r * y))) := by
        ext y; rw [mul_pow]; field_simp [hr.ne']
      rw [hrew]; simpa using hcomp.const_mul (r ^ k)⁻¹
    have hlim2 : Tendsto (fun y : ℝ ↦ Real.exp (-(1 * y))) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).congr fun _ ↦ by simp
    have hsum := ((hlim1.const_mul (r ^ (k + 1) / (k.factorial : ℝ))).const_mul (1 - ε)).add
      (hlim2.const_mul ε)
    have hfun : (fun y : ℝ ↦ (1 - ε) * (r ^ (k + 1) / (k.factorial : ℝ) *
          (y ^ k * Real.exp (-(r * y)))) + ε * Real.exp (-(1 * y))) = erlangMix x k := by
      ext y; rfl
    rw [hfun] at hsum
    simpa using hsum

private lemma abs_laplace_erlangMix_sub_le {x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q) (k : ℕ) :
    |laplaceTransform (densityMeasure (erlangMix x k)) q - Real.exp (-(q * x))| ≤
      (q * x) ^ 2 / ((k + 1 : ℕ) : ℝ) + 2 / ((k + 2 : ℕ) : ℝ) := by
  let r : ℝ := ((k + 1 : ℕ) : ℝ) / x
  let ε : ℝ := 1 / ((k + 2 : ℕ) : ℝ)
  have hr : 0 < r := by positivity
  have hrq : 0 < r + q := by positivity
  have h1q : 0 < 1 + q := by linarith
  have hε_pos : 0 < ε := by positivity
  rw [laplaceTransform_densityMeasure (erlangMix_mem_ClassicalDensitySpace hx k),
    setIntegral_congr_set Ioi_ae_eq_Ici.symm]
  have hrew : (fun y : ℝ ↦ Real.exp (-(q * y)) * erlangMix x k y) =
      fun y ↦ (1 - ε) * (r ^ (k + 1) / (k.factorial : ℝ) * (y ^ k * Real.exp (-((r + q) * y)))) +
        ε * Real.exp (-((1 + q) * y)) := by
    ext y; simp only [erlangMix, r, ε, mul_add]
    have e1 : Real.exp (-(q * y)) * Real.exp (-(((k + 1 : ℕ) : ℝ) / x * y)) =
        Real.exp (-((((k + 1 : ℕ) : ℝ) / x + q) * y)) := by rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-(q * y)) * Real.exp (-(1 * y)) = Real.exp (-((1 + q) * y)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← e1, ← e2]; ring
  have hi1 : IntegrableOn (fun y : ℝ ↦ (1 - ε) * (r ^ (k + 1) / (k.factorial : ℝ) *
      (y ^ k * Real.exp (-((r + q) * y))))) (Ioi 0) volume :=
    ((integrableOn_pow_mul_exp_neg_mul_Ioi k hrq).const_mul _).const_mul _
  have hi2 : IntegrableOn (fun y : ℝ ↦ ε * Real.exp (-((1 + q) * y))) (Ioi 0) volume :=
    IntegrableOn.congr_fun ((integrableOn_pow_mul_exp_neg_mul_Ioi 0 h1q).const_mul ε)
      (fun _ _ ↦ by simp) measurableSet_Ioi
  rw [hrew, integral_add hi1 hi2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_pow_mul_exp_neg_mul_Ioi k hrq]
  have h2 : ∫ y in Ioi (0 : ℝ), Real.exp (-((1 + q) * y)) = (1 + q)⁻¹ := by
    simpa using integral_pow_mul_exp_neg_mul_Ioi 0 h1q
  rw [h2]
  set m : ℕ := k + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hratio : r ^ m / (k.factorial : ℝ) * ((k.factorial : ℝ) / (r + q) ^ m) =
      (1 + q * x / (m : ℝ))⁻¹ ^ m := by
    have h1 : r / (r + q) = (1 + q * x / (m : ℝ))⁻¹ := by
      dsimp [r, m]; field_simp [hx.ne', hm_pos.ne', hrq.ne']
    rw [div_mul_div_comm, mul_comm (r ^ m), mul_div_mul_left _ _ hfac, ← div_pow, h1]
  rw [hratio]
  set a : ℝ := q * x
  have ha : 0 ≤ a := mul_nonneg hq hx.le
  have hlow : Real.exp (-a) ≤ (1 + a / (m : ℝ))⁻¹ ^ m := by
    have h1 : (1 + a / (m : ℝ)) ^ m ≤ Real.exp a := by
      calc (1 + a / (m : ℝ)) ^ m ≤ (Real.exp (a / (m : ℝ))) ^ m :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (a / (m : ℝ))]) m
        _ = Real.exp a := by rw [← Real.exp_nat_mul]; congr 1; field_simp [hm_pos.ne']
    rw [inv_pow, Real.exp_neg]; exact inv_anti₀ (by positivity) h1
  have hhigh : (1 + a / (m : ℝ))⁻¹ ^ m ≤ Real.exp (-(m * a / (m + a))) := by
    have h1 : (1 + a / (m : ℝ))⁻¹ = 1 - a / ((m : ℝ) + a) := by
      field_simp [hm_pos.ne', (by positivity : (m : ℝ) + a ≠ 0)]; ring
    have h2 : 1 - a / ((m : ℝ) + a) ≤ Real.exp (-(a / ((m : ℝ) + a))) := by
      linarith [Real.add_one_le_exp (-(a / ((m : ℝ) + a)))]
    calc (1 + a / (m : ℝ))⁻¹ ^ m ≤ (Real.exp (-(a / ((m : ℝ) + a)))) ^ m :=
          pow_le_pow_left₀ (by positivity) (h1 ▸ h2) m
      _ = Real.exp (-((m : ℝ) * a / ((m : ℝ) + a))) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have hdiff_pow : |(1 + a / (m : ℝ))⁻¹ ^ m - Real.exp (-a)| ≤ a ^ 2 / (m : ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
    have hma_le : (m : ℝ) * a / ((m : ℝ) + a) ≤ a := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hlip : Real.exp (-((m : ℝ) * a / ((m : ℝ) + a))) - Real.exp (-a) ≤
        a - (m : ℝ) * a / ((m : ℝ) + a) := by
      have := abs_exp_neg_mul_sub_le zero_le_one (by positivity : 0 ≤ (m : ℝ) * a / ((m : ℝ) + a))
        ha
      simp only [one_mul] at this
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))),
        abs_of_nonneg (sub_nonneg.mpr hma_le)] at this
      exact this
    have halg : a - (m : ℝ) * a / ((m : ℝ) + a) = a ^ 2 / ((m : ℝ) + a) := by
      field_simp [(by positivity : (m : ℝ) + a ≠ 0)]; ring
    have hdiv_le : a ^ 2 / ((m : ℝ) + a) ≤ a ^ 2 / (m : ℝ) :=
      div_le_div_of_nonneg_left (sq_nonneg a) hm_pos (by linarith)
    linarith
  have hpow_le1 : (1 + a / (m : ℝ))⁻¹ ^ m ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith [div_nonneg ha hm_pos.le]))
  have hinv_le1 : (1 + q)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hdecomp : (1 - ε) * (1 + a / (m : ℝ))⁻¹ ^ m + ε * (1 + q)⁻¹ - Real.exp (-a) =
      ((1 + a / (m : ℝ))⁻¹ ^ m - Real.exp (-a)) +
        ε * ((1 + q)⁻¹ - (1 + a / (m : ℝ))⁻¹ ^ m) := by ring
  have hbd : |(1 + q)⁻¹ - (1 + a / (m : ℝ))⁻¹ ^ m| ≤ 2 := by
    rw [abs_le]
    have hp_nn : 0 ≤ (1 + a / (m : ℝ))⁻¹ ^ m := by positivity
    exact ⟨by linarith [inv_nonneg.mpr h1q.le], by linarith⟩
  rw [hdecomp]
  calc |((1 + a / (m : ℝ))⁻¹ ^ m - Real.exp (-a)) +
        ε * ((1 + q)⁻¹ - (1 + a / (m : ℝ))⁻¹ ^ m)|
      ≤ |(1 + a / (m : ℝ))⁻¹ ^ m - Real.exp (-a)| +
          |ε * ((1 + q)⁻¹ - (1 + a / (m : ℝ))⁻¹ ^ m)| := abs_add_le _ _
    _ ≤ a ^ 2 / (m : ℝ) + ε * 2 := by rw [abs_mul, abs_of_pos hε_pos]; nlinarith [hdiff_pow, hbd]
    _ = (q * x) ^ 2 / ((k + 1 : ℕ) : ℝ) + 2 / ((k + 2 : ℕ) : ℝ) := by dsimp [a, m, ε]; ring

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hrew : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hrew : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma tendsto_sum_finset_zero {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hrew : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma finset_convex_mem_ClassicalDensitySpace {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (u : ι → ℝ → ℝ)
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (hu : ∀ i ∈ s, u i ∈ ClassicalDensitySpace) :
    (fun y ↦ ∑ i ∈ s, w i * u i y) ∈ ClassicalDensitySpace := by
  rw [mem_ClassicalDensitySpace_iff]
  refine ⟨ContDiffOn.sum fun i hi ↦
      contDiffOn_const.mul (mem_ClassicalDensitySpace_iff.mp (hu i hi)).1,
    integrable_sum_finset s _ fun i hi ↦
      (mem_ClassicalDensitySpace_iff.mp (hu i hi)).2.1.const_mul (w i),
    fun x hx ↦ ?_, ?_, ?_⟩
  · have hex : ∃ i ∈ s, 0 < w i := by
      by_contra hall; push Not at hall
      have h0 : ∑ i ∈ s, w i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ le_antisymm (hall i hi) (hw_nn i hi)
      linarith
    obtain ⟨i₀, hi₀, hwi₀⟩ := hex
    exact lt_of_lt_of_le
      (mul_pos hwi₀ ((mem_ClassicalDensitySpace_iff.mp (hu i₀ hi₀)).2.2.1 x hx))
      (Finset.single_le_sum (fun i hi ↦ mul_nonneg (hw_nn i hi)
        ((mem_ClassicalDensitySpace_iff.mp (hu i hi)).2.2.1 x hx).le) hi₀)
  · rw [integral_sum_finset s _ fun i hi ↦
      (mem_ClassicalDensitySpace_iff.mp (hu i hi)).2.1.const_mul (w i)]
    calc ∑ i ∈ s, ∫ x in Ici (0 : ℝ), w i * u i x
        = ∑ i ∈ s, w i * ∫ x in Ici (0 : ℝ), u i x :=
          Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
      _ = ∑ i ∈ s, w i := Finset.sum_congr rfl fun i hi ↦ by
          rw [(mem_ClassicalDensitySpace_iff.mp (hu i hi)).2.2.2.1, mul_one]
      _ = 1 := hw_sum
  · exact tendsto_sum_finset_zero s _ fun i hi ↦ by
      simpa using (mem_ClassicalDensitySpace_iff.mp (hu i hi)).2.2.2.2.const_mul (w i)

/-- **Remark 5** (`solutions.tex:200-202`): The classical density space `𝒞`
(`ClassicalDensitySpace`) is sequentially weakly dense in `ProbabilityMeasure ℝ≥0`. -/
theorem exists_seq_classicalDensitySpace_tendsto (μ : ProbabilityMeasure ℝ≥0) :
    ∃ u : ℕ → ℝ → ℝ, ∃ hu : ∀ n, u n ∈ ClassicalDensitySpace,
      Tendsto (fun n ↦ classicalDensityProbMeasure (hu n)) atTop (𝓝 μ) := by
  let N : ℕ → ℕ := fun n ↦ n + 1
  let K : ℕ → ℕ := fun n ↦ (N n) ^ 3
  let idx : ∀ n : ℕ, ℝ≥0 → Option (Fin ((N n) ^ 2)) := fun n z ↦
    if h : Nat.floor ((z : ℝ) * (N n : ℝ)) < (N n) ^ 2 then
      some ⟨Nat.floor ((z : ℝ) * (N n : ℝ)), h⟩
    else none
  let E : ∀ n : ℕ, Option (Fin ((N n) ^ 2)) → Set ℝ≥0 := fun n o ↦ idx n ⁻¹' {o}
  let xPt : ∀ n : ℕ, Option (Fin ((N n) ^ 2)) → ℝ := fun n o ↦
    match o with
    | none => (N n : ℝ)
    | some k => ((k.1 + 1 : ℕ) : ℝ) / (N n : ℝ)
  let w : ∀ n : ℕ, Option (Fin ((N n) ^ 2)) → ℝ := fun n o ↦ (μ : Measure ℝ≥0).real (E n o)
  let u : ℕ → ℝ → ℝ := fun n y ↦
    ∑ o : Option (Fin ((N n) ^ 2)), w n o * erlangMix (xPt n o) (K n) y
  have hE_none : ∀ n, E n none = Ici (N n : ℝ≥0) := fun n ↦ by
    ext z; simp only [E, idx, mem_preimage, mem_singleton_iff, mem_Ici]
    have hN_pos : (0 : ℝ) < (N n : ℝ) := by dsimp [N]; positivity
    have hiff : (N n) ^ 2 ≤ Nat.floor ((z : ℝ) * (N n : ℝ)) ↔ (N n : ℝ≥0) ≤ z := by
      rw [Nat.le_floor_iff (by positivity), ← NNReal.coe_le_coe, NNReal.coe_natCast]
      push_cast; rw [sq]; exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    by_cases h : Nat.floor ((z : ℝ) * (N n : ℝ)) < (N n) ^ 2
    · simp [h, not_le.mp (hiff.not.mp (not_le.mpr h))]
    · simp [h, hiff.mp (not_lt.mp h)]
  have hE_some : ∀ n (k : Fin ((N n) ^ 2)),
      E n (some k) = Ico ((k.1 : ℝ≥0) / (N n : ℝ≥0)) (((k.1 + 1 : ℕ) : ℝ≥0) / (N n : ℝ≥0)) := by
    intro n k; ext z; simp only [E, idx, mem_preimage, mem_singleton_iff, mem_Ico]
    have hN_pos : (0 : ℝ) < (N n : ℝ) := by dsimp [N]; positivity
    have hiff : Nat.floor ((z : ℝ) * (N n : ℝ)) = k.1 ↔
        (k.1 : ℝ≥0) / (N n : ℝ≥0) ≤ z ∧ z < ((k.1 + 1 : ℕ) : ℝ≥0) / (N n : ℝ≥0) := by
      rw [Nat.floor_eq_iff (by positivity), ← NNReal.coe_le_coe, ← NNReal.coe_lt_coe,
        NNReal.coe_div, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast, NNReal.coe_natCast,
        div_le_iff₀ hN_pos, lt_div_iff₀ hN_pos]; push_cast; rfl
    by_cases h : Nat.floor ((z : ℝ) * (N n : ℝ)) < (N n) ^ 2
    · simp only [h, ↓reduceDIte, Option.some.injEq, Fin.ext_iff]; exact hiff
    · simp only [h, ↓reduceDIte, reduceCtorEq, false_iff]
      intro hmem; exact h (hiff.mpr hmem ▸ k.2)
  have hE_meas : ∀ n o, MeasurableSet (E n o) := fun n o ↦ by
    cases o with
    | none => rw [hE_none]; exact measurableSet_Ici
    | some k => rw [hE_some]; exact measurableSet_Ico
  have hE_disj : ∀ n, Pairwise fun a b ↦ Disjoint (E n a) (E n b) := fun n _ _ hab ↦
    (disjoint_singleton.mpr hab).preimage (idx n)
  have hE_union : ∀ n, (⋃ o : Option (Fin ((N n) ^ 2)), E n o) = univ := fun n ↦ by
    ext z; simp [E]
  have hw_sum : ∀ n, ∑ o : Option (Fin ((N n) ^ 2)), w n o = 1 := fun n ↦ by
    have h1 := measureReal_biUnion_finset (μ := (μ : Measure ℝ≥0))
      (s := (Finset.univ : Finset (Option (Fin ((N n) ^ 2))))) (f := E n)
      (fun _ _ _ _ hij ↦ hE_disj n hij) (fun o _ ↦ hE_meas n o)
    have h2 : (⋃ o ∈ (Finset.univ : Finset (Option (Fin ((N n) ^ 2)))), E n o) = univ := by
      simpa using hE_union n
    rw [h2, probReal_univ] at h1; exact h1.symm
  have hxPt_pos : ∀ n o, 0 < xPt n o := fun n o ↦ by cases o <;> dsimp [xPt, N] <;> positivity
  have hxPt_le : ∀ n o, xPt n o ≤ (N n : ℝ) := fun n o ↦ by
    cases o with
    | none => exact le_rfl
    | some k =>
      dsimp [xPt]; rw [div_le_iff₀ (by dsimp [N]; positivity)]
      exact_mod_cast (by simpa [sq] using k.2 : k.1 + 1 ≤ N n * N n)
  have hu : ∀ n, u n ∈ ClassicalDensitySpace := fun n ↦
    finset_convex_mem_ClassicalDensitySpace Finset.univ (w n)
      (fun o ↦ erlangMix (xPt n o) (K n))
      (fun _ _ ↦ measureReal_nonneg) (hw_sum n)
      (fun o _ ↦ erlangMix_mem_ClassicalDensitySpace (hxPt_pos n o) (K n))
  refine ⟨u, hu, tendsto_of_tendsto_laplaceTransform fun q hq ↦ ?_⟩
  have htail_lim : Tendsto (fun n : ℕ ↦ (μ : Measure ℝ≥0).real (Ici (N n : ℝ≥0))) atTop (𝓝 0) := by
    have hanti : Antitone (fun n : ℕ ↦ Ici (N n : ℝ≥0)) := fun _ _ hab ↦
      Ici_subset_Ici.mpr (Nat.cast_le.mpr (Nat.add_le_add_right hab 1))
    have hInter : ⋂ n : ℕ, Ici (N n : ℝ≥0) = ∅ := by
      ext z; simp only [mem_iInter, mem_Ici, mem_empty_iff_false, iff_false, not_forall, not_le]
      obtain ⟨k, hk⟩ := exists_nat_gt z
      exact ⟨k, lt_of_lt_of_le hk (Nat.cast_le.mpr (Nat.le_succ k))⟩
    have h1 : Tendsto (fun n : ℕ ↦ (μ : Measure ℝ≥0) (Ici (N n : ℝ≥0))) atTop (𝓝 0) := by
      rw [← measure_empty (μ := (μ : Measure ℝ≥0)), ← hInter]
      exact tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Ici.nullMeasurableSet) hanti
        ⟨0, measure_ne_top _ _⟩
    simpa [measureReal_def, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  have herr_lim : Tendsto (fun n : ℕ ↦
      (q ^ 2 + q + 2) / (N n : ℝ) + (μ : Measure ℝ≥0).real (Ici (N n : ℝ≥0))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (q ^ 2 + q + 2) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (q ^ 2 + q + 2)
    have h1 : Tendsto (fun n : ℕ ↦ (q ^ 2 + q + 2) / (N n : ℝ)) atTop (𝓝 0) :=
      h0.congr fun n ↦ by dsimp [N]; push_cast; ring
    simpa using h1.add htail_lim
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    herr_lim)
  rw [classicalDensityProbMeasure_toMeasure, Real.norm_eq_abs,
    laplaceTransform_densityMeasure (hu n)]
  have hlap_u : ∫ y in Ici (0 : ℝ), Real.exp (-(q * y)) * u n y =
      ∑ o : Option (Fin ((N n) ^ 2)),
        w n o * laplaceTransform (densityMeasure (erlangMix (xPt n o) (K n))) q := by
    have hrew : (fun y : ℝ ↦ Real.exp (-(q * y)) * u n y) =
        fun y : ℝ ↦ ∑ o : Option (Fin ((N n) ^ 2)),
          w n o * (Real.exp (-(q * y)) * erlangMix (xPt n o) (K n) y) := by
      ext y; dsimp [u]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hrew, integral_sum_finset Finset.univ]
    · exact Finset.sum_congr rfl fun o _ ↦ by
        rw [integral_const_mul, laplaceTransform_densityMeasure
          (erlangMix_mem_ClassicalDensitySpace (hxPt_pos n o) (K n))]
    · intro o _
      obtain ⟨_, hg_int, hg_pos, _, _⟩ := mem_ClassicalDensitySpace_iff.mp
        (erlangMix_mem_ClassicalDensitySpace (hxPt_pos n o) (K n))
      refine (hg_int.mono'
        ((Real.continuous_exp.comp
          (continuous_const.mul continuous_id).neg).aestronglyMeasurable.mul
          hg_int.aestronglyMeasurable) ?_).const_mul _
      filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
      have hy0 : 0 ≤ y := hy
      change ‖Real.exp (-(q * y)) * erlangMix (xPt n o) (K n) y‖ ≤ erlangMix (xPt n o) (K n) y
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (hg_pos y hy0)]
      exact mul_le_of_le_one_left (hg_pos y hy0).le (Real.exp_le_one_iff.mpr (by nlinarith))
  have hlap_μ : laplaceTransform (μ : Measure ℝ≥0) q =
      ∑ o : Option (Fin ((N n) ^ 2)),
        ∫ z in E n o, Real.exp (-(q * (z : ℝ))) ∂(μ : Measure ℝ≥0) := by
    rw [laplaceTransform_apply, ← setIntegral_univ, ← hE_union n]
    have h2 : (⋃ o : Option (Fin ((N n) ^ 2)), E n o) =
        ⋃ o ∈ (Finset.univ : Finset (Option (Fin ((N n) ^ 2)))), E n o := by simp
    rw [h2, integral_biUnion_finset Finset.univ (fun o _ ↦ hE_meas n o)
      (fun _ _ _ _ hij ↦ hE_disj n hij)
      fun _ _ ↦ (integrable_exp_neg_mul (μ : Measure ℝ≥0) hq.le).integrableOn]
  rw [hlap_u, hlap_μ, ← Finset.sum_sub_distrib]
  have hN_pos : (0 : ℝ) < (N n : ℝ) := by dsimp [N]; positivity
  have hterm : ∀ o : Option (Fin ((N n) ^ 2)),
      |w n o * laplaceTransform (densityMeasure (erlangMix (xPt n o) (K n))) q -
        ∫ z in E n o, Real.exp (-(q * (z : ℝ))) ∂(μ : Measure ℝ≥0)| ≤
        match o with
        | none => w n none
        | some k => w n (some k) * ((q ^ 2 + q + 2) / (N n : ℝ)) := by
    intro o
    have hconst : w n o * laplaceTransform (densityMeasure (erlangMix (xPt n o) (K n))) q =
        ∫ _ in E n o, laplaceTransform (densityMeasure (erlangMix (xPt n o) (K n))) q
          ∂(μ : Measure ℝ≥0) := by rw [setIntegral_const, smul_eq_mul]
    rw [hconst, ← integral_sub (integrableOn_const (measure_ne_top _ _))
      (integrable_exp_neg_mul (μ : Measure ℝ≥0) hq.le).integrableOn, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    cases o with
    | none =>
      calc ∫ z in E n none,
            ‖laplaceTransform (densityMeasure (erlangMix (xPt n none) (K n))) q -
              Real.exp (-(q * (z : ℝ)))‖ ∂(μ : Measure ℝ≥0)
          ≤ ∫ _ in E n none, (1 : ℝ) ∂(μ : Measure ℝ≥0) := by
            refine setIntegral_mono_on
              ((integrableOn_const (measure_ne_top _ _)).sub
                (integrable_exp_neg_mul (μ : Measure ℝ≥0) hq.le).integrableOn).norm
              (integrableOn_const (measure_ne_top _ _)) (hE_meas n none) fun z _ ↦ ?_
            have hprob : IsProbabilityMeasure (densityMeasure (erlangMix (xPt n none) (K n))) :=
              (classicalDensityProbMeasure
                (erlangMix_mem_ClassicalDensitySpace (hxPt_pos n none) (K n))).prop
            rw [Real.norm_eq_abs, abs_le]
            have h1 := laplaceTransform_nonneg (densityMeasure (erlangMix (xPt n none) (K n))) q
            have h2 : laplaceTransform (densityMeasure (erlangMix (xPt n none) (K n))) q ≤ 1 := by
              rw [laplaceTransform_apply]
              calc ∫ y : ℝ≥0, Real.exp (-(q * (y : ℝ)))
                      ∂densityMeasure (erlangMix (xPt n none) (K n))
                  ≤ ∫ _ : ℝ≥0, (1 : ℝ) ∂densityMeasure (erlangMix (xPt n none) (K n)) :=
                    integral_mono (integrable_exp_neg_mul _ hq.le) (integrable_const _)
                      fun y ↦ Real.exp_le_one_iff.mpr (by nlinarith [y.coe_nonneg])
                _ = 1 := by simp
            have h3 := (Real.exp_pos (-(q * (z : ℝ)))).le
            have h4 : Real.exp (-(q * (z : ℝ))) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [z.coe_nonneg])
            exact ⟨by linarith, by linarith⟩
        _ = w n none := by rw [setIntegral_const, smul_eq_mul, mul_one]
    | some k =>
      calc ∫ z in E n (some k),
            ‖laplaceTransform (densityMeasure (erlangMix (xPt n (some k)) (K n))) q -
              Real.exp (-(q * (z : ℝ)))‖ ∂(μ : Measure ℝ≥0)
          ≤ ∫ _ in E n (some k), ((q ^ 2 + q + 2) / (N n : ℝ)) ∂(μ : Measure ℝ≥0) := by
            refine setIntegral_mono_on
              ((integrableOn_const (measure_ne_top _ _)).sub
                (integrable_exp_neg_mul (μ : Measure ℝ≥0) hq.le).integrableOn).norm
              (integrableOn_const (measure_ne_top _ _)) (hE_meas n (some k)) fun z hz ↦ ?_
            rw [Real.norm_eq_abs]
            have htri := abs_add_le
              (laplaceTransform (densityMeasure (erlangMix (xPt n (some k)) (K n))) q -
                Real.exp (-(q * xPt n (some k))))
              (Real.exp (-(q * xPt n (some k))) - Real.exp (-(q * (z : ℝ))))
            rw [sub_add_sub_cancel] at htri
            have herl : |laplaceTransform (densityMeasure (erlangMix (xPt n (some k)) (K n))) q -
                Real.exp (-(q * xPt n (some k)))| ≤ (q ^ 2 + 2) / (N n : ℝ) := by
              refine (abs_laplace_erlangMix_sub_le (hxPt_pos n (some k)) hq.le (K n)).trans ?_
              have hqx : (q * xPt n (some k)) ^ 2 ≤ q ^ 2 * (N n : ℝ) ^ 2 := by
                rw [mul_pow]
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (hxPt_pos n (some k)).le (hxPt_le n (some k)) 2) (sq_nonneg q)
              have h1 : (q * xPt n (some k)) ^ 2 / ((K n + 1 : ℕ) : ℝ) ≤ q ^ 2 / (N n : ℝ) := by
                calc (q * xPt n (some k)) ^ 2 / ((K n + 1 : ℕ) : ℝ)
                    ≤ (q ^ 2 * (N n : ℝ) ^ 2) / (N n : ℝ) ^ 3 :=
                      div_le_div₀ (by positivity) hqx (by positivity)
                        (by dsimp [K]; push_cast; linarith)
                  _ = q ^ 2 / (N n : ℝ) := by field_simp [hN_pos.ne']
              have h2 : 2 / ((K n + 2 : ℕ) : ℝ) ≤ 2 / (N n : ℝ) := by
                refine div_le_div_of_nonneg_left two_pos.le hN_pos ?_
                have hle : N n ≤ (N n) ^ 3 := le_self_pow₀ (by dsimp [N]; omega) (by omega)
                exact_mod_cast (by dsimp [K]; omega : N n ≤ K n + 2)
              linarith [show (q ^ 2 + 2) / (N n : ℝ) = q ^ 2 / (N n : ℝ) + 2 / (N n : ℝ) by ring]
            have hlip : |Real.exp (-(q * xPt n (some k))) - Real.exp (-(q * (z : ℝ)))| ≤
                q / (N n : ℝ) := by
              rw [abs_sub_comm]
              refine (abs_exp_neg_mul_sub_le hq.le (hxPt_pos n (some k)).le z.coe_nonneg).trans ?_
              rw [hE_some] at hz
              have hlo : (k.1 : ℝ) / (N n : ℝ) ≤ (z : ℝ) := by
                have := NNReal.coe_le_coe.mpr hz.1; simpa using this
              have hhi : (z : ℝ) < ((k.1 + 1 : ℕ) : ℝ) / (N n : ℝ) := by
                have := NNReal.coe_lt_coe.mpr hz.2; simpa using this
              rw [show xPt n (some k) = ((k.1 + 1 : ℕ) : ℝ) / (N n : ℝ) from rfl, abs_sub_comm,
                abs_of_nonneg (sub_nonneg.mpr hhi.le),
                show q / (N n : ℝ) = q * (1 / (N n : ℝ)) by ring]
              refine mul_le_mul_of_nonneg_left ?_ hq.le
              rw [show ((k.1 + 1 : ℕ) : ℝ) / (N n : ℝ) = (k.1 : ℝ) / (N n : ℝ) + 1 / (N n : ℝ) by
                push_cast; field_simp [hN_pos.ne']]
              linarith
            linarith [show (q ^ 2 + 2) / (N n : ℝ) + q / (N n : ℝ) =
              (q ^ 2 + q + 2) / (N n : ℝ) by ring]
        _ = w n (some k) * ((q ^ 2 + q + 2) / (N n : ℝ)) := by rw [setIntegral_const, smul_eq_mul]
  calc |∑ o, (w n o * laplaceTransform (densityMeasure (erlangMix (xPt n o) (K n))) q -
          ∫ z in E n o, Real.exp (-(q * (z : ℝ))) ∂(μ : Measure ℝ≥0))|
      ≤ ∑ o, |w n o * laplaceTransform (densityMeasure (erlangMix (xPt n o) (K n))) q -
          ∫ z in E n o, Real.exp (-(q * (z : ℝ))) ∂(μ : Measure ℝ≥0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ o : Option (Fin ((N n) ^ 2)),
          match o with
          | none => w n none
          | some k => w n (some k) * ((q ^ 2 + q + 2) / (N n : ℝ)) :=
        Finset.sum_le_sum fun o _ ↦ hterm o
    _ = w n none + ∑ k : Fin ((N n) ^ 2), w n (some k) * ((q ^ 2 + q + 2) / (N n : ℝ)) := by
        rw [Fintype.sum_option]
    _ ≤ (μ : Measure ℝ≥0).real (Ici (N n : ℝ≥0)) +
          ∑ o : Option (Fin ((N n) ^ 2)), w n o * ((q ^ 2 + q + 2) / (N n : ℝ)) := by
        rw [Fintype.sum_option]
        have hnn : 0 ≤ w n none * ((q ^ 2 + q + 2) / (N n : ℝ)) :=
          mul_nonneg measureReal_nonneg (by positivity)
        have hwn : w n none = (μ : Measure ℝ≥0).real (Ici (N n : ℝ≥0)) := by simp [w, hE_none]
        linarith
    _ = (q ^ 2 + q + 2) / (N n : ℝ) + (μ : Measure ℝ≥0).real (Ici (N n : ℝ≥0)) := by
        rw [← Finset.sum_mul, hw_sum n, one_mul, add_comm]


end Papers.arxiv_1807_01819
