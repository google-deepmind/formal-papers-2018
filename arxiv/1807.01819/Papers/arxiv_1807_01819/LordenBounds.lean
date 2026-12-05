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
import TauCeti.Probability.Renewal.LocalBound

/-!
# Truncation, Stochastic Dominance, and Lorden's Renewal Inequality

This module formalizes the truncation `(3.14)` (`solutions.tex:233-238`) and exact Lorden renewal
inequality `(3.15)` (`solutions.tex:240-243`) used in the proof of Theorem 4(1) in Joe Klobusicky
(published as Joseph Klobusicky in `v3`), *"Renewal-scaled solutions of the Kolmogorov forward
equation for residual times"* (`arXiv:1807.01819v3`).
-/

public section

open MeasureTheory Set Filter Topology TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_1807_01819

/-! ## Section 1: Truncation `(3.14)` and Stochastic Dominance -/

/-- The truncated holding-time measure `P̃_M` on `[0, M]` (`solutions.tex:233-236`, Eq. `(3.14)`):
`P̃_M(B) = P(B ∩ [0, M]) / P([0, M])`. -/
noncomputable def truncatedMeasure (P : Measure ℝ≥0) (M : ℝ≥0) : Measure ℝ≥0 :=
  (P (Iic M))⁻¹ • P.restrict (Iic M)

theorem truncatedMeasure_def (P : Measure ℝ≥0) (M : ℝ≥0) :
    truncatedMeasure P M = (P (Iic M))⁻¹ • P.restrict (Iic M) := by rfl

theorem isProbabilityMeasure_truncatedMeasure {P : Measure ℝ≥0} [IsProbabilityMeasure P]
    {M : ℝ≥0} (hM : 0 < P (Iic M)) : IsProbabilityMeasure (truncatedMeasure P M) :=
  ⟨by
    rw [truncatedMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, ENNReal.inv_mul_cancel hM.ne' (measure_ne_top P _)]⟩

theorem measure_Iic_le_truncatedMeasure {P : Measure ℝ≥0} [IsProbabilityMeasure P]
    {M : ℝ≥0} (hM : 0 < P (Iic M)) (x : ℝ≥0) :
    P (Iic x) ≤ truncatedMeasure P M (Iic x) := by
  rw [truncatedMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Iic]
  rcases le_total x M with hxM | hMx
  · rw [inter_eq_left.mpr (Iic_subset_Iic.mpr hxM)]
    have h1 : (1 : ℝ≥0∞) ≤ (P (Iic M))⁻¹ := by rw [ENNReal.one_le_inv]; exact prob_le_one
    simpa using mul_le_mul_of_nonneg_right h1 zero_le
  · rw [inter_eq_right.mpr (Iic_subset_Iic.mpr hMx),
      ENNReal.inv_mul_cancel hM.ne' (measure_ne_top P _)]
    exact prob_le_one

private lemma measure_le_of_isLowerSet {P Q : Measure ℝ≥0}
    (hIic : ∀ x : ℝ≥0, P (Iic x) ≤ Q (Iic x)) (huniv : P univ ≤ Q univ)
    {s : Set ℝ≥0} (hlow : ∀ ⦃x y : ℝ≥0⦄, y ∈ s → x ≤ y → x ∈ s) :
    P s ≤ Q s := by
  by_cases hemp : s = ∅
  · simp [hemp]
  have hne : s.Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
  by_cases hbdd : BddAbove s
  · set a : ℝ≥0 := sSup s
    by_cases ha : a ∈ s
    · have hs : s = Iic a :=
        Set.Subset.antisymm (fun _ hx ↦ le_csSup hbdd hx) (fun _ hx ↦ hlow ha hx)
      rw [hs]; exact hIic a
    · have hs : s = Iio a := by
        refine Set.Subset.antisymm (fun x hx ↦ lt_of_le_of_ne (le_csSup hbdd hx) ?_) ?_
        · intro hxa; exact ha (NNReal.coe_injective hxa ▸ hx)
        · intro x hx
          obtain ⟨y, hy, hxy⟩ := (lt_csSup_iff hbdd hne).mp hx
          exact hlow hy hxy.le
      rw [hs]
      rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ a) with ha0 | ha_pos
      · rw [← ha0]; simp
      · have hUnion : (⋃ n : ℕ, Iic (a - a / (n + 2 : ℝ≥0))) = Iio a := by
          ext x; simp only [mem_iUnion, mem_Iic, mem_Iio]
          refine ⟨fun ⟨_, hn⟩ ↦ lt_of_le_of_lt hn (tsub_lt_self ha_pos (div_pos ha_pos
            (by positivity))), fun hx ↦ ?_⟩
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (tsub_pos_of_lt hx) ha_pos)
          refine ⟨n, le_tsub_of_add_le_right ?_⟩
          have h1 : a / (n + 2 : ℝ≥0) ≤ a / (n + 1 : ℝ≥0) :=
            div_le_div_of_nonneg_left zero_le (by positivity) (by norm_cast; omega)
          have h2 : a / (n + 1 : ℝ≥0) < a - x := by
            rw [div_lt_iff₀ (by positivity)]
            have hmul := (lt_div_iff₀ ha_pos).mp hn
            rw [one_div, inv_mul_lt_iff₀ (by positivity), mul_comm] at hmul; exact hmul
          calc x + a / (n + 2 : ℝ≥0) ≤ x + (a - x) := add_le_add le_rfl (h1.trans h2.le)
            _ = a := add_tsub_cancel_of_le hx.le
        have hmono : Monotone (fun n : ℕ ↦ Iic (a - a / (n + 2 : ℝ≥0))) := fun _ _ hmn ↦
          Iic_subset_Iic.mpr (tsub_le_tsub_left
            (div_le_div_of_nonneg_left zero_le (by positivity)
              (add_le_add (Nat.cast_le.mpr hmn) le_rfl)) a)
        rw [← hUnion]
        exact le_of_tendsto_of_tendsto (tendsto_measure_iUnion_atTop (μ := P) hmono)
          (tendsto_measure_iUnion_atTop (μ := Q) hmono) (Eventually.of_forall fun _ ↦ hIic _)
  · have hs : s = univ := by
      ext x; simp only [mem_univ, iff_true]
      by_contra hx
      exact hbdd ⟨x, fun _ hy ↦ le_of_not_ge fun hxy ↦ hx (hlow hy hxy)⟩
    rw [hs]; exact huniv

private lemma lintegral_le_of_antitone_of_measure_Iic_le {P Q : Measure ℝ≥0}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hIic : ∀ x : ℝ≥0, P (Iic x) ≤ Q (Iic x)) {f : ℝ≥0 → ℝ} (hf_anti : Antitone f) :
    ∫⁻ x : ℝ≥0, ENNReal.ofReal (f x) ∂P ≤ ∫⁻ x : ℝ≥0, ENNReal.ofReal (f x) ∂Q := by
  have hlayer : ∀ (μ : Measure ℝ≥0) [IsProbabilityMeasure μ],
      ∫⁻ x : ℝ≥0, ENNReal.ofReal (f x) ∂μ = ∫⁻ r in Ioi (0 : ℝ), μ {x : ℝ≥0 | r < f x} := by
    intro μ _
    have hpt : ∀ x : ℝ≥0, ENNReal.ofReal (f x) =
        ∫⁻ r in Ioi (0 : ℝ), (Iio (f x)).indicator (fun _ ↦ (1 : ℝ≥0∞)) r := fun x ↦ by
      rw [lintegral_indicator measurableSet_Iio, setLIntegral_one,
        Measure.restrict_apply measurableSet_Iio,
        show Iio (f x) ∩ Ioi (0 : ℝ) = Ioo 0 (f x) by ext r; simp [and_comm],
        Real.volume_Ioo, sub_zero]
    simp_rw [hpt]
    have hmeas : Measurable (fun p : ℝ≥0 × ℝ ↦
        (Iio (f p.1)).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2) := by
      have hEq : (fun p : ℝ≥0 × ℝ ↦ (Iio (f p.1)).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2) =
          {p : ℝ≥0 × ℝ | p.2 < f p.1}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext ⟨x, r⟩; by_cases h : r < f x <;> simp [h]
      rw [hEq]
      exact measurable_const.indicator
        (measurableSet_lt measurable_snd (hf_anti.measurable.comp measurable_fst))
    rw [lintegral_lintegral_swap hmeas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    have hEq : (fun x : ℝ≥0 ↦ (Iio (f x)).indicator (fun _ ↦ (1 : ℝ≥0∞)) r) =
        {x : ℝ≥0 | r < f x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext x; by_cases h : r < f x <;> simp [h]
    rw [hEq, lintegral_indicator (measurableSet_lt measurable_const hf_anti.measurable),
      setLIntegral_one]
  rw [hlayer P, hlayer Q]
  have hQ_anti : Antitone (fun r : ℝ ↦ Q {x : ℝ≥0 | r < f x}) := fun _ _ hab ↦
    measure_mono fun _ hx ↦ lt_of_le_of_lt hab hx
  refine setLIntegral_mono_ae hQ_anti.measurable.aemeasurable ?_
  filter_upwards with r _
  exact measure_le_of_isLowerSet hIic (by simp) fun _ _ hy hxy ↦ lt_of_lt_of_le hy (hf_anti hxy)

private lemma conv_Iic_eq_lintegral (μ ν : Measure ℝ≥0) [SFinite ν] (t : ℝ≥0) :
    (μ ∗ ν) (Iic t) = ∫⁻ x : ℝ≥0, (Iic t).indicator (fun x ↦ ν (Iic (t - x))) x ∂μ := by
  rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Iic,
    Measure.prod_apply (measurableSet_Iic.preimage measurable_add)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ≤ t
  · have hsec : Prod.mk x ⁻¹' ((fun p : ℝ≥0 × ℝ≥0 ↦ p.1 + p.2) ⁻¹' Iic t) = Iic (t - x) := by
      ext y; simp [le_tsub_iff_left hx]
    simp [hx, hsec]
  · have hsec : Prod.mk x ⁻¹' ((fun p : ℝ≥0 × ℝ≥0 ↦ p.1 + p.2) ⁻¹' Iic t) = ∅ := by
      ext y; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (lt_of_not_ge hx) le_self_add
    simp [hx, hsec]

private lemma conv_Iic_mono {P₁ P₂ Q₁ Q₂ : Measure ℝ≥0}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (h1 : ∀ x, P₁ (Iic x) ≤ Q₁ (Iic x)) (h2 : ∀ x, P₂ (Iic x) ≤ Q₂ (Iic x)) (t : ℝ≥0) :
    (P₁ ∗ P₂) (Iic t) ≤ (Q₁ ∗ Q₂) (Iic t) := by
  have hstep1 : (P₁ ∗ P₂) (Iic t) ≤ (P₁ ∗ Q₂) (Iic t) := by
    rw [conv_Iic_eq_lintegral, conv_Iic_eq_lintegral]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ≤ t <;> simp [hx, h2]
  refine hstep1.trans ?_
  rw [conv_Iic_eq_lintegral, conv_Iic_eq_lintegral]
  let f : ℝ≥0 → ℝ := fun x ↦ if x ≤ t then Q₂.real (Iic (t - x)) else 0
  have hf_eq : ∀ x : ℝ≥0,
      (Iic t).indicator (fun x ↦ Q₂ (Iic (t - x))) x = ENNReal.ofReal (f x) := fun x ↦ by
    by_cases hx : x ≤ t
    · simp [f, hx, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top Q₂ _)]
    · simp [f, hx]
  have hf_anti : Antitone f := fun x y hxy ↦ by
    dsimp [f]
    split_ifs with hy hx hx
    · exact measureReal_mono (Iic_subset_Iic.mpr (tsub_le_tsub_left hxy t)) (measure_ne_top Q₂ _)
    · exact (hx (hxy.trans hy)).elim
    · exact measureReal_nonneg
    · exact le_rfl
  simp_rw [hf_eq]
  exact lintegral_le_of_antitone_of_measure_Iic_le h1 hf_anti

theorem convolutionPower_Iic_le_of_Iic_le {P Q : Measure ℝ≥0}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : ∀ x, P (Iic x) ≤ Q (Iic x)) (n : ℕ) (t : ℝ≥0) :
    P.convolutionPower n (Iic t) ≤ Q.convolutionPower n (Iic t) := by
  induction n generalizing t with
  | zero => simp [Measure.convolutionPower_zero]
  | succ n ih =>
    rw [Measure.convolutionPower_succ, Measure.convolutionPower_succ]
    exact conv_Iic_mono ih hPQ t

theorem renewalMeasure_Iic_le_of_Iic_le {P Q : Measure ℝ≥0}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : ∀ x, P (Iic x) ≤ Q (Iic x)) (t : ℝ≥0) :
    P.renewalMeasure (Iic t) ≤ Q.renewalMeasure (Iic t) := by
  rw [Measure.renewalMeasure_apply, Measure.renewalMeasure_apply]
  exact tsum_le_tsum fun n ↦ convolutionPower_Iic_le_of_Iic_le hPQ n t

/-- **Stochastic dominance under truncation `(3.14)`** (`solutions.tex:233-238`):
`A(τ) ≤ Ã(τ)` where `Ã` is the delayed renewal CDF with holding-time measure
`truncatedMeasure P M`. -/
theorem delayedRenewalCDF_le_truncated {P F₀ : Measure ℝ≥0}
    [IsProbabilityMeasure P] [IsProbabilityMeasure F₀]
    {M : ℝ≥0} (hM : 0 < P (Iic M)) (hQ0 : truncatedMeasure P M {0} < 1) (τ : ℝ) :
    delayedRenewalCDF P F₀ τ ≤ delayedRenewalCDF (truncatedMeasure P M) F₀ τ := by
  have : IsProbabilityMeasure (truncatedMeasure P M) := isProbabilityMeasure_truncatedMeasure hM
  by_cases hτ : 0 ≤ τ
  · rw [delayedRenewalCDF_of_nonneg P F₀ hτ,
      delayedRenewalCDF_of_nonneg (truncatedMeasure P M) F₀ hτ, measureReal_def, measureReal_def]
    refine ENNReal.toReal_mono (delayedRenewalMeasure_Iic_lt_top hQ0 τ.toNNReal).ne ?_
    rw [delayedRenewalMeasure_def, delayedRenewalMeasure_def,
      conv_Iic_eq_lintegral, conv_Iic_eq_lintegral]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ Iic τ.toNNReal
    · simp only [indicator_of_mem hx]
      exact renewalMeasure_Iic_le_of_Iic_le (measure_Iic_le_truncatedMeasure hM) _
    · simp [hx]
  · rw [delayedRenewalCDF_of_neg P F₀ (lt_of_not_ge hτ),
      delayedRenewalCDF_of_neg _ F₀ (lt_of_not_ge hτ)]

/-! ## Section 2: Exact Lorden's Renewal Inequality `(3.15)` -/

private lemma integrable_coe_of_integrable_sq {P : Measure ℝ≥0} [IsProbabilityMeasure P]
    (hInt2 : Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ 2) P) :
    Integrable (fun x : ℝ≥0 ↦ (x : ℝ)) P := by
  refine ((integrable_const (1 : ℝ)).add hInt2).mono'
    NNReal.continuous_coe.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg x.coe_nonneg]
  change (x : ℝ) ≤ 1 + (x : ℝ) ^ 2
  nlinarith [sq_nonneg ((x : ℝ) - 1)]

private lemma integral_coe_pos_of_singleton_zero_lt_one {P : Measure ℝ≥0} [IsProbabilityMeasure P]
    (hP0 : P {0} < 1) (hInt1 : Integrable (fun x : ℝ≥0 ↦ (x : ℝ)) P) :
    0 < ∫ x : ℝ≥0, (x : ℝ) ∂P := by
  have hIoi_pos : 0 < P (Ioi 0) := by
    rw [show (Ioi (0 : ℝ≥0)) = ({0} : Set ℝ≥0)ᶜ by ext x; simp [pos_iff_ne_zero],
      prob_compl_eq_one_sub (measurableSet_singleton 0)]
    exact tsub_pos_of_lt hP0
  have hpos_lint : 0 < ∫⁻ x : ℝ≥0, ENNReal.ofReal (x : ℝ) ∂P := by
    rw [lintegral_pos_iff_support (f := fun x : ℝ≥0 ↦ ENNReal.ofReal (x : ℝ))
      (ENNReal.measurable_ofReal.comp NNReal.continuous_coe.measurable),
      show Function.support (fun x : ℝ≥0 ↦ ENNReal.ofReal (x : ℝ)) = Ioi 0 by
        ext x; simp [pos_iff_ne_zero]]
    exact hIoi_pos
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x ↦ x.coe_nonneg)
    hInt1.aestronglyMeasurable]
  exact ENNReal.toReal_pos hpos_lint.ne' (by
    rw [← ofReal_integral_eq_lintegral_ofReal hInt1 (Eventually.of_forall fun x ↦ x.coe_nonneg)]
    exact ENNReal.ofReal_ne_top)

private lemma lintegral_mul_tail_gen (P : Measure ℝ≥0) [IsProbabilityMeasure P]
    (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) {y : ℝ} (hy : 0 ≤ y) :
    ∫⁻ u in Ioi y, φ u * P (Ioi u.toNNReal) =
      ∫⁻ z : ℝ≥0, (∫⁻ u in Ioo y (z : ℝ), φ u) ∂P := by
  have hpt : ∀ u ∈ Ioi y, φ u * P (Ioi u.toNNReal) =
      ∫⁻ z : ℝ≥0, φ u * {z : ℝ≥0 | u < (z : ℝ)}.indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂P := by
    intro u hu
    have hu_nn : 0 ≤ u := hy.trans hu.le
    have hset : Ioi u.toNNReal = {z : ℝ≥0 | u < (z : ℝ)} := by
      ext z; simp only [mem_Ioi, mem_ofPred_eq]
      exact ⟨fun h ↦ by rw [← Real.coe_toNNReal u hu_nn]; exact NNReal.coe_lt_coe.mpr h,
        fun h ↦ by rw [← Real.toNNReal_coe (r := z)]; exact (Real.toNNReal_lt_toNNReal_iff
          (lt_of_le_of_lt hu_nn h)).mpr h⟩
    have hm := measurableSet_lt (measurable_const (a := u)) NNReal.continuous_coe.measurable
    rw [lintegral_const_mul _ (measurable_const.indicator hm), lintegral_indicator hm,
      setLIntegral_one, hset]
  rw [setLIntegral_congr_fun measurableSet_Ioi hpt]
  have hmeas : Measurable (fun p : ℝ × ℝ≥0 ↦
      φ p.1 * {z : ℝ≥0 | p.1 < (z : ℝ)}.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2) := by
    have hEq : (fun p : ℝ × ℝ≥0 ↦
        {z : ℝ≥0 | p.1 < (z : ℝ)}.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2) =
        {p : ℝ × ℝ≥0 | p.1 < (p.2 : ℝ)}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext ⟨u, z⟩; by_cases h : u < (z : ℝ) <;> simp [h]
    refine (hφ.comp measurable_fst).mul ?_
    rw [hEq]
    exact measurable_const.indicator
      (measurableSet_lt measurable_fst (NNReal.continuous_coe.measurable.comp measurable_snd))
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  refine lintegral_congr fun z ↦ ?_
  have hEq : (fun u : ℝ ↦ φ u * {w : ℝ≥0 | u < (w : ℝ)}.indicator (fun _ ↦ (1 : ℝ≥0∞)) z) =
      (Iio (z : ℝ)).indicator φ := by ext u; by_cases h : u < (z : ℝ) <;> simp [h]
  rw [hEq, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    show Iio (z : ℝ) ∩ Ioi y = Ioo y (z : ℝ) by ext u; simp [and_comm]]

private lemma setLIntegral_Ioc_comp_sub (F : ℝ → ℝ≥0∞) (a b : ℝ) :
    ∫⁻ s in Ioc a b, F (s - a) = ∫⁻ u in Ioc (0 : ℝ) (b - a), F u := by
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
    ← lintegral_add_right_eq_self _ a]
  refine lintegral_congr fun u ↦ ?_
  by_cases hu : u ∈ Ioc (0 : ℝ) (b - a)
  · simp [hu, show u + a ∈ Ioc a b from ⟨by linarith [hu.1], by linarith [hu.2]⟩]
  · simp [hu, show u + a ∉ Ioc a b from fun h ↦ hu ⟨by linarith [h.1], by linarith [h.2]⟩]

private lemma setLIntegral_Ioi_comp_add (F : ℝ → ℝ≥0∞) (y : ℝ) :
    ∫⁻ u in Ioi (0 : ℝ), F (y + u) = ∫⁻ v in Ioi y, F v := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_add_right_eq_self (f := (Ioi y).indicator F) y]
  refine lintegral_congr fun u ↦ ?_
  by_cases hu : 0 < u
  · have hmem : y + u ∈ Ioi y := by simp [hu]
    rw [indicator_of_mem (mem_Ioi.mpr hu), add_comm u y, indicator_of_mem hmem]
  · have hnot : u + y ∉ Ioi y := by simp [hu]
    rw [indicator_of_notMem hu, indicator_of_notMem hnot]

private lemma lintegral_Ioc_renewalConv_enn (U : Measure ℝ≥0) (F : ℝ → ℝ≥0∞) (hF : Measurable F)
    {t : ℝ} (hUt : U (Iic t.toNNReal) < ∞) :
    ∫⁻ s in Ioc (0 : ℝ) t, (∫⁻ x in Iic s.toNNReal, F (s - (x : ℝ)) ∂U) =
      ∫⁻ x in Iic t.toNNReal, (∫⁻ w in Ioc (0 : ℝ) (t - (x : ℝ)), F w) ∂U := by
  have : IsFiniteMeasure (U.restrict (Iic t.toNNReal)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hUt⟩
  have hpt : ∀ s ∈ Ioc (0 : ℝ) t,
      ∫⁻ x in Iic s.toNNReal, F (s - (x : ℝ)) ∂U =
        ∫⁻ x in Iic t.toNNReal,
          {x : ℝ≥0 | (x : ℝ) ≤ s}.indicator (fun x ↦ F (s - (x : ℝ))) x ∂U := by
    intro s hs
    have hset : {x : ℝ≥0 | (x : ℝ) ≤ s} = Iic s.toNNReal := by
      ext x; simp only [mem_ofPred_eq, mem_Iic]
      exact ⟨fun h ↦ by rw [← Real.toNNReal_coe (r := x)]; exact Real.toNNReal_le_toNNReal h,
        fun h ↦ by rw [← Real.coe_toNNReal s hs.1.le]; exact NNReal.coe_le_coe.mpr h⟩
    rw [hset, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      inter_eq_left.mpr (Iic_subset_Iic.mpr (Real.toNNReal_le_toNNReal hs.2))]
  rw [setLIntegral_congr_fun measurableSet_Ioc hpt]
  have hmeas : Measurable (fun p : ℝ × ℝ≥0 ↦
      {x : ℝ≥0 | (x : ℝ) ≤ p.1}.indicator (fun x ↦ F (p.1 - (x : ℝ))) p.2) := by
    have hEq : (fun p : ℝ × ℝ≥0 ↦
        {x : ℝ≥0 | (x : ℝ) ≤ p.1}.indicator (fun x ↦ F (p.1 - (x : ℝ))) p.2) =
        {p : ℝ × ℝ≥0 | (p.2 : ℝ) ≤ p.1}.indicator (fun p ↦ F (p.1 - (p.2 : ℝ))) := by
      ext ⟨s, x⟩; by_cases h : (x : ℝ) ≤ s <;> simp [h]
    rw [hEq]
    exact (hF.comp (measurable_fst.sub
      (NNReal.continuous_coe.measurable.comp measurable_snd))).indicator
      (measurableSet_le (NNReal.continuous_coe.measurable.comp measurable_snd) measurable_fst)
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Iic fun x _ ↦ ?_
  have hEq : (fun s : ℝ ↦ {y : ℝ≥0 | (y : ℝ) ≤ s}.indicator (fun y ↦ F (s - (y : ℝ))) x) =
      (Ici (x : ℝ)).indicator (fun s ↦ F (s - (x : ℝ))) := by
    ext s; by_cases h : (x : ℝ) ≤ s <;> simp [h]
  rw [hEq, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
  have hinter : Ici (x : ℝ) ∩ Ioc (0 : ℝ) t =ᵐ[volume] Ioc (x : ℝ) t := by
    rcases eq_or_lt_of_le x.coe_nonneg with hx0 | hx_pos
    · rw [← hx0, inter_eq_right.mpr (fun _ (hy : _ ∈ Ioc (0 : ℝ) t) ↦ hy.1.le)]
    · have : Ici (x : ℝ) ∩ Ioc (0 : ℝ) t = Icc (x : ℝ) t := by
        ext s; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
        exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, lt_of_lt_of_le hx_pos h1, h2⟩⟩
      rw [this]; exact Ioc_ae_eq_Icc.symm
  rw [Measure.restrict_congr_set hinter, setLIntegral_Ioc_comp_sub]

private lemma bathtub_lower_bound {g : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hg_int : IntegrableOn g (Ioi (0 : ℝ)) volume)
    (hgu_int : IntegrableOn (fun u : ℝ ↦ u * g u) (Ioi (0 : ℝ)) volume)
    (hg_bounds : ∀ u > 0, 0 ≤ g u ∧ g u ≤ 1)
    (hg_sum : ∫ u in Ioi (0 : ℝ), g u = c) :
    c ^ 2 / 2 ≤ ∫ u in Ioi (0 : ℝ), u * g u := by
  let lhs : ℝ → ℝ := (Ioc 0 c).indicator (fun u ↦ u - c)
  have hlhs_int : IntegrableOn lhs (Ioi (0 : ℝ)) volume := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Ioi_self]
    exact (continuousOn_id.sub continuousOn_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hrhs_int : IntegrableOn (fun u : ℝ ↦ (u - c) * g u) (Ioi (0 : ℝ)) volume := by
    have hEq : (fun u : ℝ ↦ (u - c) * g u) = fun u ↦ u * g u - c * g u := by ext u; ring
    rw [hEq]; exact hgu_int.sub (hg_int.const_mul c)
  have hle : ∫ u in Ioi (0 : ℝ), lhs u ≤ ∫ u in Ioi (0 : ℝ), (u - c) * g u := by
    refine setIntegral_mono_on hlhs_int hrhs_int measurableSet_Ioi fun u hu ↦ ?_
    obtain ⟨h0, h1⟩ := hg_bounds u hu
    by_cases huc : u ≤ c
    · have hmem : u ∈ Ioc 0 c := ⟨hu, huc⟩
      simp only [lhs, indicator_of_mem hmem]; nlinarith
    · have hnot : u ∉ Ioc 0 c := fun h ↦ huc h.2
      simp only [lhs, indicator_of_notMem hnot]
      have hgt : c < u := lt_of_not_ge huc
      nlinarith
  have hlhs_val : ∫ u in Ioi (0 : ℝ), lhs u = -(c ^ 2 / 2) := by
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self,
      ← intervalIntegral.integral_of_le hc,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        intervalIntegrable_const, integral_id, intervalIntegral.integral_const]
    ring
  have hrhs_val : ∫ u in Ioi (0 : ℝ), (u - c) * g u = (∫ u in Ioi (0 : ℝ), u * g u) - c ^ 2 := by
    have hEq : (fun u : ℝ ↦ (u - c) * g u) = fun u ↦ u * g u - c * g u := by ext u; ring
    rw [hEq, integral_sub hgu_int (hg_int.const_mul c), integral_const_mul, hg_sum]; ring
  linarith

/-- **Lorden's renewal inequality** (`solutions.tex:240-243`, Lorden 1970):
For any probability measure `P` on `ℝ≥0` with `P {0} < 1` and finite second moment,
`U([0, τ]) ≤ τ / μ + m₂ / μ²` for all `τ ≥ 0`, where `μ = ∫ x dP` and `m₂ = ∫ x² dP`. -/
theorem lorden_renewalMeasure_le {P : Measure ℝ≥0} [IsProbabilityMeasure P]
    (hP0 : P {0} < 1) (hInt2 : Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ 2) P)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    P.renewalMeasure.real (Iic τ.toNNReal) ≤
      τ / (∫ x : ℝ≥0, (x : ℝ) ∂P) +
        (∫ x : ℝ≥0, (x : ℝ) ^ 2 ∂P) / (∫ x : ℝ≥0, (x : ℝ) ∂P) ^ 2 := by
  let U : Measure ℝ≥0 := P.renewalMeasure
  let μ : ℝ := ∫ x : ℝ≥0, (x : ℝ) ∂P
  let m₂ : ℝ := ∫ x : ℝ≥0, (x : ℝ) ^ 2 ∂P
  have hInt1 : Integrable (fun x : ℝ≥0 ↦ (x : ℝ)) P := integrable_coe_of_integrable_sq hInt2
  have hμ_pos : 0 < μ := integral_coe_pos_of_singleton_zero_lt_one hP0 hInt1
  have hm₂_nn : 0 ≤ m₂ := integral_nonneg fun x ↦ sq_nonneg (x : ℝ)
  have hU_fin : ∀ r : ℝ≥0, U (Iic r) < ∞ := fun r ↦ P.renewalMeasure_Iic_lt_top hP0 r
  have hF_meas : Measurable (fun u : ℝ ↦ P (Ioi u.toNNReal)) :=
    Antitone.measurable fun _ _ hab ↦
      measure_mono (Ioi_subset_Ioi (Real.toNNReal_le_toNNReal hab))
  have hU_subadd : ∀ a b : ℝ≥0, U.real (Iic (a + b)) ≤ U.real (Iic a) + U.real (Iic b) := by
    intro a b
    have h1 : U (Iic (a + b)) ≤ U (Iic a) + U (Iic b) := by
      calc U (Iic (a + b)) = 1 + P.renewalFunction (a + b) := P.renewalMeasure_Iic (a + b)
        _ ≤ 1 + (P.renewalFunction a + U (Iic b)) :=
            add_le_add le_rfl (P.renewalFunction_add_le a b)
        _ = (1 + P.renewalFunction a) + U (Iic b) := (add_assoc _ _ _).symm
        _ = U (Iic a) + U (Iic b) := by rw [← P.renewalMeasure_Iic a]
    rw [measureReal_def, measureReal_def, measureReal_def,
      ← ENNReal.toReal_add (hU_fin a).ne (hU_fin b).ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(hU_fin a).ne, (hU_fin b).ne⟩) h1
  have hTail0 : ∫⁻ u in Ioi (0 : ℝ), P (Ioi u.toNNReal) = ENNReal.ofReal μ := by
    have := lintegral_mul_tail_gen P (fun _ ↦ 1) measurable_const le_rfl
    simp only [one_mul, setLIntegral_one, Real.volume_Ioo, sub_zero] at this
    rw [this, ← ofReal_integral_eq_lintegral_ofReal hInt1
      (Eventually.of_forall fun z ↦ z.coe_nonneg)]
  let h : ℝ → ℝ := fun y ↦ (∫⁻ u in Ioi (max y 0), P (Ioi u.toNNReal)).toReal
  have h_nn : ∀ y : ℝ, 0 ≤ h y := fun _ ↦ ENNReal.toReal_nonneg
  have h_lt_top : ∀ y : ℝ, ∫⁻ u in Ioi (max y 0), P (Ioi u.toNNReal) < ∞ := fun y ↦
    (lintegral_mono_set (Ioi_subset_Ioi (le_max_right y 0))).trans_lt
      (hTail0 ▸ ENNReal.ofReal_lt_top)
  have h_ofReal : ∀ y ≥ 0, ∫⁻ u in Ioi y, P (Ioi u.toNNReal) = ENNReal.ofReal (h y) := fun y hy ↦ by
    dsimp [h]
    rw [max_eq_left hy, ENNReal.ofReal_toReal (by simpa [max_eq_left hy] using (h_lt_top y).ne)]
  have h_le_μ : ∀ y : ℝ, h y ≤ μ := fun y ↦ by
    have hle : ∫⁻ u in Ioi (max y 0), P (Ioi u.toNNReal) ≤ ENNReal.ofReal μ :=
      (lintegral_mono_set (Ioi_subset_Ioi (le_max_right y 0))).trans hTail0.le
    simpa [ENNReal.toReal_ofReal hμ_pos.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  have h_anti : Antitone h := fun a b hab ↦
    ENNReal.toReal_mono (h_lt_top a).ne
      (lintegral_mono_set (Ioi_subset_Ioi (max_le_max_right 0 hab)))
  have hIoc_eq : ∀ y ≥ 0, ∫⁻ u in Ioc 0 y, P (Ioi u.toNNReal) = ENNReal.ofReal (μ - h y) := by
    intro y hy
    have hdisj : Disjoint (Ioc (0 : ℝ) y) (Ioi y) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.not_ge h1.2
    have hadd : (∫⁻ u in Ioc (0 : ℝ) y, P (Ioi u.toNNReal)) + ENNReal.ofReal (h y) =
        ENNReal.ofReal μ := by
      rw [← h_ofReal y hy, ← lintegral_union measurableSet_Ioi hdisj,
        Ioc_union_Ioi_eq_Ioi hy, hTail0]
    have hfin : ∫⁻ u in Ioc (0 : ℝ) y, P (Ioi u.toNNReal) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans hadd.le)
    have hreal : (∫⁻ u in Ioc (0 : ℝ) y, P (Ioi u.toNNReal)).toReal = μ - h y := by
      have := congrArg ENNReal.toReal hadd
      rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (h_nn y),
        ENNReal.toReal_ofReal hμ_pos.le] at this; linarith
    rw [← hreal, ENNReal.ofReal_toReal hfin]
  let M : ℝ → ℝ := fun t ↦ (∫⁻ x in Iic t.toNNReal, ENNReal.ofReal (h (t - (x : ℝ))) ∂U).toReal
  have hM_nn : ∀ t : ℝ, 0 ≤ M t := fun _ ↦ ENNReal.toReal_nonneg
  have hM_ofReal : ∀ t : ℝ,
      ENNReal.ofReal (M t) =
        ∫⁻ x in Iic t.toNNReal, ENNReal.ofReal (h (t - (x : ℝ))) ∂U := fun t ↦ by
    have hfin : ∫⁻ x in Iic t.toNNReal, ENNReal.ofReal (h (t - (x : ℝ))) ∂U < ∞ :=
      calc ∫⁻ x in Iic t.toNNReal, ENNReal.ofReal (h (t - (x : ℝ))) ∂U
          ≤ ∫⁻ _ in Iic t.toNNReal, ENNReal.ofReal μ ∂U :=
            setLIntegral_mono_ae measurable_const.aemeasurable
              (Eventually.of_forall fun _ _ ↦ ENNReal.ofReal_le_ofReal (h_le_μ _))
        _ = ENNReal.ofReal μ * U (Iic t.toNNReal) := setLIntegral_const (Iic t.toNNReal) _
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hU_fin t.toNNReal)
    exact ENNReal.ofReal_toReal hfin.ne
  -- Step 2: `t = μ * U.real (Iic t.toNNReal) - M t` for all `t ≥ 0`.
  have hM_id : ∀ t ≥ 0, t = μ * U.real (Iic t.toNNReal) - M t := by
    intro t ht
    have hstep1 : ∀ s ∈ Ioc (0 : ℝ) t,
        (1 : ℝ≥0∞) = ∫⁻ x in Iic s.toNNReal, P (Ioi (s - (x : ℝ)).toNNReal) ∂U := fun s hs ↦ by
      have hcongr : ∫⁻ x in Iic s.toNNReal, P (Ioi (s - (x : ℝ)).toNNReal) ∂U =
          ∫⁻ x in Iic s.toNNReal, P (Ioi (s.toNNReal - x)) ∂U :=
        setLIntegral_congr_fun measurableSet_Iic fun x hx ↦ by
          have hx' : (x : ℝ) ≤ s := by
            rw [← Real.coe_toNNReal s hs.1.le]; exact NNReal.coe_le_coe.mpr hx
          rw [show (s - (x : ℝ)).toNNReal = s.toNNReal - x from NNReal.coe_injective (by
            rw [Real.coe_toNNReal _ (sub_nonneg.mpr hx'), NNReal.coe_sub hx,
              Real.coe_toNNReal s hs.1.le])]
      rw [hcongr, P.lintegral_tail_renewalMeasure hP0 s.toNNReal]
    have htonelli : ENNReal.ofReal t =
        ∫⁻ x in Iic t.toNNReal, ENNReal.ofReal (μ - h (t - (x : ℝ))) ∂U := by
      calc ENNReal.ofReal t = ∫⁻ _ in Ioc (0 : ℝ) t, (1 : ℝ≥0∞) := by
            rw [setLIntegral_one, Real.volume_Ioc, sub_zero]
        _ = ∫⁻ s in Ioc (0 : ℝ) t, (∫⁻ x in Iic s.toNNReal, P (Ioi (s - (x : ℝ)).toNNReal) ∂U) :=
            setLIntegral_congr_fun measurableSet_Ioc hstep1
        _ = ∫⁻ x in Iic t.toNNReal, (∫⁻ w in Ioc (0 : ℝ) (t - (x : ℝ)), P (Ioi w.toNNReal)) ∂U :=
            lintegral_Ioc_renewalConv_enn U (fun u ↦ P (Ioi u.toNNReal)) hF_meas (hU_fin t.toNNReal)
        _ = ∫⁻ x in Iic t.toNNReal, ENNReal.ofReal (μ - h (t - (x : ℝ))) ∂U :=
            setLIntegral_congr_fun measurableSet_Iic fun (x : ℝ≥0) (hx : x ≤ t.toNNReal) ↦
              hIoc_eq (t - (x : ℝ)) (sub_nonneg.mpr (by
                rw [← Real.coe_toNNReal t ht]; exact NNReal.coe_le_coe.mpr hx))
    have hsum_enn : ENNReal.ofReal (t + M t) = ENNReal.ofReal (μ * U.real (Iic t.toNNReal)) := by
      rw [ENNReal.ofReal_add ht (hM_nn t), htonelli, hM_ofReal t,
        ← lintegral_add_left (f := fun x : ℝ≥0 ↦ ENNReal.ofReal (μ - h (t - (x : ℝ))))
          (ENNReal.measurable_ofReal.comp (measurable_const.sub (h_anti.measurable.comp
            (measurable_const.sub NNReal.continuous_coe.measurable))))]
      have hcongr : ∀ x ∈ Iic t.toNNReal,
          ENNReal.ofReal (μ - h (t - (x : ℝ))) + ENNReal.ofReal (h (t - (x : ℝ))) =
            ENNReal.ofReal μ := fun x _ ↦ by
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr (h_le_μ _)) (h_nn _), sub_add_cancel]
      rw [setLIntegral_congr_fun measurableSet_Iic hcongr, setLIntegral_const,
        ENNReal.ofReal_mul hμ_pos.le, measureReal_def, ENNReal.ofReal_toReal (hU_fin t.toNNReal).ne]
    have hval := (ENNReal.ofReal_eq_ofReal_iff (add_nonneg ht (hM_nn t))
      (mul_nonneg hμ_pos.le measureReal_nonneg)).mp hsum_enn
    linarith
  -- Step 3: Subadditivity of `M` and `τ * M τ / 2 ≤ ∫ s in 0..τ, M s`.
  have hM_subadd : ∀ a ≥ 0, ∀ b ≥ 0, M (a + b) ≤ M a + M b := fun a ha b hb ↦ by
    have h1 := hM_id (a + b) (add_nonneg ha hb)
    have h2 := hM_id a ha
    have h3 := hM_id b hb
    have hU := hU_subadd a.toNNReal b.toNNReal
    rw [Real.toNNReal_add ha hb] at h1; nlinarith
  have hM_int_Ioc : IntervalIntegrable M volume 0 τ := by
    have hU_mono : MonotoneOn (fun s : ℝ ↦ μ * U.real (Iic s.toNNReal)) (uIcc 0 τ) :=
      fun _ _ _ _ hab ↦ mul_le_mul_of_nonneg_left
        (measureReal_mono (Iic_subset_Iic.mpr (Real.toNNReal_le_toNNReal hab)) (hU_fin _).ne)
        hμ_pos.le
    refine ((hU_mono.intervalIntegrable).sub
      (Continuous.intervalIntegrable continuous_id 0 τ)).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    rw [uIoc_of_le hτ] at hs
    change μ * U.real (Iic s.toNNReal) - s = M s
    linarith [hM_id s hs.1.le]
  have hM_sub_int : IntervalIntegrable (fun s : ℝ ↦ M (τ - s)) volume 0 τ := by
    have h1 := hM_int_Ioc.comp_sub_left τ; rw [sub_zero, sub_self] at h1; exact h1.symm
  have hStep3 : τ * M τ / 2 ≤ ∫ s in (0 : ℝ)..τ, M s := by
    have hle : ∫ _ in (0 : ℝ)..τ, M τ ≤ ∫ s in (0 : ℝ)..τ, (M s + M (τ - s)) := by
      refine intervalIntegral.integral_mono_on hτ intervalIntegrable_const
        (hM_int_Ioc.add hM_sub_int) fun s hs ↦ ?_
      simpa [add_sub_cancel] using hM_subadd s hs.1 (τ - s) (sub_nonneg.mpr hs.2)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_add hM_int_Ioc hM_sub_int,
      intervalIntegral.integral_comp_sub_left M τ, sub_self, sub_zero] at hle
    linarith
  -- Step 4: `g`, `∫ g = M τ`, and exact Tonelli cancellation identity.
  let g : ℝ → ℝ := fun u ↦ (∫⁻ x in Iic τ.toNNReal, P (Ioi (τ + u - (x : ℝ)).toNNReal) ∂U).toReal
  have : IsFiniteMeasure (U.restrict (Iic τ.toNNReal)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hU_fin τ.toNNReal⟩
  have hg_lt_top : ∀ u : ℝ, ∫⁻ x in Iic τ.toNNReal, P (Ioi (τ + u - (x : ℝ)).toNNReal) ∂U < ∞ :=
    fun _ ↦ (setLIntegral_mono_ae measurable_const.aemeasurable
      (Eventually.of_forall fun _ _ ↦ prob_le_one)).trans_lt
        (by rw [setLIntegral_one]; exact hU_fin τ.toNNReal)
  have hg_ofReal : ∀ u : ℝ,
      ENNReal.ofReal (g u) = ∫⁻ x in Iic τ.toNNReal, P (Ioi (τ + u - (x : ℝ)).toNNReal) ∂U :=
    fun u ↦ ENNReal.ofReal_toReal (hg_lt_top u).ne
  have hg_anti : Antitone g := fun _ _ hab ↦
    ENNReal.toReal_mono (hg_lt_top _).ne (setLIntegral_mono_ae
      (hF_meas.comp (measurable_const.sub NNReal.continuous_coe.measurable)).aemeasurable
      (Eventually.of_forall fun _ _ ↦ measure_mono (Ioi_subset_Ioi
        (Real.toNNReal_le_toNNReal (by linarith)))))
  have hg_bounds : ∀ u > 0, 0 ≤ g u ∧ g u ≤ 1 := fun u hu ↦ by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    have hle1 : ∫⁻ x in Iic τ.toNNReal, P (Ioi (τ + u - (x : ℝ)).toNNReal) ∂U ≤ 1 := by
      calc ∫⁻ x in Iic τ.toNNReal, P (Ioi (τ + u - (x : ℝ)).toNNReal) ∂U
          = ∫⁻ x in Iic τ.toNNReal, P (Ioi (τ.toNNReal + u.toNNReal - x)) ∂U :=
            setLIntegral_congr_fun measurableSet_Iic fun (x : ℝ≥0) (hx : x ≤ τ.toNNReal) ↦ by
              have hx' : (x : ℝ) ≤ τ := by
                rw [← Real.coe_toNNReal τ hτ]; exact NNReal.coe_le_coe.mpr hx
              rw [show (τ + u - (x : ℝ)).toNNReal = τ.toNNReal + u.toNNReal - x from
                NNReal.coe_injective (by
                  rw [Real.coe_toNNReal _ (by linarith), NNReal.coe_sub (hx.trans le_self_add),
                    NNReal.coe_add, Real.coe_toNNReal τ hτ, Real.coe_toNNReal u hu.le])]
        _ ≤ ∫⁻ x in Iic (τ.toNNReal + u.toNNReal), P (Ioi (τ.toNNReal + u.toNNReal - x)) ∂U :=
            lintegral_mono_set (Iic_subset_Iic.mpr le_self_add)
        _ = 1 := P.lintegral_tail_renewalMeasure hP0 _
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle1
  have hg_lint : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (g u) = ENNReal.ofReal (M τ) := by
    simp_rw [hg_ofReal]
    have hprod_meas : Measurable (fun p : ℝ × ℝ≥0 ↦ P (Ioi (τ + p.1 - (p.2 : ℝ)).toNNReal)) :=
      hF_meas.comp ((measurable_const.add measurable_fst).sub
        (NNReal.continuous_coe.measurable.comp measurable_snd))
    rw [lintegral_lintegral_swap hprod_meas.aemeasurable, hM_ofReal τ]
    refine setLIntegral_congr_fun measurableSet_Iic fun (x : ℝ≥0) (hx : x ≤ τ.toNNReal) ↦ ?_
    have hx_le : (x : ℝ) ≤ τ := by rw [← Real.coe_toNNReal τ hτ]; exact NNReal.coe_le_coe.mpr hx
    have hEq : (fun u : ℝ ↦ P (Ioi (τ + u - (x : ℝ)).toNNReal)) =
        fun u ↦ P (Ioi ((τ - (x : ℝ)) + u).toNNReal) := by ext u; congr 3; ring
    rw [hEq, setLIntegral_Ioi_comp_add (fun v ↦ P (Ioi v.toNNReal)),
      h_ofReal (τ - (x : ℝ)) (sub_nonneg.mpr hx_le)]
  have hg_int : IntegrableOn g (Ioi (0 : ℝ)) volume := by
    refine ⟨hg_anti.measurable.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg), hg_lint]
    exact ENNReal.ofReal_lt_top
  have hg_sum : ∫ u in Ioi (0 : ℝ), g u = M τ := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hg_int
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    rw [hg_lint] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Ioi fun u hu ↦
      (hg_bounds u hu).1) (hM_nn τ)).mp h1
  have hcancel : ∀ y ≥ 0,
      (∫⁻ w in Ioc (0 : ℝ) y, ENNReal.ofReal (h w)) +
        (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal u * P (Ioi (y + u).toNNReal)) =
      ENNReal.ofReal (m₂ / 2) := by
    intro y hy
    have hA : ∫⁻ w in Ioc (0 : ℝ) y, ENNReal.ofReal (h w) =
        ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (min y v) * P (Ioi v.toNNReal) := by
      have hpt : ∀ w ∈ Ioc (0 : ℝ) y, ENNReal.ofReal (h w) =
          ∫⁻ v in Ioi (0 : ℝ), (Ioi w).indicator (fun v ↦ P (Ioi v.toNNReal)) v := fun w hw ↦ by
        rw [← h_ofReal w hw.1.le, lintegral_indicator measurableSet_Ioi,
          Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi hw.1.le)]
      rw [setLIntegral_congr_fun measurableSet_Ioc hpt]
      have hmeas : Measurable (fun p : ℝ × ℝ ↦
          (Ioi p.1).indicator (fun v ↦ P (Ioi v.toNNReal)) p.2) := by
        have hEq : (fun p : ℝ × ℝ ↦ (Ioi p.1).indicator (fun v ↦ P (Ioi v.toNNReal)) p.2) =
            {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p ↦ P (Ioi p.2.toNNReal)) := by
          ext ⟨w, v⟩; by_cases h' : w < v <;> simp [h']
        rw [hEq]
        exact (hF_meas.comp measurable_snd).indicator
          (measurableSet_lt measurable_fst measurable_snd)
      rw [lintegral_lintegral_swap hmeas.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
      have hEq : (fun w : ℝ ↦ (Ioi w).indicator (fun z ↦ P (Ioi z.toNNReal)) v) =
          (Iio v).indicator (fun _ ↦ P (Ioi v.toNNReal)) := by
        ext w; by_cases h' : w < v <;> simp [h']
      rw [hEq, lintegral_indicator measurableSet_Iio, setLIntegral_const,
        Measure.restrict_apply measurableSet_Iio, mul_comm]
      congr 1
      refine le_antisymm ?_ ?_
      · calc volume (Iio v ∩ Ioc (0 : ℝ) y) ≤ volume (Icc (0 : ℝ) (min y v)) :=
              measure_mono fun _ ⟨hw1, hw2, hw3⟩ ↦ ⟨hw2.le, le_min hw3 hw1.le⟩
          _ = ENNReal.ofReal (min y v) := by rw [Real.volume_Icc, sub_zero]
      · calc ENNReal.ofReal (min y v) = volume (Ioo (0 : ℝ) (min y v)) := by
              rw [Real.volume_Ioo, sub_zero]
          _ ≤ volume (Iio v ∩ Ioc (0 : ℝ) y) :=
              measure_mono fun _ ⟨hw1, hw2⟩ ↦
                ⟨lt_of_lt_of_le hw2 (min_le_right y v), hw1, hw2.le.trans (min_le_left y v)⟩
    have hB : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal u * P (Ioi (y + u).toNNReal) =
        ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (max (v - y) 0) * P (Ioi v.toNNReal) := by
      have hrew : (fun u : ℝ ↦ ENNReal.ofReal u * P (Ioi (y + u).toNNReal)) =
          fun u ↦ ENNReal.ofReal ((y + u) - y) * P (Ioi (y + u).toNNReal) := by
        ext u; rw [add_sub_cancel_left]
      rw [hrew, setLIntegral_Ioi_comp_add (fun v ↦ ENNReal.ofReal (v - y) * P (Ioi v.toNNReal))]
      have hdisj : Disjoint (Ioc (0 : ℝ) y) (Ioi y) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.not_ge h1.2
      rw [← Ioc_union_Ioi_eq_Ioi hy, lintegral_union measurableSet_Ioi hdisj]
      have hzero : ∫⁻ v in Ioc (0 : ℝ) y, ENNReal.ofReal (max (v - y) 0) * P (Ioi v.toNNReal) =
          0 := by
        refine (setLIntegral_eq_zero_iff' measurableSet_Ioc ?_).mpr
          (Eventually.of_forall fun v hv ↦ by simp [max_eq_right (sub_nonpos.mpr hv.2)])
        exact ((ENNReal.measurable_ofReal.comp ((measurable_id.sub measurable_const).max
          measurable_const)).mul hF_meas).aemeasurable
      rw [hzero, zero_add]
      exact setLIntegral_congr_fun measurableSet_Ioi fun v hv ↦ by
        rw [max_eq_left (sub_nonneg.mpr (le_of_lt hv))]
    rw [hA, hB, ← lintegral_add_left
      (f := fun v : ℝ ↦ ENNReal.ofReal (min y v) * P (Ioi v.toNNReal))
      ((ENNReal.measurable_ofReal.comp (measurable_const.min measurable_id)).mul hF_meas)]
    have hsum_v : ∀ v ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (min y v) * P (Ioi v.toNNReal) +
          ENNReal.ofReal (max (v - y) 0) * P (Ioi v.toNNReal) =
        ENNReal.ofReal v * P (Ioi v.toNNReal) := fun v hv ↦ by
      rw [← add_mul, ← ENNReal.ofReal_add (le_min hy hv.le) (le_max_right _ _)]
      congr 2
      rcases le_total v y with hvy | hyv
      · rw [min_eq_right hvy, max_eq_right (sub_nonpos.mpr hvy), add_zero]
      · rw [min_eq_left hyv, max_eq_left (sub_nonneg.mpr hyv), add_sub_cancel]
    rw [setLIntegral_congr_fun measurableSet_Ioi hsum_v,
      lintegral_mul_tail_gen P ENNReal.ofReal ENNReal.measurable_ofReal le_rfl]
    have hinner_sq : ∀ z : ℝ≥0,
        ∫⁻ u in Ioo (0 : ℝ) (z : ℝ), ENNReal.ofReal u =
          ENNReal.ofReal ((z : ℝ) ^ 2 / 2) := fun z ↦ by
      have hint_u : IntegrableOn (fun u : ℝ ↦ u) (Ioc 0 (z : ℝ)) volume :=
        (continuous_id.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint_u
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv; exact hv.1.le),
        ← intervalIntegral.integral_of_le z.coe_nonneg, integral_id]
      congr 1; ring
    simp_rw [hinner_sq]
    rw [← ofReal_integral_eq_lintegral_ofReal (hInt2.div_const 2)
      (Eventually.of_forall fun z ↦ by positivity), integral_div]
  have hL_M : ∫⁻ s in Ioc (0 : ℝ) τ, ENNReal.ofReal (M s) =
      ∫⁻ x in Iic τ.toNNReal, (∫⁻ w in Ioc (0 : ℝ) (τ - (x : ℝ)), ENNReal.ofReal (h w)) ∂U := by
    simp_rw [hM_ofReal]
    exact lintegral_Ioc_renewalConv_enn U (fun w ↦ ENNReal.ofReal (h w))
      (ENNReal.measurable_ofReal.comp h_anti.measurable) (hU_fin τ.toNNReal)
  have hL_ug : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u * g u) =
      ∫⁻ x in Iic τ.toNNReal,
        (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal u * P (Ioi ((τ - (x : ℝ)) + u).toNNReal)) ∂U := by
    have hpt : ∀ u ∈ Ioi (0 : ℝ), ENNReal.ofReal (u * g u) =
        ∫⁻ x in Iic τ.toNNReal, ENNReal.ofReal u * P (Ioi ((τ - (x : ℝ)) + u).toNNReal) ∂U := by
      intro u hu
      rw [ENNReal.ofReal_mul hu.le, hg_ofReal u,
        ← lintegral_const_mul (f := fun x : ℝ≥0 ↦ P (Ioi (τ + u - (x : ℝ)).toNNReal)) _
          (hF_meas.comp (measurable_const.sub NNReal.continuous_coe.measurable))]
      exact setLIntegral_congr_fun measurableSet_Iic fun x _ ↦ by
        rw [show τ + u - (x : ℝ) = τ - (x : ℝ) + u by ring]
    rw [setLIntegral_congr_fun measurableSet_Ioi hpt]
    have hmeas : Measurable (fun p : ℝ × ℝ≥0 ↦
        ENNReal.ofReal p.1 * P (Ioi ((τ - (p.2 : ℝ)) + p.1).toNNReal)) :=
      (ENNReal.measurable_ofReal.comp measurable_fst).mul
        (hF_meas.comp ((measurable_const.sub
          (NNReal.continuous_coe.measurable.comp measurable_snd)).add measurable_fst))
    exact lintegral_lintegral_swap hmeas.aemeasurable
  have hL_tot : (∫⁻ s in Ioc (0 : ℝ) τ, ENNReal.ofReal (M s)) +
      (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u * g u)) =
      ENNReal.ofReal (m₂ / 2) * U (Iic τ.toNNReal) := by
    rw [hL_M, hL_ug]
    have hm1 : Measurable (fun x : ℝ≥0 ↦ ∫⁻ w in Ioc (0 : ℝ) (τ - (x : ℝ)), ENNReal.ofReal (h w)) :=
      Antitone.measurable fun _ _ hab ↦
        lintegral_mono_set (Ioc_subset_Ioc_right (sub_le_sub_left (NNReal.coe_le_coe.mpr hab) τ))
    rw [← lintegral_add_left hm1]
    have hcongr : ∀ x ∈ Iic τ.toNNReal,
        (∫⁻ w in Ioc (0 : ℝ) (τ - (x : ℝ)), ENNReal.ofReal (h w)) +
          (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal u * P (Ioi ((τ - (x : ℝ)) + u).toNNReal)) =
        ENNReal.ofReal (m₂ / 2) := fun (x : ℝ≥0) (hx : x ≤ τ.toNNReal) ↦
      hcancel (τ - (x : ℝ)) (sub_nonneg.mpr (by
        rw [← Real.coe_toNNReal τ hτ]; exact NNReal.coe_le_coe.mpr hx))
    rw [setLIntegral_congr_fun measurableSet_Iic hcongr, setLIntegral_const]
  have hgu_int : IntegrableOn (fun u : ℝ ↦ u * g u) (Ioi (0 : ℝ)) volume := by
    refine ⟨(measurable_id.mul hg_anti.measurable).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact mul_nonneg hu.le (hg_bounds u hu).1)]
    exact lt_of_le_of_lt le_add_self
      (hL_tot ▸ ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hU_fin τ.toNNReal))
  have hStep4 : (∫ s in (0 : ℝ)..τ, M s) + (∫ u in Ioi (0 : ℝ), u * g u) =
      (m₂ / 2) * U.real (Iic τ.toNNReal) := by
    have hI1_nn : 0 ≤ ∫ s in (0 : ℝ)..τ, M s := by
      rw [intervalIntegral.integral_of_le hτ]
      exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ hM_nn _
    have hI2_nn : 0 ≤ ∫ u in Ioi (0 : ℝ), u * g u :=
      setIntegral_nonneg measurableSet_Ioi fun u hu ↦ mul_nonneg hu.le (hg_bounds u hu).1
    have h1 : ∫⁻ s in Ioc (0 : ℝ) τ, ENNReal.ofReal (M s) =
        ENNReal.ofReal (∫ s in (0 : ℝ)..τ, M s) := by
      rw [intervalIntegral.integral_of_le hτ,
        ofReal_integral_eq_lintegral_ofReal hM_int_Ioc.1 (Eventually.of_forall fun _ ↦ hM_nn _)]
    have h2 : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u * g u) =
        ENNReal.ofReal (∫ u in Ioi (0 : ℝ), u * g u) :=
      (ofReal_integral_eq_lintegral_ofReal hgu_int (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact mul_nonneg hu.le (hg_bounds u hu).1)).symm
    have h3 : ENNReal.ofReal (m₂ / 2) * U (Iic τ.toNNReal) =
        ENNReal.ofReal ((m₂ / 2) * U.real (Iic τ.toNNReal)) := by
      rw [ENNReal.ofReal_mul (by positivity), measureReal_def,
        ENNReal.ofReal_toReal (hU_fin τ.toNNReal).ne]
    rw [h1, h2, ← ENNReal.ofReal_add hI1_nn hI2_nn, h3] at hL_tot
    exact (ENNReal.ofReal_eq_ofReal_iff (add_nonneg hI1_nn hI2_nn)
      (mul_nonneg (by positivity) measureReal_nonneg)).mp hL_tot
  -- Step 5 & 6: Bathtub lower bound and cancellation of `τ + M τ > 0`.
  have hStep5 : (M τ) ^ 2 / 2 ≤ ∫ u in Ioi (0 : ℝ), u * g u :=
    bathtub_lower_bound (hM_nn τ) hg_int hgu_int hg_bounds hg_sum
  have hU_ge_one : (1 : ℝ) ≤ U.real (Iic τ.toNNReal) := by
    rw [measureReal_def]
    have h1 : (1 : ℝ≥0∞) ≤ U (Iic τ.toNNReal) := by
      rw [P.renewalMeasure_Iic τ.toNNReal]; exact le_self_add
    simpa using ENNReal.toReal_mono (hU_fin τ.toNNReal).ne h1
  have hsum_eq : τ + M τ = μ * U.real (Iic τ.toNNReal) := by linarith [hM_id τ hτ]
  have hsum_pos : 0 < τ + M τ := by rw [hsum_eq]; nlinarith
  have hcomb : M τ * (τ + M τ) ≤ (m₂ / μ) * (τ + M τ) := by
    have h1 : M τ * (τ + M τ) ≤ m₂ * U.real (Iic τ.toNNReal) := by nlinarith
    have h2 : (m₂ / μ) * (τ + M τ) = m₂ * U.real (Iic τ.toNNReal) := by
      rw [hsum_eq]; field_simp [hμ_pos.ne']
    linarith
  have hM_le : M τ ≤ m₂ / μ := le_of_mul_le_mul_right hcomb hsum_pos
  have hU_eq : U.real (Iic τ.toNNReal) = τ / μ + M τ / μ := by
    field_simp [hμ_pos.ne']; linarith [hsum_eq]
  rw [hU_eq]
  have hdiv : M τ / μ ≤ m₂ / μ ^ 2 := by
    rw [div_le_iff₀ hμ_pos, show m₂ / μ ^ 2 * μ = m₂ / μ by field_simp [hμ_pos.ne']]
    exact hM_le
  linarith

/-- **Lorden's inequality for delayed renewal CDF `(3.15)`** (`solutions.tex:240-243`):
`A(τ) ≤ τ / μ + m₂ / μ² + 1`. -/
theorem lorden_delayedRenewalCDF_le {P F₀ : Measure ℝ≥0}
    [IsProbabilityMeasure P] [IsProbabilityMeasure F₀]
    (hP0 : P {0} < 1) (hInt2 : Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ 2) P)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    delayedRenewalCDF P F₀ τ ≤
      τ / (∫ x : ℝ≥0, (x : ℝ) ∂P) +
        (∫ x : ℝ≥0, (x : ℝ) ^ 2 ∂P) / (∫ x : ℝ≥0, (x : ℝ) ∂P) ^ 2 + 1 := by
  have h1 : delayedRenewalCDF P F₀ τ ≤ P.renewalMeasure.real (Iic τ.toNNReal) := by
    rw [delayedRenewalCDF_of_nonneg P F₀ hτ, measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (P.renewalMeasure_Iic_lt_top hP0 τ.toNNReal).ne
      (delayedRenewalMeasure_Iic_le_renewalMeasure_Iic P F₀ τ.toNNReal)
  linarith [lorden_renewalMeasure_le hP0 hInt2 hτ]


end Papers.arxiv_1807_01819
