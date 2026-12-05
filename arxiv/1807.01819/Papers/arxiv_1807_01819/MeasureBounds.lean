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
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Order.Monotone
import TauCeti.Probability.Renewal.LocalBound

/-!
# Analytical Renewal Measure Bounds and Generalized Inverses

This module develops the delayed renewal measure and generalized inverse foundations used in
Sections 3.1–3.2 of Joe Klobusicky (published as Joseph Klobusicky in `v3`), *"Renewal-scaled
solutions of the Kolmogorov forward equation for residual times"* (`arXiv:1807.01819v3`,
`solutions.tex:159-230`):

1. **Delayed renewal measure `A` and CDF `A(τ)`**: local finiteness, monotonicity, right-continuity,
   Laplace transform `(3.12)` `Ā(q) = F̄₀(q) / (1 - P̄(q))`, and divergence `A(τ) → ∞`.
2. **Generalized inverse `f†` (`(3.9)`) and intrinsic time scale `τ(t) = A†(t)` (`(3.10)`)**:
   Galois inequalities, càdlàg right-continuity, agreement with the classical inverse on continuous
   strictly increasing functions, Menon–Niethammer–Pego Lemma 3.1 convergence at continuity points,
   the Tonelli Laplace identity `(3.5)` for general measures, and right-continuity of `F̄_t(q)` as
   `q → 0⁺`.
-/

public section

open MeasureTheory Set Filter Topology TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_1807_01819

/-! ## Section 1: Delayed Renewal Measure `A` and CDF `A(τ)` -/

theorem delayedRenewalMeasure_Iic_le_renewalMeasure_Iic (P F₀ : Measure ℝ≥0)
    [IsProbabilityMeasure P] [IsProbabilityMeasure F₀] (τ : ℝ≥0) :
    delayedRenewalMeasure P F₀ (Iic τ) ≤ P.renewalMeasure (Iic τ) := by
  rw [delayedRenewalMeasure_def, Measure.conv,
    Measure.map_apply measurable_add measurableSet_Iic]
  have hsub : (fun p : ℝ≥0 × ℝ≥0 ↦ p.1 + p.2) ⁻¹' Iic τ ⊆ univ ×ˢ Iic τ := by
    rintro ⟨x, y⟩ hxy
    exact ⟨mem_univ x, NNReal.coe_le_coe.mp (by
      have := NNReal.coe_le_coe.mpr hxy; dsimp only at *; push_cast at this
      linarith [NNReal.coe_nonneg x])⟩
  calc (F₀.prod P.renewalMeasure) ((fun p : ℝ≥0 × ℝ≥0 ↦ p.1 + p.2) ⁻¹' Iic τ)
      ≤ (F₀.prod P.renewalMeasure) (univ ×ˢ Iic τ) := measure_mono hsub
    _ = F₀ univ * P.renewalMeasure (Iic τ) := Measure.prod_prod univ (Iic τ)
    _ = P.renewalMeasure (Iic τ) := by simp

theorem delayedRenewalMeasure_Iic_lt_top {P F₀ : Measure ℝ≥0}
    [IsProbabilityMeasure P] [IsProbabilityMeasure F₀] (hP0 : P {0} < 1) (τ : ℝ≥0) :
    delayedRenewalMeasure P F₀ (Iic τ) < ∞ :=
  (delayedRenewalMeasure_Iic_le_renewalMeasure_Iic P F₀ τ).trans_lt
    (P.renewalMeasure_Iic_lt_top hP0 τ)

theorem isLocallyFiniteMeasure_delayedRenewalMeasure {P F₀ : Measure ℝ≥0}
    [IsProbabilityMeasure P] [IsProbabilityMeasure F₀] (hP0 : P {0} < 1) :
    IsLocallyFiniteMeasure (delayedRenewalMeasure P F₀) :=
  ⟨fun x ↦ ⟨Iic (x + 1), Iic_mem_nhds (lt_add_one x),
    delayedRenewalMeasure_Iic_lt_top hP0 (x + 1)⟩⟩

theorem delayedRenewalCDF_nonneg (P F₀ : Measure ℝ≥0) (τ : ℝ) :
    0 ≤ delayedRenewalCDF P F₀ τ := by
  rw [delayedRenewalCDF_def]
  split_ifs
  · exact measureReal_nonneg
  · exact le_rfl

theorem monotone_delayedRenewalCDF {P F₀ : Measure ℝ≥0}
    [IsProbabilityMeasure P] [IsProbabilityMeasure F₀] (hP0 : P {0} < 1) :
    Monotone (delayedRenewalCDF P F₀) := by
  intro a b hab
  by_cases hb : 0 ≤ b
  · by_cases ha : 0 ≤ a
    · rw [delayedRenewalCDF_of_nonneg P F₀ ha, delayedRenewalCDF_of_nonneg P F₀ hb]
      exact measureReal_mono (Iic_subset_Iic.mpr (Real.toNNReal_le_toNNReal hab))
        (delayedRenewalMeasure_Iic_lt_top hP0 b.toNNReal).ne
    · rw [delayedRenewalCDF_of_neg P F₀ (lt_of_not_ge ha)]
      exact delayedRenewalCDF_nonneg P F₀ b
  · rw [delayedRenewalCDF_of_neg P F₀ (lt_of_not_ge (fun ha ↦ hb (ha.trans hab))),
      delayedRenewalCDF_of_neg P F₀ (lt_of_not_ge hb)]

theorem continuousWithinAt_delayedRenewalCDF_Ici {P F₀ : Measure ℝ≥0}
    [IsProbabilityMeasure P] [IsProbabilityMeasure F₀] (hP0 : P {0} < 1) (τ : ℝ) :
    ContinuousWithinAt (delayedRenewalCDF P F₀) (Ici τ) τ := by
  by_cases hτ : 0 ≤ τ
  · let μ := delayedRenewalMeasure P F₀
    let x₀ : ℝ≥0 := τ.toNNReal
    let u : ℕ → ℝ≥0 := fun n ↦ x₀ + (1 : ℝ≥0) / (n + 1 : ℝ≥0)
    have hu_anti : Antitone (fun n ↦ Iic (u n)) := by
      intro m n hmn
      refine Iic_subset_Iic.mpr (add_le_add le_rfl ?_)
      have hpos : (0 : ℝ≥0) < (m + 1 : ℝ≥0) := by positivity
      exact div_le_div_of_nonneg_left zero_le_one hpos
        (add_le_add (Nat.cast_le.mpr hmn) le_rfl)
    have hInter : ⋂ n, Iic (u n) = Iic x₀ := by
      ext y
      simp only [mem_iInter, mem_Iic, u]
      refine ⟨fun hy ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_,
        fun hy n ↦ hy.trans le_self_add⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      exact (hy n).trans (add_le_add le_rfl hn.le)
    have hfin : μ (Iic (u 0)) ≠ ∞ := (delayedRenewalMeasure_Iic_lt_top hP0 (u 0)).ne
    have htend_enn : Tendsto (fun n ↦ μ (Iic (u n))) atTop (𝓝 (μ (Iic x₀))) := by
      rw [← hInter]
      exact tendsto_measure_iInter_atTop (fun n ↦ measurableSet_Iic.nullMeasurableSet)
        hu_anti ⟨0, hfin⟩
    have htend_real : Tendsto (fun n ↦ μ.real (Iic (u n))) atTop (𝓝 (μ.real (Iic x₀))) :=
      (ENNReal.tendsto_toReal (delayedRenewalMeasure_Iic_lt_top hP0 x₀).ne).comp htend_enn
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend_real ε hε
    have hδ_pos : (0 : ℝ) < (1 : ℝ) / (N + 1 : ℝ) := by positivity
    refine ⟨(1 : ℝ) / (N + 1 : ℝ), hδ_pos, fun s hs hdist ↦ ?_⟩
    have hτs : τ ≤ s := hs
    have hs0 : 0 ≤ s := hτ.trans hτs
    have hs_lt : s - τ < (1 : ℝ) / (N + 1 : ℝ) := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτs)] at hdist
      exact hdist
    have hs_le_uN : s.toNNReal ≤ u N := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs0]
      simp only [u, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast,
        Real.coe_toNNReal τ hτ, x₀]
      linarith
    have hle1 : μ.real (Iic x₀) ≤ μ.real (Iic s.toNNReal) :=
      measureReal_mono (Iic_subset_Iic.mpr (Real.toNNReal_le_toNNReal hτs))
        (delayedRenewalMeasure_Iic_lt_top hP0 s.toNNReal).ne
    have hle2 : μ.real (Iic s.toNNReal) ≤ μ.real (Iic (u N)) :=
      measureReal_mono (Iic_subset_Iic.mpr hs_le_uN)
        (delayedRenewalMeasure_Iic_lt_top hP0 (u N)).ne
    have hN_bound := hN N le_rfl
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hle1.trans hle2))] at hN_bound
    rw [delayedRenewalCDF_of_nonneg P F₀ hs0, delayedRenewalCDF_of_nonneg P F₀ hτ,
      Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle1)]
    linarith
  · have hEq : delayedRenewalCDF P F₀ =ᶠ[𝓝 τ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds (lt_of_not_ge hτ)] with s hs
      exact delayedRenewalCDF_of_neg P F₀ hs
    exact (continuousAt_const.congr hEq.symm).continuousWithinAt

theorem laplaceTransform_lt_one_of_singleton_zero_lt_one {P : Measure ℝ≥0}
    [IsProbabilityMeasure P] (hP0 : P {0} < 1) {q : ℝ} (hq : 0 < q) :
    laplaceTransform P q < 1 := by
  have hIoi_pos : 0 < P (Ioi 0) := by
    have hcompl : (Ioi (0 : ℝ≥0)) = ({0} : Set ℝ≥0)ᶜ := by
      ext x; simp [pos_iff_ne_zero]
    rw [hcompl, prob_compl_eq_one_sub (measurableSet_singleton 0)]
    exact tsub_pos_of_lt hP0
  have hUnion : Ioi (0 : ℝ≥0) = ⋃ n : ℕ, Ioi ((1 : ℝ≥0) / (n + 1 : ℝ≥0)) := by
    ext x
    simp only [mem_Ioi, mem_iUnion]
    refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ lt_trans (by positivity) hn⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
    exact ⟨n, hn⟩
  have hex : ∃ n : ℕ, 0 < P (Ioi ((1 : ℝ≥0) / (n + 1 : ℝ≥0))) := by
    by_contra hall
    push Not at hall
    have h0 : P (Ioi 0) = 0 := by
      rw [hUnion]
      exact measure_iUnion_null fun n ↦ le_antisymm (hall n) zero_le
    exact hIoi_pos.ne' h0
  obtain ⟨n, hn_pos⟩ := hex
  let δ : ℝ≥0 := (1 : ℝ≥0) / (n + 1 : ℝ≥0)
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := by
    dsimp [δ]; positivity
  have hint_exp : Integrable (fun x : ℝ≥0 ↦ Real.exp (-(q * (x : ℝ)))) P :=
    integrable_exp_neg_mul P hq.le
  have hint_sub : Integrable (fun x : ℝ≥0 ↦ (1 : ℝ) - Real.exp (-(q * (x : ℝ)))) P :=
    (integrable_const (1 : ℝ)).sub hint_exp
  have hsub_eq : 1 - laplaceTransform P q = ∫ x : ℝ≥0, (1 - Real.exp (-(q * (x : ℝ)))) ∂P := by
    rw [laplaceTransform_apply, integral_sub (integrable_const (1 : ℝ)) hint_exp,
      integral_const, probReal_univ, one_smul]
  have hnonneg : ∀ x : ℝ≥0, 0 ≤ 1 - Real.exp (-(q * (x : ℝ))) :=
    fun x ↦ sub_nonneg.mpr (exp_neg_mul_le_one hq.le x)
  have hge_set : ∫ x in Ioi δ, (1 - Real.exp (-(q * (x : ℝ)))) ∂P ≤
      ∫ x : ℝ≥0, (1 - Real.exp (-(q * (x : ℝ)))) ∂P :=
    setIntegral_le_integral hint_sub (Eventually.of_forall hnonneg)
  have hconst_le : ∫ _ in Ioi δ, (1 - Real.exp (-(q * (δ : ℝ)))) ∂P ≤
      ∫ x in Ioi δ, (1 - Real.exp (-(q * (x : ℝ)))) ∂P := by
    refine setIntegral_mono_on (integrableOn_const (measure_ne_top P _))
      hint_sub.integrableOn measurableSet_Ioi fun x hx ↦ ?_
    have hle : Real.exp (-(q * (x : ℝ))) ≤ Real.exp (-(q * (δ : ℝ))) :=
      Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hx.le) hq.le))
    linarith
  have hpos_val : 0 < 1 - Real.exp (-(q * (δ : ℝ))) := by
    have : Real.exp (-(q * (δ : ℝ))) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  have hPδ_pos : 0 < P.real (Ioi δ) :=
    ENNReal.toReal_pos hn_pos.ne' (measure_ne_top P _)
  have hconst_pos : 0 < ∫ _ in Ioi δ, (1 - Real.exp (-(q * (δ : ℝ)))) ∂P := by
    rw [setIntegral_const, smul_eq_mul]
    exact mul_pos hPδ_pos hpos_val
  linarith

theorem laplaceTransform_convolutionPower (P : Measure ℝ≥0) [IsProbabilityMeasure P]
    (n : ℕ) (q : ℝ) :
    laplaceTransform (P.convolutionPower n) q = (laplaceTransform P q) ^ n := by
  induction n with
  | zero =>
    rw [Measure.convolutionPower_zero, laplaceTransform_dirac]
    simp
  | succ n ih =>
    rw [Measure.convolutionPower_succ, laplaceTransform_conv, ih, pow_succ]

private theorem lintegral_exp_neg_mul_renewalMeasure {P : Measure ℝ≥0}
    [IsProbabilityMeasure P] (hP0 : P {0} < 1) {q : ℝ} (hq : 0 < q) :
    ∫⁻ x : ℝ≥0, ENNReal.ofReal (Real.exp (-(q * (x : ℝ)))) ∂P.renewalMeasure =
      ENNReal.ofReal (1 - laplaceTransform P q)⁻¹ := by
  rw [Measure.renewalMeasure_def, lintegral_sum_measure]
  have hterm : ∀ n : ℕ,
      ∫⁻ x : ℝ≥0, ENNReal.ofReal (Real.exp (-(q * (x : ℝ)))) ∂(P.convolutionPower n) =
        ENNReal.ofReal ((laplaceTransform P q) ^ n) := by
    intro n
    have hint := integrable_exp_neg_mul (P.convolutionPower n) hq.le
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x ↦ (Real.exp_pos _).le)]
    rw [← laplaceTransform_apply, laplaceTransform_convolutionPower]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ pow_nonneg (laplaceTransform_nonneg P q) n)
    (summable_geometric_of_lt_one (laplaceTransform_nonneg P q)
      (laplaceTransform_lt_one_of_singleton_zero_lt_one hP0 hq)),
    tsum_geometric_of_lt_one (laplaceTransform_nonneg P q)
      (laplaceTransform_lt_one_of_singleton_zero_lt_one hP0 hq)]

theorem integrable_exp_neg_mul_delayedRenewalMeasure {P F₀ : Measure ℝ≥0}
    [IsProbabilityMeasure P] [IsProbabilityMeasure F₀] (hP0 : P {0} < 1) {q : ℝ} (hq : 0 < q) :
    Integrable (fun x : ℝ≥0 ↦ Real.exp (-(q * (x : ℝ)))) (delayedRenewalMeasure P F₀) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ≥0 ↦ Real.exp (-(q * (x : ℝ))))
      (delayedRenewalMeasure P F₀) := (continuous_exp_neg_mul q).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x ↦ (Real.exp_pos _).le)]
  rw [delayedRenewalMeasure_def, Measure.conv,
    lintegral_map (f := fun x : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(q * (x : ℝ)))))
      (ENNReal.measurable_ofReal.comp (continuous_exp_neg_mul q).measurable) measurable_add,
    lintegral_prod
      (f := fun p : ℝ≥0 × ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(q * ((p.1 + p.2 : ℝ≥0) : ℝ)))))
      (ENNReal.measurable_ofReal.comp
        ((continuous_exp_neg_mul q).measurable.comp measurable_add)).aemeasurable]
  have hmul : ∀ x y : ℝ≥0,
      ENNReal.ofReal (Real.exp (-(q * ((x + y : ℝ≥0) : ℝ)))) =
        ENNReal.ofReal (Real.exp (-(q * (x : ℝ)))) *
          ENNReal.ofReal (Real.exp (-(q * (y : ℝ)))) := by
    intro x y
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; push_cast; ring
  have hinner : ∀ x : ℝ≥0,
      (∫⁻ y : ℝ≥0, ENNReal.ofReal (Real.exp (-(q * ((x + y : ℝ≥0) : ℝ)))) ∂P.renewalMeasure) =
        ENNReal.ofReal (Real.exp (-(q * (x : ℝ)))) *
          ∫⁻ y : ℝ≥0, ENNReal.ofReal (Real.exp (-(q * (y : ℝ)))) ∂P.renewalMeasure := by
    intro x
    simp_rw [hmul x]
    exact lintegral_const_mul _
      (ENNReal.measurable_ofReal.comp (continuous_exp_neg_mul q).measurable)
  simp_rw [hinner]
  rw [lintegral_mul_const (f := fun x : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(q * (x : ℝ))))) _
    (ENNReal.measurable_ofReal.comp (continuous_exp_neg_mul q).measurable),
    lintegral_exp_neg_mul_renewalMeasure hP0 hq]
  have hF0_fin : ∫⁻ x : ℝ≥0, ENNReal.ofReal (Real.exp (-(q * (x : ℝ)))) ∂F₀ < ∞ := by
    calc ∫⁻ x : ℝ≥0, ENNReal.ofReal (Real.exp (-(q * (x : ℝ)))) ∂F₀
        ≤ ∫⁻ _ : ℝ≥0, (1 : ℝ≥0∞) ∂F₀ :=
          lintegral_mono fun x ↦ by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (exp_neg_mul_le_one hq.le x)
      _ = 1 := by simp
      _ < ∞ := ENNReal.one_lt_top
  exact ENNReal.mul_lt_top hF0_fin ENNReal.ofReal_lt_top

/-- **Laplace transform of the delayed renewal measure `(3.12)`** (`solutions.tex:221`):
`Ā(q) = F̄₀(q) / (1 - P̄(q))` for all `q > 0`. -/
theorem laplaceTransform_delayedRenewalMeasure {P F₀ : Measure ℝ≥0}
    [IsProbabilityMeasure P] [IsProbabilityMeasure F₀] (hP0 : P {0} < 1) {q : ℝ} (hq : 0 < q) :
    laplaceTransform (delayedRenewalMeasure P F₀) q =
      laplaceTransform F₀ q / (1 - laplaceTransform P q) := by
  have hU_int : Integrable (fun x : ℝ≥0 ↦ Real.exp (-(q * (x : ℝ)))) P.renewalMeasure := by
    refine ⟨(continuous_exp_neg_mul q).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x ↦ (Real.exp_pos _).le),
      lintegral_exp_neg_mul_renewalMeasure hP0 hq]
    exact ENNReal.ofReal_lt_top
  have hU_lap : laplaceTransform P.renewalMeasure q = (1 - laplaceTransform P q)⁻¹ := by
    rw [laplaceTransform_apply, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x ↦ (Real.exp_pos _).le) hU_int.aestronglyMeasurable,
      lintegral_exp_neg_mul_renewalMeasure hP0 hq,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (sub_nonneg.mpr
        (laplaceTransform_lt_one_of_singleton_zero_lt_one hP0 hq).le))]
  rw [delayedRenewalMeasure_def, laplaceTransform_conv, hU_lap, div_eq_mul_inv]

theorem tendsto_delayedRenewalCDF_atTop {P F₀ : Measure ℝ≥0}
    [IsProbabilityMeasure P] [IsProbabilityMeasure F₀] (hP0 : P {0} < 1) :
    Tendsto (delayedRenewalCDF P F₀) atTop atTop := by
  have hU_univ : P.renewalMeasure univ = ∞ := by
    have hconv_univ : (P ∗ P.renewalMeasure) univ = P.renewalMeasure univ := by
      rw [Measure.conv, Measure.map_apply measurable_add MeasurableSet.univ, preimage_univ,
        ← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul]
    have heq : P.renewalMeasure univ = 1 + P.renewalMeasure univ := by
      have h := congrArg (fun m : Measure ℝ≥0 ↦ m univ) P.renewalMeasure_eq_dirac_add_conv
      simpa [hconv_univ] using h
    by_contra hfin
    have hreal := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_add ENNReal.one_ne_top hfin, ENNReal.toReal_one] at hreal
    linarith
  have hA_univ : delayedRenewalMeasure P F₀ univ = ∞ := by
    rw [delayedRenewalMeasure_def, Measure.conv,
      Measure.map_apply measurable_add MeasurableSet.univ,
      preimage_univ, ← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul, hU_univ]
  have hunion : (univ : Set ℝ≥0) = ⋃ n : ℕ, Iic (n : ℝ≥0) := by
    ext x; simp only [mem_univ, mem_iUnion, mem_Iic, true_iff]; exact exists_nat_ge x
  have hlim_enn : Tendsto (fun n : ℕ ↦ delayedRenewalMeasure P F₀ (Iic (n : ℝ≥0))) atTop (𝓝 ∞) := by
    rw [← hA_univ, hunion]
    exact tendsto_measure_iUnion_atTop fun _ _ h ↦ Iic_subset_Iic.mpr (Nat.cast_le.mpr h)
  refine (monotone_delayedRenewalCDF hP0).tendsto_atTop_atTop fun C ↦ ?_
  have hlt : ENNReal.ofReal C < ∞ := ENNReal.ofReal_lt_top
  obtain ⟨n, hn⟩ := (hlim_enn.eventually (Ioi_mem_nhds hlt)).exists
  refine ⟨(n : ℝ), ?_⟩
  rw [delayedRenewalCDF_of_nonneg P F₀ (Nat.cast_nonneg n), Real.toNNReal_natCast, measureReal_def]
  have hfin : delayedRenewalMeasure P F₀ (Iic (n : ℝ≥0)) ≠ ∞ :=
    (delayedRenewalMeasure_Iic_lt_top (F₀ := F₀) hP0 (n : ℝ≥0)).ne
  have hle : C ≤ (ENNReal.ofReal C).toReal := by
    rcases le_total 0 C with hC | hC
    · rw [ENNReal.toReal_ofReal hC]
    · rw [ENNReal.ofReal_of_nonpos hC, ENNReal.toReal_zero]; exact hC
  exact hle.trans (ENNReal.toReal_mono hfin hn.le)

/-! ## Section 2: Generalized Inverse `f†`, Lemma 3.1, and Tonelli Laplace Identity -/

theorem generalizedInverse_nonneg (f : ℝ → ℝ) (t : ℝ) :
    0 ≤ generalizedInverse f t := by
  rw [generalizedInverse_def]
  by_cases hne : {s : ℝ | 0 ≤ s ∧ t < f s}.Nonempty
  · exact le_csInf hne fun s hs ↦ hs.1
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

private theorem nonempty_setOf_gt_of_tendsto_atTop {f : ℝ → ℝ}
    (hf_top : Tendsto f atTop atTop) (t : ℝ) :
    {s : ℝ | 0 ≤ s ∧ t < f s}.Nonempty := by
  obtain ⟨s, hs0, hst⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hf_top.eventually (eventually_gt_atTop t))).exists
  exact ⟨s, hs0, hst⟩

theorem monotone_generalizedInverse {f : ℝ → ℝ} (hf_top : Tendsto f atTop atTop) :
    Monotone (generalizedInverse f) := by
  intro t₁ t₂ hle
  rw [generalizedInverse_def, generalizedInverse_def]
  exact csInf_le_csInf ⟨0, fun s hs ↦ hs.1⟩ (nonempty_setOf_gt_of_tendsto_atTop hf_top t₂)
    fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hle hs.2⟩

theorem generalizedInverse_le_of_lt {f : ℝ → ℝ} {s t : ℝ} (hs : 0 ≤ s) (h : t < f s) :
    generalizedInverse f t ≤ s := by
  rw [generalizedInverse_def]
  exact csInf_le ⟨0, fun u hu ↦ hu.1⟩ ⟨hs, h⟩

theorem lt_of_generalizedInverse_lt {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Ici 0))
    (hf_top : Tendsto f atTop atTop) {s t : ℝ} (h : generalizedInverse f t < s) :
    t < f s := by
  rw [generalizedInverse_def] at h
  have hbdd : BddBelow {v : ℝ | 0 ≤ v ∧ t < f v} := ⟨0, fun _ hv ↦ hv.1⟩
  obtain ⟨u, ⟨hu0, htu⟩, hus⟩ :=
    (csInf_lt_iff hbdd (nonempty_setOf_gt_of_tendsto_atTop hf_top t)).mp h
  exact lt_of_lt_of_le htu (hf_mono hu0 (hu0.trans hus.le) hus.le)

theorem le_of_generalizedInverse_le {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Ici 0))
    (hf_rc : ∀ x ≥ 0, ContinuousWithinAt f (Ici x) x)
    (hf_top : Tendsto f atTop atTop) {s t : ℝ} (hs : 0 ≤ s) (h : generalizedInverse f t ≤ s) :
    t ≤ f s := by
  let u : ℕ → ℝ := fun n ↦ s + 1 / (n + 1 : ℝ)
  have hu_lim : Tendsto u atTop (𝓝[≥] s) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n ↦ show s ≤ u n by
        dsimp [u]; linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity])
    have hadd : Tendsto (fun n : ℕ ↦ s + 1 / ((n : ℝ) + 1)) atTop (𝓝 (s + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [u] using hadd
  have hfu : Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f s)) := (hf_rc s hs).tendsto.comp hu_lim
  refine ge_of_tendsto hfu (Eventually.of_forall fun n ↦ ?_)
  have hlt : generalizedInverse f t < u n :=
    lt_of_le_of_lt h (by dsimp [u]; linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity])
  exact (lt_of_generalizedInverse_lt hf_mono hf_top hlt).le

theorem continuousWithinAt_generalizedInverse_Ici {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Ici 0))
    (hf_top : Tendsto f atTop atTop) (t : ℝ) :
    ContinuousWithinAt (generalizedInverse f) (Ici t) t := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let s₀ := generalizedInverse f t
  have hs₀_nonneg : 0 ≤ s₀ := generalizedInverse_nonneg f t
  have hlt_f : t < f (s₀ + ε / 2) :=
    lt_of_generalizedInverse_lt hf_mono hf_top (by linarith)
  refine ⟨f (s₀ + ε / 2) - t, sub_pos.mpr hlt_f, fun t' ht' hdist ↦ ?_⟩
  have htt' : t ≤ t' := ht'
  have ht'_lt : t' < f (s₀ + ε / 2) := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htt')] at hdist
    linarith
  have hle1 : s₀ ≤ generalizedInverse f t' := monotone_generalizedInverse hf_top htt'
  have hle2 : generalizedInverse f t' ≤ s₀ + ε / 2 :=
    generalizedInverse_le_of_lt (by linarith) ht'_lt
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle1)]
  linarith

theorem generalizedInverse_eq_of_strictMonoOn {f : ℝ → ℝ}
    (hf_strict : StrictMonoOn f (Ici 0)) (hf_cont : ContinuousOn f (Ici 0))
    (hf_top : Tendsto f atTop atTop) (hf0 : f 0 = 0) :
    (∀ t ≥ 0, f (generalizedInverse f t) = t) ∧
      (∀ s ≥ 0, generalizedInverse f (f s) = s) := by
  have hcomp : ∀ s ≥ 0, generalizedInverse f (f s) = s := by
    intro s hs
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      exact generalizedInverse_le_of_lt (by linarith)
        (hf_strict hs (show 0 ≤ s + ε by linarith) (by linarith))
    · rw [generalizedInverse_def]
      refine le_csInf (nonempty_setOf_gt_of_tendsto_atTop hf_top (f s)) fun u hu ↦ ?_
      by_contra hlt
      push Not at hlt
      exact hu.2.not_ge (hf_strict hu.1 hs hlt).le
  refine ⟨fun t ht ↦ ?_, hcomp⟩
  obtain ⟨b, hb0, hbt⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hf_top.eventually (eventually_ge_atTop t))).exists
  have hmem : t ∈ Icc (f 0) (f b) := ⟨by rwa [hf0], hbt⟩
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc hb0 (hf_cont.mono Icc_subset_Ici_self) hmem
  rw [← hfs, hcomp s hs.1]

theorem tendsto_generalizedInverse_atTop {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Ici 0))
    (hf_top : Tendsto f atTop atTop) :
    Tendsto (generalizedInverse f) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  let M' : ℝ := max M 0
  have hM'0 : 0 ≤ M' := le_max_right M 0
  refine ⟨f M' + 1, fun t ht ↦ ?_⟩
  rw [generalizedInverse_def]
  refine (le_max_left M 0).trans (le_csInf (nonempty_setOf_gt_of_tendsto_atTop hf_top t) ?_)
  intro s hs
  by_contra hlt
  push Not at hlt
  have hle : f s ≤ f M' := hf_mono hs.1 hM'0 hlt.le
  linarith [hs.2]

private lemma exists_continuousAt_of_monotoneOn {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Ici 0))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ s ∈ Ioo a b, ContinuousAt f s := by
  let g : ℝ → ℝ := fun x ↦ f (max x 0)
  have hg_mono : Monotone g := fun x y hxy ↦
    hf_mono (le_max_right x 0) (le_max_right y 0) (max_le_max_right 0 hxy)
  have hcnt : {x : ℝ | ¬ ContinuousAt g x}.Countable := hg_mono.countable_not_continuousAt
  have huncnt : ¬ (Ioo a b).Countable := fun hc ↦ by
    have h0 : volume (Ioo a b) = 0 := hc.measure_zero volume
    rw [Real.volume_Ioo] at h0
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' h0
  have hdiff : (Ioo a b \ {x : ℝ | ¬ ContinuousAt g x}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact huncnt (hcnt.mono hemp)
  obtain ⟨s, hs_mem, hs_cont⟩ := hdiff
  simp only [Set.mem_ofPred_eq, not_not] at hs_cont
  have hs_pos : 0 < s := lt_of_le_of_lt ha hs_mem.1
  have heq : f =ᶠ[𝓝 s] g := by
    filter_upwards [isOpen_Ioi.mem_nhds hs_pos] with x hx
    simp [g, max_eq_left (le_of_lt hx)]
  exact ⟨s, hs_mem, hs_cont.congr heq.symm⟩

/-- **Menon–Niethammer–Pego Lemma 3.1** (`solutions.tex:224`, `menon2010dynamics`):
If monotone unbounded functions `fn n` on `[0, ∞)` converge to `f` at every continuity point of
`f` in `[0, ∞)`, then `(fn n)†(t) → f†(t)` at every continuity point `t` of `f†`. -/
theorem tendsto_generalizedInverse_of_tendsto_at_continuousAt {fn : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hfn_mono : ∀ n, MonotoneOn (fn n) (Ici 0))
    (hfn_top : ∀ n, Tendsto (fn n) atTop atTop)
    (hf_mono : MonotoneOn f (Ici 0))
    (hf_top : Tendsto f atTop atTop)
    (hconv : ∀ x ≥ 0, ContinuousAt f x → Tendsto (fun n ↦ fn n x) atTop (𝓝 (f x)))
    {t : ℝ} (hcont : ContinuousAt (generalizedInverse f) t) :
    Tendsto (fun n ↦ generalizedInverse (fn n) t) atTop (𝓝 (generalizedInverse f t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let s₀ := generalizedInverse f t
  have hs₀_nonneg : 0 ≤ s₀ := generalizedInverse_nonneg f t
  obtain ⟨s₂, hs₂_mem, hs₂_cont⟩ := exists_continuousAt_of_monotoneOn hf_mono hs₀_nonneg
    (by linarith : s₀ < s₀ + ε)
  have hs₂_nonneg : 0 ≤ s₂ := hs₀_nonneg.trans hs₂_mem.1.le
  have ht_lt_fs₂ : t < f s₂ := lt_of_generalizedInverse_lt hf_mono hf_top hs₂_mem.1
  have hev_upper : ∀ᶠ n in atTop, generalizedInverse (fn n) t < s₀ + ε := by
    filter_upwards [(hconv s₂ hs₂_nonneg hs₂_cont).eventually (Ioi_mem_nhds ht_lt_fs₂)] with n hn
    exact lt_of_le_of_lt (generalizedInverse_le_of_lt hs₂_nonneg hn) hs₂_mem.2
  have hev_lower : ∀ᶠ n in atTop, s₀ - ε < generalizedInverse (fn n) t := by
    by_cases hneg : s₀ - ε < 0
    · exact Eventually.of_forall fun n ↦ lt_of_lt_of_le hneg (generalizedInverse_nonneg (fn n) t)
    · push Not at hneg
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
      let t₁ := t - δ / 2
      have ht₁_dist : dist t₁ t < δ := by
        rw [Real.dist_eq, show t₁ - t = -(δ / 2) by ring, abs_neg, abs_of_pos (half_pos hδ_pos)]
        linarith
      have hft₁_gt : s₀ - ε / 2 < generalizedInverse f t₁ := by
        have h := hδ ht₁_dist
        rw [Real.dist_eq] at h
        linarith [(abs_lt.mp h).1]
      obtain ⟨s₁, hs₁_mem, hs₁_cont⟩ := exists_continuousAt_of_monotoneOn hf_mono hneg
        (by linarith : s₀ - ε < generalizedInverse f t₁)
      have hs₁_nonneg : 0 ≤ s₁ := hneg.trans hs₁_mem.1.le
      have hfs₁_le : f s₁ ≤ t₁ := by
        by_contra hgt
        push Not at hgt
        exact hs₁_mem.2.not_ge (generalizedInverse_le_of_lt hs₁_nonneg hgt)
      have hfs₁_lt : f s₁ < t := lt_of_le_of_lt hfs₁_le (by dsimp [t₁]; linarith)
      filter_upwards [(hconv s₁ hs₁_nonneg hs₁_cont).eventually (Iio_mem_nhds hfs₁_lt)] with n hn
      have hs₁_le : s₁ ≤ generalizedInverse (fn n) t := by
        rw [generalizedInverse_def]
        refine le_csInf (nonempty_setOf_gt_of_tendsto_atTop (hfn_top n) t) fun u hu ↦ ?_
        by_contra hlt
        push Not at hlt
        have hle : fn n u ≤ fn n s₁ := hfn_mono n hu.1 hs₁_nonneg hlt.le
        have hlt_t : fn n s₁ < t := hn
        linarith [hu.2]
      exact lt_of_lt_of_le hs₁_mem.1 hs₁_le
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_lower.and hev_upper)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(hN n hn).1], by linarith [(hN n hn).2]⟩

private lemma lintegral_exp_neg_mul_tail {q : ℝ} (hq : 0 < q) {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ x in Ici (0 : ℝ),
        ENNReal.ofReal (q * Real.exp (-q * x)) * (Ici a).indicator (fun _ ↦ (1 : ℝ≥0∞)) x =
      ENNReal.ofReal (Real.exp (-q * a)) := by
  have hrew : (fun x : ℝ ↦
      ENNReal.ofReal (q * Real.exp (-q * x)) * (Ici a).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) =
      (Ici a).indicator (fun x ↦ ENNReal.ofReal (q * Real.exp (-q * x))) := by
    ext x
    by_cases hx : x ∈ Ici a <;> simp [hx]
  rw [hrew, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    inter_eq_self_of_subset_left (Ici_subset_Ici.mpr ha),
    Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  have hint : IntegrableOn (fun x : ℝ ↦ q * Real.exp (-q * x)) (Ioi a) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hq) a).const_mul q
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x ↦ mul_nonneg hq.le (Real.exp_pos _).le)]
  congr 1
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hq) a]
  field_simp [hq.ne']

/-- **Tonelli Laplace identity `(3.5)` for general measures** (`solutions.tex:151, 221`):
For probability measures `P, F₀` with `P {0} < 1` and `q > 0`, `s ↦ e^{-q τ(s)}` is integrable on
`[0, ∞)` and `(1 - P̄(q)) ∫_0^∞ e^{-q τ(s)} ds = F̄₀(q)`. -/
theorem integrableOn_exp_neg_mul_renewalTimeScale {P F₀ : Measure ℝ≥0}
    [IsProbabilityMeasure P] [IsProbabilityMeasure F₀] (hP0 : P {0} < 1) {q : ℝ} (hq : 0 < q) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-q * renewalTimeScale P F₀ s)) (Ici 0) volume ∧
      (1 - laplaceTransform P q) *
        ∫ s in Ici (0 : ℝ), Real.exp (-q * renewalTimeScale P F₀ s) = laplaceTransform F₀ q := by
  let τ := renewalTimeScale P F₀
  let A := delayedRenewalCDF P F₀
  let μ := delayedRenewalMeasure P F₀
  have hτ_eq : ∀ s, τ s = generalizedInverse A s := fun s ↦ renewalTimeScale_def P F₀ s
  have hA_mono : MonotoneOn A (Ici 0) := (monotone_delayedRenewalCDF hP0).monotoneOn _
  have hA_rc : ∀ x ≥ 0, ContinuousWithinAt A (Ici x) x :=
    fun x _ ↦ continuousWithinAt_delayedRenewalCDF_Ici hP0 x
  have hA_top : Tendsto A atTop atTop := tendsto_delayedRenewalCDF_atTop hP0
  have hτ_mono : Monotone τ := by
    intro a b hab; rw [hτ_eq, hτ_eq]; exact monotone_generalizedInverse hA_top hab
  have hτ_meas : Measurable τ := hτ_mono.measurable
  have hμ_loc : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_delayedRenewalMeasure hP0
  have hstep1 : ∫⁻ s in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-q * τ s)) =
      ∫⁻ x in Ici (0 : ℝ), ENNReal.ofReal (q * Real.exp (-q * x)) * μ (Iic x.toNNReal) := by
    have hpt : ∀ s : ℝ, ENNReal.ofReal (Real.exp (-q * τ s)) =
        ∫⁻ x in Ici (0 : ℝ),
          ENNReal.ofReal (q * Real.exp (-q * x)) * (Ici (τ s)).indicator (fun _ ↦ 1) x := by
      intro s
      exact (lintegral_exp_neg_mul_tail hq
        (hτ_eq s ▸ generalizedInverse_nonneg A s)).symm
    simp_rw [hpt]
    have hprod_meas : Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (q * Real.exp (-q * p.2)) *
          (Ici (τ p.1)).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2) := by
      have hset : MeasurableSet {p : ℝ × ℝ | τ p.1 ≤ p.2} :=
        measurableSet_le (hτ_meas.comp measurable_fst) measurable_snd
      have hEq : (fun p : ℝ × ℝ ↦ (Ici (τ p.1)).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2) =
          {p : ℝ × ℝ | τ p.1 ≤ p.2}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext ⟨s, x⟩; by_cases h : τ s ≤ x <;> simp [h]
      refine Measurable.mul ?_ ?_
      · exact ENNReal.measurable_ofReal.comp
          (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_snd)))
      · rw [hEq]; exact measurable_const.indicator hset
    rw [lintegral_lintegral_swap hprod_meas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ici fun x hx ↦ ?_
    have hset : MeasurableSet {s : ℝ | τ s ≤ x} := measurableSet_le hτ_meas measurable_const
    have hEq : ∀ s : ℝ, (Ici (τ s)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x =
        {s : ℝ | τ s ≤ x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) s := by
      intro s; by_cases h : τ s ≤ x <;> simp [h]
    simp_rw [hEq]
    rw [lintegral_const_mul _ (measurable_const.indicator hset),
      lintegral_indicator hset, setLIntegral_one, Measure.restrict_apply hset]
    congr 1
    have hsub1 : Ico 0 (A x) ⊆ {s : ℝ | τ s ≤ x} ∩ Ici 0 := by
      intro s hs
      exact ⟨by change τ s ≤ x; rw [hτ_eq]; exact generalizedInverse_le_of_lt hx hs.2, hs.1⟩
    have hsub2 : {s : ℝ | τ s ≤ x} ∩ Ici 0 ⊆ Icc 0 (A x) := by
      intro s hs
      have hle : generalizedInverse A s ≤ x := by rw [← hτ_eq]; exact hs.1
      exact ⟨hs.2, le_of_generalizedInverse_le hA_mono hA_rc hA_top hx hle⟩
    have hvol : volume ({s : ℝ | τ s ≤ x} ∩ Ici 0) = ENNReal.ofReal (A x) := by
      refine le_antisymm ?_ ?_
      · calc volume ({s : ℝ | τ s ≤ x} ∩ Ici 0) ≤ volume (Icc 0 (A x)) := measure_mono hsub2
          _ = ENNReal.ofReal (A x) := by rw [Real.volume_Icc, sub_zero]
      · calc ENNReal.ofReal (A x) = volume (Ico 0 (A x)) := by rw [Real.volume_Ico, sub_zero]
          _ ≤ volume ({s : ℝ | τ s ≤ x} ∩ Ici 0) := measure_mono hsub1
    rw [hvol]
    change ENNReal.ofReal (delayedRenewalCDF P F₀ x) = μ (Iic x.toNNReal)
    rw [delayedRenewalCDF_of_nonneg P F₀ hx, measureReal_def,
      ENNReal.ofReal_toReal (delayedRenewalMeasure_Iic_lt_top (F₀ := F₀) hP0 x.toNNReal).ne]
  have hstep2 : ∫⁻ x in Ici (0 : ℝ), ENNReal.ofReal (q * Real.exp (-q * x)) * μ (Iic x.toNNReal) =
      ∫⁻ y : ℝ≥0, ENNReal.ofReal (Real.exp (-(q * (y : ℝ)))) ∂μ := by
    have hIndEq : ∀ x : ℝ, 0 ≤ x →
        (fun y : ℝ≥0 ↦ (Ici (y : ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) =
          (Iic x.toNNReal).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      intro x hx
      ext y
      have hiff : (y : ℝ) ≤ x ↔ y ≤ x.toNNReal :=
        ⟨fun h ↦ by rw [← Real.toNNReal_coe (r := y)]; exact Real.toNNReal_le_toNNReal h,
         fun h ↦ by rw [← Real.coe_toNNReal x hx]; exact NNReal.coe_le_coe.mpr h⟩
      by_cases h : y ≤ x.toNNReal
      · simp [h, hiff.mpr h]
      · have h' : ¬ ((y : ℝ) ≤ x) := fun hc ↦ h (hiff.mp hc)
        simp [h, h']
    have hcongr : ∫⁻ x in Ici (0 : ℝ),
          ENNReal.ofReal (q * Real.exp (-q * x)) * μ (Iic x.toNNReal) =
        ∫⁻ x in Ici (0 : ℝ), ∫⁻ y : ℝ≥0,
          ENNReal.ofReal (q * Real.exp (-q * x)) *
            (Ici (y : ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ := by
      refine setLIntegral_congr_fun measurableSet_Ici fun x hx ↦ ?_
      rw [← setLIntegral_one (μ := μ) (s := Iic x.toNNReal),
        ← lintegral_indicator measurableSet_Iic, ← hIndEq x hx,
        ← lintegral_const_mul _ (by
          rw [hIndEq x hx]; exact measurable_const.indicator measurableSet_Iic)]
    rw [hcongr]
    have hprod_meas : Measurable (fun p : ℝ × ℝ≥0 ↦
        ENNReal.ofReal (q * Real.exp (-q * p.1)) *
          (Ici (p.2 : ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1) := by
      have hset : MeasurableSet {p : ℝ × ℝ≥0 | (p.2 : ℝ) ≤ p.1} :=
        measurableSet_le (NNReal.continuous_coe.measurable.comp measurable_snd) measurable_fst
      have hEq : (fun p : ℝ × ℝ≥0 ↦ (Ici (p.2 : ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1) =
          {p : ℝ × ℝ≥0 | (p.2 : ℝ) ≤ p.1}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext ⟨x, y⟩; by_cases h : (y : ℝ) ≤ x <;> simp [h]
      refine Measurable.mul ?_ ?_
      · exact ENNReal.measurable_ofReal.comp
          (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_fst)))
      · rw [hEq]; exact measurable_const.indicator hset
    rw [lintegral_lintegral_swap hprod_meas.aemeasurable]
    refine lintegral_congr fun y ↦ ?_
    rw [lintegral_exp_neg_mul_tail hq y.coe_nonneg, neg_mul]
  have htot : ∫⁻ s in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-q * τ s)) =
      ENNReal.ofReal (laplaceTransform F₀ q / (1 - laplaceTransform P q)) := by
    rw [hstep1, hstep2]
    have hμ_int := integrable_exp_neg_mul_delayedRenewalMeasure (F₀ := F₀) hP0 hq
    rw [← ofReal_integral_eq_lintegral_ofReal hμ_int
      (Eventually.of_forall fun x ↦ (Real.exp_pos _).le),
      ← laplaceTransform_apply, laplaceTransform_delayedRenewalMeasure hP0 hq]
  have hint : IntegrableOn (fun s : ℝ ↦ Real.exp (-q * τ s)) (Ici 0) volume := by
    refine ⟨(Real.measurable_exp.comp (measurable_const.mul hτ_meas)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun s ↦ (Real.exp_pos _).le), htot]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun s ↦ (Real.exp_pos _).le)
    hint.aestronglyMeasurable, htot]
  have h1P_pos : 0 < 1 - laplaceTransform P q :=
    sub_pos.mpr (laplaceTransform_lt_one_of_singleton_zero_lt_one hP0 hq)
  rw [ENNReal.toReal_ofReal (div_nonneg (laplaceTransform_nonneg F₀ q) h1P_pos.le)]
  exact mul_div_cancel₀ _ h1P_pos.ne'

theorem integral_exp_neg_mul_renewalTimeScale {P F₀ : Measure ℝ≥0}
    [IsProbabilityMeasure P] [IsProbabilityMeasure F₀] (hP0 : P {0} < 1) {q : ℝ} (hq : 0 < q) :
    (1 - laplaceTransform P q) *
      ∫ s in Ici (0 : ℝ), Real.exp (-q * renewalTimeScale P F₀ s) = laplaceTransform F₀ q :=
  (integrableOn_exp_neg_mul_renewalTimeScale (F₀ := F₀) hP0 hq).2

theorem tendsto_renewalScaledLaplace_zero {P F₀ : Measure ℝ≥0}
    [IsProbabilityMeasure P] [IsProbabilityMeasure F₀] (hP0 : P {0} < 1) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (renewalScaledLaplace P F₀ t) (𝓝[>] 0) (𝓝 1) := by
  let τ := renewalTimeScale P F₀
  have hsplit : ∀ q > 0, renewalScaledLaplace P F₀ t q =
      Real.exp (q * τ t) *
        (laplaceTransform F₀ q -
          (1 - laplaceTransform P q) * ∫ s in Ico (0 : ℝ) t, Real.exp (-q * τ s)) := by
    intro q hq
    rw [renewalScaledLaplace_of_pos P F₀ t hq]
    obtain ⟨hint, hid⟩ := integrableOn_exp_neg_mul_renewalTimeScale (F₀ := F₀) hP0 hq
    have hUnion : Ico (0 : ℝ) t ∪ Ici t = Ici 0 := Ico_union_Ici_eq_Ici ht
    have hDisj : Disjoint (Ico (0 : ℝ) t) (Ici t) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx1.2.not_ge hx2
    have hsum : (∫ s in Ici (0 : ℝ), Real.exp (-q * τ s)) =
        (∫ s in Ico (0 : ℝ) t, Real.exp (-q * τ s)) +
          (∫ s in Ici t, Real.exp (-q * τ s)) := by
      rw [← hUnion, setIntegral_union hDisj measurableSet_Ici
        (hint.mono_set Ico_subset_Ici_self) (hint.mono_set (Ici_subset_Ici.mpr ht))]
    have hfactor : (∫ s in Ici t, Real.exp (q * (τ t - τ s))) =
        Real.exp (q * τ t) * ∫ s in Ici t, Real.exp (-q * τ s) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ici fun s _ ↦ ?_
      rw [← Real.exp_add]
      congr 1; ring
    rw [hfactor]
    have hid' : (1 - laplaceTransform P q) * ∫ s in Ici (0 : ℝ), Real.exp (-q * τ s) =
        laplaceTransform F₀ q := hid
    have htail : (1 - laplaceTransform P q) * ∫ s in Ici t, Real.exp (-q * τ s) =
        laplaceTransform F₀ q -
          (1 - laplaceTransform P q) * ∫ s in Ico (0 : ℝ) t, Real.exp (-q * τ s) := by
      rw [hsum, mul_add] at hid'
      linarith
    calc (1 - laplaceTransform P q) * (Real.exp (q * τ t) * ∫ s in Ici t, Real.exp (-q * τ s))
        = Real.exp (q * τ t) *
            ((1 - laplaceTransform P q) * ∫ s in Ici t, Real.exp (-q * τ s)) := by ring
      _ = Real.exp (q * τ t) *
            (laplaceTransform F₀ q -
              (1 - laplaceTransform P q) * ∫ s in Ico (0 : ℝ) t, Real.exp (-q * τ s)) := by
          rw [htail]
  have hexp_lim : Tendsto (fun q : ℝ ↦ Real.exp (q * τ t)) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous (fun q : ℝ ↦ Real.exp (q * τ t)) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hF0_lim : Tendsto (laplaceTransform F₀) (𝓝[>] 0) (𝓝 1) := by
    have h : Tendsto (laplaceTransform F₀) (𝓝[≥] 0) (𝓝 (laplaceTransform F₀ 0)) :=
      (continuousOn_Ici_laplaceTransform F₀).continuousWithinAt (le_rfl : (0 : ℝ) ∈ Ici 0)
    rw [laplaceTransform_zero, probReal_univ] at h
    exact h.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hP_lim : Tendsto (fun q ↦ 1 - laplaceTransform P q) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (laplaceTransform P) (𝓝[≥] 0) (𝓝 (laplaceTransform P 0)) :=
      (continuousOn_Ici_laplaceTransform P).continuousWithinAt (le_rfl : (0 : ℝ) ∈ Ici 0)
    rw [laplaceTransform_zero, probReal_univ] at h
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (h.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
  have hrem_lim : Tendsto (fun q ↦ (1 - laplaceTransform P q) *
      ∫ s in Ico (0 : ℝ) t, Real.exp (-q * τ s)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa using hP_lim.mul_const t)
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact mul_nonneg (sub_nonneg.mpr (laplaceTransform_lt_one_of_singleton_zero_lt_one hP0 hq).le)
        (setIntegral_nonneg measurableSet_Ico fun s _ ↦ (Real.exp_pos _).le)
    · filter_upwards [self_mem_nhdsWithin] with q hq
      have h1P : 0 ≤ 1 - laplaceTransform P q :=
        sub_nonneg.mpr (laplaceTransform_lt_one_of_singleton_zero_lt_one hP0 hq).le
      have hint_Ico : IntegrableOn (fun s : ℝ ↦ Real.exp (-q * τ s)) (Ico 0 t) volume :=
        (integrableOn_exp_neg_mul_renewalTimeScale (F₀ := F₀) hP0 hq).1.mono_set Ico_subset_Ici_self
      have hle_t : ∫ s in Ico (0 : ℝ) t, Real.exp (-q * τ s) ≤ t := by
        calc ∫ s in Ico (0 : ℝ) t, Real.exp (-q * τ s)
            ≤ ∫ _ in Ico (0 : ℝ) t, (1 : ℝ) :=
              setIntegral_mono_on hint_Ico (integrableOn_const (by simp)) measurableSet_Ico
                fun s _ ↦ Real.exp_le_one_iff.mpr (by
                  have hτ_nn : 0 ≤ τ s := by
                    dsimp [τ]; rw [renewalTimeScale_def]
                    exact generalizedInverse_nonneg _ s
                  have hq0 : 0 < q := hq
                  nlinarith)
          _ = t := by
              rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ico,
                sub_zero, ENNReal.toReal_ofReal ht]
      exact mul_le_mul_of_nonneg_left hle_t h1P
  have hlim : Tendsto (fun q : ℝ ↦ Real.exp (q * τ t) *
      (laplaceTransform F₀ q -
        (1 - laplaceTransform P q) * ∫ s in Ico (0 : ℝ) t, Real.exp (-q * τ s)))
      (𝓝[>] 0) (𝓝 1) := by
    simpa using hexp_lim.mul (hF0_lim.sub hrem_lim)
  exact hlim.congr' (by filter_upwards [self_mem_nhdsWithin] with q hq; exact (hsplit q hq).symm)

end Papers.arxiv_1807_01819
