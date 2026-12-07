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

public import Papers.arxiv_1807_01819.MeasureSolutions
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Order.Monotone

/-!
# Theorem 4(3) Continuity, Remarks 6–7, and Point-Mass Example (Sections 3.2–3.3)

This module completes the Lean 4 formalization of Joe Klobusicky (published as Joseph Klobusicky
in `v3`), *"Renewal-scaled solutions of the Kolmogorov forward equation for residual times"*
(`arXiv:1807.01819v3`):

1. **Theorem 4(3) (`solutions.tex:198, 257`) — Sharp Continuity Characterization & Counterexample**:
   - Exact iff characterization: for any nondefective `P ∈ 𝒫(ℝ⁺)` (`P {0} < 1`), `F₀ ∈ 𝒫(ℝ⁺)`,
     and `t > 0`, the map `s ↦ renewalScaledLaplace P F₀ s q` is continuous at `t` (for any/all
     `q > 0`) if and only if `A†` is continuous at `t` (`continuousAt_renewalScaledLaplace_iff`),
     and `s ↦ F_s` is continuous at `t > 0` in `ProbabilityMeasure ℝ≥0` if and only if `A†` is
     continuous at `t` (`continuousAt_renewalScaledProbMeasure_iff`).
   - Sharp repair matching `solutions.tex:257`: if `A(τ)` is strictly increasing on
     `{τ ≥ 0 | A(τ) > 0}` (in particular, if `A(τ)` is strictly increasing on `[0, ∞)`), then `A†`
     is continuous on `(0, ∞)` and `t ↦ F_t` is weakly continuous on `(0, ∞)`
     (`strictMonoOn_delayedRenewalCDF_imp_continuousOn_renewalTimeScale`,
     `continuousOn_renewalScaledProbMeasure_of_strictMonoOn_delayedRenewalCDF`).
   - Counterexample to the literal wording `"If A†(t) is strictly increasing"` (`solutions.tex:198`,
     documented in `README.md` `## Formalization Notes`): `F₀ = Unif([0, 1])` (`counterexampleF0`),
     `P = δ₂` (`counterexampleP`), where `A†(t) = t + ⌊t⌋` is strictly increasing on `[0, ∞)`, yet
     `A†` and `t ↦ F_t` are discontinuous at `t = 1 > 0` (`counterexample_literal_theorem4_part3`).
2. **Remark 6 (`solutions.tex:204-206`)**: `generalizedInverse` is right-continuous (càdlàg),
   whereas the traditional statistical quantile `leftQuantile f t = inf {s ≥ 0 | f(s) ≥ t}` is
   left-continuous (càglàd), and they agree at continuity points.
3. **Remark 7 (`solutions.tex:208-209`)**: if `P([0, x])` is strictly increasing on an interval
   `[0, ε)` about the origin (`ε > 0`), then `A(τ)` is strictly increasing on
   `{τ ≥ 0 | A(τ) > 0}`, and hence `t ↦ F_t` is weakly continuous on `(0, ∞)`.
4. **Section 3.3 (`solutions.tex:259-297`) — Point-Mass Initial Condition**:
   Monodisperse initial data `F₀ = δ₁` with exponential holding time density `p(x) = e^{-x}`:
   explicit Laplace transforms `(3.18)`, `A(τ)` (`(3.19)`), `τ(t) = A†(t)` (`(3.20)`),
   `F̄_t(q) = t/(q + 1) + (1 - t)` on `(0, 1]` (`solutions.tex:283-288`), measure representation
   `F_t = (1 - t) δ₀ + t Exp(1)` on `(0, 1]` and `F_t = Exp(1)` on `(1, ∞)`, and stationarity of
   `u(x, τ) = e^{-x}` for `(1.3)`.
5. **Unconditional Non-Vacuity Witnesses**:
   Explicit joint witnesses for `kolmogorov_forward_eq_of_asymptotic_balance`
   (`exists_asymptotic_balance_witness`), `tendsto_strongSolution_rescaled_of_tendsto`
   (`exists_tendsto_strongSolution_rescaled_witness`), Remark 7
   (`exists_strictMono_near_zero_witness`), and the expected renewals identity `(1.6)`
   (`exists_renewalCountNat_eq_expectedRenewals_witness`).
-/

public section

open MeasureTheory Set Filter Topology TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_1807_01819

/-! ## Section 1: Sharp Continuity Characterization for Theorem 4(3) (`solutions.tex:198, 257`) -/

/-- For `t > 0` and `q > 0`, `s ↦ renewalScaledLaplace P F₀ s q` is continuous at `t` if and only if
the intrinsic renewal time scale `τ(s) = A†(s)` is continuous at `t`. -/
theorem continuousAt_renewalScaledLaplace_iff {P F₀ : Measure ℝ≥0}
    [IsProbabilityMeasure P] [IsProbabilityMeasure F₀] (hP0 : P {0} < 1)
    {t q : ℝ} (ht : 0 < t) (hq : 0 < q) :
    ContinuousAt (fun s ↦ renewalScaledLaplace P F₀ s q) t ↔
      ContinuousAt (renewalTimeScale P F₀) t := by
  let c : ℝ := 1 - laplaceTransform P q
  have hc_pos : 0 < c := sub_pos.mpr (laplaceTransform_lt_one_of_singleton_zero_lt_one hP0 hq)
  let I : ℝ → ℝ := fun s ↦ ∫ r in Ici s, Real.exp (-q * renewalTimeScale P F₀ r)
  have hI_cont : ContinuousAt I t :=
    (continuousOn_integral_exp_neg_mul_renewalTimeScale (F₀ := F₀) hP0 hq).continuousAt
      (Ici_mem_nhds ht)
  have hI_pos : 0 < I t := integral_exp_neg_mul_renewalTimeScale_pos (F₀ := F₀) hP0 ht.le hq
  have hfactor : (fun s ↦ renewalScaledLaplace P F₀ s q) =
      fun s ↦ c * Real.exp (q * renewalTimeScale P F₀ s) * I s := by
    ext s
    rw [renewalScaledLaplace_of_pos P F₀ s hq, mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun _ _ ↦ ?_
    rw [← Real.exp_add]; congr 1; ring
  constructor
  · intro hcont
    have hexp_eq : ∀ᶠ s in 𝓝 t,
        Real.exp (q * renewalTimeScale P F₀ s) =
          renewalScaledLaplace P F₀ s q / (c * I s) := by
      filter_upwards [hI_cont.eventually (Ioi_mem_nhds hI_pos)] with s hsI
      have hden : c * I s ≠ 0 := (mul_pos hc_pos hsI).ne'
      have hfs : renewalScaledLaplace P F₀ s q = c * Real.exp (q * renewalTimeScale P F₀ s) * I s :=
        congr_fun hfactor s
      rw [hfs]
      field_simp [hden]
    have hexp_cont : ContinuousAt (fun s ↦ Real.exp (q * renewalTimeScale P F₀ s)) t :=
      (hcont.div (continuousAt_const.mul hI_cont) (mul_pos hc_pos hI_pos).ne').congr
        (hexp_eq.mono fun _ h ↦ h.symm)
    have hlog_cont : ContinuousAt (fun s ↦ Real.log (Real.exp (q * renewalTimeScale P F₀ s)) / q)
        t :=
      (hexp_cont.log (Real.exp_pos _).ne').div_const q
    refine hlog_cont.congr (Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [Real.log_exp, mul_div_cancel_left₀ _ hq.ne']
  · intro hτ_cont
    rw [hfactor]
    have hexp_cont : ContinuousAt (fun s ↦ Real.exp (q * renewalTimeScale P F₀ s)) t :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.comp hτ_cont
    exact (continuousAt_const.mul hexp_cont).mul hI_cont

/-- Weak-topology continuity characterization of `t ↦ F_t` on `(0, ∞)` (`solutions.tex:198, 257`):
for `t > 0`, `s ↦ renewalScaledProbMeasure P F₀ hP0 (max s 0)` is continuous at `t` in
`ProbabilityMeasure ℝ≥0` if and only if `A†` is continuous at `t`. -/
theorem continuousAt_renewalScaledProbMeasure_iff {P F₀ : Measure ℝ≥0}
    [IsProbabilityMeasure P] [IsProbabilityMeasure F₀] (hP0 : P {0} < 1)
    {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s : ℝ ↦ renewalScaledProbMeasure P F₀ hP0 (le_max_right s 0)) t ↔
      ContinuousAt (renewalTimeScale P F₀) t := by
  constructor
  · intro hcont
    have hlap1 : ContinuousAt (fun s : ℝ ↦ renewalScaledLaplace P F₀ s 1) t := by
      have h1 : ContinuousAt
          (fun s : ℝ ↦ laplaceTransform
            (renewalScaledProbMeasure P F₀ hP0 (le_max_right s 0) : Measure ℝ≥0) 1) t :=
        tendsto_laplaceTransform_of_tendsto hcont.tendsto zero_le_one
      refine h1.congr ?_
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [renewalScaledProbMeasure_toMeasure,
        laplaceTransform_renewalScaledMeasure (F₀ := F₀) hP0 (le_max_right s 0) zero_le_one,
        max_eq_left (le_of_lt hs)]
    exact (continuousAt_renewalScaledLaplace_iff (F₀ := F₀) hP0 ht zero_lt_one).mp hlap1
  · intro hτ_cont
    refine tendsto_of_tendsto_laplaceTransform fun q hq ↦ ?_
    have hcont_q : ContinuousAt (fun s : ℝ ↦ renewalScaledLaplace P F₀ s q) t :=
      (continuousAt_renewalScaledLaplace_iff (F₀ := F₀) hP0 ht hq).mpr hτ_cont
    have hrew : (fun s : ℝ ↦ laplaceTransform
        (renewalScaledProbMeasure P F₀ hP0 (le_max_right s 0) : Measure ℝ≥0) q) =ᶠ[𝓝 t]
        fun s : ℝ ↦ renewalScaledLaplace P F₀ s q := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [renewalScaledProbMeasure_toMeasure,
        laplaceTransform_renewalScaledMeasure (F₀ := F₀) hP0 (le_max_right s 0) hq.le,
        max_eq_left (le_of_lt hs)]
    have hval : laplaceTransform
        (renewalScaledProbMeasure P F₀ hP0 (le_max_right t 0) : Measure ℝ≥0) q =
        renewalScaledLaplace P F₀ t q := by
      rw [renewalScaledProbMeasure_toMeasure,
        laplaceTransform_renewalScaledMeasure (F₀ := F₀) hP0 (le_max_right t 0) hq.le,
        max_eq_left ht.le]
    rw [hval]
    exact hcont_q.tendsto.congr' hrew.symm

/-- If `A(τ)` is strictly increasing on `{τ ≥ 0 | 0 < A(τ)}`, then its generalized inverse
`τ(t) = A†(t)` is continuous on `(0, ∞)` (`solutions.tex:257`). -/
theorem strictMonoOn_delayedRenewalCDF_imp_continuousOn_renewalTimeScale {P F₀ : Measure ℝ≥0}
    [IsProbabilityMeasure P] [IsProbabilityMeasure F₀] (hP0 : P {0} < 1)
    (hstrict : StrictMonoOn (delayedRenewalCDF P F₀)
      {τ : ℝ | 0 ≤ τ ∧ 0 < delayedRenewalCDF P F₀ τ}) :
    ContinuousOn (renewalTimeScale P F₀) (Ioi 0) := by
  let A := delayedRenewalCDF P F₀
  let τ := renewalTimeScale P F₀
  have hA_mono : Monotone A := monotone_delayedRenewalCDF hP0
  have hA_top : Tendsto A atTop atTop := tendsto_delayedRenewalCDF_atTop hP0
  have hτ_mono : Monotone τ := fun _ _ hxy ↦ by
    dsimp [τ]; rw [renewalTimeScale_def, renewalTimeScale_def]
    exact monotone_generalizedInverse hA_top hxy
  intro t ht
  have ht0 : 0 < t := ht
  have hcontAt : ContinuousAt τ t := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hτ_rc : ContinuousWithinAt τ (Ici t) t := by
      have hEq : τ = generalizedInverse A := funext (renewalTimeScale_def P F₀)
      rw [hEq]
      exact continuousWithinAt_generalizedInverse_Ici (hA_mono.monotoneOn _) hA_top t
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp hτ_rc ε hε
    have hτ_nn : 0 ≤ τ t := by
      dsimp [τ]; rw [renewalTimeScale_def]; exact generalizedInverse_nonneg _ t
    by_cases hτ_zero : τ t = 0
    · refine ⟨δ₁, hδ₁_pos, fun s hs ↦ ?_⟩
      rcases le_total t s with hts | hst
      · exact hδ₁ hts hs
      · have hs_le : τ s ≤ τ t := hτ_mono hst
        have hs_nn : 0 ≤ τ s := by
          dsimp [τ]; rw [renewalTimeScale_def]; exact generalizedInverse_nonneg _ s
        rw [Real.dist_eq, show τ s = 0 by linarith, hτ_zero, sub_self, abs_zero]
        exact hε
    · have hτ_pos : 0 < τ t := lt_of_le_of_ne hτ_nn (Ne.symm hτ_zero)
      let a : ℝ := max 0 (τ t - ε / 2)
      have ha_nn : 0 ≤ a := le_max_left _ _
      have ha_lt : a < τ t := max_lt hτ_pos (by linarith)
      have hAa_le : A a ≤ t := by
        by_contra hgt
        have hle : τ t ≤ a := by
          dsimp [τ]; rw [renewalTimeScale_def]
          exact generalizedInverse_le_of_lt ha_nn (lt_of_not_ge hgt)
        linarith
      have hAa_lt : A a < t := by
        rcases eq_or_lt_of_le hAa_le with hEq | hlt
        · exfalso
          let m : ℝ := (a + τ t) / 2
          have ham : a < m := by dsimp [m]; linarith
          have hmτ : m < τ t := by dsimp [m]; linarith
          have ha_mem : a ∈ {x : ℝ | 0 ≤ x ∧ 0 < A x} := ⟨ha_nn, by linarith⟩
          have hm_mem : m ∈ {x : ℝ | 0 ≤ x ∧ 0 < A x} :=
            ⟨by linarith, lt_of_lt_of_le (by linarith : 0 < A a) (hA_mono ham.le)⟩
          have hAm_gt : t < A m := hEq ▸ hstrict ha_mem hm_mem ham
          have hle : τ t ≤ m := by
            dsimp [τ]; rw [renewalTimeScale_def]
            exact generalizedInverse_le_of_lt (by linarith) hAm_gt
          linarith
        · exact hlt
      let δ : ℝ := min δ₁ (t - A a)
      have hδ_pos : 0 < δ := lt_min hδ₁_pos (sub_pos.mpr hAa_lt)
      refine ⟨δ, hδ_pos, fun s hs ↦ ?_⟩
      rcases le_total t s with hts | hst
      · exact hδ₁ hts (lt_of_lt_of_le hs (min_le_left _ _))
      · have hdist_s : t - s < t - A a := by
          have h1 : |s - t| < t - A a := lt_of_lt_of_le (Real.dist_eq s t ▸ hs) (min_le_right _ _)
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)] at h1
          exact h1
        have hAa_lt_s : A a < s := by linarith
        have ha_le_τs : a ≤ τ s := by
          dsimp [τ]; rw [renewalTimeScale_def, generalizedInverse_def]
          have hne : {r : ℝ | 0 ≤ r ∧ s < A r}.Nonempty := by
            obtain ⟨r, hr0, hrs⟩ := ((eventually_ge_atTop (0 : ℝ)).and
              (hA_top.eventually (eventually_gt_atTop s))).exists
            exact ⟨r, hr0, hrs⟩
          refine le_csInf hne fun r hr ↦ ?_
          by_contra hlt
          have hAr_le : A r ≤ A a := hA_mono (le_of_not_ge hlt)
          linarith [hr.2]
        have hτs_le : τ s ≤ τ t := hτ_mono hst
        have hτs_ge : τ t - ε / 2 ≤ τ s := (le_max_right 0 (τ t - ε / 2)).trans ha_le_τs
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hτs_le)]
        linarith
  exact hcontAt.continuousWithinAt

/-- **Theorem 4(3)** (amended to match the paper's proof at `solutions.tex:198, 257`):
if `A(τ)` is strictly increasing on `{τ ≥ 0 | 0 < A(τ)}` (in particular, if `A(τ)` is strictly
increasing on `[0, ∞)`), then `t ↦ F_t` is weakly continuous on `(0, ∞)` in
`ProbabilityMeasure ℝ≥0`. -/
theorem continuousOn_renewalScaledProbMeasure_of_strictMonoOn_delayedRenewalCDF
    {P F₀ : Measure ℝ≥0} [IsProbabilityMeasure P] [IsProbabilityMeasure F₀] (hP0 : P {0} < 1)
    (hstrict : StrictMonoOn (delayedRenewalCDF P F₀)
      {τ : ℝ | 0 ≤ τ ∧ 0 < delayedRenewalCDF P F₀ τ}) :
    ContinuousOn (fun t : ℝ ↦ renewalScaledProbMeasure P F₀ hP0 (le_max_right t 0)) (Ioi 0) := by
  have hτ_cont := strictMonoOn_delayedRenewalCDF_imp_continuousOn_renewalTimeScale (F₀ := F₀) hP0
    hstrict
  intro t ht
  exact ((continuousAt_renewalScaledProbMeasure_iff (F₀ := F₀) hP0 ht).mpr
    (hτ_cont.continuousAt (Ioi_mem_nhds ht))).continuousWithinAt

private lemma conv_apply_eq_lintegral (μ ν : Measure ℝ≥0) [SFinite ν]
    {s : Set ℝ≥0} (hs : MeasurableSet s) :
    (μ ∗ ν) s = ∫⁻ x, ν ((fun y ↦ x + y) ⁻¹' s) ∂μ := by
  rw [Measure.conv, Measure.map_apply measurable_add hs,
    Measure.prod_apply (hs.preimage measurable_add)]
  rfl

private lemma measurable_measure_preimage_add_left (ν : Measure ℝ≥0) [SFinite ν]
    {s : Set ℝ≥0} (hs : MeasurableSet s) :
    Measurable fun x : ℝ≥0 ↦ ν ((fun y ↦ x + y) ⁻¹' s) :=
  measurable_measure_prodMk_left (hs.preimage measurable_add)

/-! ## Section 2: Counterexample to Literal Theorem 4(3) (`README.md ## Formalization Notes`) -/

/-- Counterexample initial distribution `F₀ = Unif([0, 1])` on `ℝ≥0`
(`solutions.tex:198`, `README.md` (`## Formalization Notes`)). -/
noncomputable def counterexampleF0 : Measure ℝ≥0 :=
  nnvolume.restrict (Iic 1)

theorem counterexampleF0_def : counterexampleF0 = nnvolume.restrict (Iic 1) := by rfl

/-- Counterexample nondefective holding time measure `P = δ₂` on `ℝ≥0`
(`solutions.tex:198`, `README.md` (`## Formalization Notes`)). -/
noncomputable def counterexampleP : Measure ℝ≥0 :=
  Measure.dirac 2

theorem counterexampleP_def : counterexampleP = Measure.dirac 2 := by rfl

instance instIsProbabilityMeasureCounterexampleF0 : IsProbabilityMeasure counterexampleF0 := by
  refine ⟨?_⟩
  rw [counterexampleF0_def, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    nnvolume_Iic, ENNReal.coe_one]

instance instIsProbabilityMeasureCounterexampleP : IsProbabilityMeasure counterexampleP := by
  rw [counterexampleP_def]
  infer_instance

theorem counterexampleP_singleton_zero_lt_one : counterexampleP {0} < 1 := by
  rw [counterexampleP_def, Measure.dirac_apply' _ (measurableSet_singleton 0)]
  have hne : (2 : ℝ≥0) ≠ 0 := by norm_num
  simp [hne]

private lemma convolutionPower_dirac (a : ℝ≥0) (n : ℕ) :
    (Measure.dirac a).convolutionPower n = Measure.dirac (n * a) := by
  induction n with
  | zero => simp [Measure.convolutionPower_zero]
  | succ n ih =>
    rw [Measure.convolutionPower_succ, ih, Measure.dirac_conv_dirac]
    congr 1; push_cast; ring

private lemma delayedRenewalCDF_counterexample (τ : ℝ) (hτ : 0 ≤ τ) :
    delayedRenewalCDF counterexampleP counterexampleF0 τ =
      (Nat.floor (τ / 2) : ℝ) + min (τ - 2 * (Nat.floor (τ / 2) : ℝ)) 1 := by
  rw [delayedRenewalCDF_of_nonneg _ _ hτ, delayedRenewalMeasure_def, counterexampleP_def,
    counterexampleF0_def]
  have hconv : (nnvolume.restrict (Iic (1 : ℝ≥0)) ∗ (Measure.dirac (2 : ℝ≥0)).renewalMeasure)
      (Iic τ.toNNReal) =
      ∑' n : ℕ, (nnvolume.restrict (Iic (1 : ℝ≥0)))
        ((fun x : ℝ≥0 ↦ x + (n : ℝ≥0) * 2) ⁻¹' Iic τ.toNNReal) := by
    rw [conv_apply_eq_lintegral _ _ measurableSet_Iic, Measure.renewalMeasure_def]
    have hsum : ∀ x : ℝ≥0,
        (Measure.sum (Measure.dirac (2 : ℝ≥0)).convolutionPower)
          ((fun y : ℝ≥0 ↦ x + y) ⁻¹' Iic τ.toNNReal) =
        ∑' n : ℕ, Set.indicator
          ((fun x' : ℝ≥0 ↦ x' + (n : ℝ≥0) * 2) ⁻¹' Iic τ.toNNReal) (1 : ℝ≥0 → ℝ≥0∞) x := by
      intro x
      have hmy : MeasurableSet ((fun y : ℝ≥0 ↦ x + y) ⁻¹' Iic τ.toNNReal) :=
        measurableSet_Iic.preimage (by fun_prop)
      rw [Measure.sum_apply _ hmy]
      refine tsum_congr fun n ↦ ?_
      rw [convolutionPower_dirac, Measure.dirac_apply' _ hmy]
      rfl
    simp_rw [hsum]
    have hmx : ∀ n : ℕ,
        MeasurableSet ((fun x' : ℝ≥0 ↦ x' + (n : ℝ≥0) * 2) ⁻¹' Iic τ.toNNReal) :=
      fun n ↦ measurableSet_Iic.preimage (by fun_prop)
    rw [lintegral_tsum fun n ↦ (measurable_one.indicator (hmx n)).aemeasurable]
    refine tsum_congr fun n ↦ ?_
    exact lintegral_indicator_one (hmx n)
  have hterm : ∀ n : ℕ,
      (nnvolume.restrict (Iic (1 : ℝ≥0)))
        ((fun x : ℝ≥0 ↦ x + (n : ℝ≥0) * 2) ⁻¹' Iic τ.toNNReal) =
      ENNReal.ofReal (if (n : ℝ) * 2 ≤ τ then min (τ - 2 * (n : ℝ)) 1 else 0) := by
    intro n
    rw [Measure.restrict_apply (measurableSet_Iic.preimage (by fun_prop))]
    by_cases hn : (n : ℝ) * 2 ≤ τ
    · simp only [hn, ↓reduceIte]
      have hset : (fun x : ℝ≥0 ↦ x + (n : ℝ≥0) * 2) ⁻¹' Iic τ.toNNReal ∩ Iic (1 : ℝ≥0) =
          Iic (min (τ - 2 * (n : ℝ)) 1).toNNReal := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_Iic]
        have hsub : 0 ≤ τ - 2 * (n : ℝ) := by linarith
        have hmin_nn : 0 ≤ min (τ - 2 * (n : ℝ)) 1 := le_min hsub zero_le_one
        have h1 : x + (n : ℝ≥0) * 2 ≤ τ.toNNReal ↔ (x : ℝ) + (n : ℝ) * 2 ≤ τ := by
          rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast,
            NNReal.coe_ofNat, Real.coe_toNNReal τ hτ]
        have h2 : x ≤ (1 : ℝ≥0) ↔ (x : ℝ) ≤ 1 := by
          rw [← NNReal.coe_le_coe, NNReal.coe_one]
        have h3 : x ≤ (min (τ - 2 * (n : ℝ)) 1).toNNReal ↔
            (x : ℝ) ≤ min (τ - 2 * (n : ℝ)) 1 := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hmin_nn]
        rw [h1, h2, h3, le_min_iff]
        constructor <;> intro ⟨ha, hb⟩ <;> exact ⟨by linarith, by linarith⟩
      rw [hset, nnvolume_Iic, ENNReal.ofReal]
    · simp only [hn, ↓reduceIte]
      have hemp : (fun x : ℝ≥0 ↦ x + (n : ℝ≥0) * 2) ⁻¹' Iic τ.toNNReal ∩ Iic (1 : ℝ≥0) = ∅ := by
        ext x; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
        rintro ⟨h1, _⟩
        have h1' : (x : ℝ) + (n : ℝ) * 2 ≤ τ := by
          have := NNReal.coe_le_coe.mpr h1
          simpa [Real.coe_toNNReal τ hτ] using this
        linarith [x.coe_nonneg]
      rw [hemp, measure_empty, ENNReal.ofReal_zero]
  let k : ℕ := Nat.floor (τ / 2)
  have hk_le : (k : ℝ) * 2 ≤ τ := by
    have := Nat.floor_le (div_nonneg hτ zero_le_two)
    dsimp [k]; linarith
  have hk_lt : τ < ((k : ℝ) + 1) * 2 := by
    have := Nat.lt_floor_add_one (τ / 2)
    dsimp [k]; linarith
  have hsum_eq : (∑' n : ℕ, (nnvolume.restrict (Iic (1 : ℝ≥0)))
        ((fun x : ℝ≥0 ↦ x + (n : ℝ≥0) * 2) ⁻¹' Iic τ.toNNReal)) =
      ∑ n ∈ Finset.range (k + 1),
        ENNReal.ofReal (if (n : ℝ) * 2 ≤ τ then min (τ - 2 * (n : ℝ)) 1 else 0) := by
    simp_rw [hterm]
    refine tsum_eq_sum fun n hn ↦ ?_
    have hge : k + 1 ≤ n := not_lt.mp (Finset.mem_range.not.mp hn)
    have hnot : ¬ (n : ℝ) * 2 ≤ τ := by
      have : ((k : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hge
      linarith
    simp [hnot]
  rw [measureReal_def, hconv, hsum_eq, Finset.sum_range_succ]
  have hprev : ∑ n ∈ Finset.range k,
        ENNReal.ofReal (if (n : ℝ) * 2 ≤ τ then min (τ - 2 * (n : ℝ)) 1 else 0) =
      (k : ℝ≥0∞) := by
    have heach : ∀ n ∈ Finset.range k,
        ENNReal.ofReal (if (n : ℝ) * 2 ≤ τ then min (τ - 2 * (n : ℝ)) 1 else 0) = 1 := by
      intro n hn
      have hn_lt : n + 1 ≤ k := Finset.mem_range.mp hn
      have hn_le : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hn_lt
      have hle : (n : ℝ) * 2 ≤ τ := by linarith
      simp only [hle, ↓reduceIte, min_eq_right (by linarith : 1 ≤ τ - 2 * (n : ℝ)),
        ENNReal.ofReal_one]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [hprev]
  simp only [hk_le, ↓reduceIte]
  rw [ENNReal.toReal_add (ENNReal.natCast_ne_top k) ENNReal.ofReal_ne_top,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal (le_min (by linarith) zero_le_one)]

/-- Explicit generalized inverse `A†(t) = t + ⌊t⌋` for the counterexample `(Unif([0, 1]), δ₂)`. -/
theorem renewalTimeScale_counterexample {t : ℝ} (ht : 0 ≤ t) :
    renewalTimeScale counterexampleP counterexampleF0 t = t + (Nat.floor t : ℝ) := by
  rw [renewalTimeScale_def, generalizedInverse_def]
  let k : ℕ := Nat.floor t
  have hk_le : (k : ℝ) ≤ t := Nat.floor_le ht
  have hk_lt : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := min (ε / 2) (((k : ℝ) + 1 - t) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hk_lt))
    let s : ℝ := t + (k : ℝ) + δ
    have hs_nn : 0 ≤ s := by dsimp [s]; positivity
    have hfloor_s : Nat.floor (s / 2) = k := by
      rw [Nat.floor_eq_iff (by positivity)]
      have hδ_le : δ ≤ ((k : ℝ) + 1 - t) / 2 := min_le_right _ _
      constructor <;> dsimp [s] <;> linarith
    have hAs : delayedRenewalCDF counterexampleP counterexampleF0 s = t + δ := by
      rw [delayedRenewalCDF_counterexample s hs_nn, hfloor_s]
      have hδ_le : δ ≤ ((k : ℝ) + 1 - t) / 2 := min_le_right _ _
      have hmin : min (s - 2 * (k : ℝ)) 1 = s - 2 * (k : ℝ) :=
        min_eq_left (by dsimp [s]; linarith)
      rw [hmin]; dsimp [s]; ring
    have hmem : s ∈ {r : ℝ | 0 ≤ r ∧ t < delayedRenewalCDF counterexampleP counterexampleF0 r} :=
      ⟨hs_nn, by linarith⟩
    have hinf : sInf {r : ℝ | 0 ≤ r ∧ t < delayedRenewalCDF counterexampleP counterexampleF0 r} ≤
        s := csInf_le ⟨0, fun _ hr ↦ hr.1⟩ hmem
    have hδ_ε : δ ≤ ε / 2 := min_le_left _ _
    dsimp [s] at hinf; linarith
  · have hne :
        {r : ℝ | 0 ≤ r ∧ t < delayedRenewalCDF counterexampleP counterexampleF0 r}.Nonempty := by
      obtain ⟨r, hr0, hrt⟩ := ((eventually_ge_atTop (0 : ℝ)).and
        ((tendsto_delayedRenewalCDF_atTop (F₀ := counterexampleF0)
          counterexampleP_singleton_zero_lt_one).eventually (eventually_gt_atTop t))).exists
      exact ⟨r, hr0, hrt⟩
    refine le_csInf hne fun r hr ↦ ?_
    have hr2 : t < delayedRenewalCDF counterexampleP counterexampleF0 r := hr.2
    rw [delayedRenewalCDF_counterexample r hr.1] at hr2
    set m : ℕ := Nat.floor (r / 2)
    have hm_le : (m : ℝ) * 2 ≤ r := by
      have := Nat.floor_le (div_nonneg hr.1 zero_le_two); linarith
    have hkm : k ≤ m := by
      by_contra hlt
      have hm_lt : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (not_le.mp hlt : m + 1 ≤ k)
      have hmin_le : min (r - 2 * (m : ℝ)) 1 ≤ 1 := min_le_right _ _
      linarith
    rcases eq_or_lt_of_le hkm with hkm_eq | hkm_lt
    · have hkm_r : (k : ℝ) = (m : ℝ) := by exact_mod_cast hkm_eq
      have hmin_le : min (r - 2 * (m : ℝ)) 1 ≤ r - 2 * (m : ℝ) := min_le_left _ _
      linarith
    · have hm_ge : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (hkm_lt : k + 1 ≤ m)
      linarith

/-- For the counterexample `(Unif([0, 1]), δ₂)`, `A†(t) = t + ⌊t⌋` is strictly increasing on
`[0, ∞)` (satisfying the literal hypothesis of Theorem 4(3) at `solutions.tex:198`). -/
theorem strictMonoOn_renewalTimeScale_counterexample :
    StrictMonoOn (renewalTimeScale counterexampleP counterexampleF0) (Ici 0) := by
  intro a ha b hb hab
  rw [renewalTimeScale_counterexample ha, renewalTimeScale_counterexample hb]
  have hfl : (Nat.floor a : ℝ) ≤ (Nat.floor b : ℝ) :=
    Nat.cast_le.mpr (Nat.floor_mono hab.le)
  linarith

/-- `A†` for the counterexample `(Unif([0, 1]), δ₂)` has a jump discontinuity at `t = 1 > 0`. -/
theorem not_continuousAt_renewalTimeScale_counterexample_one :
    ¬ ContinuousAt (renewalTimeScale counterexampleP counterexampleF0) 1 := by
  intro hcont
  let s : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hs_lim : Tendsto s atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
        fun n ↦ by dsimp [Function.comp]; push_cast; ring
    simpa [s] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have hval : ∀ n : ℕ, renewalTimeScale counterexampleP counterexampleF0 (s n) = s n := fun n ↦ by
    have hs_nn : 0 ≤ s n := by
      dsimp [s]
      have h1 : 1 / ((n : ℝ) + 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith
    have hs_lt : s n < 1 := by dsimp [s]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
    have hfl : Nat.floor (s n) = 0 := Nat.floor_eq_zero.mpr hs_lt
    rw [renewalTimeScale_counterexample hs_nn, hfl, Nat.cast_zero, add_zero]
  have h1 : Tendsto (fun n ↦ renewalTimeScale counterexampleP counterexampleF0 (s n))
      atTop (𝓝 1) := by
    simpa [hval] using hs_lim
  have h2 : Tendsto (fun n ↦ renewalTimeScale counterexampleP counterexampleF0 (s n)) atTop
      (𝓝 (renewalTimeScale counterexampleP counterexampleF0 1)) := hcont.tendsto.comp hs_lim
  have hEq := tendsto_nhds_unique h1 h2
  have hτ1 : renewalTimeScale counterexampleP counterexampleF0 1 = 2 := by
    rw [renewalTimeScale_counterexample zero_le_one, Nat.floor_one, Nat.cast_one]; norm_num
  linarith

/-- Discontinuity of `t ↦ F̄_t(1)` at `t = 1 > 0` for the counterexample `(Unif([0, 1]), δ₂)`. -/
theorem not_continuousAt_renewalScaledLaplace_counterexample_one :
    ¬ ContinuousAt (fun t ↦ renewalScaledLaplace counterexampleP counterexampleF0 t 1) 1 := fun h ↦
  not_continuousAt_renewalTimeScale_counterexample_one
    ((continuousAt_renewalScaledLaplace_iff (F₀ := counterexampleF0)
      counterexampleP_singleton_zero_lt_one zero_lt_one zero_lt_one).mp h)

/-- **Formal disproof of the literal hypothesis of Theorem 4(3)** (`solutions.tex:198`,
`README.md` (`## Formalization Notes`)): there exist nondefective `P ∈ 𝒫(ℝ⁺)` (`P {0} < 1`) and
`F₀ ∈ 𝒫(ℝ⁺)` such that `A†` is strictly increasing on `[0, ∞)` (hence on `(0, ∞)`), yet
`t ↦ F_t` is not continuous at `t = 1 > 0` in `ProbabilityMeasure ℝ≥0` under the weak topology. -/
theorem counterexample_literal_theorem4_part3 :
    ∃ (P F₀ : Measure ℝ≥0) (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure F₀)
      (hP0 : P {0} < 1),
      StrictMonoOn (renewalTimeScale P F₀) (Ici 0) ∧
      ¬ ContinuousOn
        (fun t : ℝ ↦ renewalScaledProbMeasure P F₀ hP0 (le_max_right t 0)) (Ioi 0) := by
  refine ⟨counterexampleP, counterexampleF0, inferInstance, inferInstance,
    counterexampleP_singleton_zero_lt_one, strictMonoOn_renewalTimeScale_counterexample, ?_⟩
  intro hcont
  have h1 : ContinuousAt (fun t : ℝ ↦ renewalScaledProbMeasure counterexampleP counterexampleF0
      counterexampleP_singleton_zero_lt_one (le_max_right t 0)) 1 :=
    hcont.continuousAt (Ioi_mem_nhds zero_lt_one)
  exact not_continuousAt_renewalTimeScale_counterexample_one
    ((continuousAt_renewalScaledProbMeasure_iff (F₀ := counterexampleF0)
      counterexampleP_singleton_zero_lt_one zero_lt_one).mp h1)

/-! ## Section 3: Remark 6 (Càdlàg vs. Càglàd Quantile) and Remark 7 (Sufficient Condition) -/

/-- The traditional statistical quantile (left-continuous generalized inverse)
`f⁻(t) = inf {s ≥ 0 | f(s) ≥ t}` (`solutions.tex:204-206`, Remark 6). -/
noncomputable def leftQuantile (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ t ≤ f s}

theorem leftQuantile_def (f : ℝ → ℝ) (t : ℝ) :
    leftQuantile f t = sInf {s : ℝ | 0 ≤ s ∧ t ≤ f s} := by rfl

/-- **Remark 6** (`solutions.tex:204-206`): For any nondecreasing `f` with `f(s) → ∞`,
`leftQuantile f` is left-continuous (càglàd) at every `t : ℝ`, whereas `generalizedInverse f` is
right-continuous (càdlàg), and `leftQuantile f t ≤ generalizedInverse f t` with equality at every
continuity point of `generalizedInverse f`. -/
theorem continuousWithinAt_leftQuantile_Iic {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Ici 0))
    (hf_top : Tendsto f atTop atTop) (t : ℝ) :
    ContinuousWithinAt (leftQuantile f) (Iic t) t := by
  have hne : ∀ q : ℝ, {s : ℝ | 0 ≤ s ∧ q ≤ f s}.Nonempty := fun q ↦ by
    obtain ⟨s, hs0, hsq⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      (hf_top.eventually (eventually_ge_atTop q))).exists
    exact ⟨s, hs0, hsq⟩
  have hmono : Monotone (leftQuantile f) := fun a b hab ↦
    csInf_le_csInf ⟨0, fun _ h ↦ h.1⟩ (hne b) fun _ h ↦ ⟨h.1, hab.trans h.2⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let s₀ := leftQuantile f t
  have hs₀_nn : 0 ≤ s₀ := le_csInf (hne t) fun _ h ↦ h.1
  by_cases hs₀_zero : s₀ = 0
  · refine ⟨1, zero_lt_one, fun q hq _ ↦ ?_⟩
    have hq_nn : 0 ≤ leftQuantile f q := le_csInf (hne q) fun _ h ↦ h.1
    have hq_le : leftQuantile f q ≤ s₀ := hmono hq
    have ht_zero : leftQuantile f t = 0 := hs₀_zero
    rw [Real.dist_eq, show leftQuantile f q = 0 by linarith, ht_zero, sub_self, abs_zero]
    exact hε
  · have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀_nn (Ne.symm hs₀_zero)
    let a : ℝ := max 0 (s₀ - ε / 2)
    have ha_nn : 0 ≤ a := le_max_left _ _
    have ha_lt : a < s₀ := max_lt hs₀_pos (by linarith)
    have hfa_lt : f a < t := by
      by_contra hge
      have hle : s₀ ≤ a := csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨ha_nn, le_of_not_gt hge⟩
      linarith
    refine ⟨t - f a, sub_pos.mpr hfa_lt, fun q hq hdist ↦ ?_⟩
    have hq_le : leftQuantile f q ≤ s₀ := hmono hq
    have hfa_lt_q : f a < q := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hq)] at hdist
      linarith
    have ha_le : a ≤ leftQuantile f q := by
      refine le_csInf (hne q) fun r hr ↦ ?_
      by_contra hlt
      have hfr_le : f r ≤ f a := hf_mono hr.1 ha_nn (le_of_not_ge hlt)
      linarith [hr.2]
    have hge : s₀ - ε / 2 ≤ leftQuantile f q := (le_max_right 0 (s₀ - ε / 2)).trans ha_le
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hq_le)]
    linarith

/-- **Remark 6 (comparison with `generalizedInverse`)** (`solutions.tex:204-206`):
`leftQuantile f t ≤ generalizedInverse f t` everywhere, and they agree at every continuity point
of `generalizedInverse f`. -/
theorem leftQuantile_eq_generalizedInverse_of_continuousAt {f : ℝ → ℝ}
    (hf_top : Tendsto f atTop atTop) {t : ℝ} (hcont : ContinuousAt (generalizedInverse f) t) :
    leftQuantile f t = generalizedInverse f t := by
  have hne : ∀ q : ℝ, {s : ℝ | 0 ≤ s ∧ q < f s}.Nonempty := fun q ↦ by
    obtain ⟨s, hs0, hsq⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      (hf_top.eventually (eventually_gt_atTop q))).exists
    exact ⟨s, hs0, hsq⟩
  have hle : leftQuantile f t ≤ generalizedInverse f t := by
    rw [leftQuantile_def, generalizedInverse_def]
    exact csInf_le_csInf ⟨0, fun _ h ↦ h.1⟩ (hne t) fun _ h ↦ ⟨h.1, h.2.le⟩
  have hge : generalizedInverse f t ≤ leftQuantile f t := by
    have hstep : ∀ q < t, generalizedInverse f q ≤ leftQuantile f t := fun q hqt ↦ by
      rw [generalizedInverse_def, leftQuantile_def]
      refine csInf_le_csInf ⟨0, fun _ h ↦ h.1⟩ ?_ fun _ h ↦ ⟨h.1, lt_of_lt_of_le hqt h.2⟩
      obtain ⟨s, hs0, hst⟩ := hne t
      exact ⟨s, hs0, hst.le⟩
    let s : ℕ → ℝ := fun n ↦ t - 1 / ((n : ℝ) + 1)
    have hs_lim : Tendsto s atTop (𝓝 t) := by
      simpa [s] using (tendsto_const_nhds (x := t)).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact le_of_tendsto (hcont.tendsto.comp hs_lim)
      (Eventually.of_forall fun n ↦ hstep (s n)
        (by dsimp [s]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]))
  exact le_antisymm hle hge

private lemma convolutionPower_Ioc_pos {P : Measure ℝ≥0} [IsProbabilityMeasure P]
    {ε : ℝ≥0}
    (hP_strict : ∀ a b : ℝ≥0, a < b → b < ε → 0 < P (Ioc a b)) :
    ∀ k : ℕ, 0 < k → ∀ a b : ℝ≥0, a < b → b < (k : ℝ≥0) * ε →
      0 < P.convolutionPower k (Ioc a b) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro a b hab hb
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simpa [Measure.convolutionPower_one] using hP_strict a b hab (by simpa using hb)
    · have hk1 : (0 : ℝ≥0) < ((k + 1 : ℕ) : ℝ≥0) := by positivity
      let a₁ : ℝ≥0 := a / ((k + 1 : ℕ) : ℝ≥0)
      let b₁ : ℝ≥0 := b / ((k + 1 : ℕ) : ℝ≥0)
      have ha₁b₁ : a₁ < b₁ := div_lt_div_of_pos_right hab hk1
      have hb₁_lt : b₁ < ε := by
        dsimp [b₁]; rwa [div_lt_iff₀ hk1, mul_comm]
      have hka₁b₁ : (k : ℝ≥0) * a₁ < (k : ℝ≥0) * b₁ :=
        mul_lt_mul_of_pos_left ha₁b₁ (by positivity)
      have hkb₁_lt : (k : ℝ≥0) * b₁ < (k : ℝ≥0) * ε :=
        mul_lt_mul_of_pos_left hb₁_lt (by positivity)
      have h1 : 0 < P.convolutionPower k (Ioc ((k : ℝ≥0) * a₁) ((k : ℝ≥0) * b₁)) :=
        ih hk_pos _ _ hka₁b₁ hkb₁_lt
      have h2 : 0 < P (Ioc a₁ b₁) := hP_strict a₁ b₁ ha₁b₁ hb₁_lt
      rw [Measure.convolutionPower_succ, conv_apply_eq_lintegral _ _ measurableSet_Ioc]
      have hsub : ∀ x ∈ Ioc ((k : ℝ≥0) * a₁) ((k : ℝ≥0) * b₁),
          Ioc a₁ b₁ ⊆ (fun y : ℝ≥0 ↦ x + y) ⁻¹' Ioc a b := by
        intro x hx y hy
        simp only [mem_preimage, mem_Ioc]
        have hsum_a : (k : ℝ≥0) * a₁ + a₁ = a := by
          dsimp [a₁]; rw [← add_one_mul, Nat.cast_add, Nat.cast_one]
          exact mul_div_cancel₀ a (by positivity)
        have hsum_b : (k : ℝ≥0) * b₁ + b₁ = b := by
          dsimp [b₁]; rw [← add_one_mul, Nat.cast_add, Nat.cast_one]
          exact mul_div_cancel₀ b (by positivity)
        exact ⟨hsum_a ▸ add_lt_add hx.1 hy.1, hsum_b ▸ add_le_add hx.2 hy.2⟩
      have hlow : P (Ioc a₁ b₁) * P.convolutionPower k (Ioc ((k : ℝ≥0) * a₁) ((k : ℝ≥0) * b₁)) ≤
          ∫⁻ x, P ((fun y : ℝ≥0 ↦ x + y) ⁻¹' Ioc a b) ∂P.convolutionPower k := by
        calc P (Ioc a₁ b₁) * P.convolutionPower k (Ioc ((k : ℝ≥0) * a₁) ((k : ℝ≥0) * b₁))
            = ∫⁻ _ in Ioc ((k : ℝ≥0) * a₁) ((k : ℝ≥0) * b₁), P (Ioc a₁ b₁) ∂P.convolutionPower k :=
              (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ x in Ioc ((k : ℝ≥0) * a₁) ((k : ℝ≥0) * b₁),
                P ((fun y : ℝ≥0 ↦ x + y) ⁻¹' Ioc a b) ∂P.convolutionPower k :=
              lintegral_mono_ae
                (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ measure_mono (hsub x hx))
          _ ≤ ∫⁻ x, P ((fun y : ℝ≥0 ↦ x + y) ⁻¹' Ioc a b) ∂P.convolutionPower k :=
              setLIntegral_le_lintegral _ _
      exact lt_of_lt_of_le (ENNReal.mul_pos h2.ne' h1.ne') hlow

/-- **Remark 7** (`solutions.tex:208-209`): If the holding-time distribution `P(x) = P([0, x])` is
strictly increasing on an interval `[0, ε)` about the origin (`ε > 0`), then `P` is nondefective
(`P {0} < 1`), `A(τ)` is strictly increasing on `{τ ≥ 0 | 0 < A(τ)}`, and hence the renewal-scaled
solution `t ↦ F_t` evolves continuously on `(0, ∞)` in `ProbabilityMeasure ℝ≥0`. -/
theorem strictMonoOn_delayedRenewalCDF_of_strictMono_near_zero {P F₀ : Measure ℝ≥0}
    [IsProbabilityMeasure P] [IsProbabilityMeasure F₀]
    {ε : ℝ≥0} (hε : 0 < ε)
    (hP_strict : StrictMonoOn (fun x : ℝ≥0 ↦ P.real (Iic x)) (Iio ε)) :
    P {0} < 1 ∧
      StrictMonoOn (delayedRenewalCDF P F₀) {τ : ℝ | 0 ≤ τ ∧ 0 < delayedRenewalCDF P F₀ τ} := by
  have hIoc_pos : ∀ a b : ℝ≥0, a < b → b < ε → 0 < P (Ioc a b) := fun a b hab hb ↦ by
    have hlt : P.real (Iic a) < P.real (Iic b) := hP_strict (hab.trans hb) hb hab
    have hsplit : Iic b = Iic a ∪ Ioc a b := (Iic_union_Ioc_eq_Iic hab.le).symm
    have hdisj : Disjoint (Iic a) (Ioc a b) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1
    have hadd := measureReal_union hdisj measurableSet_Ioc (measure_ne_top P _) (measure_ne_top P _)
    rw [← hsplit] at hadd
    exact (ENNReal.toReal_pos_iff.mp (by linarith : 0 < P.real (Ioc a b))).1
  have hP0 : P {0} < 1 := by
    have hpos := hIoc_pos 0 (ε / 2) (half_pos hε) (half_lt_self hε)
    have hdisj : Disjoint ({0} : Set ℝ≥0) (Ioc 0 (ε / 2)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ (mem_singleton_iff.mp h1 ▸ h2.1).ne rfl
    have hsum : P {0} + P (Ioc 0 (ε / 2)) ≤ 1 := by
      rw [← measure_union hdisj measurableSet_Ioc]
      exact prob_le_one
    exact lt_of_lt_of_le (ENNReal.lt_add_right (measure_ne_top P _) hpos.ne') hsum
  refine ⟨hP0, ?_⟩
  have hU_Ioc_pos : ∀ u v : ℝ≥0, u < v → 0 < P.renewalMeasure (Ioc u v) := fun u v huv ↦ by
    obtain ⟨k, hk⟩ := exists_nat_gt (v / ε)
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
      rw [hk0, Nat.cast_zero] at hk
      exact (not_lt_of_ge (zero_le : (0 : ℝ≥0) ≤ v / ε)) hk
    have hv_lt : v < (k : ℝ≥0) * ε := by rwa [div_lt_iff₀ hε] at hk
    have hpow := convolutionPower_Ioc_pos hIoc_pos k hk_pos u v huv hv_lt
    refine lt_of_lt_of_le hpow ?_
    rw [Measure.renewalMeasure_def, Measure.sum_apply _ measurableSet_Ioc]
    exact le_tsum (fun i ↦ (P.convolutionPower i) (Ioc u v)) k
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  have hτ₁_nn : 0 ≤ τ₁ := hτ₁.1
  have hτ₂_nn : 0 ≤ τ₂ := hτ₂.1
  have hnn_lt : τ₁.toNNReal < τ₂.toNNReal := (Real.toNNReal_lt_toNNReal_iff (by linarith)).mpr hlt
  have hF0_pos : 0 < F₀ (Iic τ₁.toNNReal) := by
    by_contra h0
    have hF0_zero : F₀ (Iic τ₁.toNNReal) = 0 := le_antisymm (le_of_not_gt h0) zero_le
    have hA0 : delayedRenewalMeasure P F₀ (Iic τ₁.toNNReal) = 0 := by
      rw [delayedRenewalMeasure_def, conv_apply_eq_lintegral _ _ measurableSet_Iic]
      refine (lintegral_eq_zero_iff (measurable_measure_preimage_add_left _
        measurableSet_Iic)).mpr ?_
      have hae : ∀ᵐ x ∂F₀, τ₁.toNNReal < x := by
        rw [ae_iff, show {a : ℝ≥0 | ¬ τ₁.toNNReal < a} = Iic τ₁.toNNReal by ext x; simp]
        exact hF0_zero
      filter_upwards [hae] with x hx
      have hemp : (fun y : ℝ≥0 ↦ x + y) ⁻¹' Iic τ₁.toNNReal = ∅ := by
        ext y; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
        exact fun h ↦ hx.not_ge (le_self_add.trans h)
      rw [hemp, measure_empty]
      rfl
    have hA_zero : delayedRenewalCDF P F₀ τ₁ = 0 := by
      rw [delayedRenewalCDF_of_nonneg P F₀ hτ₁_nn, measureReal_def, hA0, ENNReal.toReal_zero]
    linarith [hτ₁.2]
  have hA_Ioc_pos : 0 < delayedRenewalMeasure P F₀ (Ioc τ₁.toNNReal τ₂.toNNReal) := by
    rw [delayedRenewalMeasure_def, conv_apply_eq_lintegral _ _ measurableSet_Ioc]
    have hpt : ∀ x ∈ Iic τ₁.toNNReal,
        0 < P.renewalMeasure ((fun y : ℝ≥0 ↦ x + y) ⁻¹' Ioc τ₁.toNNReal τ₂.toNNReal) := by
      intro x hx
      have hset : (fun y : ℝ≥0 ↦ x + y) ⁻¹' Ioc τ₁.toNNReal τ₂.toNNReal =
          Ioc (τ₁.toNNReal - x) (τ₂.toNNReal - x) := by
        ext y; simp only [mem_preimage, mem_Ioc]
        have h1 : τ₁.toNNReal < x + y ↔ τ₁.toNNReal - x < y := by
          rw [← NNReal.coe_lt_coe, ← NNReal.coe_lt_coe, NNReal.coe_add, NNReal.coe_sub hx]
          constructor <;> intro h <;> linarith
        have h2 : x + y ≤ τ₂.toNNReal ↔ y ≤ τ₂.toNNReal - x := by
          rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_add,
            NNReal.coe_sub (hx.trans hnn_lt.le)]
          constructor <;> intro h <;> linarith
        exact ⟨fun ⟨ha, hb⟩ ↦ ⟨h1.mp ha, h2.mp hb⟩, fun ⟨ha, hb⟩ ↦ ⟨h1.mpr ha, h2.mpr hb⟩⟩
      rw [hset]
      exact hU_Ioc_pos _ _ (tsub_lt_tsub_right_of_le hx hnn_lt)
    have hpos_res : 0 < ∫⁻ x in Iic τ₁.toNNReal,
        P.renewalMeasure ((fun y : ℝ≥0 ↦ x + y) ⁻¹' Ioc τ₁.toNNReal τ₂.toNNReal) ∂F₀ := by
      rw [lintegral_pos_iff_support (measurable_measure_preimage_add_left _ measurableSet_Ioc)]
      have hsub : Iic τ₁.toNNReal ⊆ Function.support
          (fun x : ℝ≥0 ↦ P.renewalMeasure ((fun y : ℝ≥0 ↦ x + y) ⁻¹'
            Ioc τ₁.toNNReal τ₂.toNNReal)) :=
        fun x hx ↦ (hpt x hx).ne'
      have hF0_res : 0 < (F₀.restrict (Iic τ₁.toNNReal)) (Iic τ₁.toNNReal) := by
        rwa [Measure.restrict_apply measurableSet_Iic, inter_self]
      exact lt_of_lt_of_le hF0_res (measure_mono hsub)
    exact lt_of_lt_of_le hpos_res (setLIntegral_le_lintegral _ _)
  rw [delayedRenewalCDF_of_nonneg P F₀ hτ₁_nn, delayedRenewalCDF_of_nonneg P F₀ hτ₂_nn]
  have hsplit : Iic τ₂.toNNReal = Iic τ₁.toNNReal ∪ Ioc τ₁.toNNReal τ₂.toNNReal :=
    (Iic_union_Ioc_eq_Iic hnn_lt.le).symm
  have hdisj : Disjoint (Iic τ₁.toNNReal) (Ioc τ₁.toNNReal τ₂.toNNReal) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1
  have hfin1 := (delayedRenewalMeasure_Iic_lt_top (F₀ := F₀) hP0 τ₁.toNNReal).ne
  have hfin2 := (delayedRenewalMeasure_Iic_lt_top (F₀ := F₀) hP0 τ₂.toNNReal).ne
  have hfin_ioc : delayedRenewalMeasure P F₀ (Ioc τ₁.toNNReal τ₂.toNNReal) ≠ ∞ :=
    ne_top_of_le_ne_top hfin2 (measure_mono Ioc_subset_Iic_self)
  have hadd := measureReal_union hdisj measurableSet_Ioc hfin1 hfin_ioc
  rw [← hsplit] at hadd
  have hpos_real : 0 < (delayedRenewalMeasure P F₀).real (Ioc τ₁.toNNReal τ₂.toNNReal) :=
    ENNReal.toReal_pos hA_Ioc_pos.ne' hfin_ioc
  linarith

/-- Corollary of **Remark 7** (`solutions.tex:208-209`): if `P(x)` is strictly increasing on
`[0, ε)` for some `ε > 0`, then `t ↦ F_t` evolves continuously on `(0, ∞)` in
`ProbabilityMeasure ℝ≥0`. -/
theorem continuousOn_renewalScaledProbMeasure_of_strictMono_near_zero {P F₀ : Measure ℝ≥0}
    [IsProbabilityMeasure P] [IsProbabilityMeasure F₀]
    {ε : ℝ≥0} (hε : 0 < ε)
    (hP_strict : StrictMonoOn (fun x : ℝ≥0 ↦ P.real (Iic x)) (Iio ε)) :
    ContinuousOn
      (fun t : ℝ ↦ renewalScaledProbMeasure P F₀
        (strictMonoOn_delayedRenewalCDF_of_strictMono_near_zero (F₀ := F₀) hε hP_strict).1
        (le_max_right t 0))
      (Ioi 0) :=
  continuousOn_renewalScaledProbMeasure_of_strictMonoOn_delayedRenewalCDF
    (strictMonoOn_delayedRenewalCDF_of_strictMono_near_zero (F₀ := F₀) hε hP_strict).1
    (strictMonoOn_delayedRenewalCDF_of_strictMono_near_zero (F₀ := F₀) hε hP_strict).2

/-! ## Section 4: Point-Mass Initial Condition Example (Section 3.3, `solutions.tex:259-297`) -/

/-- Unit exponential holding-time density `p(x) = e^{-x}` (`solutions.tex:263`). -/
noncomputable def expDensity (x : ℝ) : ℝ := Real.exp (-x)

theorem expDensity_def (x : ℝ) : expDensity x = Real.exp (-x) := by rfl

/-- `p(x) = e^{-x}` belongs to `ClassicalDensitySpace` (`𝒞`). -/
theorem expDensity_mem_ClassicalDensitySpace : expDensity ∈ ClassicalDensitySpace := by
  rw [mem_ClassicalDensitySpace_iff]
  refine ⟨(Real.contDiff_exp.comp contDiff_neg).contDiffOn, ?_, fun _ _ ↦ Real.exp_pos _, ?_, ?_⟩
  · have h := integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0
    have hEq : (fun x : ℝ ↦ Real.exp (-1 * x)) = expDensity := by ext x; simp [expDensity]
    rw [hEq] at h
    exact (integrableOn_congr_set_ae Ioi_ae_eq_Ici).mp h
  · rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm]
    have h := integral_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0
    simpa [expDensity] using h
  · exact Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot

/-- Exponential probability measure `Exp(1)` on `ℝ≥0` (`p(x) dx = e^{-x} dx`). -/
noncomputable def expOneMeasure : Measure ℝ≥0 := densityMeasure expDensity

theorem expOneMeasure_def : expOneMeasure = densityMeasure expDensity := by rfl

instance instIsProbabilityMeasureExpOneMeasure : IsProbabilityMeasure expOneMeasure := by
  rw [expOneMeasure_def]
  exact isProbabilityMeasure_densityMeasure
    (ClassicalDensitySpace.continuousDensitySpace expDensity_mem_ClassicalDensitySpace)

theorem expOneMeasure_singleton_zero_lt_one : expOneMeasure {0} < 1 := by
  rw [expOneMeasure_def]
  exact densityMeasure_singleton_zero_lt_one expDensity

/-- Laplace transform of `Exp(1)`: `ℒ(e^{-x})(q) = 1 / (q + 1)` (`solutions.tex:263`). -/
theorem laplaceTransform_expOneMeasure {q : ℝ} (hq : 0 ≤ q) :
    laplaceTransform expOneMeasure q = 1 / (q + 1) := by
  rw [expOneMeasure_def, laplaceTransform_densityMeasure
    (ClassicalDensitySpace.continuousDensitySpace expDensity_mem_ClassicalDensitySpace) q,
    setIntegral_congr_set Ioi_ae_eq_Ici.symm]
  have hrew : (fun x : ℝ ↦ Real.exp (-q * x) * expDensity x) =
      fun x : ℝ ↦ Real.exp (-(q + 1) * x) := by
    ext x; simp only [expDensity, ← Real.exp_add]; congr 1; ring
  rw [hrew, integral_exp_mul_Ioi (a := -(q + 1)) (by linarith) 0]
  have hq1 : q + 1 ≠ 0 := by linarith
  simp only [mul_zero, Real.exp_zero]
  field_simp [hq1]

/-- Laplace transform of `δ₁`: `F̄₀(q) = e^{-q}` (`solutions.tex:263-264`). -/
theorem laplaceTransform_dirac_one (q : ℝ) :
    laplaceTransform (Measure.dirac (1 : ℝ≥0)) q = Real.exp (-q) := by
  rw [laplaceTransform_apply, integral_dirac]
  simp

/-- **Equation `(3.18)`** (`solutions.tex:266-268`): for `F₀ = δ₁` and `P = Exp(1)`,
`Ā(q) = ((q + 1) / q) e^{-q} = e^{-q} + e^{-q} / q` for `q > 0`. -/
theorem laplaceTransform_delayedRenewalMeasure_ptmass {q : ℝ} (hq : 0 < q) :
    laplaceTransform (delayedRenewalMeasure expOneMeasure (Measure.dirac 1)) q =
      Real.exp (-q) + Real.exp (-q) / q := by
  rw [laplaceTransform_delayedRenewalMeasure (F₀ := Measure.dirac 1)
    expOneMeasure_singleton_zero_lt_one hq, laplaceTransform_dirac_one,
    laplaceTransform_expOneMeasure hq.le]
  have hq1 : q + 1 ≠ 0 := by linarith
  field_simp [hq.ne', hq1]
  ring

private lemma map_nnvolume_restrict_Ici_one :
    Measure.map ((↑) : ℝ≥0 → ℝ) (nnvolume.restrict (Ici (1 : ℝ≥0))) =
      volume.restrict (Ici (1 : ℝ)) := by
  have hres : (nnvolume.map ((↑) : ℝ≥0 → ℝ)).restrict (Ici (1 : ℝ)) =
      volume.restrict (Ici (1 : ℝ)) := by
    rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ici,
      inter_eq_left.mpr (Ici_subset_Ici.mpr zero_le_one)]
  rw [← hres]
  ext s hs
  rw [Measure.map_apply measurable_coe_nnreal_real hs, Measure.restrict_apply hs,
    Measure.restrict_apply (hs.preimage measurable_coe_nnreal_real),
    Measure.map_apply measurable_coe_nnreal_real (hs.inter measurableSet_Ici), Set.preimage_inter]
  congr 2

/-- **Equation `(3.19)`** (`solutions.tex:270-274`): for `F₀ = δ₁` and `P = Exp(1)`,
`A(τ) = 0` for `τ ∈ [0, 1)` and `A(τ) = τ` for `τ ≥ 1`. -/
theorem delayedRenewalCDF_ptmass {τ : ℝ} (hτ : 0 ≤ τ) :
    delayedRenewalCDF expOneMeasure (Measure.dirac 1) τ = if τ < 1 then 0 else τ := by
  have hmeas_eq : delayedRenewalMeasure expOneMeasure (Measure.dirac 1) =
      Measure.dirac 1 + nnvolume.restrict (Ici (1 : ℝ≥0)) := by
    have hP_pos : ∀ q > 0,
        laplaceTransform (Measure.dirac (1 : ℝ≥0) + nnvolume.restrict (Ici (1 : ℝ≥0))) q =
          Real.exp (-q) + Real.exp (-q) / q := fun q hq ↦ by
      have hint_vol : IntegrableOn (fun y : ℝ ↦ Real.exp (-(q * y))) (Ici 1) volume := by
        refine (integrableOn_congr_set_ae Ioi_ae_eq_Ici).mp ?_
        simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hq) 1
      have hint_map : Integrable (fun y : ℝ ↦ Real.exp (-(q * y)))
          (Measure.map ((↑) : ℝ≥0 → ℝ) (nnvolume.restrict (Ici (1 : ℝ≥0)))) := by
        rw [map_nnvolume_restrict_Ici_one]
        exact hint_vol
      have hint_res : Integrable (fun x : ℝ≥0 ↦ Real.exp (-(q * (x : ℝ))))
          (nnvolume.restrict (Ici (1 : ℝ≥0))) :=
        (integrable_map_measure hint_map.aestronglyMeasurable
          measurable_coe_nnreal_real.aemeasurable).mp hint_map
      rw [laplaceTransform_apply, integral_add_measure
        (integrable_exp_neg_mul (Measure.dirac 1) hq.le) hint_res,
        ← laplaceTransform_apply, laplaceTransform_dirac_one]
      congr 1
      have hEq : ∫ x : ℝ≥0, Real.exp (-(q * (x : ℝ))) ∂nnvolume.restrict (Ici (1 : ℝ≥0)) =
          ∫ y in Ici (1 : ℝ), Real.exp (-(q * y)) := by
        rw [← map_nnvolume_restrict_Ici_one,
          integral_map measurable_coe_nnreal_real.aemeasurable hint_map.aestronglyMeasurable]
      rw [hEq, setIntegral_congr_set Ioi_ae_eq_Ici.symm]
      have h3 := integral_exp_mul_Ioi (a := -q) (neg_lt_zero.mpr hq) 1
      have h4 : (fun y : ℝ ↦ Real.exp (-(q * y))) = fun y : ℝ ↦ Real.exp (-q * y) := by
        ext y; rw [neg_mul]
      rw [h4, h3]
      simp [div_eq_mul_inv]
    let μ₁ := delayedRenewalMeasure expOneMeasure (Measure.dirac 1)
    let μ₂ : Measure ℝ≥0 := Measure.dirac 1 + nnvolume.restrict (Ici (1 : ℝ≥0))
    let w : ℝ≥0 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (-(x : ℝ)))
    have hw_meas : Measurable w :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp NNReal.continuous_coe.neg).measurable
    have hfin1 : IsFiniteMeasure (μ₁.withDensity w) := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hint := integrable_exp_neg_mul_delayedRenewalMeasure (F₀ := Measure.dirac 1)
        expOneMeasure_singleton_zero_lt_one zero_lt_one
      have hEq : (fun x : ℝ≥0 ↦ w x) =
          fun x : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(1 * (x : ℝ)))) := by
        ext x; simp [w]
      rw [hEq, ← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
      exact ENNReal.ofReal_lt_top⟩
    have hfin2 : IsFiniteMeasure (μ₂.withDensity w) := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        lintegral_add_measure, lintegral_dirac' _ hw_meas]
      refine ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ?_⟩
      have hint_vol : IntegrableOn (fun y : ℝ ↦ Real.exp (-y)) (Ici 1) volume := by
        refine (integrableOn_congr_set_ae Ioi_ae_eq_Ici).mp ?_
        simpa using integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 1
      have hint_map : Integrable (fun y : ℝ ↦ Real.exp (-y))
          (Measure.map ((↑) : ℝ≥0 → ℝ) (nnvolume.restrict (Ici (1 : ℝ≥0)))) := by
        rw [map_nnvolume_restrict_Ici_one]
        exact hint_vol
      have hint_nn : Integrable (fun x : ℝ≥0 ↦ Real.exp (-(x : ℝ)))
          (nnvolume.restrict (Ici (1 : ℝ≥0))) :=
        (integrable_map_measure hint_map.aestronglyMeasurable
          measurable_coe_nnreal_real.aemeasurable).mp hint_map
      have hEq_w : ∫⁻ x in Ici (1 : ℝ≥0), w x ∂nnvolume =
          ∫⁻ x, ENNReal.ofReal (Real.exp (-(x : ℝ))) ∂nnvolume.restrict (Ici (1 : ℝ≥0)) := rfl
      rw [hEq_w, ← ofReal_integral_eq_lintegral_ofReal hint_nn
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
      exact ENNReal.ofReal_lt_top⟩
    have hw_eq : μ₁.withDensity w = μ₂.withDensity w := by
      refine TauCeti.Measure.ext_of_forall_laplaceTransform_natCast_eq fun n ↦ ?_
      have hlap_w : ∀ (ν : Measure ℝ≥0),
          laplaceTransform (ν.withDensity w) (n : ℝ) = laplaceTransform ν ((n : ℝ) + 1) := by
        intro ν
        rw [laplaceTransform_apply, laplaceTransform_apply,
          integral_withDensity_ofReal (by fun_prop)
            (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [smul_eq_mul, ← Real.exp_add]; congr 1; ring
      rw [hlap_w μ₁, hlap_w μ₂, laplaceTransform_delayedRenewalMeasure_ptmass (by positivity),
        hP_pos ((n : ℝ) + 1) (by positivity)]
    ext s hs
    let g : ℝ≥0 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (x : ℝ))
    have hg_meas : Measurable g :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp NNReal.continuous_coe).measurable
    have hcancel : ∀ ν : Measure ℝ≥0, ν s = ∫⁻ x in s, g x ∂(ν.withDensity w) := fun ν ↦ by
      rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hw_meas hg_meas hs]
      have h1 : ∀ x : ℝ≥0, (w * g) x = 1 := fun x ↦ by
        simp only [Pi.mul_apply, w, g]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
          Real.exp_zero, ENNReal.ofReal_one]
      simp_rw [h1]
      rw [setLIntegral_one]
    rw [hcancel μ₁, hcancel μ₂, hw_eq]
  rw [delayedRenewalCDF_of_nonneg _ _ hτ, hmeas_eq, measureReal_def, add_apply,
    Measure.dirac_apply' _ measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  split_ifs with hlt
  · have h1_not : ¬ (1 : ℝ≥0) ≤ τ.toNNReal := by
      rw [← NNReal.coe_le_coe, NNReal.coe_one, Real.coe_toNNReal τ hτ]; linarith
    have hemp : Iic τ.toNNReal ∩ Ici (1 : ℝ≥0) = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ici, mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩; exact h1_not (h2.trans h1)
    rw [Set.indicator_of_notMem h1_not, hemp, measure_empty, add_zero, ENNReal.toReal_zero]
  · have h1_le : (1 : ℝ≥0) ≤ τ.toNNReal := by
      rw [← NNReal.coe_le_coe, NNReal.coe_one, Real.coe_toNNReal τ hτ]; linarith
    have h1_mem : (1 : ℝ≥0) ∈ Iic τ.toNNReal := h1_le
    have hIcc : Iic τ.toNNReal ∩ Ici (1 : ℝ≥0) = Icc (1 : ℝ≥0) τ.toNNReal := by
      ext x; simp [and_comm]
    rw [Set.indicator_of_mem h1_mem, Pi.one_apply, hIcc, nnvolume_Icc,
      ENNReal.toReal_add ENNReal.one_ne_top ENNReal.coe_ne_top, ENNReal.toReal_one,
      ENNReal.coe_toReal, NNReal.coe_sub h1_le, Real.coe_toNNReal τ hτ, NNReal.coe_one]
    ring

/-- **Equation `(3.20)`** (`solutions.tex:276-280`): for `F₀ = δ₁` and `P = Exp(1)`,
`τ(t) = A†(t) = 1` for `t ∈ [0, 1)` and `τ(t) = t` for `t ≥ 1`. -/
theorem renewalTimeScale_ptmass {t : ℝ} (ht : 0 ≤ t) :
    renewalTimeScale expOneMeasure (Measure.dirac 1) t = max 1 t := by
  rw [renewalTimeScale_def, generalizedInverse_def]
  have hset : {s : ℝ | 0 ≤ s ∧ t < delayedRenewalCDF expOneMeasure (Measure.dirac 1) s} =
      Ioi (max 1 t) ∪ (if t < 1 then {1} else ∅) := by
    ext s
    by_cases ht1 : t < 1
    · simp only [mem_ofPred_eq, mem_union, mem_Ioi, ht1, ↓reduceIte, mem_singleton_iff,
        max_eq_left ht1.le]
      constructor
      · rintro ⟨hs0, hlt⟩
        rw [delayedRenewalCDF_ptmass hs0] at hlt
        split_ifs at hlt with hs1
        · linarith
        · exact (eq_or_lt_of_le (not_lt.mp hs1)).elim (fun h ↦ Or.inr h.symm) Or.inl
      · rintro (hs | rfl)
        · refine ⟨by linarith, ?_⟩
          rw [delayedRenewalCDF_ptmass (by linarith)]
          have hnot : ¬ s < 1 := by linarith
          simp only [hnot, ↓reduceIte]
          linarith
        · refine ⟨zero_le_one, ?_⟩
          rw [delayedRenewalCDF_ptmass zero_le_one]
          simp [ht1]
    · simp only [mem_ofPred_eq, mem_union, mem_Ioi, ht1, ↓reduceIte, mem_empty_iff_false, or_false,
        max_eq_right (not_lt.mp ht1)]
      constructor
      · rintro ⟨hs0, hlt⟩
        rw [delayedRenewalCDF_ptmass hs0] at hlt
        split_ifs at hlt with hs1 <;> linarith
      · intro hst
        refine ⟨by linarith, ?_⟩
        rw [delayedRenewalCDF_ptmass (by linarith)]
        have hnot : ¬ s < 1 := by linarith
        simp [hnot, hst]
  rw [hset]
  by_cases ht1 : t < 1
  · simp only [ht1, ↓reduceIte, max_eq_left ht1.le]
    rw [show Ioi (1 : ℝ) ∪ {1} = Ici (1 : ℝ) by ext x; simp [le_iff_lt_or_eq, eq_comm], csInf_Ici]
  · simp only [ht1, ↓reduceIte, union_empty, max_eq_right (not_lt.mp ht1), csInf_Ioi]

/-- **Point-mass Laplace formula** (`solutions.tex:283-288`): for `F₀ = δ₁`, `P = Exp(1)`,
`t ∈ (0, 1]` (indeed `t ∈ [0, 1]`), and `q > 0`, `F̄_t(q) = t / (q + 1) + (1 - t)`. -/
theorem renewalScaledLaplace_ptmass_le_one {t q : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hq : 0 < q) :
    renewalScaledLaplace expOneMeasure (Measure.dirac 1) t q = t / (q + 1) + (1 - t) := by
  rw [renewalScaledLaplace_of_pos _ _ t hq, laplaceTransform_expOneMeasure hq.le,
    renewalTimeScale_ptmass ht0, max_eq_left ht1]
  have h1 : (1 - 1 / (q + 1)) = q / (q + 1) := by field_simp [(by linarith : q + 1 ≠ 0)]; ring
  rw [h1]
  have hsplit : Ici t = Ico t 1 ∪ Ici 1 := (Ico_union_Ici_eq_Ici ht1).symm
  have hdisj : Disjoint (Ico t 1) (Ici 1) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_ge h2
  have hint_all : IntegrableOn
      (fun s : ℝ ↦ Real.exp (q * (1 - renewalTimeScale expOneMeasure (Measure.dirac 1) s)))
      (Ici t) volume := by
    have h1 := (integrableOn_exp_neg_mul_renewalTimeScale (F₀ := Measure.dirac 1)
      expOneMeasure_singleton_zero_lt_one hq).1.mono_set (Ici_subset_Ici.mpr ht0)
    have hEq :
        (fun s : ℝ ↦ Real.exp (q * (1 - renewalTimeScale expOneMeasure (Measure.dirac 1) s))) =
        fun s : ℝ ↦
          Real.exp q * Real.exp (-q * renewalTimeScale expOneMeasure (Measure.dirac 1) s) := by
      ext s; rw [← Real.exp_add]; congr 1; ring
    rw [hEq]; exact h1.const_mul _
  rw [hsplit, setIntegral_union hdisj measurableSet_Ici
    (hint_all.mono_set Ico_subset_Ici_self) (hint_all.mono_set (Ici_subset_Ici.mpr ht1))]
  have hIco : ∫ s in Ico t 1,
      Real.exp (q * (1 - renewalTimeScale expOneMeasure (Measure.dirac 1) s)) = 1 - t := by
    have hcongr : ∫ s in Ico t 1,
        Real.exp (q * (1 - renewalTimeScale expOneMeasure (Measure.dirac 1) s)) =
        ∫ _ in Ico t 1, (1 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ico fun s hs ↦ by
        rw [renewalTimeScale_ptmass (ht0.trans hs.1), max_eq_left hs.2.le, sub_self, mul_zero,
          Real.exp_zero]
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ico,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ht1)]
  have hIci : ∫ s in Ici (1 : ℝ),
      Real.exp (q * (1 - renewalTimeScale expOneMeasure (Measure.dirac 1) s)) = 1 / q := by
    rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm]
    have hcongr : ∫ s in Ioi (1 : ℝ),
        Real.exp (q * (1 - renewalTimeScale expOneMeasure (Measure.dirac 1) s)) =
        Real.exp q * ∫ s in Ioi (1 : ℝ), Real.exp (-q * s) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      rw [renewalTimeScale_ptmass (by linarith [hs.out]), max_eq_right hs.out.le, ← Real.exp_add]
      congr 1; ring
    rw [hcongr, integral_exp_mul_Ioi (neg_lt_zero.mpr hq) 1]
    have hexp : Real.exp q * Real.exp (-q * 1) = 1 := by
      rw [← Real.exp_add]; simp
    calc Real.exp q * (-Real.exp (-q * 1) / -q)
        = (Real.exp q * Real.exp (-q * 1)) / q := by ring
      _ = 1 / q := by rw [hexp]
  rw [hIco, hIci]
  field_simp [hq.ne', (by linarith : q + 1 ≠ 0)]
  ring

/-- For `F₀ = δ₁`, `P = Exp(1)`, `t > 1`, and `q > 0`, `F̄_t(q) = 1 / (q + 1)`. -/
theorem renewalScaledLaplace_ptmass_gt_one {t q : ℝ} (ht : 1 < t) (hq : 0 < q) :
    renewalScaledLaplace expOneMeasure (Measure.dirac 1) t q = 1 / (q + 1) := by
  rw [renewalScaledLaplace_of_pos _ _ t hq, laplaceTransform_expOneMeasure hq.le,
    renewalTimeScale_ptmass (by linarith), max_eq_right ht.le,
    setIntegral_congr_set Ioi_ae_eq_Ici.symm]
  have hcongr : ∫ s in Ioi t,
      Real.exp (q * (t - renewalTimeScale expOneMeasure (Measure.dirac 1) s)) =
      Real.exp (q * t) * ∫ s in Ioi t, Real.exp (-q * s) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [renewalTimeScale_ptmass (by linarith [hs.out]), max_eq_right (by linarith [hs.out]),
      ← Real.exp_add]
    congr 1; ring
  rw [hcongr, integral_exp_mul_Ioi (neg_lt_zero.mpr hq) t]
  have hexp : Real.exp (q * t) * Real.exp (-q * t) = 1 := by
    rw [← Real.exp_add]; simp
  have h1 : Real.exp (q * t) * (-Real.exp (-q * t) / -q) = 1 / q := by
    calc Real.exp (q * t) * (-Real.exp (-q * t) / -q)
        = (Real.exp (q * t) * Real.exp (-q * t)) / q := by ring
      _ = 1 / q := by rw [hexp]
  rw [h1]
  field_simp [hq.ne', (by linarith : q + 1 ≠ 0)]
  ring

/-- **Measure solution for `t ∈ [0, 1]`** (`solutions.tex:289-290`):
`F_t = (1 - t) δ₀ + t Exp(1)`. -/
theorem renewalScaledMeasure_ptmass_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    renewalScaledMeasure expOneMeasure (Measure.dirac 1) t =
      ENNReal.ofReal (1 - t) • Measure.dirac 0 + ENNReal.ofReal t • expOneMeasure := by
  let ν : Measure ℝ≥0 :=
    ENNReal.ofReal (1 - t) • Measure.dirac 0 + ENNReal.ofReal t • expOneMeasure
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    dsimp [ν]
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      measure_univ, measure_univ, mul_one, mul_one,
      ← ENNReal.ofReal_add (sub_nonneg.mpr ht1) ht0, sub_add_cancel, ENNReal.ofReal_one]⟩
  have hrep : RepresentsLaplace ν (renewalScaledLaplace expOneMeasure (Measure.dirac 1) t) := by
    rw [representsLaplace_iff]
    refine ⟨inferInstance, fun q hq ↦ ?_⟩
    rcases hq.eq_or_lt with rfl | hq_pos
    · rw [renewalScaledLaplace_zero, laplaceTransform_zero, probReal_univ]
    · rw [renewalScaledLaplace_ptmass_le_one ht0 ht1 hq_pos]
      dsimp [ν]
      rw [laplaceTransform_apply, integral_add_measure
        ((integrable_exp_neg_mul _ hq_pos.le).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_exp_neg_mul _ hq_pos.le).smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.mpr ht1),
        ENNReal.toReal_ofReal ht0, smul_eq_mul, smul_eq_mul, integral_dirac,
        ← laplaceTransform_apply, laplaceTransform_expOneMeasure hq_pos.le]
      simp [div_eq_mul_inv, add_comm]
  rw [renewalScaledMeasure_def]
  exact (eq_bernsteinMeasure _ hrep).symm

/-- **Measure solution for `t > 1`** (`solutions.tex:290-291`): `F_t = Exp(1)`. -/
theorem renewalScaledMeasure_ptmass_gt_one {t : ℝ} (ht : 1 < t) :
    renewalScaledMeasure expOneMeasure (Measure.dirac 1) t = expOneMeasure := by
  have hrep : RepresentsLaplace expOneMeasure
      (renewalScaledLaplace expOneMeasure (Measure.dirac 1) t) := by
    rw [representsLaplace_iff]
    refine ⟨inferInstance, fun q hq ↦ ?_⟩
    rcases hq.eq_or_lt with rfl | hq_pos
    · rw [renewalScaledLaplace_zero, laplaceTransform_zero, probReal_univ]
    · rw [renewalScaledLaplace_ptmass_gt_one ht hq_pos, laplaceTransform_expOneMeasure hq_pos.le]
  rw [renewalScaledMeasure_def]
  exact (eq_bernsteinMeasure _ hrep).symm

/-- **Stationarity of `u(x, τ) = e^{-x}`** (`solutions.tex:295-296`):
`u(x, τ) = e^{-x}` is a strong solution of the Kolmogorov forward equation `(1.3)` with
`p(x) = u₀(x) = e^{-x}`. -/
theorem stationary_exp_isStrongSolution :
    IsStrongSolution expDensity expDensity (fun x _ ↦ expDensity x) := by
  rw [isStrongSolution_iff]
  refine ⟨expDensity_mem_ClassicalDensitySpace, ?_, fun x _ _ _ ↦ (Real.exp_pos (-x)).le,
    fun _ _ ↦ rfl, fun x hx τ hτ ↦ ?_⟩
  · exact (Real.contDiff_exp.comp contDiff_fst.neg).contDiffOn
  · rw [partialTau_def, partialX_def]
    have hτ_d : derivWithin (fun _ : ℝ ↦ expDensity x) (Ici 0) τ = 0 :=
      (hasDerivWithinAt_const τ (Ici 0) (expDensity x)).derivWithin (uniqueDiffOn_Ici 0 τ hτ)
    have hx_d : derivWithin expDensity (Ici 0) x = -expDensity x := by
      have h1 : HasDerivAt expDensity (-expDensity x) x := by
        change HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x
        simpa using (hasDerivAt_neg x).exp
      exact h1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 x hx)
    rw [hτ_d, hx_d]
    simp [expDensity]

/-! ## Section 5: Unconditional Non-Vacuity Witnesses -/

/-- Unconditional non-vacuity witness for `kolmogorov_forward_eq_of_asymptotic_balance` and
`IsStrongSolution` (Section 2.1, `(1.3)`, `(2.1)`–`(2.3)`), instantiated with the stationary
exponential solution `p(x) = u₀(x) = u(x, τ) = e^{-x}` at `x = 1`, `τ = 1`. -/
theorem exists_asymptotic_balance_witness :
    ∃ (p u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x τ : ℝ),
      p ∈ ContinuousDensitySpace ∧
      u₀ ∈ ClassicalDensitySpace ∧
      IsStrongSolution p u₀ u ∧
      0 ≤ x ∧
      0 < x ∧
      0 < τ ∧
      ContDiffOn ℝ 1 (Function.uncurry u) (Ici 0 ×ˢ Ici 0) ∧
      ContinuousOn p (Ici 0) ∧
      Tendsto (fun Δx : ℝ ↦
        ((∫ y in x..(x + Δx), u y τ) -
          ((∫ y in (x + Δx)..(x + 2 * Δx), u y (τ - Δx)) +
            (∫ s in (0 : ℝ)..Δx,
              u s (τ - Δx) * (∫ y in (x + Δx - s)..(x + 2 * Δx - s), p y)))) / Δx ^ 2)
        (𝓝[>] 0) (𝓝 0) ∧
      partialTau u x τ - partialX u x τ = p x * u 0 τ := by
  let p := expDensity
  let u₀ := expDensity
  let u : ℝ → ℝ → ℝ := fun x _ ↦ expDensity x
  have hp_mem : p ∈ ContinuousDensitySpace :=
    ClassicalDensitySpace.continuousDensitySpace expDensity_mem_ClassicalDensitySpace
  have hu₀_mem : u₀ ∈ ClassicalDensitySpace := expDensity_mem_ClassicalDensitySpace
  have hu_str : IsStrongSolution p u₀ u := stationary_exp_isStrongSolution
  have hp_cont : ContinuousOn p (Ici 0) := (mem_ContinuousDensitySpace_iff.mp hp_mem).1
  have hu_cd : ContDiffOn ℝ 1 (Function.uncurry u) (Ici 0 ×ˢ Ici 0) :=
    (isStrongSolution_iff.mp hu_str).2.1
  have hx0 : (0 : ℝ) ≤ 1 := zero_le_one
  have hτ0 : (0 : ℝ) < 1 := zero_lt_one
  have hu_x : ContDiffOn ℝ 1 (fun y ↦ u y (1 : ℝ)) (Ici 0) := by
    have hcomp : (fun y ↦ u y (1 : ℝ)) = fun y ↦ Function.uncurry u (y, (1 : ℝ)) := rfl
    rw [hcomp]
    exact hu_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun y hy ↦ ⟨hy, hτ0.le⟩
  have h1 := asymptotic_prob_interval hx0 hu_x
  have h2 := asymptotic_prob_eventA hx0 hτ0 hu_cd
  have h3 := asymptotic_prob_eventB hx0 hτ0 hu_cd.continuousOn hp_cont
  have hpde : partialTau u 1 1 - partialX u 1 1 = p 1 * u 0 1 :=
    (isStrongSolution_iff.mp hu_str).2.2.2.2 1 hx0 1 hτ0.le
  have hbalance : Tendsto (fun Δx : ℝ ↦
      ((∫ y in (1 : ℝ)..(1 + Δx), u y 1) -
        ((∫ y in ((1 : ℝ) + Δx)..(1 + 2 * Δx), u y (1 - Δx)) +
          (∫ s in (0 : ℝ)..Δx,
            u s (1 - Δx) *
              (∫ y in ((1 : ℝ) + Δx - s)..(1 + 2 * Δx - s), p y)))) / Δx ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    have hcomb := h1.sub (h2.add h3)
    have hzero : (0 : ℝ) - (0 + 0) = 0 := by ring
    rw [hzero] at hcomb
    refine hcomb.congr' (eventually_nhdsWithin_of_forall fun Δx (hΔx : 0 < Δx) ↦ ?_)
    have hne : Δx ^ 2 ≠ 0 := (sq_pos_of_pos hΔx).ne'
    dsimp only
    field_simp
    rw [show partialTau u 1 1 = partialX u 1 1 + p 1 * u 0 1 by linarith [hpde]]
    ring
  exact ⟨p, u₀, u, 1, 1, hp_mem, hu₀_mem, hu_str, hx0, zero_lt_one, hτ0, hu_cd, hp_cont,
    hbalance, kolmogorov_forward_eq_of_asymptotic_balance hx0 hτ0 hu_cd hp_cont hbalance⟩

/-- Unconditional non-vacuity witness for `tendsto_strongSolution_rescaled_of_tendsto`
(Theorem 4(1), `solutions.tex:194`), instantiated at `t = 1` with constant sequences of the
stationary exponential solution `expDensity` / `expOneMeasure`. -/
theorem exists_tendsto_strongSolution_rescaled_witness :
    ∃ (u₀ p : ℕ → ℝ → ℝ) (u : ℕ → ℝ → ℝ → ℝ)
      (F₀ P : ProbabilityMeasure ℝ≥0) (F : ℝ → Measure ℝ≥0)
      (hp : ∀ n, p n ∈ ContinuousDensitySpace)
      (hu : ∀ n, IsStrongSolution (p n) (u₀ n) (u n))
      (hF : IsRenewalScaledSolution (P : Measure ℝ≥0) (F₀ : Measure ℝ≥0) F)
      (t : ℝ) (ht : 0 ≤ t),
      (P : Measure ℝ≥0) {0} < 1 ∧
      0 < t ∧
      Tendsto (fun n ↦ classicalDensityProbMeasure (isStrongSolution_iff.mp (hu n)).1)
        atTop (𝓝 F₀) ∧
      Tendsto (fun n ↦ continuousDensityProbMeasure (hp n)) atTop (𝓝 P) ∧
      ContinuousAt (renewalTimeScale (P : Measure ℝ≥0) (F₀ : Measure ℝ≥0)) t ∧
      Tendsto (fun n ↦ strongSolutionRescaledProbMeasure (hp n) (hu n) ht)
        atTop (𝓝 (renewalScaledSolutionProbMeasure hF ht)) := by
  let u₀ : ℕ → ℝ → ℝ := fun _ ↦ expDensity
  let p : ℕ → ℝ → ℝ := fun _ ↦ expDensity
  let u : ℕ → ℝ → ℝ → ℝ := fun _ x _ ↦ expDensity x
  let hp_mem : expDensity ∈ ContinuousDensitySpace :=
    ClassicalDensitySpace.continuousDensitySpace expDensity_mem_ClassicalDensitySpace
  let F₀ : ProbabilityMeasure ℝ≥0 :=
    classicalDensityProbMeasure expDensity_mem_ClassicalDensitySpace
  let P : ProbabilityMeasure ℝ≥0 := continuousDensityProbMeasure hp_mem
  have hP0 : (P : Measure ℝ≥0) {0} < 1 := by
    rw [continuousDensityProbMeasure_toMeasure]
    exact densityMeasure_singleton_zero_lt_one expDensity
  let hp : ∀ n, p n ∈ ContinuousDensitySpace := fun _ ↦ hp_mem
  let hu : ∀ n, IsStrongSolution (p n) (u₀ n) (u n) := fun _ ↦ stationary_exp_isStrongSolution
  have hF : IsRenewalScaledSolution (P : Measure ℝ≥0) (F₀ : Measure ℝ≥0)
      (renewalScaledMeasure (P : Measure ℝ≥0) (F₀ : Measure ℝ≥0)) :=
    isRenewalScaledSolution_renewalScaledMeasure hP0
  have hu₀_lim :
      Tendsto (fun n ↦ classicalDensityProbMeasure (isStrongSolution_iff.mp (hu n)).1)
        atTop (𝓝 F₀) :=
    tendsto_const_nhds
  have hp_lim : Tendsto (fun n ↦ continuousDensityProbMeasure (hp n)) atTop (𝓝 P) :=
    tendsto_const_nhds
  have hcont : ContinuousAt (renewalTimeScale (P : Measure ℝ≥0) (F₀ : Measure ℝ≥0)) 1 := by
    have hcontOn : ContinuousOn
        (renewalTimeScale (P : Measure ℝ≥0) (F₀ : Measure ℝ≥0)) (Ici 0) := by
      simpa [P, F₀] using
        continuousOn_renewalTimeScale_strong hp_mem expDensity_mem_ClassicalDensitySpace
    exact hcontOn.continuousAt (Ici_mem_nhds zero_lt_one)
  exact ⟨u₀, p, u, F₀, P, renewalScaledMeasure (P : Measure ℝ≥0) (F₀ : Measure ℝ≥0),
    hp, hu, hF, 1, zero_le_one, hP0, zero_lt_one, hu₀_lim, hp_lim, hcont,
    tendsto_strongSolution_rescaled_of_tendsto hP0 hp hu hF hu₀_lim hp_lim zero_le_one hcont⟩

/-- Unconditional non-vacuity witness for **Remark 7** (`solutions.tex:208-209`),
`strictMonoOn_delayedRenewalCDF_of_strictMono_near_zero`, and
`continuousOn_renewalScaledProbMeasure_of_strictMono_near_zero`, instantiated with
`P = expOneMeasure`, `F₀ = expOneMeasure`, and `ε = 1`. -/
theorem exists_strictMono_near_zero_witness :
    ∃ (P F₀ : Measure ℝ≥0) (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure F₀)
      (ε : ℝ≥0) (hε : 0 < ε)
      (hP_strict : StrictMonoOn (fun x : ℝ≥0 ↦ P.real (Iic x)) (Iio ε)),
      P {0} < 1 ∧
      StrictMonoOn (delayedRenewalCDF P F₀)
        {τ : ℝ | 0 ≤ τ ∧ 0 < delayedRenewalCDF P F₀ τ} ∧
      ContinuousOn
        (fun t : ℝ ↦ renewalScaledProbMeasure P F₀
          (strictMonoOn_delayedRenewalCDF_of_strictMono_near_zero (F₀ := F₀) hε hP_strict).1
          (le_max_right t 0))
        (Ioi 0) := by
  have hP_strict : StrictMonoOn (fun x : ℝ≥0 ↦ expOneMeasure.real (Iic x)) (Iio (1 : ℝ≥0)) := by
    intro a _ b _ hab
    have hpos_Ioc : 0 < expOneMeasure (Ioc a b) := by
      rw [expOneMeasure_def, densityMeasure_apply _ measurableSet_Ioc]
      have hlow : ENNReal.ofReal (Real.exp (-(b : ℝ))) * nnvolume (Ioc a b) ≤
          ∫⁻ x in Ioc a b, ENNReal.ofReal (expDensity x) ∂nnvolume := by
        calc ENNReal.ofReal (Real.exp (-(b : ℝ))) * nnvolume (Ioc a b)
            = ∫⁻ _ in Ioc a b, ENNReal.ofReal (Real.exp (-(b : ℝ))) ∂nnvolume :=
              (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ x in Ioc a b, ENNReal.ofReal (expDensity x) ∂nnvolume := by
              refine lintegral_mono_ae
                (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_)
              exact ENNReal.ofReal_le_ofReal
                (Real.exp_le_exp.mpr (neg_le_neg (NNReal.coe_le_coe.mpr hx.2)))
      have hvol_pos : 0 < nnvolume (Ioc a b) := by
        rw [nnvolume_Ioc]
        exact ENNReal.coe_pos.mpr (tsub_pos_of_lt hab)
      exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
        hvol_pos.ne') hlow
    have hsplit : Iic b = Iic a ∪ Ioc a b := (Iic_union_Ioc_eq_Iic hab.le).symm
    have hdisj : Disjoint (Iic a) (Ioc a b) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1
    have hadd := measureReal_union hdisj measurableSet_Ioc
      (measure_ne_top expOneMeasure _) (measure_ne_top expOneMeasure _)
    rw [← hsplit] at hadd
    have hpos_real : 0 < expOneMeasure.real (Ioc a b) :=
      ENNReal.toReal_pos hpos_Ioc.ne' (measure_ne_top expOneMeasure _)
    linarith
  have hres := strictMonoOn_delayedRenewalCDF_of_strictMono_near_zero (F₀ := expOneMeasure)
    zero_lt_one hP_strict
  exact ⟨expOneMeasure, expOneMeasure, inferInstance, inferInstance, 1, zero_lt_one, hP_strict,
    hres.1, hres.2,
    continuousOn_renewalScaledProbMeasure_of_strictMono_near_zero zero_lt_one hP_strict⟩

/-- Unconditional non-vacuity witness for the delayed renewal count expectation identities
`integral_renewalCountNat_eq_expectedRenewals` and `tsum_probReal_arrival_eq_expectedRenewals`
(`(1.6)`, `intro.tex:53`), constructed on `(ℕ → ℝ≥0, Measure.infinitePi (fun _ ↦ expOneMeasure))`
at `τ = 1`. -/
theorem exists_renewalCountNat_eq_expectedRenewals_witness :
    ∃ (P : Measure (ℕ → ℝ≥0)) (_ : IsProbabilityMeasure P) (p u₀ : ℝ → ℝ)
      (X : ℕ → (ℕ → ℝ≥0) → ℝ≥0) (τ : ℝ),
      p ∈ ContinuousDensitySpace ∧
      u₀ ∈ ContinuousDensitySpace ∧
      (∀ n : ℕ, Measurable (X n)) ∧
      ProbabilityTheory.iIndepFun X P ∧
      ProbabilityTheory.HasLaw (X 0) (densityMeasure u₀) P ∧
      (∀ i : ℕ, ProbabilityTheory.HasLaw (X (i + 1)) (densityMeasure p) P) ∧
      0 < τ ∧
      Integrable (fun ω ↦ (renewalCountNat X τ.toNNReal ω : ℝ)) P ∧
      (∫ ω, (renewalCountNat X τ.toNNReal ω : ℝ) ∂P) = expectedRenewals p u₀ τ ∧
      (∑' k : ℕ, P.real {ω | ∑ j ∈ Finset.range (k + 1), X j ω ≤ τ.toNNReal}) =
        expectedRenewals p u₀ τ := by
  let P : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ expOneMeasure
  let p : ℝ → ℝ := expDensity
  let u₀ : ℝ → ℝ := expDensity
  let X : ℕ → (ℕ → ℝ≥0) → ℝ≥0 := fun n ω ↦ ω n
  have hp : p ∈ ContinuousDensitySpace :=
    ClassicalDensitySpace.continuousDensitySpace expDensity_mem_ClassicalDensitySpace
  have hX_meas : ∀ n : ℕ, Measurable (X n) := fun n ↦ measurable_pi_apply n
  have hindep : ProbabilityTheory.iIndepFun X P :=
    ProbabilityTheory.iIndepFun_infinitePi fun _ : ℕ ↦ measurable_id
  have hlaw : ∀ n : ℕ, ProbabilityTheory.HasLaw (X n) expOneMeasure P := fun n ↦
    ⟨(hX_meas n).aemeasurable, Measure.infinitePi_map_eval _ n⟩
  have hp_l1 : p ∈ L1DensitySpace := ContinuousDensitySpace.l1DensitySpace hp
  have hres := integral_renewalCountNat_eq_expectedRenewals hp_l1 hp_l1
    hX_meas hindep (expOneMeasure_def ▸ hlaw 0) (fun i ↦ expOneMeasure_def ▸ hlaw (i + 1))
    zero_le_one
  have htsum := tsum_probReal_arrival_eq_expectedRenewals hp_l1 hp_l1
    hX_meas hindep (expOneMeasure_def ▸ hlaw 0) (fun i ↦ expOneMeasure_def ▸ hlaw (i + 1))
    zero_le_one
  exact ⟨P, inferInstance, p, u₀, X, 1, hp, hp, hX_meas, hindep,
    expOneMeasure_def ▸ hlaw 0, fun i ↦ expOneMeasure_def ▸ hlaw (i + 1),
    zero_lt_one, hres.1, hres.2, htsum⟩

end Papers.arxiv_1807_01819
