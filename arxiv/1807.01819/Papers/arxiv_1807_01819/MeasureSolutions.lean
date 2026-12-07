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


public import Papers.arxiv_1807_01819.DensityApproximation
public import Papers.arxiv_1807_01819.LordenBounds
public import Papers.arxiv_1807_01819.StrongRescaling
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Order.Monotone
import TauCeti.Probability.Renewal.LocalBound

/-!
# Measure-Valued Renewal-Scaled Solutions (Theorem 4(1) and Theorem 4(2))

This module formalizes uniform linear renewal bounds `(3.16)`–`(3.17)`, dominated convergence of
renewal-scaled Laplace transforms `(3.13)`, weak convergence of renewal-scaled strong solutions
at continuity points of `A†` (Theorem 4(1), `solutions.tex:194`), and existence/uniqueness of
probability-measure-valued renewal-scaled solutions for all `t ≥ 0` (Theorem 4(2),
`solutions.tex:196`) in Joe Klobusicky (published as Joseph Klobusicky in `v3`), *"Renewal-scaled
solutions of the Kolmogorov forward equation for residual times"* (`arXiv:1807.01819v3`).
-/

public section

open MeasureTheory Set Filter Topology TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_1807_01819

/-! ## Section 1: Uniform Linear Renewal Bounds `(3.16)`–`(3.17)` -/

private lemma exists_truncation_point {P : Measure ℝ≥0} [IsProbabilityMeasure P]
    (hP0 : P {0} < 1) :
    ∃ M : ℝ≥0, 0 < M ∧ P {M} = 0 ∧ 1 / 2 < P.real (Iic M) ∧ 0 < P (Ioc 0 M) := by
  have hunion : (univ : Set ℝ≥0) = ⋃ n : ℕ, Iic (n : ℝ≥0) := by
    ext x; simp only [mem_univ, mem_iUnion, mem_Iic, true_iff]; exact exists_nat_ge x
  have hlim_real : Tendsto (fun n : ℕ ↦ P.real (Iic (n : ℝ≥0))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ P (Iic (n : ℝ≥0))) atTop (𝓝 1) := by
      rw [← measure_univ (μ := P), hunion]
      exact tendsto_measure_iUnion_atTop fun _ _ h ↦ Iic_subset_Iic.mpr (Nat.cast_le.mpr h)
    simpa [measureReal_def, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h1
  have hP0_real : P.real {0} < 1 := by
    rw [measureReal_def, ← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal (measure_ne_top P _) ENNReal.one_ne_top).mpr hP0
  obtain ⟨K, hK1, hK2⟩ := ((hlim_real.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
    (hlim_real.eventually (Ioi_mem_nhds hP0_real))).exists
  let F : ℝ → ℝ := fun x ↦ P.real (Iic x.toNNReal)
  have hF_mono : Monotone F := fun _ _ hab ↦
    measureReal_mono (Iic_subset_Iic.mpr (Real.toNNReal_le_toNNReal hab)) (measure_ne_top P _)
  have huncnt : ¬ (Ioo ((K : ℝ) + 1) ((K : ℝ) + 2)).Countable := fun hc ↦ by
    have h0 : volume (Ioo ((K : ℝ) + 1) ((K : ℝ) + 2)) = 0 := hc.measure_zero volume
    rw [Real.volume_Ioo] at h0; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne' h0
  have hne : (Ioo ((K : ℝ) + 1) ((K : ℝ) + 2) \ {x : ℝ | ¬ ContinuousAt F x}).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact huncnt (hF_mono.countable_not_continuousAt.mono hemp)
  obtain ⟨m, hm_mem, hm_cont⟩ := hne
  simp only [mem_ofPred_eq, not_not] at hm_cont
  have hm_pos : 0 < m := by linarith [hm_mem.1, Nat.cast_nonneg (α := ℝ) K]
  let M : ℝ≥0 := m.toNNReal
  have hM_pos : 0 < M := Real.toNNReal_pos.mpr hm_pos
  have hKM : (K : ℝ≥0) ≤ M := by
    rw [← NNReal.coe_le_coe, NNReal.coe_natCast, Real.coe_toNNReal m hm_pos.le]
    linarith [hm_mem.1]
  have hM_atom : P {M} = 0 := by
    let u : ℕ → ℝ := fun n ↦ m - m * (1 / (((n + 1 : ℕ) : ℝ) + 1))
    have hu_lim : Tendsto u atTop (𝓝 m) := by
      simpa [u] using (tendsto_const_nhds (x := m)).sub ((tendsto_const_nhds (x := m)).mul
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)))
    have hle_n : ∀ n : ℕ, F (u n) + P.real {M} ≤ F m := fun n ↦ by
      have hpos : 0 < m * (1 / (((n + 1 : ℕ) : ℝ) + 1)) := by positivity
      have hu_lt : u n < m := by dsimp [u]; linarith
      have hdisj : Disjoint (Iic (u n).toNNReal) {M} := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        rw [mem_singleton_iff.mp h2] at h1
        exact ((Real.toNNReal_lt_toNNReal_iff hm_pos).mpr hu_lt).not_ge h1
      have hsub : Iic (u n).toNNReal ∪ {M} ⊆ Iic M :=
        union_subset (Iic_subset_Iic.mpr (Real.toNNReal_le_toNNReal hu_lt.le))
          (singleton_subset_iff.mpr le_rfl)
      rw [← measureReal_union hdisj (measurableSet_singleton M)
        (measure_ne_top P _) (measure_ne_top P _)]
      exact measureReal_mono hsub (measure_ne_top P _)
    have hlim_le : F m + P.real {M} ≤ F m :=
      le_of_tendsto ((hm_cont.tendsto.comp hu_lim).add tendsto_const_nhds)
        (Eventually.of_forall hle_n)
    have h0 : P.real {M} = 0 := le_antisymm (by linarith) measureReal_nonneg
    rw [measureReal_def] at h0
    exact ((ENNReal.toReal_eq_zero_iff (P {M})).mp h0).resolve_right (measure_ne_top P _)
  have hM_half : 1 / 2 < P.real (Iic M) :=
    lt_of_lt_of_le hK1 (measureReal_mono (Iic_subset_Iic.mpr hKM) (measure_ne_top P _))
  have hM_Ioc : 0 < P (Ioc 0 M) := by
    have hsplit : Iic M = {0} ∪ Ioc 0 M := by
      ext x; simp only [mem_Iic, mem_union, mem_singleton_iff, mem_Ioc]
      exact ⟨fun hx ↦ (eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ x)).elim (fun h ↦ Or.inl h.symm)
        (fun h ↦ Or.inr ⟨h, hx⟩), fun h ↦ h.elim (fun hx ↦ hx ▸ (zero_le : (0 : ℝ≥0) ≤ M))
        And.right⟩
    have hdisj : Disjoint ({0} : Set ℝ≥0) (Ioc 0 M) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ (mem_singleton_iff.mp h1 ▸ h2.1).ne rfl
    have hadd := measureReal_union hdisj measurableSet_Ioc
      (measure_ne_top P _) (measure_ne_top P _)
    rw [← hsplit] at hadd
    have hle : P.real (Iic (K : ℝ≥0)) ≤ P.real (Iic M) :=
      measureReal_mono (Iic_subset_Iic.mpr hKM) (measure_ne_top P _)
    exact (ENNReal.toReal_pos_iff.mp (by linarith : 0 < P.real (Ioc 0 M))).1
  exact ⟨M, hM_pos, hM_atom, hM_half, hM_Ioc⟩

/-- **Uniform linear renewal bound `(3.16)`** (`solutions.tex:246-252`):
If `Ps → P` weakly in `ProbabilityMeasure ℝ≥0` with `P {0} < 1` and `∀ n, (Ps n) {0} < 1`,
then for any sequence `F₀s` of initial probability measures there exist `a > 0, b > 0` such that
`delayedRenewalCDF (Ps n) (F₀s n) τ ≤ a * τ + b` for all `n : ℕ` and all `τ ≥ 0`. -/
theorem exists_uniform_linear_bound_delayedRenewalCDF (F₀s : ℕ → ProbabilityMeasure ℝ≥0)
    {Ps : ℕ → ProbabilityMeasure ℝ≥0} {P : ProbabilityMeasure ℝ≥0}
    (hP : Tendsto Ps atTop (𝓝 P))
    (hP0 : (P : Measure ℝ≥0) {0} < 1) (hPn0 : ∀ n, (Ps n : Measure ℝ≥0) {0} < 1) :
    ∃ a > 0, ∃ b > 0, ∀ n : ℕ, ∀ τ ≥ 0,
      delayedRenewalCDF (Ps n : Measure ℝ≥0) (F₀s n : Measure ℝ≥0) τ ≤ a * τ + b := by
  obtain ⟨M, _, hM_atom, hM_half, hM_Ioc⟩ := exists_truncation_point hP0
  have hmass_lim : Tendsto (fun n ↦ (Ps n : Measure ℝ≥0).real (Iic M)) atTop
      (𝓝 ((P : Measure ℝ≥0).real (Iic M))) := by
    simpa [setIntegral_const] using tendsto_setIntegral_Iic_of_tendsto_of_measure_singleton_zero
      hP hM_atom (g := fun _ : ℝ≥0 ↦ (1 : ℝ)) continuous_const
  have hmom1_lim : Tendsto (fun n ↦ ∫ x in Iic M, (x : ℝ) ∂(Ps n : Measure ℝ≥0)) atTop
      (𝓝 (∫ x in Iic M, (x : ℝ) ∂(P : Measure ℝ≥0))) :=
    tendsto_setIntegral_Iic_of_tendsto_of_measure_singleton_zero hP hM_atom NNReal.continuous_coe
  let I₁ : ℝ := ∫ x in Iic M, (x : ℝ) ∂(P : Measure ℝ≥0)
  have hI₁_pos : 0 < I₁ := by
    have hint : IntegrableOn (fun x : ℝ≥0 ↦ (x : ℝ)) (Iic M) (P : Measure ℝ≥0) :=
      NNReal.continuous_coe.continuousOn.integrableOn_compact
        (by rw [show Iic M = Icc (0 : ℝ≥0) M by ext x; simp]; exact isCompact_Icc)
    have hsupp_eq : Function.support (fun x : ℝ≥0 ↦ ENNReal.ofReal (x : ℝ)) = Ioi 0 := by
      ext x; simp [pos_iff_ne_zero]
    have hpos_lint : 0 < ∫⁻ x in Iic M, ENNReal.ofReal (x : ℝ) ∂(P : Measure ℝ≥0) := by
      rw [lintegral_pos_iff_support (f := fun x : ℝ≥0 ↦ ENNReal.ofReal (x : ℝ))
        (ENNReal.measurable_ofReal.comp NNReal.continuous_coe.measurable),
        hsupp_eq, Measure.restrict_apply measurableSet_Ioi,
        show Ioi (0 : ℝ≥0) ∩ Iic M = Ioc 0 M by ext x; simp]
      exact hM_Ioc
    rw [show I₁ = ∫ x in Iic M, (x : ℝ) ∂(P : Measure ℝ≥0) from rfl,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x ↦ x.coe_nonneg)
        hint.aestronglyMeasurable]
    exact ENNReal.toReal_pos hpos_lint.ne' (by
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x ↦ x.coe_nonneg)]
      exact ENNReal.ofReal_ne_top)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hmass_lim.eventually (Ioi_mem_nhds hM_half)).and
    (hmom1_lim.eventually (Ioi_mem_nhds (half_lt_self hI₁_pos))))
  let μ₀ : ℝ := I₁ / 2
  have hμ₀_pos : 0 < μ₀ := half_pos hI₁_pos
  have htail_bound : ∀ n ≥ N, ∀ τ ≥ 0,
      delayedRenewalCDF (Ps n : Measure ℝ≥0) (F₀s n : Measure ℝ≥0) τ ≤
        (1 / μ₀) * τ + ((M : ℝ) ^ 2 / μ₀ ^ 2 + 1) := by
    intro n hn τ hτ
    obtain ⟨hmass, hmom1⟩ := hN n hn
    have hmass_pos : 0 < (Ps n : Measure ℝ≥0).real (Iic M) := by linarith
    have hM_pos_n : 0 < (Ps n : Measure ℝ≥0) (Iic M) := (ENNReal.toReal_pos_iff.mp hmass_pos).1
    let Q : Measure ℝ≥0 := truncatedMeasure (Ps n : Measure ℝ≥0) M
    have : IsProbabilityMeasure Q := isProbabilityMeasure_truncatedMeasure hM_pos_n
    have hQ_eq : Q = ((Ps n : Measure ℝ≥0) (Iic M))⁻¹ • (Ps n : Measure ℝ≥0).restrict (Iic M) :=
      truncatedMeasure_def _ _
    have hQ_ae_Iic : ∀ᵐ x ∂Q, x ∈ Iic M := by
      rw [hQ_eq]
      exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Iic) _
    have hQ_int_eq : ∀ f : ℝ≥0 → ℝ,
        ∫ x, f x ∂Q = ((Ps n : Measure ℝ≥0).real (Iic M))⁻¹ *
          ∫ x in Iic M, f x ∂(Ps n : Measure ℝ≥0) := fun _ ↦ by
      rw [hQ_eq, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul]
    have hQ_int2 : Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ 2) Q := by
      refine (integrable_const ((M : ℝ) ^ 2)).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [hQ_ae_Iic] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ x.coe_nonneg (NNReal.coe_le_coe.mpr hx) 2
    have hQ_mu_ge : μ₀ ≤ ∫ x : ℝ≥0, (x : ℝ) ∂Q := by
      rw [hQ_int_eq]
      have h1 : (1 : ℝ) ≤ ((Ps n : Measure ℝ≥0).real (Iic M))⁻¹ :=
        (one_le_inv₀ hmass_pos).mpr measureReal_le_one
      have hmom1_ge : μ₀ ≤ ∫ x in Iic M, (x : ℝ) ∂(Ps n : Measure ℝ≥0) := hmom1.le
      calc μ₀ ≤ 1 * ∫ x in Iic M, (x : ℝ) ∂(Ps n : Measure ℝ≥0) := by linarith
        _ ≤ ((Ps n : Measure ℝ≥0).real (Iic M))⁻¹ *
            ∫ x in Iic M, (x : ℝ) ∂(Ps n : Measure ℝ≥0) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
    have hQ0 : Q {0} < 1 := by
      by_contra hge
      have hQ0_eq : Q {0} = 1 := le_antisymm prob_le_one (le_of_not_gt hge)
      have hzero : ∫ x : ℝ≥0, (x : ℝ) ∂Q = 0 := by
        refine integral_eq_zero_of_ae ?_
        have hae : ∀ᵐ x ∂Q, x ∈ ({0} : Set ℝ≥0) := by
          rw [ae_iff, show {a : ℝ≥0 | a ∉ ({0} : Set ℝ≥0)} = ({0} : Set ℝ≥0)ᶜ from rfl,
            prob_compl_eq_one_sub (measurableSet_singleton 0), hQ0_eq, tsub_self]
        filter_upwards [hae] with x hx; simp [mem_singleton_iff.mp hx]
      linarith
    have hQ_m2_le : ∫ x : ℝ≥0, (x : ℝ) ^ 2 ∂Q ≤ (M : ℝ) ^ 2 := by
      calc ∫ x : ℝ≥0, (x : ℝ) ^ 2 ∂Q
          ≤ ∫ _ : ℝ≥0, (M : ℝ) ^ 2 ∂Q :=
            integral_mono_ae hQ_int2 (integrable_const _) (by
              filter_upwards [hQ_ae_Iic] with x hx
              exact pow_le_pow_left₀ x.coe_nonneg (NNReal.coe_le_coe.mpr hx) 2)
        _ = (M : ℝ) ^ 2 := by simp
    have hdom := delayedRenewalCDF_le_truncated (F₀ := (F₀s n : Measure ℝ≥0)) hM_pos_n hQ0 τ
    have hlorden := lorden_delayedRenewalCDF_le (F₀ := (F₀s n : Measure ℝ≥0)) hQ0 hQ_int2 hτ
    have hterm1 : τ / (∫ x : ℝ≥0, (x : ℝ) ∂Q) ≤ (1 / μ₀) * τ := by
      rw [one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_left hτ hμ₀_pos hQ_mu_ge
    have hterm2 : (∫ x : ℝ≥0, (x : ℝ) ^ 2 ∂Q) / (∫ x : ℝ≥0, (x : ℝ) ∂Q) ^ 2 ≤
        (M : ℝ) ^ 2 / μ₀ ^ 2 :=
      div_le_div₀ (sq_nonneg (M : ℝ)) hQ_m2_le (sq_pos_of_pos hμ₀_pos)
        (pow_le_pow_left₀ hμ₀_pos.le hQ_mu_ge 2)
    linarith
  let Cfin : ℝ := ∑ k ∈ Finset.range N, (Ps k : Measure ℝ≥0).renewalMeasure.real (Iic 1)
  have hfin_bound : ∀ n < N, ∀ τ ≥ 0,
      delayedRenewalCDF (Ps n : Measure ℝ≥0) (F₀s n : Measure ℝ≥0) τ ≤ Cfin * τ + Cfin := by
    intro n hn τ hτ
    have hle1 : delayedRenewalCDF (Ps n : Measure ℝ≥0) (F₀s n : Measure ℝ≥0) τ ≤
        (Ps n : Measure ℝ≥0).renewalMeasure.real (Iic τ.toNNReal) := by
      rw [delayedRenewalCDF_of_nonneg _ _ hτ, measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono ((Ps n : Measure ℝ≥0).renewalMeasure_Iic_lt_top (hPn0 n) _).ne
        (delayedRenewalMeasure_Iic_le_renewalMeasure_Iic _ _ _)
    have hle2 : (Ps n : Measure ℝ≥0).renewalMeasure.real (Iic τ.toNNReal) ≤
        (τ + 1) * (Ps n : Measure ℝ≥0).renewalMeasure.real (Iic 1) := by
      have h1 := (Ps n : Measure ℝ≥0).renewalMeasure_Iic_le_add_one_mul τ.toNNReal
      have hfin_rhs : ((τ.toNNReal : ℝ≥0∞) + 1) * (Ps n : Measure ℝ≥0).renewalMeasure (Iic 1) ≠ ∞ :=
        ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ENNReal.one_ne_top⟩)
          ((Ps n : Measure ℝ≥0).renewalMeasure_Iic_lt_top (hPn0 n) 1).ne
      have h2 := ENNReal.toReal_mono hfin_rhs h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.one_ne_top,
        ENNReal.coe_toReal, Real.coe_toNNReal τ hτ, ENNReal.toReal_one] at h2
      simpa [measureReal_def] using h2
    have hle3 : (Ps n : Measure ℝ≥0).renewalMeasure.real (Iic 1) ≤ Cfin :=
      Finset.single_le_sum (f := fun k ↦ (Ps k : Measure ℝ≥0).renewalMeasure.real (Iic 1))
        (fun _ _ ↦ measureReal_nonneg) (Finset.mem_range.mpr hn)
    nlinarith
  let a : ℝ := max (1 / μ₀) (Cfin + 1)
  let b : ℝ := max ((M : ℝ) ^ 2 / μ₀ ^ 2 + 1) (Cfin + 1)
  refine ⟨a, lt_of_lt_of_le (one_div_pos.mpr hμ₀_pos) (le_max_left _ _),
    b, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun n τ hτ ↦ ?_⟩
  by_cases hn : N ≤ n
  · have := htail_bound n hn τ hτ
    have : 1 / μ₀ ≤ a := le_max_left _ _
    have : (M : ℝ) ^ 2 / μ₀ ^ 2 + 1 ≤ b := le_max_left _ _
    nlinarith
  · have := hfin_bound n (lt_of_not_ge hn) τ hτ
    have : Cfin ≤ a := (by linarith : Cfin ≤ Cfin + 1).trans (le_max_right _ _)
    have : Cfin ≤ b := (by linarith : Cfin ≤ Cfin + 1).trans (le_max_right _ _)
    nlinarith

/-- **Linear lower bound on the intrinsic renewal time scale `(3.17)`** (`solutions.tex:251`):
If `delayedRenewalCDF P F₀ τ ≤ a * τ + b` for all `τ ≥ 0` with `a > 0`, then
`(t - b) / a ≤ renewalTimeScale P F₀ t` for all `t : ℝ`. -/
theorem linear_lower_bound_renewalTimeScale {P F₀ : Measure ℝ≥0}
    [IsProbabilityMeasure P] [IsProbabilityMeasure F₀] (hP0 : P {0} < 1)
    {a b : ℝ} (ha : 0 < a) (hbound : ∀ τ ≥ 0, delayedRenewalCDF P F₀ τ ≤ a * τ + b)
    (t : ℝ) :
    (t - b) / a ≤ renewalTimeScale P F₀ t := by
  rw [renewalTimeScale_def, generalizedInverse_def]
  have hne : {s : ℝ | 0 ≤ s ∧ t < delayedRenewalCDF P F₀ s}.Nonempty := by
    obtain ⟨s, hs0, hst⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      ((tendsto_delayedRenewalCDF_atTop (F₀ := F₀) hP0).eventually (eventually_gt_atTop t))).exists
    exact ⟨s, hs0, hst⟩
  refine le_csInf hne fun s hs ↦ ?_
  have h1 : t < a * s + b := lt_of_lt_of_le hs.2 (hbound s hs.1)
  rw [div_le_iff₀ ha]; linarith

/-! ## Section 2: Dominated Convergence of Renewal-Scaled Laplace Transforms -/

private lemma tendsto_renewalTimeScale_at_continuousAt {F₀s Ps : ℕ → ProbabilityMeasure ℝ≥0}
    {F₀ P : ProbabilityMeasure ℝ≥0}
    (hF₀ : Tendsto F₀s atTop (𝓝 F₀)) (hP : Tendsto Ps atTop (𝓝 P))
    (hP0 : (P : Measure ℝ≥0) {0} < 1) (hPn0 : ∀ n, (Ps n : Measure ℝ≥0) {0} < 1)
    {s : ℝ} (hs_cont : ContinuousAt (renewalTimeScale (P : Measure ℝ≥0) (F₀ : Measure ℝ≥0)) s) :
    Tendsto (fun n ↦ renewalTimeScale (Ps n : Measure ℝ≥0) (F₀s n : Measure ℝ≥0) s) atTop
      (𝓝 (renewalTimeScale (P : Measure ℝ≥0) (F₀ : Measure ℝ≥0) s)) := by
  have hEq : renewalTimeScale (P : Measure ℝ≥0) (F₀ : Measure ℝ≥0) =
      generalizedInverse (delayedRenewalCDF (P : Measure ℝ≥0) (F₀ : Measure ℝ≥0)) :=
    funext (renewalTimeScale_def _ _)
  simp_rw [renewalTimeScale_def]
  exact tendsto_generalizedInverse_of_tendsto_at_continuousAt
    (fun n ↦ (monotone_delayedRenewalCDF (hPn0 n)).monotoneOn _)
    (fun n ↦ tendsto_delayedRenewalCDF_atTop (hPn0 n))
    ((monotone_delayedRenewalCDF hP0).monotoneOn _)
    (tendsto_delayedRenewalCDF_atTop hP0)
    (fun x hx hcx ↦ tendsto_delayedRenewalCDF_of_tendsto hF₀ hP hP0 hPn0 hx hcx)
    (hEq ▸ hs_cont)

/-- **Dominated convergence of the renewal-scaled integral `(3.13)`** (`solutions.tex:228-254`):
Under weak convergence `F₀s → F₀`, `Ps → P` with `P {0} < 1` and `∀ n, (Ps n) {0} < 1`,
`∫_t^∞ e^{-q τⁿ(s)} ds → ∫_t^∞ e^{-q τ(s)} ds` for all `t : ℝ` and `q > 0`. -/
theorem tendsto_integral_exp_neg_mul_renewalTimeScale {F₀s Ps : ℕ → ProbabilityMeasure ℝ≥0}
    {F₀ P : ProbabilityMeasure ℝ≥0}
    (hF₀ : Tendsto F₀s atTop (𝓝 F₀)) (hP : Tendsto Ps atTop (𝓝 P))
    (hP0 : (P : Measure ℝ≥0) {0} < 1) (hPn0 : ∀ n, (Ps n : Measure ℝ≥0) {0} < 1)
    {t q : ℝ} (hq : 0 < q) :
    Tendsto (fun n ↦ ∫ s in Ici t,
        Real.exp (-q * renewalTimeScale (Ps n : Measure ℝ≥0) (F₀s n : Measure ℝ≥0) s)) atTop
      (𝓝 (∫ s in Ici t,
        Real.exp (-q * renewalTimeScale (P : Measure ℝ≥0) (F₀ : Measure ℝ≥0) s))) := by
  obtain ⟨a, ha_pos, b, _, hunif⟩ :=
    exists_uniform_linear_bound_delayedRenewalCDF F₀s hP hP0 hPn0
  let bound : ℝ → ℝ := fun s ↦ Real.exp (-q * ((s - b) / a))
  have hbound_int : IntegrableOn bound (Ici t) volume := by
    have hrew : bound = fun s : ℝ ↦ Real.exp (q * b / a) * Real.exp (-(q / a) * s) := by
      ext s; dsimp [bound]; rw [← Real.exp_add]; congr 1; field_simp [ha_pos.ne']; ring
    rw [hrew]
    exact (integrableOn_congr_set_ae Ioi_ae_eq_Ici).mp
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (div_pos hq ha_pos)) t).const_mul _)
  have hmeas : ∀ n, AEStronglyMeasurable (fun s : ℝ ↦
      Real.exp (-q * renewalTimeScale (Ps n : Measure ℝ≥0) (F₀s n : Measure ℝ≥0) s))
      (volume.restrict (Ici t)) := fun n ↦ by
    have hτ_mono : Monotone (renewalTimeScale (Ps n : Measure ℝ≥0) (F₀s n : Measure ℝ≥0)) :=
      fun _ _ hxy ↦ by
        rw [renewalTimeScale_def, renewalTimeScale_def]
        exact monotone_generalizedInverse (tendsto_delayedRenewalCDF_atTop (hPn0 n)) hxy
    exact (Real.measurable_exp.comp (measurable_const.mul hτ_mono.measurable)).aestronglyMeasurable
  have hdom : ∀ n, ∀ᵐ s ∂(volume.restrict (Ici t)),
      ‖Real.exp (-q * renewalTimeScale (Ps n : Measure ℝ≥0) (F₀s n : Measure ℝ≥0) s)‖ ≤
        bound s := fun n ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s _
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hlow := linear_lower_bound_renewalTimeScale (hPn0 n) ha_pos (hunif n) s
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hae_lim : ∀ᵐ s ∂(volume.restrict (Ici t)),
      Tendsto (fun n ↦
          Real.exp (-q * renewalTimeScale (Ps n : Measure ℝ≥0) (F₀s n : Measure ℝ≥0) s))
        atTop (𝓝 (Real.exp (-q * renewalTimeScale (P : Measure ℝ≥0) (F₀ : Measure ℝ≥0) s))) := by
    have hτ_mono : Monotone (renewalTimeScale (P : Measure ℝ≥0) (F₀ : Measure ℝ≥0)) :=
      fun _ _ hxy ↦ by
        rw [renewalTimeScale_def, renewalTimeScale_def]
        exact monotone_generalizedInverse (tendsto_delayedRenewalCDF_atTop hP0) hxy
    have hae_cont : ∀ᵐ s ∂(volume.restrict (Ici t)),
        ContinuousAt (renewalTimeScale (P : Measure ℝ≥0) (F₀ : Measure ℝ≥0)) s := by
      rw [ae_restrict_iff' measurableSet_Ici]
      filter_upwards [compl_mem_ae_iff.mpr
        (hτ_mono.countable_not_continuousAt.measure_zero volume)] with s hs _
      exact not_not.mp hs
    filter_upwards [hae_cont] with s hs_cont
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.tendsto.comp
      (tendsto_renewalTimeScale_at_continuousAt hF₀ hP hP0 hPn0 hs_cont)
  exact tendsto_integral_of_dominated_convergence bound hmeas hbound_int hdom hae_lim

/-- **Pointwise convergence of renewal-scaled Laplace transforms** (`solutions.tex:211-254`):
Under weak convergence `F₀s → F₀`, `Ps → P` with `P {0} < 1` and `∀ n, (Ps n) {0} < 1`,
`F̄_tⁿ(q) → F̄_t(q)` at every continuity point `t` of `τ(t) = A†(t)` and every `q > 0`. -/
theorem tendsto_renewalScaledLaplace_of_tendsto {F₀s Ps : ℕ → ProbabilityMeasure ℝ≥0}
    {F₀ P : ProbabilityMeasure ℝ≥0}
    (hF₀ : Tendsto F₀s atTop (𝓝 F₀)) (hP : Tendsto Ps atTop (𝓝 P))
    (hP0 : (P : Measure ℝ≥0) {0} < 1) (hPn0 : ∀ n, (Ps n : Measure ℝ≥0) {0} < 1)
    {t : ℝ}
    (hcont : ContinuousAt (renewalTimeScale (P : Measure ℝ≥0) (F₀ : Measure ℝ≥0)) t)
    {q : ℝ} (hq : 0 < q) :
    Tendsto (fun n ↦ renewalScaledLaplace (Ps n : Measure ℝ≥0) (F₀s n : Measure ℝ≥0) t q) atTop
      (𝓝 (renewalScaledLaplace (P : Measure ℝ≥0) (F₀ : Measure ℝ≥0) t q)) := by
  have hfactor : ∀ (Q R : Measure ℝ≥0),
      renewalScaledLaplace Q R t q =
        (1 - laplaceTransform Q q) * Real.exp (q * renewalTimeScale Q R t) *
          ∫ s in Ici t, Real.exp (-q * renewalTimeScale Q R s) := fun Q R ↦ by
    rw [renewalScaledLaplace_of_pos Q R t hq, mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun _ _ ↦ ?_
    rw [← Real.exp_add]; congr 1; ring
  simp_rw [hfactor]
  have h1 : Tendsto (fun n ↦ 1 - laplaceTransform (Ps n : Measure ℝ≥0) q) atTop
      (𝓝 (1 - laplaceTransform (P : Measure ℝ≥0) q)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_laplaceTransform_of_tendsto hP hq.le)
  have h2 : Tendsto
      (fun n ↦ Real.exp (q * renewalTimeScale (Ps n : Measure ℝ≥0) (F₀s n : Measure ℝ≥0) t)) atTop
      (𝓝 (Real.exp (q * renewalTimeScale (P : Measure ℝ≥0) (F₀ : Measure ℝ≥0) t))) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.tendsto.comp
      (tendsto_renewalTimeScale_at_continuousAt hF₀ hP hP0 hPn0 hcont)
  exact (h1.mul h2).mul (tendsto_integral_exp_neg_mul_renewalTimeScale hF₀ hP hP0 hPn0 hq)

/-! ## Section 6: Theorem 4(1) and Theorem 4(2) — Measure-Valued Renewal-Scaled Solutions -/

/-- Continuity of the tail integral `t ↦ ∫_t^∞ e^{-q τ(s)} ds` on `[0, ∞)` for `q > 0`. -/
theorem continuousOn_integral_exp_neg_mul_renewalTimeScale {P F₀ : Measure ℝ≥0}
    [IsProbabilityMeasure P] [IsProbabilityMeasure F₀] (hP0 : P {0} < 1)
    {q : ℝ} (hq : 0 < q) :
    ContinuousOn (fun t : ℝ ↦ ∫ s in Ici t, Real.exp (-q * renewalTimeScale P F₀ s)) (Ici 0) := by
  let τ := renewalTimeScale P F₀
  let f : ℝ → ℝ := fun s ↦ Real.exp (-q * τ s)
  have hint : IntegrableOn f (Ici 0) volume :=
    (integrableOn_exp_neg_mul_renewalTimeScale (F₀ := F₀) hP0 hq).1
  have hsplit : ∀ t ≥ 0,
      ∫ s in Ici t, f s = (∫ s in Ici (0 : ℝ), f s) - ∫ s in (0 : ℝ)..t, f s := by
    intro t ht
    have hUnion : Ico (0 : ℝ) t ∪ Ici t = Ici 0 := Ico_union_Ici_eq_Ici ht
    have hDisj : Disjoint (Ico (0 : ℝ) t) (Ici t) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx1.2.not_ge hx2
    have hsum : (∫ s in Ici (0 : ℝ), f s) =
        (∫ s in Ico (0 : ℝ) t, f s) + ∫ s in Ici t, f s := by
      rw [← hUnion, setIntegral_union hDisj measurableSet_Ici
        (hint.mono_set Ico_subset_Ici_self) (hint.mono_set (Ici_subset_Ici.mpr ht))]
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht] at hsum
    linarith
  refine (continuousOn_const.sub ?_).congr (fun t ht ↦ hsplit t ht)
  intro t ht
  have ht0 : 0 ≤ t := ht
  have hint_Icc : IntervalIntegrable f volume 0 (t + 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : (0 : ℝ) ≤ t + 1)).mpr
      (hint.mono_set fun _ hx ↦ hx.1.le)
  have hprim : ContinuousOn (fun s ↦ ∫ r in (0 : ℝ)..s, f r) (Icc 0 (t + 1)) := by
    rw [← uIcc_of_le (by linarith : (0 : ℝ) ≤ t + 1)]
    exact intervalIntegral.continuousOn_primitive_interval' hint_Icc
      (by rw [uIcc_of_le (by linarith)]; exact ⟨le_rfl, by linarith⟩)
  have hnhds : Icc (0 : ℝ) (t + 1) ∈ 𝓝[Ici (0 : ℝ)] t := by
    rw [mem_nhdsWithin]
    refine ⟨Iio (t + 1), isOpen_Iio, show t < t + 1 by linarith, fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩
  exact hprim.continuousWithinAt ⟨ht0, by linarith⟩ |>.mono_of_mem_nhdsWithin hnhds

/-- Positivity of the tail integral `∫_t^∞ e^{-q τ(s)} ds > 0` for all `t ≥ 0` and `q > 0`. -/
theorem integral_exp_neg_mul_renewalTimeScale_pos {P F₀ : Measure ℝ≥0}
    [IsProbabilityMeasure P] [IsProbabilityMeasure F₀] (hP0 : P {0} < 1)
    {t q : ℝ} (ht : 0 ≤ t) (hq : 0 < q) :
    0 < ∫ s in Ici t, Real.exp (-q * renewalTimeScale P F₀ s) := by
  let τ := renewalTimeScale P F₀
  have hτ_mono : Monotone τ := fun _ _ hxy ↦ by
    dsimp [τ]; rw [renewalTimeScale_def, renewalTimeScale_def]
    exact monotone_generalizedInverse (tendsto_delayedRenewalCDF_atTop hP0) hxy
  have hint : IntegrableOn (fun s : ℝ ↦ Real.exp (-q * τ s)) (Ici t) volume :=
    (integrableOn_exp_neg_mul_renewalTimeScale (F₀ := F₀) hP0 hq).1.mono_set
      (Ici_subset_Ici.mpr ht)
  have hle1 : ∫ s in Icc t (t + 1), Real.exp (-q * τ (t + 1)) ≤
      ∫ s in Icc t (t + 1), Real.exp (-q * τ s) :=
    setIntegral_mono_on (integrableOn_const (by simp))
      (hint.mono_set fun _ hx ↦ hx.1) measurableSet_Icc fun s hs ↦
        Real.exp_le_exp.mpr (by nlinarith [hτ_mono hs.2])
  have hle2 : ∫ s in Icc t (t + 1), Real.exp (-q * τ s) ≤
      ∫ s in Ici t, Real.exp (-q * τ s) :=
    setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      (Eventually.of_forall fun _ hx ↦ hx.1)
  have hc : ∫ _ in Icc t (t + 1), Real.exp (-q * τ (t + 1)) = Real.exp (-q * τ (t + 1)) := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
      show t + 1 - t = 1 by ring, ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]
  exact lt_of_lt_of_le (Real.exp_pos _) (hc ▸ hle1.trans hle2)

/-- Right-continuity of `t ↦ renewalScaledLaplace P F₀ t q` on `[0, ∞)` for every `q > 0`. -/
theorem continuousWithinAt_renewalScaledLaplace_Ici {P F₀ : Measure ℝ≥0}
    [IsProbabilityMeasure P] [IsProbabilityMeasure F₀] (hP0 : P {0} < 1)
    {t q : ℝ} (ht : 0 ≤ t) (hq : 0 < q) :
    ContinuousWithinAt (fun s ↦ renewalScaledLaplace P F₀ s q) (Ici t) t := by
  have hfactor : ∀ s : ℝ, renewalScaledLaplace P F₀ s q =
      (1 - laplaceTransform P q) * Real.exp (q * renewalTimeScale P F₀ s) *
        ∫ r in Ici s, Real.exp (-q * renewalTimeScale P F₀ r) := fun s ↦ by
    rw [renewalScaledLaplace_of_pos P F₀ s hq, mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun _ _ ↦ ?_
    rw [← Real.exp_add]; congr 1; ring
  simp_rw [hfactor]
  have hτ_rc : ContinuousWithinAt (renewalTimeScale P F₀) (Ici t) t := by
    have hEq : renewalTimeScale P F₀ = generalizedInverse (delayedRenewalCDF P F₀) :=
      funext (renewalTimeScale_def P F₀)
    rw [hEq]
    exact continuousWithinAt_generalizedInverse_Ici
      ((monotone_delayedRenewalCDF hP0).monotoneOn _)
      (tendsto_delayedRenewalCDF_atTop hP0) t
  have hexp_rc : ContinuousWithinAt (fun s ↦ Real.exp (q * renewalTimeScale P F₀ s)) (Ici t) t :=
    (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousAt.comp_continuousWithinAt hτ_rc
  have hint_rc : ContinuousWithinAt
      (fun s ↦ ∫ r in Ici s, Real.exp (-q * renewalTimeScale P F₀ r)) (Ici t) t :=
    ContinuousWithinAt.mono
      ((continuousOn_integral_exp_neg_mul_renewalTimeScale (F₀ := F₀) hP0 hq).continuousWithinAt ht)
      (Ici_subset_Ici.mpr ht)
  exact (continuousWithinAt_const.mul hexp_rc).mul hint_rc

private lemma exists_seq_continuousAt_gt_tendsto {f : ℝ → ℝ} (hf : Monotone f) (t : ℝ) :
    ∃ s : ℕ → ℝ, (∀ k, t < s k) ∧ (∀ k, ContinuousAt f (s k)) ∧ Tendsto s atTop (𝓝 t) := by
  have hpick : ∀ k : ℕ, ∃ y ∈ Ioo t (t + 1 / ((k : ℝ) + 1)), ContinuousAt f y := fun k ↦ by
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have huncnt : ¬ (Ioo t (t + 1 / ((k : ℝ) + 1))).Countable := fun hc ↦ by
      have h0 : volume (Ioo t (t + 1 / ((k : ℝ) + 1))) = 0 := hc.measure_zero volume
      rw [Real.volume_Ioo, add_sub_cancel_left] at h0
      exact (ENNReal.ofReal_pos.mpr hpos).ne' h0
    have hne : (Ioo t (t + 1 / ((k : ℝ) + 1)) \ {y : ℝ | ¬ ContinuousAt f y}).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
      exact huncnt (hf.countable_not_continuousAt.mono hemp)
    obtain ⟨y, hy1, hy2⟩ := hne
    exact ⟨y, hy1, not_not.mp hy2⟩
  choose s hs_mem hs_cont using hpick
  refine ⟨s, fun k ↦ (hs_mem k).1, hs_cont, ?_⟩
  have htop : Tendsto (fun k : ℕ ↦ t + 1 / ((k : ℝ) + 1)) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
    (fun k ↦ (hs_mem k).1.le) (fun k ↦ (hs_mem k).2.le)

private lemma representsLaplace_renewalScaledMeasure_of_continuousAt {P F₀ : Measure ℝ≥0}
    [IsProbabilityMeasure P] [IsProbabilityMeasure F₀] (hP0 : P {0} < 1)
    {t : ℝ} (ht : 0 ≤ t) (hcont : ContinuousAt (renewalTimeScale P F₀) t) :
    RepresentsLaplace (renewalScaledMeasure P F₀ t) (renewalScaledLaplace P F₀ t) := by
  let Pm : ProbabilityMeasure ℝ≥0 := ⟨P, inferInstance⟩
  let F₀m : ProbabilityMeasure ℝ≥0 := ⟨F₀, inferInstance⟩
  obtain ⟨u₀s, hu₀s, hu₀_lim⟩ := exists_seq_classicalDensitySpace_tendsto F₀m
  obtain ⟨ps, hps, hp_lim⟩ := exists_seq_classicalDensitySpace_tendsto Pm
  let Fns : ℕ → ProbabilityMeasure ℝ≥0 := fun n ↦
    ⟨densityMeasure (fun x ↦ strongSolution (ps n) (u₀s n) x
      (renewalTimeScale (densityMeasure (ps n)) (densityMeasure (u₀s n)) t)),
      isProbabilityMeasure_densityMeasure (ClassicalDensitySpace.continuousDensitySpace
        (strongSolution_mem_classicalDensitySpace
          (ClassicalDensitySpace.continuousDensitySpace (hps n)) (hu₀s n)
          (by rw [renewalTimeScale_def]; exact generalizedInverse_nonneg _ t)))⟩
  have hlap_lim : ∀ q > 0, Tendsto (fun n ↦ laplaceTransform (Fns n : Measure ℝ≥0) q) atTop
      (𝓝 (renewalScaledLaplace P F₀ t q)) := by
    intro q hq
    have hEq : ∀ n, laplaceTransform (Fns n : Measure ℝ≥0) q =
        renewalScaledLaplace (densityMeasure (ps n)) (densityMeasure (u₀s n)) t q := fun n ↦
      laplaceTransform_strongSolution_rescaled
        (ClassicalDensitySpace.continuousDensitySpace (hps n)) (hu₀s n) ht hq
    simp_rw [hEq]
    have hlim := tendsto_renewalScaledLaplace_of_tendsto hu₀_lim hp_lim hP0
      (fun n ↦ by
        rw [classicalDensityProbMeasure_toMeasure]
        exact densityMeasure_singleton_zero_lt_one (ps n)) hcont hq
    simpa only [classicalDensityProbMeasure_toMeasure, Pm, F₀m, ProbabilityMeasure.coe_mk]
      using hlim
  obtain ⟨μ, _, hμ_rep⟩ := exists_tendsto_of_tendsto_laplaceTransform hlap_lim
    (tendsto_renewalScaledLaplace_zero (F₀ := F₀) hP0 ht)
  have hrep_eq : RepresentsLaplace (μ : Measure ℝ≥0) (renewalScaledLaplace P F₀ t) := by
    rw [representsLaplace_iff]
    refine ⟨inferInstance, fun q hq ↦ ?_⟩
    rcases hq.eq_or_lt with rfl | hq_pos
    · rw [renewalScaledLaplace_zero, laplaceTransform_zero, probReal_univ]
    · have h1 := hμ_rep.eq_laplaceTransform hq_pos.le
      simp only [hq_pos, ↓reduceIte] at h1
      exact h1
  have hEq : (μ : Measure ℝ≥0) = renewalScaledMeasure P F₀ t := by
    rw [renewalScaledMeasure_def]
    exact eq_bernsteinMeasure _ hrep_eq
  exact hEq ▸ hrep_eq

/-- **Laplace representation of `renewalScaledMeasure` for all `t ≥ 0`** (`solutions.tex:184-196`):
For any probability measures `P, F₀` on `ℝ≥0` with `P {0} < 1` and every `t ≥ 0` (including jump
points of `A†`), `renewalScaledMeasure P F₀ t` has Laplace transform
`renewalScaledLaplace P F₀ t`. -/
theorem representsLaplace_renewalScaledMeasure {P F₀ : Measure ℝ≥0}
    [IsProbabilityMeasure P] [IsProbabilityMeasure F₀] (hP0 : P {0} < 1)
    {t : ℝ} (ht : 0 ≤ t) :
    RepresentsLaplace (renewalScaledMeasure P F₀ t) (renewalScaledLaplace P F₀ t) := by
  have hτ_mono : Monotone (renewalTimeScale P F₀) := fun _ _ hxy ↦ by
    rw [renewalTimeScale_def, renewalTimeScale_def]
    exact monotone_generalizedInverse (tendsto_delayedRenewalCDF_atTop hP0) hxy
  obtain ⟨s, hs_gt, hs_cont, hs_lim⟩ := exists_seq_continuousAt_gt_tendsto hτ_mono t
  have hs_prob : ∀ k, IsProbabilityMeasure (renewalScaledMeasure P F₀ (s k)) := fun k ↦
    ⟨by
      have hrep := representsLaplace_renewalScaledMeasure_of_continuousAt (F₀ := F₀) hP0
        (ht.trans (hs_gt k).le) (hs_cont k)
      have h0 := hrep.eq_laplaceTransform le_rfl
      rw [renewalScaledLaplace_zero, laplaceTransform_zero, measureReal_def] at h0
      have hfin := measure_ne_top (renewalScaledMeasure P F₀ (s k)) univ
      rw [← ENNReal.ofReal_toReal hfin, ← h0, ENNReal.ofReal_one]⟩
  let μs : ℕ → ProbabilityMeasure ℝ≥0 := fun k ↦ ⟨renewalScaledMeasure P F₀ (s k), hs_prob k⟩
  have hlap_lim : ∀ q > 0, Tendsto (fun k ↦ laplaceTransform (μs k : Measure ℝ≥0) q) atTop
      (𝓝 (renewalScaledLaplace P F₀ t q)) := by
    intro q hq
    have hEq : ∀ k, laplaceTransform (μs k : Measure ℝ≥0) q =
        renewalScaledLaplace P F₀ (s k) q := fun k ↦
      ((representsLaplace_renewalScaledMeasure_of_continuousAt (F₀ := F₀) hP0
        (ht.trans (hs_gt k).le) (hs_cont k)).eq_laplaceTransform hq.le).symm
    simp_rw [hEq]
    have hrc := continuousWithinAt_renewalScaledLaplace_Ici (F₀ := F₀) hP0 ht hq
    exact hrc.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs_lim
      (Eventually.of_forall fun k ↦ (hs_gt k).le))
  obtain ⟨μ, _, hμ_rep⟩ := exists_tendsto_of_tendsto_laplaceTransform hlap_lim
    (tendsto_renewalScaledLaplace_zero (F₀ := F₀) hP0 ht)
  have hrep_eq : RepresentsLaplace (μ : Measure ℝ≥0) (renewalScaledLaplace P F₀ t) := by
    rw [representsLaplace_iff]
    refine ⟨inferInstance, fun q hq ↦ ?_⟩
    rcases hq.eq_or_lt with rfl | hq_pos
    · rw [renewalScaledLaplace_zero, laplaceTransform_zero, probReal_univ]
    · have h1 := hμ_rep.eq_laplaceTransform hq_pos.le
      simp only [hq_pos, ↓reduceIte] at h1
      exact h1
  have hEq : (μ : Measure ℝ≥0) = renewalScaledMeasure P F₀ t := by
    rw [renewalScaledMeasure_def]
    exact eq_bernsteinMeasure _ hrep_eq
  exact hEq ▸ hrep_eq

/-- **Theorem 4(2)** (`solutions.tex:196`): For any nondefective `P ∈ 𝒫(ℝ⁺)` (`P {0} < 1`) and
`F₀ ∈ 𝒫(ℝ⁺)`, the renewal-scaled measure `F_t = renewalScaledMeasure P F₀ t` is a probability
measure on `ℝ⁺` for all `t ≥ 0`. -/
theorem isProbabilityMeasure_renewalScaledMeasure {P F₀ : Measure ℝ≥0}
    [IsProbabilityMeasure P] [IsProbabilityMeasure F₀] (hP0 : P {0} < 1)
    {t : ℝ} (ht : 0 ≤ t) :
    IsProbabilityMeasure (renewalScaledMeasure P F₀ t) := by
  refine ⟨?_⟩
  have hrep := representsLaplace_renewalScaledMeasure (F₀ := F₀) hP0 ht
  have h0 := hrep.eq_laplaceTransform le_rfl
  rw [renewalScaledLaplace_zero, laplaceTransform_zero, measureReal_def] at h0
  have hfin := measure_ne_top (renewalScaledMeasure P F₀ t) univ
  rw [← ENNReal.ofReal_toReal hfin, ← h0, ENNReal.ofReal_one]

/-- The Laplace transform of `renewalScaledMeasure P F₀ t` equals `renewalScaledLaplace P F₀ t q`
for all `t ≥ 0` and `q ≥ 0`. -/
theorem laplaceTransform_renewalScaledMeasure {P F₀ : Measure ℝ≥0}
    [IsProbabilityMeasure P] [IsProbabilityMeasure F₀] (hP0 : P {0} < 1)
    {t q : ℝ} (ht : 0 ≤ t) (hq : 0 ≤ q) :
    laplaceTransform (renewalScaledMeasure P F₀ t) q = renewalScaledLaplace P F₀ t q :=
  ((representsLaplace_renewalScaledMeasure (F₀ := F₀) hP0 ht).eq_laplaceTransform hq).symm

/-- **Existence of measure-valued renewal-scaled solutions** (Definition 3 & Theorem 4(2),
`solutions.tex:184-196`): for any `P, F₀ ∈ 𝒫(ℝ⁺)` with `P {0} < 1`, `renewalScaledMeasure P F₀`
is a renewal-scaled solution. -/
theorem isRenewalScaledSolution_renewalScaledMeasure {P F₀ : Measure ℝ≥0}
    [IsProbabilityMeasure P] [IsProbabilityMeasure F₀] (hP0 : P {0} < 1) :
    IsRenewalScaledSolution P F₀ (renewalScaledMeasure P F₀) := by
  rw [isRenewalScaledSolution_iff]
  refine ⟨inferInstance, inferInstance,
    fun t ht ↦ isProbabilityMeasure_renewalScaledMeasure (F₀ := F₀) hP0 ht,
    fun t ht q hq ↦ ?_⟩
  rw [laplaceTransform_renewalScaledMeasure (F₀ := F₀) hP0 ht hq.le,
    renewalScaledLaplace_of_pos P F₀ t hq]

/-- **Uniqueness of renewal-scaled solutions** (Definition 3, `solutions.tex:184-186`):
any `F` satisfying `IsRenewalScaledSolution P F₀ F` coincides with `renewalScaledMeasure P F₀`
for all `t ≥ 0`. -/
theorem isRenewalScaledSolution_unique {P F₀ : Measure ℝ≥0} {F : ℝ → Measure ℝ≥0}
    (hF : IsRenewalScaledSolution P F₀ F) {t : ℝ} (ht : 0 ≤ t) :
    F t = renewalScaledMeasure P F₀ t := by
  obtain ⟨_, _, hFprob, hFlap⟩ := isRenewalScaledSolution_iff.mp hF
  have : IsProbabilityMeasure (F t) := hFprob t ht
  have hrep : RepresentsLaplace (F t) (renewalScaledLaplace P F₀ t) := by
    rw [representsLaplace_iff]
    refine ⟨inferInstance, fun q hq ↦ ?_⟩
    rcases hq.eq_or_lt with rfl | hq_pos
    · rw [renewalScaledLaplace_zero, laplaceTransform_zero, probReal_univ]
    · rw [renewalScaledLaplace_of_pos P F₀ t hq_pos]
      exact (hFlap t ht q hq_pos).symm
  rw [renewalScaledMeasure_def]
  exact eq_bernsteinMeasure _ hrep

/-- Canonical `ProbabilityMeasure ℝ≥0` packaging `renewalScaledMeasure P F₀ t` for `t ≥ 0`. -/
noncomputable def renewalScaledProbMeasure (P F₀ : Measure ℝ≥0)
    [IsProbabilityMeasure P] [IsProbabilityMeasure F₀] (hP0 : P {0} < 1)
    {t : ℝ} (ht : 0 ≤ t) : ProbabilityMeasure ℝ≥0 :=
  ⟨renewalScaledMeasure P F₀ t, isProbabilityMeasure_renewalScaledMeasure (F₀ := F₀) hP0 ht⟩

@[simp]
theorem renewalScaledProbMeasure_toMeasure (P F₀ : Measure ℝ≥0)
    [IsProbabilityMeasure P] [IsProbabilityMeasure F₀] (hP0 : P {0} < 1)
    {t : ℝ} (ht : 0 ≤ t) :
    ((renewalScaledProbMeasure P F₀ hP0 ht : ProbabilityMeasure ℝ≥0) : Measure ℝ≥0) =
      renewalScaledMeasure P F₀ t := by rfl

/-- **General weak convergence of renewal-scaled solutions** (`solutions.tex:194, 211-254`):
If `F₀s → F₀` and `Ps → P` weakly in `ProbabilityMeasure ℝ≥0` with `P {0} < 1` and
`∀ n, (Ps n) {0} < 1`, then `F_tⁿ → F_t` weakly at every continuity point `t ≥ 0` of `A†`. -/
theorem tendsto_renewalScaledProbMeasure_of_tendsto {F₀s Ps : ℕ → ProbabilityMeasure ℝ≥0}
    {F₀ P : ProbabilityMeasure ℝ≥0}
    (hF₀ : Tendsto F₀s atTop (𝓝 F₀)) (hP : Tendsto Ps atTop (𝓝 P))
    (hP0 : (P : Measure ℝ≥0) {0} < 1) (hPn0 : ∀ n, (Ps n : Measure ℝ≥0) {0} < 1)
    {t : ℝ} (ht : 0 ≤ t)
    (hcont : ContinuousAt (renewalTimeScale (P : Measure ℝ≥0) (F₀ : Measure ℝ≥0)) t) :
    Tendsto
      (fun n ↦ renewalScaledProbMeasure (Ps n : Measure ℝ≥0) (F₀s n : Measure ℝ≥0) (hPn0 n) ht)
      atTop
      (𝓝 (renewalScaledProbMeasure (P : Measure ℝ≥0) (F₀ : Measure ℝ≥0) hP0 ht)) := by
  refine tendsto_of_tendsto_laplaceTransform fun q hq ↦ ?_
  simp_rw [renewalScaledProbMeasure_toMeasure]
  rw [laplaceTransform_renewalScaledMeasure (F₀ := (F₀ : Measure ℝ≥0)) hP0 ht hq.le]
  have hEq : ∀ n, laplaceTransform (renewalScaledMeasure (Ps n : Measure ℝ≥0)
      (F₀s n : Measure ℝ≥0) t) q =
      renewalScaledLaplace (Ps n : Measure ℝ≥0) (F₀s n : Measure ℝ≥0) t q := fun n ↦
    laplaceTransform_renewalScaledMeasure (F₀ := (F₀s n : Measure ℝ≥0)) (hPn0 n) ht hq.le
  simp_rw [hEq]
  exact tendsto_renewalScaledLaplace_of_tendsto hF₀ hP hP0 hPn0 hcont hq

/-- Probability measure on `ℝ≥0` associated with a continuous density
`p ∈ ContinuousDensitySpace`. -/
noncomputable def continuousDensityProbMeasure {p : ℝ → ℝ} (hp : p ∈ ContinuousDensitySpace) :
    ProbabilityMeasure ℝ≥0 :=
  ⟨densityMeasure p, isProbabilityMeasure_densityMeasure hp⟩

@[simp]
theorem continuousDensityProbMeasure_toMeasure {p : ℝ → ℝ} (hp : p ∈ ContinuousDensitySpace) :
    ((continuousDensityProbMeasure hp : ProbabilityMeasure ℝ≥0) : Measure ℝ≥0) =
      densityMeasure p := by rfl

/-- Renewal-scaled strong solution packaged as a `ProbabilityMeasure ℝ≥0` at time `t ≥ 0`. -/
noncomputable def strongSolutionRescaledProbMeasure {p u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hp : p ∈ ContinuousDensitySpace) (hu : IsStrongSolution p u₀ u) {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityMeasure ℝ≥0 :=
  ⟨densityMeasure (fun x ↦ u x (renewalTimeScale (densityMeasure p) (densityMeasure u₀) t)), by
    have hu₀ : u₀ ∈ ClassicalDensitySpace := (isStrongSolution_iff.mp hu).1
    have : IsProbabilityMeasure (densityMeasure p) := isProbabilityMeasure_densityMeasure hp
    have : IsProbabilityMeasure (densityMeasure u₀) :=
      isProbabilityMeasure_densityMeasure (ClassicalDensitySpace.continuousDensitySpace hu₀)
    have hu_eq : ∀ x ≥ 0, u x (renewalTimeScale (densityMeasure p) (densityMeasure u₀) t) =
        strongSolution p u₀ x (renewalTimeScale (densityMeasure p) (densityMeasure u₀) t) :=
      fun x hx ↦ isStrongSolution_eq_strongSolution hp hu hx
        (by rw [renewalTimeScale_def]; exact generalizedInverse_nonneg _ t)
    have hmeas_eq : densityMeasure (fun x ↦ u x
        (renewalTimeScale (densityMeasure p) (densityMeasure u₀) t)) =
        renewalScaledMeasure (densityMeasure p) (densityMeasure u₀) t := by
      rw [← densityMeasure_strongSolution_rescaled_eq_renewalScaledMeasure hp hu₀ ht]
      ext s hs
      rw [densityMeasure_apply _ hs, densityMeasure_apply _ hs]
      exact setLIntegral_congr_fun hs fun x _ ↦ by rw [hu_eq x x.coe_nonneg]
    rw [hmeas_eq]
    exact isProbabilityMeasure_renewalScaledMeasure
      (F₀ := densityMeasure u₀) (densityMeasure_singleton_zero_lt_one p) ht⟩

@[simp]
theorem strongSolutionRescaledProbMeasure_toMeasure {p u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hp : p ∈ ContinuousDensitySpace) (hu : IsStrongSolution p u₀ u) {t : ℝ} (ht : 0 ≤ t) :
    ((strongSolutionRescaledProbMeasure hp hu ht : ProbabilityMeasure ℝ≥0) : Measure ℝ≥0) =
      densityMeasure (fun x ↦ u x (renewalTimeScale (densityMeasure p) (densityMeasure u₀) t)) := by
  rfl

/-- Renewal-scaled solution `F t` packaged as a `ProbabilityMeasure ℝ≥0` at time `t ≥ 0`. -/
noncomputable def renewalScaledSolutionProbMeasure {P F₀ : Measure ℝ≥0} {F : ℝ → Measure ℝ≥0}
    (hF : IsRenewalScaledSolution P F₀ F) {t : ℝ} (ht : 0 ≤ t) : ProbabilityMeasure ℝ≥0 :=
  ⟨F t, (isRenewalScaledSolution_iff.mp hF).2.2.1 t ht⟩

@[simp]
theorem renewalScaledSolutionProbMeasure_toMeasure {P F₀ : Measure ℝ≥0} {F : ℝ → Measure ℝ≥0}
    (hF : IsRenewalScaledSolution P F₀ F) {t : ℝ} (ht : 0 ≤ t) :
    ((renewalScaledSolutionProbMeasure hF ht : ProbabilityMeasure ℝ≥0) : Measure ℝ≥0) = F t := by
  rfl

/-- **Theorem 4(1)** (`solutions.tex:194`): Let `u n` be a sequence of strong solutions with
initial densities `u₀ n ∈ 𝒞` and continuous holding time densities `p n ∈ ContinuousDensitySpace`
(in particular `p n ∈ 𝒞`), and let `F` be a renewal-scaled solution for initial data
`F₀ ∈ 𝒫(ℝ⁺)` and nondefective holding time measure `P ∈ 𝒫(ℝ⁺)` (`P {0} < 1`). If `u₀ n → F₀`
and `p n → P` weakly in `ProbabilityMeasure ℝ≥0`, then the renewal-scaled strong solutions
`F_tⁿ` converge weakly to `F_t` at every continuity point `t ≥ 0` of `A†(t)`. -/
theorem tendsto_strongSolution_rescaled_of_tendsto
    {u₀ p : ℕ → ℝ → ℝ} {u : ℕ → ℝ → ℝ → ℝ}
    {F₀ P : ProbabilityMeasure ℝ≥0} {F : ℝ → Measure ℝ≥0}
    (hP0 : (P : Measure ℝ≥0) {0} < 1)
    (hp : ∀ n, p n ∈ ContinuousDensitySpace)
    (hu : ∀ n, IsStrongSolution (p n) (u₀ n) (u n))
    (hF : IsRenewalScaledSolution (P : Measure ℝ≥0) (F₀ : Measure ℝ≥0) F)
    (hu₀_lim : Tendsto (fun n ↦ classicalDensityProbMeasure (isStrongSolution_iff.mp (hu n)).1)
      atTop (𝓝 F₀))
    (hp_lim : Tendsto (fun n ↦ continuousDensityProbMeasure (hp n)) atTop (𝓝 P))
    {t : ℝ} (ht : 0 ≤ t)
    (hcont : ContinuousAt (renewalTimeScale (P : Measure ℝ≥0) (F₀ : Measure ℝ≥0)) t) :
    Tendsto (fun n ↦ strongSolutionRescaledProbMeasure (hp n) (hu n) ht)
      atTop (𝓝 (renewalScaledSolutionProbMeasure hF ht)) := by
  let F₀s : ℕ → ProbabilityMeasure ℝ≥0 := fun n ↦
    classicalDensityProbMeasure (isStrongSolution_iff.mp (hu n)).1
  let Ps : ℕ → ProbabilityMeasure ℝ≥0 := fun n ↦ continuousDensityProbMeasure (hp n)
  have hPn0 : ∀ n, (Ps n : Measure ℝ≥0) {0} < 1 := fun n ↦ by
    dsimp [Ps]; rw [continuousDensityProbMeasure_toMeasure]
    exact densityMeasure_singleton_zero_lt_one (p n)
  have hlim := tendsto_renewalScaledProbMeasure_of_tendsto (F₀s := F₀s) (Ps := Ps)
    hu₀_lim hp_lim hP0 hPn0 ht hcont
  have htarget : renewalScaledProbMeasure (P : Measure ℝ≥0) (F₀ : Measure ℝ≥0) hP0 ht =
      renewalScaledSolutionProbMeasure hF ht :=
    ProbabilityMeasure.toMeasure_injective (isRenewalScaledSolution_unique hF ht).symm
  rw [htarget] at hlim
  refine hlim.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  have hu₀n : u₀ n ∈ ClassicalDensitySpace := (isStrongSolution_iff.mp (hu n)).1
  have hu_eq : ∀ x ≥ 0, u n x
      (renewalTimeScale (densityMeasure (p n)) (densityMeasure (u₀ n)) t) =
      strongSolution (p n) (u₀ n) x
        (renewalTimeScale (densityMeasure (p n)) (densityMeasure (u₀ n)) t) := fun x hx ↦
    isStrongSolution_eq_strongSolution (hp n) (hu n) hx
      (by rw [renewalTimeScale_def]; exact generalizedInverse_nonneg _ t)
  simp only [renewalScaledProbMeasure_toMeasure, strongSolutionRescaledProbMeasure_toMeasure,
    F₀s, Ps, classicalDensityProbMeasure_toMeasure, continuousDensityProbMeasure_toMeasure]
  rw [← densityMeasure_strongSolution_rescaled_eq_renewalScaledMeasure (hp n) hu₀n ht]
  ext s hs
  rw [densityMeasure_apply _ hs, densityMeasure_apply _ hs]
  exact setLIntegral_congr_fun hs fun x _ ↦ by rw [hu_eq x x.coe_nonneg]

/-! ## Section 7: Complex Half-Plane Laplace Formulation (`Re(q) > 0`) -/

/-- Analyticity / complex differentiability of the complex Laplace transform `Ḡ(q)` on the open
right half-plane `{q : ℂ | 0 < q.re}` (`solutions.tex:83, 127`, Eq. `(3.1)`). -/
theorem differentiableOn_complexLaplaceTransform (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    DifferentiableOn ℂ (complexLaplaceTransform μ) {q : ℂ | 0 < q.re} := by
  intro q₀ hq₀
  have hq₀_re : 0 < q₀.re := hq₀
  let r : ℝ := q₀.re / 2
  have hr_pos : 0 < r := half_pos hq₀_re
  let F : ℂ → ℝ≥0 → ℂ := fun q x ↦ Complex.exp (-q * (x : ℂ))
  let F' : ℂ → ℝ≥0 → ℂ := fun q x ↦ Complex.exp (-q * (x : ℂ)) * -(x : ℂ)
  let bound : ℝ≥0 → ℝ := fun _ ↦ 2 / r
  have hs : Metric.ball q₀ r ∈ 𝓝 q₀ := Metric.ball_mem_nhds q₀ hr_pos
  have hF_cont : ∀ q : ℂ, Continuous (F q) := fun q ↦
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp NNReal.continuous_coe))
  have hF_meas : ∀ᶠ q in 𝓝 q₀, AEStronglyMeasurable (F q) μ :=
    Eventually.of_forall fun q ↦ (hF_cont q).aestronglyMeasurable
  have hF_int : Integrable (F q₀) μ := by
    refine (integrable_const (1 : ℝ)).mono' (hF_cont q₀).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x ↦ ?_
    rw [Complex.norm_exp]
    have hre : (-q₀ * (x : ℂ)).re = -q₀.re * (x : ℝ) := by simp
    rw [hre]
    exact Real.exp_le_one_iff.mpr (by nlinarith [x.coe_nonneg])
  have hF'_meas : AEStronglyMeasurable (F' q₀) μ := by
    have hc : Continuous (F' q₀) := (hF_cont q₀).mul
      (Complex.continuous_ofReal.comp NNReal.continuous_coe).neg
    exact hc.aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂μ, ∀ q ∈ Metric.ball q₀ r, ‖F' q x‖ ≤ bound x := by
    refine Eventually.of_forall fun x q hq ↦ ?_
    have hdist : |q.re - q₀.re| < r := by
      have h1 : |q.re - q₀.re| ≤ ‖q - q₀‖ := by
        simpa [Complex.sub_re, Real.norm_eq_abs] using Complex.abs_re_le_norm (q - q₀)
      exact h1.trans_lt (by simpa [Complex.dist_eq] using Metric.mem_ball.mp hq)
    have hr_eq : r = q₀.re / 2 := rfl
    have hq_re : r < q.re := by linarith [(abs_lt.mp hdist).1]
    have hre : (-q * (x : ℂ)).re = -q.re * (x : ℝ) := by simp
    have hnorm : ‖F' q x‖ = Real.exp (-q.re * (x : ℝ)) * (x : ℝ) := by
      dsimp [F']
      rw [norm_mul, Complex.norm_exp, hre, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg x.coe_nonneg]
    rw [hnorm]
    have hlin : (r / 2) * (x : ℝ) ≤ Real.exp ((r / 2) * (x : ℝ)) := by
      linarith [Real.add_one_le_exp ((r / 2) * (x : ℝ))]
    have hexp_le : Real.exp (-q.re * (x : ℝ)) ≤ Real.exp (-r * (x : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [x.coe_nonneg])
    have hmul : (r / 2) * (Real.exp (-q.re * (x : ℝ)) * (x : ℝ)) ≤ 1 := by
      calc (r / 2) * (Real.exp (-q.re * (x : ℝ)) * (x : ℝ))
          = Real.exp (-q.re * (x : ℝ)) * ((r / 2) * (x : ℝ)) := by ring
        _ ≤ Real.exp (-r * (x : ℝ)) * Real.exp ((r / 2) * (x : ℝ)) :=
          mul_le_mul hexp_le hlin (by positivity) (Real.exp_pos _).le
        _ = Real.exp (-(r / 2) * (x : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [x.coe_nonneg])
    dsimp [bound]
    rw [le_div_iff₀ hr_pos]
    linarith
  have bound_integrable : Integrable bound μ := integrable_const (2 / r)
  have h_diff : ∀ᵐ x ∂μ, ∀ q ∈ Metric.ball q₀ r, HasDerivAt (F · x) (F' q x) q := by
    refine Eventually.of_forall fun x q _ ↦ ?_
    have hlin : HasDerivAt (fun z : ℂ ↦ -z * (x : ℂ)) (-(x : ℂ)) q := by
      simpa using (hasDerivAt_id q).neg.mul_const (x : ℂ)
    exact hlin.cexp
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound bound_integrable h_diff).2
  have hd_eq : (fun q ↦ ∫ x : ℝ≥0, F q x ∂μ) = complexLaplaceTransform μ := by
    ext q; exact (complexLaplaceTransform_def μ q).symm
  rw [hd_eq] at hd
  exact hd.differentiableAt.differentiableWithinAt

/-- Integrability of `s ↦ e^{q (τ(t) - τ(s))}` on `[t, ∞)` for `Re(q) > 0`
(`solutions.tex:155, 184-186`). -/
theorem integrableOn_complexExp_sub_renewalTimeScale {P F₀ : Measure ℝ≥0}
    [IsProbabilityMeasure P] [IsProbabilityMeasure F₀] (hP0 : P {0} < 1)
    {t : ℝ} (ht : 0 ≤ t) {q : ℂ} (hq : 0 < q.re) :
    IntegrableOn
      (fun s : ℝ ↦
        Complex.exp (q * ((renewalTimeScale P F₀ t - renewalTimeScale P F₀ s : ℝ) : ℂ)))
      (Ici t) volume := by
  let τ := renewalTimeScale P F₀
  have hτ_mono : Monotone τ := fun _ _ hxy ↦ by
    dsimp [τ]; rw [renewalTimeScale_def, renewalTimeScale_def]
    exact monotone_generalizedInverse (tendsto_delayedRenewalCDF_atTop hP0) hxy
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ ↦ Complex.exp (q * ((τ t - τ s : ℝ) : ℂ))) (volume.restrict (Ici t)) :=
    (Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp
        (measurable_const.sub hτ_mono.measurable)))).aestronglyMeasurable
  have hint_real : IntegrableOn (fun s : ℝ ↦ Real.exp (q.re * τ t) * Real.exp (-q.re * τ s))
      (Ici t) volume :=
    ((integrableOn_exp_neg_mul_renewalTimeScale (F₀ := F₀) hP0 hq).1.mono_set
      (Ici_subset_Ici.mpr ht)).const_mul _
  refine hint_real.integrable.mono hmeas ?_
  refine Eventually.of_forall fun s ↦ ?_
  rw [Complex.norm_exp]
  have hre : (q * ((τ t - τ s : ℝ) : ℂ)).re = q.re * (τ t - τ s) := by simp
  rw [hre, Real.norm_of_nonneg (by positivity)]
  rw [← Real.exp_add]
  exact le_of_eq (by congr 1; ring)

/-- Complex differentiability of `q ↦ complexRenewalScaledLaplace P F₀ t q` on `{q : ℂ | 0 < q.re}`
(`solutions.tex:127, 155`). -/
theorem differentiableOn_complexRenewalScaledLaplace {P F₀ : Measure ℝ≥0}
    [IsProbabilityMeasure P] [IsProbabilityMeasure F₀] (hP0 : P {0} < 1)
    {t : ℝ} (ht : 0 ≤ t) :
    DifferentiableOn ℂ (complexRenewalScaledLaplace P F₀ t) {q : ℂ | 0 < q.re} := by
  let τ := renewalTimeScale P F₀
  have hτ_mono : Monotone τ := fun _ _ hxy ↦ by
    dsimp [τ]; rw [renewalTimeScale_def, renewalTimeScale_def]
    exact monotone_generalizedInverse (tendsto_delayedRenewalCDF_atTop hP0) hxy
  let G : ℂ → ℂ := fun q ↦ ∫ s in Ici t, Complex.exp (q * ((τ t - τ s : ℝ) : ℂ))
  have hG_diff : DifferentiableOn ℂ G {q : ℂ | 0 < q.re} := by
    intro q₀ hq₀
    have hq₀_re : 0 < q₀.re := hq₀
    let r : ℝ := q₀.re / 2
    have hr_pos : 0 < r := half_pos hq₀_re
    let F : ℂ → ℝ → ℂ := fun q s ↦ Complex.exp (q * ((τ t - τ s : ℝ) : ℂ))
    let F' : ℂ → ℝ → ℂ := fun q s ↦
      Complex.exp (q * ((τ t - τ s : ℝ) : ℂ)) * ((τ t - τ s : ℝ) : ℂ)
    let bound : ℝ → ℝ := fun s ↦
      (2 / r * Real.exp ((r / 2) * τ t)) * Real.exp (-(r / 2) * τ s)
    have hs : Metric.ball q₀ r ∈ 𝓝 q₀ := Metric.ball_mem_nhds q₀ hr_pos
    have hF_meas_all : ∀ q : ℂ, AEStronglyMeasurable (F q) (volume.restrict (Ici t)) := fun q ↦
      (Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp
          (measurable_const.sub hτ_mono.measurable)))).aestronglyMeasurable
    have hF_meas : ∀ᶠ q in 𝓝 q₀, AEStronglyMeasurable (F q) (volume.restrict (Ici t)) :=
      Eventually.of_forall hF_meas_all
    have hF_int : Integrable (F q₀) (volume.restrict (Ici t)) :=
      integrableOn_complexExp_sub_renewalTimeScale (F₀ := F₀) hP0 ht hq₀_re
    have hF'_meas : AEStronglyMeasurable (F' q₀) (volume.restrict (Ici t)) :=
      ((Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp
          (measurable_const.sub hτ_mono.measurable)))).mul
        (Complex.continuous_ofReal.measurable.comp
          (measurable_const.sub hτ_mono.measurable))).aestronglyMeasurable
    have h_bound : ∀ᵐ s ∂(volume.restrict (Ici t)), ∀ q ∈ Metric.ball q₀ r,
        ‖F' q s‖ ≤ bound s := by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs_mem q hq
      have hts : t ≤ s := hs_mem
      have hu_nonneg : 0 ≤ τ s - τ t := sub_nonneg.mpr (hτ_mono hts)
      have hdist : |q.re - q₀.re| < r := by
        have h1 : |q.re - q₀.re| ≤ ‖q - q₀‖ := by
          simpa [Complex.sub_re, Real.norm_eq_abs] using Complex.abs_re_le_norm (q - q₀)
        exact h1.trans_lt (by simpa [Complex.dist_eq] using Metric.mem_ball.mp hq)
      have hr_eq : r = q₀.re / 2 := rfl
      have hq_re : r < q.re := by linarith [(abs_lt.mp hdist).1]
      have hre : (q * ((τ t - τ s : ℝ) : ℂ)).re = q.re * (τ t - τ s) := by simp
      have hnorm : ‖F' q s‖ = Real.exp (-q.re * (τ s - τ t)) * (τ s - τ t) := by
        dsimp [F']
        rw [norm_mul, Complex.norm_exp, hre, Complex.norm_real, Real.norm_eq_abs,
          abs_sub_comm, abs_of_nonneg hu_nonneg]
        congr 1; ring_nf
      rw [hnorm]
      have hlin : (r / 2) * (τ s - τ t) ≤ Real.exp ((r / 2) * (τ s - τ t)) := by
        linarith [Real.add_one_le_exp ((r / 2) * (τ s - τ t))]
      have hexp_le : Real.exp (-q.re * (τ s - τ t)) ≤ Real.exp (-r * (τ s - τ t)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hmul : (r / 2) * (Real.exp (-q.re * (τ s - τ t)) * (τ s - τ t)) ≤
          Real.exp (-(r / 2) * (τ s - τ t)) := by
        calc (r / 2) * (Real.exp (-q.re * (τ s - τ t)) * (τ s - τ t))
            = Real.exp (-q.re * (τ s - τ t)) * ((r / 2) * (τ s - τ t)) := by ring
          _ ≤ Real.exp (-r * (τ s - τ t)) * Real.exp ((r / 2) * (τ s - τ t)) :=
            mul_le_mul hexp_le hlin (by positivity) (Real.exp_pos _).le
          _ = Real.exp (-(r / 2) * (τ s - τ t)) := by rw [← Real.exp_add]; congr 1; ring
      have hrew : (2 / r) * Real.exp (-(r / 2) * (τ s - τ t)) = bound s := by
        dsimp [bound]
        rw [show -(r / 2) * (τ s - τ t) = (r / 2) * τ t + -(r / 2) * τ s by ring,
          Real.exp_add]
        ring
      rw [← hrew]
      calc Real.exp (-q.re * (τ s - τ t)) * (τ s - τ t)
          = (2 / r) * ((r / 2) * (Real.exp (-q.re * (τ s - τ t)) * (τ s - τ t))) := by
            field_simp [hr_pos.ne']
        _ ≤ (2 / r) * Real.exp (-(r / 2) * (τ s - τ t)) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
    have bound_integrable : Integrable bound (volume.restrict (Ici t)) :=
      ((integrableOn_exp_neg_mul_renewalTimeScale (F₀ := F₀) hP0
        (half_pos hr_pos)).1.mono_set (Ici_subset_Ici.mpr ht)).const_mul _
    have h_diff : ∀ᵐ s ∂(volume.restrict (Ici t)), ∀ q ∈ Metric.ball q₀ r,
        HasDerivAt (F · s) (F' q s) q := by
      refine Eventually.of_forall fun s q _ ↦ ?_
      have hlin : HasDerivAt (fun z : ℂ ↦ z * ((τ t - τ s : ℝ) : ℂ))
          ((τ t - τ s : ℝ) : ℂ) q := by
        simpa using (hasDerivAt_id q).mul_const ((τ t - τ s : ℝ) : ℂ)
      exact hlin.cexp
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
      h_bound bound_integrable h_diff).2
    exact hd.differentiableAt.differentiableWithinAt
  have hprod : DifferentiableOn ℂ (fun q ↦ (1 - complexLaplaceTransform P q) * G q)
      {q : ℂ | 0 < q.re} :=
    ((differentiableOn_const (1 : ℂ)).sub (differentiableOn_complexLaplaceTransform P)).mul
      hG_diff
  refine hprod.congr fun q hq ↦ ?_
  dsimp [G, τ]
  have hq_pos : 0 < q.re := hq
  rw [complexRenewalScaledLaplace_def]
  simp [hq_pos]

/-- **Complex Laplace transform identity `(3.6)` for `renewalScaledMeasure`**
(`solutions.tex:127, 155, 184-196`): for any nondefective `P ∈ 𝒫(ℝ⁺)` (`P {0} < 1`),
`F₀ ∈ 𝒫(ℝ⁺)`, `t ≥ 0`, and `q ∈ ℂ` with `Re(q) > 0`,
`complexLaplaceTransform (renewalScaledMeasure P F₀ t) q = complexRenewalScaledLaplace P F₀ t q`. -/
theorem complexLaplaceTransform_renewalScaledMeasure {P F₀ : Measure ℝ≥0}
    [IsProbabilityMeasure P] [IsProbabilityMeasure F₀] (hP0 : P {0} < 1)
    {t : ℝ} (ht : 0 ≤ t) {q : ℂ} (hq : 0 < q.re) :
    complexLaplaceTransform (renewalScaledMeasure P F₀ t) q =
      complexRenewalScaledLaplace P F₀ t q := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    have hx' : 0 < x.re := hx
    have hy' : 0 < y.re := hy
    change 0 < (a • x + b • y).re
    have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp
    rw [hre]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb_pos : 0 < b := by linarith
      rw [zero_mul, zero_add]
      exact mul_pos hb_pos hy'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx') (mul_nonneg hb hy'.le)
  have hU_conn : IsPreconnected U := hU_conv.isPreconnected
  have hf₁ : AnalyticOnNhd ℂ (complexLaplaceTransform (renewalScaledMeasure P F₀ t)) U :=
    (differentiableOn_complexLaplaceTransform _).analyticOnNhd hU_open
  have hf₂ : AnalyticOnNhd ℂ (complexRenewalScaledLaplace P F₀ t) U :=
    (differentiableOn_complexRenewalScaledLaplace (F₀ := F₀) hP0 ht).analyticOnNhd hU_open
  let seq : ℕ → ℂ := fun n ↦ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hseq_ne : ∀ n : ℕ, seq n ≠ 1 := fun n ↦ by
    dsimp [seq]
    intro h
    have hr := Complex.ofReal_inj.mp h
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hseq_lim : Tendsto seq atTop (𝓝[≠] (1 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ by simpa using hseq_ne n⟩
    have hreal : Tendsto (fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    change Tendsto (Complex.ofReal ∘ fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1)) atTop
      (𝓝 (Complex.ofReal 1))
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  have hseq_eq : ∀ n : ℕ, complexLaplaceTransform (renewalScaledMeasure P F₀ t) (seq n) =
      complexRenewalScaledLaplace P F₀ t (seq n) := fun n ↦ by
    have hr : (0 : ℝ) < 1 + 1 / ((n : ℝ) + 1) := by positivity
    dsimp [seq]
    rw [complexLaplaceTransform_ofReal,
      laplaceTransform_renewalScaledMeasure (F₀ := F₀) hP0 ht hr.le,
      complexRenewalScaledLaplace_ofReal P F₀ t hr]
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ),
      complexLaplaceTransform (renewalScaledMeasure P F₀ t) z =
        complexRenewalScaledLaplace P F₀ t z :=
    hseq_lim.frequently (Eventually.of_forall hseq_eq).frequently
  exact hf₁.eqOn_of_preconnected_of_frequently_eq hf₂ hU_conn
    (by norm_num : (0 : ℝ) < (1 : ℂ).re) hfreq hq

/-- **Complex-parameter characterization of Definition 3** (`solutions.tex:127, 155, 184-186`):
`IsRenewalScaledSolution P F₀ F` holds if and only if `P`, `F₀`, and `F t` (`t ≥ 0`) are
probability measures satisfying `(3.6)` for all `t ≥ 0` and all complex `q ∈ ℂ` with `Re(q) > 0`. -/
theorem isRenewalScaledSolution_iff_complex {P F₀ : Measure ℝ≥0} {F : ℝ → Measure ℝ≥0} :
    IsRenewalScaledSolution P F₀ F ↔
      IsProbabilityMeasure P ∧
      IsProbabilityMeasure F₀ ∧
      (∀ t ≥ 0, IsProbabilityMeasure (F t)) ∧
      (∀ t ≥ 0, ∀ q : ℂ, 0 < q.re →
        complexLaplaceTransform (F t) q = complexRenewalScaledLaplace P F₀ t q) := by
  constructor
  · intro hF
    have ⟨hP_prob, hF₀_prob, hF_prob, hFlap⟩ := isRenewalScaledSolution_iff.mp hF
    have hP0 : P {0} < 1 := by
      by_contra hge
      have hP0_eq : P {0} = 1 := le_antisymm prob_le_one (le_of_not_gt hge)
      have hae0 : ∀ᵐ x : ℝ≥0 ∂P, x = 0 := by
        rw [ae_iff, show {a : ℝ≥0 | ¬ a = 0} = ({0} : Set ℝ≥0)ᶜ from rfl,
          prob_compl_eq_one_sub (measurableSet_singleton 0), hP0_eq, tsub_self]
      have hP_lap : laplaceTransform P 1 = 1 := by
        rw [laplaceTransform_apply]
        calc ∫ x : ℝ≥0, Real.exp (-(1 * (x : ℝ))) ∂P
            = ∫ _ : ℝ≥0, (1 : ℝ) ∂P := integral_congr_ae (by
              filter_upwards [hae0] with x hx; simp [hx])
          _ = 1 := by simp
      have hF0_lap : laplaceTransform (F 0) 1 = 0 := by
        have h := hFlap 0 le_rfl 1 zero_lt_one
        rw [hP_lap, sub_self, zero_mul] at h
        exact h
      have hF0_int : Integrable (fun x : ℝ≥0 ↦ Real.exp (-(1 * (x : ℝ)))) (F 0) := by
        have : IsProbabilityMeasure (F 0) := hF_prob 0 le_rfl
        refine (integrable_const (1 : ℝ)).mono'
          (Continuous.aestronglyMeasurable (by fun_prop)) ?_
        refine Eventually.of_forall fun x ↦ ?_
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        nlinarith [x.coe_nonneg]
      have hae_zero : ∀ᵐ x : ℝ≥0 ∂(F 0), Real.exp (-(1 * (x : ℝ))) = 0 := by
        have : IsProbabilityMeasure (F 0) := hF_prob 0 le_rfl
        rw [laplaceTransform_apply] at hF0_lap
        exact (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
          hF0_int).mp hF0_lap
      have : IsProbabilityMeasure (F 0) := hF_prob 0 le_rfl
      obtain ⟨x, hx⟩ := hae_zero.exists
      exact (Real.exp_pos _).ne' hx
    refine ⟨hP_prob, hF₀_prob, hF_prob, fun t ht q hq ↦ ?_⟩
    rw [isRenewalScaledSolution_unique hF ht]
    exact complexLaplaceTransform_renewalScaledMeasure (F₀ := F₀) hP0 ht hq
  · rintro ⟨hP_prob, hF₀_prob, hF_prob, hFlap⟩
    rw [isRenewalScaledSolution_iff]
    refine ⟨hP_prob, hF₀_prob, hF_prob, fun t ht q hq ↦ ?_⟩
    have hq_re : (0 : ℝ) < (q : ℂ).re := by simpa using hq
    have h := hFlap t ht (q : ℂ) hq_re
    rw [complexLaplaceTransform_ofReal, complexRenewalScaledLaplace_ofReal P F₀ t hq,
      renewalScaledLaplace_of_pos P F₀ t hq] at h
    exact Complex.ofReal_inj.mp h

end Papers.arxiv_1807_01819
