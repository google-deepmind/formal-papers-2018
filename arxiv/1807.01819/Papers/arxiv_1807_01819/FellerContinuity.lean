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

public import Papers.arxiv_1807_01819.MeasureBounds
public import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.Tight.Basic

/-!
# Feller Laplace Continuity Theorem and Delayed Renewal CDF Convergence

This module proves Feller's Laplace continuity theorem on `ProbabilityMeasure ℝ≥0` and pointwise
convergence of delayed renewal cumulative functions `Aⁿ(τ) → A(τ)` at continuity points of `A`
for Section 3.2 of Joe Klobusicky (published as Joseph Klobusicky in `v3`), *"Renewal-scaled
solutions of the Kolmogorov forward equation for residual times"* (`arXiv:1807.01819v3`,
`solutions.tex:218-224`).
-/

public section

open MeasureTheory Set Filter Topology TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_1807_01819

/-! ## Section 3: Feller's Laplace Continuity Theorem and Delayed Renewal CDF Convergence -/

theorem tendsto_laplaceTransform_of_tendsto {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ≥0} {μ : ProbabilityMeasure ℝ≥0}
    (h : Tendsto μs l (𝓝 μ)) {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun i ↦ laplaceTransform (μs i : Measure ℝ≥0) q) l
      (𝓝 (laplaceTransform (μ : Measure ℝ≥0) q)) := by
  have h' := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h)
    (laplaceKernelBoundedContinuous hq)
  simpa [laplaceTransform_apply, laplaceKernelBoundedContinuous_apply] using h'

theorem isTightMeasureSet_of_tendsto_laplaceTransform {μs : ℕ → ProbabilityMeasure ℝ≥0}
    {f : ℝ → ℝ}
    (hf_lim : ∀ q > 0, Tendsto (fun n ↦ laplaceTransform (μs n : Measure ℝ≥0) q) atTop (𝓝 (f q)))
    (hf_zero : Tendsto f (𝓝[>] 0) (𝓝 1)) :
    IsTightMeasureSet (Set.range fun n ↦ (μs n : Measure ℝ≥0)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases hε_top : ε = ∞
  · exact ⟨∅, isCompact_empty, fun _ _ ↦ by simp [hε_top]⟩
  have hε'_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
  let c : ℝ := 1 - Real.exp (-1)
  have hc_pos : 0 < c := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hnear : ∀ᶠ q in 𝓝[>] (0 : ℝ), 1 - f q < c * ε.toReal / 2 := by
    have hsub : Tendsto (fun q ↦ 1 - f q) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hf_zero
    exact hsub.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨q, hq_near, hq_pos⟩ := (hnear.and self_mem_nhdsWithin).exists
  have hsub_lim : Tendsto (fun n ↦ 1 - laplaceTransform (μs n : Measure ℝ≥0) q)
      atTop (𝓝 (1 - f q)) := (tendsto_const_nhds (x := (1 : ℝ))).sub (hf_lim q hq_pos)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsub_lim.eventually (Iio_mem_nhds
    (show 1 - f q < c * ε.toReal by
      have : 0 < c * ε.toReal := mul_pos hc_pos hε'_pos
      linarith)))
  let R : ℝ := 1 / q
  have hR_pos : 0 < R := one_div_pos.mpr hq_pos
  have hqR : q * R = 1 := mul_one_div_cancel hq_pos.ne'
  have htail : ∀ n ≥ N, (μs n : Measure ℝ≥0) (Metric.closedBall (0 : ℝ≥0) R)ᶜ ≤ ε := by
    intro n hn
    have hbound := measure_compl_closedBall_le_sub_laplaceTransform_div
      (μs n : Measure ℝ≥0) hq_pos hR_pos
    rw [probReal_univ, hqR] at hbound
    refine hbound.trans ?_
    rw [← ENNReal.ofReal_toReal hε_top]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hc_pos).mpr (by
      have h1 : 1 - laplaceTransform (μs n : Measure ℝ≥0) q < c * ε.toReal := hN n hn
      dsimp [c] at h1; linarith))
  have hfin_tight : IsTightMeasureSet ((fun n : Fin N ↦ (μs n : Measure ℝ≥0)) '' univ) :=
    isTightMeasureSet_of_finite (Set.finite_univ.image _) fun _ ⟨k, _, hk⟩ ↦ hk ▸ inferInstance
  obtain ⟨K₀, hK₀_comp, hK₀_bound⟩ :=
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hfin_tight) ε hε
  have hball_eq : Metric.closedBall (0 : ℝ≥0) R = Icc (0 : ℝ≥0) R.toNNReal := by
    ext x
    simp only [Metric.mem_closedBall, NNReal.dist_eq, NNReal.coe_zero, sub_zero,
      abs_of_nonneg x.coe_nonneg, mem_Icc, zero_le, true_and]
    exact ⟨fun hx ↦ by rw [← Real.toNNReal_coe (r := x)]; exact Real.toNNReal_le_toNNReal hx,
      fun hx ↦ by rw [← Real.coe_toNNReal R hR_pos.le]; exact NNReal.coe_le_coe.mpr hx⟩
  refine ⟨Metric.closedBall (0 : ℝ≥0) R ∪ K₀, (hball_eq ▸ isCompact_Icc).union hK₀_comp, ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : N ≤ n
  · exact (measure_mono (Set.compl_subset_compl.mpr subset_union_left)).trans (htail n hn)
  · have hlt : n < N := lt_of_not_ge hn
    exact (measure_mono (Set.compl_subset_compl.mpr subset_union_right)).trans
      (hK₀_bound (μs n : Measure ℝ≥0) ⟨⟨n, hlt⟩, mem_univ _, rfl⟩)

/-- **Feller's Laplace continuity theorem** (`solutions.tex:218-224`, Feller Vol. II, Ch. XIII.1):
If `laplaceTransform (μs n) q → f q` for all `q > 0` and `f q → 1` as `q → 0⁺`, then `μs` converges
weakly in `ProbabilityMeasure ℝ≥0` to a probability measure `μ` with Laplace transform `f`. -/
theorem exists_tendsto_of_tendsto_laplaceTransform {μs : ℕ → ProbabilityMeasure ℝ≥0}
    {f : ℝ → ℝ}
    (hf_lim : ∀ q > 0, Tendsto (fun n ↦ laplaceTransform (μs n : Measure ℝ≥0) q) atTop (𝓝 (f q)))
    (hf_zero : Tendsto f (𝓝[>] 0) (𝓝 1)) :
    ∃ μ : ProbabilityMeasure ℝ≥0, Tendsto μs atTop (𝓝 μ) ∧
      RepresentsLaplace (μ : Measure ℝ≥0) (fun q ↦ if 0 < q then f q else 1) := by
  have hTight : IsTightMeasureSet {((μ : ProbabilityMeasure ℝ≥0) : Measure ℝ≥0) |
      μ ∈ Set.range μs} := by
    have hEq : {((μ : ProbabilityMeasure ℝ≥0) : Measure ℝ≥0) | μ ∈ Set.range μs} =
        Set.range (fun n ↦ (μs n : Measure ℝ≥0)) := by
      ext ν; simp
    rw [hEq]
    exact isTightMeasureSet_of_tendsto_laplaceTransform hf_lim hf_zero
  have hK : IsCompact (closure (Set.range μs)) := isCompact_closure_of_isTightMeasureSet hTight
  have hmem : ∀ n, μs n ∈ closure (Set.range μs) := fun n ↦ subset_closure ⟨n, rfl⟩
  obtain ⟨μ, _, hμ_cl⟩ := hK.exists_clusterPt (f := map μs atTop)
    (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall hmem)))
  have hcl_eq : ∀ ν : ProbabilityMeasure ℝ≥0, MapClusterPt ν atTop μs →
      ∀ q > 0, laplaceTransform (ν : Measure ℝ≥0) q = f q := by
    intro ν hν q hq
    have hcont : Continuous (fun ρ : ProbabilityMeasure ℝ≥0 ↦
        laplaceTransform (ρ : Measure ℝ≥0) q) :=
      continuous_iff_continuousAt.mpr fun _ ↦
        tendsto_laplaceTransform_of_tendsto continuousAt_id hq.le
    have hcl_img : MapClusterPt (laplaceTransform (ν : Measure ℝ≥0) q) atTop
        (fun n ↦ laplaceTransform (μs n : Measure ℝ≥0) q) :=
      hν.map hcont.continuousAt tendsto_map
    exact eq_of_nhds_neBot (hcl_img.neBot.mono (inf_le_inf_left _ (hf_lim q hq)))
  have huniq : ∀ ν ∈ closure (Set.range μs), MapClusterPt ν atTop μs → ν = μ := by
    intro ν _ hν
    apply ProbabilityMeasure.toMeasure_injective
    refine TauCeti.Measure.ext_of_forall_laplaceTransform_natCast_eq fun n ↦ ?_
    rcases n with _ | n
    · simp [laplaceTransform_zero]
    · have hpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      rw [hcl_eq ν hν _ hpos, hcl_eq μ hμ_cl _ hpos]
  have htend : Tendsto μs atTop (𝓝 μ) :=
    hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hmem) huniq
  refine ⟨μ, htend, representsLaplace_iff.mpr ⟨inferInstance, fun q hq ↦ ?_⟩⟩
  rcases hq.eq_or_lt with rfl | hq_pos
  · simp [laplaceTransform_zero]
  · simp [hq_pos, hcl_eq μ hμ_cl q hq_pos]

theorem tendsto_of_tendsto_laplaceTransform {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {μs : ι → ProbabilityMeasure ℝ≥0} {μ : ProbabilityMeasure ℝ≥0}
    (h : ∀ q > 0, Tendsto (fun i ↦ laplaceTransform (μs i : Measure ℝ≥0) q) l
      (𝓝 (laplaceTransform (μ : Measure ℝ≥0) q))) :
    Tendsto μs l (𝓝 μ) := by
  have hseq : ∀ (νs : ℕ → ProbabilityMeasure ℝ≥0),
      (∀ q > 0, Tendsto (fun n ↦ laplaceTransform (νs n : Measure ℝ≥0) q) atTop
        (𝓝 (laplaceTransform (μ : Measure ℝ≥0) q))) →
      Tendsto νs atTop (𝓝 μ) := by
    intro νs hνs
    have hzero : Tendsto (laplaceTransform (μ : Measure ℝ≥0)) (𝓝[>] 0) (𝓝 1) := by
      have h0 : Tendsto (laplaceTransform (μ : Measure ℝ≥0)) (𝓝[≥] 0)
          (𝓝 (laplaceTransform (μ : Measure ℝ≥0) 0)) :=
        (continuousOn_Ici_laplaceTransform (μ : Measure ℝ≥0)).continuousWithinAt
          (le_rfl : (0 : ℝ) ∈ Ici 0)
      rw [laplaceTransform_zero, probReal_univ] at h0
      exact h0.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    obtain ⟨ν, hν_lim, hν_rep⟩ := exists_tendsto_of_tendsto_laplaceTransform hνs hzero
    have hEq : ν = μ := by
      apply ProbabilityMeasure.toMeasure_injective
      refine TauCeti.Measure.ext_of_forall_laplaceTransform_natCast_eq fun n ↦ ?_
      rcases n with _ | n
      · simp [laplaceTransform_zero]
      · have hpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
        have h1 := hν_rep.eq_laplaceTransform hpos.le
        simp only [hpos, ↓reduceIte] at h1
        exact h1.symm
    rwa [hEq] at hν_lim
  by_contra hnot
  rw [tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨U, hU_open, hμU, hnotU⟩ := hnot
  have hne : (l ⊓ 𝓟 (μs ⁻¹' Uᶜ)).NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro S hS
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : S ⊆ μs ⁻¹' U := fun x hx ↦ by
      by_contra hxU
      exact Set.eq_empty_iff_forall_notMem.mp hemp x ⟨hx, hxU⟩
    exact hnotU (Filter.mem_of_superset hS hsub)
  obtain ⟨x, hx⟩ := Filter.exists_seq_tendsto (l ⊓ 𝓟 (μs ⁻¹' Uᶜ))
  have hx_l : Tendsto x atTop l := hx.mono_right inf_le_left
  have hx_U : ∀ᶠ n in atTop, μs (x n) ∉ U :=
    (hx.mono_right inf_le_right).eventually (mem_principal_self _)
  have hlim_seq : Tendsto (fun n ↦ μs (x n)) atTop (𝓝 μ) :=
    hseq (fun n ↦ μs (x n)) fun q hq ↦ (h q hq).comp hx_l
  have hev_in : ∀ᶠ n in atTop, μs (x n) ∈ U := hlim_seq.eventually (hU_open.mem_nhds hμU)
  obtain ⟨n, hn1, hn2⟩ := (hev_in.and hx_U).exists
  exact hn2 hn1

private lemma isCompact_Iic_nnreal (M : ℝ≥0) : IsCompact (Iic M) := by
  rw [show Iic M = Icc (0 : ℝ≥0) M by ext x; simp]
  exact isCompact_Icc

private lemma tendsto_setIntegral_Iic_nonneg {Ps : ℕ → ProbabilityMeasure ℝ≥0}
    {P : ProbabilityMeasure ℝ≥0} (hP : Tendsto Ps atTop (𝓝 P))
    {M : ℝ≥0} (hM : (P : Measure ℝ≥0) {M} = 0)
    {g : ℝ≥0 → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ x, 0 ≤ g x) :
    Tendsto (fun n ↦ ∫ x in Iic M, g x ∂(Ps n : Measure ℝ≥0)) atTop
      (𝓝 (∫ x in Iic M, g x ∂(P : Measure ℝ≥0))) := by
  obtain ⟨K₀, hK₀⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := M + 1)).exists_bound_of_continuousOn
    hg_cont.continuousOn
  let K : ℝ := max K₀ 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right K₀ 1)
  have hK_bound : ∀ x ≤ M + 1, g x ≤ K := fun x hx ↦ by
    have h1 := hK₀ x ⟨zero_le, hx⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn x)] at h1
    exact h1.trans (le_max_left K₀ 1)
  have hg_int_P : IntegrableOn g (Iic M) (P : Measure ℝ≥0) :=
    hg_cont.continuousOn.integrableOn_compact (isCompact_Iic_nnreal M)
  have hg_int_Pn : ∀ n, IntegrableOn g (Iic M) (Ps n : Measure ℝ≥0) := fun _ ↦
    hg_cont.continuousOn.integrableOn_compact (isCompact_Iic_nnreal M)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hIoc_lim : Tendsto (fun k : ℕ ↦ (P : Measure ℝ≥0) (Ioc M (M + (1 : ℝ≥0) / (k + 1 : ℝ≥0))))
      atTop (𝓝 0) := by
    have hanti : Antitone (fun k : ℕ ↦ Ioc M (M + (1 : ℝ≥0) / (k + 1 : ℝ≥0))) := by
      intro m n hmn
      refine Ioc_subset_Ioc_right (add_le_add le_rfl ?_)
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (add_le_add (Nat.cast_le.mpr hmn) le_rfl)
    have hInter : ⋂ k : ℕ, Ioc M (M + (1 : ℝ≥0) / (k + 1 : ℝ≥0)) = ∅ := by
      ext x
      simp only [mem_iInter, mem_Ioc, mem_empty_iff_false, iff_false, not_forall]
      by_cases hMx : M < x
      · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (tsub_pos_of_lt hMx)
        refine ⟨k, fun h ↦ ?_⟩
        exact hk.not_ge (tsub_le_iff_left.mpr h.2)
      · exact ⟨0, fun h ↦ hMx h.1⟩
    rw [← measure_empty (μ := (P : Measure ℝ≥0)), ← hInter]
    exact tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Ioc.nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
  have hIoc_real : Tendsto
      (fun k : ℕ ↦ (P : Measure ℝ≥0).real (Ioc M (M + (1 : ℝ≥0) / (k + 1 : ℝ≥0))))
      atTop (𝓝 0) := by
    simpa [measureReal_def, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hIoc_lim
  obtain ⟨k₁, hk₁⟩ := (hIoc_real.eventually
    (Iio_mem_nhds (show (0 : ℝ) < ε / (4 * K) by positivity))).exists
  let δ₁ : ℝ≥0 := (1 : ℝ≥0) / (k₁ + 1 : ℝ≥0)
  have hδ₁_pos : (0 : ℝ) < (δ₁ : ℝ) := by dsimp [δ₁]; positivity
  let hp : BoundedContinuousFunction ℝ≥0 ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x : ℝ≥0 ↦ max 0 (min 1 (1 - ((x : ℝ) - (M : ℝ)) / (δ₁ : ℝ))) * g (min x (M + 1)),
      by fun_prop⟩ K fun x y ↦ by
    have h01 : ∀ z : ℝ≥0, 0 ≤ max 0 (min 1 (1 - ((z : ℝ) - (M : ℝ)) / (δ₁ : ℝ))) *
        g (min z (M + 1)) ∧
        max 0 (min 1 (1 - ((z : ℝ) - (M : ℝ)) / (δ₁ : ℝ))) * g (min z (M + 1)) ≤ K := by
      intro z
      refine ⟨mul_nonneg (le_max_left _ _) (hg_nn _), ?_⟩
      calc max 0 (min 1 (1 - ((z : ℝ) - (M : ℝ)) / (δ₁ : ℝ))) * g (min z (M + 1))
          ≤ 1 * K := mul_le_mul (max_le zero_le_one (min_le_left _ _))
            (hK_bound _ (min_le_right _ _)) (hg_nn _) zero_le_one
        _ = K := one_mul K
    rw [Real.dist_eq, abs_le]
    dsimp only [ContinuousMap.coe_mk]
    exact ⟨by linarith [(h01 x).1, (h01 y).2], by linarith [(h01 x).2, (h01 y).1]⟩
  have hhp_lim : Tendsto (fun n ↦ ∫ x, hp x ∂(Ps n : Measure ℝ≥0)) atTop
      (𝓝 (∫ x, hp x ∂(P : Measure ℝ≥0))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP) hp
  have hhp_on_Iic : ∀ x ∈ Iic M, hp x = g x := fun x hx ↦ by
    have hx' : (x : ℝ) ≤ (M : ℝ) := NNReal.coe_le_coe.mpr hx
    have hmin : min x (M + 1) = x := min_eq_left (hx.trans (le_self_add : M ≤ M + 1))
    have h1 : 1 ≤ 1 - ((x : ℝ) - (M : ℝ)) / (δ₁ : ℝ) := by
      have : ((x : ℝ) - (M : ℝ)) / (δ₁ : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx') hδ₁_pos.le
      linarith
    simp [hp, hmin, min_eq_left h1]
  have hhp_ge : ∀ n, ∫ x in Iic M, g x ∂(Ps n : Measure ℝ≥0) ≤
      ∫ x, hp x ∂(Ps n : Measure ℝ≥0) := fun n ↦ by
    calc ∫ x in Iic M, g x ∂(Ps n : Measure ℝ≥0)
        = ∫ x in Iic M, hp x ∂(Ps n : Measure ℝ≥0) :=
          setIntegral_congr_fun measurableSet_Iic fun x hx ↦ (hhp_on_Iic x hx).symm
      _ ≤ ∫ x, hp x ∂(Ps n : Measure ℝ≥0) :=
          setIntegral_le_integral (hp.integrable (μ := (Ps n : Measure ℝ≥0)))
            (Eventually.of_forall fun _ ↦ mul_nonneg (le_max_left _ _) (hg_nn _))
  have hhp_P_le : ∫ x, hp x ∂(P : Measure ℝ≥0) ≤
      (∫ x in Iic M, g x ∂(P : Measure ℝ≥0)) + ε / 4 := by
    have hhp_int_P : Integrable hp (P : Measure ℝ≥0) := hp.integrable (μ := (P : Measure ℝ≥0))
    have hsplit : (∫ x, hp x ∂(P : Measure ℝ≥0)) =
        (∫ x in Iic M, hp x ∂(P : Measure ℝ≥0)) + (∫ x in (Iic M)ᶜ, hp x ∂(P : Measure ℝ≥0)) :=
      (integral_add_compl measurableSet_Iic hhp_int_P).symm
    have h1 : ∫ x in Iic M, hp x ∂(P : Measure ℝ≥0) = ∫ x in Iic M, g x ∂(P : Measure ℝ≥0) :=
      setIntegral_congr_fun measurableSet_Iic hhp_on_Iic
    have hcompl_eq : (Iic M)ᶜ = Ioc M (M + δ₁) ∪ Ioi (M + δ₁) := by
      ext x; simp only [mem_compl_iff, mem_Iic, not_le, mem_union, mem_Ioc, mem_Ioi]
      exact ⟨fun h ↦ by
        by_cases hle : x ≤ M + δ₁
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr (lt_of_not_ge hle),
        fun h ↦ h.elim And.left fun h' ↦ lt_of_le_of_lt le_self_add h'⟩
    have h2 : ∫ x in (Iic M)ᶜ, hp x ∂(P : Measure ℝ≥0) ≤
        K * (P : Measure ℝ≥0).real (Ioc M (M + δ₁)) := by
      have hdisj : Disjoint (Ioc M (M + δ₁)) (Ioi (M + δ₁)) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.not_ge h1.2
      rw [hcompl_eq, setIntegral_union hdisj measurableSet_Ioi
        hhp_int_P.integrableOn hhp_int_P.integrableOn]
      have hzero : ∫ x in Ioi (M + δ₁), hp x ∂(P : Measure ℝ≥0) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        have hgt : (M : ℝ) + (δ₁ : ℝ) < (x : ℝ) := by
          have := NNReal.coe_lt_coe.mpr hx; simpa using this
        have hle0 : 1 - ((x : ℝ) - (M : ℝ)) / (δ₁ : ℝ) ≤ 0 := by
          rw [sub_nonpos, le_div_iff₀ hδ₁_pos]; linarith
        simp [hp, max_eq_left ((min_le_right _ _).trans hle0)]
      rw [hzero, add_zero]
      calc ∫ x in Ioc M (M + δ₁), hp x ∂(P : Measure ℝ≥0)
          ≤ ∫ _ in Ioc M (M + δ₁), K ∂(P : Measure ℝ≥0) := by
            refine setIntegral_mono_on hhp_int_P.integrableOn
              (integrableOn_const (measure_ne_top _ _)) measurableSet_Ioc fun x _ ↦ ?_
            calc hp x ≤ 1 * K := mul_le_mul (max_le zero_le_one (min_le_left _ _))
                  (hK_bound _ (min_le_right _ _)) (hg_nn _) zero_le_one
              _ = K := one_mul K
        _ = K * (P : Measure ℝ≥0).real (Ioc M (M + δ₁)) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hK_mul : K * (P : Measure ℝ≥0).real (Ioc M (M + δ₁)) ≤ ε / 4 := by
      have h1' : (P : Measure ℝ≥0).real (Ioc M (M + δ₁)) < ε / (4 * K) := hk₁
      have h2' := mul_le_mul_of_nonneg_left h1'.le hK_pos.le
      have h3 : K * (ε / (4 * K)) = ε / 4 := by field_simp [hK_pos.ne']
      linarith
    linarith
  have hev_upper : ∀ᶠ n in atTop,
      ∫ x in Iic M, g x ∂(Ps n : Measure ℝ≥0) < (∫ x in Iic M, g x ∂(P : Measure ℝ≥0)) + ε := by
    filter_upwards [hhp_lim.eventually (Iio_mem_nhds
      (show ∫ x, hp x ∂(P : Measure ℝ≥0) < (∫ x, hp x ∂(P : Measure ℝ≥0)) + ε / 2 by linarith))]
      with n hn
    linarith [hhp_ge n]
  have hev_lower : ∀ᶠ n in atTop,
      (∫ x in Iic M, g x ∂(P : Measure ℝ≥0)) - ε < ∫ x in Iic M, g x ∂(Ps n : Measure ℝ≥0) := by
    by_cases hM0 : M = 0
    · subst hM0
      have hP0_int : ∫ x in Iic (0 : ℝ≥0), g x ∂(P : Measure ℝ≥0) = 0 := by
        have hIic0 : Iic (0 : ℝ≥0) = {0} := by ext x; simp
        rw [hIic0, setIntegral_measure_zero _ hM]
      refine Eventually.of_forall fun n ↦ ?_
      rw [hP0_int]
      have hnn : 0 ≤ ∫ x in Iic (0 : ℝ≥0), g x ∂(Ps n : Measure ℝ≥0) :=
        setIntegral_nonneg measurableSet_Iic fun x _ ↦ hg_nn x
      linarith
    · have hM_pos : (0 : ℝ≥0) < M := pos_iff_ne_zero.mpr hM0
      have hIoc_left_lim : Tendsto
          (fun k : ℕ ↦ (P : Measure ℝ≥0) (Ioc (M - M / (k + 2 : ℝ≥0)) M)) atTop (𝓝 0) := by
        have hanti : Antitone (fun k : ℕ ↦ Ioc (M - M / (k + 2 : ℝ≥0)) M) := by
          intro m n hmn
          refine Ioc_subset_Ioc_left (tsub_le_tsub_left ?_ M)
          exact div_le_div_of_nonneg_left zero_le (by positivity)
            (add_le_add (Nat.cast_le.mpr hmn) le_rfl)
        have hInter : ⋂ k : ℕ, Ioc (M - M / (k + 2 : ℝ≥0)) M = {M} := by
          ext x
          simp only [mem_iInter, mem_Ioc, mem_singleton_iff]
          refine ⟨fun hx ↦ le_antisymm (hx 0).2 (le_of_not_gt fun hlt ↦ ?_), fun hx k ↦ ?_⟩
          · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos (tsub_pos_of_lt hlt) hM_pos)
            have h1 : M / (k + 2 : ℝ≥0) < M - x := by
              have hle : M / (k + 2 : ℝ≥0) ≤ M / (k + 1 : ℝ≥0) :=
                div_le_div_of_nonneg_left zero_le (by positivity) (by norm_cast; omega)
              refine lt_of_le_of_lt hle ?_
              rw [div_lt_iff₀ (by positivity)]
              have hmul := (lt_div_iff₀ hM_pos).mp hk
              rw [one_div, inv_mul_lt_iff₀ (by positivity), mul_comm] at hmul
              exact hmul
            have h2 : x ≤ M - M / (k + 2 : ℝ≥0) := le_tsub_of_add_le_right (by
              calc x + M / (k + 2 : ℝ≥0) ≤ x + (M - x) := add_le_add le_rfl h1.le
                _ = M := add_tsub_cancel_of_le hlt.le)
            exact (hx k).1.not_ge h2
          · subst hx
            exact ⟨tsub_lt_self hM_pos (div_pos hM_pos (by positivity)), le_rfl⟩
        rw [← hM, ← hInter]
        exact tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Ioc.nullMeasurableSet) hanti
          ⟨0, measure_ne_top _ _⟩
      have hIoc_left_real : Tendsto
          (fun k : ℕ ↦ (P : Measure ℝ≥0).real (Ioc (M - M / (k + 2 : ℝ≥0)) M)) atTop (𝓝 0) := by
        simpa [measureReal_def, Function.comp_def] using
          (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hIoc_left_lim
      obtain ⟨k₂, hk₂⟩ := (hIoc_left_real.eventually
        (Iio_mem_nhds (show (0 : ℝ) < ε / (4 * K) by positivity))).exists
      let δ₂ : ℝ≥0 := M / (k₂ + 2 : ℝ≥0)
      have hδ₂_pos : (0 : ℝ) < (δ₂ : ℝ) := by dsimp [δ₂]; positivity
      have hδ₂_lt : δ₂ < M := by
        dsimp [δ₂]; rw [div_lt_iff₀ (by positivity)]
        have : (1 : ℝ≥0) < (k₂ + 2 : ℝ≥0) := by norm_cast; omega
        simpa using mul_lt_mul_of_pos_left this hM_pos
      let hm : BoundedContinuousFunction ℝ≥0 ℝ := BoundedContinuousFunction.mkOfBound
        ⟨fun x : ℝ≥0 ↦ max 0 (min 1 (((M : ℝ) - (x : ℝ)) / (δ₂ : ℝ))) * g (min x M),
          by fun_prop⟩ K fun x y ↦ by
        have h01 : ∀ z : ℝ≥0,
            0 ≤ max 0 (min 1 (((M : ℝ) - (z : ℝ)) / (δ₂ : ℝ))) * g (min z M) ∧
            max 0 (min 1 (((M : ℝ) - (z : ℝ)) / (δ₂ : ℝ))) * g (min z M) ≤ K := by
          intro z
          refine ⟨mul_nonneg (le_max_left _ _) (hg_nn _), ?_⟩
          calc max 0 (min 1 (((M : ℝ) - (z : ℝ)) / (δ₂ : ℝ))) * g (min z M)
              ≤ 1 * K := mul_le_mul (max_le zero_le_one (min_le_left _ _))
                (hK_bound _ ((min_le_right _ _).trans le_self_add)) (hg_nn _) zero_le_one
            _ = K := one_mul K
        rw [Real.dist_eq, abs_le]
        dsimp only [ContinuousMap.coe_mk]
        exact ⟨by linarith [(h01 x).1, (h01 y).2], by linarith [(h01 x).2, (h01 y).1]⟩
      have hhm_lim : Tendsto (fun n ↦ ∫ x, hm x ∂(Ps n : Measure ℝ≥0)) atTop
          (𝓝 (∫ x, hm x ∂(P : Measure ℝ≥0))) :=
        (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP) hm
      have hhm_zero_compl : ∀ μ : Measure ℝ≥0, ∫ x in (Iic M)ᶜ, hm x ∂μ = 0 := fun μ ↦ by
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        have hgt : (M : ℝ) < (x : ℝ) := NNReal.coe_lt_coe.mpr (lt_of_not_ge hx)
        have hle0 : ((M : ℝ) - (x : ℝ)) / (δ₂ : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) hδ₂_pos.le
        simp [hm, max_eq_left ((min_le_right _ _).trans hle0)]
      have hhm_le : ∀ n, ∫ x, hm x ∂(Ps n : Measure ℝ≥0) ≤
          ∫ x in Iic M, g x ∂(Ps n : Measure ℝ≥0) := fun n ↦ by
        have hhm_int : Integrable hm (Ps n : Measure ℝ≥0) :=
          hm.integrable (μ := (Ps n : Measure ℝ≥0))
        rw [← integral_add_compl measurableSet_Iic hhm_int, hhm_zero_compl, add_zero]
        refine setIntegral_mono_on hhm_int.integrableOn (hg_int_Pn n) measurableSet_Iic
          fun x hx ↦ ?_
        have hmin : min x M = x := min_eq_left hx
        calc hm x ≤ 1 * g x := by
              rw [show hm x = max 0 (min 1 (((M : ℝ) - (x : ℝ)) / (δ₂ : ℝ))) * g x by
                simp [hm, hmin]]
              exact mul_le_mul_of_nonneg_right (max_le zero_le_one (min_le_left _ _)) (hg_nn x)
          _ = g x := one_mul _
      have hhm_P_ge : (∫ x in Iic M, g x ∂(P : Measure ℝ≥0)) - ε / 4 ≤
          ∫ x, hm x ∂(P : Measure ℝ≥0) := by
        have hhm_int : Integrable hm (P : Measure ℝ≥0) := hm.integrable (μ := (P : Measure ℝ≥0))
        rw [← integral_add_compl measurableSet_Iic hhm_int, hhm_zero_compl, add_zero]
        have hunion : Iic M = Iic (M - δ₂) ∪ Ioc (M - δ₂) M := by
          ext x; simp only [mem_Iic, mem_union, mem_Ioc]
          exact ⟨fun h ↦ by
            by_cases hle : x ≤ M - δ₂
            · exact Or.inl hle
            · exact Or.inr ⟨lt_of_not_ge hle, h⟩,
            fun h ↦ h.elim (fun h' ↦ h'.trans tsub_le_self) And.right⟩
        have hdisj : Disjoint (Iic (M - δ₂)) (Ioc (M - δ₂) M) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1
        have h1 : ∫ x in Iic (M - δ₂), g x ∂(P : Measure ℝ≥0) =
            ∫ x in Iic (M - δ₂), hm x ∂(P : Measure ℝ≥0) := by
          refine setIntegral_congr_fun measurableSet_Iic fun x hx ↦ ?_
          have hmin : min x M = x := min_eq_left (hx.trans (tsub_le_self : M - δ₂ ≤ M))
          have h1' : 1 ≤ ((M : ℝ) - (x : ℝ)) / (δ₂ : ℝ) := by
            rw [one_le_div hδ₂_pos]
            have := NNReal.coe_le_coe.mpr hx
            rw [NNReal.coe_sub hδ₂_lt.le] at this
            linarith
          simp [hm, hmin, min_eq_left h1']
        have h2 : ∫ x in Ioc (M - δ₂) M, g x ∂(P : Measure ℝ≥0) ≤
            K * (P : Measure ℝ≥0).real (Ioc (M - δ₂) M) := by
          calc ∫ x in Ioc (M - δ₂) M, g x ∂(P : Measure ℝ≥0)
              ≤ ∫ _ in Ioc (M - δ₂) M, K ∂(P : Measure ℝ≥0) :=
                setIntegral_mono_on (hg_int_P.mono_set Ioc_subset_Iic_self)
                  (integrableOn_const (measure_ne_top _ _)) measurableSet_Ioc
                  fun x hx ↦ hK_bound x (hx.2.trans le_self_add)
            _ = K * (P : Measure ℝ≥0).real (Ioc (M - δ₂) M) := by
                rw [setIntegral_const, smul_eq_mul, mul_comm]
        have h3 : 0 ≤ ∫ x in Ioc (M - δ₂) M, hm x ∂(P : Measure ℝ≥0) :=
          setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ mul_nonneg (le_max_left _ _) (hg_nn _)
        have hsplit_g : ∫ x in Iic M, g x ∂(P : Measure ℝ≥0) =
            (∫ x in Iic (M - δ₂), g x ∂(P : Measure ℝ≥0)) +
              ∫ x in Ioc (M - δ₂) M, g x ∂(P : Measure ℝ≥0) := by
          rw [hunion, setIntegral_union hdisj measurableSet_Ioc
            (hg_int_P.mono_set (Iic_subset_Iic.mpr tsub_le_self))
            (hg_int_P.mono_set Ioc_subset_Iic_self)]
        have hsplit_hm : ∫ x in Iic M, hm x ∂(P : Measure ℝ≥0) =
            (∫ x in Iic (M - δ₂), hm x ∂(P : Measure ℝ≥0)) +
              ∫ x in Ioc (M - δ₂) M, hm x ∂(P : Measure ℝ≥0) := by
          rw [hunion, setIntegral_union hdisj measurableSet_Ioc
            hhm_int.integrableOn hhm_int.integrableOn]
        have hK_mul : K * (P : Measure ℝ≥0).real (Ioc (M - δ₂) M) ≤ ε / 4 := by
          have h1' : (P : Measure ℝ≥0).real (Ioc (M - δ₂) M) < ε / (4 * K) := hk₂
          have h2' := mul_le_mul_of_nonneg_left h1'.le hK_pos.le
          have h3' : K * (ε / (4 * K)) = ε / 4 := by field_simp [hK_pos.ne']
          linarith
        linarith
      filter_upwards [hhm_lim.eventually (Ioi_mem_nhds
        (show (∫ x, hm x ∂(P : Measure ℝ≥0)) - ε / 2 < ∫ x, hm x ∂(P : Measure ℝ≥0) by linarith))]
        with n hn
      linarith [hhm_le n]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_lower.and hev_upper)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(hN n hn).1], by linarith [(hN n hn).2]⟩

theorem tendsto_setIntegral_Iic_of_tendsto_of_measure_singleton_zero
    {Ps : ℕ → ProbabilityMeasure ℝ≥0} {P : ProbabilityMeasure ℝ≥0} (hP : Tendsto Ps atTop (𝓝 P))
    {M : ℝ≥0} (hM : (P : Measure ℝ≥0) {M} = 0) {g : ℝ≥0 → ℝ} (hg : Continuous g) :
    Tendsto (fun n ↦ ∫ x in Iic M, g x ∂(Ps n : Measure ℝ≥0)) atTop
      (𝓝 (∫ x in Iic M, g x ∂(P : Measure ℝ≥0))) := by
  let gPos : ℝ≥0 → ℝ := fun x ↦ max (g x) 0
  let gNeg : ℝ≥0 → ℝ := fun x ↦ max (-g x) 0
  have h1 := tendsto_setIntegral_Iic_nonneg hP hM (hg.max continuous_const)
    fun _ ↦ le_max_right _ _
  have h2 := tendsto_setIntegral_Iic_nonneg hP hM (hg.neg.max continuous_const)
    fun _ ↦ le_max_right _ _
  have hdecomp : ∀ (μ : Measure ℝ≥0) [IsFiniteMeasure μ],
      ∫ x in Iic M, g x ∂μ =
        (∫ x in Iic M, gPos x ∂μ) - ∫ x in Iic M, gNeg x ∂μ := by
    intro μ _
    have hi1 : IntegrableOn gPos (Iic M) μ :=
      (hg.max continuous_const).continuousOn.integrableOn_compact (isCompact_Iic_nnreal M)
    have hi2 : IntegrableOn gNeg (Iic M) μ :=
      (hg.neg.max continuous_const).continuousOn.integrableOn_compact (isCompact_Iic_nnreal M)
    rw [← integral_sub hi1 hi2]
    refine setIntegral_congr_fun measurableSet_Iic fun x _ ↦ ?_
    dsimp [gPos, gNeg]
    rcases le_total (g x) 0 with h | h
    · simp [h, neg_nonneg.mpr h]
    · simp [h, neg_nonpos.mpr h]
  simpa [hdecomp] using h1.sub h2

/-- **Pointwise convergence of delayed renewal CDFs** (`solutions.tex:218-224`):
If `F₀s → F₀` and `Ps → P` weakly in `ProbabilityMeasure ℝ≥0` with `P {0} < 1` and
`∀ n, (Ps n) {0} < 1`, then `Aⁿ(τ) → A(τ)` at every continuity point `τ ≥ 0` of `A`. -/
theorem tendsto_delayedRenewalCDF_of_tendsto {F₀s Ps : ℕ → ProbabilityMeasure ℝ≥0}
    {F₀ P : ProbabilityMeasure ℝ≥0}
    (hF₀ : Tendsto F₀s atTop (𝓝 F₀)) (hP : Tendsto Ps atTop (𝓝 P))
    (hP0 : (P : Measure ℝ≥0) {0} < 1) (hPn0 : ∀ n, (Ps n : Measure ℝ≥0) {0} < 1)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hcont : ContinuousAt (delayedRenewalCDF (P : Measure ℝ≥0) (F₀ : Measure ℝ≥0)) τ) :
    Tendsto (fun n ↦ delayedRenewalCDF (Ps n : Measure ℝ≥0) (F₀s n : Measure ℝ≥0) τ) atTop
      (𝓝 (delayedRenewalCDF (P : Measure ℝ≥0) (F₀ : Measure ℝ≥0) τ)) := by
  let A : Measure ℝ≥0 := delayedRenewalMeasure (P : Measure ℝ≥0) (F₀ : Measure ℝ≥0)
  let An : ℕ → Measure ℝ≥0 := fun n ↦
    delayedRenewalMeasure (Ps n : Measure ℝ≥0) (F₀s n : Measure ℝ≥0)
  have hlap_pos : ∀ (Q R : Measure ℝ≥0) [IsProbabilityMeasure Q] [IsProbabilityMeasure R],
      Q {0} < 1 → 0 < laplaceTransform (delayedRenewalMeasure Q R) 1 := by
    intro Q R _ _ hQ0
    rw [laplaceTransform_delayedRenewalMeasure hQ0 zero_lt_one]
    have hR_pos : 0 < laplaceTransform R 1 := by
      rw [laplaceTransform_apply]
      have hint := integrable_exp_neg_mul R zero_le_one
      have hne : (0 : ℝ≥0∞) < R univ := by simp
      have hpos_int : 0 < ∫⁻ x : ℝ≥0, ENNReal.ofReal (Real.exp (-(1 * (x : ℝ)))) ∂R := by
        rw [lintegral_pos_iff_support
          (f := fun x : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(1 * (x : ℝ)))))
          (ENNReal.measurable_ofReal.comp (continuous_exp_neg_mul 1).measurable)]
        have hsupp : Function.support
            (fun x : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(1 * (x : ℝ))))) = univ := by
          ext x; simp [Real.exp_pos]
        rw [hsupp]; exact hne
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
        hint.aestronglyMeasurable]
      exact ENNReal.toReal_pos hpos_int.ne' (by
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
        exact ENNReal.ofReal_ne_top)
    exact div_pos hR_pos
      (sub_pos.mpr (laplaceTransform_lt_one_of_singleton_zero_lt_one hQ0 zero_lt_one))
  let c : ℝ := laplaceTransform A 1
  let cn : ℕ → ℝ := fun n ↦ laplaceTransform (An n) 1
  have hc_pos : 0 < c := hlap_pos P F₀ hP0
  have hcn_pos : ∀ n, 0 < cn n := fun n ↦ hlap_pos (Ps n) (F₀s n) (hPn0 n)
  let tilt : ∀ (μ : Measure ℝ≥0), 0 < laplaceTransform μ 1 →
      Integrable (fun x : ℝ≥0 ↦ Real.exp (-(1 * (x : ℝ)))) μ → ProbabilityMeasure ℝ≥0 :=
    fun μ hpos hint ↦
      ⟨(ENNReal.ofReal (laplaceTransform μ 1)⁻¹) •
          μ.withDensity (fun x : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(1 * (x : ℝ))))),
        ⟨by
          rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
            Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hint
              (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le), ← laplaceTransform_apply,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne',
            ENNReal.ofReal_one]⟩⟩
  let Q : ProbabilityMeasure ℝ≥0 := tilt A hc_pos
    (integrable_exp_neg_mul_delayedRenewalMeasure (F₀ := (F₀ : Measure ℝ≥0)) hP0 zero_lt_one)
  let Qn : ℕ → ProbabilityMeasure ℝ≥0 := fun n ↦ tilt (An n) (hcn_pos n)
    (integrable_exp_neg_mul_delayedRenewalMeasure (F₀ := (F₀s n : Measure ℝ≥0)) (hPn0 n)
      zero_lt_one)
  have hlap_tilt : ∀ (μ : Measure ℝ≥0) (hpos : 0 < laplaceTransform μ 1)
      (hint : Integrable (fun x : ℝ≥0 ↦ Real.exp (-(1 * (x : ℝ)))) μ)
      {q : ℝ} (_ : 0 < q)
      (_ : Integrable (fun x : ℝ≥0 ↦ Real.exp (-((q + 1) * (x : ℝ)))) μ),
      laplaceTransform (tilt μ hpos hint : Measure ℝ≥0) q =
        (laplaceTransform μ 1)⁻¹ * laplaceTransform μ (q + 1) := by
    intro μ hpos hint q _ _
    conv_lhs => rw [laplaceTransform_apply]
    conv_rhs => rw [laplaceTransform_apply (μ := μ) (t := q + 1)]
    have hsmul : (tilt μ hpos hint : Measure ℝ≥0) =
        (ENNReal.ofReal (laplaceTransform μ 1)⁻¹) •
          μ.withDensity (fun x : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(1 * (x : ℝ))))) := rfl
    rw [hsmul, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le), smul_eq_mul]
    congr 1
    have hwd : ∫ x : ℝ≥0, Real.exp (-(q * (x : ℝ)))
        ∂(μ.withDensity (fun x : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(1 * (x : ℝ)))))) =
        ∫ x : ℝ≥0, Real.exp (-(1 * (x : ℝ))) * Real.exp (-(q * (x : ℝ))) ∂μ := by
      rw [integral_withDensity_eq_integral_toReal_smul
        (f := fun x : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(1 * (x : ℝ)))))
        (ENNReal.measurable_ofReal.comp (continuous_exp_neg_mul 1).measurable)
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
    rw [hwd]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← Real.exp_add]; congr 1; ring
  have hlap_An_lim : ∀ q > 0, Tendsto (fun n ↦ laplaceTransform (An n) q) atTop
      (𝓝 (laplaceTransform A q)) := by
    intro q hq
    have hF : Tendsto (fun n ↦ laplaceTransform (F₀s n : Measure ℝ≥0) q) atTop
        (𝓝 (laplaceTransform (F₀ : Measure ℝ≥0) q)) :=
      tendsto_laplaceTransform_of_tendsto hF₀ hq.le
    have hPl : Tendsto (fun n ↦ 1 - laplaceTransform (Ps n : Measure ℝ≥0) q) atTop
        (𝓝 (1 - laplaceTransform (P : Measure ℝ≥0) q)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_laplaceTransform_of_tendsto hP hq.le)
    have hne0 : 1 - laplaceTransform (P : Measure ℝ≥0) q ≠ 0 :=
      (sub_pos.mpr (laplaceTransform_lt_one_of_singleton_zero_lt_one hP0 hq)).ne'
    have hdiv := hF.div hPl hne0
    rw [show laplaceTransform A q =
      laplaceTransform (F₀ : Measure ℝ≥0) q / (1 - laplaceTransform (P : Measure ℝ≥0) q) from
      laplaceTransform_delayedRenewalMeasure hP0 hq]
    exact hdiv.congr fun n ↦ (laplaceTransform_delayedRenewalMeasure (hPn0 n) hq).symm
  have hcn_lim : Tendsto cn atTop (𝓝 c) := hlap_An_lim 1 zero_lt_one
  have hQn_lim : Tendsto Qn atTop (𝓝 Q) := by
    refine tendsto_of_tendsto_laplaceTransform fun q hq ↦ ?_
    have hq1 : 0 < q + 1 := by linarith
    have h1 := (hcn_lim.inv₀ hc_pos.ne').mul (hlap_An_lim (q + 1) hq1)
    rw [hlap_tilt A hc_pos
      (integrable_exp_neg_mul_delayedRenewalMeasure (F₀ := (F₀ : Measure ℝ≥0)) hP0 zero_lt_one) hq
      (integrable_exp_neg_mul_delayedRenewalMeasure (F₀ := (F₀ : Measure ℝ≥0)) hP0 hq1)]
    exact h1.congr fun n ↦ (hlap_tilt (An n) (hcn_pos n)
      (integrable_exp_neg_mul_delayedRenewalMeasure (F₀ := (F₀s n : Measure ℝ≥0))
        (hPn0 n) zero_lt_one) hq
      (integrable_exp_neg_mul_delayedRenewalMeasure (F₀ := (F₀s n : Measure ℝ≥0))
        (hPn0 n) hq1)).symm
  have hA_atom : A {τ.toNNReal} = 0 := by
    by_cases hτ0 : τ = 0
    · subst hτ0
      have hleft : Tendsto (fun n : ℕ ↦ delayedRenewalCDF (P : Measure ℝ≥0) (F₀ : Measure ℝ≥0)
          (-((1 : ℝ) / ((n : ℝ) + 1)))) atTop (𝓝 0) :=
        tendsto_const_nhds.congr fun n ↦
          (delayedRenewalCDF_of_neg _ _ (neg_lt_zero.mpr (by positivity))).symm
      have harg : Tendsto (fun n : ℕ ↦ -((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
      have hlim : Tendsto (fun n : ℕ ↦ delayedRenewalCDF (P : Measure ℝ≥0) (F₀ : Measure ℝ≥0)
          (-((1 : ℝ) / ((n : ℝ) + 1)))) atTop
          (𝓝 (delayedRenewalCDF (P : Measure ℝ≥0) (F₀ : Measure ℝ≥0) 0)) :=
        hcont.tendsto.comp harg
      have h0 : delayedRenewalCDF (P : Measure ℝ≥0) (F₀ : Measure ℝ≥0) 0 = 0 :=
        tendsto_nhds_unique hlim hleft
      rw [delayedRenewalCDF_of_nonneg _ _ le_rfl, Real.toNNReal_zero, measureReal_def] at h0
      have hIic0 : Iic (0 : ℝ≥0) = {0} := by ext x; simp
      rw [hIic0] at h0
      rw [Real.toNNReal_zero]
      exact (ENNReal.toReal_eq_zero_iff (A {0})).mp h0 |>.resolve_right
        ((hIic0 ▸ delayedRenewalMeasure_Iic_lt_top (F₀ := (F₀ : Measure ℝ≥0)) hP0 0).ne)
    · have hτ_pos : 0 < τ := lt_of_le_of_ne hτ (Ne.symm hτ0)
      let s : ℕ → ℝ := fun n ↦ τ - τ / ((n : ℝ) + 2)
      have hs_nn : ∀ n, 0 ≤ s n := fun n ↦ by
        dsimp [s]; have : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have : τ / ((n : ℝ) + 2) ≤ τ := div_le_self hτ_pos.le this
        linarith
      have hs_mono : Monotone (fun n ↦ Iic (s n).toNNReal) := fun m n hmn ↦
        Iic_subset_Iic.mpr (Real.toNNReal_le_toNNReal (by
          dsimp [s]
          have : τ / ((n : ℝ) + 2) ≤ τ / ((m : ℝ) + 2) :=
            div_le_div_of_nonneg_left hτ_pos.le (by positivity) (by gcongr)
          linarith))
      have hUnion : ⋃ n : ℕ, Iic (s n).toNNReal = Iio τ.toNNReal := by
        ext x
        simp only [mem_iUnion, mem_Iic, mem_Iio]
        refine ⟨fun ⟨n, hn⟩ ↦ lt_of_le_of_lt hn ?_, fun hx ↦ ?_⟩
        · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (hs_nn n), Real.coe_toNNReal τ hτ]
          dsimp [s]; linarith [show 0 < τ / ((n : ℝ) + 2) by positivity]
        · have hx_lt : (x : ℝ) < τ := by
            rw [← Real.coe_toNNReal τ hτ]; exact NNReal.coe_lt_coe.mpr hx
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hx_lt) hτ_pos)
          refine ⟨n, ?_⟩
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (hs_nn n)]
          dsimp [s]
          have hle1 : τ / ((n : ℝ) + 2) ≤ τ / ((n : ℝ) + 1) :=
            div_le_div_of_nonneg_left hτ_pos.le (by positivity) (by linarith)
          have hlt2 : τ / ((n : ℝ) + 1) < τ - (x : ℝ) := by
            rw [div_lt_iff₀ (by positivity)]
            have h1 := (lt_div_iff₀ hτ_pos).mp hn
            rw [one_div, inv_mul_lt_iff₀ (by positivity)] at h1
            linarith
          linarith
      have hIio_lim : Tendsto (fun n ↦ A.real (Iic (s n).toNNReal)) atTop
          (𝓝 (A.real (Iio τ.toNNReal))) := by
        have h1 : Tendsto (fun n ↦ A (Iic (s n).toNNReal)) atTop (𝓝 (A (Iio τ.toNNReal))) := by
          rw [← hUnion]; exact tendsto_measure_iUnion_atTop hs_mono
        have hfin : A (Iio τ.toNNReal) ≠ ∞ :=
          ((measure_mono Iio_subset_Iic_self).trans_lt
            (delayedRenewalMeasure_Iic_lt_top (F₀ := (F₀ : Measure ℝ≥0)) hP0 τ.toNNReal)).ne
        exact (ENNReal.tendsto_toReal hfin).comp h1
      have hs_lim : Tendsto s atTop (𝓝 τ) := by
        have hdiv : Tendsto (fun n : ℕ ↦ τ / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          have hEq : (fun n : ℕ ↦ τ / ((n : ℝ) + 2)) =
              fun n : ℕ ↦ τ * (1 / (((n + 1 : ℕ) : ℝ) + 1)) := by
            ext n; push_cast; ring
          rw [hEq]
          have hmul : Tendsto (fun n : ℕ ↦ τ * (1 / (((n + 1 : ℕ) : ℝ) + 1)))
              atTop (𝓝 (τ * 0)) :=
            (tendsto_const_nhds (x := τ)).mul
              ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))
          simpa using hmul
        simpa [s] using (tendsto_const_nhds (x := τ)).sub hdiv
      have hIic_lim : Tendsto (fun n ↦ A.real (Iic (s n).toNNReal)) atTop
          (𝓝 (A.real (Iic τ.toNNReal))) := by
        have h1 := hcont.tendsto.comp hs_lim
        rw [delayedRenewalCDF_of_nonneg _ _ hτ] at h1
        exact h1.congr fun n ↦ delayedRenewalCDF_of_nonneg _ _ (hs_nn n)
      have heq_real : A.real (Iio τ.toNNReal) = A.real (Iic τ.toNNReal) :=
        tendsto_nhds_unique hIio_lim hIic_lim
      have hsplit : Iic τ.toNNReal = Iio τ.toNNReal ∪ {τ.toNNReal} := by
        ext x; simp [le_iff_lt_or_eq]
      have hdisj : Disjoint (Iio τ.toNNReal) {τ.toNNReal} :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ (mem_singleton_iff.mp h2 ▸ h1).ne rfl
      have hadd := measureReal_union hdisj (measurableSet_singleton τ.toNNReal)
        ((measure_mono Iio_subset_Iic_self).trans_lt
          (delayedRenewalMeasure_Iic_lt_top (F₀ := (F₀ : Measure ℝ≥0)) hP0 τ.toNNReal)).ne
        ((measure_mono (singleton_subset_iff.mpr le_rfl)).trans_lt
          (delayedRenewalMeasure_Iic_lt_top (F₀ := (F₀ : Measure ℝ≥0)) hP0 τ.toNNReal)).ne
      rw [← hsplit] at hadd
      have h0 : A.real {τ.toNNReal} = 0 := by linarith
      exact (ENNReal.toReal_eq_zero_iff (A {τ.toNNReal})).mp h0 |>.resolve_right
        ((measure_mono (singleton_subset_iff.mpr le_rfl)).trans_lt
          (delayedRenewalMeasure_Iic_lt_top (F₀ := (F₀ : Measure ℝ≥0)) hP0 τ.toNNReal)).ne
  have hQ_atom : (Q : Measure ℝ≥0) {τ.toNNReal} = 0 := by
    change ((ENNReal.ofReal c⁻¹) •
      A.withDensity (fun x : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(1 * (x : ℝ)))))) {τ.toNNReal} = 0
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      withDensity_apply _ (measurableSet_singleton _),
      Measure.restrict_eq_zero.mpr hA_atom, lintegral_zero_measure, mul_zero]
  have hint_lim := tendsto_setIntegral_Iic_of_tendsto_of_measure_singleton_zero hQn_lim hQ_atom
    (g := fun x : ℝ≥0 ↦ Real.exp (x : ℝ)) (by fun_prop)
  have hrecover : ∀ (μ : Measure ℝ≥0) (hpos : 0 < laplaceTransform μ 1)
      (hint : Integrable (fun x : ℝ≥0 ↦ Real.exp (-(1 * (x : ℝ)))) μ)
      (_ : μ (Iic τ.toNNReal) ≠ ∞),
      laplaceTransform μ 1 * ∫ x in Iic τ.toNNReal, Real.exp (x : ℝ)
        ∂(tilt μ hpos hint : Measure ℝ≥0) = μ.real (Iic τ.toNNReal) := by
    intro μ hpos hint _
    have hsmul : (tilt μ hpos hint : Measure ℝ≥0) =
        (ENNReal.ofReal (laplaceTransform μ 1)⁻¹) •
          μ.withDensity (fun x : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(1 * (x : ℝ))))) := rfl
    rw [hsmul, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le), smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hpos.ne', one_mul,
      restrict_withDensity measurableSet_Iic,
      integral_withDensity_eq_integral_toReal_smul
        (f := fun x : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(1 * (x : ℝ)))))
        (ENNReal.measurable_ofReal.comp (continuous_exp_neg_mul 1).measurable)
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have h1 : ∫ x : ℝ≥0, (ENNReal.ofReal (Real.exp (-(1 * (x : ℝ))))).toReal • Real.exp (x : ℝ)
        ∂μ.restrict (Iic τ.toNNReal) = ∫ _ : ℝ≥0, (1 : ℝ) ∂μ.restrict (Iic τ.toNNReal) := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ← Real.exp_add]
      simp
    rw [h1, integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply MeasurableSet.univ,
      univ_inter]
  have hprod := hcn_lim.mul hint_lim
  have hEq_n : ∀ n, cn n * ∫ x in Iic τ.toNNReal, Real.exp (x : ℝ) ∂(Qn n : Measure ℝ≥0) =
      delayedRenewalCDF (Ps n : Measure ℝ≥0) (F₀s n : Measure ℝ≥0) τ := fun n ↦ by
    rw [delayedRenewalCDF_of_nonneg _ _ hτ]
    exact hrecover (An n) (hcn_pos n)
      (integrable_exp_neg_mul_delayedRenewalMeasure (F₀ := (F₀s n : Measure ℝ≥0)) (hPn0 n)
        zero_lt_one)
      (delayedRenewalMeasure_Iic_lt_top (F₀ := (F₀s n : Measure ℝ≥0)) (hPn0 n) τ.toNNReal).ne
  have hEq_lim : c * ∫ x in Iic τ.toNNReal, Real.exp (x : ℝ) ∂(Q : Measure ℝ≥0) =
      delayedRenewalCDF (P : Measure ℝ≥0) (F₀ : Measure ℝ≥0) τ := by
    rw [delayedRenewalCDF_of_nonneg _ _ hτ]
    exact hrecover A hc_pos
      (integrable_exp_neg_mul_delayedRenewalMeasure (F₀ := (F₀ : Measure ℝ≥0)) hP0 zero_lt_one)
      (delayedRenewalMeasure_Iic_lt_top (F₀ := (F₀ : Measure ℝ≥0)) hP0 τ.toNNReal).ne
  simpa [hEq_n, hEq_lim] using hprod

end Papers.arxiv_1807_01819
