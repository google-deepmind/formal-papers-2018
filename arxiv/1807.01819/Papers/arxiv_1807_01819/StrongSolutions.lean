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


public import Papers.arxiv_1807_01819.RenewalDensity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Classical Strong Solutions (`arXiv:1807.01819v3`, Theorem 2)

This module formalizes Section 2.2 of Joe Klobusicky (published as Joseph Klobusicky in `v3`),
*"Renewal-scaled solutions of the Kolmogorov forward equation for residual times"*
(`arXiv:1807.01819v3`, `solutions.tex:66-120`): integration along characteristics `(2.5)`, the
renewal trace identity `u(0, τ) = α(τ)`, uniqueness and existence of strong solutions in `𝒞`,
invariance `u(·, τ) ∈ 𝒞`, and **Theorem 2**.
-/

public section

open MeasureTheory Set Filter Topology TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_1807_01819

/-! ## Section 2.2: Characteristics `(2.5)`, Theorem 2, and Laplace ODE -/

private theorem integral_Icc_add_integral_Ici {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (Ici a) volume) :
    (∫ x in Icc a b, f x) + (∫ x in Ici b, f x) = ∫ x in Ici a, f x := by
  have hDisj : Disjoint (Ico a b) (Ici b) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx1.2.not_ge hx2
  rw [integral_Icc_eq_integral_Ico, ← setIntegral_union hDisj measurableSet_Ici
    (hf.mono_set Ico_subset_Ici_self) (hf.mono_set (Ici_subset_Ici.mpr hab)),
    Ico_union_Ici_eq_Ici hab]

private theorem fderivWithin_uncurry_apply {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Ici 0 ×ˢ Ici 0)) {x τ : ℝ} (hx : 0 ≤ x)
    (hτ : 0 ≤ τ) (a b : ℝ) :
    fderivWithin ℝ (Function.uncurry u) (Ici 0 ×ˢ Ici 0) (x, τ) (a, b) =
      a * partialX u x τ + b * partialTau u x τ := by
  let S : Set (ℝ × ℝ) := Ici 0 ×ˢ Ici 0
  let L : ℝ × ℝ →L[ℝ] ℝ := fderivWithin ℝ (Function.uncurry u) S (x, τ)
  have hU_diff : HasFDerivWithinAt (Function.uncurry u) L S (x, τ) :=
    (hu.differentiableOn one_ne_zero (x, τ) ⟨hx, hτ⟩).hasFDerivWithinAt
  have hLx : L (1, 0) = partialX u x τ := by
    have hcomp : HasDerivWithinAt (fun x' ↦ Function.uncurry u (x', τ)) (L (1, 0)) (Ici 0) x := by
      have h2 : HasDerivWithinAt (fun x' : ℝ ↦ (x', τ)) (1, (0 : ℝ)) (Ici 0) x :=
        ((hasDerivAt_id x).hasDerivWithinAt).prodMk ((hasDerivAt_const x τ).hasDerivWithinAt)
      exact hU_diff.comp_hasDerivWithinAt x h2
        (fun x' (hx' : 0 ≤ x') ↦ (⟨hx', hτ⟩ : (x', τ) ∈ S))
    rw [partialX_def]
    exact (hcomp.derivWithin (uniqueDiffOn_Ici 0 x hx)).symm
  have hLτ : L (0, 1) = partialTau u x τ := by
    have hcomp : HasDerivWithinAt (fun τ' ↦ Function.uncurry u (x, τ')) (L (0, 1)) (Ici 0) τ := by
      have h2 : HasDerivWithinAt (fun τ' : ℝ ↦ (x, τ')) ((0 : ℝ), 1) (Ici 0) τ :=
        ((hasDerivAt_const τ x).hasDerivWithinAt).prodMk ((hasDerivAt_id τ).hasDerivWithinAt)
      exact hU_diff.comp_hasDerivWithinAt τ h2
        (fun τ' (hτ' : 0 ≤ τ') ↦ (⟨hx, hτ'⟩ : (x, τ') ∈ S))
    rw [partialTau_def]
    exact (hcomp.derivWithin (uniqueDiffOn_Ici 0 τ hτ)).symm
  have hdecomp : (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  change L (a, b) = a * partialX u x τ + b * partialTau u x τ
  rw [hdecomp, map_add, map_smul, map_smul, hLx, hLτ, smul_eq_mul, smul_eq_mul]

/-- **Integral equation along characteristics `(2.5)`** (`solutions.tex:77-79`):
every strong solution `u` satisfies
`u(x, τ) = u₀(x + τ) + ∫₀^τ p(x + τ - s) u(0, s) ds` for all `x ≥ 0, τ ≥ 0`. -/
theorem isStrongSolution_integral_form {p u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hp : p ∈ ContinuousDensitySpace) (hu : IsStrongSolution p u₀ u) {x τ : ℝ}
    (hx : 0 ≤ x) (hτ : 0 ≤ τ) :
    u x τ = u₀ (x + τ) + ∫ s in (0 : ℝ)..τ, p (x + τ - s) * u 0 s := by
  have ⟨hp_cont, _, _, _⟩ := mem_ContinuousDensitySpace_iff.mp hp
  have ⟨_, hu_cd, _, hu_init, hu_pde⟩ := isStrongSolution_iff.mp hu
  let φ : ℝ → ℝ := fun s ↦ u (x + τ - s) s
  have hφ_cont : ContinuousOn φ (Icc 0 τ) :=
    hu_cd.continuousOn.comp
      ((continuous_const.sub continuous_id).prodMk continuous_id).continuousOn
      fun s hs ↦ ⟨show 0 ≤ x + τ - s by linarith [hs.2], hs.1⟩
  have hφ_deriv : ∀ s ∈ Ioo 0 τ,
      HasDerivWithinAt φ (p (x + τ - s) * u 0 s) (Ioi s) s := by
    intro s hs
    have hx' : 0 ≤ x + τ - s := by linarith [hs.2]
    have h1 : HasFDerivWithinAt (Function.uncurry u)
        (fderivWithin ℝ (Function.uncurry u) (Ici 0 ×ˢ Ici 0) (x + τ - s, s))
        (Ici 0 ×ˢ Ici 0) (x + τ - s, s) :=
      (hu_cd.differentiableOn one_ne_zero (x + τ - s, s) ⟨hx', hs.1.le⟩).hasFDerivWithinAt
    have h2 : HasDerivWithinAt (fun s' : ℝ ↦ (x + τ - s', s')) ((-1 : ℝ), (1 : ℝ)) (Icc s τ) s :=
      (((hasDerivAt_id s).const_sub (x + τ)).hasDerivWithinAt).prodMk
        ((hasDerivAt_id s).hasDerivWithinAt)
    have hcomp : HasDerivWithinAt φ
        (fderivWithin ℝ (Function.uncurry u) (Ici 0 ×ˢ Ici 0) (x + τ - s, s) (-1, 1))
        (Icc s τ) s :=
      HasFDerivWithinAt.comp_hasDerivWithinAt s (f := fun s' : ℝ ↦ (x + τ - s', s')) h1 h2
        fun s' hs' ↦ ⟨show 0 ≤ x + τ - s' by linarith [hs'.2], hs.1.le.trans hs'.1⟩
    rw [fderivWithin_uncurry_apply hu_cd hx' hs.1.le (-1) 1] at hcomp
    have hval : (-1 : ℝ) * partialX u (x + τ - s) s + 1 * partialTau u (x + τ - s) s =
        p (x + τ - s) * u 0 s := by
      linarith [hu_pde (x + τ - s) hx' s hs.1.le]
    rw [hval] at hcomp
    exact hcomp.mono_of_mem_nhdsWithin (mem_of_superset (Ioc_mem_nhdsGT hs.2)
      fun z hz ↦ ⟨hz.1.le, hz.2⟩)
  have hint : IntervalIntegrable (fun s ↦ p (x + τ - s) * u 0 s) volume 0 τ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hτ]
    refine (hp_cont.comp (continuous_const.sub continuous_id).continuousOn
      fun s hs ↦ by change 0 ≤ x + τ - s; linarith [hs.2]).mul ?_
    exact hu_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun s hs ↦ ⟨le_rfl, hs.1⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hτ hφ_cont hφ_deriv hint
  simp only [φ, add_sub_cancel_right, sub_zero, hu_init (x + τ) (add_nonneg hx hτ)] at hftc
  linarith

/-- **Trace identity `u(0, τ) = α(τ)`** (`solutions.tex:80, 115`):
for every strong solution `u` and `τ ≥ 0`, `u 0 τ = renewalDensity p u₀ τ`. -/
theorem isStrongSolution_trace_eq_renewalDensity {p u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hp : p ∈ ContinuousDensitySpace) (hu : IsStrongSolution p u₀ u) {τ : ℝ} (hτ : 0 ≤ τ) :
    u 0 τ = renewalDensity p u₀ τ := by
  have hprob : IsProbabilityMeasure (densityMeasure p) := isProbabilityMeasure_densityMeasure hp
  have ⟨hu₀_mem, hu_cd, _, _, _⟩ := isStrongSolution_iff.mp hu
  have ⟨hu₀_cd, _, _, _, _⟩ := mem_ClassicalDensitySpace_iff.mp hu₀_mem
  let μ := densityMeasure p
  have hloc : IsLocallyFiniteMeasure μ.renewalMeasure :=
    Measure.isLocallyFiniteMeasure_renewalMeasure μ (densityMeasure_singleton_zero_lt_one p)
  have hu0_cont : Continuous (fun s : ℝ≥0 ↦ u 0 s) :=
    hu_cd.continuousOn.comp_continuous (continuous_const.prodMk continuous_subtype_val)
      fun s ↦ ⟨le_rfl, s.2⟩
  have heq : (fun s : ℝ≥0 ↦ u 0 s) = renewalConv (fun s : ℝ≥0 ↦ u₀ s) μ.renewalMeasure := by
    refine eq_renewalConv_renewalMeasure (μ := μ)
      (continuous_coe_comp hu₀_cd.continuousOn).measurable
      (continuousOn_bounded_Iic (continuous_coe_comp hu₀_cd.continuousOn))
      hu0_cont.measurable (continuousOn_bounded_Iic hu0_cont) ?_
    ext t
    simp only [Pi.add_apply]
    rw [isStrongSolution_integral_form hp hu le_rfl (NNReal.coe_nonneg t), zero_add,
      renewalConv_densityMeasure_eq_intervalIntegral hp hu0_cont t]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (NNReal.coe_nonneg t)] at hs
    rw [Real.coe_toNNReal s hs.1]
  rw [renewalDensity_of_nonneg p u₀ hτ]
  simpa [Real.coe_toNNReal τ hτ] using congrFun heq τ.toNNReal

/-- **Uniqueness of strong solutions** (`solutions.tex:120`, Theorem 2):
any strong solution `u` agrees with the explicit formula `strongSolution p u₀` on `ℝ⁺ × ℝ⁺`. -/
theorem isStrongSolution_eq_strongSolution {p u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hp : p ∈ ContinuousDensitySpace) (hu : IsStrongSolution p u₀ u) {x τ : ℝ}
    (hx : 0 ≤ x) (hτ : 0 ≤ τ) : u x τ = strongSolution p u₀ x τ := by
  rw [isStrongSolution_integral_form hp hu hx hτ, strongSolution_def]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hτ] at hs
  rw [isStrongSolution_trace_eq_renewalDensity hp hu hs.1]

private theorem contDiff_extend_C1 {α : ℝ → ℝ} (hα : ContDiffOn ℝ 1 α (Ici 0)) :
    let α' := derivWithin α (Ici 0)
    let αExt : ℝ → ℝ := fun s ↦ if 0 ≤ s then α s else α 0 + α' 0 * s
    ContDiff ℝ 1 αExt ∧ ∀ s, HasDerivAt αExt (α' (max s 0)) s := by
  intro α' αExt
  have hα'_cont : ContinuousOn α' (Ici 0) :=
    hα.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
  have hd : ∀ s : ℝ, HasDerivAt αExt (α' (max s 0)) s := by
    intro s
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · rw [max_eq_right hs.le]
      have hlin : HasDerivAt (fun r : ℝ ↦ α 0 + α' 0 * r) (α' 0) s := by
        simpa using ((hasDerivAt_id s).const_mul (α' 0)).const_add (α 0)
      refine hlin.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hs] with r hr
      simp [αExt, (hr : r < 0).not_ge]
    · rw [max_self]
      have hR : HasDerivWithinAt αExt (α' 0) (Ici 0) 0 := by
        have h1 : HasDerivWithinAt α (α' 0) (Ici 0) 0 :=
          (hα.differentiableOn one_ne_zero 0 le_rfl).hasDerivWithinAt
        exact h1.congr (fun r hr ↦ by have hr0 : 0 ≤ r := hr; simp [αExt, hr0]) (by simp [αExt])
      have hL : HasDerivWithinAt αExt (α' 0) (Iic 0) 0 := by
        have hlin : HasDerivWithinAt (fun r : ℝ ↦ α 0 + α' 0 * r) (α' 0) (Iic 0) 0 := by
          simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (α' 0)).const_add (α 0)).hasDerivWithinAt
        refine hlin.congr (fun r hr ↦ ?_) (by simp [αExt])
        by_cases hr0 : 0 ≤ r
        · have : r = 0 := le_antisymm hr hr0; subst this; simp [αExt]
        · simp [αExt, hr0]
      have hunion := hR.union hL
      rw [Ici_union_Iic, hasDerivWithinAt_univ] at hunion
      exact hunion
    · rw [max_eq_left hs.le]
      have h1 : HasDerivAt α (α' s) s :=
        ((hα.differentiableOn one_ne_zero s hs.le).hasDerivWithinAt).hasDerivAt
          (mem_of_superset (Ioi_mem_nhds hs) Ioi_subset_Ici_self)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hs] with r hr
      simp [αExt, (hr : 0 < r).le]
  have hcont_d : Continuous (fun s : ℝ ↦ α' (max s 0)) :=
    hα'_cont.comp_continuous (continuous_id.max continuous_const) (fun s ↦ le_max_right s 0)
  refine ⟨?_, hd⟩
  rw [contDiff_one_iff_deriv]
  exact ⟨fun s ↦ (hd s).differentiableAt, hcont_d.congr fun s ↦ (hd s).deriv.symm⟩

private theorem hasFDerivAt_convKernel {pExt αExt αExt' : ℝ → ℝ}
    (hpExt : Continuous pExt) (hαExt : ∀ s, HasDerivAt αExt (αExt' s) s)
    (hαExt'_cont : Continuous αExt') (a b : ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ ∫ w in (0 : ℝ)..q.1, pExt w * αExt (q.2 - w))
      ((pExt a * αExt (b - a)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (∫ w in (0 : ℝ)..a, pExt w * αExt' (b - w)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (a, b) := by
  have hαExt_cont : Continuous αExt :=
    continuous_iff_continuousAt.mpr fun s ↦ (hαExt s).continuousAt
  let M : ℝ × ℝ → ℝ := fun q ↦ ∫ w in (0 : ℝ)..q.1, pExt w * αExt (q.2 - w)
  let L : ℝ × ℝ →L[ℝ] ℝ := (pExt a * αExt (b - a)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (∫ w in (0 : ℝ)..a, pExt w * αExt' (b - w)) • ContinuousLinearMap.snd ℝ ℝ ℝ
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  let R : ℝ := |a| + |b| + 2
  have hR_pos : 0 < R := by positivity
  obtain ⟨Mp, hMp⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hpExt.continuousOn
  have hMp0 : 0 ≤ Mp := (norm_nonneg (pExt 0)).trans (hMp 0 ⟨by linarith, hR_pos.le⟩)
  have hF_unif : UniformContinuousOn (fun q : ℝ × ℝ ↦ pExt q.1 * αExt (q.2 - q.1))
      (Icc (-R) R ×ˢ Icc (-R) R) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      ((hpExt.comp continuous_fst).mul
        (hαExt_cont.comp (continuous_snd.sub continuous_fst))).continuousOn
  have hα'_unif : UniformContinuousOn αExt' (Icc (-2 * R) (2 * R)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hαExt'_cont.continuousOn
  let η₁ := c / 2
  let η₂ := c / (2 * (Mp * |a| + 1))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp hF_unif η₁ (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.mp hα'_unif η₂ (by positivity)
  let δ := min (min 1 (δ₁ / 2)) (δ₂ / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min zero_lt_one (half_pos hδ₁_pos)) (half_pos hδ₂_pos)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hδ_pos] with ⟨da, db⟩ hball
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff,
    Real.norm_eq_abs, Real.norm_eq_abs] at hball
  have hda1 : |da| < 1 := lt_of_lt_of_le hball.1 ((min_le_left _ _).trans (min_le_left _ _))
  have hdb1 : |db| < 1 := lt_of_lt_of_le hball.2 ((min_le_left _ _).trans (min_le_left _ _))
  have hda_δ₁ : |da| < δ₁ / 2 := lt_of_lt_of_le hball.1 ((min_le_left _ _).trans (min_le_right _ _))
  have hdb_δ₁ : |db| < δ₁ / 2 := lt_of_lt_of_le hball.2 ((min_le_left _ _).trans (min_le_right _ _))
  have hdb_δ₂ : |db| < δ₂ / 2 := lt_of_lt_of_le hball.2 (min_le_right _ _)
  have hint_a : ∀ x y z, IntervalIntegrable (fun w ↦ pExt w * αExt (z - w)) volume x y :=
    fun x y z ↦
      (hpExt.mul (hαExt_cont.comp (continuous_const.sub continuous_id))).intervalIntegrable x y
  have hint_a' : IntervalIntegrable (fun w ↦ pExt w * αExt' (b - w)) volume 0 a :=
    (hpExt.mul (hαExt'_cont.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 a
  have hdecomp : M (a + da, b + db) - M (a, b) - L (da, db) =
      (∫ w in a..(a + da), (pExt w * αExt (b + db - w) - pExt a * αExt (b - a))) +
      (∫ w in (0 : ℝ)..a, pExt w * (αExt (b + db - w) - αExt (b - w) - db * αExt' (b - w))) := by
    have hL_eval : L (da, db) =
        (pExt a * αExt (b - a)) * da + (∫ w in (0 : ℝ)..a, pExt w * αExt' (b - w)) * db := by
      simp [L]
    rw [hL_eval]
    dsimp only [M]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint_a 0 a (b + db)) (hint_a a (a + da) (b + db))
    rw [← hsplit]
    have hconst : (∫ _ in a..(a + da), pExt a * αExt (b - a)) = da * (pExt a * αExt (b - a)) := by
      rw [intervalIntegral.integral_const]; ring
    rw [intervalIntegral.integral_sub (hint_a a (a + da) (b + db)) intervalIntegrable_const, hconst]
    have hrew2 : (fun w ↦ pExt w * (αExt (b + db - w) - αExt (b - w) - db * αExt' (b - w))) =
        fun w ↦ (pExt w * αExt (b + db - w) - pExt w * αExt (b - w)) -
          db * (pExt w * αExt' (b - w)) := by
      ext w; ring
    rw [hrew2, intervalIntegral.integral_sub
        ((hint_a 0 a (b + db)).sub (hint_a 0 a b)) (hint_a'.const_mul db),
      intervalIntegral.integral_sub (hint_a 0 a (b + db)) (hint_a 0 a b),
      intervalIntegral.integral_const_mul]
    ring
  have h1 : |∫ w in a..(a + da), (pExt w * αExt (b + db - w) - pExt a * αExt (b - a))| ≤
      η₁ * |da| := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + da) (C := η₁)
      (f := fun w ↦ pExt w * αExt (b + db - w) - pExt a * αExt (b - a)) (fun w hw ↦ by
        have hw_dist : |w - a| ≤ |da| := by
          rw [mem_uIoc] at hw
          rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        have hw_mem : w ∈ Icc (-R) R := by
          rw [mem_Icc]; constructor <;> linarith [(abs_le.mp hw_dist).1, (abs_le.mp hw_dist).2,
            (abs_lt.mp hda1).1, (abs_lt.mp hda1).2, neg_abs_le a, le_abs_self a, abs_nonneg b]
        have ha_mem : a ∈ Icc (-R) R := by
          rw [mem_Icc]; constructor <;> linarith [neg_abs_le a, le_abs_self a, abs_nonneg b]
        have hb_mem : b ∈ Icc (-R) R := by
          rw [mem_Icc]; constructor <;> linarith [neg_abs_le b, le_abs_self b, abs_nonneg a]
        have hbdb_mem : b + db ∈ Icc (-R) R := by
          rw [mem_Icc]; constructor <;> linarith [(abs_lt.mp hdb1).1, (abs_lt.mp hdb1).2,
            neg_abs_le b, le_abs_self b, abs_nonneg a]
        have hdist : dist (w, b + db) (a, b) < δ₁ := by
          rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, add_sub_cancel_left]
          exact ⟨by linarith, by linarith⟩
        simpa [Real.norm_eq_abs, Real.dist_eq] using
          (hδ₁ (w, b + db) ⟨hw_mem, hbdb_mem⟩ (a, b) ⟨ha_mem, hb_mem⟩ hdist).le)
    simpa [Real.norm_eq_abs] using this
  have h2 : |∫ w in (0 : ℝ)..a,
      pExt w * (αExt (b + db - w) - αExt (b - w) - db * αExt' (b - w))| ≤
      (Mp * η₂ * |db|) * |a| := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := a)
      (C := Mp * η₂ * |db|)
      (f := fun w ↦ pExt w * (αExt (b + db - w) - αExt (b - w) - db * αExt' (b - w)))
      (fun w hw ↦ by
        have hw_abs : |w| ≤ |a| := by
          rw [mem_uIoc] at hw
          rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg h1.le, abs_of_nonneg (h1.le.trans h2)]; exact h2
          · rw [abs_of_nonpos h2, abs_of_nonpos (h1.le.trans h2)]; linarith
        have hw_mem : w ∈ Icc (-R) R := by
          rw [mem_Icc]; constructor <;> linarith [(abs_le.mp hw_abs).1, (abs_le.mp hw_abs).2,
            abs_nonneg a, abs_nonneg b]
        have hp_bd : |pExt w| ≤ Mp := by simpa [Real.norm_eq_abs] using hMp w hw_mem
        let g : ℝ → ℝ := fun z ↦ αExt z - αExt' (b - w) * z
        have hg_deriv : ∀ z, HasDerivAt g (αExt' z - αExt' (b - w)) z := fun z ↦
          (hαExt z).sub (by simpa using (hasDerivAt_id z).const_mul (αExt' (b - w)))
        have hg_bd : ∀ z ∈ segment ℝ (b - w) (b + db - w),
            ‖αExt' z - αExt' (b - w)‖ ≤ η₂ := by
          intro z hz
          rw [segment_eq_uIcc] at hz
          have hz_dist : |z - (b - w)| ≤ |db| := by
            rw [mem_uIcc] at hz
            rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
            · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
          have hbw_mem : b - w ∈ Icc (-2 * R) (2 * R) := by
            rw [mem_Icc]; constructor <;> linarith [neg_abs_le b, le_abs_self b,
              (abs_le.mp hw_abs).1, (abs_le.mp hw_abs).2, abs_nonneg a]
          have hz_mem : z ∈ Icc (-2 * R) (2 * R) := by
            rw [mem_Icc]; constructor <;> linarith [(abs_le.mp hz_dist).1, (abs_le.mp hz_dist).2,
              (abs_lt.mp hdb1).1, (abs_lt.mp hdb1).2, neg_abs_le b, le_abs_self b,
              (abs_le.mp hw_abs).1, (abs_le.mp hw_abs).2, abs_nonneg a, abs_nonneg b]
          have hdist : dist z (b - w) < δ₂ := by
            rw [Real.dist_eq]; linarith
          simpa [Real.norm_eq_abs, Real.dist_eq] using (hδ₂ z hz_mem (b - w) hbw_mem hdist).le
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (s := uIcc (b - w) (b + db - w)) (f := g) (f' := fun z ↦ αExt' z - αExt' (b - w))
          (C := η₂) (fun z _ ↦ (hg_deriv z).hasDerivWithinAt)
          (fun z hz ↦ hg_bd z (segment_eq_uIcc (b - w) (b + db - w) ▸ hz))
          (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
        have hg_sub : g (b + db - w) - g (b - w) =
            αExt (b + db - w) - αExt (b - w) - db * αExt' (b - w) := by
          dsimp [g]; ring
        have hdiff : b + db - w - (b - w) = db := by ring
        rw [hg_sub, hdiff, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
        rw [Real.norm_eq_abs, abs_mul]
        calc |pExt w| * |αExt (b + db - w) - αExt (b - w) - db * αExt' (b - w)|
            ≤ Mp * (η₂ * |db|) := mul_le_mul hp_bd hmvt (abs_nonneg _) hMp0
          _ = Mp * η₂ * |db| := by ring)
    simpa [Real.norm_eq_abs] using this
  have hnorm_da : |da| ≤ ‖(da, db)‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
  have hnorm_db : |db| ≤ ‖(da, db)‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_right _ _
  have h2' : (Mp * η₂ * |db|) * |a| ≤ (c / 2) * ‖(da, db)‖ := by
    have hcoeff : Mp * |a| * η₂ ≤ c / 2 := by
      have hpos : 0 < Mp * |a| + 1 := by positivity
      have hle : Mp * |a| ≤ Mp * |a| + 1 := by linarith
      have : Mp * |a| * (c / (2 * (Mp * |a| + 1))) ≤
          (Mp * |a| + 1) * (c / (2 * (Mp * |a| + 1))) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
      have heq : (Mp * |a| + 1) * (c / (2 * (Mp * |a| + 1))) = c / 2 := by field_simp
      linarith
    calc (Mp * η₂ * |db|) * |a| = (Mp * |a| * η₂) * |db| := by ring
      _ ≤ (c / 2) * ‖(da, db)‖ := mul_le_mul hcoeff hnorm_db (abs_nonneg _) (by positivity)
  have h1' : η₁ * |da| ≤ (c / 2) * ‖(da, db)‖ :=
    mul_le_mul_of_nonneg_left hnorm_da (by positivity)
  change ‖M (a + da, b + db) - M (a, b) - L (da, db)‖ ≤ c * ‖(da, db)‖
  rw [hdecomp, Real.norm_eq_abs]
  exact (abs_add_le _ _).trans (by linarith)

/-- **Existence of strong solutions (Theorem 2, part 1)** (`solutions.tex:120`):
for `p ∈ ContinuousDensitySpace` and `u₀ ∈ ClassicalDensitySpace`, the explicit formula `(1.4)`
`strongSolution p u₀` is a strong solution of the Kolmogorov forward equation `(1.3)`. -/
theorem strongSolution_isStrongSolution {p u₀ : ℝ → ℝ}
    (hp : p ∈ ContinuousDensitySpace) (hu₀ : u₀ ∈ ClassicalDensitySpace) :
    IsStrongSolution p u₀ (strongSolution p u₀) := by
  have ⟨hp_cont, _, hp_nn, _⟩ := mem_ContinuousDensitySpace_iff.mp hp
  have ⟨hu₀_cd, _, hu₀_pos, _, _⟩ := mem_ClassicalDensitySpace_iff.mp hu₀
  have hα_cd : ContDiffOn ℝ 1 (renewalDensity p u₀) (Ici 0) := contDiffOn_renewalDensity hp hu₀
  let pExt : ℝ → ℝ := fun x ↦ p (max x 0)
  have hpExt : Continuous pExt :=
    hp_cont.comp_continuous (continuous_id.max continuous_const) (fun x ↦ le_max_right x 0)
  let α := renewalDensity p u₀
  let α' := derivWithin α (Ici 0)
  let αExt : ℝ → ℝ := fun s ↦ if 0 ≤ s then α s else α 0 + α' 0 * s
  let αExt' : ℝ → ℝ := fun s ↦ α' (max s 0)
  have ⟨hαExt_cd, hαExt_d⟩ := contDiff_extend_C1 hα_cd
  have hαExt'_cont : Continuous αExt' :=
    (hα_cd.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).comp_continuous
      (continuous_id.max continuous_const) (fun s ↦ le_max_right s 0)
  let M : ℝ × ℝ → ℝ := fun q ↦ ∫ w in (0 : ℝ)..q.1, pExt w * αExt (q.2 - w)
  let LM : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun q ↦
    (pExt q.1 * αExt (q.2 - q.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (∫ w in (0 : ℝ)..q.1, pExt w * αExt' (q.2 - w)) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hM_fderiv : ∀ q : ℝ × ℝ, HasFDerivAt M (LM q) q :=
    fun ⟨a, b⟩ ↦ hasFDerivAt_convKernel hpExt hαExt_d hαExt'_cont a b
  have hM_cd : ContDiff ℝ 1 M := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun q ↦ (hM_fderiv q).differentiableAt, ?_⟩
    have hL_cont : Continuous LM := by
      have h1 : Continuous (fun q : ℝ × ℝ ↦ pExt q.1 * αExt (q.2 - q.1)) :=
        (hpExt.comp continuous_fst).mul
          (hαExt_cd.continuous.comp (continuous_snd.sub continuous_fst))
      have h2 : Continuous (fun q : ℝ × ℝ ↦ ∫ w in (0 : ℝ)..q.1, pExt w * αExt' (q.2 - w)) :=
        continuous_param_intervalIntegral₂ (F := fun b w ↦ pExt w * αExt' (b - w))
          ((hpExt.comp continuous_snd).mul
            (hαExt'_cont.comp (continuous_fst.sub continuous_snd)))
      exact (h1.smul continuous_const).add (h2.smul continuous_const)
    exact hL_cont.congr fun q ↦ (hM_fderiv q).fderiv.symm
  have hrepr : ∀ x ≥ 0, ∀ τ ≥ 0,
      strongSolution p u₀ x τ = u₀ (x + τ) + M (x + τ, x + τ) - M (x, x + τ) := by
    intro x hx τ hτ
    rw [strongSolution_def]
    change u₀ (x + τ) + ∫ s in (0 : ℝ)..τ, p (x + τ - s) * α s = _
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun w ↦ p w * α (x + τ - w)) (x + τ) (a := 0) (b := τ)
    simp only [sub_zero, add_sub_cancel_right, sub_sub_cancel] at hsub
    rw [hsub]
    have hM_eq : M (x + τ, x + τ) - M (x, x + τ) =
        ∫ w in x..(x + τ), p w * α (x + τ - w) := by
      dsimp only [M]
      have hint : ∀ a b, IntervalIntegrable (fun w ↦ pExt w * αExt (x + τ - w)) volume a b :=
        fun a b ↦ (hpExt.mul (hαExt_cd.continuous.comp
          (continuous_const.sub continuous_id))).intervalIntegrable a b
      have hadd := intervalIntegral.integral_add_adjacent_intervals (hint 0 x) (hint x (x + τ))
      have hdiff : (∫ w in (0 : ℝ)..(x + τ), pExt w * αExt (x + τ - w)) -
          (∫ w in (0 : ℝ)..x, pExt w * αExt (x + τ - w)) =
          ∫ w in x..(x + τ), pExt w * αExt (x + τ - w) := by linarith
      rw [hdiff]
      refine intervalIntegral.integral_congr fun w hw ↦ ?_
      rw [uIcc_of_le (by linarith)] at hw
      simp [pExt, αExt, max_eq_left (hx.trans hw.1), sub_nonneg.mpr hw.2]
    linarith
  have hu_cd : ContDiffOn ℝ 1 (Function.uncurry (strongSolution p u₀)) (Ici 0 ×ˢ Ici 0) := by
    have hadd_cd : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ u₀ (q.1 + q.2)) (Ici 0 ×ˢ Ici 0) :=
      hu₀_cd.comp (contDiff_fst.add contDiff_snd).contDiffOn fun q hq ↦ add_nonneg hq.1 hq.2
    have hM1_cd : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ M (q.1 + q.2, q.1 + q.2)) (Ici 0 ×ˢ Ici 0) :=
      hM_cd.contDiffOn.comp ((contDiff_fst.add contDiff_snd).prodMk
        (contDiff_fst.add contDiff_snd)).contDiffOn (mapsTo_univ _ _)
    have hM2_cd : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ M (q.1, q.1 + q.2)) (Ici 0 ×ˢ Ici 0) :=
      hM_cd.contDiffOn.comp (contDiff_fst.prodMk (contDiff_fst.add contDiff_snd)).contDiffOn
        (mapsTo_univ _ _)
    exact ((hadd_cd.add hM1_cd).sub hM2_cd).congr fun ⟨x, τ⟩ hq ↦ hrepr x hq.1 τ hq.2
  rw [isStrongSolution_iff]
  refine ⟨hu₀, hu_cd, ?_, ?_, ?_⟩
  · intro x hx τ hτ
    rw [strongSolution_def]
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..τ, p (x + τ - s) * α s :=
      intervalIntegral.integral_nonneg hτ fun s hs ↦
        mul_nonneg (hp_nn _ (by linarith [hs.2]))
          (renewalDensity_nonneg (fun y hy ↦ (hu₀_pos y hy).le) s)
    linarith [hu₀_pos (x + τ) (add_nonneg hx hτ)]
  · intro x _
    exact strongSolution_zero_right p u₀ x
  · intro x hx τ hτ
    let u₀' := derivWithin u₀ (Ici 0) (x + τ)
    have hu₀_d : HasDerivWithinAt u₀ u₀' (Ici 0) (x + τ) :=
      (hu₀_cd.differentiableOn one_ne_zero (x + τ) (add_nonneg hx hτ)).hasDerivWithinAt
    have hdx_u₀ : HasDerivWithinAt (fun x' ↦ u₀ (x' + τ)) u₀' (Ici 0) x := by
      have h1 : HasDerivWithinAt (fun x' ↦ x' + τ) 1 (Ici 0) x :=
        ((hasDerivAt_id x).add_const τ).hasDerivWithinAt
      have h := hu₀_d.comp x h1 fun x' hx' ↦ add_nonneg hx' hτ
      rw [mul_one] at h
      exact h
    have hdτ_u₀ : HasDerivWithinAt (fun τ' ↦ u₀ (x + τ')) u₀' (Ici 0) τ := by
      have h1 : HasDerivWithinAt (fun τ' ↦ x + τ') 1 (Ici 0) τ :=
        ((hasDerivAt_id τ).const_add x).hasDerivWithinAt
      have h := hu₀_d.comp τ h1 fun τ' hτ' ↦ add_nonneg hx hτ'
      rw [mul_one] at h
      exact h
    have hdx_M1 : HasDerivWithinAt (fun x' ↦ M (x' + τ, x' + τ)) (LM (x + τ, x + τ) (1, 1))
        (Ici 0) x := by
      have h2 : HasDerivAt (fun x' : ℝ ↦ (x' + τ, x' + τ)) (1, 1) x :=
        ((hasDerivAt_id x).add_const τ).prodMk ((hasDerivAt_id x).add_const τ)
      exact ((hM_fderiv (x + τ, x + τ)).comp_hasDerivAt x h2).hasDerivWithinAt
    have hdτ_M1 : HasDerivWithinAt (fun τ' ↦ M (x + τ', x + τ')) (LM (x + τ, x + τ) (1, 1))
        (Ici 0) τ := by
      have h2 : HasDerivAt (fun τ' : ℝ ↦ (x + τ', x + τ')) (1, 1) τ :=
        ((hasDerivAt_id τ).const_add x).prodMk ((hasDerivAt_id τ).const_add x)
      exact ((hM_fderiv (x + τ, x + τ)).comp_hasDerivAt τ h2).hasDerivWithinAt
    have hdx_M2 : HasDerivWithinAt (fun x' ↦ M (x', x' + τ)) (LM (x, x + τ) (1, 1)) (Ici 0) x := by
      have h2 : HasDerivAt (fun x' : ℝ ↦ (x', x' + τ)) (1, 1) x :=
        (hasDerivAt_id x).prodMk ((hasDerivAt_id x).add_const τ)
      exact ((hM_fderiv (x, x + τ)).comp_hasDerivAt x h2).hasDerivWithinAt
    have hdτ_M2 : HasDerivWithinAt (fun τ' ↦ M (x, x + τ')) (LM (x, x + τ) (0, 1)) (Ici 0) τ := by
      have h2 : HasDerivAt (fun τ' : ℝ ↦ (x, x + τ')) (0, 1) τ :=
        (hasDerivAt_const τ x).prodMk ((hasDerivAt_id τ).const_add x)
      exact ((hM_fderiv (x, x + τ)).comp_hasDerivAt τ h2).hasDerivWithinAt
    have hpx : partialX (strongSolution p u₀) x τ =
        u₀' + LM (x + τ, x + τ) (1, 1) - LM (x, x + τ) (1, 1) := by
      have h1 := ((hdx_u₀.add hdx_M1).sub hdx_M2).congr (fun x' hx' ↦ hrepr x' hx' τ hτ)
        (hrepr x hx τ hτ)
      rw [partialX_def]
      exact h1.derivWithin (uniqueDiffOn_Ici 0 x hx)
    have hpτ : partialTau (strongSolution p u₀) x τ =
        u₀' + LM (x + τ, x + τ) (1, 1) - LM (x, x + τ) (0, 1) := by
      have h1 := ((hdτ_u₀.add hdτ_M1).sub hdτ_M2).congr (fun τ' hτ' ↦ hrepr x hx τ' hτ')
        (hrepr x hx τ hτ)
      rw [partialTau_def]
      exact h1.derivWithin (uniqueDiffOn_Ici 0 τ hτ)
    have hu0_eq : strongSolution p u₀ 0 τ = α τ := by
      rw [strongSolution_def, zero_add]
      exact (renewalDensity_eq_add_integral hp hu₀_cd.continuousOn hτ).symm
    have hLM_eval : ∀ q a b, LM q (a, b) =
        (pExt q.1 * αExt (q.2 - q.1)) * a +
        (∫ w in (0 : ℝ)..q.1, pExt w * αExt' (q.2 - w)) * b := fun q a b ↦ by
      simp [LM]
    rw [hpτ, hpx, hu0_eq, hLM_eval, hLM_eval, hLM_eval]
    simp only [pExt, αExt, max_eq_left hx, add_sub_cancel_left, hτ, ↓reduceIte]
    ring

/-- **Invariance of `𝒞` along strong solutions (Theorem 2, part 2)** (`solutions.tex:118-120`):
for `p ∈ ContinuousDensitySpace`, `u₀ ∈ ClassicalDensitySpace`, and `τ ≥ 0`,
`x ↦ strongSolution p u₀ x τ` belongs to `ClassicalDensitySpace`. -/
theorem strongSolution_mem_classicalDensitySpace {p u₀ : ℝ → ℝ}
    (hp : p ∈ ContinuousDensitySpace) (hu₀ : u₀ ∈ ClassicalDensitySpace) {τ : ℝ} (hτ : 0 ≤ τ) :
    (fun x ↦ strongSolution p u₀ x τ) ∈ ClassicalDensitySpace := by
  have ⟨hp_cont, hp_int, hp_nn, hp_one⟩ := mem_ContinuousDensitySpace_iff.mp hp
  have ⟨hu₀_cd, hu₀_int, hu₀_pos, hu₀_one, hu₀_lim⟩ := mem_ClassicalDensitySpace_iff.mp hu₀
  have hu_str := strongSolution_isStrongSolution hp hu₀
  have ⟨_, hu_cd, _, _, _⟩ := isStrongSolution_iff.mp hu_str
  let α := renewalDensity p u₀
  have hα_cont : ContinuousOn α (Ici 0) := continuousOn_renewalDensity hp hu₀_cd.continuousOn
  have hα_nn : ∀ s, 0 ≤ α s := renewalDensity_nonneg (fun y hy ↦ (hu₀_pos y hy).le)
  have hcd_x : ContDiffOn ℝ 1 (fun x ↦ strongSolution p u₀ x τ) (Ici 0) :=
    hu_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun x hx ↦ ⟨hx, hτ⟩
  have hpos_x : ∀ x ≥ 0, 0 < strongSolution p u₀ x τ := by
    intro x hx
    rw [strongSolution_def]
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..τ, p (x + τ - s) * α s :=
      intervalIntegral.integral_nonneg hτ fun s hs ↦
        mul_nonneg (hp_nn _ (by linarith [hs.2])) (hα_nn s)
    linarith [hu₀_pos (x + τ) (add_nonneg hx hτ)]
  -- Compute ∫⁻_{Ici 0} ofReal (strongSolution p u₀ x τ) = 1 via Tonelli + triangle swap
  let pExt : ℝ → ℝ := fun y ↦ p (max y 0)
  have hpExt_cont : Continuous pExt :=
    hp_cont.comp_continuous (continuous_id.max continuous_const) (fun y ↦ le_max_right y 0)
  have hlint_one : ∫⁻ x in Ici (0 : ℝ), ENNReal.ofReal (strongSolution p u₀ x τ) = 1 := by
    have hsplit_u : ∀ x ∈ Ici (0 : ℝ),
        ENNReal.ofReal (strongSolution p u₀ x τ) =
          ENNReal.ofReal (u₀ (x + τ)) +
            ∫⁻ s in Icc (0 : ℝ) τ, ENNReal.ofReal (p (x + τ - s) * α s) := by
      intro x hx
      have hx0 : 0 ≤ x := hx
      rw [strongSolution_def, ENNReal.ofReal_add (hu₀_pos _ (add_nonneg hx0 hτ)).le
        (intervalIntegral.integral_nonneg hτ fun s hs ↦
          mul_nonneg (hp_nn _ (by linarith [hx0, hs.2])) (hα_nn s))]
      congr 1
      have hint_s : IntegrableOn (fun s ↦ p (x + τ - s) * α s) (Icc 0 τ) volume :=
        ((hp_cont.comp (continuous_const.sub continuous_id).continuousOn
          fun s hs ↦ by change 0 ≤ x + τ - s; linarith [hx0, hs.2]).mul
          (hα_cont.mono fun s (hs : s ∈ Icc 0 τ) ↦ hs.1)).integrableOn_Icc
      rw [intervalIntegral.integral_of_le hτ, ← integral_Icc_eq_integral_Ioc,
        ofReal_integral_eq_lintegral_ofReal hint_s
          (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦
            mul_nonneg (hp_nn _ (by linarith [hx0, hs.2])) (hα_nn s))]
    rw [setLIntegral_congr_fun measurableSet_Ici hsplit_u, lintegral_add_left']
    · have hterm1 : ∫⁻ x in Ici (0 : ℝ), ENNReal.ofReal (u₀ (x + τ)) =
          ENNReal.ofReal (1 - ∫ y in (0 : ℝ)..τ, u₀ y) := by
        have hshift : ∫⁻ x in Ici (0 : ℝ), ENNReal.ofReal (u₀ (x + τ)) =
            ∫⁻ y in Ici τ, ENNReal.ofReal (u₀ y) := by
          rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ici,
            ← lintegral_add_right_eq_self (μ := volume)
              (fun y : ℝ ↦ (Ici τ).indicator (fun y ↦ ENNReal.ofReal (u₀ y)) y) τ]
          congr 1; ext x
          by_cases hx : 0 ≤ x
          · simp [hx, show τ ≤ x + τ by linarith]
          · simp [hx, show ¬ τ ≤ x + τ by linarith]
        have hu₀_int_Ici : IntegrableOn u₀ (Ici τ) volume :=
          hu₀_int.mono_set (Ici_subset_Ici.mpr hτ)
        rw [hshift, ← ofReal_integral_eq_lintegral_ofReal hu₀_int_Ici
          (ae_restrict_of_forall_mem measurableSet_Ici fun y hy ↦ (hu₀_pos y (hτ.trans hy)).le)]
        congr 1
        have hsplit := integral_Icc_add_integral_Ici hτ hu₀_int
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hτ] at hsplit
        linarith
      have hterm2 : (∫⁻ x in Ici (0 : ℝ), ∫⁻ s in Icc (0 : ℝ) τ,
            ENNReal.ofReal (p (x + τ - s) * α s)) =
          ENNReal.ofReal (∫ s in (0 : ℝ)..τ, α s * (1 - ∫ y in (0 : ℝ)..(τ - s), p y)) := by
        have hswap : (∫⁻ x in Ici (0 : ℝ), ∫⁻ s in Icc (0 : ℝ) τ,
              ENNReal.ofReal (p (x + τ - s) * α s)) =
            ∫⁻ s in Icc (0 : ℝ) τ, ∫⁻ x in Ici (0 : ℝ), ENNReal.ofReal (p (x + τ - s) * α s) := by
          have hrew : (∫⁻ x in Ici (0 : ℝ), ∫⁻ s in Icc (0 : ℝ) τ,
                ENNReal.ofReal (p (x + τ - s) * α s)) =
              ∫⁻ x in Ici (0 : ℝ), ∫⁻ s in Icc (0 : ℝ) τ,
                ENNReal.ofReal (pExt (x + τ - s) * α s) := by
            refine setLIntegral_congr_fun measurableSet_Ici fun x hx ↦
              setLIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
            have hx0 : 0 ≤ x := hx
            simp [pExt, max_eq_left (by linarith [hx0, hs.2] : 0 ≤ x + τ - s)]
          rw [hrew, lintegral_lintegral_swap]
          · refine setLIntegral_congr_fun measurableSet_Icc fun s hs ↦
              setLIntegral_congr_fun measurableSet_Ici fun x hx ↦ ?_
            have hx0 : 0 ≤ x := hx
            simp [pExt, max_eq_left (by linarith [hx0, hs.2] : 0 ≤ x + τ - s)]
          · refine (ENNReal.measurable_ofReal.comp
              ((hpExt_cont.measurable.comp ((measurable_fst.add_const τ).sub measurable_snd)).mul
                ?_) ).aemeasurable
            have hα_meas : Measurable α := by
              have hcont := continuous_renewalConv_renewalMeasure hp
                (continuous_coe_comp hu₀_cd.continuousOn)
              have heq : α = fun s ↦ if 0 ≤ s then
                  renewalConv (fun r : ℝ≥0 ↦ u₀ r) (densityMeasure p).renewalMeasure s.toNNReal
                else 0 := funext fun s ↦ renewalDensity_def p u₀ s
              rw [heq]
              exact Measurable.ite measurableSet_Ici
                (hcont.measurable.comp measurable_real_toNNReal) measurable_const
            exact hα_meas.comp measurable_snd
        rw [hswap]
        have hinner : ∀ s ∈ Icc (0 : ℝ) τ,
            (∫⁻ x in Ici (0 : ℝ), ENNReal.ofReal (p (x + τ - s) * α s)) =
              ENNReal.ofReal (α s * (1 - ∫ y in (0 : ℝ)..(τ - s), p y)) := by
          intro s hs
          have hshift : ∫⁻ x in Ici (0 : ℝ), ENNReal.ofReal (p (x + τ - s) * α s) =
              ∫⁻ y in Ici (τ - s), ENNReal.ofReal (p y * α s) := by
            rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ici,
              ← lintegral_add_right_eq_self (μ := volume)
                (fun y : ℝ ↦ (Ici (τ - s)).indicator (fun y ↦ ENNReal.ofReal (p y * α s)) y)
                (τ - s)]
            congr 1; ext x
            have h1 : x + (τ - s) = x + τ - s := by ring
            by_cases hx : 0 ≤ x
            · simp [hx, h1, show τ - s ≤ x + τ - s by linarith]
            · simp [hx, h1, show ¬ τ - s ≤ x + τ - s by linarith]
          have hp_int_sub : IntegrableOn (fun y ↦ p y * α s) (Ici (τ - s)) volume :=
            (hp_int.mono_set (Ici_subset_Ici.mpr (sub_nonneg.mpr hs.2))).mul_const (α s)
          rw [hshift, ← ofReal_integral_eq_lintegral_ofReal hp_int_sub
            (ae_restrict_of_forall_mem measurableSet_Ici fun y hy ↦
              mul_nonneg (hp_nn y ((sub_nonneg.mpr hs.2).trans hy)) (hα_nn s)),
            integral_mul_const]
          congr 1
          have hsplit := integral_Icc_add_integral_Ici (sub_nonneg.mpr hs.2) hp_int
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (sub_nonneg.mpr hs.2)]
            at hsplit
          have htail : ∫ y in Ici (τ - s), p y = 1 - ∫ y in (0 : ℝ)..(τ - s), p y := by linarith
          rw [htail]; ring
        rw [setLIntegral_congr_fun measurableSet_Icc hinner]
        have hcont_outer : ContinuousOn (fun s ↦ α s * (1 - ∫ y in (0 : ℝ)..(τ - s), p y))
            (Icc 0 τ) := by
          refine (hα_cont.mono fun s (hs : s ∈ Icc 0 τ) ↦ hs.1).mul (continuousOn_const.sub ?_)
          have hcont_p : Continuous (fun s : ℝ ↦ ∫ y in (0 : ℝ)..(τ - s), pExt y) :=
            (continuous_param_intervalIntegral (F := fun _ y ↦ pExt y)
              (hpExt_cont.comp continuous_snd)).comp (continuous_const.sub continuous_id)
          refine hcont_p.continuousOn.congr fun s hs ↦ ?_
          refine intervalIntegral.integral_congr fun y hy ↦ ?_
          rw [uIcc_of_le (sub_nonneg.mpr hs.2)] at hy
          simp [pExt, max_eq_left hy.1]
        rw [← ofReal_integral_eq_lintegral_ofReal hcont_outer.integrableOn_Icc
          (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
            have hle : ∫ y in (0 : ℝ)..(τ - s), p y ≤ 1 := by
              have hsplit := integral_Icc_add_integral_Ici (sub_nonneg.mpr hs.2) hp_int
              rw [integral_Icc_eq_integral_Ioc,
                ← intervalIntegral.integral_of_le (sub_nonneg.mpr hs.2)] at hsplit
              have hnn : 0 ≤ ∫ y in Ici (τ - s), p y :=
                setIntegral_nonneg measurableSet_Ici fun y hy ↦
                  hp_nn y ((sub_nonneg.mpr hs.2).trans hy)
              linarith
            exact mul_nonneg (hα_nn s) (sub_nonneg.mpr hle)),
          intervalIntegral.integral_of_le hτ, ← integral_Icc_eq_integral_Ioc]
      have hswap_tri : (∫ s in (0 : ℝ)..τ, α s * ∫ y in (0 : ℝ)..(τ - s), p y) =
          (∫ r in (0 : ℝ)..τ, α r) - ∫ r in (0 : ℝ)..τ, u₀ r := by
        have h1 : (∫ s in (0 : ℝ)..τ, α s * ∫ y in (0 : ℝ)..(τ - s), p y) =
            ∫ s in (0 : ℝ)..τ, ∫ r in s..τ, p (r - s) * α s := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le hτ] at hs
          rw [← intervalIntegral.integral_const_mul]
          have hsub := intervalIntegral.integral_comp_sub_right
            (fun y ↦ α s * p y) s (a := s) (b := τ)
          rw [sub_self] at hsub
          rw [← hsub]
          refine intervalIntegral.integral_congr fun r _ ↦ by ring
        have hF_cont : ContinuousOn (Function.uncurry fun r s ↦ pExt (r - s) * α s)
            (Icc 0 τ ×ˢ Icc 0 τ) :=
          (hpExt_cont.comp (continuous_fst.sub continuous_snd)).continuousOn.mul
            (hα_cont.comp continuous_snd.continuousOn fun q hq ↦ hq.2.1)
        have h2 : (∫ s in (0 : ℝ)..τ, ∫ r in s..τ, p (r - s) * α s) =
            ∫ r in (0 : ℝ)..τ, ∫ s in (0 : ℝ)..r, p (r - s) * α s := by
          have hcongr1 : (∫ s in (0 : ℝ)..τ, ∫ r in s..τ, p (r - s) * α s) =
              ∫ s in (0 : ℝ)..τ, ∫ r in s..τ, pExt (r - s) * α s := by
            refine intervalIntegral.integral_congr fun s hs ↦
              intervalIntegral.integral_congr fun r hr ↦ ?_
            rw [uIcc_of_le hτ] at hs; rw [uIcc_of_le hs.2] at hr
            simp [pExt, max_eq_left (sub_nonneg.mpr hr.1)]
          have hcongr2 : (∫ r in (0 : ℝ)..τ, ∫ s in (0 : ℝ)..r, p (r - s) * α s) =
              ∫ r in (0 : ℝ)..τ, ∫ s in (0 : ℝ)..r, pExt (r - s) * α s := by
            refine intervalIntegral.integral_congr fun r hr ↦
              intervalIntegral.integral_congr fun s hs ↦ ?_
            rw [uIcc_of_le hτ] at hr; rw [uIcc_of_le hr.1] at hs
            simp [pExt, max_eq_left (sub_nonneg.mpr hs.2)]
          rw [hcongr1, hcongr2, triangle_integral_swap hτ hF_cont]
        rw [h1, h2]
        have h3 : (∫ r in (0 : ℝ)..τ, ∫ s in (0 : ℝ)..r, p (r - s) * α s) =
            ∫ r in (0 : ℝ)..τ, (α r - u₀ r) := by
          refine intervalIntegral.integral_congr fun r hr ↦ ?_
          rw [uIcc_of_le hτ] at hr
          linarith [renewalDensity_eq_add_integral hp hu₀_cd.continuousOn hr.1]
        rw [h3, intervalIntegral.integral_sub
          ((hα_cont.mono fun r hr ↦ by rw [uIcc_of_le hτ] at hr; exact hr.1).intervalIntegrable)
          ((hu₀_cd.continuousOn.mono fun r hr ↦ by
            rw [uIcc_of_le hτ] at hr; exact hr.1).intervalIntegrable)]
      have hterm2_val : (∫ s in (0 : ℝ)..τ, α s * (1 - ∫ y in (0 : ℝ)..(τ - s), p y)) =
          ∫ r in (0 : ℝ)..τ, u₀ r := by
        have hrew : (fun s ↦ α s * (1 - ∫ y in (0 : ℝ)..(τ - s), p y)) =
            fun s ↦ α s - α s * ∫ y in (0 : ℝ)..(τ - s), p y := by ext s; ring
        have hint_a : IntervalIntegrable α volume 0 τ :=
          (hα_cont.mono fun s hs ↦ by rw [uIcc_of_le hτ] at hs; exact hs.1).intervalIntegrable
        have hint_b :
            IntervalIntegrable (fun s ↦ α s * ∫ y in (0 : ℝ)..(τ - s), p y) volume 0 τ := by
          have hcont_p : Continuous (fun s : ℝ ↦ ∫ y in (0 : ℝ)..(τ - s), pExt y) :=
            (continuous_param_intervalIntegral (F := fun _ y ↦ pExt y)
              (hpExt_cont.comp continuous_snd)).comp (continuous_const.sub continuous_id)
          refine ((hα_cont.mono fun s hs ↦ by rw [uIcc_of_le hτ] at hs; exact hs.1).mul
            (hcont_p.continuousOn.congr fun s hs ↦ by
              rw [uIcc_of_le hτ] at hs
              refine intervalIntegral.integral_congr fun y hy ↦ ?_
              rw [uIcc_of_le (sub_nonneg.mpr hs.2)] at hy
              simp [pExt, max_eq_left hy.1])).intervalIntegrable
        rw [hrew, intervalIntegral.integral_sub hint_a hint_b, hswap_tri]; ring
      rw [hterm1, hterm2, hterm2_val, ← ENNReal.ofReal_add]
      · simp
      · have hsplit := integral_Icc_add_integral_Ici hτ hu₀_int
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hτ] at hsplit
        have hnn : 0 ≤ ∫ y in Ici τ, u₀ y :=
          setIntegral_nonneg measurableSet_Ici fun y hy ↦ (hu₀_pos y (hτ.trans hy)).le
        linarith
      · exact intervalIntegral.integral_nonneg hτ fun r hr ↦ (hu₀_pos r hr.1).le
    · exact ENNReal.measurable_ofReal.comp_aemeasurable
        ((hu₀_cd.continuousOn.comp (continuous_id.add continuous_const).continuousOn
          fun x hx ↦ add_nonneg hx hτ).aemeasurable measurableSet_Ici)
  have hint_x : IntegrableOn (fun x ↦ strongSolution p u₀ x τ) (Ici 0) volume := by
    refine ⟨hcd_x.continuousOn.aestronglyMeasurable measurableSet_Ici, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ x in Ici (0 : ℝ), ‖strongSolution p u₀ x τ‖ₑ) =
        ∫⁻ x in Ici (0 : ℝ), ENNReal.ofReal (strongSolution p u₀ x τ) := by
      refine setLIntegral_congr_fun measurableSet_Ici fun x hx ↦ ?_
      rw [Real.eNorm_eq_ofReal (hpos_x x hx).le]
    rw [heq, hlint_one]
    exact ENNReal.one_lt_top
  have hone_x : ∫ x in Ici (0 : ℝ), strongSolution p u₀ x τ = 1 := by
    have hnn_ae : 0 ≤ᵐ[volume.restrict (Ici (0 : ℝ))] fun x ↦ strongSolution p u₀ x τ :=
      ae_restrict_of_forall_mem measurableSet_Ici fun x hx ↦ (hpos_x x hx).le
    have hof := ofReal_integral_eq_lintegral_ofReal hint_x hnn_ae
    rw [hlint_one, ← ENNReal.ofReal_one] at hof
    exact (ENNReal.ofReal_eq_ofReal_iff
      (setIntegral_nonneg measurableSet_Ici fun x hx ↦ (hpos_x x hx).le) zero_le_one).mp hof
  have hlim_x : Tendsto (fun x ↦ strongSolution p u₀ x τ) atTop (𝓝 0) := by
    obtain ⟨Mα, hMα⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hα_cont.mono (fun s (hs : s ∈ Icc 0 τ) ↦ hs.1))
    have hMα0 : 0 ≤ Mα := (norm_nonneg (α 0)).trans (hMα 0 ⟨le_rfl, hτ⟩)
    have htail : Tendsto (fun x : ℝ ↦ ∫ w in Ici x, p w) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ ∫ w in Ici (0 : ℝ), (Ici x).indicator p w) atTop (𝓝 0) := by
        have hdom := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ici 0))
          (F := fun x w ↦ (Ici x).indicator p w) (f := fun _ ↦ (0 : ℝ)) (bound := p)
          (Eventually.of_forall fun x ↦
            (hp_int.aestronglyMeasurable).indicator measurableSet_Ici)
          (Eventually.of_forall fun x ↦ ae_restrict_of_forall_mem measurableSet_Ici fun w hw ↦ by
            by_cases hwx : x ≤ w
            · simp [hwx, Real.norm_eq_abs, abs_of_nonneg (hp_nn w hw)]
            · simp [hwx, hp_nn w hw])
          hp_int
          (ae_of_all _ fun w ↦ tendsto_const_nhds.congr' (by
            filter_upwards [eventually_gt_atTop w] with x hx
            simp [not_le.mpr hx]))
        simpa using hdom
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      rw [setIntegral_indicator measurableSet_Ici, inter_eq_right.mpr (Ici_subset_Ici.mpr hx)]
    have hconv_lim : Tendsto (fun x ↦ ∫ s in (0 : ℝ)..τ, p (x + τ - s) * α s) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ (by simpa using htail.const_mul Mα)
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
        exact intervalIntegral.integral_nonneg hτ fun s hs ↦
          mul_nonneg (hp_nn _ (by linarith [hs.2])) (hα_nn s)
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
        have hle1 : (∫ s in (0 : ℝ)..τ, p (x + τ - s) * α s) ≤
            ∫ s in (0 : ℝ)..τ, Mα * p (x + τ - s) := by
          refine intervalIntegral.integral_mono_on hτ ?_ ?_ fun s hs ↦ ?_
          · exact ((hp_cont.comp (continuous_const.sub continuous_id).continuousOn
              fun s hs ↦ by rw [uIcc_of_le hτ] at hs; change 0 ≤ x + τ - s; linarith [hs.2]).mul
              (hα_cont.mono fun s hs ↦ by rw [uIcc_of_le hτ] at hs; exact hs.1)).intervalIntegrable
          · exact (continuousOn_const.mul
              (hp_cont.comp (continuous_const.sub continuous_id).continuousOn
                fun s hs ↦ by
                  rw [uIcc_of_le hτ] at hs; change 0 ≤ x + τ - s
                  linarith [hs.2])).intervalIntegrable
          · have hα_bd : α s ≤ Mα := by
              have := hMα s hs; rw [Real.norm_eq_abs, abs_of_nonneg (hα_nn s)] at this; exact this
            have := mul_le_mul_of_nonneg_left hα_bd (hp_nn (x + τ - s) (by linarith [hs.2]))
            linarith
        have hsub := intervalIntegral.integral_comp_sub_left p (x + τ) (a := 0) (b := τ)
        simp only [sub_zero, add_sub_cancel_right] at hsub
        rw [intervalIntegral.integral_const_mul, hsub,
          intervalIntegral.integral_of_le (show x ≤ x + τ by linarith)] at hle1
        have hle2 : (∫ w in Ioc x (x + τ), p w) ≤ ∫ w in Ici x, p w :=
          setIntegral_mono_set (hp_int.mono_set (Ici_subset_Ici.mpr hx))
            (ae_restrict_of_forall_mem measurableSet_Ici fun w hw ↦ hp_nn w (hx.trans hw))
            (Eventually.of_forall fun w hw ↦ hw.1.le)
        exact hle1.trans (mul_le_mul_of_nonneg_left hle2 hMα0)
    have hu₀_shift : Tendsto (fun x ↦ u₀ (x + τ)) atTop (𝓝 0) :=
      hu₀_lim.comp (tendsto_id.atTop_add tendsto_const_nhds)
    simpa [strongSolution_def] using hu₀_shift.add hconv_lim
  exact mem_ClassicalDensitySpace_iff.mpr ⟨hcd_x, hint_x, hpos_x, hone_x, hlim_x⟩

/-- **Theorem 2** (`solutions.tex:120`):
Let `p ∈ C(ℝ⁺)` be a continuous probability density (`p ∈ ContinuousDensitySpace`) and
`u₀ ∈ 𝒞` (`u₀ ∈ ClassicalDensitySpace`). Then there exists a strong solution `u` of the
Kolmogorov forward equation `(1.3)` with `u(x, 0) = u₀(x)`, it is unique on `ℝ⁺ × ℝ⁺` and given
explicitly by `(1.4)` (`strongSolution p u₀`), and `u(·, τ) ∈ 𝒞` for every `τ > 0`. -/
theorem existsUnique_strongSolution {p u₀ : ℝ → ℝ}
    (hp : p ∈ ContinuousDensitySpace) (hu₀ : u₀ ∈ ClassicalDensitySpace) :
    ∃ u : ℝ → ℝ → ℝ,
      IsStrongSolution p u₀ u ∧
      (∀ v : ℝ → ℝ → ℝ, IsStrongSolution p u₀ v → ∀ x ≥ 0, ∀ τ ≥ 0, v x τ = u x τ) ∧
      (∀ x ≥ 0, ∀ τ ≥ 0, u x τ = strongSolution p u₀ x τ) ∧
      (∀ τ > 0, (fun x ↦ u x τ) ∈ ClassicalDensitySpace) :=
  ⟨strongSolution p u₀, strongSolution_isStrongSolution hp hu₀,
    fun _ hv _ hx _ hτ ↦ isStrongSolution_eq_strongSolution hp hv hx hτ,
    fun _ _ _ _ ↦ rfl,
    fun _ hτ ↦ strongSolution_mem_classicalDensitySpace hp hu₀ hτ.le⟩

end Papers.arxiv_1807_01819
