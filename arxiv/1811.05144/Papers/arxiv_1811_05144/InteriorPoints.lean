module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Duong Thi Kim Huyen, Jen-Chih Yao, and Nguyen Dong Yen, "Sensitivity Analysis of a Stationary Point
Set Map under Total Perturbations. Part 1: Lipschitzian Stability", arXiv:1811.05144 (v2),
https://arxiv.org/abs/1811.05144 (DOI: 10.1007/s10957-018-1294-5). Original paper copyright (c)
2018 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1811_05144.CoderivativeCalculus

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Stationary Point Set Map at Interior Points (`arXiv:1811.05144v2`, Section 3)

Complete Lipschitzian stability characterization of the stationary point set map `S(w)` and the
extended stationary point set map `S̃(w, z)` at interior points `F(x̄, w̄) < 0`:

- Local reduction of `S(w)` to the unconstrained stationarity equation `∇_x f₀(x, w) = 0`
  (eq. (14)).
- Exact collapse `Ω₂(v₁') = {0}`, `D̂^* M(p | 0)(v₁') = D^* M(p | 0)(v₁') = {0}`
  (Remark 3.1, eq. (16)), and equivalence `(C0) ↔ (C1) ↔ InteriorCQ`.
- **Theorem 3.1**: necessary condition (`(a)`), sufficient condition (`(b)`), and
  necessary-and-sufficient equivalence under `InteriorCQ` (`(c)`).
- **Remark 3.3**: exact equivalence of the Aubin property for the extended stationary point set
  map `extendedStationarySet f₀ F` at `((w̄, 0), x̄)` with `ker ∇²_{xx} f₀(x̄, w̄) = {0}`.

## Source correspondence

Anchored to `Huyen_Yao_Yen_P1_181113.tex` (`arXiv:1811.05144v2`, Section 3): eq. (14), Remark 3.1
(eq. (16)), Theorem 3.1, and Remark 3.3.
-/

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace

namespace Papers.arxiv_1811_05144

section InteriorPoints

variable {X W : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

private lemma innerLimitingNormalCone_eq_singleton_zero_of_mem_nhds
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {S : Set H} {x : H} (hS : S ∈ 𝓝 x) :
    VariationalAnalysis.innerLimitingNormalCone S x = {0} := by
  ext v
  rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq, mem_singleton_iff]
  constructor
  · rintro ⟨u, w, _, hu, hw, hmem⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (interior_mem_nhds.2 hS))
    have hw0 : ∀ n ≥ N, w n = 0 := by
      intro n hn
      have hun_nhds : S ∈ 𝓝 (u n) :=
        Filter.mem_of_superset (isOpen_interior.mem_nhds (hN n hn)) interior_subset
      have hfn := hmem n
      rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff,
        VariationalAnalysis.mem_frechetNormalCone_iff, nhdsWithin_eq_nhds.2 hun_nhds] at hfn
      by_contra hne
      have hpos : 0 < ‖w n‖ := norm_pos_iff.2 hne
      have hev := hfn.2 (‖w n‖ / 2) (half_pos hpos)
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hev
      let y : H := u n + (r / (2 * ‖w n‖)) • w n
      have hcancel : r / (2 * ‖w n‖) * ‖w n‖ = r / 2 := by field_simp [hpos.ne']
      have hy_dist : dist y (u n) < r := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
          hcancel]
        exact half_lt_self hr
      have hy_ineq : ((innerSL ℝ) (w n)) (y - u n) ≤ (‖w n‖ / 2) * ‖y - u n‖ := hball hy_dist
      rw [add_sub_cancel_left, innerSL_apply_apply, inner_smul_right, real_inner_self_eq_norm_sq,
        norm_smul, Real.norm_of_nonneg (by positivity)] at hy_ineq
      have hsq_eq : r / (2 * ‖w n‖) * ‖w n‖ ^ 2 = (r / 2) * ‖w n‖ := by field_simp [hpos.ne']
      rw [hsq_eq, hcancel] at hy_ineq
      nlinarith [half_pos hr, hpos]
    have hw_lim : Tendsto (fun n ↦ w (n + N)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr'
        (Eventually.of_forall fun n ↦ (hw0 (n + N) (Nat.le_add_left N n)).symm)
    exact tendsto_nhds_unique (hw.comp (tendsto_add_atTop_nat N)) hw_lim
  · rintro rfl
    exact ⟨fun _ ↦ x, fun _ ↦ 0, fun _ ↦ mem_of_mem_nhds hS, tendsto_const_nhds,
      tendsto_const_nhds, fun _ ↦ by
        simpa [VariationalAnalysis.mem_innerFrechetNormalCone_iff] using
          VariationalAnalysis.zero_mem_frechetNormalCone_iff.2 (mem_of_mem_nhds hS)⟩

omit [FiniteDimensional ℝ W] in
/-- At an interior point `F(x, w) < 0` with `F` continuous at `(x, w)`, `N_{C(w)}(x) = {0}`. -/
theorem innerLimitingNormalCone_constraintSet_eq_singleton_zero_of_lt
    {F : WithLp 2 (X × W) → ℝ} {x : X} {w : W}
    (hF : ContinuousAt F (WithLp.toLp 2 (x, w))) (hlt : F (WithLp.toLp 2 (x, w)) < 0) :
    VariationalAnalysis.innerLimitingNormalCone (constraintSet F w) x = {0} := by
  have hx_cont : ContinuousAt (fun z : X ↦ F (WithLp.toLp 2 (z, w))) x :=
    ContinuousAt.comp (f := fun z : X ↦ WithLp.toLp 2 (z, w)) (g := F) hF
      ((WithLp.prodContinuousLinearEquiv 2 ℝ X W).symm.continuous.comp
        (continuous_id.prodMk continuous_const)).continuousAt
  have hmem_nhds : constraintSet F w ∈ 𝓝 x :=
    (hx_cont.eventually (Iio_mem_nhds hlt)).mono fun _ hz ↦ hz.le
  exact innerLimitingNormalCone_eq_singleton_zero_of_mem_nhds hmem_nhds

omit [FiniteDimensional ℝ W] in
/-- At an interior point `F(x, w) < 0`, `x ∈ S(w) ↔ ∇_x f₀(x, w) = 0`. -/
theorem mem_stationarySet_iff_partialGradX_eq_zero_of_lt
    {f₀ F : WithLp 2 (X × W) → ℝ} {x : X} {w : W}
    (hF : ContinuousAt F (WithLp.toLp 2 (x, w))) (hlt : F (WithLp.toLp 2 (x, w)) < 0) :
    x ∈ stationarySet f₀ F w ↔ partialGradX f₀ (WithLp.toLp 2 (x, w)) = 0 := by
  rw [mem_stationarySet_iff, innerLimitingNormalCone_constraintSet_eq_singleton_zero_of_lt hF hlt,
    mem_singleton_iff, neg_eq_zero]

omit [FiniteDimensional ℝ W] in
/-- Neighborhood reduction `S(w) ∩ U = {x | ∇_x f₀(x, w) = 0} ∩ U` around an interior point
(eq. (14)). -/
theorem eventually_stationarySet_inter_eq_partialGradX_eq_zero
    {f₀ F : WithLp 2 (X × W) → ℝ} {xBar : X} {wBar : W}
    (hF : ContinuousAt F (WithLp.toLp 2 (xBar, wBar))) (hlt : F (WithLp.toLp 2 (xBar, wBar)) < 0) :
    ∃ U ∈ 𝓝 xBar, ∃ W₀ ∈ 𝓝 wBar, ∀ w ∈ W₀,
      stationarySet f₀ F w ∩ U = {x : X | partialGradX f₀ (WithLp.toLp 2 (x, w)) = 0} ∩ U := by
  obtain ⟨V, hV_sub, hV_open, hp₀V⟩ := eventually_nhds_iff.1 (hF.eventually (Iio_mem_nhds hlt))
  have hopen_prod : IsOpen ((WithLp.prodContinuousLinearEquiv 2 ℝ X W).symm ⁻¹' V) :=
    hV_open.preimage (WithLp.prodContinuousLinearEquiv 2 ℝ X W).symm.continuous
  rcases isOpen_prod_iff.1 hopen_prod xBar wBar hp₀V with
    ⟨U, W₀, hU_open, hW₀_open, hxU, hwW₀, hsub⟩
  refine ⟨U, hU_open.mem_nhds hxU, W₀, hW₀_open.mem_nhds hwW₀, fun w hw ↦ ?_⟩
  ext x
  simp only [mem_inter_iff]
  refine and_congr_left fun hx ↦ ?_
  have hU_nhds : constraintSet F w ∈ 𝓝 x := by
    refine Filter.mem_of_superset (hU_open.mem_nhds hx) fun z hz ↦ ?_
    exact (hV_sub _ (hsub (mk_mem_prod hz hw))).le
  rw [mem_stationarySet_iff, innerLimitingNormalCone_eq_singleton_zero_of_mem_nhds hU_nhds,
    mem_singleton_iff, neg_eq_zero]
  rfl

/-- At an interior point `F(p) < 0` with `C²` regularity and `p.fst ∈ S(p.snd)`,
`Ω₂(v₁') = {0}`. -/
theorem omega2_eq_singleton_zero_of_lt {f₀ F : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)}
    (hF : ContDiffAt ℝ 2 F p) (hlt : F p < 0) (hstat : p.fst ∈ stationarySet f₀ F p.snd)
    (v₁' : X) :
    omega2 f₀ F p v₁' = {0} := by
  have hmfcq : HasMFCQAt F p := fun h0 ↦ absurd h0 hlt.ne
  have hg0 : partialGradX f₀ p = 0 :=
    (mem_stationarySet_iff_partialGradX_eq_zero_of_lt
      (hF.of_le one_le_two).continuousAt hlt).1 hstat
  have h0_sub : (0 : WithLp 2 (X × W)) ∈ VariationalAnalysis.innerLimitingSubdiff
      (compositeIndicator F) p := by
    rw [innerLimitingSubdiff_compositeIndicator_eq_of_hasMFCQAt (hF.of_le one_le_two) hlt.le hmfcq,
      mem_image]
    exact ⟨0, mem_innerLimitingSubdiff_indicatorNonpos_iff.2 ⟨hlt.le, le_rfl, fun _ ↦ rfl⟩,
      zero_smul _ _⟩
  ext u
  rw [mem_omega2_iff]
  constructor
  · rintro ⟨yBar, hyBar, hu⟩
    have hy0 : yBar = 0 := (mem_innerLimitingSubdiff_indicatorNonpos_iff.1 hyBar.1).2.2 hlt
    subst hy0
    rw [zero_smul,
      innerSecondOrderSubdiff_compositeIndicator_eq_of_hasMFCQAt hF hlt.le hmfcq h0_sub] at hu
    simp only [mem_iUnion, mem_image, mem_omega1_iff, exists_prop] at hu
    rcases hu with ⟨y, ⟨hy, _⟩, w, ⟨ξ₁, hξ₁, rfl⟩, rfl⟩
    have hy0' : y = 0 := (mem_innerLimitingSubdiff_indicatorNonpos_iff.1 hy).2.2 hlt
    subst hy0'
    have hξ0 : ξ₁ = 0 := by
      change ξ₁ ∈ VariationalAnalysis.innerSecondOrderSubdiff
        (VariationalAnalysis.charIndicator (Set.Iic (0 : ℝ))) (F p) 0 _ at hξ₁
      rw [VariationalAnalysis.innerSecondOrderSubdiff_charIndicator_Iic_zero_of_lt hlt] at hξ₁
      exact mem_singleton_iff.1 hξ₁
    simp [hξ0]
  · intro hu0
    rw [mem_singleton_iff.1 hu0]
    refine ⟨0, ⟨mem_innerLimitingSubdiff_indicatorNonpos_iff.2 ⟨hlt.le, le_rfl, fun _ ↦ rfl⟩,
      by rw [hg0, zero_smul, add_zero]⟩, ?_⟩
    rw [zero_smul,
      innerSecondOrderSubdiff_compositeIndicator_eq_of_hasMFCQAt hF hlt.le hmfcq h0_sub]
    simp only [mem_iUnion, mem_image, mem_omega1_iff, exists_prop]
    refine ⟨0, ⟨mem_innerLimitingSubdiff_indicatorNonpos_iff.2 ⟨hlt.le, le_rfl, fun _ ↦ rfl⟩,
      zero_smul _ _⟩, 0, ⟨0, ?_, zero_smul _ _⟩, by simp⟩
    change (0 : ℝ) ∈ VariationalAnalysis.innerSecondOrderSubdiff
      (VariationalAnalysis.charIndicator (Set.Iic (0 : ℝ))) (F p) 0 _
    rw [VariationalAnalysis.innerSecondOrderSubdiff_charIndicator_Iic_zero_of_lt hlt]
    rfl

/-- At an interior point `F(p) < 0` with `C²` regularity and `p.fst ∈ S(p.snd)`,
`(C0) ↔ InteriorCQ`. -/
theorem satisfiesC0_iff_interiorCQ_of_lt {f₀ F : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)}
    (hf₀ : ContDiffAt ℝ 2 f₀ p) (hF : ContDiffAt ℝ 2 F p) (hlt : F p < 0)
    (hstat : p.fst ∈ stationarySet f₀ F p.snd) :
    SatisfiesC0 f₀ F p ↔ InteriorCQ f₀ p := by
  simp only [satisfiesC0_iff, omega2_eq_singleton_zero_of_lt hF hlt hstat, mem_singleton_iff,
    neg_eq_zero, fderiv_gradient_apply_fst_zero hf₀, interiorCQ_iff, Submodule.eq_bot_iff,
    Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine ⟨fun h v₁' ⟨h1, h2⟩ ↦ h v₁' (WithLp.ofLp_injective 2 (Prod.ext h1 h2)),
    fun h v₁' hv ↦ h v₁' ⟨congrArg (fun q : WithLp 2 (X × W) ↦ q.fst) hv,
      congrArg (fun q : WithLp 2 (X × W) ↦ q.snd) hv⟩⟩

/-- At an interior point `F(p) < 0` with `C²` regularity and `p.fst ∈ S(p.snd)`,
`(C1) ↔ InteriorCQ`. -/
theorem satisfiesC1_iff_interiorCQ_of_lt {f₀ F : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)}
    (hf₀ : ContDiffAt ℝ 2 f₀ p) (hF : ContDiffAt ℝ 2 F p) (hlt : F p < 0)
    (hstat : p.fst ∈ stationarySet f₀ F p.snd) :
    SatisfiesC1 f₀ F p ↔ InteriorCQ f₀ p := by
  have hmfcq : HasMFCQAt F p := fun h0 ↦ absurd h0 hlt.ne
  rw [satisfiesC1_iff_satisfiesC0_of_hasMFCQAt hf₀ hF hmfcq hstat,
    satisfiesC0_iff_interiorCQ_of_lt hf₀ hF hlt hstat]

/-- At an interior point `F(p) < 0` with `C²` regularity, `D̂^* M(p | 0)(v₁') = {0}`
(Remark 3.1, eq. (16)). -/
theorem innerRegularCoderivative_partialSubdiffX_eq_singleton_zero_of_lt
    {F : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)} (hF : ContDiffAt ℝ 2 F p) (hlt : F p < 0)
    (v₁' : X) :
    VariationalAnalysis.innerRegularCoderivative
      (fun q ↦ VariationalAnalysis.innerLimitingNormalCone (constraintSet F q.snd) q.fst) p 0 v₁' =
      {0} := by
  have hmfcq : HasMFCQAt F p := fun h0 ↦ absurd h0 hlt.ne
  have hlam0 : (0 : ℝ) ∈ VariationalAnalysis.innerLimitingSubdiff indicatorNonpos (F p) :=
    mem_innerLimitingSubdiff_indicatorNonpos_iff.2 ⟨hlt.le, le_rfl, fun _ ↦ rfl⟩
  have hreg0 : VariationalAnalysis.innerRegularCoderivative
      (VariationalAnalysis.innerLimitingSubdiff indicatorNonpos) (F p) 0
      ⟪partialGradX F p, v₁'⟫_ℝ = {0} := by
    ext ξ₁
    rw [VariationalAnalysis.mem_innerRegularCoderivative_iff_mem_innerFrechetNormalCone_graph]
    change WithLp.toLp 2 (ξ₁, -⟪partialGradX F p, v₁'⟫_ℝ) ∈
      VariationalAnalysis.innerFrechetNormalCone
        (WithLp.ofLp ⁻¹' SetValuedMap.graph
          (VariationalAnalysis.innerLimitingSubdiff
            (VariationalAnalysis.charIndicator (Set.Iic 0))))
        (WithLp.toLp 2 (F p, 0)) ↔ ξ₁ = 0
    rw [VariationalAnalysis.mem_innerFrechetNormalCone_graph_subdiff_Iic_zero_of_lt hlt]; rfl
  ext u
  have h1 := innerRegularCoderivative_partialSubdiffX_eq_of_hasMFCQAt (u := u) (v₁' := v₁')
    hF hlt.le hmfcq hlam0
  rw [zero_smul, hreg0] at h1
  simp only [mem_singleton_iff, exists_eq_left, zero_smul, add_zero] at h1
  rw [h1, mem_singleton_iff]
  exact ⟨fun h ↦ h.trans (WithLp.ofLp_injective 2 rfl),
    fun h ↦ h.trans (WithLp.ofLp_injective 2 rfl)⟩

/-- At an interior point `F(p) < 0` with `C²` regularity and `p.fst ∈ S(p.snd)`,
`D^* M(p | 0)(v₁') = {0}` (Remark 3.1, eq. (16)). -/
theorem innerLimitingCoderivative_partialSubdiffX_eq_singleton_zero_of_lt
    {f₀ F : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)}
    (hF : ContDiffAt ℝ 2 F p) (hlt : F p < 0) (hstat : p.fst ∈ stationarySet f₀ F p.snd)
    (v₁' : X) :
    VariationalAnalysis.innerLimitingCoderivative
      (fun q ↦ VariationalAnalysis.innerLimitingNormalCone (constraintSet F q.snd) q.fst) p 0 v₁' =
      {0} := by
  have hmfcq : HasMFCQAt F p := fun h0 ↦ absurd h0 hlt.ne
  have hg0 : partialGradX f₀ p = 0 :=
    (mem_stationarySet_iff_partialGradX_eq_zero_of_lt
      (hF.of_le one_le_two).continuousAt hlt).1 hstat
  have hneg0 : -partialGradX f₀ p = 0 := by rw [hg0, neg_zero]
  rw [← hneg0, innerLimitingCoderivative_partialSubdiffX_eq_omega2_of_hasMFCQAt hF hmfcq hstat v₁',
    omega2_eq_singleton_zero_of_lt hF hlt hstat v₁']

/-- Explicit formula for `Γ̂(x')` at an interior point `F(p) < 0`. -/
theorem leeYenLowerEst_eq_of_lt {f₀ F : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)}
    (hf₀ : ContDiffAt ℝ 2 f₀ p) (hF : ContDiffAt ℝ 2 F p) (hlt : F p < 0)
    (hstat : p.fst ∈ stationarySet f₀ F p.snd) (x' : X) :
    leeYenLowerEst f₀ F p x' =
      {w' : W | ∃ v₁' : X, hessianXX f₀ p v₁' = -x' ∧ hessianWX f₀ p v₁' = w'} := by
  have hg0 : partialGradX f₀ p = 0 :=
    (mem_stationarySet_iff_partialGradX_eq_zero_of_lt
      (hF.of_le one_le_two).continuousAt hlt).1 hstat
  have hneg0 : -partialGradX f₀ p = 0 := by rw [hg0, neg_zero]
  ext w'
  simp only [mem_leeYenLowerEst_iff, hneg0,
    innerRegularCoderivative_partialSubdiffX_eq_singleton_zero_of_lt hF hlt,
    mem_singleton_iff, sub_eq_zero, adjoint_fderiv_partialGradX_apply hf₀]
  refine exists_congr fun v₁' ↦ ?_
  constructor
  · intro h
    exact ⟨congrArg (fun q : WithLp 2 (X × W) ↦ q.fst) h.symm,
      congrArg (fun q : WithLp 2 (X × W) ↦ q.snd) h.symm⟩
  · rintro ⟨h1, h2⟩
    exact WithLp.ofLp_injective 2 (Prod.ext h1.symm h2.symm)

/-- Explicit formula for `Γ(x')` at an interior point `F(p) < 0`. -/
theorem leeYenUpperEst_eq_of_lt {f₀ F : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)}
    (hf₀ : ContDiffAt ℝ 2 f₀ p) (hF : ContDiffAt ℝ 2 F p) (hlt : F p < 0)
    (hstat : p.fst ∈ stationarySet f₀ F p.snd) (x' : X) :
    leeYenUpperEst f₀ F p x' =
      {w' : W | ∃ v₁' : X, hessianXX f₀ p v₁' = -x' ∧ hessianWX f₀ p v₁' = w'} := by
  have hg0 : partialGradX f₀ p = 0 :=
    (mem_stationarySet_iff_partialGradX_eq_zero_of_lt
      (hF.of_le one_le_two).continuousAt hlt).1 hstat
  have hneg0 : -partialGradX f₀ p = 0 := by rw [hg0, neg_zero]
  ext w'
  simp only [mem_leeYenUpperEst_iff, hneg0,
    innerLimitingCoderivative_partialSubdiffX_eq_singleton_zero_of_lt hF hlt hstat,
    mem_singleton_iff, sub_eq_zero, adjoint_fderiv_partialGradX_apply hf₀]
  refine exists_congr fun v₁' ↦ ?_
  constructor
  · intro h
    exact ⟨congrArg (fun q : WithLp 2 (X × W) ↦ q.fst) h.symm,
      congrArg (fun q : WithLp 2 (X × W) ↦ q.snd) h.symm⟩
  · rintro ⟨h1, h2⟩
    exact WithLp.ofLp_injective 2 (Prod.ext h1.symm h2.symm)

/-- **Theorem 3.1(a)**: at an interior point `F(x̄, w̄) < 0`, if `S` is locally Lipschitz-like
around `(w̄, x̄)`, then `ker ∇²_{xx} f₀(x̄, w̄) ⊆ ker ∇²_{wx} f₀(x̄, w̄)`. -/
theorem interiorNecCond_of_hasAubinPropertyAt_stationarySet_of_lt
    {f₀ F : WithLp 2 (X × W) → ℝ} {xBar : X} {wBar : W}
    (hf₀ : ContDiffAt ℝ 2 f₀ (WithLp.toLp 2 (xBar, wBar)))
    (hF : ContDiffAt ℝ 2 F (WithLp.toLp 2 (xBar, wBar)))
    (hlt : F (WithLp.toLp 2 (xBar, wBar)) < 0)
    (haub : VariationalAnalysis.HasAubinPropertyAt (stationarySet f₀ F) wBar xBar) :
    InteriorNecCond f₀ (WithLp.toLp 2 (xBar, wBar)) := by
  have hstat : xBar ∈ stationarySet f₀ F wBar := haub.1
  have hcod0 :=
    VariationalAnalysis.innerLimitingCoderivative_zero_eq_singleton_zero_of_hasAubinPropertyAt haub
  rw [interiorNecCond_iff]
  intro v₁' hv₁'
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv₁' ⊢
  have hw_mem : hessianWX f₀ (WithLp.toLp 2 (xBar, wBar)) v₁' ∈
      leeYenLowerEst f₀ F (WithLp.toLp 2 (xBar, wBar)) 0 := by
    rw [leeYenLowerEst_eq_of_lt hf₀ hF hlt hstat]
    exact ⟨v₁', by simp [hv₁'], rfl⟩
  have hw_cod :=
    innerRegularCoderivative_stationarySet_subset_innerLimitingCoderivative_stationarySet
      f₀ F wBar xBar 0 (leeYenLowerEst_subset_innerRegularCoderivative_stationarySet hf₀ 0 hw_mem)
  rw [hcod0, mem_singleton_iff] at hw_cod
  exact hw_cod

/-- **Theorem 3.1(b)**: at an interior point `F(x̄, w̄) < 0`, if `ker ∇²_{xx} f₀(x̄, w̄) = {0}`,
then `S` is locally Lipschitz-like around `(w̄, x̄)`. -/
theorem hasAubinPropertyAt_stationarySet_of_interiorSuffCond_of_lt
    {f₀ F : WithLp 2 (X × W) → ℝ} {xBar : X} {wBar : W}
    (hf₀ : ContDiffAt ℝ 2 f₀ (WithLp.toLp 2 (xBar, wBar)))
    (hF : ∀ᶠ q in 𝓝 (WithLp.toLp 2 (xBar, wBar)), ContDiffAt ℝ 2 F q)
    (hlt : F (WithLp.toLp 2 (xBar, wBar)) < 0)
    (hstat : xBar ∈ stationarySet f₀ F wBar)
    (hsuff : InteriorSuffCond f₀ (WithLp.toLp 2 (xBar, wBar))) :
    VariationalAnalysis.HasAubinPropertyAt (stationarySet f₀ F) wBar xBar := by
  let p : WithLp 2 (X × W) := WithLp.toLp 2 (xBar, wBar)
  have hF2 : ContDiffAt ℝ 2 F p := hF.self_of_nhds
  have hmfcq : HasMFCQAt F p := fun h0 ↦ absurd h0 hlt.ne
  obtain ⟨hcq, _⟩ := interiorCQ_and_interiorNecCond_iff_interiorSuffCond.2 hsuff
  have hc1 : SatisfiesC1 f₀ F p := (satisfiesC1_iff_interiorCQ_of_lt hf₀ hF2 hlt hstat).2 hcq
  have hF1_ev : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 1 F q := hF.mono fun _ hq ↦ hq.of_le one_le_two
  have hf₀1_ev : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 1 f₀ q :=
    (hf₀.eventually (by decide)).mono fun _ hq ↦ hq.of_le one_le_two
  have hclosed := isClosed_graph_stationarySet_of_hasMFCQAt hf₀1_ev hF1_ev hmfcq
  have hcod0 : VariationalAnalysis.innerLimitingCoderivative (stationarySet f₀ F) wBar xBar 0 =
      {0} := by
    ext w'
    rw [mem_singleton_iff]
    constructor
    · intro hw'
      have hup := innerLimitingCoderivative_stationarySet_subset_leeYenUpperEst_of_satisfiesC1
        hf₀ hF1_ev hmfcq hstat hc1 0 hw'
      rw [leeYenUpperEst_eq_of_lt hf₀ hF2 hlt hstat] at hup
      rcases hup with ⟨v₁', hv1, rfl⟩
      simp only [neg_zero] at hv1
      have hv0 : v₁' = 0 := by
        rw [interiorSuffCond_iff, Submodule.eq_bot_iff] at hsuff
        exact hsuff v₁' hv1
      rw [hv0, map_zero]
    · rintro rfl
      have hlow : (0 : W) ∈ leeYenLowerEst f₀ F p 0 := by
        rw [leeYenLowerEst_eq_of_lt hf₀ hF2 hlt hstat]
        exact ⟨0, by simp, by simp⟩
      exact innerRegularCoderivative_stationarySet_subset_innerLimitingCoderivative_stationarySet
        f₀ F wBar xBar 0
        (leeYenLowerEst_subset_innerRegularCoderivative_stationarySet hf₀ 0 hlow)
  exact VariationalAnalysis.hasAubinPropertyAt_of_innerLimitingCoderivative_zero_eq_singleton_zero
    hstat hclosed hcod0

/-- **Theorem 3.1(c)**: at an interior point `F(x̄, w̄) < 0` where `InteriorCQ` (`(C1)`) holds,
`S` is locally Lipschitz-like around `(w̄, x̄)` if and only if
`ker ∇²_{xx} f₀(x̄, w̄) ⊆ ker ∇²_{wx} f₀(x̄, w̄)`. -/
theorem hasAubinPropertyAt_stationarySet_iff_interiorNecCond_of_interiorCQ_of_lt
    {f₀ F : WithLp 2 (X × W) → ℝ} {xBar : X} {wBar : W}
    (hf₀ : ContDiffAt ℝ 2 f₀ (WithLp.toLp 2 (xBar, wBar)))
    (hF : ∀ᶠ q in 𝓝 (WithLp.toLp 2 (xBar, wBar)), ContDiffAt ℝ 2 F q)
    (hlt : F (WithLp.toLp 2 (xBar, wBar)) < 0)
    (hstat : xBar ∈ stationarySet f₀ F wBar)
    (hcq : InteriorCQ f₀ (WithLp.toLp 2 (xBar, wBar))) :
    VariationalAnalysis.HasAubinPropertyAt (stationarySet f₀ F) wBar xBar ↔
      InteriorNecCond f₀ (WithLp.toLp 2 (xBar, wBar)) :=
  ⟨interiorNecCond_of_hasAubinPropertyAt_stationarySet_of_lt hf₀ hF.self_of_nhds hlt,
    fun hnec ↦ hasAubinPropertyAt_stationarySet_of_interiorSuffCond_of_lt hf₀ hF hlt hstat
      (interiorCQ_and_interiorNecCond_iff_interiorSuffCond.1 ⟨hcq, hnec⟩)⟩

/-- **Remark 3.3**: at an interior point `F(x̄, w̄) < 0`, the extended stationary point set map
`S̃(w, z)` has the Aubin property around `((w̄, 0), x̄)` if and only if
`ker ∇²_{xx} f₀(x̄, w̄) = {0}`. -/
theorem hasAubinPropertyAt_extendedStationarySet_iff_interiorSuffCond_of_lt
    {f₀ F : WithLp 2 (X × W) → ℝ} {xBar : X} {wBar : W}
    (hf₀ : ContDiffAt ℝ 2 f₀ (WithLp.toLp 2 (xBar, wBar)))
    (hF : ContDiffAt ℝ 1 F (WithLp.toLp 2 (xBar, wBar)))
    (hlt : F (WithLp.toLp 2 (xBar, wBar)) < 0)
    (hstat : xBar ∈ stationarySet f₀ F wBar) :
    VariationalAnalysis.HasAubinPropertyAt (extendedStationarySet f₀ F)
      (WithLp.toLp 2 (wBar, (0 : X))) xBar ↔
      InteriorSuffCond f₀ (WithLp.toLp 2 (xBar, wBar)) := by
  let p : WithLp 2 (X × W) := WithLp.toLp 2 (xBar, wBar)
  let q₀ : WithLp 2 (WithLp 2 (W × X) × X) :=
    WithLp.toLp 2 (WithLp.toLp 2 (wBar, (0 : X)), xBar)
  let Ψ : WithLp 2 (WithLp 2 (W × X) × X) → WithLp 2 (WithLp 2 (X × W) × X) := fun r ↦
    WithLp.toLp 2 (WithLp.toLp 2 (r.snd, r.fst.fst),
      partialGradX f₀ (WithLp.toLp 2 (r.snd, r.fst.fst)) - r.fst.snd)
  let swapL : WithLp 2 (WithLp 2 (W × X) × X) →L[ℝ] WithLp 2 (X × W) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ X W).symm : (X × W) →L[ℝ] WithLp 2 (X × W)).comp
      ((WithLp.sndL 2 ℝ (WithLp 2 (W × X)) X).prod
        ((WithLp.fstL 2 ℝ W X).comp (WithLp.fstL 2 ℝ (WithLp 2 (W × X)) X)))
  let zL : WithLp 2 (WithLp 2 (W × X) × X) →L[ℝ] X :=
    (WithLp.sndL 2 ℝ W X).comp (WithLp.fstL 2 ℝ (WithLp 2 (W × X)) X)
  let L : WithLp 2 (WithLp 2 (W × X) × X) →L[ℝ] WithLp 2 (WithLp 2 (X × W) × X) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (X × W)) X).symm :
      (WithLp 2 (X × W) × X) →L[ℝ] WithLp 2 (WithLp 2 (X × W) × X)).comp
      (swapL.prod (((fderiv ℝ (partialGradX f₀) p).comp swapL) - zL))
  have hΨ_c1 : ContDiffAt ℝ 1 Ψ q₀ := by
    have hswap_c1 : ContDiffAt ℝ 1 swapL q₀ := swapL.contDiff.contDiffAt
    have hg1 : ContDiffAt ℝ 1 (fun r : WithLp 2 (WithLp 2 (W × X) × X) ↦
        partialGradX f₀ (swapL r)) q₀ :=
      ContDiffAt.comp (g := partialGradX f₀) q₀ (contDiffAt_partialGradX hf₀) hswap_c1
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (X × W)) X).symm.contDiff.contDiffAt.comp
      q₀ (hswap_c1.prodMk (hg1.sub zL.contDiff.contDiffAt))
  have hΨ_fd : HasFDerivAt Ψ L q₀ := by
    have hsw : HasFDerivAt (fun r : WithLp 2 (WithLp 2 (W × X) × X) ↦
        WithLp.toLp 2 (r.snd, r.fst.fst)) swapL q₀ :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ X W).symm.hasFDerivAt.comp _
        ((WithLp.sndL 2 ℝ (WithLp 2 (W × X)) X).hasFDerivAt.prodMk
          ((WithLp.fstL 2 ℝ W X).hasFDerivAt.comp _
            (WithLp.fstL 2 ℝ (WithLp 2 (W × X)) X).hasFDerivAt)))
    have hg_fd := ((contDiffAt_partialGradX hf₀).differentiableAt one_ne_zero).hasFDerivAt.comp
      q₀ hsw
    have hz_fd : HasFDerivAt (fun r : WithLp 2 (WithLp 2 (W × X) × X) ↦ r.fst.snd) zL q₀ :=
      (WithLp.sndL 2 ℝ W X).hasFDerivAt.comp _
        (WithLp.fstL 2 ℝ (WithLp 2 (W × X)) X).hasFDerivAt
    have hpair := (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (X × W)) X).symm.hasFDerivAt.comp
      _ (hsw.prodMk (hg_fd.sub hz_fd))
    refine hpair.congr_fderiv (ContinuousLinearMap.ext fun r ↦ ?_)
    rfl
  have hsurj : Function.Surjective L := by
    intro target
    let dx : X := target.fst.fst
    let dw : W := target.fst.snd
    let y : X := target.snd
    let dz : X := fderiv ℝ (partialGradX f₀) p (WithLp.toLp 2 (dx, dw)) - y
    refine ⟨WithLp.toLp 2 (WithLp.toLp 2 (dw, dz), dx), ?_⟩
    have hL_eval : L (WithLp.toLp 2 (WithLp.toLp 2 (dw, dz), dx)) =
        WithLp.toLp 2 (WithLp.toLp 2 (dx, dw),
          fderiv ℝ (partialGradX f₀) p (WithLp.toLp 2 (dx, dw)) - dz) := rfl
    rw [hL_eval]
    refine WithLp.ofLp_injective 2 (Prod.ext (WithLp.ofLp_injective 2 (Prod.ext rfl rfl)) ?_)
    change fderiv ℝ (partialGradX f₀) p (WithLp.toLp 2 (dx, dw)) - dz = y
    simp [dz]
  let S_target : Set (WithLp 2 (WithLp 2 (X × W) × X)) :=
    WithLp.ofLp ⁻¹' (Set.univ ×ˢ {(0 : X)})
  have hStarget_closed : IsClosed S_target :=
    (isClosed_univ.prod isClosed_singleton).preimage
      (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (X × W)) X).continuous
  obtain ⟨V, hV_sub, hV_open, hpV⟩ := eventually_nhds_iff.1
    (hF.continuousAt.eventually (Iio_mem_nhds hlt))
  obtain ⟨V_f, hVf_sub, hVf_open, hpVf⟩ := eventually_nhds_iff.1 (hf₀.eventually (by decide))
  have hcont_Vf : ContinuousOn (partialGradX f₀) V_f := fun q hq ↦
    (contDiffAt_partialGradX (hVf_sub q hq)).continuousAt.continuousWithinAt
  let W_open : Set (WithLp 2 (WithLp 2 (W × X) × X)) :=
    {r | WithLp.toLp 2 (r.snd, r.fst.fst) ∈ V ∩ V_f}
  have hW_open : IsOpen W_open :=
    (hV_open.inter hVf_open).preimage swapL.continuous
  have hq₀W : q₀ ∈ W_open := ⟨hpV, hpVf⟩
  have hgraph_eq : (WithLp.ofLp ⁻¹' SetValuedMap.graph (extendedStationarySet f₀ F)) ∩ W_open =
      (Ψ ⁻¹' S_target) ∩ W_open := by
    ext r
    simp only [mem_inter_iff, mem_preimage, SetValuedMap.mem_graph_iff,
      mem_extendedStationarySet_iff, S_target, mem_prod, mem_univ, mem_singleton_iff, true_and,
      Ψ, W_open]
    refine and_congr_left fun ⟨hrV, _⟩ ↦ ?_
    have hU_nhds : constraintSet F r.fst.fst ∈ 𝓝 r.snd := by
      have hopen_x : IsOpen {z : X | WithLp.toLp 2 (z, r.fst.fst) ∈ V} :=
        hV_open.preimage ((WithLp.prodContinuousLinearEquiv 2 ℝ X W).symm.continuous.comp
          (continuous_id.prodMk continuous_const))
      refine Filter.mem_of_superset (hopen_x.mem_nhds hrV) fun z hz ↦ (hV_sub _ hz).le
    change r.fst.snd - partialGradX f₀ (WithLp.toLp 2 (r.snd, r.fst.fst)) ∈
      VariationalAnalysis.innerLimitingNormalCone (constraintSet F r.fst.fst) r.snd ↔
      partialGradX f₀ (WithLp.toLp 2 (r.snd, r.fst.fst)) - r.fst.snd = 0
    rw [innerLimitingNormalCone_eq_singleton_zero_of_mem_nhds hU_nhds, mem_singleton_iff,
      sub_eq_zero, sub_eq_zero, eq_comm]
  have hΨq₀ : Ψ q₀ ∈ S_target := by
    have hg0 : partialGradX f₀ p = 0 :=
      (mem_stationarySet_iff_partialGradX_eq_zero_of_lt hF.continuousAt hlt).1 hstat
    simp only [S_target, mem_preimage, mem_prod, mem_univ, mem_singleton_iff, true_and, Ψ, q₀]
    change partialGradX f₀ p - 0 = 0
    rw [hg0, sub_zero]
  have hxBar_mem : xBar ∈ extendedStationarySet f₀ F (WithLp.toLp 2 (wBar, (0 : X))) := by
    have h1 : q₀ ∈ (Ψ ⁻¹' S_target) ∩ W_open := ⟨hΨq₀, hq₀W⟩
    rw [← hgraph_eq] at h1
    exact h1.1
  obtain ⟨δ, hδ, hball_W⟩ := Metric.mem_nhds_iff.1 (hW_open.mem_nhds hq₀W)
  have hδ2 : 0 < δ / 2 := half_pos hδ
  let eWX := WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (W × X)) X
  let eXW := WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (X × W)) X
  have hclosed_gph : ∃ W' ∈ 𝓝 (WithLp.toLp 2 (wBar, (0 : X)), xBar),
      IsClosed (SetValuedMap.graph (extendedStationarySet f₀ F) ∩ W') := by
    refine ⟨eWX.symm ⁻¹' Metric.closedBall q₀ (δ / 2),
      eWX.symm.continuous.continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds q₀ hδ2), ?_⟩
    have hsub_W : Metric.closedBall q₀ (δ / 2) ⊆ W_open :=
      (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hball_W
    have hpre_eq : SetValuedMap.graph (extendedStationarySet f₀ F) ∩
        (eWX.symm ⁻¹' Metric.closedBall q₀ (δ / 2)) =
        eWX.symm ⁻¹' ((Ψ ⁻¹' S_target) ∩ Metric.closedBall q₀ (δ / 2)) := by
      ext ⟨wz, x⟩
      simp only [eWX, mem_inter_iff, mem_preimage, WithLp.prodContinuousLinearEquiv_symm_apply]
      refine and_congr_left fun hb ↦ ?_
      simpa [mem_inter_iff, hsub_W hb] using
        congrArg (WithLp.toLp 2 (wz, x) ∈ ·) hgraph_eq
    rw [hpre_eq]
    refine IsClosed.preimage eWX.symm.continuous ?_
    have hΨ_contOn : ContinuousOn Ψ (Metric.closedBall q₀ (δ / 2)) := by
      have hswap_maps : MapsTo swapL (Metric.closedBall q₀ (δ / 2)) V_f := fun r hr ↦
        (hsub_W hr).2
      have hcomp_cont : ContinuousOn (fun r ↦ partialGradX f₀ (swapL r))
          (Metric.closedBall q₀ (δ / 2)) :=
        hcont_Vf.comp swapL.continuous.continuousOn hswap_maps
      exact eXW.symm.continuous.comp_continuousOn
        (swapL.continuous.continuousOn.prodMk (hcomp_cont.sub zL.continuous.continuousOn))
    rw [Set.inter_comm]
    exact hΨ_contOn.preimage_isClosed_of_isClosed Metric.isClosed_closedBall hStarget_closed
  rw [VariationalAnalysis.hasAubinPropertyAt_iff_innerLimitingCoderivative_zero_eq_singleton_zero
    (F := extendedStationarySet f₀ F) hxBar_mem hclosed_gph]
  have hW_prod : (eWX.symm ⁻¹' W_open) ∈ 𝓝 (WithLp.toLp 2 (wBar, (0 : X)), xBar) :=
    eWX.symm.continuous.continuousAt.preimage_mem_nhds (hW_open.mem_nhds hq₀W)
  have hgraph_prod : SetValuedMap.graph (extendedStationarySet f₀ F) ∩ (eWX.symm ⁻¹' W_open) =
      SetValuedMap.graph
        (fun wz : WithLp 2 (W × X) ↦ {x : X | Ψ (WithLp.toLp 2 (wz, x)) ∈ S_target}) ∩
        (eWX.symm ⁻¹' W_open) := by
    ext ⟨wz, x⟩
    simpa [eWX] using congrArg (WithLp.toLp 2 (wz, x) ∈ ·) hgraph_eq
  have hcod_congr := VariationalAnalysis.innerLimitingCoderivative_congr_graph_nhds
    hW_prod hgraph_prod (0 : X)
  rw [hcod_congr]
  have hL_eval : ∀ r : WithLp 2 (WithLp 2 (W × X) × X),
      L r = WithLp.toLp 2 (WithLp.toLp 2 (r.snd, r.fst.fst),
        fderiv ℝ (partialGradX f₀) p (WithLp.toLp 2 (r.snd, r.fst.fst)) - r.fst.snd) :=
    fun _ ↦ rfl
  have hcod_iff : ∀ wz' : WithLp 2 (W × X),
      wz' ∈ VariationalAnalysis.innerLimitingCoderivative
        (fun wz : WithLp 2 (W × X) ↦ {x : X | Ψ (WithLp.toLp 2 (wz, x)) ∈ S_target})
        (WithLp.toLp 2 (wBar, (0 : X))) xBar 0 ↔
      ∃ y' : X, wz' = WithLp.toLp 2 (-hessianWX f₀ p y', y') ∧ hessianXX f₀ p y' = 0 := by
    intro wz'
    rw [VariationalAnalysis.mem_innerLimitingCoderivative_iff_mem_innerLimitingNormalCone_graph]
    have hset : (WithLp.ofLp ⁻¹' SetValuedMap.graph
        (fun wz : WithLp 2 (W × X) ↦ {x : X | Ψ (WithLp.toLp 2 (wz, x)) ∈ S_target})) =
        Ψ ⁻¹' S_target := by ext r; rfl
    rw [hset,
      VariationalAnalysis.innerLimitingNormalCone_preimage_eq_of_contDiffAt_surjective hΨ_c1
        hΨq₀ ⟨Set.univ, Filter.univ_mem, by simpa using hStarget_closed⟩ (hΨ_fd.fderiv ▸ hsurj),
      hΨ_fd.fderiv]
    simp only [mem_image, neg_zero]
    constructor
    · rintro ⟨η, hη, hadj⟩
      have hη_split := VariationalAnalysis.mem_innerLimitingNormalCone_prodLp_iff.1 hη
      have hη_fst0 : η.fst = 0 := by
        simpa [VariationalAnalysis.mem_innerLimitingNormalCone_iff,
          VariationalAnalysis.limitingNormalCone_univ] using hη_split.1
      refine ⟨-η.snd, WithLp.ofLp_injective 2 (Prod.ext ?_ ?_), ?_⟩
      · refine ext_inner_right ℝ fun dw ↦ ?_
        have hdw := congrArg
          (fun r ↦ ⟪r, WithLp.toLp 2 (WithLp.toLp 2 (dw, (0 : X)), (0 : X))⟫_ℝ) hadj
        rw [ContinuousLinearMap.adjoint_inner_left, hL_eval, WithLp.prod_inner_apply,
          WithLp.prod_inner_apply, WithLp.prod_inner_apply] at hdw
        change ⟪η.fst.fst, (0 : X)⟫_ℝ + ⟪η.fst.snd, dw⟫_ℝ +
          ⟪η.snd, fderiv ℝ (partialGradX f₀) p (WithLp.toLp 2 ((0 : X), dw)) - 0⟫_ℝ =
          ⟪wz', WithLp.toLp 2 (dw, (0 : X))⟫_ℝ + ⟪(0 : X), (0 : X)⟫_ℝ at hdw
        rw [WithLp.prod_inner_apply, hη_fst0] at hdw
        change ⟪(0 : X), (0 : X)⟫_ℝ + ⟪(0 : W), dw⟫_ℝ +
          ⟪η.snd, fderiv ℝ (partialGradX f₀) p (WithLp.toLp 2 ((0 : X), dw)) - 0⟫_ℝ =
          (⟪wz'.fst, dw⟫_ℝ + ⟪wz'.snd, (0 : X)⟫_ℝ) + ⟪(0 : X), (0 : X)⟫_ℝ at hdw
        simp only [inner_zero_left, inner_zero_right, zero_add, add_zero, sub_zero] at hdw
        have hadj_g := adjoint_fderiv_partialGradX_apply hf₀ (-η.snd)
        have hinner := congrArg
          (fun q : WithLp 2 (X × W) ↦ ⟪q, WithLp.toLp 2 ((0 : X), dw)⟫_ℝ) hadj_g
        rw [ContinuousLinearMap.adjoint_inner_left, WithLp.prod_inner_apply] at hinner
        change ⟪-η.snd, fderiv ℝ (partialGradX f₀) p (WithLp.toLp 2 ((0 : X), dw))⟫_ℝ =
          ⟪hessianXX f₀ p (-η.snd), (0 : X)⟫_ℝ + ⟪hessianWX f₀ p (-η.snd), dw⟫_ℝ at hinner
        simp only [inner_zero_right, zero_add] at hinner
        rw [← neg_neg η.snd, inner_neg_left, hinner, ← inner_neg_left] at hdw
        exact hdw.symm
      · refine ext_inner_right ℝ fun dz ↦ ?_
        have hdz := congrArg
          (fun r ↦ ⟪r, WithLp.toLp 2 (WithLp.toLp 2 ((0 : W), dz), (0 : X))⟫_ℝ) hadj
        rw [ContinuousLinearMap.adjoint_inner_left, hL_eval, WithLp.prod_inner_apply,
          WithLp.prod_inner_apply, WithLp.prod_inner_apply] at hdz
        change ⟪η.fst.fst, (0 : X)⟫_ℝ + ⟪η.fst.snd, (0 : W)⟫_ℝ +
          ⟪η.snd, fderiv ℝ (partialGradX f₀) p (WithLp.toLp 2 ((0 : X), (0 : W))) - dz⟫_ℝ =
          ⟪wz', WithLp.toLp 2 ((0 : W), dz)⟫_ℝ + ⟪(0 : X), (0 : X)⟫_ℝ at hdz
        rw [WithLp.prod_inner_apply, hη_fst0] at hdz
        change ⟪(0 : X), (0 : X)⟫_ℝ + ⟪(0 : W), (0 : W)⟫_ℝ +
          ⟪η.snd, fderiv ℝ (partialGradX f₀) p (0 : WithLp 2 (X × W)) - dz⟫_ℝ =
          (⟪wz'.fst, (0 : W)⟫_ℝ + ⟪wz'.snd, dz⟫_ℝ) + ⟪(0 : X), (0 : X)⟫_ℝ at hdz
        simp only [inner_zero_right, zero_add, add_zero, map_zero, zero_sub,
          inner_neg_right] at hdz
        rw [← inner_neg_left] at hdz
        exact hdz.symm
      · refine ext_inner_right ℝ fun dx ↦ ?_
        have hdx := congrArg
          (fun r ↦ ⟪r, WithLp.toLp 2 (WithLp.toLp 2 ((0 : W), (0 : X)), dx)⟫_ℝ) hadj
        rw [ContinuousLinearMap.adjoint_inner_left, hL_eval, WithLp.prod_inner_apply,
          WithLp.prod_inner_apply, WithLp.prod_inner_apply] at hdx
        change ⟪η.fst.fst, dx⟫_ℝ + ⟪η.fst.snd, (0 : W)⟫_ℝ +
          ⟪η.snd, fderiv ℝ (partialGradX f₀) p (WithLp.toLp 2 (dx, (0 : W))) - 0⟫_ℝ =
          ⟪wz', WithLp.toLp 2 ((0 : W), (0 : X))⟫_ℝ + ⟪(0 : X), dx⟫_ℝ at hdx
        rw [hη_fst0] at hdx
        change ⟪(0 : X), dx⟫_ℝ + ⟪(0 : W), (0 : W)⟫_ℝ +
          ⟪η.snd, fderiv ℝ (partialGradX f₀) p (WithLp.toLp 2 (dx, (0 : W))) - 0⟫_ℝ =
          ⟪wz', (0 : WithLp 2 (W × X))⟫_ℝ + ⟪(0 : X), dx⟫_ℝ at hdx
        simp only [inner_zero_left, inner_zero_right, zero_add, add_zero, sub_zero] at hdx
        have hadj_g := adjoint_fderiv_partialGradX_apply hf₀ (-η.snd)
        have hinner := congrArg
          (fun q : WithLp 2 (X × W) ↦ ⟪q, WithLp.toLp 2 (dx, (0 : W))⟫_ℝ) hadj_g
        rw [ContinuousLinearMap.adjoint_inner_left, WithLp.prod_inner_apply] at hinner
        change ⟪-η.snd, fderiv ℝ (partialGradX f₀) p (WithLp.toLp 2 (dx, (0 : W)))⟫_ℝ =
          ⟪hessianXX f₀ p (-η.snd), dx⟫_ℝ + ⟪hessianWX f₀ p (-η.snd), (0 : W)⟫_ℝ at hinner
        simp only [inner_zero_right, add_zero] at hinner
        rw [← neg_neg η.snd, inner_neg_left, hinner, neg_eq_zero] at hdx
        rwa [inner_zero_left]
    · rintro ⟨y', rfl, hy'_ker⟩
      refine ⟨WithLp.toLp 2 ((0 : WithLp 2 (X × W)), -y'), ?_, ?_⟩
      · rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq]
        refine ⟨fun _ ↦ Ψ q₀, fun _ ↦ WithLp.toLp 2 ((0 : WithLp 2 (X × W)), -y'),
          fun _ ↦ hΨq₀, tendsto_const_nhds, tendsto_const_nhds, fun _ ↦ ?_⟩
        rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff,
          VariationalAnalysis.mem_frechetNormalCone_iff]
        refine ⟨hΨq₀, fun ε hε ↦ eventually_nhdsWithin_of_forall fun z hz ↦ ?_⟩
        have hz2 : z.snd = 0 := hz.2
        have hq2 : (Ψ q₀).snd = 0 := hΨq₀.2
        dsimp only [innerSL_apply_apply]
        rw [WithLp.prod_inner_apply]
        change ⟪(0 : WithLp 2 (X × W)), z.fst - (Ψ q₀).fst⟫_ℝ +
          ⟪-y', z.snd - (Ψ q₀).snd⟫_ℝ ≤ ε * ‖z - Ψ q₀‖
        simp only [inner_zero_left, zero_add, hz2, hq2, sub_self, inner_zero_right]
        positivity
      · refine ext_inner_right ℝ fun r ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_left, hL_eval, WithLp.prod_inner_apply,
          WithLp.prod_inner_apply, WithLp.prod_inner_apply]
        have hadj_g := adjoint_fderiv_partialGradX_apply hf₀ y'
        have hinner := congrArg (fun q : WithLp 2 (X × W) ↦
          ⟪q, WithLp.toLp 2 (r.snd, r.fst.fst)⟫_ℝ) hadj_g
        rw [ContinuousLinearMap.adjoint_inner_left, WithLp.prod_inner_apply] at hinner
        change ⟪y', fderiv ℝ (partialGradX f₀) p (WithLp.toLp 2 (r.snd, r.fst.fst))⟫_ℝ =
          ⟪hessianXX f₀ p y', r.snd⟫_ℝ + ⟪hessianWX f₀ p y', r.fst.fst⟫_ℝ at hinner
        rw [hy'_ker, inner_zero_left, zero_add] at hinner
        change ⟪(0 : WithLp 2 (X × W)), WithLp.toLp 2 (r.snd, r.fst.fst)⟫_ℝ +
          ⟪-y', fderiv ℝ (partialGradX f₀) p (WithLp.toLp 2 (r.snd, r.fst.fst)) - r.fst.snd⟫_ℝ =
          ⟪WithLp.toLp 2 (-hessianWX f₀ p y', y'), r.fst⟫_ℝ + ⟪(0 : X), r.snd⟫_ℝ
        rw [WithLp.prod_inner_apply]
        change ⟪(0 : WithLp 2 (X × W)), WithLp.toLp 2 (r.snd, r.fst.fst)⟫_ℝ +
          ⟪-y', fderiv ℝ (partialGradX f₀) p (WithLp.toLp 2 (r.snd, r.fst.fst)) - r.fst.snd⟫_ℝ =
          (⟪-hessianWX f₀ p y', r.fst.fst⟫_ℝ + ⟪y', r.fst.snd⟫_ℝ) + ⟪(0 : X), r.snd⟫_ℝ
        rw [inner_zero_left, inner_zero_left, zero_add, add_zero, inner_neg_left, inner_sub_right,
          hinner, inner_neg_left]
        ring
  constructor
  · intro hbot
    rw [interiorSuffCond_iff, Submodule.eq_bot_iff]
    intro y' hy'
    have hmem : WithLp.toLp 2 (-hessianWX f₀ p y', y') ∈
        VariationalAnalysis.innerLimitingCoderivative
          (fun wz : WithLp 2 (W × X) ↦ {x : X | Ψ (WithLp.toLp 2 (wz, x)) ∈ S_target})
          (WithLp.toLp 2 (wBar, (0 : X))) xBar 0 :=
      (hcod_iff _).2 ⟨y', rfl, hy'⟩
    rw [hbot, mem_singleton_iff] at hmem
    exact congrArg (fun q : WithLp 2 (W × X) ↦ q.snd) hmem
  · intro hsuff
    rw [interiorSuffCond_iff, Submodule.eq_bot_iff] at hsuff
    ext wz'
    rw [hcod_iff, mem_singleton_iff]
    refine ⟨fun ⟨y', hy1, hy2⟩ ↦ hy1.trans ?_,
      fun h0 ↦ ⟨0, h0.trans (WithLp.ofLp_injective 2 (Prod.ext (by simp) rfl)), by simp⟩⟩
    rw [hsuff y' hy2, map_zero, neg_zero]
    exact WithLp.ofLp_injective 2 rfl

end InteriorPoints

end Papers.arxiv_1811_05144
