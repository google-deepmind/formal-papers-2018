module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Duong Thi Kim Huyen, Jen-Chih Yao, and Nguyen Dong Yen, "Sensitivity Analysis of a Stationary Point
Set Map under Total Perturbations. Part 1: Lipschitzian Stability", arXiv:1811.05144 (v2),
https://arxiv.org/abs/1811.05144 (DOI: 10.1007/s10957-018-1294-5). Original paper copyright (c)
2018 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1811_05144.SubmersionCoderivative

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Levy–Mordukhovich and Lee–Yen Coderivative Estimates (`arXiv:1811.05144v2`)

Exact Fréchet and limiting coderivative formulas for the partial normal-cone mapping
`M(x, w) = N_{C(w)}(x)`, equivalence of regularity conditions `(C1)` and `(C0)` under `MFCQ`,
the Lee–Yen Fréchet coderivative lower estimate `Γ̂(x') ⊆ D̂^* S(w̄ | x̄)(x')` and limiting
coderivative upper estimate `D^* S(w̄ | x̄)(x') ⊆ Γ(x')` (Lemma 2.3), and the Levy–Mordukhovich
limiting coderivative upper estimate (Lemma 2.2).

## Main declarations

- **Partial normal-cone coderivatives & `(C1) ↔ (C0)`**:
  `innerRegularCoderivative_partialSubdiffX_eq_of_hasMFCQAt`,
  `innerLimitingCoderivative_partialSubdiffX_eq_omega2_of_hasMFCQAt`,
  `satisfiesC1_iff_satisfiesC0_of_hasMFCQAt`.
- **Levy–Mordukhovich & Lee–Yen estimates**:
  `leeYenLowerEst_subset_innerRegularCoderivative_stationarySet`,
  `innerRegularCoderivative_stationarySet_subset_innerLimitingCoderivative_stationarySet`,
  `innerLimitingCoderivative_stationarySet_subset_leeYenUpperEst_of_satisfiesC1`,
  `innerLimitingCoderivative_stationarySet_subset_of_satisfiesC0`.

## Source correspondence

Anchored to `Huyen_Yao_Yen_P1_181113.tex` (`arXiv:1811.05144v2`, Section 2): Lemma 2.2
(`innerLimitingCoderivative_stationarySet_subset_of_satisfiesC0`) and Lemma 2.3
(`leeYenLowerEst_subset_innerRegularCoderivative_stationarySet`,
`innerRegularCoderivative_stationarySet_subset_innerLimitingCoderivative_stationarySet`,
`innerLimitingCoderivative_stationarySet_subset_leeYenUpperEst_of_satisfiesC1`,
`satisfiesC1_iff_satisfiesC0_of_hasMFCQAt`).
-/

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace

namespace Papers.arxiv_1811_05144

section CoderivativeBounds

variable {X W : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

private lemma contDiffAt_gradient_of_two {φ : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)}
    (hφ : ContDiffAt ℝ 2 φ p) : ContDiffAt ℝ 1 (gradient φ) p :=
  (InnerProductSpace.toDual ℝ (WithLp 2 (X × W))).symm.contDiff.contDiffAt.comp p
    (hφ.fderiv_right (m := 1) (by norm_num))

private lemma gradient_ne_zero_of_hasMFCQAt {F : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)}
    (hF : DifferentiableAt ℝ F p) (hmfcq : HasMFCQAt F p) (hp0 : F p = 0) :
    gradient F p ≠ 0 := fun h0 ↦ hmfcq hp0 <| by
  rw [partialGradX_eq_fst_gradient hF, h0]; rfl

private lemma innerLimitingSubdiff_compositeIndicator_eq_of_contDiffAt_of_hasMFCQAt
    {F : WithLp 2 (X × W) → ℝ} {q : WithLp 2 (X × W)}
    (hF : ContDiffAt ℝ 1 F q) (hmfcq : HasMFCQAt F q) :
    VariationalAnalysis.innerLimitingSubdiff (compositeIndicator F) q =
      (fun y : ℝ ↦ y • gradient F q) ''
        VariationalAnalysis.innerLimitingSubdiff indicatorNonpos (F q) := by
  by_cases hq : F q ≤ 0
  · exact innerLimitingSubdiff_compositeIndicator_eq_of_hasMFCQAt hF hq hmfcq
  · push Not at hq
    have hlhs : VariationalAnalysis.innerLimitingSubdiff (compositeIndicator F) q = ∅ := by
      ext v
      have htop : compositeIndicator F q = ⊤ :=
        VariationalAnalysis.charIndicator_of_notMem (Set.notMem_Iic.2 hq)
      rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff,
        VariationalAnalysis.limitingSubdiff_eq_empty_of_eq_top htop]; rfl
    have hrhs : VariationalAnalysis.innerLimitingSubdiff indicatorNonpos (F q) = ∅ := by
      ext y; rw [mem_innerLimitingSubdiff_indicatorNonpos_iff]
      exact ⟨fun h ↦ hq.not_ge h.1, False.elim⟩
    rw [hlhs, hrhs, image_empty]

omit [FiniteDimensional ℝ W] in
private lemma innerLimitingNormalCone_constraintSet_eq_of_contDiffAt_of_hasMFCQAt
    {F : WithLp 2 (X × W) → ℝ} {q : WithLp 2 (X × W)}
    (hF : ContDiffAt ℝ 1 F q) (hmfcq : HasMFCQAt F q) :
    VariationalAnalysis.innerLimitingNormalCone (constraintSet F q.snd) q.fst =
      (fun y : ℝ ↦ y • partialGradX F q) ''
        VariationalAnalysis.innerLimitingSubdiff indicatorNonpos (F q) := by
  by_cases hq : F q ≤ 0
  · exact innerLimitingNormalCone_constraintSet_eq_of_hasMFCQAt hF hq hmfcq
  · push Not at hq
    have hx_not_cl : q.fst ∉ closure (constraintSet F q.snd) := by
      have hdisj : ∀ᶠ x' in 𝓝 q.fst, x' ∉ constraintSet F q.snd :=
        ((hF.comp q.fst ((WithLp.prodContinuousLinearEquiv 2 ℝ X W).symm.contDiff.comp
          (contDiff_id.prodMk contDiff_const)).contDiffAt).continuousAt.eventually
          (Ioi_mem_nhds hq)).mono fun _ hx' hm ↦ (not_le_of_gt hx') hm
      exact fun hcl ↦ let ⟨_, hyU, hyC⟩ := (mem_closure_iff_nhds.1 hcl) _ hdisj; hyU hyC
    have hlhs : VariationalAnalysis.innerLimitingNormalCone (constraintSet F q.snd) q.fst = ∅ := by
      ext v; exact ⟨fun hv ↦ absurd (VariationalAnalysis.mem_closure_of_nonempty_limitingNormalCone
        ⟨_, hv⟩) hx_not_cl, False.elim⟩
    have hrhs : VariationalAnalysis.innerLimitingSubdiff indicatorNonpos (F q) = ∅ := by
      ext y; rw [mem_innerLimitingSubdiff_indicatorNonpos_iff]
      exact ⟨fun h ↦ hq.not_ge h.1, False.elim⟩
    rw [hlhs, hrhs, image_empty]

private lemma innerRegularCoderivative_congr_eventuallyEq {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {F₁ F₂ : H₁ → Set H₂} {p : H₁} {y d : H₂} (hEq : F₁ =ᶠ[𝓝 p] F₂) :
    VariationalAnalysis.innerRegularCoderivative F₁ p y d =
      VariationalAnalysis.innerRegularCoderivative F₂ p y d := by
  obtain ⟨U, hU, hU_open, hpU⟩ := eventually_nhds_iff.1 hEq
  have hW : U ×ˢ (Set.univ : Set H₂) ∈ 𝓝 (p, y) := by
    rw [nhds_prod_eq]; exact Filter.prod_mem_prod (hU_open.mem_nhds hpU) univ_mem
  have hg : SetValuedMap.graph F₁ ∩ (U ×ˢ univ) = SetValuedMap.graph F₂ ∩ (U ×ˢ univ) := by
    ext ⟨q, z⟩; simp only [mem_inter_iff, SetValuedMap.mem_graph_iff, mem_prod, mem_univ, and_true]
    exact ⟨fun ⟨hz, hq⟩ ↦ ⟨(hU q hq : F₁ q = F₂ q) ▸ hz, hq⟩,
      fun ⟨hz, hq⟩ ↦ ⟨(hU q hq : F₁ q = F₂ q).symm ▸ hz, hq⟩⟩
  exact VariationalAnalysis.innerRegularCoderivative_congr_graph_nhds hW hg d

private lemma innerLimitingCoderivative_congr_eventuallyEq {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {F₁ F₂ : H₁ → Set H₂} {p : H₁} {y d : H₂} (hEq : F₁ =ᶠ[𝓝 p] F₂) :
    VariationalAnalysis.innerLimitingCoderivative F₁ p y d =
      VariationalAnalysis.innerLimitingCoderivative F₂ p y d := by
  obtain ⟨U, hU, hU_open, hpU⟩ := eventually_nhds_iff.1 hEq
  have hW : U ×ˢ (Set.univ : Set H₂) ∈ 𝓝 (p, y) := by
    rw [nhds_prod_eq]; exact Filter.prod_mem_prod (hU_open.mem_nhds hpU) univ_mem
  have hg : SetValuedMap.graph F₁ ∩ (U ×ˢ univ) = SetValuedMap.graph F₂ ∩ (U ×ˢ univ) := by
    ext ⟨q, z⟩; simp only [mem_inter_iff, SetValuedMap.mem_graph_iff, mem_prod, mem_univ, and_true]
    exact ⟨fun ⟨hz, hq⟩ ↦ ⟨(hU q hq : F₁ q = F₂ q) ▸ hz, hq⟩,
      fun ⟨hz, hq⟩ ↦ ⟨(hU q hq : F₁ q = F₂ q).symm ▸ hz, hq⟩⟩
  exact VariationalAnalysis.innerLimitingCoderivative_congr_graph_nhds hW hg d

/-- Exact Fréchet coderivative formula for the partial normal-cone mapping
`q ↦ N_{C(q.snd)}(q.fst)` under `C²` regularity and `HasMFCQAt`. -/
theorem innerRegularCoderivative_partialSubdiffX_eq_of_hasMFCQAt
    {F : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)} {lam : ℝ} {v₁' : X}
    {u : WithLp 2 (X × W)}
    (hF : ContDiffAt ℝ 2 F p) (hp : F p ≤ 0) (hmfcq : HasMFCQAt F p)
    (hlam : lam ∈ VariationalAnalysis.innerLimitingSubdiff indicatorNonpos (F p)) :
    u ∈ VariationalAnalysis.innerRegularCoderivative
      (fun q ↦ VariationalAnalysis.innerLimitingNormalCone (constraintSet F q.snd) q.fst) p
      (lam • partialGradX F p) v₁' ↔
    ∃ ξ₁ ∈ VariationalAnalysis.innerRegularCoderivative
      (VariationalAnalysis.innerLimitingSubdiff indicatorNonpos) (F p) lam
      ⟪partialGradX F p, v₁'⟫_ℝ,
      u = WithLp.toLp 2 (ξ₁ • partialGradX F p + lam • hessianXX F p v₁',
        ξ₁ • partialGradW F p + lam • hessianWX F p v₁') := by
  have hF1 : ContDiffAt ℝ 1 F p := hF.of_le one_le_two
  have hFgrad : F p = 0 → gradient F p ≠ 0 :=
    gradient_ne_zero_of_hasMFCQAt (hF1.differentiableAt one_ne_zero) hmfcq
  have hev_eq : (fun q : WithLp 2 (X × W) ↦
      VariationalAnalysis.innerLimitingNormalCone (constraintSet F q.snd) q.fst) =ᶠ[𝓝 p]
      (fun q : WithLp 2 (X × W) ↦ (fun y : ℝ ↦ y • partialGradX F q) ''
        VariationalAnalysis.innerLimitingSubdiff indicatorNonpos (F q)) :=
    ((hF1.eventually (by decide)).and (eventually_hasMFCQAt_of_contDiffAt hF1 hmfcq)).mono
      fun _ ⟨hq1, hqm⟩ ↦ innerLimitingNormalCone_constraintSet_eq_of_contDiffAt_of_hasMFCQAt hq1 hqm
  rw [innerRegularCoderivative_congr_eventuallyEq hev_eq,
    innerRegularCoderivative_smul_subdiff_Iic_zero_iff hF1 (contDiffAt_partialGradX hF) hp
      hFgrad hmfcq hlam]
  refine exists_congr fun ξ₁ ↦ and_congr_right fun _ ↦ ?_
  rw [gradient_eq_toLp_partialGrad (hF1.differentiableAt one_ne_zero),
    adjoint_fderiv_partialGradX_apply hF v₁']
  constructor <;> rintro rfl <;> exact WithLp.ofLp_injective 2 (by ext <;> simp [add_comm])

/-- Exact equality `D^* M(p | -∇_x f₀(p))(v₁') = Ω₂(v₁')` under `C²` regularity and `MFCQ`. -/
theorem innerLimitingCoderivative_partialSubdiffX_eq_omega2_of_hasMFCQAt
    {f₀ F : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)}
    (hF : ContDiffAt ℝ 2 F p) (hmfcq : HasMFCQAt F p)
    (hstat : p.fst ∈ stationarySet f₀ F p.snd) (v₁' : X) :
    VariationalAnalysis.innerLimitingCoderivative
      (fun q ↦ VariationalAnalysis.innerLimitingNormalCone (constraintSet F q.snd) q.fst) p
      (-partialGradX f₀ p) v₁' = omega2 f₀ F p v₁' := by
  have hF1 : ContDiffAt ℝ 1 F p := hF.of_le one_le_two
  have hp : F p ≤ 0 := by
    by_contra! hgt
    have hdisj : ∀ᶠ x' in 𝓝 p.fst, x' ∉ constraintSet F p.snd :=
      ((hF1.comp p.fst ((WithLp.prodContinuousLinearEquiv 2 ℝ X W).symm.contDiff.comp
        (contDiff_id.prodMk contDiff_const)).contDiffAt).continuousAt.eventually
        (Ioi_mem_nhds hgt)).mono fun _ hx' hm ↦ (not_le_of_gt hx') hm
    obtain ⟨_, hyU, hyC⟩ := (mem_closure_iff_nhds.1
      (VariationalAnalysis.mem_closure_of_nonempty_limitingNormalCone ⟨_, hstat⟩)) _ hdisj
    exact hyU hyC
  have hFgrad : F p = 0 → gradient F p ≠ 0 :=
    gradient_ne_zero_of_hasMFCQAt (hF1.differentiableAt one_ne_zero) hmfcq
  obtain ⟨lam, hlam_spec, hlam_uniq⟩ :=
    existsUnique_lagrangeMultiplier_of_mem_stationarySet_of_hasMFCQAt hF1 hmfcq hstat
  have hneg_eq : -partialGradX f₀ p = lam • partialGradX F p :=
    (eq_neg_of_add_eq_zero_right hlam_spec.2).symm
  have hev_M : (fun q : WithLp 2 (X × W) ↦
      VariationalAnalysis.innerLimitingNormalCone (constraintSet F q.snd) q.fst) =ᶠ[𝓝 p]
      (fun q : WithLp 2 (X × W) ↦ (fun y : ℝ ↦ y • partialGradX F q) ''
        VariationalAnalysis.innerLimitingSubdiff indicatorNonpos (F q)) :=
    ((hF1.eventually (by decide)).and (eventually_hasMFCQAt_of_contDiffAt hF1 hmfcq)).mono
      fun _ ⟨hq1, hqm⟩ ↦ innerLimitingNormalCone_constraintSet_eq_of_contDiffAt_of_hasMFCQAt hq1 hqm
  have hev_f : VariationalAnalysis.innerLimitingSubdiff (compositeIndicator F) =ᶠ[𝓝 p]
      (fun q : WithLp 2 (X × W) ↦ (fun y : ℝ ↦ y • gradient F q) ''
        VariationalAnalysis.innerLimitingSubdiff indicatorNonpos (F q)) :=
    ((hF1.eventually (by decide)).and (eventually_hasMFCQAt_of_contDiffAt hF1 hmfcq)).mono
      fun _ ⟨hq1, hqm⟩ ↦
        innerLimitingSubdiff_compositeIndicator_eq_of_contDiffAt_of_hasMFCQAt hq1 hqm
  ext u
  rw [mem_omega2_iff]
  have hlhs : u ∈ VariationalAnalysis.innerLimitingCoderivative
      (fun q ↦ VariationalAnalysis.innerLimitingNormalCone (constraintSet F q.snd) q.fst) p
      (-partialGradX f₀ p) v₁' ↔
      ∃ ξ₁ ∈ VariationalAnalysis.innerSecondOrderSubdiff indicatorNonpos (F p) lam
        ⟪partialGradX F p, v₁'⟫_ℝ,
        u = ξ₁ • gradient F p +
          lam • ContinuousLinearMap.adjoint (fderiv ℝ (partialGradX F) p) v₁' := by
    rw [innerLimitingCoderivative_congr_eventuallyEq hev_M, hneg_eq]
    exact innerLimitingCoderivative_smul_subdiff_Iic_zero_iff hF1 (contDiffAt_partialGradX hF) hp
      hFgrad hmfcq hlam_spec.1
  have hrhs : (∃ yBar : ℝ, IsLagrangeMultiplierAt f₀ F p yBar ∧
      u ∈ VariationalAnalysis.innerSecondOrderSubdiff (compositeIndicator F) p
        (yBar • gradient F p) (WithLp.toLp 2 (v₁', (0 : W)))) ↔
      ∃ ξ₁ ∈ VariationalAnalysis.innerSecondOrderSubdiff indicatorNonpos (F p) lam
        ⟪gradient F p, WithLp.toLp 2 (v₁', (0 : W))⟫_ℝ,
        u = ξ₁ • gradient F p +
          lam • ContinuousLinearMap.adjoint (fderiv ℝ (gradient F) p)
            (WithLp.toLp 2 (v₁', (0 : W))) := by
    refine ⟨fun ⟨yBar, hyBar, hu⟩ ↦ ?_, fun ⟨ξ₁, hξ₁, hu⟩ ↦ ⟨lam, hlam_spec, ?_⟩⟩
    · have hy_eq : yBar = lam := hlam_uniq yBar hyBar
      subst hy_eq
      rw [VariationalAnalysis.innerSecondOrderSubdiff_def,
        innerLimitingCoderivative_congr_eventuallyEq hev_f,
        innerLimitingCoderivative_smul_subdiff_Iic_zero_iff hF1 (contDiffAt_gradient_of_two hF) hp
          hFgrad hFgrad hlam_spec.1] at hu
      exact hu
    · rw [VariationalAnalysis.innerSecondOrderSubdiff_def,
        innerLimitingCoderivative_congr_eventuallyEq hev_f,
        innerLimitingCoderivative_smul_subdiff_Iic_zero_iff hF1 (contDiffAt_gradient_of_two hF) hp
          hFgrad hFgrad hlam_spec.1]
      exact ⟨ξ₁, hξ₁, hu⟩
  rw [hlhs, hrhs]
  have hinner_eq : ⟪gradient F p, WithLp.toLp 2 (v₁', (0 : W))⟫_ℝ = ⟪partialGradX F p, v₁'⟫_ℝ := by
    rw [gradient_eq_toLp_partialGrad (hF1.differentiableAt one_ne_zero), WithLp.prod_inner_apply,
      inner_zero_right, add_zero]
  have hadj_eq : ContinuousLinearMap.adjoint (fderiv ℝ (partialGradX F) p) v₁' =
      ContinuousLinearMap.adjoint (fderiv ℝ (gradient F) p) (WithLp.toLp 2 (v₁', (0 : W))) := by
    rw [adjoint_fderiv_partialGradX_apply hF v₁',
      VariationalAnalysis.adjoint_fderiv_gradient_eq_of_contDiffAt hF,
      fderiv_gradient_apply_fst_zero hF v₁']
  rw [hinner_eq, hadj_eq]

/-- Under `C²` regularity and `MFCQ`, Lee–Yen condition `(C1)` is equivalent to Levy–Mordukhovich
condition `(C0)` (Remark 3.1). -/
theorem satisfiesC1_iff_satisfiesC0_of_hasMFCQAt {f₀ F : WithLp 2 (X × W) → ℝ}
    {p : WithLp 2 (X × W)} (hf₀ : ContDiffAt ℝ 2 f₀ p) (hF : ContDiffAt ℝ 2 F p)
    (hmfcq : HasMFCQAt F p) (hstat : p.fst ∈ stationarySet f₀ F p.snd) :
    SatisfiesC1 f₀ F p ↔ SatisfiesC0 f₀ F p := by
  simp only [satisfiesC1_iff, satisfiesC0_iff,
    innerLimitingCoderivative_partialSubdiffX_eq_omega2_of_hasMFCQAt hF hmfcq hstat]
  refine forall_congr' fun v₁' ↦ ?_
  have hadj : ContinuousLinearMap.adjoint (fderiv ℝ (partialGradX f₀) p) v₁' =
      fderiv ℝ (gradient f₀) p (WithLp.toLp 2 (v₁', (0 : W))) := by
    rw [adjoint_fderiv_partialGradX_apply hf₀ v₁', fderiv_gradient_apply_fst_zero hf₀ v₁']
  rw [hadj]

/-- Lee–Yen Fréchet coderivative lower estimate `Γ̂(x') ⊆ D̂^* S(w̄ | x̄)(x')` (Lemma 2.3). -/
theorem leeYenLowerEst_subset_innerRegularCoderivative_stationarySet
    {f₀ F : WithLp 2 (X × W) → ℝ} {xBar : X} {wBar : W}
    (hf₀ : ContDiffAt ℝ 2 f₀ (WithLp.toLp 2 (xBar, wBar))) (x' : X) :
    leeYenLowerEst f₀ F (WithLp.toLp 2 (xBar, wBar)) x' ⊆
      VariationalAnalysis.innerRegularCoderivative (stationarySet f₀ F) wBar xBar x' := by
  let p : WithLp 2 (X × W) := WithLp.toLp 2 (xBar, wBar)
  let M : WithLp 2 (X × W) → Set X := fun q ↦
    VariationalAnalysis.innerLimitingNormalCone (constraintSet F q.snd) q.fst
  let Ψ_S : WithLp 2 (W × X) → WithLp 2 (WithLp 2 (X × W) × X) := fun r ↦
    WithLp.toLp 2 (WithLp.toLp 2 (r.snd, r.fst),
      -partialGradX f₀ (WithLp.toLp 2 (r.snd, r.fst)))
  let swapL : WithLp 2 (W × X) →L[ℝ] WithLp 2 (X × W) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ X W).symm : (X × W) →L[ℝ] WithLp 2 (X × W)).comp
      (((WithLp.sndL 2 ℝ W X).prod (WithLp.fstL 2 ℝ W X)))
  let L_S : WithLp 2 (W × X) →L[ℝ] WithLp 2 (WithLp 2 (X × W) × X) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (X × W)) X).symm :
      (WithLp 2 (X × W) × X) →L[ℝ] WithLp 2 (WithLp 2 (X × W) × X)).comp
      (swapL.prod (-((fderiv ℝ (partialGradX f₀) p).comp swapL)))
  have hΨ_fd : HasFDerivAt Ψ_S L_S (WithLp.toLp 2 (wBar, xBar)) := by
    have hsw : HasFDerivAt (fun r : WithLp 2 (W × X) ↦ WithLp.toLp 2 (r.snd, r.fst)) swapL
        (WithLp.toLp 2 (wBar, xBar)) :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ X W).symm.hasFDerivAt.comp _
        ((WithLp.sndL 2 ℝ W X).hasFDerivAt.prodMk (WithLp.fstL 2 ℝ W X).hasFDerivAt))
    have hg_fd := ((contDiffAt_partialGradX hf₀).differentiableAt one_ne_zero).hasFDerivAt.comp
      (WithLp.toLp 2 (wBar, xBar)) hsw
    have hpair := (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (X × W)) X).symm.hasFDerivAt.comp
      _ (hsw.prodMk hg_fd.neg)
    refine hpair.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  intro w' hw'
  rcases mem_leeYenLowerEst_iff.1 hw' with ⟨v₁', hv₁'⟩
  rw [VariationalAnalysis.mem_innerRegularCoderivative_iff_mem_innerFrechetNormalCone_graph]
  have hpre_eq : Ψ_S ⁻¹' (WithLp.ofLp ⁻¹' SetValuedMap.graph M) =
      WithLp.ofLp ⁻¹' SetValuedMap.graph (stationarySet f₀ F) := by
    ext r; rfl
  rw [← hpre_eq]
  rw [VariationalAnalysis.mem_innerRegularCoderivative_iff_mem_innerFrechetNormalCone_graph] at hv₁'
  have hadj_eq : ContinuousLinearMap.adjoint L_S
      (WithLp.toLp 2 (WithLp.toLp 2 (-x', w') -
        ContinuousLinearMap.adjoint (fderiv ℝ (partialGradX f₀) p) v₁', -v₁')) =
      WithLp.toLp 2 (w', -x') := by
    refine ext_inner_right ℝ fun r ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    have hLS : L_S r = WithLp.toLp 2 (WithLp.toLp 2 (r.snd, r.fst),
        -fderiv ℝ (partialGradX f₀) p (WithLp.toLp 2 (r.snd, r.fst))) := rfl
    rw [hLS]
    simp only [WithLp.prod_inner_apply, inner_sub_left,
      ContinuousLinearMap.adjoint_inner_left, inner_neg_left, inner_neg_right]
    change _ = ⟪w', r.fst⟫_ℝ + -⟪x', r.snd⟫_ℝ
    ring
  rw [← hadj_eq]
  exact VariationalAnalysis.adjoint_mem_innerFrechetNormalCone_preimage_of_hasFDerivAt hΨ_fd hv₁'

omit [FiniteDimensional ℝ W] in
/-- Inclusion `D̂^* S(w̄ | x̄)(x') ⊆ D^* S(w̄ | x̄)(x')` (Lemma 2.3). -/
theorem innerRegularCoderivative_stationarySet_subset_innerLimitingCoderivative_stationarySet
    (f₀ F : WithLp 2 (X × W) → ℝ) (wBar : W) (xBar x' : X) :
    VariationalAnalysis.innerRegularCoderivative (stationarySet f₀ F) wBar xBar x' ⊆
      VariationalAnalysis.innerLimitingCoderivative (stationarySet f₀ F) wBar xBar x' :=
  VariationalAnalysis.innerRegularCoderivative_subset_innerLimitingCoderivative _ _ _ _

private lemma isClosed_graph_partialNormalCone_of_hasMFCQAt {F : WithLp 2 (X × W) → ℝ}
    {p₀ : WithLp 2 (X × W)} {z₀ : X}
    (hF : ∀ᶠ q in 𝓝 p₀, ContDiffAt ℝ 1 F q) (hmfcq : HasMFCQAt F p₀) :
    ∃ W₀ ∈ 𝓝 (p₀, z₀), IsClosed (SetValuedMap.graph
      (fun q : WithLp 2 (X × W) ↦
        VariationalAnalysis.innerLimitingNormalCone (constraintSet F q.snd) q.fst) ∩ W₀) := by
  have hall : ∀ᶠ q in 𝓝 p₀, ContDiffAt ℝ 1 F q ∧ HasMFCQAt F q :=
    hF.and (eventually_hasMFCQAt_of_contDiffAt hF.self_of_nhds hmfcq)
  rcases Metric.mem_nhds_iff.1 hall with ⟨δ, hδ, hball⟩
  have hδ2 : 0 < δ / 2 := half_pos hδ
  refine ⟨Metric.closedBall p₀ (δ / 2) ×ˢ (Set.univ : Set X),
    by rw [nhds_prod_eq]; exact Filter.prod_mem_prod (Metric.closedBall_mem_nhds p₀ hδ2) univ_mem,
    isSeqClosed_iff_isClosed.1 fun seq lim hseq hlim ↦ ?_⟩
  have hlim_mem : lim ∈ Metric.closedBall p₀ (δ / 2) ×ˢ (Set.univ : Set X) :=
    (Metric.isClosed_closedBall.prod isClosed_univ).isSeqClosed (fun n ↦ (hseq n).2) hlim
  refine ⟨?_, hlim_mem⟩
  have hseq_ball : ∀ n, (seq n).1 ∈ Metric.ball p₀ δ := fun n ↦
    Metric.closedBall_subset_ball (half_lt_self hδ) (hseq n).2.1
  have hlim_ball : lim.1 ∈ Metric.ball p₀ δ :=
    Metric.closedBall_subset_ball (half_lt_self hδ) hlim_mem.1
  have hmem_n : ∀ n, F (seq n).1 ≤ 0 ∧ ∃ lam : ℝ, 0 ≤ lam ∧ lam * F (seq n).1 = 0 ∧
      lam • partialGradX F (seq n).1 = (seq n).2 := by
    intro n
    have h1 := (hseq n).1
    rw [SetValuedMap.mem_graph_iff] at h1
    have hp_le : F (seq n).1 ≤ 0 := by
      by_contra! hgt
      have hdisj : ∀ᶠ x' in 𝓝 (seq n).1.fst, x' ∉ constraintSet F (seq n).1.snd :=
        (((hball (hseq_ball n)).1.comp (seq n).1.fst
          ((WithLp.prodContinuousLinearEquiv 2 ℝ X W).symm.contDiff.comp
            (contDiff_id.prodMk contDiff_const)).contDiffAt).continuousAt.eventually
          (Ioi_mem_nhds hgt)).mono fun _ hx' hm ↦ (not_le_of_gt hx') hm
      obtain ⟨_, hyU, hyC⟩ := (mem_closure_iff_nhds.1
        (VariationalAnalysis.mem_closure_of_nonempty_limitingNormalCone ⟨_, h1⟩)) _ hdisj
      exact hyU hyC
    rw [innerLimitingNormalCone_constraintSet_eq_of_hasMFCQAt (hball (hseq_ball n)).1
      hp_le (hball (hseq_ball n)).2, mem_image] at h1
    rcases h1 with ⟨lam, hlam, heq⟩
    rw [mem_innerLimitingSubdiff_indicatorNonpos_iff] at hlam
    refine ⟨hp_le, lam, hlam.2.1, ?_, heq⟩
    rcases eq_or_lt_of_le hp_le with h0 | hlt
    · simp [h0]
    · simp [hlam.2.2 hlt]
  let lamSeq : ℕ → ℝ := fun n ↦ Classical.choose (hmem_n n).2
  have hlam_spec : ∀ n, 0 ≤ lamSeq n ∧ lamSeq n * F (seq n).1 = 0 ∧
      lamSeq n • partialGradX F (seq n).1 = (seq n).2 :=
    fun n ↦ Classical.choose_spec (hmem_n n).2
  have hq_tendsto : Tendsto (fun n ↦ (seq n).1) atTop (𝓝 lim.1) :=
    (continuous_fst.tendsto lim).comp hlim
  have hz_tendsto : Tendsto (fun n ↦ (seq n).2) atTop (𝓝 lim.2) :=
    (continuous_snd.tendsto lim).comp hlim
  have hF_lim_le : F lim.1 ≤ 0 := le_of_tendsto'
    ((hball hlim_ball).1.continuousAt.tendsto.comp hq_tendsto) (fun n ↦ (hmem_n n).1)
  have hbdd : ∃ M : ℝ, ∀ n, lamSeq n ∈ Set.Icc 0 M := by
    rcases eq_or_lt_of_le hF_lim_le with hF0 | hFlt
    · have hgx_ne : partialGradX F lim.1 ≠ 0 := (hball hlim_ball).2 hF0
      have hgx_cont : ContinuousAt (partialGradX F) lim.1 :=
        ((WithLp.fstL 2 ℝ X W).continuous.continuousAt.comp
          ((InnerProductSpace.toDual ℝ (WithLp 2 (X × W))).symm.continuous.continuousAt.comp
            ((hball hlim_ball).1.fderiv_right (m := 0) (by norm_num)).continuousAt)).congr
          (((hball hlim_ball).1.eventually (by decide)).mono fun _ hq ↦
            (partialGradX_eq_fst_gradient (hq.differentiableAt one_ne_zero)).symm)
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
        ((hgx_cont.norm.tendsto.comp hq_tendsto).eventually
          (Ioi_mem_nhds (half_lt_self (norm_pos_iff.2 hgx_ne))))
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
        ((hz_tendsto.norm).eventually (Iio_mem_nhds (lt_add_one ‖lim.2‖)))
      let N := max N₁ N₂
      let M0 := (‖lim.2‖ + 1) / (‖partialGradX F lim.1‖ / 2)
      refine ⟨max M0 ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ N)⟩
        lamSeq), fun n ↦ ⟨(hlam_spec n).1, ?_⟩⟩
      by_cases hn : n ≤ N
      · exact le_max_of_le_right (Finset.le_sup' lamSeq (Finset.mem_range.2 (Nat.lt_succ_of_le hn)))
      · push Not at hn
        have hnorm_eq : lamSeq n * ‖partialGradX F (seq n).1‖ = ‖(seq n).2‖ := by
          rw [← (hlam_spec n).2.2, norm_smul, Real.norm_of_nonneg (hlam_spec n).1]
        have hden : ‖partialGradX F lim.1‖ / 2 ≤ ‖partialGradX F (seq n).1‖ :=
          (hN₁ n ((le_max_left N₁ N₂).trans hn.le)).le
        have hnum : ‖(seq n).2‖ ≤ ‖lim.2‖ + 1 := (hN₂ n ((le_max_right N₁ N₂).trans hn.le)).le
        have hpos_d : 0 < ‖partialGradX F lim.1‖ / 2 := half_pos (norm_pos_iff.2 hgx_ne)
        refine le_max_of_le_left ((le_div_iff₀ hpos_d).2 ?_)
        nlinarith [hnorm_eq, hden, hnum, (hlam_spec n).1]
    · obtain ⟨N, hN⟩ := eventually_atTop.1
        (((hball hlim_ball).1.continuousAt.tendsto.comp hq_tendsto).eventually (Iio_mem_nhds hFlt))
      refine ⟨(Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ N)⟩ lamSeq,
        fun n ↦ ⟨(hlam_spec n).1, ?_⟩⟩
      by_cases hn : n ≤ N
      · exact Finset.le_sup' lamSeq (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
      · push Not at hn
        have hl0 : lamSeq n = 0 := (mul_eq_zero.1 (hlam_spec n).2.1).resolve_right (hN n hn.le).ne
        rw [hl0]
        exact le_trans (hlam_spec 0).1
          (Finset.le_sup' lamSeq (Finset.mem_range.2 (Nat.zero_lt_succ N)))
  rcases hbdd with ⟨M, hM⟩
  obtain ⟨lamBar, hlamBar_mem, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hM
  have hq_sub := hq_tendsto.comp hφ_mono.tendsto_atTop
  have hz_sub := hz_tendsto.comp hφ_mono.tendsto_atTop
  have hgx_lim : ContinuousAt (partialGradX F) lim.1 :=
    ((WithLp.fstL 2 ℝ X W).continuous.continuousAt.comp
      ((InnerProductSpace.toDual ℝ (WithLp 2 (X × W))).symm.continuous.continuousAt.comp
        ((hball hlim_ball).1.fderiv_right (m := 0) (by norm_num)).continuousAt)).congr
      (((hball hlim_ball).1.eventually (by decide)).mono fun _ hq ↦
        (partialGradX_eq_fst_gradient (hq.differentiableAt one_ne_zero)).symm)
  have hcomp_lim : lamBar * F lim.1 = 0 := tendsto_nhds_unique
    (hφ_lim.mul ((hball hlim_ball).1.continuousAt.tendsto.comp hq_sub))
    (tendsto_const_nhds.congr fun n ↦ ((hlam_spec (φ n)).2.1).symm)
  have heq_lim : lamBar • partialGradX F lim.1 = lim.2 := tendsto_nhds_unique
    (hφ_lim.smul (hgx_lim.tendsto.comp hq_sub))
    (hz_sub.congr fun n ↦ (hlam_spec (φ n)).2.2.symm)
  rw [SetValuedMap.mem_graph_iff,
    innerLimitingNormalCone_constraintSet_eq_of_hasMFCQAt (hball hlim_ball).1 hF_lim_le
      (hball hlim_ball).2, mem_image]
  refine ⟨lamBar, mem_innerLimitingSubdiff_indicatorNonpos_iff.2 ⟨hF_lim_le, hlamBar_mem.1, ?_⟩,
    heq_lim⟩
  intro hlt; exact (mul_eq_zero.1 hcomp_lim).resolve_right hlt.ne

/-- Lee–Yen limiting coderivative upper estimate `D^* S(w̄ | x̄)(x') ⊆ Γ(x')` under `(C1)`
(Lemma 2.3). -/
theorem innerLimitingCoderivative_stationarySet_subset_leeYenUpperEst_of_satisfiesC1
    {f₀ F : WithLp 2 (X × W) → ℝ} {xBar : X} {wBar : W}
    (hf₀ : ContDiffAt ℝ 2 f₀ (WithLp.toLp 2 (xBar, wBar)))
    (hF : ∀ᶠ q in 𝓝 (WithLp.toLp 2 (xBar, wBar)), ContDiffAt ℝ 1 F q)
    (hmfcq : HasMFCQAt F (WithLp.toLp 2 (xBar, wBar)))
    (hstat : xBar ∈ stationarySet f₀ F wBar)
    (hc1 : SatisfiesC1 f₀ F (WithLp.toLp 2 (xBar, wBar))) (x' : X) :
    VariationalAnalysis.innerLimitingCoderivative (stationarySet f₀ F) wBar xBar x' ⊆
      leeYenUpperEst f₀ F (WithLp.toLp 2 (xBar, wBar)) x' := by
  let p : WithLp 2 (X × W) := WithLp.toLp 2 (xBar, wBar)
  let M : WithLp 2 (X × W) → Set X := fun q ↦
    VariationalAnalysis.innerLimitingNormalCone (constraintSet F q.snd) q.fst
  let Ψ_S : WithLp 2 (W × X) → WithLp 2 (WithLp 2 (X × W) × X) := fun r ↦
    WithLp.toLp 2 (WithLp.toLp 2 (r.snd, r.fst),
      -partialGradX f₀ (WithLp.toLp 2 (r.snd, r.fst)))
  let swapL : WithLp 2 (W × X) →L[ℝ] WithLp 2 (X × W) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ X W).symm : (X × W) →L[ℝ] WithLp 2 (X × W)).comp
      (((WithLp.sndL 2 ℝ W X).prod (WithLp.fstL 2 ℝ W X)))
  let L_S : WithLp 2 (W × X) →L[ℝ] WithLp 2 (WithLp 2 (X × W) × X) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (X × W)) X).symm :
      (WithLp 2 (X × W) × X) →L[ℝ] WithLp 2 (WithLp 2 (X × W) × X)).comp
      (swapL.prod (-((fderiv ℝ (partialGradX f₀) p).comp swapL)))
  have hΨ_c1 : ContDiffAt ℝ 1 Ψ_S (WithLp.toLp 2 (wBar, xBar)) := by
    have hpg : ContDiffAt ℝ 1 (partialGradX f₀) (swapL (WithLp.toLp 2 (wBar, xBar))) :=
      contDiffAt_partialGradX hf₀
    have hg1 : ContDiffAt ℝ 1 (fun r : WithLp 2 (W × X) ↦ partialGradX f₀ (swapL r))
        (WithLp.toLp 2 (wBar, xBar)) :=
      hpg.comp (WithLp.toLp 2 (wBar, xBar)) swapL.contDiff.contDiffAt
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (X × W)) X).symm.contDiff.contDiffAt.comp
      (WithLp.toLp 2 (wBar, xBar)) (swapL.contDiff.contDiffAt.prodMk hg1.neg)
  have hΨ_fd : HasFDerivAt Ψ_S L_S (WithLp.toLp 2 (wBar, xBar)) := by
    have hsw : HasFDerivAt (fun r : WithLp 2 (W × X) ↦ WithLp.toLp 2 (r.snd, r.fst)) swapL
        (WithLp.toLp 2 (wBar, xBar)) :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ X W).symm.hasFDerivAt.comp _
        ((WithLp.sndL 2 ℝ W X).hasFDerivAt.prodMk (WithLp.fstL 2 ℝ W X).hasFDerivAt))
    have hg_fd := ((contDiffAt_partialGradX hf₀).differentiableAt one_ne_zero).hasFDerivAt.comp
      (WithLp.toLp 2 (wBar, xBar)) hsw
    have hpair := (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (X × W)) X).symm.hasFDerivAt.comp
      _ (hsw.prodMk hg_fd.neg)
    refine hpair.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  obtain ⟨W₀, hW₀, hW₀_closed⟩ :=
    isClosed_graph_partialNormalCone_of_hasMFCQAt (z₀ := -partialGradX f₀ p) hF hmfcq
  have hS_closed : ∃ W' ∈ 𝓝 (Ψ_S (WithLp.toLp 2 (wBar, xBar))),
      IsClosed ((WithLp.ofLp ⁻¹' SetValuedMap.graph M) ∩ W') := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (X × W)) X
    refine ⟨e ⁻¹' W₀, e.continuous.continuousAt.preimage_mem_nhds hW₀, ?_⟩
    exact hW₀_closed.preimage e.continuous
  have hCQ : ∀ η ∈ VariationalAnalysis.innerLimitingNormalCone
      (WithLp.ofLp ⁻¹' SetValuedMap.graph M) (Ψ_S (WithLp.toLp 2 (wBar, xBar))),
      ContinuousLinearMap.adjoint (fderiv ℝ Ψ_S (WithLp.toLp 2 (wBar, xBar))) η = 0 → η = 0 := by
    intro η hη hadj0
    rw [hΨ_fd.fderiv] at hadj0
    have hη_cod : η.fst ∈ VariationalAnalysis.innerLimitingCoderivative M p
        (-partialGradX f₀ p) (-η.snd) := by
      rw [VariationalAnalysis.mem_innerLimitingCoderivative_iff_mem_innerLimitingNormalCone_graph]
      have heq_η : (WithLp.toLp 2 (η.fst, -(-η.snd)) :
          WithLp 2 (WithLp 2 (X × W) × X)) = η :=
        WithLp.ofLp_injective 2 (Prod.ext rfl (neg_neg η.snd))
      rwa [heq_η]
    have hη_eq : η.fst = -ContinuousLinearMap.adjoint (fderiv ℝ (partialGradX f₀) p) (-η.snd) := by
      refine ext_inner_right ℝ fun q ↦ ?_
      have h1 := congrArg (fun r ↦ ⟪r, WithLp.toLp 2 (q.snd, q.fst)⟫_ℝ) hadj0
      rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left] at h1
      simp only [WithLp.prod_inner_apply] at h1
      rw [inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
      have hq_id : WithLp.toLp 2 ((WithLp.toLp 2 (q.snd, q.fst)).snd,
          (WithLp.toLp 2 (q.snd, q.fst)).fst) = q := WithLp.ofLp_injective 2 rfl
      change ⟪η.fst, WithLp.toLp 2 ((WithLp.toLp 2 (q.snd, q.fst)).snd,
          (WithLp.toLp 2 (q.snd, q.fst)).fst)⟫_ℝ +
        ⟪η.snd, -fderiv ℝ (partialGradX f₀) p (WithLp.toLp 2 ((WithLp.toLp 2 (q.snd, q.fst)).snd,
          (WithLp.toLp 2 (q.snd, q.fst)).fst))⟫_ℝ = 0 at h1
      rw [hq_id, inner_neg_right] at h1
      rw [inner_neg_left]
      linarith
    have hv0 : -η.snd = 0 := hc1 (-η.snd) (hη_eq ▸ hη_cod)
    have hη_snd0 : η.snd = 0 := neg_eq_zero.1 hv0
    have hη_fst0 : η.fst = 0 := by rw [hη_eq, hv0, map_zero, neg_zero]
    exact WithLp.ofLp_injective 2 (Prod.ext hη_fst0 hη_snd0)
  intro w' hw'
  rw [VariationalAnalysis.mem_innerLimitingCoderivative_iff_mem_innerLimitingNormalCone_graph]
    at hw'
  have hpre_eq : Ψ_S ⁻¹' (WithLp.ofLp ⁻¹' SetValuedMap.graph M) =
      WithLp.ofLp ⁻¹' SetValuedMap.graph (stationarySet f₀ F) := by
    ext r; rfl
  rw [← hpre_eq] at hw'
  have hmem_pre := VariationalAnalysis.innerLimitingNormalCone_preimage_subset_of_contDiffAt
    hΨ_c1 (by exact hstat) hS_closed hCQ hw'
  rcases hmem_pre with ⟨η, hη, hadj⟩
  rw [hΨ_fd.fderiv] at hadj
  rw [mem_leeYenUpperEst_iff]
  refine ⟨-η.snd, ?_⟩
  rw [VariationalAnalysis.mem_innerLimitingCoderivative_iff_mem_innerLimitingNormalCone_graph]
  have h_eq : (WithLp.toLp 2 (WithLp.toLp 2 (-x', w') -
      ContinuousLinearMap.adjoint (fderiv ℝ (partialGradX f₀) p) (-η.snd), -(-η.snd)) :
      WithLp 2 (WithLp 2 (X × W) × X)) = η := by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ (neg_neg _))
    refine ext_inner_right ℝ fun q ↦ ?_
    have h1 := congrArg (fun r ↦ ⟪r, WithLp.toLp 2 (q.snd, q.fst)⟫_ℝ) hadj
    rw [ContinuousLinearMap.adjoint_inner_left] at h1
    simp only [WithLp.prod_inner_apply] at h1
    have hq_id : WithLp.toLp 2 ((WithLp.toLp 2 (q.snd, q.fst)).snd,
        (WithLp.toLp 2 (q.snd, q.fst)).fst) = q := WithLp.ofLp_injective 2 rfl
    change ⟪η.fst, WithLp.toLp 2 ((WithLp.toLp 2 (q.snd, q.fst)).snd,
        (WithLp.toLp 2 (q.snd, q.fst)).fst)⟫_ℝ +
      ⟪η.snd, -fderiv ℝ (partialGradX f₀) p (WithLp.toLp 2 ((WithLp.toLp 2 (q.snd, q.fst)).snd,
        (WithLp.toLp 2 (q.snd, q.fst)).fst))⟫_ℝ = ⟪w', q.snd⟫_ℝ + ⟪-x', q.fst⟫_ℝ at h1
    rw [hq_id, inner_neg_right] at h1
    simp only [inner_sub_left, WithLp.prod_inner_apply,
      ContinuousLinearMap.adjoint_inner_left]
    change ⟪-x', q.fst⟫_ℝ + ⟪w', q.snd⟫_ℝ - ⟪-η.snd, fderiv ℝ (partialGradX f₀) p q⟫_ℝ =
      ⟪η.fst, q⟫_ℝ
    simp only [inner_neg_left] at h1 ⊢
    linarith
  rwa [h_eq]

/-- Levy–Mordukhovich upper coderivative estimate under `(C0)` and `MFCQ` (Lemma 2.2). -/
theorem innerLimitingCoderivative_stationarySet_subset_of_satisfiesC0
    {f₀ F : WithLp 2 (X × W) → ℝ} {xBar : X} {wBar : W}
    (hf₀ : ContDiffAt ℝ 2 f₀ (WithLp.toLp 2 (xBar, wBar)))
    (hF : ∀ᶠ q in 𝓝 (WithLp.toLp 2 (xBar, wBar)), ContDiffAt ℝ 2 F q)
    (hmfcq : HasMFCQAt F (WithLp.toLp 2 (xBar, wBar)))
    (hstat : xBar ∈ stationarySet f₀ F wBar)
    (hc0 : SatisfiesC0 f₀ F (WithLp.toLp 2 (xBar, wBar))) (x' : X) :
    VariationalAnalysis.innerLimitingCoderivative (stationarySet f₀ F) wBar xBar x' ⊆
      {w' : W | ∃ v₁' : X, WithLp.toLp 2 (-x', w') -
        fderiv ℝ (gradient f₀) (WithLp.toLp 2 (xBar, wBar)) (WithLp.toLp 2 (v₁', (0 : W))) ∈
          omega2 f₀ F (WithLp.toLp 2 (xBar, wBar)) v₁'} := by
  let p : WithLp 2 (X × W) := WithLp.toLp 2 (xBar, wBar)
  have hF2 : ContDiffAt ℝ 2 F p := hF.self_of_nhds
  have hF1_ev : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 1 F q := hF.mono fun _ hq ↦ hq.of_le one_le_two
  have hc1 : SatisfiesC1 f₀ F p :=
    (satisfiesC1_iff_satisfiesC0_of_hasMFCQAt hf₀ hF2 hmfcq hstat).2 hc0
  intro w' hw'
  have hmem := innerLimitingCoderivative_stationarySet_subset_leeYenUpperEst_of_satisfiesC1
    hf₀ hF1_ev hmfcq hstat hc1 x' hw'
  rcases mem_leeYenUpperEst_iff.1 hmem with ⟨v₁', hv₁'⟩
  rw [innerLimitingCoderivative_partialSubdiffX_eq_omega2_of_hasMFCQAt hF2 hmfcq hstat v₁',
    adjoint_fderiv_partialGradX_apply hf₀ v₁',
    ← fderiv_gradient_apply_fst_zero hf₀ v₁'] at hv₁'
  exact ⟨v₁', hv₁'⟩

end CoderivativeBounds

end Papers.arxiv_1811_05144
