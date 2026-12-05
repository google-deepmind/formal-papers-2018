module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Duong Thi Kim Huyen, Jen-Chih Yao, and Nguyen Dong Yen, "Sensitivity Analysis of a Stationary Point
Set Map under Total Perturbations. Part 1: Lipschitzian Stability", arXiv:1811.05144 (v1),
https://arxiv.org/abs/1811.05144 (DOI: 10.1007/s10957-018-1294-5). Original paper copyright (c)
2018 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1811_05144.CoderivativeCalculus

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Degenerate Boundary Points (`arXiv:1811.05144v1`, Section 4)

Necessary and sufficient conditions for local Lipschitz-likeness of the stationary point set map
`S(w)` at a degenerate boundary point `F(x̄, w̄) = 0` with `MFCQ` and null Lagrange multiplier
`λ = 0`:

- Exact piecewise formulas for `Ω₁(0, v')` and `Ω₂(v₁')` (eq. (24)).
- Sufficiency of `DegCQ` (`ker A'₁ ∩ ker A'₂ = {0}`) for regularity condition `(C0)` (eq. (25)).
- Exact piecewise description of the upper estimate `Γ(x')` (eq. (26)) and Qui's Fréchet
  coderivative lower estimate `Γ̂(x')` across `ker ∇_x F(x̄, w̄) × ℝ`, `Δ₁`, `Δ₂`, and `Δ₃`.
- **Theorem 4.2**: necessary condition `DegNecCond` (`(a)`, eq. (31)) and sufficient condition
  `DegSuffCond` (`(b)`, eq. (30)).

## Source correspondence

Anchored to `Huyen_Yao_Yen_P1_181113.tex` (`arXiv:1811.05144v1`, Section 4, degenerate boundary
case): eqs. (24)–(31) and Theorem 4.2.
-/

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace

namespace Papers.arxiv_1811_05144

section DegenerateBoundary

variable {X W : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- At `F(p) = 0` and `λ = 0`, `Ω₁(0, v') = {γ ∇F(p) | γ ∈ ℝ}` when `⟨∇F(p), v'⟩ = 0`. -/
theorem omega1_eq_of_zero_of_inner_eq_zero {F : WithLp 2 (X × W) → ℝ} {p v' : WithLp 2 (X × W)}
    (hp0 : F p = 0) (hinner : ⟪gradient F p, v'⟫_ℝ = 0) :
    omega1 F p 0 v' = range (fun γ : ℝ ↦ γ • gradient F p) := by
  rw [omega1_def, indicatorNonpos_def, hp0, hinner,
    VariationalAnalysis.innerSecondOrderSubdiff_charIndicator_Iic_zero_zero_eq_zero,
    image_univ]

/-- At `F(p) = 0` and `λ = 0`, `Ω₁(0, v') = {γ ∇F(p) | 0 ≤ γ}` when `0 < ⟨∇F(p), v'⟩`. -/
theorem omega1_eq_of_zero_of_inner_pos {F : WithLp 2 (X × W) → ℝ} {p v' : WithLp 2 (X × W)}
    (hp0 : F p = 0) (hinner : 0 < ⟪gradient F p, v'⟫_ℝ) :
    omega1 F p 0 v' = (fun γ : ℝ ↦ γ • gradient F p) '' Set.Ici 0 := by
  rw [omega1_def, indicatorNonpos_def, hp0,
    VariationalAnalysis.innerSecondOrderSubdiff_charIndicator_Iic_zero_zero_of_pos hinner]

/-- At `F(p) = 0` and `λ = 0`, `Ω₁(0, v') = {0}` when `⟨∇F(p), v'⟩ < 0`. -/
theorem omega1_eq_of_zero_of_inner_neg {F : WithLp 2 (X × W) → ℝ} {p v' : WithLp 2 (X × W)}
    (hp0 : F p = 0) (hinner : ⟪gradient F p, v'⟫_ℝ < 0) :
    omega1 F p 0 v' = {0} := by
  rw [omega1_def, indicatorNonpos_def, hp0,
    VariationalAnalysis.innerSecondOrderSubdiff_charIndicator_Iic_zero_zero_of_neg hinner,
    image_singleton, zero_smul]

omit [FiniteDimensional ℝ W] in
private lemma isLagrangeMultiplierAt_eq_zero_of_deg {f₀ F : WithLp 2 (X × W) → ℝ}
    {p : WithLp 2 (X × W)} {yBar : ℝ}
    (hF : ContDiffAt ℝ 1 F p) (hmfcq : HasMFCQAt F p)
    (hmult : IsLagrangeMultiplierAt f₀ F p 0) (hyBar : IsLagrangeMultiplierAt f₀ F p yBar) :
    yBar = 0 := by
  have hstat : p.fst ∈ stationarySet f₀ F p.snd := by
    rw [mem_stationarySet_iff]
    change -partialGradX f₀ p ∈
      VariationalAnalysis.innerLimitingNormalCone (constraintSet F p.snd) p.fst
    rw [innerLimitingNormalCone_constraintSet_eq_of_hasMFCQAt hF
      (mem_innerLimitingSubdiff_indicatorNonpos_iff.1 hmult.1).1 hmfcq, mem_image]
    exact ⟨0, hmult.1, eq_neg_of_add_eq_zero_right hmult.2⟩
  obtain ⟨_, _, huniq⟩ := existsUnique_lagrangeMultiplier_of_mem_stationarySet_of_hasMFCQAt
    hF hmfcq hstat
  exact (huniq yBar hyBar).trans (huniq 0 hmult).symm

private lemma zero_mem_innerLimitingSubdiff_compositeIndicator_of_deg
    {F : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)}
    (hF : ContDiffAt ℝ 2 F p) (hp0 : F p = 0) (hmfcq : HasMFCQAt F p)
    (hmult : (0 : ℝ) ∈ VariationalAnalysis.innerLimitingSubdiff indicatorNonpos (F p)) :
    (0 : WithLp 2 (X × W)) ∈ VariationalAnalysis.innerLimitingSubdiff (compositeIndicator F) p := by
  rw [innerLimitingSubdiff_compositeIndicator_eq_of_hasMFCQAt (hF.of_le one_le_two) hp0.le hmfcq,
    mem_image]
  exact ⟨0, hmult, zero_smul _ _⟩

private lemma inner_gradient_fst_zero_eq {F : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)}
    (hF : ContDiffAt ℝ 2 F p) (v₁' : X) :
    ⟪gradient F p, WithLp.toLp 2 (v₁', (0 : W))⟫_ℝ = ⟪partialGradX F p, v₁'⟫_ℝ := by
  rw [gradient_eq_toLp_partialGrad ((hF.of_le one_le_two).differentiableAt one_ne_zero),
    WithLp.prod_inner_apply, inner_zero_right, add_zero]

private lemma mem_omega2_iff_mem_omega1_of_deg {f₀ F : WithLp 2 (X × W) → ℝ}
    {p : WithLp 2 (X × W)} {v₁' : X}
    (hF : ContDiffAt ℝ 2 F p) (hp0 : F p = 0) (hmfcq : HasMFCQAt F p)
    (hmult : IsLagrangeMultiplierAt f₀ F p 0) (u : WithLp 2 (X × W)) :
    u ∈ omega2 f₀ F p v₁' ↔ u ∈ omega1 F p 0 (WithLp.toLp 2 (v₁', (0 : W))) := by
  have hF1 : ContDiffAt ℝ 1 F p := hF.of_le one_le_two
  have h0_sub := zero_mem_innerLimitingSubdiff_compositeIndicator_of_deg hF hp0 hmfcq hmult.1
  rw [mem_omega2_iff]
  constructor
  · rintro ⟨yBar, hyBar, hu⟩
    have hy_eq : yBar = 0 := isLagrangeMultiplierAt_eq_zero_of_deg hF1 hmfcq hmult hyBar
    subst yBar
    rw [zero_smul,
      innerSecondOrderSubdiff_compositeIndicator_eq_of_hasMFCQAt hF hp0.le hmfcq h0_sub] at hu
    simp only [mem_iUnion, mem_image, exists_prop] at hu
    rcases hu with ⟨y, ⟨_, hy_grad⟩, w, hw_om, rfl⟩
    have hy0 : y = 0 := by
      have hFgrad : gradient F p ≠ 0 := fun h0 ↦ hmfcq hp0 <| by
        rw [partialGradX_eq_fst_gradient (hF1.differentiableAt one_ne_zero), h0]; rfl
      exact (smul_eq_zero.1 hy_grad).resolve_right hFgrad
    subst y
    simpa [zero_smul, zero_add] using hw_om
  · intro hu_om
    refine ⟨0, hmult, ?_⟩
    rw [zero_smul,
      innerSecondOrderSubdiff_compositeIndicator_eq_of_hasMFCQAt hF hp0.le hmfcq h0_sub]
    simp only [mem_iUnion, mem_image, exists_prop]
    exact ⟨0, ⟨hmult.1, zero_smul _ _⟩, u, hu_om, by simp⟩

/-- Exact formula for `Ω₂(v₁')` in the degenerate boundary case `F(p) = 0`, `λ = 0`,
`⟨∇_x F(p), v₁'⟩ = 0` (eq. (24)). -/
theorem omega2_eq_of_deg_of_inner_eq_zero {f₀ F : WithLp 2 (X × W) → ℝ}
    {p : WithLp 2 (X × W)} {v₁' : X}
    (hF : ContDiffAt ℝ 2 F p) (hp0 : F p = 0) (hmfcq : HasMFCQAt F p)
    (hmult : IsLagrangeMultiplierAt f₀ F p 0) (hinner : ⟪partialGradX F p, v₁'⟫_ℝ = 0) :
    omega2 f₀ F p v₁' =
      range (fun γ : ℝ ↦ WithLp.toLp 2 (γ • partialGradX F p, γ • partialGradW F p)) := by
  have hinner_full : ⟪gradient F p, WithLp.toLp 2 (v₁', (0 : W))⟫_ℝ = 0 :=
    (inner_gradient_fst_zero_eq hF v₁').trans hinner
  ext u
  rw [mem_omega2_iff_mem_omega1_of_deg hF hp0 hmfcq hmult,
    omega1_eq_of_zero_of_inner_eq_zero hp0 hinner_full]
  simp only [mem_range,
    gradient_eq_toLp_partialGrad ((hF.of_le one_le_two).differentiableAt one_ne_zero)]
  exact exists_congr fun _ ↦
    iff_of_eq (congrArg (· = u) (WithLp.ofLp_injective 2 (Prod.ext rfl rfl)))

/-- Exact formula for `Ω₂(v₁')` in the degenerate boundary case `F(p) = 0`, `λ = 0`,
`0 < ⟨∇_x F(p), v₁'⟩` (eq. (24)). -/
theorem omega2_eq_of_deg_of_inner_pos {f₀ F : WithLp 2 (X × W) → ℝ}
    {p : WithLp 2 (X × W)} {v₁' : X}
    (hF : ContDiffAt ℝ 2 F p) (hp0 : F p = 0) (hmfcq : HasMFCQAt F p)
    (hmult : IsLagrangeMultiplierAt f₀ F p 0) (hinner : 0 < ⟪partialGradX F p, v₁'⟫_ℝ) :
    omega2 f₀ F p v₁' =
      (fun γ : ℝ ↦ WithLp.toLp 2 (γ • partialGradX F p, γ • partialGradW F p)) '' Set.Ici 0 := by
  have hinner_full : 0 < ⟪gradient F p, WithLp.toLp 2 (v₁', (0 : W))⟫_ℝ := by
    rwa [inner_gradient_fst_zero_eq hF v₁']
  ext u
  rw [mem_omega2_iff_mem_omega1_of_deg hF hp0 hmfcq hmult,
    omega1_eq_of_zero_of_inner_pos hp0 hinner_full]
  simp only [mem_image, Set.mem_Ici,
    gradient_eq_toLp_partialGrad ((hF.of_le one_le_two).differentiableAt one_ne_zero)]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦
    iff_of_eq (congrArg (· = u) (WithLp.ofLp_injective 2 (Prod.ext rfl rfl)))

/-- Exact formula for `Ω₂(v₁')` in the degenerate boundary case `F(p) = 0`, `λ = 0`,
`⟨∇_x F(p), v₁'⟩ < 0` (eq. (24)). -/
theorem omega2_eq_of_deg_of_inner_neg {f₀ F : WithLp 2 (X × W) → ℝ}
    {p : WithLp 2 (X × W)} {v₁' : X}
    (hF : ContDiffAt ℝ 2 F p) (hp0 : F p = 0) (hmfcq : HasMFCQAt F p)
    (hmult : IsLagrangeMultiplierAt f₀ F p 0) (hinner : ⟪partialGradX F p, v₁'⟫_ℝ < 0) :
    omega2 f₀ F p v₁' = {0} := by
  have hinner_full : ⟪gradient F p, WithLp.toLp 2 (v₁', (0 : W))⟫_ℝ < 0 := by
    rwa [inner_gradient_fst_zero_eq hF v₁']
  ext u
  rw [mem_omega2_iff_mem_omega1_of_deg hF hp0 hmfcq hmult,
    omega1_eq_of_zero_of_inner_neg hp0 hinner_full]

/-- In the degenerate boundary case `F(p) = 0`, `λ = 0`, `DegCQ` (`ker A'₁ ∩ ker A'₂ = {0}`)
implies regularity condition `(C0)` (eq. (25)). -/
theorem satisfiesC0_of_degCQ {f₀ F : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)}
    (hf₀ : ContDiffAt ℝ 2 f₀ p) (hF : ContDiffAt ℝ 2 F p) (hp0 : F p = 0) (hmfcq : HasMFCQAt F p)
    (hmult : IsLagrangeMultiplierAt f₀ F p 0) (hcq : DegCQ f₀ F p) :
    SatisfiesC0 f₀ F p := by
  rw [satisfiesC0_iff]
  intro v₁' hv₁'
  have hex_γ : ∃ γ : ℝ, WithLp.toLp 2 (v₁', γ) ∈
      LinearMap.ker (degMatA1 f₀ F p).toLinearMap ⊓
        LinearMap.ker (degMatA2 f₀ F p).toLinearMap := by
    rcases lt_trichotomy ⟪partialGradX F p, v₁'⟫_ℝ 0 with hneg | hzero | hpos
    · rw [omega2_eq_of_deg_of_inner_neg hF hp0 hmfcq hmult hneg, mem_singleton_iff, neg_eq_zero,
        fderiv_gradient_apply_fst_zero hf₀ v₁'] at hv₁'
      refine ⟨0, Submodule.mem_inf.2 ⟨?_, ?_⟩⟩
      · simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, degMatA1_apply]
        change hessianXX f₀ p v₁' + (0 : ℝ) • partialGradX F p = 0
        rw [zero_smul, add_zero]
        exact congrArg (fun r : WithLp 2 (X × W) ↦ r.fst) hv₁'
      · simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, degMatA2_apply]
        change hessianWX f₀ p v₁' + (0 : ℝ) • partialGradW F p = 0
        rw [zero_smul, add_zero]
        exact congrArg (fun r : WithLp 2 (X × W) ↦ r.snd) hv₁'
    · rw [omega2_eq_of_deg_of_inner_eq_zero hF hp0 hmfcq hmult hzero, mem_range] at hv₁'
      rcases hv₁' with ⟨γ, hγ⟩
      rw [fderiv_gradient_apply_fst_zero hf₀ v₁'] at hγ
      have h1 : γ • partialGradX F p = -hessianXX f₀ p v₁' :=
        congrArg (fun r : WithLp 2 (X × W) ↦ r.fst) hγ
      have h2 : γ • partialGradW F p = -hessianWX f₀ p v₁' :=
        congrArg (fun r : WithLp 2 (X × W) ↦ r.snd) hγ
      refine ⟨γ, Submodule.mem_inf.2 ⟨?_, ?_⟩⟩
      · simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, degMatA1_apply]
        change hessianXX f₀ p v₁' + γ • partialGradX F p = 0
        rw [h1]
        abel
      · simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, degMatA2_apply]
        change hessianWX f₀ p v₁' + γ • partialGradW F p = 0
        rw [h2]
        abel
    · rw [omega2_eq_of_deg_of_inner_pos hF hp0 hmfcq hmult hpos, mem_image] at hv₁'
      rcases hv₁' with ⟨γ, _, hγ⟩
      rw [fderiv_gradient_apply_fst_zero hf₀ v₁'] at hγ
      have h1 : γ • partialGradX F p = -hessianXX f₀ p v₁' :=
        congrArg (fun r : WithLp 2 (X × W) ↦ r.fst) hγ
      have h2 : γ • partialGradW F p = -hessianWX f₀ p v₁' :=
        congrArg (fun r : WithLp 2 (X × W) ↦ r.snd) hγ
      refine ⟨γ, Submodule.mem_inf.2 ⟨?_, ?_⟩⟩
      · simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, degMatA1_apply]
        change hessianXX f₀ p v₁' + γ • partialGradX F p = 0
        rw [h1]
        abel
      · simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, degMatA2_apply]
        change hessianWX f₀ p v₁' + γ • partialGradW F p = 0
        rw [h2]
        abel
  rcases hex_γ with ⟨γ, hmem⟩
  rw [degCQ_iff, Submodule.eq_bot_iff] at hcq
  exact congrArg (fun r : WithLp 2 (X × ℝ) ↦ r.fst) (hcq _ hmem)

/-- Exact piecewise description of `Γ(x')` in the degenerate boundary case `F(p) = 0`, `λ = 0`. -/
theorem leeYenUpperEst_eq_of_deg {f₀ F : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)}
    (hf₀ : ContDiffAt ℝ 2 f₀ p) (hF : ContDiffAt ℝ 2 F p) (hp0 : F p = 0) (hmfcq : HasMFCQAt F p)
    (hmult : IsLagrangeMultiplierAt f₀ F p 0) (x' : X) :
    leeYenUpperEst f₀ F p x' =
      {w' : W |
        (∃ q ∈ tangentGradXSubspace F p,
          degMatA1 f₀ F p q = -x' ∧ degMatA2 f₀ F p q = w') ∨
        (∃ q ∈ degConeDelta1 F p,
          degMatA1 f₀ F p q = -x' ∧ degMatA2 f₀ F p q = w') ∨
        (∃ v₁' ∈ degConeDelta2 F p,
          hessianXX f₀ p v₁' = -x' ∧ hessianWX f₀ p v₁' = w')} := by
  have hF1 : ContDiffAt ℝ 1 F p := hF.of_le one_le_two
  have hstat : p.fst ∈ stationarySet f₀ F p.snd := by
    rw [mem_stationarySet_iff]
    change -partialGradX f₀ p ∈
      VariationalAnalysis.innerLimitingNormalCone (constraintSet F p.snd) p.fst
    rw [innerLimitingNormalCone_constraintSet_eq_of_hasMFCQAt hF1 hp0.le hmfcq, mem_image]
    exact ⟨0, hmult.1, eq_neg_of_add_eq_zero_right hmult.2⟩
  ext w'
  simp only [mem_leeYenUpperEst_iff,
    innerLimitingCoderivative_partialSubdiffX_eq_omega2_of_hasMFCQAt hF hmfcq hstat,
    adjoint_fderiv_partialGradX_apply hf₀, mem_ofPred_eq, mem_tangentGradXSubspace_iff,
    mem_degConeDelta1_iff, mem_degConeDelta2_iff, degMatA1_apply, degMatA2_apply]
  constructor
  · rintro ⟨v₁', hv₁'⟩
    rcases lt_trichotomy ⟪partialGradX F p, v₁'⟫_ℝ 0 with hneg | hzero | hpos
    · rw [omega2_eq_of_deg_of_inner_neg hF hp0 hmfcq hmult hneg, mem_singleton_iff, sub_eq_zero]
        at hv₁'
      exact Or.inr (Or.inr ⟨v₁', hneg,
        (congrArg (fun r : WithLp 2 (X × W) ↦ r.fst) hv₁').symm,
        (congrArg (fun r : WithLp 2 (X × W) ↦ r.snd) hv₁').symm⟩)
    · rw [omega2_eq_of_deg_of_inner_eq_zero hF hp0 hmfcq hmult hzero, mem_range] at hv₁'
      rcases hv₁' with ⟨γ, hγ⟩
      have h1 : γ • partialGradX F p = -x' - hessianXX f₀ p v₁' :=
        congrArg (fun r : WithLp 2 (X × W) ↦ r.fst) hγ
      have h2 : γ • partialGradW F p = w' - hessianWX f₀ p v₁' :=
        congrArg (fun r : WithLp 2 (X × W) ↦ r.snd) hγ
      refine Or.inl ⟨WithLp.toLp 2 (v₁', γ), hzero, ?_, ?_⟩
      · change hessianXX f₀ p v₁' + γ • partialGradX F p = -x'; rw [h1]; abel
      · change hessianWX f₀ p v₁' + γ • partialGradW F p = w'; rw [h2]; abel
    · rw [omega2_eq_of_deg_of_inner_pos hF hp0 hmfcq hmult hpos, mem_image] at hv₁'
      rcases hv₁' with ⟨γ, hγ, hγ_eq⟩
      have h1 : γ • partialGradX F p = -x' - hessianXX f₀ p v₁' :=
        congrArg (fun r : WithLp 2 (X × W) ↦ r.fst) hγ_eq
      have h2 : γ • partialGradW F p = w' - hessianWX f₀ p v₁' :=
        congrArg (fun r : WithLp 2 (X × W) ↦ r.snd) hγ_eq
      refine Or.inr (Or.inl ⟨WithLp.toLp 2 (v₁', γ), ⟨hpos, hγ⟩, ?_, ?_⟩)
      · change hessianXX f₀ p v₁' + γ • partialGradX F p = -x'; rw [h1]; abel
      · change hessianWX f₀ p v₁' + γ • partialGradW F p = w'; rw [h2]; abel
  · rintro (⟨q, htan, ha1, ha2⟩ | ⟨q, ⟨hpos, hγ⟩, ha1, ha2⟩ | ⟨v₁', hneg, hxx, hwx⟩)
    · refine ⟨q.fst, ?_⟩
      rw [omega2_eq_of_deg_of_inner_eq_zero hF hp0 hmfcq hmult htan, mem_range]
      refine ⟨q.snd, WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)⟩
      · change q.snd • partialGradX F p = -x' - hessianXX f₀ p q.fst; rw [← ha1]; abel
      · change q.snd • partialGradW F p = w' - hessianWX f₀ p q.fst; rw [← ha2]; abel
    · refine ⟨q.fst, ?_⟩
      rw [omega2_eq_of_deg_of_inner_pos hF hp0 hmfcq hmult hpos, mem_image]
      refine ⟨q.snd, hγ, WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)⟩
      · change q.snd • partialGradX F p = -x' - hessianXX f₀ p q.fst; rw [← ha1]; abel
      · change q.snd • partialGradW F p = w' - hessianWX f₀ p q.fst; rw [← ha2]; abel
    · refine ⟨v₁', ?_⟩
      rw [omega2_eq_of_deg_of_inner_neg hF hp0 hmfcq hmult hneg, mem_singleton_iff, sub_eq_zero]
      exact WithLp.ofLp_injective 2 (Prod.ext hxx.symm hwx.symm)

/-- Exact formula for Qui's Fréchet coderivative lower estimate `Γ̂(x')` in the degenerate
boundary case `F(p) = 0`, `λ = 0` (Theorem 4.2). -/
theorem leeYenLowerEst_eq_of_deg {f₀ F : WithLp 2 (X × W) → ℝ} {p : WithLp 2 (X × W)}
    (hf₀ : ContDiffAt ℝ 2 f₀ p) (hF : ContDiffAt ℝ 2 F p) (hp0 : F p = 0) (hmfcq : HasMFCQAt F p)
    (hmult : IsLagrangeMultiplierAt f₀ F p 0) (x' : X) :
    leeYenLowerEst f₀ F p x' =
      {w' : W | ∃ q ∈ degConeDelta3 F p,
        degMatA1 f₀ F p q = -x' ∧ degMatA2 f₀ F p q = w'} := by
  have hneg : -partialGradX f₀ p = (0 : ℝ) • partialGradX F p :=
    (eq_neg_of_add_eq_zero_right hmult.2).symm
  ext w'
  simp only [mem_leeYenLowerEst_iff, hneg,
    innerRegularCoderivative_partialSubdiffX_eq_of_hasMFCQAt hF hp0.le hmfcq hmult.1,
    adjoint_fderiv_partialGradX_apply hf₀, mem_ofPred_eq, mem_degConeDelta3_iff,
    degMatA1_apply, degMatA2_apply]
  constructor
  · rintro ⟨v₁', ξ₁, hξ₁, heq⟩
    rw [VariationalAnalysis.mem_innerRegularCoderivative_iff_mem_innerFrechetNormalCone_graph]
      at hξ₁
    have hcone := (VariationalAnalysis.mem_innerFrechetNormalCone_graph_subdiff_Iic_zero_zero _).1
      (hp0 ▸ hξ₁)
    have hξ_nn : 0 ≤ ξ₁ := hcone.1
    have hinner_nn : 0 ≤ ⟪partialGradX F p, v₁'⟫_ℝ := by
      have h2 : -⟪partialGradX F p, v₁'⟫_ℝ ≤ 0 := hcone.2
      linarith
    have h1 : -x' - hessianXX f₀ p v₁' = ξ₁ • partialGradX F p := by
      simpa using congrArg (fun r : WithLp 2 (X × W) ↦ r.fst) heq
    have h2 : w' - hessianWX f₀ p v₁' = ξ₁ • partialGradW F p := by
      simpa using congrArg (fun r : WithLp 2 (X × W) ↦ r.snd) heq
    refine ⟨WithLp.toLp 2 (v₁', ξ₁), ⟨hinner_nn, hξ_nn⟩, ?_, ?_⟩
    · change hessianXX f₀ p v₁' + ξ₁ • partialGradX F p = -x'; rw [← h1]; abel
    · change hessianWX f₀ p v₁' + ξ₁ • partialGradW F p = w'; rw [← h2]; abel
  · rintro ⟨q, ⟨hinner_nn, hγ_nn⟩, ha1, ha2⟩
    refine ⟨q.fst, q.snd, ?_, WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)⟩
    · rw [VariationalAnalysis.mem_innerRegularCoderivative_iff_mem_innerFrechetNormalCone_graph]
      change WithLp.toLp 2 (q.snd, -⟪partialGradX F p, q.fst⟫_ℝ) ∈
        VariationalAnalysis.innerFrechetNormalCone
          (WithLp.ofLp ⁻¹' SetValuedMap.graph
            (VariationalAnalysis.innerLimitingSubdiff
              (VariationalAnalysis.charIndicator (Set.Iic 0))))
          (WithLp.toLp 2 (F p, 0))
      rw [hp0, VariationalAnalysis.mem_innerFrechetNormalCone_graph_subdiff_Iic_zero_zero]
      exact ⟨hγ_nn, by change -⟪partialGradX F p, q.fst⟫_ℝ ≤ 0; linarith⟩
    · change -x' - hessianXX f₀ p q.fst = q.snd • partialGradX F p + 0 • hessianXX F p q.fst
      rw [zero_smul, add_zero, ← ha1]; abel
    · change w' - hessianWX f₀ p q.fst = q.snd • partialGradW F p + 0 • hessianWX F p q.fst
      rw [zero_smul, add_zero, ← ha2]; abel

/-- **Theorem 4.2(a)**: at a degenerate boundary point `F(x̄, w̄) = 0`, `λ = 0`, if `S` is locally
Lipschitz-like around `(w̄, x̄)`, then `ker A'₁ ∩ Δ₃ ⊆ ker A'₂` (`DegNecCond`, eq. (31)). -/
theorem degNecCond_of_hasAubinPropertyAt_stationarySet_of_deg
    {f₀ F : WithLp 2 (X × W) → ℝ} {xBar : X} {wBar : W}
    (hf₀ : ContDiffAt ℝ 2 f₀ (WithLp.toLp 2 (xBar, wBar)))
    (hF : ContDiffAt ℝ 2 F (WithLp.toLp 2 (xBar, wBar)))
    (hp0 : F (WithLp.toLp 2 (xBar, wBar)) = 0)
    (hmfcq : HasMFCQAt F (WithLp.toLp 2 (xBar, wBar)))
    (hmult : IsLagrangeMultiplierAt f₀ F (WithLp.toLp 2 (xBar, wBar)) 0)
    (haub : VariationalAnalysis.HasAubinPropertyAt (stationarySet f₀ F) wBar xBar) :
    DegNecCond f₀ F (WithLp.toLp 2 (xBar, wBar)) := by
  have hstat : xBar ∈ stationarySet f₀ F wBar := haub.1
  have hcod0 :=
    VariationalAnalysis.innerLimitingCoderivative_zero_eq_singleton_zero_of_hasAubinPropertyAt haub
  rw [degNecCond_iff]
  intro q ⟨hq_ker, hq_d3⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hq_ker ⊢
  have hw_mem : degMatA2 f₀ F (WithLp.toLp 2 (xBar, wBar)) q ∈
      leeYenLowerEst f₀ F (WithLp.toLp 2 (xBar, wBar)) 0 := by
    rw [leeYenLowerEst_eq_of_deg hf₀ hF hp0 hmfcq hmult]
    exact ⟨q, hq_d3, by simpa using hq_ker, rfl⟩
  have hw_cod :=
    innerRegularCoderivative_stationarySet_subset_innerLimitingCoderivative_stationarySet
      f₀ F wBar xBar 0 (leeYenLowerEst_subset_innerRegularCoderivative_stationarySet hf₀ 0 hw_mem)
  rw [hcod0, mem_singleton_iff] at hw_cod
  exact hw_cod

/-- **Theorem 4.2(b)**: at a degenerate boundary point `F(x̄, w̄) = 0`, `λ = 0`, if `DegSuffCond`
(eq. (30)) holds, then `S` is locally Lipschitz-like around `(w̄, x̄)`. -/
theorem hasAubinPropertyAt_stationarySet_of_degSuffCond
    {f₀ F : WithLp 2 (X × W) → ℝ} {xBar : X} {wBar : W}
    (hf₀ : ContDiffAt ℝ 2 f₀ (WithLp.toLp 2 (xBar, wBar)))
    (hF : ∀ᶠ q in 𝓝 (WithLp.toLp 2 (xBar, wBar)), ContDiffAt ℝ 2 F q)
    (hp0 : F (WithLp.toLp 2 (xBar, wBar)) = 0)
    (hmfcq : HasMFCQAt F (WithLp.toLp 2 (xBar, wBar)))
    (hmult : IsLagrangeMultiplierAt f₀ F (WithLp.toLp 2 (xBar, wBar)) 0)
    (hsuff : DegSuffCond f₀ F (WithLp.toLp 2 (xBar, wBar))) :
    VariationalAnalysis.HasAubinPropertyAt (stationarySet f₀ F) wBar xBar := by
  let p : WithLp 2 (X × W) := WithLp.toLp 2 (xBar, wBar)
  have hF2 : ContDiffAt ℝ 2 F p := hF.self_of_nhds
  have hF1 : ContDiffAt ℝ 1 F p := hF2.of_le one_le_two
  have hstat : xBar ∈ stationarySet f₀ F wBar := by
    rw [mem_stationarySet_iff]
    change -partialGradX f₀ p ∈
      VariationalAnalysis.innerLimitingNormalCone (constraintSet F p.snd) p.fst
    rw [innerLimitingNormalCone_constraintSet_eq_of_hasMFCQAt hF1 hp0.le hmfcq, mem_image]
    have hmult2 : partialGradX f₀ p + (0 : ℝ) • partialGradX F p = 0 := hmult.2
    exact ⟨0, hmult.1, eq_neg_of_add_eq_zero_right hmult2⟩
  rcases degSuffCond_iff.1 hsuff with ⟨hcq, hsub0, hsub1, hsub2⟩
  have hc0 : SatisfiesC0 f₀ F p := satisfiesC0_of_degCQ hf₀ hF2 hp0 hmfcq hmult hcq
  have hc1 : SatisfiesC1 f₀ F p :=
    (satisfiesC1_iff_satisfiesC0_of_hasMFCQAt hf₀ hF2 hmfcq hstat).2 hc0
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
      rw [leeYenUpperEst_eq_of_deg hf₀ hF2 hp0 hmfcq hmult] at hup
      rcases hup with ⟨q, htan, ha1, rfl⟩ | ⟨q, hd1, ha1, rfl⟩ | ⟨v₁', hd2, hxx, rfl⟩
      · exact hsub0 ⟨by simpa using ha1, htan⟩
      · exact hsub1 ⟨by simpa using ha1, hd1⟩
      · exact hsub2 ⟨by simpa using hxx, hd2⟩
    · rintro rfl
      have hlow : (0 : W) ∈ leeYenLowerEst f₀ F p 0 := by
        rw [leeYenLowerEst_eq_of_deg hf₀ hF2 hp0 hmfcq hmult]
        exact ⟨0, by simp, by simp, by simp⟩
      exact innerRegularCoderivative_stationarySet_subset_innerLimitingCoderivative_stationarySet
        f₀ F wBar xBar 0
        (leeYenLowerEst_subset_innerRegularCoderivative_stationarySet hf₀ 0 hlow)
  exact VariationalAnalysis.hasAubinPropertyAt_of_innerLimitingCoderivative_zero_eq_singleton_zero
    hstat hclosed hcod0

end DegenerateBoundary

end Papers.arxiv_1811_05144
