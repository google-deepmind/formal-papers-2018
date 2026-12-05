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
# Nondegenerate Boundary Points (`arXiv:1811.05144v1`, Section 4)

Complete Lipschitzian stability characterization of the stationary point set map `S(w)` at a
nondegenerate boundary point `F(x̄, w̄) = 0` with `MFCQ` and strictly positive Lagrange multiplier
`λ > 0`:

- Exact formulas for `Ω₁(λ, v')` and `Ω₂(v₁')` (eq. (18)).
- Equivalence `(C0) ↔ NondegCQ` (eq. (19)).
- Exact coincidence `Γ̂(x') = Γ(x') = Γ₂(x')` via Qui's Fréchet coderivative lower estimate
  (eq. (21)) and the Levy–Mordukhovich upper estimate (eq. (20)).
- **Theorem 4.1**: under `NondegCQ`, `S` is locally Lipschitz-like around `(w̄, x̄)` if and only if
  `NondegNecCond` holds (eq. (22)).
- **Remark 4.1**: `NondegSuffCond` (eq. (23)) implies the Aubin (Lipschitz-like) property around
  `(w̄, x̄)`.

## Source correspondence

Anchored to `Huyen_Yao_Yen_P1_181113.tex` (`arXiv:1811.05144v1`, Section 4, nondegenerate boundary
case): eqs. (18)–(23), Theorem 4.1, and Remark 4.1.
-/

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace

namespace Papers.arxiv_1811_05144

section NondegenerateBoundary

variable {X W : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- At a boundary point `F(p) = 0` with `λ > 0`, `Ω₁(λ, v') = {γ ∇F(p) | γ ∈ ℝ}` when
`⟨∇F(p), v'⟩ = 0` and `∅` otherwise. -/
theorem omega1_eq_of_pos_of_inner_eq_zero {F : WithLp 2 (X × W) → ℝ} {p v' : WithLp 2 (X × W)}
    {lam : ℝ} (hp0 : F p = 0) (hlam_pos : 0 < lam) (hinner : ⟪gradient F p, v'⟫_ℝ = 0) :
    omega1 F p lam v' = range (fun γ : ℝ ↦ γ • gradient F p) := by
  rw [omega1_def, indicatorNonpos_def, hp0, hinner,
    VariationalAnalysis.innerSecondOrderSubdiff_charIndicator_Iic_zero_of_pos hlam_pos,
    ite_eq_left rfl, image_univ]

/-- At a boundary point `F(p) = 0` with `λ > 0`, `Ω₁(λ, v') = ∅` when `⟨∇F(p), v'⟩ ≠ 0`. -/
theorem omega1_eq_empty_of_pos_of_inner_ne_zero {F : WithLp 2 (X × W) → ℝ} {p v' : WithLp 2 (X × W)}
    {lam : ℝ} (hp0 : F p = 0) (hlam_pos : 0 < lam) (hinner : ⟪gradient F p, v'⟫_ℝ ≠ 0) :
    omega1 F p lam v' = ∅ := by
  rw [omega1_def, indicatorNonpos_def, hp0,
    VariationalAnalysis.innerSecondOrderSubdiff_charIndicator_Iic_zero_of_pos hlam_pos,
    ite_eq_right hinner, image_empty]

omit [FiniteDimensional ℝ W] in
private lemma isLagrangeMultiplierAt_eq_of_nondeg {f₀ F : WithLp 2 (X × W) → ℝ}
    {p : WithLp 2 (X × W)} {lam yBar : ℝ}
    (hF : ContDiffAt ℝ 1 F p) (hmfcq : HasMFCQAt F p)
    (hmult : IsLagrangeMultiplierAt f₀ F p lam) (hyBar : IsLagrangeMultiplierAt f₀ F p yBar) :
    yBar = lam := by
  have hstat : p.fst ∈ stationarySet f₀ F p.snd := by
    rw [mem_stationarySet_iff]
    change -partialGradX f₀ p ∈
      VariationalAnalysis.innerLimitingNormalCone (constraintSet F p.snd) p.fst
    rw [innerLimitingNormalCone_constraintSet_eq_of_hasMFCQAt hF
      (mem_innerLimitingSubdiff_indicatorNonpos_iff.1 hmult.1).1 hmfcq, mem_image]
    exact ⟨lam, hmult.1, eq_neg_of_add_eq_zero_right hmult.2⟩
  obtain ⟨_, _, huniq⟩ := existsUnique_lagrangeMultiplier_of_mem_stationarySet_of_hasMFCQAt
    hF hmfcq hstat
  exact (huniq yBar hyBar).trans (huniq lam hmult).symm

/-- Exact formula for `Ω₂(v₁')` in the nondegenerate boundary case `F(p) = 0`, `λ > 0`,
`⟨∇_x F(p), v₁'⟩ = 0` (eq. (18)). -/
theorem omega2_eq_of_nondeg_of_inner_eq_zero {f₀ F : WithLp 2 (X × W) → ℝ}
    {p : WithLp 2 (X × W)} {lam : ℝ} {v₁' : X}
    (hF : ContDiffAt ℝ 2 F p) (hp0 : F p = 0) (hmfcq : HasMFCQAt F p)
    (hmult : IsLagrangeMultiplierAt f₀ F p lam) (hlam_pos : 0 < lam)
    (hinner : ⟪partialGradX F p, v₁'⟫_ℝ = 0) :
    omega2 f₀ F p v₁' = range (fun γ : ℝ ↦
      WithLp.toLp 2 (lam • hessianXX F p v₁' + γ • partialGradX F p,
        lam • hessianWX F p v₁' + γ • partialGradW F p)) := by
  have hF1 : ContDiffAt ℝ 1 F p := hF.of_le one_le_two
  have h0_sub : lam • gradient F p ∈ VariationalAnalysis.innerLimitingSubdiff
      (compositeIndicator F) p := by
    rw [innerLimitingSubdiff_compositeIndicator_eq_of_hasMFCQAt hF1 hp0.le hmfcq, mem_image]
    exact ⟨lam, hmult.1, rfl⟩
  have hinner_full : ⟪gradient F p, WithLp.toLp 2 (v₁', (0 : W))⟫_ℝ = 0 := by
    rw [gradient_eq_toLp_partialGrad (hF1.differentiableAt one_ne_zero), WithLp.prod_inner_apply,
      inner_zero_right, add_zero, hinner]
  ext u
  rw [mem_omega2_iff, mem_range]
  constructor
  · rintro ⟨yBar, hyBar, hu⟩
    have hy_eq : yBar = lam := isLagrangeMultiplierAt_eq_of_nondeg hF1 hmfcq hmult hyBar
    subst yBar
    rw [innerSecondOrderSubdiff_compositeIndicator_eq_of_hasMFCQAt hF hp0.le hmfcq h0_sub] at hu
    simp only [mem_iUnion, mem_image, exists_prop] at hu
    rcases hu with ⟨y, ⟨_, hy_grad⟩, w, hw_om, rfl⟩
    have hy_lam : y = lam := by
      have hFgrad : gradient F p ≠ 0 := fun h0 ↦ hmfcq hp0 <| by
        rw [partialGradX_eq_fst_gradient (hF1.differentiableAt one_ne_zero), h0]; rfl
      exact sub_eq_zero.1 ((smul_eq_zero.1 (by rw [sub_smul, hy_grad, sub_self])).resolve_right
        hFgrad)
    subst y
    rw [omega1_eq_of_pos_of_inner_eq_zero hp0 hlam_pos hinner_full, mem_range] at hw_om
    rcases hw_om with ⟨γ, rfl⟩
    refine ⟨γ, ?_⟩
    rw [fderiv_gradient_apply_fst_zero hF v₁',
      gradient_eq_toLp_partialGrad (hF1.differentiableAt one_ne_zero)]
    exact WithLp.ofLp_injective 2 (Prod.ext rfl rfl)
  · rintro ⟨γ, rfl⟩
    refine ⟨lam, hmult, ?_⟩
    rw [innerSecondOrderSubdiff_compositeIndicator_eq_of_hasMFCQAt hF hp0.le hmfcq h0_sub]
    simp only [mem_iUnion, mem_image, exists_prop]
    refine ⟨lam, ⟨hmult.1, rfl⟩, γ • gradient F p, ?_, ?_⟩
    · rw [omega1_eq_of_pos_of_inner_eq_zero hp0 hlam_pos hinner_full, mem_range]
      exact ⟨γ, rfl⟩
    · rw [fderiv_gradient_apply_fst_zero hF v₁',
        gradient_eq_toLp_partialGrad (hF1.differentiableAt one_ne_zero)]
      exact WithLp.ofLp_injective 2 (Prod.ext rfl rfl)

/-- In the nondegenerate boundary case `F(p) = 0`, `λ > 0`, if `⟨∇_x F(p), v₁'⟩ ≠ 0` then
`Ω₂(v₁') = ∅`. -/
theorem omega2_eq_empty_of_nondeg_of_inner_ne_zero {f₀ F : WithLp 2 (X × W) → ℝ}
    {p : WithLp 2 (X × W)} {lam : ℝ} {v₁' : X}
    (hF : ContDiffAt ℝ 2 F p) (hp0 : F p = 0) (hmfcq : HasMFCQAt F p)
    (hmult : IsLagrangeMultiplierAt f₀ F p lam) (hlam_pos : 0 < lam)
    (hinner : ⟪partialGradX F p, v₁'⟫_ℝ ≠ 0) :
    omega2 f₀ F p v₁' = ∅ := by
  have hF1 : ContDiffAt ℝ 1 F p := hF.of_le one_le_two
  have h0_sub : lam • gradient F p ∈ VariationalAnalysis.innerLimitingSubdiff
      (compositeIndicator F) p := by
    rw [innerLimitingSubdiff_compositeIndicator_eq_of_hasMFCQAt hF1 hp0.le hmfcq, mem_image]
    exact ⟨lam, hmult.1, rfl⟩
  have hinner_ne : ⟪gradient F p, WithLp.toLp 2 (v₁', (0 : W))⟫_ℝ ≠ 0 := by
    rw [gradient_eq_toLp_partialGrad (hF1.differentiableAt one_ne_zero), WithLp.prod_inner_apply,
      inner_zero_right, add_zero]; exact hinner
  ext u
  rw [mem_omega2_iff]
  refine ⟨?_, False.elim⟩
  rintro ⟨yBar, hyBar, hu⟩
  have hy_eq : yBar = lam := isLagrangeMultiplierAt_eq_of_nondeg hF1 hmfcq hmult hyBar
  subst yBar
  rw [innerSecondOrderSubdiff_compositeIndicator_eq_of_hasMFCQAt hF hp0.le hmfcq h0_sub] at hu
  simp only [mem_iUnion, mem_image, exists_prop] at hu
  rcases hu with ⟨y, ⟨_, hy_grad⟩, w, hw_om, _⟩
  have hy_lam : y = lam := by
    have hFgrad : gradient F p ≠ 0 := fun h0 ↦ hmfcq hp0 <| by
      rw [partialGradX_eq_fst_gradient (hF1.differentiableAt one_ne_zero), h0]; rfl
    exact sub_eq_zero.1 ((smul_eq_zero.1 (by rw [sub_smul, hy_grad, sub_self])).resolve_right
      hFgrad)
  subst y
  rw [omega1_eq_empty_of_pos_of_inner_ne_zero hp0 hlam_pos hinner_ne] at hw_om
  exact hw_om

/-- Equivalence `(C0) ↔ NondegCQ` in the nondegenerate boundary case (eq. (19)). -/
theorem satisfiesC0_iff_nondegCQ_of_nondeg {f₀ F : WithLp 2 (X × W) → ℝ}
    {p : WithLp 2 (X × W)} {lam : ℝ}
    (hf₀ : ContDiffAt ℝ 2 f₀ p) (hF : ContDiffAt ℝ 2 F p) (hp0 : F p = 0) (hmfcq : HasMFCQAt F p)
    (hmult : IsLagrangeMultiplierAt f₀ F p lam) (hlam_pos : 0 < lam) :
    SatisfiesC0 f₀ F p ↔ NondegCQ f₀ F p lam := by
  have hgx_ne : partialGradX F p ≠ 0 := hmfcq hp0
  rw [satisfiesC0_iff, nondegCQ_iff, Submodule.eq_bot_iff]
  constructor
  · intro hc0 q hq
    simp only [Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      nondegMatA1_apply, nondegMatA2_apply, mem_tangentGradXSubspace_iff] at hq
    rcases hq with ⟨⟨ha1, ha2⟩, htan⟩
    have hv0 : q.fst = 0 := by
      refine hc0 q.fst ?_
      rw [omega2_eq_of_nondeg_of_inner_eq_zero hF hp0 hmfcq hmult hlam_pos htan, mem_range]
      refine ⟨q.snd, ?_⟩
      rw [fderiv_gradient_apply_fst_zero hf₀ q.fst]
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
      · change lam • hessianXX F p q.fst + q.snd • partialGradX F p = -hessianXX f₀ p q.fst
        have h1 : hessianXX f₀ p q.fst + lam • hessianXX F p q.fst + q.snd • partialGradX F p =
            0 := by simpa [add_assoc] using ha1
        exact eq_neg_of_add_eq_zero_right (by rw [← h1]; abel)
      · change lam • hessianWX F p q.fst + q.snd • partialGradW F p = -hessianWX f₀ p q.fst
        have h2 : hessianWX f₀ p q.fst + lam • hessianWX F p q.fst + q.snd • partialGradW F p =
            0 := by simpa [add_assoc] using ha2
        exact eq_neg_of_add_eq_zero_right (by rw [← h2]; abel)
    have hγ0 : q.snd = 0 := by
      rw [hv0, map_zero, zero_add] at ha1
      exact (smul_eq_zero.1 ha1).resolve_right hgx_ne
    exact WithLp.ofLp_injective 2 (Prod.ext hv0 hγ0)
  · intro hcq v₁' hv₁'
    by_cases htan : ⟪partialGradX F p, v₁'⟫_ℝ = 0
    · rw [omega2_eq_of_nondeg_of_inner_eq_zero hF hp0 hmfcq hmult hlam_pos htan, mem_range] at hv₁'
      rcases hv₁' with ⟨γ, hγ⟩
      rw [fderiv_gradient_apply_fst_zero hf₀ v₁'] at hγ
      have h1 : lam • hessianXX F p v₁' + γ • partialGradX F p = -hessianXX f₀ p v₁' :=
        congrArg (fun r : WithLp 2 (X × W) ↦ r.fst) hγ
      have h2 : lam • hessianWX F p v₁' + γ • partialGradW F p = -hessianWX f₀ p v₁' :=
        congrArg (fun r : WithLp 2 (X × W) ↦ r.snd) hγ
      have hq_mem : WithLp.toLp 2 (v₁', γ) ∈
          LinearMap.ker (nondegMatA1 f₀ F p lam).toLinearMap ⊓
            LinearMap.ker (nondegMatA2 f₀ F p lam).toLinearMap ⊓
            tangentGradXSubspace F p := by
        simp only [Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
          nondegMatA1_apply, nondegMatA2_apply, mem_tangentGradXSubspace_iff]
        refine ⟨⟨?_, ?_⟩, htan⟩
        · change (hessianXX f₀ p + lam • hessianXX F p) v₁' + γ • partialGradX F p = 0
          simp only [add_apply, smul_apply]
          rw [add_assoc, h1]
          abel
        · change (hessianWX f₀ p + lam • hessianWX F p) v₁' + γ • partialGradW F p = 0
          simp only [add_apply, smul_apply]
          rw [add_assoc, h2]
          abel
      exact congrArg (fun r : WithLp 2 (X × ℝ) ↦ r.fst) (hcq _ hq_mem)
    · rw [omega2_eq_empty_of_nondeg_of_inner_ne_zero hF hp0 hmfcq hmult hlam_pos htan] at hv₁'
      exact False.elim hv₁'

/-- Exact formula for `Γ(x')` in the nondegenerate boundary case `F(p) = 0`, `λ > 0`. -/
theorem leeYenUpperEst_eq_of_nondeg {f₀ F : WithLp 2 (X × W) → ℝ}
    {p : WithLp 2 (X × W)} {lam : ℝ}
    (hf₀ : ContDiffAt ℝ 2 f₀ p) (hF : ContDiffAt ℝ 2 F p) (hp0 : F p = 0) (hmfcq : HasMFCQAt F p)
    (hmult : IsLagrangeMultiplierAt f₀ F p lam) (hlam_pos : 0 < lam) (x' : X) :
    leeYenUpperEst f₀ F p x' =
      {w' : W | ∃ q ∈ tangentGradXSubspace F p,
        nondegMatA1 f₀ F p lam q = -x' ∧ nondegMatA2 f₀ F p lam q = w'} := by
  have hF1 : ContDiffAt ℝ 1 F p := hF.of_le one_le_two
  have hstat : p.fst ∈ stationarySet f₀ F p.snd := by
    rw [mem_stationarySet_iff]
    change -partialGradX f₀ p ∈
      VariationalAnalysis.innerLimitingNormalCone (constraintSet F p.snd) p.fst
    rw [innerLimitingNormalCone_constraintSet_eq_of_hasMFCQAt hF1 hp0.le hmfcq, mem_image]
    exact ⟨lam, hmult.1, eq_neg_of_add_eq_zero_right hmult.2⟩
  ext w'
  simp only [mem_leeYenUpperEst_iff,
    innerLimitingCoderivative_partialSubdiffX_eq_omega2_of_hasMFCQAt hF hmfcq hstat,
    adjoint_fderiv_partialGradX_apply hf₀, mem_ofPred_eq, mem_tangentGradXSubspace_iff,
    nondegMatA1_apply, nondegMatA2_apply]
  constructor
  · rintro ⟨v₁', hv₁'⟩
    by_cases htan : ⟪partialGradX F p, v₁'⟫_ℝ = 0
    · rw [omega2_eq_of_nondeg_of_inner_eq_zero hF hp0 hmfcq hmult hlam_pos htan, mem_range] at hv₁'
      rcases hv₁' with ⟨γ, hγ⟩
      have h1 : lam • hessianXX F p v₁' + γ • partialGradX F p = -x' - hessianXX f₀ p v₁' :=
        congrArg (fun r : WithLp 2 (X × W) ↦ r.fst) hγ
      have h2 : lam • hessianWX F p v₁' + γ • partialGradW F p = w' - hessianWX f₀ p v₁' :=
        congrArg (fun r : WithLp 2 (X × W) ↦ r.snd) hγ
      refine ⟨WithLp.toLp 2 (v₁', γ), htan, ?_, ?_⟩
      · change (hessianXX f₀ p + lam • hessianXX F p) v₁' + γ • partialGradX F p = -x'
        simp only [add_apply, smul_apply]
        rw [add_assoc, h1]
        abel
      · change (hessianWX f₀ p + lam • hessianWX F p) v₁' + γ • partialGradW F p = w'
        simp only [add_apply, smul_apply]
        rw [add_assoc, h2]
        abel
    · rw [omega2_eq_empty_of_nondeg_of_inner_ne_zero hF hp0 hmfcq hmult hlam_pos htan] at hv₁'
      exact False.elim hv₁'
  · rintro ⟨q, htan, ha1, ha2⟩
    refine ⟨q.fst, ?_⟩
    rw [omega2_eq_of_nondeg_of_inner_eq_zero hF hp0 hmfcq hmult hlam_pos htan, mem_range]
    refine ⟨q.snd, WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)⟩
    · change lam • hessianXX F p q.fst + q.snd • partialGradX F p = -x' - hessianXX f₀ p q.fst
      simp only [add_apply, smul_apply] at ha1
      rw [← ha1]
      abel
    · change lam • hessianWX F p q.fst + q.snd • partialGradW F p = w' - hessianWX f₀ p q.fst
      simp only [add_apply, smul_apply] at ha2
      rw [← ha2]
      abel

/-- Exact formula for Qui's Fréchet coderivative lower estimate `Γ̂(x')` in the nondegenerate
boundary case (eq. (21)). -/
theorem leeYenLowerEst_eq_of_nondeg {f₀ F : WithLp 2 (X × W) → ℝ}
    {p : WithLp 2 (X × W)} {lam : ℝ}
    (hf₀ : ContDiffAt ℝ 2 f₀ p) (hF : ContDiffAt ℝ 2 F p) (hp0 : F p = 0) (hmfcq : HasMFCQAt F p)
    (hmult : IsLagrangeMultiplierAt f₀ F p lam) (hlam_pos : 0 < lam) (x' : X) :
    leeYenLowerEst f₀ F p x' =
      {w' : W | ∃ q ∈ tangentGradXSubspace F p,
        nondegMatA1 f₀ F p lam q = -x' ∧ nondegMatA2 f₀ F p lam q = w'} := by
  have hneg : -partialGradX f₀ p = lam • partialGradX F p :=
    (eq_neg_of_add_eq_zero_right hmult.2).symm
  ext w'
  simp only [mem_leeYenLowerEst_iff, hneg,
    innerRegularCoderivative_partialSubdiffX_eq_of_hasMFCQAt hF hp0.le hmfcq hmult.1,
    adjoint_fderiv_partialGradX_apply hf₀, mem_ofPred_eq, mem_tangentGradXSubspace_iff,
    nondegMatA1_apply, nondegMatA2_apply]
  constructor
  · rintro ⟨v₁', ξ₁, hξ₁, heq⟩
    rw [VariationalAnalysis.mem_innerRegularCoderivative_iff_mem_innerFrechetNormalCone_graph]
      at hξ₁
    have htan : ⟪partialGradX F p, v₁'⟫_ℝ = 0 := by
      have h1 := (VariationalAnalysis.mem_innerFrechetNormalCone_graph_subdiff_Iic_zero_of_pos
        hlam_pos _).1 (hp0 ▸ hξ₁)
      simpa using h1
    have h1 : -x' - hessianXX f₀ p v₁' = ξ₁ • partialGradX F p + lam • hessianXX F p v₁' :=
      congrArg (fun r : WithLp 2 (X × W) ↦ r.fst) heq
    have h2 : w' - hessianWX f₀ p v₁' = ξ₁ • partialGradW F p + lam • hessianWX F p v₁' :=
      congrArg (fun r : WithLp 2 (X × W) ↦ r.snd) heq
    refine ⟨WithLp.toLp 2 (v₁', ξ₁), htan, ?_, ?_⟩
    · change (hessianXX f₀ p + lam • hessianXX F p) v₁' + ξ₁ • partialGradX F p = -x'
      simp only [add_apply, smul_apply]
      rw [add_assoc, add_comm (lam • _), ← h1]
      abel
    · change (hessianWX f₀ p + lam • hessianWX F p) v₁' + ξ₁ • partialGradW F p = w'
      simp only [add_apply, smul_apply]
      rw [add_assoc, add_comm (lam • _), ← h2]
      abel
  · rintro ⟨q, htan, ha1, ha2⟩
    refine ⟨q.fst, q.snd, ?_, WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)⟩
    · rw [VariationalAnalysis.mem_innerRegularCoderivative_iff_mem_innerFrechetNormalCone_graph]
      change WithLp.toLp 2 (q.snd, -⟪partialGradX F p, q.fst⟫_ℝ) ∈
        VariationalAnalysis.innerFrechetNormalCone
          (WithLp.ofLp ⁻¹' SetValuedMap.graph
            (VariationalAnalysis.innerLimitingSubdiff
              (VariationalAnalysis.charIndicator (Set.Iic 0))))
          (WithLp.toLp 2 (F p, lam))
      rw [hp0,
        VariationalAnalysis.mem_innerFrechetNormalCone_graph_subdiff_Iic_zero_of_pos hlam_pos]
      simpa using htan
    · change -x' - hessianXX f₀ p q.fst = q.snd • partialGradX F p + lam • hessianXX F p q.fst
      simp only [add_apply, smul_apply] at ha1
      rw [← ha1]
      abel
    · change w' - hessianWX f₀ p q.fst = q.snd • partialGradW F p + lam • hessianWX F p q.fst
      simp only [add_apply, smul_apply] at ha2
      rw [← ha2]
      abel

/-- Necessity in **Theorem 4.1**: at a nondegenerate boundary point `F(x̄, w̄) = 0`, `λ > 0`,
if `S` is locally Lipschitz-like around `(w̄, x̄)`, then `NondegNecCond` holds. -/
theorem nondegNecCond_of_hasAubinPropertyAt_stationarySet_of_nondeg
    {f₀ F : WithLp 2 (X × W) → ℝ} {xBar : X} {wBar : W} {lam : ℝ}
    (hf₀ : ContDiffAt ℝ 2 f₀ (WithLp.toLp 2 (xBar, wBar)))
    (hF : ContDiffAt ℝ 2 F (WithLp.toLp 2 (xBar, wBar)))
    (hp0 : F (WithLp.toLp 2 (xBar, wBar)) = 0)
    (hmfcq : HasMFCQAt F (WithLp.toLp 2 (xBar, wBar)))
    (hmult : IsLagrangeMultiplierAt f₀ F (WithLp.toLp 2 (xBar, wBar)) lam)
    (hlam_pos : 0 < lam)
    (haub : VariationalAnalysis.HasAubinPropertyAt (stationarySet f₀ F) wBar xBar) :
    NondegNecCond f₀ F (WithLp.toLp 2 (xBar, wBar)) lam := by
  have hstat : xBar ∈ stationarySet f₀ F wBar := haub.1
  have hcod0 :=
    VariationalAnalysis.innerLimitingCoderivative_zero_eq_singleton_zero_of_hasAubinPropertyAt haub
  rw [nondegNecCond_iff]
  intro q hq
  simp only [Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hq ⊢
  have hw_mem : nondegMatA2 f₀ F (WithLp.toLp 2 (xBar, wBar)) lam q ∈
      leeYenLowerEst f₀ F (WithLp.toLp 2 (xBar, wBar)) 0 := by
    rw [leeYenLowerEst_eq_of_nondeg hf₀ hF hp0 hmfcq hmult hlam_pos]
    exact ⟨q, hq.2, by simpa using hq.1, rfl⟩
  have hw_cod :=
    innerRegularCoderivative_stationarySet_subset_innerLimitingCoderivative_stationarySet
      f₀ F wBar xBar 0 (leeYenLowerEst_subset_innerRegularCoderivative_stationarySet hf₀ 0 hw_mem)
  rw [hcod0, mem_singleton_iff] at hw_cod
  exact hw_cod

/-- **Theorem 4.1**: at a nondegenerate boundary point `F(x̄, w̄) = 0`, `λ > 0` where
`NondegCQ` (`(C1)`) holds, `S` is locally Lipschitz-like around `(w̄, x̄)` if and only if
`ker A₁ ∩ (ker ∇_x F(x̄, w̄) × ℝ) ⊆ ker A₂`. -/
theorem hasAubinPropertyAt_stationarySet_iff_nondegNecCond_of_nondegCQ
    {f₀ F : WithLp 2 (X × W) → ℝ} {xBar : X} {wBar : W} {lam : ℝ}
    (hf₀ : ContDiffAt ℝ 2 f₀ (WithLp.toLp 2 (xBar, wBar)))
    (hF : ∀ᶠ q in 𝓝 (WithLp.toLp 2 (xBar, wBar)), ContDiffAt ℝ 2 F q)
    (hp0 : F (WithLp.toLp 2 (xBar, wBar)) = 0)
    (hmfcq : HasMFCQAt F (WithLp.toLp 2 (xBar, wBar)))
    (hmult : IsLagrangeMultiplierAt f₀ F (WithLp.toLp 2 (xBar, wBar)) lam)
    (hlam_pos : 0 < lam)
    (hcq : NondegCQ f₀ F (WithLp.toLp 2 (xBar, wBar)) lam) :
    VariationalAnalysis.HasAubinPropertyAt (stationarySet f₀ F) wBar xBar ↔
      NondegNecCond f₀ F (WithLp.toLp 2 (xBar, wBar)) lam := by
  let p : WithLp 2 (X × W) := WithLp.toLp 2 (xBar, wBar)
  have hF2 : ContDiffAt ℝ 2 F p := hF.self_of_nhds
  have hF1 : ContDiffAt ℝ 1 F p := hF2.of_le one_le_two
  have hstat : xBar ∈ stationarySet f₀ F wBar := by
    rw [mem_stationarySet_iff]
    change -partialGradX f₀ p ∈
      VariationalAnalysis.innerLimitingNormalCone (constraintSet F p.snd) p.fst
    rw [innerLimitingNormalCone_constraintSet_eq_of_hasMFCQAt hF1 hp0.le hmfcq, mem_image]
    have hmult2 : partialGradX f₀ p + lam • partialGradX F p = 0 := hmult.2
    exact ⟨lam, hmult.1, eq_neg_of_add_eq_zero_right hmult2⟩
  refine ⟨nondegNecCond_of_hasAubinPropertyAt_stationarySet_of_nondeg
    hf₀ hF2 hp0 hmfcq hmult hlam_pos, fun hnec ↦ ?_⟩
  have hc0 : SatisfiesC0 f₀ F p :=
    (satisfiesC0_iff_nondegCQ_of_nondeg hf₀ hF2 hp0 hmfcq hmult hlam_pos).2 hcq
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
      rw [leeYenUpperEst_eq_of_nondeg hf₀ hF2 hp0 hmfcq hmult hlam_pos] at hup
      rcases hup with ⟨q, htan, ha1, rfl⟩
      rw [nondegNecCond_iff] at hnec
      have ha1_p : nondegMatA1 f₀ F p lam q = 0 := by
        change nondegMatA1 f₀ F (WithLp.toLp 2 (xBar, wBar)) lam q = 0
        rw [ha1, neg_zero]
      have hq_inf : q ∈ LinearMap.ker (nondegMatA1 f₀ F p lam).toLinearMap ⊓
          tangentGradXSubspace F p :=
        Submodule.mem_inf.2 ⟨ha1_p, htan⟩
      exact hnec hq_inf
    · rintro rfl
      have hlow : (0 : W) ∈ leeYenLowerEst f₀ F p 0 := by
        rw [leeYenLowerEst_eq_of_nondeg hf₀ hF2 hp0 hmfcq hmult hlam_pos]
        exact ⟨0, by simp, by simp, by simp⟩
      exact innerRegularCoderivative_stationarySet_subset_innerLimitingCoderivative_stationarySet
        f₀ F wBar xBar 0
        (leeYenLowerEst_subset_innerRegularCoderivative_stationarySet hf₀ 0 hlow)
  exact VariationalAnalysis.hasAubinPropertyAt_of_innerLimitingCoderivative_zero_eq_singleton_zero
    hstat hclosed hcod0

/-- **Remark 4.1**: at a nondegenerate boundary point `F(x̄, w̄) = 0`, `λ > 0`,
`NondegSuffCond` (`ker A₁ ∩ (ker ∇_x F(x̄, w̄) × ℝ) = {0}`, eq. (23)) implies `S` is locally
Lipschitz-like around `(w̄, x̄)`. -/
theorem hasAubinPropertyAt_stationarySet_of_nondegSuffCond
    {f₀ F : WithLp 2 (X × W) → ℝ} {xBar : X} {wBar : W} {lam : ℝ}
    (hf₀ : ContDiffAt ℝ 2 f₀ (WithLp.toLp 2 (xBar, wBar)))
    (hF : ∀ᶠ q in 𝓝 (WithLp.toLp 2 (xBar, wBar)), ContDiffAt ℝ 2 F q)
    (hp0 : F (WithLp.toLp 2 (xBar, wBar)) = 0)
    (hmfcq : HasMFCQAt F (WithLp.toLp 2 (xBar, wBar)))
    (hmult : IsLagrangeMultiplierAt f₀ F (WithLp.toLp 2 (xBar, wBar)) lam)
    (hlam_pos : 0 < lam)
    (hsuff : NondegSuffCond f₀ F (WithLp.toLp 2 (xBar, wBar)) lam) :
    VariationalAnalysis.HasAubinPropertyAt (stationarySet f₀ F) wBar xBar := by
  obtain ⟨hcq, hnec⟩ := nondegCQ_and_nondegNecCond_iff_nondegSuffCond.2 hsuff
  exact (hasAubinPropertyAt_stationarySet_iff_nondegNecCond_of_nondegCQ
    hf₀ hF hp0 hmfcq hmult hlam_pos hcq).2 hnec

end NondegenerateBoundary

end Papers.arxiv_1811_05144
