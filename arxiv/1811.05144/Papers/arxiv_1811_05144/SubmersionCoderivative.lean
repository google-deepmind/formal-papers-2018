module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Duong Thi Kim Huyen, Jen-Chih Yao, and Nguyen Dong Yen, "Sensitivity Analysis of a Stationary Point
Set Map under Total Perturbations. Part 1: Lipschitzian Stability", arXiv:1811.05144 (v2),
https://arxiv.org/abs/1811.05144 (DOI: 10.1007/s10957-018-1294-5). Original paper copyright (c)
2018 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1811_05144.Regularity

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Submersion Coderivative Calculus and Second-Order Subdifferentials (`arXiv:1811.05144v2`)

Exact Fréchet and limiting coderivative formulas for normal-cone multiplier mappings
`q ↦ {y • Ψ(q) | y ∈ ∂δ_{(-∞, 0]}(F(q))}` via submersion preimage calculus, together with the
exact second-order subdifferential representation for `δ_{(-∞, 0]} ∘ F` (Lemma 2.1).

## Main declarations

- **Multiplier coderivatives**: `innerRegularCoderivative_smul_subdiff_Iic_zero_iff`,
  `innerLimitingCoderivative_smul_subdiff_Iic_zero_iff`.
- **Composite second-order subdifferential (Lemma 2.1)**:
  `innerSecondOrderSubdiff_compositeIndicator_eq_of_hasMFCQAt`,
  `innerSecondOrderSubdiff_compositeIndicator_subset_of_hasMFCQAt`.

## Source correspondence

Anchored to `Huyen_Yao_Yen_P1_181113.tex` (`arXiv:1811.05144v2`, Section 2): Lemma 2.1 and eq. (6)
(`innerSecondOrderSubdiff_compositeIndicator_eq_of_hasMFCQAt`,
`innerSecondOrderSubdiff_compositeIndicator_subset_of_hasMFCQAt`).
-/

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace

namespace Papers.arxiv_1811_05144

/-! ### Submersion Coderivative Formula for Normal-Cone Multipliers -/

section SubmersionMultiplier

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma mem_innerFrechetNormalCone_prod_singleton_zero_iff
    {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    {S : Set A} {a u : A} {v : B} :
    WithLp.toLp 2 (u, v) ∈
      VariationalAnalysis.innerFrechetNormalCone
        (WithLp.ofLp ⁻¹' (S ×ˢ {(0 : B)})) (WithLp.toLp 2 (a, (0 : B))) ↔
      u ∈ VariationalAnalysis.innerFrechetNormalCone S a := by
  simp only [VariationalAnalysis.mem_innerFrechetNormalCone_iff,
    VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos, mem_preimage,
    mem_prod, mem_singleton_iff, and_true]
  refine ⟨fun ⟨ha, hε⟩ ↦ ⟨ha, fun ε hεpos ↦ ?_⟩, fun ⟨ha, hε⟩ ↦ ⟨ha, fun ε hεpos ↦ ?_⟩⟩
  · obtain ⟨δ, hδ, hball⟩ := hε ε hεpos
    refine ⟨δ, hδ, fun x hx hnorm ↦ ?_⟩
    have heq : WithLp.toLp 2 (x, (0 : B)) - WithLp.toLp 2 (a, (0 : B)) =
        WithLp.toLp 2 (x - a, (0 : B)) := WithLp.ofLp_injective 2 (by ext <;> simp)
    have h1 := hball (WithLp.toLp 2 (x, (0 : B))) ⟨hx, rfl⟩ (by
      rw [heq, WithLp.prod_norm_eq_of_L2]; simpa using hnorm)
    rw [heq, WithLp.prod_norm_eq_of_L2] at h1
    simpa [WithLp.prod_inner_apply] using h1
  · obtain ⟨δ, hδ, hball⟩ := hε ε hεpos
    refine ⟨δ, hδ, fun p ⟨hp1, hp2⟩ hnorm ↦ ?_⟩
    have hnorm2 : ‖p.fst - a‖ ≤ ‖p - WithLp.toLp 2 (a, (0 : B))‖ := by
      have heq : p - WithLp.toLp 2 (a, (0 : B)) = WithLp.toLp 2 (p.fst - a, p.snd) :=
        WithLp.ofLp_injective 2 (by ext <;> simp)
      rw [heq, WithLp.prod_norm_eq_of_L2]
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    have h1 := hball p.fst hp1 (hnorm2.trans_lt hnorm)
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hnorm2 hεpos.le)
    have hp2' : (p - WithLp.toLp 2 (a, (0 : B))).ofLp.2 = 0 := by
      change p.ofLp.2 - 0 = 0
      rw [hp2, sub_zero]
    change ⟪WithLp.toLp 2 (u, v), p - WithLp.toLp 2 (a, (0 : B))⟫_ℝ ≤ _
    rw [WithLp.prod_inner_apply, hp2', inner_zero_right, add_zero]
    exact h2

private noncomputable def submersionLiftDeriv (F : H → ℝ) (Ψ : H → E) (p : H) (yBar : ℝ) :
    WithLp 2 (H × E) →L[ℝ]
      WithLp 2 (WithLp 2 (ℝ × ℝ) × ((ℝ ∙ Ψ p)ᗮ : Submodule ℝ E)) :=
  let g₀ : E := Ψ p
  let V₀ : Submodule ℝ E := (ℝ ∙ g₀)ᗮ
  let resL : WithLp 2 (H × E) →L[ℝ] E :=
    (WithLp.sndL 2 ℝ H E) - yBar • ((fderiv ℝ Ψ p).comp (WithLp.fstL 2 ℝ H E))
  let pairL : WithLp 2 (H × E) →L[ℝ] WithLp 2 (ℝ × ℝ) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm : (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ)).comp
      (((fderiv ℝ F p).comp (WithLp.fstL 2 ℝ H E)).prod
        ((1 / ‖g₀‖ ^ 2) • ((innerSL ℝ g₀).comp resL)))
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (ℝ × ℝ)) V₀).symm :
      (WithLp 2 (ℝ × ℝ) × V₀) →L[ℝ] WithLp 2 (WithLp 2 (ℝ × ℝ) × V₀)).comp
    (pairL.prod (V₀.orthogonalProjectionOnto.comp resL))

omit [FiniteDimensional ℝ H] [FiniteDimensional ℝ E] in
private lemma submersionLiftDeriv_apply (F : H → ℝ) (Ψ : H → E) (p : H) (yBar : ℝ)
    (dq : WithLp 2 (H × E)) :
    submersionLiftDeriv F Ψ p yBar dq =
      WithLp.toLp 2
        (WithLp.toLp 2
          (fderiv ℝ F p dq.fst,
            ⟪dq.snd - yBar • fderiv ℝ Ψ p dq.fst, Ψ p⟫_ℝ / ‖Ψ p‖ ^ 2),
          ((ℝ ∙ Ψ p)ᗮ : Submodule ℝ E).orthogonalProjectionOnto
            (dq.snd - yBar • fderiv ℝ Ψ p dq.fst)) := by
  refine WithLp.ofLp_injective 2 (Prod.ext (WithLp.ofLp_injective 2 (Prod.ext rfl ?_)) rfl)
  dsimp only [submersionLiftDeriv]
  simp [real_inner_comm (Ψ p), div_eq_inv_mul, inner_sub_right, real_inner_smul_right]

private noncomputable def submersionLift (Ψ : H → E) (F : H → ℝ) (p : H)
    (w : WithLp 2 (H × E)) :
    WithLp 2 (WithLp 2 (ℝ × ℝ) × ((ℝ ∙ Ψ p)ᗮ : Submodule ℝ E)) :=
  let g₀ : E := Ψ p
  let V₀ : Submodule ℝ E := (ℝ ∙ g₀)ᗮ
  let y : ℝ := ⟪w.snd, g₀⟫_ℝ / ⟪Ψ w.fst, g₀⟫_ℝ
  WithLp.toLp 2 (WithLp.toLp 2 (F w.fst, y), V₀.orthogonalProjectionOnto (w.snd - y • Ψ w.fst))

private noncomputable def submersionTarget (Ψ : H → E) (p : H) :
    Set (WithLp 2 (WithLp 2 (ℝ × ℝ) × ((ℝ ∙ Ψ p)ᗮ : Submodule ℝ E))) :=
  let S_gph : Set (WithLp 2 (ℝ × ℝ)) :=
    WithLp.ofLp ⁻¹' SetValuedMap.graph (VariationalAnalysis.innerLimitingSubdiff indicatorNonpos)
  WithLp.ofLp ⁻¹' (S_gph ×ˢ {(0 : ((ℝ ∙ Ψ p)ᗮ : Submodule ℝ E))})

omit [FiniteDimensional ℝ H] [FiniteDimensional ℝ E] in
private lemma hasFDerivAt_submersionLift {F : H → ℝ} {Ψ : H → E} {p : H} {yBar : ℝ}
    (hF : ContDiffAt ℝ 1 F p) (hΨ : ContDiffAt ℝ 1 Ψ p) (hΨ0 : Ψ p ≠ 0) :
    let p₀ : WithLp 2 (H × E) := WithLp.toLp 2 (p, yBar • Ψ p)
    ContDiffAt ℝ 1 (submersionLift Ψ F p) p₀ ∧
      HasFDerivAt (submersionLift Ψ F p) (submersionLiftDeriv F Ψ p yBar) p₀ := by
  intro p₀
  let g₀ : E := Ψ p
  let V₀ : Submodule ℝ E := (ℝ ∙ g₀)ᗮ
  let yFn : WithLp 2 (H × E) → ℝ := fun w ↦ ⟪w.snd, g₀⟫_ℝ / ⟪Ψ w.fst, g₀⟫_ℝ
  have hden0 : ⟪Ψ p, g₀⟫_ℝ ≠ 0 := by
    change ⟪g₀, g₀⟫_ℝ ≠ 0
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hΨ0)
  have hF1 : ContDiffAt ℝ 1 (fun w : WithLp 2 (H × E) ↦ F w.fst) p₀ :=
    hF.comp p₀ (WithLp.fstL 2 ℝ H E).contDiff.contDiffAt
  have hΨ1 : ContDiffAt ℝ 1 (fun w : WithLp 2 (H × E) ↦ Ψ w.fst) p₀ :=
    hΨ.comp p₀ (WithLp.fstL 2 ℝ H E).contDiff.contDiffAt
  have hnum1 : ContDiffAt ℝ 1 (fun w : WithLp 2 (H × E) ↦ ⟪w.snd, g₀⟫_ℝ) p₀ := by
    convert ((innerSL ℝ g₀).comp (WithLp.sndL 2 ℝ H E)).contDiff.contDiffAt using 1
    ext w; exact real_inner_comm g₀ w.snd
  have hden1 : ContDiffAt ℝ 1 (fun w : WithLp 2 (H × E) ↦ ⟪Ψ w.fst, g₀⟫_ℝ) p₀ := by
    convert (innerSL ℝ g₀).contDiff.contDiffAt.comp p₀ hΨ1 using 1
    ext w; exact real_inner_comm g₀ (Ψ w.fst)
  have hy1 : ContDiffAt ℝ 1 yFn p₀ := hnum1.div hden1 hden0
  have hres1 : ContDiffAt ℝ 1 (fun w : WithLp 2 (H × E) ↦ w.snd - yFn w • Ψ w.fst) p₀ :=
    (WithLp.sndL 2 ℝ H E).contDiff.contDiffAt.sub (hy1.smul hΨ1)
  have hΛ1 : ContDiffAt ℝ 1 (submersionLift Ψ F p) p₀ :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (ℝ × ℝ)) V₀).symm.contDiff.contDiffAt.comp p₀
      (((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.contDiff.contDiffAt.comp p₀
        (hF1.prodMk hy1)).prodMk (V₀.orthogonalProjectionOnto.contDiff.contDiffAt.comp p₀ hres1))
  refine ⟨hΛ1, ?_⟩
  have hF_fd : HasFDerivAt (fun w : WithLp 2 (H × E) ↦ F w.fst)
      ((fderiv ℝ F p).comp (WithLp.fstL 2 ℝ H E)) p₀ :=
    (hF.differentiableAt one_ne_zero).hasFDerivAt.comp p₀ (WithLp.fstL 2 ℝ H E).hasFDerivAt
  have hΨ_fd : HasFDerivAt (fun w : WithLp 2 (H × E) ↦ Ψ w.fst)
      ((fderiv ℝ Ψ p).comp (WithLp.fstL 2 ℝ H E)) p₀ :=
    (hΨ.differentiableAt one_ne_zero).hasFDerivAt.comp p₀ (WithLp.fstL 2 ℝ H E).hasFDerivAt
  have hnum_fd : HasFDerivAt (fun w : WithLp 2 (H × E) ↦ ⟪w.snd, g₀⟫_ℝ)
      ((innerSL ℝ g₀).comp (WithLp.sndL 2 ℝ H E)) p₀ := by
    convert ((innerSL ℝ g₀).comp (WithLp.sndL 2 ℝ H E)).hasFDerivAt using 1
    ext w; exact real_inner_comm g₀ w.snd
  have hden_fd : HasFDerivAt (fun w : WithLp 2 (H × E) ↦ ⟪Ψ w.fst, g₀⟫_ℝ)
      ((innerSL ℝ g₀).comp ((fderiv ℝ Ψ p).comp (WithLp.fstL 2 ℝ H E))) p₀ := by
    convert (innerSL ℝ g₀).hasFDerivAt.comp p₀ hΨ_fd using 1
    ext w; exact real_inner_comm g₀ (Ψ w.fst)
  have hy_fd_raw := hnum_fd.mul ((hasFDerivAt_inv hden0).comp p₀ hden_fd)
  have hy_val : yFn p₀ = yBar := by
    change ⟪yBar • g₀, g₀⟫_ℝ / ⟪g₀, g₀⟫_ℝ = yBar
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hΨ0))]
  have hy_fd : HasFDerivAt yFn
      ((1 / ‖g₀‖ ^ 2) • ((innerSL ℝ g₀).comp ((WithLp.sndL 2 ℝ H E) -
        yBar • ((fderiv ℝ Ψ p).comp (WithLp.fstL 2 ℝ H E))))) p₀ := by
    refine hy_fd_raw.congr_fderiv (ContinuousLinearMap.ext fun dq ↦ ?_)
    simp only [smul_apply, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply,
      WithLp.fstL_apply, WithLp.sndL_apply, Function.comp_apply, smul_eq_mul,
      real_inner_comm g₀]
    change ⟪g₀, yBar • g₀⟫_ℝ * (⟪g₀, fderiv ℝ Ψ p dq.fst⟫_ℝ * -(⟪g₀, g₀⟫_ℝ ^ 2)⁻¹) +
        (⟪g₀, g₀⟫_ℝ)⁻¹ * ⟪g₀, dq.snd⟫_ℝ =
      (1 / ‖g₀‖ ^ 2) * ⟪g₀, dq.snd - yBar • fderiv ℝ Ψ p dq.fst⟫_ℝ
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.2 hΨ0]; ring
  have hsmul_fd := hy_fd.smul hΨ_fd
  have hres_fd_raw := (WithLp.sndL 2 ℝ H E).hasFDerivAt.sub hsmul_fd
  have hproj_fd_raw := V₀.orthogonalProjectionOnto.hasFDerivAt.comp p₀ hres_fd_raw
  have hproj_fd : HasFDerivAt (fun w : WithLp 2 (H × E) ↦
      V₀.orthogonalProjectionOnto (w.snd - yFn w • Ψ w.fst))
      (V₀.orthogonalProjectionOnto.comp ((WithLp.sndL 2 ℝ H E) -
        yBar • ((fderiv ℝ Ψ p).comp (WithLp.fstL 2 ℝ H E)))) p₀ := by
    refine hproj_fd_raw.congr_fderiv (ContinuousLinearMap.ext fun dq ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, sub_apply, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, WithLp.fstL_apply, WithLp.sndL_apply, hy_val,
      map_sub, map_add, map_smul]
    have hproj0 : V₀.orthogonalProjectionOnto (Ψ p₀.fst) = 0 :=
      Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero g₀
    rw [hproj0, smul_zero, add_zero]
  have hpair_fd :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (ℝ × ℝ)) V₀).symm.hasFDerivAt.comp
      p₀ (((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.hasFDerivAt.comp p₀
        (hF_fd.prodMk hy_fd)).prodMk hproj_fd))
  refine hpair_fd.congr_fderiv (ContinuousLinearMap.ext fun dq ↦ ?_)
  rw [submersionLiftDeriv_apply]
  refine WithLp.ofLp_injective 2 (Prod.ext (WithLp.ofLp_injective 2 (Prod.ext rfl ?_)) rfl)
  simp [inner_sub_left, real_inner_smul_left, div_eq_inv_mul]
  simp only [g₀, real_inner_comm (Ψ p)]

omit [FiniteDimensional ℝ E] in
private lemma submersionLift_surjective_and_graph_eq {F : H → ℝ} {Ψ : H → E} {p : H} {yBar : ℝ}
    (hF : ContDiffAt ℝ 1 F p) (hΨ : ContDiffAt ℝ 1 Ψ p) (hFgrad : gradient F p ≠ 0)
    (hΨp : Ψ p ≠ 0) :
    let p₀ : WithLp 2 (H × E) := WithLp.toLp 2 (p, yBar • Ψ p)
    let W_open : Set (WithLp 2 (H × E)) := {w | 0 < ⟪Ψ w.fst, Ψ p⟫_ℝ}
    Function.Surjective (submersionLiftDeriv F Ψ p yBar) ∧ W_open ∈ 𝓝 p₀ ∧
      (WithLp.ofLp ⁻¹' SetValuedMap.graph (fun q : H ↦ (fun y : ℝ ↦ y • Ψ q) ''
        VariationalAnalysis.innerLimitingSubdiff indicatorNonpos (F q))) ∩ W_open =
        (submersionLift Ψ F p ⁻¹' submersionTarget Ψ p) ∩ W_open ∧
      submersionLift Ψ F p p₀ = WithLp.toLp 2 (WithLp.toLp 2 (F p, yBar), 0) := by
  intro p₀ W_open
  let g₀ : E := Ψ p
  let V₀ : Submodule ℝ E := (ℝ ∙ g₀)ᗮ
  let yFn : WithLp 2 (H × E) → ℝ := fun w ↦ ⟪w.snd, g₀⟫_ℝ / ⟪Ψ w.fst, g₀⟫_ℝ
  let Λ := submersionLift Ψ F p
  let S_gph : Set (WithLp 2 (ℝ × ℝ)) :=
    WithLp.ofLp ⁻¹' SetValuedMap.graph (VariationalAnalysis.innerLimitingSubdiff indicatorNonpos)
  let S_tot := submersionTarget Ψ p
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro target
    let a : ℝ := target.fst.fst
    let b : ℝ := target.fst.snd
    let w : V₀ := target.snd
    let dq : H := (a / ‖gradient F p‖ ^ 2) • gradient F p
    let dz : E := yBar • fderiv ℝ Ψ p dq + b • g₀ + (w : E)
    refine ⟨WithLp.toLp 2 (dq, dz), ?_⟩
    rw [submersionLiftDeriv_apply]
    refine WithLp.ofLp_injective 2 <| Prod.ext (WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_) ?_
    · change fderiv ℝ F p dq = a
      have hg := (hF.differentiableAt one_ne_zero).hasGradientAt
      rw [hasGradientAt_iff_hasFDerivAt] at hg
      rw [hg.fderiv]
      change ⟪gradient F p, dq⟫_ℝ = a
      simp only [dq, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.2 hFgrad]
    · change ⟪dz - yBar • fderiv ℝ Ψ p dq, g₀⟫_ℝ / ‖g₀‖ ^ 2 = b
      have hsub : dz - yBar • fderiv ℝ Ψ p dq = b • g₀ + (w : E) := by dsimp only [dz]; abel
      have horth : ⟪(w : E), g₀⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal' _ _).1 w.2 g₀ (Submodule.mem_span_singleton_self g₀)
      rw [hsub, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, horth, add_zero,
        mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hΨp))]
    · change V₀.orthogonalProjectionOnto (dz - yBar • fderiv ℝ Ψ p dq) = w
      have hsub : dz - yBar • fderiv ℝ Ψ p dq = b • g₀ + (w : E) := by dsimp only [dz]; abel
      rw [hsub, map_add, map_smul,
        Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero, smul_zero,
        zero_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  · have hΨ_fst : ContinuousAt (fun w : WithLp 2 (H × E) ↦ Ψ w.fst) p₀ :=
      ContinuousAt.comp (hΨ.continuousAt : ContinuousAt Ψ ((WithLp.fstL 2 ℝ H E) p₀))
        (WithLp.fstL 2 ℝ H E).continuous.continuousAt
    have hcont : ContinuousAt (fun w : WithLp 2 (H × E) ↦ ⟪Ψ w.fst, g₀⟫_ℝ) p₀ := by
      convert (innerSL ℝ g₀).continuous.continuousAt.comp hΨ_fst using 1
      ext w; exact real_inner_comm g₀ (Ψ w.fst)
    exact hcont.eventually (Ioi_mem_nhds (by
      change 0 < ⟪g₀, g₀⟫_ℝ; rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.2 hΨp)))
  · ext w
    simp only [mem_inter_iff, mem_preimage, SetValuedMap.mem_graph_iff, mem_image,
      mem_prod, mem_singleton_iff, submersionLift, submersionTarget, W_open]
    refine and_congr_left fun hw ↦ ⟨?_, ?_⟩
    · rintro ⟨y, hy, hyz⟩
      have hw_pos : 0 < ⟪Ψ w.fst, g₀⟫_ℝ := hw
      have hyz' : y • Ψ w.fst = w.snd := hyz
      have hy_eq : ⟪w.snd, Ψ p⟫_ℝ / ⟪Ψ w.fst, Ψ p⟫_ℝ = y := by
        rw [← hyz', real_inner_smul_left]
        exact mul_div_cancel_right₀ y hw_pos.ne'
      refine ⟨?_, ?_⟩
      · rwa [hy_eq]
      · rw [hy_eq, ← hyz', sub_self, map_zero]
    · rintro ⟨hy, hproj⟩
      have hw_pos : 0 < ⟪Ψ w.fst, g₀⟫_ℝ := hw
      have horth_mem : w.snd - yFn w • Ψ w.fst ∈ V₀ := by
        rw [Submodule.mem_orthogonal']
        intro z hz
        rcases Submodule.mem_span_singleton.1 hz with ⟨c, rfl⟩
        rw [real_inner_smul_right, inner_sub_left, real_inner_smul_left]
        have hden : ⟪Ψ w.fst, g₀⟫_ℝ ≠ 0 := hw_pos.ne'
        change c * (⟪w.snd, g₀⟫_ℝ - (⟪w.snd, g₀⟫_ℝ / ⟪Ψ w.fst, g₀⟫_ℝ) * ⟪Ψ w.fst, g₀⟫_ℝ) = 0
        field_simp [hden]; ring
      have hzero : w.snd - yFn w • Ψ w.fst = 0 := by
        have h1 : V₀.orthogonalProjectionOnto (⟨w.snd - yFn w • Ψ w.fst, horth_mem⟩ : V₀) =
            (⟨w.snd - yFn w • Ψ w.fst, horth_mem⟩ : V₀) :=
          Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _
        exact congrArg Subtype.val (h1.symm.trans hproj)
      exact ⟨yFn w, hy, (sub_eq_zero.1 hzero).symm⟩
  · refine WithLp.ofLp_injective 2 <| Prod.ext (WithLp.ofLp_injective 2 <| Prod.ext rfl ?_) ?_
    · change ⟪yBar • g₀, g₀⟫_ℝ / ⟪g₀, g₀⟫_ℝ = yBar
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
        mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hΨp))]
    · have hyb : yFn p₀ = yBar := by
        change ⟪yBar • g₀, g₀⟫_ℝ / ⟪g₀, g₀⟫_ℝ = yBar
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
          mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hΨp))]
      change V₀.orthogonalProjectionOnto (yBar • g₀ - yFn p₀ • g₀) = 0
      rw [hyb, sub_self, map_zero]

private lemma submersionLift_adjoint_solve {F : H → ℝ} {Ψ : H → E} {p : H} {yBar : ℝ}
    (hF : ContDiffAt ℝ 1 F p) (hΨp : Ψ p ≠ 0) (d : E) (u : H)
    (η : WithLp 2 (WithLp 2 (ℝ × ℝ) × ((ℝ ∙ Ψ p)ᗮ : Submodule ℝ E)))
    (hadj : ContinuousLinearMap.adjoint (submersionLiftDeriv F Ψ p yBar) η =
      WithLp.toLp 2 (u, -d)) :
    η.fst.snd = -⟪Ψ p, d⟫_ℝ ∧
      u = η.fst.fst • gradient F p + yBar • ContinuousLinearMap.adjoint (fderiv ℝ Ψ p) d := by
  let g₀ : E := Ψ p
  let V₀ : Submodule ℝ E := (ℝ ∙ g₀)ᗮ
  have hdot_z : ∀ dz : E, ⟪-d, dz⟫_ℝ =
      η.fst.snd * (⟪dz, g₀⟫_ℝ / ‖g₀‖ ^ 2) +
        ⟪(η.snd : E), V₀.orthogonalProjectionOnto dz⟫_ℝ := by
    intro dz
    have h1 := congrArg (fun w ↦ ⟪w, WithLp.toLp 2 ((0 : H), dz)⟫_ℝ) hadj
    rw [ContinuousLinearMap.adjoint_inner_left, submersionLiftDeriv_apply] at h1
    simp only [WithLp.prod_inner_apply, WithLp.toLp_fst, WithLp.toLp_snd, map_zero, smul_zero,
      sub_zero, inner_zero_right, zero_add, RCLike.inner_apply, conj_trivial] at h1
    rw [zero_mul, zero_add, mul_comm (⟪dz, Ψ p⟫_ℝ / ‖Ψ p‖ ^ 2)] at h1
    exact h1.symm
  have hη2 : η.fst.snd = -⟪g₀, d⟫_ℝ := by
    have h1 := hdot_z g₀
    rw [Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero,
      Submodule.coe_zero, inner_zero_right, add_zero, real_inner_self_eq_norm_sq] at h1
    have hn2 : ‖g₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hΨp)
    rw [div_self hn2, mul_one] at h1
    rw [h1.symm, inner_neg_left, real_inner_comm]
  refine ⟨hη2, ext_inner_right ℝ fun dq ↦ ?_⟩
  have hdot_q : ⟪u, dq⟫_ℝ =
      η.fst.fst * fderiv ℝ F p dq +
        (η.fst.snd * (⟪-yBar • fderiv ℝ Ψ p dq, g₀⟫_ℝ / ‖g₀‖ ^ 2) +
          ⟪(η.snd : E), V₀.orthogonalProjectionOnto (-yBar • fderiv ℝ Ψ p dq)⟫_ℝ) := by
    have h1 := congrArg (fun w ↦ ⟪w, WithLp.toLp 2 (dq, (0 : E))⟫_ℝ) hadj
    rw [ContinuousLinearMap.adjoint_inner_left, submersionLiftDeriv_apply] at h1
    simp only [WithLp.prod_inner_apply, WithLp.toLp_fst, WithLp.toLp_snd, zero_sub,
      inner_zero_right, add_zero, RCLike.inner_apply, conj_trivial] at h1
    simpa [g₀, V₀, mul_comm, add_assoc] using h1.symm
  rw [hdot_q, ← hdot_z (-yBar • fderiv ℝ Ψ p dq), inner_add_left,
    real_inner_smul_left (r := yBar), ContinuousLinearMap.adjoint_inner_left]
  have hg := (hF.differentiableAt one_ne_zero).hasGradientAt
  rw [hasGradientAt_iff_hasFDerivAt] at hg
  rw [hg.fderiv, InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
    inner_neg_left, real_inner_smul_right]
  ring

private lemma submersionLift_adjoint_witness {F : H → ℝ} {Ψ : H → E} {p : H} {yBar : ℝ}
    (hF : ContDiffAt ℝ 1 F p) (d : E) (ξ₁ : ℝ) :
    ContinuousLinearMap.adjoint (submersionLiftDeriv F Ψ p yBar)
      (WithLp.toLp 2 (WithLp.toLp 2 (ξ₁, -⟪Ψ p, d⟫_ℝ),
        ((ℝ ∙ Ψ p)ᗮ : Submodule ℝ E).orthogonalProjectionOnto (-d))) =
      WithLp.toLp 2
        (ξ₁ • gradient F p + yBar • ContinuousLinearMap.adjoint (fderiv ℝ Ψ p) d, -d) := by
  let g₀ : E := Ψ p
  let V₀ : Submodule ℝ E := (ℝ ∙ g₀)ᗮ
  refine ext_inner_right ℝ fun dqdz ↦ ?_
  rcases dqdz with ⟨dq, dz⟩
  rw [ContinuousLinearMap.adjoint_inner_left, submersionLiftDeriv_apply]
  have hproj_id : ∀ r : E, (-⟪g₀, d⟫_ℝ) * (⟪r, g₀⟫_ℝ / ‖g₀‖ ^ 2) +
      ⟪V₀.orthogonalProjectionOnto (-d), V₀.orthogonalProjectionOnto r⟫_ℝ = ⟪-d, r⟫_ℝ := by
    intro r
    have hdecomp : (-d : E) = (ℝ ∙ g₀).starProjection (-d) + V₀.starProjection (-d) :=
      (Submodule.starProjection_add_starProjection_orthogonal (-d)).symm
    have h1 : ⟪-d, r⟫_ℝ = ⟪(ℝ ∙ g₀).starProjection (-d), r⟫_ℝ +
        ⟪V₀.starProjection (-d), r⟫_ℝ := by
      conv_lhs => rw [hdecomp]
      rw [inner_add_left]
    rw [h1, Submodule.starProjection_singleton, real_inner_smul_left, inner_neg_right,
      real_inner_comm g₀ r]
    have hproj_inner : ⟪V₀.orthogonalProjectionOnto (-d), V₀.orthogonalProjectionOnto r⟫_ℝ =
        ⟪V₀.starProjection (-d), r⟫_ℝ := by
      change ⟪V₀.starProjection (-d), V₀.starProjection r⟫_ℝ = ⟪V₀.starProjection (-d), r⟫_ℝ
      rw [Submodule.inner_starProjection_left_eq_right V₀ (-d) (V₀.starProjection r),
        Submodule.inner_starProjection_left_eq_right V₀ (-d) r,
        Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem V₀ r)]
    rw [hproj_inner]; simp; ring
  have hg := (hF.differentiableAt one_ne_zero).hasGradientAt
  rw [hasGradientAt_iff_hasFDerivAt] at hg
  simp only [WithLp.prod_inner_apply, WithLp.toLp_fst, WithLp.toLp_snd, inner_add_left,
    real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
  rw [hg.fderiv]
  have hsub_goal : ξ₁ * ⟪gradient F p, dq⟫_ℝ +
      ((-⟪g₀, d⟫_ℝ) * (⟪dz - yBar • fderiv ℝ Ψ p dq, g₀⟫_ℝ / ‖g₀‖ ^ 2) +
        ⟪V₀.orthogonalProjectionOnto (-d),
          V₀.orthogonalProjectionOnto (dz - yBar • fderiv ℝ Ψ p dq)⟫_ℝ) =
      ξ₁ * ⟪gradient F p, dq⟫_ℝ + yBar * ⟪d, fderiv ℝ Ψ p dq⟫_ℝ + ⟪-d, dz⟫_ℝ := by
    rw [hproj_id, inner_sub_right, real_inner_smul_right, inner_neg_left, inner_neg_left]
    ring
  simpa [g₀, V₀, RCLike.inner_apply, mul_comm, add_assoc] using hsub_goal

/-- Exact Fréchet coderivative formula for `q ↦ {y • Ψ(q) | y ∈ ∂δ_{(-∞, 0]}(F(q))}` at a
`C¹` point where `F(p) = 0 → ∇F(p) ≠ 0 ∧ Ψ(p) ≠ 0`. -/
theorem innerRegularCoderivative_smul_subdiff_Iic_zero_iff
    {F : H → ℝ} {Ψ : H → E} {p : H} {yBar : ℝ} {d : E} {u : H}
    (hF : ContDiffAt ℝ 1 F p) (hΨ : ContDiffAt ℝ 1 Ψ p)
    (hp : F p ≤ 0) (hF0 : F p = 0 → gradient F p ≠ 0) (hΨ0 : F p = 0 → Ψ p ≠ 0)
    (hyBar : yBar ∈ VariationalAnalysis.innerLimitingSubdiff indicatorNonpos (F p)) :
    u ∈ VariationalAnalysis.innerRegularCoderivative
      (fun q : H ↦ (fun y : ℝ ↦ y • Ψ q) ''
        VariationalAnalysis.innerLimitingSubdiff indicatorNonpos (F q)) p (yBar • Ψ p) d ↔
    ∃ ξ₁ ∈ VariationalAnalysis.innerRegularCoderivative
      (VariationalAnalysis.innerLimitingSubdiff indicatorNonpos) (F p) yBar ⟪Ψ p, d⟫_ℝ,
      u = ξ₁ • gradient F p + yBar • ContinuousLinearMap.adjoint (fderiv ℝ Ψ p) d := by
  let ℳ : H → Set E := fun q ↦ (fun y : ℝ ↦ y • Ψ q) ''
    VariationalAnalysis.innerLimitingSubdiff indicatorNonpos (F q)
  rcases eq_or_lt_of_le hp with hp0 | hplt
  · have hFgrad : gradient F p ≠ 0 := hF0 hp0
    have hΨp : Ψ p ≠ 0 := hΨ0 hp0
    let g₀ : E := Ψ p
    let V₀ : Submodule ℝ E := (ℝ ∙ g₀)ᗮ
    let Λ := submersionLift Ψ F p
    let p₀ : WithLp 2 (H × E) := WithLp.toLp 2 (p, yBar • g₀)
    let S_tot := submersionTarget Ψ p
    let W_open : Set (WithLp 2 (H × E)) := {w | 0 < ⟪Ψ w.fst, g₀⟫_ℝ}
    obtain ⟨hΛ1, hΛ_fd⟩ := hasFDerivAt_submersionLift (yBar := yBar) hF hΨ hΨp
    obtain ⟨hsurj, hW_nhds, hgraph_eq, hΛp₀⟩ :=
      submersionLift_surjective_and_graph_eq (yBar := yBar) hF hΨ hFgrad hΨp
    rw [VariationalAnalysis.mem_innerRegularCoderivative_iff_mem_innerFrechetNormalCone_graph]
    have hcone_eq : VariationalAnalysis.innerFrechetNormalCone
        (WithLp.ofLp ⁻¹' SetValuedMap.graph ℳ) p₀ =
        VariationalAnalysis.innerFrechetNormalCone (Λ ⁻¹' S_tot) p₀ := by
      ext ξ
      simp only [VariationalAnalysis.mem_innerFrechetNormalCone_iff,
        VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos]
      constructor <;> rintro ⟨hp_mem, hε⟩
      · refine ⟨?_, fun ε hεpos ↦ ?_⟩
        · have h1 : p₀ ∈ (WithLp.ofLp ⁻¹' SetValuedMap.graph ℳ) ∩ W_open :=
            ⟨hp_mem, mem_of_mem_nhds hW_nhds⟩
          rw [hgraph_eq] at h1; exact h1.1
        · obtain ⟨δ₁, hδ₁, hball₁⟩ := hε ε hεpos
          obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.1 hW_nhds
          refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz hnorm ↦ ?_⟩
          have hz' : z ∈ (Λ ⁻¹' S_tot) ∩ W_open := ⟨hz, hball₂ (Metric.mem_ball.2
            (by rw [dist_eq_norm]; exact hnorm.trans_le (min_le_right _ _)))⟩
          rw [← hgraph_eq] at hz'
          exact hball₁ z hz'.1 (hnorm.trans_le (min_le_left _ _))
      · refine ⟨?_, fun ε hεpos ↦ ?_⟩
        · have h1 : p₀ ∈ (Λ ⁻¹' S_tot) ∩ W_open := ⟨hp_mem, mem_of_mem_nhds hW_nhds⟩
          rw [← hgraph_eq] at h1; exact h1.1
        · obtain ⟨δ₁, hδ₁, hball₁⟩ := hε ε hεpos
          obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.1 hW_nhds
          refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz hnorm ↦ ?_⟩
          have hz' : z ∈ (WithLp.ofLp ⁻¹' SetValuedMap.graph ℳ) ∩ W_open := ⟨hz, hball₂
            (Metric.mem_ball.2 (by rw [dist_eq_norm]; exact hnorm.trans_le (min_le_right _ _)))⟩
          rw [hgraph_eq] at hz'
          exact hball₁ z hz'.1 (hnorm.trans_le (min_le_left _ _))
    rw [hcone_eq,
      VariationalAnalysis.innerFrechetNormalCone_preimage_eq_of_contDiffAt_surjective hΛ1
        (hΛ_fd.fderiv ▸ hsurj), hΛ_fd.fderiv]
    simp only [mem_image]
    constructor
    · rintro ⟨η, hη, hadj⟩
      rw [hΛp₀] at hη
      obtain ⟨hη2, hu_eq⟩ := submersionLift_adjoint_solve hF hΨp d u η hadj
      refine ⟨η.fst.fst, ?_, hu_eq⟩
      rw [VariationalAnalysis.mem_innerRegularCoderivative_iff_mem_innerFrechetNormalCone_graph]
      have heq_p : WithLp.toLp 2 (η.fst.fst, -⟪g₀, d⟫_ℝ) = η.fst :=
        WithLp.ofLp_injective 2 <| Prod.ext rfl hη2.symm
      rw [heq_p]
      exact mem_innerFrechetNormalCone_prod_singleton_zero_iff.1 hη
    · rintro ⟨ξ₁, hξ₁, rfl⟩
      refine ⟨WithLp.toLp 2 (WithLp.toLp 2 (ξ₁, -⟪g₀, d⟫_ℝ), V₀.orthogonalProjectionOnto (-d)), ?_,
        submersionLift_adjoint_witness hF d ξ₁⟩
      rw [hΛp₀]
      have hξ₁_cone :=
        VariationalAnalysis.mem_innerRegularCoderivative_iff_mem_innerFrechetNormalCone_graph.1 hξ₁
      exact mem_innerFrechetNormalCone_prod_singleton_zero_iff.2 hξ₁_cone
  · have hyBar0 : yBar = 0 := (mem_innerLimitingSubdiff_indicatorNonpos_iff.1 hyBar).2.2 hplt
    subst hyBar0
    have hU_nhds : {q : H | F q < 0} ∈ 𝓝 p := hF.continuousAt.eventually (Iio_mem_nhds hplt)
    have hgraph_loc : (WithLp.ofLp ⁻¹' SetValuedMap.graph ℳ) ∩
        (WithLp.fstL 2 ℝ H E ⁻¹' {q : H | F q < 0}) =
        (WithLp.ofLp ⁻¹' (Set.univ ×ˢ {(0 : E)})) ∩
        (WithLp.fstL 2 ℝ H E ⁻¹' {q : H | F q < 0}) := by
      ext w
      simp only [mem_inter_iff, mem_preimage, SetValuedMap.mem_graph_iff, mem_image,
        mem_innerLimitingSubdiff_indicatorNonpos_iff, mem_prod, mem_univ, mem_singleton_iff,
        true_and, ℳ]
      refine and_congr_left fun hw ↦ ⟨?_, ?_⟩
      · rintro ⟨y, ⟨_, _, hlt⟩, hyw⟩; rw [← hyw, hlt hw, zero_smul]
      · intro hw0; exact ⟨0, ⟨hw.le, le_rfl, fun _ ↦ rfl⟩, by rw [hw0, zero_smul]⟩
    have hcone_zero : VariationalAnalysis.innerFrechetNormalCone
        (WithLp.ofLp ⁻¹' SetValuedMap.graph ℳ) (WithLp.toLp 2 (p, (0 : E))) =
        VariationalAnalysis.innerFrechetNormalCone
          (WithLp.ofLp ⁻¹' (Set.univ ×ˢ {(0 : E)})) (WithLp.toLp 2 (p, (0 : E))) := by
      have hW : (WithLp.fstL 2 ℝ H E ⁻¹' {q : H | F q < 0}) ∈ 𝓝 (WithLp.toLp 2 (p, (0 : E))) :=
        (WithLp.fstL 2 ℝ H E).continuous.continuousAt.preimage_mem_nhds hU_nhds
      ext ξ
      simp only [VariationalAnalysis.mem_innerFrechetNormalCone_iff,
        VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos]
      constructor <;> rintro ⟨hp_mem, hε⟩
      · refine ⟨⟨trivial, rfl⟩, fun ε hεpos ↦ ?_⟩
        obtain ⟨δ₁, hδ₁, hball₁⟩ := hε ε hεpos
        obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.1 hW
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz hnorm ↦ ?_⟩
        have hz' : z ∈ (WithLp.ofLp ⁻¹' (Set.univ ×ˢ {(0 : E)})) ∩
            (WithLp.fstL 2 ℝ H E ⁻¹' {q : H | F q < 0}) :=
          ⟨hz, hball₂ (Metric.mem_ball.2
            (by rw [dist_eq_norm]; exact hnorm.trans_le (min_le_right _ _)))⟩
        rw [← hgraph_loc] at hz'
        exact hball₁ z hz'.1 (hnorm.trans_le (min_le_left _ _))
      · refine ⟨?_, fun ε hεpos ↦ ?_⟩
        · have h1 : WithLp.toLp 2 (p, (0 : E)) ∈ (WithLp.ofLp ⁻¹' (Set.univ ×ˢ {(0 : E)})) ∩
              (WithLp.fstL 2 ℝ H E ⁻¹' {q : H | F q < 0}) :=
            ⟨⟨trivial, rfl⟩, mem_of_mem_nhds hW⟩
          rw [← hgraph_loc] at h1; exact h1.1
        · obtain ⟨δ₁, hδ₁, hball₁⟩ := hε ε hεpos
          obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.1 hW
          refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz hnorm ↦ ?_⟩
          have hz' : z ∈ (WithLp.ofLp ⁻¹' SetValuedMap.graph ℳ) ∩
              (WithLp.fstL 2 ℝ H E ⁻¹' {q : H | F q < 0}) :=
            ⟨hz, hball₂ (Metric.mem_ball.2
              (by rw [dist_eq_norm]; exact hnorm.trans_le (min_le_right _ _)))⟩
          rw [hgraph_loc] at hz'
          exact hball₁ z hz'.1 (hnorm.trans_le (min_le_left _ _))
    rw [VariationalAnalysis.mem_innerRegularCoderivative_iff_mem_innerFrechetNormalCone_graph,
      zero_smul, hcone_zero]
    have hlhs_iff : WithLp.toLp 2 (u, -d) ∈
        VariationalAnalysis.innerFrechetNormalCone
          (WithLp.ofLp ⁻¹' (Set.univ ×ˢ {(0 : E)})) (WithLp.toLp 2 (p, (0 : E))) ↔ u = 0 := by
      rw [mem_innerFrechetNormalCone_prod_singleton_zero_iff]
      simp
    rw [hlhs_iff]
    have hrhs_zero : VariationalAnalysis.innerRegularCoderivative
        (VariationalAnalysis.innerLimitingSubdiff indicatorNonpos) (F p) 0 ⟪Ψ p, d⟫_ℝ = {0} := by
      ext ξ₁
      rw [VariationalAnalysis.mem_innerRegularCoderivative_iff_mem_innerFrechetNormalCone_graph]
      change WithLp.toLp 2 (ξ₁, -⟪Ψ p, d⟫_ℝ) ∈
        VariationalAnalysis.innerFrechetNormalCone
          (WithLp.ofLp ⁻¹' SetValuedMap.graph
            (VariationalAnalysis.innerLimitingSubdiff
              (VariationalAnalysis.charIndicator (Set.Iic 0))))
          (WithLp.toLp 2 (F p, 0)) ↔ ξ₁ = 0
      rw [VariationalAnalysis.mem_innerFrechetNormalCone_graph_subdiff_Iic_zero_of_lt hplt]; rfl
    simp [hrhs_zero]

/-- Exact limiting coderivative formula for `q ↦ {y • Ψ(q) | y ∈ ∂δ_{(-∞, 0]}(F(q))}` at a
`C¹` point where `F(p) = 0 → ∇F(p) ≠ 0 ∧ Ψ(p) ≠ 0`. -/
theorem innerLimitingCoderivative_smul_subdiff_Iic_zero_iff
    {F : H → ℝ} {Ψ : H → E} {p : H} {yBar : ℝ} {d : E} {u : H}
    (hF : ContDiffAt ℝ 1 F p) (hΨ : ContDiffAt ℝ 1 Ψ p)
    (hp : F p ≤ 0) (hF0 : F p = 0 → gradient F p ≠ 0) (hΨ0 : F p = 0 → Ψ p ≠ 0)
    (hyBar : yBar ∈ VariationalAnalysis.innerLimitingSubdiff indicatorNonpos (F p)) :
    u ∈ VariationalAnalysis.innerLimitingCoderivative
      (fun q : H ↦ (fun y : ℝ ↦ y • Ψ q) ''
        VariationalAnalysis.innerLimitingSubdiff indicatorNonpos (F q)) p (yBar • Ψ p) d ↔
    ∃ ξ₁ ∈ VariationalAnalysis.innerSecondOrderSubdiff indicatorNonpos (F p) yBar ⟪Ψ p, d⟫_ℝ,
      u = ξ₁ • gradient F p + yBar • ContinuousLinearMap.adjoint (fderiv ℝ Ψ p) d := by
  let ℳ : H → Set E := fun q ↦ (fun y : ℝ ↦ y • Ψ q) ''
    VariationalAnalysis.innerLimitingSubdiff indicatorNonpos (F q)
  rcases eq_or_lt_of_le hp with hp0 | hplt
  · have hFgrad : gradient F p ≠ 0 := hF0 hp0
    have hΨp : Ψ p ≠ 0 := hΨ0 hp0
    let g₀ : E := Ψ p
    let V₀ : Submodule ℝ E := (ℝ ∙ g₀)ᗮ
    let Λ := submersionLift Ψ F p
    let p₀ : WithLp 2 (H × E) := WithLp.toLp 2 (p, yBar • g₀)
    let S_gph : Set (WithLp 2 (ℝ × ℝ)) :=
      WithLp.ofLp ⁻¹' SetValuedMap.graph (VariationalAnalysis.innerLimitingSubdiff indicatorNonpos)
    let S_tot := submersionTarget Ψ p
    let W_open : Set (WithLp 2 (H × E)) := {w | 0 < ⟪Ψ w.fst, g₀⟫_ℝ}
    obtain ⟨hΛ1, hΛ_fd⟩ := hasFDerivAt_submersionLift (yBar := yBar) hF hΨ hΨp
    obtain ⟨hsurj, hW_nhds, hgraph_eq, hΛp₀⟩ :=
      submersionLift_surjective_and_graph_eq (yBar := yBar) hF hΨ hFgrad hΨp
    have hStot_closed : IsClosed S_tot := by
      have hgph_closed : IsClosed S_gph :=
        VariationalAnalysis.isClosed_graph_innerLimitingSubdiff_charIndicator_Iic_zero.preimage
          (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous
      exact (hgph_closed.prod isClosed_singleton).preimage
        (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (ℝ × ℝ)) V₀).continuous
    have hStot_mem : Λ p₀ ∈ S_tot := by
      rw [show Λ p₀ = WithLp.toLp 2 (WithLp.toLp 2 (F p, yBar), (0 : V₀)) from hΛp₀]
      exact ⟨hyBar, rfl⟩
    have hW_prod : ((WithLp.prodContinuousLinearEquiv 2 ℝ H E).symm ⁻¹' W_open) ∈
        𝓝 (p, yBar • g₀) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ H E).symm.continuous.continuousAt.preimage_mem_nhds
        hW_nhds
    have hgraph_prod : SetValuedMap.graph ℳ ∩
        ((WithLp.prodContinuousLinearEquiv 2 ℝ H E).symm ⁻¹' W_open) =
        SetValuedMap.graph (fun q : H ↦ {z : E | Λ (WithLp.toLp 2 (q, z)) ∈ S_tot}) ∩
          ((WithLp.prodContinuousLinearEquiv 2 ℝ H E).symm ⁻¹' W_open) := by
      ext ⟨q, z⟩
      exact eq_iff_iff.1 (congrArg (WithLp.toLp 2 (q, z) ∈ ·) hgraph_eq)
    have hlim_congr := congrArg (u ∈ ·)
      (VariationalAnalysis.innerLimitingCoderivative_congr_graph_nhds hW_prod hgraph_prod d)
    dsimp only [p₀, g₀] at hlim_congr
    rw [hlim_congr,
      VariationalAnalysis.mem_innerLimitingCoderivative_iff_mem_innerLimitingNormalCone_graph]
    have hset_eq : (WithLp.ofLp ⁻¹' SetValuedMap.graph
        (fun q : H ↦ {z : E | Λ (WithLp.toLp 2 (q, z)) ∈ S_tot})) = Λ ⁻¹' S_tot := by
      ext w; rfl
    rw [hset_eq,
      VariationalAnalysis.innerLimitingNormalCone_preimage_eq_of_contDiffAt_surjective hΛ1
        hStot_mem ⟨Set.univ, Filter.univ_mem, by simpa using hStot_closed⟩ (hΛ_fd.fderiv ▸ hsurj),
      hΛ_fd.fderiv]
    simp only [mem_image]
    constructor
    · rintro ⟨η, hη, hadj⟩
      rw [hΛp₀] at hη
      obtain ⟨hη2, hu_eq⟩ := submersionLift_adjoint_solve hF hΨp d u η hadj
      refine ⟨η.fst.fst, ?_, hu_eq⟩
      rw [VariationalAnalysis.innerSecondOrderSubdiff_def,
        VariationalAnalysis.mem_innerLimitingCoderivative_iff_mem_innerLimitingNormalCone_graph]
      have heq_p : WithLp.toLp 2 (η.fst.fst, -⟪g₀, d⟫_ℝ) = η.fst :=
        WithLp.ofLp_injective 2 <| Prod.ext rfl hη2.symm
      rw [heq_p]
      exact (VariationalAnalysis.mem_innerLimitingNormalCone_prodLp_iff.1 hη).1
    · rintro ⟨ξ₁, hξ₁, rfl⟩
      refine ⟨WithLp.toLp 2 (WithLp.toLp 2 (ξ₁, -⟪g₀, d⟫_ℝ), V₀.orthogonalProjectionOnto (-d)), ?_,
        submersionLift_adjoint_witness hF d ξ₁⟩
      dsimp only [S_tot, submersionTarget]
      rw [hΛp₀, VariationalAnalysis.mem_innerLimitingNormalCone_prodLp_iff]
      refine ⟨?_, ?_⟩
      · rw [VariationalAnalysis.innerSecondOrderSubdiff_def,
          VariationalAnalysis.mem_innerLimitingCoderivative_iff_mem_innerLimitingNormalCone_graph]
          at hξ₁
        exact hξ₁
      · rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff]
        refine ⟨fun _ ↦ (0 : V₀), fun _ ↦ innerSL ℝ (V₀.orthogonalProjectionOnto (-d)),
          fun _ ↦ ?_, tendsto_const_nhds, tendsto_const_nhds⟩
        rw [VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos]
        refine ⟨rfl, fun ε hε ↦ ⟨(1 : ℝ), zero_lt_one, fun z hz _ ↦ ?_⟩⟩
        rw [mem_singleton_iff.1 hz]
        simp
  · have hyBar0 : yBar = 0 := (mem_innerLimitingSubdiff_indicatorNonpos_iff.1 hyBar).2.2 hplt
    subst hyBar0
    have hU_nhds : {q : H | F q < 0} ∈ 𝓝 p := hF.continuousAt.eventually (Iio_mem_nhds hplt)
    have hW_prod : {q : H | F q < 0} ×ˢ (Set.univ : Set E) ∈ 𝓝 (p, (0 : E)) := by
      rw [nhds_prod_eq]; exact Filter.prod_mem_prod hU_nhds univ_mem
    have hgraph_prod : SetValuedMap.graph ℳ ∩ ({q : H | F q < 0} ×ˢ (Set.univ : Set E)) =
        SetValuedMap.graph (fun _ : H ↦ {(0 : E)}) ∩ ({q : H | F q < 0} ×ˢ (Set.univ : Set E)) := by
      ext ⟨q, z⟩
      simp only [mem_inter_iff, SetValuedMap.mem_graph_iff, mem_image,
        mem_innerLimitingSubdiff_indicatorNonpos_iff, mem_prod, mem_univ, and_true,
        mem_singleton_iff, ℳ]
      refine and_congr_left fun hq ↦ ⟨?_, ?_⟩
      · rintro ⟨y, ⟨_, _, hlt⟩, hyz⟩; rw [← hyz, hlt hq, zero_smul]
      · intro hz0; exact ⟨0, ⟨hq.le, le_rfl, fun _ ↦ rfl⟩, by rw [hz0, zero_smul]⟩
    rw [zero_smul, VariationalAnalysis.innerLimitingCoderivative_congr_graph_nhds
      hW_prod hgraph_prod d]
    have hlhs_zero : VariationalAnalysis.innerLimitingCoderivative (fun _ : H ↦ {(0 : E)}) p 0 d =
        {0} := by
      ext u'
      rw [VariationalAnalysis.mem_innerLimitingCoderivative_iff_mem_innerLimitingNormalCone_graph]
      have hset : (WithLp.ofLp ⁻¹' SetValuedMap.graph (fun _ : H ↦ {(0 : E)}) :
          Set (WithLp 2 (H × E))) = WithLp.ofLp ⁻¹' (Set.univ ×ˢ {(0 : E)}) := by ext w; simp
      rw [hset, VariationalAnalysis.mem_innerLimitingNormalCone_prodLp_iff,
        VariationalAnalysis.innerLimitingNormalCone_univ, mem_singleton_iff]
      have hmem0 : -d ∈ VariationalAnalysis.innerLimitingNormalCone ({0} : Set E) 0 := by
        rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff]
        refine ⟨fun _ ↦ (0 : E), fun _ ↦ innerSL ℝ (-d), fun _ ↦ ?_,
          tendsto_const_nhds, tendsto_const_nhds⟩
        rw [VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos]
        refine ⟨rfl, fun ε _ ↦ ⟨1, zero_lt_one, fun z hz _ ↦ ?_⟩⟩
        rw [mem_singleton_iff.1 hz]; simp
      exact ⟨fun h ↦ h.1, fun hu ↦ ⟨hu, hmem0⟩⟩
    rw [hlhs_zero, mem_singleton_iff]
    have hrhs_zero : VariationalAnalysis.innerSecondOrderSubdiff
        indicatorNonpos (F p) 0 ⟪Ψ p, d⟫_ℝ = {0} :=
      VariationalAnalysis.innerSecondOrderSubdiff_charIndicator_Iic_zero_of_lt hplt _
    simp [hrhs_zero]

end SubmersionMultiplier

/-! ### Second-Order Subdifferential of the Composite Indicator (Lemma 2.1) -/

section CompositeSecondOrder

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

/-- Exact second-order subdifferential formula for `compositeIndicator F` under `C²` regularity
and `HasMFCQAt` (Lemma 2.1, eq. (6)). -/
theorem innerSecondOrderSubdiff_compositeIndicator_eq_of_hasMFCQAt
    {F : WithLp 2 (X × W) → ℝ} {p vBar v' : WithLp 2 (X × W)}
    (hF : ContDiffAt ℝ 2 F p) (hp : F p ≤ 0) (hmfcq : HasMFCQAt F p)
    (hvBar : vBar ∈ VariationalAnalysis.innerLimitingSubdiff (compositeIndicator F) p) :
    VariationalAnalysis.innerSecondOrderSubdiff (compositeIndicator F) p vBar v' =
      ⋃ (yBar : ℝ) (_ : yBar ∈ VariationalAnalysis.innerLimitingSubdiff indicatorNonpos (F p) ∧
        yBar • gradient F p = vBar),
        (fun u ↦ yBar • fderiv ℝ (gradient F) p v' + u) '' omega1 F p yBar v' := by
  have hF1 : ContDiffAt ℝ 1 F p := hF.of_le one_le_two
  have hFgrad : F p = 0 → gradient F p ≠ 0 :=
    gradient_ne_zero_of_hasMFCQAt (hF1.differentiableAt one_ne_zero) hmfcq
  have hev_eq : VariationalAnalysis.innerLimitingSubdiff (compositeIndicator F) =ᶠ[𝓝 p]
      (fun q : WithLp 2 (X × W) ↦ (fun y : ℝ ↦ y • gradient F q) ''
        VariationalAnalysis.innerLimitingSubdiff indicatorNonpos (F q)) :=
    ((hF1.eventually (by decide)).and (eventually_hasMFCQAt_of_contDiffAt hF1 hmfcq)).mono
      fun _ ⟨hq1, hqm⟩ ↦
        innerLimitingSubdiff_compositeIndicator_eq_of_contDiffAt_of_hasMFCQAt hq1 hqm
  rw [VariationalAnalysis.innerSecondOrderSubdiff_def,
    innerLimitingCoderivative_congr_eventuallyEq hev_eq]
  have hvBar' : vBar ∈ (fun y : ℝ ↦ y • gradient F p) ''
      VariationalAnalysis.innerLimitingSubdiff indicatorNonpos (F p) := by
    rwa [← innerLimitingSubdiff_compositeIndicator_eq_of_hasMFCQAt hF1 hp hmfcq]
  rcases hvBar' with ⟨yBar, hyBar, rfl⟩
  have huniq : ∀ y : ℝ, y ∈ VariationalAnalysis.innerLimitingSubdiff indicatorNonpos (F p) →
      y • gradient F p = yBar • gradient F p → y = yBar := by
    intro y hy heq
    rcases eq_or_lt_of_le hp with hp0 | hplt
    · exact sub_eq_zero.1 ((smul_eq_zero.1 (by rw [sub_smul, heq, sub_self])).resolve_right
        (hFgrad hp0))
    · rw [(mem_innerLimitingSubdiff_indicatorNonpos_iff.1 hy).2.2 hplt,
        (mem_innerLimitingSubdiff_indicatorNonpos_iff.1 hyBar).2.2 hplt]
  ext u
  rw [innerLimitingCoderivative_smul_subdiff_Iic_zero_iff hF1 (contDiffAt_gradient_of_two hF) hp
    hFgrad hFgrad hyBar, mem_iUnion]
  simp only [mem_iUnion, mem_image, mem_omega1_iff, exists_prop]
  constructor
  · rintro ⟨ξ₁, hξ₁, rfl⟩
    refine ⟨yBar, ⟨hyBar, rfl⟩, ξ₁ • gradient F p, ⟨ξ₁, hξ₁, rfl⟩, ?_⟩
    rw [VariationalAnalysis.adjoint_fderiv_gradient_eq_of_contDiffAt hF, add_comm]
  · rintro ⟨y, ⟨hy, hy_eq⟩, w, ⟨ξ₁, hξ₁, rfl⟩, rfl⟩
    have hy_rfl : y = yBar := huniq y hy hy_eq
    subst hy_rfl
    refine ⟨ξ₁, hξ₁, ?_⟩
    rw [VariationalAnalysis.adjoint_fderiv_gradient_eq_of_contDiffAt hF, add_comm]

/-- Upper inclusion version of Lemma 2.1 (eq. (6)). -/
theorem innerSecondOrderSubdiff_compositeIndicator_subset_of_hasMFCQAt
    {F : WithLp 2 (X × W) → ℝ} {p vBar v' : WithLp 2 (X × W)}
    (hF : ContDiffAt ℝ 2 F p) (hp : F p ≤ 0) (hmfcq : HasMFCQAt F p)
    (hvBar : vBar ∈ VariationalAnalysis.innerLimitingSubdiff (compositeIndicator F) p) :
    VariationalAnalysis.innerSecondOrderSubdiff (compositeIndicator F) p vBar v' ⊆
      ⋃ (yBar : ℝ) (_ : yBar ∈ VariationalAnalysis.innerLimitingSubdiff indicatorNonpos (F p) ∧
        yBar • gradient F p = vBar),
        (fun u ↦ yBar • fderiv ℝ (gradient F) p v' + u) '' omega1 F p yBar v' :=
  (innerSecondOrderSubdiff_compositeIndicator_eq_of_hasMFCQAt hF hp hmfcq hvBar).subset

end CompositeSecondOrder

end Papers.arxiv_1811_05144
