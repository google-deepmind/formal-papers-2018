module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Kolar, Hubert Rams, Markus Schöberl,
   "Application of Symmetry Groups to the Observability Analysis of Partial Differential
   Equations", arXiv:1804.01717 (v1), https://arxiv.org/abs/1804.01717. Original paper copyright
   (c) 2018 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1804_01717.Observability
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Singular Academic PDE Observability Example (Section IV-B)

Explicit formal verification of Theorem 2 on the singular nonlinear
academic example from Section IV-B of Kolar, Rams, and Schöberl (`arXiv:1804.01717v1`),
together with
characteristic-transport / heat-energy uniqueness, concrete well-posedness, and unconditional
non-observability on `[0, ∞)`, under standard Lean axioms:

1. **System (`academicExSys`)**: open bundle domain `Edom = {p | 0 < p.x 0}`, evolution equations
   `∂_t x¹ = x¹ x² ∂_z² x¹ + u`, `∂_t x² = ∂_z x² - (x²)² ∂_z² x¹ + (x²/x¹)(∂_z x¹ - u)`, BCs
   `∂_z x¹(0, t) = 0`, `x¹(0, t) x²(0, t) = 1`, `∂_z x¹(1, t) = 0`, and midpoint derivative output
   `y = ∂_z x¹(1/2, t)` at `z₀ = 1/2`.
2. **Symmetry & Theorem 2 (`academicExVF`, `academicExFlow`)**: generator
   `v = ∂_{x¹} - (x² / x¹) ∂_{x²}`, vanishing of `L_{j²(v)} Φ_PDE` on `S²` and boundary/output Lie
   derivatives on `B_A`, `B_B`, explicit local flow `(z, t, x¹ + ε, x¹ x² / (x¹ + ε), u)` for
   `ε > -x¹`, and indistinguishable family `![1 + t + ε, 1 / (1 + t + ε)]` (`ε > -1`).
3. **Characteristic & energy uniqueness on `[0, ∞)`**: for every smooth solution on `[0, 1] × [0,
   ∞)`, `P = x¹ x²` satisfies `∂_t P = ∂_z P` with `P(0, ·) = 1`, forcing `x¹ x² = 1` along
   characteristics and reducing `x¹` to `∂_t x¹ = ∂_z² x¹ + u`, yielding uniqueness via `L²` energy
   decay, `academicExSys_isWellPosedOn_nonnegTimeDom`, and `academicExSys_not_observableOn_witness`.

## Main declarations

- `academicExEdom`, `academicExSys`, `academicExSys_isSmooth`, `academicExSys_isRegularBC`.
- `academicExVF`, `academicExFlow`, `academicExVF_lieDeriv_pdeMap`,
  `academicExVF_lieDeriv_bdyMapA`, `academicExVF_lieDeriv_bdyMapB`,
  `academicExVF_lieDeriv_outputMap`, `academicExVF_bundleFlow_eq`.
- `academicExSol`, `academicExShiftedSol`, `academicExSol_isPDESolution`,
  `academicExShiftedSol_isPDESolution`, `academicExShiftedSol_isPDESolution_nonnegTimeDom`,
  `academicExSys_exists_indistinguishable_flowFamily`, `academicExSys_not_observableOn`.
- `academicExSys_prod_eq_one`, `academicExSys_unique_on_nonnegTimeDom`, `academicExStateSet`,
  `academicExSys_isWellPosedOn_nonnegTimeDom`, `academicExSys_not_observableOn_witness`,
  `academicExSys_not_observableOn_singletonInput`.

## Source correspondence

- Kolar, Rams, and Schöberl (`arXiv:1804.01717v1`, MTNS 2018), Section IV-B
  (singular academic PDE example).

-/

public section

noncomputable section

namespace Papers.arxiv_1804_01717

open Filter Function Manifold MeasureTheory Set TopologicalSpace
open scoped ContDiff Manifold Topology

/-! ### 1. Calculus, integral-curve, and energy helpers -/

section Helpers

private lemma contDiff_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ f₁ : E → ℝ} (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁) :
    ContDiff ℝ ∞ (fun y ↦ (![f₀ y, f₁ y] : Fin 2 → ℝ)) :=
  contDiff_pi.mpr fun i ↦ by fin_cases i <;> assumption

private lemma contDiff_single {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ : E → ℝ} (h₀ : ContDiff ℝ ∞ f₀) :
    ContDiff ℝ ∞ (fun y ↦ (![f₀ y] : Fin 1 → ℝ)) :=
  contDiff_pi.mpr fun i ↦ by fin_cases i; exact h₀

private lemma contDiffAt_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ f₁ : E → ℝ} {p : E} (h₀ : ContDiffAt ℝ ∞ f₀ p) (h₁ : ContDiffAt ℝ ∞ f₁ p) :
    ContDiffAt ℝ ∞ (fun y ↦ (![f₀ y, f₁ y] : Fin 2 → ℝ)) p :=
  contDiffAt_pi.mpr fun i ↦ by fin_cases i <;> assumption

private lemma fderiv_apply_eq_of_hasDerivAt {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E → G} {r w : E} {d : G} (hF : DifferentiableAt ℝ F r)
    (hd : HasDerivAt (fun s : ℝ ↦ F (r + s • w)) d 0) :
    fderiv ℝ F r w = d := by
  have hline : HasDerivAt (fun s : ℝ ↦ r + s • w) w 0 := by
    have h0 : HasDerivAt (fun s : ℝ ↦ r + s • w) ((0 : E) + (1 : ℝ) • w) 0 :=
      (hasDerivAt_const (0 : ℝ) r).add ((hasDerivAt_id (0 : ℝ)).smul_const w)
    exact h0.congr_deriv (by simp)
  have hcomp : HasDerivAt (fun s : ℝ ↦ F (r + s • w)) (fderiv ℝ F r w) 0 := by
    have hfd : HasFDerivAt F (fderiv ℝ F r) (r + (0 : ℝ) • w) := by
      rw [zero_smul, add_zero]; exact hF.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hline
  exact hcomp.unique hd

private lemma hasDerivAt_affine (a b : ℝ) : HasDerivAt (fun s : ℝ ↦ a + s * b) b 0 := by
  have h0 : HasDerivAt (fun s : ℝ ↦ a + s * b) (0 + 1 * b) 0 :=
    (hasDerivAt_const (0 : ℝ) a).add ((hasDerivAt_id (0 : ℝ)).mul_const b)
  exact h0.congr_deriv (by simp)

private lemma isMIntegralCurveOn_opens_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Opens E} {V : (q : U) → TangentSpace 𝓘(ℝ, E) q}
    {δ : ℝ → U} {J : Set ℝ}
    (hδ : ∀ s ∈ J, HasDerivAt (fun τ ↦ (δ τ : E)) (V (δ s)) s) :
    IsMIntegralCurveOn δ V J := by
  intro s hs
  have hval := hδ s hs
  have hcont : ContinuousWithinAt δ J s :=
    (U.isOpen.isOpenEmbedding_subtypeVal.isEmbedding.isInducing.continuousWithinAt_iff).mpr
      hval.continuousAt.continuousWithinAt
  have hfd : HasFDerivWithinAt ((extChartAt 𝓘(ℝ, E) (δ s)) ∘ δ ∘ (extChartAt 𝓘(ℝ, ℝ) s).symm)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V (δ s)))
      ((extChartAt 𝓘(ℝ, ℝ) s).symm ⁻¹' J ∩ Set.range (𝓘(ℝ, ℝ)))
      (extChartAt 𝓘(ℝ, ℝ) s s) := by
    have hcoe : (extChartAt 𝓘(ℝ, E) (δ s)) ∘ δ ∘ (extChartAt 𝓘(ℝ, ℝ) s).symm =
        fun τ ↦ (δ τ : E) := by
      funext τ; change (chartAt E (δ s)) (δ τ) = (δ τ : E); rw [Opens.chartAt_eq]; rfl
    rw [hcoe, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Set.preimage_id, modelWithCornersSelf_coe, Set.range_id,
      Set.inter_univ, id]
    exact hval.hasFDerivAt.hasFDerivWithinAt
  exact ⟨hcont, hfd⟩

private lemma partialZ_zIndep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S) {φ φ' : ℝ → E} {p : ℝ × ℝ} (hp : p ∈ S)
    (hφ : HasDerivAt φ (φ' p.2) p.2) :
    partialZ (fun q : ℝ × ℝ ↦ φ q.2) S p = 0 := by
  have hcomp : HasFDerivAt (fun q : ℝ × ℝ ↦ φ q.2)
      (((1 : ℝ →L[ℝ] ℝ).smulRight (φ' p.2)).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    hφ.hasFDerivAt.comp p hasFDerivAt_snd
  rw [partialZ_eq_fderiv hcomp.differentiableAt (hS p hp), hcomp.fderiv]; simp

private lemma partialT_zIndep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S) {φ φ' : ℝ → E} {p : ℝ × ℝ} (hp : p ∈ S)
    (hφ : HasDerivAt φ (φ' p.2) p.2) :
    partialT (fun q : ℝ × ℝ ↦ φ q.2) S p = φ' p.2 := by
  have hcomp : HasFDerivAt (fun q : ℝ × ℝ ↦ φ q.2)
      (((1 : ℝ →L[ℝ] ℝ).smulRight (φ' p.2)).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    hφ.hasFDerivAt.comp p hasFDerivAt_snd
  rw [partialT_eq_fderiv hcomp.differentiableAt (hS p hp), hcomp.fderiv]; simp

private lemma partialZZ_zIndep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Set ℝ} (hT : UniqueDiffOn ℝ T) {φ φ' : ℝ → E}
    (hφ : ∀ t ∈ T, HasDerivAt φ (φ' t) t) {p : ℝ × ℝ} (hp : p ∈ closedSpatialDom ×ˢ T) :
    partialZ (partialZ (fun q : ℝ × ℝ ↦ φ q.2) (closedSpatialDom ×ˢ T))
      (closedSpatialDom ×ˢ T) p = 0 := by
  let S := closedSpatialDom ×ˢ T
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_closedSpatial_prod hT
  have heq : Set.EqOn (partialZ (fun q : ℝ × ℝ ↦ φ q.2) S) (fun _ ↦ (0 : E)) S :=
    fun r hr ↦ partialZ_zIndep hS hr (hφ r.2 hr.2)
  rw [partialZ_def, fderivWithin_congr heq (heq hp)]
  exact partialZ_const (0 : E) S p

private lemma isPDESolution_of_zIndep {nA nB : ℕ} (sys : NonlinearPDESystem 2 nA nB)
    {T : Set ℝ} (hT : UniqueDiffOn ℝ T) {φ φ' : ℝ → (Fin 2 → ℝ)} {u₀ : ℝ}
    (hφ_cd : ContDiffOn ℝ ∞ φ T) (hφ_deriv : ∀ t ∈ T, HasDerivAt φ (φ' t) t)
    (hE : ∀ z ∈ closedSpatialDom, ∀ t ∈ T, ((z, t, φ t, u₀) : BundleCoord 2) ∈ sys.Edom)
    (hpde : ∀ z ∈ spatialDom, ∀ t ∈ T, φ' t = sys.f ((z, t, φ t, u₀), 0, 0))
    (hg : ∀ t ∈ T, sys.g (t, φ t, 0) = 0) (hh : ∀ t ∈ T, sys.h (t, φ t, 0) = 0) :
    sys.IsPDESolution T (fun p ↦ (φ p.2, u₀)) := by
  let γ : ℝ × ℝ → (Fin 2 → ℝ) × ℝ := fun p ↦ (φ p.2, u₀)
  let S := closedSpatialDom ×ˢ T
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_closedSpatial_prod hT
  have hγ_cd : ContDiffOn ℝ ∞ γ S :=
    (hφ_cd.comp contDiffOn_snd (fun _ (h : _ ∈ S) ↦ h.2)).prodMk contDiffOn_const
  have hγE : ∀ p ∈ S, bundleSection γ p ∈ sys.Edom := fun p hp ↦ by
    rw [bundleSection_def]; exact hE p.1 hp.1 p.2 hp.2
  have huz0 : partialZ (fun q ↦ (γ q).2) S = fun _ ↦ (0 : ℝ) :=
    funext fun _ ↦ partialZ_const u₀ S _
  rw [NonlinearPDESystem.isPDESolution_def, NonlinearPDESystem.isPDEOnlySolution_def,
    NonlinearPDESystem.satisfiesBoundaryConds_def]
  refine ⟨⟨hγ_cd, hγE, fun p hp ↦ ?_⟩, ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩⟩
  · have hpS : p ∈ S := ⟨spatialDom_subset_closedSpatialDom hp.1, hp.2⟩
    have hxz : (j2Section γ S p).1.xz = 0 := partialZ_zIndep hS hpS (hφ_deriv p.2 hp.2)
    have hxt : (j2Section γ S p).1.xt = φ' p.2 := partialT_zIndep hS hpS (hφ_deriv p.2 hp.2)
    have hxzz : (j2Section γ S p).xzz = 0 := partialZZ_zIndep hT hφ_deriv hpS
    have huz : (j2Section γ S p).1.uz = 0 := partialZ_const u₀ S p
    have huzz : (j2Section γ S p).uzz = 0 := by
      rw [j2Section_uzz, huz0]; exact partialZ_const 0 S p
    have huzt : (j2Section γ S p).uzt = 0 := by
      rw [j2Section_uzt, huz0]; exact partialT_const 0 S p
    dsimp only
    rw [hxt, hxz, hxzz, huz, huzz, huzt, bundleSection_def]
    exact ⟨hpde p.1 hp.1 p.2 hp.2, rfl, rfl, rfl⟩
  · rw [j1SectionAt_xz, partialZ_zIndep hS ⟨zero_mem_closedSpatialDom, ht⟩ (hφ_deriv t ht)]
    exact hg t ht
  · rw [j1SectionAt_xz, partialZ_zIndep hS ⟨one_mem_closedSpatialDom, ht⟩ (hφ_deriv t ht)]
    exact hh t ht

private def waveBdyCLM : BdyJetCoord 2 →L[ℝ] (Fin 1 → ℝ) where
  toFun r := ![r.xz 0]
  map_add' r₁ r₂ := by ext i; fin_cases i; simp [BdyJetCoord.xz_def]
  map_smul' c r := by ext i; fin_cases i; simp [BdyJetCoord.xz_def]
  cont := (contDiff_single
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp
      BdyJetCoord.contDiff_xz)).continuous

private lemma partialZ_proj_diff {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S)
    {x₁ x₂ : ℝ × ℝ → Fin 2 → ℝ} (hx₁ : ContDiffOn ℝ ∞ x₁ S) (hx₂ : ContDiffOn ℝ ∞ x₂ S)
    (i : Fin 2) {p : ℝ × ℝ} (hp : p ∈ S) :
    partialZ (fun q ↦ x₂ q i - x₁ q i) S p =
      partialZ x₂ S p i - partialZ x₁ S p i := by
  let π : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  have d₁ : DifferentiableWithinAt ℝ (fun q ↦ x₁ q i) S p :=
    (π.contDiff.comp_contDiffOn hx₁ p hp).differentiableWithinAt (by simp)
  have d₂ : DifferentiableWithinAt ℝ (fun q ↦ x₂ q i) S p :=
    (π.contDiff.comp_contDiffOn hx₂ p hp).differentiableWithinAt (by simp)
  have hsub : partialZ (fun q ↦ x₂ q i - x₁ q i) S p =
      partialZ (fun q ↦ x₂ q i) S p - partialZ (fun q ↦ x₁ q i) S p := by
    have heq : (fun q ↦ x₂ q i - x₁ q i) = fun q ↦ x₂ q i + (-1 : ℝ) • x₁ q i :=
      funext fun q ↦ by simp [sub_eq_add_neg]
    rw [heq]
    have hadd := partialZ_add d₂ (d₁.const_smul (-1 : ℝ)) (hS p hp)
    have hsm := partialZ_smul (-1 : ℝ) d₁ (hS p hp)
    change partialZ (fun r ↦ x₂ r i + (-1 : ℝ) • x₁ r i) S p = _ at hadd
    have hsm_eq : partialZ ((-1 : ℝ) • fun q ↦ x₁ q i) S p =
        (-1 : ℝ) • partialZ (fun q ↦ x₁ q i) S p :=
      (congrArg (fun f ↦ partialZ f S p) (funext fun _ ↦ Pi.smul_apply _ _ _)).trans hsm
    rw [hadd, hsm_eq]; ring
  have h1 : partialZ (fun q ↦ x₁ q i) S p = partialZ x₁ S p i := by
    have hc := partialZ_comp (φ := π) (F := x₁) π.differentiableAt
      ((hx₁ p hp).differentiableWithinAt (by simp)) (hS p hp)
    rw [π.hasFDerivAt.fderiv] at hc; exact hc
  have h2 : partialZ (fun q ↦ x₂ q i) S p = partialZ x₂ S p i := by
    have hc := partialZ_comp (φ := π) (F := x₂) π.differentiableAt
      ((hx₂ p hp).differentiableWithinAt (by simp)) (hS p hp)
    rw [π.hasFDerivAt.fderiv] at hc; exact hc
  rw [hsub, h1, h2]

private lemma partialT_proj_diff {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S)
    {x₁ x₂ : ℝ × ℝ → Fin 2 → ℝ} (hx₁ : ContDiffOn ℝ ∞ x₁ S) (hx₂ : ContDiffOn ℝ ∞ x₂ S)
    (i : Fin 2) {p : ℝ × ℝ} (hp : p ∈ S) :
    partialT (fun q ↦ x₂ q i - x₁ q i) S p =
      partialT x₂ S p i - partialT x₁ S p i := by
  let π : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  have d₁ : DifferentiableWithinAt ℝ (fun q ↦ x₁ q i) S p :=
    (π.contDiff.comp_contDiffOn hx₁ p hp).differentiableWithinAt (by simp)
  have d₂ : DifferentiableWithinAt ℝ (fun q ↦ x₂ q i) S p :=
    (π.contDiff.comp_contDiffOn hx₂ p hp).differentiableWithinAt (by simp)
  have hsub : partialT (fun q ↦ x₂ q i - x₁ q i) S p =
      partialT (fun q ↦ x₂ q i) S p - partialT (fun q ↦ x₁ q i) S p := by
    have heq : (fun q ↦ x₂ q i - x₁ q i) = fun q ↦ x₂ q i + (-1 : ℝ) • x₁ q i :=
      funext fun q ↦ by simp [sub_eq_add_neg]
    rw [heq]
    have hadd := partialT_add d₂ (d₁.const_smul (-1 : ℝ)) (hS p hp)
    have hsm := partialT_smul (-1 : ℝ) d₁ (hS p hp)
    change partialT (fun r ↦ x₂ r i + (-1 : ℝ) • x₁ r i) S p = _ at hadd
    have hsm_eq : partialT ((-1 : ℝ) • fun q ↦ x₁ q i) S p =
        (-1 : ℝ) • partialT (fun q ↦ x₁ q i) S p :=
      (congrArg (fun f ↦ partialT f S p) (funext fun _ ↦ Pi.smul_apply _ _ _)).trans hsm
    rw [hadd, hsm_eq]; ring
  have h1 : partialT (fun q ↦ x₁ q i) S p = partialT x₁ S p i := by
    have hc := partialT_comp (φ := π) (F := x₁) π.differentiableAt
      ((hx₁ p hp).differentiableWithinAt (by simp)) (hS p hp)
    rw [π.hasFDerivAt.fderiv] at hc; exact hc
  have h2 : partialT (fun q ↦ x₂ q i) S p = partialT x₂ S p i := by
    have hc := partialT_comp (φ := π) (F := x₂) π.differentiableAt
      ((hx₂ p hp).differentiableWithinAt (by simp)) (hS p hp)
    rw [π.hasFDerivAt.fderiv] at hc; exact hc
  rw [hsub, h1, h2]

private lemma eqOn_zero_of_intervalIntegral_sq_eq_zero {f : ℝ → ℝ}
    (hf : ContinuousOn f closedSpatialDom) (hint : ∫ z in (0 : ℝ)..1, f z ^ 2 = 0) :
    ∀ z ∈ closedSpatialDom, f z = 0 := fun z hz ↦ by_contra fun hne ↦
  lt_irrefl 0 (hint ▸ intervalIntegral.integral_pos zero_lt_one (hf.pow 2)
    (fun _ _ ↦ sq_nonneg _) ⟨z, hz, sq_pos_of_ne_zero hne⟩)

private lemma le_at_zero_of_hasDerivWithinAt_nonpos {E E' : ℝ → ℝ} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hE : ∀ t ∈ Set.Icc 0 t₀, HasDerivWithinAt E (E' t) (Set.Icc 0 t₀) t)
    (hE' : ∀ t ∈ Set.Icc 0 t₀, E' t ≤ 0) : E t₀ ≤ E 0 := by
  rcases eq_or_lt_of_le ht₀ with rfl | _
  · exact le_rfl
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t₀)
    (fun t ht ↦ (hE t ht).continuousWithinAt)
    (fun t ht ↦ (hE t (interior_subset ht)).mono interior_subset)
    (fun t ht ↦ hE' t (interior_subset ht)) ⟨le_rfl, ht₀⟩ ⟨ht₀, le_rfl⟩ ht₀

private lemma eq_at_zero_of_hasDerivWithinAt_zero {f : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf : ContinuousOn f (Set.Icc 0 b)) (hf' : ∀ x ∈ Set.Ioo 0 b, HasDerivAt f 0 x) :
    f b = f 0 := by
  rcases eq_or_lt_of_le hb with rfl | _
  · rfl
  have hanti : AntitoneOn f (Set.Icc 0 b) := antitoneOn_of_hasDerivWithinAt_nonpos
    (convex_Icc 0 b) hf (fun x hx ↦ (hf' x (by rwa [interior_Icc] at hx)).hasDerivWithinAt)
    (fun _ _ ↦ le_rfl)
  have hmono : AntitoneOn (-f) (Set.Icc 0 b) := antitoneOn_of_hasDerivWithinAt_nonpos
    (convex_Icc 0 b) hf.neg
    (fun x hx ↦ (hf' x (by rwa [interior_Icc] at hx)).neg.hasDerivWithinAt)
    (fun _ _ ↦ by norm_num)
  exact le_antisymm (hanti ⟨le_rfl, hb⟩ ⟨hb, le_rfl⟩ hb)
    (neg_le_neg_iff.mp (hmono ⟨le_rfl, hb⟩ ⟨hb, le_rfl⟩ hb))

end Helpers

/-! ### 2. Singular academic PDE system, symmetry group, and Theorem 2 -/

section AcademicExample

/-- Open bundle domain `Edom = {(z, t, x, u) | 0 < x¹}` for the academic example (Section IV-B). -/
def academicExEdom : Opens (BundleCoord 2) where
  carrier := {p : BundleCoord 2 | 0 < p.x 0}
  is_open' := isOpen_lt continuous_const
    ((continuous_apply 0).comp (BundleCoord.contDiff_x (n := 1)).continuous)

@[simp]
theorem mem_academicExEdom {p : BundleCoord 2} :
    p ∈ academicExEdom ↔ 0 < p.x 0 := by exact Iff.rfl

theorem academicExEdom_hasPreconnectedInitialInputSlices :
    HasPreconnectedInitialInputSlices academicExEdom := by
  rw [hasPreconnectedInitialInputSlices_iff]
  intro z x
  by_cases hx : 0 < x 0
  · have hset : {u : ℝ | (z, 0, x, u) ∈ academicExEdom} = Set.univ := by
      ext u; simp [mem_academicExEdom, BundleCoord.x_def, hx]
    rw [hset]; exact isPreconnected_univ
  · have hset : {u : ℝ | (z, 0, x, u) ∈ academicExEdom} = ∅ := by
      ext u; simp [mem_academicExEdom, BundleCoord.x_def, hx]
    rw [hset]; exact isPreconnected_empty

/-- Academic example PDE system (Section IV-B). -/
def academicExSys : NonlinearOutputPDESystem 2 2 1 where
  Edom := academicExEdom
  f := fun ⟨(_, _, x, u), xz, xzz⟩ ↦
    ![x 0 * x 1 * xzz 0 + u, xz 1 - (x 1) ^ 2 * xzz 0 + (x 1 / x 0) * (xz 0 - u)]
  g := fun ⟨_, x, xz⟩ ↦ ![xz 0, x 0 * x 1 - 1]
  h := fun ⟨_, _, xz⟩ ↦ ![xz 0]
  z₀ := 1 / 2
  hz₀ := ⟨by norm_num, by norm_num⟩
  c := fun ⟨_, _, xz⟩ ↦ xz 0

theorem academicExSys_Edom : academicExSys.Edom = academicExEdom := by rfl
theorem academicExSys_f (w : BundleCoord 2 × (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    academicExSys.f w =
      ![w.1.x 0 * w.1.x 1 * w.2.2 0 + w.1.u,
        w.2.1 1 - (w.1.x 1) ^ 2 * w.2.2 0 + (w.1.x 1 / w.1.x 0) * (w.2.1 0 - w.1.u)] := by rfl
theorem academicExSys_g (w : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    academicExSys.g w = ![w.2.2 0, w.2.1 0 * w.2.1 1 - 1] := by rfl
theorem academicExSys_h (w : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    academicExSys.h w = ![w.2.2 0] := by rfl
theorem academicExSys_z₀ : academicExSys.z₀ = 1 / 2 := by rfl
theorem academicExSys_c (w : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    academicExSys.c w = w.2.2 0 := by rfl

private lemma contDiffAt_academicF {w : BundleCoord 2 × (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (hx0 : w.1.x 0 ≠ 0) :
    ContDiffAt ℝ ∞ academicExSys.f w := by
  have hpx0 : ContDiff ℝ ∞ (fun y : BundleCoord 2 × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ y.1.x 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp
      (BundleCoord.contDiff_x.comp contDiff_fst)
  have hpx1 : ContDiff ℝ ∞ (fun y : BundleCoord 2 × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ y.1.x 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp
      (BundleCoord.contDiff_x.comp contDiff_fst)
  have hpu : ContDiff ℝ ∞ (fun y : BundleCoord 2 × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ y.1.u) :=
    BundleCoord.contDiff_u.comp contDiff_fst
  have hpxz0 : ContDiff ℝ ∞ (fun y : BundleCoord 2 × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ y.2.1 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp
      (contDiff_fst.comp contDiff_snd)
  have hpxz1 : ContDiff ℝ ∞ (fun y : BundleCoord 2 × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ y.2.1 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp
      (contDiff_fst.comp contDiff_snd)
  have hpxzz0 : ContDiff ℝ ∞ (fun y : BundleCoord 2 × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ y.2.2 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp
      (contDiff_snd.comp contDiff_snd)
  have hf_eq : academicExSys.f = fun y ↦
      ![y.1.x 0 * y.1.x 1 * y.2.2 0 + y.1.u,
        y.2.1 1 - (y.1.x 1) ^ 2 * y.2.2 0 + (y.1.x 1 / y.1.x 0) * (y.2.1 0 - y.1.u)] :=
    funext academicExSys_f
  rw [hf_eq]
  refine contDiffAt_pair ?_ ?_
  · exact (((hpx0.mul hpx1).mul hpxzz0).add hpu).contDiffAt
  · exact ((hpxz1.contDiffAt.sub ((hpx1.pow 2).mul hpxzz0).contDiffAt).add
      ((hpx1.contDiffAt.div hpx0.contDiffAt hx0).mul (hpxz0.sub hpu).contDiffAt))

/-- Smoothness (`C^∞`) of `academicExSys` on `academicExEdom`. -/
theorem academicExSys_isSmooth : academicExSys.IsSmooth := by
  rw [NonlinearOutputPDESystem.isSmooth_iff, NonlinearPDESystem.isSmooth_iff]
  refine ⟨⟨fun q ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩, fun _ ↦ ?_⟩
  · have hm : q.1.1.1 ∈ academicExEdom := academicExSys_Edom ▸ q.2
    exact contDiffAt_academicF (ne_of_gt (mem_academicExEdom.mp hm))
  · have hg_eq : academicExSys.g = fun w ↦ ![w.2.2 0, w.2.1 0 * w.2.1 1 - 1] :=
      funext academicExSys_g
    rw [hg_eq]
    refine (contDiff_pair ?_ ?_).contDiffAt
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp
        (contDiff_snd.comp contDiff_snd)
    · exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp
          (contDiff_fst.comp contDiff_snd)).mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp
          (contDiff_fst.comp contDiff_snd))).sub contDiff_const
  · have hh_eq : academicExSys.h = fun w ↦ ![w.2.2 0] := funext academicExSys_h
    rw [hh_eq]
    exact (contDiff_single
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp
        (contDiff_snd.comp contDiff_snd))).contDiffAt
  · have hc_eq : academicExSys.c = fun w ↦ w.2.2 0 := funext academicExSys_c
    rw [hc_eq]
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp
      (contDiff_snd.comp contDiff_snd)).contDiffAt

private def academicBdyACoord (r : BdyJetCoord 2) : Fin 2 → ℝ :=
  ![r.xz 0, r.x 0 * r.x 1 - 1]

private lemma contDiff_academicBdyACoord : ContDiff ℝ ∞ academicBdyACoord :=
  contDiff_pair
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp
      BdyJetCoord.contDiff_xz)
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp
        BdyJetCoord.contDiff_x).mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp
        BdyJetCoord.contDiff_x) |>.sub contDiff_const)

private lemma hasDerivAt_academicBdyACoord (r w : BdyJetCoord 2) :
    HasDerivAt (fun s : ℝ ↦ academicBdyACoord (r + s • w))
      ![w.xz 0, w.x 0 * r.x 1 + r.x 0 * w.x 1] 0 := by
  have h0 : HasDerivAt (fun s : ℝ ↦ academicBdyACoord (r + s • w) 0) (w.xz 0) 0 := by
    have hfn : (fun s : ℝ ↦ academicBdyACoord (r + s • w) 0) = fun s ↦ r.xz 0 + s * w.xz 0 := by
      funext s; simp [academicBdyACoord, BdyJetCoord.xz_def, smul_eq_mul]
    rw [hfn]; exact hasDerivAt_affine _ _
  have h1 : HasDerivAt (fun s : ℝ ↦ academicBdyACoord (r + s • w) 1)
      (w.x 0 * r.x 1 + r.x 0 * w.x 1) 0 := by
    have hfn : (fun s : ℝ ↦ academicBdyACoord (r + s • w) 1) =
        fun s ↦ (r.x 0 + s * w.x 0) * (r.x 1 + s * w.x 1) - 1 := by
      funext s; simp [academicBdyACoord, BdyJetCoord.x_def, smul_eq_mul]
    rw [hfn]
    have hd := ((hasDerivAt_affine (r.x 0) (w.x 0)).mul
      (hasDerivAt_affine (r.x 1) (w.x 1))).sub_const (1 : ℝ)
    exact hd.congr_deriv (by simp only [zero_mul, add_zero])
  rw [hasDerivAt_pi]
  intro i; fin_cases i
  · exact h0
  · exact h1

/-- Maximal-rank boundary conditions for `academicExSys`. -/
theorem academicExSys_isRegularBC : academicExSys.IsRegularBC := by
  rw [NonlinearPDESystem.isRegularBC_iff, TauCeti.isRegularValue_iff, TauCeti.isRegularValue_iff]
  refine ⟨fun q _ ↦ ?_, fun q _ ↦ ?_⟩
  · rw [TauCeti.isRegularPoint_iff_surjective_mvfderiv]
    intro a
    have hx0 : q.1.x 0 ≠ 0 := by
      have hm : (bdyInc 0 q.1).1 ∈ academicExEdom := academicExSys_Edom ▸ q.2
      rw [mem_academicExEdom, bdyInc_def] at hm
      exact ne_of_gt hm
    let w : BdyJetCoord 2 := (0, ![0, a 1 / q.1.x 0], 0, ![a 0, 0], 0, 0, 0)
    refine ⟨w, ?_⟩
    have hdiff : DifferentiableAt ℝ academicBdyACoord q.1 :=
      contDiff_academicBdyACoord.differentiable (by simp) q.1
    have hmv := TauCeti.mvfderiv_comp_apply_of_differentiableAt hdiff
      (contMDiff_subtype_val.mdifferentiableAt one_ne_zero) w
    have hsub := TauCeti.Manifold.mvfderiv_subtype_val_apply (𝕜 := ℝ)
      (U := bdySpaceAt academicExSys.Edom 0) (x := q) (v := w)
    rw [hsub] at hmv
    have hmap : academicExSys.bdyMapA = academicBdyACoord ∘ Subtype.val := by
      funext r; rw [NonlinearPDESystem.bdyMapA_def, academicExSys_g]; rfl
    rw [hmap, hmv, fderiv_apply_eq_of_hasDerivAt hdiff (hasDerivAt_academicBdyACoord q.1 w)]
    ext i; fin_cases i
    · rfl
    · change 0 * q.1.x 1 + q.1.x 0 * (a 1 / q.1.x 0) = a 1
      field_simp [hx0]; ring
  · rw [TauCeti.isRegularPoint_iff_surjective_mvfderiv]
    intro a
    let w : BdyJetCoord 2 := (0, 0, 0, ![a 0, 0], 0, 0, 0)
    refine ⟨w, ?_⟩
    have hmv := TauCeti.mvfderiv_comp_apply_of_differentiableAt
      (waveBdyCLM.differentiableAt (x := q.1))
      (contMDiff_subtype_val.mdifferentiableAt one_ne_zero) w
    have hsub := TauCeti.Manifold.mvfderiv_subtype_val_apply (𝕜 := ℝ)
      (U := bdySpaceAt academicExSys.Edom 1) (x := q) (v := w)
    rw [hsub, waveBdyCLM.hasFDerivAt.fderiv] at hmv
    have hmap : academicExSys.bdyMapB = waveBdyCLM ∘ Subtype.val := by
      funext r; rw [NonlinearPDESystem.bdyMapB_def, academicExSys_h]; rfl
    rw [hmap, hmv]
    ext i; fin_cases i
    simp [waveBdyCLM, BdyJetCoord.xz_def, w]

/-- Symmetry generator `v = ∂_{x¹} - (x² / x¹) ∂_{x²}` (Section IV-B). -/
def academicExVF : VerticalVF 2 where
  vx := fun p ↦ ![1, -(p.x 1 / p.x 0)]
  vu := fun _ ↦ 0

theorem academicExVF_vx (p : BundleCoord 2) :
    academicExVF.vx p = ![1, -(p.x 1 / p.x 0)] := by rfl
theorem academicExVF_vu (p : BundleCoord 2) : academicExVF.vu p = 0 := by rfl

theorem academicExVF_contDiffOn_vx :
    ContDiffOn ℝ ∞ academicExVF.vx academicExEdom := by
  intro p hp
  have hx0 : p.x 0 ≠ 0 := ne_of_gt (mem_academicExEdom.mp hp)
  have hvx_eq : academicExVF.vx = fun q ↦ ![1, -(q.x 1 / q.x 0)] := funext academicExVF_vx
  rw [hvx_eq]
  have hx0_cd : ContDiff ℝ ∞ (fun q : BundleCoord 2 ↦ q.x 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp
      BundleCoord.contDiff_x
  have hx1_cd : ContDiff ℝ ∞ (fun q : BundleCoord 2 ↦ q.x 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp
      BundleCoord.contDiff_x
  exact (contDiffAt_pair contDiffAt_const
    ((hx1_cd.contDiffAt.div hx0_cd.contDiffAt hx0).neg)).contDiffWithinAt

theorem academicExVF_contDiffOn_vu :
    ContDiffOn ℝ ∞ academicExVF.vu academicExEdom := by
  have hvu : academicExVF.vu = fun _ ↦ (0 : ℝ) := funext academicExVF_vu
  rw [hvu]; exact contDiffOn_const

theorem academicExVF_vu_eq_zero :
    ∀ y ∈ academicExEdom, academicExVF.vu y = 0 := fun y _ ↦ academicExVF_vu y

theorem academicExVF_deriv_u_vx_at_zero :
    ∀ p ∈ academicExEdom, p.t = 0 →
      deriv (fun u' ↦ academicExVF.vx (p.z, 0, p.x, u')) p.u = 0 := fun p _ _ ↦ by
  have hconst : (fun u' : ℝ ↦ academicExVF.vx (p.z, 0, p.x, u')) =
      fun _ ↦ ![1, -(p.x 1 / p.x 0)] := funext fun u' ↦ by
    rw [academicExVF_vx]; rfl
  rw [hconst, deriv_const']

theorem academicExVF_vx_ne_zero (p : BundleCoord 2) : academicExVF.vx p ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp only [academicExVF_vx, Matrix.cons_val_zero, Pi.zero_apply] at h0
  exact one_ne_zero h0

private lemma hasDerivAt_academicExVF_vx_line {p : BundleCoord 2} (hx0 : p.x 0 ≠ 0)
    (w : BundleCoord 2) :
    HasDerivAt (fun s : ℝ ↦ academicExVF.vx (p + s • w))
      ![0, (p.x 1 * w.x 0 - p.x 0 * w.x 1) / (p.x 0) ^ 2] 0 := by
  have hfun : (fun s : ℝ ↦ academicExVF.vx (p + s • w)) =
      fun s ↦ ![1, -((p.x 1 + s * w.x 1) / (p.x 0 + s * w.x 0))] := by
    funext s
    rw [academicExVF_vx]
    have hx : (p + s • w).x 0 = p.x 0 + s * w.x 0 ∧ (p + s • w).x 1 = p.x 1 + s * w.x 1 := by
      simp only [BundleCoord.x_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, and_self]
    rw [hx.1, hx.2]
  have h0 : HasDerivAt (fun s : ℝ ↦ academicExVF.vx (p + s • w) 0) 0 0 := by
    have hfn : (fun s : ℝ ↦ academicExVF.vx (p + s • w) 0) = fun _ ↦ (1 : ℝ) :=
      funext fun s ↦ congrFun (congrFun hfun s) 0
    rw [hfn]; exact hasDerivAt_const 0 1
  have h1 : HasDerivAt (fun s : ℝ ↦ academicExVF.vx (p + s • w) 1)
      ((p.x 1 * w.x 0 - p.x 0 * w.x 1) / (p.x 0) ^ 2) 0 := by
    have hfn : (fun s : ℝ ↦ academicExVF.vx (p + s • w) 1) =
        fun s ↦ -((p.x 1 + s * w.x 1) / (p.x 0 + s * w.x 0)) :=
      funext fun s ↦ congrFun (congrFun hfun s) 1
    rw [hfn]
    have hdiv := (hasDerivAt_affine (p.x 1) (w.x 1)).div
      (hasDerivAt_affine (p.x 0) (w.x 0)) (by simpa using hx0)
    refine hdiv.neg.congr_deriv ?_
    simp only [zero_mul, add_zero]
    field_simp [hx0]; ring
  rw [hasDerivAt_pi]
  intro i; fin_cases i
  · exact h0
  · exact h1

private lemma fderiv_academicExVF_vx {p : BundleCoord 2} (hp : p ∈ academicExEdom)
    (w : BundleCoord 2) :
    fderiv ℝ academicExVF.vx p w =
      ![0, (p.x 1 * w.x 0 - p.x 0 * w.x 1) / (p.x 0) ^ 2] :=
  fderiv_apply_eq_of_hasDerivAt
    ((academicExVF_contDiffOn_vx.contDiffAt (academicExEdom.isOpen.mem_nhds hp)).differentiableAt
      (by simp))
    (hasDerivAt_academicExVF_vx_line (ne_of_gt (mem_academicExEdom.mp hp)) w)

private lemma totalDerivZBase_academicExVF_vx {q₁ : Jet1Coord 2}
    (hq₁ : q₁ ∈ jet1Space academicExEdom) :
    totalDerivZBase academicExVF.vx q₁ =
      ![0, (q₁.1.x 1 * q₁.xz 0 - q₁.1.x 0 * q₁.xz 1) / (q₁.1.x 0) ^ 2] := by
  rw [totalDerivZBase_def, fderiv_academicExVF_vx hq₁, totalZBaseVec_def]
  simp only [BundleCoord.x_def, Jet1Coord.xz_def]

private lemma totalDerivTBase_academicExVF_vx {q₁ : Jet1Coord 2}
    (hq₁ : q₁ ∈ jet1Space academicExEdom) :
    totalDerivTBase academicExVF.vx q₁ =
      ![0, (q₁.1.x 1 * q₁.xt 0 - q₁.1.x 0 * q₁.xt 1) / (q₁.1.x 0) ^ 2] := by
  rw [totalDerivTBase_def, fderiv_academicExVF_vx hq₁, totalTBaseVec_def]
  simp only [BundleCoord.x_def, Jet1Coord.xt_def]

private lemma totalDerivZ_totalDerivZBase_academicExVF_vx_zero {q : Jet2Coord 2}
    (hq : q ∈ jet2Space academicExEdom) :
    totalDerivZ (totalDerivZBase academicExVF.vx) q 0 = 0 := by
  have hvx_c2 : ContDiffAt ℝ 2 academicExVF.vx q.1.1 :=
    (academicExVF_contDiffOn_vx.contDiffAt (academicExEdom.isOpen.mem_nhds hq)).of_le (by simp)
  have hdz_diff : DifferentiableAt ℝ (totalDerivZBase academicExVF.vx) q.1 :=
    (contDiffAt_totalDerivZBase hvx_c2).differentiableAt one_ne_zero
  have hev : (fun r : Jet1Coord 2 ↦ totalDerivZBase academicExVF.vx r 0) =ᶠ[𝓝 q.1]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [(jet1Space academicExEdom).isOpen.mem_nhds hq] with r hr
    rw [totalDerivZBase_academicExVF_vx hr]; rfl
  have hcomp : HasFDerivAt (fun r : Jet1Coord 2 ↦ totalDerivZBase academicExVF.vx r 0)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
        (fderiv ℝ (totalDerivZBase academicExVF.vx) q.1)) q.1 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.comp q.1
      hdz_diff.hasFDerivAt
  rw [totalDerivZ_def]
  change ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
    (fderiv ℝ (totalDerivZBase academicExVF.vx) q.1)) (totalZVec q) = 0
  rw [← hcomp.fderiv, hev.fderiv_eq]
  simp

private def academicPdeCoord (r : Jet2Coord 2) : (Fin 2 → ℝ) × ℝ × ℝ × ℝ :=
  (r.1.xt - academicExSys.f (r.1.1, r.1.xz, r.xzz), r.1.uz, r.uzz, r.uzt)

private lemma contDiffAt_academicPdeCoord {q : jet2Space academicExSys.Edom} :
    ContDiffAt ℝ ∞ academicPdeCoord q.1 := by
  have hm : q.1.1.1 ∈ academicExEdom := academicExSys_Edom ▸ q.2
  have hx0 : q.1.1.1.x 0 ≠ 0 := ne_of_gt (mem_academicExEdom.mp hm)
  have harg : ContDiffAt ℝ ∞ (fun r : Jet2Coord 2 ↦ (r.1.1, r.1.xz, r.xzz)) q.1 :=
    (Jet2Coord.contDiff_base.prodMk
      ((Jet1Coord.contDiff_xz.comp Jet2Coord.contDiff_jet1).prodMk
        Jet2Coord.contDiff_xzz)).contDiffAt
  have hfcomp : ContDiffAt ℝ ∞
      (fun r : Jet2Coord 2 ↦ academicExSys.f (r.1.1, r.1.xz, r.xzz)) q.1 :=
    (contDiffAt_academicF hx0).comp q.1 harg
  exact ((Jet1Coord.contDiff_xt.comp Jet2Coord.contDiff_jet1).contDiffAt.sub hfcomp).prodMk
    ((Jet1Coord.contDiff_uz.comp Jet2Coord.contDiff_jet1).contDiffAt.prodMk
      (Jet2Coord.contDiff_uzz.contDiffAt.prodMk Jet2Coord.contDiff_uzt.contDiffAt))

/-- Vanishing of `L_{j²(v)} Φ_PDE` on `S²` (Section IV-B). -/
theorem academicExVF_lieDeriv_pdeMap {q : jet2Space academicExSys.Edom}
    (hq : q ∈ academicExSys.pdeVariety) :
    lieDerivJ2 academicExSys.Edom academicExVF academicExSys.pdeMap q = 0 := by
  have hmap : academicExSys.pdeMap = fun r : jet2Space academicExSys.Edom ↦
      academicPdeCoord r.1 := by
    funext r; rw [NonlinearPDESystem.pdeMap_def]; rfl
  have hdiff : DifferentiableAt ℝ academicPdeCoord q.1 :=
    contDiffAt_academicPdeCoord.differentiableAt (by simp)
  rw [hmap, lieDerivJ2_eq_fderiv hdiff]
  refine fderiv_apply_eq_of_hasDerivAt hdiff ?_
  have hm : q.1.1.1 ∈ academicExEdom := academicExSys_Edom ▸ q.2
  have hm1 : q.1.1 ∈ jet1Space academicExEdom := hm
  have hm2 : q.1 ∈ jet2Space academicExEdom := hm
  have hx0 : q.1.1.1.x 0 ≠ 0 := ne_of_gt (mem_academicExEdom.mp hm)
  rw [NonlinearPDESystem.mem_pdeVariety_iff, NonlinearPDESystem.pdeMap_def, academicExSys_f] at hq
  have hpde0 : q.1.1.xt 0 = q.1.1.1.x 0 * q.1.1.1.x 1 * q.1.xzz 0 + q.1.1.1.u := by
    have h0 := congrFun (congrArg Prod.fst hq) 0
    simpa [sub_eq_zero] using h0
  have hpde1 : q.1.1.xt 1 = q.1.1.xz 1 - (q.1.1.1.x 1) ^ 2 * q.1.xzz 0 +
      (q.1.1.1.x 1 / q.1.1.1.x 0) * (q.1.1.xz 0 - q.1.1.1.u) := by
    have h1 := congrFun (congrArg Prod.fst hq) 1
    simpa [sub_eq_zero] using h1
  let w := prolong2Vec academicExVF q.1
  have hvu : academicExVF.vu = fun _ ↦ (0 : ℝ) := funext academicExVF_vu
  have hdzu : totalDerivZBase academicExVF.vu = fun _ ↦ (0 : ℝ) :=
    funext fun r ↦ by rw [hvu]; exact totalDerivZBase_const 0 r
  have hw_x0 : w.1.1.x 0 = 1 := by
    change (prolong2Vec academicExVF q.1).jet1.base.x 0 = 1
    rw [prolong2Vec_jet1, prolong1Vec_base, VerticalVF.bundleVec_x, academicExVF_vx]; rfl
  have hw_x1 : w.1.1.x 1 = -(q.1.1.1.x 1 / q.1.1.1.x 0) := by
    change (prolong2Vec academicExVF q.1).jet1.base.x 1 = _
    rw [prolong2Vec_jet1, prolong1Vec_base, VerticalVF.bundleVec_x, academicExVF_vx]; rfl
  have hw_u : w.1.1.u = 0 := by
    change (prolong2Vec academicExVF q.1).jet1.base.u = 0
    rw [prolong2Vec_jet1, prolong1Vec_base, VerticalVF.bundleVec_u, academicExVF_vu]
  have hw_xz0 : w.1.xz 0 = 0 := by
    change (prolong2Vec academicExVF q.1).jet1.xz 0 = 0
    rw [prolong2Vec_jet1, prolong1Vec_xz, totalDerivZBase_academicExVF_vx hm1]; rfl
  have hw_xz1 : w.1.xz 1 =
      (q.1.1.1.x 1 * q.1.1.xz 0 - q.1.1.1.x 0 * q.1.1.xz 1) / (q.1.1.1.x 0) ^ 2 := by
    change (prolong2Vec academicExVF q.1).jet1.xz 1 = _
    rw [prolong2Vec_jet1, prolong1Vec_xz, totalDerivZBase_academicExVF_vx hm1]; rfl
  have hw_xt0 : w.1.xt 0 = 0 := by
    change (prolong2Vec academicExVF q.1).jet1.xt 0 = 0
    rw [prolong2Vec_jet1, prolong1Vec_xt, totalDerivTBase_academicExVF_vx hm1]; rfl
  have hw_xt1 : w.1.xt 1 =
      (q.1.1.1.x 1 * q.1.1.xt 0 - q.1.1.1.x 0 * q.1.1.xt 1) / (q.1.1.1.x 0) ^ 2 := by
    change (prolong2Vec academicExVF q.1).jet1.xt 1 = _
    rw [prolong2Vec_jet1, prolong1Vec_xt, totalDerivTBase_academicExVF_vx hm1]; rfl
  have hw_xzz0 : w.xzz 0 = 0 := by
    change (prolong2Vec academicExVF q.1).xzz 0 = 0
    rw [prolong2Vec_xzz]; exact totalDerivZ_totalDerivZBase_academicExVF_vx_zero hm2
  have hw_uz : w.1.uz = 0 := by
    change (prolong2Vec academicExVF q.1).jet1.uz = 0
    rw [prolong2Vec_jet1, prolong1Vec_uz, hdzu]
  have hw_uzz : w.uzz = 0 := by
    change (prolong2Vec academicExVF q.1).uzz = 0
    rw [prolong2Vec_uzz, hdzu]; exact totalDerivZ_const 0 q.1
  have hw_uzt : w.uzt = 0 := by
    change (prolong2Vec academicExVF q.1).uzt = 0
    rw [prolong2Vec_uzt, hdzu]; exact totalDerivT_const 0 q.1
  have hcomp1_0 : HasDerivAt (fun s : ℝ ↦ (academicPdeCoord (q.1 + s • w)).1 0) 0 0 := by
    have hfn : (fun s : ℝ ↦ (academicPdeCoord (q.1 + s • w)).1 0) = fun s ↦
        (q.1.1.xt 0 + s * w.1.xt 0) -
          ((q.1.1.1.x 0 + s * w.1.1.x 0) * (q.1.1.1.x 1 + s * w.1.1.x 1) *
            (q.1.xzz 0 + s * w.xzz 0) + (q.1.1.1.u + s * w.1.1.u)) := by
      funext s; dsimp only [academicPdeCoord]; rw [academicExSys_f]
      simp [BundleCoord.x_def, BundleCoord.u_def, Jet1Coord.xt_def, Jet2Coord.xzz_def,
        smul_eq_mul]
    rw [hfn]
    have hd := (hasDerivAt_affine (q.1.1.xt 0) (w.1.xt 0)).sub
      ((((hasDerivAt_affine (q.1.1.1.x 0) (w.1.1.x 0)).mul
        (hasDerivAt_affine (q.1.1.1.x 1) (w.1.1.x 1))).mul
        (hasDerivAt_affine (q.1.xzz 0) (w.xzz 0))).add
        (hasDerivAt_affine (q.1.1.1.u) (w.1.1.u)))
    refine hd.congr_deriv ?_
    simp only [zero_mul, add_zero, hw_xt0, hw_x0, hw_x1, hw_xzz0, hw_u]
    field_simp [hx0]; ring
  have hcomp1_1 : HasDerivAt (fun s : ℝ ↦ (academicPdeCoord (q.1 + s • w)).1 1) 0 0 := by
    have hfn : (fun s : ℝ ↦ (academicPdeCoord (q.1 + s • w)).1 1) = fun s ↦
        (q.1.1.xt 1 + s * w.1.xt 1) -
          ((q.1.1.xz 1 + s * w.1.xz 1) -
            (q.1.1.1.x 1 + s * w.1.1.x 1) ^ 2 * (q.1.xzz 0 + s * w.xzz 0) +
            ((q.1.1.1.x 1 + s * w.1.1.x 1) / (q.1.1.1.x 0 + s * w.1.1.x 0)) *
              ((q.1.1.xz 0 + s * w.1.xz 0) - (q.1.1.1.u + s * w.1.1.u))) := by
      funext s; dsimp only [academicPdeCoord]; rw [academicExSys_f]
      simp [BundleCoord.x_def, BundleCoord.u_def, Jet1Coord.xz_def, Jet1Coord.xt_def,
        Jet2Coord.xzz_def, smul_eq_mul]
    rw [hfn]
    have hsq : HasDerivAt (fun s : ℝ ↦ (q.1.1.1.x 1 + s * w.1.1.x 1) ^ 2)
        (2 * (q.1.1.1.x 1 + 0 * w.1.1.x 1) ^ (2 - 1) * w.1.1.x 1) 0 :=
      (hasDerivAt_affine (q.1.1.1.x 1) (w.1.1.x 1)).pow 2
    have hd := (hasDerivAt_affine (q.1.1.xt 1) (w.1.xt 1)).sub
      (((hasDerivAt_affine (q.1.1.xz 1) (w.1.xz 1)).sub
        (hsq.mul (hasDerivAt_affine (q.1.xzz 0) (w.xzz 0)))).add
        (((hasDerivAt_affine (q.1.1.1.x 1) (w.1.1.x 1)).div
          (hasDerivAt_affine (q.1.1.1.x 0) (w.1.1.x 0)) (by simpa using hx0)).mul
          ((hasDerivAt_affine (q.1.1.xz 0) (w.1.xz 0)).sub
            (hasDerivAt_affine (q.1.1.1.u) (w.1.1.u)))))
    refine hd.congr_deriv ?_
    simp only [Pi.sub_apply, zero_mul, add_zero, Nat.reduceSub, pow_one, hw_xt1, hw_xz1,
      hw_x0, hw_x1, hw_xzz0, hw_xz0, hw_u, hpde0, hpde1]
    field_simp [hx0]; ring
  have hcomp1 : HasDerivAt (fun s : ℝ ↦ (academicPdeCoord (q.1 + s • w)).1) 0 0 := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · exact hcomp1_0
    · exact hcomp1_1
  have hconst_u : (fun s : ℝ ↦ (academicPdeCoord (q.1 + s • w)).2) =
      fun _ ↦ (q.1.1.uz, q.1.uzz, q.1.uzt) := by
    funext s
    dsimp only [academicPdeCoord]
    rw [Jet1Coord.uz_def] at hw_uz
    rw [Jet2Coord.uzz_def] at hw_uzz
    rw [Jet2Coord.uzt_def] at hw_uzt
    have h1 : (q.1 + s • w).1.uz = q.1.1.uz := by simp [Jet1Coord.uz_def, hw_uz]
    have h2 : (q.1 + s • w).uzz = q.1.uzz := by simp [Jet2Coord.uzz_def, hw_uzz]
    have h3 : (q.1 + s • w).uzt = q.1.uzt := by simp [Jet2Coord.uzt_def, hw_uzt]
    rw [h1, h2, h3]
  have hcomp2 : HasDerivAt (fun s : ℝ ↦ (academicPdeCoord (q.1 + s • w)).2) 0 0 := by
    rw [hconst_u]; exact hasDerivAt_const 0 _
  exact hcomp1.prodMk hcomp2

/-- Global vanishing of `L_{j¹(v)|_{z=0}} g` on `B_A` (Section IV-B). -/
theorem academicExVF_lieDeriv_bdyMapA (q : bdySpaceAt academicExSys.Edom 0) :
    lieDerivBdy academicExSys.Edom academicExVF 0 academicExSys.bdyMapA q = 0 := by
  have hmap : academicExSys.bdyMapA = fun r : bdySpaceAt academicExSys.Edom 0 ↦
      academicBdyACoord r.1 := by
    funext r; rw [NonlinearPDESystem.bdyMapA_def, academicExSys_g]; rfl
  have hdiff : DifferentiableAt ℝ academicBdyACoord q.1 :=
    contDiff_academicBdyACoord.differentiable (by simp) q.1
  rw [hmap, lieDerivBdy_eq_fderiv hdiff]
  refine fderiv_apply_eq_of_hasDerivAt hdiff ?_
  have hm : (bdyInc 0 q.1).1 ∈ academicExEdom := academicExSys_Edom ▸ q.2
  have hm1 : bdyInc 0 q.1 ∈ jet1Space academicExEdom := hm
  have hx0 : q.1.x 0 ≠ 0 := by
    rw [mem_academicExEdom, bdyInc_def] at hm
    exact ne_of_gt hm
  let w := prolong1BdyVec academicExVF 0 q.1
  have hxz0 : w.xz 0 = 0 := by
    change (prolong1BdyVec academicExVF 0 q.1).xz 0 = 0
    rw [prolong1BdyVec_xz, totalDerivZBase_academicExVF_vx hm1]; rfl
  have hx_0 : w.x 0 = 1 := by
    change (prolong1BdyVec academicExVF 0 q.1).x 0 = 1
    rw [prolong1BdyVec_x, academicExVF_vx]; rfl
  have hx_1 : w.x 1 = -(q.1.x 1 / q.1.x 0) := by
    change (prolong1BdyVec academicExVF 0 q.1).x 1 = _
    rw [prolong1BdyVec_x, academicExVF_vx, bdyInc_def, BundleCoord.x_def]; rfl
  have hd := hasDerivAt_academicBdyACoord q.1 w
  refine hd.congr_deriv ?_
  ext i; fin_cases i
  · exact hxz0
  · change w.x 0 * q.1.x 1 + q.1.x 0 * w.x 1 = 0
    rw [hx_0, hx_1]
    field_simp [hx0]; ring

/-- Global vanishing of `L_{j¹(v)|_{z=1}} h` on `B_B` (Section IV-B). -/
theorem academicExVF_lieDeriv_bdyMapB (q : bdySpaceAt academicExSys.Edom 1) :
    lieDerivBdy academicExSys.Edom academicExVF 1 academicExSys.bdyMapB q = 0 := by
  have hmap : academicExSys.bdyMapB = fun r : bdySpaceAt academicExSys.Edom 1 ↦
      waveBdyCLM r.1 := by
    funext r; rw [NonlinearPDESystem.bdyMapB_def, academicExSys_h]; rfl
  rw [hmap, lieDerivBdy_eq_fderiv (waveBdyCLM.differentiableAt (x := q.1)),
    waveBdyCLM.hasFDerivAt.fderiv]
  have hm1 : bdyInc 1 q.1 ∈ jet1Space academicExEdom := academicExSys_Edom ▸ q.2
  have hxz0 : (prolong1BdyVec academicExVF 1 q.1).xz 0 = 0 := by
    rw [prolong1BdyVec_xz, totalDerivZBase_academicExVF_vx hm1]; rfl
  ext i; fin_cases i
  change (prolong1BdyVec academicExVF 1 q.1).xz 0 = 0
  exact hxz0

private def academicOutputCLM : BdyJetCoord 2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
    ((ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) _).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp
        ((ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) _).comp (ContinuousLinearMap.snd ℝ ℝ _))))

/-- Global vanishing of `L_{j¹(v)|_{z=1/2}} c` (Section IV-B). -/
theorem academicExVF_lieDeriv_outputMap
    (q : bdySpaceAt academicExSys.Edom academicExSys.z₀) :
    lieDerivBdy academicExSys.Edom academicExVF academicExSys.z₀
      academicExSys.outputMap q = 0 := by
  have hmap : academicExSys.outputMap =
      fun r : bdySpaceAt academicExSys.Edom academicExSys.z₀ ↦ academicOutputCLM r.1 := by
    funext r; rw [NonlinearOutputPDESystem.outputMap_def, academicExSys_c]; rfl
  rw [hmap, lieDerivBdy_eq_fderiv (academicOutputCLM.differentiableAt (x := q.1)),
    academicOutputCLM.hasFDerivAt.fderiv]
  have hm1 : bdyInc academicExSys.z₀ q.1 ∈ jet1Space academicExEdom := academicExSys_Edom ▸ q.2
  change (prolong1BdyVec academicExVF academicExSys.z₀ q.1).xz 0 = 0
  rw [prolong1BdyVec_xz, totalDerivZBase_academicExVF_vx hm1]; rfl

/-- Explicit local 1-parameter symmetry group flow of `academicExVF`:
`Φ_ε(z, t, x¹, x², u) = (z, t, x¹ + ε, x¹ x² / (x¹ + ε), u)` defined for `ε > -x¹`. -/
def academicExFlow (ε : ℝ) (p : BundleCoord 2) : BundleCoord 2 :=
  (p.z, p.t, ![p.x 0 + ε, p.x 0 * p.x 1 / (p.x 0 + ε)], p.u)

theorem academicExFlow_def (ε : ℝ) (p : BundleCoord 2) :
    academicExFlow ε p = (p.z, p.t, ![p.x 0 + ε, p.x 0 * p.x 1 / (p.x 0 + ε)], p.u) := by rfl

private lemma academicExVF_integralCurve_props (p : academicExEdom) :
    let γ : ℝ → academicExEdom := by
      classical
      exact fun s ↦ if hs : academicExFlow s p.1 ∈ academicExEdom then
        ⟨academicExFlow s p.1, hs⟩ else p
    γ 0 = p ∧
      IsMIntegralCurveOn γ (academicExVF.toBundleVF academicExEdom) (Set.Ioi (-p.1.x 0)) := by
  classical
  intro γ
  have hx0_pos : 0 < p.1.x 0 := mem_academicExEdom.mp p.2
  have hx0_ne : p.1.x 0 ≠ 0 := ne_of_gt hx0_pos
  have hpos : ∀ τ ∈ Set.Ioi (-p.1.x 0), academicExFlow τ p.1 ∈ academicExEdom := fun τ hτ ↦ by
    rw [mem_academicExEdom, academicExFlow_def]
    change 0 < p.1.x 0 + τ
    linarith [Set.mem_Ioi.mp hτ]
  have hγ_eq : ∀ τ ∈ Set.Ioi (-p.1.x 0), (γ τ : BundleCoord 2) = academicExFlow τ p.1 := by
    intro τ hτ
    dsimp only [γ]
    split_ifs with hmem
    · rfl
    · exact absurd (hpos τ hτ) hmem
  refine ⟨?_, isMIntegralCurveOn_opens_of_hasDerivAt fun s hs ↦ ?_⟩
  · apply Subtype.ext
    rw [hγ_eq 0 (neg_lt_zero.mpr hx0_pos), academicExFlow_def]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    ext i; fin_cases i
    · simp [BundleCoord.x_def]
    · change p.1.x 0 * p.1.x 1 / (p.1.x 0 + 0) = p.1.x 1
      rw [add_zero]
      exact mul_div_cancel_left₀ _ hx0_ne
  · have hev : (fun τ ↦ (γ τ : BundleCoord 2)) =ᶠ[𝓝 s] fun τ ↦ academicExFlow τ p.1 := by
      filter_upwards [isOpen_Ioi.mem_nhds hs] with τ hτ
      exact hγ_eq τ hτ
    have hs_ne : p.1.x 0 + s ≠ 0 := by linarith [Set.mem_Ioi.mp hs]
    have hx0 : HasDerivAt (fun τ : ℝ ↦ p.1.x 0 + τ) 1 s :=
      ((hasDerivAt_const s (p.1.x 0)).add (hasDerivAt_id s)).congr_deriv (by simp)
    have hx1 : HasDerivAt (fun τ : ℝ ↦ p.1.x 0 * p.1.x 1 / (p.1.x 0 + τ))
        (-(p.1.x 0 * p.1.x 1 / (p.1.x 0 + s)) / (p.1.x 0 + s)) s := by
      refine ((hasDerivAt_const s (p.1.x 0 * p.1.x 1)).div hx0 hs_ne).congr_deriv ?_
      field_simp [hs_ne]; ring
    have hx : HasDerivAt (fun τ : ℝ ↦ (![p.1.x 0 + τ, p.1.x 0 * p.1.x 1 / (p.1.x 0 + τ)] :
        Fin 2 → ℝ)) ![1, -(p.1.x 0 * p.1.x 1 / (p.1.x 0 + s)) / (p.1.x 0 + s)] s := by
      rw [hasDerivAt_pi]
      intro i; fin_cases i
      · exact hx0
      · exact hx1
    have hflow_deriv : HasDerivAt (fun τ : ℝ ↦ academicExFlow τ p.1)
        (academicExVF.toBundleVF academicExEdom (γ s)) s := by
      have hf : (fun τ : ℝ ↦ academicExFlow τ p.1) =
          fun τ ↦ (p.1.z, p.1.t, ![p.1.x 0 + τ, p.1.x 0 * p.1.x 1 / (p.1.x 0 + τ)], p.1.u) :=
        funext fun τ ↦ academicExFlow_def τ p.1
      have hrhs : academicExVF.toBundleVF academicExEdom (γ s) =
          (0, 0, ![1, -(p.1.x 0 * p.1.x 1 / (p.1.x 0 + s)) / (p.1.x 0 + s)], 0) := by
        rw [VerticalVF.toBundleVF_apply, VerticalVF.bundleVec_def, academicExVF_vx,
          academicExVF_vu, hγ_eq s hs, academicExFlow_def]
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
        ext i; fin_cases i <;> simp [BundleCoord.x_def, neg_div]
      rw [hf, hrhs]
      exact (hasDerivAt_const s p.1.z).prodMk
        ((hasDerivAt_const s p.1.t).prodMk (hx.prodMk (hasDerivAt_const s p.1.u)))
    exact hflow_deriv.congr_of_eventuallyEq hev

/-- For every `p ∈ academicExEdom` and `ε > -p.1.x 0`, `(ε, p)` lies in the flow domain of
`academicExVF`. -/
theorem academicExVF_mem_flowDomain {p : academicExEdom} {ε : ℝ} (hε : -p.1.x 0 < ε) :
    (ε, p) ∈ TauCeti.flowDomain (academicExVF.toBundleVF academicExEdom) := by
  classical
  obtain ⟨h0, hcurve⟩ := academicExVF_integralCurve_props p
  have hsub := hcurve.Ioi_subset_maximalIntegralCurveInterval
    (neg_lt_zero.mpr (mem_academicExEdom.mp p.2)) h0
  exact TauCeti.mem_flowDomain.mpr (hsub (Set.mem_Ioi.mpr hε))

/-- Exact local flow formula `(bundleFlow academicExEdom academicExVF ε p).1 =
academicExFlow ε p.1` for every `p ∈ academicExEdom` and `ε > -p.1.x 0`. -/
theorem academicExVF_bundleFlow_eq {p : academicExEdom} {ε : ℝ} (hε : -p.1.x 0 < ε) :
    (bundleFlow academicExEdom academicExVF ε p).1 = academicExFlow ε p.1 := by
  classical
  obtain ⟨h0, hcurve⟩ := academicExVF_integralCurve_props p
  have hcmd : ContMDiff 𝓘(ℝ, BundleCoord 2) 𝓘(ℝ, BundleCoord 2).tangent 1
      (fun y : academicExEdom ↦ (⟨y, academicExVF.toBundleVF academicExEdom y⟩ :
        TangentBundle 𝓘(ℝ, BundleCoord 2) _)) :=
    (cmdiff_toBundleVF academicExVF_contDiffOn_vx academicExVF_contDiffOn_vu).of_le (by simp)
  have heq := hcurve.eqOn_maximalIntegralCurve_Ioi hcmd
    (neg_lt_zero.mpr (mem_academicExEdom.mp p.2)) h0 (Set.mem_Ioi.mpr hε)
  rw [bundleFlow_def, TauCeti.flowOf_apply]
  have hε_mem : academicExFlow ε p.1 ∈ academicExEdom := by
    rw [mem_academicExEdom, academicExFlow_def]
    change 0 < p.1.x 0 + ε
    linarith
  have h1 := congrArg Subtype.val heq
  dsimp only at h1
  split_ifs at h1
  exact h1

/-- Explicit smooth reference solution `(z, t) ↦ (![1 + t, 1 / (1 + t)], 1)` for `academicExSys`. -/
def academicExSol : ℝ × ℝ → (Fin 2 → ℝ) × ℝ :=
  fun p ↦ (![1 + p.2, 1 / (1 + p.2)], 1)

theorem academicExSol_def (p : ℝ × ℝ) :
    academicExSol p = (![1 + p.2, 1 / (1 + p.2)], 1) := by rfl

/-- Explicit shifted solution family `(z, t) ↦ (![1 + t + ε, 1 / (1 + t + ε)], 1)` for
`ε > -1`. -/
def academicExShiftedSol (ε : ℝ) : ℝ × ℝ → (Fin 2 → ℝ) × ℝ :=
  fun p ↦ (![1 + p.2 + ε, 1 / (1 + p.2 + ε)], 1)

theorem academicExShiftedSol_def (ε : ℝ) (p : ℝ × ℝ) :
    academicExShiftedSol ε p = (![1 + p.2 + ε, 1 / (1 + p.2 + ε)], 1) := by rfl

private lemma academicExShiftedSol_isPDESolution_on {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    (hT_nn : ∀ t ∈ T, 0 ≤ t) {ε : ℝ} (hε : -1 < ε) :
    academicExSys.IsPDESolution T (academicExShiftedSol ε) := by
  let φ : ℝ → Fin 2 → ℝ := fun t ↦ ![1 + t + ε, 1 / (1 + t + ε)]
  let φ' : ℝ → Fin 2 → ℝ := fun t ↦ ![1, -1 / (1 + t + ε) ^ 2]
  have hpos : ∀ t ∈ T, 0 < 1 + t + ε := fun t ht ↦ by linarith [hT_nn t ht]
  have hφ_cd : ContDiffOn ℝ ∞ φ T := fun t ht ↦ by
    have hlin : ContDiff ℝ ∞ (fun s : ℝ ↦ 1 + s + ε) :=
      (contDiff_const.add contDiff_id).add contDiff_const
    exact (contDiffAt_pair hlin.contDiffAt (contDiffAt_const.div hlin.contDiffAt
      (ne_of_gt (hpos t ht)))).contDiffWithinAt
  have hφ_deriv : ∀ t ∈ T, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s + ε) 1 t := (((hasDerivAt_const t (1 : ℝ)).add
      (hasDerivAt_id t)).add (hasDerivAt_const t ε)).congr_deriv (by simp)
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact hlin
    · exact ((hasDerivAt_const t (1 : ℝ)).div hlin (ne_of_gt (hpos t ht))).congr_deriv
        (by simp [φ'])
  have hE : ∀ z ∈ closedSpatialDom, ∀ t ∈ T, ((z, t, φ t, 1) : BundleCoord 2) ∈
      academicExSys.Edom := fun z _ t ht ↦ by
    rw [academicExSys_Edom, mem_academicExEdom]; exact hpos t ht
  have hpde : ∀ z ∈ spatialDom, ∀ t ∈ T, φ' t = academicExSys.f
      ((z, t, φ t, 1), 0, 0) := fun z _ t ht ↦ by
    have hne : 1 + t + ε ≠ 0 := ne_of_gt (hpos t ht)
    rw [academicExSys_f]
    ext i; fin_cases i <;> simp [φ, φ', BundleCoord.x_def, BundleCoord.u_def]
    field_simp [hne]
  have hg : ∀ t ∈ T, academicExSys.g (t, φ t, 0) = 0 := fun t ht ↦ by
    have hne : 1 + t + ε ≠ 0 := ne_of_gt (hpos t ht)
    rw [academicExSys_g]; ext i; fin_cases i <;> simp [φ]; simp [mul_inv_cancel₀ hne]
  have hh : ∀ t ∈ T, academicExSys.h (t, φ t, 0) = 0 := fun t _ ↦ by
    rw [academicExSys_h]; ext i; fin_cases i; simp
  have hsol := isPDESolution_of_zIndep academicExSys.toNonlinearPDESystem hT hφ_cd hφ_deriv hE
    hpde hg hh
  rwa [show (fun p : ℝ × ℝ ↦ (φ p.2, (1 : ℝ))) = academicExShiftedSol ε from
    funext fun _ ↦ (academicExShiftedSol_def _ _).symm] at hsol

/-- For every `ε > -1` and `τ > 0`, `academicExShiftedSol ε` is a smooth PDE + BC solution of
`academicExSys` on `[0, 1] × finiteTimeDom τ`. -/
theorem academicExShiftedSol_isPDESolution {τ ε : ℝ} (hτ : 0 < τ) (hε : -1 < ε) :
    academicExSys.IsPDESolution (finiteTimeDom τ) (academicExShiftedSol ε) :=
  academicExShiftedSol_isPDESolution_on (uniqueDiffOn_finiteTimeDom hτ) (fun _ ht ↦ ht.1) hε

/-- For every `ε > -1`, `academicExShiftedSol ε` is a global smooth PDE + BC solution of
`academicExSys` on `[0, 1] × nonnegTimeDom`. -/
theorem academicExShiftedSol_isPDESolution_nonnegTimeDom {ε : ℝ} (hε : -1 < ε) :
    academicExSys.IsPDESolution nonnegTimeDom (academicExShiftedSol ε) :=
  academicExShiftedSol_isPDESolution_on uniqueDiffOn_nonnegTimeDom (fun _ ht ↦ ht) hε

/-- `academicExSol` is a smooth PDE + BC solution of `academicExSys` on `[0, 1] × finiteTimeDom τ`
for every `τ > 0`. -/
theorem academicExSol_isPDESolution {τ : ℝ} (hτ : 0 < τ) :
    academicExSys.IsPDESolution (finiteTimeDom τ) academicExSol := by
  rw [show academicExSol = academicExShiftedSol 0 from
    funext fun _ ↦ by rw [academicExSol_def, academicExShiftedSol_def, add_zero]]
  exact academicExShiftedSol_isPDESolution hτ (by norm_num)

/-- `academicExSol` is a smooth PDE + BC solution of `academicExSys` on
`[0, 1] × nonnegTimeDom`. -/
theorem academicExSol_isPDESolution_nonnegTimeDom :
    academicExSys.IsPDESolution nonnegTimeDom academicExSol := by
  rw [show academicExSol = academicExShiftedSol 0 from
    funext fun _ ↦ by rw [academicExSol_def, academicExShiftedSol_def, add_zero]]
  exact academicExShiftedSol_isPDESolution_nonnegTimeDom (by norm_num)

/-- Explicit flow formula `flowSection academicExEdom academicExVF ε academicExSol p =
academicExShiftedSol ε p` for all `ε > -1` and `p ∈ closedSpatialDom ×ˢ finiteTimeDom τ`. -/
theorem flowSection_academicExSol {τ ε : ℝ} (hε : -1 < ε)
    {p : ℝ × ℝ} (hp : p ∈ closedSpatialDom ×ˢ finiteTimeDom τ) :
    flowSection academicExEdom academicExVF ε academicExSol p = academicExShiftedSol ε p := by
  have hp_pos : 0 < 1 + p.2 := by linarith [(mem_finiteTimeDom.mp hp.2).1]
  have hpE : bundleSection academicExSol p ∈ academicExEdom := by
    rw [mem_academicExEdom, bundleSection_x, academicExSol_def]; exact hp_pos
  have hε_gt : -(⟨bundleSection academicExSol p, hpE⟩ : academicExEdom).1.x 0 < ε := by
    change -(1 + p.2) < ε; linarith [(mem_finiteTimeDom.mp hp.2).1]
  rw [flowSection_apply_mem academicExEdom academicExVF hpE, academicExVF_bundleFlow_eq hε_gt,
    academicExFlow_def, academicExShiftedSol_def]
  simp only [bundleSection_x, bundleSection_u, academicExSol_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine Prod.ext ?_ rfl; ext i; fin_cases i
  · rfl
  · simp only [mul_one_div_cancel (ne_of_gt hp_pos)]; rfl

/-- Applying Theorem 2 (`exists_indistinguishable_flowFamily_of_lieDeriv`) to `academicExSol` on
`[0, 1] × finiteTimeDom τ` (`τ > 0`) yields an open interval `(-δ, δ)` of indistinguishable
solutions with identical input and output trajectories and pairwise distinct initial states. -/
theorem academicExSys_exists_indistinguishable_flowFamily {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ > 0,
      (∀ ε ∈ Set.Ioo (-δ) δ, academicExSys.IsPDESolution (finiteTimeDom τ)
        (flowSection academicExSys.Edom academicExVF ε academicExSol)) ∧
      (∀ ε ∈ Set.Ioo (-δ) δ, ∀ p ∈ closedSpatialDom ×ˢ finiteTimeDom τ,
        (flowSection academicExSys.Edom academicExVF ε academicExSol p).2 =
          (academicExSol p).2) ∧
      (∀ ε ∈ Set.Ioo (-δ) δ, ∀ t ∈ finiteTimeDom τ,
        academicExSys.outputTraj (finiteTimeDom τ)
          (flowSection academicExSys.Edom academicExVF ε academicExSol) t =
          academicExSys.outputTraj (finiteTimeDom τ) academicExSol t) ∧
      (∀ ε₁ ∈ Set.Ioo (-δ) δ, ∀ ε₂ ∈ Set.Ioo (-δ) δ, ε₁ ≠ ε₂ →
        ¬ Set.EqOn
          (fun z ↦ (flowSection academicExSys.Edom academicExVF ε₁ academicExSol (z, 0)).1)
          (fun z ↦ (flowSection academicExSys.Edom academicExVF ε₂ academicExSol (z, 0)).1)
          closedSpatialDom) ∧
      (∀ ε ∈ Set.Ioo (-δ) δ, ∀ γ' : ℝ × ℝ → (Fin 2 → ℝ) × ℝ,
        (∀ z ∈ closedSpatialDom, (γ' (z, 0)).1 = (academicExSol (z, 0)).1) →
        (∀ z ∈ closedSpatialDom, ∃ h : bundleSection γ' (z, 0) ∈ academicExSys.Edom,
          (ε, ⟨bundleSection γ' (z, 0), h⟩) ∈
            TauCeti.flowDomain (academicExVF.toBundleVF academicExSys.Edom)) →
        ∀ z ∈ closedSpatialDom,
          (flowSection academicExSys.Edom academicExVF ε γ' (z, 0)).1 =
            (flowSection academicExSys.Edom academicExVF ε academicExSol (z, 0)).1) :=
  academicExSys.exists_indistinguishable_flowFamily_of_lieDeriv
    academicExSys_isSmooth academicExSys_isRegularBC (uniqueDiffOn_finiteTimeDom hτ)
    (isCompact_finiteTimeDom τ) (zero_mem_finiteTimeDom hτ.le)
    (by rw [academicExSys_Edom]; exact academicExEdom_hasPreconnectedInitialInputSlices)
    (by rw [academicExSys_Edom]; exact academicExVF_contDiffOn_vx)
    (by rw [academicExSys_Edom]; exact academicExVF_contDiffOn_vu)
    (by rw [academicExSys_Edom]; exact academicExVF_vu_eq_zero)
    (by rw [academicExSys_Edom]; exact academicExVF_deriv_u_vx_at_zero)
    (fun q hq ↦ academicExVF_lieDeriv_pdeMap hq)
    (fun q _ ↦ academicExVF_lieDeriv_bdyMapA q)
    (fun q _ ↦ academicExVF_lieDeriv_bdyMapB q)
    academicExVF_lieDeriv_outputMap
    (academicExSol_isPDESolution hτ) zero_mem_closedSpatialDom (academicExVF_vx_ne_zero _)

private lemma academicExShiftedSol_input_output_initial_on {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    (hT_nn : ∀ t ∈ T, 0 ≤ t) :
    (∀ ε > (-1 : ℝ), academicExSys.IsPDESolution T (academicExShiftedSol ε)) ∧
    (∀ ε : ℝ, ∀ p : ℝ × ℝ, (academicExShiftedSol ε p).2 = 1) ∧
    (∀ ε > (-1 : ℝ), ∀ t ∈ T,
      academicExSys.outputTraj T (academicExShiftedSol ε) t = 0) ∧
    (∀ ε : ℝ, ∀ z : ℝ, (academicExShiftedSol ε (z, 0)).1 = ![1 + ε, 1 / (1 + ε)]) ∧
    (∀ ε₁ ε₂ : ℝ, ε₁ ≠ ε₂ →
      ¬ Set.EqOn (fun z ↦ (academicExShiftedSol ε₁ (z, 0)).1)
        (fun z ↦ (academicExShiftedSol ε₂ (z, 0)).1) closedSpatialDom) := by
  refine ⟨fun _ hε ↦ academicExShiftedSol_isPDESolution_on hT hT_nn hε,
    fun _ _ ↦ rfl, fun ε hε t ht ↦ ?_, fun ε _ ↦ by rw [academicExShiftedSol_def, add_zero],
    fun ε₁ ε₂ hne heq ↦ ?_⟩
  · let φ : ℝ → Fin 2 → ℝ := fun s ↦ ![1 + s + ε, 1 / (1 + s + ε)]
    let φ' : ℝ → Fin 2 → ℝ := fun s ↦ ![1, -1 / (1 + s + ε) ^ 2]
    have hpos : 0 < 1 + t + ε := by linarith [hT_nn t ht]
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s + ε) 1 t := (((hasDerivAt_const t (1 : ℝ)).add
      (hasDerivAt_id t)).add (hasDerivAt_const t ε)).congr_deriv (by simp)
    have hφ_deriv : HasDerivAt φ (φ' t) t := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · exact hlin
      · exact ((hasDerivAt_const t (1 : ℝ)).div hlin (ne_of_gt hpos)).congr_deriv (by simp [φ'])
    have hxz0 : (j1SectionAt (academicExShiftedSol ε)
        (closedSpatialDom ×ˢ T) academicExSys.z₀ t).xz = 0 := by
      rw [j1SectionAt_xz, show (fun q : ℝ × ℝ ↦ (academicExShiftedSol ε q).1) = fun q ↦ φ q.2
        from funext fun _ ↦ congrArg Prod.fst (academicExShiftedSol_def _ _)]
      exact partialZ_zIndep (φ := φ) (φ' := φ') (uniqueDiffOn_closedSpatial_prod hT)
        ⟨academicExSys.hz₀, ht⟩ hφ_deriv
    rw [NonlinearOutputPDESystem.outputTraj_def, academicExSys_c, hxz0]; rfl
  · have h0 := congrFun (heq zero_mem_closedSpatialDom) 0
    dsimp only at h0
    rw [academicExShiftedSol_def, academicExShiftedSol_def] at h0
    simp only [Matrix.cons_val_zero, add_zero, add_right_inj] at h0; exact hne h0

/-- Input, output, and initial-state properties of `academicExShiftedSol ε` (`ε > -1`):
every member of the family has constant input `1`, constant output `0`, and distinct initial
states `![1 + ε, 1 / (1 + ε)]` on `[0, 1]`. -/
theorem academicExShiftedSol_input_output_initial {τ : ℝ} (hτ : 0 < τ) :
    (∀ ε > (-1 : ℝ), academicExSys.IsPDESolution (finiteTimeDom τ) (academicExShiftedSol ε)) ∧
    (∀ ε : ℝ, ∀ p : ℝ × ℝ, (academicExShiftedSol ε p).2 = 1) ∧
    (∀ ε > (-1 : ℝ), ∀ t ∈ finiteTimeDom τ,
      academicExSys.outputTraj (finiteTimeDom τ) (academicExShiftedSol ε) t = 0) ∧
    (∀ ε : ℝ, ∀ z : ℝ, (academicExShiftedSol ε (z, 0)).1 = ![1 + ε, 1 / (1 + ε)]) ∧
    (∀ ε₁ ε₂ : ℝ, ε₁ ≠ ε₂ →
      ¬ Set.EqOn (fun z ↦ (academicExShiftedSol ε₁ (z, 0)).1)
        (fun z ↦ (academicExShiftedSol ε₂ (z, 0)).1) closedSpatialDom) :=
  academicExShiftedSol_input_output_initial_on (uniqueDiffOn_finiteTimeDom hτ) (fun _ ht ↦ ht.1)

/-- Non-observability of `academicExSys` via **Theorem 2** (`not_observableOn_of_lieDeriv`) on
any well-posed `(T, U, X₀)` admitting an initial state `x₀ ∈ X₀` in `{0 < x¹}` at some
`z_star ∈ [0, 1]` whose forward symmetry shifts remain in `X₀`. -/
theorem academicExSys_not_observableOn {T : Set ℝ} (hT : UniqueDiffOn ℝ T) (h0T : (0 : ℝ) ∈ T)
    {U : Set (ℝ → ℝ)} (hU_ne : U.Nonempty) {X₀ : Set (ℝ → (Fin 2 → ℝ))}
    (hwp : academicExSys.IsWellPosedOn T U X₀) {x₀ : ℝ → (Fin 2 → ℝ)} (hx₀ : x₀ ∈ X₀)
    (hX₀_inv : ∀ ε : ℝ, 0 ≤ ε → ∀ γ : ℝ × ℝ → (Fin 2 → ℝ) × ℝ,
      academicExSys.IsPDESolution T γ → (∀ z ∈ closedSpatialDom, (γ (z, 0)).1 = x₀ z) →
      (fun z ↦ (flowSection academicExSys.Edom academicExVF ε γ (z, 0)).1) ∈ X₀)
    {z_star : ℝ} (hz_star : z_star ∈ closedSpatialDom) (hx₀_pos : 0 < x₀ z_star 0) :
    ¬ academicExSys.IsObservableOn T U X₀ :=
  academicExSys.not_observableOn_of_lieDeriv academicExSys_isSmooth academicExSys_isRegularBC
    hT h0T hU_ne hwp
    (by rw [academicExSys_Edom]; exact academicExEdom_hasPreconnectedInitialInputSlices)
    (by rw [academicExSys_Edom]; exact academicExVF_contDiffOn_vx)
    (by rw [academicExSys_Edom]; exact academicExVF_contDiffOn_vu)
    (fun _ hε p ↦ academicExVF_mem_flowDomain
      (lt_of_lt_of_le (neg_lt_zero.mpr (mem_academicExEdom.mp p.2)) hε))
    (by rw [academicExSys_Edom]; exact academicExVF_vu_eq_zero)
    (by rw [academicExSys_Edom]; exact academicExVF_deriv_u_vx_at_zero)
    (fun q hq ↦ academicExVF_lieDeriv_pdeMap hq)
    (fun q _ ↦ academicExVF_lieDeriv_bdyMapA q)
    (fun q _ ↦ academicExVF_lieDeriv_bdyMapB q)
    academicExVF_lieDeriv_outputMap hx₀ hX₀_inv (u_star := (0 : ℝ)) hz_star
    (by rw [academicExSys_Edom, mem_academicExEdom]; exact hx₀_pos)
    (academicExVF_vx_ne_zero _)

end AcademicExample

/-! ### 3. Characteristic invariant, energy uniqueness, and well-posedness on `[0, ∞)` -/

section AcademicWellPosedness

/-- **Characteristic invariant**: for every smooth solution `γ` of `academicExSys` on
`[0, 1] × [0, ∞)`, `P = x¹ x²` satisfies `∂_t P = ∂_z P` with boundary value `P(0, ·) = 1`,
forcing `x¹(z, t) x²(z, t) = 1` everywhere on `[0, 1] × [0, ∞)` along characteristics
`s ↦ (s, z + t - s)`. -/
theorem academicExSys_prod_eq_one {γ : ℝ × ℝ → (Fin 2 → ℝ) × ℝ}
    (hγ : academicExSys.IsPDESolution nonnegTimeDom γ) :
    ∀ p ∈ closedSpatialDom ×ˢ nonnegTimeDom, (γ p).1 0 * (γ p).1 1 = 1 := by
  let S := closedSpatialDom ×ˢ nonnegTimeDom
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_closedSpatial_nonnegTime
  have hγ_def := (NonlinearPDESystem.isPDESolution_def _ nonnegTimeDom γ).mp hγ
  have hγ_pde := (NonlinearPDESystem.isPDEOnlySolution_def _ nonnegTimeDom γ).mp hγ_def.1
  have hγ_bc := (NonlinearPDESystem.satisfiesBoundaryConds_def _ nonnegTimeDom γ).mp hγ_def.2
  let x : ℝ × ℝ → Fin 2 → ℝ := fun q ↦ (γ q).1
  have hx_cd : ContDiffOn ℝ ∞ x S := contDiff_fst.comp_contDiffOn hγ_pde.1
  let π₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let π₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have hx₀_cd : ContDiffOn ℝ ∞ (fun q ↦ x q 0) S := π₀.contDiff.comp_contDiffOn hx_cd
  have hx₁_cd : ContDiffOn ℝ ∞ (fun q ↦ x q 1) S := π₁.contDiff.comp_contDiffOn hx_cd
  let P : ℝ × ℝ → ℝ := fun q ↦ x q 0 * x q 1
  have hP_cd : ContDiffOn ℝ ∞ P S := hx₀_cd.mul hx₁_cd
  have hP_at0 : ∀ τ ∈ nonnegTimeDom, P (0, τ) = 1 := fun τ hτ ↦ by
    have hg1 := congrFun (hγ_bc.1 τ hτ) 1
    simp only [academicExSys_g, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_eq_zero,
      Pi.zero_apply] at hg1
    exact hg1
  have hintS : interior S = spatialDom ×ˢ Set.Ioi (0 : ℝ) := by
    rw [interior_prod_eq, interior_closedSpatialDom, interior_nonnegTimeDom]
  rintro ⟨z, t⟩ ⟨hz, ht⟩
  rcases eq_or_lt_of_le hz.1 with rfl | hz_pos
  · exact hP_at0 t ht
  · let ψ : ℝ → ℝ := fun s ↦ P (s, z + t - s)
    have hψ_map : ∀ s ∈ Set.Icc 0 z, (s, z + t - s) ∈ S := fun s hs ↦
      ⟨⟨hs.1, hs.2.trans hz.2⟩, by rw [mem_nonnegTimeDom]; linarith [hs.2, mem_nonnegTimeDom.mp ht]⟩
    have hψ_cont : ContinuousOn ψ (Set.Icc 0 z) :=
      hP_cd.continuousOn.comp
        (continuous_id.prodMk (continuous_const.sub continuous_id)).continuousOn hψ_map
    have hψ_deriv : ∀ s ∈ Set.Ioo 0 z, HasDerivAt ψ 0 s := fun s hs ↦ by
      let q : ℝ × ℝ := (s, z + t - s)
      have hq_int : q ∈ interior S := by
        rw [hintS]
        exact ⟨⟨hs.1, hs.2.trans_le hz.2⟩,
          by change 0 < z + t - s; linarith [hs.2, mem_nonnegTimeDom.mp ht]⟩
      have hq_nhds : S ∈ 𝓝 q := mem_interior_iff_mem_nhds.mp hq_int
      have hq_sp : q ∈ spatialDom ×ˢ nonnegTimeDom :=
        ⟨⟨hs.1, hs.2.trans_le hz.2⟩, hψ_map s (Set.Ioo_subset_Icc_self hs) |>.2⟩
      have hqS : q ∈ S := hψ_map s (Set.Ioo_subset_Icc_self hs)
      have hq_pde := (hγ_pde.2.2 q hq_sp).1
      have hq_E := hγ_pde.2.1 q hqS
      rw [bundleSection_def, academicExSys_Edom, mem_academicExEdom] at hq_E
      have hne0 : x q 0 ≠ 0 := ne_of_gt hq_E
      have hpt0 := congrFun hq_pde 0
      have hpt1 := congrFun hq_pde 1
      simp only [j2Section_xzz, bundleSection_def, academicExSys_f, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, BundleCoord.x_def, BundleCoord.u_def]
        at hpt0 hpt1
      have hxz0 : partialZ (fun r ↦ x r 0) S q = partialZ x S q 0 := by
        have hc := partialZ_comp (φ := π₀) (F := x) π₀.differentiableAt
          ((hx_cd q hqS).differentiableWithinAt (by simp)) (hS q hqS)
        rw [π₀.hasFDerivAt.fderiv] at hc; exact hc
      have hxz1 : partialZ (fun r ↦ x r 1) S q = partialZ x S q 1 := by
        have hc := partialZ_comp (φ := π₁) (F := x) π₁.differentiableAt
          ((hx_cd q hqS).differentiableWithinAt (by simp)) (hS q hqS)
        rw [π₁.hasFDerivAt.fderiv] at hc; exact hc
      have hxt0 : partialT (fun r ↦ x r 0) S q = partialT x S q 0 := by
        have hc := partialT_comp (φ := π₀) (F := x) π₀.differentiableAt
          ((hx_cd q hqS).differentiableWithinAt (by simp)) (hS q hqS)
        rw [π₀.hasFDerivAt.fderiv] at hc; exact hc
      have hxt1 : partialT (fun r ↦ x r 1) S q = partialT x S q 1 := by
        have hc := partialT_comp (φ := π₁) (F := x) π₁.differentiableAt
          ((hx_cd q hqS).differentiableWithinAt (by simp)) (hS q hqS)
        rw [π₁.hasFDerivAt.fderiv] at hc; exact hc
      have hl : HasDerivAt (fun σ : ℝ ↦ (σ, z + t - σ)) ((1 : ℝ), (-1 : ℝ)) s :=
        (hasDerivAt_id s).prodMk
          (((hasDerivAt_const s (z + t)).sub (hasDerivAt_id s)).congr_deriv (by simp))
      have hd_fun : ∀ (i : Fin 2) (hxi : ContDiffOn ℝ ∞ (fun r ↦ x r i) S),
          HasDerivAt (fun σ ↦ x (σ, z + t - σ) i)
            (partialZ (fun r ↦ x r i) S q - partialT (fun r ↦ x r i) S q) s := fun i hxi ↦ by
        have dxi : DifferentiableAt ℝ (fun r ↦ x r i) q :=
          ((hxi q hqS).differentiableWithinAt (by simp)).differentiableAt hq_nhds
        have hc := dxi.hasFDerivAt.comp_hasDerivAt s hl
        have hev : fderiv ℝ (fun r ↦ x r i) q (1, -1) =
            partialZ (fun r ↦ x r i) S q - partialT (fun r ↦ x r i) S q := by
          rw [show ((1, -1) : ℝ × ℝ) = (1, 0) - (0, 1) from by ext <;> norm_num,
            map_sub, ← fderivWithin_of_mem_nhds hq_nhds, partialZ_def, partialT_def]
        rwa [hev] at hc
      have hmul := (hd_fun 0 hx₀_cd).mul (hd_fun 1 hx₁_cd)
      refine hmul.congr_deriv ?_
      rw [hxz0, hxz1, hxt0, hxt1]
      change (partialZ x S q 0 - (j2Section γ S q).1.xt 0) * x q 1 +
          x q 0 * (partialZ x S q 1 - (j2Section γ S q).1.xt 1) = 0
      rw [hpt0, hpt1]
      change (partialZ x S q 0 - (x q 0 * x q 1 * (j2Section γ S q).xzz 0 + (γ q).2)) * x q 1 +
          x q 0 * (partialZ x S q 1 - (partialZ x S q 1 - x q 1 ^ 2 * (j2Section γ S q).xzz 0 +
            x q 1 / x q 0 * (partialZ x S q 0 - (γ q).2))) = 0
      field_simp [hne0]; ring
    have heq := eq_at_zero_of_hasDerivWithinAt_zero hz_pos.le hψ_cont hψ_deriv
    have h0_mem : z + t ∈ nonnegTimeDom := by
      rw [mem_nonnegTimeDom] at ht ⊢; exact add_nonneg hz.1 ht
    dsimp only [ψ, P] at heq ⊢
    rw [add_sub_cancel_left, sub_zero] at heq
    rw [heq]
    exact hP_at0 (z + t) h0_mem

/-- **Uniqueness on `[0, ∞)`** for `academicExSys`: via `x¹ x² = 1`, `x¹` solves the linear heat
equation `∂_t x¹ = ∂_z² x¹ + u` with Neumann BCs, so `L²` energy decay forces any two solutions
sharing initial state and input to coincide everywhere on `[0, 1] × [0, ∞)`. -/
theorem academicExSys_unique_on_nonnegTimeDom {γ₁ γ₂ : ℝ × ℝ → (Fin 2 → ℝ) × ℝ}
    (h₁ : academicExSys.IsPDESolution nonnegTimeDom γ₁)
    (h₂ : academicExSys.IsPDESolution nonnegTimeDom γ₂)
    (hinit : ∀ z ∈ closedSpatialDom, (γ₁ (z, 0)).1 = (γ₂ (z, 0)).1)
    (hu : ∀ p ∈ closedSpatialDom ×ˢ nonnegTimeDom, (γ₁ p).2 = (γ₂ p).2) :
    ∀ p ∈ closedSpatialDom ×ˢ nonnegTimeDom, γ₁ p = γ₂ p := by
  let S := closedSpatialDom ×ˢ nonnegTimeDom
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_closedSpatial_nonnegTime
  have hsm := (NonlinearOutputPDESystem.isSmooth_iff _).mp academicExSys_isSmooth
  have h₁_def := (NonlinearPDESystem.isPDESolution_def _ nonnegTimeDom γ₁).mp h₁
  have h₂_def := (NonlinearPDESystem.isPDESolution_def _ nonnegTimeDom γ₂).mp h₂
  have h₁_pde := (NonlinearPDESystem.isPDEOnlySolution_def _ nonnegTimeDom γ₁).mp h₁_def.1
  have h₂_pde := (NonlinearPDESystem.isPDEOnlySolution_def _ nonnegTimeDom γ₂).mp h₂_def.1
  have h₁_bc := (NonlinearPDESystem.satisfiesBoundaryConds_def _ nonnegTimeDom γ₁).mp h₁_def.2
  have h₂_bc := (NonlinearPDESystem.satisfiesBoundaryConds_def _ nonnegTimeDom γ₂).mp h₂_def.2
  have hprod₁ := academicExSys_prod_eq_one h₁
  have hprod₂ := academicExSys_prod_eq_one h₂
  let x₁ : ℝ × ℝ → Fin 2 → ℝ := fun q ↦ (γ₁ q).1
  let x₂ : ℝ × ℝ → Fin 2 → ℝ := fun q ↦ (γ₂ q).1
  have hx₁_cd : ContDiffOn ℝ ∞ x₁ S := contDiff_fst.comp_contDiffOn h₁_pde.1
  have hx₂_cd : ContDiffOn ℝ ∞ x₂ S := contDiff_fst.comp_contDiffOn h₂_pde.1
  let w : ℝ × ℝ → ℝ := fun q ↦ x₂ q 0 - x₁ q 0
  have hw_cd : ContDiffOn ℝ ∞ w S :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp_contDiffOn
      hx₂_cd).sub
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp_contDiffOn
      hx₁_cd)
  let wz : ℝ × ℝ → ℝ := partialZ w S
  let wzz : ℝ × ℝ → ℝ := partialZ wz S
  let wt : ℝ × ℝ → ℝ := partialT w S
  have hwz_cd : ContDiffOn ℝ ∞ wz S := contDiffOn_partialZ hw_cd hS (by simp)
  have hwzz_cd : ContDiffOn ℝ ∞ wzz S := contDiffOn_partialZ hwz_cd hS (by simp)
  have hwt_cd : ContDiffOn ℝ ∞ wt S := contDiffOn_partialT hw_cd hS (by simp)
  have hwz_eq : ∀ p ∈ S, wz p = partialZ x₂ S p 0 - partialZ x₁ S p 0 :=
    fun _ hp ↦ partialZ_proj_diff hS hx₁_cd hx₂_cd 0 hp
  have hwzz_eq : ∀ p ∈ S,
      wzz p = partialZ (partialZ x₂ S) S p 0 - partialZ (partialZ x₁ S) S p 0 := by
    intro p hp
    have hcon := partialZ_congr (Filter.eventuallyEq_of_mem self_mem_nhdsWithin hwz_eq) hp
    have hpdiff := partialZ_proj_diff hS (contDiffOn_partialZ hx₁_cd hS (m := ∞) (by simp))
      (contDiffOn_partialZ hx₂_cd hS (m := ∞) (by simp)) 0 hp
    exact hcon.trans hpdiff
  have hwt_eq : ∀ p ∈ S, wt p = wzz p := by
    intro p hp
    have hp1 := congrFun (h₁_def.1.pde_at_closedSpatial _ hsm.1 uniqueDiffOn_nonnegTimeDom
      closure_interior_nonnegTimeDom hp).1 0
    have hp2 := congrFun (h₂_def.1.pde_at_closedSpatial _ hsm.1 uniqueDiffOn_nonnegTimeDom
      closure_interior_nonnegTimeDom hp).1 0
    simp only [j2Section_xzz, bundleSection_def, academicExSys_f, Matrix.cons_val_zero,
      BundleCoord.x_def, BundleCoord.u_def] at hp1 hp2
    rw [hprod₁ p hp, one_mul] at hp1
    rw [hprod₂ p hp, one_mul] at hp2
    change partialT x₁ S p 0 = _ at hp1
    change partialT x₂ S p 0 = _ at hp2
    dsimp only [wt]
    rw [partialT_proj_diff hS hx₁_cd hx₂_cd 0 hp, hp2, hp1, hwzz_eq p hp, hu p hp]; ring
  have hwz_bdy0 : ∀ t ∈ nonnegTimeDom, wz (0, t) = 0 := fun t ht ↦ by
    have hb1 := congrFun (h₁_bc.1 t ht) 0
    have hb2 := congrFun (h₂_bc.1 t ht) 0
    simp only [academicExSys_g, j1SectionAt_xz, Matrix.cons_val_zero, Pi.zero_apply] at hb1 hb2
    rw [hwz_eq (0, t) ⟨zero_mem_closedSpatialDom, ht⟩, hb2, hb1, sub_zero]
  have hwz_bdy1 : ∀ t ∈ nonnegTimeDom, wz (1, t) = 0 := fun t ht ↦ by
    have hb1 := congrFun (h₁_bc.2 t ht) 0
    have hb2 := congrFun (h₂_bc.2 t ht) 0
    simp only [academicExSys_h, j1SectionAt_xz, Matrix.cons_val_zero, Pi.zero_apply] at hb1 hb2
    rw [hwz_eq (1, t) ⟨one_mem_closedSpatialDom, ht⟩, hb2, hb1, sub_zero]
  have hw_zero : ∀ p ∈ S, w p = 0 := by
    intro p hp
    rcases p with ⟨z₀, t₀⟩
    have ht₀_nn : 0 ≤ t₀ := hp.2
    let E : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ∫ z in (0 : ℝ)..1, w (z, t) ^ 2
    let E' : ℝ → ℝ := fun t ↦ -∫ z in (0 : ℝ)..1, wz (z, t) ^ 2
    have hE_deriv : ∀ t ∈ Set.Icc 0 t₀, HasDerivWithinAt E (E' t) (Set.Icc 0 t₀) t := by
      intro t ht
      have htT : t ∈ nonnegTimeDom := ht.1
      have hIcc : Set.Icc 0 t₀ ⊆ nonnegTimeDom := fun _ hτ ↦ hτ.1
      have hsub : closedSpatialDom ×ˢ Set.Icc 0 t₀ ⊆ S := Set.prod_mono Subset.rfl hIcc
      have hd := intervalIntegral.hasDerivWithinAt_half_integral_sq
        (w := fun z τ ↦ w (z, τ)) (wt := fun z τ ↦ wt (z, τ)) (s := fun _ ↦ (1 : ℝ))
        (hw_cd.continuousOn.mono hsub) (hwt_cd.continuousOn.mono hsub)
        (fun z hz τ hτ ↦ (hasDerivWithinAt_sliceT_of_contDiffOn hz (hIcc hτ)
          (hw_cd.of_le (by simp))).mono hIcc)
        zero_mem_closedSpatialDom ht (Eventually.of_forall fun _ ↦ one_mem_closedSpatialDom)
        (hasDerivWithinAt_const t (Set.Icc 0 t₀) (1 : ℝ))
      have hcont_z : ∀ {F : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ F S →
          ContinuousOn (fun z ↦ F (z, t)) closedSpatialDom := fun hF ↦
        hF.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          fun z hz ↦ ⟨hz, htT⟩
      have hibp := intervalIntegral.integral_mul_deriv2_eq_of_nonneg zero_le_one
        (hcont_z hw_cd) (hcont_z hwz_cd)
        (fun z hz ↦ hasDerivAt_sliceZ_of_contDiffOn htT hz (hw_cd.of_le (by simp)))
        (fun z hz ↦ hasDerivAt_sliceZ_of_contDiffOn htT hz (hwz_cd.of_le (by simp)))
        ((hcont_z hwzz_cd).intervalIntegrable_of_Icc zero_le_one)
      rw [hwz_bdy1 t htT, hwz_bdy0 t htT, mul_zero, mul_zero, sub_self, zero_sub] at hibp
      have hrew : ∫ z in (0 : ℝ)..1, w (z, t) * wt (z, t) =
          ∫ z in (0 : ℝ)..1, w (z, t) * wzz (z, t) :=
        intervalIntegral.integral_congr fun z hz ↦ by
          rw [Set.uIcc_of_le zero_le_one] at hz; rw [hwt_eq (z, t) ⟨hz, htT⟩]
      refine hd.congr_deriv ?_
      simp only [mul_zero, zero_add]
      rw [hrew, hibp]
    have hE'_nonpos : ∀ t ∈ Set.Icc 0 t₀, E' t ≤ 0 := fun t _ ↦ by
      dsimp only [E']; rw [neg_nonpos]
      exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    have hle := le_at_zero_of_hasDerivWithinAt_nonpos ht₀_nn hE_deriv hE'_nonpos
    have hE0 : E 0 = 0 := by
      have h1 : ∫ z in (0 : ℝ)..1, w (z, 0) ^ 2 = ∫ _ in (0 : ℝ)..1, (0 : ℝ) :=
        intervalIntegral.integral_congr fun z hz ↦ by
          rw [Set.uIcc_of_le zero_le_one] at hz
          dsimp only [w, x₂, x₁]; rw [hinit z hz, sub_self, zero_pow two_ne_zero]
      simp only [E, h1, intervalIntegral.integral_zero, mul_zero]
    rw [hE0] at hle
    have hint_nn : 0 ≤ ∫ z in (0 : ℝ)..1, w (z, t₀) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    have hint_zero : ∫ z in (0 : ℝ)..1, w (z, t₀) ^ 2 = 0 := by
      dsimp only [E] at hle; linarith
    exact eqOn_zero_of_intervalIntegral_sq_eq_zero
      (hw_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun z hz ↦ ⟨hz, hp.2⟩) hint_zero z₀ hp.1
  intro p hp
  have hx0_eq : (γ₁ p).1 0 = (γ₂ p).1 0 := (sub_eq_zero.mp (hw_zero p hp)).symm
  have hE1 := h₁_pde.2.1 p hp
  rw [bundleSection_def, academicExSys_Edom, mem_academicExEdom, BundleCoord.x_def] at hE1
  have hx1_eq : (γ₁ p).1 1 = (γ₂ p).1 1 := by
    have hmul : (γ₁ p).1 0 * (γ₁ p).1 1 = (γ₁ p).1 0 * (γ₂ p).1 1 := by
      rw [hprod₁ p hp, hx0_eq, hprod₂ p hp]
    exact mul_left_cancel₀ (ne_of_gt hE1) hmul
  refine Prod.ext (funext fun i ↦ ?_) (hu p hp)
  fin_cases i <;> assumption

/-- Admissible state set of shifted hyperbolic initial profiles
`x₀(z) = ![1 + ε, 1 / (1 + ε)]` (`ε > -1`) on `[0, 1]`. -/
def academicExStateSet : Set (ℝ → Fin 2 → ℝ) :=
  {x | ∃ ε > (-1 : ℝ), Set.EqOn x (fun _ ↦ ![1 + ε, 1 / (1 + ε)]) closedSpatialDom}

theorem academicExStateSet_mem_of_eqOn {x : ℝ → Fin 2 → ℝ} {ε : ℝ} (hε : -1 < ε)
    (hx : Set.EqOn x (fun _ ↦ ![1 + ε, 1 / (1 + ε)]) closedSpatialDom) :
    x ∈ academicExStateSet :=
  ⟨ε, hε, hx⟩

/-- Concrete well-posedness (`IsWellPosedOn`) of `academicExSys` on `(nonnegTimeDom, {1},
academicExStateSet)`. -/
theorem academicExSys_isWellPosedOn_nonnegTimeDom :
    academicExSys.IsWellPosedOn nonnegTimeDom {fun _ ↦ (1 : ℝ)} academicExStateSet := by
  rw [NonlinearOutputPDESystem.isWellPosedOn_def]
  rintro x₀ ⟨ε, hε, hx₀⟩ u hu
  obtain rfl := Set.mem_singleton_iff.mp hu
  have hsol := academicExShiftedSol_isPDESolution_nonnegTimeDom hε
  have hinit : academicExSys.HasInitialAndInput nonnegTimeDom (academicExShiftedSol ε)
      x₀ (fun _ ↦ 1) :=
    (NonlinearOutputPDESystem.hasInitialAndInput_iff _ _ _ _ _).mpr
      ⟨fun z hz ↦ by rw [academicExShiftedSol_def, add_zero]; exact (hx₀ hz).symm,
        fun _ _ _ _ ↦ rfl⟩
  refine ⟨⟨academicExShiftedSol ε, hsol, hinit⟩, fun γ₁ γ₂ hs₁ hi₁ hs₂ hi₂ p hp ↦ ?_⟩
  rw [NonlinearOutputPDESystem.hasInitialAndInput_iff] at hi₁ hi₂
  exact academicExSys_unique_on_nonnegTimeDom hs₁ hs₂
    (fun z hz ↦ (hi₁.1 z hz).trans (hi₂.1 z hz).symm)
    (fun q hq ↦ (hi₁.2 q.1 hq.1 q.2 hq.2).trans (hi₂.2 q.1 hq.1 q.2 hq.2).symm) p hp

/-- **Unconditional non-observability witness** for `academicExSys` on `(nonnegTimeDom, {1},
academicExStateSet)` via Theorem 2 (`academicExSys_not_observableOn`), requiring zero unproved
well-posedness assumptions. -/
theorem academicExSys_not_observableOn_witness :
    ¬ academicExSys.IsObservableOn nonnegTimeDom {fun _ ↦ (1 : ℝ)} academicExStateSet := by
  refine academicExSys_not_observableOn uniqueDiffOn_nonnegTimeDom zero_mem_nonnegTimeDom
    (Set.singleton_nonempty _) academicExSys_isWellPosedOn_nonnegTimeDom
    (x₀ := fun _ ↦ ![1, 1]) ⟨0, by norm_num, fun _ _ ↦ by norm_num⟩
    (fun ε hε γ _ hinit ↦ ⟨ε, by linarith, fun z hz ↦ ?_⟩)
    zero_mem_closedSpatialDom (by norm_num)
  have hγE : bundleSection γ (z, 0) ∈ academicExEdom := by
    rw [mem_academicExEdom, bundleSection_x, hinit z hz]; norm_num
  have hε_gt : -(⟨bundleSection γ (z, 0), hγE⟩ : academicExEdom).1.x 0 < ε := by
    change -((γ (z, 0)).1 0) < ε; rw [hinit z hz]; simp; linarith
  dsimp only
  rw [academicExSys_Edom, flowSection_apply_mem academicExEdom academicExVF hγE,
    academicExVF_bundleFlow_eq hε_gt, academicExFlow_def]
  simp only [bundleSection_x, hinit z hz, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_mul]
  rfl

/-- Under well-posedness on `(nonnegTimeDom, {fun _ ↦ 1}, X₀)` with `X₀` containing both
`fun _ ↦ ![1, 1]` and `fun _ ↦ ![1 + ε, 1 / (1 + ε)]` for some `ε > -1` (`ε ≠ 0`),
`academicExSys` is not observable on `X₀` (jointly satisfied on `X₀ = academicExStateSet`). -/
theorem academicExSys_not_observableOn_singletonInput {ε : ℝ} (hε : -1 < ε)
    (hε0 : ε ≠ 0) {X₀ : Set (ℝ → (Fin 2 → ℝ))}
    (hwp : academicExSys.IsWellPosedOn nonnegTimeDom {fun _ ↦ (1 : ℝ)} X₀)
    (hx₀ : (fun _ : ℝ ↦ (![1, 1] : Fin 2 → ℝ)) ∈ X₀)
    (hx₁ : (fun _ : ℝ ↦ (![1 + ε, 1 / (1 + ε)] : Fin 2 → ℝ)) ∈ X₀) :
    ¬ academicExSys.IsObservableOn nonnegTimeDom {fun _ ↦ (1 : ℝ)} X₀ := by
  let x₀ : ℝ → Fin 2 → ℝ := fun _ ↦ ![1, 1]
  let x₁ : ℝ → Fin 2 → ℝ := fun _ ↦ ![1 + ε, 1 / (1 + ε)]
  have hsol0 := academicExSol_isPDESolution_nonnegTimeDom
  have hsol1 := academicExShiftedSol_isPDESolution_nonnegTimeDom hε
  have hinit0 : academicExSys.HasInitialAndInput nonnegTimeDom academicExSol x₀ (fun _ ↦ 1) :=
    (NonlinearOutputPDESystem.hasInitialAndInput_iff _ _ _ _ _).mpr
      ⟨fun z _ ↦ by rw [academicExSol_def]; simp [x₀], fun _ _ _ _ ↦ rfl⟩
  have hinit1 : academicExSys.HasInitialAndInput nonnegTimeDom (academicExShiftedSol ε) x₁
      (fun _ ↦ 1) := (NonlinearOutputPDESystem.hasInitialAndInput_iff _ _ _ _ _).mpr
    ⟨fun z _ ↦ by rw [academicExShiftedSol_def]; simp [x₁], fun _ _ _ _ ↦ rfl⟩
  have hind : academicExSys.IndistinguishableOn nonnegTimeDom {fun _ ↦ (1 : ℝ)} x₀ x₁ := by
    rw [NonlinearOutputPDESystem.indistinguishableOn_def]
    intro u hu; obtain rfl := Set.mem_singleton_iff.mp hu
    refine ⟨⟨academicExSol, hsol0, hinit0⟩, ⟨academicExShiftedSol ε, hsol1, hinit1⟩, ?_⟩
    intro γa γb ha_sol ha_init hb_sol hb_init t ht
    rw [NonlinearOutputPDESystem.isWellPosedOn_def] at hwp
    have hout_eq (γ₁ γ₂ : ℝ × ℝ → (Fin 2 → ℝ) × ℝ)
        (hEq : ∀ p ∈ closedSpatialDom ×ˢ nonnegTimeDom, γ₁ p = γ₂ p) :
        academicExSys.outputTraj nonnegTimeDom γ₁ t =
          academicExSys.outputTraj nonnegTimeDom γ₂ t := by
      have hpt : γ₁ (academicExSys.z₀, t) = γ₂ (academicExSys.z₀, t) :=
        hEq _ ⟨academicExSys.hz₀, ht⟩
      have hfst : fderivWithin ℝ (fun q ↦ (γ₁ q).1) (closedSpatialDom ×ˢ nonnegTimeDom)
          (academicExSys.z₀, t) = fderivWithin ℝ (fun q ↦ (γ₂ q).1)
          (closedSpatialDom ×ˢ nonnegTimeDom) (academicExSys.z₀, t) :=
        fderivWithin_congr (fun p hp ↦ congrArg Prod.fst (hEq p hp)) (congrArg Prod.fst hpt)
      simp only [NonlinearOutputPDESystem.outputTraj_def, hpt, j1SectionAt_xz, partialZ_def, hfst]
    have h_all := (academicExShiftedSol_input_output_initial_on uniqueDiffOn_nonnegTimeDom
      (fun _ ht ↦ ht)).2.2.1
    have h0_out : academicExSys.outputTraj nonnegTimeDom academicExSol t = 0 := by
      rw [show academicExSol = academicExShiftedSol 0 from
        funext fun _ ↦ by rw [academicExSol_def, academicExShiftedSol_def, add_zero]]
      exact h_all 0 (by norm_num) t ht
    exact (hout_eq _ _ ((hwp x₀ hx₀ _ (Set.mem_singleton _)).2 γa academicExSol ha_sol ha_init
      hsol0 hinit0)).trans (h0_out.trans ((h_all ε hε t ht).symm.trans (hout_eq _ _
      ((hwp x₁ hx₁ _ (Set.mem_singleton _)).2 γb (academicExShiftedSol ε) hb_sol hb_init hsol1
        hinit1)).symm))
  intro hobs
  rw [NonlinearOutputPDESystem.isObservableOn_def] at hobs
  have heq := congrFun (hobs x₀ hx₀ x₁ hx₁ hind zero_mem_closedSpatialDom) 0
  simp only [x₀, x₁, Matrix.cons_val_zero, left_eq_add] at heq; exact hε0 heq

end AcademicWellPosedness

end Papers.arxiv_1804_01717
