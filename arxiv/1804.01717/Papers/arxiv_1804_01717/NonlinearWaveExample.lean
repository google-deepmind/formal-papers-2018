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
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Nonlinearly Damped Wave Equation Observability Example (Section IV-A)

Explicit formal verification of Theorem 2 on the nonlinearly damped wave
equation example from Section IV-A of Kolar, Rams, and Schöberl (`arXiv:1804.01717v1`),
together with energy
uniqueness, explicit well-posedness, and unconditional non-observability, under standard Lean
axioms:

1. **System (`nonlinearWaveExSys`)**: `∂_t x¹ = x²`, `∂_t x² = ∂_z² x¹ - (x²)³ + u`, Neumann BCs
   `∂_z x¹(0, t) = ∂_z x¹(1, t) = 0`, and velocity output `y = x²(0, t)` at `z₀ = 0`.
2. **Symmetry & Theorem 2 (`nonlinearWaveExVF`, `nonlinearWaveExFlow`)**: global symmetry
   generator `v = ∂_{x¹}`, global vanishing of all four Lie-derivative conditions on `J²(E)`,
   `B_A`, and `B_B`, global flow `Φ_ε(z, t, x¹, x², u) = (z, t, x¹ + ε, x², u)`, explicit smooth
   solution family `![t + ε, 1]` with constant input `1` and output `1`.
3. **Energy uniqueness & unconditional non-observability**: energy decay `d/dt (1/2) ∫₀¹ ((∂_z w₁)²
   + w₂²) dz ≤ 0` establishes uniqueness for differences sharing initial state and input, proving
   `nonlinearWaveExSys_isWellPosedOn` and `nonlinearWaveExSys_not_observableOn_witness` on both
   `[0, τ]` and `[0, ∞)`.

## Main declarations

- `nonlinearWaveExSys`, `nonlinearWaveExSys_isSmooth`, `nonlinearWaveExSys_isRegularBC`.
- `nonlinearWaveExVF`, `nonlinearWaveExFlow`, `nonlinearWaveExVF_lieDeriv_pdeMap`,
  `nonlinearWaveExVF_lieDeriv_bdyMapA`, `nonlinearWaveExVF_lieDeriv_bdyMapB`,
  `nonlinearWaveExVF_lieDeriv_outputMap`, `nonlinearWaveExVF_bundleFlow_eq`.
- `nonlinearWaveExSol`, `nonlinearWaveExSol_isPDESolution`, `flowSection_nonlinearWaveExSol`,
  `nonlinearWaveExSol_shifted_family`, `nonlinearWaveExSys_not_observableOn`.
- `nonlinearWaveExSys_unique_of_same_initial_input`, `nonlinearWaveExStateSet`,
  `nonlinearWaveExSys_isWellPosedOn`, `nonlinearWaveExSys_not_observableOn_witness`.

## Source correspondence

- Kolar, Rams, and Schöberl (`arXiv:1804.01717v1`, MTNS 2018), Section IV-A
  (nonlinearly damped wave equation example).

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

private lemma isMIntegralCurve_opens_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Opens E} {V : (q : U) → TangentSpace 𝓘(ℝ, E) q}
    {δ : ℝ → U} (hδ : ∀ s : ℝ, HasDerivAt (fun τ ↦ (δ τ : E)) (V (δ s)) s) :
    IsMIntegralCurve δ V := by
  rw [isMIntegralCurve_iff_isMIntegralCurveOn]
  intro s _
  have hval := hδ s
  have hcont : ContinuousWithinAt δ Set.univ s :=
    (U.isOpen.isOpenEmbedding_subtypeVal.isEmbedding.isInducing.continuousWithinAt_iff).mpr
      hval.continuousAt.continuousWithinAt
  have hfd : HasFDerivWithinAt ((extChartAt 𝓘(ℝ, E) (δ s)) ∘ δ ∘ (extChartAt 𝓘(ℝ, ℝ) s).symm)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V (δ s)))
      ((extChartAt 𝓘(ℝ, ℝ) s).symm ⁻¹' Set.univ ∩ Set.range (𝓘(ℝ, ℝ)))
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
    have huzz : (j2Section γ S p).uzz = 0 := by rw [j2Section_uzz, huz0]; exact partialZ_const 0 S p
    have huzt : (j2Section γ S p).uzt = 0 := by rw [j2Section_uzt, huz0]; exact partialT_const 0 S p
    dsimp only
    rw [hxt, hxz, hxzz, huz, huzz, huzt, bundleSection_def]
    exact ⟨hpde p.1 hp.1 p.2 hp.2, rfl, rfl, rfl⟩
  · rw [j1SectionAt_xz, partialZ_zIndep hS ⟨zero_mem_closedSpatialDom, ht⟩ (hφ_deriv t ht)]
    exact hg t ht
  · rw [j1SectionAt_xz, partialZ_zIndep hS ⟨one_mem_closedSpatialDom, ht⟩ (hφ_deriv t ht)]
    exact hh t ht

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

/-! ### 2. Nonlinearly damped wave equation system and symmetry group -/

section NonlinearWaveSystem

/-- Nonlinearly damped wave equation system (Section IV-A):
`∂_t x¹ = x²`, `∂_t x² = ∂_z² x¹ - (x²)³ + u`, Neumann BCs `∂_z x¹(0, t) = ∂_z x¹(1, t) = 0`,
and output `y = x²(0, t)` at `z₀ = 0`. -/
def nonlinearWaveExSys : NonlinearOutputPDESystem 2 1 1 where
  Edom := ⊤
  f := fun ⟨(_, _, x, u), _, xzz⟩ ↦ ![x 1, xzz 0 - (x 1) ^ 3 + u]
  g := fun ⟨_, _, xz⟩ ↦ ![xz 0]
  h := fun ⟨_, _, xz⟩ ↦ ![xz 0]
  z₀ := 0
  hz₀ := zero_mem_closedSpatialDom
  c := fun ⟨_, x, _⟩ ↦ x 1

theorem nonlinearWaveExSys_Edom : nonlinearWaveExSys.Edom = ⊤ := by rfl
theorem nonlinearWaveExSys_f (w : BundleCoord 2 × (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    nonlinearWaveExSys.f w = ![w.1.x 1, w.2.2 0 - (w.1.x 1) ^ 3 + w.1.u] := by rfl
theorem nonlinearWaveExSys_g (w : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    nonlinearWaveExSys.g w = ![w.2.2 0] := by rfl
theorem nonlinearWaveExSys_h (w : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    nonlinearWaveExSys.h w = ![w.2.2 0] := by rfl
theorem nonlinearWaveExSys_z₀ : nonlinearWaveExSys.z₀ = 0 := by rfl
theorem nonlinearWaveExSys_c (w : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    nonlinearWaveExSys.c w = w.2.1 1 := by rfl

private lemma contDiff_waveF : ContDiff ℝ ∞ nonlinearWaveExSys.f := by
  have hf : nonlinearWaveExSys.f = fun w ↦
      ![w.1.x 1, w.2.2 0 - (w.1.x 1) ^ 3 + w.1.u] := funext nonlinearWaveExSys_f
  rw [hf]
  refine contDiff_pair ?_ ?_
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp
      (BundleCoord.contDiff_x.comp contDiff_fst)
  · exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp
        (contDiff_snd.comp contDiff_snd)).sub
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp
        (BundleCoord.contDiff_x.comp contDiff_fst)).pow 3)).add
      (BundleCoord.contDiff_u.comp contDiff_fst)

/-- The nonlinearly damped wave equation system is `C^∞`. -/
theorem nonlinearWaveExSys_isSmooth : nonlinearWaveExSys.IsSmooth := by
  rw [NonlinearOutputPDESystem.isSmooth_iff, NonlinearPDESystem.isSmooth_iff]
  refine ⟨⟨fun _ ↦ contDiff_waveF.contDiffAt, fun _ ↦ ?_, fun _ ↦ ?_⟩, fun _ ↦ ?_⟩
  · have hg : ContDiff ℝ ∞ nonlinearWaveExSys.g := contDiff_single
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp
        (contDiff_snd.comp contDiff_snd))
    exact hg.contDiffAt
  · have hh : ContDiff ℝ ∞ nonlinearWaveExSys.h := contDiff_single
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp
        (contDiff_snd.comp contDiff_snd))
    exact hh.contDiffAt
  · have hc : ContDiff ℝ ∞ nonlinearWaveExSys.c :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp
        (contDiff_fst.comp contDiff_snd)
    exact hc.contDiffAt

private def waveBdyCLM : BdyJetCoord 2 →L[ℝ] (Fin 1 → ℝ) where
  toFun r := ![r.xz 0]
  map_add' r₁ r₂ := by ext i; fin_cases i; simp [BdyJetCoord.xz_def]
  map_smul' c r := by ext i; fin_cases i; simp [BdyJetCoord.xz_def]
  cont := (contDiff_single
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp
      BdyJetCoord.contDiff_xz)).continuous

private lemma waveBdyMap_isRegularValue (z : ℝ) :
    TauCeti.IsRegularValue 𝓘(ℝ, BdyJetCoord 2) 𝓘(ℝ, Fin 1 → ℝ)
      (fun q : bdySpaceAt nonlinearWaveExSys.Edom z ↦ waveBdyCLM q.1) 0 := by
  rw [TauCeti.isRegularValue_iff]
  intro q _
  rw [TauCeti.isRegularPoint_iff_surjective_mvfderiv]
  intro a
  let w : BdyJetCoord 2 := (0, 0, 0, ![a 0, 0], 0, 0, 0)
  refine ⟨w, ?_⟩
  have hmv := TauCeti.mvfderiv_comp_apply_of_differentiableAt
    (waveBdyCLM.differentiableAt (x := q.1))
    (contMDiff_subtype_val.mdifferentiableAt one_ne_zero) w
  have hsub := TauCeti.Manifold.mvfderiv_subtype_val_apply (𝕜 := ℝ)
    (U := bdySpaceAt nonlinearWaveExSys.Edom z) (x := q) (v := w)
  rw [hsub, waveBdyCLM.hasFDerivAt.fderiv] at hmv
  change (mvfderiv 𝓘(ℝ, BdyJetCoord 2) (waveBdyCLM ∘ Subtype.val) q) w = a
  rw [hmv]
  ext i; fin_cases i
  simp [waveBdyCLM, BdyJetCoord.xz_def, w]

/-- Maximal-rank boundary conditions for `nonlinearWaveExSys`. -/
theorem nonlinearWaveExSys_isRegularBC : nonlinearWaveExSys.IsRegularBC := by
  rw [NonlinearPDESystem.isRegularBC_iff]
  refine ⟨?_, ?_⟩
  · convert waveBdyMap_isRegularValue 0 using 1
    funext q; rw [NonlinearPDESystem.bdyMapA_def, nonlinearWaveExSys_g]; rfl
  · convert waveBdyMap_isRegularValue 1 using 1
    funext q; rw [NonlinearPDESystem.bdyMapB_def, nonlinearWaveExSys_h]; rfl

/-- Symmetry generator `v = ∂_{x¹}` (Section IV-A). -/
def nonlinearWaveExVF : VerticalVF 2 where
  vx := fun _ ↦ ![1, 0]
  vu := fun _ ↦ 0

theorem nonlinearWaveExVF_vx (p : BundleCoord 2) :
    nonlinearWaveExVF.vx p = ![1, 0] := by rfl
theorem nonlinearWaveExVF_vu (p : BundleCoord 2) :
    nonlinearWaveExVF.vu p = 0 := by rfl

theorem nonlinearWaveExVF_contDiffOn_vx :
    ContDiffOn ℝ ∞ nonlinearWaveExVF.vx nonlinearWaveExSys.Edom := by
  have hvx : nonlinearWaveExVF.vx = fun _ ↦ (![1, 0] : Fin 2 → ℝ) :=
    funext nonlinearWaveExVF_vx
  rw [hvx]; exact contDiffOn_const

theorem nonlinearWaveExVF_contDiffOn_vu :
    ContDiffOn ℝ ∞ nonlinearWaveExVF.vu nonlinearWaveExSys.Edom := by
  have hvu : nonlinearWaveExVF.vu = fun _ ↦ (0 : ℝ) := funext nonlinearWaveExVF_vu
  rw [hvu]; exact contDiffOn_const

theorem nonlinearWaveExVF_vu_eq_zero :
    ∀ y ∈ nonlinearWaveExSys.Edom, nonlinearWaveExVF.vu y = 0 :=
  fun y _ ↦ nonlinearWaveExVF_vu y

theorem nonlinearWaveExVF_deriv_u_vx_at_zero :
    ∀ p ∈ nonlinearWaveExSys.Edom, p.t = 0 →
      deriv (fun u' ↦ nonlinearWaveExVF.vx (p.z, 0, p.x, u')) p.u = 0 := fun p _ _ ↦ by
  simp only [nonlinearWaveExVF_vx, deriv_const']

theorem nonlinearWaveExVF_vx_ne_zero (p : BundleCoord 2) : nonlinearWaveExVF.vx p ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp only [nonlinearWaveExVF_vx, Matrix.cons_val_zero, Pi.zero_apply] at h0
  exact one_ne_zero h0

private def wavePdeCoord (r : Jet2Coord 2) : (Fin 2 → ℝ) × ℝ × ℝ × ℝ :=
  (r.1.xt - nonlinearWaveExSys.f (r.1.1, r.1.xz, r.xzz), r.1.uz, r.uzz, r.uzt)

private lemma contDiff_wavePdeCoord : ContDiff ℝ ∞ wavePdeCoord := by
  have harg : ContDiff ℝ ∞ (fun r : Jet2Coord 2 ↦ (r.1.1, r.1.xz, r.xzz)) :=
    Jet2Coord.contDiff_base.prodMk
      ((Jet1Coord.contDiff_xz.comp Jet2Coord.contDiff_jet1).prodMk Jet2Coord.contDiff_xzz)
  exact ((Jet1Coord.contDiff_xt.comp Jet2Coord.contDiff_jet1).sub
    (contDiff_waveF.comp harg)).prodMk
    ((Jet1Coord.contDiff_uz.comp Jet2Coord.contDiff_jet1).prodMk
      (Jet2Coord.contDiff_uzz.prodMk Jet2Coord.contDiff_uzt))

private lemma prolong2Vec_waveVF (q : Jet2Coord 2) :
    prolong2Vec nonlinearWaveExVF q =
      (((0, 0, ![1, 0], 0), 0, 0, 0, 0), 0, 0, 0, 0, 0, 0) := by
  rw [prolong2Vec_def, prolong1Vec_def, VerticalVF.bundleVec_def]
  have hvx : nonlinearWaveExVF.vx = fun _ ↦ (![1, 0] : Fin 2 → ℝ) :=
    funext nonlinearWaveExVF_vx
  have hvu : nonlinearWaveExVF.vu = fun _ ↦ (0 : ℝ) := funext nonlinearWaveExVF_vu
  have hdzx : totalDerivZBase nonlinearWaveExVF.vx = fun _ ↦ (0 : Fin 2 → ℝ) :=
    funext fun q₁ ↦ by rw [hvx]; exact totalDerivZBase_const ![1, 0] q₁
  have hdtx : totalDerivTBase nonlinearWaveExVF.vx = fun _ ↦ (0 : Fin 2 → ℝ) :=
    funext fun q₁ ↦ by rw [hvx]; exact totalDerivTBase_const ![1, 0] q₁
  have hdzu : totalDerivZBase nonlinearWaveExVF.vu = fun _ ↦ (0 : ℝ) :=
    funext fun q₁ ↦ by rw [hvu]; exact totalDerivZBase_const 0 q₁
  have hdtu : totalDerivTBase nonlinearWaveExVF.vu = fun _ ↦ (0 : ℝ) :=
    funext fun q₁ ↦ by rw [hvu]; exact totalDerivTBase_const 0 q₁
  rw [hdzx, hdtx, hdzu, hdtu, hvx, hvu]
  simp only [totalDerivZ_const, totalDerivT_const]

private lemma prolong1BdyVec_waveVF (z : ℝ) (q : BdyJetCoord 2) :
    prolong1BdyVec nonlinearWaveExVF z q = (0, ![1, 0], 0, 0, 0, 0, 0) := by
  rw [prolong1BdyVec_def]
  have hvx : nonlinearWaveExVF.vx = fun _ ↦ (![1, 0] : Fin 2 → ℝ) :=
    funext nonlinearWaveExVF_vx
  have hvu : nonlinearWaveExVF.vu = fun _ ↦ (0 : ℝ) := funext nonlinearWaveExVF_vu
  rw [hvx, hvu]
  simp only [totalDerivZBase_const, totalDerivTBase_const]

/-- Global vanishing of `L_{j²(v)} Φ_PDE` on `J²(E)` (Section IV-A). -/
theorem nonlinearWaveExVF_lieDeriv_pdeMap (q : jet2Space nonlinearWaveExSys.Edom) :
    lieDerivJ2 nonlinearWaveExSys.Edom nonlinearWaveExVF nonlinearWaveExSys.pdeMap q = 0 := by
  have hmap : nonlinearWaveExSys.pdeMap = fun r : jet2Space nonlinearWaveExSys.Edom ↦
      wavePdeCoord r.1 := by
    funext r; rw [NonlinearPDESystem.pdeMap_def]; rfl
  rw [hmap, lieDerivJ2_eq_fderiv (contDiff_wavePdeCoord.differentiable (by simp) q.1)]
  refine fderiv_apply_eq_of_hasDerivAt (contDiff_wavePdeCoord.differentiable (by simp) q.1) ?_
  have hconst : (fun s : ℝ ↦ wavePdeCoord (q.1 + s • prolong2Vec nonlinearWaveExVF q.1)) =
      fun _ ↦ wavePdeCoord q.1 := by
    funext s
    rw [prolong2Vec_waveVF]
    have hx : (q.1 + s • (((0, 0, ![1, 0], 0), 0, 0, 0, 0), 0, 0, 0, 0, 0, 0)).1.1.x 1 =
        q.1.1.1.x 1 := by simp [BundleCoord.x_def]
    have hu : (q.1 + s • (((0, 0, ![1, 0], 0), 0, 0, 0, 0), 0, 0, 0, 0, 0, 0)).1.1.u =
        q.1.1.1.u := by simp [BundleCoord.u_def]
    have hxt : (q.1 + s • (((0, 0, ![1, 0], 0), 0, 0, 0, 0), 0, 0, 0, 0, 0, 0)).1.xt =
        q.1.1.xt := by simp [Jet1Coord.xt_def]
    have hxzz : (q.1 + s • (((0, 0, ![1, 0], 0), 0, 0, 0, 0), 0, 0, 0, 0, 0, 0)).xzz =
        q.1.xzz := by simp [Jet2Coord.xzz_def]
    have huz : (q.1 + s • (((0, 0, ![1, 0], 0), 0, 0, 0, 0), 0, 0, 0, 0, 0, 0)).1.uz =
        q.1.1.uz := by simp [Jet1Coord.uz_def]
    have huzz : (q.1 + s • (((0, 0, ![1, 0], 0), 0, 0, 0, 0), 0, 0, 0, 0, 0, 0)).uzz =
        q.1.uzz := by simp [Jet2Coord.uzz_def]
    have huzt : (q.1 + s • (((0, 0, ![1, 0], 0), 0, 0, 0, 0), 0, 0, 0, 0, 0, 0)).uzt =
        q.1.uzt := by simp [Jet2Coord.uzt_def]
    dsimp only [wavePdeCoord]
    rw [nonlinearWaveExSys_f, nonlinearWaveExSys_f, hx, hu, hxt, hxzz, huz, huzz, huzt]
  rw [hconst]
  exact hasDerivAt_const 0 (wavePdeCoord q.1)

/-- Global vanishing of `L_{j¹(v)|_{z=0}} g` on `B_A` (Section IV-A). -/
theorem nonlinearWaveExVF_lieDeriv_bdyMapA (q : bdySpaceAt nonlinearWaveExSys.Edom 0) :
    lieDerivBdy nonlinearWaveExSys.Edom nonlinearWaveExVF 0 nonlinearWaveExSys.bdyMapA q = 0 := by
  have hmap : nonlinearWaveExSys.bdyMapA = fun r : bdySpaceAt nonlinearWaveExSys.Edom 0 ↦
      waveBdyCLM r.1 := by
    funext r; rw [NonlinearPDESystem.bdyMapA_def, nonlinearWaveExSys_g]; rfl
  rw [hmap, lieDerivBdy_eq_fderiv (waveBdyCLM.differentiableAt (x := q.1)),
    waveBdyCLM.hasFDerivAt.fderiv, prolong1BdyVec_waveVF]
  ext i; fin_cases i
  simp [waveBdyCLM, BdyJetCoord.xz_def]

/-- Global vanishing of `L_{j¹(v)|_{z=1}} h` on `B_B` (Section IV-A). -/
theorem nonlinearWaveExVF_lieDeriv_bdyMapB (q : bdySpaceAt nonlinearWaveExSys.Edom 1) :
    lieDerivBdy nonlinearWaveExSys.Edom nonlinearWaveExVF 1 nonlinearWaveExSys.bdyMapB q = 0 := by
  have hmap : nonlinearWaveExSys.bdyMapB = fun r : bdySpaceAt nonlinearWaveExSys.Edom 1 ↦
      waveBdyCLM r.1 := by
    funext r; rw [NonlinearPDESystem.bdyMapB_def, nonlinearWaveExSys_h]; rfl
  rw [hmap, lieDerivBdy_eq_fderiv (waveBdyCLM.differentiableAt (x := q.1)),
    waveBdyCLM.hasFDerivAt.fderiv, prolong1BdyVec_waveVF]
  ext i; fin_cases i
  simp [waveBdyCLM, BdyJetCoord.xz_def]

private def waveOutputCLM : BdyJetCoord 2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
    ((ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) _).comp (ContinuousLinearMap.snd ℝ ℝ _))

/-- Global vanishing of `L_{j¹(v)|_{z=0}} c` (Section IV-A). -/
theorem nonlinearWaveExVF_lieDeriv_outputMap
    (q : bdySpaceAt nonlinearWaveExSys.Edom nonlinearWaveExSys.z₀) :
    lieDerivBdy nonlinearWaveExSys.Edom nonlinearWaveExVF nonlinearWaveExSys.z₀
      nonlinearWaveExSys.outputMap q = 0 := by
  have hmap : nonlinearWaveExSys.outputMap =
      fun r : bdySpaceAt nonlinearWaveExSys.Edom nonlinearWaveExSys.z₀ ↦ waveOutputCLM r.1 := by
    funext r; rw [NonlinearOutputPDESystem.outputMap_def, nonlinearWaveExSys_c]; rfl
  rw [hmap, lieDerivBdy_eq_fderiv (waveOutputCLM.differentiableAt (x := q.1)),
    waveOutputCLM.hasFDerivAt.fderiv, prolong1BdyVec_waveVF]
  simp [waveOutputCLM]

/-- Explicit global 1-parameter symmetry group flow
`Φ_ε(z, t, x¹, x², u) = (z, t, x¹ + ε, x², u)` (Section IV-A). -/
def nonlinearWaveExFlow (ε : ℝ) (p : BundleCoord 2) : BundleCoord 2 :=
  (p.z, p.t, ![p.x 0 + ε, p.x 1], p.u)

theorem nonlinearWaveExFlow_def (ε : ℝ) (p : BundleCoord 2) :
    nonlinearWaveExFlow ε p = (p.z, p.t, ![p.x 0 + ε, p.x 1], p.u) := by rfl

private lemma nonlinearWaveExVF_integralCurve_props (p : (⊤ : Opens (BundleCoord 2))) :
    let γ : ℝ → (⊤ : Opens (BundleCoord 2)) := fun s ↦ ⟨nonlinearWaveExFlow s p.1, trivial⟩
    γ 0 = p ∧ IsMIntegralCurve γ (nonlinearWaveExVF.toBundleVF ⊤) := by
  intro γ
  refine ⟨?_, isMIntegralCurve_opens_of_hasDerivAt fun s ↦ ?_⟩
  · apply Subtype.ext
    dsimp only [γ]
    rw [nonlinearWaveExFlow_def]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    ext i; fin_cases i <;> simp [BundleCoord.x_def]
  · have hx : HasDerivAt (fun τ : ℝ ↦ (![p.1.x 0 + τ, p.1.x 1] : Fin 2 → ℝ))
        (![1, 0] : Fin 2 → ℝ) s := by
      rw [hasDerivAt_pi]
      intro i; fin_cases i
      · exact ((hasDerivAt_const s (p.1.x 0)).add (hasDerivAt_id s)).congr_deriv (by simp)
      · exact hasDerivAt_const s (p.1.x 1)
    have hderiv : HasDerivAt (fun τ : ℝ ↦ nonlinearWaveExFlow τ p.1)
        ((0, 0, ![1, 0], 0) : BundleCoord 2) s := by
      have hf : (fun τ : ℝ ↦ nonlinearWaveExFlow τ p.1) =
          fun τ ↦ (p.1.z, p.1.t, ![p.1.x 0 + τ, p.1.x 1], p.1.u) :=
        funext fun τ ↦ nonlinearWaveExFlow_def τ p.1
      rw [hf]
      exact (hasDerivAt_const s p.1.z).prodMk
        ((hasDerivAt_const s p.1.t).prodMk (hx.prodMk (hasDerivAt_const s p.1.u)))
    rw [VerticalVF.toBundleVF_apply, VerticalVF.bundleVec_def, nonlinearWaveExVF_vx,
      nonlinearWaveExVF_vu]
    exact hderiv

/-- `nonlinearWaveExVF` generates a globally defined flow on `Edom = ⊤`. -/
theorem nonlinearWaveExVF_mem_flowDomain (ε : ℝ) (p : (⊤ : Opens (BundleCoord 2))) :
    (ε, p) ∈ TauCeti.flowDomain (nonlinearWaveExVF.toBundleVF ⊤) := by
  obtain ⟨h0, hcurve⟩ := nonlinearWaveExVF_integralCurve_props p
  have huniv := hcurve.maximalIntegralCurveInterval_eq_univ h0
  exact TauCeti.mem_flowDomain.mpr (by rw [huniv]; trivial)

/-- Exact formula for `bundleFlow` of `nonlinearWaveExVF`. -/
theorem nonlinearWaveExVF_bundleFlow_eq (ε : ℝ) (p : (⊤ : Opens (BundleCoord 2))) :
    (bundleFlow ⊤ nonlinearWaveExVF ε p).1 = nonlinearWaveExFlow ε p.1 := by
  obtain ⟨h0, hcurve⟩ := nonlinearWaveExVF_integralCurve_props p
  have hvx : ContDiffOn ℝ ∞ nonlinearWaveExVF.vx (⊤ : Opens (BundleCoord 2)) := by
    rw [← nonlinearWaveExSys_Edom]; exact nonlinearWaveExVF_contDiffOn_vx
  have hvu : ContDiffOn ℝ ∞ nonlinearWaveExVF.vu (⊤ : Opens (BundleCoord 2)) := by
    rw [← nonlinearWaveExSys_Edom]; exact nonlinearWaveExVF_contDiffOn_vu
  have hcmd : ContMDiff 𝓘(ℝ, BundleCoord 2) 𝓘(ℝ, BundleCoord 2).tangent 1
      (fun y : (⊤ : Opens (BundleCoord 2)) ↦ (⟨y, nonlinearWaveExVF.toBundleVF ⊤ y⟩ :
        TangentBundle 𝓘(ℝ, BundleCoord 2) _)) :=
    (cmdiff_toBundleVF hvx hvu).of_le (by simp)
  have hflow := TauCeti.flowOf_eq_of_isMIntegralCurve hcmd hcurve ε
  rw [show (⟨nonlinearWaveExFlow 0 p.1, trivial⟩ : (⊤ : Opens (BundleCoord 2))) = p from h0,
    ← bundleFlow_def] at hflow
  exact congrArg Subtype.val hflow

/-- Explicit smooth reference solution `(z, t) ↦ (![t, 1], 1)` (Section IV-A). -/
def nonlinearWaveExSol : ℝ × ℝ → (Fin 2 → ℝ) × ℝ :=
  fun (_, t) ↦ (![t, 1], 1)

theorem nonlinearWaveExSol_def (p : ℝ × ℝ) :
    nonlinearWaveExSol p = (![p.2, 1], 1) := by rfl

/-- `nonlinearWaveExSol` is a smooth PDE + BC solution of `nonlinearWaveExSys` on `[0, 1] × T`
for any `UniqueDiffOn ℝ T`. -/
theorem nonlinearWaveExSol_isPDESolution {T : Set ℝ} (hT : UniqueDiffOn ℝ T) :
    nonlinearWaveExSys.IsPDESolution T nonlinearWaveExSol := by
  let φ : ℝ → Fin 2 → ℝ := fun t ↦ ![t, 1]
  let φ' : ℝ → Fin 2 → ℝ := fun _ ↦ ![1, 0]
  have hφ_cd : ContDiffOn ℝ ∞ φ T := (contDiff_pair contDiff_id contDiff_const).contDiffOn
  have hφ_deriv : ∀ t ∈ T, HasDerivAt φ (φ' t) t := fun t _ ↦ by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · exact hasDerivAt_id t
    · exact hasDerivAt_const t 1
  have hpde : ∀ z ∈ spatialDom, ∀ t ∈ T,
      φ' t = nonlinearWaveExSys.f ((z, t, φ t, 1), 0, 0) := fun _ _ t _ ↦ by
    rw [nonlinearWaveExSys_f]
    ext i; fin_cases i <;> simp [φ, φ', BundleCoord.x_def, BundleCoord.u_def]
  have hg : ∀ t ∈ T, nonlinearWaveExSys.g (t, φ t, 0) = 0 := fun t _ ↦ by
    rw [nonlinearWaveExSys_g]; ext i; fin_cases i; simp
  have hh : ∀ t ∈ T, nonlinearWaveExSys.h (t, φ t, 0) = 0 := fun t _ ↦ by
    rw [nonlinearWaveExSys_h]; ext i; fin_cases i; simp
  have hsol := isPDESolution_of_zIndep nonlinearWaveExSys.toNonlinearPDESystem hT hφ_cd hφ_deriv
    (fun _ _ _ _ ↦ by rw [nonlinearWaveExSys_Edom]; trivial) hpde hg hh
  have heq : (fun (_, t) ↦ (φ t, (1 : ℝ))) = nonlinearWaveExSol := by
    funext p; rw [nonlinearWaveExSol_def]
  rwa [heq] at hsol

/-- Transformed solution `Φ_ε ∘ γ` (Section IV-A):
`(z, t) ↦ (![t + ε, 1], 1)`. -/
theorem flowSection_nonlinearWaveExSol (ε : ℝ) (p : ℝ × ℝ) :
    flowSection ⊤ nonlinearWaveExVF ε nonlinearWaveExSol p = (![p.2 + ε, 1], 1) := by
  rw [flowSection_apply_mem (h := trivial), nonlinearWaveExVF_bundleFlow_eq,
    nonlinearWaveExFlow_def]
  simp only [bundleSection_x, bundleSection_u, nonlinearWaveExSol_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rfl

/-- Applying Theorem 2 (`exists_indistinguishable_flowFamily_of_lieDeriv_complete`) to
`nonlinearWaveExSol` produces the shifted family `![t + ε, 1]` of smooth solutions with identical
input `1`, identical output `1`, and pairwise distinct initial states `![ε, 1]` on `[0, 1]`. -/
theorem nonlinearWaveExSol_shifted_family {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    (h0T : (0 : ℝ) ∈ T) :
    (∀ ε : ℝ, nonlinearWaveExSys.IsPDESolution T
      (flowSection ⊤ nonlinearWaveExVF ε nonlinearWaveExSol)) ∧
    (∀ ε : ℝ, ∀ p ∈ closedSpatialDom ×ˢ T,
      (flowSection ⊤ nonlinearWaveExVF ε nonlinearWaveExSol p).2 = 1) ∧
    (∀ ε : ℝ, ∀ t ∈ T,
      nonlinearWaveExSys.outputTraj T
        (flowSection ⊤ nonlinearWaveExVF ε nonlinearWaveExSol) t = 1) ∧
    (∀ ε₁ ε₂ : ℝ, ε₁ ≠ ε₂ →
      ¬ Set.EqOn
        (fun z ↦ (flowSection ⊤ nonlinearWaveExVF ε₁ nonlinearWaveExSol (z, 0)).1)
        (fun z ↦ (flowSection ⊤ nonlinearWaveExVF ε₂ nonlinearWaveExSol (z, 0)).1)
        closedSpatialDom) := by
  obtain ⟨_, _, hsol, hsnd, hout, _, _⟩ :=
    nonlinearWaveExSys.exists_indistinguishable_flowFamily_of_lieDeriv_complete
      nonlinearWaveExSys_isSmooth nonlinearWaveExSys_isRegularBC hT h0T
      (by rw [nonlinearWaveExSys_Edom]; exact hasPreconnectedInitialInputSlices_top)
      nonlinearWaveExVF_contDiffOn_vx nonlinearWaveExVF_contDiffOn_vu
      (by rw [nonlinearWaveExSys_Edom]; exact nonlinearWaveExVF_mem_flowDomain)
      nonlinearWaveExVF_vu_eq_zero nonlinearWaveExVF_deriv_u_vx_at_zero
      (fun q _ ↦ nonlinearWaveExVF_lieDeriv_pdeMap q)
      (fun q _ ↦ nonlinearWaveExVF_lieDeriv_bdyMapA q)
      (fun q _ ↦ nonlinearWaveExVF_lieDeriv_bdyMapB q)
      nonlinearWaveExVF_lieDeriv_outputMap
      (nonlinearWaveExSol_isPDESolution hT) zero_mem_closedSpatialDom
      (nonlinearWaveExVF_vx_ne_zero _)
  rw [nonlinearWaveExSys_Edom] at hsol hsnd hout
  refine ⟨hsol, fun ε p hp ↦ ?_, fun ε t ht ↦ ?_, fun ε₁ ε₂ hne heq ↦ ?_⟩
  · exact (hsnd ε p hp).trans (congrArg Prod.snd (nonlinearWaveExSol_def p))
  · have h1 := hout ε t ht
    have h2 : nonlinearWaveExSys.outputTraj T nonlinearWaveExSol t = 1 := by
      rw [NonlinearOutputPDESystem.outputTraj_def, nonlinearWaveExSys_c,
        nonlinearWaveExSys_z₀, nonlinearWaveExSol_def]
      simp
    exact h1.trans h2
  · have h0 := congrFun (heq zero_mem_closedSpatialDom) 0
    dsimp only at h0
    rw [flowSection_nonlinearWaveExSol, flowSection_nonlinearWaveExSol] at h0
    simp only [Matrix.cons_val_zero, zero_add] at h0
    exact hne h0

/-- Non-observability of `nonlinearWaveExSys` on any well-posed `(T, U, X₀)` admitting an initial
state `x₀ ∈ X₀` whose forward symmetry shifts stay in `X₀`. -/
theorem nonlinearWaveExSys_not_observableOn {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    (h0T : (0 : ℝ) ∈ T) {U : Set (ℝ → ℝ)} (hU_ne : U.Nonempty)
    {X₀ : Set (ℝ → (Fin 2 → ℝ))} (hwp : nonlinearWaveExSys.IsWellPosedOn T U X₀)
    {x₀ : ℝ → (Fin 2 → ℝ)} (hx₀ : x₀ ∈ X₀)
    (hX₀_inv : ∀ ε : ℝ, 0 ≤ ε → ∀ γ : ℝ × ℝ → (Fin 2 → ℝ) × ℝ,
      nonlinearWaveExSys.IsPDESolution T γ → (∀ z ∈ closedSpatialDom, (γ (z, 0)).1 = x₀ z) →
      (fun z ↦ (flowSection nonlinearWaveExSys.Edom nonlinearWaveExVF ε γ (z, 0)).1) ∈ X₀) :
    ¬ nonlinearWaveExSys.IsObservableOn T U X₀ :=
  nonlinearWaveExSys.not_observableOn_of_lieDeriv
    nonlinearWaveExSys_isSmooth nonlinearWaveExSys_isRegularBC hT h0T hU_ne hwp
    (by rw [nonlinearWaveExSys_Edom]; exact hasPreconnectedInitialInputSlices_top)
    nonlinearWaveExVF_contDiffOn_vx nonlinearWaveExVF_contDiffOn_vu
    (fun ε _ p ↦ nonlinearWaveExVF_mem_flowDomain ε p)
    nonlinearWaveExVF_vu_eq_zero nonlinearWaveExVF_deriv_u_vx_at_zero
    (fun q _ ↦ nonlinearWaveExVF_lieDeriv_pdeMap q)
    (fun q _ ↦ nonlinearWaveExVF_lieDeriv_bdyMapA q)
    (fun q _ ↦ nonlinearWaveExVF_lieDeriv_bdyMapB q)
    nonlinearWaveExVF_lieDeriv_outputMap
    hx₀ hX₀_inv (z_star := 0) (u_star := 0) zero_mem_closedSpatialDom
    (by rw [nonlinearWaveExSys_Edom]; trivial) (nonlinearWaveExVF_vx_ne_zero _)

end NonlinearWaveSystem

/-! ### 3. Energy uniqueness, concrete well-posedness, and unconditional non-observability -/

section NonlinearWaveWellPosedness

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

/-- Energy uniqueness for `nonlinearWaveExSys`: any two smooth solutions sharing the same
initial condition on `[0, 1]` and input on `[0, 1] × T` coincide everywhere on `[0, 1] × T`,
via decay of `E(t) = (1/2) ∫₀¹ ((∂_z(x₂¹ - x₁¹))² + (x₂² - x₁²)²) dz`. -/
theorem nonlinearWaveExSys_unique_of_same_initial_input {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    (hTcl : closure (interior T) = T) (h0T : (0 : ℝ) ∈ T)
    (hT_nn : ∀ t ∈ T, 0 ≤ t) (hIcc : ∀ t ∈ T, Set.Icc 0 t ⊆ T)
    {γ₁ γ₂ : ℝ × ℝ → (Fin 2 → ℝ) × ℝ}
    (h₁ : nonlinearWaveExSys.IsPDESolution T γ₁)
    (h₂ : nonlinearWaveExSys.IsPDESolution T γ₂)
    (hinit : ∀ z ∈ closedSpatialDom, (γ₁ (z, 0)).1 = (γ₂ (z, 0)).1)
    (hu : ∀ p ∈ closedSpatialDom ×ˢ T, (γ₁ p).2 = (γ₂ p).2) :
    ∀ p ∈ closedSpatialDom ×ˢ T, γ₁ p = γ₂ p := by
  let S := closedSpatialDom ×ˢ T
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_closedSpatial_prod hT
  have hsm := (NonlinearOutputPDESystem.isSmooth_iff _).mp nonlinearWaveExSys_isSmooth
  have h₁_def := (NonlinearPDESystem.isPDESolution_def _ T γ₁).mp h₁
  have h₂_def := (NonlinearPDESystem.isPDESolution_def _ T γ₂).mp h₂
  have h₁_pde := (NonlinearPDESystem.isPDEOnlySolution_def _ T γ₁).mp h₁_def.1
  have h₂_pde := (NonlinearPDESystem.isPDEOnlySolution_def _ T γ₂).mp h₂_def.1
  have h₁_bc := (NonlinearPDESystem.satisfiesBoundaryConds_def _ T γ₁).mp h₁_def.2
  have h₂_bc := (NonlinearPDESystem.satisfiesBoundaryConds_def _ T γ₂).mp h₂_def.2
  let x₁ : ℝ × ℝ → Fin 2 → ℝ := fun q ↦ (γ₁ q).1
  let x₂ : ℝ × ℝ → Fin 2 → ℝ := fun q ↦ (γ₂ q).1
  have hx₁_cd : ContDiffOn ℝ ∞ x₁ S := contDiff_fst.comp_contDiffOn h₁_pde.1
  have hx₂_cd : ContDiffOn ℝ ∞ x₂ S := contDiff_fst.comp_contDiffOn h₂_pde.1
  let w₁ : ℝ × ℝ → ℝ := fun q ↦ x₂ q 0 - x₁ q 0
  let w₂ : ℝ × ℝ → ℝ := fun q ↦ x₂ q 1 - x₁ q 1
  have hw₁_cd : ContDiffOn ℝ ∞ w₁ S :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp_contDiffOn
      hx₂_cd).sub
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp_contDiffOn
      hx₁_cd)
  have hw₂_cd : ContDiffOn ℝ ∞ w₂ S :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp_contDiffOn
      hx₂_cd).sub
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp_contDiffOn
      hx₁_cd)
  let wz₁ : ℝ × ℝ → ℝ := partialZ w₁ S
  let wzz₁ : ℝ × ℝ → ℝ := partialZ wz₁ S
  let wz₂ : ℝ × ℝ → ℝ := partialZ w₂ S
  let wt₁ : ℝ × ℝ → ℝ := partialT w₁ S
  let wt₂ : ℝ × ℝ → ℝ := partialT w₂ S
  let wzt₁ : ℝ × ℝ → ℝ := partialT wz₁ S
  have hwz₁_cd : ContDiffOn ℝ ∞ wz₁ S := contDiffOn_partialZ hw₁_cd hS (by simp)
  have hwzz₁_cd : ContDiffOn ℝ ∞ wzz₁ S := contDiffOn_partialZ hwz₁_cd hS (by simp)
  have hwz₂_cd : ContDiffOn ℝ ∞ wz₂ S := contDiffOn_partialZ hw₂_cd hS (by simp)
  have hwt₁_cd : ContDiffOn ℝ ∞ wt₁ S := contDiffOn_partialT hw₁_cd hS (by simp)
  have hwt₂_cd : ContDiffOn ℝ ∞ wt₂ S := contDiffOn_partialT hw₂_cd hS (by simp)
  have hwzt₁_cd : ContDiffOn ℝ ∞ wzt₁ S := contDiffOn_partialT hwz₁_cd hS (by simp)
  have hwz₁_eq : ∀ p ∈ S, wz₁ p = partialZ x₂ S p 0 - partialZ x₁ S p 0 :=
    fun _ hp ↦ partialZ_proj_diff hS hx₁_cd hx₂_cd 0 hp
  have hwzz₁_eq : ∀ p ∈ S,
      wzz₁ p = partialZ (partialZ x₂ S) S p 0 - partialZ (partialZ x₁ S) S p 0 := by
    intro p hp
    have hcon := partialZ_congr (Filter.eventuallyEq_of_mem self_mem_nhdsWithin hwz₁_eq) hp
    have hpdiff := partialZ_proj_diff hS (contDiffOn_partialZ hx₁_cd hS (m := ∞) (by simp))
      (contDiffOn_partialZ hx₂_cd hS (m := ∞) (by simp)) 0 hp
    exact hcon.trans hpdiff
  have hwt₁_eq : ∀ p ∈ S, wt₁ p = w₂ p := by
    intro p hp
    have hp1 := (h₁_def.1.pde_at_closedSpatial _ hsm.1 hT hTcl hp).1
    have hp2 := (h₂_def.1.pde_at_closedSpatial _ hsm.1 hT hTcl hp).1
    have ht1 := congrFun hp1 0
    have ht2 := congrFun hp2 0
    simp only [bundleSection_def, BundleCoord.x_def, nonlinearWaveExSys_f, Matrix.cons_val_zero]
      at ht1 ht2
    change partialT x₁ S p 0 = _ at ht1
    change partialT x₂ S p 0 = _ at ht2
    dsimp only [wt₁]
    rw [partialT_proj_diff hS hx₁_cd hx₂_cd 0 hp, ht2, ht1]
  have hwt₂_eq : ∀ p ∈ S, wt₂ p = wzz₁ p - (x₂ p 1 ^ 3 - x₁ p 1 ^ 3) := by
    intro p hp
    have hp1 := (h₁_def.1.pde_at_closedSpatial _ hsm.1 hT hTcl hp).1
    have hp2 := (h₂_def.1.pde_at_closedSpatial _ hsm.1 hT hTcl hp).1
    have ht1 := congrFun hp1 1
    have ht2 := congrFun hp2 1
    simp only [j2Section_xzz, bundleSection_def, nonlinearWaveExSys_f,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, BundleCoord.x_def, BundleCoord.u_def]
      at ht1 ht2
    change partialT x₁ S p 1 = _ at ht1
    change partialT x₂ S p 1 = _ at ht2
    dsimp only [wt₂]
    rw [partialT_proj_diff hS hx₁_cd hx₂_cd 1 hp, ht2, ht1, hwzz₁_eq p hp, hu p hp]; ring
  have hwzt₁_eq : ∀ p ∈ S, wzt₁ p = wz₂ p := fun p hp ↦ by
    have hschw := partialT_partialZ_closedSpatial_prod (hw₁_cd.of_le (by simp)) hT hTcl hp
    exact hschw.trans (partialZ_congr (Filter.eventuallyEq_of_mem self_mem_nhdsWithin hwt₁_eq) hp)
  have hwz₁_bdy0 : ∀ t ∈ T, wz₁ (0, t) = 0 := fun t ht ↦ by
    have hb1 := congrFun (h₁_bc.1 t ht) 0
    have hb2 := congrFun (h₂_bc.1 t ht) 0
    simp only [nonlinearWaveExSys_g, j1SectionAt_xz, Matrix.cons_val_zero,
      Pi.zero_apply] at hb1 hb2
    rw [hwz₁_eq (0, t) ⟨zero_mem_closedSpatialDom, ht⟩, hb2, hb1, sub_zero]
  have hwz₁_bdy1 : ∀ t ∈ T, wz₁ (1, t) = 0 := fun t ht ↦ by
    have hb1 := congrFun (h₁_bc.2 t ht) 0
    have hb2 := congrFun (h₂_bc.2 t ht) 0
    simp only [nonlinearWaveExSys_h, j1SectionAt_xz, Matrix.cons_val_zero,
      Pi.zero_apply] at hb1 hb2
    rw [hwz₁_eq (1, t) ⟨one_mem_closedSpatialDom, ht⟩, hb2, hb1, sub_zero]
  have hw₂_zero : ∀ p ∈ S, w₂ p = 0 := by
    intro p hp
    rcases p with ⟨z₀, t₀⟩
    have ht₀_nn : 0 ≤ t₀ := hT_nn t₀ hp.2
    let E : ℝ → ℝ := fun t ↦
      (1 / 2 : ℝ) * (∫ z in (0 : ℝ)..1, wz₁ (z, t) ^ 2) +
      (1 / 2 : ℝ) * (∫ z in (0 : ℝ)..1, w₂ (z, t) ^ 2)
    let E' : ℝ → ℝ := fun t ↦
      -∫ z in (0 : ℝ)..1, w₂ (z, t) * (x₂ (z, t) 1 ^ 3 - x₁ (z, t) 1 ^ 3)
    have hE_deriv : ∀ t ∈ Set.Icc 0 t₀, HasDerivWithinAt E (E' t) (Set.Icc 0 t₀) t := by
      intro t ht
      have htT : t ∈ T := hIcc t₀ hp.2 ht
      have hsub : closedSpatialDom ×ˢ Set.Icc 0 t₀ ⊆ S :=
        Set.prod_mono Subset.rfl (hIcc t₀ hp.2)
      have h1 := intervalIntegral.hasDerivWithinAt_half_integral_sq
        (w := fun z τ ↦ wz₁ (z, τ)) (wt := fun z τ ↦ wzt₁ (z, τ)) (s := fun _ ↦ (1 : ℝ))
        (hwz₁_cd.continuousOn.mono hsub) (hwzt₁_cd.continuousOn.mono hsub)
        (fun z hz τ hτ ↦ (hasDerivWithinAt_sliceT_of_contDiffOn hz (hIcc t₀ hp.2 hτ)
          (hwz₁_cd.of_le (by simp))).mono (hIcc t₀ hp.2))
        zero_mem_closedSpatialDom ht (Eventually.of_forall fun _ ↦ one_mem_closedSpatialDom)
        (hasDerivWithinAt_const t (Set.Icc 0 t₀) (1 : ℝ))
      have h2 := intervalIntegral.hasDerivWithinAt_half_integral_sq
        (w := fun z τ ↦ w₂ (z, τ)) (wt := fun z τ ↦ wt₂ (z, τ)) (s := fun _ ↦ (1 : ℝ))
        (hw₂_cd.continuousOn.mono hsub) (hwt₂_cd.continuousOn.mono hsub)
        (fun z hz τ hτ ↦ (hasDerivWithinAt_sliceT_of_contDiffOn hz (hIcc t₀ hp.2 hτ)
          (hw₂_cd.of_le (by simp))).mono (hIcc t₀ hp.2))
        zero_mem_closedSpatialDom ht (Eventually.of_forall fun _ ↦ one_mem_closedSpatialDom)
        (hasDerivWithinAt_const t (Set.Icc 0 t₀) (1 : ℝ))
      have hcont_z : ∀ {F : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ F S →
          ContinuousOn (fun z ↦ F (z, t)) closedSpatialDom := fun hF ↦
        hF.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          fun z hz ↦ ⟨hz, htT⟩
      have hint_ibp := intervalIntegral.integral_deriv_mul_deriv_time_eq_of_nonneg zero_le_one
        (hcont_z hwz₁_cd) (hcont_z hw₂_cd)
        (fun z hz ↦ hasDerivAt_sliceZ_of_contDiffOn htT hz (hwz₁_cd.of_le (by simp)))
        (fun z hz ↦ hasDerivAt_sliceZ_of_contDiffOn htT hz (hw₂_cd.of_le (by simp)))
        ((hcont_z hwzz₁_cd).intervalIntegrable_of_Icc zero_le_one)
        ((hcont_z hwz₂_cd).intervalIntegrable_of_Icc zero_le_one)
      rw [hwz₁_bdy1 t htT, hwz₁_bdy0 t htT, zero_mul, zero_mul, sub_self, zero_sub] at hint_ibp
      have hrew₁ : ∫ z in (0 : ℝ)..1, wz₁ (z, t) * wzt₁ (z, t) =
          ∫ z in (0 : ℝ)..1, wz₁ (z, t) * wz₂ (z, t) :=
        intervalIntegral.integral_congr fun z hz ↦ by
          rw [Set.uIcc_of_le zero_le_one] at hz
          rw [hwzt₁_eq (z, t) ⟨hz, htT⟩]
      have hrew₂ : ∫ z in (0 : ℝ)..1, w₂ (z, t) * wt₂ (z, t) =
          ∫ z in (0 : ℝ)..1, (w₂ (z, t) * wzz₁ (z, t) -
            w₂ (z, t) * (x₂ (z, t) 1 ^ 3 - x₁ (z, t) 1 ^ 3)) :=
        intervalIntegral.integral_congr fun z hz ↦ by
          rw [Set.uIcc_of_le zero_le_one] at hz
          rw [hwt₂_eq (z, t) ⟨hz, htT⟩, mul_sub]
      have hint_a : IntervalIntegrable (fun z ↦ w₂ (z, t) * wzz₁ (z, t))
          MeasureTheory.volume 0 1 :=
        ((hcont_z hw₂_cd).mul (hcont_z hwzz₁_cd)).intervalIntegrable_of_Icc zero_le_one
      have hint_b : IntervalIntegrable
          (fun z ↦ w₂ (z, t) * (x₂ (z, t) 1 ^ 3 - x₁ (z, t) 1 ^ 3))
          MeasureTheory.volume 0 1 :=
        ((hcont_z hw₂_cd).mul (((hcont_z ((ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp_contDiffOn hx₂_cd)).pow 3).sub
          ((hcont_z ((ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp_contDiffOn hx₁_cd)).pow 3)))
          |>.intervalIntegrable_of_Icc zero_le_one
      have hcomm : ∫ z in (0 : ℝ)..1, w₂ (z, t) * wzz₁ (z, t) =
          ∫ z in (0 : ℝ)..1, wzz₁ (z, t) * w₂ (z, t) := by simp only [mul_comm]
      have hsum : (1 / 2 : ℝ) * wz₁ (1, t) ^ 2 * 0 +
            (∫ z in (0 : ℝ)..1, wz₁ (z, t) * wzt₁ (z, t)) +
          ((1 / 2 : ℝ) * w₂ (1, t) ^ 2 * 0 +
            (∫ z in (0 : ℝ)..1, w₂ (z, t) * wt₂ (z, t))) = E' t := by
        simp only [mul_zero, zero_add]
        rw [hrew₁, hint_ibp, hrew₂, intervalIntegral.integral_sub hint_a hint_b, hcomm]
        dsimp only [E']; ring
      exact (h1.add h2).congr_deriv hsum
    have hE'_nonpos : ∀ t ∈ Set.Icc 0 t₀, E' t ≤ 0 := fun t _ ↦ by
      dsimp only [E']; rw [neg_nonpos]
      refine intervalIntegral.integral_nonneg zero_le_one fun z _ ↦ ?_
      have hfac : w₂ (z, t) * (x₂ (z, t) 1 ^ 3 - x₁ (z, t) 1 ^ 3) =
          (x₂ (z, t) 1 - x₁ (z, t) 1) ^ 2 *
            ((x₂ (z, t) 1 + x₁ (z, t) 1 / 2) ^ 2 + 3 / 4 * x₁ (z, t) 1 ^ 2) := by
        dsimp only [w₂]; ring
      rw [hfac]; positivity
    have hle := le_at_zero_of_hasDerivWithinAt_nonpos ht₀_nn hE_deriv hE'_nonpos
    have hw₁_at0 : ∀ z ∈ closedSpatialDom, w₁ (z, 0) = 0 := fun z hz ↦ by
      dsimp only [w₁, x₂, x₁]; rw [hinit z hz, sub_self]
    have hw₂_at0 : ∀ z ∈ closedSpatialDom, w₂ (z, 0) = 0 := fun z hz ↦ by
      dsimp only [w₂, x₂, x₁]; rw [hinit z hz, sub_self]
    have hwz₁_at0_int : ∀ z ∈ spatialDom, wz₁ (z, 0) = 0 := fun z hz ↦ by
      have hd := hasDerivAt_sliceZ_of_contDiffOn h0T hz (hw₁_cd.of_le (by simp))
      have hev : (fun z' ↦ w₁ (z', 0)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
        Filter.mem_of_superset (isOpen_spatialDom.mem_nhds hz) fun z' hz' ↦
          hw₁_at0 z' (spatialDom_subset_closedSpatialDom hz')
      exact hd.unique ((hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hev)
    have hwz₁_at0 : ∀ z ∈ closedSpatialDom, wz₁ (z, 0) = 0 := fun z hz ↦ by
      have hcont : ContinuousOn (fun z' ↦ wz₁ (z', 0)) closedSpatialDom :=
        hwz₁_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          fun z' hz' ↦ ⟨hz', h0T⟩
      have hzcl : z ∈ closure spatialDom := by rwa [closure_spatialDom]
      have : NeBot (𝓝[spatialDom] z) := mem_closure_iff_nhdsWithin_neBot.mp hzcl
      exact tendsto_nhds_unique
        ((hcont z hz).mono_left (nhdsWithin_mono z spatialDom_subset_closedSpatialDom))
        (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono
          fun z' hz' ↦ (hwz₁_at0_int z' hz').symm))
    have hE0 : E 0 = 0 := by
      have h1 : ∫ z in (0 : ℝ)..1, wz₁ (z, 0) ^ 2 = ∫ _ in (0 : ℝ)..1, (0 : ℝ) :=
        intervalIntegral.integral_congr fun z hz ↦ by
          rw [Set.uIcc_of_le zero_le_one] at hz; rw [hwz₁_at0 z hz, zero_pow two_ne_zero]
      have h2 : ∫ z in (0 : ℝ)..1, w₂ (z, 0) ^ 2 = ∫ _ in (0 : ℝ)..1, (0 : ℝ) :=
        intervalIntegral.integral_congr fun z hz ↦ by
          rw [Set.uIcc_of_le zero_le_one] at hz; rw [hw₂_at0 z hz, zero_pow two_ne_zero]
      simp only [E, h1, h2, intervalIntegral.integral_zero, mul_zero, add_zero]
    rw [hE0] at hle
    have hint₁_nn : 0 ≤ ∫ z in (0 : ℝ)..1, wz₁ (z, t₀) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    have hint₂_nn : 0 ≤ ∫ z in (0 : ℝ)..1, w₂ (z, t₀) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    have hint₂_zero : ∫ z in (0 : ℝ)..1, w₂ (z, t₀) ^ 2 = 0 := by
      dsimp only [E] at hle; linarith
    exact eqOn_zero_of_intervalIntegral_sq_eq_zero
      (hw₂_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun z hz ↦ ⟨hz, hp.2⟩) hint₂_zero z₀ hp.1
  have hw₁_zero : ∀ p ∈ S, w₁ p = 0 := fun ⟨z₀, t₀⟩ hp ↦ by
    have hcont : ContinuousOn (fun τ ↦ w₁ (z₀, τ)) (Set.Icc 0 t₀) :=
      hw₁_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun τ hτ ↦ ⟨hp.1, hIcc t₀ hp.2 hτ⟩
    have hderiv : ∀ τ ∈ Set.Ioo 0 t₀, HasDerivAt (fun s ↦ w₁ (z₀, s)) 0 τ := fun τ hτ ↦ by
      have hd := (hasDerivWithinAt_sliceT_of_contDiffOn hp.1
        (hIcc t₀ hp.2 (Set.Ioo_subset_Icc_self hτ)) (hw₁_cd.of_le (by simp))).mono
        (hIcc t₀ hp.2)
      have hd0 := (hd.hasDerivAt (Icc_mem_nhds hτ.1 hτ.2))
      change HasDerivAt (fun s ↦ w₁ (z₀, s)) (wt₁ (z₀, τ)) τ at hd0
      rwa [hwt₁_eq (z₀, τ) ⟨hp.1, hIcc t₀ hp.2 (Set.Ioo_subset_Icc_self hτ)⟩,
        hw₂_zero (z₀, τ) ⟨hp.1, hIcc t₀ hp.2 (Set.Ioo_subset_Icc_self hτ)⟩] at hd0
    have heq0 := eq_at_zero_of_hasDerivWithinAt_zero (hT_nn t₀ hp.2) hcont hderiv
    dsimp only [w₁, x₂, x₁] at heq0 ⊢; rw [heq0, hinit z₀ hp.1, sub_self]
  intro p hp
  refine Prod.ext (funext fun i ↦ ?_) (hu p hp)
  fin_cases i
  · exact (sub_eq_zero.mp (hw₁_zero p hp)).symm
  · exact (sub_eq_zero.mp (hw₂_zero p hp)).symm

/-- Admissible state set of constant-velocity shifted initial profiles
`x₀(z) = ![ε, 1]` on `[0, 1]`. -/
def nonlinearWaveExStateSet : Set (ℝ → Fin 2 → ℝ) :=
  {x | ∃ ε : ℝ, Set.EqOn x (fun _ ↦ ![ε, 1]) closedSpatialDom}

theorem nonlinearWaveExStateSet_mem_of_eqOn {x : ℝ → Fin 2 → ℝ} (ε : ℝ)
    (hx : Set.EqOn x (fun _ ↦ ![ε, 1]) closedSpatialDom) : x ∈ nonlinearWaveExStateSet :=
  ⟨ε, hx⟩

/-- Concrete well-posedness (`IsWellPosedOn`) of `nonlinearWaveExSys` on `(T, {1},
nonlinearWaveExStateSet)` for any interval-type `T` (in particular `finiteTimeDom τ` and
`nonnegTimeDom`). -/
theorem nonlinearWaveExSys_isWellPosedOn {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    (hTcl : closure (interior T) = T) (h0T : (0 : ℝ) ∈ T)
    (hT_nn : ∀ t ∈ T, 0 ≤ t) (hIcc : ∀ t ∈ T, Set.Icc 0 t ⊆ T) :
    nonlinearWaveExSys.IsWellPosedOn T {fun _ ↦ (1 : ℝ)} nonlinearWaveExStateSet := by
  rw [NonlinearOutputPDESystem.isWellPosedOn_def]
  rintro x₀ ⟨ε, hε⟩ u hu
  obtain rfl := Set.mem_singleton_iff.mp hu
  let γ : ℝ × ℝ → (Fin 2 → ℝ) × ℝ := fun p ↦ (![p.2 + ε, 1], 1)
  have hγ_sol : nonlinearWaveExSys.IsPDESolution T γ := by
    let φ : ℝ → Fin 2 → ℝ := fun t ↦ ![t + ε, 1]
    let φ' : ℝ → Fin 2 → ℝ := fun _ ↦ ![1, 0]
    have hφ_cd : ContDiffOn ℝ ∞ φ T :=
      (contDiff_pair (contDiff_id.add contDiff_const) contDiff_const).contDiffOn
    have hφ_deriv : ∀ t ∈ T, HasDerivAt φ (φ' t) t := fun t _ ↦ by
      dsimp only [φ, φ']; rw [hasDerivAt_pi]; intro i; fin_cases i
      · exact ((hasDerivAt_id t).add (hasDerivAt_const t ε)).congr_deriv (by simp)
      · exact hasDerivAt_const t 1
    have hpde : ∀ z ∈ spatialDom, ∀ t ∈ T,
        φ' t = nonlinearWaveExSys.f ((z, t, φ t, 1), 0, 0) := fun _ _ t _ ↦ by
      rw [nonlinearWaveExSys_f]
      ext i; fin_cases i <;> simp [φ, φ', BundleCoord.x_def, BundleCoord.u_def]
    exact isPDESolution_of_zIndep nonlinearWaveExSys.toNonlinearPDESystem hT hφ_cd hφ_deriv
      (fun _ _ _ _ ↦ by rw [nonlinearWaveExSys_Edom]; trivial) hpde
      (fun _ _ ↦ by rw [nonlinearWaveExSys_g]; ext i; fin_cases i; simp)
      (fun _ _ ↦ by rw [nonlinearWaveExSys_h]; ext i; fin_cases i; simp)
  have hγ_init : nonlinearWaveExSys.HasInitialAndInput T γ x₀ (fun _ ↦ 1) :=
    (NonlinearOutputPDESystem.hasInitialAndInput_iff _ _ _ _ _).mpr
      ⟨fun z hz ↦ by dsimp only [γ]; rw [zero_add]; exact (hε hz).symm, fun _ _ _ _ ↦ rfl⟩
  refine ⟨⟨γ, hγ_sol, hγ_init⟩, fun γ₁ γ₂ hs₁ hi₁ hs₂ hi₂ p hp ↦ ?_⟩
  rw [NonlinearOutputPDESystem.hasInitialAndInput_iff] at hi₁ hi₂
  exact nonlinearWaveExSys_unique_of_same_initial_input hT hTcl h0T hT_nn hIcc hs₁ hs₂
    (fun z hz ↦ (hi₁.1 z hz).trans (hi₂.1 z hz).symm)
    (fun q hq ↦ (hi₁.2 q.1 hq.1 q.2 hq.2).trans (hi₂.2 q.1 hq.1 q.2 hq.2).symm) p hp

/-- **Unconditional non-observability witness** for `nonlinearWaveExSys` on `(T, {1},
nonlinearWaveExStateSet)` via Theorem 2 (`nonlinearWaveExSys_not_observableOn`), requiring zero
unproved well-posedness assumptions (instantiated for `T = nonnegTimeDom` and `T = finiteTimeDom τ`
below). -/
theorem nonlinearWaveExSys_not_observableOn_witness {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    (hTcl : closure (interior T) = T) (h0T : (0 : ℝ) ∈ T)
    (hT_nn : ∀ t ∈ T, 0 ≤ t) (hIcc : ∀ t ∈ T, Set.Icc 0 t ⊆ T) :
    ¬ nonlinearWaveExSys.IsObservableOn T {fun _ ↦ (1 : ℝ)} nonlinearWaveExStateSet := by
  have hwp := nonlinearWaveExSys_isWellPosedOn hT hTcl h0T hT_nn hIcc
  refine nonlinearWaveExSys_not_observableOn hT h0T (Set.singleton_nonempty _) hwp
    (x₀ := fun _ ↦ ![0, 1]) ⟨0, fun _ _ ↦ rfl⟩ fun ε _ γ _ hinit ↦ ⟨ε, fun z hz ↦ ?_⟩
  dsimp only
  rw [nonlinearWaveExSys_Edom, flowSection_apply_mem (h := trivial),
    nonlinearWaveExVF_bundleFlow_eq, nonlinearWaveExFlow_def]
  simp only [bundleSection_x, hinit z hz, Matrix.cons_val_zero, zero_add, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rfl

theorem nonlinearWaveExSys_not_observableOn_nonnegTimeDom :
    ¬ nonlinearWaveExSys.IsObservableOn nonnegTimeDom {fun _ ↦ (1 : ℝ)}
      nonlinearWaveExStateSet :=
  nonlinearWaveExSys_not_observableOn_witness uniqueDiffOn_nonnegTimeDom
    closure_interior_nonnegTimeDom zero_mem_nonnegTimeDom (fun _ ht ↦ ht) fun _ _ _ hτ ↦ hτ.1

theorem nonlinearWaveExSys_not_observableOn_finiteTimeDom {τ : ℝ} (hτ : 0 < τ) :
    ¬ nonlinearWaveExSys.IsObservableOn (finiteTimeDom τ) {fun _ ↦ (1 : ℝ)}
      nonlinearWaveExStateSet :=
  nonlinearWaveExSys_not_observableOn_witness (uniqueDiffOn_finiteTimeDom hτ)
    (closure_interior_finiteTimeDom hτ) (zero_mem_finiteTimeDom hτ.le) (fun _ ht ↦ ht.1)
    fun _ ht _ hs ↦ ⟨hs.1, hs.2.trans ht.2⟩

end NonlinearWaveWellPosedness

end Papers.arxiv_1804_01717
