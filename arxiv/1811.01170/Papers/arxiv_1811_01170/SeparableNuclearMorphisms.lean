module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anar Dosi, "Separable morphisms of operator
   Hilbert systems, Pietsch factorizations and entanglement breaking maps", arXiv:1811.01170,
   https://arxiv.org/abs/1811.01170. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1811_01170.ContinuousMapsToHilbert
public import Papers.arxiv_1811_01170.MeasuredStateSpace

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Ordered
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.VectorMeasure.Decomposition.Jordan

/-!
# Separable and Nuclear Morphisms; Maximal Supports in `L²` (Sections 4.4–4.5)

Formalization of Section 4.4 (`IsSeparableContinuousMap`, automatic `M(C(X))_+ → max c` positivity,
`IsNuclearMorphism`, Lemma `\label{lemNSO1}`, Corollary at line 3307, unconditional automatic
maximality `IsHSupportOn.isMaximalHSupportOn`, Theorem `\label{propSepNuc1}`, and the Remark at
lines 3482–3489) and the first part of Section 4.5 (`IsMaximalHSupportInL2` and Proposition
`\label{tCRT1}`) of Anar Dosi, *Separable morphisms of operator Hilbert systems, Pietsch
factorizations and entanglement breaking maps* (`arXiv:1811.01170v1`). Theorem `\label{tCRT23}`,
Theorem `\label{thMX1}`, the `ℓ²` trigonometric Example, and Corollary `\label{corCHe2}` continue
in `Papers.«arxiv-1811.01170».MaximalSupportSeparability`.
-/

@[expose] public section

namespace Papers.arxiv_1811_01170

open MeasureTheory Set Filter
open scoped ComplexOrder ENNReal NNReal InnerProductSpace lp Matrix MatrixOrder Topology
open scoped Papers.arxiv_1811_01170

noncomputable section

/-! ### 1. Rank-One Maps, Positive Radon Charges, and `L¹`-Density Charges -/

section RadonChargeHelpers
variable {X H : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

/-- Rank-one operator `p ⊙ q : C(X, ℂ) →L[ℂ] H` sending `v` to `⟨v, q⟩ • p` (lines 3184–3185). -/
def rankOneContinuousMap [NormedAddCommGroup H] [NormedSpace ℂ H]
    (p : H) (q : RadonCharge X) : C(X, ℂ) →L[ℂ] H := (toDualRadonEquiv q).smulRight p
theorem rankOneContinuousMap_def [NormedAddCommGroup H] [NormedSpace ℂ H] (p : H)
    (q : RadonCharge X) : rankOneContinuousMap p q = (toDualRadonEquiv q).smulRight p := rfl
@[simp] theorem rankOneContinuousMap_apply [NormedAddCommGroup H] [NormedSpace ℂ H]
    (p : H) (q : RadonCharge X) (v : C(X, ℂ)) :
    rankOneContinuousMap p q v = toDualRadonEquiv q v • p := rfl
theorem norm_rankOneContinuousMap [NormedAddCommGroup H] [NormedSpace ℂ H] (p : H)
    (q : RadonCharge X) : ‖rankOneContinuousMap p q‖ = ‖q‖ * ‖p‖ := by
  rw [rankOneContinuousMap_def, ContinuousLinearMap.norm_smulRight_apply,
    (toDualRadonEquiv (X := X)).norm_map]
theorem toDualRadonEquiv_hermitianToRadon_realToRCLike (σ : HermitianCharge X) (g : C(X, ℝ)) :
    toDualRadonEquiv (hermitianToRadon σ) (g.realToRCLike ℂ) =
      ((toDualHermitianEquiv σ g : ℝ) : ℂ) := by
  rw [toDualRadonEquiv_apply, toDualHermitianEquiv_apply,
    VectorMeasure.regularSubmodule.toDual_apply, VectorMeasure.regularSubmodule.toDual_apply,
    coe_hermitianToRadon]
  simpa [ContinuousMap.realToRCLike, RCLike.ofReal_real_eq_id] using
    (VectorMeasure.integral_ofReal_scalarMeasureOfReal (𝕜 := ℂ)
      (σ := (σ : SignedMeasure X)) (f := g))
theorem toDualRadonEquiv_hermitianToRadon_apply (σ : HermitianCharge X) (v : C(X, ℂ)) :
    toDualRadonEquiv (hermitianToRadon σ) v =
      (toDualHermitianEquiv σ ⟨fun t ↦ (v t).re, Complex.continuous_re.comp v.continuous⟩ : ℂ) +
      Complex.I * (toDualHermitianEquiv σ
        ⟨fun t ↦ (v t).im, Complex.continuous_im.comp v.continuous⟩ : ℂ) := by
  let vr : C(X, ℝ) := ⟨fun t ↦ (v t).re, Complex.continuous_re.comp v.continuous⟩
  let vi : C(X, ℝ) := ⟨fun t ↦ (v t).im, Complex.continuous_im.comp v.continuous⟩
  conv_lhs => rw [show v = vr.realToRCLike ℂ + Complex.I • vi.realToRCLike ℂ from
    ContinuousMap.ext fun t ↦ by
      simp [vr, vi, ContinuousMap.realToRCLike, mul_comm Complex.I, Complex.re_add_im]]
  rw [map_add, map_smul, smul_eq_mul, toDualRadonEquiv_hermitianToRadon_realToRCLike,
    toDualRadonEquiv_hermitianToRadon_realToRCLike]
theorem hermitianToRadon_mem_positiveRadonCharges_iff (σ : HermitianCharge X) :
    hermitianToRadon σ ∈ positiveRadonCharges X ↔ 0 ≤ (σ : SignedMeasure X) := by
  rw [mem_positiveRadonCharges_iff, hermitian_nonneg_iff_forall_nonneg_toDual]
  refine ⟨fun ⟨_, hpos⟩ g hg ↦ ?_, fun hpos ↦ ⟨radonStar_hermitianToRadon σ, fun v hv ↦ ?_⟩⟩
  · have h := hpos (g.realToRCLike ℂ) fun t ↦
      Complex.nonneg_iff.mpr ⟨hg t, by simp [ContinuousMap.realToRCLike]⟩
    rw [toDualRadonEquiv_hermitianToRadon_realToRCLike, Complex.nonneg_iff, Complex.ofReal_re,
      toDualHermitianEquiv_apply] at h; exact h.1
  · let vr : C(X, ℝ) := ⟨fun t ↦ (v t).re, Complex.continuous_re.comp v.continuous⟩
    rw [show v = vr.realToRCLike ℂ from ContinuousMap.ext fun t ↦
        Complex.ext rfl (Complex.nonneg_iff.mp (hv t)).2.symm,
      toDualRadonEquiv_hermitianToRadon_realToRCLike, Complex.nonneg_iff, Complex.ofReal_re,
      Complex.ofReal_im, toDualHermitianEquiv_apply]
    exact ⟨hpos vr fun t ↦ (Complex.nonneg_iff.mp (hv t)).1, rfl⟩
theorem exists_hermitian_of_mem_positiveRadonCharges {q : RadonCharge X}
    (hq : q ∈ positiveRadonCharges X) :
    ∃ σ : HermitianCharge X, 0 ≤ (σ : SignedMeasure X) ∧ hermitianToRadon σ = q := by
  obtain ⟨ν, _, _, rfl⟩ := exists_measure_of_mem_positiveRadonCharges hq
  exact ⟨measureToHermitian ν, measureToHermitian_nonneg ν, hermitianToRadon_measureToHermitian ν⟩
theorem toDualRadonEquiv_one_of_mem_positiveRadonCharges {q : RadonCharge X}
    (hq : q ∈ positiveRadonCharges X) : toDualRadonEquiv q (1 : C(X, ℂ)) = (‖q‖ : ℂ) := by
  obtain ⟨ν, _, _, rfl⟩ := exists_measure_of_mem_positiveRadonCharges hq
  have hnorm : ‖measureToRadon ν‖ = ν.real Set.univ := by
    rw [← hermitianToRadon_measureToHermitian, hermitianToRadon.norm_map]
    change (measureToHermitian ν : SignedMeasure X).variation.real Set.univ = ν.real Set.univ
    rw [coe_measureToHermitian, Measure.variation_toSignedMeasure]
  rw [toDualRadonEquiv_measureToRadon_apply, hnorm]; simp [RCLike.real_smul_eq_coe_mul]
theorem norm_eq_re_eval_one_of_mem_positiveRadonCharges {q : RadonCharge X}
    (hq : q ∈ positiveRadonCharges X) : ‖q‖ = (toDualRadonEquiv q (1 : C(X, ℂ))).re := by
  rw [toDualRadonEquiv_one_of_mem_positiveRadonCharges hq, Complex.ofReal_re]
theorem zero_mem_positiveRadonCharges : (0 : RadonCharge X) ∈ positiveRadonCharges X := by
  rw [mem_positiveRadonCharges_iff]; exact ⟨map_zero _, fun _ _ ↦ by simp⟩
omit [CompactSpace X] in
theorem absCharge_eq_of_nonneg {σ : HermitianCharge X} (hσ : 0 ≤ (σ : SignedMeasure X)) :
    absCharge σ = σ := by
  have hneg0 : negPartCharge σ = 0 := Subtype.ext <| le_antisymm
    ((show negPartCharge σ = posPartCharge (-σ) by
        ext s hs; simp [coe_negPartCharge, coe_posPartCharge,
          SignedMeasure.toJordanDecomposition_neg]) ▸
      posPartCharge_le_of_nonneg_of_le (τ := 0) (fun _ _ ↦ le_rfl) fun s hs ↦ by
        have h0 : (0 : ℝ) ≤ (σ : SignedMeasure X) s := hσ s hs
        change -((σ : SignedMeasure X) s) ≤ 0; linarith) (negPartCharge_nonneg σ)
  have hpos := posPartCharge_sub_negPartCharge σ; rw [hneg0, sub_zero] at hpos
  rw [← posPartCharge_add_negPartCharge σ, hpos, hneg0, add_zero]
omit [CompactSpace X] in
theorem norm_posPartCharge_add_norm_negPartCharge (σ : HermitianCharge X) :
    ‖posPartCharge σ‖ + ‖negPartCharge σ‖ = ‖σ‖ := by
  have habs : ∀ τ : HermitianCharge X, ‖τ‖ = (absCharge τ : SignedMeasure X) Set.univ := fun τ ↦ by
    change (τ : SignedMeasure X).variation.real Set.univ = _
    rw [coe_absCharge, Measure.toSignedMeasure_apply_measurable MeasurableSet.univ]
  rw [habs, habs, habs, absCharge_eq_of_nonneg (posPartCharge_nonneg σ),
    absCharge_eq_of_nonneg (negPartCharge_nonneg σ), ← posPartCharge_add_negPartCharge σ]; rfl
omit [CompactSpace X] in
private lemma mem_closedIdeal_of_abs_le {μ : Measure X} [IsFiniteMeasure μ] [μ.Regular]
    {σ τ : HermitianCharge X} (hτ : τ ∈ closedIdeal (measureToHermitian μ))
    (hle : (absCharge σ : SignedMeasure X) ≤ (absCharge τ : SignedMeasure X)) :
    σ ∈ closedIdeal (measureToHermitian μ) := by
  rw [mem_closedIdeal_iff_variation_ac] at hτ ⊢
  refine Measure.AbsolutelyContinuous.mk fun A hA hμA ↦ ?_
  have h1 := hle A hA
  rw [coe_absCharge, coe_absCharge, Measure.toSignedMeasure_apply_measurable hA,
    Measure.toSignedMeasure_apply_measurable hA, measureReal_def, measureReal_def, hτ hμA,
    ENNReal.toReal_zero] at h1
  exact ((ENNReal.toReal_eq_zero_iff _).mp (le_antisymm h1 ENNReal.toReal_nonneg)).resolve_right
    (measure_ne_top _ _)
theorem hermitianCharge_nonneg_of_hasSum {κ : Type*} {σ : κ → HermitianCharge X}
    {τ : HermitianCharge X} (hnn : ∀ i, 0 ≤ (σ i : SignedMeasure X)) (hhas : HasSum σ τ) :
    0 ≤ (τ : SignedMeasure X) := by
  rw [hermitian_nonneg_iff_forall_nonneg_toDual]; intro f hf
  let evalF : HermitianCharge X →L[ℝ] ℝ :=
    { toFun := fun s ↦ toDualHermitianEquiv s f
      map_add' := fun s₁ s₂ ↦ by rw [map_add, add_apply]
      map_smul' := fun r s ↦ by rw [map_smul, smul_apply]; rfl
      cont := (ContinuousLinearMap.apply ℝ ℝ f).continuous.comp
        (toDualHermitianEquiv (X := X)).continuous }
  have h2 := hhas.mapL evalF
  rw [← toDualHermitianEquiv_apply]; change 0 ≤ evalF τ; rw [← h2.tsum_eq]
  exact tsum_nonneg fun i ↦ by
    change 0 ≤ toDualHermitianEquiv (σ i) f; rw [toDualHermitianEquiv_apply]
    exact (hermitian_nonneg_iff_forall_nonneg_toDual _).mp (hnn i) f hf
theorem hasSum_eval_smul_unit [NormedAddCommGroup H] [NormedSpace ℂ H] {κ : Type*}
    {σ : κ → HermitianCharge X} {τ : HermitianCharge X} (hhas : HasSum σ τ) (v : C(X, ℂ))
    (e : H) : HasSum (fun i ↦ toDualRadonEquiv (hermitianToRadon (σ i)) v • e)
      (toDualRadonEquiv (hermitianToRadon τ) v • e) := by
  let evalE : HermitianCharge X →L[ℝ] H :=
    { toFun := fun s ↦ toDualRadonEquiv (hermitianToRadon s) v • e
      map_add' := fun s₁ s₂ ↦ by simp [map_add, add_smul]
      map_smul' := fun r s ↦ by
        simp only [RingHom.id_apply, map_smul]
        rw [← Complex.coe_smul (x := r), map_smul, smul_apply, smul_eq_mul, mul_smul,
          Complex.coe_smul]
      cont := ((ContinuousLinearMap.apply ℂ ℂ v).continuous.comp
        ((toDualRadonEquiv (X := X)).continuous.comp hermitianToRadon.continuous)).smul
        continuous_const }
  exact hhas.mapL evalE

/-- `L¹(X, μ; ℝ) →ₗᵢ[ℝ] ℳ(X)_h` sending `g ↦ g μ` into `I_μ(X)`, with exposed integral formula. -/
def withDensityHermitian (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular] :
    Lp ℝ 1 μ →ₗᵢ[ℝ] HermitianCharge X where
  toLinearMap :=
    { toFun g := ⟨μ.withDensityᵥ (g : X → ℝ), by
        rw [VectorMeasure.mem_regularSubmodule]
        exact (Measure.variation_withDensityᵥ_absolutelyContinuous μ (g : X → ℝ)).regular⟩
      map_add' g₁ g₂ := by
        ext s hs; change (μ.withDensityᵥ ⇑(g₁ + g₂ : Lp ℝ 1 μ)) s = _
        rw [WithDensityᵥEq.congr_ae (Lp.coeFn_add g₁ g₂),
          withDensityᵥ_add (L1.integrable_coeFn g₁) (L1.integrable_coeFn g₂), _root_.add_apply]; rfl
      map_smul' c g := by
        ext s hs; change (μ.withDensityᵥ ⇑(c • g : Lp ℝ 1 μ)) s = _
        rw [WithDensityᵥEq.congr_ae (Lp.coeFn_smul c g), withDensityᵥ_smul, _root_.smul_apply]
        rfl }
  norm_map' g := by
    have hg := L1.integrable_coeFn g
    change (μ.withDensityᵥ (g : X → ℝ)).variation.real Set.univ = ‖g‖
    rw [Measure.variation_withDensityᵥ hg, measureReal_def,
      MeasureTheory.withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      L1.norm_eq_integral_norm, ← ofReal_integral_norm_eq_lintegral_eNorm hg,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
omit [CompactSpace X] in
theorem coe_withDensityHermitian (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular] (g : Lp ℝ 1 μ) :
    ((withDensityHermitian μ g : HermitianCharge X) : SignedMeasure X) =
      μ.withDensityᵥ (g : X → ℝ) := rfl
omit [CompactSpace X] in
theorem withDensityHermitian_mem_closedIdeal (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular]
    (g : Lp ℝ 1 μ) : withDensityHermitian μ g ∈ closedIdeal (measureToHermitian μ) := by
  rw [mem_closedIdeal_iff_variation_ac, coe_withDensityHermitian]
  exact Measure.variation_withDensityᵥ_absolutelyContinuous μ (g : X → ℝ)
theorem toDualHermitianEquiv_withDensityHermitian (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular]
    (g : Lp ℝ 1 μ) (f : C(X, ℝ)) :
    toDualHermitianEquiv (withDensityHermitian μ g) f = ∫ t, f t * (g : X → ℝ) t ∂μ := by
  rw [toDualHermitianEquiv_apply, VectorMeasure.regularSubmodule.toDual_apply,
    coe_withDensityHermitian, VectorMeasure.integral_mul_withDensityᵥ (L1.integrable_coeFn g)]
theorem toDualRadonEquiv_hermitianToRadon_withDensityHermitian (μ : Measure X) [IsFiniteMeasure μ]
    [μ.Regular] (g : Lp ℝ 1 μ) (v : C(X, ℂ)) :
    toDualRadonEquiv (hermitianToRadon (withDensityHermitian μ g)) v =
      ∫ t, v t * ((g : X → ℝ) t : ℂ) ∂μ := by
  rw [toDualRadonEquiv_hermitianToRadon_apply, toDualHermitianEquiv_withDensityHermitian,
    toDualHermitianEquiv_withDensityHermitian]
  have hint : ∀ f : C(X, ℝ), Integrable (fun t ↦ ((f t * (g : X → ℝ) t : ℝ) : ℂ)) μ := fun f ↦
    Complex.ofRealCLM.integrable_comp ((L1.integrable_coeFn g).bdd_mul
      f.continuous.aestronglyMeasurable (ae_of_all _ fun t ↦ f.norm_coe_le_norm t))
  rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_const_mul,
    ← integral_add (hint ⟨fun t ↦ (v t).re, Complex.continuous_re.comp v.continuous⟩)
      ((hint ⟨fun t ↦ (v t).im, Complex.continuous_im.comp v.continuous⟩).const_mul Complex.I)]
  exact integral_congr_ae (ae_of_all _ fun t ↦ Complex.ext (by simp) (by simp))
theorem withDensityHermitian_nonneg_of_ae_nonneg {μ : Measure X} [IsFiniteMeasure μ] [μ.Regular]
    {g : Lp ℝ 1 μ} (hg : ∀ᵐ t ∂μ, 0 ≤ (g : X → ℝ) t) :
    0 ≤ (withDensityHermitian μ g : SignedMeasure X) := by
  rw [hermitian_nonneg_iff_forall_nonneg_toDual]; intro f hf
  rw [← toDualHermitianEquiv_apply, toDualHermitianEquiv_withDensityHermitian]
  exact integral_nonneg_of_ae (hg.mono fun t ht ↦ mul_nonneg (hf t) ht)
theorem exists_withDensityHermitian_eq_of_mem_closedIdeal {μ : Measure X} [IsFiniteMeasure μ]
    [μ.Regular] {σ : HermitianCharge X} (hσ : σ ∈ closedIdeal (measureToHermitian μ)) :
    ∃ g : Lp ℝ 1 μ, withDensityHermitian μ g = σ := by
  have hd := memLp_one_iff_integrable.mpr (SignedMeasure.integrable_rnDeriv (σ : SignedMeasure X) μ)
  refine ⟨hd.toLp _, Subtype.ext ?_⟩
  rw [coe_withDensityHermitian, WithDensityᵥEq.congr_ae hd.coeFn_toLp]
  exact SignedMeasure.withDensityᵥ_rnDeriv_eq_of_variation _ _
    ((mem_closedIdeal_iff_variation_ac μ σ).mp hσ)

/-- Positivity against all `0 ≤ g ∈ C(X, ℝ)` implies a.e.-nonnegativity for regular `μ`. -/
theorem ae_nonneg_of_forall_continuous_integral_mul_nonneg {μ : Measure X} [IsFiniteMeasure μ]
    [μ.Regular] {h : X → ℝ} (hh : Integrable h μ)
    (hpos : ∀ g : C(X, ℝ), 0 ≤ g → 0 ≤ ∫ t, g t * h t ∂μ) : ∀ᵐ t ∂μ, 0 ≤ h t := by
  let gLp : Lp ℝ 1 μ := (memLp_one_iff_integrable.mpr hh).toLp h
  have hnonneg : 0 ≤ (withDensityHermitian μ gLp : SignedMeasure X) := by
    rw [hermitian_nonneg_iff_forall_nonneg_toDual]; intro f hf
    rw [← toDualHermitianEquiv_apply, toDualHermitianEquiv_withDensityHermitian]
    refine (hpos f hf).trans_eq (integral_congr_ae <|
      (memLp_one_iff_integrable.mpr hh).coeFn_toLp.mono fun t ht ↦ by dsimp only [gLp]; rw [ht])
  let h' : X → ℝ := hh.aestronglyMeasurable.mk h
  have hh' : h =ᵐ[μ] h' := hh.aestronglyMeasurable.ae_eq_mk
  let A : Set X := {t | h' t < 0}
  have hA : MeasurableSet A :=
    measurableSet_lt hh.aestronglyMeasurable.stronglyMeasurable_mk.measurable measurable_const
  have hA_ge : 0 ≤ ∫ t in A, h' t ∂μ := by
    have h1 := hnonneg A hA
    rw [coe_withDensityHermitian,
      MeasureTheory.withDensityᵥ_apply (L1.integrable_coeFn gLp) hA] at h1
    exact h1.trans_eq (setIntegral_congr_ae hA <| ((memLp_one_iff_integrable.mpr hh).coeFn_toLp.and
      hh').mono fun t ⟨h1t, h2t⟩ _ ↦ by dsimp only [gLp]; rw [h1t, h2t])
  have hA_zero : ∀ᵐ t ∂(μ.restrict A), h' t = 0 := ((integral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_iff' hA).mpr (ae_of_all _ fun _ ht ↦ neg_nonneg.mpr ht.le))
    (hh.congr hh').integrableOn.neg).mp (by
      rw [integral_neg, le_antisymm (setIntegral_nonpos hA fun _ ht ↦ ht.le) hA_ge, neg_zero])
    ).mono fun _ ht ↦ neg_eq_zero.mp ht
  have hμA0 : μ A = 0 := by
    rw [← Measure.restrict_apply_self]
    have h0 : ∀ᵐ t ∂(μ.restrict A), t ∉ A :=
      (hA_zero.and ((ae_restrict_iff' hA).mpr (ae_of_all _ fun _ ht ↦ ht))).mono
        fun t ⟨h1, h2⟩ _ ↦ by change h' t < 0 at h2; linarith
    simpa only [Set.mem_ofPred_eq, not_not, Set.ofPred_mem_eq] using ae_iff.mp h0
  filter_upwards [compl_mem_ae_iff.mpr hμA0, hh'] with t ht hteq; rw [hteq]; exact not_lt.mp ht
end RadonChargeHelpers

/-! ### 2. Separable Morphisms and Automatic `M(C(X))_+ → max c` Positivity (Lines 3181–3199) -/

section SeparableMorphisms
variable {X H : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [StarAddMonoid H]

/-- A bounded linear map `T : C(X, ℂ) →L[ℂ] H` is a *separable morphism* into `(H, e)` if
`T v = lim_N ∑_{l < N} q_l(v) • p_l` for some `p_l ∈ hilbertCone e` and `q_l ∈ ℳ(X)_+`
(lines 3181–3187). -/
def IsSeparableContinuousMap (e : H) (T : C(X, ℂ) →L[ℂ] H) : Prop :=
  ∃ (p : ℕ → H) (q : ℕ → RadonCharge X), (∀ l, p l ∈ hilbertCone e) ∧
    (∀ l, q l ∈ positiveRadonCharges X) ∧ ∀ v : C(X, ℂ),
      Tendsto (fun N ↦ ∑ l ∈ Finset.range N, toDualRadonEquiv (q l) v • p l) atTop (𝓝 (T v))
theorem isSeparableContinuousMap_def (e : H) (T : C(X, ℂ) →L[ℂ] H) :
    IsSeparableContinuousMap e T = (∃ (p : ℕ → H) (q : ℕ → RadonCharge X),
      (∀ l, p l ∈ hilbertCone e) ∧ (∀ l, q l ∈ positiveRadonCharges X) ∧ ∀ v : C(X, ℂ),
        Tendsto (fun N ↦ ∑ l ∈ Finset.range N, toDualRadonEquiv (q l) v • p l)
          atTop (𝓝 (T v))) := rfl
@[simp] theorem isSeparableContinuousMap_iff {e : H} {T : C(X, ℂ) →L[ℂ] H} :
    IsSeparableContinuousMap e T ↔ ∃ (p : ℕ → H) (q : ℕ → RadonCharge X),
      (∀ l, p l ∈ hilbertCone e) ∧ (∀ l, q l ∈ positiveRadonCharges X) ∧ ∀ v : C(X, ℂ),
        Tendsto (fun N ↦ ∑ l ∈ Finset.range N, toDualRadonEquiv (q l) v • p l)
          atTop (𝓝 (T v)) := Iff.rfl

/-- Any countable unconditionally convergent sum `∑' i, q_i(v) • p_i = T v` with
`p_i ∈ hilbertCone e` and `q_i ∈ positiveRadonCharges X` defines a separable morphism. -/
theorem isSeparableContinuousMap_of_countable_hasSum {κ : Type*} [Countable κ]
    {e : H} {T : C(X, ℂ) →L[ℂ] H} {p : κ → H} {q : κ → RadonCharge X}
    (hp : ∀ i, p i ∈ hilbertCone e) (hq : ∀ i, q i ∈ positiveRadonCharges X)
    (hhas : ∀ v : C(X, ℂ), HasSum (fun i ↦ toDualRadonEquiv (q i) v • p i) (T v)) :
    IsSeparableContinuousMap e T := by
  classical
  obtain ⟨emb, hemb⟩ := Countable.exists_injective_nat κ
  refine ⟨Function.extend emb p 0, Function.extend emb q 0, fun n ↦ ?_, fun n ↦ ?_, fun v ↦ ?_⟩
  · by_cases hn : ∃ i, emb i = n
    · obtain ⟨i, rfl⟩ := hn; simpa [Function.Injective.extend_apply hemb] using hp i
    · rw [Function.extend_apply' _ _ _ hn]; exact ⟨star_zero H, by simp⟩
  · by_cases hn : ∃ i, emb i = n
    · obtain ⟨i, rfl⟩ := hn; simpa [Function.Injective.extend_apply hemb] using hq i
    · rw [Function.extend_apply' _ _ _ hn]; exact zero_mem_positiveRadonCharges
  · exact ((funext fun n ↦ by
        by_cases hn : ∃ i, emb i = n
        · obtain ⟨i, rfl⟩ := hn; simp [Function.Injective.extend_apply hemb]
        · simp [Function.extend_apply' _ _ _ hn]
      : (fun n ↦ toDualRadonEquiv (Function.extend emb q 0 n) v • Function.extend emb p 0 n) =
          Function.extend emb (fun i ↦ toDualRadonEquiv (q i) v • p i) 0) ▸
      (hasSum_extend_zero hemb).mpr (hhas v)).tendsto_sum_nat

/-- Pointwise convergence of a separable representation `∑ q_l(v) • p_l = T v` automatically
implies `∑' l, ‖p l‖ * ‖q l‖ ≤ √2 * (T 1, e) < ∞`, unconditional `HasSum` in `H`, and
operator-norm `HasSum` `∑' l, p_l ⊙ q_l = T`. -/
theorem IsSeparableContinuousMap.summable_norm_mul [CompleteSpace H] {e : H}
    {T : C(X, ℂ) →L[ℂ] H} {p : ℕ → H} {q : ℕ → RadonCharge X}
    (hp : ∀ l, p l ∈ hilbertCone e) (hq : ∀ l, q l ∈ positiveRadonCharges X)
    (hlim : ∀ v : C(X, ℂ),
      Tendsto (fun N ↦ ∑ l ∈ Finset.range N, toDualRadonEquiv (q l) v • p l) atTop (𝓝 (T v))) :
    Summable (fun l : ℕ ↦ ‖p l‖ * ‖q l‖) ∧
      (∑' l : ℕ, ‖p l‖ * ‖q l‖) ≤ Real.sqrt 2 * (⟪e, T 1⟫_ℂ).re ∧
    (∀ v : C(X, ℂ), HasSum (fun l : ℕ ↦ toDualRadonEquiv (q l) v • p l) (T v)) ∧
    HasSum (fun l : ℕ ↦ rankOneContinuousMap (p l) (q l)) T := by
  have hsum_re : HasSum (fun l ↦ ‖q l‖ * (⟪e, p l⟫_ℂ).re) (⟪e, T 1⟫_ℂ).re :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun l ↦ mul_nonneg (norm_nonneg _)
      (nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hp l).2)
        (Real.sqrt_pos.mpr zero_lt_two))) _).mpr <| by
      have hterm : ∀ N, (⟪e, ∑ l ∈ Finset.range N, toDualRadonEquiv (q l) 1 • p l⟫_ℂ).re =
          ∑ l ∈ Finset.range N, ‖q l‖ * (⟪e, p l⟫_ℂ).re := fun N ↦ by
        rw [inner_sum, Complex.re_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by
          rw [toDualRadonEquiv_one_of_mem_positiveRadonCharges (hq l), inner_smul_right,
            Complex.re_ofReal_mul]
      simp_rw [← hterm]
      exact (Complex.continuous_re.comp (continuous_const.inner continuous_id)).continuousAt.tendsto
        |>.comp (hlim 1)
  have hle_pt : ∀ l, ‖p l‖ * ‖q l‖ ≤ Real.sqrt 2 * (‖q l‖ * (⟪e, p l⟫_ℂ).re) := fun l ↦ by
    linarith [mul_le_mul_of_nonneg_right (hp l).2 (norm_nonneg (q l))]
  have hsumm_norm : Summable (fun l ↦ ‖p l‖ * ‖q l‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle_pt (hsum_re.summable.mul_left _)
  have hsumm_op : Summable (fun l ↦ rankOneContinuousMap (p l) (q l)) :=
    Summable.of_norm <| hsumm_norm.congr fun l ↦ by rw [norm_rankOneContinuousMap, mul_comm]
  have hT_eq : (∑' l, rankOneContinuousMap (p l) (q l)) = T := ContinuousLinearMap.ext fun v ↦
    tendsto_nhds_unique (hsumm_op.hasSum.mapL (ContinuousLinearMap.apply ℂ H v)).tendsto_sum_nat
      (hlim v)
  exact ⟨hsumm_norm, (hsumm_norm.tsum_le_tsum hle_pt (hsum_re.summable.mul_left _)).trans_eq
      (by rw [tsum_mul_left, hsum_re.tsum_eq]),
    fun v ↦ (congrArg (fun S : C(X, ℂ) →L[ℂ] H ↦ S v) hT_eq) ▸
      hsumm_op.hasSum.mapL (ContinuousLinearMap.apply ℂ H v), hT_eq ▸ hsumm_op.hasSum⟩

/-- Every separable morphism is positive (`T(C(X)_+) ⊆ hilbertCone e`). -/
theorem IsSeparableContinuousMap.isPositiveContinuousMap [StarModule ℂ H] [IsHilbertStarSpace H]
    {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) {T : C(X, ℂ) →L[ℂ] H}
    (hT : IsSeparableContinuousMap e T) : IsPositiveContinuousMap e T.toLinearMap := by
  obtain ⟨p, q, hp, hq, hlim⟩ := hT; have hc := isUnitalCone_hilbertCone he_star he_norm
  intro v hv
  refine (isClosed_hilbertCone e).mem_of_tendsto (hlim v) (Eventually.of_forall fun N ↦ ?_)
  induction N with
  | zero => simp [hc.zero_mem]
  | succ k ih =>
    rw [Finset.sum_range_succ]; have hqv := (mem_positiveRadonCharges_iff.mp (hq k)).2 v hv
    have hqv_eq : toDualRadonEquiv (q k) v • p k = (toDualRadonEquiv (q k) v).re • p k := by
      have hre : toDualRadonEquiv (q k) v = ((toDualRadonEquiv (q k) v).re : ℂ) :=
        Complex.ext rfl (Complex.nonneg_iff.mp hqv).2.symm
      conv_lhs => rw [hre, Complex.coe_smul]
    exact hc.add_mem ih (hqv_eq ▸ hc.smul_mem (Complex.nonneg_iff.mp hqv).1 (hp k))

/-- Every positive Radon charge `q ∈ ℳ(X)_+` is matrix positive on `M_n(C(X))_+`. -/
theorem posSemidef_map_toDualRadonEquiv {q : RadonCharge X} (hq : q ∈ positiveRadonCharges X)
    {n : ℕ} {v : Matrix (Fin n) (Fin n) C(X, ℂ)} (hv : v ∈ continuousMatrixPosCone X n) :
    (Matrix.of fun i j ↦ toDualRadonEquiv q (v i j)).PosSemidef := by
  obtain ⟨ν, _, _, rfl⟩ := exists_measure_of_mem_positiveRadonCharges hq
  have hv_herm : vᴴ = v := (isQuantumCone_continuousMatrixPosCone X).hermitian hv
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨?_, fun ξ ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, toDualRadonEquiv_measureToRadon_apply]
    have hij : star (v j i) = v i j := congrArg (fun M : Matrix _ _ C(X, ℂ) ↦ M i j) hv_herm
    rw [Complex.star_def, ← integral_conj]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by
      simpa [Complex.star_def] using congrArg (fun f : C(X, ℂ) ↦ f t) hij)
  · let g : C(X, ℂ) := ∑ i : Fin n, ∑ j : Fin n, (star (ξ i) * ξ j) • v i j
    rw [show star ξ ⬝ᵥ ((Matrix.of fun i j ↦ toDualRadonEquiv (measureToRadon ν) (v i j)) *ᵥ ξ) =
        toDualRadonEquiv (measureToRadon ν) g by
      simp only [g, dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Finset.mul_sum,
        map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    refine (mem_positiveRadonCharges_iff.mp (measureToRadon_mem_positiveRadonCharges ν)).2 g
      fun t ↦ ?_
    rw [show g t = star ξ ⬝ᵥ ((Matrix.of fun i j ↦ v i j t) *ᵥ ξ) by
      simp only [g, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply,
        smul_eq_mul, dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact (hv t).dotProduct_mulVec_nonneg ξ

private lemma cfc_sqrt_conjTranspose_mul_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) : (CFC.sqrt A)ᴴ * CFC.sqrt A = A := by
  rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq]
  exact CFC.sqrt_mul_sqrt_self A hA.nonneg

/-- **Automatic `M(C(X))_+ → max c` matrix positivity of separable morphisms** (lines 3187–3199). -/
theorem IsSeparableContinuousMap.amplification_subset_maxQuantization [StarModule ℂ H]
    [IsHilbertStarSpace H] {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1)
    {T : C(X, ℂ) →L[ℂ] H} (hT : IsSeparableContinuousMap e T) :
    QuantumSet.map T.toLinearMap (continuousMatrixPosCone X) ⊆q
      maxQuantization hilbertPairing (hilbertCone e) := by
  obtain ⟨p, q, hp, hq, hlim⟩ := hT
  have hC := isQuantumCone_maxQuantization hilbertPairing (hilbertCone e)
  have hc := isUnitalCone_hilbertCone he_star he_norm
  have hne : ∃ m, (maxQuantization hilbertPairing (hilbertCone e) m).Nonempty :=
    ⟨1, Matrix.of fun _ _ ↦ e, subset_quantumBipolar hilbertPairing
      (levelOneQuantumSet_subset_hermitian_iff.mpr hc.1) 1 hc.unit_mem⟩
  rintro n _ ⟨v, hv, rfl⟩
  let S : ℕ → Matrix (Fin n) (Fin n) H := fun N ↦
    ∑ l ∈ Finset.range N, Matrix.of fun i j ↦ toDualRadonEquiv (q l) (v i j) • p l
  have htend_norm : Tendsto S atTop (𝓝 (v.map T.toLinearMap)) := by
    change Tendsto (fun N i j ↦ S N i j) atTop (𝓝 fun i j ↦ T (v i j))
    rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
    simpa [S, Matrix.sum_apply] using hlim (v i j)
  let toW : Matrix (Fin n) (Fin n) H → Matrix (Fin n) (Fin n) (WeakBilin hilbertPairing) := id
  have hcont_weak : Continuous toW :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      WeakBilin.continuous_of_continuous_eval hilbertPairing
        (g := fun M : Matrix (Fin n) (Fin n) H ↦ (M i j : WeakBilin hilbertPairing)) fun w ↦
        show Continuous (fun M : Fin n → Fin n → H ↦ ⟪w.ofConj, M i j⟫_ℂ) from
          continuous_const.inner ((continuous_apply j).comp (continuous_apply i))
  exact (isClosed_maxQuantization hilbertPairing isDualStarPair_hilbertPairing
    isDualPair_hilbertPairing.1 (hilbertCone e) n).mem_of_tendsto
      (hcont_weak.continuousAt.tendsto.comp htend_norm) (Eventually.of_forall fun N ↦
        hC.sum_mem hne (Finset.range N) fun l _ ↦ by
          let A := Matrix.of fun i j ↦ toDualRadonEquiv (q l) (v i j); let B := CFC.sqrt A
          have hBB : Bᴴ * B = A :=
            cfc_sqrt_conjTranspose_mul_self (posSemidef_map_toDualRadonEquiv (hq l) hv)
          have hps : (Matrix.of fun (_ _ : Fin 1) ↦ p l) ∈
              maxQuantization hilbertPairing (hilbertCone e) 1 :=
            subset_quantumBipolar hilbertPairing
              (levelOneQuantumSet_subset_hermitian_iff.mpr hc.1) 1 (hp l)
          exact (show Matrix.opBimodule Bᴴ (Matrix.diagonal fun _ : Fin n ↦ p l) B =
              Matrix.of fun i j ↦ A i j • p l by
            ext i j; simp [Matrix.opBimodule_apply, Matrix.diagonal_apply, Matrix.of_apply, ← hBB,
              Matrix.mul_apply, Finset.sum_smul, Finset.sum_ite_eq]) ▸
            hC.opBimodule_mem B (diagonal_mem_of_levelOneSlice hC hps n))

theorem IsSeparableContinuousMap.map_mem_maxQuantization [StarModule ℂ H] [IsHilbertStarSpace H]
    {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1) {T : C(X, ℂ) →L[ℂ] H}
    (hT : IsSeparableContinuousMap e T) {n : ℕ} {v : Matrix (Fin n) (Fin n) C(X, ℂ)}
    (hv : v ∈ continuousMatrixPosCone X n) :
    v.map T ∈ maxQuantization hilbertPairing (hilbertCone e) n :=
  hT.amplification_subset_maxQuantization he_star he_norm n ⟨v, hv, rfl⟩
end SeparableMorphisms

/-! ### 3. Nuclear Morphisms, Lemma `lemNSO1`, and Corollary at Line 3307 (Lines 3201–3314) -/

section NuclearMorphisms
variable {X H : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [StarAddMonoid H]

/-- A mapping `T : C(X, ℂ) →L[ℂ] H` is a *nuclear morphism* relative to `μ` if
`T = ∑_l γ_l ⊙ q_l` for some `γ_l ∈ ball H_h` and `q_l ∈ I_μ(X)` with `∑_l ‖q_l‖ < ∞`
(lines 3213–3217). -/
def IsNuclearMorphism (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular] (T : C(X, ℂ) →L[ℂ] H) :
    Prop :=
  ∃ (γ : ℕ → H) (q : ℕ → HermitianCharge X), (∀ l, star (γ l) = γ l ∧ ‖γ l‖ ≤ 1) ∧
    (∀ l, q l ∈ closedIdeal (measureToHermitian μ)) ∧ Summable (fun l ↦ ‖q l‖) ∧
    ∀ v : C(X, ℂ), HasSum (fun l ↦ toDualRadonEquiv (hermitianToRadon (q l)) v • γ l) (T v)
theorem isNuclearMorphism_def (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular]
    (T : C(X, ℂ) →L[ℂ] H) : IsNuclearMorphism μ T =
      (∃ (γ : ℕ → H) (q : ℕ → HermitianCharge X), (∀ l, star (γ l) = γ l ∧ ‖γ l‖ ≤ 1) ∧
        (∀ l, q l ∈ closedIdeal (measureToHermitian μ)) ∧ Summable (fun l ↦ ‖q l‖) ∧
        ∀ v : C(X, ℂ), HasSum (fun l ↦ toDualRadonEquiv (hermitianToRadon (q l)) v • γ l) (T v)) :=
  rfl
@[simp] theorem isNuclearMorphism_iff {μ : Measure X} [IsFiniteMeasure μ] [μ.Regular]
    {T : C(X, ℂ) →L[ℂ] H} : IsNuclearMorphism μ T ↔
      ∃ (γ : ℕ → H) (q : ℕ → HermitianCharge X), (∀ l, star (γ l) = γ l ∧ ‖γ l‖ ≤ 1) ∧
        (∀ l, q l ∈ closedIdeal (measureToHermitian μ)) ∧ Summable (fun l ↦ ‖q l‖) ∧
        ∀ v : C(X, ℂ), HasSum (fun l ↦ toDualRadonEquiv (hermitianToRadon (q l)) v • γ l) (T v) :=
  Iff.rfl

/-- Every nuclear morphism belongs to `TauCeti.nuclearOperators ℂ C(X, ℂ) H`. -/
theorem IsNuclearMorphism.mem_nuclearOperators [CompleteSpace H] {μ : Measure X} [IsFiniteMeasure μ]
    [μ.Regular] {T : C(X, ℂ) →L[ℂ] H} (hT : IsNuclearMorphism μ T) :
    T ∈ TauCeti.nuclearOperators ℂ C(X, ℂ) H := by
  obtain ⟨γ, q, hγ, _, hq_sum, hhas⟩ := hT
  have hgauge : TauCeti.nuclearGauge ℂ C(X, ℂ) H T ≤ ENNReal.ofReal (∑' l : ℕ, ‖q l‖) := by
    calc TauCeti.nuclearGauge ℂ C(X, ℂ) H T
        ≤ ∑' l : ℕ, ‖toDualRadonEquiv (hermitianToRadon (q l))‖ₑ * ‖γ l‖ₑ :=
          TauCeti.nuclearGauge_le_tsum_of_hasSum hhas
      _ ≤ ∑' l : ℕ, ENNReal.ofReal ‖q l‖ := CompleteLattice.summable.tsum_le_tsum (fun l ↦ by
          rw [← ofReal_norm, ← ofReal_norm, (toDualRadonEquiv (X := X)).norm_map,
            hermitianToRadon.norm_map, ← ENNReal.ofReal_mul (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (norm_nonneg _) (hγ l).2))
          CompleteLattice.summable
      _ = ENNReal.ofReal (∑' l : ℕ, ‖q l‖) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hq_sum).symm
  exact TauCeti.nuclearGauge_lt_top_iff.mp (hgauge.trans_lt ENNReal.ofReal_lt_top)

/-- **Lemma `\label{lemNSO1}`** (lines 3219–3305): for a unital positive map
`T : C(X, ℂ) →L[ℂ] H` with representing probability measure `μ` (`⟪e, T v⟫_ℂ = ∫ v dμ`),
`T` is a nuclear morphism iff `T + e ⊙ q` is separable for some `q ∈ I_μ(X)`, iff `T + e ⊙ q` is
separable for some positive `q ∈ I_μ(X)_+`. -/
theorem lemNSO1 [CompleteSpace H] [StarModule ℂ H] [IsHilbertStarSpace H]
    {μ : Measure X} [IsProbabilityMeasure μ] [μ.Regular]
    {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1)
    {T : C(X, ℂ) →L[ℂ] H} (_hT : IsUnitalPositiveContinuousMap e T.toLinearMap)
    (hμ : ∀ v : C(X, ℂ), ⟪e, T v⟫_ℂ = ∫ t, v t ∂μ) :
    (IsNuclearMorphism μ T ↔
      ∃ q ∈ closedIdeal (measureToHermitian μ),
        IsSeparableContinuousMap e (T + rankOneContinuousMap e (hermitianToRadon q))) ∧
    (IsNuclearMorphism μ T ↔
      ∃ q ∈ closedIdeal (measureToHermitian μ), 0 ≤ (q : SignedMeasure X) ∧
        IsSeparableContinuousMap e (T + rankOneContinuousMap e (hermitianToRadon q))) := by
  have hback : (∃ q ∈ closedIdeal (measureToHermitian μ),
      IsSeparableContinuousMap e (T + rankOneContinuousMap e (hermitianToRadon q))) →
      IsNuclearMorphism μ T := by
    rintro ⟨q, hq_id, p, qs, hp, hqs, hlim⟩
    obtain ⟨_, _, hhas_sum, _⟩ := IsSeparableContinuousMap.summable_norm_mul hp hqs hlim
    choose σ hσ_nn hσ_eq using fun l ↦ exists_hermitian_of_mem_positiveRadonCharges (hqs l)
    let r : ℕ → ℝ := fun l ↦ (⟪e, p l⟫_ℂ).re
    have hr_nn : ∀ l, 0 ≤ r l := fun l ↦
      nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (hp l).2) (Real.sqrt_pos.mpr zero_lt_two)
    have hp_perp : ∀ l, ‖projPerp e (p l)‖ ≤ r l := fun l ↦
      ((mem_hilbertCone_iff_projPerp he_star he_norm).mp (hp l)).2
    let ζ : ℕ → H := fun l ↦ if r l = 0 then 0 else (r l)⁻¹ • projPerp e (p l)
    let μl : ℕ → HermitianCharge X := fun l ↦ r l • σ l
    have hζ_mem : ∀ l, ζ l ∈ closedUnitBallHermPerp e := fun l ↦ by
      dsimp only [ζ]; split_ifs with h0
      · exact ⟨star_zero H, inner_zero_right e, by simp⟩
      · have hr_pos : 0 < r l := lt_of_le_of_ne (hr_nn l) (Ne.symm h0)
        have hpp := projPerp_mem_hilbertHermPerp he_star he_norm (hp l).1
        refine ⟨by rw [star_smul, star_trivial, hpp.1],
          by rw [← Complex.coe_smul, inner_smul_right, hpp.2, mul_zero], ?_⟩
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_le_iff₀ hr_pos,
          mul_one]; exact hp_perp l
    have hμl_nn : ∀ l, 0 ≤ (μl l : SignedMeasure X) := fun l A hA ↦
      mul_nonneg (hr_nn l) (hσ_nn l A hA)
    have hterm_eq : ∀ (l : ℕ) (v : C(X, ℂ)), toDualRadonEquiv (qs l) v • p l =
        toDualRadonEquiv (hermitianToRadon (μl l)) v • ζ l +
        toDualRadonEquiv (hermitianToRadon (μl l)) v • e := fun l v ↦ by
      have hp_split : p l = (r l : ℂ) • (ζ l + e) := by
        have hsp : p l = projPerp e (p l) + ((r l : ℝ) : ℂ) • e := by
          rw [inner_eq_re_of_hermitian (hp l).1 he_star]; simp [projPerp_apply]
        dsimp only [ζ]; split_ifs with h0
        · have hp0 : projPerp e (p l) = 0 := norm_le_zero_iff.mp (h0 ▸ hp_perp l)
          rw [hsp, hp0, h0]; simp
        · rw [smul_add, ← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h0,
            Complex.ofReal_one, one_smul, ← hsp]
      rw [← hσ_eq l, hp_split, show hermitianToRadon (μl l) = (r l : ℂ) • hermitianToRadon (σ l)
        from by rw [Complex.coe_smul]; exact map_smul hermitianToRadon (r l) (σ l)]
      simp only [map_smul, smul_apply, smul_eq_mul, smul_add, smul_smul]; ring_nf
    let τ : HermitianCharge X := measureToHermitian μ + q
    have he_has : ∀ v : C(X, ℂ), HasSum (fun l ↦ toDualRadonEquiv (hermitianToRadon (μl l)) v)
        (toDualRadonEquiv (hermitianToRadon τ) v) := fun v ↦
      (show innerSL ℂ e ((T + rankOneContinuousMap e (hermitianToRadon q)) v) =
          toDualRadonEquiv (hermitianToRadon τ) v by
        simp only [innerSL_apply_apply, add_apply, rankOneContinuousMap_apply, inner_smul_right,
          inner_self_eq_norm_sq_to_K (𝕜 := ℂ), he_norm, hμ v, τ, map_add,
          hermitianToRadon_measureToHermitian, toDualRadonEquiv_measureToRadon_apply]; simp) ▸
      ((hhas_sum v).mapL (innerSL ℂ e)).congr_fun fun l ↦ by
        simp only [innerSL_apply_apply, hterm_eq l v, inner_add_right, inner_smul_right,
          (hζ_mem l).2.1, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), he_norm]; simp
    have hreal_has : ∀ f : C(X, ℝ),
        HasSum (fun l ↦ toDualHermitianEquiv (μl l) f) (toDualHermitianEquiv τ f) := fun f ↦
      (by rw [Complex.reCLM_apply, toDualRadonEquiv_hermitianToRadon_realToRCLike,
            Complex.ofReal_re]
        : Complex.reCLM (toDualRadonEquiv (hermitianToRadon τ) (f.realToRCLike ℂ)) =
          toDualHermitianEquiv τ f) ▸
      ((he_has (f.realToRCLike ℂ)).mapL Complex.reCLM).congr_fun fun l ↦ by
        rw [Complex.reCLM_apply, toDualRadonEquiv_hermitianToRadon_realToRCLike, Complex.ofReal_re]
    have hτ_nn : 0 ≤ (τ : SignedMeasure X) := by
      rw [hermitian_nonneg_iff_forall_nonneg_toDual]; intro f hf
      rw [← toDualHermitianEquiv_apply, ← (hreal_has f).tsum_eq]
      exact tsum_nonneg fun l ↦ by
        rw [toDualHermitianEquiv_apply]
        exact (hermitian_nonneg_iff_forall_nonneg_toDual _).mp (hμl_nn l) f hf
    have hμl_id : ∀ l, μl l ∈ closedIdeal (measureToHermitian μ) := fun l ↦
      mem_closedIdeal_of_abs_le ((closedIdeal _).add_mem (mem_closedIdeal_self _) hq_id) <| by
        rw [absCharge_eq_of_nonneg (hμl_nn l), absCharge_eq_of_nonneg hτ_nn]
        have hsub : 0 ≤ ((τ - μl l : HermitianCharge X) : SignedMeasure X) := by
          rw [hermitian_nonneg_iff_forall_nonneg_toDual]; intro f hf
          rw [← toDualHermitianEquiv_apply, map_sub, sub_apply, sub_nonneg, ← (hreal_has f).tsum_eq]
          exact (hreal_has f).summable.le_tsum l fun j _ ↦ by
            rw [toDualHermitianEquiv_apply]
            exact (hermitian_nonneg_iff_forall_nonneg_toDual _).mp (hμl_nn j) f hf
        intro A hA; linarith [show (0 : ℝ) ≤ (τ : SignedMeasure X) A - (μl l : SignedMeasure X) A
          from hsub A hA]
    refine ⟨fun | 0 => e | l + 1 => ζ l, fun | 0 => measureToHermitian μ | l + 1 => μl l,
      fun | 0 => ⟨he_star, he_norm.le⟩ | l + 1 => ⟨(hζ_mem l).1, (hζ_mem l).2.2⟩,
      fun | 0 => mem_closedIdeal_self _ | l + 1 => hμl_id l,
      (summable_nat_add_iff 1).mp ((hreal_has 1).summable.congr fun l ↦ by
        rw [← hermitianToRadon.norm_map, norm_eq_re_eval_one_of_mem_positiveRadonCharges
            ((hermitianToRadon_mem_positiveRadonCharges_iff _).mpr (hμl_nn l)),
          show (1 : C(X, ℂ)) = (1 : C(X, ℝ)).realToRCLike ℂ by
            ext; simp [ContinuousMap.realToRCLike],
          toDualRadonEquiv_hermitianToRadon_realToRCLike, Complex.ofReal_re]), fun v ↦ ?_⟩
    rw [← hasSum_nat_add_iff' 1]
    have hT_has : HasSum (fun l ↦ toDualRadonEquiv (hermitianToRadon (μl l)) v • ζ l)
        (T v - toDualRadonEquiv (measureToRadon μ) v • e) :=
      (show (T + rankOneContinuousMap e (hermitianToRadon q)) v -
          toDualRadonEquiv (hermitianToRadon τ) v • e =
          T v - toDualRadonEquiv (measureToRadon μ) v • e by
        simp only [add_apply, rankOneContinuousMap_apply, τ, map_add,
          hermitianToRadon_measureToHermitian, add_smul]; abel) ▸
      ((hhas_sum v).sub ((he_has v).smul_const e)).congr_fun fun l ↦ by rw [hterm_eq l v]; abel
    simpa only [hermitianToRadon_measureToHermitian, Finset.sum_range_one] using hT_has
  have hfwd : IsNuclearMorphism μ T →
      ∃ q ∈ closedIdeal (measureToHermitian μ), 0 ≤ (q : SignedMeasure X) ∧
        IsSeparableContinuousMap e (T + rankOneContinuousMap e (hermitianToRadon q)) := by
    rintro ⟨γ, q, hγ, hq_id, hq_summ, hhas⟩
    let ζ : ℕ → H := fun l ↦ projPerp e (γ l); let cγ : ℕ → ℝ := fun l ↦ (⟪e, γ l⟫_ℂ).re
    have hζ_mem : ∀ l, ζ l ∈ closedUnitBallHermPerp e := fun l ↦ by
      have hpp := projPerp_mem_hilbertHermPerp he_star he_norm (hγ l).1
      have hpyth := norm_sq_eq_projPerp_sq_add_inner_sq he_norm (γ l)
      exact ⟨hpp.1, hpp.2, (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp <| by
        nlinarith [norm_nonneg (γ l), (hγ l).2, sq_nonneg ‖⟪e, γ l⟫_ℂ‖]⟩
    have hγ_split : ∀ l, γ l = ζ l + (cγ l : ℂ) • e := fun l ↦ by
      rw [show (cγ l : ℂ) = ⟪e, γ l⟫_ℂ from inner_eq_re_of_hermitian (hγ l).1 he_star]
      simp [ζ, projPerp_apply]
    let qp : ℕ → HermitianCharge X := fun l ↦ posPartCharge (q l)
    let qm : ℕ → HermitianCharge X := fun l ↦ negPartCharge (q l)
    have hpart : ∀ (a b : ℕ → HermitianCharge X), (∀ l, 0 ≤ (a l : SignedMeasure X)) →
        (∀ l, 0 ≤ (b l : SignedMeasure X)) → (∀ l, a l + b l = absCharge (q l)) →
        (∀ l, ‖a l‖ + ‖b l‖ = ‖q l‖) → ∃ g : ℕ → Lp ℝ 1 μ,
          Summable g ∧ (∀ l, withDensityHermitian μ (g l) = a l) ∧ Summable (fun l ↦ ‖a l‖) := by
      intro a b ha hb hab hnorm
      have ha_summ : Summable (fun l ↦ ‖a l‖) := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun l ↦ by linarith [hnorm l, norm_nonneg (b l)]) hq_summ
      choose g hg using fun l ↦ exists_withDensityHermitian_eq_of_mem_closedIdeal
        (mem_closedIdeal_of_abs_le (hq_id l) <| by
          rw [absCharge_eq_of_nonneg (ha l), ← hab l]; intro A hA
          have h0 : (0 : ℝ) ≤ (b l : SignedMeasure X) A := hb l A hA
          change (a l : SignedMeasure X) A ≤ (a l : SignedMeasure X) A + (b l : SignedMeasure X) A
          linarith)
      exact ⟨g, Summable.of_norm <| ha_summ.congr fun l ↦ by
        rw [← hg l, (withDensityHermitian μ).norm_map], hg, ha_summ⟩
    obtain ⟨gp, hgp_summ, hgp, hqp_summ⟩ := hpart qp qm (fun _ ↦ posPartCharge_nonneg _)
      (fun _ ↦ negPartCharge_nonneg _) (fun _ ↦ posPartCharge_add_negPartCharge _)
      (fun _ ↦ norm_posPartCharge_add_norm_negPartCharge _)
    obtain ⟨gm, hgm_summ, hgm, hqm_summ⟩ := hpart qm qp (fun _ ↦ negPartCharge_nonneg _)
      (fun _ ↦ posPartCharge_nonneg _) (fun _ ↦ by rw [add_comm, posPartCharge_add_negPartCharge])
      (fun _ ↦ by rw [add_comm, norm_posPartCharge_add_norm_negPartCharge])
    let τ : HermitianCharge X := withDensityHermitian μ ((∑' l, gp l) + ∑' l, gm l)
    have hhas_τ : HasSum (fun l ↦ qp l + qm l) τ :=
      ((hgp_summ.hasSum.add hgm_summ.hasSum).mapL
        (withDensityHermitian μ).toContinuousLinearMap).congr_fun fun l ↦ by simp [hgp l, hgm l]
    refine ⟨τ, withDensityHermitian_mem_closedIdeal μ _, hermitianCharge_nonneg_of_hasSum
      (fun l A hA ↦ add_nonneg (posPartCharge_nonneg _ A hA) (negPartCharge_nonneg _ A hA))
      hhas_τ, ?_⟩
    let p_idx : Unit ⊕ (ℕ ⊕ ℕ) → H := Sum.elim (fun _ ↦ e)
      (Sum.elim (fun l ↦ ζ l + e) (fun l ↦ -ζ l + e))
    let q_idx : Unit ⊕ (ℕ ⊕ ℕ) → RadonCharge X := Sum.elim (fun _ ↦ measureToRadon μ)
      (Sum.elim (fun l ↦ hermitianToRadon (qp l)) (fun l ↦ hermitianToRadon (qm l)))
    refine isSeparableContinuousMap_of_countable_hasSum (p := p_idx) (q := q_idx)
      (fun | .inl _ => (isUnitalCone_hilbertCone he_star he_norm).unit_mem
           | .inr (.inl l) => by
               simpa only [p_idx, Sum.elim_inr, Sum.elim_inl, Complex.ofReal_one, one_smul] using
                 add_smul_unit_mem_hilbertCone he_star he_norm (r := 1)
                   ⟨(hζ_mem l).1, (hζ_mem l).2.1⟩ (hζ_mem l).2.2
           | .inr (.inr l) => by
               simpa only [p_idx, Sum.elim_inr, Complex.ofReal_one, one_smul] using
                 add_smul_unit_mem_hilbertCone he_star he_norm (r := 1)
                   ((hilbertHermPerp e).neg_mem ⟨(hζ_mem l).1, (hζ_mem l).2.1⟩)
                   (by rw [norm_neg]; exact (hζ_mem l).2.2))
      (fun | .inl _ => measureToRadon_mem_positiveRadonCharges μ
           | .inr (.inl _) => (hermitianToRadon_mem_positiveRadonCharges_iff _).mpr
               (posPartCharge_nonneg _)
           | .inr (.inr _) => (hermitianToRadon_mem_positiveRadonCharges_iff _).mpr
               (negPartCharge_nonneg _))
      (fun v ↦ ?_)
    have hT_decomp : HasSum (fun l ↦ toDualRadonEquiv (hermitianToRadon (q l)) v • ζ l)
        (T v - toDualRadonEquiv (measureToRadon μ) v • e) := by
      have hr_c : HasSum (fun l ↦ toDualRadonEquiv (hermitianToRadon (q l)) v * (cγ l : ℂ))
          (toDualRadonEquiv (measureToRadon μ) v) :=
        (show innerSL ℂ e (T v) = toDualRadonEquiv (measureToRadon μ) v by
          rw [innerSL_apply_apply, hμ v, toDualRadonEquiv_measureToRadon_apply]) ▸
        ((hhas v).mapL (innerSL ℂ e)).congr_fun fun l ↦ by
          rw [innerSL_apply_apply, inner_smul_right, hγ_split l, inner_add_right,
            (hζ_mem l).2.1, zero_add, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
            he_norm]; simp
      exact ((hhas v).sub (hr_c.smul_const e)).congr_fun fun l ↦ by
        rw [hγ_split l, smul_add, smul_smul]; abel
    have hsumm_term : ∀ {sq : ℕ → HermitianCharge X} {sw : ℕ → H},
        Summable (fun l ↦ ‖sq l‖) → (∀ l, ‖sw l‖ ≤ 2) →
        Summable (fun l ↦ toDualRadonEquiv (hermitianToRadon (sq l)) v • sw l) :=
      fun {sq sw} hsq hsw ↦ Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun l ↦ by
          rw [norm_smul]
          have h1 : ‖toDualRadonEquiv (hermitianToRadon (sq l)) v‖ ≤ ‖sq l‖ * ‖v‖ := by
            simpa [(toDualRadonEquiv (X := X)).norm_map, hermitianToRadon.norm_map] using
              (toDualRadonEquiv (hermitianToRadon (sq l))).le_opNorm v
          linarith [mul_le_mul h1 (hsw l) (norm_nonneg _) (by positivity)])
        (hsq.mul_left (2 * ‖v‖))
    have ha_summ := hsumm_term hqp_summ (sw := fun l ↦ ζ l + e) fun l ↦
      (norm_add_le _ _).trans (by rw [he_norm]; linarith [(hζ_mem l).2.2])
    have hb_summ := hsumm_term hqm_summ (sw := fun l ↦ -ζ l + e) fun l ↦
      (norm_add_le _ _).trans (by rw [norm_neg, he_norm]; linarith [(hζ_mem l).2.2])
    have hpair : HasSum
        (fun l ↦ toDualRadonEquiv (hermitianToRadon (qp l)) v • (ζ l + e) +
          toDualRadonEquiv (hermitianToRadon (qm l)) v • (-ζ l + e))
        ((T v - toDualRadonEquiv (measureToRadon μ) v • e) +
          toDualRadonEquiv (hermitianToRadon τ) v • e) :=
      (hT_decomp.add (hasSum_eval_smul_unit hhas_τ v e)).congr_fun fun l ↦ by
        conv_rhs => rw [← posPartCharge_sub_negPartCharge (q l)]
        simp only [map_sub, map_add, sub_apply, add_apply, sub_smul, add_smul, smul_add, smul_neg]
        abel
    have h2 := ((ha_summ.hasSum.add hb_summ.hasSum).unique hpair) ▸
      HasSum.sum (f := fun y : ℕ ⊕ ℕ ↦
        toDualRadonEquiv (q_idx (Sum.inr y)) v • p_idx (Sum.inr y))
        ha_summ.hasSum hb_summ.hasSum
    exact (show toDualRadonEquiv (measureToRadon μ) v • e +
        ((T v - toDualRadonEquiv (measureToRadon μ) v • e) +
          toDualRadonEquiv (hermitianToRadon τ) v • e) =
        (T + rankOneContinuousMap e (hermitianToRadon τ)) v by
      simp only [add_apply, rankOneContinuousMap_apply]; abel) ▸
      HasSum.sum (f := fun x : Unit ⊕ (ℕ ⊕ ℕ) ↦ toDualRadonEquiv (q_idx x) v • p_idx x)
        (hasSum_unique fun _ : Unit ↦ toDualRadonEquiv (measureToRadon μ) v • e) h2
  exact ⟨⟨fun h ↦ let ⟨q, hq1, _, hq3⟩ := hfwd h; ⟨q, hq1, hq3⟩, hback⟩,
    ⟨hfwd, fun ⟨q, hq1, _, hq3⟩ ↦ hback ⟨q, hq1, hq3⟩⟩⟩

/-- **Corollary (line 3307)**: every separable unital positive morphism `T : C(X, ℂ) →L[ℂ] H`
is automatically a nuclear morphism (Lemma `\label{lemNSO1}` with `q = 0`). -/
theorem IsSeparableContinuousMap.isNuclearMorphism [CompleteSpace H] [StarModule ℂ H]
    [IsHilbertStarSpace H] {μ : Measure X} [IsProbabilityMeasure μ] [μ.Regular]
    {e : H} (he_star : star e = e) (he_norm : ‖e‖ = 1)
    {T : C(X, ℂ) →L[ℂ] H} (hT : IsUnitalPositiveContinuousMap e T.toLinearMap)
    (hμ : ∀ v : C(X, ℂ), ⟪e, T v⟫_ℂ = ∫ t, v t ∂μ) (hsep : IsSeparableContinuousMap e T) :
    IsNuclearMorphism μ T :=
  (lemNSO1 he_star he_norm hT hμ).1.mpr ⟨0, (closedIdeal _).zero_mem, by
    rwa [show T + rankOneContinuousMap e (hermitianToRadon (0 : HermitianCharge X)) = T by
      ext v; simp]⟩
end NuclearMorphisms

/-! ### 4. Automatic Maximality, Theorem `propSepNuc1`, and Remark (Lines 3316–3489) -/

section AutomaticMaximalityAndPropSepNuc1
variable {X H ι : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

/-- **Unconditional automatic maximality**: every `H`-support `k` on `(X, μ)` with regular finite
Borel measure `μ` is automatically maximal (`∑_{f ∈ s} |k_f|² ≤ 1` `μ`-a.e. for all finite
`s ⊆ ι \ {i₀}`). -/
theorem IsHSupportOn.isMaximalHSupportOn {μ : Measure X} [IsFiniteMeasure μ] [μ.Regular]
    {i₀ : ι} {k : ι → Lp ℂ 2 μ} (hk : IsHSupportOn μ i₀ k) : IsMaximalHSupportOn μ i₀ k := by
  rw [isMaximalHSupportOn_iff_re_sq]; refine ⟨hk, fun s hi₀ ↦ ?_⟩
  let Q : Set (s → ℚ) := {c : s → ℚ | ∑ f : s, (c f : ℝ) ^ 2 ≤ 1}
  have hQ_ae : ∀ c ∈ Q, ∀ᵐ t ∂μ, ∑ f : s, (c f : ℝ) * ((k f.1 : X → ℂ) t).re ≤ 1 := fun c hc ↦ by
    let h : X → ℝ := fun t ↦ 1 - ∑ f : s, (c f : ℝ) * ((k f.1 : X → ℂ) t).re
    have hh_int : Integrable h μ :=
      (integrable_const (1 : ℝ)).sub <| integrable_finsetSum Finset.univ fun f _ ↦
        (Complex.reCLM.integrable_comp ((Lp.memLp (k f.1)).integrable one_le_two)).const_mul _
    have hpos : ∀ g : C(X, ℝ), 0 ≤ g → 0 ≤ ∫ t, g t * h t ∂μ := fun g hg ↦ by
      let v : C(X, ℂ) := g.realToRCLike ℂ
      have hv : v ∈ continuousPosCone X := fun t ↦
        Complex.nonneg_iff.mpr ⟨hg t, by simp [v, ContinuousMap.realToRCLike]⟩
      have hterm : ∀ f : s, ∫ t, g t * ((c f : ℝ) * ((k f.1 : X → ℂ) t).re) ∂μ =
          (c f : ℝ) * (⟪k f.1, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re := fun f ↦ by
        rw [L2.inner_def, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
          (L2.integrable_inner _ _), ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [(lp_star_eq_iff_ae_im_eq_zero (k f.1)).mp (hk.star_eq f.1),
          ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ v] with t him hvt
        rw [hvt, Complex.reCLM_apply, RCLike.inner_apply', show v t = (g t : ℂ) from rfl]
        simp [him]; ring
      have hint_f : ∀ f : s, Integrable (fun t ↦ g t * ((c f : ℝ) * ((k f.1 : X → ℂ) t).re)) μ :=
        fun f ↦ ((Complex.reCLM.integrable_comp
          ((Lp.memLp (k f.1)).integrable one_le_two)).const_mul (c f : ℝ)).bdd_mul
            g.continuous.aestronglyMeasurable (ae_of_all _ fun t ↦ g.norm_coe_le_norm t)
      rw [show (fun t ↦ g t * h t) =
            fun t ↦ g t - ∑ f : s, g t * ((c f : ℝ) * ((k f.1 : X → ℂ) t).re) from
            funext fun t ↦ by simp [h, mul_sub, Finset.mul_sum],
          integral_sub (g.integrable μ) (integrable_finsetSum Finset.univ fun f _ ↦ hint_f f),
          integral_finsetSum Finset.univ fun f _ ↦ hint_f f, Finset.sum_congr rfl fun f _ ↦ hterm f,
          show ∫ t, g t ∂μ = (⟪k i₀, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re by
            rw [hk.inner_unit_index_eq_integral v, show (fun t ↦ v t) = fun t ↦ (g t : ℂ) from rfl,
              integral_complex_ofReal, Complex.ofReal_re], sub_nonneg]
      have hsum_sq : ∑ f : s, (⟪k f.1, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re ^ 2 ≤
          (⟪k i₀, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re ^ 2 := by
        rw [Finset.sum_coe_sort s fun f ↦ (⟪k f, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).re ^ 2]
        exact hk.finset_sum_sq_le hv s hi₀
      exact (abs_le_of_sq_le_sq' ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans <|
          (mul_le_mul hc hsum_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_one).trans_eq
            (one_mul _)) (hk.inner_unit_index_nonneg hv)).2
    filter_upwards [ae_nonneg_of_forall_continuous_integral_mul_nonneg hh_int hpos] with t ht
    linarith [show 0 ≤ 1 - ∑ f : s, (c f : ℝ) * ((k f.1 : X → ℂ) t).re from ht]
  filter_upwards [(ae_ball_iff (Set.to_countable Q)).mpr hQ_ae] with t ht
  by_contra hgt; push Not at hgt
  let x : s → ℝ := fun f ↦ ((k f.1 : X → ℂ) t).re
  have hsum_gt : 1 < ∑ f : s, (x f) ^ 2 := by
    rwa [← Finset.sum_coe_sort s fun f ↦ ((k f : X → ℂ) t).re ^ 2] at hgt
  let R : ℝ := Real.sqrt (∑ f : s, (x f) ^ 2)
  have hR_gt : 1 < R := by rw [Real.lt_sqrt zero_le_one, one_pow]; exact hsum_gt
  have hR_sq : R ^ 2 = ∑ f : s, (x f) ^ 2 := Real.sq_sqrt (by linarith)
  let α : ℝ := R + (R - 1) / 2; have hα_pos : 0 < α := by dsimp only [α]; linarith
  let y : s → ℝ := fun f ↦ x f / α
  have hy_sq : ∑ f : s, (y f) ^ 2 < 1 := by
    rw [show ∑ f : s, (y f) ^ 2 = R ^ 2 / α ^ 2 by simp [y, div_pow, ← Finset.sum_div, hR_sq],
      div_lt_one (sq_pos_of_pos hα_pos)]
    nlinarith [show R < α by dsimp only [α]; linarith]
  have hy_dot : 1 < ∑ f : s, y f * x f := by
    rw [show ∑ f : s, y f * x f = R ^ 2 / α by
      simp [y, div_mul_eq_mul_div, ← sq, ← Finset.sum_div, hR_sq], one_lt_div hα_pos]
    nlinarith [sq_nonneg (R - 1), show α = (3 * R - 1) / 2 by dsimp only [α]; ring]
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp
    ((isOpen_lt (by fun_prop : Continuous fun u : s → ℝ ↦ ∑ f : s, (u f) ^ 2) continuous_const)
      |>.inter (isOpen_lt continuous_const
        (by fun_prop : Continuous fun u : s → ℝ ↦ ∑ f : s, u f * x f))) y ⟨hy_sq, hy_dot⟩
  choose c hc using fun f : s ↦ show ∃ q : ℚ, |(q : ℝ) - y f| < δ from by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show y f - δ < y f + δ by linarith)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  have hc_mem := hδ_ball (a := fun f : s ↦ (c f : ℝ)) (Metric.mem_ball.mpr <|
    (dist_pi_lt_iff hδ_pos).mpr fun f ↦ by simpa [Real.dist_eq] using hc f)
  exact not_lt_of_ge (ht c hc_mem.1.le) hc_mem.2

theorem IsHSupportOn.isHSupportOnOfType_two {μ : Measure X} [IsProbabilityMeasure μ] [μ.Regular]
    {i₀ : ι} {k : ι → Lp ℂ 2 μ} (hk : IsHSupportOn μ i₀ k) : IsHSupportOnOfType 2 μ i₀ k :=
  hk.isMaximalHSupportOn.isHSupportOnOfType_two

/-- Every `H`-support `k` on `(X, μ)` (with regular probability measure `μ`) has a Hilbert–Schmidt
`L²`-extension `T_k : L²(X, μ) →L[ℂ] H` with `‖T_k‖₂² = ∑' f, ‖k f‖² ≤ 2`. -/
theorem IsHSupportOn.supportOp_isHilbertSchmidt [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ι ℂ H) {μ : Measure X} [IsProbabilityMeasure μ]
    [μ.Regular] {i₀ : ι} {k : ι → Lp ℂ 2 μ} (hk : IsHSupportOn μ i₀ k) :
    let T_k := supportOp b (star_l2Unit μ) norm_l2Unit_of_prob hk.isUnitalHSupportIn.1
    T_k.IsHilbertSchmidt ∧ T_k.hilbertSchmidtNorm ^ 2 = ∑' f : ι, ‖k f‖ ^ 2 ∧
      T_k.hilbertSchmidtNorm ^ 2 ≤ 2 := by
  intro T_k
  have hk2 : IsHSupportOfType 2 (l2Unit μ) i₀ k :=
    ⟨hk.isUnitalHSupportIn.1, hk.isHSupportOnOfType_two.2⟩
  have hnorm := remHSop_hilbertSchmidtNorm_sq b (star_l2Unit μ) norm_l2Unit_of_prob hk2
  obtain ⟨hs_off, hle_off⟩ := hk.isMaximalHSupportOn.tsum_norm_sq_off_le_one
  refine ⟨(remHSop_isHilbertSchmidt_iff b (star_l2Unit μ) norm_l2Unit_of_prob
    hk.isUnitalHSupportIn.1).mpr hk2, hnorm, hnorm ▸ hk2.2.tsum_le_of_sum_le fun s ↦ ?_⟩
  classical
  let emb : {f : ι // f ∈ s.erase i₀} ↪ {f : ι // f ≠ i₀} :=
    ⟨fun x ↦ ⟨x.1, Finset.ne_of_mem_erase x.2⟩,
      fun _ _ h ↦ by injection h with h'; exact Subtype.ext h'⟩
  have hoff : ∑ f ∈ s.erase i₀, ‖k f‖ ^ 2 ≤ 1 := by
    rw [show ∑ f ∈ s.erase i₀, ‖k f‖ ^ 2 = ∑ x ∈ (s.erase i₀).attach.map emb, ‖k x.1‖ ^ 2 by
      rw [Finset.sum_map]; exact (Finset.sum_attach (s.erase i₀) _).symm]
    exact (hs_off.sum_le_tsum _ fun _ _ ↦ sq_nonneg _).trans hle_off
  have hi₀_sq : ‖k i₀‖ ^ 2 = 1 := by rw [hk.unit_eq, norm_l2Unit_of_prob, one_pow]
  by_cases hmem : i₀ ∈ s
  · rw [← Finset.add_sum_erase s _ hmem]; linarith
  · rw [Finset.erase_eq_of_notMem hmem] at hoff; linarith

/-- **Theorem `\label{propSepNuc1}`** (lines 3316–3323). -/
theorem propSepNuc1 [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [StarAddMonoid H] (b : HilbertBasis ι ℂ H) {μ : Measure X} [IsProbabilityMeasure μ] [μ.Regular]
    {e : H} {i₀ : ι} {k : ι → Lp ℂ 2 μ} (hk : IsHSupportOn μ i₀ k)
    {T : C(X, ℂ) →L[ℂ] H} (_hT : ∀ v : C(X, ℂ), T v = continuousSupportOp b hk v) :
    let T_k := supportOp b (star_l2Unit μ) norm_l2Unit_of_prob hk.isUnitalHSupportIn.1
    (IsNuclearMorphism μ T →
      T_k.IsHilbertSchmidt ∧ T_k.hilbertSchmidtNorm ^ 2 = ∑' f : ι, ‖k f‖ ^ 2) ∧
    (IsSeparableContinuousMap e T → IsMaximalHSupportOn μ i₀ k) := by
  intro T_k; have ⟨hHS, hnorm, _⟩ := hk.supportOp_isHilbertSchmidt b
  exact ⟨fun _ ↦ ⟨hHS, hnorm⟩, fun _ ↦ hk.isMaximalHSupportOn⟩

/-- Valid Radon–Nikodym square-sum bound from the Remark at lines 3482–3489. -/
theorem remPropSepNuc1_rnDeriv_sq_bound {μ : Measure X} [IsProbabilityMeasure μ] [μ.Regular]
    {i₀ : ι} {k : ι → Lp ℂ 2 μ} (hk : IsHSupportOn μ i₀ k)
    {q : HermitianCharge X} (hq_id : q ∈ closedIdeal (measureToHermitian μ))
    (hq_nn : 0 ≤ (q : SignedMeasure X)) (s : Finset ι) (hi₀ : i₀ ∉ s) :
    ∀ᵐ t ∂μ, ∑ f ∈ s, ((k f : X → ℂ) t).re ^ 2 ≤
      (1 + SignedMeasure.rnDeriv (q : SignedMeasure X) μ t) ^ 2 := by
  have hq_ae : ∀ᵐ t ∂μ, 0 ≤ SignedMeasure.rnDeriv (q : SignedMeasure X) μ t := by
    have hq_int := SignedMeasure.integrable_rnDeriv (q : SignedMeasure X) μ
    refine ae_nonneg_of_forall_continuous_integral_mul_nonneg hq_int fun g hg ↦ ?_
    have h1 := (hermitian_nonneg_iff_forall_nonneg_toDual q).mp hq_nn g hg
    rwa [VectorMeasure.regularSubmodule.toDual_apply,
      ← SignedMeasure.withDensityᵥ_rnDeriv_eq_of_variation _ μ
        ((mem_closedIdeal_iff_variation_ac μ q).mp hq_id),
      VectorMeasure.integral_mul_withDensityᵥ hq_int] at h1
  filter_upwards [(isMaximalHSupportOn_iff_re_sq.mp hk.isMaximalHSupportOn).2 s hi₀, hq_ae]
    with t hmax hnn; exact hmax.trans (by nlinarith)
end AutomaticMaximalityAndPropSepNuc1

/-! ### 5. Maximal `H`-Supports in `L²(X, μ)` and Proposition `tCRT1` (Lines 3494–3605) -/

section MaximalHSupportInL2
variable {X H ι : Type*} [MeasurableSpace X]

/-- A unital `H`-support `k` in `L²(X, μ)` is *maximal in `L²(X, μ)`* if `k_{i₀} ≥ 0` a.e. and
`∑_{f ∈ s} |k_f|² ≤ |k_{i₀}|²` `μ`-a.e. for every finite `s ⊆ ι \ {i₀}` (lines 3505–3509). -/
def IsMaximalHSupportInL2 (μ : Measure X) [IsFiniteMeasure μ] (i₀ : ι)
    (k : ι → Lp ℂ 2 μ) : Prop :=
  IsUnitalHSupportIn (l2Unit μ) i₀ k ∧ k i₀ ∈ l2PointwiseCone μ ∧
  ∀ s : Finset ι, i₀ ∉ s → ∀ᵐ t ∂μ, ∑ f ∈ s, ‖(k f : X → ℂ) t‖ ^ 2 ≤ ‖(k i₀ : X → ℂ) t‖ ^ 2
theorem isMaximalHSupportInL2_def (μ : Measure X) [IsFiniteMeasure μ] (i₀ : ι)
    (k : ι → Lp ℂ 2 μ) : IsMaximalHSupportInL2 μ i₀ k = (IsUnitalHSupportIn (l2Unit μ) i₀ k ∧
      k i₀ ∈ l2PointwiseCone μ ∧ ∀ s : Finset ι, i₀ ∉ s →
        ∀ᵐ t ∂μ, ∑ f ∈ s, ‖(k f : X → ℂ) t‖ ^ 2 ≤ ‖(k i₀ : X → ℂ) t‖ ^ 2) := rfl
@[simp] theorem isMaximalHSupportInL2_iff {μ : Measure X} [IsFiniteMeasure μ] {i₀ : ι}
    {k : ι → Lp ℂ 2 μ} : IsMaximalHSupportInL2 μ i₀ k ↔ IsUnitalHSupportIn (l2Unit μ) i₀ k ∧
      k i₀ ∈ l2PointwiseCone μ ∧ ∀ s : Finset ι, i₀ ∉ s →
        ∀ᵐ t ∂μ, ∑ f ∈ s, ‖(k f : X → ℂ) t‖ ^ 2 ≤ ‖(k i₀ : X → ℂ) t‖ ^ 2 := Iff.rfl
theorem isMaximalHSupportInL2_iff_re_sq {μ : Measure X} [IsFiniteMeasure μ] {i₀ : ι}
    {k : ι → Lp ℂ 2 μ} : IsMaximalHSupportInL2 μ i₀ k ↔ IsUnitalHSupportIn (l2Unit μ) i₀ k ∧
      k i₀ ∈ l2PointwiseCone μ ∧ ∀ s : Finset ι, i₀ ∉ s →
        ∀ᵐ t ∂μ, ∑ f ∈ s, ((k f : X → ℂ) t).re ^ 2 ≤ ((k i₀ : X → ℂ) t).re ^ 2 := by
  rw [isMaximalHSupportInL2_iff]
  refine and_congr_right fun hk ↦ and_congr_right fun _ ↦ forall₂_congr fun s _ ↦ ?_
  have heq : ∀ᵐ t ∂μ, (∑ f ∈ s, ‖(k f : X → ℂ) t‖ ^ 2) = (∑ f ∈ s, ((k f : X → ℂ) t).re ^ 2) ∧
      ‖(k i₀ : X → ℂ) t‖ ^ 2 = ((k i₀ : X → ℂ) t).re ^ 2 := by
    filter_upwards [(ae_ball_iff s.countable_toSet).mpr fun f _ ↦
        (lp_star_eq_iff_ae_im_eq_zero (k f)).mp (hk.1.star_eq f),
      (lp_star_eq_iff_ae_im_eq_zero (k i₀)).mp (hk.1.star_eq i₀)] with t hs0 h0
    exact ⟨Finset.sum_congr rfl fun f hf ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hs0 f hf]; ring,
      by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, h0]; ring⟩
  exact ⟨fun h ↦ (heq.and h).mono fun _ ⟨⟨h1, h2⟩, h3⟩ ↦ h1 ▸ h2 ▸ h3,
    fun h ↦ (heq.and h).mono fun _ ⟨⟨h1, h2⟩, h3⟩ ↦ h1.symm ▸ h2.symm ▸ h3⟩

/-- Every maximal `H`-support in `L²(X, μ)` is automatically of type `2` (lines 3509–3511). -/
theorem IsMaximalHSupportInL2.isHSupportOfType_two {μ : Measure X} [IsFiniteMeasure μ]
    {i₀ : ι} {k : ι → Lp ℂ 2 μ} (hk : IsMaximalHSupportInL2 μ i₀ k) :
    IsHSupportOfType 2 (l2Unit μ) i₀ k := by
  classical
  have hnorm_sq : ∀ w : Lp ℂ 2 μ, ‖w‖ ^ 2 = ∫ t, ‖(w : X → ℂ) t‖ ^ 2 ∂μ := fun w ↦ by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner w w)]
    exact integral_congr_ae (ae_of_all _ fun t ↦ inner_self_eq_norm_sq (𝕜 := ℂ) ((w : X → ℂ) t))
  refine ⟨hk.1.1, summable_of_sum_le (c := 2 * ‖k i₀‖ ^ 2) (fun _ ↦ sq_nonneg _) fun s ↦ ?_⟩
  have hoff : ∑ f ∈ s.erase i₀, ‖k f‖ ^ 2 ≤ ‖k i₀‖ ^ 2 := by
    have hint : ∀ f ∈ s.erase i₀, Integrable (fun t ↦ ‖(k f : X → ℂ) t‖ ^ 2) μ := fun f _ ↦
      (Lp.memLp (k f)).integrable_norm_pow (by norm_num)
    rw [Finset.sum_congr rfl fun f _ ↦ hnorm_sq (k f), ← integral_finsetSum (s.erase i₀) hint,
      hnorm_sq (k i₀)]
    exact integral_mono_ae (integrable_finsetSum (s.erase i₀) hint)
      ((Lp.memLp (k i₀)).integrable_norm_pow (by norm_num))
      (hk.2.2 (s.erase i₀) (Finset.notMem_erase i₀ s))
  by_cases hmem : i₀ ∈ s
  · rw [← Finset.add_sum_erase s _ hmem]; linarith
  · rw [Finset.erase_eq_of_notMem hmem] at hoff; linarith [sq_nonneg ‖k i₀‖]

private lemma posSemidef_kronecker {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {B : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.kroneckerMap (· * ·) A B).PosSemidef := by
  let S := CFC.sqrt A; let R := CFC.sqrt B
  have hKK : (Matrix.kroneckerMap (· * ·) S R)ᴴ * Matrix.kroneckerMap (· * ·) S R =
      Matrix.kroneckerMap (· * ·) A B := by
    ext ⟨i, a⟩ ⟨j, c⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type, star_mul']
    have hmul : ∑ x : Fin n, ∑ y : Fin m, (star (S x i) * star (R y a)) * (S x j * R y c) =
        (∑ x : Fin n, star (S x i) * S x j) * (∑ y : Fin m, star (R y a) * R y c) := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul, show ∑ x : Fin n, star (S x i) * S x j = A i j by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using
          congrArg (fun M : Matrix _ _ ℂ ↦ M i j) (cfc_sqrt_conjTranspose_mul_self hA),
      show ∑ y : Fin m, star (R y a) * R y c = B a c by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using
          congrArg (fun M : Matrix _ _ ℂ ↦ M a c) (cfc_sqrt_conjTranspose_mul_self hB)]
  exact hKK ▸ Matrix.posSemidef_conjTranspose_mul_self _

/-- **Proposition `\label{tCRT1}`** (lines 3513–3605): if `k` is a maximal `H`-support in
`L²(X, μ)` and `T = T_k ∘ ι : C(X, ℂ) →L[ℂ] H`, then `T^{(∞)}(M(C(X))_+) ⊆ max c`, `T` is unital
positive, `μ' = k_e μ ∈ I_μ(X)_+` is a regular probability measure with `μ'{k_e = 0} = 0` and
`H`-support `k'_f = k_f / k_e` representing `T`, and `T` is nuclear with nuclear gauge `≤ ‖T_k‖₂`.
-/
theorem tCRT1 [TopologicalSpace X] [CompactSpace X] [T2Space X] [BorelSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H]
    (b : HilbertBasis ι ℂ H) (hb_star : ∀ f : ι, star (b f) = b f)
    {μ : Measure X} [IsProbabilityMeasure μ] [μ.Regular]
    {e : H} {i₀ : ι} (hi₀ : b i₀ = e)
    {k : ι → Lp ℂ 2 μ} (hk : IsMaximalHSupportInL2 μ i₀ k) :
    let T_k := supportOp b (star_l2Unit μ) norm_l2Unit_of_prob hk.1.1
    let T : C(X, ℂ) →L[ℂ] H := T_k.comp (ContinuousMap.toLp 2 μ ℂ)
    let μ' : Measure X := μ.withDensity (fun t ↦ ENNReal.ofReal ((k i₀ : X → ℂ) t).re)
    QuantumSet.map T.toLinearMap (continuousMatrixPosCone X) ⊆q
        maxQuantization hilbertPairing (hilbertCone e) ∧
    IsUnitalPositiveContinuousMap e T.toLinearMap ∧
    (∃ (_ : IsProbabilityMeasure μ') (_ : μ'.Regular),
      measureToHermitian μ' ∈ closedIdeal (measureToHermitian μ) ∧
      μ' {t : X | ((k i₀ : X → ℂ) t).re = 0} = 0 ∧
      ∃ (k' : ι → Lp ℂ 2 μ') (hk' : IsHSupportOn μ' i₀ k'),
        (∀ v : C(X, ℂ), T v = continuousSupportOp b hk' v) ∧
        k' i₀ = l2Unit μ' ∧
        ∀ f : ι, f ≠ i₀ →
          (k' f : X → ℂ) =ᵐ[μ'] fun t ↦
            ((((k f : X → ℂ) t).re / ((k i₀ : X → ℂ) t).re : ℝ) : ℂ)) ∧
    T ∈ TauCeti.nuclearOperators ℂ C(X, ℂ) H ∧
    TauCeti.nuclearGauge ℂ C(X, ℂ) H T ≤ ENNReal.ofReal T_k.hilbertSchmidtNorm := by
  classical
  intro T_k T μ'
  have he_star : star e = e := hi₀ ▸ hb_star i₀
  have he_norm : ‖e‖ = 1 := hi₀ ▸ b.orthonormal.1 i₀
  have hbo := orthonormal_iff_ite.mp b.orthonormal
  have hk_max_re := (isMaximalHSupportInL2_iff_re_sq.mp hk).2.2
  have hki₀_ae_nn : ∀ᵐ t ∂μ, 0 ≤ ((k i₀ : X → ℂ) t).re ∧ ((k i₀ : X → ℂ) t).im = 0 :=
    (mem_l2PointwiseCone_iff.mp hk.2.1).mono fun _ ht ↦
      ⟨(Complex.nonneg_iff.mp ht).1, (Complex.nonneg_iff.mp ht).2.symm⟩
  -- Part 1: T^{(∞)}(M(C(X))_+) ⊆ max c
  have hamp : QuantumSet.map T.toLinearMap (continuousMatrixPosCone X) ⊆q
      maxQuantization hilbertPairing (hilbertCone e) := by
    rintro n _ ⟨v, hv, rfl⟩
    rw [maxQuantization_def, mem_quantumPolar_iff]
    have hv_herm : vᴴ = v := (isQuantumCone_continuousMatrixPosCone X).hermitian hv
    have hTv_herm : (v.map T.toLinearMap)ᴴ = v.map T.toLinearMap := by
      ext i j; simp only [Matrix.conjTranspose_apply, Matrix.map_apply]
      have hij : star (v j i) = v i j := congrArg (fun M : Matrix _ _ C(X, ℂ) ↦ M i j) hv_herm
      change star (T_k (ContinuousMap.toLp 2 μ ℂ (v j i))) = T_k (ContinuousMap.toLp 2 μ ℂ (v i j))
      rw [← supportOp_star b hb_star, ← toLp_map_star, hij]
    refine ⟨hTv_herm, fun m y hy ↦ ?_⟩
    let ecomm := Equiv.prodComm (Fin n) (Fin m)
    rw [show matrixPairingProd hilbertPairing.flip y (v.map T.toLinearMap) =
        (matrixPairingProd hilbertPairing (v.map T.toLinearMap) y).submatrix
          ecomm.symm ecomm.symm by
      ext ⟨a, i⟩ ⟨c, j⟩; simp [matrixPairingProd_apply, LinearMap.flip_apply, ecomm],
      Matrix.posSemidef_submatrix_equiv]
    let Ms : Finset ι → Matrix (Fin n) (Fin n) H := fun s ↦
      Matrix.of fun i j ↦ ∑ f ∈ s, ⟪k f, ContinuousMap.toLp 2 μ ℂ (v i j)⟫_ℂ • b f
    have hM_tend : Tendsto Ms atTop (𝓝 (v.map T.toLinearMap)) := by
      change Tendsto (fun s i j ↦ Ms s i j) atTop (𝓝 fun i j ↦ T (v i j))
      rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
      exact hasSum_supportOp b (star_l2Unit μ) norm_l2Unit_of_prob hk.1.1
        (ContinuousMap.toLp 2 μ ℂ (v i j))
    have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) H ↦
        matrixPairingProd hilbertPairing M y) :=
      continuous_pi fun ⟨i, _⟩ ↦ continuous_pi fun ⟨j, _⟩ ↦
        continuous_const.inner ((continuous_apply j).comp (continuous_apply i))
    refine isClosed_setOfPred_posSemidef.mem_of_tendsto (hcont.continuousAt.tendsto.comp hM_tend)
      ((Filter.eventually_ge_atTop ({i₀} : Finset ι)).mono fun s hs ↦ ?_)
    change (matrixPairingProd hilbertPairing (Ms s) y).PosSemidef
    have hi₀_s : i₀ ∈ s := hs (Finset.mem_singleton_self i₀)
    let φs : X → H := fun t ↦ ∑ f ∈ s, (((k f : X → ℂ) t).re : ℂ) • b f
    have hφs_cone : ∀ᵐ t ∂μ, φs t ∈ hilbertCone e := by
      filter_upwards [hk_max_re (s.erase i₀) (Finset.notMem_erase i₀ s), hki₀_ae_nn]
        with t hle ⟨hnn, _⟩
      let w : H := ∑ f ∈ s.erase i₀, (((k f : X → ℂ) t).re : ℂ) • b f
      have hw_mem : w ∈ hilbertHermPerp e :=
        ⟨by simp only [w, star_sum, star_smul, Complex.star_def, Complex.conj_ofReal, hb_star],
         by simp only [w, inner_sum, inner_smul_right]
            exact Finset.sum_eq_zero fun f hf ↦ by
              rw [← hi₀, hbo i₀ f]; simp [Ne.symm (Finset.ne_of_mem_erase hf)]⟩
      have hw_sq : ‖w‖ ^ 2 = ∑ f ∈ s.erase i₀, ((k f : X → ℂ) t).re ^ 2 := by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
        simp only [w, inner_sum, sum_inner, inner_smul_left, inner_smul_right, map_sum]
        refine Finset.sum_congr rfl fun f hf ↦ ?_
        rw [Finset.sum_eq_single f (fun g _ hgf ↦ by rw [hbo g f]; simp [hgf])
          (fun h ↦ absurd hf h), hbo f f]; simp [sq]
      rw [show φs t = w + (((k i₀ : X → ℂ) t).re : ℂ) • e by
        dsimp only [φs, w]; rw [← Finset.add_sum_erase s _ hi₀_s, hi₀, add_comm], Complex.coe_smul]
      exact add_smul_unit_mem_hilbertCone he_star he_norm hw_mem
        ((sq_le_sq₀ (norm_nonneg _) hnn).mp (hw_sq ▸ hle))
    have hint_f : ∀ (i j : Fin n) (a c : Fin m) (f : ι),
        Integrable (fun t ↦ v i j t * ((((k f : X → ℂ) t).re : ℂ) * hilbertPairing (b f) (y a c)))
          μ := fun i j a c f ↦
      ((Complex.ofRealCLM.integrable_comp
        (Complex.reCLM.integrable_comp ((Lp.memLp (k f)).integrable one_le_two))).mul_const _
        ).bdd_mul (v i j).continuous.aestronglyMeasurable
          (ae_of_all _ fun t ↦ (v i j).norm_coe_le_norm t)
    have hsplit_φ : ∀ (i j : Fin n) (a c : Fin m),
        (fun t ↦ v i j t * hilbertPairing (φs t) (y a c)) = fun t ↦
          ∑ f ∈ s, v i j t * ((((k f : X → ℂ) t).re : ℂ) * hilbertPairing (b f) (y a c)) :=
      fun i j a c ↦ funext fun t ↦ by simp [φs, map_sum, Finset.mul_sum]
    have hMs_entry : ∀ (i j : Fin n) (a c : Fin m),
        matrixPairingProd hilbertPairing (Ms s) y (i, a) (j, c) =
          ∫ t, v i j t * hilbertPairing (φs t) (y a c) ∂μ := fun i j a c ↦ by
      rw [hsplit_φ, integral_finsetSum s fun f _ ↦ hint_f i j a c f]
      simp only [matrixPairingProd_apply, Ms, Matrix.of_apply, map_sum, map_smul,
        LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [L2.inner_def, ← integral_mul_const]
      refine integral_congr_ae ?_
      filter_upwards [(lp_star_eq_iff_ae_im_eq_zero (k f)).mp (hk.1.1.star_eq f),
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (v i j)] with t him hvt
      have hkf_eq : (k f : X → ℂ) t = (((k f : X → ℂ) t).re : ℂ) := Complex.ext rfl him
      rw [hvt, hkf_eq, RCLike.inner_apply', starRingEnd_apply]; simp; ring
    have hMs_herm : (matrixPairingProd hilbertPairing (Ms s) y).IsHermitian := by
      have hM_h : (Ms s)ᴴ = Ms s := by
        ext i j; simp only [Ms, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum, star_smul,
          hb_star]
        have hij : star (v j i) = v i j := congrArg (fun M : Matrix _ _ C(X, ℂ) ↦ M i j) hv_herm
        exact Finset.sum_congr rfl fun f _ ↦ by
          rw [← hij, toLp_map_star, inner_star_right, hk.1.1.star_eq f]
      change (matrixPairingProd hilbertPairing (Ms s) y)ᴴ = _
      rw [← isDualStarPair_hilbertPairing.matrixPairingProd_conjTranspose_conjTranspose, hM_h, hy.1]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨hMs_herm, fun ξ ↦ ?_⟩
    let qf : X → ℂ := fun t ↦ star ξ ⬝ᵥ ((Matrix.kroneckerMap (· * ·)
      (Matrix.of fun i j ↦ v i j t) (Matrix.of fun a c ↦ hilbertPairing (φs t) (y a c))) *ᵥ ξ)
    have hquad_int : star ξ ⬝ᵥ ((matrixPairingProd hilbertPairing (Ms s) y) *ᵥ ξ) =
        ∫ t, qf t ∂μ := by
      have hint_φ : ∀ p q : Fin n × Fin m, Integrable (fun t ↦ (star (ξ p) * ξ q) *
          (v p.1 q.1 t * hilbertPairing (φs t) (y p.2 q.2))) μ := fun p q ↦
        (hsplit_φ p.1 q.1 p.2 q.2 ▸ integrable_finsetSum s fun f _ ↦
          hint_f p.1 q.1 p.2 q.2 f).const_mul _
      have hlhs : star ξ ⬝ᵥ ((matrixPairingProd hilbertPairing (Ms s) y) *ᵥ ξ) =
          ∑ p : Fin n × Fin m, ∫ t, ∑ q : Fin n × Fin m,
            (star (ξ p) * ξ q) * (v p.1 q.1 t * hilbertPairing (φs t) (y p.2 q.2)) ∂μ := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun q _ ↦ hint_φ p q]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [hMs_entry p.1 q.1 p.2 q.2, ← integral_mul_const, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
      rw [hlhs, ← integral_finsetSum Finset.univ fun p _ ↦
        integrable_finsetSum Finset.univ fun q _ ↦ hint_φ p q]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      simp only [qf, dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.kroneckerMap_apply,
        Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hae_nn : ∀ᵐ t ∂μ, 0 ≤ qf t := by
      filter_upwards [hφs_cone] with t ht
      let e1 : Fin m ≃ Fin 1 × Fin m := ⟨fun a ↦ (0, a), fun p ↦ p.2, fun _ ↦ rfl,
        fun ⟨a, _⟩ ↦ by fin_cases a; rfl⟩
      have hYt : (Matrix.of fun a c ↦ hilbertPairing (φs t) (y a c)).PosSemidef := by
        rw [show (Matrix.of fun a c ↦ hilbertPairing (φs t) (y a c)) =
            (matrixPairingProd hilbertPairing (Matrix.of fun (_ _ : Fin 1) ↦ φs t) y).submatrix
              e1 e1 by ext a c; simp [e1, matrixPairingProd_apply],
          Matrix.posSemidef_submatrix_equiv]
        exact hy.2 1 (Matrix.of fun (_ _ : Fin 1) ↦ φs t) ht
      exact (posSemidef_kronecker (hv t) hYt).dotProduct_mulVec_nonneg ξ
    rw [hquad_int, integral_congr_ae (hae_nn.mono fun t ht ↦
        (Complex.ext rfl (Complex.nonneg_iff.mp ht).2.symm : qf t = ((qf t).re : ℂ))),
      integral_complex_ofReal, Complex.nonneg_iff]
    exact ⟨integral_nonneg_of_ae (hae_nn.mono fun _ ht ↦ (Complex.nonneg_iff.mp ht).1), rfl⟩
  have hT_unital : IsUnitalPositiveContinuousMap e T.toLinearMap := by
    refine ⟨fun v hv ↦ ?_, by
      change T_k (ContinuousMap.toLp 2 μ ℂ 1) = e; rw [toLp_one_eq_l2Unit]
      exact supportOp_unit_of_unital b (star_l2Unit μ) norm_l2Unit_of_prob hi₀ hk.1⟩
    have hmin := maxQuantization_subset_minQuantization isDualStarPair_hilbertPairing
      isDualPair_hilbertPairing.2 (isUnitalCone_hilbertCone he_star he_norm) 1
      (hamp 1 ⟨Matrix.of fun (_ _ : Fin 1) ↦ v,
        (levelOneSlice_continuousMatrixPosCone X ▸ hv :
          v ∈ levelOneSlice (continuousMatrixPosCone X)), rfl⟩)
    rw [← levelOneSlice_minQuantization_eq (isUnitalCone_hilbertCone he_star he_norm)
        (isArchimedeanCone_hilbertCone he_star he_norm)
        (fun hneg ↦ by
          have h0 := isSeparatedCone_hilbertCone.2 e
            (isUnitalCone_hilbertCone he_star he_norm).unit_mem hneg
          simp [h0] at he_norm)
        (fun σ hσ ↦ let ⟨w, ⟨_, hp⟩, _⟩ := hilbertCone_coneStateSpace_eq_paired he_star he_norm hσ
          ⟨w, hp⟩), mem_levelOneSlice_iff]
    exact (show (Matrix.of fun (_ _ : Fin 1) ↦ v).map T.toLinearMap =
      Matrix.of fun (_ _ : Fin 1) ↦ T v by ext i j; rfl) ▸ hmin
  have hki₀_meas : Measurable (fun t ↦ ENNReal.ofReal ((k i₀ : X → ℂ) t).re) :=
    ENNReal.measurable_ofReal.comp
      (Complex.measurable_re.comp (Lp.stronglyMeasurable (k i₀)).measurable)
  have hμ'_prob : IsProbabilityMeasure μ' := ⟨by
    have h1 := congrArg Complex.re (by simpa [inner_l2Unit_eq_integral] using hk.1.2.1)
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm
      ((Lp.memLp (k i₀)).integrable one_le_two), Complex.one_re] at h1
    have hint_re : Integrable (fun t ↦ ((k i₀ : X → ℂ) t).re) μ :=
      Complex.reCLM.integrable_comp ((Lp.memLp (k i₀)).integrable one_le_two)
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint_re (hki₀_ae_nn.mono fun _ h ↦ h.1),
      show ∫ t, ((k i₀ : X → ℂ) t).re ∂μ = 1 from h1, ENNReal.ofReal_one]⟩
  have hμ'_ac : μ' ≪ μ := withDensity_absolutelyContinuous μ _
  have hμ'_reg : μ'.Regular := hμ'_ac.regular
  have hμ'_id : measureToHermitian μ' ∈ closedIdeal (measureToHermitian μ) := by
    rw [mem_closedIdeal_iff_variation_ac, coe_measureToHermitian, Measure.variation_toSignedMeasure]
    exact hμ'_ac
  have hμ'_zero : μ' {t : X | ((k i₀ : X → ℂ) t).re = 0} = 0 := by
    have hZ : MeasurableSet {t : X | ((k i₀ : X → ℂ) t).re = 0} :=
      measurableSet_eq_fun (Complex.measurable_re.comp (Lp.stronglyMeasurable (k i₀)).measurable)
        measurable_const
    rw [MeasureTheory.withDensity_apply _ hZ, setLIntegral_congr_fun hZ (g := fun _ ↦ 0)
      fun t ht ↦ by simp [show ((k i₀ : X → ℂ) t).re = 0 from ht], lintegral_zero]
  let gf : ι → X → ℂ := fun f t ↦
    if f = i₀ then 1 else ((((k f : X → ℂ) t).re / ((k i₀ : X → ℂ) t).re : ℝ) : ℂ)
  have hgf_ae_bd : ∀ f : ι, ∀ᵐ t ∂μ', ‖gf f t‖ ≤ 1 := fun f ↦ by
    by_cases hf : f = i₀
    · simp [gf, hf]
    · have hmax1 : ∀ᵐ t ∂μ, ((k f : X → ℂ) t).re ^ 2 ≤ ((k i₀ : X → ℂ) t).re ^ 2 := by
        simpa using hk_max_re {f} (Finset.notMem_singleton.mpr (Ne.symm hf))
      filter_upwards [hμ'_ac hmax1, hμ'_ac hki₀_ae_nn, compl_mem_ae_iff.mpr hμ'_zero]
        with t hsq ⟨hnn, _⟩ hne
      have hpos : 0 < ((k i₀ : X → ℂ) t).re := lt_of_le_of_ne hnn (Ne.symm hne)
      simp only [gf, hf, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hpos]
      exact (div_le_one hpos).mpr ((sq_le_sq₀ (abs_nonneg _) hnn).mp (by simpa [sq_abs] using hsq))
  have hgf_mem : ∀ f : ι, MemLp (gf f) 2 μ' := fun f ↦ by
    refine MemLp.of_bound ?_ 1 (hgf_ae_bd f)
    by_cases hf : f = i₀
    · simp only [gf, hf, ↓reduceIte]; exact aestronglyMeasurable_const
    · have hm : Measurable (gf f) := by
        simp only [gf, hf, ↓reduceIte]
        exact Complex.continuous_ofReal.measurable.comp
          ((Complex.measurable_re.comp (Lp.stronglyMeasurable (k f)).measurable).div
            (Complex.measurable_re.comp (Lp.stronglyMeasurable (k i₀)).measurable))
      exact hm.aestronglyMeasurable
  let k' : ι → Lp ℂ 2 μ' := fun f ↦ (hgf_mem f).toLp (gf f)
  have hk'_i₀ : k' i₀ = l2Unit μ' := by
    ext1; filter_upwards [(hgf_mem i₀).coeFn_toLp, coeFn_l2Unit μ'] with t h1 h2
    rw [h1, h2]; simp [gf]
  have hk'_inner : ∀ (f : ι) (v : C(X, ℂ)),
      ⟪k' f, ContinuousMap.toLp 2 μ' ℂ v⟫_ℂ = ⟪b f, T v⟫_ℂ := fun f v ↦ by
    have hmul_int : ∀ (w : X → ℂ),
        ∫ t, w t ∂μ' = ∫ t, (((k i₀ : X → ℂ) t).re : ℂ) * w t ∂μ := fun w ↦ by
      rw [integral_withDensity_eq_integral_toReal_smul hki₀_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) w]
      exact integral_congr_ae (hki₀_ae_nn.mono fun t ⟨hnn, _⟩ ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal hnn, Complex.real_smul])
    change ⟪k' f, ContinuousMap.toLp 2 μ' ℂ v⟫_ℂ = ⟪b f, T_k (ContinuousMap.toLp 2 μ ℂ v)⟫_ℂ
    rw [inner_basis_supportOp, L2.inner_def, L2.inner_def,
      integral_congr_ae (((hgf_mem f).coeFn_toLp.and (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
        μ' v)).mono fun t ⟨h1, h2⟩ ↦ by rw [h1, h2]), hmul_int]
    refine integral_congr_ae ?_
    by_cases hf : f = i₀
    · subst hf
      filter_upwards [hki₀_ae_nn, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ v]
        with t ⟨_, him⟩ hv_μ
      have hkf_eq : (k f : X → ℂ) t = (((k f : X → ℂ) t).re : ℂ) := Complex.ext rfl him
      rw [hv_μ, hkf_eq, RCLike.inner_apply', RCLike.inner_apply']; simp [gf]
    · have hmax1 : ∀ᵐ t ∂μ, ((k f : X → ℂ) t).re ^ 2 ≤ ((k i₀ : X → ℂ) t).re ^ 2 := by
        simpa using hk_max_re {f} (Finset.notMem_singleton.mpr (Ne.symm hf))
      filter_upwards [(lp_star_eq_iff_ae_im_eq_zero (k f)).mp (hk.1.1.star_eq f), hmax1,
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ v] with t him hsq hv_μ
      have hkf_eq : (k f : X → ℂ) t = (((k f : X → ℂ) t).re : ℂ) := Complex.ext rfl him
      rw [hv_μ, hkf_eq, show gf f t = ((((k f : X → ℂ) t).re / ((k i₀ : X → ℂ) t).re : ℝ) : ℂ) by
          simp [gf, hf], RCLike.inner_apply', RCLike.inner_apply',
        Complex.conj_ofReal, Complex.conj_ofReal]
      by_cases h0 : ((k i₀ : X → ℂ) t).re = 0
      · have hf0 : ((k f : X → ℂ) t).re = 0 := by nlinarith
        rw [h0, hf0]; simp
      · rw [← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ h0]
  have hk' : IsHSupportOn μ' i₀ k' := by
    rw [isHSupportOn_iff_finset_sum]
    refine ⟨fun f ↦ (lp_star_eq_iff_ae_im_eq_zero (k' f)).mpr <|
        (hgf_mem f).coeFn_toLp.mono fun t ht ↦ by rw [ht]; dsimp only [gf]; split_ifs <;> simp,
      fun f ↦ ((hgf_mem f).coeFn_toLp.and (hgf_ae_bd f)).mono fun _ ⟨h1, h2⟩ ↦ h1 ▸ h2,
      hk'_i₀, fun f hf ↦ by
        rw [← inner_conj_symm, ← toLp_one_eq_l2Unit, hk'_inner f 1, show T 1 = e from hT_unital.2,
          ← hi₀, b.orthonormal.2 hf, map_zero],
      fun v hv s hi₀_s ↦ ?_⟩
    have hTv := (mem_hilbertCone_iff_projPerp he_star he_norm).mp (hT_unital.1 v hv)
    have hTv_star : star (T v) = T v := hTv.1
    have hre_inner : ∀ f ∈ s, (⟪k' f, ContinuousMap.toLp 2 μ' ℂ v⟫_ℂ).re ^ 2 =
        ‖⟪b f, projPerp e (T v)⟫_ℂ‖ ^ 2 := fun f hf ↦ by
      have hinner : ⟪b f, projPerp e (T v)⟫_ℂ = ⟪b f, T v⟫_ℂ := by
        rw [projPerp_apply, inner_sub_right, inner_smul_right, ← hi₀,
          b.orthonormal.2 (fun h : f = i₀ ↦ hi₀_s (h ▸ hf)), mul_zero, sub_zero]
      rw [hk'_inner f v, hinner,
        show ⟪b f, T v⟫_ℂ = ((⟪b f, T v⟫_ℂ).re : ℂ) from
          (inner_eq_re_of_hermitian hTv_star (hb_star f)).symm,
        Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_congr rfl hre_inner, hk'_inner i₀ v, hi₀]
    exact (b.orthonormal.sum_inner_products_le (projPerp e (T v))).trans
      ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hTv.2)).mpr hTv.2)
  have hgauge : TauCeti.nuclearGauge ℂ C(X, ℂ) H T ≤ ENNReal.ofReal T_k.hilbertSchmidtNorm := by
    simpa [T, measure_univ] using nuclearGauge_comp_toLp_le_of_isHilbertSchmidt μ
      ((remHSop_isHilbertSchmidt_iff b (star_l2Unit μ) norm_l2Unit_of_prob hk.1.1).mpr
        hk.isHSupportOfType_two)
  exact ⟨hamp, hT_unital, ⟨hμ'_prob, hμ'_reg, hμ'_id, hμ'_zero, k', hk',
    fun v ↦ b.repr.injective (by
      ext f; rw [b.repr_apply_apply, b.repr_apply_apply, inner_basis_continuousSupportOp,
        hk'_inner]),
    hk'_i₀, fun f hf ↦ ((hgf_mem f).coeFn_toLp).mono fun t ht ↦ by
      change (k' f : X → ℂ) t = _ at ht; simpa [gf, hf] using ht⟩,
    TauCeti.nuclearGauge_lt_top_iff.mp (hgauge.trans_lt ENNReal.ofReal_lt_top), hgauge⟩
end MaximalHSupportInL2

end
end Papers.arxiv_1811_01170
