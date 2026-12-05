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

public import Papers.arxiv_1811_01170.L2UnitalSpace
public import Papers.arxiv_1811_01170.MeasuredStateSpace
public import Papers.arxiv_1811_01170.RadonPietsch

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Unital Radon Measures on the State Space `X = S(c)` (Section 5.2)

Formalization of Section 5.2 (and lines 4621–4629 concluding Section 5.1) of Anar Dosi,
*Separable morphisms of operator Hilbert systems, Pietsch factorizations and entanglement breaking
maps* (`arXiv:1811.01170v1`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `exists_unitalMeasure_of_mem_unitalRadonCharges`, `convex_unitalRadonCharges`,
  `unitalRadonCharges_characterizations`: convexity and polar coset characterizations
  `U(X) = 𝒫(X) ∩ (δ_e + H^⊥) = ℳ(X)_+ ∩ (δ_e + H^⊥) = ℳ(X)_+ ∩ (δ_e + H^⊥_h)`.
* `lpTwoToLpOne`, `lpTwoToRadon`, `stateSpaceToL2`, `stateSpaceL2RangeClosure`,
  `stateSpaceL2Proj`, `stateSpaceL2RangePerpUnit`, `stateSpaceL2RangeHermPerpUnit`: Radon
  embedding `η ↦ η μ` on `(L²(X, μ), u)` (from `L2UnitalSpace`), unital `*`-map
  `ι : H →L[ℂ] L²(X, μ)`, projection `P` onto `ι(H)⁻`, and `L²(X, μ) ∩ H^⊥ = ι(H)^⊥`.
* `aestronglyMeasurable_ofConj_on_stateSpace`, `lemUTM11`,
  `norm_adjoint_stateSpaceToL2_le_integral`: Bochner integrability of `t ↦ η(t) t` on arbitrary
  complete Hilbert `*`-spaces `H`, Lemma `\label{lemUTM11}`, and the norm chain remark.
* `measureHilbertCone`, `lemUTM2`, `thUTM1`, `remUTM1`, `remUTM1_of_mem_rangeClosure`,
  `remUTM1_counterexample`, `massDensityL2`, `massProjPerpL2`, `corUTM1`, `corUTM21`, `corUTM2`:
  Lemma `\label{lemUTM2}`, Theorem `\label{thUTM1}`, Remark `\label{remUTM1}`, and Corollaries
  `\label{corUTM1}`, `\label{corUTM21}`, `\label{corUTM2}`.

## Formalization notes

* In `arXiv:1811.01170v1`, Remark `\label{remUTM1}` (`main.tex`, lines 4961–4968), `ι*(η) = s ∈ X`
  for `η ∈ L²(X, μ)_h` implies `P η = η₀ + u` (`η = η₀ + u + (1 - P) η`, cf. lines 4994–5000) with
  `η₀ ∈ im(P)_h^u` and `ι*(η₀) = s₀` (`remUTM1`), and `η = η₀ + u` holds verbatim on `η ∈ ι(H)⁻`
  (`remUTM1_of_mem_rangeClosure`), whereas adding `0 ≠ ξ ∈ ι(H)_h^⊥` breaks unprojected `η = η₀ + u`
  (`remUTM1_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_1811_01170

open MeasureTheory ContinuousLinearMap Set Filter
open scoped ComplexConjugate ComplexOrder ENNReal NNReal InnerProductSpace Pointwise Topology
open scoped Papers.arxiv_1811_01170

noncomputable section

/-! ### 1. Characterizations of Unital Radon Measures `U(X)` (lines 4621–4629) -/

section UnitalMeasureCharacterizations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H] [CompleteSpace H]
variable {e : H} [IsHilbertUnit e]

theorem IsUnitalMeasure.isProbabilityMeasure {μ : Measure (HilbertStateSpace e)}
    (hμ : IsUnitalMeasure e μ) : IsProbabilityMeasure μ := (isUnitalMeasure_iff.mp hμ).1

theorem IsUnitalMeasure.regular {μ : Measure (HilbertStateSpace e)}
    (hμ : IsUnitalMeasure e μ) : μ.Regular := (isUnitalMeasure_iff.mp hμ).2.1

theorem IsUnitalMeasure.integral_stateSpaceRep {μ : Measure (HilbertStateSpace e)}
    (hμ : IsUnitalMeasure e μ) (ζ : H) :
    ∫ t : HilbertStateSpace e, stateSpaceRep e ζ t ∂μ = ⟪e, ζ⟫_ℂ :=
  (isUnitalMeasure_iff.mp hμ).2.2 ζ

/-- Every `μ₀ ∈ U(X)` is represented by a regular Borel probability measure `μ` satisfying
`IsUnitalMeasure e μ`. -/
theorem exists_unitalMeasure_of_mem_unitalRadonCharges
    {μ₀ : RadonCharge (HilbertStateSpace e)} (hμ₀ : μ₀ ∈ unitalRadonCharges e) :
    ∃ (μ : Measure (HilbertStateSpace e)) (hμ : IsUnitalMeasure e μ),
      (let _prob := hμ.isProbabilityMeasure; let _reg := hμ.regular; measureToRadon μ) = μ₀ := by
  obtain ⟨μ, hprob, hreg, rfl⟩ := exists_probMeasure_of_mem_probRadonCharges hμ₀.1
  exact ⟨μ, (measureToRadon_mem_unitalRadonCharges_iff μ).mp hμ₀, rfl⟩

/-- `μ ∈ U(X)` iff `μ ∈ 𝒫(X)` and `μ - δ_e ∈ H^⊥` (lines 4621–4623). -/
theorem mem_unitalRadonCharges_iff_sub_dirac_mem_polar {μ : RadonCharge (HilbertStateSpace e)} :
    μ ∈ unitalRadonCharges e ↔ μ ∈ probRadonCharges (HilbertStateSpace e) ∧
      μ - diracRadon (HilbertStateSpace.unitState e) ∈ hilbertPolar e := by
  rw [mem_unitalRadonCharges_iff, ← stateSpaceRepDual_eq_zero_iff, map_sub,
    stateSpaceRepDual_diracRadon, HilbertStateSpace.unitState_toConjHilbert, sub_eq_zero]

/-- Convexity of `U(X) ⊆ 𝒫(X)` (lines 4623–4624). -/
theorem convex_unitalRadonCharges : Convex ℝ (unitalRadonCharges e) := by
  intro μ₁ h₁ μ₂ h₂ a b ha hb hab
  refine ⟨⟨⟨?_, fun f hf ↦ ?_⟩, ?_⟩, ?_⟩
  · rw [map_add, radonStar_real_smul, radonStar_real_smul, h₁.1.1.1, h₂.1.1.1]
  · rw [← Complex.coe_smul, ← Complex.coe_smul, map_add, map_smul, map_smul, add_apply,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    have hp₁ := Complex.nonneg_iff.mp (h₁.1.1.2 f hf)
    have hp₂ := Complex.nonneg_iff.mp (h₂.1.1.2 f hf)
    refine Complex.nonneg_iff.mpr ⟨?_, ?_⟩
    · rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      exact add_nonneg (mul_nonneg ha hp₁.1) (mul_nonneg hb hp₂.1)
    · rw [Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, ← hp₁.2, ← hp₂.2,
        mul_zero, mul_zero, add_zero]
  · rw [← Complex.coe_smul, ← Complex.coe_smul, map_add, map_smul, map_smul, add_apply,
      smul_apply, smul_apply, h₁.1.2, h₂.1.2, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← Complex.ofReal_add, hab, Complex.ofReal_one]
  · rw [← Complex.coe_smul, ← Complex.coe_smul, map_add, map_smul, map_smul, h₁.2, h₂.2,
      ← add_smul, ← Complex.ofReal_add, hab, Complex.ofReal_one, one_smul]

/-- Coset characterizations of `U(X)` from lines 4621–4629 (using Corollary `\ref{corDL1}`):
`U(X) = 𝒫(X) ∩ (δ_e + H^⊥) = ℳ(X)_+ ∩ (δ_e + H^⊥) = ℳ(X)_+ ∩ (δ_e + (H^⊥ ∩ ℳ(X)_h))`. -/
theorem unitalRadonCharges_characterizations :
    let δe := diracRadon (HilbertStateSpace.unitState e)
    unitalRadonCharges e =
      probRadonCharges (HilbertStateSpace e) ∩ (δe +ᵥ (hilbertPolar e : Set _)) ∧
    unitalRadonCharges e =
      positiveRadonCharges (HilbertStateSpace e) ∩ (δe +ᵥ (hilbertPolar e : Set _)) ∧
    unitalRadonCharges e = positiveRadonCharges (HilbertStateSpace e) ∩
      (δe +ᵥ {ν : RadonCharge (HilbertStateSpace e) | ν ∈ hilbertPolar e ∧ radonStar ν = ν}) := by
  intro δe
  have hst_sub {ν : RadonCharge (HilbertStateSpace e)}
      (hpos : δe + ν ∈ positiveRadonCharges (HilbertStateSpace e)) : radonStar ν = ν := by
    have hst : radonStar (δe + ν) = δe + ν := hpos.1
    rw [map_add, radonStar_diracRadon] at hst; exact add_left_cancel hst
  have h1 : unitalRadonCharges e =
      probRadonCharges (HilbertStateSpace e) ∩ (δe +ᵥ (hilbertPolar e : Set _)) := by
    ext μ; rw [mem_unitalRadonCharges_iff_sub_dirac_mem_polar]
    refine ⟨fun ⟨hp, hpol⟩ ↦ ⟨hp, μ - δe, hpol, by simp [vadd_eq_add]⟩, ?_⟩
    rintro ⟨hp, ν, hν, rfl⟩; refine ⟨hp, ?_⟩
    change (δe + ν) - δe ∈ hilbertPolar e; rwa [add_sub_cancel_left]
  have h2 : probRadonCharges (HilbertStateSpace e) ∩ (δe +ᵥ (hilbertPolar e : Set _)) =
      positiveRadonCharges (HilbertStateSpace e) ∩
        (δe +ᵥ {ν : RadonCharge (HilbertStateSpace e) | ν ∈ hilbertPolar e ∧ radonStar ν = ν}) := by
    ext μ; refine ⟨fun ⟨⟨hpos, _⟩, ν, hν, hμ⟩ ↦ ?_, ?_⟩
    · subst hμ; exact ⟨hpos, ν, ⟨hν, hst_sub hpos⟩, rfl⟩
    · rintro ⟨hpos, ν, ⟨hν, _⟩, rfl⟩; refine ⟨⟨hpos, ?_⟩, ν, hν, rfl⟩
      have hν1 : toDualRadonEquiv ν 1 = 0 := by
        rw [← stateSpaceRep_unit (e := e)]; exact mem_hilbertPolar_iff.mp hν e
      change toDualRadonEquiv (δe + ν) 1 = 1
      rw [map_add, add_apply, toDualRadonEquiv_diracRadon_apply, ContinuousMap.one_apply, hν1,
        add_zero]
  have h3 : positiveRadonCharges (HilbertStateSpace e) ∩ (δe +ᵥ (hilbertPolar e : Set _)) =
      positiveRadonCharges (HilbertStateSpace e) ∩
        (δe +ᵥ {ν : RadonCharge (HilbertStateSpace e) | ν ∈ hilbertPolar e ∧ radonStar ν = ν}) := by
    ext μ; refine ⟨?_, fun ⟨hp, ν, ⟨hν, _⟩, hμ⟩ ↦ ⟨hp, ν, hν, hμ⟩⟩
    rintro ⟨hp, ν, hν, rfl⟩; exact ⟨hp, ν, ⟨hν, hst_sub hp⟩, rfl⟩
  exact ⟨h1, h1.trans (h2.trans h3.symm), h1.trans h2⟩

end UnitalMeasureCharacterizations

/-! ### 2. Unital Hilbert `*`-Space `L²(X, μ)`, Embedding `η ↦ η μ`, `ι`, and `P` -/

/-- Continuous inclusion `L²(X, μ) →L[ℂ] L¹(X, μ)` on a finite measure space (lines 4635–4636). -/
def lpTwoToLpOne {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 1 μ :=
  LinearMap.mkContinuous
    { toFun η := ((Lp.memLp η).mono_exponent one_le_two).toLp η
      map_add' η₁ η₂ := by
        ext1; filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (η₁ + η₂)).mono_exponent one_le_two),
          Lp.coeFn_add η₁ η₂,
          Lp.coeFn_add (((Lp.memLp η₁).mono_exponent one_le_two).toLp η₁)
            (((Lp.memLp η₂).mono_exponent one_le_two).toLp η₂),
          MemLp.coeFn_toLp ((Lp.memLp η₁).mono_exponent one_le_two),
          MemLp.coeFn_toLp ((Lp.memLp η₂).mono_exponent one_le_two)] with x h1 h2 h3 h4 h5
        rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5]
      map_smul' c η := by
        ext1; filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • η)).mono_exponent one_le_two),
          Lp.coeFn_smul c η, Lp.coeFn_smul c (((Lp.memLp η).mono_exponent one_le_two).toLp η),
          MemLp.coeFn_toLp ((Lp.memLp η).mono_exponent one_le_two)] with x h1 h2 h3 h4
        rw [h1, h2, RingHom.id_apply, h3, Pi.smul_apply, Pi.smul_apply, h4] }
    (Real.sqrt (μ.real Set.univ)) fun η ↦ by
      let u1 : Lp ℝ 2 μ := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) (1 : ℝ)
      let nη : Lp ℝ 2 μ := (Lp.memLp η).norm.toLp (fun x ↦ ‖(η : X → ℂ) x‖)
      have hcoe : ((((Lp.memLp η).mono_exponent one_le_two).toLp η : Lp ℂ 1 μ) : X → ℂ) =ᵐ[μ] η :=
        MemLp.coeFn_toLp ((Lp.memLp η).mono_exponent one_le_two)
      have hl1 : ‖(((Lp.memLp η).mono_exponent one_le_two).toLp η : Lp ℂ 1 μ)‖ =
          ∫ x, ‖(η : X → ℂ) x‖ ∂μ :=
        (L1.norm_eq_integral_norm _).trans
          (integral_congr_ae (hcoe.mono fun _ hx ↦ congrArg norm hx))
      have hcs : ∫ x, ‖(η : X → ℂ) x‖ ∂μ = ⟪u1, nη⟫_ℝ := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ)
          (hμs := measure_ne_top μ _) (c := (1 : ℝ)), (Lp.memLp η).norm.coeFn_toLp] with x hu hn
        dsimp only [u1, nη]; rw [hu, hn]; simp
      have hu1_norm : ‖u1‖ = Real.sqrt (μ.real Set.univ) := by
        rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul,
          ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow]
      have hnη_norm : ‖nη‖ = ‖η‖ := by
        rw [Lp.norm_toLp, eLpNorm_norm (η : X → ℂ) (Lp.aestronglyMeasurable η), Lp.norm_def]
      change ‖(((Lp.memLp η).mono_exponent one_le_two).toLp η : Lp ℂ 1 μ)‖ ≤ _
      rw [hl1, hcs]; exact (real_inner_le_norm u1 nη).trans_eq (by rw [hu1_norm, hnη_norm])

/-- Canonical Radon-charge embedding `L²(X, μ) →L[ℂ] ℳ(X)` sending `η ↦ η μ` (lines 4643–4655). -/
def lpTwoToRadon {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular] : Lp ℂ 2 μ →L[ℂ] RadonCharge X :=
  (lpOneToRadon μ).toContinuousLinearMap.comp (lpTwoToLpOne μ)

theorem lpTwoToRadon_apply {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular] (η : Lp ℂ 2 μ) :
    lpTwoToRadon μ η = lpOneToRadon μ (lpTwoToLpOne μ η) := rfl

/-- Normalized `L²`-indicator `s' = μ({s})⁻¹ [s] ∈ L²(X, μ)_h` of a `μ`-mass `s ∈ X`. -/
def massDensityL2 {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (s : X) : Lp ℂ 2 μ :=
  ((μ.real {s})⁻¹ : ℂ) •
    indicatorConstLp 2 (s := {s}) isClosed_singleton.measurableSet (measure_ne_top μ {s}) (1 : ℂ)

theorem massDensityL2_def {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] (s : X) :
    massDensityL2 μ s = ((μ.real {s})⁻¹ : ℂ) • indicatorConstLp 2 (s := {s})
      isClosed_singleton.measurableSet (measure_ne_top μ {s}) (1 : ℂ) := rfl

section LpTwoRadonAPI

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [BorelSpace X] in
theorem coeFn_lpTwoToLpOne (μ : Measure X) [IsFiniteMeasure μ] (η : Lp ℂ 2 μ) :
    (lpTwoToLpOne μ η : X → ℂ) =ᵐ[μ] η :=
  MemLp.coeFn_toLp ((Lp.memLp η).mono_exponent one_le_two)

omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [BorelSpace X] in
theorem norm_lpTwoToLpOne_le (μ : Measure X) [IsFiniteMeasure μ] (η : Lp ℂ 2 μ) :
    ‖lpTwoToLpOne μ η‖ ≤ Real.sqrt (μ.real Set.univ) * ‖η‖ := by
  refine ((lpTwoToLpOne μ).le_opNorm η).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg η))
  unfold lpTwoToLpOne; exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [BorelSpace X] in
theorem norm_sq_l2Unit (μ : Measure X) [IsFiniteMeasure μ] : ‖l2Unit μ‖ ^ 2 = μ.real Set.univ := by
  rw [norm_l2Unit, Real.sq_sqrt measureReal_nonneg]

/-- `u = l2Unit μ` is a Hermitian unit vector in `L²(X, μ)` when `μ` is a probability measure. -/
instance instIsHilbertUnitL2Unit {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] :
    IsHilbertUnit (l2Unit μ) := ⟨star_l2Unit μ, norm_l2Unit_of_prob⟩

omit [T2Space X] in
theorem star_toLp_continuousMap (μ : Measure X) [IsFiniteMeasure μ] (f : C(X, ℂ)) :
    star (ContinuousMap.toLp 2 μ ℂ f) =
      ContinuousMap.toLp 2 μ ℂ ⟨fun x ↦ star (f x), by fun_prop⟩ := by
  ext1; filter_upwards [Lp.coeFn_star (ContinuousMap.toLp 2 μ ℂ f),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ f,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ ⟨fun x ↦ star (f x), by fun_prop⟩] with x h1 h2 h3
  rw [h1, Pi.star_apply, h2, h3]; rfl

theorem toDualRadonEquiv_lpTwoToRadon_apply (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular]
    (η : Lp ℂ 2 μ) (h : C(X, ℂ)) : toDualRadonEquiv (lpTwoToRadon μ η) h = ∫ t, h t * η t ∂μ := by
  rw [toDualRadonEquiv_apply, lpTwoToRadon_apply, lpOneToRadon_toDual_apply]
  exact integral_congr_ae ((coeFn_lpTwoToLpOne μ η).mono fun _ ht ↦ by dsimp only; rw [ht])

/-- Duality formula `\langle h, η^* μ \rangle = (\iota(h), η) = \int h(t) η^*(t) dμ`. -/
theorem toDualRadonEquiv_lpTwoToRadon_star (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular]
    (η : Lp ℂ 2 μ) (h : C(X, ℂ)) :
    toDualRadonEquiv (lpTwoToRadon μ (star η)) h = ⟪η, ContinuousMap.toLp 2 μ ℂ h⟫_ℂ := by
  rw [toDualRadonEquiv_lpTwoToRadon_apply, L2.inner_toLp_continuousMap]
  exact integral_congr_ae ((Lp.coeFn_star η).mono fun _ ht ↦ by
    dsimp only; rw [ht, Pi.star_apply]; rfl)

@[simp] theorem lpTwoToRadon_l2Unit (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular] :
    lpTwoToRadon μ (l2Unit μ) = measureToRadon μ := by
  refine (toDualRadonEquiv (X := X)).injective ?_
  ext h; rw [toDualRadonEquiv_lpTwoToRadon_apply, toDualRadonEquiv_measureToRadon_apply]
  exact integral_congr_ae ((coeFn_l2Unit μ).mono fun _ ht ↦ by dsimp only; rw [ht]; simp)

@[simp] theorem radonStar_lpTwoToRadon (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular]
    (η : Lp ℂ 2 μ) : radonStar (lpTwoToRadon μ η) = lpTwoToRadon μ (star η) := by
  refine (toDualRadonEquiv (X := X)).injective ?_
  ext v; rw [toDualRadonEquiv_apply, toDual_radonStar_apply, ← toDualRadonEquiv_apply,
    toDualRadonEquiv_lpTwoToRadon_apply, toDualRadonEquiv_lpTwoToRadon_apply]
  change (starRingEnd ℂ) (∫ t, star (v t) * (η : X → ℂ) t ∂μ) = _; rw [← integral_conj]
  exact integral_congr_ae ((Lp.coeFn_star η).mono fun _ ht ↦ by
    dsimp only; rw [ht, Pi.star_apply, map_mul]; simp)

omit [CompactSpace X] in
theorem norm_lpTwoToRadon_eq_integral_norm (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular]
    (η : Lp ℂ 2 μ) : ‖lpTwoToRadon μ η‖ = ∫ t, ‖(η : X → ℂ) t‖ ∂μ := by
  rw [lpTwoToRadon_apply, (lpOneToRadon μ).norm_map, L1.norm_eq_integral_norm]
  exact integral_congr_ae ((coeFn_lpTwoToLpOne μ η).mono fun _ ht ↦ congrArg norm ht)

omit [CompactSpace X] in
theorem norm_lpTwoToRadon_le (μ : Measure X) [IsProbabilityMeasure μ] [μ.Regular] (η : Lp ℂ 2 μ) :
    ‖lpTwoToRadon μ η‖ ≤ ‖η‖ := by
  rw [lpTwoToRadon_apply, (lpOneToRadon μ).norm_map]
  simpa [probReal_univ] using norm_lpTwoToLpOne_le μ η

omit [CompactSpace X] in
theorem lpTwoToRadon_injective (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular] :
    Function.Injective (lpTwoToRadon μ) := fun η₁ η₂ h ↦ by
  have h0 : ‖lpTwoToRadon μ (η₁ - η₂)‖ = 0 := by rw [map_sub, h, sub_self, norm_zero]
  rw [lpTwoToRadon_apply, (lpOneToRadon μ).norm_map, norm_eq_zero] at h0
  exact sub_eq_zero.mp (Lp.ext (((coeFn_lpTwoToLpOne μ (η₁ - η₂)).symm.trans
    (by rw [h0]; exact Lp.coeFn_zero ℂ 1 μ)).trans (Lp.coeFn_zero ℂ 2 μ).symm))

omit [CompactSpace X] in
@[simp] theorem star_massDensityL2 (μ : Measure X) [IsFiniteMeasure μ] (s : X) :
    star (massDensityL2 μ s) = massDensityL2 μ s := by
  ext1; filter_upwards [Lp.coeFn_star (massDensityL2 μ s), Lp.coeFn_smul ((μ.real {s})⁻¹ : ℂ)
    (indicatorConstLp 2 (s := {s}) isClosed_singleton.measurableSet (measure_ne_top μ {s}) (1 : ℂ)),
    indicatorConstLp_coeFn (p := 2) (hs := isClosed_singleton.measurableSet)
      (hμs := measure_ne_top μ {s}) (c := (1 : ℂ))] with x h1 h2 h3
  rw [h1, Pi.star_apply, massDensityL2_def, h2, Pi.smul_apply, h3]
  by_cases hx : x ∈ ({s} : Set X) <;> simp [hx]

theorem lpTwoToRadon_massDensityL2 (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular] {s : X}
    (hs : IsMass μ s) : lpTwoToRadon μ (massDensityL2 μ s) = diracRadon s := by
  have hμs_pos : 0 < μ.real {s} :=
    ENNReal.toReal_pos ((isMass_iff μ s).mp hs).ne' (measure_ne_top μ {s})
  have hne : (μ.real {s} : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμs_pos.ne'
  refine (toDualRadonEquiv (X := X)).injective ?_
  ext f; rw [toDualRadonEquiv_lpTwoToRadon_apply, toDualRadonEquiv_diracRadon_apply]
  have hae : (fun t : X ↦ f t * (massDensityL2 μ s : X → ℂ) t) =ᵐ[μ]
      Set.indicator {s} (fun _ ↦ ((μ.real {s})⁻¹ : ℂ) * f s) := by
    filter_upwards [Lp.coeFn_smul ((μ.real {s})⁻¹ : ℂ)
      (indicatorConstLp 2 (s := {s}) isClosed_singleton.measurableSet (measure_ne_top μ {s})
        (1 : ℂ)), indicatorConstLp_coeFn (p := 2) (hs := isClosed_singleton.measurableSet)
      (hμs := measure_ne_top μ {s}) (c := (1 : ℂ))] with t h1 h2
    rw [massDensityL2_def, h1, Pi.smul_apply, h2]
    by_cases ht : t ∈ ({s} : Set X)
    · rw [Set.mem_singleton_iff.mp ht]; simp [mul_comm]
    · simp [ht]
  rw [integral_congr_ae hae, integral_indicator isClosed_singleton.measurableSet,
    setIntegral_const, Complex.real_smul, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

omit [CompactSpace X] in
theorem norm_sq_massDensityL2 (μ : Measure X) [IsFiniteMeasure μ] {s : X} (hs : IsMass μ s) :
    ‖massDensityL2 μ s‖ ^ 2 = (μ.real {s})⁻¹ := by
  have hμs_pos : 0 < μ.real {s} :=
    ENNReal.toReal_pos ((isMass_iff μ s).mp hs).ne' (measure_ne_top μ {s})
  rw [show ‖massDensityL2 μ s‖ = (μ.real {s})⁻¹ * (μ.real {s}) ^ (1 / 2 : ℝ) by
      rw [massDensityL2_def, norm_smul, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top,
        norm_one, one_mul, ENNReal.toReal_ofNat, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hμs_pos.le],
    mul_pow, ← Real.rpow_natCast ((μ.real {s}) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hμs_pos.le,
    show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  field_simp [hμs_pos.ne']

end LpTwoRadonAPI

section StateSpaceL2Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H] [CompleteSpace H]

/-- Canonical bounded unital `*`-linear mapping `ι = ι ∘ κ : H →L[ℂ] L²(X, μ)` (lines 4640–4660). -/
def stateSpaceToL2 (e : H) [IsHilbertUnit e] (μ : Measure (HilbertStateSpace e))
    [IsFiniteMeasure μ] : H →L[ℂ] Lp ℂ 2 μ := (ContinuousMap.toLp 2 μ ℂ).comp (stateSpaceRep e)

/-- Closure `ι(H)⁻` of the range of `ι : H → L²(X, μ)` in `L²(X, μ)` (lines 4665–4667). -/
def stateSpaceL2RangeClosure (e : H) [IsHilbertUnit e] (μ : Measure (HilbertStateSpace e))
    [IsFiniteMeasure μ] : Submodule ℂ (Lp ℂ 2 μ) :=
  (LinearMap.range (stateSpaceToL2 e μ).toLinearMap).topologicalClosure

theorem stateSpaceL2RangeClosure_def (e : H) [IsHilbertUnit e] (μ : Measure (HilbertStateSpace e))
    [IsFiniteMeasure μ] : stateSpaceL2RangeClosure e μ =
      (LinearMap.range (stateSpaceToL2 e μ).toLinearMap).topologicalClosure := rfl

instance instCompleteSpaceStateSpaceL2RangeClosure {e : H} [IsHilbertUnit e]
    {μ : Measure (HilbertStateSpace e)} [IsFiniteMeasure μ] :
    CompleteSpace (stateSpaceL2RangeClosure e μ) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Orthogonal projection `P ∈ B(L²(X, μ))` onto `ι(H)⁻` (lines 4667–4668). -/
def stateSpaceL2Proj (e : H) [IsHilbertUnit e] (μ : Measure (HilbertStateSpace e))
    [IsFiniteMeasure μ] : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := (stateSpaceL2RangeClosure e μ).starProjection

theorem stateSpaceL2Proj_def (e : H) [IsHilbertUnit e] (μ : Measure (HilbertStateSpace e))
    [IsFiniteMeasure μ] : stateSpaceL2Proj e μ = (stateSpaceL2RangeClosure e μ).starProjection :=
  rfl

/-- Subspace `im(P)^u = {η ∈ ι(H)⁻ | ⟪u, η⟫ = 0}` orthogonal to `u` inside `im(P)`. -/
def stateSpaceL2RangePerpUnit (e : H) [IsHilbertUnit e] (μ : Measure (HilbertStateSpace e))
    [IsFiniteMeasure μ] : Submodule ℂ (Lp ℂ 2 μ) :=
  stateSpaceL2RangeClosure e μ ⊓ hilbertPerp (l2Unit μ)

/-- Closed real subspace `im(P)_h^u = im(P)^u ∩ L²(X, μ)_h` (lines 4682–4684). -/
def stateSpaceL2RangeHermPerpUnit (e : H) [IsHilbertUnit e] (μ : Measure (HilbertStateSpace e))
    [IsFiniteMeasure μ] : Submodule ℝ (Lp ℂ 2 μ) where
  carrier := {η : Lp ℂ 2 μ | η ∈ stateSpaceL2RangeClosure e μ ∧ star η = η ∧ ⟪l2Unit μ, η⟫_ℂ = 0}
  zero_mem' := ⟨Submodule.zero_mem _, star_zero _, inner_zero_right _⟩
  add_mem' hx hy := ⟨Submodule.add_mem _ hx.1 hy.1, by rw [star_add, hx.2.1, hy.2.1],
    by rw [inner_add_right, hx.2.2, hy.2.2, add_zero]⟩
  smul_mem' {r x} hx := ⟨by rw [← algebraMap_smul ℂ r x]; exact Submodule.smul_mem _ _ hx.1,
    by rw [star_smul, star_trivial, hx.2.1],
    by rw [← algebraMap_smul ℂ r x, inner_smul_right, hx.2.2, mul_zero]⟩

/-- Unital cone `c_μ = {ζ ∈ H_h | ‖ι(projPerp e ζ)‖₂ ≤ (ζ, e)}` in `H` (lines 4796–4798). -/
def measureHilbertCone (e : H) [IsHilbertUnit e] (μ : Measure (HilbertStateSpace e))
    [IsFiniteMeasure μ] : Set H :=
  {ζ : H | star ζ = ζ ∧ ‖stateSpaceToL2 e μ (projPerp e ζ)‖ ≤ (⟪e, ζ⟫_ℂ).re}

/-- Orthogonal component `s₀' = P(s') - u ∈ im(P)_h^u` of `s'` for a `μ`-mass `s ∈ X`. -/
def massProjPerpL2 (e : H) [IsHilbertUnit e] (μ : Measure (HilbertStateSpace e))
    [IsFiniteMeasure μ] (s : HilbertStateSpace e) : Lp ℂ 2 μ :=
  stateSpaceL2Proj e μ (massDensityL2 μ s) - l2Unit μ

theorem massProjPerpL2_def (e : H) [IsHilbertUnit e] (μ : Measure (HilbertStateSpace e))
    [IsFiniteMeasure μ] (s : HilbertStateSpace e) :
    massProjPerpL2 e μ s = stateSpaceL2Proj e μ (massDensityL2 μ s) - l2Unit μ := rfl

section StateSpaceL2API
variable {e : H} [IsHilbertUnit e] {μ : Measure (HilbertStateSpace e)} [IsFiniteMeasure μ]

theorem stateSpaceToL2_apply (ζ : H) :
    stateSpaceToL2 e μ ζ = ContinuousMap.toLp 2 μ ℂ (stateSpaceRep e ζ) := rfl
@[simp] theorem stateSpaceToL2_unit : stateSpaceToL2 e μ e = l2Unit μ := by
  rw [stateSpaceToL2_apply, stateSpaceRep_unit, toLp_one_eq_l2Unit]
@[simp] theorem stateSpaceToL2_star (ζ : H) :
    stateSpaceToL2 e μ (star ζ) = star (stateSpaceToL2 e μ ζ) := by
  rw [stateSpaceToL2_apply, stateSpaceToL2_apply, star_toLp_continuousMap]
  congr 1; ext t; exact congrArg (fun f : C(HilbertStateSpace e, ℂ) ↦ f t) (stateSpaceRep_star ζ)
theorem stateSpaceToL2_mem_rangeClosure (ζ : H) :
    stateSpaceToL2 e μ ζ ∈ stateSpaceL2RangeClosure e μ :=
  Submodule.le_topologicalClosure _ ⟨ζ, rfl⟩
theorem l2Unit_mem_rangeClosure : l2Unit μ ∈ stateSpaceL2RangeClosure e μ := by
  rw [← stateSpaceToL2_unit]; exact stateSpaceToL2_mem_rangeClosure e
@[simp] theorem mem_stateSpaceL2RangePerpUnit_iff {η : Lp ℂ 2 μ} :
    η ∈ stateSpaceL2RangePerpUnit e μ ↔
      η ∈ stateSpaceL2RangeClosure e μ ∧ ⟪l2Unit μ, η⟫_ℂ = 0 := by
  rw [stateSpaceL2RangePerpUnit, Submodule.mem_inf, mem_hilbertPerp_iff]
@[simp] theorem mem_stateSpaceL2RangeHermPerpUnit_iff {η : Lp ℂ 2 μ} :
    η ∈ stateSpaceL2RangeHermPerpUnit e μ ↔
      η ∈ stateSpaceL2RangeClosure e μ ∧ star η = η ∧ ⟪l2Unit μ, η⟫_ℂ = 0 := Iff.rfl
theorem isClosed_stateSpaceL2RangeHermPerpUnit :
    IsClosed (stateSpaceL2RangeHermPerpUnit e μ : Set (Lp ℂ 2 μ)) :=
  (Submodule.isClosed_topologicalClosure _).inter <|
    (isClosed_eq isometry_hilbertStar.continuous continuous_id).inter
      (isClosed_eq (innerSL ℂ (l2Unit μ)).continuous continuous_const)

/-- `ι(H)⁻` is closed under `star` (`*`-subspace, lines 4670–4672). -/
theorem star_mem_stateSpaceL2RangeClosure {η : Lp ℂ 2 μ}
    (hη : η ∈ stateSpaceL2RangeClosure e μ) : star η ∈ stateSpaceL2RangeClosure e μ := by
  have hsub : Star.star '' (LinearMap.range (stateSpaceToL2 e μ).toLinearMap : Set (Lp ℂ 2 μ)) ⊆
      (stateSpaceL2RangeClosure e μ : Set (Lp ℂ 2 μ)) := by
    rintro _ ⟨_, ⟨ζ, rfl⟩, rfl⟩
    change star (stateSpaceToL2 e μ ζ) ∈ stateSpaceL2RangeClosure e μ
    rw [← stateSpaceToL2_star]; exact stateSpaceToL2_mem_rangeClosure (star ζ)
  exact (Submodule.isClosed_topologicalClosure _).closure_subset_iff.mpr hsub
    (image_closure_subset_closure_image isometry_hilbertStar.continuous (Set.mem_image_of_mem _ hη))

/-- `ι(H)^⊥` is closed under `star` (`*`-subspace, lines 4670–4672). -/
theorem star_mem_orthogonal_stateSpaceL2RangeClosure {η : Lp ℂ 2 μ}
    (hη : η ∈ (stateSpaceL2RangeClosure e μ)ᗮ) : star η ∈ (stateSpaceL2RangeClosure e μ)ᗮ := by
  rw [Submodule.mem_orthogonal] at hη ⊢
  intro ξ hξ; rw [inner_star_right, hη (star ξ) (star_mem_stateSpaceL2RangeClosure hξ), star_zero]
theorem mem_orthogonal_stateSpaceL2RangeClosure_iff {η : Lp ℂ 2 μ} :
    η ∈ (stateSpaceL2RangeClosure e μ)ᗮ ↔ ∀ ζ : H, ⟪stateSpaceToL2 e μ ζ, η⟫_ℂ = 0 := by
  rw [stateSpaceL2RangeClosure_def, Submodule.orthogonal_closure, Submodule.mem_orthogonal]
  exact ⟨fun h ζ ↦ h _ ⟨ζ, rfl⟩, by rintro h _ ⟨ζ, rfl⟩; exact h ζ⟩
@[simp] theorem stateSpaceL2Proj_mem (η : Lp ℂ 2 μ) :
    stateSpaceL2Proj e μ η ∈ stateSpaceL2RangeClosure e μ := Submodule.starProjection_apply_mem _ η
@[simp] theorem stateSpaceL2Proj_eq_self_iff {η : Lp ℂ 2 μ} :
    stateSpaceL2Proj e μ η = η ↔ η ∈ stateSpaceL2RangeClosure e μ := by
  rw [stateSpaceL2Proj_def]; exact Submodule.starProjection_eq_self_iff
@[simp] theorem stateSpaceL2Proj_eq_zero_iff {η : Lp ℂ 2 μ} :
    stateSpaceL2Proj e μ η = 0 ↔ η ∈ (stateSpaceL2RangeClosure e μ)ᗮ := by
  rw [stateSpaceL2Proj_def]
  exact Submodule.starProjection_apply_eq_zero_iff (K := stateSpaceL2RangeClosure e μ)

theorem sub_stateSpaceL2Proj_mem_orthogonal (η : Lp ℂ 2 μ) :
    η - stateSpaceL2Proj e μ η ∈ (stateSpaceL2RangeClosure e μ)ᗮ := by
  rw [Submodule.mem_orthogonal]; intro ξ hξ
  rw [← inner_conj_symm, stateSpaceL2Proj_def, Submodule.starProjection_inner_eq_zero η ξ hξ,
    map_zero]

theorem norm_stateSpaceL2Proj_le (η : Lp ℂ 2 μ) : ‖stateSpaceL2Proj e μ η‖ ≤ ‖η‖ := by
  rw [stateSpaceL2Proj_def]
  simpa using ((stateSpaceL2RangeClosure e μ).starProjection.le_opNorm η).trans
    (mul_le_mul_of_nonneg_right
      (Submodule.starProjection_norm_le (K := stateSpaceL2RangeClosure e μ)) (norm_nonneg η))

@[simp] theorem stateSpaceL2Proj_l2Unit : stateSpaceL2Proj e μ (l2Unit μ) = l2Unit μ :=
  stateSpaceL2Proj_eq_self_iff.mpr l2Unit_mem_rangeClosure

/-- `P` is `*`-linear: `P(η^*) = P(η)^*` (lines 4672–4673). -/
@[simp] theorem stateSpaceL2Proj_star (η : Lp ℂ 2 μ) :
    stateSpaceL2Proj e μ (star η) = star (stateSpaceL2Proj e μ η) := by
  have hmem := star_mem_stateSpaceL2RangeClosure (stateSpaceL2Proj_mem (e := e) (μ := μ) η)
  have horth : star η - star (stateSpaceL2Proj e μ η) ∈ (stateSpaceL2RangeClosure e μ)ᗮ := by
    rw [← star_sub]
    exact star_mem_orthogonal_stateSpaceL2RangeClosure (sub_stateSpaceL2Proj_mem_orthogonal η)
  conv_lhs => rw [show star η = star (stateSpaceL2Proj e μ η) +
    (star η - star (stateSpaceL2Proj e μ η)) by abel]
  rw [map_add, stateSpaceL2Proj_eq_self_iff.mpr hmem, stateSpaceL2Proj_eq_zero_iff.mpr horth,
    add_zero]

theorem inner_stateSpaceL2Proj_l2Unit (η : Lp ℂ 2 μ) :
    ⟪l2Unit μ, stateSpaceL2Proj e μ η⟫_ℂ = ⟪l2Unit μ, η⟫_ℂ := by
  have horth := (Submodule.mem_orthogonal _ _).mp
    (sub_stateSpaceL2Proj_mem_orthogonal (e := e) (μ := μ) η) (l2Unit μ) l2Unit_mem_rangeClosure
  rw [inner_sub_right] at horth; exact (sub_eq_zero.mp horth).symm

/-- Adjoint bridge `(ι κ)^*(\overline{η}) = κ^*(η^* μ)` in `\overline{H}` (lines 4655–4663). -/
theorem toConj_adjoint_stateSpaceToL2 [μ.Regular] (η : Lp ℂ 2 μ) :
    toConj ((stateSpaceToL2 e μ).adjoint η) = stateSpaceRepDual e (lpTwoToRadon μ (star η)) :=
  sub_eq_zero.mp <| isDualPair_hilbertPairing.2 _ fun ζ ↦ by
    rw [map_sub, hilbertPairing_apply, ofConj_toConj, ContinuousLinearMap.adjoint_inner_left,
      hilbertPairing_stateSpaceRepDual, toDualRadonEquiv_lpTwoToRadon_star, stateSpaceToL2_apply,
      sub_self]

theorem toConj_adjoint_stateSpaceToL2_of_hermitian [μ.Regular] {η : Lp ℂ 2 μ} (hη : star η = η) :
    toConj ((stateSpaceToL2 e μ).adjoint η) = stateSpaceRepDual e (lpTwoToRadon μ η) := by
  rw [toConj_adjoint_stateSpaceToL2, hη]

/-- `ι^* : L²(X, μ) → H` is `*`-linear (lines 4733–4739). -/
@[simp] theorem adjoint_stateSpaceToL2_star [μ.Regular] (η : Lp ℂ 2 μ) :
    (stateSpaceToL2 e μ).adjoint (star η) = star ((stateSpaceToL2 e μ).adjoint η) := by
  apply toConj.injective
  rw [toConj_adjoint_stateSpaceToL2, star_star]
  conv_lhs => rw [← star_star η]
  rw [← radonStar_lpTwoToRadon, stateSpaceRepDual_radonStar, ← toConj_adjoint_stateSpaceToL2]
  exact ConjHilbert.ext rfl

/-- `ker(ι^*) = ι(H)^⊥` (line 4920). -/
@[simp] theorem adjoint_stateSpaceToL2_eq_zero_iff {η : Lp ℂ 2 μ} :
    (stateSpaceToL2 e μ).adjoint η = 0 ↔ η ∈ (stateSpaceL2RangeClosure e μ)ᗮ := by
  rw [mem_orthogonal_stateSpaceL2RangeClosure_iff]
  refine ⟨fun h ζ ↦ by rw [← ContinuousLinearMap.adjoint_inner_right, h, inner_zero_right],
    fun h ↦ ext_inner_right ℂ fun ζ ↦ ?_⟩
  rw [ContinuousLinearMap.adjoint_inner_left, ← inner_conj_symm, h ζ, map_zero, inner_zero_left]

@[simp] theorem adjoint_stateSpaceToL2_comp_proj (η : Lp ℂ 2 μ) :
    (stateSpaceToL2 e μ).adjoint (stateSpaceL2Proj e μ η) = (stateSpaceToL2 e μ).adjoint η := by
  have h0 := adjoint_stateSpaceToL2_eq_zero_iff.mpr
    (sub_stateSpaceL2Proj_mem_orthogonal (e := e) (μ := μ) η)
  rw [map_sub, sub_eq_zero] at h0; exact h0.symm

/-- Polar identification `L²(X, μ) ∩ H^⊥ = ι(H)^⊥`: `η μ ∈ H^⊥ ↔ η ∈ ι(H)^⊥` (lines 4674–4680). -/
theorem lpTwoToRadon_mem_hilbertPolar_iff [μ.Regular] (η : Lp ℂ 2 μ) :
    lpTwoToRadon μ η ∈ hilbertPolar e ↔ η ∈ (stateSpaceL2RangeClosure e μ)ᗮ := by
  rw [← stateSpaceRepDual_eq_zero_iff]
  conv_lhs => rw [← star_star η]
  rw [← toConj_adjoint_stateSpaceToL2, ← toConj_zero, toConj.injective.eq_iff,
    adjoint_stateSpaceToL2_eq_zero_iff]
  exact ⟨fun h ↦ by simpa using star_mem_orthogonal_stateSpaceL2RangeClosure h,
    fun h ↦ star_mem_orthogonal_stateSpaceL2RangeClosure h⟩

end StateSpaceL2API

/-! ### 3. Bochner Integrability and Lemma `\label{lemUTM11}` (lines 4686–4794) -/

section LemmaUTM11

variable {e : H} [IsHilbertUnit e]

/-- Unitality of `ι^*`: when `μ ∈ U(X)`, `ι^*(u) = e` (lines 4718–4720). -/
theorem adjoint_stateSpaceToL2_l2Unit {μ : Measure (HilbertStateSpace e)}
    (hμ : IsUnitalMeasure e μ) :
    (let _prob := hμ.isProbabilityMeasure; (stateSpaceToL2 e μ).adjoint (l2Unit μ)) = e := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : μ.Regular := hμ.regular
  apply toConj.injective
  rw [toConj_adjoint_stateSpaceToL2, star_l2Unit, lpTwoToRadon_l2Unit]
  exact ((measureToRadon_mem_unitalRadonCharges_iff μ).mpr hμ).2

omit [InnerProductSpace ℂ H] [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H]
  [CompleteSpace H] in
private theorem tendsto_sum_of_hasSum_countable {κ : Type*} {f : κ → H} {x : H}
    (hf : HasSum f x) {F : ℕ → Finset κ} (hmono : Monotone F)
    (hsupp : ∀ i, f i ≠ 0 → ∃ n, i ∈ F n) :
    Tendsto (fun n ↦ ∑ i ∈ F n, f i) atTop (𝓝 x) := by
  classical
  rw [Tendsto, Filter.le_def]; intro V hV
  rcases Filter.mem_atTop_sets.mp (hf hV) with ⟨S₀, hS₀⟩
  have hex : ∀ i : κ, ∃ n : ℕ, f i = 0 ∨ i ∈ F n := fun i ↦
    if h0 : f i = 0 then ⟨0, Or.inl h0⟩ else let ⟨n, hn⟩ := hsupp i h0; ⟨n, Or.inr hn⟩
  choose N hN using hex
  refine Filter.mem_atTop_sets.mpr ⟨S₀.sup N, fun n hn ↦ ?_⟩
  have heq : ∑ i ∈ F n, f i = ∑ i ∈ F n ∪ S₀, f i :=
    Finset.sum_subset Finset.subset_union_left fun i hi hnot ↦
      (hN i).elim id fun hmem ↦ absurd
        (hmono ((Finset.le_sup ((Finset.mem_union.mp hi).resolve_left hnot)).trans hn) hmem) hnot
  change (∑ i ∈ F n, f i) ∈ V; rw [heq]; exact hS₀ (F n ∪ S₀) Finset.subset_union_right

/-- On any finite regular Borel measure `μ` on `X = S(c)`, `t ↦ t.toConjHilbert.ofConj` into an
arbitrary complete Hilbert `*`-space `H` is `AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_ofConj_on_stateSpace (μ : Measure (HilbertStateSpace e))
    [IsFiniteMeasure μ] [μ.Regular] :
    AEStronglyMeasurable (fun t : HilbertStateSpace e ↦ t.toConjHilbert.ofConj) μ := by
  classical
  obtain ⟨κ, b, -⟩ := exists_hilbertBasis ℂ H
  obtain ⟨hHS, -⟩ := isHilbertSchmidt_toLp_comp_of_continuousMap μ (stateSpaceRep e)
  let ι : H →L[ℂ] Lp ℂ 2 μ := stateSpaceToL2 e μ
  let w : κ → ℝ≥0 := fun i ↦ ‖ι (b i)‖₊ ^ 2
  let J : Set κ := Function.support w
  have hJ_cnt : J.Countable :=
    Summable.countable_support_nnreal w (NNReal.summable_coe.mp (hHS.summable_norm_sq_apply b))
  let U : Set (HilbertStateSpace e) := ⋃ i ∈ Jᶜ, {t | stateSpaceRep e (b i) t ≠ 0}
  have hU_open : IsOpen U := isOpen_biUnion fun i _ ↦
    isOpen_ne_fun (stateSpaceRep e (b i)).continuous continuous_const
  have hnull_i : ∀ i ∈ Jᶜ, μ {t | stateSpaceRep e (b i) t ≠ 0} = 0 := fun i hi ↦ by
    have hι0 : ι (b i) = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
      congrArg NNReal.toReal (Function.notMem_support.mp hi)
    have h1 := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (stateSpaceRep e (b i))
    change (ι (b i) : HilbertStateSpace e → ℂ) =ᵐ[μ] _ at h1
    exact ae_iff.mp (h1.symm.trans (by rw [hι0]; exact Lp.coeFn_zero ℂ 2 μ))
  have hU_zero : μ U = 0 := by
    rw [hU_open.measure_eq_iSup_isCompact μ]
    refine le_antisymm (iSup_le fun K ↦ iSup_le fun hKU ↦ iSup_le fun hKc ↦ ?_) bot_le
    have hcov : K ⊆ ⋃ i : ↑(Jᶜ), {t | stateSpaceRep e (b i.1) t ≠ 0} := fun x hx ↦
      let ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (hKU hx); Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
    obtain ⟨S, hSK⟩ := hKc.elim_finite_subcover
      (fun i : ↑(Jᶜ) ↦ {t | stateSpaceRep e (b i.1) t ≠ 0})
      (fun i ↦ isOpen_ne_fun (stateSpaceRep e (b i.1)).continuous continuous_const) hcov
    exact (measure_mono hSK).trans <| (measure_biUnion_finset_le S _).trans_eq <|
      Finset.sum_eq_zero fun i _ ↦ hnull_i i.1 i.2
  have hae_vanish : ∀ᵐ t ∂μ, ∀ i ∉ J, ⟪b i, t.toConjHilbert.ofConj⟫_ℂ = 0 := by
    filter_upwards [compl_mem_ae_iff.mpr hU_zero] with t ht i hi
    have h0 : stateSpaceRep e (b i) t = 0 :=
      by_contra fun hne ↦ ht (Set.mem_iUnion₂.mpr ⟨i, hi, hne⟩)
    rw [stateSpaceRep_apply, hilbertPairing_apply] at h0
    rw [← inner_conj_symm, h0, map_zero]
  rcases J.eq_empty_or_nonempty with hJ_emp | hJ_ne
  · refine aestronglyMeasurable_const (b := (0 : H)).congr ?_
    filter_upwards [hae_vanish] with t ht
    have hhas := b.hasSum_repr t.toConjHilbert.ofConj
    rw [show (fun i : κ ↦ b.repr t.toConjHilbert.ofConj i • b i) = fun _ ↦ 0 by
      ext i; rw [b.repr_apply_apply, ht i (by simp [hJ_emp]), zero_smul]] at hhas
    exact (hhas.unique hasSum_zero).symm
  · obtain ⟨u, hu⟩ := hJ_cnt.exists_eq_range hJ_ne
    let F : ℕ → Finset κ := fun n ↦ (Finset.range n).image u
    have hF_mono : Monotone F := fun _ _ hmn ↦ Finset.image_subset_image (Finset.range_mono hmn)
    have hg_meas (n : ℕ) : AEStronglyMeasurable
        (fun t : HilbertStateSpace e ↦ ∑ i ∈ F n, star (stateSpaceRep e (b i) t) • b i) μ :=
      (Finset.stronglyMeasurable_fun_sum (F n) fun i _ ↦
        ((continuous_star.comp (stateSpaceRep e (b i)).continuous).stronglyMeasurable.smul_const
          (b i))).aestronglyMeasurable
    refine aestronglyMeasurable_of_tendsto_ae atTop hg_meas ?_
    filter_upwards [hae_vanish] with t ht
    have hhas : HasSum (fun i : κ ↦ star (stateSpaceRep e (b i) t) • b i) t.toConjHilbert.ofConj :=
      (b.hasSum_repr t.toConjHilbert.ofConj).congr_fun fun i ↦ by
        rw [b.repr_apply_apply, stateSpaceRep_apply, hilbertPairing_apply, Complex.star_def,
          inner_conj_symm]
    exact tendsto_sum_of_hasSum_countable hhas hF_mono fun i hne ↦ by
      have hiJ : i ∈ J := by_contra fun hnot ↦ hne (by
        rw [stateSpaceRep_apply, hilbertPairing_apply, Complex.star_def, inner_conj_symm,
          ht i hnot, zero_smul])
      rcases hu ▸ hiJ with ⟨k, rfl⟩
      exact ⟨k + 1, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), rfl⟩⟩

theorem integrable_ofConj_on_stateSpace (μ : Measure (HilbertStateSpace e))
    [IsFiniteMeasure μ] [μ.Regular] :
    Integrable (fun t : HilbertStateSpace e ↦ t.toConjHilbert.ofConj) μ :=
  Integrable.of_bound (aestronglyMeasurable_ofConj_on_stateSpace μ) (Real.sqrt 2)
    (ae_of_all _ fun t ↦ t.norm_toConjHilbert_le_sqrt_two)

theorem integrable_smul_ofConj_on_stateSpace (μ : Measure (HilbertStateSpace e))
    [IsFiniteMeasure μ] [μ.Regular] (η : Lp ℂ 2 μ) :
    Integrable (fun t : HilbertStateSpace e ↦
      ((η : HilbertStateSpace e → ℂ) t) • t.toConjHilbert.ofConj) μ := by
  have hη_int : Integrable (η : HilbertStateSpace e → ℂ) μ :=
    (L1.integrable_coeFn (lpTwoToLpOne μ η)).congr (coeFn_lpTwoToLpOne μ η)
  refine ⟨hη_int.aestronglyMeasurable.smul (aestronglyMeasurable_ofConj_on_stateSpace μ),
    HasFiniteIntegral.mono' (hη_int.norm.const_mul (Real.sqrt 2)).hasFiniteIntegral ?_⟩
  filter_upwards with t; rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right t.norm_toConjHilbert_le_sqrt_two (norm_nonneg _)

/-- Bochner integral representation `ι^*(η) = ∫ η(t) t dμ` (lines 4695–4696, 4721–4732). -/
theorem adjoint_stateSpaceToL2_eq_integral (μ : Measure (HilbertStateSpace e))
    [IsFiniteMeasure μ] [μ.Regular] (η : Lp ℂ 2 μ) :
    (stateSpaceToL2 e μ).adjoint η =
      ∫ t : HilbertStateSpace e, ((η : HilbertStateSpace e → ℂ) t) • t.toConjHilbert.ofConj ∂μ :=
  ext_inner_right ℂ fun ζ ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, ← integral_inner_left
      (integrable_smul_ofConj_on_stateSpace μ η), stateSpaceToL2_apply, L2.inner_toLp_continuousMap]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only; rw [inner_smul_left, stateSpaceRep_apply, hilbertPairing_apply, mul_comm]

/-- Barycenter identity `∫ t dμ = e` for every `μ ∈ U(X)` (lines 4701, 4739–4740). -/
theorem integral_ofConj_eq_unit {μ : Measure (HilbertStateSpace e)} (hμ : IsUnitalMeasure e μ) :
    ∫ t : HilbertStateSpace e, t.toConjHilbert.ofConj ∂μ = e := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : μ.Regular := hμ.regular
  refine (?_ : ∫ t : HilbertStateSpace e, t.toConjHilbert.ofConj ∂μ =
      (stateSpaceToL2 e μ).adjoint (l2Unit μ)).trans (adjoint_stateSpaceToL2_l2Unit hμ)
  rw [adjoint_stateSpaceToL2_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_l2Unit μ] with t ht
  rw [ht]; simp

/-- Pointwise contraction `‖κ(ζ₀)‖ ≤ ‖ζ₀‖` and `L²`-contraction `‖ι(ζ₀)‖₂ ≤ ‖ζ₀‖` on `H^e`. -/
theorem norm_stateSpaceToL2_le_of_mem_hilbertPerp (μ : Measure (HilbertStateSpace e))
    [IsProbabilityMeasure μ] {ζ₀ : H} (hζ₀ : ζ₀ ∈ hilbertPerp e) :
    ‖stateSpaceToL2 e μ ζ₀‖ ≤ ‖ζ₀‖ := by
  have hpt : ∀ t : HilbertStateSpace e, ‖stateSpaceRep e ζ₀ t‖ ≤ ‖ζ₀‖ := fun t ↦ by
    rw [stateSpaceRep_apply, hilbertPairing_apply, t.ofConj_eq_perpPart_add_unit,
      inner_add_left, mem_hilbertPerp_iff.mp hζ₀, add_zero]
    exact (norm_inner_le_norm t.perpPart ζ₀).trans
      ((mul_le_mul_of_nonneg_right t.norm_perpPart_le_one (norm_nonneg ζ₀)).trans_eq (one_mul _))
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), stateSpaceToL2_apply, L2.inner_toLp_continuousMap]
  have hae : (fun t : HilbertStateSpace e ↦ stateSpaceRep e ζ₀ t *
      conj ((ContinuousMap.toLp 2 μ ℂ (stateSpaceRep e ζ₀) : HilbertStateSpace e → ℂ) t)) =ᵐ[μ]
      fun t ↦ ((‖stateSpaceRep e ζ₀ t‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (stateSpaceRep e ζ₀)] with t ht
    rw [ht, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [integral_congr_ae hae, integral_complex_ofReal]
  change (∫ t : HilbertStateSpace e, ‖stateSpaceRep e ζ₀ t‖ ^ 2 ∂μ) ≤ ‖ζ₀‖ ^ 2
  exact (integral_mono ((stateSpaceRep e ζ₀).continuous.norm.pow 2).integrable_of_compactSpace
    (integrable_const _) fun t ↦ pow_le_pow_left₀ (norm_nonneg _) (hpt t) 2).trans_eq (by simp)

theorem stateSpaceToL2_mem_rangePerpUnit_of_mem_hilbertPerp {μ : Measure (HilbertStateSpace e)}
    (hμ : IsUnitalMeasure e μ) {ζ₀ : H} (hζ₀ : ζ₀ ∈ hilbertPerp e) :
    let _prob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
    stateSpaceToL2 e μ ζ₀ ∈ stateSpaceL2RangePerpUnit e μ := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  refine mem_stateSpaceL2RangePerpUnit_iff.mpr ⟨stateSpaceToL2_mem_rangeClosure ζ₀, ?_⟩
  rw [inner_l2Unit_eq_integral, stateSpaceToL2_apply,
    integral_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (stateSpaceRep e ζ₀)),
    hμ.integral_stateSpaceRep ζ₀, mem_hilbertPerp_iff.mp hζ₀]

/-- **Lemma `\label{lemUTM11}`** (lines 4686–4702): for `μ ∈ U(X)`, `ι : H → L²(X, μ)` is
Hilbert–Schmidt with `‖ι‖₂ ≤ √2`, `ι(ball H^e) ⊆ ball im(P)^u`, `ι^*(η) = ∫ η(t) t dμ`,
`ι(ball H_h^e) ⊆ ball im(P)_h^u`, `im(P)_h^u = closure (ι '' H_h^e)`, and `∫ t dμ = e`. -/
theorem lemUTM11 {μ : Measure (HilbertStateSpace e)} (hμ : IsUnitalMeasure e μ) :
    let _prob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
    let _reg : μ.Regular := hμ.regular
    (stateSpaceToL2 e μ).IsHilbertSchmidt ∧
    (stateSpaceToL2 e μ).hilbertSchmidtNorm ≤ Real.sqrt 2 ∧
    stateSpaceToL2 e μ '' closedUnitBallPerp e ⊆
      Metric.closedBall 0 1 ∩ (stateSpaceL2RangePerpUnit e μ : Set (Lp ℂ 2 μ)) ∧
    (stateSpaceToL2 e μ).adjoint (l2Unit μ) = e ∧
    (∀ η : Lp ℂ 2 μ, (stateSpaceToL2 e μ).adjoint (star η) =
      star ((stateSpaceToL2 e μ).adjoint η)) ∧
    (∀ η : Lp ℂ 2 μ, (stateSpaceToL2 e μ).adjoint η =
      ∫ t : HilbertStateSpace e, ((η : HilbertStateSpace e → ℂ) t) • t.toConjHilbert.ofConj ∂μ) ∧
    stateSpaceToL2 e μ '' closedUnitBallHermPerp e ⊆
      Metric.closedBall 0 1 ∩ (stateSpaceL2RangeHermPerpUnit e μ : Set (Lp ℂ 2 μ)) ∧
    (stateSpaceL2RangeHermPerpUnit e μ : Set (Lp ℂ 2 μ)) =
      closure (stateSpaceToL2 e μ '' (hilbertHermPerp e : Set H)) ∧
    ∫ t : HilbertStateSpace e, t.toConjHilbert.ofConj ∂μ = e := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : μ.Regular := hμ.regular
  obtain ⟨hHS, hHS_le⟩ := isHilbertSchmidt_toLp_comp_of_continuousMap μ (stateSpaceRep e)
  have hnorm_le : (stateSpaceToL2 e μ).hilbertSchmidtNorm ≤ Real.sqrt 2 := by
    calc (stateSpaceToL2 e μ).hilbertSchmidtNorm
        ≤ Real.sqrt (μ.real Set.univ) * ‖stateSpaceRep e‖ := hHS_le
      _ = 1 * ‖stateSpaceRep e‖ := by rw [probReal_univ, Real.sqrt_one]
      _ ≤ 1 * Real.sqrt 2 := mul_le_mul_of_nonneg_left (norm_stateSpaceRep_le (e := e)) zero_le_one
      _ = Real.sqrt 2 := one_mul _
  have hball_perp : stateSpaceToL2 e μ '' closedUnitBallPerp e ⊆
      Metric.closedBall 0 1 ∩ (stateSpaceL2RangePerpUnit e μ : Set (Lp ℂ 2 μ)) := by
    rintro _ ⟨ζ₀, ⟨hperp, hle1⟩, rfl⟩
    refine ⟨?_, stateSpaceToL2_mem_rangePerpUnit_of_mem_hilbertPerp hμ
      (mem_hilbertPerp_iff.mpr hperp)⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_stateSpaceToL2_le_of_mem_hilbertPerp μ (mem_hilbertPerp_iff.mpr hperp)).trans hle1
  have hball_herm : stateSpaceToL2 e μ '' closedUnitBallHermPerp e ⊆
      Metric.closedBall 0 1 ∩ (stateSpaceL2RangeHermPerpUnit e μ : Set (Lp ℂ 2 μ)) := by
    rintro _ ⟨ζ₀, ⟨hst, hperp, hle1⟩, rfl⟩
    have hmem := stateSpaceToL2_mem_rangePerpUnit_of_mem_hilbertPerp hμ
      (mem_hilbertPerp_iff.mpr hperp)
    rw [mem_stateSpaceL2RangePerpUnit_iff] at hmem
    refine ⟨?_, hmem.1, by rw [← stateSpaceToL2_star, hst], hmem.2⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_stateSpaceToL2_le_of_mem_hilbertPerp μ (mem_hilbertPerp_iff.mpr hperp)).trans hle1
  have hclos : (stateSpaceL2RangeHermPerpUnit e μ : Set (Lp ℂ 2 μ)) =
      closure (stateSpaceToL2 e μ '' (hilbertHermPerp e : Set H)) := by
    refine le_antisymm ?_ (isClosed_stateSpaceL2RangeHermPerpUnit.closure_subset_iff.mpr ?_)
    · intro θ ⟨hθ_cl, hθ_st, hθ_perp⟩
      rw [Metric.mem_closure_iff]; intro ε hε
      rcases Metric.mem_closure_iff.mp hθ_cl (ε / 2) (half_pos hε) with ⟨_, ⟨ζ, rfl⟩, hdist⟩
      let x : H := realPart ζ
      have hx_st : star x = x := mem_hermitianSubspace_iff.mp (realPart_mem_hermitianSubspace ζ)
      let x₀ : H := projPerp e x
      have hx₀_mem : x₀ ∈ hilbertHermPerp e :=
        projPerp_mem_hilbertHermPerp (isHilbertUnit_star e) (isHilbertUnit_norm e) hx_st
      refine ⟨stateSpaceToL2 e μ x₀, ⟨x₀, hx₀_mem, rfl⟩, ?_⟩
      have hre_dist : ‖θ - stateSpaceToL2 e μ x‖ < ε / 2 := by
        have h1 : stateSpaceToL2 e μ x =
            (2 : ℝ)⁻¹ • (stateSpaceToL2 e μ ζ + star (stateSpaceToL2 e μ ζ)) := by
          change stateSpaceToL2 e μ ((2 : ℝ)⁻¹ • (ζ + star ζ)) = _
          rw [← Complex.coe_smul, map_smul, map_add, stateSpaceToL2_star, ← algebraMap_smul ℂ]; rfl
        have hθ_half : θ = (2 : ℝ)⁻¹ • (θ + star θ) := by
          rw [hθ_st, ← two_smul ℝ θ, smul_smul]; norm_num
        rw [show θ - stateSpaceToL2 e μ x =
          (2 : ℝ)⁻¹ • ((θ - stateSpaceToL2 e μ ζ) + star (θ - stateSpaceToL2 e μ ζ)) by
            conv_lhs => rw [hθ_half, h1]
            rw [← smul_sub, star_sub]; congr 1; abel,
          norm_smul, Real.norm_of_nonneg (by positivity)]
        have hst_eq := hilbertStar_norm_star (θ - stateSpaceToL2 e μ ζ)
        have hd : ‖θ - stateSpaceToL2 e μ ζ‖ < ε / 2 := by simpa [dist_eq_norm] using hdist
        linarith [norm_add_le (θ - stateSpaceToL2 e μ ζ) (star (θ - stateSpaceToL2 e μ ζ))]
      have hpyth : ‖θ - stateSpaceToL2 e μ x₀‖ ≤ ‖θ - stateSpaceToL2 e μ x‖ := by
        have hsplit : stateSpaceToL2 e μ x = stateSpaceToL2 e μ x₀ + ⟪e, x⟫_ℂ • l2Unit μ := by
          conv_lhs => rw [show x = x₀ + ⟪e, x⟫_ℂ • e by simp [x₀, projPerp_apply]]
          rw [map_add, map_smul, stateSpaceToL2_unit]
        have horth : ⟪θ - stateSpaceToL2 e μ x₀, (-⟪e, x⟫_ℂ) • l2Unit μ⟫_ℂ = 0 := by
          have hmem₀ := stateSpaceToL2_mem_rangePerpUnit_of_mem_hilbertPerp hμ
            (mem_hilbertPerp_iff.mpr hx₀_mem.2)
          rw [mem_stateSpaceL2RangePerpUnit_iff] at hmem₀
          rw [inner_smul_right, ← inner_conj_symm _ (l2Unit μ), inner_sub_right, hθ_perp, hmem₀.2,
            sub_zero, map_zero, mul_zero]
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [show θ - stateSpaceToL2 e μ x = (θ - stateSpaceToL2 e μ x₀) + (-⟪e, x⟫_ℂ) • l2Unit μ
            by rw [hsplit, neg_smul]; abel,
          @norm_add_sq ℂ, RCLike.re_to_complex, horth, Complex.zero_re, mul_zero, add_zero]
        linarith [sq_nonneg ‖(-⟪e, x⟫_ℂ) • l2Unit μ‖]
      rw [dist_eq_norm]; exact (hpyth.trans_lt hre_dist).trans (half_lt_self hε)
    · rintro _ ⟨ζ₀, ⟨hst, hperp⟩, rfl⟩
      have hmem := stateSpaceToL2_mem_rangePerpUnit_of_mem_hilbertPerp hμ
        (mem_hilbertPerp_iff.mpr hperp)
      rw [mem_stateSpaceL2RangePerpUnit_iff] at hmem
      exact ⟨hmem.1, by rw [← stateSpaceToL2_star, hst], hmem.2⟩
  exact ⟨hHS, hnorm_le, hball_perp, adjoint_stateSpaceToL2_l2Unit hμ,
    adjoint_stateSpaceToL2_star, adjoint_stateSpaceToL2_eq_integral μ, hball_herm, hclos,
    integral_ofConj_eq_unit hμ⟩

/-- Remark (lines 4789–4794): for every `η ∈ L²(X, μ)` with `μ` a regular probability measure,
`‖ι^*(η)‖ ≤ ∫ |η(t)| ‖t‖ dμ ≤ √2 ‖η‖₁ ≤ √2 ‖η‖₂`. -/
theorem norm_adjoint_stateSpaceToL2_le_integral (μ : Measure (HilbertStateSpace e))
    [IsProbabilityMeasure μ] [μ.Regular] (η : Lp ℂ 2 μ) :
    ‖(stateSpaceToL2 e μ).adjoint η‖ ≤
        ∫ t : HilbertStateSpace e, ‖(η : HilbertStateSpace e → ℂ) t‖ * ‖t.toConjHilbert‖ ∂μ ∧
      ∫ t : HilbertStateSpace e, ‖(η : HilbertStateSpace e → ℂ) t‖ * ‖t.toConjHilbert‖ ∂μ ≤
        Real.sqrt 2 * ‖lpTwoToLpOne μ η‖ ∧
      Real.sqrt 2 * ‖lpTwoToLpOne μ η‖ ≤ Real.sqrt 2 * ‖η‖ := by
  have hprod_eq : (fun t : HilbertStateSpace e ↦
      ‖((η : HilbertStateSpace e → ℂ) t) • t.toConjHilbert.ofConj‖) =
      fun t ↦ ‖(η : HilbertStateSpace e → ℂ) t‖ * ‖t.toConjHilbert‖ := funext fun _ ↦ norm_smul _ _
  have h1 : ‖(stateSpaceToL2 e μ).adjoint η‖ ≤
      ∫ t : HilbertStateSpace e, ‖(η : HilbertStateSpace e → ℂ) t‖ * ‖t.toConjHilbert‖ ∂μ := by
    rw [adjoint_stateSpaceToL2_eq_integral μ η]
    exact (norm_integral_le_integral_norm _).trans_eq (by rw [hprod_eq])
  have hη_int : Integrable (η : HilbertStateSpace e → ℂ) μ :=
    (L1.integrable_coeFn (lpTwoToLpOne μ η)).congr (coeFn_lpTwoToLpOne μ η)
  have h2 : ∫ t : HilbertStateSpace e, ‖(η : HilbertStateSpace e → ℂ) t‖ * ‖t.toConjHilbert‖ ∂μ ≤
      Real.sqrt 2 * ‖lpTwoToLpOne μ η‖ := by
    rw [L1.norm_eq_integral_norm,
      integral_congr_ae ((coeFn_lpTwoToLpOne μ η).mono fun t ht ↦ congrArg norm ht),
      ← integral_const_mul]
    refine integral_mono (by rw [← hprod_eq]; exact (integrable_smul_ofConj_on_stateSpace μ η).norm)
      (hη_int.norm.const_mul (Real.sqrt 2)) fun t ↦ ?_
    change ‖(η : HilbertStateSpace e → ℂ) t‖ * ‖t.toConjHilbert‖ ≤
      Real.sqrt 2 * ‖(η : HilbertStateSpace e → ℂ) t‖
    rw [mul_comm (Real.sqrt 2)]
    exact mul_le_mul_of_nonneg_left t.norm_toConjHilbert_le_sqrt_two (norm_nonneg _)
  exact ⟨h1, h2, mul_le_mul_of_nonneg_left
    (by simpa [probReal_univ] using norm_lpTwoToLpOne_le μ η) (Real.sqrt_nonneg 2)⟩

end LemmaUTM11

/-! ### 4. Cone `c_μ` and Lemma `\label{lemUTM2}` (lines 4796–4858) -/

section LemmaUTM2

variable {e : H} [IsHilbertUnit e]

@[simp] theorem mem_measureHilbertCone_iff {μ : Measure (HilbertStateSpace e)} [IsFiniteMeasure μ]
    {ζ : H} : ζ ∈ measureHilbertCone e μ ↔
      star ζ = ζ ∧ ‖stateSpaceToL2 e μ (projPerp e ζ)‖ ≤ (⟪e, ζ⟫_ℂ).re := Iff.rfl

/-- **Lemma `\label{lemUTM2}`** (lines 4800–4809): for `μ ∈ U(X)`, `c_μ` is a unital cone in `H`
containing `c`, `ι(c_μ) ⊆ L²(X, μ)_+`, `im(P) ∩ L²(X, μ)_+ = closure (ι '' c_μ)`, and both `ι`
and `P` are unital positive mappings. -/
theorem lemUTM2 {μ : Measure (HilbertStateSpace e)} (hμ : IsUnitalMeasure e μ) :
    let _prob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
    IsUnitalCone e (measureHilbertCone e μ) ∧
    hilbertCone e ⊆ measureHilbertCone e μ ∧
    stateSpaceToL2 e μ '' measureHilbertCone e μ ⊆ l2UnitalCone μ ∧
    ((stateSpaceL2RangeClosure e μ : Set (Lp ℂ 2 μ)) ∩ l2UnitalCone μ =
      closure (stateSpaceToL2 e μ '' measureHilbertCone e μ)) ∧
    stateSpaceToL2 e μ e = l2Unit μ ∧
    stateSpaceToL2 e μ '' hilbertCone e ⊆ l2UnitalCone μ ∧
    stateSpaceL2Proj e μ (l2Unit μ) = l2Unit μ ∧
    stateSpaceL2Proj e μ '' l2UnitalCone μ ⊆ l2UnitalCone μ := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : μ.Regular := hμ.regular
  have hsub_c : hilbertCone e ⊆ measureHilbertCone e μ := fun ζ hζ ↦ by
    rw [mem_hilbertCone_iff_projPerp (isHilbertUnit_star e) (isHilbertUnit_norm e)] at hζ
    exact ⟨hζ.1, (norm_stateSpaceToL2_le_of_mem_hilbertPerp μ
      (mem_hilbertPerp_iff.mpr (inner_projPerp_eq_zero (isHilbertUnit_norm e) ζ))).trans hζ.2⟩
  have hunital : IsUnitalCone e (measureHilbertCone e μ) := by
    refine ⟨fun _ h ↦ h.1, fun x y hx hy ↦ ⟨by rw [star_add, hx.1, hy.1], ?_⟩,
      fun r hr x hx ↦ ⟨by rw [star_smul, star_trivial, hx.1], ?_⟩, fun x hx ↦ ?_⟩
    · rw [map_add, map_add, inner_add_right, Complex.add_re]
      exact (norm_add_le _ _).trans (add_le_add hx.2 hy.2)
    · rw [← Complex.coe_smul, map_smul, map_smul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hr, inner_smul_right, Complex.re_ofReal_mul]
      exact mul_le_mul_of_nonneg_left hx.2 hr
    · obtain ⟨r, hr, hmem⟩ := (isUnitalCone_hilbertCone (isHilbertUnit_star e)
        (isHilbertUnit_norm e)).exists_add_smul_mem hx
      exact ⟨r, hr, hsub_c hmem⟩
  have himg_cμ : stateSpaceToL2 e μ '' measureHilbertCone e μ ⊆ l2UnitalCone μ := by
    rintro _ ⟨ζ, ⟨hζ_st, hζ_le⟩, rfl⟩
    rw [l2UnitalCone_def, mem_hilbertCone_iff_projPerp (star_l2Unit μ) norm_l2Unit_of_prob]
    have hsplit : ζ = projPerp e ζ + ⟪e, ζ⟫_ℂ • e := by simp [projPerp_apply]
    have hperp₀ := stateSpaceToL2_mem_rangePerpUnit_of_mem_hilbertPerp hμ
      (mem_hilbertPerp_iff.mpr (inner_projPerp_eq_zero (isHilbertUnit_norm e) ζ))
    rw [mem_stateSpaceL2RangePerpUnit_iff] at hperp₀
    have hinner_u : ⟪l2Unit μ, stateSpaceToL2 e μ ζ⟫_ℂ = ⟪e, ζ⟫_ℂ := by
      conv_lhs => rw [hsplit]
      rw [map_add, map_smul, stateSpaceToL2_unit, inner_add_right, hperp₀.2, zero_add,
        inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_l2Unit_of_prob]; simp
    rw [show projPerp (l2Unit μ) (stateSpaceToL2 e μ ζ) = stateSpaceToL2 e μ (projPerp e ζ) by
      rw [projPerp_apply, hinner_u]; conv_lhs => arg 1; rw [hsplit]
      rw [map_add, map_smul, stateSpaceToL2_unit, add_sub_cancel_right], hinner_u]
    exact ⟨by rw [← stateSpaceToL2_star, hζ_st], hζ_le⟩
  have hP_pos : stateSpaceL2Proj e μ '' l2UnitalCone μ ⊆ l2UnitalCone μ := by
    rintro _ ⟨η, hη, rfl⟩
    rw [l2UnitalCone_def, mem_hilbertCone_iff_projPerp (star_l2Unit μ) norm_l2Unit_of_prob] at hη ⊢
    refine ⟨by rw [← stateSpaceL2Proj_star, hη.1], ?_⟩
    rw [show projPerp (l2Unit μ) (stateSpaceL2Proj e μ η) =
      stateSpaceL2Proj e μ (projPerp (l2Unit μ) η) by
        rw [projPerp_apply, projPerp_apply, map_sub, map_smul, stateSpaceL2Proj_l2Unit,
          inner_stateSpaceL2Proj_l2Unit], inner_stateSpaceL2Proj_l2Unit]
    exact (norm_stateSpaceL2Proj_le _).trans hη.2
  have hclos_cone : (stateSpaceL2RangeClosure e μ : Set (Lp ℂ 2 μ)) ∩ l2UnitalCone μ =
      closure (stateSpaceToL2 e μ '' measureHilbertCone e μ) := by
    refine le_antisymm ?_ (((Submodule.isClosed_topologicalClosure _).inter
      (isClosed_hilbertCone (l2Unit μ))).closure_subset_iff.mpr fun _ ⟨ζ, hζ, h⟩ ↦
        h ▸ ⟨stateSpaceToL2_mem_rangeClosure ζ, himg_cμ ⟨ζ, hζ, rfl⟩⟩)
    rintro η ⟨hη_cl, hη_cone⟩
    rw [l2UnitalCone_def,
      mem_hilbertCone_iff_projPerp (star_l2Unit μ) norm_l2Unit_of_prob] at hη_cone
    rcases hη_cone with ⟨hη_st, hη_le⟩
    let η₀ : Lp ℂ 2 μ := projPerp (l2Unit μ) η
    let r : ℝ := (⟪l2Unit μ, η⟫_ℂ).re
    have hη_split : η = η₀ + (r : ℂ) • l2Unit μ := by
      dsimp only [η₀, r]; rw [inner_eq_re_of_hermitian hη_st (star_l2Unit μ)]
      simp [projPerp_apply]
    have hη₀_mem : η₀ ∈ stateSpaceL2RangeHermPerpUnit e μ :=
      ⟨by rw [show η₀ = η - (r : ℂ) • l2Unit μ by rw [hη_split]; abel]
          exact Submodule.sub_mem _ hη_cl (Submodule.smul_mem _ _ l2Unit_mem_rangeClosure),
        (projPerp_mem_hilbertHermPerp (star_l2Unit μ) norm_l2Unit_of_prob hη_st).1,
        inner_projPerp_eq_zero norm_l2Unit_of_prob η⟩
    have hη₀_cl : η₀ ∈ closure (stateSpaceToL2 e μ '' (hilbertHermPerp e : Set H)) := by
      rwa [← (lemUTM11 hμ).2.2.2.2.2.2.2.1]
    rw [Metric.mem_closure_iff]; intro ε hε
    let δ : ℝ := ε / 3
    have hδ : 0 < δ := by positivity
    rcases Metric.mem_closure_iff.mp hη₀_cl δ hδ with ⟨_, ⟨ζ₀, hζ₀, rfl⟩, hdist⟩
    have hd : ‖η₀ - stateSpaceToL2 e μ ζ₀‖ < δ := by simpa [dist_eq_norm] using hdist
    let r' : ℝ := r + δ
    let ζ : H := ζ₀ + (r' : ℂ) • e
    have hζ_mem : ζ ∈ measureHilbertCone e μ := by
      have hin : ⟪e, ζ⟫_ℂ = (r' : ℂ) := by
        dsimp only [ζ]; rw [inner_add_right, hζ₀.2, zero_add, inner_smul_right,
          inner_self_eq_norm_sq_to_K (𝕜 := ℂ), isHilbertUnit_norm e]; simp
      refine ⟨by dsimp only [ζ]; rw [star_add, hζ₀.1, star_smul, Complex.star_def,
        Complex.conj_ofReal, isHilbertUnit_star e], ?_⟩
      rw [show projPerp e ζ = ζ₀ by rw [projPerp_apply, hin]; dsimp only [ζ]; abel,
        hin, Complex.ofReal_re]
      have htri : ‖stateSpaceToL2 e μ ζ₀‖ ≤ ‖η₀‖ + ‖η₀ - stateSpaceToL2 e μ ζ₀‖ := by
        simpa [norm_sub_rev] using norm_le_norm_add_norm_sub' (stateSpaceToL2 e μ ζ₀) η₀
      dsimp only [r']; linarith
    refine ⟨stateSpaceToL2 e μ ζ, ⟨ζ, hζ_mem, rfl⟩, ?_⟩
    rw [dist_eq_norm, show η - stateSpaceToL2 e μ ζ =
      (η₀ - stateSpaceToL2 e μ ζ₀) - (δ : ℂ) • l2Unit μ by
        rw [hη_split]; dsimp only [ζ, r']
        rw [map_add, map_smul, stateSpaceToL2_unit, Complex.ofReal_add, add_smul]; abel]
    have hdu : ‖(δ : ℂ) • l2Unit μ‖ = δ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ.le, norm_l2Unit_of_prob, mul_one]
    calc ‖(η₀ - stateSpaceToL2 e μ ζ₀) - (δ : ℂ) • l2Unit μ‖
        ≤ ‖η₀ - stateSpaceToL2 e μ ζ₀‖ + ‖(δ : ℂ) • l2Unit μ‖ := norm_sub_le _ _
      _ < δ + δ := by linarith
      _ < ε := by dsimp only [δ]; linarith
  exact ⟨hunital, hsub_c, himg_cμ, hclos_cone, stateSpaceToL2_unit,
    (Set.image_mono hsub_c).trans himg_cμ, stateSpaceL2Proj_l2Unit, hP_pos⟩

end LemmaUTM2

/-! ### 5. Theorem `\label{thUTM1}`, Remark `\label{remUTM1}`, and Corollaries (lines 4865–5075) -/

section MainTheoremAndCorollaries

variable {e : H} [IsHilbertUnit e]

/-- **Theorem `\label{thUTM1}`** (lines 4865–4872): for `μ ∈ U(X)`,
`S(L²(X, μ)_+) = X̃ ∩ √2 ball L²(X, μ)_h` (under `η ↦ η μ`), and `ι^*(L²(X, μ)_+) ⊆ c`. -/
theorem thUTM1 {μ : Measure (HilbertStateSpace e)} (hμ : IsUnitalMeasure e μ) :
    let _prob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
    let _reg : μ.Regular := hμ.regular
    (∀ η : Lp ℂ 2 μ,
      toConj η ∈ pairedStateSpace hilbertPairing (l2Unit μ) (l2UnitalCone μ) ↔
        lpTwoToRadon μ η ∈ measuredStateSpace e ∧ star η = η ∧ ‖η‖ ≤ Real.sqrt 2) ∧
    (stateSpaceToL2 e μ).adjoint '' l2UnitalCone μ ⊆ hilbertCone e := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : μ.Regular := hμ.regular
  have hstate : ∀ η : Lp ℂ 2 μ,
      toConj η ∈ pairedStateSpace hilbertPairing (l2Unit μ) (l2UnitalCone μ) ↔
        lpTwoToRadon μ η ∈ measuredStateSpace e ∧ star η = η ∧ ‖η‖ ≤ Real.sqrt 2 := fun η ↦ by
    constructor
    · intro hη
      rcases (hilbertCone_pairedStateSpace_eq (star_l2Unit μ) norm_l2Unit_of_prob) ▸ hη with
        ⟨ξ₀, ⟨hξ_st, hξ_perp, hξ_norm⟩, heq⟩
      have hη_eq : η = ξ₀ + l2Unit μ := congrArg ConjHilbert.ofConj heq.symm
      have hη_st : star η = η := by rw [hη_eq, star_add, hξ_st, star_l2Unit]
      have hη_norm : ‖η‖ ≤ Real.sqrt 2 := by
        refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp ?_
        have horth : ⟪ξ₀, l2Unit μ⟫_ℂ = 0 := by rw [← inner_conj_symm, hξ_perp, map_zero]
        rw [hη_eq, @norm_add_sq ℂ, RCLike.re_to_complex, horth, Complex.zero_re, mul_zero,
          add_zero, norm_l2Unit_of_prob, one_pow, Real.sq_sqrt zero_le_two]
        nlinarith [norm_nonneg ξ₀]
      refine ⟨?_, hη_st, hη_norm⟩
      rw [mem_measuredStateSpace_iff, ← toConj_adjoint_stateSpaceToL2_of_hermitian hη_st]
      refine ⟨?_, fun ζ hζ ↦ ?_⟩
      · rw [hilbertPairing_apply, ofConj_toConj, ContinuousLinearMap.adjoint_inner_left,
          stateSpaceToL2_unit]; exact hη.1
      · rw [hilbertPairing_apply, ofConj_toConj, ContinuousLinearMap.adjoint_inner_left]
        exact hη.2 _ ((lemUTM2 hμ).2.2.2.2.2.1 ⟨ζ, hζ, rfl⟩)
    · rintro ⟨hmem_X, hη_st, hη_norm⟩
      rcases mem_measuredStateSpace_iff_exists_state.mp hmem_X with ⟨s, hs⟩
      have hu_in : ⟪l2Unit μ, η⟫_ℂ = 1 := by
        have h1 : hilbertPairing e (stateSpaceRepDual e (lpTwoToRadon μ η)) = 1 := by
          rw [hs]; exact s.mem_pairedStateSpace.1
        rw [← toConj_adjoint_stateSpaceToL2_of_hermitian hη_st, hilbertPairing_apply,
          ofConj_toConj, ContinuousLinearMap.adjoint_inner_left, stateSpaceToL2_unit] at h1
        rw [← inner_conj_symm, h1, map_one]
      let ξ₀ : Lp ℂ 2 μ := η - l2Unit μ
      have hξ_st : star ξ₀ = ξ₀ := by dsimp only [ξ₀]; rw [star_sub, hη_st, star_l2Unit]
      have hξ_perp : ⟪l2Unit μ, ξ₀⟫_ℂ = 0 := by
        dsimp only [ξ₀]
        rw [inner_sub_right, hu_in, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_l2Unit_of_prob]; simp
      have hξ_norm : ‖ξ₀‖ ≤ 1 := by
        have horth : ⟪ξ₀, l2Unit μ⟫_ℂ = 0 := by rw [← inner_conj_symm, hξ_perp, map_zero]
        have hsq : ‖η‖ ^ 2 ≤ 2 :=
          ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mpr hη_norm).trans_eq
            (Real.sq_sqrt zero_le_two)
        rw [show η = ξ₀ + l2Unit μ by dsimp only [ξ₀]; abel, @norm_add_sq ℂ, RCLike.re_to_complex,
          horth, Complex.zero_re, mul_zero, add_zero, norm_l2Unit_of_prob, one_pow] at hsq
        exact (sq_le_sq₀ (norm_nonneg ξ₀) zero_le_one).mp (by linarith)
      rw [l2UnitalCone_def, hilbertCone_pairedStateSpace_eq (star_l2Unit μ) norm_l2Unit_of_prob]
      exact ⟨ξ₀, ⟨hξ_st, hξ_perp, hξ_norm⟩, ConjHilbert.ext (by dsimp only [ξ₀]; simp)⟩
  refine ⟨hstate, ?_⟩
  rintro _ ⟨η, hη, rfl⟩
  rw [l2UnitalCone_def, mem_hilbertCone_iff_projPerp (star_l2Unit μ) norm_l2Unit_of_prob] at hη
  let r : ℝ := (⟪l2Unit μ, η⟫_ℂ).re
  rcases eq_or_lt_of_le ((norm_nonneg _).trans hη.2 : 0 ≤ r) with hr0 | hr_pos
  · have hpr0 : projPerp (l2Unit μ) η = 0 := norm_le_zero_iff.mp (hη.2.trans hr0.symm.le)
    have hin0 : ⟪l2Unit μ, η⟫_ℂ = 0 := by
      rw [← inner_eq_re_of_hermitian hη.1 (star_l2Unit μ)]
      change (r : ℂ) = 0; rw [hr0.symm, Complex.ofReal_zero]
    have h1 := projPerp_apply (l2Unit μ) η
    rw [hpr0, hin0, zero_smul, sub_zero] at h1; rw [← h1, map_zero]
    exact (isUnitalCone_hilbertCone (isHilbertUnit_star e) (isHilbertUnit_norm e)).zero_mem
  · let η' : Lp ℂ 2 μ := r⁻¹ • η
    have hη'_state : toConj η' ∈ pairedStateSpace hilbertPairing (l2Unit μ) (l2UnitalCone μ) := by
      rw [l2UnitalCone_def, hilbertCone_pairedStateSpace_eq (star_l2Unit μ) norm_l2Unit_of_prob]
      let ξ₀ : Lp ℂ 2 μ := r⁻¹ • projPerp (l2Unit μ) η
      have hpr_mem := projPerp_mem_hilbertHermPerp (star_l2Unit μ) norm_l2Unit_of_prob hη.1
      refine ⟨ξ₀, ⟨by dsimp only [ξ₀]; rw [star_smul, star_trivial, hpr_mem.1],
        by dsimp only [ξ₀]; rw [← algebraMap_smul ℂ, inner_smul_right, hpr_mem.2, mul_zero],
        by dsimp only [ξ₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
          inv_mul_le_iff₀ hr_pos, mul_one]; exact hη.2⟩, ConjHilbert.ext ?_⟩
      dsimp only [ofConj_toConj, ξ₀, η']
      have hsplit : η = projPerp (l2Unit μ) η + r • l2Unit μ := by
        rw [← algebraMap_smul ℂ]; change η = projPerp (l2Unit μ) η + (r : ℂ) • l2Unit μ
        dsimp only [r]; rw [inner_eq_re_of_hermitian hη.1 (star_l2Unit μ)]; simp [projPerp_apply]
      conv_rhs => rw [hsplit]
      rw [smul_add, inv_smul_smul₀ hr_pos.ne']
    have hX := (hstate η').mp hη'_state
    have hs_mem := hX.1
    rw [mem_measuredStateSpace_iff, ← toConj_adjoint_stateSpaceToL2_of_hermitian hX.2.1,
      hilbertCone_pairedStateSpace_eq (isHilbertUnit_star e) (isHilbertUnit_norm e)] at hs_mem
    rcases hs_mem with ⟨s₀, hs₀, heq⟩
    have hadj_mem : (stateSpaceToL2 e μ).adjoint η' ∈ hilbertCone e := by
      rw [show (stateSpaceToL2 e μ).adjoint η' = s₀ + (1 : ℂ) • e by
        simpa using (congrArg ConjHilbert.ofConj heq).symm]
      exact add_smul_unit_mem_hilbertCone (isHilbertUnit_star e) (isHilbertUnit_norm e)
        ⟨hs₀.1, hs₀.2.1⟩ hs₀.2.2
    rw [show (stateSpaceToL2 e μ).adjoint η = r • (stateSpaceToL2 e μ).adjoint η' by
      conv_lhs => rw [show η = r • η' by dsimp only [η']; rw [smul_inv_smul₀ hr_pos.ne'],
        ← algebraMap_smul ℂ r η']
      rw [map_smul, algebraMap_smul]]
    exact (isUnitalCone_hilbertCone (isHilbertUnit_star e) (isHilbertUnit_norm e)).smul_mem
      hr_pos.le hadj_mem

/-- **Remark `\label{remUTM1}` (general projected form)** (lines 4961–4968, 4994–5000): if
`μ ∈ U(X)` and `η ∈ L²(X, μ)_h` satisfies `ι^*(\overline{η}) = s ∈ X`, then `P η = η₀ + u`
(so `η = η₀ + u + (1 - P) η`) for `η₀ = P η - u ∈ im(P)_h^u`, and `ι^*(η₀) = s₀`. -/
theorem remUTM1 {μ : Measure (HilbertStateSpace e)} (hμ : IsUnitalMeasure e μ) :
    let _prob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
    ∀ {η : Lp ℂ 2 μ}, star η = η → ∀ {s : HilbertStateSpace e},
      toConj ((stateSpaceToL2 e μ).adjoint η) = s.toConjHilbert →
      let η₀ : Lp ℂ 2 μ := stateSpaceL2Proj e μ η - l2Unit μ
      η₀ ∈ stateSpaceL2RangeHermPerpUnit e μ ∧ stateSpaceL2Proj e μ η = η₀ + l2Unit μ ∧
        η = η₀ + l2Unit μ + (η - stateSpaceL2Proj e μ η) ∧
        (stateSpaceToL2 e μ).adjoint η₀ = s.perpPart := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : μ.Regular := hμ.regular
  intro _ η hη_st s hs η₀
  have hu_in : ⟪l2Unit μ, η⟫_ℂ = 1 := by
    have h1 : hilbertPairing e (toConj ((stateSpaceToL2 e μ).adjoint η)) = 1 := by
      rw [hs]; exact s.mem_pairedStateSpace.1
    rw [hilbertPairing_apply, ofConj_toConj, ContinuousLinearMap.adjoint_inner_left,
      stateSpaceToL2_unit] at h1
    rw [← inner_conj_symm, h1, map_one]
  refine ⟨⟨Submodule.sub_mem _ (stateSpaceL2Proj_mem η) l2Unit_mem_rangeClosure,
    by dsimp only [η₀]; rw [star_sub, ← stateSpaceL2Proj_star, hη_st, star_l2Unit],
    by dsimp only [η₀]; rw [inner_sub_right, inner_stateSpaceL2Proj_l2Unit, hu_in,
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_l2Unit_of_prob]; simp⟩,
    by dsimp only [η₀]; abel, by dsimp only [η₀]; abel, ?_⟩
  have hs' : (stateSpaceToL2 e μ).adjoint η = s.toConjHilbert.ofConj :=
    congrArg ConjHilbert.ofConj hs
  dsimp only [η₀]
  rw [map_sub, adjoint_stateSpaceToL2_comp_proj, adjoint_stateSpaceToL2_l2Unit hμ, hs',
    s.perpPart_def]

/-- **Remark `\label{remUTM1}` on `ι(H)⁻`**: when `η ∈ ι(H)⁻`, `η = η₀ + u` holds verbatim. -/
theorem remUTM1_of_mem_rangeClosure {μ : Measure (HilbertStateSpace e)}
    (hμ : IsUnitalMeasure e μ) :
    let _prob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
    ∀ {η : Lp ℂ 2 μ}, η ∈ stateSpaceL2RangeClosure e μ → star η = η →
      ∀ {s : HilbertStateSpace e}, toConj ((stateSpaceToL2 e μ).adjoint η) = s.toConjHilbert →
        ∃ η₀ ∈ stateSpaceL2RangeHermPerpUnit e μ,
          η = η₀ + l2Unit μ ∧ (stateSpaceToL2 e μ).adjoint η₀ = s.perpPart := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  intro _ η hη_cl hη_st s hs
  rcases remUTM1 hμ hη_st hs with ⟨hmem, hP, _, hadj⟩
  rw [stateSpaceL2Proj_eq_self_iff.mpr hη_cl] at hmem hP hadj
  exact ⟨η - l2Unit μ, hmem, hP, hadj⟩

/-- **Corollary `\label{corUTM1}`** (lines 4973–4990): if `μ ∈ U(X)` and `s` is a `μ`-mass with
`μ({s}) ≥ 1/2`, then `s = ι^*(\overline{η})` for a state `\overline{η} ∈ S(L²(X, μ)_+)`. -/
theorem corUTM1 {μ : Measure (HilbertStateSpace e)} (hμ : IsUnitalMeasure e μ)
    {s : HilbertStateSpace e} (hs : IsMass μ s) (hge : (1 / 2 : ℝ) ≤ μ.real {s}) :
    let _prob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
    ∃ η : Lp ℂ 2 μ, toConj η ∈ pairedStateSpace hilbertPairing (l2Unit μ) (l2UnitalCone μ) ∧
      toConj ((stateSpaceToL2 e μ).adjoint η) = s.toConjHilbert := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : μ.Regular := hμ.regular
  let η : Lp ℂ 2 μ := massDensityL2 μ s
  have hμs_pos : 0 < μ.real {s} :=
    ENNReal.toReal_pos ((isMass_iff μ s).mp hs).ne' (measure_ne_top μ {s})
  have hη_norm : ‖η‖ ≤ Real.sqrt 2 :=
    (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp <| by
      rw [norm_sq_massDensityL2 μ hs, Real.sq_sqrt zero_le_two]
      exact (inv_le_iff_one_le_mul₀ hμs_pos).mpr (by linarith)
  have hrad := lpTwoToRadon_massDensityL2 μ hs
  refine ⟨η, ((thUTM1 hμ).1 η).mpr ⟨by rw [hrad]; exact diracRadon_mem_measuredStateSpace s,
    star_massDensityL2 μ s, hη_norm⟩, ?_⟩
  rw [toConj_adjoint_stateSpaceToL2_of_hermitian (star_massDensityL2 μ s), hrad,
    stateSpaceRepDual_diracRadon]

/-- **Corollary `\label{corUTM21}`** (lines 5004–5016): for `μ ∈ U(X)` and any `μ`-mass `s ∈ X`,
`√(μ({s})) ‖s₀‖² ≤ ‖ι(s₀)‖₂ ≤ ‖s₀‖ ≤ ‖s₀'‖₂ ≤ √(μ({s})⁻¹ - 1)`,
`μ({s}) ≤ (1 + ‖s₀‖²)⁻¹`, and `μ({s}) ≤ 1/2` whenever `‖s₀‖ = 1`. -/
theorem corUTM21 {μ : Measure (HilbertStateSpace e)} (hμ : IsUnitalMeasure e μ)
    {s : HilbertStateSpace e} (hs : IsMass μ s) :
    let _prob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
    Real.sqrt (μ.real {s}) * ‖s.perpPart‖ ^ 2 ≤ ‖stateSpaceToL2 e μ s.perpPart‖ ∧
    ‖stateSpaceToL2 e μ s.perpPart‖ ≤ ‖s.perpPart‖ ∧ ‖s.perpPart‖ ≤ ‖massProjPerpL2 e μ s‖ ∧
    ‖massProjPerpL2 e μ s‖ ≤ Real.sqrt ((μ.real {s})⁻¹ - 1) ∧
    μ.real {s} ≤ (1 + ‖s.perpPart‖ ^ 2)⁻¹ ∧ (‖s.perpPart‖ = 1 → μ.real {s} ≤ 1 / 2) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : μ.Regular := hμ.regular
  let s' : Lp ℂ 2 μ := massDensityL2 μ s
  let s₀ : H := s.perpPart
  let s₀' : Lp ℂ 2 μ := massProjPerpL2 e μ s
  have hμs_pos : 0 < μ.real {s} :=
    ENNReal.toReal_pos ((isMass_iff μ s).mp hs).ne' (measure_ne_top μ {s})
  have hadj_s' : toConj ((stateSpaceToL2 e μ).adjoint s') = s.toConjHilbert := by
    rw [toConj_adjoint_stateSpaceToL2_of_hermitian (star_massDensityL2 μ s),
      lpTwoToRadon_massDensityL2 μ hs, stateSpaceRepDual_diracRadon]
  rcases remUTM1 hμ (star_massDensityL2 μ s) hadj_s' with ⟨hs₀'_mem, hPs', _, hadj_s₀'⟩
  have hs₀'_eq : stateSpaceL2Proj e μ s' - l2Unit μ = s₀' := rfl
  rw [hs₀'_eq] at hs₀'_mem hPs' hadj_s₀'
  have hineq1 : Real.sqrt (μ.real {s}) * ‖s₀‖ ^ 2 ≤ ‖stateSpaceToL2 e μ s₀‖ := by
    refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
    rw [mul_pow, Real.sq_sqrt hμs_pos.le, ← inner_self_eq_norm_sq (𝕜 := ℂ) (stateSpaceToL2 e μ s₀),
      stateSpaceToL2_apply, L2.inner_toLp_continuousMap]
    have hae : (fun t : HilbertStateSpace e ↦ stateSpaceRep e s₀ t *
        conj ((ContinuousMap.toLp 2 μ ℂ (stateSpaceRep e s₀) : HilbertStateSpace e → ℂ) t)) =ᵐ[μ]
        fun t ↦ ((‖stateSpaceRep e s₀ t‖ ^ 2 : ℝ) : ℂ) := by
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (stateSpaceRep e s₀)] with t ht
      rw [ht, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [integral_congr_ae hae, integral_complex_ofReal]
    change μ.real {s} * (‖s₀‖ ^ 2) ^ 2 ≤ ∫ t : HilbertStateSpace e, ‖stateSpaceRep e s₀ t‖ ^ 2 ∂μ
    have hval_s : ‖stateSpaceRep e s₀ s‖ = ‖s₀‖ ^ 2 := by
      rw [stateSpaceRep_apply, hilbertPairing_apply, s.ofConj_eq_perpPart_add_unit,
        inner_add_left, s.inner_unit_perpPart, add_zero]
      change ‖⟪s₀, s₀⟫_ℂ‖ = ‖s₀‖ ^ 2
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), norm_pow]; simp
    have hind_le : ∀ t : HilbertStateSpace e,
        Set.indicator {s} (fun _ ↦ (‖s₀‖ ^ 2) ^ 2) t ≤ ‖stateSpaceRep e s₀ t‖ ^ 2 := fun t ↦ by
      by_cases ht : t ∈ ({s} : Set (HilbertStateSpace e))
      · rw [Set.indicator_of_mem ht, Set.mem_singleton_iff.mp ht, hval_s]
      · rw [Set.indicator_of_notMem ht]; positivity
    calc μ.real {s} * (‖s₀‖ ^ 2) ^ 2
        = ∫ t : HilbertStateSpace e, Set.indicator {s} (fun _ ↦ (‖s₀‖ ^ 2) ^ 2) t ∂μ := by
          rw [integral_indicator isClosed_singleton.measurableSet, setIntegral_const, smul_eq_mul]
      _ ≤ ∫ t : HilbertStateSpace e, ‖stateSpaceRep e s₀ t‖ ^ 2 ∂μ :=
          integral_mono ((integrable_const _).indicator isClosed_singleton.measurableSet)
            ((stateSpaceRep e s₀).continuous.norm.pow 2).integrable_of_compactSpace hind_le
  have hineq2 : ‖stateSpaceToL2 e μ s₀‖ ≤ ‖s₀‖ :=
    norm_stateSpaceToL2_le_of_mem_hilbertPerp μ (mem_hilbertPerp_iff.mpr s.inner_unit_perpPart)
  have hineq3 : ‖s₀‖ ≤ ‖s₀'‖ := by
    by_cases h0 : ‖s₀‖ = 0
    · rw [h0]; exact norm_nonneg _
    · have hpos : 0 < ‖s₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      let z : H := (‖s₀‖⁻¹ : ℂ) • s₀
      have hz_perp : z ∈ hilbertPerp e := by
        dsimp only [z]; rw [mem_hilbertPerp_iff, inner_smul_right, s.inner_unit_perpPart, mul_zero]
      have hιz_le : ‖stateSpaceToL2 e μ z‖ ≤ 1 :=
        (norm_stateSpaceToL2_le_of_mem_hilbertPerp μ hz_perp).trans_eq (by
          dsimp only [z]; rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
            inv_mul_cancel₀ hpos.ne'])
      have hin : ⟪z, s₀⟫_ℂ = (‖s₀‖ : ℂ) := by
        have hne : (‖s₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
        dsimp only [z]; rw [inner_smul_left, map_inv₀, Complex.conj_ofReal,
          inner_self_eq_norm_sq_to_K (𝕜 := ℂ), sq]
        exact inv_mul_cancel_left₀ hne _
      calc ‖s₀‖ = ‖(‖s₀‖ : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
        _ = ‖⟪z, (stateSpaceToL2 e μ).adjoint s₀'⟫_ℂ‖ := by
            rw [hadj_s₀']; exact congrArg norm hin.symm
        _ = ‖⟪stateSpaceToL2 e μ z, s₀'⟫_ℂ‖ := by rw [ContinuousLinearMap.adjoint_inner_right]
        _ ≤ ‖stateSpaceToL2 e μ z‖ * ‖s₀'‖ := norm_inner_le_norm _ _
        _ ≤ 1 * ‖s₀'‖ := mul_le_mul_of_nonneg_right hιz_le (norm_nonneg _)
        _ = ‖s₀'‖ := one_mul _
  have hs'_norm_sq : ‖s'‖ ^ 2 = (μ.real {s})⁻¹ := norm_sq_massDensityL2 μ hs
  have hs₀'_sq_le : ‖s₀'‖ ^ 2 + 1 ≤ (μ.real {s})⁻¹ := by
    have horth1 : ⟪s₀', l2Unit μ⟫_ℂ = 0 := by rw [← inner_conj_symm, hs₀'_mem.2.2, map_zero]
    have hP_sq : ‖stateSpaceL2Proj e μ s'‖ ^ 2 = ‖s₀'‖ ^ 2 + 1 := by
      rw [hPs', @norm_add_sq ℂ, RCLike.re_to_complex, horth1, Complex.zero_re, mul_zero, add_zero,
        norm_l2Unit_of_prob, one_pow]
    linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_stateSpaceL2Proj_le s') 2]
  have hineq4 : ‖s₀'‖ ≤ Real.sqrt ((μ.real {s})⁻¹ - 1) :=
    (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp <| by
      rw [Real.sq_sqrt (by linarith [sq_nonneg ‖s₀'‖])]; linarith
  have hineq5 : μ.real {s} ≤ (1 + ‖s₀‖ ^ 2)⁻¹ :=
    (le_inv_comm₀ hμs_pos (by positivity)).mpr
      (by linarith [pow_le_pow_left₀ (norm_nonneg _) hineq3 2])
  exact ⟨hineq1, hineq2, hineq3, hineq4, hineq5, fun h1 ↦ hineq5.trans_eq (by rw [h1]; norm_num)⟩

/-- **Corollary `\label{corUTM2}`** (lines 5054–5074): for every `λ ∈ X̃`, there exist a unital
measure `μ ∈ U(X)` and `η ∈ L²(X, μ)` with `star η = η`, `‖η‖ ≤ √2`, `η μ ∈ X̃`, and
`λ - η μ ∈ H^⊥`. -/
theorem corUTM2 {lam : RadonCharge (HilbertStateSpace e)} (hlam : lam ∈ measuredStateSpace e) :
    ∃ (μ : Measure (HilbertStateSpace e)) (hμ : IsUnitalMeasure e μ) (η : Lp ℂ 2 μ),
      let _prob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
      let _reg : μ.Regular := hμ.regular
      star η = η ∧ ‖η‖ ≤ Real.sqrt 2 ∧
      lpTwoToRadon μ η ∈ measuredStateSpace e ∧ lam - lpTwoToRadon μ η ∈ hilbertPolar e := by
  rcases mem_measuredStateSpace_iff_exists_state.mp hlam with ⟨s, hs⟩
  let pts : Fin 2 → HilbertStateSpace e := ![s, s.symmOpp]
  let c : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let μ : Measure (HilbertStateSpace e) :=
    ∑ i ∈ (Finset.univ : Finset (Fin 2)), ENNReal.ofReal (c i) • Measure.dirac (pts i)
  have hμ : IsUnitalMeasure e μ :=
    (isUnitalMeasure_sum_dirac_iff Finset.univ c (fun i _ ↦ by fin_cases i <;> norm_num [c])
      (by simp [Fin.sum_univ_two, c]; norm_num) pts).mpr (by simp [Fin.sum_univ_two, c, pts])
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : μ.Regular := hμ.regular
  have hμs_ge_enn : ENNReal.ofReal (1 / 2 : ℝ) ≤ μ {s} := by
    rw [show μ {s} = ENNReal.ofReal (1 / 2 : ℝ) * Measure.dirac s {s} +
        ENNReal.ofReal (1 / 2 : ℝ) * Measure.dirac s.symmOpp {s} by
          simp [μ, Fin.sum_univ_two, c, pts],
      Measure.dirac_apply_of_mem (Set.mem_singleton s), mul_one]
    exact le_self_add
  have hs_mass : IsMass μ s :=
    (isMass_iff μ s).mpr ((ENNReal.ofReal_pos.mpr (by norm_num)).trans_le hμs_ge_enn)
  have hμs_ge : (1 / 2 : ℝ) ≤ μ.real {s} := by
    rw [measureReal_def]
    exact (ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm.trans_le
      (ENNReal.toReal_mono (measure_ne_top μ {s}) hμs_ge_enn)
  obtain ⟨η, hη_state, hadj⟩ := corUTM1 hμ hs_mass hμs_ge
  rcases ((thUTM1 hμ).1 η).mp hη_state with ⟨hη_X, hη_st, hη_norm⟩
  refine ⟨μ, hμ, η, hη_st, hη_norm, hη_X, ?_⟩
  rw [← stateSpaceRepDual_eq_zero_iff, map_sub, hs,
    ← toConj_adjoint_stateSpaceToL2_of_hermitian hη_st, hadj, sub_self]

end MainTheoremAndCorollaries

end StateSpaceL2Operators

/-! ### 6. Counterexample to Unprojected `η = η₀ + u` in Remark `\label{remUTM1}` -/

section RemUTM1Counterexample

/-- Concrete counterexample on a two-dimensional unital Hilbert `*`-space `(H, e)` showing that in
Remark `\label{remUTM1}` (`arXiv:1811.01170v1`, lines 4961–4968), `η ∈ L²(X, μ)_h` with
`ι^*(η) = s ∈ X` and `‖η‖₂ ≤ √2` need not satisfy `η = η₀ + u` for any `η₀ ∈ im(P)_h^u` when
`η ∉ ι(H)⁻`. -/
theorem remUTM1_counterexample :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : StarAddMonoid H)
      (_ : StarModule ℂ H) (_ : IsHilbertStarSpace H) (_ : CompleteSpace H)
      (e : H) (_ : IsHilbertUnit e) (μ : Measure (HilbertStateSpace e)) (hμ : IsUnitalMeasure e μ),
      let _prob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
      ∃ η : Lp ℂ 2 μ, star η = η ∧ ‖η‖ ≤ Real.sqrt 2 ∧
        toConj ((stateSpaceToL2 e μ).adjoint η) = (HilbertStateSpace.unitState e).toConjHilbert ∧
        ∀ η₀ ∈ stateSpaceL2RangeHermPerpUnit e μ, η ≠ η₀ + l2Unit μ := by
  classical
  let ν₁ : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  let ν₂ : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true
  have : IsFiniteMeasure ν₁ := ⟨by simp [ν₁]⟩
  have : IsFiniteMeasure ν₂ := ⟨by simp [ν₂]⟩
  let ν : Measure Bool := ν₁ + ν₂
  have : IsProbabilityMeasure ν := ⟨by
    simp only [ν, ν₁, ν₂, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  let H : Type := Lp ℂ 2 ν
  let e : H := l2Unit ν
  let vf : C(Bool, ℂ) := ⟨fun b ↦ if b then (1 : ℂ) else -1, continuous_of_discreteTopology⟩
  let v : H := ContinuousMap.toLp 2 ν ℂ vf
  have hv_ae : (v : Bool → ℂ) =ᵐ[ν] vf := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν vf
  have hv_st : star v = v := by
    rw [star_toLp_continuousMap]; congr 1; ext b; cases b <;> simp [vf]
  have hv_perp : ⟪e, v⟫_ℂ = 0 := by
    rw [inner_l2Unit_eq_integral, integral_congr_ae hv_ae, integral_add_measure
      vf.continuous.integrable_of_compactSpace vf.continuous.integrable_of_compactSpace,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp [vf, ENNReal.toReal_inv, RCLike.real_smul_eq_coe_mul]
  have hv_norm : ‖v‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_toLp_continuousMap]
    have hae : (fun b : Bool ↦ vf b * conj ((v : Bool → ℂ) b)) =ᵐ[ν] fun _ ↦ (1 : ℂ) := by
      filter_upwards [hv_ae] with b hb; rw [hb]; cases b <;> simp [vf]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]; norm_num
  have hspan : ∀ ζ : H, ∃ c₁ c₂ : ℂ, ζ = c₁ • e + c₂ • v := fun ζ ↦ by
    let a : ℂ := (ζ : Bool → ℂ) false; let b : ℂ := (ζ : Bool → ℂ) true
    let c₁ : ℂ := (a + b) / 2; let c₂ : ℂ := (b - a) / 2
    refine ⟨c₁, c₂, Lp.ext ?_⟩
    filter_upwards [Lp.coeFn_add (c₁ • e) (c₂ • v), Lp.coeFn_smul c₁ e, Lp.coeFn_smul c₂ v,
      coeFn_l2Unit ν, hv_ae] with x hadd hsm1 hsm2 he_ae hv_x
    rw [hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply]
    dsimp only [e]; rw [he_ae, hv_x]; cases x <;> simp [vf, c₁, c₂, a, b] <;> ring
  let s_pos : HilbertStateSpace e := HilbertStateSpace.ofPerpPart ⟨hv_st, hv_perp, hv_norm.le⟩
  have hs_pos_perp : s_pos.perpPart = v := HilbertStateSpace.perpPart_ofPerpPart _
  let s_neg : HilbertStateSpace e := s_pos.symmOpp
  let s_zero : HilbertStateSpace e := HilbertStateSpace.unitState e
  have hv_ne_zero : v ≠ 0 := fun h ↦ by rw [h, norm_zero] at hv_norm; norm_num at hv_norm
  have h_pos_ne_zero : s_pos ≠ s_zero := fun h ↦ hv_ne_zero <| by
    have h1 := congrArg HilbertStateSpace.perpPart h; simpa [hs_pos_perp, s_zero] using h1
  have h_neg_ne_zero : s_neg ≠ s_zero := fun h ↦ hv_ne_zero <| by
    have h1 := congrArg HilbertStateSpace.perpPart h; simpa [s_neg, hs_pos_perp, s_zero] using h1
  have h_pos_ne_neg : s_pos ≠ s_neg := fun h ↦ by
    have h1 := congrArg HilbertStateSpace.perpPart h
    simp only [s_neg, HilbertStateSpace.perpPart_symmOpp, hs_pos_perp] at h1
    have hn := congrArg norm <|
      show (2 : ℂ) • v = 0 by rw [two_smul, ← add_eq_zero_iff_eq_neg.mpr h1]
    rw [norm_smul, hv_norm, norm_zero] at hn; norm_num at hn
  let pts : Fin 3 → HilbertStateSpace e := ![s_pos, s_neg, s_zero]
  let c : Fin 3 → ℝ := ![1 / 4, 1 / 4, 1 / 2]
  let μ : Measure (HilbertStateSpace e) :=
    ∑ i ∈ (Finset.univ : Finset (Fin 3)), ENNReal.ofReal (c i) • Measure.dirac (pts i)
  have hμ : IsUnitalMeasure e μ := by
    refine (isUnitalMeasure_sum_dirac_iff Finset.univ c (fun i _ ↦ by fin_cases i <;> norm_num [c])
      (by simp [Fin.sum_univ_three, c]; norm_num) pts).mpr ?_
    rw [Fin.sum_univ_three]
    change (1 / 4 : ℝ) • s_pos.perpPart + (1 / 4 : ℝ) • s_neg.perpPart +
      (1 / 2 : ℝ) • s_zero.perpPart = 0
    rw [HilbertStateSpace.perpPart_symmOpp, HilbertStateSpace.perpPart_unitState, hs_pos_perp,
      smul_neg, smul_zero, add_zero, add_neg_cancel]
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : μ.Regular := hμ.regular
  have hμ_pos : μ.real {s_pos} = 1 / 4 := by
    rw [measureReal_def, show μ {s_pos} = ENNReal.ofReal (1 / 4 : ℝ) by
      simp [μ, Fin.sum_univ_three, c, pts, Measure.dirac_apply' _ isClosed_singleton.measurableSet,
        h_pos_ne_neg.symm, h_pos_ne_zero.symm], ENNReal.toReal_ofReal (by norm_num)]
  have hμ_neg : μ.real {s_neg} = 1 / 4 := by
    rw [measureReal_def, show μ {s_neg} = ENNReal.ofReal (1 / 4 : ℝ) by
      simp [μ, Fin.sum_univ_three, c, pts, Measure.dirac_apply' _ isClosed_singleton.measurableSet,
        h_pos_ne_neg, h_neg_ne_zero.symm], ENNReal.toReal_ofReal (by norm_num)]
  have hμ_zero : μ.real {s_zero} = 1 / 2 := by
    rw [measureReal_def, show μ {s_zero} = ENNReal.ofReal (1 / 2 : ℝ) by
      simp [μ, Fin.sum_univ_three, c, pts, Measure.dirac_apply' _ isClosed_singleton.measurableSet,
        h_pos_ne_zero, h_neg_ne_zero], ENNReal.toReal_ofReal (by norm_num)]
  let ind (x : HilbertStateSpace e) : Lp ℂ 2 μ :=
    indicatorConstLp 2 (s := {x}) isClosed_singleton.measurableSet (measure_ne_top μ {x}) (1 : ℂ)
  have hind_st (x : HilbertStateSpace e) : star (ind x) = ind x := by
    ext1; filter_upwards [Lp.coeFn_star (ind x),
      indicatorConstLp_coeFn (p := 2) (hs := isClosed_singleton.measurableSet)
        (hμs := measure_ne_top μ {x}) (c := (1 : ℂ))] with t h1 h2
    rw [h1, Pi.star_apply, h2]; by_cases ht : t ∈ ({x} : Set (HilbertStateSpace e)) <;> simp [ht]
  have hind_in_cont (x : HilbertStateSpace e) (f : C(HilbertStateSpace e, ℂ)) :
      ⟪ind x, ContinuousMap.toLp 2 μ ℂ f⟫_ℂ = (μ.real {x} : ℂ) * f x := by
    have hae : (ContinuousMap.toLp 2 μ ℂ f : _ → ℂ) =ᵐ[μ.restrict {x}] fun _ ↦ f x := by
      filter_upwards [ae_restrict_of_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ f),
        ae_restrict_mem isClosed_singleton.measurableSet] with t ht hmem
      rw [ht, Set.mem_singleton_iff.mp hmem]
    rw [L2.inner_indicatorConstLp_one, integral_congr_ae hae, setIntegral_const, Complex.real_smul]
  let ξ : Lp ℂ 2 μ := ind s_pos + ind s_neg - ind s_zero
  have hξ_st : star ξ = ξ := by dsimp only [ξ]; rw [star_sub, star_add, hind_st, hind_st, hind_st]
  have hξ_orth_e : ⟪stateSpaceToL2 e μ e, ξ⟫_ℂ = 0 := by
    rw [← inner_conj_symm, show ⟪ξ, stateSpaceToL2 e μ e⟫_ℂ = 0 by
      dsimp only [ξ]; rw [stateSpaceToL2_apply, inner_sub_left, inner_add_left, hind_in_cont,
        hind_in_cont, hind_in_cont, stateSpaceRep_unit, hμ_pos, hμ_neg, hμ_zero]; simp; norm_num,
      map_zero]
  have hξ_orth_v : ⟪stateSpaceToL2 e μ v, ξ⟫_ℂ = 0 := by
    have hv_pos : stateSpaceRep e v s_pos = 1 := by
      rw [stateSpaceRep_apply, hilbertPairing_apply, s_pos.ofConj_eq_perpPart_add_unit,
        hs_pos_perp, inner_add_left, hv_perp, add_zero, inner_self_eq_norm_sq_to_K (𝕜 := ℂ),
        hv_norm]; simp
    have hv_neg : stateSpaceRep e v s_neg = -1 := by
      rw [stateSpaceRep_apply, hilbertPairing_apply, s_neg.ofConj_eq_perpPart_add_unit,
        HilbertStateSpace.perpPart_symmOpp, hs_pos_perp, inner_add_left, inner_neg_left, hv_perp,
        add_zero, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hv_norm]; simp
    have hv_z : stateSpaceRep e v s_zero = 0 := by
      rw [stateSpaceRep_apply, hilbertPairing_apply]; exact hv_perp
    rw [← inner_conj_symm, show ⟪ξ, stateSpaceToL2 e μ v⟫_ℂ = 0 by
      dsimp only [ξ]; rw [stateSpaceToL2_apply, inner_sub_left, inner_add_left, hind_in_cont,
        hind_in_cont, hind_in_cont, hv_pos, hv_neg, hv_z, hμ_pos, hμ_neg, hμ_zero]; norm_num,
      map_zero]
  have hξ_orth : ξ ∈ (stateSpaceL2RangeClosure e μ)ᗮ := by
    rw [mem_orthogonal_stateSpaceL2RangeClosure_iff]
    intro ζ; rcases hspan ζ with ⟨c₁, c₂, rfl⟩
    rw [map_add, map_smul, map_smul, inner_add_left, inner_smul_left, inner_smul_left,
      hξ_orth_e, hξ_orth_v, mul_zero, mul_zero, add_zero]
  have hind_pair (x y : HilbertStateSpace e) :
      ⟪ind x, ind y⟫_ℂ = if x = y then (μ.real {x} : ℂ) else 0 := by
    dsimp only [ind]; rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hemp : ({x} ∩ {y} : Set _) = ∅ := Set.singleton_inter_eq_empty.mpr (by simpa using hxy)
      simp [hxy, hemp]
  have hξ_norm_sq : ‖ξ‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]; dsimp only [ξ]
    simp only [inner_sub_left, inner_add_left, inner_sub_right, inner_add_right, hind_pair,
      h_pos_ne_neg, h_pos_ne_neg.symm, h_pos_ne_zero, h_pos_ne_zero.symm, h_neg_ne_zero,
      h_neg_ne_zero.symm, ite_true, ite_false, hμ_pos, hμ_neg, hμ_zero]; norm_num
  have hξ_ne_zero : ξ ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, zero_pow two_ne_zero] at hξ_norm_sq; norm_num at hξ_norm_sq
  let η : Lp ℂ 2 μ := l2Unit μ + ξ
  have hη_st : star η = η := by dsimp only [η]; rw [star_add, star_l2Unit, hξ_st]
  have hη_norm : ‖η‖ ≤ Real.sqrt 2 := by
    refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp ?_
    have horth : ⟪l2Unit μ, ξ⟫_ℂ = 0 := by rw [← stateSpaceToL2_unit]; exact hξ_orth_e
    rw [show η = l2Unit μ + ξ from rfl, @norm_add_sq ℂ, RCLike.re_to_complex, horth,
      Complex.zero_re, mul_zero, add_zero, norm_l2Unit_of_prob, one_pow, hξ_norm_sq,
      Real.sq_sqrt zero_le_two]; norm_num
  have hadj_η : toConj ((stateSpaceToL2 e μ).adjoint η) =
      (HilbertStateSpace.unitState e).toConjHilbert := by
    dsimp only [η]
    rw [map_add, adjoint_stateSpaceToL2_l2Unit hμ, adjoint_stateSpaceToL2_eq_zero_iff.mpr hξ_orth,
      add_zero, HilbertStateSpace.unitState_toConjHilbert]
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, e, inferInstance, μ, hμ, η, hη_st, hη_norm, hadj_η, fun η₀ hη₀ heq ↦ ?_⟩
  have hPη : stateSpaceL2Proj e μ η = η :=
    stateSpaceL2Proj_eq_self_iff.mpr (heq ▸ Submodule.add_mem _ hη₀.1 l2Unit_mem_rangeClosure)
  dsimp only [η] at hPη
  rw [map_add, stateSpaceL2Proj_l2Unit, stateSpaceL2Proj_eq_zero_iff.mpr hξ_orth, add_zero] at hPη
  exact hξ_ne_zero (add_left_cancel (hPη.symm.trans (add_zero (l2Unit μ)).symm))
end RemUTM1Counterexample
end
end Papers.arxiv_1811_01170

