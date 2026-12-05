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

public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Papers.arxiv_1811_01170.PositiveMapsHilbert
public import Papers.arxiv_1811_01170.RadonMeasures
public import TauCeti.MeasureTheory.Function.Lp.Star

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.ContinuousMap.Ordered

/-!
# The Unital Cone `L²(X, μ)_+`, `min C(X)_+`, and Measure Equivalence (Section 4.2)

Formalization of Section 4.2 (`\label{subsecL1XM}`, `\label{propPTT1}`, `\label{exm11}`,
`\label{cormin12}`, the indicator-positivity Proposition at line 2830, and unitary equivalence of
mutually absolutely continuous probability measures at lines 2858–2894) from Anar Dosi's paper
*Separable morphisms of operator Hilbert systems, Pietsch factorizations and entanglement breaking
maps* (`arXiv:1811.01170`, `arXiv:1811.01170v1`).

## Main declarations

* `Papers.«arxiv-1811.01170».continuousPosCone`, `continuousMatrixPosCone`, `radonPairing`,
  `pairedStateSpace_continuousPosCone_eq`, `orderNorm_continuousPosCone_eq_norm`, `propPTT1`:
  `C(X)_+`, `M(C(X))_+`, Radon duality, `S(C(X)_+) = 𝒫(X)`, `‖v‖_e = ‖v‖_∞`, and Proposition
  `\label{propPTT1}` (`M(C(X))_+ = min C(X)_+`).
* `Papers.«arxiv-1811.01170».instIsHilbertStarSpaceLp`, `l2Unit`, `norm_toLp_two`,
  `l2UnitalCone`, `l2PointwiseCone`: Hilbert `*`-space `L²(X, μ)`, `*`-linearity and norm
  `‖ι‖ = μ(X)^{1/2}` of `ι : C(X) →L[ℂ] L²(X, μ)`, `L²(X, μ)_+`, and the pointwise a.e. cone.
* `Papers.«arxiv-1811.01170».exm11Measure`, `exm11PerpLp`, `exm11Lp`,
  `exm11Lp_mem_l2UnitalCone`, `exm11Lp_notMem_l2PointwiseCone`: Example `\label{exm11}` on
  `[-1, 1]` with normalized Lebesgue measure `2⁻¹ dt`.
* `Papers.«arxiv-1811.01170».cormin12`, `cormin12_atom`, `toLp_mem_l2UnitalCone_of_sub_le`,
  `abs_sub_integral_le_of_toLp_mem_l2UnitalCone`, `exists_not_mem_l2UnitalCone_of_lt_half`,
  `indicator_mem_l2UnitalCone_iff`: Corollary `\label{cormin12}`, the Remark at lines 2810–2828,
  non-positivity of `ι`, and `χ_A ∈ L²(X, μ)_+ ↔ μ(A) ≥ 1/2` for `μ(A) > 0`.
* `Papers.«arxiv-1811.01170».closedIdeal_measureToHermitian_eq_iff`, `rnDensity`,
  `l2UnitaryOfMutuallyAC`, `image_l2UnitalCone_l2UnitaryOfMutuallyAC`,
  `l2UnitaryOfMutuallyAC_comp_toLp_eq_iff`: Radon–Nikodym `*`-linear unitary `U(η) = η / √k`
  between `L²(X, μ)` and `L²(X, μ')` for equivalent probability measures `μ ∼ μ'`.

## Source correspondence

* `main.tex`, Section 4.2 (`\label{subsecL1XM}`, lines 2678–2894).
-/

@[expose] public section

namespace Papers.arxiv_1811_01170

open MeasureTheory Set Filter
open scoped ComplexOrder ENNReal NNReal InnerProductSpace Matrix MatrixOrder Topology
open scoped Papers.arxiv_1811_01170

noncomputable section

/-! ### 1. `C(X)_+`, `M(C(X))_+`, Radon Pairing, and Proposition `propPTT1` -/

section ContinuousPosCone

/-- Scalar positive cone `C(X)_+ = {v ∈ C(X, ℂ) | ∀ t, 0 ≤ v t}` (under `ComplexOrder`). -/
def continuousPosCone (X : Type*) [TopologicalSpace X] : Set C(X, ℂ) :=
  {v : C(X, ℂ) | ∀ t : X, 0 ≤ v t}

theorem continuousPosCone_def (X : Type*) [TopologicalSpace X] :
    continuousPosCone X = {v : C(X, ℂ) | ∀ t : X, 0 ≤ v t} := rfl

@[simp] theorem mem_continuousPosCone_iff {X : Type*} [TopologicalSpace X] {v : C(X, ℂ)} :
    v ∈ continuousPosCone X ↔ ∀ t : X, 0 ≤ v t := Iff.rfl

/-- Matrix positive cone `M(C(X))_+` identified with `C(X, M_n)_+` (lines 2681–2682). -/
def continuousMatrixPosCone (X : Type*) [TopologicalSpace X] : QuantumSet C(X, ℂ) :=
  fun n ↦ {v : Matrix (Fin n) (Fin n) C(X, ℂ) |
    ∀ t : X, (Matrix.of fun i j ↦ v i j t).PosSemidef}

theorem continuousMatrixPosCone_def (X : Type*) [TopologicalSpace X] :
    continuousMatrixPosCone X = fun n ↦ {v : Matrix (Fin n) (Fin n) C(X, ℂ) |
      ∀ t : X, (Matrix.of fun i j ↦ v i j t).PosSemidef} := rfl

@[simp] theorem mem_continuousMatrixPosCone_iff {X : Type*} [TopologicalSpace X] {n : ℕ}
    {v : Matrix (Fin n) (Fin n) C(X, ℂ)} :
    v ∈ continuousMatrixPosCone X n ↔
      ∀ t : X, (Matrix.of fun i j ↦ v i j t).PosSemidef := Iff.rfl

theorem isUnitalCone_continuousPosCone (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    IsUnitalCone (1 : C(X, ℂ)) (continuousPosCone X) := by
  refine ⟨fun v hv ↦ ?_, fun u v hu hv t ↦ add_nonneg (hu t) (hv t),
    fun r hr v hv t ↦ ?_, fun v hv ↦ ?_⟩
  · ext t
    simpa [Complex.star_def, Complex.conj_eq_iff_im] using (Complex.nonneg_iff.mp (hv t)).2.symm
  · change 0 ≤ (r : ℂ) * v t
    exact mul_nonneg (Complex.nonneg_iff.mpr ⟨hr, Complex.ofReal_im r⟩) (hv t)
  · refine ⟨‖v‖ + 1, by positivity, fun t ↦ ?_⟩
    have him : (v t).im = 0 := Complex.conj_eq_iff_im.mp
      (by simpa [Complex.star_def] using congrArg (fun f : C(X, ℂ) ↦ f t) hv)
    have hbd : |(v t).re| ≤ ‖v‖ := (Complex.abs_re_le_norm (v t)).trans (v.norm_coe_le_norm t)
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
      smul_eq_mul, mul_one, Complex.nonneg_iff, Complex.add_re, Complex.ofReal_re,
      Complex.add_im, Complex.ofReal_im, him, add_zero, and_true]
    linarith [(abs_le.mp hbd).1]

theorem isQuantumCone_continuousMatrixPosCone (X : Type*) [TopologicalSpace X] :
    IsQuantumCone (continuousMatrixPosCone X) := by
  refine ⟨fun n v hv ↦ ?_, fun {n} v w hv hw t ↦ ?_, fun {m n} a v hv t ↦ ?_⟩
  · refine Matrix.ext fun i j ↦ ContinuousMap.ext fun t ↦ ?_
    simpa [Matrix.conjTranspose_apply] using
      congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) (hv t).isHermitian.eq
  · exact (show (Matrix.of fun i j ↦ (v + w) i j t) =
      (Matrix.of fun i j ↦ v i j t) + Matrix.of fun i j ↦ w i j t by ext; rfl) ▸ (hv t).add (hw t)
  · have heq : (Matrix.of fun i j ↦ (Matrix.opBimodule aᴴ v a) i j t) =
        aᴴ * (Matrix.of fun i j ↦ v i j t) * a := by
      ext i j
      simp only [Matrix.opBimodule_apply, ContinuousMap.coe_sum, Finset.sum_apply,
        ContinuousMap.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [heq]; exact (hv t).conjTranspose_mul_mul_same a

private lemma posSemidef_fin1_of_nonneg {z : ℂ} (hz : 0 ≤ z) :
    (Matrix.of fun (_ _ : Fin 1) ↦ z).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i; fin_cases j
             simpa [Matrix.conjTranspose_apply, Complex.conj_eq_iff_im] using
               (Complex.nonneg_iff.mp hz).2.symm, fun ξ ↦ ?_⟩
  have hval : star ξ ⬝ᵥ ((Matrix.of fun (_ _ : Fin 1) ↦ z) *ᵥ ξ) =
      ((Complex.normSq (ξ 0) : ℝ) : ℂ) * z := by
    simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Pi.star_apply, Matrix.of_apply, Complex.normSq_eq_conj_mul_self,
      Complex.star_def]; ring
  exact hval ▸ mul_nonneg (Complex.nonneg_iff.mpr ⟨Complex.normSq_nonneg _, rfl⟩) hz

theorem levelOneSlice_continuousMatrixPosCone (X : Type*) [TopologicalSpace X] :
    levelOneSlice (continuousMatrixPosCone X) = continuousPosCone X := by
  ext v
  simp only [mem_levelOneSlice_iff, mem_continuousMatrixPosCone_iff, mem_continuousPosCone_iff]
  exact ⟨fun hv t ↦ by simpa using (hv t).diag_nonneg (i := (0 : Fin 1)),
    fun hv t ↦ posSemidef_fin1_of_nonneg (hv t)⟩

theorem isUnitalQuantumCone_continuousMatrixPosCone (X : Type*) [TopologicalSpace X]
    [CompactSpace X] :
    IsUnitalQuantumCone (1 : C(X, ℂ)) (continuousMatrixPosCone X) := by
  have hc := isUnitalCone_continuousPosCone X
  have hsub : levelOneQuantumSet (continuousPosCone X) ⊆q continuousMatrixPosCone X := by
    rw [levelOneQuantumSet_subset_iff, levelOneSlice_continuousMatrixPosCone]
  exact (lemPTT_coneHull hc).mono (isQuantumCone_continuousMatrixPosCone X)
    (quantumConeHull_min hsub (isQuantumCone_continuousMatrixPosCone X))

section RadonDuality

/-- Canonical bilinear pairing `⟨v, μ⟩ = ∫ v dμ` between `C(X, ℂ)` and `RadonCharge X`. -/
def radonPairing (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] : C(X, ℂ) →ₗ[ℂ] RadonCharge X →ₗ[ℂ] ℂ where
  toFun v :=
    { toFun μ := toDualRadonEquiv μ v
      map_add' μ₁ μ₂ := by rw [map_add]; rfl
      map_smul' c μ := by rw [map_smul]; rfl }
  map_add' v₁ v₂ := by ext μ; exact (toDualRadonEquiv μ).map_add v₁ v₂
  map_smul' c v := by ext μ; exact (toDualRadonEquiv μ).map_smul c v

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

theorem radonPairing_apply (v : C(X, ℂ)) (μ : RadonCharge X) :
    radonPairing X v μ = toDualRadonEquiv μ v := rfl

omit [CompactSpace X] in
private lemma regular_dirac_local (t : X) : (Measure.dirac t).Regular := by
  have houter : (Measure.dirac t).OuterRegular := ⟨fun A hA r hr ↦ by
    by_cases ht : t ∈ A
    · exact ⟨Set.univ, subset_univ A, isOpen_univ,
        by simpa [Measure.dirac_apply' t hA, Set.indicator_of_mem ht] using hr⟩
    · refine ⟨{t}ᶜ, fun x hx hxt ↦ ht (Set.mem_singleton_iff.mp hxt ▸ hx),
        isClosed_singleton.isOpen_compl, ?_⟩
      have h0 : Measure.dirac t A = 0 := by simp [Measure.dirac_apply' t hA, ht]
      rw [h0] at hr
      simpa [Measure.dirac_apply' t isClosed_singleton.isOpen_compl.measurableSet] using hr⟩
  refine @Measure.Regular.mk _ _ _ _ inferInstance houter fun U hU r hr ↦ ?_
  have hUpos : 0 < Measure.dirac t U := bot_le.trans_lt hr
  have ht : t ∈ U := by
    by_contra hnot; simp [Measure.dirac_apply' t hU.measurableSet, hnot] at hUpos
  exact ⟨{t}, singleton_subset_iff.mpr ht, isCompact_singleton,
    by simpa [Measure.dirac_apply' t hU.measurableSet, Set.indicator_of_mem ht] using hr⟩

theorem radonPairing_measureToRadon (v : C(X, ℂ)) (ν : Measure X) [IsFiniteMeasure ν] [ν.Regular] :
    radonPairing X v (measureToRadon ν) = ∫ t, v t ∂ν := by
  rw [radonPairing_apply, toDualRadonEquiv_apply, VectorMeasure.regularSubmodule.toDual_apply,
    coe_measureToRadon, VectorMeasure.integral_mul_withDensityᵥ (integrable_const (1 : ℂ))]
  simp

theorem radonPairing_hermitianToRadon_dirac (v : C(X, ℂ)) (t : X) :
    radonPairing X v (hermitianToRadon (diracHermitian t)) = v t := by
  have : (Measure.dirac t).Regular := regular_dirac_local t
  have heq : hermitianToRadon (diracHermitian t) = measureToRadon (Measure.dirac t) := by
    apply Subtype.ext
    rw [coe_hermitianToRadon, coe_diracHermitian_eq_measureDirac, coe_measureToRadon]
    ext A hA
    rw [VectorMeasure.scalarMeasureOfReal_apply, Measure.toSignedMeasure_apply_measurable hA,
      MeasureTheory.withDensityᵥ_apply (integrable_const (1 : ℂ)) hA, setIntegral_const,
      RCLike.real_smul_eq_coe_mul, mul_one]
  rw [heq, radonPairing_measureToRadon, integral_dirac]

private lemma dirac_mem_pairedStateSpace_continuousPosCone (t : X) :
    hermitianToRadon (diracHermitian t) ∈
      pairedStateSpace (radonPairing X) (1 : C(X, ℂ)) (continuousPosCone X) :=
  ⟨by rw [radonPairing_hermitianToRadon_dirac]; rfl,
    fun v hv ↦ by rw [radonPairing_hermitianToRadon_dirac]; exact hv t⟩

theorem isDualPair_radonPairing : IsDualPair (radonPairing X) := by
  refine ⟨fun v hv ↦ ?_, fun μ hμ ↦ ?_⟩
  · ext t
    have h := hv (hermitianToRadon (diracHermitian t))
    rwa [radonPairing_hermitianToRadon_dirac] at h
  · exact toDualRadonEquiv.injective (ContinuousLinearMap.ext fun v ↦ by
      simpa [radonPairing_apply] using hμ v)

/-- State space identification `S(C(X)_+) = 𝒫(X)` (lines 2693–2697). -/
theorem pairedStateSpace_continuousPosCone_eq :
    pairedStateSpace (radonPairing X) (1 : C(X, ℂ)) (continuousPosCone X) =
      {μ : RadonCharge X |
        ∃ (ν : Measure X) (_ : IsProbabilityMeasure ν) (_ : ν.Regular),
          μ = measureToRadon ν} := by
  ext μ
  simp only [mem_pairedStateSpace_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, hpos⟩
    have hreal : ∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ (toDualRadonEquiv μ (f.realToRCLike ℂ)).re ∧
        (toDualRadonEquiv μ (f.realToRCLike ℂ)).im = 0 := fun f hf ↦ by
      have hmem : f.realToRCLike ℂ ∈ continuousPosCone X := fun t ↦
        Complex.nonneg_iff.mpr ⟨hf t, rfl⟩
      have hp := hpos _ hmem
      rw [radonPairing_apply] at hp
      exact ⟨(Complex.nonneg_iff.mp hp).1, (Complex.nonneg_iff.mp hp).2.symm⟩
    let L : C(X, ℝ) →ₗ[ℝ] ℝ :=
      { toFun f := (toDualRadonEquiv μ (f.realToRCLike ℂ)).re
        map_add' f g := by
          rw [show (f + g).realToRCLike ℂ = f.realToRCLike ℂ + g.realToRCLike ℂ by
            ext t; simp [ContinuousMap.realToRCLike], map_add, Complex.add_re]
        map_smul' c f := by
          rw [show (c • f).realToRCLike ℂ = (c : ℂ) • f.realToRCLike ℂ by
            ext t; simp [ContinuousMap.realToRCLike], map_smul, smul_eq_mul,
            Complex.re_ofReal_mul]; rfl }
    obtain ⟨ν, hν_reg, hν_int⟩ := LinearMap.exists_regular_integral_eq L fun f hf ↦ (hreal f hf).1
    have : IsFiniteMeasure ν := ⟨by simp [isCompact_univ.measure_lt_top]⟩
    have him0 : ∀ f : C(X, ℝ), (toDualRadonEquiv μ (f.realToRCLike ℂ)).im = 0 := fun f ↦ by
      let fp : C(X, ℝ) := ⟨fun t ↦ max (f t) 0, f.continuous.max continuous_const⟩
      let fn : C(X, ℝ) := ⟨fun t ↦ max (-f t) 0, f.continuous.neg.max continuous_const⟩
      have hsub : f.realToRCLike ℂ = fp.realToRCLike ℂ - fn.realToRCLike ℂ := by
        ext t; simp [ContinuousMap.realToRCLike, fp, fn, ← Complex.ofReal_sub]
      rw [hsub, map_sub, Complex.sub_im,
        (hreal fp fun _ ↦ le_max_right _ _).2, (hreal fn fun _ ↦ le_max_right _ _).2, sub_zero]
    have hν_apply : ∀ f : C(X, ℝ),
        ((∫ t, f t ∂ν : ℝ) : ℂ) = toDualRadonEquiv μ (f.realToRCLike ℂ) := fun f ↦
      Complex.ext (by rw [Complex.ofReal_re]; exact hν_int f) (by rw [Complex.ofReal_im, him0 f])
    have hprob_real : ν.real Set.univ = 1 := by
      have h := hν_int (1 : C(X, ℝ))
      have h1eq : ((1 : C(X, ℝ)).realToRCLike ℂ) = (1 : C(X, ℂ)) := by
        ext t; simp [ContinuousMap.realToRCLike]
      change ∫ _, (1 : ℝ) ∂ν = (toDualRadonEquiv μ ((1 : C(X, ℝ)).realToRCLike ℂ)).re at h
      rw [integral_const, smul_eq_mul, mul_one, h1eq, ← radonPairing_apply, h1, Complex.one_re] at h
      exact h
    have hprob : IsProbabilityMeasure ν := ⟨by
      rw [← ENNReal.ofReal_toReal (measure_ne_top ν Set.univ), ← measureReal_def, hprob_real,
        ENNReal.ofReal_one]⟩
    refine ⟨ν, hprob, hν_reg, toDualRadonEquiv.injective <| ContinuousLinearMap.ext fun v ↦ ?_⟩
    let vr : C(X, ℝ) := ⟨fun t ↦ (v t).re, Complex.continuous_re.comp v.continuous⟩
    let vi : C(X, ℝ) := ⟨fun t ↦ (v t).im, Complex.continuous_im.comp v.continuous⟩
    have hv_eq : v = vr.realToRCLike ℂ + Complex.I • vi.realToRCLike ℂ := by
      ext t; simp [ContinuousMap.realToRCLike, vr, vi, mul_comm Complex.I, Complex.re_add_im]
    symm
    rw [← radonPairing_apply, radonPairing_measureToRadon]
    conv_rhs => rw [hv_eq]
    rw [map_add, map_smul, ← hν_apply vr, ← hν_apply vi, smul_eq_mul]
    have hint_r : Integrable (fun t ↦ (vr t : ℂ)) ν :=
      Complex.ofRealCLM.integrable_comp (vr.integrable ν)
    have hint_i : Integrable (fun t ↦ Complex.I * (vi t : ℂ)) ν :=
      (Complex.ofRealCLM.integrable_comp (vi.integrable ν)).const_mul Complex.I
    have hv_pt : ∀ t, v t = (vr t : ℂ) + Complex.I * (vi t : ℂ) := fun t ↦ by
      simp [vr, vi, mul_comm Complex.I, Complex.re_add_im]
    rw [integral_congr_ae (ae_of_all _ hv_pt), integral_add hint_r hint_i, integral_const_mul,
      integral_complex_ofReal, integral_complex_ofReal]
  · rintro ⟨ν, hprob, hreg, rfl⟩
    refine ⟨by rw [radonPairing_measureToRadon]; simp, fun v hv ↦ ?_⟩
    rw [radonPairing_measureToRadon]
    have hv_eq : ∫ t, v t ∂ν = ∫ t, ((v t).re : ℂ) ∂ν :=
      integral_congr_ae (ae_of_all _ fun t ↦ Complex.ext rfl (Complex.nonneg_iff.mp (hv t)).2.symm)
    rw [hv_eq, integral_complex_ofReal, Complex.nonneg_iff]
    exact ⟨integral_nonneg fun t ↦ (Complex.nonneg_iff.mp (hv t)).1, rfl⟩

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
/-- Every algebraic state `σ ∈ coneStateSpace 1 C(X)_+` is contractive (`‖σ v‖ ≤ ‖v‖_∞`). -/
theorem coneStateSpace_continuousPosCone_norm_le
    {σ : C(X, ℂ) →ₗ[ℂ] ℂ} (hσ : σ ∈ coneStateSpace (1 : C(X, ℂ)) (continuousPosCone X))
    (v : C(X, ℂ)) : ‖σ v‖ ≤ ‖v‖ := by
  have hc := isUnitalCone_continuousPosCone X
  by_cases h0 : σ v = 0
  · rw [h0, norm_zero]; exact norm_nonneg v
  · have hpos : 0 < ‖σ v‖ := norm_pos_iff.mpr h0
    let c : ℂ := ((‖σ v‖⁻¹ : ℝ) : ℂ) * star (σ v)
    have hc_norm : ‖c‖ = 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), norm_star,
        inv_mul_cancel₀ hpos.ne']
    let u : C(X, ℂ) := realPart (c • v)
    have hu_mem : (‖v‖ : ℂ) • (1 : C(X, ℂ)) - u ∈ continuousPosCone X := fun t ↦ by
      have hut : u t = (((c * v t).re : ℝ) : ℂ) := by
        change ((2 : ℝ)⁻¹ : ℝ) • (c * v t + star (c * v t)) = _
        rw [← Complex.coe_smul]; apply Complex.ext <;> simp <;> ring
      have hle : (c * v t).re ≤ ‖v‖ := (Complex.re_le_norm _).trans
        (by rw [norm_mul, hc_norm, one_mul]; exact v.norm_coe_le_norm t)
      simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
        smul_eq_mul, mul_one, hut, Complex.nonneg_iff, Complex.sub_re, Complex.ofReal_re,
        Complex.sub_im, Complex.ofReal_im, sub_self, and_true]
      linarith
    have hσu : σ u = (‖σ v‖ : ℂ) := by
      rw [show u = (2 : ℝ)⁻¹ • (c • v + star (c • v)) from rfl, ← Complex.coe_smul,
        map_smul, map_add, coneStateSpace_map_star hc hσ (c • v), map_smul, smul_eq_mul,
        smul_eq_mul]
      have hprod : c * σ v = (‖σ v‖ : ℂ) := by
        dsimp only [c]
        rw [mul_assoc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          ← Complex.ofReal_mul]
        congr 1; field_simp [hpos.ne']
      rw [hprod, Complex.star_def, Complex.conj_ofReal]; apply Complex.ext <;> simp; ring
    have hge := (Complex.nonneg_iff.mp (hσ.2 _ hu_mem)).1
    rw [map_sub, map_smul, hσ.1, hσu, smul_eq_mul, mul_one, Complex.sub_re,
      Complex.ofReal_re, Complex.ofReal_re] at hge
    linarith

/-- Paired order-norm identity `‖v‖_e = ‖v‖_∞` on `C(X, ℂ)` (lines 2700–2710). -/
theorem pairedOrderNorm_continuousPosCone_eq_norm (v : C(X, ℂ)) :
    pairedOrderNorm (radonPairing X) (1 : C(X, ℂ)) (continuousPosCone X) v = ‖v‖ := by
  rw [pairedOrderNorm_def]
  refine le_antisymm (Real.sSup_le (fun _ ⟨μ, hμ, hr⟩ ↦
    hr ▸ coneStateSpace_continuousPosCone_norm_le (X := X) (hσ := hμ) v) (norm_nonneg v)) ?_
  rw [ContinuousMap.norm_eq_iSup_norm]
  by_cases hX : Nonempty X
  · refine ciSup_le fun t ↦ ?_
    have hbdd : BddAbove {r : ℝ |
        ∃ w ∈ pairedStateSpace (radonPairing X) (1 : C(X, ℂ)) (continuousPosCone X),
          r = ‖radonPairing X v w‖} :=
      ⟨‖v‖, fun _ ⟨w, hw, hr⟩ ↦ hr ▸ coneStateSpace_continuousPosCone_norm_le (X := X) (hσ := hw) v⟩
    refine le_csSup hbdd ⟨hermitianToRadon (diracHermitian t),
      dirac_mem_pairedStateSpace_continuousPosCone t, ?_⟩
    rw [radonPairing_hermitianToRadon_dirac]
  · have : IsEmpty X := not_nonempty_iff.mp hX
    simp only [Real.iSup_of_isEmpty]
    exact Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

/-- Algebraic order-norm identity `‖v‖_e = ‖v‖_∞` on `C(X, ℂ)` (lines 2700–2710). -/
theorem orderNorm_continuousPosCone_eq_norm (v : C(X, ℂ)) :
    orderNorm (1 : C(X, ℂ)) (continuousPosCone X) v = ‖v‖ := by
  refine le_antisymm ?_ ?_
  · rw [orderNorm_def]
    exact Real.sSup_le (fun _ ⟨_, hσ, hr⟩ ↦ hr ▸ coneStateSpace_continuousPosCone_norm_le hσ v)
      (norm_nonneg v)
  · rw [← pairedOrderNorm_continuousPosCone_eq_norm v, pairedOrderNorm_def]
    exact Real.sSup_le (fun _ ⟨_, hμ, hr⟩ ↦
      hr ▸ norm_apply_le_orderNorm (isUnitalCone_continuousPosCone X) hμ v)
      (orderNorm_nonneg _ _ _)

/-- **Proposition `\label{propPTT1}`** (Paulsen–Todorov–Tomforde, Dosi's duality proof,
lines 2687–2723): `M(C(X))_+ = min C(X)_+`. -/
theorem propPTT1 :
    continuousMatrixPosCone X =
      minQuantization (radonPairing X) (1 : C(X, ℂ)) (continuousPosCone X) := by
  have hc := isUnitalCone_continuousPosCone X
  refine QuantumSet.subset_antisymm (fun n v hv ↦ ?_) (fun n v hv ↦ ?_)
  · have hv_herm : vᴴ = v := (isQuantumCone_continuousMatrixPosCone X).hermitian hv
    rw [mem_minQuantization_iff]
    refine ⟨hv_herm, fun μ hμ ↦ ?_⟩
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun ξ ↦ ?_⟩
    · ext i j
      have hij : star (v j i) = v i j :=
        congrArg (fun M : Matrix (Fin n) (Fin n) C(X, ℂ) ↦ M i j) hv_herm
      have hst : radonPairing X (star (v j i)) μ = star (radonPairing X (v j i) μ) :=
        coneStateSpace_map_star hc hμ (v j i)
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
      rw [← hst, hij]
    · let q : C(X, ℂ) := ∑ i : Fin n, ∑ j : Fin n, (star (ξ i) * ξ j) • v i j
      have hq_pos : q ∈ continuousPosCone X := fun t ↦ by
        have hqt : q t = star ξ ⬝ᵥ ((Matrix.of fun i j ↦ v i j t) *ᵥ ξ) := by
          simp only [q, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply,
            smul_eq_mul, dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hqt]; exact (hv t).dotProduct_mulVec_nonneg ξ
      have hpair_q : star ξ ⬝ᵥ ((Matrix.of fun i j ↦ radonPairing X (v i j) μ) *ᵥ ξ) =
          radonPairing X q μ := by
        simp only [q, dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Finset.mul_sum,
          map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hpair_q]; exact hμ.2 q hq_pos
  · rw [mem_minQuantization_iff] at hv
    rw [mem_continuousMatrixPosCone_iff]
    intro t
    have hpsd := hv.2 (hermitianToRadon (diracHermitian t))
      (dirac_mem_pairedStateSpace_continuousPosCone t)
    have heq : (Matrix.of fun i j ↦ radonPairing X (v i j) (hermitianToRadon (diracHermitian t))) =
        Matrix.of fun i j ↦ v i j t := by
      ext i j; exact radonPairing_hermitianToRadon_dirac (v i j) t
    rwa [heq] at hpsd

end RadonDuality

end ContinuousPosCone

/-! ### 2. `L²(X, μ)` as a Hilbert `*`-Space, Canonical Map `ι`, and `L²(X, μ)_+` -/

section L2HilbertStar

/-- `L²(X, μ)` is a Hilbert `*`-space under pointwise complex conjugation (line 2726). -/
instance instIsHilbertStarSpaceLp {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    IsHilbertStarSpace (Lp ℂ 2 μ) where
  inner_star_star ζ η := by
    rw [L2.inner_def, L2.inner_def, Complex.star_def, ← integral_conj]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_star ζ, Lp.coeFn_star η] with t hζ hη
    simp [hζ, hη]

private lemma norm_sq_lp_of_ae_im_eq_zero {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {w : Lp ℂ 2 ν} (hw : ∀ᵐ t ∂ν, ((w : X → ℂ) t).im = 0) :
    ‖w‖ ^ 2 = ∫ t, ((w : X → ℂ) t).re ^ 2 ∂ν := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← RCLike.re_eq_complex_re,
    ← integral_re (L2.integrable_inner w w)]
  refine integral_congr_ae (hw.mono fun t ht ↦ ?_)
  change (⟪(w : X → ℂ) t, (w : X → ℂ) t⟫_ℂ).re = ((w : X → ℂ) t).re ^ 2
  have h : (w : X → ℂ) t = (((w : X → ℂ) t).re : ℂ) := Complex.ext rfl ht
  rw [h]; simp [← Complex.ofReal_pow]

section FiniteMeasure

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- The distinguished constant-`1` element `u = 1 ∈ L²(X, μ)` (line 2728). -/
def l2Unit : Lp ℂ 2 μ := Lp.const 2 μ (1 : ℂ)

theorem l2Unit_def : l2Unit μ = Lp.const 2 μ (1 : ℂ) := rfl

theorem coeFn_l2Unit : (l2Unit μ : X → ℂ) =ᵐ[μ] Function.const X (1 : ℂ) :=
  Lp.coeFn_const 2 μ (1 : ℂ)

@[simp] theorem star_l2Unit : star (l2Unit μ) = l2Unit μ := by
  ext1
  filter_upwards [Lp.coeFn_star (l2Unit μ), coeFn_l2Unit μ] with t h1 h2
  simp [h1, h2]

theorem norm_l2Unit : ‖l2Unit μ‖ = Real.sqrt (μ.real Set.univ) := by
  rw [l2Unit_def, ← indicatorConstLp_univ,
    norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top, norm_one, one_mul,
    ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]

@[simp] theorem norm_l2Unit_of_prob {ν : Measure X} [IsProbabilityMeasure ν] : ‖l2Unit ν‖ = 1 := by
  rw [norm_l2Unit, probReal_univ, Real.sqrt_one]

/-- The unital cone `L²(X, μ)_+ = hilbertCone (l2Unit μ)` (lines 2739–2745). -/
def l2UnitalCone : Set (Lp ℂ 2 μ) := hilbertCone (l2Unit μ)

theorem l2UnitalCone_def : l2UnitalCone μ = hilbertCone (l2Unit μ) := rfl

@[simp] theorem mem_l2UnitalCone_iff {η : Lp ℂ 2 μ} :
    η ∈ l2UnitalCone μ ↔ star η = η ∧ ‖η‖ ≤ Real.sqrt 2 * (⟪l2Unit μ, η⟫_ℂ).re := Iff.rfl

theorem isUnitalCone_l2UnitalCone {ν : Measure X} [IsProbabilityMeasure ν] :
    IsUnitalCone (l2Unit ν) (l2UnitalCone ν) :=
  isUnitalCone_hilbertCone (star_l2Unit ν) norm_l2Unit_of_prob

/-- Conventional pointwise a.e.-nonnegative cone on `L²(X, μ)` (lines 2745–2748). -/
def l2PointwiseCone (ν : Measure X) : Set (Lp ℂ 2 ν) :=
  {η : Lp ℂ 2 ν | ∀ᵐ t ∂ν, 0 ≤ (η : X → ℂ) t}

theorem l2PointwiseCone_def (ν : Measure X) :
    l2PointwiseCone ν = {η : Lp ℂ 2 ν | ∀ᵐ t ∂ν, 0 ≤ (η : X → ℂ) t} := rfl

@[simp] theorem mem_l2PointwiseCone_iff {ν : Measure X} {η : Lp ℂ 2 ν} :
    η ∈ l2PointwiseCone ν ↔ ∀ᵐ t ∂ν, 0 ≤ (η : X → ℂ) t := Iff.rfl

theorem l2PointwiseCone_star_eq {ν : Measure X} {η : Lp ℂ 2 ν} (hη : η ∈ l2PointwiseCone ν) :
    star η = η := by
  ext1
  filter_upwards [Lp.coeFn_star η, hη] with t hs ht
  rw [hs, Pi.star_apply]
  exact Complex.conj_eq_iff_im.mpr (Complex.nonneg_iff.mp ht).2.symm

theorem inner_l2Unit_eq_integral (η : Lp ℂ 2 μ) :
    ⟪l2Unit μ, η⟫_ℂ = ∫ t, (η : X → ℂ) t ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_l2Unit μ] with t ht
  simp [ht]

theorem lp_star_eq_iff_ae_im_eq_zero {ν : Measure X} (η : Lp ℂ 2 ν) :
    star η = η ↔ ∀ᵐ t ∂ν, ((η : X → ℂ) t).im = 0 := by
  rw [Lp.ext_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [Lp.coeFn_star η, h] with t hs heq
    exact Complex.conj_eq_iff_im.mp (by simpa [hs, Complex.star_def] using heq)
  · filter_upwards [Lp.coeFn_star η, h] with t hs him
    simpa [hs, Complex.star_def] using Complex.conj_eq_iff_im.mpr him

/-- Integral characterization of `L²(X, μ)_+` matching lines 2741–2744. -/
theorem mem_l2UnitalCone_iff_integral {ν : Measure X} [IsProbabilityMeasure ν] (η : Lp ℂ 2 ν) :
    η ∈ l2UnitalCone ν ↔
      (∀ᵐ t ∂ν, ((η : X → ℂ) t).im = 0) ∧
      0 ≤ (∫ t, (η : X → ℂ) t ∂ν).re ∧
      (∫ t, ((projPerp (l2Unit ν) η : X → ℂ) t).re ^ 2 ∂ν) ≤ (∫ t, (η : X → ℂ) t ∂ν).re ^ 2 := by
  rw [l2UnitalCone_def, mem_hilbertCone_iff_projPerp (star_l2Unit ν) norm_l2Unit_of_prob,
    inner_l2Unit_eq_integral, lp_star_eq_iff_ae_im_eq_zero]
  refine and_congr_right fun him ↦ ?_
  have hstar : star η = η := (lp_star_eq_iff_ae_im_eq_zero η).mpr him
  have hnorm_sq := norm_sq_lp_of_ae_im_eq_zero ((lp_star_eq_iff_ae_im_eq_zero _).mp
    (projPerp_mem_hilbertHermPerp (star_l2Unit ν) norm_l2Unit_of_prob hstar).1)
  constructor
  · intro hle
    have hre : 0 ≤ (∫ t, (η : X → ℂ) t ∂ν).re := (norm_nonneg _).trans hle
    exact ⟨hre, hnorm_sq ▸ (sq_le_sq₀ (norm_nonneg _) hre).mpr hle⟩
  · rintro ⟨hre, hsq⟩
    exact (sq_le_sq₀ (norm_nonneg _) hre).mp (hnorm_sq.symm ▸ hsq)

end FiniteMeasure

section CanonicalToLp

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ]

@[simp] theorem toLp_one_eq_l2Unit :
    ContinuousMap.toLp 2 μ ℂ (1 : C(X, ℂ)) = l2Unit μ := by
  ext1
  exact (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (1 : C(X, ℂ))).trans (coeFn_l2Unit μ).symm

/-- `ι = ContinuousMap.toLp 2 μ ℂ` is `*`-linear (line 2728). -/
theorem toLp_map_star (v : C(X, ℂ)) :
    ContinuousMap.toLp 2 μ ℂ (star v) = star (ContinuousMap.toLp 2 μ ℂ v) := by
  ext1
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (star v),
    Lp.coeFn_star (ContinuousMap.toLp 2 μ ℂ v),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ v] with t h1 h2 h3
  rw [h1, h2, Pi.star_apply, h3, ContinuousMap.star_apply]

/-- Operator norm identity `‖ι‖ = μ(X)^{1/2}` for `ι : C(X, ℂ) →L[ℂ] L²(X, μ)` (lines 2729–2736). -/
theorem norm_toLp_two :
    ‖(ContinuousMap.toLp 2 μ ℂ : C(X, ℂ) →L[ℂ] Lp ℂ 2 μ)‖ = Real.sqrt (μ.real Set.univ) := by
  refine le_antisymm ?_ ?_
  · refine (ContinuousMap.toLp_norm_le μ (p := 2) (E := ℂ) (𝕜 := ℂ)).trans_eq ?_
    rw [ENNReal.toReal_ofNat, ← one_div, ← Real.sqrt_eq_rpow]; rfl
  · by_cases hX : Nonempty X
    · set ι : C(X, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ
      calc Real.sqrt (μ.real Set.univ) = ‖l2Unit μ‖ := (norm_l2Unit μ).symm
        _ = ‖ι (1 : C(X, ℂ))‖ := by rw [← toLp_one_eq_l2Unit]
        _ ≤ ‖ι‖ * ‖(1 : C(X, ℂ))‖ := ι.le_opNorm 1
        _ = ‖ι‖ := by rw [norm_one, mul_one]
    · have : IsEmpty X := not_nonempty_iff.mp hX
      rw [measureReal_def, Set.eq_empty_of_isEmpty (Set.univ : Set X), measure_empty,
        ENNReal.toReal_zero, Real.sqrt_zero]
      exact norm_nonneg _

theorem toLp_mem_l2PointwiseCone_of_mem_continuousPosCone {v : C(X, ℂ)}
    (hv : v ∈ continuousPosCone X) :
    ContinuousMap.toLp 2 μ ℂ v ∈ l2PointwiseCone μ := by
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ v] with t ht
  rw [ht]; exact hv t

end CanonicalToLp

end L2HilbertStar

/-! ### 3. Example `exm11`: `L²([-1, 1], 2⁻¹ dt)_+` vs Pointwise Positivity -/

section Example11

/-- Normalized Lebesgue probability measure `2⁻¹ dt` on `X = [-1, 1]` (lines 2754–2755). -/
def exm11Measure : Measure (Set.Icc (-1 : ℝ) 1) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.comap Subtype.val (volume : Measure ℝ)

theorem exm11Measure_def :
    exm11Measure = (2 : ℝ≥0∞)⁻¹ • Measure.comap Subtype.val (volume : Measure ℝ) := rfl

private lemma exm11Measure_apply (s : Set (Set.Icc (-1 : ℝ) 1)) :
    exm11Measure s = (2 : ℝ≥0∞)⁻¹ * volume (Subtype.val '' s) := by
  rw [exm11Measure_def, smul_apply, smul_eq_mul,
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]

/-- `exm11Measure` (`2⁻¹ dt` on `[-1, 1]`) is a probability measure. -/
instance instIsProbabilityMeasureExm11Measure : IsProbabilityMeasure exm11Measure where
  measure_univ := by
    rw [exm11Measure_apply Set.univ, Subtype.coe_image_univ, Real.volume_Icc]
    norm_num [ENNReal.inv_mul_cancel]

/-- Left subinterval `[-1/n, 0]` inside `[-1, 1]` for Example `\label{exm11}`. -/
def exm11SetNeg (n : ℕ) : Set (Set.Icc (-1 : ℝ) 1) :=
  {x | -(1 / (n : ℝ)) ≤ x.1 ∧ x.1 ≤ 0}

/-- Right subinterval `[0, 1/n]` inside `[-1, 1]` for Example `\label{exm11}`. -/
def exm11SetPos (n : ℕ) : Set (Set.Icc (-1 : ℝ) 1) :=
  {x | 0 ≤ x.1 ∧ x.1 ≤ 1 / (n : ℝ)}

theorem measurableSet_exm11SetNeg (n : ℕ) : MeasurableSet (exm11SetNeg n) :=
  (measurableSet_Icc : MeasurableSet (Set.Icc (-(1 / (n : ℝ))) 0)).preimage measurable_subtype_coe

theorem measurableSet_exm11SetPos (n : ℕ) : MeasurableSet (exm11SetPos n) :=
  (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) (1 / (n : ℝ)))).preimage
    measurable_subtype_coe

private lemma exm11Measure_real_setNeg {n : ℕ} (hn : 1 ≤ n) :
    exm11Measure.real (exm11SetNeg n) = 1 / (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1le : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have himg : Subtype.val '' exm11SetNeg n = Set.Icc (-(1 / (n : ℝ))) 0 := by
    ext r; simp only [Set.mem_image, Subtype.exists, exm11SetNeg, Set.mem_Icc, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨by linarith [h.1, div_le_one_of_le₀ h1le hn_pos.le],
      h.2.trans zero_le_one⟩, h⟩⟩
  rw [measureReal_def, exm11Measure_apply, himg, Real.volume_Icc,
    sub_neg_eq_add, zero_add, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (by positivity)]; ring

private lemma exm11Measure_real_setPos {n : ℕ} (hn : 1 ≤ n) :
    exm11Measure.real (exm11SetPos n) = 1 / (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1le : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have himg : Subtype.val '' exm11SetPos n = Set.Icc 0 (1 / (n : ℝ)) := by
    ext r; simp only [Set.mem_image, Subtype.exists, exm11SetPos, Set.mem_Icc, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, h⟩ ↦ h,
      fun h ↦ ⟨⟨by linarith [h.1], h.2.trans (div_le_one_of_le₀ h1le hn_pos.le)⟩, h⟩⟩
  rw [measureReal_def, exm11Measure_apply, himg, Real.volume_Icc,
    sub_zero, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (by positivity)]; ring

private lemma exm11Measure_inter_neg_pos (n : ℕ) :
    exm11Measure (exm11SetNeg n ∩ exm11SetPos n) = 0 := by
  have hsub : Subtype.val '' (exm11SetNeg n ∩ exm11SetPos n) ⊆ ({0} : Set ℝ) := by
    rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩; exact Set.mem_singleton_iff.mpr (le_antisymm h1.2 h2.1)
  have hvol : volume (Subtype.val '' (exm11SetNeg n ∩ exm11SetPos n)) = 0 :=
    nonpos_iff_eq_zero.mp ((measure_mono hsub).trans_eq Real.volume_singleton)
  rw [exm11Measure_apply, hvol, mul_zero]

/-- Orthogonal component `η₀ = -√n χ_{[-1/n, 0]} + √n χ_{[0, 1/n]}` (lines 2760–2761). -/
def exm11PerpLp (n : ℕ) : Lp ℂ 2 exm11Measure :=
  (-(Real.sqrt n : ℂ)) •
      indicatorConstLp 2 (measurableSet_exm11SetNeg n) (measure_ne_top _ _) (1 : ℂ) +
    (Real.sqrt n : ℂ) •
      indicatorConstLp 2 (measurableSet_exm11SetPos n) (measure_ne_top _ _) (1 : ℂ)

/-- Element `η = η₀ + 1 ∈ L²([-1, 1], 2⁻¹ dt)_+` from Example `\label{exm11}` (lines 2755–2760). -/
def exm11Lp (n : ℕ) : Lp ℂ 2 exm11Measure :=
  exm11PerpLp n + l2Unit exm11Measure

theorem exm11Lp_def (n : ℕ) : exm11Lp n = exm11PerpLp n + l2Unit exm11Measure := rfl

theorem exm11PerpLp_mem_hilbertHermPerp {n : ℕ} (hn : 1 ≤ n) :
    exm11PerpLp n ∈ hilbertHermPerp (l2Unit exm11Measure) := by
  have hstar_ind : ∀ {s : Set (Set.Icc (-1 : ℝ) 1)} (hs : MeasurableSet s),
      star (indicatorConstLp (μ := exm11Measure) 2 hs (measure_ne_top _ _) (1 : ℂ)) =
        indicatorConstLp 2 hs (measure_ne_top _ _) (1 : ℂ) := fun {s} hs ↦ by
    ext1
    filter_upwards [Lp.coeFn_star (indicatorConstLp 2 hs (measure_ne_top _ _) (1 : ℂ)),
      indicatorConstLp_coeFn (μ := exm11Measure) (p := 2) (hs := hs)
        (hμs := measure_ne_top _ _) (c := (1 : ℂ))] with x h1 h2
    rw [h1, Pi.star_apply, h2]; by_cases hx : x ∈ s <;> simp [hx]
  refine ⟨?_, ?_⟩
  · unfold exm11PerpLp
    rw [star_add, star_smul, star_smul, star_neg, Complex.star_def, Complex.conj_ofReal,
      hstar_ind, hstar_ind]
  · unfold exm11PerpLp
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_l2Unit_eq_integral,
      inner_l2Unit_eq_integral, integral_indicatorConstLp, integral_indicatorConstLp,
      exm11Measure_real_setNeg hn, exm11Measure_real_setPos hn]
    simp

theorem norm_exm11PerpLp {n : ℕ} (hn : 1 ≤ n) : ‖exm11PerpLp n‖ = 1 := by
  set χ₁ := indicatorConstLp (μ := exm11Measure) 2 (measurableSet_exm11SetNeg n)
    (measure_ne_top _ _) (1 : ℂ)
  set χ₂ := indicatorConstLp (μ := exm11Measure) 2 (measurableSet_exm11SetPos n)
    (measure_ne_top _ _) (1 : ℂ)
  have horth : ⟪χ₁, χ₂⟫_ℂ = 0 := by
    rw [L2.inner_indicatorConstLp_indicatorConstLp (measurableSet_exm11SetNeg n)
      (measurableSet_exm11SetPos n), measureReal_def, exm11Measure_inter_neg_pos n,
      ENNReal.toReal_zero, zero_smul]
  have h1 : ‖χ₁‖ ^ 2 = 1 / (2 * (n : ℝ)) := by
    rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top, norm_one, one_mul,
      ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.sq_sqrt measureReal_nonneg,
      exm11Measure_real_setNeg hn]
  have h2 : ‖χ₂‖ ^ 2 = 1 / (2 * (n : ℝ)) := by
    rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top, norm_one, one_mul,
      ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.sq_sqrt measureReal_nonneg,
      exm11Measure_real_setPos hn]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow]
  change ‖(-(Real.sqrt n : ℂ)) • χ₁ + (Real.sqrt n : ℂ) • χ₂‖ ^ 2 = 1
  rw [@norm_add_sq ℂ, RCLike.re_to_complex, inner_smul_left, inner_smul_right, horth]
  simp only [mul_zero, Complex.zero_re, add_zero, norm_smul, norm_neg,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt hn_pos.le, h1, h2]
  field_simp [hn_pos.ne']; ring

/-- **Example `\label{exm11}` (part 1, lines 2761–2764)**: `exm11Lp n ∈ L²([-1, 1], 2⁻¹ dt)_+`
for every `n ≥ 1`. -/
theorem exm11Lp_mem_l2UnitalCone {n : ℕ} (hn : 1 ≤ n) :
    exm11Lp n ∈ l2UnitalCone exm11Measure := by
  rw [l2UnitalCone_def, exm11Lp_def]
  simpa using add_smul_unit_mem_hilbertCone (star_l2Unit exm11Measure) norm_l2Unit_of_prob
    (exm11PerpLp_mem_hilbertHermPerp hn) (norm_exm11PerpLp hn).le

/-- **Example `\label{exm11}` (part 2, lines 2764–2766)**: for `n > 1`, `exm11Lp n` takes the
strictly negative value `1 - √n < 0` on `(-1/n, 0)`, so `exm11Lp n ∉ l2PointwiseCone exm11Measure`.
-/
theorem exm11Lp_notMem_l2PointwiseCone {n : ℕ} (hn : 1 < n) :
    exm11Lp n ∉ l2PointwiseCone exm11Measure := by
  intro hpos
  let U : Set (Set.Icc (-1 : ℝ) 1) := {x | -(1 / (n : ℝ)) < x.1 ∧ x.1 < 0}
  have hn_pos : (0 : ℝ) < n := by positivity
  have h1lt : (1 : ℝ) < n := by exact_mod_cast hn
  have hU_img : Subtype.val '' U = Set.Ioo (-(1 / (n : ℝ))) 0 := by
    ext r; simp only [Set.mem_image, Subtype.exists, U, Set.mem_Ioo, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨by linarith [h.1, div_le_one_of_le₀ h1lt.le hn_pos.le],
      h.2.le.trans zero_le_one⟩, h⟩⟩
  have hU_pos : 0 < exm11Measure U := by
    rw [exm11Measure_apply, hU_img, Real.volume_Ioo, sub_neg_eq_add, zero_add]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  set χ₁ := indicatorConstLp (μ := exm11Measure) 2 (measurableSet_exm11SetNeg n)
    (measure_ne_top _ _) (1 : ℂ)
  set χ₂ := indicatorConstLp (μ := exm11Measure) 2 (measurableSet_exm11SetPos n)
    (measure_ne_top _ _) (1 : ℂ)
  have hae_val : ∀ᵐ x ∂exm11Measure, x ∈ U →
      (exm11Lp n : Set.Icc (-1 : ℝ) 1 → ℂ) x = ((1 - Real.sqrt n : ℝ) : ℂ) := by
    filter_upwards [Lp.coeFn_add (exm11PerpLp n) (l2Unit exm11Measure),
      Lp.coeFn_add ((-(Real.sqrt n : ℂ)) • χ₁) ((Real.sqrt n : ℂ) • χ₂),
      Lp.coeFn_smul (-(Real.sqrt n : ℂ)) χ₁, Lp.coeFn_smul (Real.sqrt n : ℂ) χ₂,
      indicatorConstLp_coeFn (μ := exm11Measure) (p := 2) (hs := measurableSet_exm11SetNeg n)
        (hμs := measure_ne_top _ _) (c := (1 : ℂ)),
      indicatorConstLp_coeFn (μ := exm11Measure) (p := 2) (hs := measurableSet_exm11SetPos n)
        (hμs := measure_ne_top _ _) (c := (1 : ℂ)),
      coeFn_l2Unit exm11Measure] with x hadd1 hadd2 hsm1 hsm2 hind1 hind2 hunit hxU
    have hx1 : x ∈ exm11SetNeg n := ⟨hxU.1.le, hxU.2.le⟩
    have hx2 : x ∉ exm11SetPos n := fun h ↦ not_le_of_gt hxU.2 h.1
    change (exm11PerpLp n + l2Unit exm11Measure : Lp ℂ 2 exm11Measure) x = _
    rw [hadd1, Pi.add_apply, hunit]
    change ((-(Real.sqrt n : ℂ)) • χ₁ + (Real.sqrt n : ℂ) • χ₂ : Lp ℂ 2 exm11Measure) x + _ = _
    rw [hadd2, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, hind1, hind2,
      Set.indicator_of_mem hx1, Set.indicator_of_notMem hx2]
    simp [sub_eq_add_neg, add_comm]
  have hae_false : ∀ᵐ x ∂exm11Measure, x ∉ U := by
    filter_upwards [hpos, hae_val] with x hx0 hxeq hxU
    rw [hxeq hxU, Complex.nonneg_iff, Complex.ofReal_re] at hx0
    have hgt : 1 < Real.sqrt n := by rwa [Real.lt_sqrt zero_le_one, one_pow]
    linarith [hx0.1]
  exact hU_pos.ne' (by simpa [U] using ae_iff.mp hae_false)

end Example11

/-! ### 4. Corollary `cormin12`, Remark, and Indicator Proposition (Lines 2770–2856) -/

section CorollaryMin12AndIndicator

private lemma colQuad_eq_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (β : Matrix (Fin n) (Fin 1) ℂ) :
    (βᴴ * M * β) 0 0 = ∑ i : Fin n, ∑ j : Fin n, (star (β i 0) * β j 0) * M i j := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma dotProduct_mulVec_eq_colQuad {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (ξ : Fin n → ℂ) :
    star ξ ⬝ᵥ (M *ᵥ ξ) = (let β := Matrix.of (fun i (_ : Fin 1) ↦ ξ i); (βᴴ * M * β) 0 0) := by
  dsimp only; rw [colQuad_eq_sum]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma ae_eval_of_isMass {X : Type*} [MeasurableSpace X] {μ : Measure X} {P : X → Prop}
    (h : ∀ᵐ t ∂μ, P t) {s : X} (hs : IsMass μ s) : P s := by
  by_contra hns
  have hle : μ {s} ≤ 0 := (ae_iff.mp h) ▸ measure_mono (Set.singleton_subset_iff.mpr hns)
  exact (isMass_iff μ s |>.mp hs).ne' (nonpos_iff_eq_zero.mp hle)

section ProbabilityMeasure

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private lemma coeFn_opBimodule_col {n : ℕ} (M : Matrix (Fin n) (Fin n) (Lp ℂ 2 μ))
    (β : Matrix (Fin n) (Fin 1) ℂ) :
    ((Matrix.opBimodule βᴴ M β) 0 0 : X → ℂ) =ᵐ[μ]
      fun t ↦ (βᴴ * Matrix.of (fun i j ↦ (M i j : X → ℂ) t) * β) 0 0 := by
  have hsum : ∀ (s : Finset (Fin n)) (f : Fin n → Lp ℂ 2 μ),
      ((∑ i ∈ s, f i : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] fun t ↦ ∑ i ∈ s, (f i : X → ℂ) t := by
    intro s f; classical
    induction s using Finset.induction_on with
    | empty => filter_upwards [Lp.coeFn_zero ℂ 2 μ] with t ht; rw [Finset.sum_empty, ht]; rfl
    | insert i s hi ih =>
      filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j), ih] with t hadd hs'
      rw [Finset.sum_insert hi, hadd, Pi.add_apply, hs', Finset.sum_insert hi]
  have h1 : ((Matrix.opBimodule βᴴ M β) 0 0 : Lp ℂ 2 μ) =
      ∑ i : Fin n, ∑ j : Fin n, (star (β i 0) * β j 0) • M i j := by
    simp [Matrix.opBimodule_apply, Matrix.conjTranspose_apply, mul_smul]
  rw [h1]
  refine (hsum Finset.univ _).trans ?_
  have hall : ∀ i : Fin n,
      ((∑ j : Fin n, (star (β i 0) * β j 0) • M i j : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ]
        fun t ↦ ∑ j : Fin n, (star (β i 0) * β j 0) * (M i j : X → ℂ) t := fun i ↦ by
    refine (hsum Finset.univ _).trans ?_
    filter_upwards [ae_all_iff.mpr fun j ↦ Lp.coeFn_smul (star (β i 0) * β j 0) (M i j)] with t ht
    exact Finset.sum_congr rfl fun j _ ↦ ht j
  filter_upwards [ae_all_iff.mpr hall] with t ht
  rw [colQuad_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ ht i

private lemma isHermitian_coeffMatrix_l2Unit {n : ℕ} {η : Matrix (Fin n) (Fin n) (Lp ℂ 2 μ)}
    (hη : ηᴴ = η) : (coeffMatrix η (l2Unit μ)).IsHermitian := by
  ext i j
  have hij : star (η j i) = η i j := congrArg (fun M : Matrix (Fin n) (Fin n) _ ↦ M i j) hη
  simp only [Matrix.conjTranspose_apply, coeffMatrix_apply]
  rw [← inner_star_star, star_l2Unit, hij]

/-- **Corollary `\label{cormin12}` (part 1, lines 2771–2797)**: quadratic-integral characterization
of `η ∈ min L²(X, μ)_+` in terms of `a = ⟪η, u⟫` and `η₀ = η.map (projPerp u)`. -/
theorem cormin12 {n : ℕ} (η : Matrix (Fin n) (Fin n) (Lp ℂ 2 μ)) :
    let a : Matrix (Fin n) (Fin n) ℂ := coeffMatrix η (l2Unit μ)
    let η₀ : Matrix (Fin n) (Fin n) (Lp ℂ 2 μ) := η.map (projPerp (l2Unit μ))
    η ∈ minQuantization hilbertPairing (l2Unit μ) (l2UnitalCone μ) n ↔
      ηᴴ = η ∧ a.PosSemidef ∧
      ∀ β : Matrix (Fin n) (Fin 1) ℂ,
        (∫ t, (((βᴴ * Matrix.of (fun i j ↦ (η₀ i j : X → ℂ) t) * β) 0 0).re) ^ 2 ∂μ) ≤
          ((βᴴ * a * β) 0 0).re ^ 2 := by
  intro a η₀
  rw [l2UnitalCone_def, pmin11_quadratic (star_l2Unit μ) norm_l2Unit_of_prob]
  refine and_congr_right fun hη ↦ ?_
  have ha_herm : a.IsHermitian := isHermitian_coeffMatrix_l2Unit hη
  have hproj_op : ∀ β : Matrix (Fin n) (Fin 1) ℂ,
      projPerp (l2Unit μ) ((Matrix.opBimodule βᴴ η β) 0 0) = (Matrix.opBimodule βᴴ η₀ β) 0 0 :=
    fun β ↦ by simp only [η₀, Matrix.opBimodule_apply, Matrix.map_apply, map_sum, map_smul]
  have hinner_op : ∀ β : Matrix (Fin n) (Fin 1) ℂ,
      ⟪l2Unit μ, (Matrix.opBimodule βᴴ η β) 0 0⟫_ℂ = (βᴴ * a * β) 0 0 := fun β ↦ by
    rw [colQuad_eq_sum]
    simp [a, Matrix.opBimodule_apply, Matrix.conjTranspose_apply, inner_sum, inner_smul_right,
      coeffMatrix_apply, mul_assoc]
  have hη₀_herm : η₀ᴴ = η₀ := Matrix.ext fun i j ↦ by
    have hij : star (η j i) = η i j := congrArg (fun M : Matrix (Fin n) (Fin n) _ ↦ M i j) hη
    simp only [η₀, Matrix.conjTranspose_apply, Matrix.map_apply,
      star_projPerp (star_l2Unit μ), hij]
  have hnorm_sq : ∀ β : Matrix (Fin n) (Fin 1) ℂ,
      ‖(Matrix.opBimodule βᴴ η₀ β) 0 0‖ ^ 2 =
        ∫ t, (((βᴴ * Matrix.of (fun i j ↦ (η₀ i j : X → ℂ) t) * β) 0 0).re) ^ 2 ∂μ := fun β ↦ by
    set w := (Matrix.opBimodule βᴴ η₀ β) 0 0
    have hw_star : star w = w := by
      simpa [w, Matrix.conjTranspose_apply] using
        congrArg (fun M : Matrix (Fin 1) (Fin 1) _ ↦ M 0 0)
          (opBimodule_conjTranspose_isHermitian β hη₀_herm)
    rw [norm_sq_lp_of_ae_im_eq_zero ((lp_star_eq_iff_ae_im_eq_zero w).mp hw_star)]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_opBimodule_col η₀ β] with t hcoe
    rw [hcoe]
  have hpsd_iff : a.PosSemidef ↔ ∀ β : Matrix (Fin n) (Fin 1) ℂ, 0 ≤ ((βᴴ * a * β) 0 0).re := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨fun ⟨_, h⟩ β ↦ ?_, fun h ↦ ⟨ha_herm, fun ξ ↦ ?_⟩⟩
    · have h1 := (Complex.nonneg_iff.mp (h (fun i ↦ β i 0))).1
      have hβ : Matrix.of (fun i (_ : Fin 1) ↦ β i 0) = β := by ext i j; fin_cases j; rfl
      rwa [dotProduct_mulVec_eq_colQuad, hβ] at h1
    · exact Complex.nonneg_iff.mpr ⟨(dotProduct_mulVec_eq_colQuad a ξ) ▸ h _,
        (ha_herm.im_star_dotProduct_mulVec_self ξ).symm⟩
  constructor
  · intro hcone
    have hle : ∀ β : Matrix (Fin n) (Fin 1) ℂ,
        ‖(Matrix.opBimodule βᴴ η₀ β) 0 0‖ ≤ ((βᴴ * a * β) 0 0).re := fun β ↦ by
      have hm := ((mem_hilbertCone_iff_projPerp (star_l2Unit μ) norm_l2Unit_of_prob).mp (hcone β)).2
      rwa [hproj_op, hinner_op] at hm
    exact ⟨hpsd_iff.mpr fun β ↦ (norm_nonneg _).trans (hle β), fun β ↦
      hnorm_sq β ▸ (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hle β))).mpr (hle β)⟩
  · rintro ⟨hapsd, hint⟩ β
    rw [mem_hilbertCone_iff_projPerp (star_l2Unit μ) norm_l2Unit_of_prob, hproj_op, hinner_op]
    have hstar_b : star ((Matrix.opBimodule βᴴ η β) 0 0) = (Matrix.opBimodule βᴴ η β) 0 0 := by
      simpa [Matrix.conjTranspose_apply] using
        congrArg (fun M : Matrix (Fin 1) (Fin 1) _ ↦ M 0 0)
          (opBimodule_conjTranspose_isHermitian β hη)
    exact ⟨hstar_b, (sq_le_sq₀ (norm_nonneg _) (hpsd_iff.mp hapsd β)).mp (hnorm_sq β ▸ hint β)⟩

/-- **Corollary `\label{cormin12}` (part 2, atomic/point-mass inequality, lines 2776–2808)**:
for `η ∈ min L²(X, μ)_+`, any atom `s` (`IsMass μ s`), and any representative `η₀_rep` a.e.-equal
to `η.map (projPerp u)`, `-a ≤ μ({s})^{1/2} η₀_rep(s) ≤ a` in `M_n(ℂ)`. -/
theorem cormin12_atom [MeasurableSingletonClass X] {n : ℕ} {η : Matrix (Fin n) (Fin n) (Lp ℂ 2 μ)}
    (hη : η ∈ minQuantization hilbertPairing (l2Unit μ) (l2UnitalCone μ) n)
    {s : X} (hs : IsMass μ s)
    {η₀_rep : X → Matrix (Fin n) (Fin n) ℂ}
    (hrep : ∀ i j : Fin n, (fun t ↦ η₀_rep t i j) =ᵐ[μ] (projPerp (l2Unit μ) (η i j) : X → ℂ)) :
    let a : Matrix (Fin n) (Fin n) ℂ := coeffMatrix η (l2Unit μ);
    -a ≤ (Real.sqrt (μ.real {s}) : ℂ) • η₀_rep s ∧
      (Real.sqrt (μ.real {s}) : ℂ) • η₀_rep s ≤ a := by
  intro a
  obtain ⟨hη_herm, ha_psd, hint⟩ := (cormin12 η).mp hη
  have ha_herm : a.IsHermitian := ha_psd.isHermitian
  set η₀ : Matrix (Fin n) (Fin n) (Lp ℂ 2 μ) := η.map (projPerp (l2Unit μ))
  have hrep_s : η₀_rep s = Matrix.of fun i j ↦ (η₀ i j : X → ℂ) s := by
    ext i j; exact ae_eval_of_isMass (hrep i j) hs
  have hη₀_herm : η₀ᴴ = η₀ := Matrix.ext fun i j ↦ by
    have hij : star (η j i) = η i j := congrArg (fun M : Matrix (Fin n) (Fin n) _ ↦ M i j) hη_herm
    simp only [η₀, Matrix.conjTranspose_apply, Matrix.map_apply,
      star_projPerp (star_l2Unit μ), hij]
  have hMs_herm : (η₀_rep s).IsHermitian := by
    rw [hrep_s]; ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    have hij : star (η₀ j i) = η₀ i j :=
      congrArg (fun M : Matrix (Fin n) (Fin n) _ ↦ M i j) hη₀_herm
    have hae : ∀ᵐ t ∂μ, star ((η₀ j i : X → ℂ) t) = (η₀ i j : X → ℂ) t := by
      filter_upwards [Lp.coeFn_star (η₀ j i), Lp.ext_iff.mp hij] with t h1 h2
      simpa [h1] using h2
    exact ae_eval_of_isMass hae hs
  have hquad_le : ∀ ξ : Fin n → ℂ,
      Real.sqrt (μ.real {s}) * |(star ξ ⬝ᵥ ((η₀_rep s) *ᵥ ξ)).re| ≤
        (star ξ ⬝ᵥ (a *ᵥ ξ)).re := fun ξ ↦ by
    let β : Matrix (Fin n) (Fin 1) ℂ := Matrix.of fun i _ ↦ ξ i
    let w : Lp ℂ 2 μ := (Matrix.opBimodule βᴴ η₀ β) 0 0
    let g : X → ℝ := fun t ↦ ((βᴴ * Matrix.of (fun i j ↦ (η₀ i j : X → ℂ) t) * β) 0 0).re
    have hg_int : Integrable (fun t ↦ (g t) ^ 2) μ := by
      have hw_int : Integrable (fun t ↦ ((w : X → ℂ) t).re ^ 2) μ :=
        (Lp.memLp w).integrable_norm_pow (by norm_num) |>.mono
          ((Complex.continuous_re.pow 2).comp_aestronglyMeasurable (Lp.aestronglyMeasurable w))
          (ae_of_all _ fun t ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (Complex.abs_re_le_norm _))
      refine hw_int.congr ?_
      filter_upwards [coeFn_opBimodule_col η₀ β] with t ht; simp only [w, g, ht]
    have hgs : g s = (star ξ ⬝ᵥ ((η₀_rep s) *ᵥ ξ)).re := by
      rw [dotProduct_mulVec_eq_colQuad, hrep_s]
    have ha_eq : ((βᴴ * a * β) 0 0).re = (star ξ ⬝ᵥ (a *ᵥ ξ)).re := by
      rw [dotProduct_mulVec_eq_colQuad]
    have hre_nonneg : 0 ≤ ((βᴴ * a * β) 0 0).re := by
      rw [ha_eq]; exact (Complex.nonneg_iff.mp (ha_psd.dotProduct_mulVec_nonneg ξ)).1
    have hsq_s : (Real.sqrt (μ.real {s}) * |g s|) ^ 2 ≤ ((βᴴ * a * β) 0 0).re ^ 2 :=
      calc (Real.sqrt (μ.real {s}) * |g s|) ^ 2
          = μ.real {s} * (g s) ^ 2 := by rw [mul_pow, Real.sq_sqrt measureReal_nonneg, sq_abs]
        _ = ∫ _ in ({s} : Set X), (g s) ^ 2 ∂μ := by rw [setIntegral_const, smul_eq_mul]
        _ = ∫ t in ({s} : Set X), (g t) ^ 2 ∂μ :=
              setIntegral_congr_fun (MeasurableSet.singleton s) fun t ht ↦ by rw [ht]
        _ ≤ ∫ t, (g t) ^ 2 ∂μ := setIntegral_le_integral hg_int (ae_of_all _ fun _ ↦ sq_nonneg _)
        _ ≤ ((βᴴ * a * β) 0 0).re ^ 2 := hint β
    rw [← hgs, ← ha_eq]
    exact (sq_le_sq₀ (by positivity) hre_nonneg).mp hsq_s
  set c : ℝ := Real.sqrt (μ.real {s})
  have hcMs_herm : ((c : ℂ) • η₀_rep s).IsHermitian := hMs_herm.smul (Complex.conj_ofReal c)
  rw [Matrix.le_iff, Matrix.le_iff, sub_neg_eq_add, Matrix.posSemidef_iff_dotProduct_mulVec,
    Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨⟨hcMs_herm.add ha_herm, fun ξ ↦ ?_⟩, ⟨ha_herm.sub hcMs_herm, fun ξ ↦ ?_⟩⟩
  · have hbd := mul_le_mul_of_nonneg_left
      (neg_abs_le (star ξ ⬝ᵥ (η₀_rep s *ᵥ ξ)).re) (Real.sqrt_nonneg (μ.real {s}))
    have him1 : (star ξ ⬝ᵥ (η₀_rep s *ᵥ ξ)).im = 0 := hMs_herm.im_star_dotProduct_mulVec_self ξ
    have him2 : (star ξ ⬝ᵥ (a *ᵥ ξ)).im = 0 := ha_herm.im_star_dotProduct_mulVec_self ξ
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.nonneg_iff, Complex.add_re, Complex.re_ofReal_mul]
    exact ⟨by linarith [hquad_le ξ], by simp [him1, him2]⟩
  · have hbd := mul_le_mul_of_nonneg_left
      (le_abs_self (star ξ ⬝ᵥ (η₀_rep s *ᵥ ξ)).re) (Real.sqrt_nonneg (μ.real {s}))
    have him1 : (star ξ ⬝ᵥ (η₀_rep s *ᵥ ξ)).im = 0 := hMs_herm.im_star_dotProduct_mulVec_self ξ
    have him2 : (star ξ ⬝ᵥ (a *ᵥ ξ)).im = 0 := ha_herm.im_star_dotProduct_mulVec_self ξ
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.nonneg_iff, Complex.sub_re, Complex.re_ofReal_mul]
    exact ⟨by linarith [hquad_le ξ], by simp [him1, him2]⟩

/-- **Proposition (lines 2830–2856)**: for a measurable subset `A ⊆ X` with `0 < μ A`,
`χ_A ∈ L²(X, μ)_+` if and only if `1 / 2 ≤ μ.real A`. -/
theorem indicator_mem_l2UnitalCone_iff {A : Set X} (hA : MeasurableSet A) (hμA : 0 < μ A) :
    indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℂ) ∈ l2UnitalCone μ ↔
      (1 / 2 : ℝ) ≤ μ.real A := by
  set χ : Lp ℂ 2 μ := indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℂ)
  have hχ_star : star χ = χ := by
    ext1
    filter_upwards [Lp.coeFn_star χ,
      indicatorConstLp_coeFn (μ := μ) (p := 2) (hs := hA) (hμs := measure_ne_top μ A)
        (c := (1 : ℂ))] with t h1 h2
    rw [h1, Pi.star_apply, h2]; by_cases ht : t ∈ A <;> simp [ht]
  have hχ_inner : ⟪l2Unit μ, χ⟫_ℂ = (μ.real A : ℂ) := by
    rw [inner_l2Unit_eq_integral, integral_indicatorConstLp, RCLike.real_smul_eq_coe_mul, mul_one]
    rfl
  have hχ_norm_sq : ‖χ‖ ^ 2 = μ.real A := by
    rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top, norm_one, one_mul,
      ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.sq_sqrt measureReal_nonneg]
  have hperp_sq : ‖projPerp (l2Unit μ) χ‖ ^ 2 = (1 - μ.real A) * μ.real A := by
    have hpyth := norm_sq_eq_projPerp_sq_add_inner_sq (e := l2Unit μ) norm_l2Unit_of_prob χ
    rw [hχ_norm_sq, hχ_inner, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg] at hpyth
    linarith
  have hpos_real : 0 < μ.real A := ENNReal.toReal_pos hμA.ne' (measure_ne_top μ A)
  rw [l2UnitalCone_def, mem_hilbertCone_iff_projPerp (star_l2Unit μ) norm_l2Unit_of_prob,
    hχ_inner, Complex.ofReal_re]
  simp only [hχ_star, true_and]
  rw [← sq_le_sq₀ (norm_nonneg _) hpos_real.le, hperp_sq]
  refine ⟨fun hle ↦ ?_, fun hge ↦ by nlinarith⟩
  have h1 : 1 - μ.real A ≤ μ.real A :=
    le_of_mul_le_mul_right (by linarith : (1 - μ.real A) * μ.real A ≤ μ.real A * μ.real A) hpos_real
  linarith

end ProbabilityMeasure

section RemarkContinuousPos

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

omit [T2Space X] in
/-- **Remark (first part, lines 2811–2818)**: if `v ∈ C(X)_+` has `r = (∫ v dμ).re` and
`v₀ = v - r • 1` satisfies `-v₀ + r • 1 ∈ C(X)_+`, then `ι(v) ∈ L²(X, μ)_+`. -/
theorem toLp_mem_l2UnitalCone_of_sub_le {v : C(X, ℂ)} (hv : v ∈ continuousPosCone X)
    (hupper : -(v - ((∫ t, v t ∂μ).re : ℂ) • (1 : C(X, ℂ))) +
      ((∫ t, v t ∂μ).re : ℂ) • (1 : C(X, ℂ)) ∈ continuousPosCone X) :
    ContinuousMap.toLp 2 μ ℂ v ∈ l2UnitalCone μ := by
  set r : ℝ := (∫ t, v t ∂μ).re
  set v₀ : C(X, ℂ) := v - (r : ℂ) • (1 : C(X, ℂ))
  have hv_star : star v = v := (isUnitalCone_continuousPosCone X).star_eq hv
  have him_v : ∀ t : X, (v t).im = 0 := fun t ↦ (Complex.nonneg_iff.mp (hv t)).2.symm
  have hr_nonneg : 0 ≤ r := by
    have hre_int : r = ∫ t, (v t).re ∂μ := by simpa [r] using (integral_re (v.integrable μ)).symm
    rw [hre_int]; exact integral_nonneg fun t ↦ (Complex.nonneg_iff.mp (hv t)).1
  have hint_eq : ∫ t, v t ∂μ = (r : ℂ) := by
    have h1 : ∫ t, v t ∂μ = ∫ t, ((v t).re : ℂ) ∂μ :=
      integral_congr_ae (ae_of_all _ fun t ↦ Complex.ext rfl (him_v t))
    have hre_int : r = ∫ t, (v t).re ∂μ := by simpa [r] using (integral_re (v.integrable μ)).symm
    rw [h1, integral_complex_ofReal, hre_int]
  have hinner : ⟪l2Unit μ, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ = (r : ℂ) := by
    rw [inner_l2Unit_eq_integral,
      integral_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ v), hint_eq]
  have hproj_eq : projPerp (l2Unit μ) (ContinuousMap.toLp 2 μ ℂ v) =
      ContinuousMap.toLp 2 μ ℂ v₀ := by
    rw [projPerp_apply, hinner, ← toLp_one_eq_l2Unit, ← map_smul, ← map_sub]
  have hv₀_bd : ∀ t : X, |(v₀ t).re| ≤ r := fun t ↦ by
    have h1 := (Complex.nonneg_iff.mp (hv t)).1
    have h2 := (Complex.nonneg_iff.mp (hupper t)).1
    simp only [v₀, ContinuousMap.add_apply, ContinuousMap.neg_apply, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one,
      Complex.add_re, Complex.neg_re, Complex.sub_re, Complex.ofReal_re] at h2 ⊢
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [l2UnitalCone_def, mem_hilbertCone_iff_projPerp (star_l2Unit μ) norm_l2Unit_of_prob,
    hproj_eq, hinner, Complex.ofReal_re]
  refine ⟨by rw [← toLp_map_star, hv_star], (sq_le_sq₀ (norm_nonneg _) hr_nonneg).mp ?_⟩
  have hv₀_im : ∀ᵐ t ∂μ, ((ContinuousMap.toLp 2 μ ℂ v₀ : X → ℂ) t).im = 0 := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ v₀] with t ht
    rw [ht]; simp [v₀, him_v t]
  rw [norm_sq_lp_of_ae_im_eq_zero hv₀_im]
  have hae : (fun t ↦ ((ContinuousMap.toLp 2 μ ℂ v₀ : X → ℂ) t).re ^ 2) =ᵐ[μ]
      fun t ↦ (v₀ t).re ^ 2 := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ v₀] with t ht; rw [ht]
  rw [integral_congr_ae hae]
  calc ∫ t, (v₀ t).re ^ 2 ∂μ ≤ ∫ _, r ^ 2 ∂μ :=
        integral_mono ((Complex.continuous_re.comp v₀.continuous).pow 2).integrable_of_compactSpace
          (integrable_const _) fun t ↦ by
            simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hr_nonneg).mpr (hv₀_bd t)
    _ = r ^ 2 := by simp

/-- **Remark (second part, lines 2818–2824)**: if `ι(v) ∈ L²(X, μ)_+` for `v ∈ C(X)` and `s` is a
`μ`-atom (`IsMass μ s`), then `v₀(s) = v(s) - r` is real and satisfies
`-r μ({s})^{-1/2} ≤ v₀(s) ≤ r μ({s})^{-1/2}`. -/
theorem abs_sub_integral_le_of_toLp_mem_l2UnitalCone {v : C(X, ℂ)}
    (hv : ContinuousMap.toLp 2 μ ℂ v ∈ l2UnitalCone μ) {s : X} (hs : IsMass μ s) :
    let r : ℝ := (∫ t, v t ∂μ).re;
    (v s).im = 0 ∧
      -r * (Real.sqrt (μ.real {s}))⁻¹ ≤ (v s).re - r ∧
      (v s).re - r ≤ r * (Real.sqrt (μ.real {s}))⁻¹ := by
  intro r
  have hstar_lp : star (ContinuousMap.toLp 2 μ ℂ v) = ContinuousMap.toLp 2 μ ℂ v := hv.1
  have him_ae : ∀ᵐ t ∂μ, (v t).im = 0 := by
    filter_upwards [(lp_star_eq_iff_ae_im_eq_zero _).mp hstar_lp,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ v] with t h1 h2
    rwa [← h2]
  have him_s : (v s).im = 0 := ae_eval_of_isMass him_ae hs
  have hinner : ⟪l2Unit μ, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ = (r : ℂ) := by
    have h1 : ⟪l2Unit μ, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ = ∫ t, v t ∂μ := by
      rw [inner_l2Unit_eq_integral,
        integral_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ v)]
    have him0 : (⟪l2Unit μ, ContinuousMap.toLp 2 μ ℂ v⟫_ℂ).im = 0 :=
      inner_real_of_hermitian hstar_lp (star_l2Unit μ)
    exact Complex.ext (by simp [h1, r]) (by simpa using him0)
  let M : Matrix (Fin 1) (Fin 1) (Lp ℂ 2 μ) := Matrix.of fun _ _ ↦ ContinuousMap.toLp 2 μ ℂ v
  have hM_mem : M ∈ minQuantization hilbertPairing (l2Unit μ) (l2UnitalCone μ) 1 := by
    rw [mem_minQuantization_iff]
    exact ⟨Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; simpa [M] using hstar_lp,
      fun y hy ↦ posSemidef_fin1_of_nonneg (hy.2 _ hv)⟩
  let rep : X → Matrix (Fin 1) (Fin 1) ℂ := fun t ↦ Matrix.of fun _ _ ↦ v t - (r : ℂ)
  have hrep : ∀ i j : Fin 1,
      (fun t ↦ rep t i j) =ᵐ[μ] (projPerp (l2Unit μ) (M i j) : X → ℂ) := fun i j ↦ by
    fin_cases i; fin_cases j
    have hp : projPerp (l2Unit μ) (ContinuousMap.toLp 2 μ ℂ v) =
        ContinuousMap.toLp 2 μ ℂ (v - (r : ℂ) • 1) := by
      rw [projPerp_apply, hinner, ← toLp_one_eq_l2Unit, ← map_smul, ← map_sub]
    dsimp only [M, rep, Matrix.of_apply]
    rw [hp]
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (v - (r : ℂ) • 1)] with t ht
    simpa using ht.symm
  obtain ⟨hlo, hhi⟩ := cormin12_atom hM_mem hs hrep
  have hlo' := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp hlo).diag_nonneg (i := 0))).1
  have hhi' := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp hhi).diag_nonneg (i := 0))).1
  simp only [M, rep, coeffMatrix_apply, hinner, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, sub_neg_eq_add, Complex.add_re,
    Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re] at hlo' hhi'
  have hsqrt_pos : 0 < Real.sqrt (μ.real {s}) :=
    Real.sqrt_pos.mpr (ENNReal.toReal_pos (isMass_iff μ s |>.mp hs).ne' (measure_ne_top μ {s}))
  refine ⟨him_s, ?_, ?_⟩
  · rw [← div_eq_mul_inv, div_le_iff₀ hsqrt_pos]; linarith
  · rw [← div_eq_mul_inv, le_div_iff₀ hsqrt_pos]; linarith

/-- **Non-positivity of `ι : C(X) → L²(X, μ)` (lines 2826–2828)**: whenever a regular Borel
probability measure `μ` on compact Hausdorff `X` admits a measurable set `A` with `0 < μ A` and
`μ.real A < 1 / 2`, there exists `v ∈ C(X)_+` with `ι(v) ∉ L²(X, μ)_+`. -/
theorem exists_not_mem_l2UnitalCone_of_lt_half [μ.Regular] {A : Set X} (hA : MeasurableSet A)
    (hpos : 0 < μ A) (hlt : μ.real A < 1 / 2) :
    ∃ v ∈ continuousPosCone X, ContinuousMap.toLp 2 μ ℂ v ∉ l2UnitalCone μ := by
  by_contra hall; push Not at hall
  set χR : Lp ℝ 2 μ := indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ)
  set χC : Lp ℂ 2 μ := indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℂ)
  have hnot : χC ∉ l2UnitalCone μ := fun hmem ↦
    not_le_of_gt hlt ((indicator_mem_l2UnitalCone_iff hA hpos).mp hmem)
  have hd : DenseRange (ContinuousMap.toLp 2 μ ℝ : C(X, ℝ) →L[ℝ] Lp ℝ 2 μ) :=
    ContinuousMap.toLp_denseRange ℝ μ ℝ ENNReal.ofNat_ne_top
  have hcl : χC ∈ closure (l2UnitalCone μ) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨g, hg⟩ := Metric.mem_closure_range_iff.mp (hd.closure_eq ▸ Set.mem_univ χR) ε hε
    let gpos : C(X, ℝ) := ⟨fun t ↦ max (g t) 0, g.continuous.max continuous_const⟩
    let v : C(X, ℂ) := gpos.realToRCLike ℂ
    have hv_pos : v ∈ continuousPosCone X := fun t ↦
      Complex.nonneg_iff.mpr ⟨le_max_right (g t) 0, rfl⟩
    refine ⟨ContinuousMap.toLp 2 μ ℂ v, hall v hv_pos, ?_⟩
    have hae_le : ∀ᵐ t ∂μ, ‖(χC - ContinuousMap.toLp 2 μ ℂ v : Lp ℂ 2 μ) t‖ ≤
        ‖(χR - ContinuousMap.toLp 2 μ ℝ g : Lp ℝ 2 μ) t‖ := by
      filter_upwards [Lp.coeFn_sub χC (ContinuousMap.toLp 2 μ ℂ v),
        Lp.coeFn_sub χR (ContinuousMap.toLp 2 μ ℝ g),
        indicatorConstLp_coeFn (μ := μ) (p := 2) (hs := hA) (hμs := measure_ne_top μ A)
          (c := (1 : ℂ)),
        indicatorConstLp_coeFn (μ := μ) (p := 2) (hs := hA) (hμs := measure_ne_top μ A)
          (c := (1 : ℝ)),
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ v,
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ g] with t hc1 hr1 hc2 hr2 hv2 hg2
      rw [hc1, hr1, Pi.sub_apply, Pi.sub_apply, hc2, hr2, hv2, hg2]
      have hind_nn : 0 ≤ A.indicator (fun _ ↦ (1 : ℝ)) t := by by_cases ht : t ∈ A <;> simp [ht]
      have hcast : A.indicator (fun _ ↦ (1 : ℂ)) t - v t =
          (((A.indicator (fun _ ↦ (1 : ℝ)) t - max (g t) 0 : ℝ)) : ℂ) := by
        by_cases ht : t ∈ A <;> simp [v, gpos, ContinuousMap.realToRCLike, ht]
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      conv_lhs => rw [← max_eq_left hind_nn]
      exact abs_max_sub_max_le_abs _ _ 0
    have hle_norm : ‖χC - ContinuousMap.toLp 2 μ ℂ v‖ ≤ ‖χR - ContinuousMap.toLp 2 μ ℝ g‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
        (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hae_le)
    exact (dist_eq_norm _ _).trans_le hle_norm |>.trans_lt (by rwa [dist_eq_norm] at hg)
  rw [l2UnitalCone_def, (isClosed_hilbertCone (l2Unit μ)).closure_eq] at hcl
  exact hnot hcl

end RemarkContinuousPos

end CorollaryMin12AndIndicator

/-! ### 5. Unitary Equivalence for Equivalent Probability Measures (Lines 2858–2894) -/

section EquivalentProbabilityMeasures

/-- Equivalence `μ ∼ μ'` characterized via Radon lattice ideals:
`I_μ(X) = I_{μ'}(X) ↔ μ ≪ μ' ∧ μ' ≪ μ` (lines 2858–2859). -/
theorem closedIdeal_measureToHermitian_eq_iff {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (μ μ' : Measure X) [IsFiniteMeasure μ] [μ.Regular]
    [IsFiniteMeasure μ'] [μ'.Regular] :
    closedIdeal (measureToHermitian μ) = closedIdeal (measureToHermitian μ') ↔
      μ ≪ μ' ∧ μ' ≪ μ := by
  constructor
  · intro heq
    have h1 : measureToHermitian μ ∈ closedIdeal (measureToHermitian μ') :=
      heq ▸ mem_closedIdeal_self (measureToHermitian μ)
    have h2 : measureToHermitian μ' ∈ closedIdeal (measureToHermitian μ) :=
      heq.symm ▸ mem_closedIdeal_self (measureToHermitian μ')
    rw [mem_closedIdeal_iff_variation_ac, coe_measureToHermitian,
      Measure.variation_toSignedMeasure] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; ext ν
    rw [mem_closedIdeal_iff_variation_ac, mem_closedIdeal_iff_variation_ac]
    exact ⟨fun h ↦ h.trans h1, fun h ↦ h.trans h2⟩

section RadonNikodymUnitary

/-- Real Radon–Nikodym density `k(t) = (dμ'/dμ)(t)` (line 2860). -/
def rnDensity {X : Type*} [MeasurableSpace X] (μ μ' : Measure X) (t : X) : ℝ :=
  (μ'.rnDeriv μ t).toReal

theorem rnDensity_def {X : Type*} [MeasurableSpace X] (μ μ' : Measure X) (t : X) :
    rnDensity μ μ' t = (μ'.rnDeriv μ t).toReal := rfl

theorem measurable_rnDensity {X : Type*} [MeasurableSpace X] (μ μ' : Measure X) :
    Measurable (rnDensity μ μ') :=
  (Measure.measurable_rnDeriv μ' μ).ennreal_toReal

variable {X : Type*} [MeasurableSpace X] {μ μ' : Measure X}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']

omit [IsProbabilityMeasure μ] in
theorem integrable_rnDensity : Integrable (rnDensity μ μ') μ := by
  have h := Measure.integrableOn_toReal_rnDeriv (ν := μ) (μ := μ') (measure_ne_top μ' Set.univ)
  rwa [integrableOn_univ] at h

theorem integral_rnDensity (hμ'μ : μ' ≪ μ) : ∫ t, rnDensity μ μ' t ∂μ = 1 := by
  simpa [rnDensity_def] using Measure.integral_toReal_rnDeriv hμ'μ

theorem rnDensity_pos_ae (hμμ' : μ ≪ μ') (hμ'μ : μ' ≪ μ) :
    ∀ᵐ t ∂μ, 0 < rnDensity μ μ' t := by
  filter_upwards [hμμ' (Measure.rnDeriv_pos hμ'μ), Measure.rnDeriv_lt_top μ' μ] with t hpos hlt
  exact ENNReal.toReal_pos hpos.ne' hlt.ne

private lemma withDensity_toNNReal_rnDeriv_eq (hμ'μ : μ' ≪ μ) :
    μ.withDensity (fun t ↦ ((μ'.rnDeriv μ t).toNNReal : ℝ≥0∞)) = μ' := by
  rw [withDensity_congr_ae (coe_toNNReal_ae_eq (Measure.rnDeriv_lt_top μ' μ)),
    Measure.withDensity_rnDeriv_eq μ' μ hμ'μ]

private lemma integrable_iff_rnDensity_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hμ'μ : μ' ≪ μ) (g : X → E) :
    Integrable g μ' ↔ Integrable (fun t ↦ rnDensity μ μ' t • g t) μ := by
  conv_lhs => rw [← withDensity_toNNReal_rnDeriv_eq hμ'μ]
  rw [integrable_withDensity_iff_integrable_smul (Measure.measurable_rnDeriv μ' μ).ennreal_toNNReal]
  rfl

private lemma integral_eq_rnDensity_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hμ'μ : μ' ≪ μ) (g : X → E) :
    ∫ t, g t ∂μ' = ∫ t, rnDensity μ μ' t • g t ∂μ := by
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ' μ hμ'μ]
  exact integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv μ' μ)
    (Measure.rnDeriv_lt_top μ' μ) g

/-- For `μ ∼ μ'`, `k⁻¹ ∈ L¹(X, μ')` with `∫ k⁻¹ dμ' = 1` (lines 2862–2863). -/
theorem integrable_inv_rnDensity (hμμ' : μ ≪ μ') (hμ'μ : μ' ≪ μ) :
    Integrable (fun t ↦ (rnDensity μ μ' t)⁻¹) μ' ∧
      ∫ t, (rnDensity μ μ' t)⁻¹ ∂μ' = 1 := by
  have hae : (fun t ↦ rnDensity μ μ' t • (rnDensity μ μ' t)⁻¹) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    filter_upwards [rnDensity_pos_ae hμμ' hμ'μ] with t ht; exact mul_inv_cancel₀ ht.ne'
  refine ⟨(integrable_iff_rnDensity_smul hμ'μ _).mpr ((integrable_const (1 : ℝ)).congr hae.symm),
    ?_⟩
  rw [integral_eq_rnDensity_smul hμ'μ, integral_congr_ae hae, integral_const, probReal_univ,
    one_smul]

/-- For `μ ∼ μ'`, `k^{-1/2} ∈ L²(X, μ')` (lines 2863–2864). -/
theorem memLp_inv_sqrt_rnDensity (hμμ' : μ ≪ μ') (hμ'μ : μ' ≪ μ) :
    MemLp (fun t ↦ ((Real.sqrt (rnDensity μ μ' t))⁻¹ : ℂ)) 2 μ' := by
  have hmeas : Measurable (fun t ↦ ((Real.sqrt (rnDensity μ μ' t))⁻¹ : ℂ)) :=
    (Complex.continuous_ofReal.measurable.comp (measurable_rnDensity μ μ').sqrt).inv
  rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
  refine (integrable_inv_rnDensity hμμ' hμ'μ).1.congr ?_
  filter_upwards [hμ'μ (rnDensity_pos_ae hμμ' hμ'μ)] with t ht
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt ht.le]

theorem memLp_div_sqrt_rnDensity (hμμ' : μ ≪ μ') (hμ'μ : μ' ≪ μ) (η : Lp ℂ 2 μ) :
    MemLp (fun t ↦ ((Real.sqrt (rnDensity μ μ' t))⁻¹ : ℂ) * (η : X → ℂ) t) 2 μ' := by
  have hmeas : AEStronglyMeasurable
      (fun t ↦ ((Real.sqrt (rnDensity μ μ' t))⁻¹ : ℂ) * (η : X → ℂ) t) μ' :=
    ((Complex.continuous_ofReal.measurable.comp
      (measurable_rnDensity μ μ').sqrt).inv).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable η).mono_ac hμ'μ)
  rw [memLp_two_iff_integrable_sq_norm hmeas, integrable_iff_rnDensity_smul hμ'μ]
  refine ((Lp.memLp η).integrable_norm_pow (by norm_num)).congr ?_
  filter_upwards [rnDensity_pos_ae hμμ' hμ'μ] with t ht
  rw [smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt ht.le,
    ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]

theorem memLp_mul_sqrt_rnDensity (hμμ' : μ ≪ μ') (hμ'μ : μ' ≪ μ) (ξ : Lp ℂ 2 μ') :
    MemLp (fun t ↦ (Real.sqrt (rnDensity μ μ' t) : ℂ) * (ξ : X → ℂ) t) 2 μ := by
  have hmeas : AEStronglyMeasurable
      (fun t ↦ (Real.sqrt (rnDensity μ μ' t) : ℂ) * (ξ : X → ℂ) t) μ :=
    (Complex.continuous_ofReal.measurable.comp
      (measurable_rnDensity μ μ').sqrt).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable ξ).mono_ac hμμ')
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine ((integrable_iff_rnDensity_smul hμ'μ _).mp
    ((Lp.memLp ξ).integrable_norm_pow (by norm_num))).congr ?_
  filter_upwards with t
  rw [smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (by rw [rnDensity_def]; exact ENNReal.toReal_nonneg)]

/-- The Radon–Nikodym `*`-linear unitary equivalence `U : L²(X, μ) ≃ₗᵢ[ℂ] L²(X, μ')` sending
`η` to `η / √k` where `k = dμ'/dμ` (lines 2864–2874). -/
def l2UnitaryOfMutuallyAC (hμμ' : μ ≪ μ') (hμ'μ : μ' ≪ μ) :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ' where
  toFun η := (memLp_div_sqrt_rnDensity hμμ' hμ'μ η).toLp _
  invFun ξ := (memLp_mul_sqrt_rnDensity hμμ' hμ'μ ξ).toLp _
  map_add' η₁ η₂ := by
    ext1
    filter_upwards [(memLp_div_sqrt_rnDensity hμμ' hμ'μ (η₁ + η₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_div_sqrt_rnDensity hμμ' hμ'μ η₁).toLp _)
        ((memLp_div_sqrt_rnDensity hμμ' hμ'μ η₂).toLp _),
      (memLp_div_sqrt_rnDensity hμμ' hμ'μ η₁).coeFn_toLp,
      (memLp_div_sqrt_rnDensity hμμ' hμ'μ η₂).coeFn_toLp,
      hμ'μ (Lp.coeFn_add η₁ η₂)] with t h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
  map_smul' c η := by
    ext1
    filter_upwards [(memLp_div_sqrt_rnDensity hμμ' hμ'μ (c • η)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_div_sqrt_rnDensity hμμ' hμ'μ η).toLp _),
      (memLp_div_sqrt_rnDensity hμμ' hμ'μ η).coeFn_toLp,
      hμ'μ (Lp.coeFn_smul c η)] with t h1 h2 h3 h4
    simp only [RingHom.id_apply] at h2 ⊢
    rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  left_inv η := by
    ext1
    filter_upwards [(memLp_mul_sqrt_rnDensity hμμ' hμ'μ
        ((memLp_div_sqrt_rnDensity hμμ' hμ'μ η).toLp _)).coeFn_toLp,
      hμμ' (memLp_div_sqrt_rnDensity hμμ' hμ'μ η).coeFn_toLp,
      rnDensity_pos_ae hμμ' hμ'μ] with t h1 h2 ht
    have hs_ne : (Real.sqrt (rnDensity μ μ' t) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
    rw [h1, h2, ← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul]
  right_inv ξ := by
    ext1
    filter_upwards [(memLp_div_sqrt_rnDensity hμμ' hμ'μ
        ((memLp_mul_sqrt_rnDensity hμμ' hμ'μ ξ).toLp _)).coeFn_toLp,
      hμ'μ (memLp_mul_sqrt_rnDensity hμμ' hμ'μ ξ).coeFn_toLp,
      hμ'μ (rnDensity_pos_ae hμμ' hμ'μ)] with t h1 h2 ht
    have hs_ne : (Real.sqrt (rnDensity μ μ' t) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
    rw [h1, h2, ← mul_assoc, inv_mul_cancel₀ hs_ne, one_mul]
  norm_map' η := by
    change ‖(memLp_div_sqrt_rnDensity hμμ' hμ'μ η).toLp _‖ = ‖η‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, L2.inner_def,
      integral_eq_rnDensity_smul hμ'μ]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hμμ' (memLp_div_sqrt_rnDensity hμμ' hμ'μ η).coeFn_toLp,
      rnDensity_pos_ae hμμ' hμ'μ] with t h1 ht
    rw [h1, ← smul_eq_mul, inner_smul_left, inner_smul_right, ← Complex.ofReal_inv,
      Complex.conj_ofReal, Complex.real_smul, ← mul_assoc, ← mul_assoc,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have hmul : rnDensity μ μ' t * (Real.sqrt (rnDensity μ μ' t))⁻¹ *
        (Real.sqrt (rnDensity μ μ' t))⁻¹ = 1 := by
      rw [mul_assoc, ← mul_inv_rev, Real.mul_self_sqrt ht.le, mul_inv_cancel₀ ht.ne']
    rw [hmul, Complex.ofReal_one, one_mul]

theorem coeFn_l2UnitaryOfMutuallyAC (hμμ' : μ ≪ μ') (hμ'μ : μ' ≪ μ) (η : Lp ℂ 2 μ) :
    (l2UnitaryOfMutuallyAC hμμ' hμ'μ η : X → ℂ) =ᵐ[μ']
      fun t ↦ ((Real.sqrt (rnDensity μ μ' t))⁻¹ : ℂ) * (η : X → ℂ) t :=
  (memLp_div_sqrt_rnDensity hμμ' hμ'μ η).coeFn_toLp

/-- `U` preserves the involution (`U(η^*) = U(η)^*`) and inner product (lines 2865–2874). -/
theorem l2UnitaryOfMutuallyAC_star (hμμ' : μ ≪ μ') (hμ'μ : μ' ≪ μ) (η : Lp ℂ 2 μ) :
    l2UnitaryOfMutuallyAC hμμ' hμ'μ (star η) = star (l2UnitaryOfMutuallyAC hμμ' hμ'μ η) := by
  ext1
  filter_upwards [coeFn_l2UnitaryOfMutuallyAC hμμ' hμ'μ (star η),
    Lp.coeFn_star (l2UnitaryOfMutuallyAC hμμ' hμ'μ η),
    coeFn_l2UnitaryOfMutuallyAC hμμ' hμ'μ η,
    hμ'μ (Lp.coeFn_star η)] with t h1 h2 h3 h4
  rw [h1, h2, Pi.star_apply, h3, h4, Pi.star_apply, star_mul', star_inv₀,
    Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]

theorem l2UnitaryOfMutuallyAC_inner (hμμ' : μ ≪ μ') (hμ'μ : μ' ≪ μ) (η₁ η₂ : Lp ℂ 2 μ) :
    ⟪l2UnitaryOfMutuallyAC hμμ' hμ'μ η₂, l2UnitaryOfMutuallyAC hμμ' hμ'μ η₁⟫_ℂ = ⟪η₂, η₁⟫_ℂ :=
  (l2UnitaryOfMutuallyAC hμμ' hμ'μ).inner_map_map η₂ η₁

/-- `U` maps the unital cone `L²(X, μ)_+` onto the unital cone generated by the image unit vector
`u' = U(u) = u / √k` in `L²(X, μ')` (lines 2874–2890). -/
theorem image_l2UnitalCone_l2UnitaryOfMutuallyAC (hμμ' : μ ≪ μ') (hμ'μ : μ' ≪ μ) :
    l2UnitaryOfMutuallyAC hμμ' hμ'μ '' l2UnitalCone μ =
      hilbertCone (l2UnitaryOfMutuallyAC hμμ' hμ'μ (l2Unit μ)) := by
  set U := l2UnitaryOfMutuallyAC hμμ' hμ'μ
  ext ξ
  constructor
  · rintro ⟨η, hη, rfl⟩
    rw [l2UnitalCone_def, mem_hilbertCone_iff] at hη
    rw [mem_hilbertCone_iff, ← l2UnitaryOfMutuallyAC_star hμμ' hμ'μ, hη.1, U.norm_map,
      U.inner_map_map]
    exact ⟨rfl, hη.2⟩
  · intro hξ
    refine ⟨U.symm ξ, ?_, U.apply_symm_apply ξ⟩
    rw [mem_hilbertCone_iff] at hξ
    rw [l2UnitalCone_def, mem_hilbertCone_iff]
    have hstar : star (U.symm ξ) = U.symm ξ := U.injective <| by
      rw [l2UnitaryOfMutuallyAC_star hμμ' hμ'μ, U.apply_symm_apply, hξ.1]
    have hin : ⟪l2Unit μ, U.symm ξ⟫_ℂ = ⟪U (l2Unit μ), ξ⟫_ℂ := by
      conv_rhs => rw [← U.apply_symm_apply ξ]
      exact (U.inner_map_map (l2Unit μ) (U.symm ξ)).symm
    rw [U.symm.norm_map, hin]
    exact ⟨hstar, hξ.2⟩

/-- The image unit `u' = U(u) = 1 / √k` coincides with the canonical constant-`1` unit `l2Unit μ'`
if and only if `μ = μ'` (lines 2890–2893). -/
theorem l2UnitaryOfMutuallyAC_unit_eq_iff (hμμ' : μ ≪ μ') (hμ'μ : μ' ≪ μ) :
    l2UnitaryOfMutuallyAC hμμ' hμ'μ (l2Unit μ) = l2Unit μ' ↔ μ = μ' := by
  constructor
  · intro heq
    have hae' : ∀ᵐ t ∂μ', ((Real.sqrt (rnDensity μ μ' t))⁻¹ : ℂ) = 1 := by
      filter_upwards [coeFn_l2UnitaryOfMutuallyAC hμμ' hμ'μ (l2Unit μ),
        hμ'μ (coeFn_l2Unit μ), Lp.ext_iff.mp heq, coeFn_l2Unit μ'] with t h1 h2 h3 h4
      simpa [h1, h2, h4] using h3
    have hae_one : μ'.rnDeriv μ =ᵐ[μ] 1 := by
      filter_upwards [hμμ' hae', rnDensity_pos_ae hμμ' hμ'μ,
        Measure.rnDeriv_lt_top μ' μ] with t hinv hpos hlt
      have hr : (Real.sqrt (rnDensity μ μ' t))⁻¹ = 1 := by
        simpa [← Complex.ofReal_inv] using congrArg Complex.re hinv
      have hs : Real.sqrt (rnDensity μ μ' t) = 1 := inv_eq_one.mp hr
      have hk : rnDensity μ μ' t = 1 := by rw [← Real.sq_sqrt hpos.le, hs, one_pow]
      rw [Pi.one_apply, ← ENNReal.ofReal_toReal hlt.ne, ← rnDensity_def, hk, ENNReal.ofReal_one]
    exact ((Measure.rnDeriv_eq_one_iff_eq hμ'μ).mp hae_one).symm
  · intro h_eq; subst h_eq; ext1
    filter_upwards [coeFn_l2UnitaryOfMutuallyAC hμμ' hμ'μ (l2Unit μ),
      coeFn_l2Unit μ, Measure.rnDeriv_self μ] with t h1 h2 hself
    rw [h1, h2, Function.const_apply, mul_one, rnDensity_def, hself]; simp

/-- On compact Borel `X`, `U ∘ ι_μ` coincides with the canonical representation `ι_{μ'}` if and
only if `μ = μ'` (lines 2890–2893). -/
theorem l2UnitaryOfMutuallyAC_comp_toLp_eq_iff [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
    (hμμ' : μ ≪ μ') (hμ'μ : μ' ≪ μ) :
    (∀ v : C(X, ℂ),
      l2UnitaryOfMutuallyAC hμμ' hμ'μ (ContinuousMap.toLp 2 μ ℂ v) =
        ContinuousMap.toLp 2 μ' ℂ v) ↔ μ = μ' := by
  refine ⟨fun hall ↦ (l2UnitaryOfMutuallyAC_unit_eq_iff hμμ' hμ'μ).mp ?_, fun h_eq ↦ ?_⟩
  · simpa [toLp_one_eq_l2Unit] using hall (1 : C(X, ℂ))
  · subst h_eq; intro v; ext1
    filter_upwards [coeFn_l2UnitaryOfMutuallyAC hμμ' hμ'μ (ContinuousMap.toLp 2 μ ℂ v),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ v, Measure.rnDeriv_self μ] with t h1 h2 hself
    rw [h1, h2, rnDensity_def, hself]; simp

end RadonNikodymUnitary

end EquivalentProbabilityMeasures

end

end Papers.arxiv_1811_01170
