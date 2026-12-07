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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1811_01170.UnitalRadonMeasures

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Concentration Sets and Exact / Finite `H`-Measures (Sections 5.3–5.4)

Formalization of Sections 5.3–5.4 (`\label{lemConcM1}`, `\label{propEXM1}`, and the two-point
symmetric measure `μ_s = 2⁻¹ δ_s + 2⁻¹ δ_{s-}` at lines 5251–5303) of Anar Dosi, *Separable
morphisms of operator Hilbert systems, Pietsch factorizations and entanglement breaking maps*
(`arXiv:1811.01170v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
See `L2Factorization.lean` for the `L²`-support setup (`lines 5305–5349`) and Section 5.5.

## Main declarations

* `Papers.«arxiv-1811.01170».IsProbabilisticMass`, `isProbabilisticMass_measureReal`,
  `exists_unitalMeasure_of_isProbabilisticMass`, `lemConcM1`: probabilistic masses on a subset
  `S ⊆ X = S(c)` and Lemma `\label{lemConcM1}` characterizing concentration sets via unital
  measures.
* `Papers.«arxiv-1811.01170».IsFiniteHMeasure`, `isFiniteHMeasure_iff_finiteDimensional_range`,
  `isFiniteHMeasure_iff_perpUnit`, `isFiniteHMeasure_of_finset_sum_dirac`, `IsExactHMeasure`,
  `isExactHMeasure_iff_eq`, `propEXM1`: finite and exact `H`-measures on `X`, and Proposition
  `\label{propEXM1}`.
* `Papers.«arxiv-1811.01170».twoPointSymmMeasure`, `twoPointUnitary`, `fin2UnitVec`,
  `fin2PerpVec`, `fin2UnitalCone`, `isExactHMeasure_twoPointSymmMeasure_iff`,
  `twoPointSymmMeasure_of_norm_eq_one`, `twoPointSymmMeasure_not_exact_counterexample`: unitary
  identification `L²(X, μ_s) ≃ₗᵢ[ℂ] ℂ²` for `μ_s = 2⁻¹ δ_s + 2⁻¹ δ_{s-}`, sharp exactness
  criterion `IsExactHMeasure e μ_s ↔ ‖s₀‖ = 1`, and a counterexample when `0 < ‖s₀‖ < 1`.

## Source correspondence

* `main.tex`, Section 5.3 (lines 5076–5156): `\label{lemConcM1}`.
* `main.tex`, Section 5.4 (lines 5158–5303): `\label{propEXM1}` and
  two-point example `μ_s` (lines 5251–5303).

## Formalization notes

* In `arXiv:1811.01170v2`, Section 5.4 (lines 5251–5303), `μ_s = 2⁻¹ δ_s + 2⁻¹ δ_{s-}` is assumed
  only to satisfy `s₀ ≠ 0`, and lines 5280–5289 assert `ι_s(s₀) = f_s`, exactness of `μ_s`, and
  `ι_s(c) = ℓ₂(2)_+`. In fact `ι_s(s₀) = ‖s₀‖² f_s` and
  `ι_s(ball H_h^e) = {r f_s : |r| ≤ ‖s₀‖}`, so `μ_s` is exact if and only if `‖s₀‖ = 1`
  (`isExactHMeasure_twoPointSymmMeasure_iff`), failing whenever `0 < ‖s₀‖ < 1`
  (`twoPointSymmMeasure_not_exact_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_1811_01170

open MeasureTheory ContinuousLinearMap Set Filter
open scoped ComplexConjugate ComplexOrder ENNReal NNReal InnerProductSpace Pointwise Topology
open scoped Papers.arxiv_1811_01170

noncomputable section

/-! ### 1. `μ`-Concentration Sets and Lemma `\label{lemConcM1}` (Section 5.3, lines 5076–5156) -/

section ConcentrationSets

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H] [CompleteSpace H]
variable {e : H} [IsHilbertUnit e]

/-- A *probabilistic mass* on a subset `S ⊆ X = S(c)` is a summable nonnegative function
`m : S → ℝ` satisfying `∑_{s ∈ S} m(s) ≤ 1` and `‖∑_{s ∈ S} m(s) s₀‖ ≤ 1 - ∑_{s ∈ S} m(s)`
(Section 5.3, lines 5080–5087). -/
def IsProbabilisticMass (S : Set (HilbertStateSpace e)) (m : S → ℝ) : Prop :=
  (∀ s : S, 0 ≤ m s) ∧ Summable m ∧ (∑' s : S, m s) ≤ 1 ∧
    ‖∑' s : S, (m s : ℂ) • s.1.perpPart‖ ≤ 1 - ∑' s : S, m s

omit [StarModule ℂ H] [IsHilbertStarSpace H] [CompleteSpace H] [IsHilbertUnit e] in
theorem isProbabilisticMass_def (S : Set (HilbertStateSpace e)) (m : S → ℝ) :
    IsProbabilisticMass S m =
      ((∀ s : S, 0 ≤ m s) ∧ Summable m ∧ (∑' s : S, m s) ≤ 1 ∧
        ‖∑' s : S, (m s : ℂ) • s.1.perpPart‖ ≤ 1 - ∑' s : S, m s) := rfl

omit [StarModule ℂ H] [IsHilbertStarSpace H] [CompleteSpace H] [IsHilbertUnit e] in
@[simp] theorem isProbabilisticMass_iff {S : Set (HilbertStateSpace e)} {m : S → ℝ} :
    IsProbabilisticMass S m ↔
      (∀ s : S, 0 ≤ m s) ∧ Summable m ∧ (∑' s : S, m s) ≤ 1 ∧
        ‖∑' s : S, (m s : ℂ) • s.1.perpPart‖ ≤ 1 - ∑' s : S, m s := Iff.rfl

omit [CompleteSpace H] in
/-- Absolute convergence of `∑_{s ∈ S} m(s) s₀` for any probabilistic mass `m` (lines 5088–5090). -/
theorem IsProbabilisticMass.summable_norm_smul_perpPart {S : Set (HilbertStateSpace e)} {m : S → ℝ}
    (hm : IsProbabilisticMass S m) :
    Summable (fun s : S ↦ ‖(m s : ℂ) • s.1.perpPart‖) ∧
      (∑' s : S, ‖(m s : ℂ) • s.1.perpPart‖) ≤ ∑' s : S, m s := by
  have hle : ∀ s : S, ‖(m s : ℂ) • s.1.perpPart‖ ≤ m s := fun s ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hm.1 s)]
    exact (mul_le_mul_of_nonneg_left s.1.norm_perpPart_le_one (hm.1 s)).trans_eq (mul_one _)
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hm.2.1
  exact ⟨hsum, hsum.tsum_le_tsum hle hm.2.1⟩

omit [StarModule ℂ H] [IsHilbertStarSpace H] [CompleteSpace H] [IsHilbertUnit e] in
/-- The zero function `m = 0` is automatically a probabilistic mass on any `S ⊆ X`
(lines 5090–5091). -/
theorem isProbabilisticMass_zero (S : Set (HilbertStateSpace e)) :
    IsProbabilisticMass S (0 : S → ℝ) :=
  ⟨fun _ ↦ le_rfl, summable_zero, by simp, by simp⟩

private theorem countable_sum_dirac_props {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (w : ι → ℝ≥0) (hw : Summable fun i : ι ↦ (w i : ℝ)) (s : ι → X) :
    let μ : Measure X := Measure.sum fun i : ι ↦ (w i : ℝ≥0∞) • Measure.dirac (s i)
    IsFiniteMeasure μ ∧ μ.Regular ∧ μ Set.univ = ENNReal.ofReal (∑' i : ι, (w i : ℝ)) ∧
      ∀ f : C(X, ℂ), ∫ x, f x ∂μ = ∑' i : ι, ((w i : ℝ) : ℂ) * f (s i) := by
  classical
  intro μ
  have huniv : μ Set.univ = ENNReal.ofReal (∑' i : ι, (w i : ℝ)) := by
    rw [Measure.sum_apply _ MeasurableSet.univ,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ NNReal.coe_nonneg _) hw]
    exact tsum_congr fun i ↦ by simp [Measure.dirac_apply_of_mem (Set.mem_univ _)]
  have hfin : IsFiniteMeasure μ := ⟨huniv ▸ ENNReal.ofReal_lt_top⟩
  have hdirac_reg (i : ι) : (Measure.dirac (s i)).Regular := regular_dirac (s i)
  refine ⟨hfin, inferInstance, huniv, fun f ↦ ?_⟩
  rw [integral_sum_measure f.continuous.integrable_of_compactSpace]
  exact tsum_congr fun i ↦ by
    rw [integral_smul_measure, integral_dirac, ENNReal.coe_toReal, Complex.real_smul]

/-- Forward direction of Lemma `\label{lemConcM1}` (lines 5102–5131): every unital measure `μ` on
`X` induces a probabilistic mass `s ↦ μ.real {s}` on any subset `S ⊆ X`. -/
theorem isProbabilisticMass_measureReal {S : Set (HilbertStateSpace e)}
    {μ : Measure (HilbertStateSpace e)} (hμ : IsUnitalMeasure e μ) :
    IsProbabilisticMass S (fun s : S ↦ μ.real {s.1}) := by
  classical
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : μ.Regular := hμ.regular
  have hfin_sum : ∀ F : Finset S, ∑ s ∈ F, μ.real {s.1} ≤ 1 := fun F ↦ by
    have hdisj : (F : Set S).PairwiseDisjoint fun s : S ↦ ({s.1} : Set (HilbertStateSpace e)) :=
      fun _ _ _ _ hab ↦ Set.disjoint_singleton.mpr fun h ↦ hab (Subtype.ext h)
    calc ∑ s ∈ F, μ.real {s.1}
        = μ.real (⋃ s ∈ F, ({s.1} : Set (HilbertStateSpace e))) :=
          (measureReal_biUnion_finset hdisj fun _ _ ↦ isClosed_singleton.measurableSet).symm
      _ ≤ μ.real Set.univ := measureReal_mono (subset_univ _)
      _ = 1 := probReal_univ
  have hsum : Summable fun s : S ↦ μ.real {s.1} :=
    summable_of_sum_le (fun _ ↦ measureReal_nonneg) hfin_sum
  refine ⟨fun _ ↦ measureReal_nonneg, hsum, hsum.tsum_le_of_sum_le hfin_sum, ?_⟩
  let J : Set S := Function.support fun s : S ↦ μ.real {s.1}
  have hJ_cnt : J.Countable :=
    (show J = Function.support (fun s : S ↦ (⟨μ.real {s.1}, measureReal_nonneg⟩ : ℝ≥0)) by
      ext s; simp [J]) ▸ Summable.countable_support_nnreal _ (NNReal.summable_coe.mp hsum)
  have : Countable J := hJ_cnt.to_subtype
  let A : Set (HilbertStateSpace e) := ⋃ s : J, ({s.1.1} : Set (HilbertStateSpace e))
  have hA_meas : MeasurableSet A := MeasurableSet.iUnion fun _ ↦ isClosed_singleton.measurableSet
  have hdisj_J : Pairwise fun a b : J ↦
      Disjoint ({a.1.1} : Set (HilbertStateSpace e)) {b.1.1} :=
    fun _ _ hab ↦ Set.disjoint_singleton.mpr fun h ↦ hab (Subtype.ext (Subtype.ext h))
  have hμA_real : μ.real A = ∑' s : S, μ.real {s.1} := by
    have hofReal : ENNReal.ofReal (μ.real A) = ENNReal.ofReal (∑' s : J, μ.real {s.1.1}) := by
      rw [ofReal_measureReal (measure_ne_top μ A),
        measure_iUnion hdisj_J (fun _ ↦ isClosed_singleton.measurableSet),
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) (hsum.subtype (· ∈ J))]
      exact tsum_congr fun s ↦ (ofReal_measureReal (measure_ne_top μ {s.1.1})).symm
    exact ((ENNReal.ofReal_eq_ofReal_iff measureReal_nonneg
      (tsum_nonneg fun _ ↦ measureReal_nonneg)).mp hofReal).trans
      (tsum_subtype_eq_of_support_subset (f := fun s : S ↦ μ.real {s.1}) (subset_refl J))
  have hf_int : Integrable (fun t : HilbertStateSpace e ↦ t.perpPart) μ :=
    (integrable_ofConj_on_stateSpace μ).sub (integrable_const e)
  have hint_zero : ∫ t : HilbertStateSpace e, t.perpPart ∂μ = 0 := by
    simp_rw [HilbertStateSpace.perpPart_def]
    rw [integral_sub (integrable_ofConj_on_stateSpace μ) (integrable_const e),
      integral_ofConj_eq_unit hμ, integral_const, probReal_univ, one_smul, sub_self]
  have hint_A : ∫ t in A, t.perpPart ∂μ = ∑' s : S, (μ.real {s.1} : ℂ) • s.1.perpPart := by
    rw [integral_iUnion (fun _ ↦ isClosed_singleton.measurableSet) hdisj_J hf_int.integrableOn]
    have hterm : (fun s : J ↦ ∫ t in ({s.1.1} : Set (HilbertStateSpace e)), t.perpPart ∂μ) =
        fun s : J ↦ (μ.real {s.1.1} : ℂ) • s.1.1.perpPart := funext fun s ↦ by
      rw [setIntegral_congr_fun isClosed_singleton.measurableSet
          (fun _ ht ↦ show _ = s.1.1.perpPart by rw [Set.mem_singleton_iff.mp ht]),
        setIntegral_const, Complex.coe_smul]
    rw [hterm]
    exact tsum_subtype_eq_of_support_subset
      (f := fun s : S ↦ (μ.real {s.1} : ℂ) • s.1.perpPart) fun s hs h0 ↦ hs (by simp [h0])
  rw [show (∑' s : S, (μ.real {s.1} : ℂ) • s.1.perpPart) = -∫ t in Aᶜ, t.perpPart ∂μ from
    hint_A ▸ eq_neg_of_add_eq_zero_left ((integral_add_compl hA_meas hf_int).trans hint_zero),
    norm_neg]
  calc ‖∫ t in Aᶜ, t.perpPart ∂μ‖
      ≤ 1 * μ.real Aᶜ := norm_setIntegral_le_of_norm_le_const (measure_lt_top μ Aᶜ)
        fun t _ ↦ t.norm_perpPart_le_one
    _ = 1 - ∑' s : S, μ.real {s.1} := by
        rw [one_mul, measureReal_compl hA_meas, probReal_univ, hμA_real]

/-- Converse direction of Lemma `\label{lemConcM1}` (lines 5133–5156, including `m = 0`): for any
probabilistic mass `m` on `S ⊆ X`, there exists a unital measure `μ` on `X` with `μ.real {s} ≥ m s`
for all `s ∈ S` (and `s ↦ μ.real {s}` is a probabilistic mass on `S`). -/
theorem exists_unitalMeasure_of_isProbabilisticMass {S : Set (HilbertStateSpace e)} {m : S → ℝ}
    (hm : IsProbabilisticMass S m) :
    ∃ μ : Measure (HilbertStateSpace e),
      IsUnitalMeasure e μ ∧
      IsProbabilisticMass S (fun s : S ↦ μ.real {s.1}) ∧
      ∀ s : S, m s ≤ μ.real {s.1} := by
  classical
  let J : Set S := Function.support m
  have hJ_cnt : J.Countable :=
    (show J = Function.support (fun s : S ↦ (⟨m s, hm.1 s⟩ : ℝ≥0)) by ext s; simp [J]) ▸
      Summable.countable_support_nnreal _ (NNReal.summable_coe.mp hm.2.1)
  have : Countable J := hJ_cnt.to_subtype
  let w : J → ℝ≥0 := fun s ↦ ⟨m s.1, hm.1 s.1⟩
  have hw_tsum : ∑' s : J, (w s : ℝ) = ∑' s : S, m s :=
    tsum_subtype_eq_of_support_subset (f := m) (subset_refl J)
  let μ_atom : Measure (HilbertStateSpace e) :=
    Measure.sum fun s : J ↦ (w s : ℝ≥0∞) • Measure.dirac s.1.1
  rcases countable_sum_dirac_props w (hm.2.1.subtype (· ∈ J)) (fun s : J ↦ s.1.1) with
    ⟨_, _, huniv_a, hint_a⟩
  let r : ℝ := 1 - ∑' s : S, m s
  have hr_nn : 0 ≤ r := sub_nonneg.mpr hm.2.2.1
  let v : H := ∑' s : S, (m s : ℂ) • s.1.perpPart
  have hv_has : HasSum (fun s : S ↦ (m s : ℂ) • s.1.perpPart) v :=
    hm.summable_norm_smul_perpPart.1.of_norm.hasSum
  have hv_star : star v = v := by
    have hmap := hv_has.map (starAddEquiv : H ≃+ H) isometry_hilbertStar.continuous
    have hcongr : (⇑(starAddEquiv : H ≃+ H) ∘ fun s : S ↦ (m s : ℂ) • s.1.perpPart) =
        fun s : S ↦ (m s : ℂ) • s.1.perpPart := funext fun s ↦ by
      change star ((m s : ℂ) • s.1.perpPart) = _
      rw [star_smul, Complex.star_def, Complex.conj_ofReal, s.1.star_perpPart]
    rw [hcongr] at hmap
    exact hmap.unique hv_has
  have hv_perp : ⟪e, v⟫_ℂ = 0 := by
    have hmap := (innerSL ℂ e).hasSum hv_has
    rw [show (fun s : S ↦ (innerSL ℂ e) ((m s : ℂ) • s.1.perpPart)) = 0 from
      funext fun s ↦ by simp] at hmap
    exact hmap.unique hasSum_zero
  let t₀ : H := if 0 < r then (-r⁻¹ : ℂ) • v else 0
  have ht₀_mem : t₀ ∈ closedUnitBallHermPerp e := by
    dsimp only [t₀]; split_ifs with hr
    · refine ⟨by rw [star_smul, star_neg, Complex.star_def, Complex.conj_ofReal, hv_star],
        by rw [inner_smul_right, hv_perp, mul_zero], ?_⟩
      rw [norm_smul, norm_neg, Complex.ofReal_inv, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr, mul_one]
      exact hm.2.2.2
    · exact ⟨star_zero H, inner_zero_right e, by simp⟩
  have hrt₀ : (r : ℂ) • t₀ = -v := by
    dsimp only [t₀]; split_ifs with hr
    · rw [smul_smul, mul_neg, Complex.ofReal_inv,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), neg_one_smul]
    · have hr0 : r = 0 := le_antisymm (not_lt.mp hr) hr_nn
      have hv0 : v = 0 := norm_le_zero_iff.mp (hm.2.2.2.trans_eq hr0)
      simp [hr0, hv0]
  let t : HilbertStateSpace e := HilbertStateSpace.ofPerpPart ht₀_mem
  let ν : Measure (HilbertStateSpace e) := ENNReal.ofReal r • Measure.dirac t
  have hfin_ν : IsFiniteMeasure ν := ⟨by simp [ν, smul_apply]⟩
  have hreg_ν : ν.Regular :=
    have _ : (Measure.dirac t).Regular := regular_dirac t
    Measure.Regular.smul ENNReal.ofReal_ne_top
  let μ : Measure (HilbertStateSpace e) := μ_atom + ν
  have hprob_μ : IsProbabilityMeasure μ := ⟨by
    change μ_atom Set.univ + ν Set.univ = 1
    rw [huniv_a, hw_tsum]
    simp only [ν, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one,
      ← ENNReal.ofReal_add (tsum_nonneg hm.1) hr_nn, r, add_sub_cancel, ENNReal.ofReal_one]⟩
  have hμ_unital : IsUnitalMeasure e μ := by
    refine ⟨hprob_μ, inferInstance, fun ζ ↦ ?_⟩
    rw [integral_add_measure (stateSpaceRep e ζ).continuous.integrable_of_compactSpace
      (stateSpaceRep e ζ).continuous.integrable_of_compactSpace,
      hint_a (stateSpaceRep e ζ), integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal hr_nn, Complex.real_smul]
    have hsplit_term : ∀ s : S, (m s : ℂ) * stateSpaceRep e ζ s.1 =
        ⟪(m s : ℂ) • s.1.perpPart, ζ⟫_ℂ + (m s : ℂ) * ⟪e, ζ⟫_ℂ := fun s ↦ by
      rw [stateSpaceRep_apply, hilbertPairing_apply, s.1.ofConj_eq_perpPart_add_unit,
        inner_add_left, inner_smul_left, Complex.conj_ofReal]; ring
    have hsum_inner : HasSum (fun s : S ↦ ⟪(m s : ℂ) • s.1.perpPart, ζ⟫_ℂ) ⟪v, ζ⟫_ℂ := by
      have h := ((innerSL ℂ ζ).hasSum hv_has).map (starAddEquiv : ℂ ≃+ ℂ) continuous_star
      have hfn : (⇑(starAddEquiv : ℂ ≃+ ℂ) ∘ fun b : S ↦ (innerSL ℂ ζ) ((m b : ℂ) • b.1.perpPart)) =
          fun s : S ↦ ⟪(m s : ℂ) • s.1.perpPart, ζ⟫_ℂ := funext fun s ↦ by
        change star ⟪ζ, (m s : ℂ) • s.1.perpPart⟫_ℂ = ⟪(m s : ℂ) • s.1.perpPart, ζ⟫_ℂ
        rw [Complex.star_def, inner_conj_symm]
      have hlim : (starAddEquiv : ℂ ≃+ ℂ) ((innerSL ℂ ζ) v) = ⟪v, ζ⟫_ℂ := by
        change star ⟪ζ, v⟫_ℂ = ⟪v, ζ⟫_ℂ; rw [Complex.star_def, inner_conj_symm]
      rwa [hfn, hlim] at h
    have hsum_const : HasSum (fun s : S ↦ (m s : ℂ) * ⟪e, ζ⟫_ℂ)
        (((∑' s : S, m s : ℝ) : ℂ) * ⟪e, ζ⟫_ℂ) :=
      (Complex.ofRealCLM.hasSum hm.2.1.hasSum).mul_right ⟪e, ζ⟫_ℂ
    have hsum_J_eq : (∑' s : J, ((w s : ℝ) : ℂ) * stateSpaceRep e ζ s.1.1) =
        ⟪v, ζ⟫_ℂ + ((∑' s : S, m s : ℝ) : ℂ) * ⟪e, ζ⟫_ℂ := by
      let g : S → ℂ := fun s ↦ (m s : ℂ) * stateSpaceRep e ζ s.1
      have hsupp : Function.support g ⊆ J := fun s hs ↦ by
        intro h0; exact hs (by simp [g, h0])
      change (∑' s : J, g s.1) = _
      rw [tsum_subtype_eq_of_support_subset hsupp]
      exact ((hsum_inner.add hsum_const).congr_fun fun s ↦ hsplit_term s).tsum_eq
    have ht_eval : (r : ℂ) * stateSpaceRep e ζ t = ⟪(r : ℂ) • t₀, ζ⟫_ℂ + (r : ℂ) * ⟪e, ζ⟫_ℂ := by
      rw [stateSpaceRep_apply, hilbertPairing_apply, t.ofConj_eq_perpPart_add_unit,
        HilbertStateSpace.perpPart_ofPerpPart, inner_add_left, inner_smul_left,
        Complex.conj_ofReal]; ring
    rw [hsum_J_eq, ht_eval, hrt₀, inner_neg_left]
    have hsum_r : ((∑' s : S, m s : ℝ) : ℂ) + (r : ℂ) = 1 := by
      rw [← Complex.ofReal_add]; simp [r]
    calc ⟪v, ζ⟫_ℂ + ((∑' s : S, m s : ℝ) : ℂ) * ⟪e, ζ⟫_ℂ + (-⟪v, ζ⟫_ℂ + (r : ℂ) * ⟪e, ζ⟫_ℂ)
        = (((∑' s : S, m s : ℝ) : ℂ) + (r : ℂ)) * ⟪e, ζ⟫_ℂ := by ring
      _ = ⟪e, ζ⟫_ℂ := by rw [hsum_r, one_mul]
  refine ⟨μ, hμ_unital, isProbabilisticMass_measureReal hμ_unital, fun s ↦ ?_⟩
  by_cases h0 : m s = 0
  · rw [h0]; exact measureReal_nonneg
  · have hle_enn : ENNReal.ofReal (m s) ≤ μ {s.1} :=
      calc ENNReal.ofReal (m s)
          = ((w ⟨s, h0⟩ : ℝ≥0∞) • Measure.dirac s.1) {s.1} := by
            simp [w, ENNReal.ofReal_eq_coe_nnreal (hm.1 s),
              Measure.dirac_apply_of_mem (Set.mem_singleton _)]; rfl
        _ ≤ ∑' j : J, ((w j : ℝ≥0∞) • Measure.dirac j.1.1) {s.1} :=
            le_tsum (fun j : J ↦ ((w j : ℝ≥0∞) • Measure.dirac j.1.1) {s.1}) ⟨s, h0⟩
        _ = μ_atom {s.1} := (Measure.sum_apply _ isClosed_singleton.measurableSet).symm
        _ ≤ μ {s.1} := Measure.le_add_right le_rfl {s.1}
    rw [measureReal_def]
    exact (ENNReal.toReal_ofReal (hm.1 s)).symm.trans_le
      (ENNReal.toReal_mono (measure_ne_top μ {s.1}) hle_enn)

/-- **Lemma `\label{lemConcM1}`** (Section 5.3, lines 5094–5156): a subset `S ⊆ X` admits a nonzero
probabilistic mass `m` if and only if there is a unital measure `μ` on `X` whose atomic restriction
`s ↦ μ.real {s}` on `S` is nonzero; moreover, every unital measure defines a probabilistic mass on
`S`, and every probabilistic mass `m` is majorized by `s ↦ μ.real {s}` for some unital measure `μ`.
-/
theorem lemConcM1 (S : Set (HilbertStateSpace e)) :
    ((∃ m : S → ℝ, IsProbabilisticMass S m ∧ m ≠ 0) ↔
      (∃ μ : Measure (HilbertStateSpace e),
        IsUnitalMeasure e μ ∧ (fun s : S ↦ μ.real {s.1}) ≠ 0)) ∧
    (∀ m : S → ℝ, IsProbabilisticMass S m →
      ∃ μ : Measure (HilbertStateSpace e),
        IsUnitalMeasure e μ ∧
        IsProbabilisticMass S (fun s : S ↦ μ.real {s.1}) ∧
        ∀ s : S, m s ≤ μ.real {s.1}) ∧
    (∀ μ : Measure (HilbertStateSpace e), IsUnitalMeasure e μ →
      IsProbabilisticMass S (fun s : S ↦ μ.real {s.1})) := by
  refine ⟨⟨?_, ?_⟩, fun _ hm ↦ exists_unitalMeasure_of_isProbabilisticMass hm,
    fun _ hμ ↦ isProbabilisticMass_measureReal hμ⟩
  · rintro ⟨m, hm, hne⟩
    obtain ⟨μ, hμ, _, hge⟩ := exists_unitalMeasure_of_isProbabilisticMass hm
    refine ⟨μ, hμ, fun h0 ↦ hne (funext fun s ↦ le_antisymm ?_ (hm.1 s))⟩
    exact (hge s).trans_eq (congrFun h0 s)
  · rintro ⟨μ, hμ, hne⟩
    exact ⟨fun s : S ↦ μ.real {s.1}, isProbabilisticMass_measureReal hμ, hne⟩

end ConcentrationSets

/-! ### 2. Exact and Finite `H`-Measures and Proposition `\label{propEXM1}` (Section 5.4) -/

section ExactAndFiniteMeasures

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H] [CompleteSpace H]

/-- A finite Borel measure `μ` on `X = S(c)` is a *finite `H`-measure* if `im(P) = ι(H)⁻` is
finite-dimensional (equivalently `dim ι(H) < ∞`; Section 5.4, lines 5160–5164). -/
def IsFiniteHMeasure (e : H) [IsHilbertUnit e] (μ : Measure (HilbertStateSpace e))
    [IsFiniteMeasure μ] : Prop :=
  FiniteDimensional ℂ (stateSpaceL2RangeClosure e μ)

theorem isFiniteHMeasure_def (e : H) [IsHilbertUnit e] (μ : Measure (HilbertStateSpace e))
    [IsFiniteMeasure μ] :
    IsFiniteHMeasure e μ = FiniteDimensional ℂ (stateSpaceL2RangeClosure e μ) := rfl

@[simp] theorem isFiniteHMeasure_iff {e : H} [IsHilbertUnit e] {μ : Measure (HilbertStateSpace e)}
    [IsFiniteMeasure μ] :
    IsFiniteHMeasure e μ ↔ FiniteDimensional ℂ (stateSpaceL2RangeClosure e μ) := Iff.rfl

/-- A finite Borel measure `μ` on `X = S(c)` is an *exact `H`-measure* if
`ball im(P)_h^u ⊆ closure (ι '' ball H_h^e)` (Section 5.4, lines 5168–5173). -/
def IsExactHMeasure (e : H) [IsHilbertUnit e] (μ : Measure (HilbertStateSpace e))
    [IsFiniteMeasure μ] : Prop :=
  Metric.closedBall (0 : Lp ℂ 2 μ) 1 ∩ (stateSpaceL2RangeHermPerpUnit e μ : Set (Lp ℂ 2 μ)) ⊆
    closure (stateSpaceToL2 e μ '' closedUnitBallHermPerp e)

theorem isExactHMeasure_def (e : H) [IsHilbertUnit e] (μ : Measure (HilbertStateSpace e))
    [IsFiniteMeasure μ] :
    IsExactHMeasure e μ =
      (Metric.closedBall (0 : Lp ℂ 2 μ) 1 ∩ (stateSpaceL2RangeHermPerpUnit e μ : Set (Lp ℂ 2 μ)) ⊆
        closure (stateSpaceToL2 e μ '' closedUnitBallHermPerp e)) := rfl

@[simp] theorem isExactHMeasure_iff {e : H} [IsHilbertUnit e] {μ : Measure (HilbertStateSpace e)}
    [IsFiniteMeasure μ] :
    IsExactHMeasure e μ ↔
      Metric.closedBall (0 : Lp ℂ 2 μ) 1 ∩ (stateSpaceL2RangeHermPerpUnit e μ : Set (Lp ℂ 2 μ)) ⊆
        closure (stateSpaceToL2 e μ '' closedUnitBallHermPerp e) := Iff.rfl

section ExactFiniteAPI

variable {e : H} [IsHilbertUnit e]

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (F : Finset ι)
    (m : ι → Measure α) (A : Set α) : (∑ i ∈ F, m i) A = ∑ i ∈ F, m i A := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, add_apply, ih]

/-- Equivalence `IsFiniteHMeasure e μ ↔ FiniteDimensional ℂ (range ι)` (lines 5160–5161). -/
theorem isFiniteHMeasure_iff_finiteDimensional_range {μ : Measure (HilbertStateSpace e)}
    [IsFiniteMeasure μ] :
    IsFiniteHMeasure e μ ↔
      FiniteDimensional ℂ (LinearMap.range (stateSpaceToL2 e μ).toLinearMap) := by
  constructor
  · intro hfin
    have : FiniteDimensional ℂ (stateSpaceL2RangeClosure e μ) := isFiniteHMeasure_iff.mp hfin
    have hle : LinearMap.range (stateSpaceToL2 e μ).toLinearMap ≤ stateSpaceL2RangeClosure e μ := by
      rw [stateSpaceL2RangeClosure_def]; exact Submodule.le_topologicalClosure _
    exact FiniteDimensional.of_injective (Submodule.inclusion hle)
      (Submodule.inclusion_injective hle)
  · intro hfin
    have hcl : IsClosed (LinearMap.range (stateSpaceToL2 e μ).toLinearMap : Set (Lp ℂ 2 μ)) :=
      Submodule.isClosed_of_finiteDimensional _
    have heq : stateSpaceL2RangeClosure e μ = LinearMap.range (stateSpaceToL2 e μ).toLinearMap := by
      rw [stateSpaceL2RangeClosure_def]; exact SetLike.coe_injective hcl.closure_eq
    rwa [isFiniteHMeasure_iff, heq]

/-- For a finite `H`-measure, `ι(H)` is already closed: `im(P) = ι(H)` (lines 5195–5196). -/
theorem IsFiniteHMeasure.rangeClosure_eq_range {μ : Measure (HilbertStateSpace e)}
    [IsFiniteMeasure μ] (hfin : IsFiniteHMeasure e μ) :
    stateSpaceL2RangeClosure e μ = LinearMap.range (stateSpaceToL2 e μ).toLinearMap := by
  have : FiniteDimensional ℂ (LinearMap.range (stateSpaceToL2 e μ).toLinearMap) :=
    isFiniteHMeasure_iff_finiteDimensional_range.mp hfin
  rw [stateSpaceL2RangeClosure_def]
  exact SetLike.coe_injective (Submodule.isClosed_of_finiteDimensional _).closure_eq

/-- Orthogonal-complement characterization of finite `H`-measures:
`IsFiniteHMeasure e μ ↔ ι(H)^u = im(P)^u ∧ FiniteDimensional ℂ (im(P)^u)` (lines 5161–5164). -/
theorem isFiniteHMeasure_iff_perpUnit {μ : Measure (HilbertStateSpace e)} [IsProbabilityMeasure μ] :
    IsFiniteHMeasure e μ ↔
      (LinearMap.range (stateSpaceToL2 e μ).toLinearMap ⊓ hilbertPerp (l2Unit μ) =
          stateSpaceL2RangePerpUnit e μ ∧
        FiniteDimensional ℂ (stateSpaceL2RangePerpUnit e μ)) := by
  constructor
  · intro hfin
    have : FiniteDimensional ℂ (stateSpaceL2RangeClosure e μ) := isFiniteHMeasure_iff.mp hfin
    have heq : LinearMap.range (stateSpaceToL2 e μ).toLinearMap ⊓ hilbertPerp (l2Unit μ) =
        stateSpaceL2RangePerpUnit e μ := by
      ext η
      rw [Submodule.mem_inf, mem_hilbertPerp_iff, mem_stateSpaceL2RangePerpUnit_iff,
        hfin.rangeClosure_eq_range]
    have hle : stateSpaceL2RangePerpUnit e μ ≤ stateSpaceL2RangeClosure e μ := fun _ h ↦
      (mem_stateSpaceL2RangePerpUnit_iff.mp h).1
    exact ⟨heq, FiniteDimensional.of_injective (Submodule.inclusion hle)
      (Submodule.inclusion_injective hle)⟩
  · rintro ⟨_, hfin_u⟩
    let φ : stateSpaceL2RangePerpUnit e μ × ℂ →ₗ[ℂ] stateSpaceL2RangeClosure e μ :=
      { toFun p := ⟨(p.1 : Lp ℂ 2 μ) + p.2 • l2Unit μ,
          Submodule.add_mem _ (mem_stateSpaceL2RangePerpUnit_iff.mp p.1.2).1
            (Submodule.smul_mem _ p.2 l2Unit_mem_rangeClosure)⟩
        map_add' p q := Subtype.ext (by simp [add_smul]; abel)
        map_smul' c p := Subtype.ext (by simp [smul_add, smul_smul]) }
    have hsurj : Function.Surjective φ := fun ⟨θ, hθ⟩ ↦ by
      let θ₀ : Lp ℂ 2 μ := projPerp (l2Unit μ) θ
      have hθ₀ : θ₀ ∈ stateSpaceL2RangePerpUnit e μ := by
        rw [mem_stateSpaceL2RangePerpUnit_iff]
        refine ⟨?_, inner_projPerp_eq_zero norm_l2Unit_of_prob θ⟩
        dsimp only [θ₀]; rw [projPerp_apply]
        exact Submodule.sub_mem _ hθ (Submodule.smul_mem _ _ l2Unit_mem_rangeClosure)
      refine ⟨(⟨θ₀, hθ₀⟩, ⟪l2Unit μ, θ⟫_ℂ), Subtype.ext ?_⟩
      simp [φ, θ₀, projPerp_apply]
    exact Module.Finite.of_surjective φ hsurj

/-- Every finite-support atomic measure `μ = ∑_{i ∈ F} c_i δ_{t_i}` has finite-dimensional `L²`
space and is therefore a finite `H`-measure (lines 5164–5165). -/
theorem isFiniteHMeasure_of_finset_sum_dirac {ι : Type*} (F : Finset ι) (c : ι → ℝ)
    (t : ι → HilbertStateSpace e) :
    let μ : Measure (HilbertStateSpace e) :=
      ∑ i ∈ F, ENNReal.ofReal (c i) • Measure.dirac (t i)
    have : IsFiniteMeasure μ := ⟨by
      change (∑ i ∈ F, ENNReal.ofReal (c i) • Measure.dirac (t i)) Set.univ < ∞
      rw [finset_sum_measure_apply]
      exact ENNReal.sum_lt_top.mpr fun i _ ↦ by
        simp [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _)]⟩
    FiniteDimensional ℂ (Lp ℂ 2 μ) ∧ IsFiniteHMeasure e μ := by
  classical
  intro μ
  have hfin_μ : IsFiniteMeasure μ := ⟨by
    change (∑ i ∈ F, ENNReal.ofReal (c i) • Measure.dirac (t i)) Set.univ < ∞
    rw [finset_sum_measure_apply]
    exact ENNReal.sum_lt_top.mpr fun i _ ↦ by
      simp [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _)]⟩
  let S : Finset (HilbertStateSpace e) := F.image t
  let evalMap : Lp ℂ 2 μ →ₗ[ℂ] (S → ℂ) :=
    { toFun η x := ∫ y in ({x.1} : Set (HilbertStateSpace e)), (η : HilbertStateSpace e → ℂ) y ∂μ
      map_add' η₁ η₂ := funext fun x ↦ by
        have hint (η : Lp ℂ 2 μ) : IntegrableOn (η : HilbertStateSpace e → ℂ) {x.1} μ :=
          ((L1.integrable_coeFn (lpTwoToLpOne μ η)).congr (coeFn_lpTwoToLpOne μ η)).integrableOn
        simpa only [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add η₁ η₂)), Pi.add_def] using
          integral_add (hint η₁) (hint η₂)
      map_smul' a η := funext fun x ↦ by
        rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul a η))]
        simp_rw [Pi.smul_def, smul_eq_mul]
        exact integral_smul a _ }
  have hinj : Function.Injective evalMap := (injective_iff_map_eq_zero evalMap).mpr fun η hη ↦ by
    have hzero_S : ∀ x ∈ S, μ {x} ≠ 0 → (η : HilbertStateSpace e → ℂ) x = 0 := fun x hx hμx ↦ by
      have h0 := congrFun hη ⟨x, hx⟩
      have hconst : ∫ y in ({x} : Set (HilbertStateSpace e)), (η : HilbertStateSpace e → ℂ) y ∂μ =
          ∫ _ in ({x} : Set (HilbertStateSpace e)), (η : HilbertStateSpace e → ℂ) x ∂μ :=
        setIntegral_congr_fun isClosed_singleton.measurableSet fun _ hy ↦
          by rw [Set.mem_singleton_iff.mp hy]
      rw [show evalMap η ⟨x, hx⟩ = ∫ y in ({x} : Set _), (η : _ → ℂ) y ∂μ from rfl,
        hconst, setIntegral_const, Complex.real_smul] at h0
      exact (mul_eq_zero.mp h0).resolve_left
        (Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos hμx (measure_ne_top μ {x})).ne')
    have hnull_compl : μ (S : Set (HilbertStateSpace e))ᶜ = 0 := by
      change (∑ i ∈ F, ENNReal.ofReal (c i) • Measure.dirac (t i)) (S : Set _)ᶜ = 0
      rw [finset_sum_measure_apply]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hti : t i ∉ (S : Set (HilbertStateSpace e))ᶜ := fun h ↦
        h (Finset.mem_coe.mpr (Finset.mem_image_of_mem t hi))
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' (t i) S.measurableSet.compl,
        Set.indicator_of_notMem hti, mul_zero]
    have hnull_zero : μ {x ∈ (S : Set (HilbertStateSpace e)) | μ {x} = 0} = 0 := by
      have hsub : {x ∈ (S : Set (HilbertStateSpace e)) | μ {x} = 0} ⊆
          ⋃ x ∈ S.filter (fun x ↦ μ {x} = 0), ({x} : Set (HilbertStateSpace e)) := fun x hx ↦
        Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hx.1, hx.2⟩) rfl
      exact le_antisymm ((measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans_eq
        (Finset.sum_eq_zero fun _ hx ↦ (Finset.mem_filter.mp hx).2))) bot_le
    refine Lp.ext ?_
    filter_upwards [compl_mem_ae_iff.mpr hnull_compl, compl_mem_ae_iff.mpr hnull_zero,
      Lp.coeFn_zero ℂ 2 μ] with x hxS hxpos hz
    rw [hz, Pi.zero_apply]
    exact hzero_S x (not_not.mp hxS) fun h0 ↦ hxpos ⟨Finset.mem_coe.mpr (not_not.mp hxS), h0⟩
  have hfin_Lp : FiniteDimensional ℂ (Lp ℂ 2 μ) := FiniteDimensional.of_injective evalMap hinj
  exact ⟨hfin_Lp, isFiniteHMeasure_iff.mpr
    (FiniteDimensional.of_injective (stateSpaceL2RangeClosure e μ).subtype Subtype.val_injective)⟩

/-- Under `μ ∈ U(X)`, exactness is equivalent to the equality
`closure (ι '' ball H_h^e) = ball im(P)_h^u` (lines 5166–5173). -/
theorem isExactHMeasure_iff_eq {μ : Measure (HilbertStateSpace e)} (hμ : IsUnitalMeasure e μ) :
    let _prob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
    IsExactHMeasure e μ ↔
      closure (stateSpaceToL2 e μ '' closedUnitBallHermPerp e) =
        Metric.closedBall (0 : Lp ℂ 2 μ) 1 ∩
          (stateSpaceL2RangeHermPerpUnit e μ : Set (Lp ℂ 2 μ)) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  exact ⟨fun hex ↦ subset_antisymm
    ((Metric.isClosed_closedBall.inter
      isClosed_stateSpaceL2RangeHermPerpUnit).closure_subset_iff.mpr
      (lemUTM11 hμ).2.2.2.2.2.2.1) hex, fun heq ↦ heq.symm.subset⟩

/-- Helper: `ι^*` maps `im(P)_h^u` into `H_h^e` as a contraction (`‖ι^*(η₀)‖ ≤ ‖η₀‖`). -/
theorem adjoint_stateSpaceToL2_mem_hilbertHermPerp_and_norm_le {μ : Measure (HilbertStateSpace e)}
    (hμ : IsUnitalMeasure e μ) {η₀ : Lp ℂ 2 μ} (hη₀_st : star η₀ = η₀)
    (hη₀_perp : let _prob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
      ⟪l2Unit μ, η₀⟫_ℂ = 0) :
    let _prob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
    (stateSpaceToL2 e μ).adjoint η₀ ∈ hilbertHermPerp e ∧
      ‖(stateSpaceToL2 e μ).adjoint η₀‖ ≤ ‖η₀‖ := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : μ.Regular := hμ.regular
  have hmem : (stateSpaceToL2 e μ).adjoint η₀ ∈ hilbertHermPerp e :=
    mem_hilbertHermPerp_iff.mpr ⟨by rw [← adjoint_stateSpaceToL2_star, hη₀_st],
      by rw [ContinuousLinearMap.adjoint_inner_right, stateSpaceToL2_unit, hη₀_perp]⟩
  refine ⟨hmem, ?_⟩
  set z : H := (stateSpaceToL2 e μ).adjoint η₀
  by_cases hz : z = 0
  · rw [hz, norm_zero]; exact norm_nonneg _
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hsq : ‖z‖ ^ 2 ≤ ‖z‖ * ‖η₀‖ := calc
      ‖z‖ ^ 2 = ‖⟪z, z⟫_ℂ‖ := by rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; simp
      _ = ‖⟪stateSpaceToL2 e μ z, η₀⟫_ℂ‖ := by
          dsimp only [z]; rw [ContinuousLinearMap.adjoint_inner_right]
      _ ≤ ‖stateSpaceToL2 e μ z‖ * ‖η₀‖ := norm_inner_le_norm _ _
      _ ≤ ‖z‖ * ‖η₀‖ := mul_le_mul_of_nonneg_right
          (norm_stateSpaceToL2_le_of_mem_hilbertPerp μ (mem_hilbertPerp_iff.mpr hmem.2))
          (norm_nonneg _)
    nlinarith

/-- **Proposition `\label{propEXM1}`** (Section 5.4, lines 5175–5249): every exact `H`-measure `μ`
on `X = S(c)` is automatically a finite `H`-measure, and satisfies:
1. `ball im(P)_h = closure (ι '' ball H_h)`;
2. `im(P) ∩ L²(X, μ)_+ = closure (ι '' c)`;
3. `‖ι^*(η₀)‖ = ‖η₀‖₂` for every `η₀ ∈ im(P)_h^u`;
4. `‖s₀‖ = ‖s₀'‖₂` for every `μ`-mass `s = s₀ + e` in `X`. -/
theorem propEXM1 {μ : Measure (HilbertStateSpace e)} (hμ : IsUnitalMeasure e μ)
    (hex : let _prob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure; IsExactHMeasure e μ) :
    let _prob : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
    IsFiniteHMeasure e μ ∧
    (Metric.closedBall (0 : Lp ℂ 2 μ) 1 ∩
        {θ : Lp ℂ 2 μ | θ ∈ stateSpaceL2RangeClosure e μ ∧ star θ = θ} =
      closure (stateSpaceToL2 e μ '' {ζ : H | star ζ = ζ ∧ ‖ζ‖ ≤ 1})) ∧
    ((stateSpaceL2RangeClosure e μ : Set (Lp ℂ 2 μ)) ∩ l2UnitalCone μ =
      closure (stateSpaceToL2 e μ '' hilbertCone e)) ∧
    (∀ η₀ ∈ stateSpaceL2RangeHermPerpUnit e μ,
      ‖(stateSpaceToL2 e μ).adjoint η₀‖ = ‖η₀‖) ∧
    (∀ s : HilbertStateSpace e, IsMass μ s → ‖s.perpPart‖ = ‖massProjPerpL2 e μ s‖) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : μ.Regular := hμ.regular
  have hpr_mem : ∀ {x : Lp ℂ 2 μ}, x ∈ stateSpaceL2RangeClosure e μ → star x = x →
      projPerp (l2Unit μ) x ∈ stateSpaceL2RangeHermPerpUnit e μ := fun hx_cl hx_st ↦
    ⟨by rw [projPerp_apply]
        exact Submodule.sub_mem _ hx_cl (Submodule.smul_mem _ _ l2Unit_mem_rangeClosure),
      (projPerp_mem_hilbertHermPerp (star_l2Unit μ) norm_l2Unit_of_prob hx_st).1,
      inner_projPerp_eq_zero norm_l2Unit_of_prob _⟩
  -- Part 1: exact ⇒ finite (compactness of ι from lemUTM11 + Riesz's lemma).
  have hfin : IsFiniteHMeasure e μ := by
    obtain ⟨_, bH, -⟩ := exists_hilbertBasis ℂ H
    have hcomp := (stateSpaceToL2 e μ).isCompactOperator_of_hilbertSchmidtEnergy_ne_top
      ((lemUTM11 hμ).1.hilbertSchmidtEnergy_ne_top bH)
    have hK_ball := (isCompactOperator_iff_isCompact_closure_image_ball
      (stateSpaceToL2 e μ).toLinearMap zero_lt_two).mp hcomp
    have hsub_ball : closedUnitBallHermPerp e ⊆ Metric.ball (0 : H) 2 := fun ζ hζ ↦ by
      rw [Metric.mem_ball, dist_zero_right]; linarith [(mem_closedUnitBallHermPerp_iff.mp hζ).2.2]
    have hK_unit := (hK_ball.of_isClosed_subset isClosed_closure
      (closure_mono (Set.image_mono hsub_ball))).of_isClosed_subset
      (Metric.isClosed_closedBall.inter isClosed_stateSpaceL2RangeHermPerpUnit) hex
    have hemb :=
      (isClosed_stateSpaceL2RangeHermPerpUnit (e := e) (μ := μ)).isClosedEmbedding_subtypeVal
    have hK_sub : IsCompact (Metric.closedBall (0 : stateSpaceL2RangeHermPerpUnit e μ) 1) := by
      have hpre : (Subtype.val : stateSpaceL2RangeHermPerpUnit e μ → Lp ℂ 2 μ) ⁻¹'
          (Metric.closedBall (0 : Lp ℂ 2 μ) 1 ∩
            (stateSpaceL2RangeHermPerpUnit e μ : Set (Lp ℂ 2 μ))) =
          Metric.closedBall (0 : stateSpaceL2RangeHermPerpUnit e μ) 1 := by
        ext x; simp [Metric.mem_closedBall, dist_zero_right]
      rw [← hpre]; exact hemb.isCompact_preimage hK_unit
    have hfinR_perp : FiniteDimensional ℝ (stateSpaceL2RangeHermPerpUnit e μ) :=
      FiniteDimensional.of_isCompact_closedBall₀ (𝕜 := ℝ) zero_lt_one hK_sub
    let ψ : (stateSpaceL2RangeHermPerpUnit e μ × ℝ) × (stateSpaceL2RangeHermPerpUnit e μ × ℝ) →ₗ[ℝ]
        stateSpaceL2RangeClosure e μ :=
      { toFun p :=
          ⟨((p.1.1 : Lp ℂ 2 μ) + (p.1.2 : ℂ) • l2Unit μ) +
              Complex.I • ((p.2.1 : Lp ℂ 2 μ) + (p.2.2 : ℂ) • l2Unit μ),
            Submodule.add_mem _ (Submodule.add_mem _ p.1.1.2.1
              (Submodule.smul_mem _ _ l2Unit_mem_rangeClosure))
              (Submodule.smul_mem _ Complex.I (Submodule.add_mem _ p.2.1.2.1
                (Submodule.smul_mem _ _ l2Unit_mem_rangeClosure)))⟩
        map_add' p q := Subtype.ext (by simp [Complex.ofReal_add, add_smul, smul_add]; abel)
        map_smul' r p := Subtype.ext (by
          change (r • (p.1.1 : Lp ℂ 2 μ) + ((r * p.1.2 : ℝ) : ℂ) • l2Unit μ) +
              Complex.I • (r • (p.2.1 : Lp ℂ 2 μ) + ((r * p.2.2 : ℝ) : ℂ) • l2Unit μ) =
            r • ((p.1.1 : Lp ℂ 2 μ) + (p.1.2 : ℂ) • l2Unit μ +
              Complex.I • ((p.2.1 : Lp ℂ 2 μ) + (p.2.2 : ℂ) • l2Unit μ))
          have hr_eq (c : ℝ) : ((r * c : ℝ) : ℂ) • l2Unit μ = r • ((c : ℂ) • l2Unit μ) := by
            rw [Complex.ofReal_mul, mul_smul]; rfl
          rw [hr_eq p.1.2, hr_eq p.2.2]
          simp only [smul_add, smul_comm Complex.I r]) }
    have hsurj : Function.Surjective ψ := fun ⟨θ, hθ⟩ ↦ by
      have hre_cl : realPart θ ∈ stateSpaceL2RangeClosure e μ := by
        rw [realPart_apply]
        exact Submodule.smul_mem _ _ (Submodule.add_mem _ hθ (star_mem_stateSpaceL2RangeClosure hθ))
      have him_cl : imaginaryPart θ ∈ stateSpaceL2RangeClosure e μ := by
        rw [imaginaryPart_apply]
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
          (Submodule.sub_mem _ hθ (star_mem_stateSpaceL2RangeClosure hθ)))
      have hre_st := mem_hermitianSubspace_iff.mp (realPart_mem_hermitianSubspace θ)
      have him_st := mem_hermitianSubspace_iff.mp (imaginaryPart_mem_hermitianSubspace θ)
      refine ⟨((⟨projPerp (l2Unit μ) (realPart θ), hpr_mem hre_cl hre_st⟩,
          (⟪l2Unit μ, realPart θ⟫_ℂ).re),
        (⟨projPerp (l2Unit μ) (imaginaryPart θ), hpr_mem him_cl him_st⟩,
          (⟪l2Unit μ, imaginaryPart θ⟫_ℂ).re)), Subtype.ext ?_⟩
      change (projPerp (l2Unit μ) (realPart θ) + ((⟪l2Unit μ, realPart θ⟫_ℂ).re : ℂ) • l2Unit μ) +
        Complex.I • (projPerp (l2Unit μ) (imaginaryPart θ) +
          ((⟪l2Unit μ, imaginaryPart θ⟫_ℂ).re : ℂ) • l2Unit μ) = θ
      rw [inner_eq_re_of_hermitian hre_st (star_l2Unit μ),
        inner_eq_re_of_hermitian him_st (star_l2Unit μ)]
      simp only [projPerp_apply, sub_add_cancel, realPart_add_I_smul_imaginaryPart]
    have : FiniteDimensional ℝ (stateSpaceL2RangeClosure e μ) := Module.Finite.of_surjective ψ hsurj
    exact Module.Finite.of_restrictScalars_finite ℝ ℂ (stateSpaceL2RangeClosure e μ)
  -- Part 2: ball im(P)_h = closure (ι '' ball H_h).
  have hball_h : Metric.closedBall (0 : Lp ℂ 2 μ) 1 ∩
      {θ : Lp ℂ 2 μ | θ ∈ stateSpaceL2RangeClosure e μ ∧ star θ = θ} =
      closure (stateSpaceToL2 e μ '' {ζ : H | star ζ = ζ ∧ ‖ζ‖ ≤ 1}) := by
    refine subset_antisymm ?_ ?_
    · rintro θ ⟨hθ_le, hθ_cl, hθ_st⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hθ_le
      let θ₀ : Lp ℂ 2 μ := projPerp (l2Unit μ) θ; let r : ℝ := (⟪l2Unit μ, θ⟫_ℂ).re
      have hθ₀_mem : θ₀ ∈ stateSpaceL2RangeHermPerpUnit e μ := hpr_mem hθ_cl hθ_st
      have hr_eq : (r : ℂ) = ⟪l2Unit μ, θ⟫_ℂ := inner_eq_re_of_hermitian hθ_st (star_l2Unit μ)
      have hθ_split : θ = θ₀ + (r : ℂ) • l2Unit μ := by
        dsimp only [θ₀]; rw [hr_eq]; simp [projPerp_apply]
      have hpyth : ‖θ₀‖ ^ 2 + r ^ 2 = ‖θ‖ ^ 2 := by
        have h1 := norm_sq_eq_projPerp_sq_add_inner_sq norm_l2Unit_of_prob θ
        have h2 : ‖⟪l2Unit μ, θ⟫_ℂ‖ ^ 2 = r ^ 2 := by
          rw [← hr_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        linarith
      have hsq1 : ‖θ₀‖ ^ 2 + r ^ 2 ≤ 1 := by nlinarith [norm_nonneg θ]
      by_cases h1r : 1 - r ^ 2 = 0
      · have hθ₀0 : θ₀ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖θ₀‖]))
        refine subset_closure ⟨(r : ℂ) • e, ⟨by rw [star_smul, Complex.star_def,
            Complex.conj_ofReal, isHilbertUnit_star e], ?_⟩, ?_⟩
        · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, isHilbertUnit_norm e, mul_one]
          exact (sq_le_sq₀ (abs_nonneg r) zero_le_one).mp (by rw [sq_abs]; linarith)
        · rw [map_smul, stateSpaceToL2_unit, hθ_split, hθ₀0, zero_add]
      · have h1r_pos : 0 < 1 - r ^ 2 := lt_of_le_of_ne (by linarith [sq_nonneg ‖θ₀‖]) (Ne.symm h1r)
        let c : ℝ := Real.sqrt (1 - r ^ 2)
        have hc_pos : 0 < c := Real.sqrt_pos.mpr h1r_pos
        have hc_sq : c ^ 2 = 1 - r ^ 2 := Real.sq_sqrt h1r_pos.le
        have hscaled :
            (c⁻¹ : ℝ) • θ₀ ∈ closure (stateSpaceToL2 e μ '' closedUnitBallHermPerp e) := by
          refine hex ⟨?_, (stateSpaceL2RangeHermPerpUnit e μ).smul_mem c⁻¹ hθ₀_mem⟩
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), inv_mul_le_iff₀ hc_pos, mul_one]
          exact (sq_le_sq₀ (norm_nonneg _) hc_pos.le).mp (by linarith)
        let g : Lp ℂ 2 μ → Lp ℂ 2 μ := fun x ↦ (c : ℂ) • x + (r : ℂ) • l2Unit μ
        have hg_img : g '' (stateSpaceToL2 e μ '' closedUnitBallHermPerp e) ⊆
            stateSpaceToL2 e μ '' {ζ : H | star ζ = ζ ∧ ‖ζ‖ ≤ 1} := by
          rintro _ ⟨_, ⟨ζ₀, hζ₀, rfl⟩, rfl⟩
          refine ⟨(c : ℂ) • ζ₀ + (r : ℂ) • e, ⟨?_, ?_⟩, ?_⟩
          · rw [star_add, star_smul, star_smul, Complex.star_def, Complex.conj_ofReal,
              Complex.conj_ofReal, hζ₀.1, isHilbertUnit_star e]
          · refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
            have horth : ⟪(c : ℂ) • ζ₀, (r : ℂ) • e⟫_ℂ = 0 := by
              rw [inner_smul_left, inner_smul_right, ← inner_conj_symm ζ₀ e, hζ₀.2.1]; simp
            rw [@norm_add_sq ℂ, RCLike.re_to_complex, horth, Complex.zero_re, mul_zero, add_zero,
              norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg hc_pos.le, Real.norm_eq_abs, isHilbertUnit_norm e, mul_one,
              mul_pow, sq_abs, hc_sq, one_pow]
            have hζ₀_sq : ‖ζ₀‖ ^ 2 ≤ 1 := by nlinarith [hζ₀.2.2, norm_nonneg ζ₀]
            nlinarith [mul_le_mul_of_nonneg_left hζ₀_sq h1r_pos.le]
          · dsimp only [g]; rw [map_add, map_smul, map_smul, stateSpaceToL2_unit]
        have hθ_eq : g ((c⁻¹ : ℝ) • θ₀) = θ := by
          dsimp only [g]
          rw [← algebraMap_smul ℂ c⁻¹ θ₀, Complex.coe_algebraMap, smul_smul, ← Complex.ofReal_mul,
            mul_inv_cancel₀ hc_pos.ne', Complex.ofReal_one, one_smul, ← hθ_split]
        rw [← hθ_eq]
        exact (isClosed_closure.closure_subset_iff.mpr (hg_img.trans subset_closure))
          (image_closure_subset_closure_image (by fun_prop) (Set.mem_image_of_mem g hscaled))
    · refine (Metric.isClosed_closedBall.inter ((Submodule.isClosed_topologicalClosure _).inter
        (isClosed_eq isometry_hilbertStar.continuous continuous_id))).closure_subset_iff.mpr ?_
      rintro _ ⟨ζ, ⟨hζ_st, hζ_le⟩, rfl⟩
      refine ⟨?_, stateSpaceToL2_mem_rangeClosure ζ, by
        change star (stateSpaceToL2 e μ ζ) = stateSpaceToL2 e μ ζ
        rw [← stateSpaceToL2_star, hζ_st]⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      let ζ₀ : H := projPerp e ζ; let r : ℝ := (⟪e, ζ⟫_ℂ).re
      have hr_eq : (r : ℂ) = ⟪e, ζ⟫_ℂ := inner_eq_re_of_hermitian hζ_st (isHilbertUnit_star e)
      have hζ_split : ζ = ζ₀ + (r : ℂ) • e := by
        dsimp only [ζ₀]; rw [hr_eq]; simp [projPerp_apply]
      have hιζ₀_perp : ⟪stateSpaceToL2 e μ ζ₀, (r : ℂ) • l2Unit μ⟫_ℂ = 0 := by
        have hmem := stateSpaceToL2_mem_rangePerpUnit_of_mem_hilbertPerp hμ
          (mem_hilbertPerp_iff.mpr (inner_projPerp_eq_zero (isHilbertUnit_norm e) ζ))
        rw [inner_smul_right, ← inner_conj_symm _ (l2Unit μ),
          (mem_stateSpaceL2RangePerpUnit_iff.mp hmem).2, map_zero, mul_zero]
      have hpyth_H : ‖ζ₀‖ ^ 2 + r ^ 2 = ‖ζ‖ ^ 2 := by
        have h1 := norm_sq_eq_projPerp_sq_add_inner_sq (isHilbertUnit_norm e) ζ
        have h2 : ‖⟪e, ζ⟫_ℂ‖ ^ 2 = r ^ 2 := by
          rw [← hr_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        linarith
      refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [show stateSpaceToL2 e μ ζ = stateSpaceToL2 e μ ζ₀ + (r : ℂ) • l2Unit μ by
          conv_lhs => rw [hζ_split, map_add, map_smul, stateSpaceToL2_unit],
        @norm_add_sq ℂ, RCLike.re_to_complex, hιζ₀_perp, Complex.zero_re, mul_zero, add_zero,
        norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_l2Unit_of_prob, mul_one, sq_abs]
      have hcontr : ‖stateSpaceToL2 e μ ζ₀‖ ^ 2 ≤ ‖ζ₀‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_stateSpaceToL2_le_of_mem_hilbertPerp μ
          (mem_hilbertPerp_iff.mpr (inner_projPerp_eq_zero (isHilbertUnit_norm e) ζ))) 2
      nlinarith [norm_nonneg ζ]
  -- Part 3: im(P) ∩ L²(X, μ)_+ = closure (ι '' c).
  have hcone_eq : (stateSpaceL2RangeClosure e μ : Set (Lp ℂ 2 μ)) ∩ l2UnitalCone μ =
      closure (stateSpaceToL2 e μ '' hilbertCone e) := by
    refine subset_antisymm ?_ (((Submodule.isClosed_topologicalClosure _).inter
      (isClosed_hilbertCone (l2Unit μ))).closure_subset_iff.mpr fun _ ⟨ζ, hζ, h⟩ ↦
        h ▸ ⟨stateSpaceToL2_mem_rangeClosure ζ, (lemUTM2 hμ).2.2.2.2.2.1 ⟨ζ, hζ, rfl⟩⟩)
    rintro θ ⟨hθ_cl, hθ_cone⟩
    rw [l2UnitalCone_def, mem_hilbertCone_iff_projPerp (star_l2Unit μ) norm_l2Unit_of_prob]
      at hθ_cone
    let θ₀ : Lp ℂ 2 μ := projPerp (l2Unit μ) θ; let r : ℝ := (⟪l2Unit μ, θ⟫_ℂ).re
    have hθ_split : θ = θ₀ + (r : ℂ) • l2Unit μ := by
      dsimp only [θ₀, r]; rw [inner_eq_re_of_hermitian hθ_cone.1 (star_l2Unit μ)]
      simp [projPerp_apply]
    rcases eq_or_lt_of_le ((norm_nonneg θ₀).trans hθ_cone.2 : 0 ≤ r) with hr0 | hr_pos
    · have hθ₀0 : θ₀ = 0 := norm_le_zero_iff.mp (hθ_cone.2.trans hr0.symm.le)
      refine subset_closure ⟨0, (isUnitalCone_hilbertCone (isHilbertUnit_star e)
        (isHilbertUnit_norm e)).zero_mem, ?_⟩
      rw [map_zero, hθ_split, hθ₀0, ← hr0, Complex.ofReal_zero, zero_smul, add_zero]
    · have hscaled :
          (r⁻¹ : ℝ) • θ₀ ∈ closure (stateSpaceToL2 e μ '' closedUnitBallHermPerp e) := by
        refine hex ⟨?_, (stateSpaceL2RangeHermPerpUnit e μ).smul_mem r⁻¹ (hpr_mem hθ_cl hθ_cone.1)⟩
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_le_iff₀ hr_pos, mul_one]
        exact hθ_cone.2
      let g : Lp ℂ 2 μ → Lp ℂ 2 μ := fun x ↦ (r : ℂ) • x + (r : ℂ) • l2Unit μ
      have hg_img : g '' (stateSpaceToL2 e μ '' closedUnitBallHermPerp e) ⊆
          stateSpaceToL2 e μ '' hilbertCone e := by
        rintro _ ⟨_, ⟨ζ₀, hζ₀, rfl⟩, rfl⟩
        refine ⟨(r : ℂ) • ζ₀ + (r : ℂ) • e, ?_, by
          dsimp only [g]; rw [map_add, map_smul, map_smul, stateSpaceToL2_unit]⟩
        refine add_smul_unit_mem_hilbertCone (isHilbertUnit_star e) (isHilbertUnit_norm e)
          ⟨by rw [star_smul, Complex.star_def, Complex.conj_ofReal, hζ₀.1],
            by rw [inner_smul_right, hζ₀.2.1, mul_zero]⟩ ?_
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        exact (mul_le_mul_of_nonneg_left hζ₀.2.2 hr_pos.le).trans_eq (mul_one _)
      have hθ_eq : g ((r⁻¹ : ℝ) • θ₀) = θ := by
        dsimp only [g]
        rw [← algebraMap_smul ℂ r⁻¹ θ₀, Complex.coe_algebraMap, smul_smul, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hr_pos.ne', Complex.ofReal_one, one_smul, ← hθ_split]
      rw [← hθ_eq]
      exact (isClosed_closure.closure_subset_iff.mpr (hg_img.trans subset_closure))
        (image_closure_subset_closure_image (by fun_prop) (Set.mem_image_of_mem g hscaled))
  -- Part 4: ‖ι^*(η₀)‖ = ‖η₀‖ for every η₀ ∈ im(P)_h^u.
  have hisom : ∀ η₀ ∈ stateSpaceL2RangeHermPerpUnit e μ,
      ‖(stateSpaceToL2 e μ).adjoint η₀‖ = ‖η₀‖ := fun η₀ hη₀ ↦ by
    refine le_antisymm
      (adjoint_stateSpaceToL2_mem_hilbertHermPerp_and_norm_le hμ hη₀.2.1 hη₀.2.2).2 ?_
    by_cases h0 : η₀ = 0
    · rw [h0, norm_zero]; exact norm_nonneg _
    · have hpos : 0 < ‖η₀‖ := norm_pos_iff.mpr h0
      have hunit :
          (‖η₀‖⁻¹ : ℝ) • η₀ ∈ closure (stateSpaceToL2 e μ '' closedUnitBallHermPerp e) := by
        refine hex ⟨?_, (stateSpaceL2RangeHermPerpUnit e μ).smul_mem ‖η₀‖⁻¹ hη₀⟩
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      let C : Set (Lp ℂ 2 μ) := {x | ‖⟪x, η₀⟫_ℂ‖ ≤ ‖(stateSpaceToL2 e μ).adjoint η₀‖}
      have hC_sub : stateSpaceToL2 e μ '' closedUnitBallHermPerp e ⊆ C := by
        rintro _ ⟨ζ₀, hζ₀, rfl⟩
        change ‖⟪stateSpaceToL2 e μ ζ₀, η₀⟫_ℂ‖ ≤ _
        rw [← ContinuousLinearMap.adjoint_inner_right]
        exact (norm_inner_le_norm _ _).trans <|
          (mul_le_mul_of_nonneg_right hζ₀.2.2 (norm_nonneg _)).trans_eq (one_mul _)
      have hmemC : ‖⟪((‖η₀‖⁻¹ : ℝ) : ℂ) • η₀, η₀⟫_ℂ‖ ≤ ‖(stateSpaceToL2 e μ).adjoint η₀‖ := by
        rw [← Complex.coe_algebraMap, algebraMap_smul ℂ]
        exact (isClosed_le (continuous_id.inner continuous_const).norm
          continuous_const).closure_subset_iff.mpr hC_sub hunit
      have hval : ‖⟪((‖η₀‖⁻¹ : ℝ) : ℂ) • η₀, η₀⟫_ℂ‖ = ‖η₀‖ := by
        rw [inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
        simp [sq, hpos.ne']
      exact hval ▸ hmemC
  -- Part 5: ‖s₀‖ = ‖s₀'‖₂ for every μ-mass s ∈ X.
  have hmass : ∀ s : HilbertStateSpace e, IsMass μ s →
      ‖s.perpPart‖ = ‖massProjPerpL2 e μ s‖ := fun s hs ↦ by
    have hadj_s' : toConj ((stateSpaceToL2 e μ).adjoint (massDensityL2 μ s)) = s.toConjHilbert := by
      rw [toConj_adjoint_stateSpaceToL2_of_hermitian (star_massDensityL2 μ s),
        lpTwoToRadon_massDensityL2 μ hs, stateSpaceRepDual_diracRadon]
    rcases remUTM1 hμ (star_massDensityL2 μ s) hadj_s' with ⟨hs₀'_mem, _, _, hadj_s₀'⟩
    rw [← massProjPerpL2_def] at hs₀'_mem hadj_s₀'
    rw [← hadj_s₀', hisom _ hs₀'_mem]
  exact ⟨hfin, hball_h, hcone_eq, hisom, hmass⟩

end ExactFiniteAPI
end ExactAndFiniteMeasures

/-! ### 3. The Two-Point Symmetric Measure `μ_s = 2⁻¹ δ_s + 2⁻¹ δ_{s-}` (lines 5251–5303) -/

section TwoPointExample

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [StarAddMonoid H] [StarModule ℂ H] [IsHilbertStarSpace H] [CompleteSpace H]

/-- The symmetric two-point measure `μ_s = 2⁻¹ δ_s + 2⁻¹ δ_{s-}` on `X = S(c)` (line 5253). -/
def twoPointSymmMeasure {e : H} [IsHilbertUnit e] (s : HilbertStateSpace e) :
    Measure (HilbertStateSpace e) :=
  ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac s +
    ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac s.symmOpp

omit [CompleteSpace H] in
theorem twoPointSymmMeasure_def {e : H} [IsHilbertUnit e] (s : HilbertStateSpace e) :
    twoPointSymmMeasure s =
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac s +
        ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac s.symmOpp := rfl

/-- Unit vector `e_s = (1/√2, 1/√2) ∈ ℂ²` in the model space `ℓ₂(2)` (line 5265). -/
def fin2UnitVec : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![((Real.sqrt 2)⁻¹ : ℂ), ((Real.sqrt 2)⁻¹ : ℂ)]

/-- Orthogonal Hermitian unit vector `f_s = (1/√2, -1/√2) ∈ ℂ²` in `ℓ₂(2)` (line 5266). -/
def fin2PerpVec : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![((Real.sqrt 2)⁻¹ : ℂ), -((Real.sqrt 2)⁻¹ : ℂ)]

/-- Unital cone `ℓ₂(2)_+ = {λ f_s + r e_s : λ, r ∈ ℝ, |λ| ≤ r}` (lines 5270–5273). -/
def fin2UnitalCone : Set (EuclideanSpace ℂ (Fin 2)) :=
  {v | ∃ lam r : ℝ, |lam| ≤ r ∧ v = (lam : ℂ) • fin2PerpVec + (r : ℂ) • fin2UnitVec}

theorem fin2UnitalCone_def : fin2UnitalCone =
    {v | ∃ lam r : ℝ, |lam| ≤ r ∧ v = (lam : ℂ) • fin2PerpVec + (r : ℂ) • fin2UnitVec} := rfl

@[simp] theorem mem_fin2UnitalCone_iff {v : EuclideanSpace ℂ (Fin 2)} :
    v ∈ fin2UnitalCone ↔
      ∃ lam r : ℝ, |lam| ≤ r ∧ v = (lam : ℂ) • fin2PerpVec + (r : ℂ) • fin2UnitVec := Iff.rfl

private lemma fin2UnitVec_apply0 : fin2UnitVec 0 = ((Real.sqrt 2)⁻¹ : ℂ) := rfl
private lemma fin2UnitVec_apply1 : fin2UnitVec 1 = ((Real.sqrt 2)⁻¹ : ℂ) := rfl
private lemma fin2PerpVec_apply0 : fin2PerpVec 0 = ((Real.sqrt 2)⁻¹ : ℂ) := rfl
private lemma fin2PerpVec_apply1 : fin2PerpVec 1 = -((Real.sqrt 2)⁻¹ : ℂ) := rfl

private lemma norm_fin2PerpVec : ‖fin2PerpVec‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, fin2PerpVec_apply0, fin2PerpVec_apply1,
    norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
    inv_pow, Real.sq_sqrt zero_le_two]
  norm_num

section TwoPointAPI

variable {e : H} [IsHilbertUnit e]

omit [CompleteSpace H] in
private theorem twoPointSymmMeasure_eq_finset_sum (s : HilbertStateSpace e) :
    twoPointSymmMeasure s = ∑ i ∈ (Finset.univ : Finset (Fin 2)),
      ENNReal.ofReal (![1 / 2, 1 / 2] i) • Measure.dirac (![s, s.symmOpp] i) := by
  simp [twoPointSymmMeasure_def, Fin.sum_univ_two]

/-- `μ_s` is a unital regular probability measure on `X` for every `s ∈ X` (lines 5253–5254). -/
theorem isUnitalMeasure_twoPointSymmMeasure (s : HilbertStateSpace e) :
    IsUnitalMeasure e (twoPointSymmMeasure s) := by
  rw [twoPointSymmMeasure_eq_finset_sum]
  exact (isUnitalMeasure_sum_dirac_iff Finset.univ ![1 / 2, 1 / 2]
    (fun i _ ↦ by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_two]; norm_num)
    ![s, s.symmOpp]).mpr (by simp [Fin.sum_univ_two])

instance instIsProbabilityMeasureTwoPointSymmMeasure (s : HilbertStateSpace e) :
    IsProbabilityMeasure (twoPointSymmMeasure s) :=
  (isUnitalMeasure_twoPointSymmMeasure s).isProbabilityMeasure

instance instRegularTwoPointSymmMeasure (s : HilbertStateSpace e) :
    (twoPointSymmMeasure s).Regular :=
  (isUnitalMeasure_twoPointSymmMeasure s).regular

/-- `μ_s` is a finite `H`-measure on `X` (line 5254). -/
theorem isFiniteHMeasure_twoPointSymmMeasure (s : HilbertStateSpace e) :
    IsFiniteHMeasure e (twoPointSymmMeasure s) := by
  simpa [twoPointSymmMeasure_eq_finset_sum] using (isFiniteHMeasure_of_finset_sum_dirac (e := e)
    (Finset.univ : Finset (Fin 2)) ![1 / 2, 1 / 2] ![s, s.symmOpp]).2

omit [CompleteSpace H] in
theorem ne_symmOpp_of_perpPart_ne_zero {s : HilbertStateSpace e} (hs : s.perpPart ≠ 0) :
    s ≠ s.symmOpp := fun heq ↦ hs <| by
  have h1 : s.perpPart = -s.perpPart := by simpa using congrArg HilbertStateSpace.perpPart heq
  exact (smul_eq_zero.mp (by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h1 :
    (2 : ℂ) • s.perpPart = 0)).resolve_left (by norm_num)

omit [CompleteSpace H] in
theorem twoPointSymmMeasure_singleton_left {s : HilbertStateSpace e} (hs : s.perpPart ≠ 0) :
    twoPointSymmMeasure s {s} = ENNReal.ofReal (1 / 2 : ℝ) := by
  simp [twoPointSymmMeasure_def, Measure.dirac_apply' _ isClosed_singleton.measurableSet,
    (ne_symmOpp_of_perpPart_ne_zero hs).symm]

omit [CompleteSpace H] in
theorem twoPointSymmMeasure_singleton_right {s : HilbertStateSpace e} (hs : s.perpPart ≠ 0) :
    twoPointSymmMeasure s {s.symmOpp} = ENNReal.ofReal (1 / 2 : ℝ) := by
  simp [twoPointSymmMeasure_def, Measure.dirac_apply' _ isClosed_singleton.measurableSet,
    ne_symmOpp_of_perpPart_ne_zero hs]

omit [CompleteSpace H] in
theorem twoPointSymmMeasure_real_left {s : HilbertStateSpace e} (hs : s.perpPart ≠ 0) :
    (twoPointSymmMeasure s).real {s} = 1 / 2 := by
  rw [measureReal_def, twoPointSymmMeasure_singleton_left hs, ENNReal.toReal_ofReal (by norm_num)]

omit [CompleteSpace H] in
theorem twoPointSymmMeasure_real_right {s : HilbertStateSpace e} (hs : s.perpPart ≠ 0) :
    (twoPointSymmMeasure s).real {s.symmOpp} = 1 / 2 := by
  rw [measureReal_def, twoPointSymmMeasure_singleton_right hs, ENNReal.toReal_ofReal (by norm_num)]

omit [CompleteSpace H] in
private lemma ae_twoPointSymmMeasure_iff {s : HilbertStateSpace e}
    {P : HilbertStateSpace e → Prop} :
    (∀ᵐ t ∂twoPointSymmMeasure s, P t) ↔ P s ∧ P s.symmOpp := by
  have : MeasurableSingletonClass (HilbertStateSpace e) :=
    ⟨fun _ ↦ isClosed_singleton.measurableSet⟩
  rw [ae_iff, twoPointSymmMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    add_eq_zero, mul_eq_zero, mul_eq_zero, Measure.dirac_apply, Measure.dirac_apply]; simp

omit [CompleteSpace H] in
private lemma integral_twoPointSymmMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (s : HilbertStateSpace e) (f : HilbertStateSpace e → E) :
    ∫ x, f x ∂twoPointSymmMeasure s = (1 / 2 : ℝ) • f s + (1 / 2 : ℝ) • f s.symmOpp := by
  have : MeasurableSingletonClass (HilbertStateSpace e) :=
    ⟨fun _ ↦ isClosed_singleton.measurableSet⟩
  have hdir (a : HilbertStateSpace e) :
      Integrable f (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [twoPointSymmMeasure_def, integral_add_measure (hdir s) (hdir s.symmOpp),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by norm_num)]

omit [CompleteSpace H] in
private lemma twoPoint_setIntegral_singleton {s : HilbertStateSpace e} (hs : s.perpPart ≠ 0)
    (η : Lp ℂ 2 (twoPointSymmMeasure s)) {a : HilbertStateSpace e} (ha : a = s ∨ a = s.symmOpp) :
    ∫ x in ({a} : Set (HilbertStateSpace e)), (η : _ → ℂ) x ∂twoPointSymmMeasure s =
      ((1 / 2 : ℝ) : ℂ) * (η : HilbertStateSpace e → ℂ) a := by
  rw [setIntegral_congr_fun isClosed_singleton.measurableSet
      (fun _ hy ↦ show _ = (η : _ → ℂ) a by rw [Set.mem_singleton_iff.mp hy]),
    setIntegral_const, Complex.real_smul]
  rcases ha with rfl | rfl
  · rw [twoPointSymmMeasure_real_left hs]
  · rw [twoPointSymmMeasure_real_right hs]

private lemma sqrt_two_mul_half :
    (Real.sqrt 2 : ℂ) * ((1 / 2 : ℝ) : ℂ) = ((Real.sqrt 2)⁻¹ : ℂ) := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]; congr 1
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  field_simp [hpos.ne']; rw [Real.sq_sqrt zero_le_two]

private lemma twoPoint_coord_add {s a : HilbertStateSpace e}
    (η₁ η₂ : Lp ℂ 2 (twoPointSymmMeasure s)) :
    (Real.sqrt 2 : ℂ) * ∫ x in ({a} : Set _), (⇑(η₁ + η₂) : _ → ℂ) x ∂twoPointSymmMeasure s =
      ((Real.sqrt 2 : ℂ) * ∫ x in ({a} : Set _), (η₁ : _ → ℂ) x ∂twoPointSymmMeasure s) +
        ((Real.sqrt 2 : ℂ) * ∫ x in ({a} : Set _), (η₂ : _ → ℂ) x ∂twoPointSymmMeasure s) := by
  let μ := twoPointSymmMeasure s
  have hint (η : Lp ℂ 2 μ) : IntegrableOn (η : HilbertStateSpace e → ℂ) {a} μ :=
    ((L1.integrable_coeFn (lpTwoToLpOne μ η)).congr (coeFn_lpTwoToLpOne μ η)).integrableOn
  rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add η₁ η₂)), Pi.add_def,
    integral_add (hint η₁) (hint η₂), mul_add]

omit [CompleteSpace H] in
private lemma twoPoint_coord_smul {s a : HilbertStateSpace e} (c : ℂ)
    (η : Lp ℂ 2 (twoPointSymmMeasure s)) :
    (Real.sqrt 2 : ℂ) * ∫ x in ({a} : Set _), (⇑(c • η) : _ → ℂ) x ∂twoPointSymmMeasure s =
      c * ((Real.sqrt 2 : ℂ) * ∫ x in ({a} : Set _), (η : _ → ℂ) x ∂twoPointSymmMeasure s) := by
  rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c η)), Pi.smul_def,
    integral_smul, smul_eq_mul]; ring

/-- Unitary equivalence `U_s : L²(X, μ_s) ≃ₗᵢ[ℂ] ℂ²`, `U_s η = (η(s)/√2, η(s-)/√2)`
(lines 5254–5264). -/
def twoPointUnitary {s : HilbertStateSpace e} (hs : s.perpPart ≠ 0) :
    Lp ℂ 2 (twoPointSymmMeasure s) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  let μ := twoPointSymmMeasure s
  let coord (a : HilbertStateSpace e) (η : Lp ℂ 2 μ) : ℂ :=
    (Real.sqrt 2 : ℂ) * ∫ x in ({a} : Set (HilbertStateSpace e)), (η : _ → ℂ) x ∂μ
  let ind (a : HilbertStateSpace e) : Lp ℂ 2 μ :=
    indicatorConstLp 2 (s := {a}) isClosed_singleton.measurableSet (measure_ne_top μ {a}) (1 : ℂ)
  { toFun η := WithLp.toLp 2 ![coord s η, coord s.symmOpp η]
    invFun v := ((Real.sqrt 2 : ℂ) * v 0) • ind s + ((Real.sqrt 2 : ℂ) * v 1) • ind s.symmOpp
    map_add' η₁ η₂ := by ext i; fin_cases i <;> exact twoPoint_coord_add η₁ η₂
    map_smul' c η := by ext i; fin_cases i <;> exact twoPoint_coord_smul c η
    left_inv η := by
      have hne := ne_symmOpp_of_perpPart_ne_zero hs
      set a₀ := coord s η; set a₁ := coord s.symmOpp η
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_add (((Real.sqrt 2 : ℂ) * a₀) • ind s)
          (((Real.sqrt 2 : ℂ) * a₁) • ind s.symmOpp),
        Lp.coeFn_smul ((Real.sqrt 2 : ℂ) * a₀) (ind s),
        Lp.coeFn_smul ((Real.sqrt 2 : ℂ) * a₁) (ind s.symmOpp),
        indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := isClosed_singleton.measurableSet)
          (hμs := measure_ne_top μ {s}) (c := (1 : ℂ)),
        indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := isClosed_singleton.measurableSet)
          (hμs := measure_ne_top μ {s.symmOpp}) (c := (1 : ℂ)),
        ae_twoPointSymmMeasure_iff (P := fun x ↦ x = s ∨ x = s.symmOpp).mpr
          ⟨Or.inl rfl, Or.inr rfl⟩] with x hadd hsm1 hsm2 hind1 hind2 hx
      change (⇑(((Real.sqrt 2 : ℂ) * a₀) • ind s +
        ((Real.sqrt 2 : ℂ) * a₁) • ind s.symmOpp)) x = (η : HilbertStateSpace e → ℂ) x
      rw [hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, hind1, hind2]
      have ha₀ : a₀ = (Real.sqrt 2 : ℂ) * ((1 / 2 : ℝ) : ℂ) * (η : _ → ℂ) s := by
        dsimp only [a₀, coord]; rw [twoPoint_setIntegral_singleton hs η (Or.inl rfl), mul_assoc]
      have ha₁ : a₁ = (Real.sqrt 2 : ℂ) * ((1 / 2 : ℝ) : ℂ) * (η : _ → ℂ) s.symmOpp := by
        dsimp only [a₁, coord]; rw [twoPoint_setIntegral_singleton hs η (Or.inr rfl), mul_assoc]
      have hsq : (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) * ((1 / 2 : ℝ) : ℂ)) = 1 := by
        rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two,
          ← Complex.ofReal_mul]; norm_num
      rcases hx with rfl | rfl
      · rw [Set.indicator_of_mem (Set.mem_singleton _),
          Set.indicator_of_notMem (by simpa using hne : x ∉ ({x.symmOpp} : Set _))]
        simp only [smul_eq_mul, mul_one, mul_zero, add_zero, ha₀, ← mul_assoc]
        rw [mul_assoc (Real.sqrt 2 : ℂ) (Real.sqrt 2 : ℂ) ((1 / 2 : ℝ) : ℂ), hsq, one_mul]
      · rw [Set.indicator_of_notMem (by simpa using hne.symm : s.symmOpp ∉ ({s} : Set _)),
          Set.indicator_of_mem (Set.mem_singleton _)]
        simp only [smul_eq_mul, mul_zero, mul_one, zero_add, ha₁, ← mul_assoc]
        rw [mul_assoc (Real.sqrt 2 : ℂ) (Real.sqrt 2 : ℂ) ((1 / 2 : ℝ) : ℂ), hsq, one_mul]
    right_inv v := by
      classical
      have hne := ne_symmOpp_of_perpPart_ne_zero hs
      set η := ((Real.sqrt 2 : ℂ) * v 0) • ind s + ((Real.sqrt 2 : ℂ) * v 1) • ind s.symmOpp
      have hη_ae : ∀ᵐ x ∂μ, (η : HilbertStateSpace e → ℂ) x =
          (if x = s then (Real.sqrt 2 : ℂ) * v 0 else 0) +
          (if x = s.symmOpp then (Real.sqrt 2 : ℂ) * v 1 else 0) := by
        filter_upwards [Lp.coeFn_add (((Real.sqrt 2 : ℂ) * v 0) • ind s)
            (((Real.sqrt 2 : ℂ) * v 1) • ind s.symmOpp),
          Lp.coeFn_smul ((Real.sqrt 2 : ℂ) * v 0) (ind s),
          Lp.coeFn_smul ((Real.sqrt 2 : ℂ) * v 1) (ind s.symmOpp),
          indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := isClosed_singleton.measurableSet)
            (hμs := measure_ne_top μ {s}) (c := (1 : ℂ)),
          indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := isClosed_singleton.measurableSet)
            (hμs := measure_ne_top μ {s.symmOpp}) (c := (1 : ℂ))]
          with x hadd hsm1 hsm2 hind1 hind2
        rw [hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, hind1, hind2]
        simp only [smul_eq_mul, Set.indicator_apply, Set.mem_singleton_iff, mul_ite, mul_one,
          mul_zero]
      have hval := ae_twoPointSymmMeasure_iff.mp hη_ae
      have hsq : (Real.sqrt 2 : ℂ) * ((1 / 2 : ℝ) : ℂ) * (Real.sqrt 2 : ℂ) = 1 := by
        rw [sqrt_two_mul_half, inv_mul_cancel₀
          (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne')]
      ext i; fin_cases i
      · change coord s η = v 0; dsimp only [coord]
        rw [twoPoint_setIntegral_singleton hs η (Or.inl rfl), hval.1]
        simp only [ite_true, hne, ite_false, add_zero, ← mul_assoc, hsq, one_mul]
      · change coord s.symmOpp η = v 1; dsimp only [coord]
        rw [twoPoint_setIntegral_singleton hs η (Or.inr rfl), hval.2]
        simp only [hne.symm, ite_false, ite_true, zero_add, ← mul_assoc, hsq, one_mul]
    norm_map' η := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      change ‖WithLp.toLp 2 ![coord s η, coord s.symmOpp η]‖ ^ 2 = ‖η‖ ^ 2
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖coord s η‖ ^ 2 + ‖coord s.symmOpp η‖ ^ 2 = ‖η‖ ^ 2
      dsimp only [coord]
      rw [twoPoint_setIntegral_singleton hs η (Or.inl rfl),
        twoPoint_setIntegral_singleton hs η (Or.inr rfl), ← mul_assoc, ← mul_assoc,
        sqrt_two_mul_half, norm_mul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow, mul_pow, inv_pow,
        Real.sq_sqrt zero_le_two]
      have hL2 : ‖η‖ ^ 2 = ∫ x, ‖(η : HilbertStateSpace e → ℂ) x‖ ^ 2 ∂μ := by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner η η)]
        exact integral_congr_ae (ae_of_all _ fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) _)
      rw [hL2, integral_twoPointSymmMeasure, smul_eq_mul, smul_eq_mul]; ring }

theorem twoPointUnitary_apply {s : HilbertStateSpace e} (hs : s.perpPart ≠ 0)
    (η : Lp ℂ 2 (twoPointSymmMeasure s)) (f : HilbertStateSpace e → ℂ)
    (hf : (η : HilbertStateSpace e → ℂ) =ᵐ[twoPointSymmMeasure s] f) :
    twoPointUnitary hs η =
      WithLp.toLp 2 ![f s / (Real.sqrt 2 : ℂ), f s.symmOpp / (Real.sqrt 2 : ℂ)] := by
  have hval := ae_twoPointSymmMeasure_iff.mp hf
  ext i; fin_cases i
  · dsimp [twoPointUnitary]
    rw [twoPoint_setIntegral_singleton hs η (Or.inl rfl), hval.1, ← mul_assoc,
      sqrt_two_mul_half, div_eq_inv_mul]
  · dsimp [twoPointUnitary]
    rw [twoPoint_setIntegral_singleton hs η (Or.inr rfl), hval.2, ← mul_assoc,
      sqrt_two_mul_half, div_eq_inv_mul]

@[simp] theorem twoPointUnitary_l2Unit {s : HilbertStateSpace e} (hs : s.perpPart ≠ 0) :
    twoPointUnitary hs (l2Unit (twoPointSymmMeasure s)) = fin2UnitVec := by
  rw [twoPointUnitary_apply hs _ _ (coeFn_l2Unit _)]
  ext i; fin_cases i <;> simp [fin2UnitVec, div_eq_inv_mul]

theorem twoPointUnitary_stateSpaceToL2 {s : HilbertStateSpace e} (hs : s.perpPart ≠ 0) (ζ : H) :
    twoPointUnitary hs (stateSpaceToL2 e (twoPointSymmMeasure s) ζ) =
      WithLp.toLp 2 ![stateSpaceRep e ζ s / (Real.sqrt 2 : ℂ),
        stateSpaceRep e ζ s.symmOpp / (Real.sqrt 2 : ℂ)] :=
  twoPointUnitary_apply hs _ _ (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) _ _)

/-- On `H_h^e`, `U_s (ι ζ₀) = ⟪s₀, ζ₀⟫_ℂ • f_s` (lines 5277–5280). -/
theorem twoPointUnitary_stateSpaceToL2_of_mem_hilbertPerp {s : HilbertStateSpace e}
    (hs : s.perpPart ≠ 0) {ζ₀ : H} (hζ₀ : ζ₀ ∈ hilbertPerp e) :
    twoPointUnitary hs (stateSpaceToL2 e (twoPointSymmMeasure s) ζ₀) =
      ⟪s.perpPart, ζ₀⟫_ℂ • fin2PerpVec := by
  rw [twoPointUnitary_stateSpaceToL2 hs ζ₀]
  have h1 : stateSpaceRep e ζ₀ s = ⟪s.perpPart, ζ₀⟫_ℂ := by
    rw [stateSpaceRep_apply, hilbertPairing_apply, s.ofConj_eq_perpPart_add_unit,
      inner_add_left, mem_hilbertPerp_iff.mp hζ₀, add_zero]
  have h2 : stateSpaceRep e ζ₀ s.symmOpp = -⟪s.perpPart, ζ₀⟫_ℂ := by
    rw [stateSpaceRep_apply, hilbertPairing_apply, s.symmOpp.ofConj_eq_perpPart_add_unit,
      HilbertStateSpace.perpPart_symmOpp, inner_add_left, inner_neg_left,
      mem_hilbertPerp_iff.mp hζ₀, add_zero]
  ext i; fin_cases i <;> simp [h1, h2, fin2PerpVec, div_eq_mul_inv]

/-- Exact formula `U_s (ι s₀) = ‖s₀‖² • f_s` (correcting line 5280 when `‖s₀‖ ≠ 1`). -/
theorem twoPointUnitary_stateSpaceToL2_perpPart {s : HilbertStateSpace e} (hs : s.perpPart ≠ 0) :
    twoPointUnitary hs (stateSpaceToL2 e (twoPointSymmMeasure s) s.perpPart) =
      ((‖s.perpPart‖ ^ 2 : ℝ) : ℂ) • fin2PerpVec := by
  rw [twoPointUnitary_stateSpaceToL2_of_mem_hilbertPerp hs
    (mem_hilbertPerp_iff.mpr s.inner_unit_perpPart), inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; simp

/-- For `s₀ ≠ 0`, `ι(H) = L²(X, μ_s)` and `P = I` (line 5281). -/
theorem stateSpaceL2RangeClosure_twoPointSymmMeasure {s : HilbertStateSpace e}
    (hs : s.perpPart ≠ 0) :
    stateSpaceL2RangeClosure e (twoPointSymmMeasure s) = ⊤ ∧
      stateSpaceL2Proj e (twoPointSymmMeasure s) = ContinuousLinearMap.id ℂ _ := by
  have htop : stateSpaceL2RangeClosure e (twoPointSymmMeasure s) = ⊤ := by
    rw [eq_top_iff]; intro η _
    have hnorm_ne : ((‖s.perpPart‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hs))
    let v := twoPointUnitary hs η
    let a : ℂ := (v 0 + v 1) / (Real.sqrt 2 : ℂ)
    let b : ℂ := (v 0 - v 1) / (Real.sqrt 2 : ℂ)
    have hU_eq : v = a • fin2UnitVec + b • fin2PerpVec := by
      have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]; norm_num
      have hne0 : (Real.sqrt 2 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
      ext i; fin_cases i
      · change v 0 = a * fin2UnitVec 0 + b * fin2PerpVec 0
        rw [fin2UnitVec_apply0, fin2PerpVec_apply0]; dsimp only [a, b]; field_simp [hne0]; rw [hsq]
        ring
      · change v 1 = a * fin2UnitVec 1 + b * fin2PerpVec 1
        rw [fin2UnitVec_apply1, fin2PerpVec_apply1]; dsimp only [a, b]; field_simp [hne0]; rw [hsq]
        ring
    have hη_eq : η = stateSpaceToL2 e (twoPointSymmMeasure s)
        (a • e + (b * ((‖s.perpPart‖ ^ 2 : ℝ) : ℂ)⁻¹) • s.perpPart) := by
      apply (twoPointUnitary hs).injective
      rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, stateSpaceToL2_unit,
        twoPointUnitary_l2Unit, twoPointUnitary_stateSpaceToL2_perpPart hs, smul_smul,
        mul_assoc, inv_mul_cancel₀ hnorm_ne, mul_one]
      exact hU_eq
    rw [hη_eq]; exact stateSpaceToL2_mem_rangeClosure _
  exact ⟨htop, ContinuousLinearMap.ext fun η ↦ by simp [stateSpaceL2Proj_eq_self_iff, htop]⟩

/-- `U_s s' = e_s + f_s` and `U_s s₀' = f_s`, hence `‖s₀'‖₂ = 1` (lines 5290–5294). -/
theorem twoPointUnitary_massProjPerpL2 {s : HilbertStateSpace e} (hs : s.perpPart ≠ 0) :
    twoPointUnitary hs (massDensityL2 (twoPointSymmMeasure s) s) = fin2UnitVec + fin2PerpVec ∧
      twoPointUnitary hs (massProjPerpL2 e (twoPointSymmMeasure s) s) = fin2PerpVec ∧
      ‖massProjPerpL2 e (twoPointSymmMeasure s) s‖ = 1 := by
  classical
  have hne := ne_symmOpp_of_perpPart_ne_zero hs
  have hae :
      (massDensityL2 (twoPointSymmMeasure s) s : HilbertStateSpace e → ℂ) =ᵐ[twoPointSymmMeasure s]
        fun x ↦ if x = s then (2 : ℂ) else 0 := by
    filter_upwards [Lp.coeFn_smul (((twoPointSymmMeasure s).real {s})⁻¹ : ℂ)
        (indicatorConstLp 2 (s := {s}) isClosed_singleton.measurableSet
          (measure_ne_top (twoPointSymmMeasure s) {s}) (1 : ℂ)),
      indicatorConstLp_coeFn (p := 2) (μ := twoPointSymmMeasure s)
        (hs := isClosed_singleton.measurableSet) (hμs := measure_ne_top _ {s}) (c := (1 : ℂ))]
      with x h1 h2
    rw [massDensityL2_def, h1, Pi.smul_apply, h2, twoPointSymmMeasure_real_left hs]
    by_cases hx : x = s <;> simp [hx]
  have hs' : twoPointUnitary hs (massDensityL2 (twoPointSymmMeasure s) s) =
      fin2UnitVec + fin2PerpVec := by
    rw [twoPointUnitary_apply hs _ _ hae]
    ext i; fin_cases i
    · change (if s = s then (2 : ℂ) else 0) / (Real.sqrt 2 : ℂ) = fin2UnitVec 0 + fin2PerpVec 0
      simp only [ite_true, fin2UnitVec_apply0, fin2PerpVec_apply0, div_eq_mul_inv]; ring
    · change (if s.symmOpp = s then (2 : ℂ) else 0) / (Real.sqrt 2 : ℂ) =
        fin2UnitVec 1 + fin2PerpVec 1
      simp only [hne.symm, ite_false, zero_div, fin2UnitVec_apply1, fin2PerpVec_apply1,
        add_neg_cancel]
  have hs₀' : twoPointUnitary hs (massProjPerpL2 e (twoPointSymmMeasure s) s) = fin2PerpVec := by
    rw [massProjPerpL2_def, (stateSpaceL2RangeClosure_twoPointSymmMeasure hs).2,
      ContinuousLinearMap.id_apply, map_sub, hs', twoPointUnitary_l2Unit, add_sub_cancel_left]
  exact ⟨hs', hs₀', by rw [← (twoPointUnitary hs).norm_map, hs₀', norm_fin2PerpVec]⟩

/-- **Sharp exactness characterization for `μ_s`** (refining lines 5280–5290):
for `s ∈ X` with `s₀ ≠ 0`, `μ_s = 2⁻¹ δ_s + 2⁻¹ δ_{s-}` is an exact `H`-measure if and only if
`‖s₀‖ = 1`. -/
theorem isExactHMeasure_twoPointSymmMeasure_iff {s : HilbertStateSpace e} (hs : s.perpPart ≠ 0) :
    IsExactHMeasure e (twoPointSymmMeasure s) ↔ ‖s.perpPart‖ = 1 := by
  let μ := twoPointSymmMeasure s
  have hμ := isUnitalMeasure_twoPointSymmMeasure s
  constructor
  · intro hex
    have hs_mass : IsMass μ s := by
      rw [isMass_iff, twoPointSymmMeasure_singleton_left hs]
      exact ENNReal.ofReal_pos.mpr (by norm_num)
    have heq := (propEXM1 hμ hex).2.2.2.2 s hs_mass
    rwa [(twoPointUnitary_massProjPerpL2 hs).2.2] at heq
  · intro hnorm1
    rintro θ ⟨hθ_ball, hθ_mem⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hθ_ball
    let v : EuclideanSpace ℂ (Fin 2) := twoPointUnitary hs θ
    have hθ_orth : ⟪fin2UnitVec, v⟫_ℂ = 0 := by
      rw [← twoPointUnitary_l2Unit hs, (twoPointUnitary hs).inner_map_map, hθ_mem.2.2]
    have hv_sum : v 0 + v 1 = 0 := by
      have h0 : ⟪fin2UnitVec, v⟫_ℂ = 0 := hθ_orth
      rw [PiLp.inner_apply, Fin.sum_univ_two, fin2UnitVec_apply0, fin2UnitVec_apply1,
        RCLike.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_inv₀, Complex.star_def,
        Complex.conj_ofReal] at h0
      have hne : ((Real.sqrt 2)⁻¹ : ℂ) ≠ 0 :=
        inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne')
      exact (mul_eq_zero.mp (by linear_combination h0)).resolve_right hne
    have hv_real : ∀ i : Fin 2, (v i).im = 0 := by
      have hpt := ae_twoPointSymmMeasure_iff.mp ((lp_star_eq_iff_ae_im_eq_zero θ).mp hθ_mem.2.1)
      have hv_eq := twoPointUnitary_apply hs θ (θ : HilbertStateSpace e → ℂ) EventuallyEq.rfl
      intro i; fin_cases i <;>
        · first | change (twoPointUnitary hs θ 0).im = 0 | change (twoPointUnitary hs θ 1).im = 0
          rw [hv_eq]; simp [div_eq_mul_inv, Complex.mul_im, hpt.1, hpt.2]
    let r : ℝ := (Real.sqrt 2) * (v 0).re
    have hv_eq : v = (r : ℂ) • fin2PerpVec := by
      have hv0 : v 0 = ((v 0).re : ℂ) := Complex.ext rfl (hv_real 0)
      have hmul : (r : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = v 0 := by
        rw [hv0]; dsimp only [r]
        have hpos : (Real.sqrt 2) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
        rw [Complex.ofReal_mul, ← Complex.ofReal_inv, mul_right_comm, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hpos, Complex.ofReal_one, one_mul]
      ext i; fin_cases i
      · change v 0 = (r : ℂ) * fin2PerpVec 0; rw [fin2PerpVec_apply0, hmul]
      · change v 1 = (r : ℂ) * fin2PerpVec 1
        rw [fin2PerpVec_apply1, mul_neg, hmul, eq_neg_of_add_eq_zero_right hv_sum]
    have hr_abs : |r| ≤ 1 := by
      have hnorm_v : ‖v‖ = |r| := by
        rw [hv_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_fin2PerpVec, mul_one]
      linarith [(twoPointUnitary hs).norm_map θ]
    refine subset_closure ⟨(r : ℂ) • s.perpPart, ⟨by rw [star_smul, Complex.star_def,
        Complex.conj_ofReal, s.star_perpPart],
      by rw [inner_smul_right, s.inner_unit_perpPart, mul_zero],
      by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hnorm1, mul_one]; exact hr_abs⟩, ?_⟩
    apply (twoPointUnitary hs).injective
    have hs₀ := twoPointUnitary_stateSpaceToL2_perpPart hs
    rw [hnorm1, one_pow, Complex.ofReal_one, one_smul] at hs₀
    rw [map_smul, (twoPointUnitary hs).map_smul, hs₀]; exact hv_eq.symm

/-- Exact statements of lines 5280–5303 when `‖s₀‖ = 1`: `U_s (ι s₀) = f_s`, `μ_s` is an exact
`H`-measure, and `(U_s ∘ ι)(c) = ℓ₂(2)_+`. -/
theorem twoPointSymmMeasure_of_norm_eq_one {s : HilbertStateSpace e} (hnorm : ‖s.perpPart‖ = 1) :
    have hs : s.perpPart ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; norm_num)
    twoPointUnitary hs (stateSpaceToL2 e (twoPointSymmMeasure s) s.perpPart) = fin2PerpVec ∧
    IsExactHMeasure e (twoPointSymmMeasure s) ∧
    (twoPointUnitary hs ∘ stateSpaceToL2 e (twoPointSymmMeasure s)) '' hilbertCone e =
      fin2UnitalCone := by
  have hs : s.perpPart ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; norm_num)
  have hιs₀ : twoPointUnitary hs (stateSpaceToL2 e (twoPointSymmMeasure s) s.perpPart) =
      fin2PerpVec := by
    rw [twoPointUnitary_stateSpaceToL2_perpPart hs, hnorm, one_pow, Complex.ofReal_one, one_smul]
  refine ⟨hιs₀, (isExactHMeasure_twoPointSymmMeasure_iff hs).mpr hnorm, ?_⟩
  ext v; simp only [Set.mem_image, Function.comp_apply, mem_fin2UnitalCone_iff]
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    rw [mem_hilbertCone_iff_projPerp (isHilbertUnit_star e) (isHilbertUnit_norm e)] at hζ
    let ζ₀ : H := projPerp e ζ; let r : ℝ := (⟪e, ζ⟫_ℂ).re
    have hζ_split : ζ = ζ₀ + (r : ℂ) • e := by
      dsimp only [ζ₀, r]; rw [inner_eq_re_of_hermitian hζ.1 (isHilbertUnit_star e)]
      simp [projPerp_apply]
    have hζ₀_st : star ζ₀ = ζ₀ :=
      (projPerp_mem_hilbertHermPerp (isHilbertUnit_star e) (isHilbertUnit_norm e) hζ.1).1
    let lam : ℝ := (⟪s.perpPart, ζ₀⟫_ℂ).re
    refine ⟨lam, r, ?_, ?_⟩
    · calc |lam| ≤ ‖⟪s.perpPart, ζ₀⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖s.perpPart‖ * ‖ζ₀‖ := norm_inner_le_norm _ _
        _ = ‖ζ₀‖ := by rw [hnorm, one_mul]
        _ ≤ r := hζ.2
    · conv_lhs => rw [hζ_split, map_add, map_smul, map_add, map_smul, stateSpaceToL2_unit,
        twoPointUnitary_l2Unit, twoPointUnitary_stateSpaceToL2_of_mem_hilbertPerp hs
          (mem_hilbertPerp_iff.mpr (inner_projPerp_eq_zero (isHilbertUnit_norm e) ζ))]
      rw [← inner_eq_re_of_hermitian hζ₀_st s.star_perpPart]
  · rintro ⟨lam, r, hle, rfl⟩
    refine ⟨(lam : ℂ) • s.perpPart + (r : ℂ) • e, ?_, ?_⟩
    · refine add_smul_unit_mem_hilbertCone (isHilbertUnit_star e) (isHilbertUnit_norm e)
        ⟨by rw [star_smul, Complex.star_def, Complex.conj_ofReal, s.star_perpPart],
          by rw [inner_smul_right, s.inner_unit_perpPart, mul_zero]⟩ ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hnorm, mul_one]; exact hle
    · rw [map_add, map_smul, map_smul, map_add, map_smul, map_smul, stateSpaceToL2_unit,
        twoPointUnitary_l2Unit, hιs₀]

end TwoPointAPI

/-- Concrete counterexample showing that in Section 5.4 (lines 5251–5303), `μ_s` with `0 < ‖s₀‖ < 1`
is a finite-support unital atomic measure with `s₀ ≠ 0` that is **not** an exact `H`-measure. -/
theorem twoPointSymmMeasure_not_exact_counterexample :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : StarAddMonoid H)
      (_ : StarModule ℂ H) (_ : IsHilbertStarSpace H) (_ : CompleteSpace H)
      (e : H) (_ : IsHilbertUnit e) (s : HilbertStateSpace e),
      s.perpPart ≠ 0 ∧ ‖s.perpPart‖ = 1 / 2 ∧
      IsUnitalMeasure e (twoPointSymmMeasure s) ∧
      IsFiniteHMeasure e (twoPointSymmMeasure s) ∧
      ¬ IsExactHMeasure e (twoPointSymmMeasure s) := by
  classical
  let ν : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac false + (2⁻¹ : ℝ≥0∞) • Measure.dirac true
  have : IsProbabilityMeasure ν := ⟨by
    simp only [ν, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  let H : Type := Lp ℂ 2 ν; let e : H := l2Unit ν
  let vf : C(Bool, ℂ) := ⟨fun b ↦ if b then (1 : ℂ) else -1, continuous_of_discreteTopology⟩
  let v : H := ContinuousMap.toLp 2 ν ℂ vf
  have hv_ae : (v : Bool → ℂ) =ᵐ[ν] vf := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν vf
  have hv_st : star v = v := by
    rw [star_toLp_continuousMap]; congr 1; ext b; cases b <;> simp [vf]
  have hv_perp : ⟪e, v⟫_ℂ = 0 := by
    have hdir (b : Bool) : Integrable vf ((2⁻¹ : ℝ≥0∞) • Measure.dirac b) :=
      (integrable_dirac (by simp)).smul_measure (ENNReal.inv_ne_top.mpr two_ne_zero)
    rw [inner_l2Unit_eq_integral, integral_congr_ae hv_ae,
      integral_add_measure (hdir false) (hdir true),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp [vf, ENNReal.toReal_inv, Complex.real_smul]
  have hv_norm : ‖v‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_toLp_continuousMap]
    have hae : (fun b : Bool ↦ vf b * conj ((v : Bool → ℂ) b)) =ᵐ[ν] fun _ ↦ (1 : ℂ) := by
      filter_upwards [hv_ae] with b hb; rw [hb]; cases b <;> simp [vf]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]; norm_num
  let s₀ : H := ((1 / 2 : ℝ) : ℂ) • v
  have hs₀_norm : ‖s₀‖ = 1 / 2 := by
    dsimp only [s₀]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), hv_norm, mul_one]
  let hs₀_mem : s₀ ∈ closedUnitBallHermPerp e :=
    ⟨by dsimp only [s₀]; rw [star_smul, Complex.star_def, Complex.conj_ofReal, hv_st],
     by dsimp only [s₀]; rw [inner_smul_right, hv_perp, mul_zero], by linarith⟩
  let s : HilbertStateSpace e := HilbertStateSpace.ofPerpPart hs₀_mem
  have hs_perp : s.perpPart = s₀ := HilbertStateSpace.perpPart_ofPerpPart hs₀_mem
  have hs_ne : s.perpPart ≠ 0 := by
    rw [hs_perp]; intro h0; rw [h0, norm_zero] at hs₀_norm; norm_num at hs₀_norm
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, e, inferInstance, s, hs_ne, by rw [hs_perp, hs₀_norm],
    isUnitalMeasure_twoPointSymmMeasure s, isFiniteHMeasure_twoPointSymmMeasure s, ?_⟩
  rw [isExactHMeasure_twoPointSymmMeasure_iff hs_ne, hs_perp, hs₀_norm]; norm_num

end TwoPointExample

end

end Papers.arxiv_1811_01170
