module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver J. Maclaren, "Is profile likelihood a
   true likelihood? An argument in favor", arXiv:1801.04369 (v4),
   https://arxiv.org/abs/1801.04369. Original paper copyright (c) 2018 Oliver J. Maclaren,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.OnlineRegret.Hedge
public import PaperLib.Probability.Possibility.Basic
public import PaperLib.Probability.Possibility.CostDuality
public import PaperLib.Probability.Possibility.Distribution
public import PaperLib.Probability.Possibility.GaussianMarginal
public import PaperLib.Probability.Possibility.Pushforward
public import PaperLib.Probability.Possibility.SupIntegral
public import PaperLib.Probability.Possibility.TropicalSemifield
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Marginal Probability vs. Marginal Possibility: Suspects and Ignorance (`arXiv:1801.04369v4`)

This module formalizes under standard Lean axioms the discrete decision-theoretic examples and
invariance properties from Oliver J. Maclaren, *"Is profile likelihood a true likelihood? An
argument in favor"* (`arXiv:1801.04369v4`), contrasting additive probability marginalization
(`PMF.map`) with maxitive possibility profiling (`ProbabilityTheory.possPushforwardReal`) under
many-to-one changes of variable:

1. **Three-suspect crime example**: Three suspects `Fin 3` carry individual plausibilities
   `(2/5, 3/10, 3/10)` (with max-normalized possibility profile `(1, 3/4, 3/4)`), and map via
   `Papers.arxiv_1801_04369.suspectHatColor : Fin 3 → Fin 2` (`![0, 1, 1]`) to red (`0`) for
   suspect `0` and blue (`1`) for suspects `1` and `2`. Suspect `0` is the strict unique individual
   mode under both representations, yet additive marginalization reverses the mode to blue
   (`3/5 > 2/5`) while possibilistic profiling preserves the mode at red (`2/5 > 3/10`, normalized
   `1 > 3/4`).
2. **Arbitrary-`n` amplification family**: On `Fin (n + 1)` mapped by
   `Papers.arxiv_1801_04369.manySuspectHatColor n` (`0 ↦ 0`, `j.succ ↦ 1`) with weights `p₀` at `0`
   and `q` at each `j.succ`, whenever `0 < n`, `q < p₀`, `p₀ + n • q = 1`, and `p₀ < n • q`, suspect
   `0` remains the strict unique individual mode and possibilistic profiling strictly prefers `0`,
   while probabilistic marginalization strictly prefers `1`. Moreover, for any `0 < ε < 1 / 2`,
   choosing sufficiently many low-plausibility suspects concentrates marginal probability `1 - ε` on
   `1` (`Papers.arxiv_1801_04369.exists_manySuspect_arbitrary_probabilistic_concentration`).
3. **Prior ignorance under non-injective reparameterizations**: Flat possibility profiles are
   preserved on `Set.range T` for any map `T : X → Y` and globally whenever `T` is surjective,
   carrying the normalized flat prior `fun _ : X ↦ (1 : ℝ)` to `fun _ : Y ↦ (1 : ℝ)`. By contrast,
   pushing forward the uniform probability mass function `ProbabilityTheory.uniformPMF X` along `T`
   yields fiber-proportional weights `#{x | T x = t} / |X|`, which is constant on `Set.range T` if
   and only if all nonempty fibers have equal cardinality, and hence cannot be constant for any
   surjection when `|Y| ∤ |X|` (in particular for `suspectHatColor : Fin 3 → Fin 2`, which maps the
   uniform prior to `(1/3, 2/3)`).

## Main declarations

* `Papers.arxiv_1801_04369.suspectHatColor`, `Papers.arxiv_1801_04369.suspectPMF`,
  `Papers.arxiv_1801_04369.suspectPlausibility`, `Papers.arxiv_1801_04369.suspectPossibilityDist`:
  three-suspect hat-color map, probability mass function, raw plausibility profile, and normalized
  possibility distribution.
* `Papers.arxiv_1801_04369.suspectPMF_map_suspectHatColor_zero_lt_one`,
  `Papers.arxiv_1801_04369.possPushforwardReal_suspectPlausibility_one_lt_zero`,
  `Papers.arxiv_1801_04369.possPushforwardReal_suspectPossibilityDist_one_lt_zero`,
  `Papers.arxiv_1801_04369.three_suspect_probabilistic_vs_possibilistic_contrast`: probabilistic
  mode reversal versus possibilistic mode preservation in the three-suspect example.
* `Papers.arxiv_1801_04369.manySuspectHatColor`, `Papers.arxiv_1801_04369.manySuspectPMF`,
  `Papers.arxiv_1801_04369.manySuspectPlausibility`,
  `Papers.arxiv_1801_04369.manySuspect_probabilistic_vs_possibilistic_reversal`,
  `Papers.arxiv_1801_04369.exists_manySuspect_arbitrary_probabilistic_concentration`: arbitrary-`n`
  amplification family and arbitrarily extreme concentration on the non-mode attribute.
* `Papers.arxiv_1801_04369.isRealPossibilityDist_flat_prior`,
  `Papers.arxiv_1801_04369.possPushforwardReal_flat_prior_on_range`,
  `Papers.arxiv_1801_04369.possPushforwardReal_flat_prior_of_surjective`,
  `Papers.arxiv_1801_04369.isRealPossibilityDist_possPushforwardReal_flat_prior_of_surjective`:
  possibilistic flat-prior invariance under arbitrary and surjective maps.
* `Papers.arxiv_1801_04369.uniformPMF_map_apply`,
  `Papers.arxiv_1801_04369.uniformPMF_map_const_on_range_iff`,
  `Papers.arxiv_1801_04369.not_const_uniformPMF_map_of_surjective_not_dvd`,
  `Papers.arxiv_1801_04369.suspectHatColor_flat_prior_ignorance_contrast`: fiber-count law and
  non-invariance of uniform prior probabilities under unbalanced many-to-one transformations.

## Source correspondence

Reference: Oliver J. Maclaren, *"Is profile likelihood a true likelihood? An argument in favor"*,
`arXiv:1801.04369v4`.

* Section 5 (*A simple example comparing marginal probability and marginal possibility*,
  three-suspect crime example): `suspectHatColor`, `surjective_suspectHatColor`,
  `not_injective_suspectHatColor`, `suspectPMF`, `suspectPlausibility`, `suspectPossibilityDist`,
  `suspectPossibilityDist_eq_mul_suspectPlausibility`,
  `isRealPossibilityDist_suspectPossibilityDist`, `suspectPMF_strict_mode`,
  `suspectPlausibility_strict_mode`, `suspectPossibilityDist_strict_mode`,
  `suspectPMF_map_suspectHatColor_zero`, `suspectPMF_map_suspectHatColor_one`,
  `suspectPMF_map_suspectHatColor_zero_lt_one`,
  `possPushforwardReal_suspectPlausibility_zero`, `possPushforwardReal_suspectPlausibility_one`,
  `possPushforwardReal_suspectPlausibility_one_lt_zero`,
  `possPushforwardReal_suspectPossibilityDist_zero`,
  `possPushforwardReal_suspectPossibilityDist_one`,
  `possPushforwardReal_suspectPossibilityDist_one_lt_zero`,
  `isRealPossibilityDist_possPushforwardReal_suspectPossibilityDist`,
  `three_suspect_probabilistic_vs_possibilistic_contrast`.
* Section 5 (amplification with many low-plausibility suspects sharing an attribute):
  `manySuspectHatColor`, `surjective_manySuspectHatColor`, `not_injective_manySuspectHatColor`,
  `manySuspectHatColor_two`, `manySuspectPMF`, `manySuspectPlausibility`,
  `manySuspectPlausibility_two`, `manySuspectPMF_strict_mode`,
  `manySuspectPlausibility_strict_mode`, `manySuspectPMF_map_manySuspectHatColor_zero`,
  `manySuspectPMF_map_manySuspectHatColor_one`,
  `possPushforwardReal_manySuspectPlausibility_zero`,
  `possPushforwardReal_manySuspectPlausibility_one`,
  `manySuspect_probabilistic_vs_possibilistic_reversal`,
  `exists_manySuspect_concentration_of_lt_one`,
  `exists_manySuspect_arbitrary_probabilistic_concentration`.
* Section 7.4 (*Ignorance*, transformation of flat priors under non-injective changes of variable):
  `isRealPossibilityDist_flat_prior`, `possPushforwardReal_flat_prior_on_range`,
  `possPushforwardReal_flat_prior_of_surjective`,
  `isRealPossibilityDist_possPushforwardReal_flat_prior_of_surjective`,
  `uniformPMF_map_apply`, `uniformPMF_map_const_on_range_iff`,
  `not_const_uniformPMF_map_of_surjective_not_dvd`,
  `surjective_not_dvd_probabilistic_vs_possibilistic_ignorance`,
  `uniformPMF_map_suspectHatColor_zero`, `uniformPMF_map_suspectHatColor_one`,
  `not_const_uniformPMF_map_suspectHatColor`, `suspectHatColor_flat_prior_ignorance_contrast`.
-/

@[expose] public section

open ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_1801_04369

/-! ### 1. Three-suspect crime example: probabilistic mode reversal vs possibilistic preservation -/

section ThreeSuspects

/-- Hat-color observation map on three suspects `Fin 3 → Fin 2`: suspect `0` wears a red hat (`0`),
while suspects `1` and `2` wear blue hats (`1`). -/
def suspectHatColor : Fin 3 → Fin 2 := ![0, 1, 1]

/-- Definitional unfolding of `suspectHatColor`. -/
theorem suspectHatColor_def : suspectHatColor = ![0, 1, 1] := rfl

@[simp, grind =] theorem suspectHatColor_zero : suspectHatColor 0 = 0 := rfl
@[simp, grind =] theorem suspectHatColor_one : suspectHatColor 1 = 1 := rfl
@[simp, grind =] theorem suspectHatColor_two : suspectHatColor 2 = 1 := rfl

/-- Both hat colors `0` (red) and `1` (blue) are realized by `suspectHatColor`. -/
theorem surjective_suspectHatColor : Function.Surjective suspectHatColor
  | 0 => ⟨0, rfl⟩
  | 1 => ⟨1, rfl⟩

/-- `suspectHatColor` is a non-injective (two-to-one on blue) change of variables. -/
theorem not_injective_suspectHatColor : ¬ Function.Injective suspectHatColor := by
  intro h
  have h12 : (1 : Fin 3) = 2 := h (suspectHatColor_one.trans suspectHatColor_two.symm)
  exact absurd h12 (by decide)

private lemma ennreal_two_fifths_eq : (2 / 5 : ℝ≥0∞) = ((2 / 5 : ℝ≥0) : ℝ≥0∞) := by simp
private lemma ennreal_three_tenths_eq : (3 / 10 : ℝ≥0∞) = ((3 / 10 : ℝ≥0) : ℝ≥0∞) := by simp
private lemma ennreal_three_fifths_eq : (3 / 5 : ℝ≥0∞) = ((3 / 5 : ℝ≥0) : ℝ≥0∞) := by simp

/-- Three-suspect probability mass function with weights `(2/5, 3/10, 3/10)` (`0.4, 0.3, 0.3`). -/
noncomputable def suspectPMF : PMF (Fin 3) :=
  PMF.ofFintype ![(2 / 5 : ℝ≥0∞), 3 / 10, 3 / 10] (by
    rw [Fin.sum_univ_three]
    change (2 / 5 : ℝ≥0∞) + 3 / 10 + 3 / 10 = 1
    rw [ennreal_two_fifths_eq, ennreal_three_tenths_eq]
    norm_cast
    ext
    push_cast
    norm_num)

/-- Definitional unfolding of `suspectPMF`. -/
theorem suspectPMF_def :
    suspectPMF = PMF.ofFintype ![(2 / 5 : ℝ≥0∞), 3 / 10, 3 / 10] (by
      rw [Fin.sum_univ_three]
      change (2 / 5 : ℝ≥0∞) + 3 / 10 + 3 / 10 = 1
      rw [ennreal_two_fifths_eq, ennreal_three_tenths_eq]
      norm_cast
      ext
      push_cast
      norm_num) := rfl

@[simp, grind =] theorem suspectPMF_zero : suspectPMF 0 = 2 / 5 := by
  rw [suspectPMF_def]; simp

@[simp, grind =] theorem suspectPMF_one : suspectPMF 1 = 3 / 10 := by
  rw [suspectPMF_def]; simp

@[simp, grind =] theorem suspectPMF_two : suspectPMF 2 = 3 / 10 := by
  rw [suspectPMF_def]; simp

/-- Raw real plausibility assignment `(2/5, 3/10, 3/10)` on the three suspects `Fin 3`. -/
noncomputable def suspectPlausibility : Fin 3 → ℝ := ![2 / 5, 3 / 10, 3 / 10]

/-- Definitional unfolding of `suspectPlausibility`. -/
theorem suspectPlausibility_def : suspectPlausibility = ![2 / 5, 3 / 10, 3 / 10] := rfl

@[simp, grind =] theorem suspectPlausibility_zero : suspectPlausibility 0 = 2 / 5 := rfl
@[simp, grind =] theorem suspectPlausibility_one : suspectPlausibility 1 = 3 / 10 := rfl
@[simp, grind =] theorem suspectPlausibility_two : suspectPlausibility 2 = 3 / 10 := rfl

/-- Pointwise nonnegativity of `suspectPlausibility`. -/
theorem suspectPlausibility_nonneg : ∀ i : Fin 3, 0 ≤ suspectPlausibility i
  | 0 => by rw [suspectPlausibility_zero]; norm_num
  | 1 => by rw [suspectPlausibility_one]; norm_num
  | 2 => by rw [suspectPlausibility_two]; norm_num

/-- Max-normalized possibility distribution `(1, 3/4, 3/4)` obtained by dividing
`suspectPlausibility` by its maximum `2/5`. -/
noncomputable def suspectPossibilityDist : Fin 3 → ℝ := ![1, 3 / 4, 3 / 4]

/-- Definitional unfolding of `suspectPossibilityDist`. -/
theorem suspectPossibilityDist_def : suspectPossibilityDist = ![1, 3 / 4, 3 / 4] := rfl

@[simp, grind =] theorem suspectPossibilityDist_zero : suspectPossibilityDist 0 = 1 := rfl
@[simp, grind =] theorem suspectPossibilityDist_one : suspectPossibilityDist 1 = 3 / 4 := rfl
@[simp, grind =] theorem suspectPossibilityDist_two : suspectPossibilityDist 2 = 3 / 4 := rfl

/-- `suspectPossibilityDist` is the positive scalar multiple `(5 / 2) • suspectPlausibility`. -/
theorem suspectPossibilityDist_eq_mul_suspectPlausibility :
    ∀ i : Fin 3, suspectPossibilityDist i = (5 / 2) * suspectPlausibility i
  | 0 => by rw [suspectPossibilityDist_zero, suspectPlausibility_zero]; norm_num
  | 1 => by rw [suspectPossibilityDist_one, suspectPlausibility_one]; norm_num
  | 2 => by rw [suspectPossibilityDist_two, suspectPlausibility_two]; norm_num

/-- `suspectPossibilityDist` is a normalized real point possibility distribution on `Fin 3`. -/
theorem isRealPossibilityDist_suspectPossibilityDist :
    IsRealPossibilityDist suspectPossibilityDist := by
  rw [isRealPossibilityDist_iff]
  refine ⟨?_, (Set.finite_range _).bddAbove, le_antisymm ?_ ?_⟩
  · intro i
    match i with
    | 0 => rw [suspectPossibilityDist_zero]; norm_num
    | 1 => rw [suspectPossibilityDist_one]; norm_num
    | 2 => rw [suspectPossibilityDist_two]; norm_num
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨i, rfl⟩
    match i with
    | 0 => rw [suspectPossibilityDist_zero]
    | 1 => rw [suspectPossibilityDist_one]; norm_num
    | 2 => rw [suspectPossibilityDist_two]; norm_num
  · simpa using le_csSup (Set.finite_range suspectPossibilityDist).bddAbove
      (Set.mem_range_self (0 : Fin 3))

/-- Suspect `0` is the strict unique mode of `suspectPMF`. -/
theorem suspectPMF_strict_mode {i : Fin 3} (hi : i ≠ 0) :
    suspectPMF i < suspectPMF 0 := by
  have hlt : ((3 / 10 : ℝ≥0) : ℝ≥0∞) < ((2 / 5 : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast (show (3 / 10 : ℝ) < 2 / 5 by norm_num)
  match i with
  | 0 => exact absurd rfl hi
  | 1 =>
    rw [suspectPMF_one, suspectPMF_zero, ennreal_three_tenths_eq, ennreal_two_fifths_eq]
    exact hlt
  | 2 =>
    rw [suspectPMF_two, suspectPMF_zero, ennreal_three_tenths_eq, ennreal_two_fifths_eq]
    exact hlt

/-- Suspect `0` is the strict unique mode of `suspectPlausibility`. -/
theorem suspectPlausibility_strict_mode {i : Fin 3} (hi : i ≠ 0) :
    suspectPlausibility i < suspectPlausibility 0 := by
  match i with
  | 0 => exact absurd rfl hi
  | 1 => rw [suspectPlausibility_one, suspectPlausibility_zero]; norm_num
  | 2 => rw [suspectPlausibility_two, suspectPlausibility_zero]; norm_num

/-- Suspect `0` is the strict unique mode of `suspectPossibilityDist`. -/
theorem suspectPossibilityDist_strict_mode {i : Fin 3} (hi : i ≠ 0) :
    suspectPossibilityDist i < suspectPossibilityDist 0 := by
  match i with
  | 0 => exact absurd rfl hi
  | 1 => rw [suspectPossibilityDist_one, suspectPossibilityDist_zero]; norm_num
  | 2 => rw [suspectPossibilityDist_two, suspectPossibilityDist_zero]; norm_num

/-- Marginal probability of a red hat (`0`) under `suspectPMF.map suspectHatColor` is `2 / 5`. -/
@[grind =] theorem suspectPMF_map_suspectHatColor_zero :
    (suspectPMF.map suspectHatColor) 0 = 2 / 5 := by
  rw [PMF.map_apply, tsum_fintype, Fin.sum_univ_three]
  simp

/-- Marginal probability of a blue hat (`1`) under `suspectPMF.map suspectHatColor` is
`3 / 10 + 3 / 10 = 3 / 5`. -/
@[grind =] theorem suspectPMF_map_suspectHatColor_one :
    (suspectPMF.map suspectHatColor) 1 = 3 / 5 := by
  rw [PMF.map_apply, tsum_fintype, Fin.sum_univ_three]
  simp only [Fin.isValue, suspectHatColor_zero, one_ne_zero, ↓reduceIte, suspectHatColor_one,
    suspectPMF_one, zero_add, suspectHatColor_two, suspectPMF_two,
    ennreal_three_tenths_eq, ennreal_three_fifths_eq]
  norm_cast
  ext
  push_cast
  norm_num

/-- Probabilistic mode reversal: although suspect `0` (red hat `0`) is the strictly most probable
individual perpetrator, the strictly most probable hat color is blue (`1`) with mass `3/5 > 2/5`. -/
theorem suspectPMF_map_suspectHatColor_zero_lt_one :
    (suspectPMF.map suspectHatColor) 0 < (suspectPMF.map suspectHatColor) 1 := by
  rw [suspectPMF_map_suspectHatColor_zero, suspectPMF_map_suspectHatColor_one,
    ennreal_two_fifths_eq, ennreal_three_fifths_eq]
  exact_mod_cast (show (2 / 5 : ℝ) < 3 / 5 by norm_num)

/-- Blue (`1`) is the strict unique mode of `suspectPMF.map suspectHatColor`. -/
theorem suspectPMF_map_suspectHatColor_strict_mode_one {c : Fin 2} (hc : c ≠ 1) :
    (suspectPMF.map suspectHatColor) c < (suspectPMF.map suspectHatColor) 1 := by
  match c with
  | 0 => exact suspectPMF_map_suspectHatColor_zero_lt_one
  | 1 => exact absurd rfl hc

/-- Possibilistic profile of a red hat (`0`) for `suspectPlausibility` equals `2 / 5`. -/
@[simp, grind =] theorem possPushforwardReal_suspectPlausibility_zero :
    possPushforwardReal suspectHatColor suspectPlausibility 0 = 2 / 5 := by
  have hbdd : BddAbove (Set.range suspectPlausibility) := (Set.finite_range _).bddAbove
  rw [possPushforwardReal_def]
  apply le_antisymm
  · refine (possSetReal_le_iff hbdd (by norm_num)).mpr fun i hi ↦ ?_
    match i with
    | 0 => rw [suspectPlausibility_zero]
    | 1 => simp at hi
    | 2 => simp at hi
  · simpa using le_possSetReal hbdd (by simp : (0 : Fin 3) ∈ suspectHatColor ⁻¹' {0})

/-- Possibilistic profile of a blue hat (`1`) for `suspectPlausibility` equals
`max(3/10, 3/10) = 3/10`. -/
@[simp, grind =] theorem possPushforwardReal_suspectPlausibility_one :
    possPushforwardReal suspectHatColor suspectPlausibility 1 = 3 / 10 := by
  have hbdd : BddAbove (Set.range suspectPlausibility) := (Set.finite_range _).bddAbove
  rw [possPushforwardReal_def]
  apply le_antisymm
  · refine (possSetReal_le_iff hbdd (by norm_num)).mpr fun i hi ↦ ?_
    match i with
    | 0 => simp at hi
    | 1 => rw [suspectPlausibility_one]
    | 2 => rw [suspectPlausibility_two]
  · simpa using le_possSetReal hbdd (by simp : (1 : Fin 3) ∈ suspectHatColor ⁻¹' {1})

/-- Possibilistic mode preservation for `suspectPlausibility`: red (`0`) strictly dominates blue
(`1`) with profile value `2/5 > 3/10`. -/
theorem possPushforwardReal_suspectPlausibility_one_lt_zero :
    possPushforwardReal suspectHatColor suspectPlausibility 1 <
      possPushforwardReal suspectHatColor suspectPlausibility 0 := by
  rw [possPushforwardReal_suspectPlausibility_one, possPushforwardReal_suspectPlausibility_zero]
  norm_num

/-- Possibilistic profile of a red hat (`0`) for `suspectPossibilityDist` equals `1`. -/
@[simp, grind =] theorem possPushforwardReal_suspectPossibilityDist_zero :
    possPushforwardReal suspectHatColor suspectPossibilityDist 0 = 1 := by
  have hbdd := isRealPossibilityDist_suspectPossibilityDist.bddAbove
  rw [possPushforwardReal_def]
  apply le_antisymm
  · refine (possSetReal_le_iff hbdd (by norm_num)).mpr fun i hi ↦ ?_
    match i with
    | 0 => rw [suspectPossibilityDist_zero]
    | 1 => simp at hi
    | 2 => simp at hi
  · simpa using le_possSetReal hbdd (by simp : (0 : Fin 3) ∈ suspectHatColor ⁻¹' {0})

/-- Possibilistic profile of a blue hat (`1`) for `suspectPossibilityDist` equals `3 / 4`. -/
@[simp, grind =] theorem possPushforwardReal_suspectPossibilityDist_one :
    possPushforwardReal suspectHatColor suspectPossibilityDist 1 = 3 / 4 := by
  have hbdd := isRealPossibilityDist_suspectPossibilityDist.bddAbove
  rw [possPushforwardReal_def]
  apply le_antisymm
  · refine (possSetReal_le_iff hbdd (by norm_num)).mpr fun i hi ↦ ?_
    match i with
    | 0 => simp at hi
    | 1 => rw [suspectPossibilityDist_one]
    | 2 => rw [suspectPossibilityDist_two]
  · simpa using le_possSetReal hbdd (by simp : (1 : Fin 3) ∈ suspectHatColor ⁻¹' {1})

/-- Possibilistic mode preservation for `suspectPossibilityDist`: red (`0`, possibility `1`)
strictly dominates blue (`1`, possibility `3/4`). -/
theorem possPushforwardReal_suspectPossibilityDist_one_lt_zero :
    possPushforwardReal suspectHatColor suspectPossibilityDist 1 <
      possPushforwardReal suspectHatColor suspectPossibilityDist 0 := by
  rw [possPushforwardReal_suspectPossibilityDist_one,
    possPushforwardReal_suspectPossibilityDist_zero]
  norm_num

/-- Pushing forward `suspectPossibilityDist` along `suspectHatColor` yields a normalized real
point possibility distribution on `Fin 2`. -/
theorem isRealPossibilityDist_possPushforwardReal_suspectPossibilityDist :
    IsRealPossibilityDist (possPushforwardReal suspectHatColor suspectPossibilityDist) :=
  isRealPossibilityDist_suspectPossibilityDist.possPushforwardReal suspectHatColor

/-- Red (`0 = suspectHatColor 0`) is the strict unique mode of the pushed-forward possibility
distribution `possPushforwardReal suspectHatColor suspectPossibilityDist`. -/
theorem possPushforwardReal_suspectPossibilityDist_strict_mode_zero {c : Fin 2} (hc : c ≠ 0) :
    possPushforwardReal suspectHatColor suspectPossibilityDist c <
      possPushforwardReal suspectHatColor suspectPossibilityDist 0 := by
  match c with
  | 0 => exact absurd rfl hc
  | 1 => exact possPushforwardReal_suspectPossibilityDist_one_lt_zero

/-- Complete comparison for the three-suspect crime example: suspect `0` (red hat `0`) is the
strict unique mode individually under both `suspectPMF` and `suspectPossibilityDist`, yet additive
marginalization selects blue (`1`, probability `3/5 > 2/5`) whereas maxitive profiling preserves
red (`0`, possibility `1 > 3/4` and unnormalized profile `2/5 > 3/10`). -/
theorem three_suspect_probabilistic_vs_possibilistic_contrast :
    (∀ i : Fin 3, i ≠ 0 → suspectPMF i < suspectPMF 0) ∧
    (∀ i : Fin 3, i ≠ 0 → suspectPlausibility i < suspectPlausibility 0) ∧
    IsRealPossibilityDist suspectPossibilityDist ∧
    ((suspectPMF.map suspectHatColor) 0 = 2 / 5 ∧
      (suspectPMF.map suspectHatColor) 1 = 3 / 5 ∧
      (suspectPMF.map suspectHatColor) 0 < (suspectPMF.map suspectHatColor) 1) ∧
    (possPushforwardReal suspectHatColor suspectPlausibility 0 = 2 / 5 ∧
      possPushforwardReal suspectHatColor suspectPlausibility 1 = 3 / 10 ∧
      possPushforwardReal suspectHatColor suspectPlausibility 1 <
        possPushforwardReal suspectHatColor suspectPlausibility 0) ∧
    (IsRealPossibilityDist (possPushforwardReal suspectHatColor suspectPossibilityDist) ∧
      possPushforwardReal suspectHatColor suspectPossibilityDist 0 = 1 ∧
      possPushforwardReal suspectHatColor suspectPossibilityDist 1 = 3 / 4 ∧
      possPushforwardReal suspectHatColor suspectPossibilityDist 1 <
        possPushforwardReal suspectHatColor suspectPossibilityDist 0) :=
  ⟨fun _ hi ↦ suspectPMF_strict_mode hi,
    fun _ hi ↦ suspectPlausibility_strict_mode hi,
    isRealPossibilityDist_suspectPossibilityDist,
    ⟨suspectPMF_map_suspectHatColor_zero, suspectPMF_map_suspectHatColor_one,
      suspectPMF_map_suspectHatColor_zero_lt_one⟩,
    ⟨possPushforwardReal_suspectPlausibility_zero, possPushforwardReal_suspectPlausibility_one,
      possPushforwardReal_suspectPlausibility_one_lt_zero⟩,
    ⟨isRealPossibilityDist_possPushforwardReal_suspectPossibilityDist,
      possPushforwardReal_suspectPossibilityDist_zero,
      possPushforwardReal_suspectPossibilityDist_one,
      possPushforwardReal_suspectPossibilityDist_one_lt_zero⟩⟩

end ThreeSuspects

/-! ### 2. Arbitrary-`n` amplification family and extreme probabilistic concentration -/

section ManySuspects

/-- Hat-color map on `Fin (n + 1)`: suspect `0` wears a red hat (`0`), while all `n` remaining
suspects `j.succ` share a blue hat (`1`). -/
def manySuspectHatColor (n : ℕ) : Fin (n + 1) → Fin 2 :=
  Fin.cases 0 (fun _ : Fin n ↦ 1)

/-- Definitional unfolding of `manySuspectHatColor`. -/
theorem manySuspectHatColor_def (n : ℕ) :
    manySuspectHatColor n = Fin.cases 0 (fun _ : Fin n ↦ 1) := rfl

@[simp, grind =] theorem manySuspectHatColor_zero (n : ℕ) :
    manySuspectHatColor n 0 = 0 := rfl

@[simp, grind =] theorem manySuspectHatColor_succ (n : ℕ) (j : Fin n) :
    manySuspectHatColor n j.succ = 1 :=
  Fin.cases_succ j

/-- On `Fin (n + 1)`, `manySuspectHatColor n i = 0` holds if and only if `i = 0`. -/
theorem manySuspectHatColor_eq_zero_iff {n : ℕ} {i : Fin (n + 1)} :
    manySuspectHatColor n i = 0 ↔ i = 0 := by
  cases i using Fin.cases with
  | zero => simp
  | succ j => simp

/-- On `Fin (n + 1)`, `manySuspectHatColor n i = 1` holds if and only if `i ≠ 0`. -/
theorem manySuspectHatColor_eq_one_iff {n : ℕ} {i : Fin (n + 1)} :
    manySuspectHatColor n i = 1 ↔ i ≠ 0 := by
  cases i using Fin.cases with
  | zero => simp
  | succ j => simp

/-- Whenever `0 < n`, `manySuspectHatColor n` is surjective onto `Fin 2`. -/
theorem surjective_manySuspectHatColor {n : ℕ} (hn : 0 < n) :
    Function.Surjective (manySuspectHatColor n)
  | 0 => ⟨0, rfl⟩
  | 1 => ⟨(⟨0, hn⟩ : Fin n).succ, manySuspectHatColor_succ n ⟨0, hn⟩⟩

/-- Whenever `2 ≤ n`, `manySuspectHatColor n` is non-injective since all `n` secondary suspects
share hat color `1`. -/
theorem not_injective_manySuspectHatColor {n : ℕ} (hn : 2 ≤ n) :
    ¬ Function.Injective (manySuspectHatColor n) := by
  intro h
  let j₀ : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨1, by omega⟩
  have heq : j₀.succ = j₁.succ :=
    h ((manySuspectHatColor_succ n j₀).trans (manySuspectHatColor_succ n j₁).symm)
  have h01 : (0 : ℕ) = 1 := Fin.val_eq_of_eq (Fin.succ_inj.mp heq)
  exact Nat.zero_ne_one h01

/-- At `n = 2`, `manySuspectHatColor 2` recovers the three-suspect map `suspectHatColor`. -/
theorem manySuspectHatColor_two : manySuspectHatColor 2 = suspectHatColor := by
  ext i
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

/-- Probability mass function on `Fin (n + 1)` assigning probability `p₀` to main suspect `0` and
probability `q` to each of the `n` secondary suspects `j.succ`. -/
noncomputable def manySuspectPMF (n : ℕ) (p₀ q : ℝ≥0) (hsum : p₀ + n • q = 1) :
    PMF (Fin (n + 1)) :=
  PMF.ofFintype (Fin.cases (p₀ : ℝ≥0∞) (fun _ : Fin n ↦ (q : ℝ≥0∞))) (by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    exact_mod_cast hsum)

/-- Definitional unfolding of `manySuspectPMF`. -/
theorem manySuspectPMF_def (n : ℕ) (p₀ q : ℝ≥0) (hsum : p₀ + n • q = 1) :
    manySuspectPMF n p₀ q hsum =
      PMF.ofFintype (Fin.cases (p₀ : ℝ≥0∞) (fun _ : Fin n ↦ (q : ℝ≥0∞))) (by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cases_zero, Fin.cases_succ, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin]
        exact_mod_cast hsum) := rfl

@[simp, grind =] theorem manySuspectPMF_zero (n : ℕ) (p₀ q : ℝ≥0) (hsum : p₀ + n • q = 1) :
    manySuspectPMF n p₀ q hsum 0 = p₀ := by
  rw [manySuspectPMF_def]; simp

@[simp, grind =] theorem manySuspectPMF_succ (n : ℕ) (p₀ q : ℝ≥0) (hsum : p₀ + n • q = 1)
    (j : Fin n) : manySuspectPMF n p₀ q hsum j.succ = q := by
  rw [manySuspectPMF_def]; simp

/-- Every secondary suspect `i ≠ 0` has probability `q` under `manySuspectPMF`. -/
theorem manySuspectPMF_of_ne_zero {n : ℕ} {p₀ q : ℝ≥0} (hsum : p₀ + n • q = 1)
    {i : Fin (n + 1)} (hi : i ≠ 0) :
    manySuspectPMF n p₀ q hsum i = q := by
  cases i using Fin.cases with
  | zero => exact absurd rfl hi
  | succ j => exact manySuspectPMF_succ n p₀ q hsum j

/-- Real-valued plausibility profile on `Fin (n + 1)` assigning `p₀` to `0` and `q` to each
secondary suspect `j.succ`. -/
def manySuspectPlausibility (n : ℕ) (p₀ q : ℝ) : Fin (n + 1) → ℝ :=
  Fin.cases p₀ (fun _ : Fin n ↦ q)

/-- Definitional unfolding of `manySuspectPlausibility`. -/
theorem manySuspectPlausibility_def (n : ℕ) (p₀ q : ℝ) :
    manySuspectPlausibility n p₀ q = Fin.cases p₀ (fun _ : Fin n ↦ q) := rfl

@[simp, grind =] theorem manySuspectPlausibility_zero (n : ℕ) (p₀ q : ℝ) :
    manySuspectPlausibility n p₀ q 0 = p₀ := rfl

@[simp, grind =] theorem manySuspectPlausibility_succ (n : ℕ) (p₀ q : ℝ) (j : Fin n) :
    manySuspectPlausibility n p₀ q j.succ = q :=
  Fin.cases_succ j

/-- Every secondary suspect `i ≠ 0` has plausibility `q` under `manySuspectPlausibility`. -/
theorem manySuspectPlausibility_of_ne_zero {n : ℕ} {p₀ q : ℝ} {i : Fin (n + 1)} (hi : i ≠ 0) :
    manySuspectPlausibility n p₀ q i = q := by
  cases i using Fin.cases with
  | zero => exact absurd rfl hi
  | succ j => exact manySuspectPlausibility_succ n p₀ q j

/-- At `n = 2`, `p₀ = 2 / 5`, and `q = 3 / 10`, `manySuspectPlausibility` recovers
`suspectPlausibility`. -/
theorem manySuspectPlausibility_two :
    manySuspectPlausibility 2 (2 / 5) (3 / 10) = suspectPlausibility := by
  ext i
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

/-- Whenever `q < p₀`, suspect `0` is the strict unique mode of `manySuspectPMF`. -/
theorem manySuspectPMF_strict_mode {n : ℕ} {p₀ q : ℝ≥0} (hsum : p₀ + n • q = 1) (hqp : q < p₀)
    {i : Fin (n + 1)} (hi : i ≠ 0) :
    manySuspectPMF n p₀ q hsum i < manySuspectPMF n p₀ q hsum 0 := by
  rw [manySuspectPMF_of_ne_zero hsum hi, manySuspectPMF_zero]
  exact_mod_cast hqp

/-- Whenever `q < p₀`, suspect `0` is the strict unique mode of `manySuspectPlausibility`. -/
theorem manySuspectPlausibility_strict_mode {n : ℕ} {p₀ q : ℝ} (hqp : q < p₀)
    {i : Fin (n + 1)} (hi : i ≠ 0) :
    manySuspectPlausibility n p₀ q i < manySuspectPlausibility n p₀ q 0 := by
  rw [manySuspectPlausibility_of_ne_zero hi, manySuspectPlausibility_zero]
  exact hqp

/-- Marginal probability of red (`0`) under `(manySuspectPMF n p₀ q hsum).map` along
`manySuspectHatColor n` equals `p₀`. -/
@[grind =] theorem manySuspectPMF_map_manySuspectHatColor_zero
    (n : ℕ) (p₀ q : ℝ≥0) (hsum : p₀ + n • q = 1) :
    ((manySuspectPMF n p₀ q hsum).map (manySuspectHatColor n)) 0 = p₀ := by
  rw [PMF.map_apply, tsum_fintype, Fin.sum_univ_succ]
  simp

/-- Marginal probability of blue (`1`) under
`(manySuspectPMF n p₀ q hsum).map (manySuspectHatColor n)` equals `n • (q : ℝ≥0∞)`. -/
@[grind =] theorem manySuspectPMF_map_manySuspectHatColor_one
    (n : ℕ) (p₀ q : ℝ≥0) (hsum : p₀ + n • q = 1) :
    ((manySuspectPMF n p₀ q hsum).map (manySuspectHatColor n)) 1 = n • (q : ℝ≥0∞) := by
  rw [PMF.map_apply, tsum_fintype, Fin.sum_univ_succ]
  simp

/-- Possibilistic profile of red (`0`) under `manySuspectHatColor n` equals `p₀`. -/
@[simp, grind =] theorem possPushforwardReal_manySuspectPlausibility_zero
    (n : ℕ) (p₀ q : ℝ) :
    possPushforwardReal (manySuspectHatColor n) (manySuspectPlausibility n p₀ q) 0 = p₀ := by
  rw [possPushforwardReal_apply]
  have himg : (manySuspectPlausibility n p₀ q '' {i : Fin (n + 1) | manySuspectHatColor n i = 0}) =
      {p₀} := by
    ext y; constructor
    · rintro ⟨i, hi, rfl⟩
      have hi0 : i = 0 := manySuspectHatColor_eq_zero_iff.mp hi
      subst hi0; rfl
    · rintro rfl; exact ⟨0, by simp, rfl⟩
  rw [himg, csSup_singleton]

/-- When `0 < n`, the possibilistic profile of blue (`1`) under `manySuspectHatColor n` equals
`q`. -/
@[simp, grind =] theorem possPushforwardReal_manySuspectPlausibility_one
    {n : ℕ} (hn : 0 < n) (p₀ q : ℝ) :
    possPushforwardReal (manySuspectHatColor n) (manySuspectPlausibility n p₀ q) 1 = q := by
  rw [possPushforwardReal_apply]
  have himg : (manySuspectPlausibility n p₀ q '' {i : Fin (n + 1) | manySuspectHatColor n i = 1}) =
      {q} := by
    ext y; constructor
    · rintro ⟨i, hi, rfl⟩
      exact manySuspectPlausibility_of_ne_zero (manySuspectHatColor_eq_one_iff.mp hi)
    · intro hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨(⟨0, hn⟩ : Fin n).succ, manySuspectHatColor_succ n ⟨0, hn⟩,
        manySuspectPlausibility_succ n p₀ y ⟨0, hn⟩⟩
  rw [himg, csSup_singleton]

/-- General `(n + 1)`-suspect mode-reversal theorem: whenever `0 < n`, `q < p₀`,
`p₀ + n • q = 1`, and `p₀ < n • q`, suspect `0` is the strict unique individual mode, possibilistic
profiling strictly prefers red (`0`), and probabilistic marginalization strictly prefers blue
(`1`). -/
theorem manySuspect_probabilistic_vs_possibilistic_reversal
    {n : ℕ} (hn : 0 < n) {p₀ q : ℝ≥0} (hqp : q < p₀) (hsum : p₀ + n • q = 1)
    (hpnq : p₀ < n • q) :
    (∀ i : Fin (n + 1), i ≠ 0 → manySuspectPMF n p₀ q hsum i < manySuspectPMF n p₀ q hsum 0) ∧
    (∀ i : Fin (n + 1), i ≠ 0 →
      manySuspectPlausibility n (p₀ : ℝ) (q : ℝ) i <
        manySuspectPlausibility n (p₀ : ℝ) (q : ℝ) 0) ∧
    (((manySuspectPMF n p₀ q hsum).map (manySuspectHatColor n)) 0 = p₀ ∧
      ((manySuspectPMF n p₀ q hsum).map (manySuspectHatColor n)) 1 = n • (q : ℝ≥0∞) ∧
      ((manySuspectPMF n p₀ q hsum).map (manySuspectHatColor n)) 0 <
        ((manySuspectPMF n p₀ q hsum).map (manySuspectHatColor n)) 1) ∧
    (possPushforwardReal (manySuspectHatColor n) (manySuspectPlausibility n (p₀ : ℝ) (q : ℝ)) 0 =
        p₀ ∧
      possPushforwardReal (manySuspectHatColor n) (manySuspectPlausibility n (p₀ : ℝ) (q : ℝ)) 1 =
        q ∧
      possPushforwardReal (manySuspectHatColor n) (manySuspectPlausibility n (p₀ : ℝ) (q : ℝ)) 1 <
        possPushforwardReal (manySuspectHatColor n)
          (manySuspectPlausibility n (p₀ : ℝ) (q : ℝ)) 0) := by
  refine ⟨fun _ hi ↦ manySuspectPMF_strict_mode hsum hqp hi,
    fun _ hi ↦ manySuspectPlausibility_strict_mode (by exact_mod_cast hqp) hi,
    ⟨manySuspectPMF_map_manySuspectHatColor_zero n p₀ q hsum,
      manySuspectPMF_map_manySuspectHatColor_one n p₀ q hsum, ?_⟩,
    ⟨possPushforwardReal_manySuspectPlausibility_zero n p₀ q,
      possPushforwardReal_manySuspectPlausibility_one hn p₀ q, ?_⟩⟩
  · rw [manySuspectPMF_map_manySuspectHatColor_zero, manySuspectPMF_map_manySuspectHatColor_one]
    exact_mod_cast hpnq
  · rw [possPushforwardReal_manySuspectPlausibility_one hn,
      possPushforwardReal_manySuspectPlausibility_zero]
    exact_mod_cast hqp

/-- For every `ε : ℝ≥0` with `0 < ε` and `ε < 1`, there exist `n > 0` secondary suspects of common
individual weight `0 < q < ε` with `ε + n • q = 1` such that suspect `0` is the strict unique
individual mode, possibilistic profiling evaluates to `(ε, q)` (`q < ε`), and probabilistic
marginalization assigns exact mass `1 - ε` to blue (`1`). -/
theorem exists_manySuspect_concentration_of_lt_one {ε : ℝ≥0} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (n : ℕ) (q : ℝ≥0) (hsum : ε + n • q = 1),
      0 < n ∧ 0 < q ∧ q < ε ∧
      (∀ i : Fin (n + 1), i ≠ 0 → manySuspectPMF n ε q hsum i < manySuspectPMF n ε q hsum 0) ∧
      possPushforwardReal (manySuspectHatColor n) (manySuspectPlausibility n (ε : ℝ) (q : ℝ)) 0 =
        ε ∧
      possPushforwardReal (manySuspectHatColor n) (manySuspectPlausibility n (ε : ℝ) (q : ℝ)) 1 =
        q ∧
      ((manySuspectPMF n ε q hsum).map (manySuspectHatColor n)) 0 = ε ∧
      ((manySuspectPMF n ε q hsum).map (manySuspectHatColor n)) 1 = ((1 - ε : ℝ≥0) : ℝ≥0∞) := by
  have hε0_real : (0 : ℝ) < ε := by exact_mod_cast hε0
  have hε1_real : (ε : ℝ) < 1 := by exact_mod_cast hε1
  obtain ⟨n, hn_gt⟩ := exists_nat_gt ((1 - (ε : ℝ)) / (ε : ℝ))
  have hdiv_pos : 0 < (1 - (ε : ℝ)) / (ε : ℝ) := div_pos (sub_pos.mpr hε1_real) hε0_real
  have hn_pos_real : (0 : ℝ) < n := hdiv_pos.trans hn_gt
  have hn : 0 < n := Nat.cast_pos.mp hn_pos_real
  let q : ℝ≥0 := (1 - ε) / n
  have hsub_pos : (0 : ℝ≥0) < 1 - ε := tsub_pos_of_lt hε1
  have hq0 : 0 < q := div_pos hsub_pos (Nat.cast_pos.mpr hn)
  have hq_lt : q < ε := by
    rw [← NNReal.coe_lt_coe]
    change ((1 - ε : ℝ≥0) : ℝ) / (n : ℝ) < (ε : ℝ)
    rw [NNReal.coe_sub hε1.le, NNReal.coe_one, div_lt_iff₀ hn_pos_real]
    exact (div_lt_iff₀ hε0_real).mp hn_gt |>.trans_eq (mul_comm _ _)
  have hnq : n • q = 1 - ε := by
    rw [nsmul_eq_mul]
    exact mul_div_cancel₀ (1 - ε) (Nat.cast_ne_zero.mpr hn.ne')
  have hsum : ε + n • q = 1 := by
    rw [hnq]
    exact add_tsub_cancel_of_le hε1.le
  refine ⟨n, q, hsum, hn, hq0, hq_lt,
    fun _ hi ↦ manySuspectPMF_strict_mode hsum hq_lt hi,
    possPushforwardReal_manySuspectPlausibility_zero n ε q,
    possPushforwardReal_manySuspectPlausibility_one hn ε q,
    manySuspectPMF_map_manySuspectHatColor_zero n ε q hsum, ?_⟩
  rw [manySuspectPMF_map_manySuspectHatColor_one, ← ENNReal.coe_nsmul, hnq]

/-- Arbitrarily extreme separation between marginal probability and marginal possibility: for any
`ε : ℝ≥0` with `0 < ε` and `ε < 1 / 2`, one can choose `n > 0` secondary suspects of probability
`0 < q < ε` (`ε + n • q = 1`) so that suspect `0` is the strict unique individual mode and
possibilistic profiling strictly prefers red (`0`), while probabilistic marginalization concentrates
mass `1 - ε > ε` strictly on blue (`1`). -/
theorem exists_manySuspect_arbitrary_probabilistic_concentration
    {ε : ℝ≥0} (hε0 : 0 < ε) (hε_half : ε < 1 / 2) :
    ∃ (n : ℕ) (q : ℝ≥0) (hsum : ε + n • q = 1),
      0 < n ∧ 0 < q ∧ q < ε ∧
      (∀ i : Fin (n + 1), i ≠ 0 → manySuspectPMF n ε q hsum i < manySuspectPMF n ε q hsum 0) ∧
      possPushforwardReal (manySuspectHatColor n) (manySuspectPlausibility n (ε : ℝ) (q : ℝ)) 1 <
        possPushforwardReal (manySuspectHatColor n)
          (manySuspectPlausibility n (ε : ℝ) (q : ℝ)) 0 ∧
      ((manySuspectPMF n ε q hsum).map (manySuspectHatColor n)) 0 = ε ∧
      ((manySuspectPMF n ε q hsum).map (manySuspectHatColor n)) 1 = ((1 - ε : ℝ≥0) : ℝ≥0∞) ∧
      ((manySuspectPMF n ε q hsum).map (manySuspectHatColor n)) 0 <
        ((manySuspectPMF n ε q hsum).map (manySuspectHatColor n)) 1 := by
  have hε1 : ε < 1 := hε_half.trans (by
    rw [← NNReal.coe_lt_coe]; push_cast; norm_num)
  obtain ⟨n, q, hsum, hn, hq0, hq_lt, hmode, hp0, hp1, hm0, hm1⟩ :=
    exists_manySuspect_concentration_of_lt_one hε0 hε1
  refine ⟨n, q, hsum, hn, hq0, hq_lt, hmode, ?_, hm0, hm1, ?_⟩
  · rw [hp1, hp0]; exact_mod_cast hq_lt
  · rw [hm0, hm1]
    have hlt_sub : ε < 1 - ε := by
      rw [← NNReal.coe_lt_coe, NNReal.coe_sub hε1.le, NNReal.coe_one]
      have hh : (ε : ℝ) < 1 / 2 := by exact_mod_cast hε_half
      linarith
    exact_mod_cast hlt_sub

end ManySuspects

/-! ### 3. Representation of ignorance: flat priors under non-injective changes of variable -/

section PriorIgnorance

/-- On any nonempty type `X`, the constant unit profile `fun _ : X ↦ (1 : ℝ)` is a normalized real
point possibility distribution representing vacuous prior ignorance. -/
theorem isRealPossibilityDist_flat_prior (X : Type*) [Nonempty X] :
    IsRealPossibilityDist (fun _ : X ↦ (1 : ℝ)) := by
  rw [isRealPossibilityDist_iff, Set.range_const, csSup_singleton]
  exact ⟨fun _ ↦ zero_le_one, bddAbove_singleton, rfl⟩

/-- Possibilistic flat-prior preservation on `Set.range T`: for any map `T : X → Y`, any `c : ℝ`,
and any `t ∈ Set.range T`, profiling the constant function `fun _ ↦ c` yields `c` at `t`. -/
theorem possPushforwardReal_flat_prior_on_range {X Y : Type*} (T : X → Y) (c : ℝ)
    {t : Y} (ht : t ∈ Set.range T) :
    possPushforwardReal T (fun _ ↦ c) t = c :=
  possPushforwardReal_const_of_mem_range ht c

/-- Global possibilistic flat-prior preservation under surjections: if `T : X → Y` is surjective,
profiling `fun _ : X ↦ c` produces `fun _ : Y ↦ c` identically across `Y` regardless of fiber
multiplicities. -/
theorem possPushforwardReal_flat_prior_of_surjective {X Y : Type*} {T : X → Y}
    (hT : Function.Surjective T) (c : ℝ) :
    possPushforwardReal T (fun _ ↦ c) = fun _ ↦ c :=
  possPushforwardReal_const_of_surjective hT c

/-- Normalized flat-prior possibility preservation: for any surjective (even non-injective) map
`T : X → Y` on `[Nonempty X]`, pushing forward `fun _ : X ↦ (1 : ℝ)` yields `fun _ : Y ↦ (1 : ℝ)`,
which remains a normalized real point possibility distribution on `Y`. -/
theorem isRealPossibilityDist_possPushforwardReal_flat_prior_of_surjective {X Y : Type*}
    [Nonempty X] {T : X → Y} (hT : Function.Surjective T) :
    possPushforwardReal T (fun _ : X ↦ (1 : ℝ)) = (fun _ : Y ↦ 1) ∧
      IsRealPossibilityDist (possPushforwardReal T (fun _ : X ↦ (1 : ℝ))) :=
  ⟨possPushforwardReal_const_of_surjective hT 1,
    (isRealPossibilityDist_flat_prior X).possPushforwardReal T⟩

/-- Exact fiber-cardinality formula for the pushforward of `uniformPMF X` along any map
`T : X → Y`: the marginal probability of `t : Y` equals `#{x : X | T x = t} / |X|`. -/
theorem uniformPMF_map_apply {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq Y]
    (T : X → Y) (t : Y) :
    ((uniformPMF X).map T) t =
      (Finset.univ.filter fun x : X ↦ T x = t).card / Fintype.card X := by
  calc
    ((uniformPMF X).map T) t
        = ∑ x : X, @ite _ (t = T x) (Classical.propDecidable _) (uniformPMF X x) 0 := by
            rw [PMF.map_apply, tsum_fintype]
    _ = ∑ x : X, if T x = t then (Fintype.card X : ℝ≥0∞)⁻¹ else 0 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hx : T x = t
          · simp [hx]
          · simp [hx, Ne.symm hx]
    _ = (Finset.univ.filter fun x : X ↦ T x = t).card / Fintype.card X := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Exact characterization of when a discrete uniform prior remains flat on `Set.range T` after
marginalization: `(uniformPMF X).map T` is constant on `Set.range T` if and only if all nonempty
fibers of `T` have identical cardinality. -/
theorem uniformPMF_map_const_on_range_iff {X Y : Type*} [Fintype X] [Nonempty X] [DecidableEq Y]
    (T : X → Y) :
    (∃ c : ℝ≥0∞, ∀ t ∈ Set.range T, ((uniformPMF X).map T) t = c) ↔
      ∀ t₁ ∈ Set.range T, ∀ t₂ ∈ Set.range T,
        (Finset.univ.filter fun x : X ↦ T x = t₁).card =
          (Finset.univ.filter fun x : X ↦ T x = t₂).card := by
  have hcard0 : (Fintype.card X : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard_top : (Fintype.card X : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (Fintype.card X)
  constructor
  · rintro ⟨c, hc⟩ t₁ ht₁ t₂ ht₂
    have heq : ((uniformPMF X).map T) t₁ = ((uniformPMF X).map T) t₂ :=
      (hc t₁ ht₁).trans (hc t₂ ht₂).symm
    rw [uniformPMF_map_apply, uniformPMF_map_apply] at heq
    have hnat :
        ((Finset.univ.filter fun x : X ↦ T x = t₁).card : ℝ≥0∞) =
          ((Finset.univ.filter fun x : X ↦ T x = t₂).card : ℝ≥0∞) := by
      calc
        ((Finset.univ.filter fun x : X ↦ T x = t₁).card : ℝ≥0∞)
            = ((Finset.univ.filter fun x : X ↦ T x = t₁).card / Fintype.card X) *
                Fintype.card X := (ENNReal.div_mul_cancel hcard0 hcard_top).symm
        _ = ((Finset.univ.filter fun x : X ↦ T x = t₂).card / Fintype.card X) *
              Fintype.card X := by rw [heq]
        _ = ((Finset.univ.filter fun x : X ↦ T x = t₂).card : ℝ≥0∞) :=
              ENNReal.div_mul_cancel hcard0 hcard_top
    exact Nat.cast_injective hnat
  · intro hfib
    obtain ⟨x₀⟩ := ‹Nonempty X›
    refine ⟨((uniformPMF X).map T) (T x₀), fun t ht ↦ ?_⟩
    rw [uniformPMF_map_apply, uniformPMF_map_apply, hfib t ht (T x₀) ⟨x₀, rfl⟩]

/-- Non-preservation of probabilistic ignorance under cardinality-incompatible surjections: if
`T : X → Y` is surjective and `Fintype.card Y` does not divide `Fintype.card X`, then the pushed
forward uniform distribution `(uniformPMF X).map T` is not constant on `Y`. -/
theorem not_const_uniformPMF_map_of_surjective_not_dvd {X Y : Type*}
    [Fintype X] [Nonempty X] [Fintype Y] {T : X → Y}
    (hT : Function.Surjective T) (hndvd : ¬ (Fintype.card Y ∣ Fintype.card X)) :
    ¬ ∃ c : ℝ≥0∞, ∀ t : Y, ((uniformPMF X).map T) t = c := by
  classical
  rintro ⟨c, hc⟩
  have hfib := (uniformPMF_map_const_on_range_iff T).mp ⟨c, fun t _ ↦ hc t⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let k := (Finset.univ.filter fun x : X ↦ T x = T x₀).card
  have hall : ∀ t : Y, (Finset.univ.filter fun x : X ↦ T x = t).card = k :=
    fun t ↦ hfib t (hT t) (T x₀) ⟨x₀, rfl⟩
  have hpart : Fintype.card X = Fintype.card Y * k := by
    calc
      Fintype.card X = (Finset.univ : Finset X).card := Finset.card_univ.symm
      _ = ∑ t ∈ (Finset.univ : Finset Y), (Finset.univ.filter fun x : X ↦ T x = t).card :=
            Finset.card_eq_sum_card_fiberwise fun x _ ↦ Finset.mem_univ (T x)
      _ = ∑ _t ∈ (Finset.univ : Finset Y), k := Finset.sum_congr rfl fun t _ ↦ hall t
      _ = Fintype.card Y * k := by simp
  exact hndvd ⟨k, hpart⟩

/-- General ignorance contrast under any surjective map `T : X → Y` with `|Y| ∤ |X|`: the flat
prior possibility `fun _ : X ↦ (1 : ℝ)` pushes forward to the normalized flat prior possibility
`fun _ : Y ↦ (1 : ℝ)`, whereas `(uniformPMF X).map T` cannot be constant on `Y`. -/
theorem surjective_not_dvd_probabilistic_vs_possibilistic_ignorance {X Y : Type*}
    [Fintype X] [Nonempty X] [Fintype Y] {T : X → Y}
    (hT : Function.Surjective T) (hndvd : ¬ (Fintype.card Y ∣ Fintype.card X)) :
    possPushforwardReal T (fun _ : X ↦ (1 : ℝ)) = (fun _ : Y ↦ 1) ∧
      IsRealPossibilityDist (possPushforwardReal T (fun _ : X ↦ (1 : ℝ))) ∧
      ¬ ∃ c : ℝ≥0∞, ∀ t : Y, ((uniformPMF X).map T) t = c :=
  ⟨possPushforwardReal_const_of_surjective hT 1,
    (isRealPossibilityDist_flat_prior X).possPushforwardReal T,
    not_const_uniformPMF_map_of_surjective_not_dvd hT hndvd⟩

/-- Under `uniformPMF (Fin 3)`, the marginal probability of red (`0`) along `suspectHatColor` is
`1 / 3`. -/
@[grind =] theorem uniformPMF_map_suspectHatColor_zero :
    ((uniformPMF (Fin 3)).map suspectHatColor) 0 = 1 / 3 := by
  rw [uniformPMF_map_apply]
  have hcard : (Finset.univ.filter fun x : Fin 3 ↦ suspectHatColor x = 0).card = 1 := by decide
  rw [hcard, Fintype.card_fin]
  norm_num

/-- Under `uniformPMF (Fin 3)`, the marginal probability of blue (`1`) along `suspectHatColor` is
`2 / 3`. -/
@[grind =] theorem uniformPMF_map_suspectHatColor_one :
    ((uniformPMF (Fin 3)).map suspectHatColor) 1 = 2 / 3 := by
  rw [uniformPMF_map_apply]
  have hcard : (Finset.univ.filter fun x : Fin 3 ↦ suspectHatColor x = 1).card = 2 := by decide
  rw [hcard, Fintype.card_fin]
  norm_num

/-- Pushing forward `uniformPMF (Fin 3)` along `suspectHatColor` assigns strictly different
probabilities `1/3 ≠ 2/3` to red and blue hats. -/
theorem uniformPMF_map_suspectHatColor_zero_ne_one :
    ((uniformPMF (Fin 3)).map suspectHatColor) 0 ≠
      ((uniformPMF (Fin 3)).map suspectHatColor) 1 := by
  rw [uniformPMF_map_suspectHatColor_zero, uniformPMF_map_suspectHatColor_one]
  have h1 : (1 / 3 : ℝ≥0∞) = ((1 / 3 : ℝ≥0) : ℝ≥0∞) := by simp
  have h2 : (2 / 3 : ℝ≥0∞) = ((2 / 3 : ℝ≥0) : ℝ≥0∞) := by simp
  rw [h1, h2]
  intro h
  have hreal : (((1 / 3 : ℝ≥0) : ℝ)) = (((2 / 3 : ℝ≥0) : ℝ)) :=
    congrArg NNReal.toReal (ENNReal.coe_injective h)
  push_cast at hreal
  norm_num at hreal

/-- `(uniformPMF (Fin 3)).map suspectHatColor` is not constant on `Fin 2`. -/
theorem not_const_uniformPMF_map_suspectHatColor :
    ¬ ∃ c : ℝ≥0∞, ∀ t : Fin 2, ((uniformPMF (Fin 3)).map suspectHatColor) t = c :=
  not_const_uniformPMF_map_of_surjective_not_dvd surjective_suspectHatColor (by decide)

/-- Pushing forward the flat prior possibility `fun _ : Fin 3 ↦ (1 : ℝ)` along `suspectHatColor`
preserves the flat prior `fun _ : Fin 2 ↦ (1 : ℝ)`. -/
@[simp, grind =] theorem possPushforwardReal_suspectHatColor_flat_one :
    possPushforwardReal suspectHatColor (fun _ : Fin 3 ↦ (1 : ℝ)) = fun _ : Fin 2 ↦ 1 :=
  possPushforwardReal_const_of_surjective surjective_suspectHatColor 1

/-- Concrete three-suspect ignorance contrast: under `suspectHatColor : Fin 3 → Fin 2`, the
uniform prior probability splits asymmetrically into `(1/3, 2/3)`, whereas the normalized flat
prior possibility remains identically `1` on `Fin 2`. -/
theorem suspectHatColor_flat_prior_ignorance_contrast :
    ((uniformPMF (Fin 3)).map suspectHatColor) 0 = 1 / 3 ∧
      ((uniformPMF (Fin 3)).map suspectHatColor) 1 = 2 / 3 ∧
      ((uniformPMF (Fin 3)).map suspectHatColor) 0 ≠
        ((uniformPMF (Fin 3)).map suspectHatColor) 1 ∧
      possPushforwardReal suspectHatColor (fun _ : Fin 3 ↦ (1 : ℝ)) = (fun _ : Fin 2 ↦ 1) ∧
      IsRealPossibilityDist (possPushforwardReal suspectHatColor (fun _ : Fin 3 ↦ (1 : ℝ))) :=
  ⟨uniformPMF_map_suspectHatColor_zero,
    uniformPMF_map_suspectHatColor_one,
    uniformPMF_map_suspectHatColor_zero_ne_one,
    possPushforwardReal_suspectHatColor_flat_one,
    (isRealPossibilityDist_flat_prior (Fin 3)).possPushforwardReal suspectHatColor⟩

end PriorIgnorance

end Papers.arxiv_1801_04369
