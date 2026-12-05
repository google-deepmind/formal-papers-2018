module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Motamed, Daniel Appelo,
   "Wasserstein metric-driven Bayesian inversion with applications to signal processing",
   arXiv:1807.09682 (v3), https://arxiv.org/abs/1807.09682. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Probability.Quantile.Finite
import TauCeti.Probability.Quantile.Map

/-!
# Signal Preprocessing, Discrete CDFs, and Quadratic Wasserstein Distance

This module formalizes the signal preprocessing, discrete cumulative distribution functions,
quadratic Wasserstein distance representations, shift-translation identity, and
positivity-preserving scaling transformations from `arXiv:1807.09682v3` (Section 3, `sec:W2bayes`).

## Main declarations

- **Mass and normalization**: `signalMass`, `normalizeSignal`, `linearShiftNormalize`,
  `isWeightVec_normalizeSignal`, `isWeightVec_linearShiftNormalize`, `exists_pos_add_const`.
- **Discrete CDFs on `Fin N`**: `discreteCdf`, `prevDiscreteCdf`, monotonicity, `[0, 1]` bounds,
  endpoint identities, `cdf_finiteProbMeasure_eq_discreteCdf`, and quantile interval
  characterizations `quantile_finiteProbMeasure_eq_of_lt_le`,
  `quantile_finiteProbMeasure_eq_iff`.
- **Quadratic Wasserstein distance**: `discreteW2Sq`, nonnegativity, symmetry, vanishing
  characterization `discreteW2Sq_eq_zero_iff`, discrete coupling attainment
  `exists_isDiscreteCoupling_discreteW2Sq_eq`, quantile rearrangement formula
  `discreteW2Sq_eq_integral_quantile_sub`, piecewise-constant discrete CDF-quantile relation
  `discreteW2Sq_eq_sum_quantile`, and the exact shift-translation identity
  `wassersteinEDist_two_finiteProbMeasure_shift_toReal_sq`.
- **Five positivity scalings**: `linearScale`, `squareScale`, `expScale`, `absScale`, and
  `piecewiseLinExpScale`, with positivity, strict monotonicity, and exact injectivity
  characterizations (`injective_expScale_iff`, `not_injective_squareScale`,
  `not_injective_absScale`, `strictMono_piecewiseLinExpScale_iff`,
  `injective_piecewiseLinExpScale_iff`).
- **Non-vacuous benchmark witness**: `exists_oscillatory_finThree_discreteW2Sq`.

## Source correspondence

- `Revised_paper.tex` (`arXiv:1807.09682v3`, Section 3 `\label{sec:W2bayes}`, lines 301–444):
  - Positivity shift and unit-mass normalization (Eq. (2), `\eqref{tilde_fg}`, lines 324–332):
    `signalMass`, `normalizeSignal`, `linearShiftNormalize`, `isWeightVec_linearShiftNormalize`,
    `exists_pos_add_const`.
  - Discrete cumulative distribution functions (Eq. (3), `\eqref{FG}`, lines 335–342):
    `discreteCdf`, `prevDiscreteCdf`, `cdf_finiteProbMeasure_eq_discreteCdf`,
    `quantile_finiteProbMeasure_eq_iff`.
  - Discrete quadratic Wasserstein distance (Eq. (4), `\eqref{W2_distance}`, lines 346–360):
    `discreteW2Sq`, `discreteW2Sq_eq_integral_quantile_sub`, `discreteW2Sq_eq_sum_setIntegral_Ioc`,
    `discreteW2Sq_eq_sum_quantile`.
  - Convexity under shift translation (lines 391–393, 405–416):
    `wassersteinEDist_two_finiteProbMeasure_shift_toReal_sq`,
    `strictConvexOn_univ_shift_wassersteinEDist_two_sq`.
  - Five positivity scalings (lines 429–443): `linearScale`, `squareScale`, `expScale`,
    `absScale`, `piecewiseLinExpScale`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_1807_09682

/-! ### 1. Signal mass, positivity shift, and unit-mass normalization -/

section Normalization

variable {ι : Type*} [Fintype ι]

/-- Total mass `∑ i, f i` of a finite discrete-time signal `f : ι → ℝ`. -/
@[expose] def signalMass (f : ι → ℝ) : ℝ :=
  ∑ i, f i

/-- Definitional equation for `signalMass`. -/
theorem signalMass_def (f : ι → ℝ) : signalMass f = ∑ i, f i :=
  rfl

/-- Total mass is additive in the signal. -/
theorem signalMass_add (f g : ι → ℝ) :
    signalMass (fun i ↦ f i + g i) = signalMass f + signalMass g := by
  simp only [signalMass_def, Finset.sum_add_distrib]

/-- Total mass is homogeneous under scalar multiplication. -/
theorem signalMass_smul (a : ℝ) (f : ι → ℝ) :
    signalMass (fun i ↦ a * f i) = a * signalMass f := by
  simp only [signalMass_def, ← Finset.mul_sum]

/-- Total mass of a constant signal equals `(Fintype.card ι : ℝ) * c`. -/
theorem signalMass_const (c : ℝ) :
    signalMass (fun _ : ι ↦ c) = (Fintype.card ι : ℝ) * c := by
  simp only [signalMass_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- General scaling-and-normalization of a discrete signal `f : ι → ℝ` via a map `φ : ℝ → ℝ`:
`i ↦ φ (f i) / ∑ j, φ (f j)`. -/
@[expose] def normalizeSignal (φ : ℝ → ℝ) (f : ι → ℝ) (i : ι) : ℝ :=
  φ (f i) / ∑ j, φ (f j)

/-- Definitional equation for `normalizeSignal`. -/
theorem normalizeSignal_def (φ : ℝ → ℝ) (f : ι → ℝ) :
    normalizeSignal φ f = fun i ↦ φ (f i) / ∑ j, φ (f j) :=
  rfl

/-- Pointwise evaluation of `normalizeSignal`. -/
@[simp, grind =]
theorem normalizeSignal_apply (φ : ℝ → ℝ) (f : ι → ℝ) (i : ι) :
    normalizeSignal φ f i = φ (f i) / ∑ j, φ (f j) :=
  rfl

/-- Expresses `normalizeSignal` in terms of `signalMass`. -/
theorem normalizeSignal_eq_div_signalMass (φ : ℝ → ℝ) (f : ι → ℝ) (i : ι) :
    normalizeSignal φ f i = φ (f i) / signalMass (fun j ↦ φ (f j)) :=
  rfl

/-- Every entry of `normalizeSignal φ f` is nonnegative when `φ (f j) ≥ 0` for all `j`. -/
theorem normalizeSignal_nonneg (φ : ℝ → ℝ) (f : ι → ℝ) (hnonneg : ∀ j, 0 ≤ φ (f j)) (i : ι) :
    0 ≤ normalizeSignal φ f i :=
  div_nonneg (hnonneg i) (Finset.sum_nonneg fun j _ ↦ hnonneg j)

/-- An entry of `normalizeSignal φ f` is strictly positive when `φ (f i) > 0` and the total scaled
mass is positive. -/
theorem normalizeSignal_pos (φ : ℝ → ℝ) (f : ι → ℝ) {i : ι} (hi : 0 < φ (f i))
    (hsum : 0 < ∑ j, φ (f j)) : 0 < normalizeSignal φ f i :=
  div_pos hi hsum

/-- The entries of `normalizeSignal φ f` sum to `1` whenever the total scaled mass is nonzero. -/
theorem sum_normalizeSignal (φ : ℝ → ℝ) (f : ι → ℝ) (hsum : ∑ j, φ (f j) ≠ 0) :
    ∑ i, normalizeSignal φ f i = 1 := by
  simp only [normalizeSignal_apply, ← Finset.sum_div, div_self hsum]

/-- A scaled-and-normalized signal `normalizeSignal φ f` is a valid weight vector whenever all
scaled entries are nonnegative and their sum is strictly positive. -/
theorem isWeightVec_normalizeSignal (φ : ℝ → ℝ) (f : ι → ℝ) (hnonneg : ∀ i, 0 ≤ φ (f i))
    (hsum : 0 < ∑ i, φ (f i)) :
    MeasureTheory.IsWeightVec (normalizeSignal φ f) :=
  ⟨fun i ↦ normalizeSignal_nonneg φ f hnonneg i, sum_normalizeSignal φ f hsum.ne'⟩

/-- A scaled-and-normalized signal `normalizeSignal φ f` is a valid weight vector when all scaled
entries are nonnegative and at least one entry is strictly positive. -/
theorem isWeightVec_normalizeSignal_of_exists_pos (φ : ℝ → ℝ) (f : ι → ℝ)
    (hnonneg : ∀ i, 0 ≤ φ (f i)) (hex : ∃ i, 0 < φ (f i)) :
    MeasureTheory.IsWeightVec (normalizeSignal φ f) := by
  obtain ⟨i₀, hi₀⟩ := hex
  have hsum : 0 < ∑ i, φ (f i) :=
    Finset.sum_pos' (fun i _ ↦ hnonneg i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
  exact isWeightVec_normalizeSignal φ f hnonneg hsum

/-- On a nonempty index type, `normalizeSignal φ f` is a valid weight vector whenever `φ (f i) > 0`
for every `i`. -/
theorem isWeightVec_normalizeSignal_of_pos [Nonempty ι] (φ : ℝ → ℝ) (f : ι → ℝ)
    (hpos : ∀ i, 0 < φ (f i)) :
    MeasureTheory.IsWeightVec (normalizeSignal φ f) :=
  isWeightVec_normalizeSignal φ f (fun i ↦ (hpos i).le)
    (Finset.sum_pos (fun i _ ↦ hpos i) Finset.univ_nonempty)

/-- Linear positivity shift and unit-mass normalization of a discrete signal `f : ι → ℝ`:
`i ↦ (f i + c) / ∑ j, (f j + c)`. -/
@[expose] def linearShiftNormalize (c : ℝ) (f : ι → ℝ) (i : ι) : ℝ :=
  (f i + c) / ∑ j, (f j + c)

/-- Definitional equation for `linearShiftNormalize`. -/
theorem linearShiftNormalize_def (c : ℝ) (f : ι → ℝ) :
    linearShiftNormalize c f = fun i ↦ (f i + c) / ∑ j, (f j + c) :=
  rfl

/-- Pointwise evaluation of `linearShiftNormalize`. -/
@[simp, grind =]
theorem linearShiftNormalize_apply (c : ℝ) (f : ι → ℝ) (i : ι) :
    linearShiftNormalize c f i = (f i + c) / ∑ j, (f j + c) :=
  rfl

/-- Expresses `linearShiftNormalize` in terms of `signalMass`. -/
theorem linearShiftNormalize_eq_div_signalMass (c : ℝ) (f : ι → ℝ) (i : ι) :
    linearShiftNormalize c f i = (f i + c) / signalMass (fun j ↦ f j + c) :=
  rfl

/-- Every entry of `linearShiftNormalize c f` is strictly positive on a nonempty index type when
`0 < f i + c` for all `i`. -/
theorem linearShiftNormalize_pos [Nonempty ι] (c : ℝ) (f : ι → ℝ) (hf : ∀ i, 0 < f i + c)
    (i : ι) : 0 < linearShiftNormalize c f i :=
  div_pos (hf i) (Finset.sum_pos (fun j _ ↦ hf j) Finset.univ_nonempty)

/-- The entries of `linearShiftNormalize c f` sum to `1` when the shifted total mass is nonzero. -/
theorem sum_linearShiftNormalize (c : ℝ) (f : ι → ℝ) (hsum : ∑ j, (f j + c) ≠ 0) :
    ∑ i, linearShiftNormalize c f i = 1 := by
  simp only [linearShiftNormalize_apply, ← Finset.sum_div, div_self hsum]

/-- On a nonempty finite index type, `linearShiftNormalize c f` is a weight vector whenever
`0 < f i + c` for every `i`. -/
theorem isWeightVec_linearShiftNormalize [Nonempty ι] (c : ℝ) (f : ι → ℝ)
    (hf : ∀ i, 0 < f i + c) :
    MeasureTheory.IsWeightVec (linearShiftNormalize c f) :=
  ⟨fun i ↦ (linearShiftNormalize_pos c f hf i).le,
    sum_linearShiftNormalize c f
      (Finset.sum_pos (fun j _ ↦ hf j) Finset.univ_nonempty).ne'⟩

/-- `linearShiftNormalize c f` is a weight vector whenever all shifted entries are nonnegative and
their sum is strictly positive. -/
theorem isWeightVec_linearShiftNormalize_of_nonneg (c : ℝ) (f : ι → ℝ)
    (hnonneg : ∀ i, 0 ≤ f i + c) (hsum : 0 < ∑ i, (f i + c)) :
    MeasureTheory.IsWeightVec (linearShiftNormalize c f) :=
  ⟨fun i ↦ div_nonneg (hnonneg i) hsum.le, sum_linearShiftNormalize c f hsum.ne'⟩

/-- If `f` already has unit total mass, `linearShiftNormalize 0 f` equals `f`. -/
theorem linearShiftNormalize_zero_eq_self (f : ι → ℝ) (hf : ∑ i, f i = 1) :
    linearShiftNormalize 0 f = f := by
  ext i
  simp [linearShiftNormalize_apply, hf]

/-- Constant shifts on the input signal combine additively with `c` in `linearShiftNormalize`. -/
theorem linearShiftNormalize_add_const (c a : ℝ) (f : ι → ℝ) :
    linearShiftNormalize c (fun i ↦ f i + a) = linearShiftNormalize (c + a) f := by
  ext i
  simp [linearShiftNormalize_apply, add_assoc, add_comm c a]

end Normalization

/-- For any two finite signals `f, g : ι → ℝ`, there exists a constant `c : ℝ` making both shifted
signals strictly positive everywhere. -/
theorem exists_pos_add_const {ι : Type*} [Finite ι] (f g : ι → ℝ) :
    ∃ c : ℝ, ∀ i, 0 < f i + c ∧ 0 < g i + c := by
  let _ := Fintype.ofFinite ι
  refine ⟨1 + ∑ j, (|f j| + |g j|), fun i ↦ ?_⟩
  have hle_sum : |f i| + |g i| ≤ ∑ j, (|f j| + |g j|) :=
    Finset.single_le_sum (f := fun j ↦ |f j| + |g j|) (fun j _ ↦ by positivity) (Finset.mem_univ i)
  constructor <;>
    linarith [neg_le_abs (f i), neg_le_abs (g i), abs_nonneg (f i), abs_nonneg (g i)]

/-! ### 2. Discrete cumulative distribution functions on `Fin N` -/

section DiscreteCdf

variable {N : ℕ}

/-- Discrete cumulative distribution function `F i = ∑ j ≤ i, w j` of a vector `w : Fin N → ℝ`. -/
@[expose] def discreteCdf (w : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, if j ≤ i then w j else 0

/-- Strictly-preceding cumulative mass `∑ j < i, w j` of a vector `w : Fin N → ℝ`. -/
@[expose] def prevDiscreteCdf (w : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, if j < i then w j else 0

/-- Definitional equation for `discreteCdf`. -/
theorem discreteCdf_def (w : Fin N → ℝ) :
    discreteCdf w = fun i ↦ ∑ j : Fin N, if j ≤ i then w j else 0 :=
  rfl

/-- Definitional equation for `prevDiscreteCdf`. -/
theorem prevDiscreteCdf_def (w : Fin N → ℝ) :
    prevDiscreteCdf w = fun i ↦ ∑ j : Fin N, if j < i then w j else 0 :=
  rfl

/-- Pointwise evaluation of `discreteCdf`. -/
@[simp, grind =]
theorem discreteCdf_apply (w : Fin N → ℝ) (i : Fin N) :
    discreteCdf w i = ∑ j : Fin N, if j ≤ i then w j else 0 :=
  rfl

/-- Pointwise evaluation of `prevDiscreteCdf`. -/
@[simp, grind =]
theorem prevDiscreteCdf_apply (w : Fin N → ℝ) (i : Fin N) :
    prevDiscreteCdf w i = ∑ j : Fin N, if j < i then w j else 0 :=
  rfl

/-- Decomposition `discreteCdf w i = prevDiscreteCdf w i + w i`. -/
theorem discreteCdf_eq_prevDiscreteCdf_add (w : Fin N → ℝ) (i : Fin N) :
    discreteCdf w i = prevDiscreteCdf w i + w i := by
  have hsum : (∑ j : Fin N, if j ≤ i then w j else 0) =
      (∑ j : Fin N, if j < i then w j else 0) + ∑ j : Fin N, if j = i then w j else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy j i with hj | rfl | hj
    · simp [hj.le, hj, hj.ne]
    · simp
    · simp [hj.not_ge, hj.not_gt, hj.ne']
  simpa [discreteCdf_apply, prevDiscreteCdf_apply] using hsum

/-- `prevDiscreteCdf` vanishes at index `⟨0, hN⟩`. -/
theorem prevDiscreteCdf_zero_of_pos (w : Fin N → ℝ) (hN : 0 < N) :
    prevDiscreteCdf w ⟨0, hN⟩ = 0 := by
  rw [prevDiscreteCdf_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hnot : ¬ (j < ⟨0, hN⟩) := Nat.not_lt_zero j.1
  simp [hnot]

/-- `prevDiscreteCdf` vanishes at index `0` when `NeZero N`. -/
theorem prevDiscreteCdf_zero [NeZero N] (w : Fin N → ℝ) :
    prevDiscreteCdf w 0 = 0 :=
  prevDiscreteCdf_zero_of_pos w (NeZero.pos N)

/-- `prevDiscreteCdf` at a successor index `k + 1` equals `discreteCdf` at `k`. -/
theorem prevDiscreteCdf_succ (w : Fin N → ℝ) {k : ℕ} (hk : k + 1 < N) :
    prevDiscreteCdf w ⟨k + 1, hk⟩ = discreteCdf w ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  simp only [prevDiscreteCdf_apply, discreteCdf_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hiff : j < ⟨k + 1, hk⟩ ↔ j ≤ ⟨k, Nat.lt_of_succ_lt hk⟩ := by
    change j.1 < k + 1 ↔ j.1 ≤ k
    exact Nat.lt_succ_iff
  simp [hiff]

/-- At the last index `N - 1`, `discreteCdf w` equals `1` for any weight vector `w`. -/
theorem discreteCdf_last {w : Fin N → ℝ} (hw : MeasureTheory.IsWeightVec w) (hN : 0 < N) :
    discreteCdf w ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 1 := by
  rw [discreteCdf_apply]
  have hsum : (∑ j : Fin N, if j ≤ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ then w j else 0) =
      ∑ j : Fin N, w j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : j ≤ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := Nat.le_sub_one_of_lt j.2
    simp [hj]
  exact hsum.trans hw.sum_eq_one

/-- `discreteCdf w` is everywhere nonnegative when `w` is entrywise nonnegative. -/
theorem discreteCdf_nonneg {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) (i : Fin N) :
    0 ≤ discreteCdf w i :=
  Finset.sum_nonneg fun j _ ↦ by split_ifs <;> [exact hw j; exact le_rfl]

/-- `prevDiscreteCdf w` is everywhere nonnegative when `w` is entrywise nonnegative. -/
theorem prevDiscreteCdf_nonneg {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) (i : Fin N) :
    0 ≤ prevDiscreteCdf w i :=
  Finset.sum_nonneg fun j _ ↦ by split_ifs <;> [exact hw j; exact le_rfl]

/-- `prevDiscreteCdf w i ≤ discreteCdf w i` whenever `w` is entrywise nonnegative. -/
theorem prevDiscreteCdf_le_discreteCdf {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) (i : Fin N) :
    prevDiscreteCdf w i ≤ discreteCdf w i := by
  rw [discreteCdf_eq_prevDiscreteCdf_add]
  linarith [hw i]

/-- `discreteCdf w` is monotone whenever `w` is entrywise nonnegative. -/
theorem monotone_discreteCdf {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) :
    Monotone (discreteCdf w) := by
  intro a b hab
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases ha : j ≤ a
  · simp [ha, ha.trans hab]
  · by_cases hb : j ≤ b
    · simp [ha, hb, hw j]
    · simp [ha, hb]

/-- `prevDiscreteCdf w` is monotone whenever `w` is entrywise nonnegative. -/
theorem monotone_prevDiscreteCdf {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) :
    Monotone (prevDiscreteCdf w) := by
  intro a b hab
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases ha : j < a
  · simp [ha, ha.trans_le hab]
  · by_cases hb : j < b
    · simp [ha, hb, hw j]
    · simp [ha, hb]

/-- `discreteCdf w` is bounded above by `1` for any weight vector `w`. -/
theorem discreteCdf_le_one {w : Fin N → ℝ} (hw : MeasureTheory.IsWeightVec w) (i : Fin N) :
    discreteCdf w i ≤ 1 := by
  calc
    discreteCdf w i ≤ ∑ j : Fin N, w j := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs
      · exact le_rfl
      · exact hw.nonneg j
    _ = 1 := hw.sum_eq_one

/-- `prevDiscreteCdf w` is bounded above by `1` for any weight vector `w`. -/
theorem prevDiscreteCdf_le_one {w : Fin N → ℝ} (hw : MeasureTheory.IsWeightVec w) (i : Fin N) :
    prevDiscreteCdf w i ≤ 1 :=
  (prevDiscreteCdf_le_discreteCdf hw.nonneg i).trans (discreteCdf_le_one hw i)

/-- For `i < j` and nonnegative `w`, `discreteCdf w i ≤ prevDiscreteCdf w j`. -/
theorem discreteCdf_le_prevDiscreteCdf_of_lt {w : Fin N → ℝ} (hw : ∀ k, 0 ≤ w k)
    {i j : Fin N} (hij : i < j) :
    discreteCdf w i ≤ prevDiscreteCdf w j := by
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hki : k ≤ i
  · simp [hki, hki.trans_lt hij]
  · by_cases hkj : k < j
    · simp [hki, hkj, hw k]
    · simp [hki, hkj]

/-- The half-open intervals `(prevDiscreteCdf w i, discreteCdf w i]` are pairwise disjoint when `w`
is entrywise nonnegative. -/
theorem pairwise_disjoint_Ioc_discreteCdf {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) :
    Pairwise fun i j : Fin N ↦
      Disjoint (Ioc (prevDiscreteCdf w i) (discreteCdf w i))
        (Ioc (prevDiscreteCdf w j) (discreteCdf w j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro u hui huj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact huj.1.not_ge (hui.2.trans (discreteCdf_le_prevDiscreteCdf_of_lt hw hlt))
  · exact hui.1.not_ge (huj.2.trans (discreteCdf_le_prevDiscreteCdf_of_lt hw hgt))

/-- For any weight vector `w : Fin N → ℝ`, the intervals `(prevDiscreteCdf w i, discreteCdf w i]`
cover `Ioc 0 1` exactly. -/
theorem iUnion_Ioc_discreteCdf_eq {w : Fin N → ℝ} (hw : MeasureTheory.IsWeightVec w) :
    (⋃ i : Fin N, Ioc (prevDiscreteCdf w i) (discreteCdf w i)) = Ioc (0 : ℝ) 1 := by
  ext u
  simp only [mem_iUnion, mem_Ioc]
  constructor
  · rintro ⟨i, hprev, hle⟩
    exact ⟨(prevDiscreteCdf_nonneg hw.nonneg i).trans_lt hprev,
      hle.trans (discreteCdf_le_one hw i)⟩
  · rintro ⟨hu0, hu1⟩
    have hN : 0 < N := Fin.pos_iff_nonempty.2 hw.nonempty
    let S : Finset (Fin N) := Finset.univ.filter fun i ↦ u ≤ discreteCdf w i
    have hS : S.Nonempty := by
      refine ⟨⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      rw [discreteCdf_last hw hN]
      exact hu1
    let i := S.min' hS
    have hi_le : u ≤ discreteCdf w i := (Finset.mem_filter.1 (S.min'_mem hS)).2
    refine ⟨i, ?_, hi_le⟩
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · have hieq : i = ⟨0, hN⟩ := Fin.ext hi0
      rw [hieq, prevDiscreteCdf_zero_of_pos w hN]
      exact hu0
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hipos.ne'
      have hkN : k + 1 < N := by omega
      have hkn : k < N := Nat.lt_of_succ_lt hkN
      let i' : Fin N := ⟨k, hkn⟩
      have hi'_lt : i' < i := by change k < i.1; omega
      have hi'_not : i' ∉ S := fun hmem ↦ (S.min'_le i' hmem).not_gt hi'_lt
      have hlt : discreteCdf w i' < u := by
        rw [← not_le]
        intro hle
        exact hi'_not (Finset.mem_filter.2 ⟨Finset.mem_univ _, hle⟩)
      have hieq : i = ⟨k + 1, hkN⟩ := Fin.ext hk
      rw [hieq, prevDiscreteCdf_succ w hkN]
      exact hlt

/-- **Discrete CDF bridge.** For strictly increasing `t : Fin N → ℝ` and a weight vector `w`,
the measure-theoretic `cdf` of `MeasureTheory.finiteProbMeasure t w` at `t i` equals
`discreteCdf w i`. -/
theorem cdf_finiteProbMeasure_eq_discreteCdf {t w : Fin N → ℝ} (ht : StrictMono t)
    (hw : MeasureTheory.IsWeightVec w) (i : Fin N) :
    cdf (MeasureTheory.finiteProbMeasure t w) (t i) = discreteCdf w i := by
  have : IsProbabilityMeasure (MeasureTheory.finiteProbMeasure t w) :=
    MeasureTheory.isProbabilityMeasure_finiteProbMeasure t hw
  rw [cdf_eq_real, Measure.real,
    MeasureTheory.finiteProbMeasure_apply t w measurableSet_Iic]
  have hsum : (∑ j : Fin N, ENNReal.ofReal (w j) * (Iic (t i)).indicator 1 (t j)) =
      ENNReal.ofReal (discreteCdf w i) := by
    rw [discreteCdf_apply, ENNReal.ofReal_sum_of_nonneg
      (fun j _ ↦ by split_ifs <;> [exact hw.nonneg j; exact le_rfl])]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j ≤ i
    · have htji : t j ≤ t i := ht.monotone hji
      simp [hji, htji]
    · have hnt : ¬ (t j ≤ t i) := fun h ↦ hji (ht.le_iff_le.1 h)
      simp [hji, hnt]
  rw [hsum, ENNReal.toReal_ofReal (discreteCdf_nonneg hw.nonneg i)]

/-- For strictly increasing `t : Fin N → ℝ` and a weight vector `w`, the measure-theoretic mass
of `Iio (t i)` under `MeasureTheory.finiteProbMeasure t w` equals `prevDiscreteCdf w i`. -/
theorem measureReal_Iio_finiteProbMeasure_eq_prevDiscreteCdf {t w : Fin N → ℝ} (ht : StrictMono t)
    (hw : MeasureTheory.IsWeightVec w) (i : Fin N) :
    (MeasureTheory.finiteProbMeasure t w).real (Iio (t i)) = prevDiscreteCdf w i := by
  rw [Measure.real, MeasureTheory.finiteProbMeasure_apply t w measurableSet_Iio]
  have hsum : (∑ j : Fin N, ENNReal.ofReal (w j) * (Iio (t i)).indicator 1 (t j)) =
      ENNReal.ofReal (prevDiscreteCdf w i) := by
    rw [prevDiscreteCdf_apply, ENNReal.ofReal_sum_of_nonneg
      (fun j _ ↦ by split_ifs <;> [exact hw.nonneg j; exact le_rfl])]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j < i
    · have htji : t j < t i := ht hji
      simp [hji, htji]
    · have hnt : ¬ (t j < t i) := fun h ↦ hji (ht.lt_iff_lt.1 h)
      simp [hji, hnt]
  rw [hsum, ENNReal.toReal_ofReal (prevDiscreteCdf_nonneg hw.nonneg i)]

private lemma finiteProbMeasure_id_real_Iio [MeasurableSpace (Fin N)]
    [MeasurableSingletonClass (Fin N)] {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) (i : Fin N) :
    (MeasureTheory.finiteProbMeasure id w).real (Iio i) = prevDiscreteCdf w i := by
  rw [Measure.real, MeasureTheory.finiteProbMeasure_apply id w measurableSet_Iio,
    prevDiscreteCdf_apply]
  have hsum : (∑ j : Fin N, ENNReal.ofReal (w j) * (Iio i).indicator 1 (id j)) =
      ENNReal.ofReal (∑ j : Fin N, if j < i then w j else 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg
      (fun j _ ↦ by split_ifs <;> [exact hw j; exact le_rfl])]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j < i <;> simp [hji]
  rw [hsum, ENNReal.toReal_ofReal (by
    rw [← prevDiscreteCdf_apply]
    exact prevDiscreteCdf_nonneg hw i)]

private lemma finiteProbMeasure_id_real_Iic [MeasurableSpace (Fin N)]
    [MeasurableSingletonClass (Fin N)] {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) (i : Fin N) :
    (MeasureTheory.finiteProbMeasure id w).real (Iic i) = discreteCdf w i := by
  rw [Measure.real, MeasureTheory.finiteProbMeasure_apply id w measurableSet_Iic,
    discreteCdf_apply]
  have hsum : (∑ j : Fin N, ENNReal.ofReal (w j) * (Iic i).indicator 1 (id j)) =
      ENNReal.ofReal (∑ j : Fin N, if j ≤ i then w j else 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg
      (fun j _ ↦ by split_ifs <;> [exact hw j; exact le_rfl])]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j ≤ i <;> simp [hji]
  rw [hsum, ENNReal.toReal_ofReal (by
    rw [← discreteCdf_apply]
    exact discreteCdf_nonneg hw i)]

/-- Quantile evaluation on `Fin N`: for strictly increasing `t`, a weight vector `w`, and any
level `u ∈ (prevDiscreteCdf w i, discreteCdf w i]`, `(finiteProbMeasure t w).quantile u = t i`. -/
theorem quantile_finiteProbMeasure_eq_of_lt_le {t w : Fin N → ℝ} (ht : StrictMono t)
    (hw : MeasureTheory.IsWeightVec w) {i : Fin N} {u : ℝ}
    (hprev : prevDiscreteCdf w i < u) (hle : u ≤ discreteCdf w i) :
    (MeasureTheory.finiteProbMeasure t w).quantile u = t i := by
  have : IsProbabilityMeasure (MeasureTheory.finiteProbMeasure t w) :=
    MeasureTheory.isProbabilityMeasure_finiteProbMeasure t hw
  have hu0 : 0 < u := (prevDiscreteCdf_nonneg hw.nonneg i).trans_lt hprev
  have hu1_le : u ≤ 1 := hle.trans (discreteCdf_le_one hw i)
  rcases lt_or_eq_of_le hu1_le with hu1 | rfl
  · let _ : MeasurableSpace (Fin N) := ⊤
    have : MeasurableSingletonClass (Fin N) := ⟨fun _ ↦ trivial⟩
    let ν : Measure (Fin N) := MeasureTheory.finiteProbMeasure id w
    have : IsProbabilityMeasure ν := MeasureTheory.isProbabilityMeasure_finiteProbMeasure id hw
    have hmap : ν.map t = MeasureTheory.finiteProbMeasure t w := by
      simpa [ν, Function.comp_def] using
        MeasureTheory.map_finiteProbMeasure (id : Fin N → Fin N) w (measurable_of_finite t)
    rw [← hmap]
    refine (MeasureTheory.Measure.quantile_map_finite_eq_iff ν t ⟨hu0, hu1⟩).2 ⟨?_, ?_⟩
    · have hpre : t ⁻¹' Iio (t i) = Iio i := by ext j; exact ht.lt_iff_lt
      rw [hpre, finiteProbMeasure_id_real_Iio hw.nonneg i]
      exact hprev
    · have hpre : t ⁻¹' Iic (t i) = Iic i := by ext j; exact ht.le_iff_le
      rw [hpre, finiteProbMeasure_id_real_Iic hw.nonneg i]
      exact hle
  · rw [MeasureTheory.Measure.quantile_def]
    have hset : {x : ℝ | 1 ≤ cdf (MeasureTheory.finiteProbMeasure t w) x} = Ici (t i) := by
      ext x
      simp only [mem_ofPred_eq, mem_Ici]
      constructor
      · intro hx
        by_contra hlt
        have hnot : x < t i := not_le.1 hlt
        have hcdf_le : cdf (MeasureTheory.finiteProbMeasure t w) x ≤ prevDiscreteCdf w i := by
          rw [← measureReal_Iio_finiteProbMeasure_eq_prevDiscreteCdf ht hw i, cdf_eq_real]
          exact measureReal_mono (Iic_subset_Iio.2 hnot)
        exact (hcdf_le.trans_lt hprev).not_ge hx
      · intro htx
        have h1 : 1 ≤ cdf (MeasureTheory.finiteProbMeasure t w) (t i) := by
          rw [cdf_finiteProbMeasure_eq_discreteCdf ht hw i]
          exact hle
        exact h1.trans (monotone_cdf _ htx)
    rw [hset, csInf_Ici]

/-- Characterization of interior quantiles of `MeasureTheory.finiteProbMeasure t w` on `Fin N`
when `StrictMono t` and `IsWeightVec w`. -/
theorem quantile_finiteProbMeasure_eq_iff {t w : Fin N → ℝ} (ht : StrictMono t)
    (hw : MeasureTheory.IsWeightVec w) {u : ℝ} (hu : u ∈ Ioo 0 1) (i : Fin N) :
    (MeasureTheory.finiteProbMeasure t w).quantile u = t i ↔
      prevDiscreteCdf w i < u ∧ u ≤ discreteCdf w i := by
  refine ⟨fun hq ↦ ?_, fun h ↦ quantile_finiteProbMeasure_eq_of_lt_le ht hw h.1 h.2⟩
  let _ : MeasurableSpace (Fin N) := ⊤
  have : MeasurableSingletonClass (Fin N) := ⟨fun _ ↦ trivial⟩
  let ν : Measure (Fin N) := MeasureTheory.finiteProbMeasure id w
  have : IsProbabilityMeasure ν := MeasureTheory.isProbabilityMeasure_finiteProbMeasure id hw
  have hmap : ν.map t = MeasureTheory.finiteProbMeasure t w := by
    simpa [ν, Function.comp_def] using
      MeasureTheory.map_finiteProbMeasure (id : Fin N → Fin N) w (measurable_of_finite t)
  rw [← hmap] at hq
  have hiff := (MeasureTheory.Measure.quantile_map_finite_eq_iff ν t hu).1 hq
  have hpre1 : t ⁻¹' Iio (t i) = Iio i := by ext j; exact ht.lt_iff_lt
  have hpre2 : t ⁻¹' Iic (t i) = Iic i := by ext j; exact ht.le_iff_le
  rw [hpre1, hpre2, finiteProbMeasure_id_real_Iio hw.nonneg i,
    finiteProbMeasure_id_real_Iic hw.nonneg i] at hiff
  exact hiff

end DiscreteCdf

/-! ### 3. Quadratic Wasserstein distance, quantile formula, and shift translation -/

section WassersteinDiscrete

/-- Squared quadratic Wasserstein distance between two weighted discrete signals supported on a
common time grid `t : ι → ℝ`. -/
@[expose] def discreteW2Sq {ι : Type*} [Fintype ι] (t w v : ι → ℝ) : ℝ :=
  (TauCeti.wassersteinEDist 2
    (MeasureTheory.finiteProbMeasure t w) (MeasureTheory.finiteProbMeasure t v)).toReal ^ 2

/-- Definitional equation for `discreteW2Sq`. -/
theorem discreteW2Sq_def {ι : Type*} [Fintype ι] (t w v : ι → ℝ) :
    discreteW2Sq t w v =
      (TauCeti.wassersteinEDist 2
        (MeasureTheory.finiteProbMeasure t w) (MeasureTheory.finiteProbMeasure t v)).toReal ^ 2 :=
  rfl

/-- `discreteW2Sq` is always nonnegative. -/
theorem discreteW2Sq_nonneg {ι : Type*} [Fintype ι] (t w v : ι → ℝ) :
    0 ≤ discreteW2Sq t w v :=
  sq_nonneg _

/-- Symmetry of `discreteW2Sq`. -/
theorem discreteW2Sq_comm {ι : Type*} [Fintype ι] (t w v : ι → ℝ) :
    discreteW2Sq t w v = discreteW2Sq t v w := by
  rw [discreteW2Sq_def, discreteW2Sq_def, TauCeti.wassersteinEDist_comm measurable_edist]

/-- `discreteW2Sq` vanishes on identical weight vectors. -/
@[simp]
theorem discreteW2Sq_self {ι : Type*} [Fintype ι] (t w : ι → ℝ) :
    discreteW2Sq t w w = 0 := by
  simp [discreteW2Sq_def, TauCeti.wassersteinEDist_self]

/-- Every discrete coupling `W` between `w` and `v` bounds `discreteW2Sq t w v` from above. -/
theorem discreteW2Sq_le_of_isDiscreteCoupling {ι : Type*} [Fintype ι] (t : ι → ℝ)
    {w v : ι → ℝ} {W : ι → ι → ℝ} (hW : MeasureTheory.IsDiscreteCoupling w v W) :
    discreteW2Sq t w v ≤ ∑ i, ∑ j, W i j * (t i - t j) ^ 2 := by
  have hle :=
    MeasureTheory.wassersteinEDist_two_finiteProbMeasure_toReal_sq_le_of_isDiscreteCoupling t t hW
  simpa [discreteW2Sq_def, Real.dist_eq, sq_abs] using hle

/-- **Discrete coupling attainment of `discreteW2Sq`.** For any two weight vectors `w` and `v`,
`discreteW2Sq t w v` is attained by a discrete coupling matrix `W`. -/
theorem exists_isDiscreteCoupling_discreteW2Sq_eq {ι : Type*} [Fintype ι] (t : ι → ℝ)
    {w v : ι → ℝ} (hw : MeasureTheory.IsWeightVec w) (hv : MeasureTheory.IsWeightVec v) :
    ∃ W : ι → ι → ℝ, MeasureTheory.IsDiscreteCoupling w v W ∧
      discreteW2Sq t w v = ∑ i, ∑ j, W i j * (t i - t j) ^ 2 := by
  obtain ⟨W, hW, heq⟩ :=
    MeasureTheory.exists_isDiscreteCoupling_wassersteinDist_two_sq_eq t t hw hv
  refine ⟨W, hW, ?_⟩
  simpa [discreteW2Sq_def, Real.dist_eq, sq_abs] using heq

/-- The quadratic Wasserstein extended distance between two finite probability measures with valid
weight vectors on `ℝ` is finite. -/
theorem wassersteinEDist_two_finiteProbMeasure_ne_top {ι κ : Type*} [Fintype ι] [Fintype κ]
    (t₁ : ι → ℝ) (t₂ : κ → ℝ) {w : ι → ℝ} {v : κ → ℝ}
    (hw : MeasureTheory.IsWeightVec w) (hv : MeasureTheory.IsWeightVec v) :
    TauCeti.wassersteinEDist 2
      (MeasureTheory.finiteProbMeasure t₁ w) (MeasureTheory.finiteProbMeasure t₂ v) ≠ ⊤ := by
  have hle := MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
    two_ne_zero ENNReal.ofNat_ne_top t₁ t₂ (MeasureTheory.isDiscreteCoupling_mul hw hv)
  have hsum_ne_top :
      ∑ i, ∑ j, ENNReal.ofReal (w i * v j) * edist (t₁ i) (t₂ j) ^ (2 : ℝ≥0∞).toReal ≠ ⊤ := by
    refine ENNReal.sum_ne_top.2 fun i _ ↦ ENNReal.sum_ne_top.2 fun j _ ↦ ?_
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    simp [edist_dist]
  have hpow_ne_top :
      TauCeti.wassersteinEDist 2
        (MeasureTheory.finiteProbMeasure t₁ w) (MeasureTheory.finiteProbMeasure t₂ v) ^
        (2 : ℝ≥0∞).toReal ≠ ⊤ :=
    ne_top_of_le_ne_top hsum_ne_top hle
  intro htop
  rw [htop, ENNReal.toReal_ofNat, ENNReal.top_rpow_of_pos zero_lt_two] at hpow_ne_top
  exact hpow_ne_top rfl

/-- `discreteW2Sq t w v = 0` if and only if `finiteProbMeasure t w = finiteProbMeasure t v`. -/
theorem discreteW2Sq_eq_zero_iff {ι : Type*} [Fintype ι] (t : ι → ℝ)
    {w v : ι → ℝ} (hw : MeasureTheory.IsWeightVec w) (hv : MeasureTheory.IsWeightVec v) :
    discreteW2Sq t w v = 0 ↔
      MeasureTheory.finiteProbMeasure t w = MeasureTheory.finiteProbMeasure t v := by
  have hne : TauCeti.wassersteinEDist 2
      (MeasureTheory.finiteProbMeasure t w) (MeasureTheory.finiteProbMeasure t v) ≠ ⊤ :=
    wassersteinEDist_two_finiteProbMeasure_ne_top t t hw hv
  rw [discreteW2Sq_def, sq_eq_zero_iff, ENNReal.toReal_eq_zero_iff]
  simp only [hne, or_false]
  exact TauCeti.wassersteinEDist_eq_zero_iff two_ne_zero ENNReal.ofNat_ne_top _ _

/-- On an injective support grid `t`, `finiteProbMeasure t w` assigns mass `ENNReal.ofReal (w i)`
to `{t i}`. -/
theorem finiteProbMeasure_singleton_of_injective {ι : Type*} [Fintype ι] {t : ι → ℝ}
    (ht : Function.Injective t) (w : ι → ℝ) (i : ι) :
    MeasureTheory.finiteProbMeasure t w {t i} = ENNReal.ofReal (w i) := by
  rw [MeasureTheory.finiteProbMeasure_apply t w (measurableSet_singleton _)]
  refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i) h)).trans
    (by simp)
  have hne : t j ≠ t i := fun heq ↦ hji (ht heq)
  simp [hne]

/-- On an injective support grid `t` (for example a strictly monotone grid), `discreteW2Sq t w v`
vanishes if and only if the weight vectors `w` and `v` are equal. -/
theorem discreteW2Sq_eq_zero_iff_eq {ι : Type*} [Fintype ι] {t : ι → ℝ}
    (ht : Function.Injective t) {w v : ι → ℝ}
    (hw : MeasureTheory.IsWeightVec w) (hv : MeasureTheory.IsWeightVec v) :
    discreteW2Sq t w v = 0 ↔ w = v := by
  rw [discreteW2Sq_eq_zero_iff t hw hv]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  ext i
  have hsing := congrArg (fun μ : Measure ℝ ↦ (μ {t i}).toReal) h
  rwa [finiteProbMeasure_singleton_of_injective ht w i,
    finiteProbMeasure_singleton_of_injective ht v i,
    ENNReal.toReal_ofReal (hw.nonneg i), ENNReal.toReal_ofReal (hv.nonneg i)] at hsing

/-- Triangle inequality for `Real.sqrt ∘ discreteW2Sq`. -/
theorem sqrt_discreteW2Sq_triangle {ι : Type*} [Fintype ι] (t : ι → ℝ)
    {w v u : ι → ℝ} (hw : MeasureTheory.IsWeightVec w) (hv : MeasureTheory.IsWeightVec v)
    (hu : MeasureTheory.IsWeightVec u) :
    Real.sqrt (discreteW2Sq t w u) ≤
      Real.sqrt (discreteW2Sq t w v) + Real.sqrt (discreteW2Sq t v u) := by
  have htri := TauCeti.wassersteinEDist_triangle (X := ℝ) measurable_edist (p := 2)
    (by norm_num) (MeasureTheory.finiteProbMeasure t w)
    (MeasureTheory.finiteProbMeasure t v) (MeasureTheory.finiteProbMeasure t u)
  have h1 : TauCeti.wassersteinEDist 2
      (MeasureTheory.finiteProbMeasure t w) (MeasureTheory.finiteProbMeasure t v) ≠ ⊤ :=
    wassersteinEDist_two_finiteProbMeasure_ne_top t t hw hv
  have h2 : TauCeti.wassersteinEDist 2
      (MeasureTheory.finiteProbMeasure t v) (MeasureTheory.finiteProbMeasure t u) ≠ ⊤ :=
    wassersteinEDist_two_finiteProbMeasure_ne_top t t hv hu
  have hreal :
      (TauCeti.wassersteinEDist 2
        (MeasureTheory.finiteProbMeasure t w) (MeasureTheory.finiteProbMeasure t u)).toReal ≤
      (TauCeti.wassersteinEDist 2
        (MeasureTheory.finiteProbMeasure t w) (MeasureTheory.finiteProbMeasure t v)).toReal +
      (TauCeti.wassersteinEDist 2
        (MeasureTheory.finiteProbMeasure t v) (MeasureTheory.finiteProbMeasure t u)).toReal := by
    rw [← ENNReal.toReal_add h1 h2]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, h2⟩) htri
  simpa [discreteW2Sq_def, Real.sqrt_sq ENNReal.toReal_nonneg] using hreal

private lemma integrableOn_Ioo_quantile_sub_sq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (t₁ : ι → ℝ) (t₂ : κ → ℝ) {w : ι → ℝ} {v : κ → ℝ}
    (hw : MeasureTheory.IsWeightVec w) (hv : MeasureTheory.IsWeightVec v) :
    IntegrableOn
      (fun u : ℝ ↦
        ((MeasureTheory.finiteProbMeasure t₁ w).quantile u -
          (MeasureTheory.finiteProbMeasure t₂ v).quantile u) ^ 2)
      (Ioo 0 1) := by
  classical
  let μ := MeasureTheory.finiteProbMeasure t₁ w
  let ν := MeasureTheory.finiteProbMeasure t₂ v
  have : IsProbabilityMeasure μ := MeasureTheory.isProbabilityMeasure_finiteProbMeasure t₁ hw
  have : IsProbabilityMeasure ν := MeasureTheory.isProbabilityMeasure_finiteProbMeasure t₂ hv
  let M : ℝ := (∑ i, |t₁ i|) + ∑ j, |t₂ j|
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ ↦ (μ.quantile u - ν.quantile u) ^ 2) volume :=
    (((MeasureTheory.Measure.measurable_quantile μ).sub
      (MeasureTheory.Measure.measurable_quantile ν)).pow_const 2).aestronglyMeasurable
  refine Measure.integrableOn_of_bounded (measure_Ioo_lt_top).ne hmeas (M := M ^ 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hq1_mem := MeasureTheory.Measure.quantile_mem_finset μ
    (MeasureTheory.finiteProbMeasure_ae_mem_image t₁ w) hu
  have hq2_mem := MeasureTheory.Measure.quantile_mem_finset ν
    (MeasureTheory.finiteProbMeasure_ae_mem_image t₂ v) hu
  obtain ⟨i, _, hi⟩ := Finset.mem_image.1 hq1_mem
  obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hq2_mem
  have h1 : |μ.quantile u| ≤ ∑ k, |t₁ k| := by
    rw [← hi]
    exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (t₁ k)) (Finset.mem_univ i)
  have h2 : |ν.quantile u| ≤ ∑ k, |t₂ k| := by
    rw [← hj]
    exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (t₂ k)) (Finset.mem_univ j)
  have habs : |μ.quantile u - ν.quantile u| ≤ M :=
    (abs_sub _ _).trans (add_le_add h1 h2)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_le_sq' (abs_le.1 habs).1 (abs_le.1 habs).2

/-- **Quantile rearrangement formula for finite probability measures.** For any two weight vectors
`w` and `v`, the squared quadratic Wasserstein distance between `finiteProbMeasure t₁ w` and
`finiteProbMeasure t₂ v` equals the `L²(0, 1)` integral of their quantile difference. -/
theorem wassersteinEDist_two_finiteProbMeasure_toReal_sq_eq_integral_quantile_sub
    {ι κ : Type*} [Fintype ι] [Fintype κ] (t₁ : ι → ℝ) (t₂ : κ → ℝ) {w : ι → ℝ} {v : κ → ℝ}
    (hw : MeasureTheory.IsWeightVec w) (hv : MeasureTheory.IsWeightVec v) :
    (TauCeti.wassersteinEDist 2
      (MeasureTheory.finiteProbMeasure t₁ w) (MeasureTheory.finiteProbMeasure t₂ v)).toReal ^ 2 =
      ∫ u in Ioo (0 : ℝ) 1,
        ((MeasureTheory.finiteProbMeasure t₁ w).quantile u -
          (MeasureTheory.finiteProbMeasure t₂ v).quantile u) ^ 2 := by
  let μ := MeasureTheory.finiteProbMeasure t₁ w
  let ν := MeasureTheory.finiteProbMeasure t₂ v
  have : IsProbabilityMeasure μ := MeasureTheory.isProbabilityMeasure_finiteProbMeasure t₁ hw
  have : IsProbabilityMeasure ν := MeasureTheory.isProbabilityMeasure_finiteProbMeasure t₂ hv
  have hint := integrableOn_Ioo_quantile_sub_sq t₁ t₂ hw hv
  have hlin : TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℕ) =
      ENNReal.ofReal (∫ u in Ioo (0 : ℝ) 1, (μ.quantile u - ν.quantile u) ^ 2) := by
    calc TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℕ)
        = TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ≥0∞).toReal := by
          rw [ENNReal.toReal_ofNat, ENNReal.rpow_two]
      _ = ∫⁻ u in Ioo (0 : ℝ) 1, ‖μ.quantile u - ν.quantile u‖ₑ ^ (2 : ℝ≥0∞).toReal :=
          TauCeti.wassersteinEDist_rpow_eq_lintegral_rpow_enorm_quantile_sub
            (p := 2) (by norm_num) μ ν
      _ = ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal ((μ.quantile u - ν.quantile u) ^ 2) := by
          refine lintegral_congr fun u ↦ ?_
          rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs,
            ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
      _ = ENNReal.ofReal (∫ u in Ioo (0 : ℝ) 1, (μ.quantile u - ν.quantile u) ^ 2) :=
          (ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)).symm
  have hreal := congrArg ENNReal.toReal hlin
  rw [ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)] at hreal
  exact hreal

/-- **Quantile rearrangement representation of `discreteW2Sq`.** -/
theorem discreteW2Sq_eq_integral_quantile_sub {ι : Type*} [Fintype ι] (t : ι → ℝ)
    {w v : ι → ℝ} (hw : MeasureTheory.IsWeightVec w) (hv : MeasureTheory.IsWeightVec v) :
    discreteW2Sq t w v =
      ∫ u in Ioo (0 : ℝ) 1,
        ((MeasureTheory.finiteProbMeasure t w).quantile u -
          (MeasureTheory.finiteProbMeasure t v).quantile u) ^ 2 :=
  wassersteinEDist_two_finiteProbMeasure_toReal_sq_eq_integral_quantile_sub t t hw hv

/-- **Piecewise decomposition of `discreteW2Sq` over discrete CDF bins.** When `t : Fin N → ℝ` is
strictly increasing, `discreteW2Sq t w v` decomposes into the sum over `i : Fin N` of the squared
quantile-difference integrals over `(prevDiscreteCdf w i, discreteCdf w i]`. -/
theorem discreteW2Sq_eq_sum_setIntegral_Ioc {N : ℕ} {t w v : Fin N → ℝ}
    (ht : StrictMono t) (hw : MeasureTheory.IsWeightVec w) (hv : MeasureTheory.IsWeightVec v) :
    discreteW2Sq t w v =
      ∑ i : Fin N, ∫ u in Ioc (prevDiscreteCdf w i) (discreteCdf w i),
        (t i - (MeasureTheory.finiteProbMeasure t v).quantile u) ^ 2 := by
  let μ := MeasureTheory.finiteProbMeasure t w
  let ν := MeasureTheory.finiteProbMeasure t v
  have hint_oo : IntegrableOn (fun u ↦ (μ.quantile u - ν.quantile u) ^ 2) (Ioo 0 1) :=
    integrableOn_Ioo_quantile_sub_sq t t hw hv
  have hint_oc : IntegrableOn (fun u ↦ (μ.quantile u - ν.quantile u) ^ 2) (Ioc 0 1) := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact hint_oo
  have hIoo_Ioc :
      ∫ u in Ioo (0 : ℝ) 1, (μ.quantile u - ν.quantile u) ^ 2 =
        ∫ u in Ioc (0 : ℝ) 1, (μ.quantile u - ν.quantile u) ^ 2 :=
    setIntegral_congr_set Ioo_ae_eq_Ioc
  have hunion : (⋃ i ∈ (Finset.univ : Finset (Fin N)),
      Ioc (prevDiscreteCdf w i) (discreteCdf w i)) = Ioc (0 : ℝ) 1 := by
    simpa using iUnion_Ioc_discreteCdf_eq hw
  have hdisj : ((Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint
      (fun i ↦ Ioc (prevDiscreteCdf w i) (discreteCdf w i)) := fun i _ j _ hij ↦
    pairwise_disjoint_Ioc_discreteCdf hw.nonneg hij
  have hint_i : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      IntegrableOn (fun u ↦ (μ.quantile u - ν.quantile u) ^ 2)
        (Ioc (prevDiscreteCdf w i) (discreteCdf w i)) := fun i _ ↦
    hint_oc.mono_set (fun u hu ↦
      ⟨(prevDiscreteCdf_nonneg hw.nonneg i).trans_lt hu.1,
        hu.2.trans (discreteCdf_le_one hw i)⟩)
  rw [discreteW2Sq_eq_integral_quantile_sub t hw hv, hIoo_Ioc, ← hunion,
    integral_biUnion_finset Finset.univ (fun _ _ ↦ measurableSet_Ioc) hdisj hint_i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
  rw [quantile_finiteProbMeasure_eq_of_lt_le ht hw hu.1 hu.2]

/-- If `(finiteProbMeasure t v).quantile` takes a constant value `T i` on each bin
`(prevDiscreteCdf w i, discreteCdf w i]`, then `discreteW2Sq t w v = ∑ i, (t i - T i) ^ 2 * w i`. -/
theorem discreteW2Sq_eq_sum_of_constOn {N : ℕ} {t w v T : Fin N → ℝ}
    (ht : StrictMono t) (hw : MeasureTheory.IsWeightVec w) (hv : MeasureTheory.IsWeightVec v)
    (hT : ∀ i, ∀ u ∈ Ioc (prevDiscreteCdf w i) (discreteCdf w i),
      (MeasureTheory.finiteProbMeasure t v).quantile u = T i) :
    discreteW2Sq t w v = ∑ i : Fin N, (t i - T i) ^ 2 * w i := by
  rw [discreteW2Sq_eq_sum_setIntegral_Ioc ht hw hv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcongr :
      ∫ u in Ioc (prevDiscreteCdf w i) (discreteCdf w i),
        (t i - (MeasureTheory.finiteProbMeasure t v).quantile u) ^ 2 =
      ∫ _ in Ioc (prevDiscreteCdf w i) (discreteCdf w i), (t i - T i) ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by rw [hT i u hu]
  rw [hcongr, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le
    (prevDiscreteCdf_le_discreteCdf hw.nonneg i)]
  have hsub : discreteCdf w i - prevDiscreteCdf w i = w i := by
    rw [discreteCdf_eq_prevDiscreteCdf_add]; ring
  rw [hsub, mul_comm]

/-- **Relation to the discrete optimal-map formula.** Whenever `(finiteProbMeasure t v).quantile`
is constant on each bin `(prevDiscreteCdf w i, discreteCdf w i]`, `discreteW2Sq t w v` equals
`∑ i, (t i - (finiteProbMeasure t v).quantile (discreteCdf w i)) ^ 2 * w i`. -/
theorem discreteW2Sq_eq_sum_quantile {N : ℕ} {t w v : Fin N → ℝ}
    (ht : StrictMono t) (hw : MeasureTheory.IsWeightVec w) (hv : MeasureTheory.IsWeightVec v)
    (hconst : ∀ i, ∀ u ∈ Ioc (prevDiscreteCdf w i) (discreteCdf w i),
      (MeasureTheory.finiteProbMeasure t v).quantile u =
        (MeasureTheory.finiteProbMeasure t v).quantile (discreteCdf w i)) :
    discreteW2Sq t w v =
      ∑ i : Fin N,
        (t i - (MeasureTheory.finiteProbMeasure t v).quantile (discreteCdf w i)) ^ 2 * w i :=
  discreteW2Sq_eq_sum_of_constOn ht hw hv hconst

/-- **Exact shift-translation quadratic law.** Shifting the support grid `t` by a constant `s : ℝ`
results in squared quadratic Wasserstein distance exactly `s ^ 2`. -/
theorem wassersteinEDist_two_finiteProbMeasure_shift_toReal_sq {ι : Type*} [Fintype ι]
    (t : ι → ℝ) {w : ι → ℝ} (hw : MeasureTheory.IsWeightVec w) (s : ℝ) :
    (TauCeti.wassersteinEDist 2
      (MeasureTheory.finiteProbMeasure t w)
      (MeasureTheory.finiteProbMeasure (fun i ↦ t i + s) w)).toReal ^ 2 = s ^ 2 := by
  let μ := MeasureTheory.finiteProbMeasure t w
  have : IsProbabilityMeasure μ := MeasureTheory.isProbabilityMeasure_finiteProbMeasure t hw
  have hmap : MeasureTheory.finiteProbMeasure (fun i ↦ t i + s) w = μ.map (fun x ↦ x + s) := by
    simpa [μ, Function.comp_def] using
      (MeasureTheory.map_finiteProbMeasure t w (measurable_id.add_const s)).symm
  rw [wassersteinEDist_two_finiteProbMeasure_toReal_sq_eq_integral_quantile_sub t _ hw hw]
  have hcongr :
      ∫ u in Ioo (0 : ℝ) 1,
        (μ.quantile u - (MeasureTheory.finiteProbMeasure (fun i ↦ t i + s) w).quantile u) ^ 2 =
      ∫ _ in Ioo (0 : ℝ) 1, s ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hmono : Monotone (fun x : ℝ ↦ x + s) := fun _ _ h ↦ by dsimp only; linarith
    have hcont : Continuous (fun x : ℝ ↦ x + s) := continuous_id.add continuous_const
    rw [hmap, MeasureTheory.Measure.quantile_map_of_monotone hmono hcont hu.1 hu.2]
    ring
  rw [hcongr, setIntegral_const, smul_eq_mul]
  simp

/-- The squared quadratic Wasserstein distance under support shift `s ↦ W₂(μ, μ + s)²` is
strictly convex on `ℝ`. -/
theorem strictConvexOn_univ_shift_wassersteinEDist_two_sq {ι : Type*} [Fintype ι]
    (t : ι → ℝ) {w : ι → ℝ} (hw : MeasureTheory.IsWeightVec w) :
    StrictConvexOn ℝ Set.univ (fun s : ℝ ↦
      (TauCeti.wassersteinEDist 2
        (MeasureTheory.finiteProbMeasure t w)
        (MeasureTheory.finiteProbMeasure (fun i ↦ t i + s) w)).toReal ^ 2) := by
  have heq : (fun s : ℝ ↦
      (TauCeti.wassersteinEDist 2
        (MeasureTheory.finiteProbMeasure t w)
        (MeasureTheory.finiteProbMeasure (fun i ↦ t i + s) w)).toReal ^ 2) =
      fun s : ℝ ↦ s ^ 2 :=
    funext (wassersteinEDist_two_finiteProbMeasure_shift_toReal_sq t hw)
  rw [heq]
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    have ha1 : a = 1 - b := by linarith
    rw [ha1]
    ring
  have hpos : 0 < a * b * (x - y) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.2 hxy))
  simp only [smul_eq_mul]
  linarith

end WassersteinDiscrete

/-! ### 4. Five positivity-preserving scalings -/

section PositivityScalings

/-- Linear shift scaling `x ↦ x + c`. -/
@[expose] def linearScale (c x : ℝ) : ℝ :=
  x + c

/-- Definitional equation for `linearScale`. -/
theorem linearScale_def (c : ℝ) : linearScale c = fun x ↦ x + c :=
  rfl

/-- Pointwise evaluation of `linearScale`. -/
@[simp, grind =]
theorem linearScale_apply (c x : ℝ) : linearScale c x = x + c :=
  rfl

/-- `linearScale c x` is strictly positive if and only if `-c < x`. -/
theorem linearScale_pos_iff (c x : ℝ) : 0 < linearScale c x ↔ -c < x := by
  simp only [linearScale_apply]
  constructor <;> intro h <;> linarith

/-- `linearScale c` is strictly increasing for every `c : ℝ`. -/
theorem strictMono_linearScale (c : ℝ) : StrictMono (linearScale c) :=
  fun _ _ hxy ↦ by rw [linearScale_apply, linearScale_apply]; linarith

/-- `linearScale c` is injective for every `c : ℝ`. -/
theorem injective_linearScale (c : ℝ) : Function.Injective (linearScale c) :=
  (strictMono_linearScale c).injective

/-- `linearShiftNormalize c` equals `normalizeSignal (linearScale c)`. -/
theorem linearShiftNormalize_eq_normalizeSignal {ι : Type*} [Fintype ι] (c : ℝ) (f : ι → ℝ) :
    linearShiftNormalize c f = normalizeSignal (linearScale c) f :=
  rfl

/-- Square scaling `x ↦ x ^ 2`. -/
@[expose] def squareScale (x : ℝ) : ℝ :=
  x ^ 2

/-- Definitional equation for `squareScale`. -/
theorem squareScale_def : squareScale = fun x : ℝ ↦ x ^ 2 :=
  rfl

/-- Pointwise evaluation of `squareScale`. -/
@[simp, grind =]
theorem squareScale_apply (x : ℝ) : squareScale x = x ^ 2 :=
  rfl

/-- `squareScale` is nonnegative everywhere. -/
theorem squareScale_nonneg (x : ℝ) : 0 ≤ squareScale x :=
  sq_nonneg x

/-- `squareScale x` is strictly positive if and only if `x ≠ 0`. -/
theorem squareScale_pos_iff (x : ℝ) : 0 < squareScale x ↔ x ≠ 0 := by
  simp only [squareScale_apply, sq_pos_iff]

/-- Explicit witness that `squareScale` fails uniqueness: `(1 : ℝ) ≠ -1` yet
`squareScale 1 = squareScale (-1)`. -/
theorem exists_ne_squareScale_eq : ∃ x y : ℝ, x ≠ y ∧ squareScale x = squareScale y :=
  ⟨1, -1, by norm_num, by norm_num [squareScale_apply]⟩

/-- `squareScale` is not injective. -/
theorem not_injective_squareScale : ¬ Function.Injective squareScale := by
  intro hinj
  have heq : squareScale 1 = squareScale (-1) := by norm_num [squareScale_apply]
  have h1 : (1 : ℝ) = -1 := hinj heq
  norm_num at h1

/-- Normalized square scaling `normalizeSignal squareScale` is not injective on any nonempty
finite index type. -/
theorem not_injective_normalizeSignal_squareScale {ι : Type*} [Fintype ι] [Nonempty ι] :
    ¬ Function.Injective (normalizeSignal squareScale : (ι → ℝ) → ι → ℝ) := by
  intro hinj
  have heq : normalizeSignal squareScale (fun _ : ι ↦ (1 : ℝ)) =
      normalizeSignal squareScale (fun _ : ι ↦ (-1 : ℝ)) := by
    ext i
    norm_num [normalizeSignal_apply, squareScale_apply]
  have h0 : (1 : ℝ) = -1 := congrFun (hinj heq) (Classical.arbitrary ι)
  norm_num at h0

/-- Exponential scaling `x ↦ Real.exp (c * x)`. -/
@[expose] def expScale (c x : ℝ) : ℝ :=
  Real.exp (c * x)

/-- Definitional equation for `expScale`. -/
theorem expScale_def (c : ℝ) : expScale c = fun x ↦ Real.exp (c * x) :=
  rfl

/-- Pointwise evaluation of `expScale`. -/
@[simp, grind =]
theorem expScale_apply (c x : ℝ) : expScale c x = Real.exp (c * x) :=
  rfl

/-- `expScale c x` is strictly positive everywhere. -/
theorem expScale_pos (c x : ℝ) : 0 < expScale c x :=
  Real.exp_pos (c * x)

/-- `expScale c` is strictly increasing when `0 < c`. -/
theorem strictMono_expScale {c : ℝ} (hc : 0 < c) : StrictMono (expScale c) :=
  fun _ _ hxy ↦ Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hxy hc)

/-- `expScale c` is strictly increasing if and only if `0 < c`. -/
theorem strictMono_expScale_iff (c : ℝ) : StrictMono (expScale c) ↔ 0 < c := by
  refine ⟨fun hm ↦ ?_, strictMono_expScale⟩
  have hlt : expScale c 0 < expScale c 1 := hm zero_lt_one
  simpa [expScale_apply] using hlt

/-- `expScale c` is injective if and only if `c ≠ 0`. -/
theorem injective_expScale_iff (c : ℝ) : Function.Injective (expScale c) ↔ c ≠ 0 := by
  constructor
  · intro hinj hc0
    have heq : expScale c 0 = expScale c 1 := by simp [expScale_apply, hc0]
    exact zero_ne_one (hinj heq)
  · intro hc x y hxy
    simp only [expScale_apply, Real.exp_eq_exp] at hxy
    exact mul_left_cancel₀ hc hxy

/-- `normalizeSignal (expScale c) f` is always a valid weight vector on a nonempty finite index
type. -/
theorem isWeightVec_normalizeSignal_expScale {ι : Type*} [Fintype ι] [Nonempty ι]
    (c : ℝ) (f : ι → ℝ) :
    MeasureTheory.IsWeightVec (normalizeSignal (expScale c) f) :=
  isWeightVec_normalizeSignal_of_pos (expScale c) f (fun i ↦ expScale_pos c (f i))

/-- Absolute-value scaling `x ↦ |x|`. -/
@[expose] def absScale (x : ℝ) : ℝ :=
  |x|

/-- Definitional equation for `absScale`. -/
theorem absScale_def : absScale = fun x : ℝ ↦ |x| :=
  rfl

/-- Pointwise evaluation of `absScale`. -/
@[simp, grind =]
theorem absScale_apply (x : ℝ) : absScale x = |x| :=
  rfl

/-- `absScale` is nonnegative everywhere. -/
theorem absScale_nonneg (x : ℝ) : 0 ≤ absScale x :=
  abs_nonneg x

/-- `absScale x` is strictly positive if and only if `x ≠ 0`. -/
theorem absScale_pos_iff (x : ℝ) : 0 < absScale x ↔ x ≠ 0 := by
  simp only [absScale_apply, abs_pos]

/-- Explicit witness that `absScale` fails uniqueness: `(1 : ℝ) ≠ -1` yet
`absScale 1 = absScale (-1)`. -/
theorem exists_ne_absScale_eq : ∃ x y : ℝ, x ≠ y ∧ absScale x = absScale y :=
  ⟨1, -1, by norm_num, by norm_num [absScale_apply]⟩

/-- `absScale` is not injective. -/
theorem not_injective_absScale : ¬ Function.Injective absScale := by
  intro hinj
  have heq : absScale 1 = absScale (-1) := by norm_num [absScale_apply]
  have h1 : (1 : ℝ) = -1 := hinj heq
  norm_num at h1

/-- Normalized absolute-value scaling `normalizeSignal absScale` is not injective on any nonempty
finite index type. -/
theorem not_injective_normalizeSignal_absScale {ι : Type*} [Fintype ι] [Nonempty ι] :
    ¬ Function.Injective (normalizeSignal absScale : (ι → ℝ) → ι → ℝ) := by
  intro hinj
  have heq : normalizeSignal absScale (fun _ : ι ↦ (1 : ℝ)) =
      normalizeSignal absScale (fun _ : ι ↦ (-1 : ℝ)) := by
    ext i
    norm_num [normalizeSignal_apply, absScale_apply]
  have h0 : (1 : ℝ) = -1 := congrFun (hinj heq) (Classical.arbitrary ι)
  norm_num at h0

/-- Piecewise linear-exponential scaling: `Real.exp (c * x)` for `x < 0` and `x + 1 / c` for
`0 ≤ x`. -/
@[expose] def piecewiseLinExpScale (c x : ℝ) : ℝ :=
  if x < 0 then Real.exp (c * x) else x + 1 / c

/-- Definitional equation for `piecewiseLinExpScale`. -/
theorem piecewiseLinExpScale_def (c : ℝ) :
    piecewiseLinExpScale c = fun x ↦ if x < 0 then Real.exp (c * x) else x + 1 / c :=
  rfl

/-- Evaluation of `piecewiseLinExpScale` for negative inputs. -/
theorem piecewiseLinExpScale_apply_of_neg (c : ℝ) {x : ℝ} (hx : x < 0) :
    piecewiseLinExpScale c x = Real.exp (c * x) := by
  rw [piecewiseLinExpScale_def]
  dsimp only
  split_ifs
  rfl

/-- Evaluation of `piecewiseLinExpScale` for nonnegative inputs. -/
theorem piecewiseLinExpScale_apply_of_nonneg (c : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    piecewiseLinExpScale c x = x + 1 / c := by
  rw [piecewiseLinExpScale_def]
  dsimp only
  split_ifs with h
  · exact absurd hx (not_le.2 h)
  · rfl

/-- `piecewiseLinExpScale c x` is strictly positive everywhere when `0 < c`. -/
theorem piecewiseLinExpScale_pos {c : ℝ} (hc : 0 < c) (x : ℝ) :
    0 < piecewiseLinExpScale c x := by
  by_cases hx : x < 0
  · rw [piecewiseLinExpScale_apply_of_neg c hx]
    exact Real.exp_pos _
  · rw [piecewiseLinExpScale_apply_of_nonneg c (not_lt.1 hx)]
    have hx0 : 0 ≤ x := not_lt.1 hx
    positivity

/-- `piecewiseLinExpScale c` is everywhere strictly positive if and only if `0 < c`. -/
theorem forall_piecewiseLinExpScale_pos_iff (c : ℝ) :
    (∀ x, 0 < piecewiseLinExpScale c x) ↔ 0 < c := by
  refine ⟨fun h ↦ ?_, piecewiseLinExpScale_pos⟩
  have h0 := h 0
  rw [piecewiseLinExpScale_apply_of_nonneg c le_rfl, zero_add, one_div_pos] at h0
  exact h0

/-- `piecewiseLinExpScale c` is strictly increasing when `0 < c` and `c ≤ 1`. -/
theorem strictMono_piecewiseLinExpScale {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    StrictMono (piecewiseLinExpScale c) := by
  intro x y hxy
  by_cases hx : x < 0 <;> by_cases hy : y < 0
  · rw [piecewiseLinExpScale_apply_of_neg c hx, piecewiseLinExpScale_apply_of_neg c hy,
      Real.exp_lt_exp]
    exact mul_lt_mul_of_pos_left hxy hc0
  · have hy0 : 0 ≤ y := not_lt.1 hy
    rw [piecewiseLinExpScale_apply_of_neg c hx, piecewiseLinExpScale_apply_of_nonneg c hy0]
    have hexp : Real.exp (c * x) < 1 := by
      rw [Real.exp_lt_one_iff]
      exact mul_neg_of_pos_of_neg hc0 hx
    have hinv : 1 ≤ 1 / c := one_le_one_div hc0 hc1
    linarith
  · exfalso
    have hx0 : 0 ≤ x := not_lt.1 hx
    linarith [hx0.trans_lt hxy]
  · have hx0 : 0 ≤ x := not_lt.1 hx
    have hy0 : 0 ≤ y := not_lt.1 hy
    rw [piecewiseLinExpScale_apply_of_nonneg c hx0, piecewiseLinExpScale_apply_of_nonneg c hy0]
    linarith

/-- `piecewiseLinExpScale c` is strictly increasing if and only if `0 < c ∧ c ≤ 1`. -/
theorem strictMono_piecewiseLinExpScale_iff (c : ℝ) :
    StrictMono (piecewiseLinExpScale c) ↔ 0 < c ∧ c ≤ 1 := by
  refine ⟨fun hm ↦ ?_, fun h ↦ strictMono_piecewiseLinExpScale h.1 h.2⟩
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hlt : piecewiseLinExpScale c (-1) < piecewiseLinExpScale c 0 := hm (by norm_num)
    rw [piecewiseLinExpScale_apply_of_neg c (by norm_num),
      piecewiseLinExpScale_apply_of_nonneg c le_rfl] at hlt
    have hexp : 0 < Real.exp (c * (-1)) := Real.exp_pos _
    have hinv : 0 + 1 / c < 0 := by
      rw [zero_add, one_div]
      exact inv_lt_zero.2 hc
    linarith
  · have hlt : piecewiseLinExpScale 0 (-1) < piecewiseLinExpScale 0 0 := hm (by norm_num)
    rw [piecewiseLinExpScale_apply_of_neg 0 (by norm_num),
      piecewiseLinExpScale_apply_of_nonneg 0 le_rfl] at hlt
    norm_num at hlt
  · refine ⟨hc, ?_⟩
    by_contra hc1
    have hgt : 1 < c := not_le.1 hc1
    let x : ℝ := -Real.log c / c
    have hx : x < 0 := div_neg_of_neg_of_pos (neg_lt_zero.2 (Real.log_pos hgt)) hc
    have hlt : piecewiseLinExpScale c x < piecewiseLinExpScale c 0 := hm hx
    rw [piecewiseLinExpScale_apply_of_neg c hx,
      piecewiseLinExpScale_apply_of_nonneg c le_rfl] at hlt
    have hmul : c * x = -Real.log c := by
      dsimp [x]
      field_simp [hc.ne']
    rw [hmul, Real.exp_neg, Real.exp_log hc, zero_add, one_div] at hlt
    exact lt_irrefl _ hlt

/-- `piecewiseLinExpScale c` is injective when `0 < c` and `c ≤ 1`. -/
theorem injective_piecewiseLinExpScale {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    Function.Injective (piecewiseLinExpScale c) :=
  (strictMono_piecewiseLinExpScale hc0 hc1).injective

/-- `piecewiseLinExpScale c` is injective if and only if `0 < c ∧ c ≤ 1`. -/
theorem injective_piecewiseLinExpScale_iff (c : ℝ) :
    Function.Injective (piecewiseLinExpScale c) ↔ 0 < c ∧ c ≤ 1 := by
  refine ⟨fun hinj ↦ ?_, fun h ↦ injective_piecewiseLinExpScale h.1 h.2⟩
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · let y : ℝ := Real.exp (-c) - 1 / c
    have hy : 0 ≤ y := by
      have hexp : 0 < Real.exp (-c) := Real.exp_pos (-c)
      have hinv : 1 / c < 0 := div_neg_of_pos_of_neg one_pos hc
      dsimp [y]
      linarith
    have heq : piecewiseLinExpScale c (-1) = piecewiseLinExpScale c y := by
      rw [piecewiseLinExpScale_apply_of_neg c (by norm_num),
        piecewiseLinExpScale_apply_of_nonneg c hy]
      dsimp [y]
      ring_nf
    have hne : (-1 : ℝ) ≠ y := by linarith
    exact absurd (hinj heq) hne
  · have heq : piecewiseLinExpScale 0 (-1) = piecewiseLinExpScale 0 1 := by
      rw [piecewiseLinExpScale_apply_of_neg 0 (by norm_num),
        piecewiseLinExpScale_apply_of_nonneg 0 zero_le_one]
      norm_num
    have hne : (-1 : ℝ) ≠ 1 := by norm_num
    exact absurd (hinj heq) hne
  · refine ⟨hc, ?_⟩
    by_contra hc1
    have hgt : 1 < c := not_le.1 hc1
    let x : ℝ := -Real.log c / c
    have hx : x < 0 := div_neg_of_neg_of_pos (neg_lt_zero.2 (Real.log_pos hgt)) hc
    have heq : piecewiseLinExpScale c x = piecewiseLinExpScale c 0 := by
      rw [piecewiseLinExpScale_apply_of_neg c hx,
        piecewiseLinExpScale_apply_of_nonneg c le_rfl]
      have hmul : c * x = -Real.log c := by
        dsimp [x]
        field_simp [hc.ne']
      rw [hmul, Real.exp_neg, Real.exp_log hc, zero_add, one_div]
    exact absurd (hinj heq) hx.ne

/-- `piecewiseLinExpScale c` is continuous on `ℝ` if and only if `c = 1`. -/
theorem continuous_piecewiseLinExpScale_iff (c : ℝ) :
    Continuous (piecewiseLinExpScale c) ↔ c = 1 := by
  constructor
  · intro hcont
    have hleft : Tendsto (piecewiseLinExpScale c) (𝓝[<] 0) (𝓝 (piecewiseLinExpScale c 0)) :=
      (hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have hexp_tend : Tendsto (fun x : ℝ ↦ Real.exp (c * x)) (𝓝[<] 0) (𝓝 1) := by
      have h0 : Tendsto (fun x : ℝ ↦ Real.exp (c * x)) (𝓝 0) (𝓝 (Real.exp (c * 0))) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).tendsto 0
      simpa using h0.mono_left nhdsWithin_le_nhds
    have hcongr : Tendsto (piecewiseLinExpScale c) (𝓝[<] 0) (𝓝 1) := by
      refine hexp_tend.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (piecewiseLinExpScale_apply_of_neg c hx).symm
    have heq1 : piecewiseLinExpScale c 0 = 1 := tendsto_nhds_unique hleft hcongr
    rw [piecewiseLinExpScale_apply_of_nonneg c le_rfl, zero_add, one_div, inv_eq_one] at heq1
    exact heq1
  · rintro rfl
    rw [continuous_iff_isClosed]
    intro s hs
    have hpre : piecewiseLinExpScale 1 ⁻¹' s =
        (Iic 0 ∩ (fun x : ℝ ↦ Real.exp x) ⁻¹' s) ∪
        (Ici 0 ∩ (fun x : ℝ ↦ x + 1) ⁻¹' s) := by
      ext x
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · simp [piecewiseLinExpScale_apply_of_neg 1 hx, hx.le, not_le.2 hx]
      · simp [piecewiseLinExpScale_apply_of_nonneg 1 le_rfl]
      · simp [piecewiseLinExpScale_apply_of_nonneg 1 hx.le, hx.le, not_le.2 hx]
    rw [hpre]
    exact (isClosed_Iic.inter (hs.preimage Real.continuous_exp)).union
      (isClosed_Ici.inter (hs.preimage (continuous_id.add continuous_const)))

/-- `normalizeSignal (piecewiseLinExpScale c) f` is always a valid weight vector when `0 < c` on
a nonempty finite index type. -/
theorem isWeightVec_normalizeSignal_piecewiseLinExpScale {ι : Type*} [Fintype ι] [Nonempty ι]
    {c : ℝ} (hc : 0 < c) (f : ι → ℝ) :
    MeasureTheory.IsWeightVec (normalizeSignal (piecewiseLinExpScale c) f) :=
  isWeightVec_normalizeSignal_of_pos (piecewiseLinExpScale c) f
    (fun i ↦ piecewiseLinExpScale_pos hc (f i))

end PositivityScalings

/-! ### 5. Non-vacuous oscillatory signal witness on `Fin 3` -/

section Witness

/-- **Non-vacuous `Fin 3` oscillatory witness.** Constructs a strictly increasing 3-point grid `t`,
two oscillatory signals `f` and `g` taking both positive and negative values, and shift `c = 3`,
showing positivity-shift normalization yields valid weight vectors, `discreteW2Sq` vanishes on
identical signals, equals `4 / 9 > 0` between distinct normalized signals, and satisfies the exact
shift-translation law `(W₂(μ, μ + 2))² = 4`. -/
theorem exists_oscillatory_finThree_discreteW2Sq :
    ∃ (t f g : Fin 3 → ℝ) (c : ℝ),
      StrictMono t ∧
      (∃ i, 0 < f i) ∧ (∃ i, f i < 0) ∧
      (∃ i, 0 < g i) ∧ (∃ i, g i < 0) ∧
      (∀ i, 0 < f i + c) ∧ (∀ i, 0 < g i + c) ∧
      MeasureTheory.IsWeightVec (linearShiftNormalize c f) ∧
      MeasureTheory.IsWeightVec (linearShiftNormalize c g) ∧
      discreteW2Sq t (linearShiftNormalize c f) (linearShiftNormalize c f) = 0 ∧
      discreteW2Sq t (linearShiftNormalize c f) (linearShiftNormalize c g) = 4 / 9 ∧
      (TauCeti.wassersteinEDist 2
        (MeasureTheory.finiteProbMeasure t (linearShiftNormalize c f))
        (MeasureTheory.finiteProbMeasure (fun i ↦ t i + 2)
          (linearShiftNormalize c f))).toReal ^ 2 = 4 := by
  let t : Fin 3 → ℝ := ![0, 1, 2]
  let f : Fin 3 → ℝ := ![1, -2, 1]
  let g : Fin 3 → ℝ := ![-1, 2, -1]
  let c : ℝ := 3
  have ht : StrictMono t := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [t]
  have hfc : ∀ i, 0 < f i + c := fun i ↦ by fin_cases i <;> norm_num [f, c]
  have hgc : ∀ i, 0 < g i + c := fun i ↦ by fin_cases i <;> norm_num [g, c]
  let w : Fin 3 → ℝ := linearShiftNormalize c f
  let v : Fin 3 → ℝ := linearShiftNormalize c g
  have hw : MeasureTheory.IsWeightVec w :=
    isWeightVec_linearShiftNormalize c f hfc
  have hv : MeasureTheory.IsWeightVec v :=
    isWeightVec_linearShiftNormalize c g hgc
  have hw_val : w = ![4 / 9, 1 / 9, 4 / 9] := by
    ext i
    fin_cases i <;> norm_num [w, linearShiftNormalize_apply, Fin.sum_univ_three, f, c]
  have hv_val : v = ![2 / 9, 5 / 9, 2 / 9] := by
    ext i
    fin_cases i <;> norm_num [v, linearShiftNormalize_apply, Fin.sum_univ_three, g, c]
  have hW_upper : discreteW2Sq t w v ≤ 4 / 9 := by
    let W : Fin 3 → Fin 3 → ℝ :=
      ![![2 / 9, 2 / 9, 0], ![0, 1 / 9, 0], ![0, 2 / 9, 2 / 9]]
    have hW : MeasureTheory.IsDiscreteCoupling w v W := by
      refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> norm_num [W]
      · fin_cases i <;> norm_num [Fin.sum_univ_three, hw_val, W]
      · fin_cases j <;> norm_num [Fin.sum_univ_three, hv_val, W]
    have hle := discreteW2Sq_le_of_isDiscreteCoupling t hW
    have hsum : (∑ i : Fin 3, ∑ j : Fin 3, W i j * (t i - t j) ^ 2) = 4 / 9 := by
      simp only [Fin.sum_univ_three, W, t]
      norm_num
    linarith
  have hW_lower : 4 / 9 ≤ discreteW2Sq t w v := by
    let μ := MeasureTheory.finiteProbMeasure t w
    let ν := MeasureTheory.finiteProbMeasure t v
    have hcdf_w0 : discreteCdf w 0 = 4 / 9 := by
      rw [discreteCdf_apply, hw_val, Fin.sum_univ_three]
      norm_num
    have hcdf_w1 : discreteCdf w 1 = 5 / 9 := by
      rw [discreteCdf_apply, hw_val, Fin.sum_univ_three]
      norm_num
    have hcdf_w2 : discreteCdf w 2 = 1 := by
      simpa using discreteCdf_last hw (by decide : 0 < 3)
    have hprev_w1 : prevDiscreteCdf w 1 = 4 / 9 := by
      have h := prevDiscreteCdf_succ w (k := 0) (by decide : 1 < 3)
      change prevDiscreteCdf w 1 = discreteCdf w 0 at h
      rw [h, hcdf_w0]
    have hprev_w2 : prevDiscreteCdf w 2 = 5 / 9 := by
      have h := prevDiscreteCdf_succ w (k := 1) (by decide : 2 < 3)
      change prevDiscreteCdf w 2 = discreteCdf w 1 at h
      rw [h, hcdf_w1]
    have hcdf_v0 : discreteCdf v 0 = 2 / 9 := by
      rw [discreteCdf_apply, hv_val, Fin.sum_univ_three]
      norm_num
    have hcdf_v1 : discreteCdf v 1 = 7 / 9 := by
      rw [discreteCdf_apply, hv_val, Fin.sum_univ_three]
      norm_num
    have hprev_v1 : prevDiscreteCdf v 1 = 2 / 9 := by
      have h := prevDiscreteCdf_succ v (k := 0) (by decide : 1 < 3)
      change prevDiscreteCdf v 1 = discreteCdf v 0 at h
      rw [h, hcdf_v0]
    have hI1_val : ∀ u ∈ Ioc (2 / 9 : ℝ) (4 / 9), (μ.quantile u - ν.quantile u) ^ 2 = 1 := by
      intro u hu
      have hμu : μ.quantile u = 0 := by
        have h := quantile_finiteProbMeasure_eq_of_lt_le ht hw (i := 0)
          (by simpa using (show (0 : ℝ) < 2 / 9 by norm_num).trans hu.1)
          (hcdf_w0.symm ▸ hu.2)
        simpa [t] using h
      have hνu : ν.quantile u = 1 := by
        have h := quantile_finiteProbMeasure_eq_of_lt_le ht hv (i := 1)
          (hprev_v1.symm ▸ hu.1)
          (hcdf_v1.symm ▸ hu.2.trans (by norm_num))
        simpa [t] using h
      rw [hμu, hνu]
      norm_num
    have hI2_val : ∀ u ∈ Ioc (5 / 9 : ℝ) (7 / 9), (μ.quantile u - ν.quantile u) ^ 2 = 1 := by
      intro u hu
      have hμu : μ.quantile u = 2 := by
        have h := quantile_finiteProbMeasure_eq_of_lt_le ht hw (i := 2)
          (hprev_w2.symm ▸ hu.1)
          (hcdf_w2.symm ▸ hu.2.trans (by norm_num))
        simpa [t] using h
      have hνu : ν.quantile u = 1 := by
        have h := quantile_finiteProbMeasure_eq_of_lt_le ht hv (i := 1)
          (hprev_v1.symm ▸ (show (2 / 9 : ℝ) < 5 / 9 by norm_num).trans hu.1)
          (hcdf_v1.symm ▸ hu.2)
        simpa [t] using h
      rw [hμu, hνu]
      norm_num
    have hint := integrableOn_Ioo_quantile_sub_sq t t hw hv
    have hsub12 : Ioc (2 / 9 : ℝ) (4 / 9) ∪ Ioc (5 / 9 : ℝ) (7 / 9) ⊆ Ioo 0 1 := by
      intro u hu
      rcases hu with hu | hu <;> exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hdisj : Disjoint (Ioc (2 / 9 : ℝ) (4 / 9)) (Ioc (5 / 9 : ℝ) (7 / 9)) := by
      rw [Set.disjoint_left]
      intro u h1 h2
      linarith [h1.2, h2.1]
    have hmono :
        ∫ u in Ioc (2 / 9 : ℝ) (4 / 9) ∪ Ioc (5 / 9 : ℝ) (7 / 9),
          (μ.quantile u - ν.quantile u) ^ 2 ≤
        ∫ u in Ioo (0 : ℝ) 1, (μ.quantile u - ν.quantile u) ^ 2 :=
      setIntegral_mono_set hint (.of_forall fun _ ↦ sq_nonneg _)
        (ae_of_all _ fun _ hx ↦ hsub12 hx)
    have hint1 : IntegrableOn (fun u ↦ (μ.quantile u - ν.quantile u) ^ 2) (Ioc (2 / 9) (4 / 9)) :=
      hint.mono_set (fun _ hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    have hint2 : IntegrableOn (fun u ↦ (μ.quantile u - ν.quantile u) ^ 2) (Ioc (5 / 9) (7 / 9)) :=
      hint.mono_set (fun _ hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    have hunion_int :
        ∫ u in Ioc (2 / 9 : ℝ) (4 / 9) ∪ Ioc (5 / 9 : ℝ) (7 / 9),
          (μ.quantile u - ν.quantile u) ^ 2 =
        (∫ u in Ioc (2 / 9 : ℝ) (4 / 9), (μ.quantile u - ν.quantile u) ^ 2) +
        (∫ u in Ioc (5 / 9 : ℝ) (7 / 9), (μ.quantile u - ν.quantile u) ^ 2) :=
      setIntegral_union hdisj measurableSet_Ioc hint1 hint2
    have hval1 : (∫ u in Ioc (2 / 9 : ℝ) (4 / 9), (μ.quantile u - ν.quantile u) ^ 2) = 2 / 9 := by
      have h : ∫ u in Ioc (2 / 9 : ℝ) (4 / 9), (μ.quantile u - ν.quantile u) ^ 2 =
          ∫ _ in Ioc (2 / 9 : ℝ) (4 / 9), (1 : ℝ) :=
        setIntegral_congr_fun measurableSet_Ioc hI1_val
      rw [h, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le (by norm_num)]
      norm_num
    have hval2 : (∫ u in Ioc (5 / 9 : ℝ) (7 / 9), (μ.quantile u - ν.quantile u) ^ 2) = 2 / 9 := by
      have h : ∫ u in Ioc (5 / 9 : ℝ) (7 / 9), (μ.quantile u - ν.quantile u) ^ 2 =
          ∫ _ in Ioc (5 / 9 : ℝ) (7 / 9), (1 : ℝ) :=
        setIntegral_congr_fun measurableSet_Ioc hI2_val
      rw [h, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le (by norm_num)]
      norm_num
    rw [discreteW2Sq_eq_integral_quantile_sub t hw hv]
    linarith
  refine ⟨t, f, g, c, ht, ⟨0, by norm_num [f]⟩, ⟨1, by norm_num [f]⟩,
    ⟨1, by norm_num [g]⟩, ⟨0, by norm_num [g]⟩, hfc, hgc, hw, hv,
    discreteW2Sq_self t w, le_antisymm hW_upper hW_lower, ?_⟩
  exact (wassersteinEDist_two_finiteProbMeasure_shift_toReal_sq t hw 2).trans (by norm_num)

end Witness

end Papers.arxiv_1807_09682
