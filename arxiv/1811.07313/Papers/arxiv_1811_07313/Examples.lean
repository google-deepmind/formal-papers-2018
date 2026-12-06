module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tanzeela Kanwal, Azhar Hussain,
"Weak partial $b$-metric space and Nadler's theorem", arXiv:1811.07313 (v1),
https://arxiv.org/abs/1811.07313. Original paper copyright (c) 2018 Tanzeela Kanwal,
Azhar Hussain, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_1811_07313.Hyperspace
public import Papers.arxiv_1811_07313.Spaces

import Mathlib.Tactic

/-!
# Supporting Examples, Non-Metric Contraction Witnesses, and Pointwise Contraction Counterexample

This module formalizes Example 4.1 of Tanzeela Kanwal and Azhar Hussain, *"Weak partial $b$-metric
space and Nadler's theorem"* (`arXiv:1811.07313v1`), together with infinite non-metric ($s = 2 > 1$,
$s\sqrt{k} > 1$) multivalued contraction witnesses and a counterexample separating the uniform and
pointwise quantifier orders in Definition 3.5 `(1')`:

1. **Supporting multivalued contraction on $X = \{0, \frac{1}{2}, 1\}$**: `threePointDist`
   ($\sigma(u, v) = \frac{1}{2}|u - v|^2 + \frac{1}{2}\max\{u, v\}$) and `threePointMap`,
   verifying positive self-distances at $\frac{1}{2}$ and $1$, `IsWeakPartialMetric`,
   `IsWeakPartialBMetric s` for all $s \ge 1$, `IsWeakPartialBComplete`, closed-boundedness of
   $\{0\}$, $\{0, 1\}$, and $\{0, \frac{1}{2}\}$, `IsHausdorffPlusContractionWith` for every
   $k \in (0, 1)$, fixed-point membership for every $u \in X$, and the inequality
   $\mathcal{H}_{\sigma_b}^+(T(\frac{1}{2}), T(0)) = \frac{3}{16} < \frac{1}{4} =
   \mathcal{H}_{\sigma_b}^+(T(\frac{1}{2}), T(\frac{1}{2}))$.
2. **Infinite positive-self-distance contraction witness with $s = 2$ and $s\sqrt{k} = \sqrt{3} > 1$
   on $([0, \infty), \mathrm{halfSqAddMaxDist})$**: `threeQuartersSingletonMap`
   ($T(x) = \{\frac{3}{4} x\}$), satisfying `IsHausdorffPlusContractionWith` with $k = \frac{3}{4}$
   on a complete weak partial $b$-metric space with $s = 2$ that fails `IsWeakPartialBMetric 1`,
   has non-stationary orbits from every $x > 0$, and satisfies $1 < 2\sqrt{3/4}$.
3. **Infinite genuinely multivalued contraction witness with $s = 2$ and $s\sqrt{k} = \frac{3}{2} >
   1$ on $(\mathbb{R}, \mathrm{sqDist})$**: `sqDist` and `symmPairContractionMap`
   ($T(x) = \{-\frac{3}{4} x, \frac{3}{4} x\}$), taking two-element values and having no fixed point
   at any $x \ne 0$, while satisfying `IsHausdorffPlusContractionWith sqDist (9 / 16)`.
4. **Pointwise-$k$ fixed-point-free counterexample on $[2, \infty)$**:
   `IsPointwiseHausdorffPlusContraction`, `distFromTwo`, and `addInvSingletonMap`
   ($T(x) = \{x + \frac{1}{x}\}$), showing that allowing $k \in (0, 1)$ to depend on $(x, y)$
   admits fixed-point-free mappings even on complete metric spaces ($s = 1$ with zero
   self-distances).

## Main declarations

- `Papers.arxiv_1811_07313.threePtZero`, `Papers.arxiv_1811_07313.threePtHalf`,
  `Papers.arxiv_1811_07313.threePtOne`, `Papers.arxiv_1811_07313.threePt_cases`,
  `Papers.arxiv_1811_07313.threePointDist`, `Papers.arxiv_1811_07313.threePointDist_half_self`,
  `Papers.arxiv_1811_07313.threePointDist_one_self`,
  `Papers.arxiv_1811_07313.isWeakPartialMetric_threePointDist`,
  `Papers.arxiv_1811_07313.isWeakPartialBMetric_threePointDist`,
  `Papers.arxiv_1811_07313.isWeakPartialBComplete_threePointDist`.
- `Papers.arxiv_1811_07313.isWPBClosedBoundedSet_threePt_zero`,
  `Papers.arxiv_1811_07313.isWPBClosedBoundedSet_threePt_zero_one`,
  `Papers.arxiv_1811_07313.isWPBClosedBoundedSet_threePt_zero_half`,
  `Papers.arxiv_1811_07313.threePointMap`,
  `Papers.arxiv_1811_07313.isHausdorffPlusContractionWith_threePointMap`,
  `Papers.arxiv_1811_07313.isHausdorffPlusContraction_threePointMap`,
  `Papers.arxiv_1811_07313.hausdorffPlusDist_threePointMap_half_zero`,
  `Papers.arxiv_1811_07313.hausdorffPlusDist_threePointMap_half_self`,
  `Papers.arxiv_1811_07313.hausdorffPlusDist_threePointMap_lt_self`,
  `Papers.arxiv_1811_07313.isMultivaluedFixedPt_threePointMap`.
- `Papers.arxiv_1811_07313.threeQuartersSingletonMap`,
  `Papers.arxiv_1811_07313.isHausdorffPlusContractionWith_threeQuartersSingletonMap`,
  `Papers.arxiv_1811_07313.isHausdorffPlusContraction_threeQuartersSingletonMap`,
  `Papers.arxiv_1811_07313.not_isMultivaluedFixedPt_threeQuartersSingletonMap_of_pos`,
  `Papers.arxiv_1811_07313.one_lt_two_mul_sqrt_three_quarters`.
- `Papers.arxiv_1811_07313.sqDist`, `Papers.arxiv_1811_07313.symmPairContractionMap`,
  `Papers.arxiv_1811_07313.isWeakPartialBMetric_two_sqDist`,
  `Papers.arxiv_1811_07313.not_isWeakPartialBMetric_one_sqDist`,
  `Papers.arxiv_1811_07313.isWeakPartialBComplete_sqDist`,
  `Papers.arxiv_1811_07313.nontrivial_symmPairContractionMap`,
  `Papers.arxiv_1811_07313.not_isMultivaluedFixedPt_symmPairContractionMap`,
  `Papers.arxiv_1811_07313.isHausdorffPlusContractionWith_symmPairContractionMap`,
  `Papers.arxiv_1811_07313.isHausdorffPlusContraction_symmPairContractionMap`.
- `Papers.arxiv_1811_07313.IsPointwiseHausdorffPlusContraction`,
  `Papers.arxiv_1811_07313.distFromTwo`, `Papers.arxiv_1811_07313.addInvSingletonMap`,
  `Papers.arxiv_1811_07313.isWeakPartialMetric_distFromTwo`,
  `Papers.arxiv_1811_07313.isWeakPartialBMetric_one_distFromTwo`,
  `Papers.arxiv_1811_07313.isWeakPartialBComplete_distFromTwo`,
  `Papers.arxiv_1811_07313.isPointwiseHausdorffPlusContraction_addInvSingletonMap`,
  `Papers.arxiv_1811_07313.not_exists_fixedPt_addInvSingletonMap`.

## Source correspondence

- `arXiv:1811.07313v1`, Section 4 (Example 4.1, lines 306–384): `threePtZero`, `threePtHalf`,
  `threePtOne`, `threePt_cases`, `threePointDist`, `threePointDist_half_self`,
  `threePointDist_one_self`, `isWeakPartialMetric_threePointDist`,
  `isWeakPartialBMetric_threePointDist`, `isWeakPartialBComplete_threePointDist`,
  `isWPBClosedBoundedSet_threePt_zero`, `isWPBClosedBoundedSet_threePt_zero_one`,
  `isWPBClosedBoundedSet_threePt_zero_half`, `threePointMap`,
  `isHausdorffPlusContractionWith_threePointMap`, `isHausdorffPlusContraction_threePointMap`,
  `hausdorffPlusDist_threePointMap_half_zero`, `hausdorffPlusDist_threePointMap_half_self`,
  `hausdorffPlusDist_threePointMap_lt_self`, `isMultivaluedFixedPt_threePointMap`.
- `arXiv:1811.07313v1`, Section 3 (Example 3.1(ii), line 148) & Section 4 (Theorem 4.1,
  lines 241–304): `threeQuartersSingletonMap`,
  `isHausdorffPlusContractionWith_threeQuartersSingletonMap`,
  `isHausdorffPlusContraction_threeQuartersSingletonMap`,
  `not_isMultivaluedFixedPt_threeQuartersSingletonMap_of_pos`,
  `one_lt_two_mul_sqrt_three_quarters`, `sqDist`, `symmPairContractionMap`,
  `isWeakPartialBMetric_two_sqDist`, `not_isWeakPartialBMetric_one_sqDist`,
  `isWeakPartialBComplete_sqDist`, `nontrivial_symmPairContractionMap`,
  `not_isMultivaluedFixedPt_symmPairContractionMap`,
  `isHausdorffPlusContractionWith_symmPairContractionMap`,
  `isHausdorffPlusContraction_symmPairContractionMap`.
- `arXiv:1811.07313v1`, Section 3 (Definition 3.5, line 235) & Section 4 (Theorem 4.1,
  line 242): `IsPointwiseHausdorffPlusContraction`, `distFromTwo`, `addInvSingletonMap`,
  `isWeakPartialMetric_distFromTwo`, `isWeakPartialBMetric_one_distFromTwo`,
  `isWeakPartialBComplete_distFromTwo`, `isPointwiseHausdorffPlusContraction_addInvSingletonMap`,
  `not_exists_fixedPt_addInvSingletonMap`.

## Implementation notes

See `README.md` (`## Formalization Notes`) for details on Proposition 3.2 `(whb1)`, Example 4.1,
and Definition 3.5 `(1')`.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_1811_07313

/-! ### Three-Point Multivalued Contraction on $\{0, \frac{1}{2}, 1\}$ -/

/-- The element $0$ of the three-point real subtype $\{0, \frac{1}{2}, 1\}$. -/
@[expose]
def threePtZero : {x : ℝ // x = 0 ∨ x = 1 / 2 ∨ x = 1} :=
  ⟨0, Or.inl rfl⟩

lemma threePtZero_def :
    threePtZero = (⟨0, Or.inl rfl⟩ : {x : ℝ // x = 0 ∨ x = 1 / 2 ∨ x = 1}) := rfl

@[simp, grind =]
lemma coe_threePtZero : (threePtZero : ℝ) = 0 := rfl

/-- The element $\frac{1}{2}$ of the three-point real subtype $\{0, \frac{1}{2}, 1\}$. -/
@[expose]
noncomputable def threePtHalf : {x : ℝ // x = 0 ∨ x = 1 / 2 ∨ x = 1} :=
  ⟨1 / 2, Or.inr (Or.inl rfl)⟩

lemma threePtHalf_def :
    threePtHalf = (⟨1 / 2, Or.inr (Or.inl rfl)⟩ : {x : ℝ // x = 0 ∨ x = 1 / 2 ∨ x = 1}) := rfl

@[simp, grind =]
lemma coe_threePtHalf : (threePtHalf : ℝ) = 1 / 2 := rfl

/-- The element $1$ of the three-point real subtype $\{0, \frac{1}{2}, 1\}$. -/
@[expose]
def threePtOne : {x : ℝ // x = 0 ∨ x = 1 / 2 ∨ x = 1} :=
  ⟨1, Or.inr (Or.inr rfl)⟩

lemma threePtOne_def :
    threePtOne = (⟨1, Or.inr (Or.inr rfl)⟩ : {x : ℝ // x = 0 ∨ x = 1 / 2 ∨ x = 1}) := rfl

@[simp, grind =]
lemma coe_threePtOne : (threePtOne : ℝ) = 1 := rfl

/-- Exhaustion of $\{0, \frac{1}{2}, 1\}$ into `threePtZero`, `threePtHalf`, and `threePtOne`. -/
theorem threePt_cases (u : {x : ℝ // x = 0 ∨ x = 1 / 2 ∨ x = 1}) :
    u = threePtZero ∨ u = threePtHalf ∨ u = threePtOne := by
  rcases u with ⟨x, rfl | rfl | rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma threePt_ne_of_coe_ne {u v : {x : ℝ // x = 0 ∨ x = 1 / 2 ∨ x = 1}}
    (h : (u : ℝ) ≠ (v : ℝ)) : u ≠ v :=
  fun huv ↦ h (congrArg Subtype.val huv)

private lemma threePtZero_ne_half : threePtZero ≠ threePtHalf :=
  threePt_ne_of_coe_ne (by norm_num)

private lemma threePtZero_ne_one : threePtZero ≠ threePtOne :=
  threePt_ne_of_coe_ne (by norm_num)

private lemma threePtHalf_ne_one : threePtHalf ≠ threePtOne :=
  threePt_ne_of_coe_ne (by norm_num)

private lemma threePt_nonneg (u : {x : ℝ // x = 0 ∨ x = 1 / 2 ∨ x = 1}) : 0 ≤ (u : ℝ) := by
  rcases threePt_cases u with rfl | rfl | rfl <;> norm_num

/-- The weak partial ($b$-)metric
$\sigma(u, v) = \frac{1}{2}|u - v|^2 + \frac{1}{2}\max\{u, v\}$ on $\{0, \frac{1}{2}, 1\}$
(Section 4, Example 4.1, `main.tex:306-384`). -/
@[expose]
noncomputable def threePointDist (u v : {x : ℝ // x = 0 ∨ x = 1 / 2 ∨ x = 1}) : ℝ :=
  (1 / 2 : ℝ) * |(u : ℝ) - (v : ℝ)| ^ 2 + (1 / 2 : ℝ) * max (u : ℝ) (v : ℝ)

lemma threePointDist_def (u v : {x : ℝ // x = 0 ∨ x = 1 / 2 ∨ x = 1}) :
    threePointDist u v =
      (1 / 2 : ℝ) * |(u : ℝ) - (v : ℝ)| ^ 2 + (1 / 2 : ℝ) * max (u : ℝ) (v : ℝ) := rfl

@[simp, grind =]
lemma threePointDist_apply (u v : {x : ℝ // x = 0 ∨ x = 1 / 2 ∨ x = 1}) :
    threePointDist u v =
      (1 / 2 : ℝ) * |(u : ℝ) - (v : ℝ)| ^ 2 + (1 / 2 : ℝ) * max (u : ℝ) (v : ℝ) := rfl

/-- On $\{0, \frac{1}{2}, 1\}$, the self-distance at $\frac{1}{2}$ equals $\frac{1}{4}$. -/
theorem threePointDist_half_self : threePointDist threePtHalf threePtHalf = 1 / 4 := by
  norm_num

/-- On $\{0, \frac{1}{2}, 1\}$, the self-distance at $1$ equals $\frac{1}{2}$. -/
theorem threePointDist_one_self : threePointDist threePtOne threePtOne = 1 / 2 := by
  norm_num

/-- `threePointDist` is a weak partial metric ($s = 1$) on $\{0, \frac{1}{2}, 1\}$. -/
theorem isWeakPartialMetric_threePointDist : IsWeakPartialMetric threePointDist := by
  refine isWeakPartialMetric_iff.mpr ⟨fun u v ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_,
    fun u v w ↦ ?_⟩
  · simp only [threePointDist_apply, sq_abs]
    have hsq : 0 ≤ (1 / 2 : ℝ) * ((u : ℝ) - (v : ℝ)) ^ 2 := by positivity
    have hmax : 0 ≤ max (u : ℝ) (v : ℝ) := (threePt_nonneg u).trans (le_max_left _ _)
    linarith
  · constructor
    · intro h
      simp only [threePointDist_apply, sq_abs, sub_self, max_self] at h
      have hsq : 0 ≤ ((u : ℝ) - (v : ℝ)) ^ 2 := sq_nonneg _
      have hmax : (u : ℝ) ≤ max (u : ℝ) (v : ℝ) := le_max_left _ _
      have hzero : ((u : ℝ) - (v : ℝ)) ^ 2 = 0 := by linarith
      exact Subtype.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hzero))
    · rintro rfl
      rfl
  · simp only [threePointDist_apply, sq_abs, sub_self, max_self]
    have hsq : 0 ≤ (1 / 2 : ℝ) * ((u : ℝ) - (v : ℝ)) ^ 2 := by positivity
    linarith [le_max_left (u : ℝ) (v : ℝ)]
  · simp only [threePointDist_apply, abs_sub_comm, max_comm]
  · rcases threePt_cases u with rfl | rfl | rfl <;>
      rcases threePt_cases v with rfl | rfl | rfl <;>
      rcases threePt_cases w with rfl | rfl | rfl <;>
      norm_num

/-- `threePointDist` is a weak partial $b$-metric on $\{0, \frac{1}{2}, 1\}$ for every constant
$s \ge 1$. -/
theorem isWeakPartialBMetric_threePointDist {s : ℝ} (hs : 1 ≤ s) :
    IsWeakPartialBMetric s threePointDist :=
  isWeakPartialMetric_threePointDist.isWeakPartialBMetric.mono_const hs

private lemma one_fourth_le_symmDist_threePointDist_of_ne
    {u v : {x : ℝ // x = 0 ∨ x = 1 / 2 ∨ x = 1}} (huv : u ≠ v) :
    1 / 4 ≤ symmDist threePointDist u v := by
  rw [symmDist_def]
  rcases threePt_cases u with rfl | rfl | rfl <;>
    rcases threePt_cases v with rfl | rfl | rfl
  · exact False.elim (huv rfl)
  · norm_num
  · norm_num
  · norm_num
  · exact False.elim (huv rfl)
  · norm_num
  · norm_num
  · norm_num
  · exact False.elim (huv rfl)

/-- $(\{0, \frac{1}{2}, 1\}, \mathrm{threePointDist})$ is a complete weak partial ($b$-)metric
space. -/
theorem isWeakPartialBComplete_threePointDist : IsWeakPartialBComplete threePointDist := by
  rw [isWeakPartialBComplete_iff, isComplete_iff]
  intro x hx
  rcases isCauchySeq_iff.mp hx (1 / 4) (by norm_num) with ⟨N, hN⟩
  refine ⟨x N, convergesTo_iff.mpr ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hxn : x n = x N := by
    by_contra hne
    exact (hN n hn N le_rfl).not_ge (one_fourth_le_symmDist_threePointDist_of_ne hne)
  rw [hxn, symmDist_self]

/-- The singleton $\{0\}$ belongs to $CB^{\mathrm{threePointDist}}(\{0, \frac{1}{2}, 1\})$. -/
theorem isWPBClosedBoundedSet_threePt_zero :
    IsWPBClosedBoundedSet threePointDist {threePtZero} :=
  isWeakPartialMetric_threePointDist.isWeakPartialBMetric.isWPBClosedBoundedSet_singleton
    threePtZero

/-- The pair $\{0, 1\}$ belongs to $CB^{\mathrm{threePointDist}}(\{0, \frac{1}{2}, 1\})$. -/
theorem isWPBClosedBoundedSet_threePt_zero_one :
    IsWPBClosedBoundedSet threePointDist {threePtZero, threePtOne} :=
  isWeakPartialMetric_threePointDist.isWeakPartialBMetric.isWPBClosedBoundedSet_pair
    threePtZero threePtOne

/-- The pair $\{0, \frac{1}{2}\}$ belongs to
$CB^{\mathrm{threePointDist}}(\{0, \frac{1}{2}, 1\})$. -/
theorem isWPBClosedBoundedSet_threePt_zero_half :
    IsWPBClosedBoundedSet threePointDist {threePtZero, threePtHalf} :=
  isWeakPartialMetric_threePointDist.isWeakPartialBMetric.isWPBClosedBoundedSet_pair
    threePtZero threePtHalf

/-- The multivalued mapping $T : \{0, \frac{1}{2}, 1\} \to \mathcal{P}(\{0, \frac{1}{2}, 1\})$
sending $0 \mapsto \{0\}$, $\frac{1}{2} \mapsto \{0, \frac{1}{2}\}$, and $1 \mapsto \{0, 1\}$
(Section 4, Example 4.1, `main.tex:328-329`). -/
@[expose]
noncomputable def threePointMap (u : {x : ℝ // x = 0 ∨ x = 1 / 2 ∨ x = 1}) :
    Set {x : ℝ // x = 0 ∨ x = 1 / 2 ∨ x = 1} :=
  if u = threePtZero then {threePtZero}
  else if u = threePtHalf then {threePtZero, threePtHalf}
  else {threePtZero, threePtOne}

lemma threePointMap_def (u : {x : ℝ // x = 0 ∨ x = 1 / 2 ∨ x = 1}) :
    threePointMap u =
      if u = threePtZero then {threePtZero}
      else if u = threePtHalf then {threePtZero, threePtHalf}
      else {threePtZero, threePtOne} := rfl

@[simp, grind =]
lemma threePointMap_zero : threePointMap threePtZero = {threePtZero} := by
  simp [threePointMap_def]

@[simp, grind =]
lemma threePointMap_half : threePointMap threePtHalf = {threePtZero, threePtHalf} := by
  simp [threePointMap_def, threePtZero_ne_half.symm]

@[simp, grind =]
lemma threePointMap_one : threePointMap threePtOne = {threePtZero, threePtOne} := by
  simp [threePointMap_def, threePtZero_ne_one.symm, threePtHalf_ne_one.symm]

private lemma threePointMap_eq_pair (u : {x : ℝ // x = 0 ∨ x = 1 / 2 ∨ x = 1}) :
    threePointMap u = {threePtZero, u} := by
  rcases threePt_cases u with rfl | rfl | rfl <;> simp

private lemma pair_sdiff_right {α : Type*} {a b : α} (hab : a ≠ b) :
    ({a, b} : Set α) \ {b} = {a} := by
  ext w
  simp only [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl, hw⟩
    · rfl
    · exact False.elim (hw rfl)
  · rintro rfl
    exact ⟨Or.inl rfl, hab⟩

private lemma threePointMap_sdiff_self (u : {x : ℝ // x = 0 ∨ x = 1 / 2 ∨ x = 1}) :
    threePointMap u \ {u} = ∅ ∨ threePointMap u \ {u} = {threePtZero} := by
  rcases threePt_cases u with rfl | rfl | rfl
  · exact Or.inl (by simp)
  · exact Or.inr (by rw [threePointMap_half, pair_sdiff_right threePtZero_ne_half])
  · exact Or.inr (by rw [threePointMap_one, pair_sdiff_right threePtZero_ne_one])

private lemma hausdorffPlusDist_threePointMap_sdiff_eq_zero
    (u v : {x : ℝ // x = 0 ∨ x = 1 / 2 ∨ x = 1}) :
    hausdorffPlusDist threePointDist (threePointMap u \ {u}) (threePointMap v \ {v}) = 0 := by
  rcases threePointMap_sdiff_self u with hu | hu <;>
    rcases threePointMap_sdiff_self v with hv | hv
  · rw [hu, hausdorffPlusDist_empty_left]
  · rw [hu, hausdorffPlusDist_empty_left]
  · rw [hv, hausdorffPlusDist_empty_right]
  · rw [hu, hv, hausdorffPlusDist_singleton]
    norm_num

/-- Every element $u \in \{0, \frac{1}{2}, 1\}$ is a multivalued fixed point of `threePointMap`
(Section 4, Example 4.1, `main.tex:383`). -/
theorem isMultivaluedFixedPt_threePointMap (u : {x : ℝ // x = 0 ∨ x = 1 / 2 ∨ x = 1}) :
    IsMultivaluedFixedPt threePointMap u := by
  rw [isMultivaluedFixedPt_iff, threePointMap_eq_pair]
  exact mem_insert_of_mem _ (mem_singleton u)

/-- For every Lipschitz constant $k \in (0, 1)$, `threePointMap` is an
$\mathcal{H}_{\sigma_b}^+$-contraction with constant $k$ with respect to `threePointDist`
(Section 4, Example 4.1, `main.tex:331-381`). -/
theorem isHausdorffPlusContractionWith_threePointMap {k : ℝ} (hk : k ∈ Set.Ioo 0 1) :
    IsHausdorffPlusContractionWith threePointDist k threePointMap := by
  have hσ := isWeakPartialMetric_threePointDist.isWeakPartialBMetric
  have hCB : IsWPBClosedBoundedMap threePointDist threePointMap := by
    intro u
    rw [threePointMap_eq_pair]
    exact hσ.isWPBClosedBoundedSet_pair threePtZero u
  refine isHausdorffPlusContractionWith_iff.mpr ⟨hCB, hk, fun u v ↦ ?_, fun u v hv ε hε ↦ ?_⟩
  · rw [hausdorffPlusDist_threePointMap_sdiff_eq_zero]
    exact mul_nonneg hk.1.le (hσ.nonneg u v)
  · refine ⟨v, isMultivaluedFixedPt_iff.mp (isMultivaluedFixedPt_threePointMap v), ?_⟩
    rw [threePointMap_eq_pair, mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · have h0 : threePointDist threePtZero threePtZero = 0 := by norm_num
      linarith [hσ.hausdorffPlusDist_nonneg (threePointMap u) (threePointMap threePtZero)]
    · have hv_mem : v ∈ threePointMap v :=
        isMultivaluedFixedPt_iff.mp (isMultivaluedFixedPt_threePointMap v)
      have hself_le : threePointDist v v ≤
          hausdorffPlusDist threePointDist (threePointMap v) (threePointMap v) := by
        rw [hausdorffPlusDist_self, ← hσ.ptSetDist_eq_self_of_mem hv_mem]
        exact hσ.ptSetDist_le_excessDist (hCB v).isBoundedSet (hCB v).nonempty hv_mem
      linarith

/-- `threePointMap` is an $\mathcal{H}_{\sigma_b}^+$-contraction with respect to
`threePointDist` (Section 4, Example 4.1). -/
theorem isHausdorffPlusContraction_threePointMap :
    IsHausdorffPlusContraction threePointDist threePointMap :=
  (isHausdorffPlusContractionWith_threePointMap
    (k := 1 / 2) ⟨by norm_num, by norm_num⟩).isHausdorffPlusContraction

/-- The $\mathcal{H}_{\sigma_b}^+$-distance between $T(\frac{1}{2}) = \{0, \frac{1}{2}\}$ and
$T(0) = \{0\}$ under `threePointDist` equals $\frac{3}{16}$. -/
theorem hausdorffPlusDist_threePointMap_half_zero :
    hausdorffPlusDist threePointDist (threePointMap threePtHalf) (threePointMap threePtZero) =
      3 / 16 := by
  rw [threePointMap_half, threePointMap_zero, hausdorffPlusDist_def,
    excessDist_pair_left threePointDist threePtZero threePtHalf (singleton_nonempty _),
    excessDist_singleton_left threePointDist threePtZero (insert_nonempty _ _),
    ptSetDist_singleton, ptSetDist_singleton, ptSetDist_pair]
  norm_num

/-- The self-distance $\mathcal{H}_{\sigma_b}^+(T(\frac{1}{2}), T(\frac{1}{2}))$ under
`threePointDist` equals $\frac{1}{4}$. -/
theorem hausdorffPlusDist_threePointMap_half_self :
    hausdorffPlusDist threePointDist (threePointMap threePtHalf) (threePointMap threePtHalf) =
      1 / 4 := by
  rw [threePointMap_half, hausdorffPlusDist_self,
    excessDist_pair_left threePointDist threePtZero threePtHalf (insert_nonempty _ _),
    ptSetDist_pair, ptSetDist_pair]
  norm_num

/-- The $\mathcal{H}_{\sigma_b}^+$-distance between $T(1) = \{0, 1\}$ and $T(0) = \{0\}$ under
`threePointDist` equals $\frac{1}{2}$. -/
theorem hausdorffPlusDist_threePointMap_one_zero :
    hausdorffPlusDist threePointDist (threePointMap threePtOne) (threePointMap threePtZero) =
      1 / 2 := by
  rw [threePointMap_one, threePointMap_zero, hausdorffPlusDist_def,
    excessDist_pair_left threePointDist threePtZero threePtOne (singleton_nonempty _),
    excessDist_singleton_left threePointDist threePtZero (insert_nonempty _ _),
    ptSetDist_singleton, ptSetDist_singleton, ptSetDist_pair]
  norm_num

/-- On $\{0, \frac{1}{2}, 1\}$ under `threePointDist`, the values $U = T(\frac{1}{2})$ and
$V = T(0)$ of `threePointMap` satisfy
$\mathcal{H}_{\sigma_b}^+(U, V) < \mathcal{H}_{\sigma_b}^+(U, U)$, refuting literal
Proposition 3.2 `(whb1)` (label: `P2`) on Section 4, Example 4.1. -/
theorem hausdorffPlusDist_threePointMap_lt_self :
    hausdorffPlusDist threePointDist (threePointMap threePtHalf) (threePointMap threePtZero) <
      hausdorffPlusDist threePointDist (threePointMap threePtHalf) (threePointMap threePtHalf) := by
  rw [hausdorffPlusDist_threePointMap_half_zero, hausdorffPlusDist_threePointMap_half_self]
  norm_num

/-! ### Infinite Positive-Self-Distance Contraction Witness on $([0, \infty),
\mathrm{halfSqAddMaxDist})$ -/

/-- The singleton-valued contraction $T(x) = \{\frac{3}{4} x\}$ on $[0, \infty)$. -/
@[expose]
noncomputable def threeQuartersSingletonMap (x : {r : ℝ // 0 ≤ r}) : Set {r : ℝ // 0 ≤ r} :=
  {⟨(3 / 4 : ℝ) * (x : ℝ), mul_nonneg (by norm_num) x.2⟩}

lemma threeQuartersSingletonMap_def (x : {r : ℝ // 0 ≤ r}) :
    threeQuartersSingletonMap x =
      {⟨(3 / 4 : ℝ) * (x : ℝ), mul_nonneg (by norm_num) x.2⟩} := rfl

@[simp, grind =]
lemma threeQuartersSingletonMap_apply (x : {r : ℝ // 0 ≤ r}) :
    threeQuartersSingletonMap x =
      {⟨(3 / 4 : ℝ) * (x : ℝ), mul_nonneg (by norm_num) x.2⟩} := rfl

/-- On $([0, \infty), \mathrm{halfSqAddMaxDist})$, `threeQuartersSingletonMap` is an
$\mathcal{H}_{\sigma_b}^+$-contraction with constant $\frac{3}{4}$. -/
theorem isHausdorffPlusContractionWith_threeQuartersSingletonMap :
    IsHausdorffPlusContractionWith halfSqAddMaxDist (3 / 4) threeQuartersSingletonMap := by
  refine isWeakPartialBMetric_two_halfSqAddMaxDist.isHausdorffPlusContractionWith_singleton
    ⟨by norm_num, by norm_num⟩ fun x y _ _ ↦ ?_
  simp only [halfSqAddMaxDist_apply, sq_abs]
  have hsq : 0 ≤ ((x : ℝ) - (y : ℝ)) ^ 2 := sq_nonneg _
  rcases le_total (x : ℝ) (y : ℝ) with hxy | hyx
  · rw [max_eq_right hxy, max_eq_right (by linarith : (3 / 4 : ℝ) * (x : ℝ) ≤ (3 / 4) * (y : ℝ))]
    nlinarith
  · rw [max_eq_left hyx, max_eq_left (by linarith : (3 / 4 : ℝ) * (y : ℝ) ≤ (3 / 4) * (x : ℝ))]
    nlinarith

/-- On $([0, \infty), \mathrm{halfSqAddMaxDist})$, `threeQuartersSingletonMap` is an
$\mathcal{H}_{\sigma_b}^+$-contraction. -/
theorem isHausdorffPlusContraction_threeQuartersSingletonMap :
    IsHausdorffPlusContraction halfSqAddMaxDist threeQuartersSingletonMap :=
  isHausdorffPlusContractionWith_threeQuartersSingletonMap.isHausdorffPlusContraction

/-- No strictly positive point $x > 0$ in $[0, \infty)$ is a multivalued fixed point of
`threeQuartersSingletonMap`. -/
theorem not_isMultivaluedFixedPt_threeQuartersSingletonMap_of_pos {x : {r : ℝ // 0 ≤ r}}
    (hx : 0 < (x : ℝ)) :
    ¬ IsMultivaluedFixedPt threeQuartersSingletonMap x := by
  intro h
  rw [isMultivaluedFixedPt_iff, threeQuartersSingletonMap_apply, mem_singleton_iff,
    Subtype.ext_iff] at h
  dsimp only at h
  linarith

/-- For $s = 2$ and $k = \frac{3}{4}$, the product $s \sqrt{k} = 2 \sqrt{3 / 4}$ strictly exceeds
$1$. -/
theorem one_lt_two_mul_sqrt_three_quarters : 1 < 2 * Real.sqrt (3 / 4) := by
  have hsq : Real.sqrt (3 / 4) * Real.sqrt (3 / 4) = 3 / 4 :=
    Real.mul_self_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt (3 / 4) := Real.sqrt_nonneg (3 / 4)
  nlinarith

/-! ### Infinite Genuinely Multivalued Contraction Witness on $(\mathbb{R}, \mathrm{sqDist})$ -/

/-- Squared Euclidean distance $d(x, y) = (x - y)^2$ on $\mathbb{R}$, a $b$-metric with constant
$s = 2$ that is not a metric ($s = 1$). -/
@[expose]
def sqDist (x y : ℝ) : ℝ := (x - y) ^ 2

/-- Pointwise formula for `sqDist`. -/
@[simp, grind =]
lemma sqDist_apply (x y : ℝ) : sqDist x y = (x - y) ^ 2 := rfl

private lemma isBMetric_two_sqDist : IsBMetric 2 sqDist := by
  refine ⟨by norm_num, fun x y ↦ sq_nonneg (x - y), fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · simp [sub_eq_zero]
  · simp only [sqDist_apply]
    ring
  · simp only [sqDist_apply]
    have hnonneg : 0 ≤ ((x - z) - (z - y)) ^ 2 := sq_nonneg _
    linarith

private lemma not_isBMetric_one_sqDist : ¬ IsBMetric 1 sqDist := by
  intro hd
  have htri := hd.triangle 0 2 1
  norm_num [sqDist_apply] at htri

private lemma isComplete_sqDist : IsComplete sqDist := by
  intro x hx
  have hcauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases hx (ε ^ 2) (sq_pos_of_pos hε) with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hsq : (x m - x n) ^ 2 < ε ^ 2 := hN m hm n hn
    rw [Real.dist_eq]
    simpa [abs_of_pos hε] using sq_lt_sq.mp hsq
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨l, hl⟩
  refine ⟨l, ?_⟩
  rw [convergesTo_iff]
  have hsub : Tendsto (fun n ↦ x n - l) atTop (nhds 0) := by
    simpa using hl.sub_const l
  simpa [sqDist_apply] using hsub.pow 2

/-- The symmetric two-valued mapping $T(x) = \{-\frac{3}{4} x, \frac{3}{4} x\}$ on $\mathbb{R}$. -/
@[expose]
noncomputable def symmPairContractionMap (x : ℝ) : Set ℝ :=
  {-(3 / 4 : ℝ) * x, (3 / 4 : ℝ) * x}

lemma symmPairContractionMap_def (x : ℝ) :
    symmPairContractionMap x = {-(3 / 4 : ℝ) * x, (3 / 4 : ℝ) * x} := rfl

@[simp, grind =]
lemma symmPairContractionMap_apply (x : ℝ) :
    symmPairContractionMap x = {-(3 / 4 : ℝ) * x, (3 / 4 : ℝ) * x} := rfl

/-- On $\mathbb{R}$, the squared Euclidean distance `sqDist` is a weak partial $b$-metric with
constant $s = 2$. -/
theorem isWeakPartialBMetric_two_sqDist : IsWeakPartialBMetric 2 sqDist :=
  isBMetric_two_sqDist.isWeakPartialBMetric

/-- On $\mathbb{R}$, `sqDist` is not a weak partial $b$-metric with constant $s = 1$. -/
theorem not_isWeakPartialBMetric_one_sqDist : ¬ IsWeakPartialBMetric 1 sqDist :=
  fun h ↦ not_isBMetric_one_sqDist (h.isBMetric_iff_forall_self_zero.mpr isBMetric_two_sqDist.self)

/-- $(\mathbb{R}, \mathrm{sqDist})$ is a complete weak partial $b$-metric space. -/
theorem isWeakPartialBComplete_sqDist : IsWeakPartialBComplete sqDist := by
  rw [isWeakPartialBComplete_iff]
  have heq : symmDist sqDist = sqDist := by
    ext x y
    simpa using symmDist_of_const_self 0 isBMetric_two_sqDist.self x y
  rw [heq]
  exact isComplete_sqDist

/-- For every nonzero $x \ne 0$, `symmPairContractionMap x` contains at least two distinct real
numbers. -/
theorem nontrivial_symmPairContractionMap {x : ℝ} (hx : x ≠ 0) :
    (symmPairContractionMap x).Nontrivial := by
  refine ⟨-(3 / 4 : ℝ) * x, by simp, (3 / 4 : ℝ) * x, by simp, fun heq ↦ hx ?_⟩
  linarith

/-- No nonzero real number $x \ne 0$ is a multivalued fixed point of `symmPairContractionMap`. -/
theorem not_isMultivaluedFixedPt_symmPairContractionMap {x : ℝ} (hx : x ≠ 0) :
    ¬ IsMultivaluedFixedPt symmPairContractionMap x := by
  rw [isMultivaluedFixedPt_iff, symmPairContractionMap_apply, mem_insert_iff,
    mem_singleton_iff]
  rintro (h | h) <;> exact hx (by linarith)

private lemma min_add_sq_sub_sq (u v : ℝ) :
    min ((u + v) ^ 2) ((u - v) ^ 2) = (|u| - |v|) ^ 2 := by
  have hu2 : |u| ^ 2 = u ^ 2 := sq_abs u
  have hv2 : |v| ^ 2 = v ^ 2 := sq_abs v
  rcases le_total 0 (u * v) with huv | huv
  · have habs : |u| * |v| = u * v := by rw [← abs_mul, abs_of_nonneg huv]
    rw [min_eq_right (by linarith)]
    nlinarith
  · have habs : |u| * |v| = -(u * v) := by rw [← abs_mul, abs_of_nonpos huv]
    rw [min_eq_left (by linarith)]
    nlinarith

private lemma ptSetDist_sqDist_symmPairContractionMap (u y : ℝ) :
    ptSetDist sqDist u (symmPairContractionMap y) = (|u| - (3 / 4 : ℝ) * |y|) ^ 2 := by
  rw [symmPairContractionMap_apply, ptSetDist_pair, sqDist_apply, sqDist_apply]
  have h1 : (u - -(3 / 4 : ℝ) * y) ^ 2 = (u + (3 / 4 : ℝ) * y) ^ 2 := by ring
  have h2 : |(3 / 4 : ℝ) * y| = (3 / 4 : ℝ) * |y| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
  rw [h1, min_add_sq_sub_sq, h2]

private lemma excessDist_sqDist_symmPairContractionMap (x y : ℝ) :
    excessDist sqDist (symmPairContractionMap x) (symmPairContractionMap y) =
      (9 / 16 : ℝ) * (|x| - |y|) ^ 2 := by
  have hne : (symmPairContractionMap y).Nonempty := by
    rw [symmPairContractionMap_apply]
    exact insert_nonempty _ _
  nth_rw 1 [symmPairContractionMap_apply]
  rw [excessDist_pair_left sqDist _ _ hne, ptSetDist_sqDist_symmPairContractionMap,
    ptSetDist_sqDist_symmPairContractionMap]
  have hneg : |-(3 / 4 : ℝ) * x| = (3 / 4 : ℝ) * |x| := by
    rw [abs_mul, abs_of_neg (by norm_num : (-(3 / 4 : ℝ)) < 0)]
    ring
  have hpos : |(3 / 4 : ℝ) * x| = (3 / 4 : ℝ) * |x| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
  rw [hneg, hpos, max_self]
  ring

private lemma hausdorffPlusDist_sqDist_symmPairContractionMap (x y : ℝ) :
    hausdorffPlusDist sqDist (symmPairContractionMap x) (symmPairContractionMap y) =
      (9 / 16 : ℝ) * (|x| - |y|) ^ 2 := by
  rw [hausdorffPlusDist_def, excessDist_sqDist_symmPairContractionMap,
    excessDist_sqDist_symmPairContractionMap]
  ring

/-- On $(\mathbb{R}, \mathrm{sqDist})$, `symmPairContractionMap` is an
$\mathcal{H}_{\sigma_b}^+$-contraction with constant $\frac{9}{16}$. -/
theorem isHausdorffPlusContractionWith_symmPairContractionMap :
    IsHausdorffPlusContractionWith sqDist (9 / 16) symmPairContractionMap := by
  have hCB : IsWPBClosedBoundedMap sqDist symmPairContractionMap := by
    intro x
    rw [symmPairContractionMap_apply]
    exact isWeakPartialBMetric_two_sqDist.isWPBClosedBoundedSet_pair _ _
  refine isHausdorffPlusContractionWith_iff.mpr
    ⟨hCB, ⟨by norm_num, by norm_num⟩, fun x y ↦ ?_, fun x y hy ε hε ↦ ?_⟩
  · by_cases hx : x = 0
    · subst hx
      have h0 : symmPairContractionMap 0 \ {0} = ∅ := by
        ext z
        simp
      rw [h0, hausdorffPlusDist_empty_left]
      exact mul_nonneg (by norm_num) (isBMetric_two_sqDist.nonneg 0 y)
    · by_cases hy : y = 0
      · subst hy
        have h0 : symmPairContractionMap 0 \ {0} = ∅ := by
          ext z
          simp
        rw [h0, hausdorffPlusDist_empty_right]
        exact mul_nonneg (by norm_num) (isBMetric_two_sqDist.nonneg x 0)
      · have hx_not : x ∉ symmPairContractionMap x :=
          isMultivaluedFixedPt_iff.not.mp
            (not_isMultivaluedFixedPt_symmPairContractionMap hx)
        have hy_not : y ∉ symmPairContractionMap y :=
          isMultivaluedFixedPt_iff.not.mp
            (not_isMultivaluedFixedPt_symmPairContractionMap hy)
        rw [hausdorffPlusDist_sdiff_singleton_of_notMem hx_not hy_not,
          hausdorffPlusDist_sqDist_symmPairContractionMap, sqDist_apply]
        have hmul : x * y ≤ |x| * |y| := by
          rw [← abs_mul]
          exact le_abs_self (x * y)
        nlinarith [sq_abs x, sq_abs y]
  · refine ⟨(3 / 4 : ℝ) * y, by simp, ?_⟩
    rw [hausdorffPlusDist_sqDist_symmPairContractionMap, sqDist_apply]
    rw [symmPairContractionMap_apply, mem_insert_iff, mem_singleton_iff] at hy
    have habs_y : |y| = (3 / 4 : ℝ) * |x| := by
      rcases hy with rfl | rfl
      · rw [abs_mul, abs_of_neg (by norm_num : (-(3 / 4 : ℝ)) < 0)]
        ring
      · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
    have hy_sq : (y - (3 / 4 : ℝ) * y) ^ 2 = (9 / 16 : ℝ) * (|x| - |y|) ^ 2 := by
      calc
        (y - (3 / 4 : ℝ) * y) ^ 2 = (1 / 16 : ℝ) * y ^ 2 := by ring
        _ = (1 / 16 : ℝ) * |y| ^ 2 := by rw [sq_abs]
        _ = (9 / 16 : ℝ) * (|x| - |y|) ^ 2 := by rw [habs_y]; ring
    linarith

/-- On $(\mathbb{R}, \mathrm{sqDist})$, `symmPairContractionMap` is an
$\mathcal{H}_{\sigma_b}^+$-contraction. -/
theorem isHausdorffPlusContraction_symmPairContractionMap :
    IsHausdorffPlusContraction sqDist symmPairContractionMap :=
  isHausdorffPlusContractionWith_symmPairContractionMap.isHausdorffPlusContraction

/-! ### Pointwise-$k$ Fixed-Point-Free Counterexample on $[2, \infty)$ -/

/-- Pointwise variant of `IsHausdorffPlusContraction` corresponding to the literal quantifier order
in Section 3, Definition 3.5 `(1')` (label: `D3`, `main.tex:235`), in which $k \in (0, 1)$ is
allowed to depend on each pair $(x, y) \in X \times X$. -/
@[expose]
def IsPointwiseHausdorffPlusContraction {X : Type*} (σ : X → X → ℝ) (T : X → Set X) : Prop :=
  IsWPBClosedBoundedMap σ T ∧
    (∀ x y : X, ∃ k ∈ Set.Ioo 0 1,
      hausdorffPlusDist σ (T x \ {x}) (T y \ {y}) ≤ k * σ x y) ∧
    ∀ x : X, ∀ y ∈ T x, ∀ ε > 0, ∃ z ∈ T y, σ y z ≤ hausdorffPlusDist σ (T x) (T y) + ε

lemma isPointwiseHausdorffPlusContraction_def {X : Type*} (σ : X → X → ℝ) (T : X → Set X) :
    IsPointwiseHausdorffPlusContraction σ T =
      (IsWPBClosedBoundedMap σ T ∧
        (∀ x y : X, ∃ k ∈ Set.Ioo 0 1,
          hausdorffPlusDist σ (T x \ {x}) (T y \ {y}) ≤ k * σ x y) ∧
        ∀ x : X, ∀ y ∈ T x, ∀ ε > 0,
          ∃ z ∈ T y, σ y z ≤ hausdorffPlusDist σ (T x) (T y) + ε) := rfl

@[grind =]
lemma isPointwiseHausdorffPlusContraction_iff {X : Type*} {σ : X → X → ℝ} {T : X → Set X} :
    IsPointwiseHausdorffPlusContraction σ T ↔
      IsWPBClosedBoundedMap σ T ∧
        (∀ x y : X, ∃ k ∈ Set.Ioo 0 1,
          hausdorffPlusDist σ (T x \ {x}) (T y \ {y}) ≤ k * σ x y) ∧
        ∀ x : X, ∀ y ∈ T x, ∀ ε > 0,
          ∃ z ∈ T y, σ y z ≤ hausdorffPlusDist σ (T x) (T y) + ε := Iff.rfl

/-- The Euclidean distance $|x - y|$ restricted to the closed ray $[2, \infty)$. -/
@[expose]
noncomputable def distFromTwo (x y : {r : ℝ // 2 ≤ r}) : ℝ :=
  |(x : ℝ) - (y : ℝ)|

lemma distFromTwo_def (x y : {r : ℝ // 2 ≤ r}) :
    distFromTwo x y = |(x : ℝ) - (y : ℝ)| := rfl

@[simp, grind =]
lemma distFromTwo_apply (x y : {r : ℝ // 2 ≤ r}) :
    distFromTwo x y = |(x : ℝ) - (y : ℝ)| := rfl

/-- The singleton-valued mapping $T(x) = \{x + \frac{1}{x}\}$ on $[2, \infty)$. -/
@[expose]
noncomputable def addInvSingletonMap (x : {r : ℝ // 2 ≤ r}) : Set {r : ℝ // 2 ≤ r} :=
  {⟨(x : ℝ) + 1 / (x : ℝ),
    le_add_of_le_of_nonneg x.2 (one_div_nonneg.mpr (zero_le_two.trans x.2))⟩}

lemma addInvSingletonMap_def (x : {r : ℝ // 2 ≤ r}) :
    addInvSingletonMap x =
      {⟨(x : ℝ) + 1 / (x : ℝ),
        le_add_of_le_of_nonneg x.2 (one_div_nonneg.mpr (zero_le_two.trans x.2))⟩} := rfl

@[simp, grind =]
lemma addInvSingletonMap_apply (x : {r : ℝ // 2 ≤ r}) :
    addInvSingletonMap x =
      {⟨(x : ℝ) + 1 / (x : ℝ),
        le_add_of_le_of_nonneg x.2 (one_div_nonneg.mpr (zero_le_two.trans x.2))⟩} := rfl

private lemma distFromTwo_eq_dist :
    distFromTwo = (dist : {r : ℝ // 2 ≤ r} → {r : ℝ // 2 ≤ r} → ℝ) := by
  ext x y
  simp [Subtype.dist_eq, Real.dist_eq]

private lemma isBMetric_one_distFromTwo : IsBMetric 1 distFromTwo := by
  rw [distFromTwo_eq_dist]
  exact isBMetric_dist

/-- `distFromTwo` is a weak partial $b$-metric with constant $s = 1$ on $[2, \infty)$. -/
theorem isWeakPartialBMetric_one_distFromTwo : IsWeakPartialBMetric 1 distFromTwo :=
  isBMetric_one_distFromTwo.isWeakPartialBMetric

/-- `distFromTwo` is a weak partial metric on $[2, \infty)$. -/
theorem isWeakPartialMetric_distFromTwo : IsWeakPartialMetric distFromTwo :=
  isWeakPartialBMetric_one_iff.mp isWeakPartialBMetric_one_distFromTwo

/-- $([2, \infty), \mathrm{distFromTwo})$ is a complete weak partial ($b$-)metric space. -/
theorem isWeakPartialBComplete_distFromTwo : IsWeakPartialBComplete distFromTwo := by
  rw [isWeakPartialBComplete_iff]
  have heq : symmDist distFromTwo = distFromTwo := by
    ext x y
    simpa using symmDist_of_const_self 0 isBMetric_one_distFromTwo.self x y
  rw [heq, isComplete_iff]
  intro x hx
  have hcauchy : CauchySeq (fun n ↦ (x n : ℝ)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases isCauchySeq_iff.mp hx ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    simpa only [distFromTwo_apply] using hN m hm n hn
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨l, hl⟩
  refine ⟨⟨l, ge_of_tendsto' hl fun n ↦ (x n).2⟩, convergesTo_iff.mpr ?_⟩
  have hsub : Tendsto (fun n ↦ (x n : ℝ) - l) atTop (nhds 0) := by
    simpa using hl.sub_const l
  simpa only [distFromTwo_apply, abs_zero] using hsub.abs

/-- `addInvSingletonMap` admits no multivalued fixed point in $[2, \infty)$
(refuting Section 4, Theorem 4.1, label: `TH1`, under literal Definition 3.5 `(1')`,
label: `D3`). -/
theorem not_exists_fixedPt_addInvSingletonMap :
    ¬ ∃ u : {r : ℝ // 2 ≤ r}, IsMultivaluedFixedPt addInvSingletonMap u := by
  rintro ⟨u, hu⟩
  rw [isMultivaluedFixedPt_iff, addInvSingletonMap_apply, mem_singleton_iff,
    Subtype.ext_iff] at hu
  dsimp only at hu
  have hpos : 0 < 1 / (u : ℝ) := one_div_pos.mpr (lt_of_lt_of_le zero_lt_two u.2)
  linarith

/-- On $([2, \infty), \mathrm{distFromTwo})$, `addInvSingletonMap` satisfies
`IsPointwiseHausdorffPlusContraction` (literal Section 3, Definition 3.5 `(1')`, label: `D3`). -/
theorem isPointwiseHausdorffPlusContraction_addInvSingletonMap :
    IsPointwiseHausdorffPlusContraction distFromTwo addInvSingletonMap := by
  let f : {r : ℝ // 2 ≤ r} → {r : ℝ // 2 ≤ r} := fun x ↦
    ⟨(x : ℝ) + 1 / (x : ℝ),
      le_add_of_le_of_nonneg x.2 (one_div_nonneg.mpr (zero_le_two.trans x.2))⟩
  have hσ := isWeakPartialBMetric_one_distFromTwo
  refine isPointwiseHausdorffPlusContraction_iff.mpr
    ⟨hσ.isWPBClosedBoundedMap_singleton f, fun x y ↦ ?_, fun x y hy ε hε ↦ ?_⟩
  · have hx_not : x ∉ addInvSingletonMap x := fun hx ↦
      not_exists_fixedPt_addInvSingletonMap ⟨x, hx⟩
    have hy_not : y ∉ addInvSingletonMap y := fun hy ↦
      not_exists_fixedPt_addInvSingletonMap ⟨y, hy⟩
    have hxy4 : 4 ≤ (x : ℝ) * (y : ℝ) := by nlinarith [x.2, y.2]
    have hxy_pos : 0 < (x : ℝ) * (y : ℝ) := by linarith
    let k : ℝ := 1 - 1 / ((x : ℝ) * (y : ℝ))
    have hk_pos : 0 < k := by
      have hle : 1 / ((x : ℝ) * (y : ℝ)) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) hxy4
      dsimp only [k]
      linarith
    have hk_lt : k < 1 := by
      have hpos : 0 < 1 / ((x : ℝ) * (y : ℝ)) := one_div_pos.mpr hxy_pos
      dsimp only [k]
      linarith
    refine ⟨k, ⟨hk_pos, hk_lt⟩, ?_⟩
    rw [hausdorffPlusDist_sdiff_singleton_of_notMem hx_not hy_not,
      addInvSingletonMap_apply, addInvSingletonMap_apply, hσ.hausdorffPlusDist_singleton_eq]
    simp only [distFromTwo_apply]
    have hx_ne : (x : ℝ) ≠ 0 := by linarith [x.2]
    have hy_ne : (y : ℝ) ≠ 0 := by linarith [y.2]
    have hdiff : ((x : ℝ) + 1 / (x : ℝ)) - ((y : ℝ) + 1 / (y : ℝ)) =
        k * ((x : ℝ) - (y : ℝ)) := by
      dsimp only [k]
      field_simp [hx_ne, hy_ne]
      ring
    rw [hdiff, abs_mul, abs_of_pos hk_pos]
  · rw [addInvSingletonMap_apply, mem_singleton_iff] at hy
    subst hy
    refine ⟨f (f x), by simp [f], ?_⟩
    rw [addInvSingletonMap_apply, addInvSingletonMap_apply, hσ.hausdorffPlusDist_singleton_eq]
    linarith

end Papers.arxiv_1811_07313
