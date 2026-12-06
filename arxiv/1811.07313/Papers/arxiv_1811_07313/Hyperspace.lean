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

public import Papers.arxiv_1811_07313.Defs

import Mathlib.Tactic

/-!
# Excess Functional, $\mathcal{H}_{\sigma_b}^+$-Type Hausdorff Metric, and Multivalued Contractions

This module formalizes the excess functional $\delta_\sigma$, the $\mathcal{H}_{\sigma_b}^+$-type
Hausdorff distance on the closed-bounded hyperspace $CB^\sigma(X)$, their algebraic and metric-like
properties, and $\mathcal{H}_{\sigma_b}^+$-type multivalued contractions from Sections 2–3 of
Tanzeela Kanwal and Azhar Hussain, *"Weak partial $b$-metric space and Nadler's theorem"*
(`arXiv:1811.07313v1`):

1. **Guarded excess functional $\delta_\sigma$ and $\mathcal{H}_{\sigma_b}^+$-type Hausdorff
   distance**: `excessDist`, `hausdorffPlusDist`, evaluation on empty sets, singletons, and
   two-point sets, set-difference invariance outside the sets, and comparison with
   `hausdorffPompeiuDist`.
2. **Boundedness, order bounds, and excess properties on $CB^\sigma(X)$**:
   `IsBoundedSet.bddAbove_image_self`, `IsWeakPartialBMetric.bddAbove_image_ptSetDist`,
   `IsWeakPartialBMetric.excessDist_le_iff`, nonnegativity, and set-level and bundled
   `WPBClosedBoundeds` formulations of self-excess, monotonicity, subset separation, and the
   relaxed $b$-triangle inequality, together with $s = 1$ specializations for
   `IsWeakPartialMetric`.
3. **Properties of $\mathcal{H}_{\sigma_b}^+$ on $CB^\sigma(X)$**: symmetry, the relaxed
   $b$-triangle inequality, set-equality separation $\mathcal{H}_{\sigma_b}^+(U, V) = 0 \implies
   U = V$, the symmetric small-self-distance inequality
   $\frac{1}{2}(\mathcal{H}_{\sigma_b}^+(U, U) + \mathcal{H}_{\sigma_b}^+(V, V)) \le
   \mathcal{H}_{\sigma_b}^+(U, V)$, the sharp unconditional bound
   $\mathcal{H}_{\sigma_b}^+(U, U) \le 2 \mathcal{H}_{\sigma_b}^+(U, V)$, sufficient conditions for
   $\mathcal{H}_{\sigma_b}^+(U, U) \le \mathcal{H}_{\sigma_b}^+(U, V)$ (ordered self-excess,
   constant self-distance, and $b$-metrics), and counterexamples on $\mathbb{R}$ when
   self-distances vary.
4. **Multivalued $\mathcal{H}_{\sigma_b}^+$-contractions**: `IsHausdorffPlusContractionWith`,
   `IsHausdorffPlusContraction`, and single-valued contraction constructors.

## Main declarations

- `Papers.arxiv_1811_07313.excessDist`, `Papers.arxiv_1811_07313.hausdorffPlusDist`,
  `Papers.arxiv_1811_07313.hausdorffPompeiuDist`,
  `Papers.arxiv_1811_07313.hausdorffPompeiuDist_eq_max_excessDist`,
  `Papers.arxiv_1811_07313.hausdorffPlusDist_le_hausdorffPompeiuDist`.
- `Papers.arxiv_1811_07313.IsWeakPartialBMetric.bddAbove_image_ptSetDist`,
  `Papers.arxiv_1811_07313.IsWeakPartialBMetric.ptSetDist_le_excessDist`,
  `Papers.arxiv_1811_07313.IsWeakPartialBMetric.excessDist_le_iff`,
  `Papers.arxiv_1811_07313.IsWeakPartialBMetric.excessDist_nonneg`,
  `Papers.arxiv_1811_07313.IsWeakPartialBMetric.hausdorffPlusDist_nonneg`.
- `Papers.arxiv_1811_07313.IsWeakPartialBMetric.excessDist_self_eq_sSup`,
  `Papers.arxiv_1811_07313.IsWeakPartialBMetric.excessDist_self_le`,
  `Papers.arxiv_1811_07313.IsWeakPartialBMetric.subset_of_excessDist_eq_zero`,
  `Papers.arxiv_1811_07313.IsWeakPartialBMetric.excessDist_triangle`, and bundled
  `WPBClosedBoundeds` / `IsWeakPartialMetric` counterparts.
- `Papers.arxiv_1811_07313.IsWeakPartialBMetric.hausdorffPlusDist_self_add_self_div_two_le`,
  `Papers.arxiv_1811_07313.IsWeakPartialBMetric.hausdorffPlusDist_self_le_two_mul`,
  `Papers.arxiv_1811_07313.IsWeakPartialBMetric.hausdorffPlusDist_self_le_of_const_self`,
  `Papers.arxiv_1811_07313.IsBMetric.hausdorffPlusDist_self_le`,
  `Papers.arxiv_1811_07313.exists_isWeakPartialMetric_hausdorffPlusDist_lt_self_real`,
  `Papers.arxiv_1811_07313.exists_isWeakPartialBMetric_hausdorffPlusDist_lt_self_real`,
  `Papers.arxiv_1811_07313.IsWeakPartialBMetric.hausdorffPlusDist_triangle`,
  `Papers.arxiv_1811_07313.IsWeakPartialBMetric.eq_of_hausdorffPlusDist_eq_zero`.
- `Papers.arxiv_1811_07313.IsHausdorffPlusContractionWith`,
  `Papers.arxiv_1811_07313.IsHausdorffPlusContraction`,
  `Papers.arxiv_1811_07313.IsWeakPartialBMetric.isHausdorffPlusContractionWith_singleton`,
  `Papers.arxiv_1811_07313.IsWeakPartialBMetric.isHausdorffPlusContraction_singleton`.

## Source correspondence

- `arXiv:1811.07313v1`, Section 2 (lines 88–90, Definition 2.2 lines 103–107) & Section 3
  (lines 172–174, Definition 3.4 lines 207–212): `excessDist`, `hausdorffPlusDist`.
- `arXiv:1811.07313v1`, Section 2 (Proposition 2.1, lines 95–102) & Section 3 (Proposition 3.1,
  lines 179–206): `IsWeakPartialBMetric.excessDist_self_eq_sSup`,
  `IsWeakPartialBMetric.excessDist_self_le`, `IsWeakPartialBMetric.subset_of_excessDist_eq_zero`,
  `IsWeakPartialBMetric.excessDist_triangle`, `WPBClosedBoundeds.excessDist_self_eq_sSup`,
  `WPBClosedBoundeds.excessDist_self_le`, `WPBClosedBoundeds.subset_of_excessDist_eq_zero`,
  `WPBClosedBoundeds.le_of_excessDist_eq_zero`, `WPBClosedBoundeds.excessDist_triangle`,
  `IsWeakPartialMetric.excessDist_self_eq_sSup`, `IsWeakPartialMetric.excessDist_self_le`,
  `IsWeakPartialMetric.subset_of_excessDist_eq_zero`, `IsWeakPartialMetric.excessDist_triangle`.
- `arXiv:1811.07313v1`, Section 2 (Proposition 2.2, lines 109–116) & Section 3 (Proposition 3.2,
  lines 214–231): `hausdorffPlusDist_comm`,
  `IsWeakPartialBMetric.hausdorffPlusDist_self_add_self_div_two_le`,
  `IsWeakPartialBMetric.hausdorffPlusDist_self_le_two_mul`,
  `IsWeakPartialBMetric.hausdorffPlusDist_self_le_of_self_le`,
  `IsWeakPartialBMetric.hausdorffPlusDist_self_le_of_const_self`,
  `IsBMetric.hausdorffPlusDist_self_le`,
  `exists_isWeakPartialMetric_hausdorffPlusDist_lt_self_real`,
  `exists_isWeakPartialBMetric_hausdorffPlusDist_lt_self_real`,
  `IsWeakPartialBMetric.hausdorffPlusDist_triangle`,
  `IsWeakPartialBMetric.eq_of_hausdorffPlusDist_eq_zero`, and `WPBClosedBoundeds` /
  `IsWeakPartialMetric` counterparts.
- `arXiv:1811.07313v1`, Section 2 (Definition 2.3, lines 117–123) & Section 3 (Definition 3.5,
  lines 232–238): `IsHausdorffPlusContractionWith`, `IsHausdorffPlusContraction`,
  `IsWeakPartialBMetric.isHausdorffPlusContractionWith_singleton`,
  `IsWeakPartialBMetric.isHausdorffPlusContraction_singleton`.

## Implementation notes

See `README.md` (`## Formalization Notes`) for details on Proposition 2.2 `(wh1)`,
Proposition 3.2 `(whb1)`, and Definition 3.5 `(1')`.
-/

public section

open Set
open scoped Topology

namespace Papers.arxiv_1811_07313

/-! ### Guarded Excess Functional $\delta_\sigma$ and $\mathcal{H}_{\sigma_b}^+$-Type Distance -/

section ExcessAndHausdorffPlus

variable {X : Type*}

/-- The Hausdorff–Pompeiu distance
$h_\sigma(U, V) = \max\{\sup_{u \in U} \sigma(u, V), \sup_{v \in V} \sigma(v, U)\}$. -/
@[expose]
noncomputable def hausdorffPompeiuDist (σ : X → X → ℝ) (U V : Set X) : ℝ :=
  max (sSup ((fun u ↦ ptSetDist σ u V) '' U)) (sSup ((fun v ↦ ptSetDist σ v U) '' V))

/-- Definitional unfolding of `hausdorffPompeiuDist`. -/
lemma hausdorffPompeiuDist_def (σ : X → X → ℝ) (U V : Set X) :
    hausdorffPompeiuDist σ U V =
      max (sSup ((fun u ↦ ptSetDist σ u V) '' U)) (sSup ((fun v ↦ ptSetDist σ v U) '' V)) := rfl

/-- The guarded excess functional $\delta_\sigma(U, V) = \sup_{u \in U} \sigma(u, V)$ for nonempty
subsets $U, V \subseteq X$, taking the value $0$ when $U = \emptyset$ or $V = \emptyset$
(Section 2, `main.tex:87-88`; Section 3, `main.tex:172-173`). -/
@[expose]
noncomputable def excessDist (σ : X → X → ℝ) (U V : Set X) : ℝ :=
  @ite ℝ (U.Nonempty ∧ V.Nonempty) (Classical.propDecidable _)
    (sSup ((fun u ↦ ptSetDist σ u V) '' U)) 0

lemma excessDist_def (σ : X → X → ℝ) (U V : Set X) :
    excessDist σ U V =
      @ite ℝ (U.Nonempty ∧ V.Nonempty) (Classical.propDecidable _)
        (sSup ((fun u ↦ ptSetDist σ u V) '' U)) 0 := rfl

/-- When both $U$ and $V$ are nonempty, `excessDist σ U V` equals
$\sup_{u \in U} \sigma(u, V)$. -/
lemma excessDist_of_nonempty {σ : X → X → ℝ} {U V : Set X} (hU : U.Nonempty) (hV : V.Nonempty) :
    excessDist σ U V = sSup ((fun u ↦ ptSetDist σ u V) '' U) := by
  simp [excessDist_def, hU, hV]

@[simp, grind =]
lemma excessDist_empty_left (σ : X → X → ℝ) (V : Set X) : excessDist σ ∅ V = 0 := by
  simp [excessDist_def]

@[simp, grind =]
lemma excessDist_empty_right (σ : X → X → ℝ) (U : Set X) : excessDist σ U ∅ = 0 := by
  simp [excessDist_def]

/-- Excess from a singleton $\{a\}$ to any nonempty set $V$ equals the point-to-set distance
$\sigma(a, V)$. -/
lemma excessDist_singleton_left (σ : X → X → ℝ) (a : X) {V : Set X} (hV : V.Nonempty) :
    excessDist σ ({a} : Set X) V = ptSetDist σ a V := by
  rw [excessDist_of_nonempty (singleton_nonempty a) hV, image_singleton, csSup_singleton]

@[simp, grind =]
lemma excessDist_singleton (σ : X → X → ℝ) (x y : X) :
    excessDist σ ({x} : Set X) ({y} : Set X) = σ x y := by
  rw [excessDist_singleton_left σ x (singleton_nonempty y), ptSetDist_singleton]

/-- Point-to-set distance to a two-element set $\{a, b\}$ equals
$\min(\sigma(x, a), \sigma(x, b))$. -/
lemma ptSetDist_pair (σ : X → X → ℝ) (x a b : X) :
    ptSetDist σ x ({a, b} : Set X) = min (σ x a) (σ x b) := by
  rw [ptSetDist_def, image_pair, csInf_pair]

/-- Excess from a two-element set $\{a, b\}$ to any nonempty set $V$ equals
$\max(\sigma(a, V), \sigma(b, V))$. -/
lemma excessDist_pair_left (σ : X → X → ℝ) (a b : X) {V : Set X} (hV : V.Nonempty) :
    excessDist σ ({a, b} : Set X) V = max (ptSetDist σ a V) (ptSetDist σ b V) := by
  rw [excessDist_of_nonempty (insert_nonempty a {b}) hV, image_pair, csSup_pair]

/-- The $\mathcal{H}_{\sigma_b}^+$-type Hausdorff distance
$\mathcal{H}_{\sigma_b}^+(U, V) = \frac{1}{2}(\delta_\sigma(U, V) + \delta_\sigma(V, U))$
(Section 2, Definition 2.2, `main.tex:103-107`; Section 3, Definition 3.4, label: `D2`,
`main.tex:207-212`). -/
@[expose]
noncomputable def hausdorffPlusDist (σ : X → X → ℝ) (U V : Set X) : ℝ :=
  (excessDist σ U V + excessDist σ V U) / 2

lemma hausdorffPlusDist_def (σ : X → X → ℝ) (U V : Set X) :
    hausdorffPlusDist σ U V = (excessDist σ U V + excessDist σ V U) / 2 := rfl

@[simp, grind =]
lemma hausdorffPlusDist_empty_left (σ : X → X → ℝ) (V : Set X) :
    hausdorffPlusDist σ ∅ V = 0 := by
  simp [hausdorffPlusDist_def]

@[simp, grind =]
lemma hausdorffPlusDist_empty_right (σ : X → X → ℝ) (U : Set X) :
    hausdorffPlusDist σ U ∅ = 0 := by
  simp [hausdorffPlusDist_def]

@[simp, grind =]
lemma hausdorffPlusDist_self (σ : X → X → ℝ) (U : Set X) :
    hausdorffPlusDist σ U U = excessDist σ U U := by
  rw [hausdorffPlusDist_def]
  ring

@[simp, grind =]
lemma hausdorffPlusDist_singleton (σ : X → X → ℝ) (x y : X) :
    hausdorffPlusDist σ ({x} : Set X) ({y} : Set X) = (σ x y + σ y x) / 2 := by
  simp [hausdorffPlusDist_def]

/-- In a weak partial $b$-metric space, $\mathcal{H}_{\sigma_b}^+(\{x\}, \{y\}) = \sigma(x, y)$ by
symmetry of $\sigma$. -/
theorem IsWeakPartialBMetric.hausdorffPlusDist_singleton_eq {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) (x y : X) :
    hausdorffPlusDist σ ({x} : Set X) ({y} : Set X) = σ x y := by
  rw [hausdorffPlusDist_singleton, hσ.symm y x]
  ring

/-- Symmetry of `hausdorffPlusDist` (Section 2, Proposition 2.2 `(wh2)`; Section 3,
Proposition 3.2 `(whb2)`, label: `P2`). -/
lemma hausdorffPlusDist_comm (σ : X → X → ℝ) (U V : Set X) :
    hausdorffPlusDist σ U V = hausdorffPlusDist σ V U := by
  rw [hausdorffPlusDist_def, hausdorffPlusDist_def, add_comm]

/-- Removing singletons disjoint from $U$ and $V$ leaves `hausdorffPlusDist` unchanged. -/
lemma hausdorffPlusDist_sdiff_singleton_of_notMem {σ : X → X → ℝ} {U V : Set X} {x y : X}
    (hx : x ∉ U) (hy : y ∉ V) :
    hausdorffPlusDist σ (U \ {x}) (V \ {y}) = hausdorffPlusDist σ U V := by
  rw [sdiff_singleton_eq_self hx, sdiff_singleton_eq_self hy]

/-- For nonempty sets $U, V \subseteq X$, `hausdorffPompeiuDist` equals the maximum of the
two directed excesses `excessDist σ U V` and `excessDist σ V U`. -/
theorem hausdorffPompeiuDist_eq_max_excessDist (σ : X → X → ℝ) {U V : Set X} (hU : U.Nonempty)
    (hV : V.Nonempty) :
    hausdorffPompeiuDist σ U V = max (excessDist σ U V) (excessDist σ V U) := by
  rw [hausdorffPompeiuDist_def, excessDist_of_nonempty hU hV, excessDist_of_nonempty hV hU]

/-- For nonempty sets $U, V \subseteq X$, the arithmetic-mean Hausdorff distance
`hausdorffPlusDist` is bounded above by `hausdorffPompeiuDist`. -/
theorem hausdorffPlusDist_le_hausdorffPompeiuDist (σ : X → X → ℝ) {U V : Set X} (hU : U.Nonempty)
    (hV : V.Nonempty) :
    hausdorffPlusDist σ U V ≤ hausdorffPompeiuDist σ U V := by
  rw [hausdorffPlusDist_def, hausdorffPompeiuDist_eq_max_excessDist σ hU hV]
  linarith [le_max_left (excessDist σ U V) (excessDist σ V U),
    le_max_right (excessDist σ U V) (excessDist σ V U)]

end ExcessAndHausdorffPlus

/-! ### Boundedness and Order Helpers for `excessDist` and `hausdorffPlusDist` -/

section BoundednessHelpers

variable {X : Type*}

/-- Every two-element subset $\{x, y\}$ of a weak partial $b$-metric space belongs to
$CB^\sigma(X)$. -/
theorem IsWeakPartialBMetric.isWPBClosedBoundedSet_pair {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) (x y : X) :
    IsWPBClosedBoundedSet σ ({x, y} : Set X) := by
  refine ⟨insert_nonempty x {y}, ?_, ?_⟩
  · rw [isWPBClosed_iff]
    have hx : @IsClosed X (wpbTopology σ) {x} := isWPBClosed_iff.mp (hσ.isWPBClosed_singleton x)
    have hy : @IsClosed X (wpbTopology σ) {y} := isWPBClosed_iff.mp (hσ.isWPBClosed_singleton y)
    rw [insert_eq]
    exact @IsClosed.union X {x} {y} (wpbTopology σ) hx hy
  · rw [isBoundedSet_iff]
    refine ⟨max (max (σ x x) (σ y y)) (σ x y), ?_, fun a ha b hb ↦ ?_⟩
    · exact (hσ.nonneg x y).trans (le_max_right _ _)
    · rcases mem_insert_iff.mp ha with ha' | ha' <;>
        rcases mem_insert_iff.mp hb with hb' | hb'
      · rw [ha', hb']
        exact (le_max_left (σ x x) (σ y y)).trans (le_max_left _ _)
      · rw [ha', mem_singleton_iff.mp hb']
        exact le_max_right _ _
      · rw [mem_singleton_iff.mp ha', hb', hσ.symm y x]
        exact le_max_right _ _
      · rw [mem_singleton_iff.mp ha', mem_singleton_iff.mp hb']
        exact (le_max_right (σ x x) (σ y y)).trans (le_max_left _ _)

/-- For any $\sigma$-bounded subset $U \subseteq X$, the set of self-distances
$\{\sigma(u, u) \mid u \in U\}$ is bounded above in $\mathbb{R}$. -/
theorem IsBoundedSet.bddAbove_image_self {σ : X → X → ℝ} {U : Set X} (hU : IsBoundedSet σ U) :
    BddAbove ((fun u ↦ σ u u) '' U) := by
  rcases isBoundedSet_iff.mp hU with ⟨M, _, hM⟩
  refine ⟨M, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact hM u hu u hu

/-- If $U \subseteq X$ is $\sigma$-bounded and $V \subseteq X$ is nonempty, then
$\{\sigma(u, V) \mid u \in U\}$ is bounded above in $\mathbb{R}$. -/
theorem IsWeakPartialBMetric.bddAbove_image_ptSetDist {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {U V : Set X} (hU : IsBoundedSet σ U) (hV : V.Nonempty) :
    BddAbove ((fun u ↦ ptSetDist σ u V) '' U) := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · simp
  · rcases hV with ⟨v₀, hv₀⟩
    rcases isBoundedSet_iff.mp hU with ⟨M, _, hM⟩
    refine ⟨s * (M + σ u₀ v₀), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    calc
      ptSetDist σ u V ≤ σ u v₀ := hσ.ptSetDist_le_of_mem u hv₀
      _ ≤ s * (σ u u₀ + σ u₀ v₀) := hσ.triangle u v₀ u₀
      _ ≤ s * (M + σ u₀ v₀) :=
        mul_le_mul_of_nonneg_left (by linarith [hM u hu u₀ hu₀]) hσ.s_nonneg

/-- Point-to-set excess bound: if $U$ is $\sigma$-bounded, $V$ is nonempty, and $u \in U$, then
$\sigma(u, V) \le \delta_\sigma(U, V)$. -/
theorem IsWeakPartialBMetric.ptSetDist_le_excessDist {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {U V : Set X} (hU : IsBoundedSet σ U) (hV : V.Nonempty)
    {u : X} (hu : u ∈ U) :
    ptSetDist σ u V ≤ excessDist σ U V := by
  rw [excessDist_of_nonempty ⟨u, hu⟩ hV]
  exact le_csSup (hσ.bddAbove_image_ptSetDist hU hV) ⟨u, hu, rfl⟩

/-- Relaxed $b$-triangle bound through a member of $U$: if $U$ is $\sigma$-bounded, $V$ is
nonempty, and $u \in U$, then $\sigma(x, V) \le s (\sigma(x, u) + \delta_\sigma(U, V))$. -/
theorem IsWeakPartialBMetric.ptSetDist_le_mul_add_excessDist {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {U V : Set X} (hU : IsBoundedSet σ U) (hV : V.Nonempty)
    (x : X) {u : X} (hu : u ∈ U) :
    ptSetDist σ x V ≤ s * (σ x u + excessDist σ U V) := by
  calc
    ptSetDist σ x V ≤ s * (σ x u + ptSetDist σ u V) := hσ.ptSetDist_le_mul_add_wpb hV x u
    _ ≤ s * (σ x u + excessDist σ U V) :=
      mul_le_mul_of_nonneg_left
        (by linarith [hσ.ptSetDist_le_excessDist hU hV hu]) hσ.s_nonneg

/-- Least-upper-bound characterization of $\delta_\sigma(U, V)$ for nonempty $\sigma$-bounded $U$
and nonempty $V$. -/
theorem IsWeakPartialBMetric.excessDist_le_iff {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {U V : Set X} (hUne : U.Nonempty) (hUbdd : IsBoundedSet σ U)
    (hVne : V.Nonempty) {c : ℝ} :
    excessDist σ U V ≤ c ↔ ∀ u ∈ U, ptSetDist σ u V ≤ c := by
  rw [excessDist_of_nonempty hUne hVne,
    csSup_le_iff (hσ.bddAbove_image_ptSetDist hUbdd hVne) (hUne.image _)]
  simp

/-- Nonnegativity of `excessDist` in any weak partial $b$-metric space. -/
theorem IsWeakPartialBMetric.excessDist_nonneg {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) (U V : Set X) :
    0 ≤ excessDist σ U V := by
  classical
  rw [excessDist_def]
  split_ifs with hne
  · refine Real.sSup_nonneg ?_
    rintro _ ⟨u, _, rfl⟩
    exact hσ.ptSetDist_nonneg_wpb hne.2 u
  · exact le_rfl

/-- Nonnegativity of `hausdorffPlusDist` in any weak partial $b$-metric space. -/
theorem IsWeakPartialBMetric.hausdorffPlusDist_nonneg {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) (U V : Set X) :
    0 ≤ hausdorffPlusDist σ U V := by
  rw [hausdorffPlusDist_def]
  linarith [hσ.excessDist_nonneg U V, hσ.excessDist_nonneg V U]

/-- Upper bound $\delta_\sigma(U, V) \le 2 \mathcal{H}_{\sigma_b}^+(U, V)$ in a weak partial
$b$-metric space. -/
theorem IsWeakPartialBMetric.excessDist_le_two_mul_hausdorffPlusDist {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) (U V : Set X) :
    excessDist σ U V ≤ 2 * hausdorffPlusDist σ U V := by
  rw [hausdorffPlusDist_def]
  linarith [hσ.excessDist_nonneg V U]

/-- Symmetric upper bound $\delta_\sigma(V, U) \le 2 \mathcal{H}_{\sigma_b}^+(U, V)$ in a weak
partial $b$-metric space. -/
theorem IsWeakPartialBMetric.excessDist_right_le_two_mul_hausdorffPlusDist {s : ℝ}
    {σ : X → X → ℝ} (hσ : IsWeakPartialBMetric s σ) (U V : Set X) :
    excessDist σ V U ≤ 2 * hausdorffPlusDist σ U V := by
  rw [hausdorffPlusDist_def]
  linarith [hσ.excessDist_nonneg U V]

/-- For nonempty subsets of a weak partial $b$-metric space,
`hausdorffPompeiuDist σ U V ≤ 2 * hausdorffPlusDist σ U V`. -/
theorem IsWeakPartialBMetric.hausdorffPompeiuDist_le_two_mul_hausdorffPlusDist {s : ℝ}
    {σ : X → X → ℝ} (hσ : IsWeakPartialBMetric s σ) {U V : Set X} (hU : U.Nonempty)
    (hV : V.Nonempty) :
    hausdorffPompeiuDist σ U V ≤ 2 * hausdorffPlusDist σ U V := by
  rw [hausdorffPompeiuDist_eq_max_excessDist σ hU hV]
  exact max_le (hσ.excessDist_le_two_mul_hausdorffPlusDist U V)
    (hσ.excessDist_right_le_two_mul_hausdorffPlusDist U V)

end BoundednessHelpers

/-! ### Properties of Excess $\delta_\sigma$ on $CB^\sigma(X)$ -/

section ExcessProperties

variable {X : Type*}

/-- Self-excess formula on $CB^\sigma(X)$: $\delta_\sigma(U, U) = \sup_{u \in U} \sigma(u, u)$
(Section 3, Proposition 3.1 `(i)`, label: `P1`). -/
theorem IsWeakPartialBMetric.excessDist_self_eq_sSup {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {U : Set X} (hU : IsWPBClosedBoundedSet σ U) :
    excessDist σ U U = sSup ((fun u ↦ σ u u) '' U) := by
  rw [excessDist_of_nonempty hU.nonempty hU.nonempty]
  congr 1
  exact image_congr fun u hu ↦ hσ.ptSetDist_eq_self_of_mem hu

/-- Self-excess lower bound on $CB^\sigma(X)$: $\delta_\sigma(U, U) \le \delta_\sigma(U, V)$
(Section 3, Proposition 3.1 `(ii)`, label: `P1`). -/
theorem IsWeakPartialBMetric.excessDist_self_le {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {U V : Set X} (hU : IsWPBClosedBoundedSet σ U)
    (hV : IsWPBClosedBoundedSet σ V) :
    excessDist σ U U ≤ excessDist σ U V := by
  rw [hσ.excessDist_le_iff hU.nonempty hU.isBoundedSet hU.nonempty]
  intro u hu
  rw [hσ.ptSetDist_eq_self_of_mem hu]
  exact (hσ.self_le_ptSetDist hV.nonempty u).trans
    (hσ.ptSetDist_le_excessDist hU.isBoundedSet hV.nonempty hu)

/-- Zero-excess inclusion criterion on $CB^\sigma(X)$: if $\delta_\sigma(U, V) = 0$, then
$U \subseteq V$ (Section 3, Proposition 3.1 `(iii)`, label: `P1`). -/
theorem IsWeakPartialBMetric.subset_of_excessDist_eq_zero {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {U V : Set X} (hU : IsWPBClosedBoundedSet σ U)
    (hV : IsWPBClosedBoundedSet σ V) (h0 : excessDist σ U V = 0) :
    U ⊆ V := by
  intro u hu
  have hle : ptSetDist σ u V ≤ 0 :=
    (hσ.ptSetDist_le_excessDist hU.isBoundedSet hV.nonempty hu).trans_eq h0
  have heq : ptSetDist σ u V = σ u u := by
    linarith [hσ.nonneg u u, hσ.self_le_ptSetDist hV.nonempty u]
  exact (hV.mem_iff_ptSetDist_eq_self hσ).mpr heq

/-- Relaxed $b$-triangle inequality for $\delta_\sigma$ on $CB^\sigma(X)$:
$\delta_\sigma(U, V) \le s (\delta_\sigma(U, Y) + \delta_\sigma(Y, V))$
(Section 3, Proposition 3.1 `(iv)`, label: `P1`). -/
theorem IsWeakPartialBMetric.excessDist_triangle {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {U V Y : Set X} (hU : IsWPBClosedBoundedSet σ U)
    (hV : IsWPBClosedBoundedSet σ V) (hY : IsWPBClosedBoundedSet σ Y) :
    excessDist σ U V ≤ s * (excessDist σ U Y + excessDist σ Y V) := by
  rw [hσ.excessDist_le_iff hU.nonempty hU.isBoundedSet hV.nonempty]
  intro u hu
  have hdiv_le : ptSetDist σ u V / s - excessDist σ Y V ≤ ptSetDist σ u Y := by
    rw [hσ.le_ptSetDist_iff_wpb hY.nonempty]
    intro y hy
    have hstep : ptSetDist σ u V ≤ s * (σ u y + excessDist σ Y V) :=
      hσ.ptSetDist_le_mul_add_excessDist hY.isBoundedSet hV.nonempty u hy
    have hdiv : ptSetDist σ u V / s ≤ σ u y + excessDist σ Y V :=
      (div_le_iff₀ hσ.pos).mpr (by linarith)
    linarith
  have huY : ptSetDist σ u Y ≤ excessDist σ U Y :=
    hσ.ptSetDist_le_excessDist hU.isBoundedSet hY.nonempty hu
  have hdiv_sum : ptSetDist σ u V / s ≤ excessDist σ U Y + excessDist σ Y V := by linarith
  have hmul := (div_le_iff₀ hσ.pos).mp hdiv_sum
  linarith

/-- Self-excess formula on $CB^q(X)$ in a weak partial metric space
(Section 2, Proposition 2.1 `(i)`, label: `r1`). -/
theorem IsWeakPartialMetric.excessDist_self_eq_sSup {q : X → X → ℝ} (hq : IsWeakPartialMetric q)
    {U : Set X} (hU : IsWPBClosedBoundedSet q U) :
    excessDist q U U = sSup ((fun u ↦ q u u) '' U) :=
  hq.isWeakPartialBMetric.excessDist_self_eq_sSup hU

/-- Self-excess lower bound on $CB^q(X)$ in a weak partial metric space:
$\delta_q(U, U) \le \delta_q(U, V)$ (Section 2, Proposition 2.1 `(ii)`, label: `r1`). -/
theorem IsWeakPartialMetric.excessDist_self_le {q : X → X → ℝ} (hq : IsWeakPartialMetric q)
    {U V : Set X} (hU : IsWPBClosedBoundedSet q U) (hV : IsWPBClosedBoundedSet q V) :
    excessDist q U U ≤ excessDist q U V :=
  hq.isWeakPartialBMetric.excessDist_self_le hU hV

/-- Zero-excess inclusion criterion on $CB^q(X)$ in a weak partial metric space:
$\delta_q(U, V) = 0 \implies U \subseteq V$ (Section 2, Proposition 2.1 `(iii)`, label: `r1`). -/
theorem IsWeakPartialMetric.subset_of_excessDist_eq_zero {q : X → X → ℝ}
    (hq : IsWeakPartialMetric q) {U V : Set X} (hU : IsWPBClosedBoundedSet q U)
    (hV : IsWPBClosedBoundedSet q V) (h0 : excessDist q U V = 0) :
    U ⊆ V :=
  hq.isWeakPartialBMetric.subset_of_excessDist_eq_zero hU hV h0

/-- Ordinary triangle inequality for $\delta_q$ on $CB^q(X)$ in a weak partial metric space:
$\delta_q(U, V) \le \delta_q(U, Y) + \delta_q(Y, V)$
(Section 2, Proposition 2.1 `(iv)`, label: `r1`). -/
theorem IsWeakPartialMetric.excessDist_triangle {q : X → X → ℝ} (hq : IsWeakPartialMetric q)
    {U V Y : Set X} (hU : IsWPBClosedBoundedSet q U) (hV : IsWPBClosedBoundedSet q V)
    (hY : IsWPBClosedBoundedSet q Y) :
    excessDist q U V ≤ excessDist q U Y + excessDist q Y V := by
  simpa using hq.isWeakPartialBMetric.excessDist_triangle hU hV hY

namespace WPBClosedBoundeds

/-- Partial order on `WPBClosedBoundeds σ` ordered by subset inclusion of carriers. -/
instance instPartialOrder (σ : X → X → ℝ) : PartialOrder (WPBClosedBoundeds σ) :=
  PartialOrder.ofSetLike (WPBClosedBoundeds σ)

/-- Bundled self-excess formula on `WPBClosedBoundeds σ`
(Section 3, Proposition 3.1 `(i)`, label: `P1`). -/
theorem excessDist_self_eq_sSup {s : ℝ} {σ : X → X → ℝ} (hσ : IsWeakPartialBMetric s σ)
    (U : WPBClosedBoundeds σ) :
    excessDist σ U U = sSup ((fun u ↦ σ u u) '' (U : Set X)) :=
  hσ.excessDist_self_eq_sSup U.isWPBClosedBoundedSet'

/-- Bundled self-excess lower bound on `WPBClosedBoundeds σ`
(Section 3, Proposition 3.1 `(ii)`, label: `P1`). -/
theorem excessDist_self_le {s : ℝ} {σ : X → X → ℝ} (hσ : IsWeakPartialBMetric s σ)
    (U V : WPBClosedBoundeds σ) :
    excessDist σ U U ≤ excessDist σ U V :=
  hσ.excessDist_self_le U.isWPBClosedBoundedSet' V.isWPBClosedBoundedSet'

/-- Bundled zero-excess carrier inclusion on `WPBClosedBoundeds σ`
(Section 3, Proposition 3.1 `(iii)`, label: `P1`). -/
theorem subset_of_excessDist_eq_zero {s : ℝ} {σ : X → X → ℝ} (hσ : IsWeakPartialBMetric s σ)
    {U V : WPBClosedBoundeds σ} (h0 : excessDist σ U V = 0) :
    (U : Set X) ⊆ (V : Set X) :=
  hσ.subset_of_excessDist_eq_zero U.isWPBClosedBoundedSet' V.isWPBClosedBoundedSet' h0

/-- Bundled zero-excess order comparison $U \le V$ on `WPBClosedBoundeds σ`. -/
theorem le_of_excessDist_eq_zero {s : ℝ} {σ : X → X → ℝ} (hσ : IsWeakPartialBMetric s σ)
    {U V : WPBClosedBoundeds σ} (h0 : excessDist σ U V = 0) :
    U ≤ V :=
  subset_of_excessDist_eq_zero hσ h0

/-- Bundled relaxed $b$-triangle inequality for `excessDist` on `WPBClosedBoundeds σ`
(Section 3, Proposition 3.1 `(iv)`, label: `P1`). -/
theorem excessDist_triangle {s : ℝ} {σ : X → X → ℝ} (hσ : IsWeakPartialBMetric s σ)
    (U V Y : WPBClosedBoundeds σ) :
    excessDist σ U V ≤ s * (excessDist σ U Y + excessDist σ Y V) :=
  hσ.excessDist_triangle U.isWPBClosedBoundedSet' V.isWPBClosedBoundedSet'
    Y.isWPBClosedBoundedSet'

end WPBClosedBoundeds

end ExcessProperties

/-! ### Properties of $\mathcal{H}_{\sigma_b}^+$ on $CB^\sigma(X)$ and Sharp Self-Distance Bounds -/

section HausdorffPlusProperties

variable {X : Type*}

/-- Symmetric small-self-distance inequality on $CB^\sigma(X)$:
$\frac{1}{2}(\mathcal{H}_{\sigma_b}^+(U, U) + \mathcal{H}_{\sigma_b}^+(V, V)) \le
\mathcal{H}_{\sigma_b}^+(U, V)$ (repaired Section 3, Proposition 3.2 `(whb1)`, label: `P2`). -/
theorem IsWeakPartialBMetric.hausdorffPlusDist_self_add_self_div_two_le {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {U V : Set X} (hU : IsWPBClosedBoundedSet σ U)
    (hV : IsWPBClosedBoundedSet σ V) :
    (hausdorffPlusDist σ U U + hausdorffPlusDist σ V V) / 2 ≤ hausdorffPlusDist σ U V := by
  rw [hausdorffPlusDist_self, hausdorffPlusDist_self, hausdorffPlusDist_def]
  linarith [hσ.excessDist_self_le hU hV, hσ.excessDist_self_le hV hU]

/-- Sharp unconditional self-distance bound on $CB^\sigma(X)$:
$\mathcal{H}_{\sigma_b}^+(U, U) \le 2 \mathcal{H}_{\sigma_b}^+(U, V)$
(repaired Section 3, Proposition 3.2 `(whb1)`, label: `P2`). -/
theorem IsWeakPartialBMetric.hausdorffPlusDist_self_le_two_mul {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {U V : Set X} (hU : IsWPBClosedBoundedSet σ U)
    (hV : IsWPBClosedBoundedSet σ V) :
    hausdorffPlusDist σ U U ≤ 2 * hausdorffPlusDist σ U V := by
  linarith [hσ.hausdorffPlusDist_self_add_self_div_two_le hU hV, hσ.hausdorffPlusDist_nonneg V V]

/-- Whenever $\mathcal{H}_{\sigma_b}^+(U, U) \le \mathcal{H}_{\sigma_b}^+(V, V)$ for
$U, V \in CB^\sigma(X)$, the unmodified bound
$\mathcal{H}_{\sigma_b}^+(U, U) \le \mathcal{H}_{\sigma_b}^+(U, V)$ holds
(Section 3, Proposition 3.2 `(whb1)`, label: `P2`). -/
theorem IsWeakPartialBMetric.hausdorffPlusDist_self_le_of_self_le {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {U V : Set X} (hU : IsWPBClosedBoundedSet σ U)
    (hV : IsWPBClosedBoundedSet σ V)
    (hle : hausdorffPlusDist σ U U ≤ hausdorffPlusDist σ V V) :
    hausdorffPlusDist σ U U ≤ hausdorffPlusDist σ U V := by
  linarith [hσ.hausdorffPlusDist_self_add_self_div_two_le hU hV]

/-- If all self-distances in $(X, \sigma)$ equal a constant $c$, then
$\delta_\sigma(U, U) = c$ for every $U \in CB^\sigma(X)$. -/
theorem IsWeakPartialBMetric.excessDist_self_of_const_self {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {c : ℝ} (hc : ∀ x, σ x x = c) {U : Set X}
    (hU : IsWPBClosedBoundedSet σ U) :
    excessDist σ U U = c := by
  rw [hσ.excessDist_self_eq_sSup hU]
  rcases hU.nonempty with ⟨u₀, hu₀⟩
  have himg : ((fun u ↦ σ u u) '' U) = {c} := by
    ext r
    simp only [mem_image, mem_singleton_iff]
    exact ⟨fun ⟨u, _, hr⟩ ↦ hr ▸ hc u, fun hr ↦ ⟨u₀, hu₀, hr ▸ hc u₀⟩⟩
  rw [himg, csSup_singleton]

/-- When all self-distances in $(X, \sigma)$ equal a constant $c$, every $U, V \in CB^\sigma(X)$
satisfies $\mathcal{H}_{\sigma_b}^+(U, U) \le \mathcal{H}_{\sigma_b}^+(U, V)$
(Section 3, Proposition 3.2 `(whb1)`, label: `P2`). -/
theorem IsWeakPartialBMetric.hausdorffPlusDist_self_le_of_const_self {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {c : ℝ} (hc : ∀ x, σ x x = c) {U V : Set X}
    (hU : IsWPBClosedBoundedSet σ U) (hV : IsWPBClosedBoundedSet σ V) :
    hausdorffPlusDist σ U U ≤ hausdorffPlusDist σ U V := by
  refine hσ.hausdorffPlusDist_self_le_of_self_le hU hV ?_
  rw [hausdorffPlusDist_self, hausdorffPlusDist_self, hσ.excessDist_self_of_const_self hc hU,
    hσ.excessDist_self_of_const_self hc hV]

/-- For any $b$-metric $d$, every $U, V \in CB^d(X)$ satisfies
$\mathcal{H}_{d_b}^+(U, U) \le \mathcal{H}_{d_b}^+(U, V)$
(Section 3, Proposition 3.2 `(whb1)`, label: `P2`). -/
theorem IsBMetric.hausdorffPlusDist_self_le {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    {U V : Set X} (hU : IsWPBClosedBoundedSet d U) (hV : IsWPBClosedBoundedSet d V) :
    hausdorffPlusDist d U U ≤ hausdorffPlusDist d U V :=
  hd.isWeakPartialBMetric.hausdorffPlusDist_self_le_of_const_self hd.self hU hV

/-- Relaxed $b$-triangle inequality for $\mathcal{H}_{\sigma_b}^+$ on $CB^\sigma(X)$:
$\mathcal{H}_{\sigma_b}^+(U, V) \le s (\mathcal{H}_{\sigma_b}^+(U, Y) +
\mathcal{H}_{\sigma_b}^+(Y, V))$ (Section 3, Proposition 3.2 `(whb3)`, label: `P2`). -/
theorem IsWeakPartialBMetric.hausdorffPlusDist_triangle {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {U V Y : Set X} (hU : IsWPBClosedBoundedSet σ U)
    (hV : IsWPBClosedBoundedSet σ V) (hY : IsWPBClosedBoundedSet σ Y) :
    hausdorffPlusDist σ U V ≤ s * (hausdorffPlusDist σ U Y + hausdorffPlusDist σ Y V) := by
  rw [hausdorffPlusDist_def, hausdorffPlusDist_def, hausdorffPlusDist_def]
  linarith [hσ.excessDist_triangle hU hV hY, hσ.excessDist_triangle hV hU hY]

/-- Set-equality separation for $\mathcal{H}_{\sigma_b}^+$ on $CB^\sigma(X)$: if
$\mathcal{H}_{\sigma_b}^+(U, V) = 0$, then $U = V$. -/
theorem IsWeakPartialBMetric.eq_of_hausdorffPlusDist_eq_zero {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {U V : Set X} (hU : IsWPBClosedBoundedSet σ U)
    (hV : IsWPBClosedBoundedSet σ V) (h0 : hausdorffPlusDist σ U V = 0) :
    U = V := by
  rw [hausdorffPlusDist_def] at h0
  have hUV : excessDist σ U V = 0 := by
    linarith [hσ.excessDist_nonneg U V, hσ.excessDist_nonneg V U]
  have hVU : excessDist σ V U = 0 := by
    linarith [hσ.excessDist_nonneg U V, hσ.excessDist_nonneg V U]
  exact Subset.antisymm (hσ.subset_of_excessDist_eq_zero hU hV hUV)
    (hσ.subset_of_excessDist_eq_zero hV hU hVU)

/-- Distinct sets $U \ne V$ in $CB^\sigma(X)$ have strictly positive
$\mathcal{H}_{\sigma_b}^+$-distance. -/
theorem IsWeakPartialBMetric.hausdorffPlusDist_pos_of_ne {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {U V : Set X} (hU : IsWPBClosedBoundedSet σ U)
    (hV : IsWPBClosedBoundedSet σ V) (hUV : U ≠ V) :
    0 < hausdorffPlusDist σ U V :=
  lt_of_le_of_ne (hσ.hausdorffPlusDist_nonneg U V)
    (Ne.symm (mt (hσ.eq_of_hausdorffPlusDist_eq_zero hU hV) hUV))

/-- Symmetric small-self-distance inequality for $\mathcal{H}_q^+$ on $CB^q(X)$ in a weak partial
metric space (repaired Section 2, Proposition 2.2 `(wh1)`). -/
theorem IsWeakPartialMetric.hausdorffPlusDist_self_add_self_div_two_le {q : X → X → ℝ}
    (hq : IsWeakPartialMetric q) {U V : Set X} (hU : IsWPBClosedBoundedSet q U)
    (hV : IsWPBClosedBoundedSet q V) :
    (hausdorffPlusDist q U U + hausdorffPlusDist q V V) / 2 ≤ hausdorffPlusDist q U V :=
  hq.isWeakPartialBMetric.hausdorffPlusDist_self_add_self_div_two_le hU hV

/-- Sharp unconditional self-distance bound $\mathcal{H}_q^+(U, U) \le 2 \mathcal{H}_q^+(U, V)$ on
$CB^q(X)$ in a weak partial metric space (repaired Section 2, Proposition 2.2 `(wh1)`). -/
theorem IsWeakPartialMetric.hausdorffPlusDist_self_le_two_mul {q : X → X → ℝ}
    (hq : IsWeakPartialMetric q) {U V : Set X} (hU : IsWPBClosedBoundedSet q U)
    (hV : IsWPBClosedBoundedSet q V) :
    hausdorffPlusDist q U U ≤ 2 * hausdorffPlusDist q U V :=
  hq.isWeakPartialBMetric.hausdorffPlusDist_self_le_two_mul hU hV

/-- Under constant self-distance $q(x, x) = c$ in a weak partial metric space,
$\mathcal{H}_q^+(U, U) \le \mathcal{H}_q^+(U, V)$ holds for all $U, V \in CB^q(X)$
(Section 2, Proposition 2.2 `(wh1)`). -/
theorem IsWeakPartialMetric.hausdorffPlusDist_self_le_of_const_self {q : X → X → ℝ}
    (hq : IsWeakPartialMetric q) {c : ℝ} (hc : ∀ x, q x x = c) {U V : Set X}
    (hU : IsWPBClosedBoundedSet q U) (hV : IsWPBClosedBoundedSet q V) :
    hausdorffPlusDist q U U ≤ hausdorffPlusDist q U V :=
  hq.isWeakPartialBMetric.hausdorffPlusDist_self_le_of_const_self hc hU hV

/-- Ordinary triangle inequality for $\mathcal{H}_q^+$ on $CB^q(X)$ in a weak partial metric space:
$\mathcal{H}_q^+(U, V) \le \mathcal{H}_q^+(U, Y) + \mathcal{H}_q^+(Y, V)$
(Section 2, Proposition 2.2 `(wh3)`). -/
theorem IsWeakPartialMetric.hausdorffPlusDist_triangle {q : X → X → ℝ}
    (hq : IsWeakPartialMetric q) {U V Y : Set X} (hU : IsWPBClosedBoundedSet q U)
    (hV : IsWPBClosedBoundedSet q V) (hY : IsWPBClosedBoundedSet q Y) :
    hausdorffPlusDist q U V ≤ hausdorffPlusDist q U Y + hausdorffPlusDist q Y V := by
  simpa using hq.isWeakPartialBMetric.hausdorffPlusDist_triangle hU hV hY

/-- Set-equality separation for $\mathcal{H}_q^+$ on $CB^q(X)$ in a weak partial metric space:
$\mathcal{H}_q^+(U, V) = 0 \implies U = V$. -/
theorem IsWeakPartialMetric.eq_of_hausdorffPlusDist_eq_zero {q : X → X → ℝ}
    (hq : IsWeakPartialMetric q) {U V : Set X} (hU : IsWPBClosedBoundedSet q U)
    (hV : IsWPBClosedBoundedSet q V) (h0 : hausdorffPlusDist q U V = 0) :
    U = V :=
  hq.isWeakPartialBMetric.eq_of_hausdorffPlusDist_eq_zero hU hV h0

namespace WPBClosedBoundeds

/-- Bundled symmetry of `hausdorffPlusDist` on `WPBClosedBoundeds σ`. -/
lemma hausdorffPlusDist_comm {σ : X → X → ℝ} (U V : WPBClosedBoundeds σ) :
    hausdorffPlusDist σ U V = hausdorffPlusDist σ V U :=
  Papers.arxiv_1811_07313.hausdorffPlusDist_comm σ U V

/-- Bundled symmetric small-self-distance inequality on `WPBClosedBoundeds σ`. -/
theorem hausdorffPlusDist_self_add_self_div_two_le {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) (U V : WPBClosedBoundeds σ) :
    (hausdorffPlusDist σ U U + hausdorffPlusDist σ V V) / 2 ≤ hausdorffPlusDist σ U V :=
  hσ.hausdorffPlusDist_self_add_self_div_two_le U.isWPBClosedBoundedSet' V.isWPBClosedBoundedSet'

/-- Bundled sharp factor-$2$ self-distance bound on `WPBClosedBoundeds σ`. -/
theorem hausdorffPlusDist_self_le_two_mul {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) (U V : WPBClosedBoundeds σ) :
    hausdorffPlusDist σ U U ≤ 2 * hausdorffPlusDist σ U V :=
  hσ.hausdorffPlusDist_self_le_two_mul U.isWPBClosedBoundedSet' V.isWPBClosedBoundedSet'

/-- Bundled unmodified self-distance bound under constant self-distance on
`WPBClosedBoundeds σ`. -/
theorem hausdorffPlusDist_self_le_of_const_self {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {c : ℝ} (hc : ∀ x, σ x x = c) (U V : WPBClosedBoundeds σ) :
    hausdorffPlusDist σ U U ≤ hausdorffPlusDist σ U V :=
  hσ.hausdorffPlusDist_self_le_of_const_self hc U.isWPBClosedBoundedSet' V.isWPBClosedBoundedSet'

/-- Bundled relaxed $b$-triangle inequality for `hausdorffPlusDist` on `WPBClosedBoundeds σ`. -/
theorem hausdorffPlusDist_triangle {s : ℝ} {σ : X → X → ℝ} (hσ : IsWeakPartialBMetric s σ)
    (U V Y : WPBClosedBoundeds σ) :
    hausdorffPlusDist σ U V ≤ s * (hausdorffPlusDist σ U Y + hausdorffPlusDist σ Y V) :=
  hσ.hausdorffPlusDist_triangle U.isWPBClosedBoundedSet' V.isWPBClosedBoundedSet'
    Y.isWPBClosedBoundedSet'

/-- Bundled set-equality separation for `hausdorffPlusDist` on `WPBClosedBoundeds σ`. -/
theorem eq_of_hausdorffPlusDist_eq_zero {s : ℝ} {σ : X → X → ℝ} (hσ : IsWeakPartialBMetric s σ)
    {U V : WPBClosedBoundeds σ} (h0 : hausdorffPlusDist σ U V = 0) :
    U = V :=
  SetLike.coe_injective
    (hσ.eq_of_hausdorffPlusDist_eq_zero U.isWPBClosedBoundedSet' V.isWPBClosedBoundedSet' h0)

end WPBClosedBoundeds

private noncomputable def halfAbsMaxDist (x y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * |x - y| + max |x| |y|

private lemma isWeakPartialMetric_halfAbsMaxDist : IsWeakPartialMetric halfAbsMaxDist := by
  rw [isWeakPartialMetric_iff]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · dsimp [halfAbsMaxDist]
    positivity
  · dsimp [halfAbsMaxDist]
    constructor
    · intro h
      have h0 : |x - x| = 0 := by simp
      have hmax_self : max |x| |x| = |x| := max_self |x|
      have hge : |x| ≤ max |x| |y| := le_max_left |x| |y|
      have habs_nn : 0 ≤ |x - y| := abs_nonneg (x - y)
      have hxy0 : |x - y| = 0 := by linarith
      exact sub_eq_zero.mp (abs_eq_zero.mp hxy0)
    · rintro rfl
      rfl
  · dsimp [halfAbsMaxDist]
    have h0 : |x - x| = 0 := by simp
    have hmax_self : max |x| |x| = |x| := max_self |x|
    have hge : |x| ≤ max |x| |y| := le_max_left |x| |y|
    have habs_nn : 0 ≤ |x - y| := abs_nonneg (x - y)
    linarith
  · dsimp [halfAbsMaxDist]
    rw [abs_sub_comm, max_comm]
  · dsimp [halfAbsMaxDist]
    have htri : |x - y| ≤ |x - z| + |z - y| := abs_sub_le x z y
    have hmax : max |x| |y| ≤ max |x| |z| + max |z| |y| := by
      have hx : |x| ≤ max |x| |z| := le_max_left |x| |z|
      have hy : |y| ≤ max |z| |y| := le_max_right |z| |y|
      have hsum : max |x| |y| ≤ |x| + |y| := max_le
        (le_add_of_nonneg_right (abs_nonneg y)) (le_add_of_nonneg_left (abs_nonneg x))
      linarith
    linarith

/-- On $\mathbb{R}$, there exist a weak partial metric $q$ and closed-bounded sets
$U, V \in CB^q(\mathbb{R})$ (`U = {0, 1}`, `V = {0}`) such that
$\mathcal{H}_q^+(U, V) < \mathcal{H}_q^+(U, U)$, showing that the factor $2$ in
`IsWeakPartialMetric.hausdorffPlusDist_self_le_two_mul` cannot be replaced by $1$ when
self-distances vary (refuting literal Section 2, Proposition 2.2 `(wh1)`). -/
theorem exists_isWeakPartialMetric_hausdorffPlusDist_lt_self_real :
    ∃ (q : ℝ → ℝ → ℝ) (U V : Set ℝ),
      IsWeakPartialMetric q ∧ IsWPBClosedBoundedSet q U ∧ IsWPBClosedBoundedSet q V ∧
        hausdorffPlusDist q U V < hausdorffPlusDist q U U := by
  have hq : IsWeakPartialMetric halfAbsMaxDist := isWeakPartialMetric_halfAbsMaxDist
  have hq1 : IsWeakPartialBMetric 1 halfAbsMaxDist := hq.isWeakPartialBMetric
  refine ⟨halfAbsMaxDist, {0, 1}, {0}, hq, hq1.isWPBClosedBoundedSet_pair 0 1,
    hq1.isWPBClosedBoundedSet_singleton 0, ?_⟩
  have hUV : excessDist halfAbsMaxDist ({0, 1} : Set ℝ) ({0} : Set ℝ) = 3 / 2 := by
    rw [excessDist_pair_left halfAbsMaxDist 0 1 (singleton_nonempty 0), ptSetDist_singleton,
      ptSetDist_singleton]
    norm_num [halfAbsMaxDist]
  have hVU : excessDist halfAbsMaxDist ({0} : Set ℝ) ({0, 1} : Set ℝ) = 0 := by
    rw [excessDist_singleton_left halfAbsMaxDist 0 (insert_nonempty 0 {1}), ptSetDist_pair]
    norm_num [halfAbsMaxDist]
  have hUU : excessDist halfAbsMaxDist ({0, 1} : Set ℝ) ({0, 1} : Set ℝ) = 1 := by
    rw [excessDist_pair_left halfAbsMaxDist 0 1 (insert_nonempty 0 {1}), ptSetDist_pair,
      ptSetDist_pair]
    norm_num [halfAbsMaxDist]
  rw [hausdorffPlusDist_def, hausdorffPlusDist_self, hUV, hVU, hUU]
  norm_num

/-- For every $s \ge 1$, there exist a weak partial $b$-metric $\sigma$ with constant $s$ on
$\mathbb{R}$ and sets $U, V \in CB^\sigma(\mathbb{R})$ such that
$\mathcal{H}_{\sigma_b}^+(U, V) < \mathcal{H}_{\sigma_b}^+(U, U)$, refuting literal
Section 3, Proposition 3.2 `(whb1)` (label: `P2`). -/
theorem exists_isWeakPartialBMetric_hausdorffPlusDist_lt_self_real {s : ℝ} (hs : 1 ≤ s) :
    ∃ (σ : ℝ → ℝ → ℝ) (U V : Set ℝ),
      IsWeakPartialBMetric s σ ∧ IsWPBClosedBoundedSet σ U ∧ IsWPBClosedBoundedSet σ V ∧
        hausdorffPlusDist σ U V < hausdorffPlusDist σ U U := by
  rcases exists_isWeakPartialMetric_hausdorffPlusDist_lt_self_real with
    ⟨q, U, V, hq, hU, hV, hlt⟩
  exact ⟨q, U, V, hq.isWeakPartialBMetric.mono_const hs, hU, hV, hlt⟩

end HausdorffPlusProperties

/-! ### Multivalued $\mathcal{H}_{\sigma_b}^+$-Contractions -/

section Contractions

variable {X : Type*}

/-- A multivalued mapping $T : X \to \mathcal{P}(X)$ is an *$\mathcal{H}_{\sigma_b}^+$-contraction
with constant $k$* (Section 2, Definition 2.3, `main.tex:117-123`; Section 3, Definition 3.5,
label: `D3`, `main.tex:232-238`, using the uniform Lipschitz constant $k \in (0, 1)$) if $T$ maps
into $CB^\sigma(X)$, $k \in (0, 1)$,
$\mathcal{H}_{\sigma_b}^+(Tx \setminus \{x\}, Ty \setminus \{y\}) \le k \sigma(x, y)$ for all
$x, y \in X$, and for every $x \in X$, $y \in Tx$, and $\varepsilon > 0$ there exists $z \in Ty$
with $\sigma(y, z) \le \mathcal{H}_{\sigma_b}^+(Tx, Ty) + \varepsilon$. -/
@[expose]
def IsHausdorffPlusContractionWith (σ : X → X → ℝ) (k : ℝ) (T : X → Set X) : Prop :=
  IsWPBClosedBoundedMap σ T ∧ k ∈ Set.Ioo 0 1 ∧
    (∀ x y : X, hausdorffPlusDist σ (T x \ {x}) (T y \ {y}) ≤ k * σ x y) ∧
    ∀ x : X, ∀ y ∈ T x, ∀ ε > 0, ∃ z ∈ T y, σ y z ≤ hausdorffPlusDist σ (T x) (T y) + ε

lemma isHausdorffPlusContractionWith_def (σ : X → X → ℝ) (k : ℝ) (T : X → Set X) :
    IsHausdorffPlusContractionWith σ k T =
      (IsWPBClosedBoundedMap σ T ∧ k ∈ Set.Ioo 0 1 ∧
        (∀ x y : X, hausdorffPlusDist σ (T x \ {x}) (T y \ {y}) ≤ k * σ x y) ∧
        ∀ x : X, ∀ y ∈ T x, ∀ ε > 0,
          ∃ z ∈ T y, σ y z ≤ hausdorffPlusDist σ (T x) (T y) + ε) := rfl

@[grind =]
lemma isHausdorffPlusContractionWith_iff {σ : X → X → ℝ} {k : ℝ} {T : X → Set X} :
    IsHausdorffPlusContractionWith σ k T ↔
      IsWPBClosedBoundedMap σ T ∧ k ∈ Set.Ioo 0 1 ∧
        (∀ x y : X, hausdorffPlusDist σ (T x \ {x}) (T y \ {y}) ≤ k * σ x y) ∧
        ∀ x : X, ∀ y ∈ T x, ∀ ε > 0,
          ∃ z ∈ T y, σ y z ≤ hausdorffPlusDist σ (T x) (T y) + ε := Iff.rfl

/-- Every $\mathcal{H}_{\sigma_b}^+$-contraction with constant $k$ maps into $CB^\sigma(X)$. -/
lemma IsHausdorffPlusContractionWith.isWPBClosedBoundedMap {σ : X → X → ℝ} {k : ℝ} {T : X → Set X}
    (hT : IsHausdorffPlusContractionWith σ k T) : IsWPBClosedBoundedMap σ T := hT.1

/-- The Lipschitz constant $k$ of an $\mathcal{H}_{\sigma_b}^+$-contraction belongs to $(0, 1)$. -/
lemma IsHausdorffPlusContractionWith.mem_Ioo {σ : X → X → ℝ} {k : ℝ} {T : X → Set X}
    (hT : IsHausdorffPlusContractionWith σ k T) : k ∈ Set.Ioo 0 1 := hT.2.1

/-- The Lipschitz constant $k$ of an $\mathcal{H}_{\sigma_b}^+$-contraction is strictly
positive. -/
lemma IsHausdorffPlusContractionWith.k_pos {σ : X → X → ℝ} {k : ℝ} {T : X → Set X}
    (hT : IsHausdorffPlusContractionWith σ k T) : 0 < k := hT.mem_Ioo.1

/-- The Lipschitz constant $k$ of an $\mathcal{H}_{\sigma_b}^+$-contraction is nonnegative. -/
lemma IsHausdorffPlusContractionWith.k_nonneg {σ : X → X → ℝ} {k : ℝ} {T : X → Set X}
    (hT : IsHausdorffPlusContractionWith σ k T) : 0 ≤ k := hT.k_pos.le

/-- The Lipschitz constant $k$ of an $\mathcal{H}_{\sigma_b}^+$-contraction is strictly less than
$1$. -/
lemma IsHausdorffPlusContractionWith.k_lt_one {σ : X → X → ℝ} {k : ℝ} {T : X → Set X}
    (hT : IsHausdorffPlusContractionWith σ k T) : k < 1 := hT.mem_Ioo.2

/-- Set-difference contraction bound
$\mathcal{H}_{\sigma_b}^+(Tx \setminus \{x\}, Ty \setminus \{y\}) \le k \sigma(x, y)$. -/
lemma IsHausdorffPlusContractionWith.hausdorffPlusDist_sdiff_le {σ : X → X → ℝ} {k : ℝ}
    {T : X → Set X} (hT : IsHausdorffPlusContractionWith σ k T) (x y : X) :
    hausdorffPlusDist σ (T x \ {x}) (T y \ {y}) ≤ k * σ x y := hT.2.2.1 x y

/-- At non-fixed points $x \notin Tx$ and $y \notin Ty$, an $\mathcal{H}_{\sigma_b}^+$-contraction
satisfies $\mathcal{H}_{\sigma_b}^+(Tx, Ty) \le k \sigma(x, y)$. -/
theorem IsHausdorffPlusContractionWith.hausdorffPlusDist_le_of_notMem {σ : X → X → ℝ} {k : ℝ}
    {T : X → Set X} (hT : IsHausdorffPlusContractionWith σ k T) {x y : X} (hx : x ∉ T x)
    (hy : y ∉ T y) :
    hausdorffPlusDist σ (T x) (T y) ≤ k * σ x y := by
  rw [← hausdorffPlusDist_sdiff_singleton_of_notMem hx hy]
  exact hT.hausdorffPlusDist_sdiff_le x y

/-- Selection condition: for every $x \in X$, $y \in Tx$, and $\varepsilon > 0$, there exists
$z \in Ty$ with $\sigma(y, z) \le \mathcal{H}_{\sigma_b}^+(Tx, Ty) + \varepsilon$. -/
lemma IsHausdorffPlusContractionWith.exists_dist_le_add {σ : X → X → ℝ} {k : ℝ} {T : X → Set X}
    (hT : IsHausdorffPlusContractionWith σ k T) {x y : X} (hy : y ∈ T x) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ T y, σ y z ≤ hausdorffPlusDist σ (T x) (T y) + ε :=
  hT.2.2.2 x y hy ε hε

/-- A multivalued mapping $T : X \to \mathcal{P}(X)$ is an *$\mathcal{H}_{\sigma_b}^+$-contraction*
(Section 2, Definition 2.3, `main.tex:117-123`; Section 3, Definition 3.5, label: `D3`,
`main.tex:232-238`) if there exists a uniform constant $k \in (0, 1)$ such that
`IsHausdorffPlusContractionWith σ k T` holds. -/
@[expose]
def IsHausdorffPlusContraction (σ : X → X → ℝ) (T : X → Set X) : Prop :=
  ∃ k ∈ Set.Ioo 0 1, IsHausdorffPlusContractionWith σ k T

lemma isHausdorffPlusContraction_def (σ : X → X → ℝ) (T : X → Set X) :
    IsHausdorffPlusContraction σ T =
      (∃ k ∈ Set.Ioo 0 1, IsHausdorffPlusContractionWith σ k T) := rfl

@[grind =]
lemma isHausdorffPlusContraction_iff {σ : X → X → ℝ} {T : X → Set X} :
    IsHausdorffPlusContraction σ T ↔
      ∃ k ∈ Set.Ioo 0 1, IsHausdorffPlusContractionWith σ k T := Iff.rfl

/-- Every `IsHausdorffPlusContractionWith σ k T` witnesses `IsHausdorffPlusContraction σ T`. -/
lemma IsHausdorffPlusContractionWith.isHausdorffPlusContraction {σ : X → X → ℝ} {k : ℝ}
    {T : X → Set X} (hT : IsHausdorffPlusContractionWith σ k T) :
    IsHausdorffPlusContraction σ T :=
  ⟨k, hT.mem_Ioo, hT⟩

/-- Every $\mathcal{H}_{\sigma_b}^+$-contraction maps into $CB^\sigma(X)$. -/
lemma IsHausdorffPlusContraction.isWPBClosedBoundedMap {σ : X → X → ℝ} {T : X → Set X}
    (hT : IsHausdorffPlusContraction σ T) : IsWPBClosedBoundedMap σ T := by
  rcases hT with ⟨_, _, hkT⟩
  exact hkT.isWPBClosedBoundedMap

/-- Any single-valued self-map $f : X \to X$ on a weak partial $b$-metric space satisfying
$\sigma(f(x), f(y)) \le k \sigma(x, y)$ away from fixed points ($f(x) \ne x$, $f(y) \ne y$) for
$k \in (0, 1)$ induces a singleton-valued $\mathcal{H}_{\sigma_b}^+$-contraction
$x \mapsto \{f(x)\}$ with constant $k$. -/
theorem IsWeakPartialBMetric.isHausdorffPlusContractionWith_singleton {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {k : ℝ} (hk : k ∈ Set.Ioo 0 1) {f : X → X}
    (hf : ∀ x y : X, f x ≠ x → f y ≠ y → σ (f x) (f y) ≤ k * σ x y) :
    IsHausdorffPlusContractionWith σ k (fun x ↦ ({f x} : Set X)) := by
  refine ⟨hσ.isWPBClosedBoundedMap_singleton f, hk, fun x y ↦ ?_, ?_⟩
  · dsimp only
    by_cases hx : f x = x
    · rw [hx, sdiff_self, hausdorffPlusDist_empty_left]
      exact mul_nonneg hk.1.le (hσ.nonneg x y)
    · by_cases hy : f y = y
      · rw [hy, sdiff_self, hausdorffPlusDist_empty_right]
        exact mul_nonneg hk.1.le (hσ.nonneg x y)
      · have hx' : x ∉ ({f x} : Set X) := fun hmem ↦ hx (mem_singleton_iff.mp hmem).symm
        have hy' : y ∉ ({f y} : Set X) := fun hmem ↦ hy (mem_singleton_iff.mp hmem).symm
        rw [hausdorffPlusDist_sdiff_singleton_of_notMem hx' hy',
          hσ.hausdorffPlusDist_singleton_eq (f x) (f y)]
        exact hf x y hx hy
  · intro x y hy ε hε
    dsimp only at hy ⊢
    rw [mem_singleton_iff] at hy
    subst hy
    refine ⟨f (f x), mem_singleton _, ?_⟩
    rw [hσ.hausdorffPlusDist_singleton_eq (f x) (f (f x))]
    linarith

/-- Existential singleton-valued contraction constructor from a single-valued self-map on a weak
partial $b$-metric space. -/
theorem IsWeakPartialBMetric.isHausdorffPlusContraction_singleton {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {k : ℝ} (hk : k ∈ Set.Ioo 0 1) {f : X → X}
    (hf : ∀ x y : X, f x ≠ x → f y ≠ y → σ (f x) (f y) ≤ k * σ x y) :
    IsHausdorffPlusContraction σ (fun x ↦ ({f x} : Set X)) :=
  (hσ.isHausdorffPlusContractionWith_singleton hk hf).isHausdorffPlusContraction

end Contractions

end Papers.arxiv_1811_07313
