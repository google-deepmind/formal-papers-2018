module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Azhar Hussain, Muhammad Ishfaq, Tanzeela Kanwal, Stojan Radenović, "Gerghaty type results via
simulation and \mathcal{C}-class functions with application", arXiv:1810.10868 (v1),
https://arxiv.org/abs/1810.10868. Original paper copyright (c) 2018 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1810_10868.MetricFixedPoint

/-!
# Fixed-Point Results in Partially Ordered Metric Spaces

This module formalizes Section 4 ("Fixed point results in partially ordered metric space") of
Hussain, Ishfaq, Kanwal, and Radenović, *Gerghaty type results via simulation and
$\mathcal{C}$-class functions with application* (`arXiv:1810.10868v1`). Building on
`Papers.arxiv_1810_10868.MetricFixedPoint`, we establish:

1. Collapse of partial orders under universal comparability (`subsingleton_of_forall_le`,
   `not_forall_le_of_nontrivial`), comparable-pair contractions
   (`IsOrderedZGGeraghtyContractionWith`, `IsOrderedZGGeraghtyContraction`), `orderIndicatorAlpha`,
   and bridges to `IsCiricAlphaGeraghtyContractionWith` and `IsZAlphaGGeraghtyContractionWith`.
2. Sharpness of the $s = 0$ boundary on $\mathbb{R}$ (`ordered_zeroBeta_counterexample_add_one`),
   strict Ćirić dominance on comparable distinct pairs, and continuous fixed-point convergence.
3. Refutation of $x_n \le T(x_{n+1})$ regularity on $[0, 1]$ (`halfAddHalfMap`,
   `not_succApplyOrderRegular_halfAddHalf`), refutation of the converse implication from
   $x_n \le T(x_{n+1})$ regularity to `orderIndicatorAlpha` regularity (`TopIsolatedUnitIcc`,
   `topIsolatedHalfMap`, `not_orderIndicatorSubseqRegular_of_succApplySubseqRegular`), automatic
   nondecreasing regularity under `OrderClosedTopology`
   (`nondecreasing_subseq_regular_of_orderClosedTopology`), and sequential fixed-point theorems
   under both regularity hypotheses.
4. Counterexamples for comparable-only fixed-point witnesses
   (`exists_two_fixedPts_discreteOrder_comparable_witness`) and common upper bounds without
   $z \le Tz$ (`CycleOrderedPlane`, `exists_two_fixedPts_ordered_common_upper_bound_without_orbit`),
   repaired via `HasOrderedFixedPtWitness` (automatic on linear orders).
5. A discontinuous, non-nonexpansive monotone witness `orderedJumpMap` on $[0, \infty)$ with
   `divAddOneSimulation` and `invAddOneGeraghty` converging from $0$ to unique fixed point $1 / 7$
   (`existsUnique_fixedPt_and_tendsto_orderedJumpMap`).

## Main declarations

- `subsingleton_of_forall_le`, `not_forall_le_of_nontrivial`, `IsOrderedZGGeraghtyContractionWith`,
  `IsOrderedZGGeraghtyContraction`, `exists_isOrderedZGGeraghtyContractionWith_iff_pos`,
  `orderIndicatorAlpha`, `one_le_orderIndicatorAlpha_iff`,
  `isAlphaAdmissible_orderIndicatorAlpha_of_monotone`,
  `isTriangularAlphaAdmissible_orderIndicatorAlpha_of_monotone`,
  `IsOrderedZGGeraghtyContractionWith.isCiricAlphaGeraghtyContractionWith`,
  `IsOrderedZGGeraghtyContractionWith.isZAlphaGGeraghtyContractionWith_of_zero_left`.
- `ordered_zeroBeta_counterexample_add_one`,
  `IsOrderedZGGeraghtyContractionWith.dist_lt_ciricThreeDist_of_ne_of_le`,
  `IsOrderedZGGeraghtyContraction.dist_lt_ciricThreeDist_of_ne_of_le`,
  `IsOrderedZGGeraghtyContractionWith.exists_fixedPt_and_tendsto_of_continuous`,
  `IsOrderedZGGeraghtyContraction.exists_fixedPt_and_tendsto_of_continuous`.
- `halfAddHalfMap`, `not_succApplyOrderRegular_halfAddHalf`, `TopIsolatedUnitIcc`,
  `topIsolatedHalfMap`, `not_orderIndicatorSubseqRegular_of_succApplySubseqRegular`,
  `nondecreasing_subseq_regular_of_orderClosedTopology`,
  `IsOrderedZGGeraghtyContractionWith.exists_fixedPt_and_tendsto_of_nondecreasing_subseq`,
  `IsOrderedZGGeraghtyContraction.exists_fixedPt_and_tendsto_of_nondecreasing_subseq`,
  `IsOrderedZGGeraghtyContractionWith.exists_fixedPt_and_tendsto_of_orderClosedTopology`,
  `IsOrderedZGGeraghtyContraction.exists_fixedPt_and_tendsto_of_orderClosedTopology`,
  `IsOrderedZGGeraghtyContractionWith.exists_fixedPt_and_tendsto_of_le_apply_succ_subseq`,
  `IsOrderedZGGeraghtyContraction.exists_fixedPt_and_tendsto_of_le_apply_succ_subseq`.
- `exists_two_fixedPts_discreteOrder_comparable_witness`, `CycleOrderedPlane`,
  `exists_two_fixedPts_ordered_common_upper_bound_without_orbit`, `HasOrderedFixedPtWitness`,
  `HasOrderedFixedPtWitness.hasFixedPtOrbitAlphaWitness`, `hasOrderedFixedPtWitness_of_isTotal`,
  `hasOrderedFixedPtWitness_of_linearOrder`,
  `IsOrderedZGGeraghtyContractionWith.fixedPt_unique_of_hasOrderedFixedPtWitness`,
  `IsOrderedZGGeraghtyContractionWith.existsUnique_fixedPt_and_tendsto_of_continuous`,
  `IsOrderedZGGeraghtyContraction.existsUnique_fixedPt_and_tendsto_of_continuous`,
  `IsOrderedZGGeraghtyContractionWith.existsUnique_fixedPt_and_tendsto_of_nondecreasing_subseq`,
  `IsOrderedZGGeraghtyContraction.existsUnique_fixedPt_and_tendsto_of_nondecreasing_subseq`,
  `IsOrderedZGGeraghtyContractionWith.existsUnique_fixedPt_and_tendsto_of_orderClosedTopology`,
  `IsOrderedZGGeraghtyContraction.existsUnique_fixedPt_and_tendsto_of_orderClosedTopology`,
  `IsOrderedZGGeraghtyContractionWith.existsUnique_fixedPt_of_linearOrder_continuous`,
  `IsOrderedZGGeraghtyContraction.existsUnique_fixedPt_of_linearOrder_continuous`,
  `IsOrderedZGGeraghtyContractionWith.existsUnique_fixedPt_of_linearOrder_orderClosed`,
  `IsOrderedZGGeraghtyContraction.existsUnique_fixedPt_of_linearOrder_orderClosed`.
- `orderedJumpMap`, `monotone_orderedJumpMap`, `not_continuous_orderedJumpMap`,
  `dist_lt_dist_orderedJumpMap`, `isOrderedZGGeraghtyContractionWith_orderedJumpMap`,
  `existsUnique_fixedPt_and_tendsto_orderedJumpMap`.

## Source correspondence

- Source file: `main.tex` (`arXiv:1810.10868v1`, Section 4, lines 512–608)
- Definition 4.1 (lines 514–522): `subsingleton_of_forall_le`, `not_forall_le_of_nontrivial`,
  `IsOrderedZGGeraghtyContractionWith`, `IsOrderedZGGeraghtyContraction`, `orderIndicatorAlpha`,
  `IsOrderedZGGeraghtyContractionWith.isCiricAlphaGeraghtyContractionWith`,
  `IsOrderedZGGeraghtyContractionWith.isZAlphaGGeraghtyContractionWith_of_zero_left`
- Theorem 4.1 (lines 523–560): `ordered_zeroBeta_counterexample_add_one`,
  `isTriangularAlphaAdmissible_orderIndicatorAlpha_of_monotone`,
  `IsOrderedZGGeraghtyContractionWith.exists_fixedPt_and_tendsto_of_continuous`,
  `IsOrderedZGGeraghtyContraction.exists_fixedPt_and_tendsto_of_continuous`
- Theorem 4.2 (lines 561–603): `halfAddHalfMap`, `not_succApplyOrderRegular_halfAddHalf`,
  `TopIsolatedUnitIcc`, `topIsolatedHalfMap`,
  `not_orderIndicatorSubseqRegular_of_succApplySubseqRegular`,
  `nondecreasing_subseq_regular_of_orderClosedTopology`,
  `IsOrderedZGGeraghtyContractionWith.exists_fixedPt_and_tendsto_of_nondecreasing_subseq`,
  `IsOrderedZGGeraghtyContractionWith.exists_fixedPt_and_tendsto_of_orderClosedTopology`,
  `IsOrderedZGGeraghtyContractionWith.exists_fixedPt_and_tendsto_of_le_apply_succ_subseq`,
  `orderedJumpMap`, `existsUnique_fixedPt_and_tendsto_orderedJumpMap`
- Remark 4.1 (lines 604–608):
  `exists_two_fixedPts_discreteOrder_comparable_witness`, `CycleOrderedPlane`,
  `exists_two_fixedPts_ordered_common_upper_bound_without_orbit`, `HasOrderedFixedPtWitness`,
  `hasOrderedFixedPtWitness_of_linearOrder`,
  `IsOrderedZGGeraghtyContractionWith.fixedPt_unique_of_hasOrderedFixedPtWitness`,
  `IsOrderedZGGeraghtyContractionWith.existsUnique_fixedPt_and_tendsto_of_continuous`,
  `IsOrderedZGGeraghtyContractionWith.existsUnique_fixedPt_and_tendsto_of_nondecreasing_subseq`,
  `IsOrderedZGGeraghtyContractionWith.existsUnique_fixedPt_and_tendsto_of_orderClosedTopology`

## Formalization notes

In `arXiv:1810.10868v1`, Section 4 contains three statement discrepancies analyzed and resolved in
this module:

1. **Comparable-pair quantifier vs global $x \preceq y$ phrasing in Definition 4.1 and Theorems
   4.1–4.2 (`main.tex`, lines 515–516, 524–525, 563–564), together with the $s = 0$ boundary
   condition**: On any partial order, requiring $x \preceq y$ for all $x, y \in X$ forces $X$ to be
   a subsingleton by antisymmetry (`subsingleton_of_forall_le`, `not_forall_le_of_nontrivial`).
   Restricting Definition 4.1 to comparable pairs $x \le y$ (`IsOrderedZGGeraghtyContractionWith`,
   `IsOrderedZGGeraghtyContraction`) matches `orderIndicatorAlpha` ($\alpha(x, y) = 1$ if $x \le y$
   else $0$) in the proofs on lines 536–539 and 578–581. Without
   $(\forall r > 0, 0 < \beta(r)) \lor (\forall t > 0, \zeta(t, 0) < c)$, $T(x) = x + 1$ on
   $\mathbb{R}$ with $\beta \equiv 0$ and `zeroBetaSimulation` satisfies all remaining hypotheses
   of Theorems 4.1–4.2 without a fixed point (`ordered_zeroBeta_counterexample_add_one`).
2. **Sequential hypothesis $x_n \preceq Tx_{n+1}$ vs $x_n \preceq x_{n+1}$ in Theorem 4.2 `(4)`
   (`main.tex`, line 570 vs line 600)**: Line 570 assumes subsequence regularity for every
   convergent sequence with $x_n \preceq Tx_{n+1}$, whereas line 600 asserts that this implies
   condition `(4)` of Theorem 3.2 ($1 \le \alpha(x_n, x_{n+1})$, i.e., nondecreasing
   $x_n \preceq x_{n+1}$ for `orderIndicatorAlpha`). Neither condition implies the other: on
   $[0, 1]$, `halfAddHalfMap` ($T(x) = (x + 1) / 2$) violates $x_n \le T(x_{n+1})$ regularity along
   $x_n = 1 / (n + 2) \to 0$ (`not_succApplyOrderRegular_halfAddHalf`), whereas
   `OrderClosedTopology` supplies nondecreasing regularity automatically
   (`nondecreasing_subseq_regular_of_orderClosedTopology`); conversely, on `TopIsolatedUnitIcc`,
   `topIsolatedHalfMap` ($T(x) = x / 2$) satisfies $x_n \le T(x_{n+1})$ subsequence regularity yet
   violates `orderIndicatorAlpha` subsequence regularity along $1 - 1 / (n + 2) \to 1$
   (`not_orderIndicatorSubseqRegular_of_succApplySubseqRegular`). Both versions of Theorem 4.2 hold
   because monotone Picard orbits from $x_1 \le Tx_1$ satisfy both $u_n \le u_{n+1}$ and
   $u_n \le T(u_{n+1})$.
3. **Remark 4.1 (`main.tex`, lines 604–608)**: Restricting condition $(\mathcal{U})$ to
   comparable fixed points $x \preceq y$ leaves incomparable fixed points unconstrained, as shown
   by $\mathrm{id}$ on $\{p \in \mathbb{R} \times \mathbb{R} \mid p_1 + p_2 = 0\}$ where the
   induced product order is equality (`exists_two_fixedPts_discreteOrder_comparable_witness`);
   moreover, requiring a common upper bound $x \le z \land y \le z$ for all fixed points without
   $z \le Tz$ fails for `commonWitnessCounterexampleMap` on `CycleOrderedPlane`
   (`exists_two_fixedPts_ordered_common_upper_bound_without_orbit`). Uniqueness holds under
   `HasOrderedFixedPtWitness` ($x \le y \lor y \le x \lor \exists z, x \le z \land y \le z \land
   z \le Tz$), which is automatic on `[LinearOrder X]`.
-/

@[expose] public section

namespace Papers.arxiv_1810_10868

section OrderedContractionsAndIndicator

open Set Filter Function

/-- Any partial order satisfying $x \le y$ for all $x, y \in X$ is a subsingleton. -/
theorem subsingleton_of_forall_le {X : Type*} [PartialOrder X] (h : ∀ x y : X, x ≤ y) :
    Subsingleton X := ⟨fun x y ↦ le_antisymm (h x y) (h y x)⟩

/-- On a nontrivial partial order, universal comparability $\forall x \, y, x \le y$ is false. -/
theorem not_forall_le_of_nontrivial {X : Type*} [PartialOrder X] [Nontrivial X] :
    ¬ ∀ x y : X, x ≤ y := fun h ↦ not_subsingleton X (subsingleton_of_forall_le h)

section Defs

variable {X : Type*} [PseudoMetricSpace X] [LE X]

/-- A self-map $T : X \to X$ on a pseudometric space equipped with $\le$ is an *ordered
$\mathcal{Z}_{\mathcal{G}}$-Geraghty contraction with auxiliary function $\beta$* at threshold $c$
with respect to $\zeta$ if $\beta \in \mathcal{F}$ and
$c \le \zeta(d(Tx, Ty), \beta(M(x, y)) \, M(x, y))$ whenever $x \le y$. -/
def IsOrderedZGGeraghtyContractionWith (c : ℝ) (ζ : ℝ → ℝ → ℝ) (β : ℝ → ℝ) (T : X → X) : Prop :=
  IsGeraghtyFunction β ∧
    ∀ x y : X, x ≤ y → c ≤ ζ (dist (T x) (T y)) (β (ciricThreeDist T x y) * ciricThreeDist T x y)

lemma isOrderedZGGeraghtyContractionWith_def (c : ℝ) (ζ : ℝ → ℝ → ℝ) (β : ℝ → ℝ) (T : X → X) :
    IsOrderedZGGeraghtyContractionWith c ζ β T = (IsGeraghtyFunction β ∧ ∀ x y : X, x ≤ y →
      c ≤ ζ (dist (T x) (T y)) (β (ciricThreeDist T x y) * ciricThreeDist T x y)) := rfl

@[grind =]
lemma isOrderedZGGeraghtyContractionWith_iff {c : ℝ} {ζ : ℝ → ℝ → ℝ} {β : ℝ → ℝ} {T : X → X} :
    IsOrderedZGGeraghtyContractionWith c ζ β T ↔ IsGeraghtyFunction β ∧ ∀ x y : X, x ≤ y →
      c ≤ ζ (dist (T x) (T y)) (β (ciricThreeDist T x y) * ciricThreeDist T x y) := Iff.rfl

/-- Existentially quantified *ordered $\mathcal{Z}_{\mathcal{G}}$-Geraghty contraction* at threshold
$c$ with respect to $\zeta$. -/
def IsOrderedZGGeraghtyContraction (c : ℝ) (ζ : ℝ → ℝ → ℝ) (T : X → X) : Prop :=
  ∃ β : ℝ → ℝ, IsOrderedZGGeraghtyContractionWith c ζ β T

lemma isOrderedZGGeraghtyContraction_def (c : ℝ) (ζ : ℝ → ℝ → ℝ) (T : X → X) :
    IsOrderedZGGeraghtyContraction c ζ T =
      ∃ β : ℝ → ℝ, IsOrderedZGGeraghtyContractionWith c ζ β T := rfl

@[grind =]
lemma isOrderedZGGeraghtyContraction_iff {c : ℝ} {ζ : ℝ → ℝ → ℝ} {T : X → X} :
    IsOrderedZGGeraghtyContraction c ζ T ↔
      ∃ β : ℝ → ℝ, IsOrderedZGGeraghtyContractionWith c ζ β T := Iff.rfl

/-- Every `IsOrderedZGGeraghtyContractionWith c ζ β T` witness certifies
`IsOrderedZGGeraghtyContraction c ζ T`. -/
theorem IsOrderedZGGeraghtyContractionWith.isOrderedZGGeraghtyContraction {c : ℝ} {ζ : ℝ → ℝ → ℝ}
    {β : ℝ → ℝ} {T : X → X} (hT : IsOrderedZGGeraghtyContractionWith c ζ β T) :
    IsOrderedZGGeraghtyContraction c ζ T := ⟨β, hT⟩

/-- Equivalence between `IsGeraghtyFunction` and `IsGeraghtyFunctionPos` witnesses in
`IsOrderedZGGeraghtyContractionWith`, obtained by clamping $\beta$ to $0$ on $(-\infty, 0]$. -/
theorem exists_isOrderedZGGeraghtyContractionWith_iff_pos {c : ℝ} {ζ : ℝ → ℝ → ℝ} {T : X → X} :
    (∃ β : ℝ → ℝ, IsOrderedZGGeraghtyContractionWith c ζ β T) ↔
      ∃ β : ℝ → ℝ, IsGeraghtyFunctionPos β ∧ ∀ x y : X, x ≤ y →
        c ≤ ζ (dist (T x) (T y)) (β (ciricThreeDist T x y) * ciricThreeDist T x y) := by
  refine ⟨fun ⟨β, hβ, h⟩ ↦ ⟨β, hβ.isGeraghtyFunctionPos, h⟩, fun ⟨β, hβ, h⟩ ↦ ?_⟩
  let β' : ℝ → ℝ := fun t ↦ if 0 < t then β t else 0
  have hβ' : IsGeraghtyFunction β' := isGeraghtyFunction_iff_pos_and_zero.mpr
    ⟨hβ.congr fun t ht ↦ by simp [β', mem_Ioi.mp ht], by simp [β'], by simp [β']⟩
  have hmul : ∀ r ≥ 0, β' r * r = β r * r := fun r hr ↦ by
    rcases eq_or_lt_of_le hr with rfl | hpos <;> simp [β', *]
  exact ⟨β', hβ', fun x y hxy ↦ (hmul _ (ciricThreeDist_nonneg T x y)).symm ▸ h x y hxy⟩

end Defs

/-- Order-indicator weight $\alpha(x, y) = 1$ if $x \le y$ and $0$ otherwise. -/
noncomputable def orderIndicatorAlpha {X : Type*} [LE X] (x y : X) : ℝ := by
  classical exact if x ≤ y then 1 else 0

lemma orderIndicatorAlpha_def {X : Type*} [LE X] (x y : X) :
    orderIndicatorAlpha x y = @ite ℝ (x ≤ y) (Classical.propDecidable (x ≤ y)) 1 0 := rfl

@[simp, grind =]
lemma orderIndicatorAlpha_of_le {X : Type*} [LE X] {x y : X} (h : x ≤ y) :
    orderIndicatorAlpha x y = 1 := by classical simp [orderIndicatorAlpha, h]

@[simp, grind =]
lemma orderIndicatorAlpha_of_not_le {X : Type*} [LE X] {x y : X} (h : ¬ x ≤ y) :
    orderIndicatorAlpha x y = 0 := by classical simp [orderIndicatorAlpha, h]

/-- `orderIndicatorAlpha x y` is nonnegative for all $x, y \in X$. -/
theorem orderIndicatorAlpha_nonneg {X : Type*} [LE X] (x y : X) : 0 ≤ orderIndicatorAlpha x y := by
  by_cases h : x ≤ y <;> simp [h]

/-- `1 ≤ orderIndicatorAlpha x y` holds if and only if $x \le y$. -/
@[simp, grind =]
theorem one_le_orderIndicatorAlpha_iff {X : Type*} [LE X] {x y : X} :
    1 ≤ orderIndicatorAlpha x y ↔ x ≤ y := by by_cases h : x ≤ y <;> simp [h]

/-- Every monotone self-map on a preordered space is `orderIndicatorAlpha`-admissible. -/
theorem isAlphaAdmissible_orderIndicatorAlpha_of_monotone {X : Type*} [Preorder X] {T : X → X}
    (hmono : Monotone T) : IsAlphaAdmissible orderIndicatorAlpha T :=
  isAlphaAdmissible_iff.mpr fun _ _ hxy ↦
    one_le_orderIndicatorAlpha_iff.mpr (hmono (one_le_orderIndicatorAlpha_iff.mp hxy))

/-- Every monotone self-map on a preordered space is triangular `orderIndicatorAlpha`-admissible. -/
theorem isTriangularAlphaAdmissible_orderIndicatorAlpha_of_monotone {X : Type*} [Preorder X]
    {T : X → X} (hmono : Monotone T) : IsTriangularAlphaAdmissible orderIndicatorAlpha T :=
  isTriangularAlphaAdmissible_iff.mpr ⟨isAlphaAdmissible_orderIndicatorAlpha_of_monotone hmono,
    fun _ _ _ hxz hzy ↦ one_le_orderIndicatorAlpha_iff.mpr
      ((one_le_orderIndicatorAlpha_iff.mp hxz).trans (one_le_orderIndicatorAlpha_iff.mp hzy))⟩

/-- Bridge from `IsOrderedZGGeraghtyContractionWith` under `IsCGSimulationFunction G c ζ` and
$(\forall r > 0, 0 < \beta(r)) \lor (\forall t > 0, \zeta(t, 0) < c)$ to
`IsCiricAlphaGeraghtyContractionWith orderIndicatorAlpha β T` at arbitrary threshold $c$. -/
theorem IsOrderedZGGeraghtyContractionWith.isCiricAlphaGeraghtyContractionWith
    {X : Type*} [PseudoMetricSpace X] [LE X] {G ζ : ℝ → ℝ → ℝ} {c : ℝ} {β : ℝ → ℝ} {T : X → X}
    (hζ : IsCGSimulationFunction G c ζ) (hT : IsOrderedZGGeraghtyContractionWith c ζ β T)
    (hpos : (∀ r > 0, 0 < β r) ∨ (∀ t > 0, ζ t 0 < c)) :
    IsCiricAlphaGeraghtyContractionWith orderIndicatorAlpha β T := by
  obtain ⟨_, hthresh, hltG, _⟩ := isCGSimulationFunction_iff.mp hζ
  obtain ⟨_, hG_imp, _⟩ := hasCClassThreshold_iff.mp hthresh
  refine ⟨hT.1, fun x y hα hd ↦ ?_⟩
  have hxy : x ≤ y := one_le_orderIndicatorAlpha_iff.mp hα
  rw [orderIndicatorAlpha_of_le hxy, one_mul]
  let M : ℝ := ciricThreeDist T x y
  let s : ℝ := β M * M
  have hM_pos : 0 < M := ciricThreeDist_pos_of_dist_apply_pos hd
  have hs_nn : 0 ≤ s := mul_nonneg ((isGeraghtyFunction_iff.mp hT.1).1 M hM_pos.le).1 hM_pos.le
  have hc_le : c ≤ ζ (dist (T x) (T y)) s := hT.2 x y hxy
  have hs_pos : 0 < s := (eq_or_lt_of_le hs_nn).resolve_left fun hs0 ↦
    hpos.elim (fun hβ_pos ↦ by linarith [mul_pos (hβ_pos M hM_pos) hM_pos]) fun hζ0 ↦ by
      rw [← hs0] at hc_le; linarith [hζ0 _ hd]
  exact hG_imp s hs_pos.le _ hd.le (hc_le.trans_lt (hltG _ hd s hs_pos))

/-- When $c \le \zeta(0, s)$ for all $s \ge 0$, `IsOrderedZGGeraghtyContractionWith c ζ β T`
directly implies `IsZAlphaGGeraghtyContractionWith c ζ orderIndicatorAlpha β T`. -/
theorem IsOrderedZGGeraghtyContractionWith.isZAlphaGGeraghtyContractionWith_of_zero_left
    {X : Type*} [PseudoMetricSpace X] [LE X] {ζ : ℝ → ℝ → ℝ} {c : ℝ} {β : ℝ → ℝ} {T : X → X}
    (hT : IsOrderedZGGeraghtyContractionWith c ζ β T) (hζ0 : ∀ s ≥ 0, c ≤ ζ 0 s) :
    IsZAlphaGGeraghtyContractionWith c ζ orderIndicatorAlpha β T := by
  refine ⟨hT.1, fun x y ↦ ?_⟩
  by_cases hxy : x ≤ y
  · rw [orderIndicatorAlpha_of_le hxy, one_mul]; exact hT.2 x y hxy
  · rw [orderIndicatorAlpha_of_not_le hxy, zero_mul]
    have hM_nn : 0 ≤ ciricThreeDist T x y := ciricThreeDist_nonneg T x y
    exact hζ0 _ (mul_nonneg ((isGeraghtyFunction_iff.mp hT.1).1 _ hM_nn).1 hM_nn)

/-- Strict Ćirić dominance $d(Tx, Ty) < M(x, y)$ on comparable distinct pairs $x \le y$, $x \ne y$
for `IsOrderedZGGeraghtyContractionWith`. -/
theorem IsOrderedZGGeraghtyContractionWith.dist_lt_ciricThreeDist_of_ne_of_le
    {X : Type*} [MetricSpace X] [LE X] {G ζ : ℝ → ℝ → ℝ} {c : ℝ} {β : ℝ → ℝ} {T : X → X}
    (hζ : IsCGSimulationFunction G c ζ) (hT : IsOrderedZGGeraghtyContractionWith c ζ β T)
    (hpos : (∀ r > 0, 0 < β r) ∨ (∀ t > 0, ζ t 0 < c)) {x y : X} (hxy : x ≠ y) (hle : x ≤ y) :
    dist (T x) (T y) < ciricThreeDist T x y :=
  (hT.isCiricAlphaGeraghtyContractionWith hζ hpos).dist_lt_ciricThreeDist_of_ne hxy
    (one_le_orderIndicatorAlpha_iff.mpr hle)

/-- Strict Ćirić dominance $d(Tx, Ty) < M(x, y)$ on comparable distinct pairs $x \le y$, $x \ne y$
for `IsOrderedZGGeraghtyContraction` when $\zeta(t, 0) < c$ for all $t > 0$. -/
theorem IsOrderedZGGeraghtyContraction.dist_lt_ciricThreeDist_of_ne_of_le
    {X : Type*} [MetricSpace X] [LE X] {G ζ : ℝ → ℝ → ℝ} {c : ℝ} {T : X → X}
    (hζ : IsCGSimulationFunction G c ζ) (hT : IsOrderedZGGeraghtyContraction c ζ T)
    (hζ0 : ∀ t > 0, ζ t 0 < c) {x y : X} (hxy : x ≠ y) (hle : x ≤ y) :
    dist (T x) (T y) < ciricThreeDist T x y :=
  let ⟨_, hβT⟩ := hT
  hβT.dist_lt_ciricThreeDist_of_ne_of_le hζ (Or.inr hζ0) hxy hle

end OrderedContractionsAndIndicator

section ContinuousOrderedFixedPoint

open Set Filter Function

/-- Ordered $s = 0$ boundary counterexample on $\mathbb{R}$: $T(x) = x + 1$ with $\beta \equiv 0$
and `zeroBetaSimulation` is continuous, monotone, satisfies `IsOrderedZGGeraghtyContractionWith`,
$(0 : \mathbb{R}) \le 0 + 1$, and nondecreasing sequential order-regularity, yet has no fixed
point. -/
theorem ordered_zeroBeta_counterexample_add_one :
    IsCGSimulationFunction (fun s t ↦ s - t) 0 zeroBetaSimulation ∧
      IsOrderedZGGeraghtyContractionWith 0 zeroBetaSimulation (fun _ ↦ 0) (· + (1 : ℝ)) ∧
      Continuous (· + (1 : ℝ)) ∧ Monotone (· + (1 : ℝ)) ∧ ((0 : ℝ) ≤ (0 : ℝ) + 1) ∧
      (∀ (u : ℕ → ℝ) (x : ℝ), (∀ n, u n ≤ u (n + 1)) → Tendsto u atTop (nhds x) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, u (φ k) ≤ x) ∧
      ∀ x : ℝ, ¬ IsFixedPt (· + (1 : ℝ)) x :=
  ⟨isCGSimulationFunction_zeroBetaSimulation,
    ⟨isGeraghtyFunction_const_zero, fun _ _ _ ↦ by simp⟩,
    continuous_id.add continuous_const, fun _ _ hxy ↦ add_le_add_left hxy 1, by norm_num,
    fun u x hu hx ↦ ⟨id, strictMono_id, fun k ↦ (monotone_nat_of_le_succ hu).ge_of_tendsto hx k⟩,
    fun x hx ↦ by linarith [hx.eq]⟩

/-- Fixed-point existence and Picard convergence for a continuous monotone
`IsOrderedZGGeraghtyContractionWith` map on a complete preordered metric space from $x_1 \le Tx_1$.
-/
theorem IsOrderedZGGeraghtyContractionWith.exists_fixedPt_and_tendsto_of_continuous
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Preorder X] {G ζ : ℝ → ℝ → ℝ} {c : ℝ}
    {β : ℝ → ℝ} {T : X → X} (hζ : IsCGSimulationFunction G c ζ)
    (hT : IsOrderedZGGeraghtyContractionWith c ζ β T)
    (hpos : (∀ r > 0, 0 < β r) ∨ (∀ t > 0, ζ t 0 < c)) (hcont : Continuous T)
    (hmono : Monotone T) {x₁ : X} (hx₁ : x₁ ≤ T x₁) :
    ∃ x : X, IsFixedPt T x ∧ Tendsto (fun n ↦ T^[n] x₁) atTop (nhds x) :=
  (hT.isCiricAlphaGeraghtyContractionWith hζ hpos).exists_fixedPt_and_tendsto_of_continuous hcont
    (isTriangularAlphaAdmissible_orderIndicatorAlpha_of_monotone hmono)
    (one_le_orderIndicatorAlpha_iff.mpr hx₁)

/-- Fixed-point existence and Picard convergence for a continuous monotone
`IsOrderedZGGeraghtyContraction` map when $\zeta(t, 0) < c$ for all $t > 0$. -/
theorem IsOrderedZGGeraghtyContraction.exists_fixedPt_and_tendsto_of_continuous
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Preorder X] {G ζ : ℝ → ℝ → ℝ} {c : ℝ}
    {T : X → X} (hζ : IsCGSimulationFunction G c ζ) (hT : IsOrderedZGGeraghtyContraction c ζ T)
    (hζ0 : ∀ t > 0, ζ t 0 < c) (hcont : Continuous T) (hmono : Monotone T) {x₁ : X}
    (hx₁ : x₁ ≤ T x₁) :
    ∃ x : X, IsFixedPt T x ∧ Tendsto (fun n ↦ T^[n] x₁) atTop (nhds x) :=
  let ⟨_, hβT⟩ := hT
  hβT.exists_fixedPt_and_tendsto_of_continuous hζ (Or.inr hζ0) hcont hmono hx₁

end ContinuousOrderedFixedPoint

section SequentialOrderedFixedPoint

open Set Filter Function

/-- Monotone contraction $T(x) = (x + 1) / 2$ on $[0, 1]$. -/
noncomputable def halfAddHalfMap (x : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  ⟨((x : ℝ) + 1) / 2, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩

lemma halfAddHalfMap_def :
    halfAddHalfMap = fun x : Icc (0 : ℝ) 1 ↦
      ⟨((x : ℝ) + 1) / 2, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩ := rfl

@[simp, grind =]
lemma coe_halfAddHalfMap (x : Icc (0 : ℝ) 1) : (halfAddHalfMap x : ℝ) = ((x : ℝ) + 1) / 2 := rfl

private lemma isGeraghtyFunction_const_of_mem_Ico {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    IsGeraghtyFunction (fun _ ↦ q) :=
  isGeraghtyFunction_iff.mpr ⟨fun _ _ ↦ ⟨hq0, hq1⟩, fun _ _ htend ↦ by
    linarith [tendsto_nhds_unique tendsto_const_nhds htend]⟩

/-- On $[0, 1]$ with its standard order, `halfAddHalfMap` ($T(x) = (x + 1) / 2$) is continuous,
monotone, and an ordered $\mathcal{Z}_{\mathcal{G}}$-Geraghty contraction with $0 \le T(0)$, yet the
sequential condition $u_n \le T(u_{n+1}) \implies \exists \varphi, u_{\varphi(k)} \le x$ fails along
$u_n = 1 / (n + 2) \to 0$. -/
theorem not_succApplyOrderRegular_halfAddHalf :
    IsCGSimulationFunction (fun s t ↦ s - t) 0 (fun t s ↦ 3 / 4 * s - t) ∧
      IsOrderedZGGeraghtyContractionWith 0 (fun t s ↦ 3 / 4 * s - t) (fun _ ↦ 2 / 3)
        halfAddHalfMap ∧
      Continuous halfAddHalfMap ∧ Monotone halfAddHalfMap ∧
      (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : Icc (0 : ℝ) 1) ≤ halfAddHalfMap ⟨0, ⟨le_rfl, zero_le_one⟩⟩ ∧
      ¬ ∀ (u : ℕ → Icc (0 : ℝ) 1) (x : Icc (0 : ℝ) 1),
        (∀ n, u n ≤ halfAddHalfMap (u (n + 1))) → Tendsto u atTop (nhds x) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, u (φ k) ≤ x := by
  refine ⟨isCGSimulationFunction_linearSub (by norm_num),
    ⟨isGeraghtyFunction_const_of_mem_Ico (by norm_num) (by norm_num), fun x y _ ↦ ?_⟩,
    ((continuous_subtype_val.add continuous_const).div_const 2).subtype_mk _,
    fun x y hxy ↦ show ((x : ℝ) + 1) / 2 ≤ ((y : ℝ) + 1) / 2 by
      linarith [Subtype.coe_le_coe.mpr hxy],
    show (0 : ℝ) ≤ ((0 : ℝ) + 1) / 2 by norm_num, ?_⟩
  · have hd : dist (halfAddHalfMap x) (halfAddHalfMap y) = dist x y / 2 := by
      rw [Subtype.dist_eq, coe_halfAddHalfMap, coe_halfAddHalfMap, Subtype.dist_eq, Real.dist_eq,
        Real.dist_eq, show ((x : ℝ) + 1) / 2 - ((y : ℝ) + 1) / 2 = ((x : ℝ) - (y : ℝ)) / 2 by ring,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [dist_le_ciricThreeDist halfAddHalfMap x y]
  · intro hreg
    let u : ℕ → Icc (0 : ℝ) 1 := fun n ↦
      ⟨1 / ((n : ℝ) + 2), ⟨by positivity,
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩⟩
    have hu_le : ∀ n, u n ≤ halfAddHalfMap (u (n + 1)) := fun n ↦ by
      rw [← Subtype.coe_le_coe, coe_halfAddHalfMap]
      have h1 : (u n : ℝ) ≤ 1 / 2 := by
        dsimp only [u]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith [(u (n + 1)).2.1]
    have hu_coe : Tendsto (fun n ↦ (u n : ℝ)) atTop (nhds 0) :=
      ((tendsto_add_atTop_iff_nat 1).mpr tendsto_one_div_add_atTop_nhds_zero_nat).congr
        fun n ↦ congrArg (1 / ·) (by push_cast; ring)
    obtain ⟨φ, _, hφ_le⟩ :=
      hreg u ⟨0, ⟨le_rfl, zero_le_one⟩⟩ hu_le (tendsto_subtype_rng.mpr hu_coe)
    have hle0 : (u (φ 0) : ℝ) ≤ 0 := Subtype.coe_le_coe.mp (hφ_le 0)
    have hpos0 : (0 : ℝ) < (u (φ 0) : ℝ) := by dsimp only [u]; positivity
    linarith

/-- Copy of $[0, 1]$ equipped with the partial order retaining the standard order on $[0, 1)$ while
isolating the top endpoint $1$. -/
def TopIsolatedUnitIcc : Type := Icc (0 : ℝ) 1

/-- Metric structure on `TopIsolatedUnitIcc` inherited from $[0, 1]$. -/
noncomputable scoped instance instMetricSpaceTopIsolatedUnitIcc : MetricSpace TopIsolatedUnitIcc :=
  inferInstanceAs (MetricSpace (Icc (0 : ℝ) 1))

/-- Completeness of `TopIsolatedUnitIcc` inherited from $[0, 1]$. -/
scoped instance instCompleteSpaceTopIsolatedUnitIcc : CompleteSpace TopIsolatedUnitIcc :=
  isClosed_Icc.completeSpace_coe

/-- Partial order on `TopIsolatedUnitIcc` agreeing with the standard order on $[0, 1)$ and leaving
$1$ incomparable with every element of $[0, 1)$. -/
scoped instance instPartialOrderTopIsolatedUnitIcc : PartialOrder TopIsolatedUnitIcc where
  le x y := x = y ∨ (Subtype.val x ≤ Subtype.val y ∧ Subtype.val y < 1)
  le_refl _ := Or.inl rfl
  le_trans _ _ _ hxy hyz := by
    rcases hxy with rfl | ⟨hxy_le, hy_lt⟩
    · exact hyz
    · rcases hyz with rfl | ⟨hyz_le, hz_lt⟩
      · exact Or.inr ⟨hxy_le, hy_lt⟩
      · exact Or.inr ⟨hxy_le.trans hyz_le, hz_lt⟩
  le_antisymm _ _ hxy hyx := by
    rcases hxy with h | ⟨hxy_le, _⟩
    · exact h
    · rcases hyx with h | ⟨hyx_le, _⟩
      · exact h.symm
      · exact Subtype.ext (le_antisymm hxy_le hyx_le)

/-- Halving contraction $T(x) = x / 2$ on `TopIsolatedUnitIcc`. -/
noncomputable def topIsolatedHalfMap (x : TopIsolatedUnitIcc) : TopIsolatedUnitIcc :=
  ⟨Subtype.val x / 2, ⟨by linarith [(Subtype.prop x).1], by linarith [(Subtype.prop x).2]⟩⟩

lemma topIsolatedHalfMap_def :
    topIsolatedHalfMap = fun x : TopIsolatedUnitIcc ↦
      ⟨Subtype.val x / 2,
        ⟨by linarith [(Subtype.prop x).1], by linarith [(Subtype.prop x).2]⟩⟩ := rfl

@[simp, grind =]
lemma val_topIsolatedHalfMap (x : TopIsolatedUnitIcc) :
    Subtype.val (topIsolatedHalfMap x) = Subtype.val x / 2 := rfl

/-- On the complete partially ordered metric space `TopIsolatedUnitIcc`, `topIsolatedHalfMap`
($T(x) = x / 2$) is monotone, satisfies `IsOrderedZGGeraghtyContractionWith` with $0 \le T(0)$, and
satisfies subsequence regularity for every convergent sequence with $u_n \le T(u_{n+1})$, yet
`orderIndicatorAlpha` subsequence regularity fails along $u_n = 1 - 1 / (n + 2) \to 1$. -/
theorem not_orderIndicatorSubseqRegular_of_succApplySubseqRegular :
    let x₁ : TopIsolatedUnitIcc := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    IsCGSimulationFunction (fun s t ↦ s - t) 0 (fun t s ↦ 3 / 4 * s - t) ∧
      IsOrderedZGGeraghtyContractionWith 0 (fun t s ↦ 3 / 4 * s - t) (fun _ ↦ 2 / 3)
        topIsolatedHalfMap ∧
      Monotone topIsolatedHalfMap ∧ x₁ ≤ topIsolatedHalfMap x₁ ∧
      (∀ (u : ℕ → TopIsolatedUnitIcc) (x : TopIsolatedUnitIcc),
        (∀ n, u n ≤ topIsolatedHalfMap (u (n + 1))) → Tendsto u atTop (nhds x) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, u (φ k) ≤ x) ∧
      ¬ ∀ (u : ℕ → TopIsolatedUnitIcc) (x : TopIsolatedUnitIcc),
        (∀ n, 1 ≤ orderIndicatorAlpha (u n) (u (n + 1))) → Tendsto u atTop (nhds x) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, 1 ≤ orderIndicatorAlpha (u (φ k)) x := by
  intro x₁
  refine ⟨isCGSimulationFunction_linearSub (by norm_num),
    ⟨isGeraghtyFunction_const_of_mem_Ico (by norm_num) (by norm_num), fun x y _ ↦ ?_⟩,
    fun x y hxy ↦ ?_,
    Or.inl (Subtype.ext (show (0 : ℝ) = (0 : ℝ) / 2 by norm_num)),
    fun u x hu hx ↦ ?_, fun hreg ↦ ?_⟩
  · have hd : dist (topIsolatedHalfMap x) (topIsolatedHalfMap y) = dist x y / 2 := by
      change dist (Subtype.val (topIsolatedHalfMap x)) (Subtype.val (topIsolatedHalfMap y)) =
        dist (Subtype.val x) (Subtype.val y) / 2
      rw [val_topIsolatedHalfMap, val_topIsolatedHalfMap, Real.dist_eq, Real.dist_eq,
        show Subtype.val x / 2 - Subtype.val y / 2 = (Subtype.val x - Subtype.val y) / 2 by ring,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [dist_le_ciricThreeDist topIsolatedHalfMap x y]
  · rcases hxy with h | ⟨hxy_le, hy_lt⟩
    · exact Or.inl (congrArg topIsolatedHalfMap h)
    · refine Or.inr ?_
      rw [val_topIsolatedHalfMap, val_topIsolatedHalfMap]
      exact ⟨by linarith, by linarith⟩
  · have hstep : ∀ n : ℕ, Subtype.val (u n) ≤ Subtype.val (u (n + 1)) / 2 := fun n ↦ by
      rcases hu n with h | ⟨hle, -⟩
      · simpa [val_topIsolatedHalfMap] using (congrArg Subtype.val h).le
      · simpa [val_topIsolatedHalfMap] using hle
    have hpow : ∀ (k n : ℕ), Subtype.val (u n) ≤ (1 / 2 : ℝ) ^ k := by
      intro k
      induction k with
      | zero => intro n; simpa using (Subtype.prop (u n)).2
      | succ k ih =>
        intro n
        calc Subtype.val (u n)
            ≤ Subtype.val (u (n + 1)) / 2 := hstep n
          _ ≤ (1 / 2 : ℝ) ^ k / 2 := by linarith [ih (n + 1)]
          _ = (1 / 2 : ℝ) ^ (k + 1) := by ring
    have hu_eq : ∀ n : ℕ, u n = x₁ := fun n ↦ Subtype.ext <| le_antisymm
      (le_of_tendsto_of_tendsto tendsto_const_nhds
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
        (Eventually.of_forall fun k ↦ hpow k n))
      (Subtype.prop (u n)).1
    have hx_eq : x = x₁ :=
      tendsto_nhds_unique hx (tendsto_const_nhds.congr fun n ↦ (hu_eq n).symm)
    exact ⟨id, strictMono_id, fun k ↦ by rw [id_eq, hu_eq k, hx_eq]⟩
  · let u : ℕ → TopIsolatedUnitIcc := fun n ↦
      ⟨1 - 1 / ((n : ℝ) + 2), ⟨sub_nonneg.mpr <| div_le_one_of_le₀
        (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity),
        by linarith [div_pos zero_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)]⟩⟩
    let xTop : TopIsolatedUnitIcc := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
    have hu_step : ∀ n : ℕ, 1 ≤ orderIndicatorAlpha (u n) (u (n + 1)) := fun n ↦ by
      rw [one_le_orderIndicatorAlpha_iff]
      refine Or.inr ?_
      change 1 - 1 / ((n : ℝ) + 2) ≤ 1 - 1 / (((n + 1 : ℕ) : ℝ) + 2) ∧
        1 - 1 / (((n + 1 : ℕ) : ℝ) + 2) < 1
      refine ⟨sub_le_sub_left (one_div_le_one_div_of_le (by positivity) ?_) 1,
        by linarith [div_pos zero_lt_one (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 2)]⟩
      push_cast; linarith
    have hu_coe : Tendsto (fun n ↦ Subtype.val (u n)) atTop (nhds 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (nhds 0) :=
        ((tendsto_add_atTop_iff_nat 1).mpr tendsto_one_div_add_atTop_nhds_zero_nat).congr
          fun n ↦ congrArg ((1 : ℝ) / ·) (by push_cast; ring)
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    have hu_tend : Tendsto (show ℕ → Icc (0 : ℝ) 1 from u) atTop
        (nhds (show Icc (0 : ℝ) 1 from xTop)) := tendsto_subtype_rng.mpr hu_coe
    obtain ⟨φ, _, hφ⟩ := hreg u xTop hu_step hu_tend
    rcases one_le_orderIndicatorAlpha_iff.mp (hφ 0) with heq | ⟨_, hlt1⟩
    · have hval : 1 - 1 / ((φ 0 : ℝ) + 2) = 1 := congrArg Subtype.val heq
      linarith [div_pos zero_lt_one (by positivity : (0 : ℝ) < (φ 0 : ℝ) + 2)]
    · exact lt_irrefl (1 : ℝ) hlt1

/-- On any topological preorder with `OrderClosedTopology`, every convergent nondecreasing sequence
$(u_n)$ satisfies $u_n \le x$ for all $n$, giving Nieto–Rodríguez-López sequential regularity. -/
theorem nondecreasing_subseq_regular_of_orderClosedTopology {X : Type*} [TopologicalSpace X]
    [Preorder X] [OrderClosedTopology X] (u : ℕ → X) (x : X) (hu : ∀ n, u n ≤ u (n + 1))
    (hx : Tendsto u atTop (nhds x)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, u (φ k) ≤ x :=
  ⟨id, strictMono_id, fun k ↦ (monotone_nat_of_le_succ hu).ge_of_tendsto hx k⟩

section Theorems

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [Preorder X] {G ζ : ℝ → ℝ → ℝ} {c : ℝ}
  {T : X → X}

/-- Fixed-point existence and Picard convergence for a monotone
`IsOrderedZGGeraghtyContractionWith` map under Nieto–Rodríguez-López nondecreasing subsequence
regularity. -/
theorem IsOrderedZGGeraghtyContractionWith.exists_fixedPt_and_tendsto_of_nondecreasing_subseq
    {β : ℝ → ℝ} (hζ : IsCGSimulationFunction G c ζ)
    (hT : IsOrderedZGGeraghtyContractionWith c ζ β T)
    (hpos : (∀ r > 0, 0 < β r) ∨ (∀ t > 0, ζ t 0 < c)) (hmono : Monotone T) {x₁ : X}
    (hx₁ : x₁ ≤ T x₁)
    (hsubseq : ∀ (u : ℕ → X) (x : X), (∀ n, u n ≤ u (n + 1)) → Tendsto u atTop (nhds x) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, u (φ k) ≤ x) :
    ∃ x : X, IsFixedPt T x ∧ Tendsto (fun n ↦ T^[n] x₁) atTop (nhds x) :=
  (hT.isCiricAlphaGeraghtyContractionWith hζ hpos).exists_fixedPt_and_tendsto_of_subseq
    (isTriangularAlphaAdmissible_orderIndicatorAlpha_of_monotone hmono)
    (one_le_orderIndicatorAlpha_iff.mpr hx₁) fun u x hu hx ↦ by
      simp only [one_le_orderIndicatorAlpha_iff] at hu ⊢; exact hsubseq u x hu hx

/-- Fixed-point existence and Picard convergence for a monotone `IsOrderedZGGeraghtyContraction`
map under Nieto–Rodríguez-López nondecreasing subsequence regularity when $\zeta(t, 0) < c$ for all
$t > 0$. -/
theorem IsOrderedZGGeraghtyContraction.exists_fixedPt_and_tendsto_of_nondecreasing_subseq
    (hζ : IsCGSimulationFunction G c ζ) (hT : IsOrderedZGGeraghtyContraction c ζ T)
    (hζ0 : ∀ t > 0, ζ t 0 < c) (hmono : Monotone T) {x₁ : X} (hx₁ : x₁ ≤ T x₁)
    (hsubseq : ∀ (u : ℕ → X) (x : X), (∀ n, u n ≤ u (n + 1)) → Tendsto u atTop (nhds x) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, u (φ k) ≤ x) :
    ∃ x : X, IsFixedPt T x ∧ Tendsto (fun n ↦ T^[n] x₁) atTop (nhds x) :=
  let ⟨_, hβT⟩ := hT
  hβT.exists_fixedPt_and_tendsto_of_nondecreasing_subseq hζ (Or.inr hζ0) hmono hx₁ hsubseq

/-- Fixed-point existence and Picard convergence for a monotone
`IsOrderedZGGeraghtyContractionWith` map on a complete `OrderClosedTopology` metric space from
$x_1 \le Tx_1$. -/
theorem IsOrderedZGGeraghtyContractionWith.exists_fixedPt_and_tendsto_of_orderClosedTopology
    [OrderClosedTopology X] {β : ℝ → ℝ} (hζ : IsCGSimulationFunction G c ζ)
    (hT : IsOrderedZGGeraghtyContractionWith c ζ β T)
    (hpos : (∀ r > 0, 0 < β r) ∨ (∀ t > 0, ζ t 0 < c)) (hmono : Monotone T) {x₁ : X}
    (hx₁ : x₁ ≤ T x₁) :
    ∃ x : X, IsFixedPt T x ∧ Tendsto (fun n ↦ T^[n] x₁) atTop (nhds x) :=
  hT.exists_fixedPt_and_tendsto_of_nondecreasing_subseq hζ hpos hmono hx₁
    nondecreasing_subseq_regular_of_orderClosedTopology

/-- Fixed-point existence and Picard convergence for a monotone `IsOrderedZGGeraghtyContraction`
map on a complete `OrderClosedTopology` metric space when $\zeta(t, 0) < c$ for all $t > 0$. -/
theorem IsOrderedZGGeraghtyContraction.exists_fixedPt_and_tendsto_of_orderClosedTopology
    [OrderClosedTopology X] (hζ : IsCGSimulationFunction G c ζ)
    (hT : IsOrderedZGGeraghtyContraction c ζ T) (hζ0 : ∀ t > 0, ζ t 0 < c) (hmono : Monotone T)
    {x₁ : X} (hx₁ : x₁ ≤ T x₁) :
    ∃ x : X, IsFixedPt T x ∧ Tendsto (fun n ↦ T^[n] x₁) atTop (nhds x) :=
  let ⟨_, hβT⟩ := hT
  hβT.exists_fixedPt_and_tendsto_of_orderClosedTopology hζ (Or.inr hζ0) hmono hx₁

/-- Fixed-point existence and Picard convergence for a monotone
`IsOrderedZGGeraghtyContractionWith` map under the literal $u_n \le T(u_{n+1})$ subsequence
hypothesis, using $u_n \le u_{n+1} \le T(u_{n+1})$ along monotone orbits from $x_1 \le Tx_1$. -/
theorem IsOrderedZGGeraghtyContractionWith.exists_fixedPt_and_tendsto_of_le_apply_succ_subseq
    {β : ℝ → ℝ} (hζ : IsCGSimulationFunction G c ζ)
    (hT : IsOrderedZGGeraghtyContractionWith c ζ β T)
    (hpos : (∀ r > 0, 0 < β r) ∨ (∀ t > 0, ζ t 0 < c)) (hmono : Monotone T) {x₁ : X}
    (hx₁ : x₁ ≤ T x₁)
    (hsubseq : ∀ (u : ℕ → X) (x : X), (∀ n, u n ≤ T (u (n + 1))) → Tendsto u atTop (nhds x) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, u (φ k) ≤ x) :
    ∃ x : X, IsFixedPt T x ∧ Tendsto (fun n ↦ T^[n] x₁) atTop (nhds x) := by
  classical
  let α' : X → X → ℝ := fun x y ↦ if x ≤ y ∧ x ≤ T x then 1 else 0
  have hα'_iff : ∀ {x y : X}, 1 ≤ α' x y ↔ x ≤ y ∧ x ≤ T x := fun {x y} ↦ by
    dsimp only [α']; split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ ↦ le_rfl⟩
    · exact ⟨fun h1 ↦ False.elim (by norm_num at h1), fun h' ↦ False.elim (h h')⟩
  have hC := hT.isCiricAlphaGeraghtyContractionWith hζ hpos
  have hC' : IsCiricAlphaGeraghtyContractionWith α' β T := ⟨hC.1, fun x y hα' hd ↦ by
    obtain ⟨hxy, hxx⟩ := hα'_iff.mp hα'
    have hval : α' x y = orderIndicatorAlpha x y := by simp [α', hxy, hxx]
    exact hval ▸ hC.2 x y (one_le_orderIndicatorAlpha_iff.mpr hxy) hd⟩
  have htri' : IsTriangularAlphaAdmissible α' T := isTriangularAlphaAdmissible_iff.mpr
    ⟨isAlphaAdmissible_iff.mpr fun _ _ hxy ↦
        hα'_iff.mpr ⟨hmono (hα'_iff.mp hxy).1, hmono (hα'_iff.mp hxy).2⟩,
      fun _ _ _ hxz hzy ↦
        hα'_iff.mpr ⟨(hα'_iff.mp hxz).1.trans (hα'_iff.mp hzy).1, (hα'_iff.mp hxz).2⟩⟩
  exact hC'.exists_fixedPt_and_tendsto_of_subseq htri' (hα'_iff.mpr ⟨hx₁, hx₁⟩) fun u x hu hx ↦ by
    obtain ⟨φ, hφ, hle⟩ := hsubseq u x
      (fun n ↦ (hα'_iff.mp (hu n)).1.trans (hα'_iff.mp (hu (n + 1))).2) hx
    exact ⟨φ, hφ, fun k ↦ hα'_iff.mpr ⟨hle k, (hα'_iff.mp (hu (φ k))).2⟩⟩

/-- Fixed-point existence and Picard convergence for a monotone `IsOrderedZGGeraghtyContraction`
map under the literal $u_n \le T(u_{n+1})$ subsequence hypothesis when $\zeta(t, 0) < c$ for all
$t > 0$. -/
theorem IsOrderedZGGeraghtyContraction.exists_fixedPt_and_tendsto_of_le_apply_succ_subseq
    (hζ : IsCGSimulationFunction G c ζ) (hT : IsOrderedZGGeraghtyContraction c ζ T)
    (hζ0 : ∀ t > 0, ζ t 0 < c) (hmono : Monotone T) {x₁ : X} (hx₁ : x₁ ≤ T x₁)
    (hsubseq : ∀ (u : ℕ → X) (x : X), (∀ n, u n ≤ T (u (n + 1))) → Tendsto u atTop (nhds x) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, u (φ k) ≤ x) :
    ∃ x : X, IsFixedPt T x ∧ Tendsto (fun n ↦ T^[n] x₁) atTop (nhds x) :=
  let ⟨_, hβT⟩ := hT
  hβT.exists_fixedPt_and_tendsto_of_le_apply_succ_subseq hζ (Or.inr hζ0) hmono hx₁ hsubseq

end Theorems

end SequentialOrderedFixedPoint

section UniquenessAndCounterexamples

open Set Filter Function

/-- On the closed anti-diagonal $L = \{p \in \mathbb{R} \times \mathbb{R} \mid p_1 + p_2 = 0\}$, the
induced product partial order is equality ($x \le y \iff x = y$), and $\mathrm{id}$ satisfies all
continuous and `OrderClosedTopology` ordered contraction hypotheses together with the
comparable-fixed-point condition $\forall x \, y \in \mathrm{Fix}(T), x \le y \to \exists z, x \le z
\land y \le z \land z \le Tz$, yet fixes distinct points $(0, 0)$ and $(1, -1)$. -/
theorem exists_two_fixedPts_discreteOrder_comparable_witness :
    let L := {p : ℝ × ℝ // p.1 + p.2 = 0}
    let p₀ : L := ⟨(0, 0), by norm_num⟩
    let p₁ : L := ⟨(1, -1), by norm_num⟩
    CompleteSpace L ∧ OrderClosedTopology L ∧ (∀ x y : L, x ≤ y ↔ x = y) ∧
      IsCGSimulationFunction (fun s t ↦ s - t) 0 (fun t s ↦ 1 / 2 * s - t) ∧
      IsOrderedZGGeraghtyContractionWith 0 (fun t s ↦ 1 / 2 * s - t) (fun _ ↦ 1 / 2) (id : L → L) ∧
      Continuous (id : L → L) ∧ Monotone (id : L → L) ∧ (p₀ ≤ (id : L → L) p₀) ∧
      (∀ x y : L, IsFixedPt id x → IsFixedPt id y → x ≤ y →
        ∃ z : L, x ≤ z ∧ y ≤ z ∧ z ≤ id z) ∧
      IsFixedPt (id : L → L) p₀ ∧ IsFixedPt (id : L → L) p₁ ∧ p₀ ≠ p₁ := by
  intro L p₀ p₁
  have hclosed : IsClosed {p : ℝ × ℝ | p.1 + p.2 = 0} :=
    isClosed_eq (continuous_fst.add continuous_snd) continuous_const
  have hle_iff : ∀ x y : L, x ≤ y ↔ x = y := fun x y ↦ by
    refine ⟨fun hxy ↦ Subtype.ext (Prod.ext ?_ ?_), fun h ↦ h ▸ le_rfl⟩ <;>
      linarith [show x.1.1 ≤ y.1.1 from hxy.1, show x.1.2 ≤ y.1.2 from hxy.2, x.2, y.2]
  refine ⟨hclosed.completeSpace_coe, inferInstance, hle_iff,
    isCGSimulationFunction_linearSub (by norm_num),
    ⟨isGeraghtyFunction_const_of_mem_Ico (by norm_num) (by norm_num), fun x y hxy ↦ ?_⟩,
    continuous_id, monotone_id, le_rfl, fun x y _ _ hxy ↦ ⟨y, hxy, le_rfl, le_rfl⟩, rfl, rfl, ?_⟩
  · dsimp only
    rw [(hle_iff x y).mp hxy, id_eq, dist_self, sub_zero]
    have hM := ciricThreeDist_nonneg (id : L → L) y y
    positivity
  · intro h; have h1 : (0 : ℝ) = 1 := congrArg (fun q : L ↦ q.1.1) h; norm_num at h1

/-- Copy of $\mathbb{R} \times \mathbb{R}$ equipped with the closed partial order placing every
fixed point $(0, v)$ ($|v| \le 1 / 20$) strictly below both 2-cycle points $(-1 / 10, 0)$ and
$(1 / 10, 0)$ of `commonWitnessCounterexampleMap`. -/
def CycleOrderedPlane : Type := ℝ × ℝ

/-- Metric structure on `CycleOrderedPlane` inherited from $\mathbb{R} \times \mathbb{R}$. -/
noncomputable scoped instance instMetricSpaceCycleOrderedPlane : MetricSpace CycleOrderedPlane :=
  inferInstanceAs (MetricSpace (ℝ × ℝ))

/-- Completeness of `CycleOrderedPlane` inherited from $\mathbb{R} \times \mathbb{R}$. -/
scoped instance instCompleteSpaceCycleOrderedPlane : CompleteSpace CycleOrderedPlane :=
  inferInstanceAs (CompleteSpace (ℝ × ℝ))

/-- Partial order on `CycleOrderedPlane` placing $\{0\} \times [-1/20, 1/20]$ below
$\{(-1/10, 0), (1/10, 0)\}$. -/
scoped instance instPartialOrderCycleOrderedPlane : PartialOrder CycleOrderedPlane where
  le p q := (p : ℝ × ℝ) = q ∨ ((p : ℝ × ℝ).1 = 0 ∧ |(p : ℝ × ℝ).2| ≤ 1 / 20 ∧
    ((q : ℝ × ℝ) = (-(1 / 10), 0) ∨ (q : ℝ × ℝ) = (1 / 10, 0)))
  le_refl _ := Or.inl rfl
  le_trans _ _ _ hpr hrq := by
    rcases hpr with rfl | ⟨hp1, hp2, hrz⟩
    · exact hrq
    · rcases hrq with rfl | ⟨hr1, _, _⟩
      · exact Or.inr ⟨hp1, hp2, hrz⟩
      · exfalso; rcases hrz with h | h <;> (rw [h] at hr1; norm_num at hr1)
  le_antisymm _ _ hpq hqp := by
    rcases hpq with h | ⟨_, _, hqz⟩
    · exact h
    · rcases hqp with h | ⟨hq1, _, _⟩
      · exact h.symm
      · exfalso; rcases hqz with h | h <;> (rw [h] at hq1; norm_num at hq1)

/-- `CycleOrderedPlane` has a closed order relation (`OrderClosedTopology`). -/
scoped instance instOrderClosedTopologyCycleOrderedPlane :
    OrderClosedTopology CycleOrderedPlane where
  isClosed_le' := by
    have h1 : IsClosed {p : ℝ × ℝ | p.1 = 0 ∧ |p.2| ≤ 1 / 20} :=
      (isClosed_eq continuous_fst continuous_const).inter
        (isClosed_le continuous_snd.abs continuous_const)
    have h2 : IsClosed {q : ℝ × ℝ | q = (-(1 / 10), 0) ∨ q = (1 / 10, 0)} :=
      isClosed_singleton.union isClosed_singleton
    have heq : {r : (ℝ × ℝ) × (ℝ × ℝ) | r.1 = r.2 ∨
        (r.1.1 = 0 ∧ |r.1.2| ≤ 1 / 20 ∧ (r.2 = (-(1 / 10), 0) ∨ r.2 = (1 / 10, 0)))} =
        diagonal (ℝ × ℝ) ∪ {p : ℝ × ℝ | p.1 = 0 ∧ |p.2| ≤ 1 / 20} ×ˢ
          {q : ℝ × ℝ | q = (-(1 / 10), 0) ∨ q = (1 / 10, 0)} := by
      ext ⟨p, q⟩; simp [mem_diagonal_iff, mem_prod, and_assoc]
    change IsClosed {r : (ℝ × ℝ) × (ℝ × ℝ) | r.1 = r.2 ∨
      (r.1.1 = 0 ∧ |r.1.2| ≤ 1 / 20 ∧ (r.2 = (-(1 / 10), 0) ∨ r.2 = (1 / 10, 0)))}
    rw [heq]; exact isClosed_diagonal.union (h1.prod h2)

/-- On `CycleOrderedPlane`, `commonWitnessCounterexampleMap` satisfies all continuous and
`OrderClosedTopology` ordered contraction hypotheses plus $\forall x \, y \in \mathrm{Fix}(T),
\exists z, x \le z \land y \le z$ (without $z \le Tz$), yet fixes $(0, 1 / 20) \ne (0, -1 / 20)$. -/
theorem exists_two_fixedPts_ordered_common_upper_bound_without_orbit :
    let T : CycleOrderedPlane → CycleOrderedPlane := commonWitnessCounterexampleMap
    let p₁ : CycleOrderedPlane := ((0 : ℝ), (1 / 20 : ℝ))
    let p₂ : CycleOrderedPlane := ((0 : ℝ), -(1 / 20 : ℝ))
    let x₀ : CycleOrderedPlane := ((0 : ℝ), (0 : ℝ))
    IsCGSimulationFunction (fun s t ↦ s - t) 0 (fun t s ↦ 8 / 9 * s - t) ∧
      (∀ r > 0, 0 < invAddOneGeraghty r) ∧ (∀ t > 0, (8 / 9 : ℝ) * 0 - t < 0) ∧
      IsOrderedZGGeraghtyContractionWith 0 (fun t s ↦ 8 / 9 * s - t) invAddOneGeraghty T ∧
      Continuous T ∧ Monotone T ∧ x₀ ≤ T x₀ ∧
      (∀ x y : CycleOrderedPlane, IsFixedPt T x → IsFixedPt T y →
        ∃ z : CycleOrderedPlane, x ≤ z ∧ y ≤ z) ∧
      IsFixedPt T p₁ ∧ IsFixedPt T p₂ ∧ p₁ ≠ p₂ := by
  intro T p₁ p₂ x₀
  obtain ⟨hζ, _, hβ_pos, hζ0, hcontr, hcont, _, _, _, _, hfp1, hfp2, hne⟩ :=
    commonWitnessCounterexample_all_hypotheses_and_two_fixedPts
  have hfp_coords : ∀ {x : ℝ × ℝ}, IsFixedPt commonWitnessCounterexampleMap x →
      x.1 = 0 ∧ |x.2| ≤ 1 / 20 := fun {x} hx ↦ by
    have heq := Prod.ext_iff.mp hx.eq; rw [commonWitnessCounterexampleMap_apply] at heq
    refine ⟨by linarith [heq.1], abs_le.mpr ⟨heq.2 ▸ le_max_left _ _, ?_⟩⟩
    linarith [heq.2, max_le (by norm_num : -(1 / 20 : ℝ) ≤ 1 / 20) (min_le_left (1 / 20) x.2)]
  refine ⟨hζ, hβ_pos, hζ0, ⟨hcontr.1, fun p q hpq ↦ ?_⟩, hcont, fun p q hpq ↦ ?_,
    Or.inl (by
      change (0, 0) = commonWitnessCounterexampleMap (0, 0)
      rw [commonWitnessCounterexampleMap_apply]; ext <;> norm_num),
    fun x y hx hy ↦ ⟨((-(1 / 10 : ℝ), (0 : ℝ)) : CycleOrderedPlane),
      Or.inr ⟨(hfp_coords hx).1, (hfp_coords hx).2, Or.inl rfl⟩,
      Or.inr ⟨(hfp_coords hy).1, (hfp_coords hy).2, Or.inl rfl⟩⟩,
    hfp1, hfp2, hne⟩
  · rcases hpq with rfl | hstrict
    · change 0 ≤ 8 / 9 * (invAddOneGeraghty (ciricThreeDist commonWitnessCounterexampleMap p p) *
          ciricThreeDist commonWitnessCounterexampleMap p p) -
        dist (commonWitnessCounterexampleMap p) (commonWitnessCounterexampleMap p)
      rw [dist_self, sub_zero]
      have hM := ciricThreeDist_nonneg commonWitnessCounterexampleMap p p
      exact mul_nonneg (by norm_num) (mul_nonneg ((isGeraghtyFunction_iff.mp hcontr.1).1 _ hM).1 hM)
    · let p' : ℝ × ℝ := p; let q' : ℝ × ℝ := q
      have hα1 : commonWitnessCounterexampleAlpha p' q' = 1 := by
        rw [commonWitnessCounterexampleAlpha_apply]; split_ifs with hcond
        · rfl
        · exact False.elim (hcond (Or.inr hstrict))
      have h2 := hcontr.2 p' q'; rw [hα1, one_mul] at h2; exact h2
  · rcases hpq with rfl | ⟨hp1, hp2, hqz⟩
    · exact Or.inl rfl
    · let p' : ℝ × ℝ := p; let q' : ℝ × ℝ := q
      have hp1' : p'.1 = 0 := hp1; have hp2' : |p'.2| ≤ 1 / 20 := hp2
      have hqz' : q' = (-(1 / 10), 0) ∨ q' = (1 / 10, 0) := hqz
      have hTp : commonWitnessCounterexampleMap p' = p' := by
        obtain ⟨hlo, hhi⟩ := abs_le.mp hp2'; ext
        · rw [commonWitnessCounterexampleMap_apply, hp1']; norm_num
        · rw [commonWitnessCounterexampleMap_apply, min_eq_right hhi, max_eq_right hlo]
      refine Or.inr ?_
      change (commonWitnessCounterexampleMap p').1 = 0 ∧
        |(commonWitnessCounterexampleMap p').2| ≤ 1 / 20 ∧
        (commonWitnessCounterexampleMap q' = (-(1 / 10), 0) ∨
          commonWitnessCounterexampleMap q' = (1 / 10, 0))
      rw [hTp]; refine ⟨hp1', hp2', ?_⟩
      rcases hqz' with h | h <;> [right; left] <;>
        (rw [h, commonWitnessCounterexampleMap_apply]; ext <;> norm_num)

/-- Repaired ordered uniqueness condition: any two fixed points $x, y$ of $T$ are comparable
($x \le y$ or $y \le x$) or share a common upper bound $z$ satisfying $z \le Tz$. -/
def HasOrderedFixedPtWitness {X : Type*} [LE X] (T : X → X) : Prop :=
  ∀ x y : X, IsFixedPt T x → IsFixedPt T y → x ≤ y ∨ y ≤ x ∨ ∃ z : X, x ≤ z ∧ y ≤ z ∧ z ≤ T z

lemma hasOrderedFixedPtWitness_def {X : Type*} [LE X] (T : X → X) :
    HasOrderedFixedPtWitness T = ∀ x y : X, IsFixedPt T x → IsFixedPt T y →
      x ≤ y ∨ y ≤ x ∨ ∃ z : X, x ≤ z ∧ y ≤ z ∧ z ≤ T z := rfl

@[grind =]
lemma hasOrderedFixedPtWitness_iff {X : Type*} [LE X] {T : X → X} :
    HasOrderedFixedPtWitness T ↔ ∀ x y : X, IsFixedPt T x → IsFixedPt T y →
      x ≤ y ∨ y ≤ x ∨ ∃ z : X, x ≤ z ∧ y ≤ z ∧ z ≤ T z := Iff.rfl

/-- `HasOrderedFixedPtWitness T` supplies `HasFixedPtOrbitAlphaWitness orderIndicatorAlpha T`. -/
theorem HasOrderedFixedPtWitness.hasFixedPtOrbitAlphaWitness {X : Type*} [LE X] {T : X → X}
    (hU : HasOrderedFixedPtWitness T) : HasFixedPtOrbitAlphaWitness orderIndicatorAlpha T :=
  hasFixedPtOrbitAlphaWitness_iff.mpr fun x y hx hy ↦ by
    simp only [one_le_orderIndicatorAlpha_iff]; exact hU x y hx hy

/-- Every self-map on a space with a total relation $\le$ satisfies `HasOrderedFixedPtWitness`. -/
theorem hasOrderedFixedPtWitness_of_isTotal {X : Type*} [LE X] [Std.Total (· ≤ · : X → X → Prop)]
    (T : X → X) : HasOrderedFixedPtWitness T :=
  fun x y _ _ ↦ (total_of (· ≤ ·) x y).elim Or.inl (Or.inr ∘ Or.inl)

/-- Every self-map on a linearly ordered space satisfies `HasOrderedFixedPtWitness`. -/
theorem hasOrderedFixedPtWitness_of_linearOrder {X : Type*} [LinearOrder X] (T : X → X) :
    HasOrderedFixedPtWitness T := hasOrderedFixedPtWitness_of_isTotal T

/-- Fixed-point uniqueness for a monotone `IsOrderedZGGeraghtyContractionWith` map satisfying
`HasOrderedFixedPtWitness`. -/
theorem IsOrderedZGGeraghtyContractionWith.fixedPt_unique_of_hasOrderedFixedPtWitness
    {X : Type*} [MetricSpace X] [Preorder X] {G ζ : ℝ → ℝ → ℝ} {c : ℝ} {β : ℝ → ℝ} {T : X → X}
    (hζ : IsCGSimulationFunction G c ζ) (hT : IsOrderedZGGeraghtyContractionWith c ζ β T)
    (hpos : (∀ r > 0, 0 < β r) ∨ (∀ t > 0, ζ t 0 < c)) (hmono : Monotone T)
    (hU : HasOrderedFixedPtWitness T) {x y : X} (hx : IsFixedPt T x) (hy : IsFixedPt T y) :
    x = y :=
  (hT.isCiricAlphaGeraghtyContractionWith hζ hpos).fixedPt_unique_of_hasFixedPtOrbitAlphaWitness
    (isAlphaAdmissible_orderIndicatorAlpha_of_monotone hmono) hU.hasFixedPtOrbitAlphaWitness hx hy

section UniqueFixedPointTheorems

variable {X : Type*} [MetricSpace X] [CompleteSpace X] {G ζ : ℝ → ℝ → ℝ} {c : ℝ} {T : X → X}

/-- Unique fixed point and Picard convergence for a continuous monotone
`IsOrderedZGGeraghtyContractionWith` map under `HasOrderedFixedPtWitness`. -/
theorem IsOrderedZGGeraghtyContractionWith.existsUnique_fixedPt_and_tendsto_of_continuous
    [Preorder X] {β : ℝ → ℝ} (hζ : IsCGSimulationFunction G c ζ)
    (hT : IsOrderedZGGeraghtyContractionWith c ζ β T)
    (hpos : (∀ r > 0, 0 < β r) ∨ (∀ t > 0, ζ t 0 < c)) (hcont : Continuous T) (hmono : Monotone T)
    (hU : HasOrderedFixedPtWitness T) {x₁ : X} (hx₁ : x₁ ≤ T x₁) :
    ∃ x, IsFixedPt T x ∧ Tendsto (fun n ↦ T^[n] x₁) atTop (nhds x) ∧ ∀ y, IsFixedPt T y → y = x :=
  (hT.isCiricAlphaGeraghtyContractionWith hζ hpos).existsUnique_fixedPt_and_tendsto_of_continuous
    hcont (isTriangularAlphaAdmissible_orderIndicatorAlpha_of_monotone hmono)
    hU.hasFixedPtOrbitAlphaWitness (one_le_orderIndicatorAlpha_iff.mpr hx₁)

/-- Unique fixed point and Picard convergence for a continuous monotone
`IsOrderedZGGeraghtyContraction` map under `HasOrderedFixedPtWitness` when $\zeta(t, 0) < c$ for
all $t > 0$. -/
theorem IsOrderedZGGeraghtyContraction.existsUnique_fixedPt_and_tendsto_of_continuous [Preorder X]
    (hζ : IsCGSimulationFunction G c ζ) (hT : IsOrderedZGGeraghtyContraction c ζ T)
    (hζ0 : ∀ t > 0, ζ t 0 < c) (hcont : Continuous T) (hmono : Monotone T)
    (hU : HasOrderedFixedPtWitness T) {x₁ : X} (hx₁ : x₁ ≤ T x₁) :
    ∃ x, IsFixedPt T x ∧ Tendsto (fun n ↦ T^[n] x₁) atTop (nhds x) ∧ ∀ y, IsFixedPt T y → y = x :=
  let ⟨_, hβT⟩ := hT
  hβT.existsUnique_fixedPt_and_tendsto_of_continuous hζ (Or.inr hζ0) hcont hmono hU hx₁

/-- Unique fixed point and Picard convergence for a monotone `IsOrderedZGGeraghtyContractionWith`
map under nondecreasing subsequence regularity and `HasOrderedFixedPtWitness`. -/
theorem IsOrderedZGGeraghtyContractionWith.existsUnique_fixedPt_and_tendsto_of_nondecreasing_subseq
    [Preorder X] {β : ℝ → ℝ} (hζ : IsCGSimulationFunction G c ζ)
    (hT : IsOrderedZGGeraghtyContractionWith c ζ β T)
    (hpos : (∀ r > 0, 0 < β r) ∨ (∀ t > 0, ζ t 0 < c)) (hmono : Monotone T)
    (hU : HasOrderedFixedPtWitness T) {x₁ : X} (hx₁ : x₁ ≤ T x₁)
    (hsubseq : ∀ (u : ℕ → X) (x : X), (∀ n, u n ≤ u (n + 1)) → Tendsto u atTop (nhds x) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, u (φ k) ≤ x) :
    ∃ x, IsFixedPt T x ∧ Tendsto (fun n ↦ T^[n] x₁) atTop (nhds x) ∧ ∀ y, IsFixedPt T y → y = x :=
  let ⟨x, hx, htend⟩ :=
    hT.exists_fixedPt_and_tendsto_of_nondecreasing_subseq hζ hpos hmono hx₁ hsubseq
  ⟨x, hx, htend, fun _ hy ↦ hT.fixedPt_unique_of_hasOrderedFixedPtWitness hζ hpos hmono hU hy hx⟩

/-- Unique fixed point and Picard convergence for a monotone `IsOrderedZGGeraghtyContraction` map
under nondecreasing subsequence regularity and `HasOrderedFixedPtWitness` when $\zeta(t, 0) < c$
for all $t > 0$. -/
theorem IsOrderedZGGeraghtyContraction.existsUnique_fixedPt_and_tendsto_of_nondecreasing_subseq
    [Preorder X] (hζ : IsCGSimulationFunction G c ζ) (hT : IsOrderedZGGeraghtyContraction c ζ T)
    (hζ0 : ∀ t > 0, ζ t 0 < c) (hmono : Monotone T) (hU : HasOrderedFixedPtWitness T) {x₁ : X}
    (hx₁ : x₁ ≤ T x₁)
    (hsubseq : ∀ (u : ℕ → X) (x : X), (∀ n, u n ≤ u (n + 1)) → Tendsto u atTop (nhds x) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, u (φ k) ≤ x) :
    ∃ x, IsFixedPt T x ∧ Tendsto (fun n ↦ T^[n] x₁) atTop (nhds x) ∧ ∀ y, IsFixedPt T y → y = x :=
  let ⟨_, hβT⟩ := hT
  hβT.existsUnique_fixedPt_and_tendsto_of_nondecreasing_subseq hζ (Or.inr hζ0) hmono hU hx₁ hsubseq

/-- Unique fixed point and Picard convergence for a monotone `IsOrderedZGGeraghtyContractionWith`
map on a complete `OrderClosedTopology` metric space under `HasOrderedFixedPtWitness`. -/
theorem IsOrderedZGGeraghtyContractionWith.existsUnique_fixedPt_and_tendsto_of_orderClosedTopology
    [Preorder X] [OrderClosedTopology X] {β : ℝ → ℝ} (hζ : IsCGSimulationFunction G c ζ)
    (hT : IsOrderedZGGeraghtyContractionWith c ζ β T)
    (hpos : (∀ r > 0, 0 < β r) ∨ (∀ t > 0, ζ t 0 < c)) (hmono : Monotone T)
    (hU : HasOrderedFixedPtWitness T) {x₁ : X} (hx₁ : x₁ ≤ T x₁) :
    ∃ x, IsFixedPt T x ∧ Tendsto (fun n ↦ T^[n] x₁) atTop (nhds x) ∧ ∀ y, IsFixedPt T y → y = x :=
  hT.existsUnique_fixedPt_and_tendsto_of_nondecreasing_subseq hζ hpos hmono hU hx₁
    nondecreasing_subseq_regular_of_orderClosedTopology

/-- Unique fixed point and Picard convergence for a monotone `IsOrderedZGGeraghtyContraction` map on
a complete `OrderClosedTopology` metric space under `HasOrderedFixedPtWitness` when
$\zeta(t, 0) < c$ for all $t > 0$. -/
theorem IsOrderedZGGeraghtyContraction.existsUnique_fixedPt_and_tendsto_of_orderClosedTopology
    [Preorder X] [OrderClosedTopology X] (hζ : IsCGSimulationFunction G c ζ)
    (hT : IsOrderedZGGeraghtyContraction c ζ T) (hζ0 : ∀ t > 0, ζ t 0 < c) (hmono : Monotone T)
    (hU : HasOrderedFixedPtWitness T) {x₁ : X} (hx₁ : x₁ ≤ T x₁) :
    ∃ x, IsFixedPt T x ∧ Tendsto (fun n ↦ T^[n] x₁) atTop (nhds x) ∧ ∀ y, IsFixedPt T y → y = x :=
  let ⟨_, hβT⟩ := hT
  hβT.existsUnique_fixedPt_and_tendsto_of_orderClosedTopology hζ (Or.inr hζ0) hmono hU hx₁

/-- Unique fixed point and Picard convergence on a complete linearly ordered metric space for a
continuous monotone `IsOrderedZGGeraghtyContractionWith` map. -/
theorem IsOrderedZGGeraghtyContractionWith.existsUnique_fixedPt_of_linearOrder_continuous
    [LinearOrder X] {β : ℝ → ℝ} (hζ : IsCGSimulationFunction G c ζ)
    (hT : IsOrderedZGGeraghtyContractionWith c ζ β T)
    (hpos : (∀ r > 0, 0 < β r) ∨ (∀ t > 0, ζ t 0 < c)) (hcont : Continuous T) (hmono : Monotone T)
    {x₁ : X} (hx₁ : x₁ ≤ T x₁) :
    ∃ x, IsFixedPt T x ∧ Tendsto (fun n ↦ T^[n] x₁) atTop (nhds x) ∧ ∀ y, IsFixedPt T y → y = x :=
  hT.existsUnique_fixedPt_and_tendsto_of_continuous hζ hpos hcont hmono
    (hasOrderedFixedPtWitness_of_linearOrder T) hx₁

/-- Unique fixed point and Picard convergence on a complete linearly ordered metric space for a
continuous monotone `IsOrderedZGGeraghtyContraction` map when $\zeta(t, 0) < c$ for all $t > 0$. -/
theorem IsOrderedZGGeraghtyContraction.existsUnique_fixedPt_of_linearOrder_continuous
    [LinearOrder X] (hζ : IsCGSimulationFunction G c ζ) (hT : IsOrderedZGGeraghtyContraction c ζ T)
    (hζ0 : ∀ t > 0, ζ t 0 < c) (hcont : Continuous T) (hmono : Monotone T) {x₁ : X}
    (hx₁ : x₁ ≤ T x₁) :
    ∃ x, IsFixedPt T x ∧ Tendsto (fun n ↦ T^[n] x₁) atTop (nhds x) ∧ ∀ y, IsFixedPt T y → y = x :=
  let ⟨_, hβT⟩ := hT
  hβT.existsUnique_fixedPt_of_linearOrder_continuous hζ (Or.inr hζ0) hcont hmono hx₁

/-- Unique fixed point and Picard convergence on a complete `OrderClosedTopology` linearly ordered
metric space for a monotone `IsOrderedZGGeraghtyContractionWith` map. -/
theorem IsOrderedZGGeraghtyContractionWith.existsUnique_fixedPt_of_linearOrder_orderClosed
    [LinearOrder X] [OrderClosedTopology X] {β : ℝ → ℝ} (hζ : IsCGSimulationFunction G c ζ)
    (hT : IsOrderedZGGeraghtyContractionWith c ζ β T)
    (hpos : (∀ r > 0, 0 < β r) ∨ (∀ t > 0, ζ t 0 < c)) (hmono : Monotone T) {x₁ : X}
    (hx₁ : x₁ ≤ T x₁) :
    ∃ x, IsFixedPt T x ∧ Tendsto (fun n ↦ T^[n] x₁) atTop (nhds x) ∧ ∀ y, IsFixedPt T y → y = x :=
  hT.existsUnique_fixedPt_and_tendsto_of_orderClosedTopology hζ hpos hmono
    (hasOrderedFixedPtWitness_of_linearOrder T) hx₁

/-- Unique fixed point and Picard convergence on a complete `OrderClosedTopology` linearly ordered
metric space for a monotone `IsOrderedZGGeraghtyContraction` map when $\zeta(t, 0) < c$ for all
$t > 0$. -/
theorem IsOrderedZGGeraghtyContraction.existsUnique_fixedPt_of_linearOrder_orderClosed
    [LinearOrder X] [OrderClosedTopology X] (hζ : IsCGSimulationFunction G c ζ)
    (hT : IsOrderedZGGeraghtyContraction c ζ T) (hζ0 : ∀ t > 0, ζ t 0 < c) (hmono : Monotone T)
    {x₁ : X} (hx₁ : x₁ ≤ T x₁) :
    ∃ x, IsFixedPt T x ∧ Tendsto (fun n ↦ T^[n] x₁) atTop (nhds x) ∧ ∀ y, IsFixedPt T y → y = x :=
  let ⟨_, hβT⟩ := hT
  hβT.existsUnique_fixedPt_of_linearOrder_orderClosed hζ (Or.inr hζ0) hmono hx₁

end UniqueFixedPointTheorems

end UniquenessAndCounterexamples

section DiscontinuousOrderedWitness

open Set Filter Function

/-- Discontinuous monotone self-map on $[0, \infty)$ defined by $Tx = (x + 1) / 8$ for $0 \le x < 1$
and $Tx = 17 / 64$ for $x \ge 1$. -/
noncomputable def orderedJumpMap (x : Ici (0 : ℝ)) : Ici (0 : ℝ) :=
  if (x : ℝ) < 1 then ⟨((x : ℝ) + 1) / 8, div_nonneg (by linarith [mem_Ici.mp x.2]) (by norm_num)⟩
  else ⟨17 / 64, by norm_num⟩

lemma orderedJumpMap_def :
    orderedJumpMap = fun x : Ici (0 : ℝ) ↦
      if (x : ℝ) < 1 then
        ⟨((x : ℝ) + 1) / 8, div_nonneg (by linarith [mem_Ici.mp x.2]) (by norm_num)⟩
      else ⟨17 / 64, by norm_num⟩ := rfl

@[simp, grind =]
lemma coe_orderedJumpMap_of_lt_one {x : Ici (0 : ℝ)} (hx : (x : ℝ) < 1) :
    (orderedJumpMap x : ℝ) = ((x : ℝ) + 1) / 8 := by simp [orderedJumpMap, hx]

@[simp, grind =]
lemma coe_orderedJumpMap_of_one_le {x : Ici (0 : ℝ)} (hx : 1 ≤ (x : ℝ)) :
    (orderedJumpMap x : ℝ) = 17 / 64 := by simp [orderedJumpMap, not_lt.mpr hx]

/-- `orderedJumpMap` is monotone on $[0, \infty)$. -/
theorem monotone_orderedJumpMap : Monotone orderedJumpMap := fun x y hxy ↦ by
  rw [← Subtype.coe_le_coe]
  have hle : (x : ℝ) ≤ (y : ℝ) := Subtype.coe_le_coe.mpr hxy
  by_cases hx : (x : ℝ) < 1 <;> by_cases hy : (y : ℝ) < 1
  · rw [coe_orderedJumpMap_of_lt_one hx, coe_orderedJumpMap_of_lt_one hy]; linarith
  · rw [coe_orderedJumpMap_of_lt_one hx, coe_orderedJumpMap_of_one_le (not_lt.mp hy)]; linarith
  · exfalso; linarith
  · rw [coe_orderedJumpMap_of_one_le (not_lt.mp hx), coe_orderedJumpMap_of_one_le (not_lt.mp hy)]

/-- `orderedJumpMap` is discontinuous at $x = 1$. -/
theorem not_continuous_orderedJumpMap : ¬ Continuous orderedJumpMap := by
  intro hcont
  let u : ℕ → Ici (0 : ℝ) := fun n ↦
    ⟨1 - 1 / ((n : ℝ) + 2), sub_nonneg.mpr <| div_le_one_of_le₀
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩
  have hu_coe : Tendsto (fun n ↦ (u n : ℝ)) atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (nhds 0) :=
      ((tendsto_add_atTop_iff_nat 1).mpr tendsto_one_div_add_atTop_nhds_zero_nat).congr
        fun n ↦ congrArg ((1 : ℝ) / ·) (by push_cast; ring)
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  have hTu : Tendsto (fun n ↦ (orderedJumpMap (u n) : ℝ)) atTop
      (nhds (orderedJumpMap ⟨1, zero_le_one⟩ : ℝ)) :=
    continuous_subtype_val.tendsto _ |>.comp
      ((hcont.tendsto ⟨1, zero_le_one⟩).comp (tendsto_subtype_rng.mpr hu_coe))
  have hlt : ∀ n, (u n : ℝ) < 1 := fun n ↦ by
    dsimp only [u]; linarith [div_pos zero_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
  have hlim : Tendsto (fun n ↦ (orderedJumpMap (u n) : ℝ)) atTop (nhds (1 / 4)) := by
    have h := (hu_coe.add (tendsto_const_nhds (x := (1 : ℝ)))).div_const 8
    rw [show ((1 : ℝ) + 1) / 8 = 1 / 4 by norm_num] at h
    exact h.congr fun n ↦ (coe_orderedJumpMap_of_lt_one (hlt n)).symm
  have heq : (orderedJumpMap ⟨1, zero_le_one⟩ : ℝ) = 1 / 4 := tendsto_nhds_unique hTu hlim
  rw [coe_orderedJumpMap_of_one_le le_rfl] at heq; norm_num at heq

/-- Across $x = 99 / 100 < 1 = y$, `orderedJumpMap` satisfies $d(x, y) < d(Tx, Ty)$, so it is not
$1$-Lipschitz in $d(x, y)$ alone and genuinely relies on the Ćirić term $d(y, Ty)$ in $M(x, y)$. -/
theorem dist_lt_dist_orderedJumpMap :
    dist (⟨99 / 100, by norm_num⟩ : Ici (0 : ℝ)) ⟨1, zero_le_one⟩ <
      dist (orderedJumpMap ⟨99 / 100, by norm_num⟩) (orderedJumpMap ⟨1, zero_le_one⟩) := by
  rw [Subtype.dist_eq, Subtype.dist_eq, coe_orderedJumpMap_of_lt_one (by norm_num),
    coe_orderedJumpMap_of_one_le le_rfl, Real.dist_eq, Real.dist_eq]; norm_num

/-- `orderedJumpMap` satisfies `IsOrderedZGGeraghtyContractionWith` on $[0, \infty)$ for
`divAddOneSimulation` ($\zeta(t, s) = s / (s + 1) - t$) and `invAddOneGeraghty`. -/
theorem isOrderedZGGeraghtyContractionWith_orderedJumpMap :
    IsOrderedZGGeraghtyContractionWith 0 divAddOneSimulation invAddOneGeraghty orderedJumpMap := by
  refine ⟨isGeraghtyFunction_invAddOneGeraghty, fun x y hxy ↦ ?_⟩
  rw [divAddOneSimulation_apply, sub_nonneg]
  have hx0 : 0 ≤ (x : ℝ) := x.2; have hy0 : 0 ≤ (y : ℝ) := y.2
  let M : ℝ := ciricThreeDist orderedJumpMap x y
  have hM_nn : 0 ≤ M := ciricThreeDist_nonneg orderedJumpMap x y
  have hs_nn : 0 ≤ invAddOneGeraghty M * M := mul_nonneg
    (((isGeraghtyFunction_iff.mp isGeraghtyFunction_invAddOneGeraghty).1 M hM_nn).1) hM_nn
  rcases eq_or_lt_of_le (Subtype.coe_le_coe.mpr hxy) with hval_eq | hlt
  · have hxy_eq : x = y := Subtype.ext hval_eq
    subst hxy_eq; rw [dist_self]; exact div_nonneg hs_nn (by linarith)
  · by_cases hy : (y : ℝ) < 1
    · have hx : (x : ℝ) < 1 := hlt.trans hy
      let d : ℝ := (y : ℝ) - (x : ℝ)
      have hd_pos : 0 < d := sub_pos.mpr hlt
      have hd_eq : dist x y = d := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_pos hd_pos]
      have hd_le_M : d ≤ M := hd_eq ▸ dist_le_ciricThreeDist orderedJumpMap x y
      have hM_pos : 0 < M := hd_pos.trans_le hd_le_M
      have hM_le_one : M ≤ 1 := by
        dsimp only [M]; rw [ciricThreeDist_apply]; refine max_le (max_le ?_ ?_) ?_
        · rw [hd_eq]; dsimp only [d]; linarith
        · rw [Subtype.dist_eq, coe_orderedJumpMap_of_lt_one hx, Real.dist_eq, abs_le]
          exact ⟨by linarith, by linarith⟩
        · rw [Subtype.dist_eq, coe_orderedJumpMap_of_lt_one hy, Real.dist_eq, abs_le]
          exact ⟨by linarith, by linarith⟩
      have hdist_T : dist (orderedJumpMap x) (orderedJumpMap y) = d / 8 := by
        rw [Subtype.dist_eq, coe_orderedJumpMap_of_lt_one hx, coe_orderedJumpMap_of_lt_one hy,
          Real.dist_eq, abs_sub_comm,
          show ((y : ℝ) + 1) / 8 - ((x : ℝ) + 1) / 8 = d / 8 by dsimp only [d]; ring,
          abs_of_pos (by positivity)]
      rw [hdist_T, invAddOneGeraghty_of_pos hM_pos, one_div_mul_eq_div]
      rw [div_le_div_iff₀ (by norm_num) (by positivity : 0 < M / (M + 1) + 1),
        show M / (M + 1) * 8 = 8 * M / (M + 1) by ring,
        show d * (M / (M + 1) + 1) = d * (2 * M + 1) / (M + 1) by field_simp; ring,
        div_le_div_iff_of_pos_right (by linarith : 0 < M + 1)]
      nlinarith
    · have hy1 : 1 ≤ (y : ℝ) := not_lt.mp hy
      by_cases hx : (x : ℝ) < 1
      · have hdist_T : dist (orderedJumpMap x) (orderedJumpMap y) ≤ 9 / 64 := by
          rw [Subtype.dist_eq, coe_orderedJumpMap_of_lt_one hx, coe_orderedJumpMap_of_one_le hy1,
            Real.dist_eq, abs_le]; exact ⟨by linarith, by linarith⟩
        have hM_ge : 47 / 64 ≤ M := by
          refine le_trans ?_ (dist_apply_right_le_ciricThreeDist orderedJumpMap x y)
          rw [Subtype.dist_eq, coe_orderedJumpMap_of_one_le hy1, Real.dist_eq]
          exact (show (47 / 64 : ℝ) ≤ (y : ℝ) - 17 / 64 by linarith).trans (le_abs_self _)
        rw [invAddOneGeraghty_of_pos (by linarith : 0 < M), one_div_mul_eq_div]
        have hs_ge : 47 / 111 ≤ M / (M + 1) := by
          rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
        have hzeta_ge : 47 / 158 ≤ (M / (M + 1)) / (M / (M + 1) + 1) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
        linarith
      · rw [Subtype.dist_eq, coe_orderedJumpMap_of_one_le (not_lt.mp hx),
          coe_orderedJumpMap_of_one_le hy1, dist_self]
        exact div_nonneg hs_nn (by linarith)

/-- Complete non-vacuity and uniqueness benchmark on $[0, \infty)$: `orderedJumpMap` is
discontinuous, monotone, not $1$-Lipschitz, and satisfies `IsOrderedZGGeraghtyContractionWith` for
`divAddOneSimulation` and `invAddOneGeraghty`; starting from the non-fixed point $x_1 = 0 < T(0)$,
its Picard iterates converge to the unique fixed point $1 / 7$. -/
theorem existsUnique_fixedPt_and_tendsto_orderedJumpMap :
    let x₁ : Ici (0 : ℝ) := ⟨0, le_rfl⟩
    let xStar : Ici (0 : ℝ) := ⟨1 / 7, by norm_num⟩
    ¬ Continuous orderedJumpMap ∧ ¬ IsFixedPt orderedJumpMap x₁ ∧ x₁ ≤ orderedJumpMap x₁ ∧
      IsFixedPt orderedJumpMap xStar ∧
      Tendsto (fun n ↦ orderedJumpMap^[n] x₁) atTop (nhds xStar) ∧
      ∀ y : Ici (0 : ℝ), IsFixedPt orderedJumpMap y → y = xStar := by
  intro x₁ xStar
  have : CompleteSpace (Ici (0 : ℝ)) := isClosed_Ici.completeSpace_coe
  have hx₁_le : x₁ ≤ orderedJumpMap x₁ := by
    rw [← Subtype.coe_le_coe, coe_orderedJumpMap_of_lt_one (by norm_num : (x₁ : ℝ) < 1)]
    dsimp only [x₁]; norm_num
  have hx₁_nfp : ¬ IsFixedPt orderedJumpMap x₁ := fun h ↦ by
    have heq : (orderedJumpMap x₁ : ℝ) = (x₁ : ℝ) := congrArg Subtype.val h.eq
    rw [coe_orderedJumpMap_of_lt_one (by norm_num : (x₁ : ℝ) < 1)] at heq
    dsimp only [x₁] at heq; norm_num at heq
  have hxStar_fp : IsFixedPt orderedJumpMap xStar := by
    ext; rw [coe_orderedJumpMap_of_lt_one (by dsimp only [xStar]; norm_num)]
    dsimp only [xStar]; norm_num
  let hcontr := isOrderedZGGeraghtyContractionWith_orderedJumpMap
  obtain ⟨z, _, htend, huniq⟩ :=
    hcontr.existsUnique_fixedPt_of_linearOrder_orderClosed
      isCGSimulationFunction_divAddOneSimulation
      (Or.inl fun r hr ↦ by rw [invAddOneGeraghty_of_pos hr]; positivity)
      monotone_orderedJumpMap hx₁_le
  have hz : z = xStar := (huniq xStar hxStar_fp).symm
  subst hz; exact ⟨not_continuous_orderedJumpMap, hx₁_nfp, hx₁_le, hxStar_fp, htend, huniq⟩

end DiscontinuousOrderedWitness

end Papers.arxiv_1810_10868
