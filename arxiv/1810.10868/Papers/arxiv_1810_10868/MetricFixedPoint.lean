module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Azhar Hussain, Muhammad Ishfaq, Tanzeela Kanwal, Stojan Radenović, "Gerghaty type results via
simulation and \mathcal{C}-class functions with application", arXiv:1810.10868 (v1),
https://arxiv.org/abs/1810.10868. Original paper copyright (c) 2018 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1810_10868.Preliminaries

/-!
# Metric Fixed-Point Results for $\mathcal{Z}_{(\alpha, \mathcal{G})}$-Geraghty Contractions

This module formalizes Section 3 ("Fixed point results in usual metric space") of Hussain,
Ishfaq, Kanwal, and Radenović, *Gerghaty type results via simulation and $\mathcal{C}$-class
functions with application* (`arXiv:1810.10868v1`). Building on
`Papers.arxiv_1810_10868.Preliminaries`, we establish:

1. The three-term Ćirić functional $M(x, y) = \max\{d(x, y), d(x, Tx), d(y, Ty)\}$
   (`ciricThreeDist`), $\mathcal{Z}_{(\alpha, \mathcal{G})}$-Geraghty contractions
   (`IsZAlphaGGeraghtyContractionWith`, `IsZAlphaGGeraghtyContraction`), equivalence with
   `IsGeraghtyFunctionPos` witnesses (`exists_isZAlphaGGeraghtyContractionWith_iff_pos`), and the
   reusable core Ćirić–$\alpha$–Geraghty predicate (`IsCiricAlphaGeraghtyContractionWith`) with
   bridge `IsZAlphaGGeraghtyContractionWith.isCiricAlphaGeraghtyContractionWith`.
2. Sharpness of the $s = 0$ boundary via `zeroBetaSimulation` and $T(x) = x + 1$ on $\mathbb{R}$
   (`zeroBeta_counterexample_add_one`), paired with strict Ćirić dominance $d(Tx, Ty) < M(x, y)$
   (`IsZAlphaGGeraghtyContractionWith.dist_lt_ciricThreeDist_of_ne`,
   `IsZAlphaGGeraghtyContraction.dist_lt_ciricThreeDist_of_ne`).
3. Vanishing Picard steps, Cauchy orbits, and fixed-point convergence under continuity
   (`exists_fixedPt_and_tendsto_of_continuous`) or sequential $\alpha$-regularity
   (`exists_fixedPt_and_tendsto_of_subseq`).
4. Literal common-witness condition $(\mathcal{U})$ (`HasFixedPtCommonAlphaWitness`), a planar
   counterexample (`commonWitnessCounterexampleMap`, `commonWitnessCounterexampleAlpha`) with two
   fixed points, and unique fixed-point theorems under `HasFixedPtOrbitAlphaWitness`.
5. Complete analysis of the piecewise example on $[0, \infty)$ (`piecewiseThirdMap`,
   `unitIntervalCutoffAlpha`) and its continuous modification (`piecewiseThirdContMap`).

## Main declarations

- `ciricThreeDist`, `IsZAlphaGGeraghtyContractionWith`, `IsZAlphaGGeraghtyContraction`,
  `exists_isZAlphaGGeraghtyContractionWith_iff_pos`, `IsCiricAlphaGeraghtyContractionWith`,
  `IsZAlphaGGeraghtyContractionWith.isCiricAlphaGeraghtyContractionWith`.
- `zeroBetaSimulation`, `isSimulationFunction_zeroBetaSimulation`,
  `isCGSimulationFunction_zeroBetaSimulation`, `isGeraghtyFunction_const_zero`,
  `isZAlphaGGeraghtyContractionWith_zeroBeta_add_one`, `zeroBeta_counterexample_add_one`,
  `IsCiricAlphaGeraghtyContractionWith.dist_lt_ciricThreeDist_of_ne`,
  `IsZAlphaGGeraghtyContractionWith.dist_lt_ciricThreeDist_of_ne`,
  `IsZAlphaGGeraghtyContraction.dist_lt_ciricThreeDist_of_ne`.
- `IsCiricAlphaGeraghtyContractionWith.tendsto_dist_iterate_succ_zero`,
  `IsCiricAlphaGeraghtyContractionWith.cauchySeq_iterate`,
  `IsCiricAlphaGeraghtyContractionWith.exists_fixedPt_and_tendsto_of_continuous`,
  `IsCiricAlphaGeraghtyContractionWith.exists_fixedPt_and_tendsto_of_subseq`,
  `IsZAlphaGGeraghtyContractionWith.exists_fixedPt_and_tendsto_of_continuous`,
  `IsZAlphaGGeraghtyContraction.exists_fixedPt_and_tendsto_of_continuous`,
  `IsZAlphaGGeraghtyContractionWith.exists_fixedPt_and_tendsto_of_subseq`,
  `IsZAlphaGGeraghtyContraction.exists_fixedPt_and_tendsto_of_subseq`.
- `HasFixedPtCommonAlphaWitness`, `commonWitnessCounterexampleMap`,
  `commonWitnessCounterexampleAlpha`,
  `commonWitnessCounterexample_all_hypotheses_and_two_fixedPts`, `HasFixedPtOrbitAlphaWitness`,
  `IsCiricAlphaGeraghtyContractionWith.fixedPt_unique_of_hasFixedPtOrbitAlphaWitness`,
  `IsCiricAlphaGeraghtyContractionWith.existsUnique_fixedPt_and_tendsto_of_continuous`,
  `IsCiricAlphaGeraghtyContractionWith.existsUnique_fixedPt_and_tendsto_of_subseq`,
  `IsZAlphaGGeraghtyContractionWith.existsUnique_fixedPt_and_tendsto_of_continuous`,
  `IsZAlphaGGeraghtyContraction.existsUnique_fixedPt_and_tendsto_of_continuous`,
  `IsZAlphaGGeraghtyContractionWith.existsUnique_fixedPt_and_tendsto_of_subseq`,
  `IsZAlphaGGeraghtyContraction.existsUnique_fixedPt_and_tendsto_of_subseq`.
- `piecewiseThirdMap`, `unitIntervalCutoffAlpha`, `not_continuous_piecewiseThirdMap`,
  `not_isGeraghtyFunction_inv_one_add`, `isGeraghtyFunctionPos_inv_one_add`,
  `isZAlphaGGeraghtyContractionWith_piecewiseThirdMap`,
  `isTriangularAlphaAdmissible_piecewiseThirdMap`, `unitIntervalCutoffAlpha_subseq_regular`,
  `hasFixedPtOrbitAlphaWitness_piecewiseThirdMap`,
  `existsUnique_fixedPt_and_tendsto_piecewiseThirdMap`, `piecewiseThirdContMap`,
  `continuous_piecewiseThirdContMap`, `dist_lt_dist_piecewiseThirdContMap_two_three`,
  `isZAlphaGGeraghtyContractionWith_piecewiseThirdContMap`,
  `isTriangularAlphaAdmissible_piecewiseThirdContMap`, `tendsto_iterate_piecewiseThirdContMap_one`,
  `isFixedPt_piecewiseThirdContMap_four_thirds`.

## Source correspondence

- Source file: `main.tex` (`arXiv:1810.10868v1`, Section 3, lines 194–511)
- Definition 3.1 and Equation `(3)` (lines 197–207): `ciricThreeDist`,
  `IsZAlphaGGeraghtyContractionWith`, `IsZAlphaGGeraghtyContraction`,
  `exists_isZAlphaGGeraghtyContractionWith_iff_pos`, `IsCiricAlphaGeraghtyContractionWith`,
  `IsZAlphaGGeraghtyContractionWith.isCiricAlphaGeraghtyContractionWith`
- Remark 3.1 (lines 208–212): `zeroBetaSimulation`, `isSimulationFunction_zeroBetaSimulation`,
  `isCGSimulationFunction_zeroBetaSimulation`, `isZAlphaGGeraghtyContractionWith_zeroBeta_add_one`,
  `zeroBeta_counterexample_add_one`,
  `IsCiricAlphaGeraghtyContractionWith.dist_lt_ciricThreeDist_of_ne`,
  `IsZAlphaGGeraghtyContractionWith.dist_lt_ciricThreeDist_of_ne`,
  `IsZAlphaGGeraghtyContraction.dist_lt_ciricThreeDist_of_ne`
- Theorem 3.1 (lines 213–343):
  `IsCiricAlphaGeraghtyContractionWith.tendsto_dist_iterate_succ_zero`,
  `IsCiricAlphaGeraghtyContractionWith.cauchySeq_iterate`,
  `IsCiricAlphaGeraghtyContractionWith.exists_fixedPt_and_tendsto_of_continuous`,
  `IsZAlphaGGeraghtyContractionWith.exists_fixedPt_and_tendsto_of_continuous`,
  `IsZAlphaGGeraghtyContraction.exists_fixedPt_and_tendsto_of_continuous`
- Theorem 3.2 (lines 344–401):
  `IsCiricAlphaGeraghtyContractionWith.exists_fixedPt_and_tendsto_of_subseq`,
  `IsZAlphaGGeraghtyContractionWith.exists_fixedPt_and_tendsto_of_subseq`,
  `IsZAlphaGGeraghtyContraction.exists_fixedPt_and_tendsto_of_subseq`
- Condition $(\mathcal{U})$ and Theorem 3.3 (lines 404–455): `HasFixedPtCommonAlphaWitness`,
  `commonWitnessCounterexampleMap`, `commonWitnessCounterexampleAlpha`,
  `commonWitnessCounterexample_all_hypotheses_and_two_fixedPts`, `HasFixedPtOrbitAlphaWitness`,
  `IsCiricAlphaGeraghtyContractionWith.fixedPt_unique_of_hasFixedPtOrbitAlphaWitness`,
  `IsCiricAlphaGeraghtyContractionWith.existsUnique_fixedPt_and_tendsto_of_continuous`,
  `IsCiricAlphaGeraghtyContractionWith.existsUnique_fixedPt_and_tendsto_of_subseq`,
  `IsZAlphaGGeraghtyContractionWith.existsUnique_fixedPt_and_tendsto_of_continuous`,
  `IsZAlphaGGeraghtyContraction.existsUnique_fixedPt_and_tendsto_of_continuous`,
  `IsZAlphaGGeraghtyContractionWith.existsUnique_fixedPt_and_tendsto_of_subseq`,
  `IsZAlphaGGeraghtyContraction.existsUnique_fixedPt_and_tendsto_of_subseq`
- Example 3.1 (lines 456–511): `piecewiseThirdMap`, `unitIntervalCutoffAlpha`,
  `not_continuous_piecewiseThirdMap`, `not_isGeraghtyFunction_inv_one_add`,
  `isGeraghtyFunctionPos_inv_one_add`, `isZAlphaGGeraghtyContractionWith_piecewiseThirdMap`,
  `isTriangularAlphaAdmissible_piecewiseThirdMap`, `unitIntervalCutoffAlpha_subseq_regular`,
  `hasFixedPtOrbitAlphaWitness_piecewiseThirdMap`,
  `existsUnique_fixedPt_and_tendsto_piecewiseThirdMap`, `piecewiseThirdContMap`,
  `continuous_piecewiseThirdContMap`, `dist_lt_dist_piecewiseThirdContMap_two_three`,
  `isZAlphaGGeraghtyContractionWith_piecewiseThirdContMap`,
  `isTriangularAlphaAdmissible_piecewiseThirdContMap`, `tendsto_iterate_piecewiseThirdContMap_one`,
  `isFixedPt_piecewiseThirdContMap_four_thirds`

## Formalization notes

In `arXiv:1810.10868v1`, Section 3 contains three statement discrepancies analyzed and resolved in
this module:

1. **Boundary $s = 0$ case in Remark 3.1 and Theorems 3.1–3.2 (`main.tex`, lines 208–226,
   344–360)**: Condition `(1)` of Definition 2.5 requires $\zeta(t, s) < \mathcal{G}(s, t)$ only
   for $t, s > 0$, while $\beta \in \mathcal{F}$ may vanish at $M(x, y) > 0$ (e.g. $\beta \equiv
   0$). When $\beta(M(x, y)) = 0$ and $\zeta(t, 0) \ge \mathcal{C}_{\mathcal{G}}$, Equation `(3)`
   holds vacuously without contractive decay; this is refuted on $X = \mathbb{R}$, $T(x) = x + 1$,
   $\alpha \equiv 1$, $\beta \equiv 0$, and `zeroBetaSimulation`
   (`zeroBeta_counterexample_add_one`), and repaired under
   $(\forall r > 0, 0 < \beta(r)) \lor (\forall t > 0, \zeta(t, 0) < c)$.
2. **Fixed-point uniqueness condition $(\mathcal{U})$ in Theorem 3.3 (`main.tex`, lines 404–408,
   431–434)**: Line 433 equates
   $M(x^*, T^{n-1} z) = \max\{d(x^*, T^{n-1} z), 0, d(T^{n-1} z, T^n z)\}$ to $d(x^*, T^{n-1} z)$,
   overlooking non-shrinking step $d(T^{n-1} z, T^n z)$ when $\alpha(T^{n-1} z, T^n z) < 1$. On
   $X = \mathbb{R} \times \mathbb{R}$ with $T(u, v) = (-u, \max(-1/20, \min(1/20, v)))$,
   $\zeta(t, s) = \frac{8}{9}s - t$, $\mathcal{G}(s, t) = s - t$, $c = 0$, and
   $\beta = \mathrm{invAddOneGeraghty}$, the 2-cycle $z_0 = (-1/10, 0)$, $z_1 = (1/10, 0)$
   satisfies all hypotheses of Theorems 3.1, 3.2, and literal $(\mathcal{U})$, while $(0, 1/20)$
   and $(0, -1/20)$ are distinct fixed points
   (`commonWitnessCounterexample_all_hypotheses_and_two_fixedPts`). Requiring direct
   $\alpha$-comparability ($1 \le \alpha(x, y) \lor 1 \le \alpha(y, x)$) or an orbit-admissible
   common witness ($1 \le \alpha(x, z) \land 1 \le \alpha(y, z) \land 1 \le \alpha(z, Tz)$,
   `HasFixedPtOrbitAlphaWitness`) repairs uniqueness.
3. **Continuity claim and $\beta(0)$ in Example 3.1 (`main.tex`, lines 460–471)**:
   $\beta(t) = \frac{1}{1+t}$ has $\beta(0) = 1 \notin [0, 1)$
   (`not_isGeraghtyFunction_inv_one_add`, `isGeraghtyFunctionPos_inv_one_add`), matching
   `invAddOneGeraghty` in $\beta(M)M$, and $Tx = \frac{1}{3}x$ on $[0, 1]$, $3x$ on $(1, \infty)$
   has a jump at $x = 1$ ($\lim_{x \to 1^+} Tx = 3 \ne \frac{1}{3}$,
   `not_continuous_piecewiseThirdMap`), so `piecewiseThirdMap` instantiates Theorem 3.2 rather than
   Theorem 3.1, while the continuous modification $Tx = 3x - \frac{8}{3}$ for $x > 1$
   (`piecewiseThirdContMap`) instantiates Theorem 3.1 as well.
-/

@[expose] public section

namespace Papers.arxiv_1810_10868

section CiricThreeDistAndContractions

open Set Filter Function

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Three-term Ćirić distance functional $M(x, y) = \max\{\max\{d(x, y), d(x, Tx)\}, d(y, Ty)\}$. -/
def ciricThreeDist (T : X → X) (x y : X) : ℝ :=
  max (max (dist x y) (dist x (T x))) (dist y (T y))

lemma ciricThreeDist_def (T : X → X) :
    ciricThreeDist T = fun x y ↦ max (max (dist x y) (dist x (T x))) (dist y (T y)) := rfl

@[simp, grind =]
lemma ciricThreeDist_apply (T : X → X) (x y : X) :
    ciricThreeDist T x y = max (max (dist x y) (dist x (T x))) (dist y (T y)) := rfl

/-- `ciricThreeDist T x y` is nonnegative. -/
theorem ciricThreeDist_nonneg (T : X → X) (x y : X) : 0 ≤ ciricThreeDist T x y :=
  dist_nonneg.trans ((le_max_left _ _).trans (le_max_left _ _))

/-- Pairwise distance bound $d(x, y) \le M(x, y)$. -/
theorem dist_le_ciricThreeDist (T : X → X) (x y : X) : dist x y ≤ ciricThreeDist T x y :=
  (le_max_left _ _).trans (le_max_left _ _)

/-- Left-displacement bound $d(x, Tx) \le M(x, y)$. -/
theorem dist_self_apply_le_ciricThreeDist (T : X → X) (x y : X) :
    dist x (T x) ≤ ciricThreeDist T x y :=
  (le_max_right _ _).trans (le_max_left _ _)

/-- Right-displacement bound $d(y, Ty) \le M(x, y)$. -/
theorem dist_apply_right_le_ciricThreeDist (T : X → X) (x y : X) :
    dist y (T y) ≤ ciricThreeDist T x y :=
  le_max_right _ _

/-- Symmetry `ciricThreeDist T x y = ciricThreeDist T y x`. -/
theorem ciricThreeDist_comm (T : X → X) (x y : X) :
    ciricThreeDist T x y = ciricThreeDist T y x := by
  refine le_antisymm ?_ ?_ <;>
    refine max_le (max_le ?_ (dist_apply_right_le_ciricThreeDist T _ _))
      (dist_self_apply_le_ciricThreeDist T _ _) <;>
    (rw [dist_comm]; exact dist_le_ciricThreeDist T _ _)

/-- Diagonal identity `ciricThreeDist T x x = dist x (T x)`. -/
theorem ciricThreeDist_self (T : X → X) (x : X) : ciricThreeDist T x x = dist x (T x) := by
  simp [dist_nonneg]

/-- At fixed points $x, y$ of $T$, `ciricThreeDist T x y` equals $d(x, y)$. -/
theorem ciricThreeDist_eq_dist_of_isFixedPt {T : X → X} {x y : X} (hx : IsFixedPt T x)
    (hy : IsFixedPt T y) : ciricThreeDist T x y = dist x y := by
  simp [hx.eq, hy.eq, dist_nonneg]

/-- Triangle-inequality bound $d(Tx, Ty) \le 3 \, M(x, y)$. -/
theorem dist_apply_le_three_mul_ciricThreeDist (T : X → X) (x y : X) :
    dist (T x) (T y) ≤ 3 * ciricThreeDist T x y := by
  have htri := dist_triangle4 (T x) x y (T y)
  rw [dist_comm (T x) x] at htri
  linarith [dist_self_apply_le_ciricThreeDist T x y, dist_le_ciricThreeDist T x y,
    dist_apply_right_le_ciricThreeDist T x y]

/-- Positivity of `ciricThreeDist T x y` whenever $d(Tx, Ty) > 0$. -/
theorem ciricThreeDist_pos_of_dist_apply_pos {T : X → X} {x y : X} (hpos : 0 < dist (T x) (T y)) :
    0 < ciricThreeDist T x y := by
  linarith [dist_apply_le_three_mul_ciricThreeDist T x y]

end PseudoMetric

/-- On a metric space, `ciricThreeDist T x y` is strictly positive whenever $x \ne y$. -/
theorem ciricThreeDist_pos_of_ne {X : Type*} [MetricSpace X] (T : X → X) {x y : X} (hxy : x ≠ y) :
    0 < ciricThreeDist T x y :=
  (dist_pos.mpr hxy).trans_le (dist_le_ciricThreeDist T x y)

section ContractionDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- A self-map $T : X \to X$ is a *$\mathcal{Z}_{(\alpha, \mathcal{G})}$-Geraghty contraction with
auxiliary function $\beta$* at threshold $c$ with respect to $\zeta$ and $\alpha$ if
$\beta \in \mathcal{F}$ and
$c \le \zeta(\alpha(x, y) \, d(Tx, Ty), \beta(M(x, y)) \, M(x, y))$ for all $x, y \in X$. -/
def IsZAlphaGGeraghtyContractionWith (c : ℝ) (ζ : ℝ → ℝ → ℝ) (α : X → X → ℝ) (β : ℝ → ℝ)
    (T : X → X) : Prop :=
  IsGeraghtyFunction β ∧
    ∀ x y : X, c ≤ ζ (α x y * dist (T x) (T y)) (β (ciricThreeDist T x y) * ciricThreeDist T x y)

lemma isZAlphaGGeraghtyContractionWith_def (c : ℝ) (ζ : ℝ → ℝ → ℝ) (α : X → X → ℝ) (β : ℝ → ℝ)
    (T : X → X) :
    IsZAlphaGGeraghtyContractionWith c ζ α β T =
      (IsGeraghtyFunction β ∧ ∀ x y : X,
        c ≤ ζ (α x y * dist (T x) (T y)) (β (ciricThreeDist T x y) * ciricThreeDist T x y)) :=
  rfl

@[grind =]
lemma isZAlphaGGeraghtyContractionWith_iff {c : ℝ} {ζ : ℝ → ℝ → ℝ} {α : X → X → ℝ} {β : ℝ → ℝ}
    {T : X → X} :
    IsZAlphaGGeraghtyContractionWith c ζ α β T ↔
      IsGeraghtyFunction β ∧ ∀ x y : X,
        c ≤ ζ (α x y * dist (T x) (T y)) (β (ciricThreeDist T x y) * ciricThreeDist T x y) :=
  Iff.rfl

/-- Existentially quantified *$\mathcal{Z}_{(\alpha, \mathcal{G})}$-Geraghty contraction* at
threshold $c$ with respect to $\zeta$ and $\alpha$. -/
def IsZAlphaGGeraghtyContraction (c : ℝ) (ζ : ℝ → ℝ → ℝ) (α : X → X → ℝ) (T : X → X) : Prop :=
  ∃ β : ℝ → ℝ, IsZAlphaGGeraghtyContractionWith c ζ α β T

lemma isZAlphaGGeraghtyContraction_def (c : ℝ) (ζ : ℝ → ℝ → ℝ) (α : X → X → ℝ) (T : X → X) :
    IsZAlphaGGeraghtyContraction c ζ α T =
      ∃ β : ℝ → ℝ, IsZAlphaGGeraghtyContractionWith c ζ α β T := rfl

@[grind =]
lemma isZAlphaGGeraghtyContraction_iff {c : ℝ} {ζ : ℝ → ℝ → ℝ} {α : X → X → ℝ} {T : X → X} :
    IsZAlphaGGeraghtyContraction c ζ α T ↔
      ∃ β : ℝ → ℝ, IsZAlphaGGeraghtyContractionWith c ζ α β T := Iff.rfl

/-- Every `IsZAlphaGGeraghtyContractionWith c ζ α β T` witness certifies
`IsZAlphaGGeraghtyContraction c ζ α T`. -/
theorem IsZAlphaGGeraghtyContractionWith.isZAlphaGGeraghtyContraction {c : ℝ} {ζ : ℝ → ℝ → ℝ}
    {α : X → X → ℝ} {β : ℝ → ℝ} {T : X → X} (hT : IsZAlphaGGeraghtyContractionWith c ζ α β T) :
    IsZAlphaGGeraghtyContraction c ζ α T :=
  ⟨β, hT⟩

/-- Equivalence between `IsGeraghtyFunction` and `IsGeraghtyFunctionPos` witnesses in
`IsZAlphaGGeraghtyContractionWith`, obtained by clamping $\beta$ to $0$ on $(-\infty, 0]$. -/
theorem exists_isZAlphaGGeraghtyContractionWith_iff_pos {c : ℝ} {ζ : ℝ → ℝ → ℝ} {α : X → X → ℝ}
    {T : X → X} :
    (∃ β : ℝ → ℝ, IsZAlphaGGeraghtyContractionWith c ζ α β T) ↔
      ∃ β : ℝ → ℝ, IsGeraghtyFunctionPos β ∧ ∀ x y : X,
        c ≤ ζ (α x y * dist (T x) (T y)) (β (ciricThreeDist T x y) * ciricThreeDist T x y) := by
  refine ⟨fun ⟨β, hβ, h⟩ ↦ ⟨β, hβ.isGeraghtyFunctionPos, h⟩, fun ⟨β, hβ, h⟩ ↦ ?_⟩
  let β' : ℝ → ℝ := fun t ↦ if 0 < t then β t else 0
  have hβ' : IsGeraghtyFunction β' := isGeraghtyFunction_iff_pos_and_zero.mpr
    ⟨hβ.congr fun t ht ↦ by simp [β', mem_Ioi.mp ht], by simp [β'], by simp [β']⟩
  have hmul : ∀ r ≥ 0, β' r * r = β r * r := fun r hr ↦ by
    rcases eq_or_lt_of_le hr with rfl | hpos <;> simp [β', *]
  exact ⟨β', hβ', fun x y ↦ (hmul _ (ciricThreeDist_nonneg T x y)).symm ▸ h x y⟩

/-- Reusable core Ćirić–$\alpha$–Geraghty contraction predicate: $\beta \in \mathcal{F}$ and
$\alpha(x, y) \, d(Tx, Ty) < \beta(M(x, y)) \, M(x, y)$ whenever $1 \le \alpha(x, y)$ and
$0 < d(Tx, Ty)$. -/
def IsCiricAlphaGeraghtyContractionWith (α : X → X → ℝ) (β : ℝ → ℝ) (T : X → X) : Prop :=
  IsGeraghtyFunction β ∧ ∀ x y : X, 1 ≤ α x y → 0 < dist (T x) (T y) →
    α x y * dist (T x) (T y) < β (ciricThreeDist T x y) * ciricThreeDist T x y

lemma isCiricAlphaGeraghtyContractionWith_def (α : X → X → ℝ) (β : ℝ → ℝ) (T : X → X) :
    IsCiricAlphaGeraghtyContractionWith α β T =
      (IsGeraghtyFunction β ∧ ∀ x y : X, 1 ≤ α x y → 0 < dist (T x) (T y) →
        α x y * dist (T x) (T y) < β (ciricThreeDist T x y) * ciricThreeDist T x y) := rfl

@[grind =]
lemma isCiricAlphaGeraghtyContractionWith_iff {α : X → X → ℝ} {β : ℝ → ℝ} {T : X → X} :
    IsCiricAlphaGeraghtyContractionWith α β T ↔
      IsGeraghtyFunction β ∧ ∀ x y : X, 1 ≤ α x y → 0 < dist (T x) (T y) →
        α x y * dist (T x) (T y) < β (ciricThreeDist T x y) * ciricThreeDist T x y := Iff.rfl

/-- Bridge from `IsZAlphaGGeraghtyContractionWith` under a $\mathcal{C}_{\mathcal{G}}$-simulation
function and $(\forall r > 0, 0 < \beta(r)) \lor (\forall t > 0, \zeta(t, 0) < c)$ to
`IsCiricAlphaGeraghtyContractionWith`. -/
theorem IsZAlphaGGeraghtyContractionWith.isCiricAlphaGeraghtyContractionWith {G ζ : ℝ → ℝ → ℝ}
    {c : ℝ} {α : X → X → ℝ} {β : ℝ → ℝ} {T : X → X} (hζ : IsCGSimulationFunction G c ζ)
    (hT : IsZAlphaGGeraghtyContractionWith c ζ α β T)
    (hpos : (∀ r > 0, 0 < β r) ∨ (∀ t > 0, ζ t 0 < c)) :
    IsCiricAlphaGeraghtyContractionWith α β T := by
  obtain ⟨_, hthresh, hltG, _⟩ := isCGSimulationFunction_iff.mp hζ
  obtain ⟨_, hG_imp, _⟩ := hasCClassThreshold_iff.mp hthresh
  refine ⟨hT.1, fun x y hα hd ↦ ?_⟩
  let t : ℝ := α x y * dist (T x) (T y)
  let M : ℝ := ciricThreeDist T x y
  let s : ℝ := β M * M
  have ht_pos : 0 < t := mul_pos (zero_lt_one.trans_le hα) hd
  have hM_pos : 0 < M := ciricThreeDist_pos_of_dist_apply_pos hd
  have hs_nn : 0 ≤ s := mul_nonneg ((isGeraghtyFunction_iff.mp hT.1).1 M hM_pos.le).1 hM_pos.le
  have hc_le : c ≤ ζ t s := hT.2 x y
  have hs_pos : 0 < s := (eq_or_lt_of_le hs_nn).resolve_left fun hs0 ↦
    hpos.elim (fun hβ_pos ↦ by linarith [mul_pos (hβ_pos M hM_pos) hM_pos]) fun hζ0 ↦ by
      rw [← hs0] at hc_le; linarith [hζ0 t ht_pos]
  exact hG_imp s hs_pos.le t ht_pos.le (hc_le.trans_lt (hltG t ht_pos s hs_pos))

end ContractionDefs

end CiricThreeDistAndContractions

section ZeroBetaCounterexampleAndRemark

open Set Filter Function

/-- Simulation function $\zeta(t, s) = s / 2 - t$ for $s > 0$ and $0$ for $s \le 0$, refuting
fixed-point existence at the $s = 0$ boundary when $\beta \equiv 0$. -/
noncomputable def zeroBetaSimulation (t s : ℝ) : ℝ :=
  if 0 < s then s / 2 - t else 0

lemma zeroBetaSimulation_def :
    zeroBetaSimulation = fun t s : ℝ ↦ if 0 < s then s / 2 - t else 0 := rfl

lemma zeroBetaSimulation_apply (t s : ℝ) :
    zeroBetaSimulation t s = if 0 < s then s / 2 - t else 0 := rfl

@[simp, grind =]
lemma zeroBetaSimulation_of_pos (t : ℝ) {s : ℝ} (hs : 0 < s) :
    zeroBetaSimulation t s = s / 2 - t := by simp [zeroBetaSimulation, hs]

@[simp, grind =]
lemma zeroBetaSimulation_of_nonpos (t : ℝ) {s : ℝ} (hs : s ≤ 0) :
    zeroBetaSimulation t s = 0 := by simp [zeroBetaSimulation, not_lt.mpr hs]

/-- `zeroBetaSimulation` is a Khojasteh–Shukla–Radenović simulation function. -/
theorem isSimulationFunction_zeroBetaSimulation : IsSimulationFunction zeroBetaSimulation := by
  rw [isSimulationFunction_iff]
  refine ⟨by simp, fun t _ s hs ↦ by rw [zeroBetaSimulation_of_pos t hs]; linarith,
    fun t s ht hs L hL htt hst ↦ ?_⟩
  have hlin := (isSimulationFunction_iff.mp
    (isSimulationFunction_linearSub (q := (1 / 2 : ℝ)) (by norm_num))).2.2 t s ht hs L hL htt hst
  have hseq : (fun n ↦ (zeroBetaSimulation (t n) (s n) : EReal)) =
      fun n ↦ ((1 / 2 * s n - t n : ℝ) : EReal) :=
    funext fun n ↦ by rw [zeroBetaSimulation_of_pos (t n) (hs n)]; ring_nf
  rwa [hseq]

/-- `zeroBetaSimulation` is a $\mathcal{C}_{\mathcal{G}}$-simulation function for
$\mathcal{G}(s, t) = s - t$ at threshold $0$. -/
theorem isCGSimulationFunction_zeroBetaSimulation :
    IsCGSimulationFunction (fun s t ↦ s - t) 0 zeroBetaSimulation :=
  isSimulationFunction_zeroBetaSimulation.isCGSimulationFunction_sub

/-- The constant zero map belongs to Geraghty's class $\mathcal{F}$ (`IsGeraghtyFunction`). -/
theorem isGeraghtyFunction_const_zero : IsGeraghtyFunction (fun _ ↦ 0) :=
  isGeraghtyFunction_iff.mpr ⟨fun _ _ ↦ ⟨le_rfl, zero_lt_one⟩, fun _ _ htend ↦ by
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds htend
    norm_num at h01⟩

/-- Translation $x \mapsto x + 1$ on $\mathbb{R}$ satisfies `IsZAlphaGGeraghtyContractionWith`
for `zeroBetaSimulation`, $\alpha \equiv 1$, and $\beta \equiv 0$. -/
theorem isZAlphaGGeraghtyContractionWith_zeroBeta_add_one :
    IsZAlphaGGeraghtyContractionWith 0 zeroBetaSimulation (fun _ _ : ℝ ↦ 1) (fun _ ↦ 0) (· + 1) :=
  ⟨isGeraghtyFunction_const_zero, fun _ _ ↦ by simp⟩

/-- Every self-map is triangular $\alpha$-admissible with respect to $\alpha \equiv 1$. -/
theorem isTriangularAlphaAdmissible_const_one {X : Type*} (T : X → X) :
    IsTriangularAlphaAdmissible (fun _ _ : X ↦ 1) T :=
  isTriangularAlphaAdmissible_iff.mpr ⟨isAlphaAdmissible_iff.mpr fun _ _ _ ↦ le_rfl,
    fun _ _ _ _ _ ↦ le_rfl⟩

/-- Complete $s = 0$ boundary counterexample on $\mathbb{R}$: $T(x) = x + 1$ with $\alpha \equiv 1$,
$\beta \equiv 0$, and `zeroBetaSimulation` satisfies all unguarded hypotheses while
$d(T(0), T(1)) = M(0, 1) = 1$ and $T$ has no fixed point. -/
theorem zeroBeta_counterexample_add_one :
    IsCGSimulationFunction (fun s t ↦ s - t) 0 zeroBetaSimulation ∧
      IsZAlphaGGeraghtyContractionWith 0 zeroBetaSimulation (fun _ _ : ℝ ↦ 1) (fun _ ↦ 0) (· + 1) ∧
      Continuous (· + (1 : ℝ)) ∧
      IsTriangularAlphaAdmissible (fun _ _ : ℝ ↦ 1) (· + 1) ∧
      dist ((0 : ℝ) + 1) ((1 : ℝ) + 1) = ciricThreeDist (· + (1 : ℝ)) 0 1 ∧
      ∀ x : ℝ, ¬ IsFixedPt (· + (1 : ℝ)) x :=
  ⟨isCGSimulationFunction_zeroBetaSimulation, isZAlphaGGeraghtyContractionWith_zeroBeta_add_one,
    continuous_id.add continuous_const, isTriangularAlphaAdmissible_const_one _,
    by simp only [ciricThreeDist_apply, Real.dist_eq]; norm_num,
    fun x hx ↦ by linarith [hx.eq]⟩

section StrictDominance

variable {X : Type*} [MetricSpace X] {α : X → X → ℝ} {T : X → X}

/-- Strict Ćirić dominance $d(Tx, Ty) < M(x, y)$ for `IsCiricAlphaGeraghtyContractionWith` when
$x \ne y$ and $1 \le \alpha(x, y)$. -/
theorem IsCiricAlphaGeraghtyContractionWith.dist_lt_ciricThreeDist_of_ne {β : ℝ → ℝ}
    (hT : IsCiricAlphaGeraghtyContractionWith α β T) {x y : X} (hxy : x ≠ y) (hα : 1 ≤ α x y) :
    dist (T x) (T y) < ciricThreeDist T x y := by
  have hM_pos : 0 < ciricThreeDist T x y := ciricThreeDist_pos_of_ne T hxy
  rcases eq_or_lt_of_le (dist_nonneg (x := T x) (y := T y)) with hd0 | hd_pos
  · exact hd0 ▸ hM_pos
  · have h1 : dist (T x) (T y) ≤ α x y * dist (T x) (T y) := le_mul_of_one_le_left hd_pos.le hα
    have h2 := hT.2 x y hα hd_pos
    have hβ_lt : β (ciricThreeDist T x y) < 1 := ((isGeraghtyFunction_iff.mp hT.1).1 _ hM_pos.le).2
    nlinarith

/-- Strict Ćirić dominance $d(Tx, Ty) < M(x, y)$ for `IsZAlphaGGeraghtyContractionWith` under
$(\forall r > 0, 0 < \beta(r)) \lor (\forall t > 0, \zeta(t, 0) < c)$ when $x \ne y$ and
$1 \le \alpha(x, y)$. -/
theorem IsZAlphaGGeraghtyContractionWith.dist_lt_ciricThreeDist_of_ne {G ζ : ℝ → ℝ → ℝ} {c : ℝ}
    {β : ℝ → ℝ} (hζ : IsCGSimulationFunction G c ζ)
    (hT : IsZAlphaGGeraghtyContractionWith c ζ α β T)
    (hpos : (∀ r > 0, 0 < β r) ∨ (∀ t > 0, ζ t 0 < c)) {x y : X} (hxy : x ≠ y) (hα : 1 ≤ α x y) :
    dist (T x) (T y) < ciricThreeDist T x y :=
  (hT.isCiricAlphaGeraghtyContractionWith hζ hpos).dist_lt_ciricThreeDist_of_ne hxy hα

/-- Strict Ćirić dominance $d(Tx, Ty) < M(x, y)$ for `IsZAlphaGGeraghtyContraction` when
$\zeta(t, 0) < c$ for all $t > 0$, $x \ne y$, and $1 \le \alpha(x, y)$. -/
theorem IsZAlphaGGeraghtyContraction.dist_lt_ciricThreeDist_of_ne {G ζ : ℝ → ℝ → ℝ} {c : ℝ}
    (hζ : IsCGSimulationFunction G c ζ) (hT : IsZAlphaGGeraghtyContraction c ζ α T)
    (hζ0 : ∀ t > 0, ζ t 0 < c) {x y : X} (hxy : x ≠ y) (hα : 1 ≤ α x y) :
    dist (T x) (T y) < ciricThreeDist T x y :=
  let ⟨_, hβT⟩ := hT
  hβT.dist_lt_ciricThreeDist_of_ne hζ (Or.inr hζ0) hxy hα

end StrictDominance

end ZeroBetaCounterexampleAndRemark

section MetricFixedPointTheorems

open Set Filter Function

private lemma not_tendsto_pos_of_eventually_le_geraghty_mul {β : ℝ → ℝ} (hβ : IsGeraghtyFunction β)
    {a b : ℕ → ℝ} {L : ℝ} (hL : 0 < L) (ha : Tendsto a atTop (nhds L))
    (hb : Tendsto b atTop (nhds L)) (hle : ∀ᶠ n in atTop, a n ≤ β (b n) * b n) : False := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hb.eventually (isOpen_Ioi.mem_nhds hL)).and hle)
  let b' : ℕ → ℝ := fun j ↦ b (j + N)
  let a' : ℕ → ℝ := fun j ↦ a (j + N)
  have hb'_pos : ∀ j, 0 < b' j := fun j ↦ (hN (j + N) (Nat.le_add_left N j)).1
  have ha'_tend : Tendsto a' atTop (nhds L) := (tendsto_add_atTop_iff_nat N).mpr ha
  have hb'_tend : Tendsto b' atTop (nhds L) := (tendsto_add_atTop_iff_nat N).mpr hb
  have hdiv : Tendsto (fun j ↦ a' j / b' j) atTop (nhds 1) := by
    have h := ha'_tend.div hb'_tend hL.ne'
    rwa [div_self hL.ne'] at h
  have hβpos : IsGeraghtyFunctionPos β := hβ.isGeraghtyFunctionPos
  have hβ_tend : Tendsto (fun j ↦ β (b' j)) atTop (nhds 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hdiv tendsto_const_nhds
      (fun j ↦ (div_le_iff₀ (hb'_pos j)).mpr (hN (j + N) (Nat.le_add_left N j)).2)
      (fun j ↦ (hβpos.lt_one_of_pos (hb'_pos j)).le)
  exact hL.ne' (tendsto_nhds_unique hb'_tend ((isGeraghtyFunctionPos_iff.mp hβpos).2 b' hb'_pos
    hβ_tend))

section OrbitCauchy

variable {X : Type*} [PseudoMetricSpace X] {α : X → X → ℝ} {β : ℝ → ℝ} {T : X → X}

private lemma IsCiricAlphaGeraghtyContractionWith.dist_iterate_succ_step_le
    (hT : IsCiricAlphaGeraghtyContractionWith α β T) (hα : IsAlphaAdmissible α T) {x₁ : X}
    (hx₁ : 1 ≤ α x₁ (T x₁)) (n : ℕ) :
    dist (T^[n + 1] x₁) (T^[n + 2] x₁) ≤
      β (dist (T^[n] x₁) (T^[n + 1] x₁)) * dist (T^[n] x₁) (T^[n + 1] x₁) := by
  let d₀ : ℝ := dist (T^[n] x₁) (T^[n + 1] x₁)
  let d₁ : ℝ := dist (T^[n + 1] x₁) (T^[n + 2] x₁)
  have hβ_bounds := (isGeraghtyFunction_iff.mp hT.1).1
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ d₁) with hd₁0 | hd₁_pos
  · rw [show dist (T^[n + 1] x₁) (T^[n + 2] x₁) = 0 from hd₁0.symm]
    exact mul_nonneg (hβ_bounds d₀ dist_nonneg).1 dist_nonneg
  · have hα_n : 1 ≤ α (T^[n] x₁) (T^[n + 1] x₁) := hα.one_le_iterate_succ hx₁ n
    have hd₁_eq : dist (T (T^[n] x₁)) (T (T^[n + 1] x₁)) = d₁ := by
      simp only [d₁, iterate_succ_apply']
    have hlt := hT.2 (T^[n] x₁) (T^[n + 1] x₁) hα_n (hd₁_eq ▸ hd₁_pos)
    have hM_eq : ciricThreeDist T (T^[n] x₁) (T^[n + 1] x₁) = max d₀ d₁ := by
      simp only [ciricThreeDist_apply, iterate_succ_apply', d₀, d₁, max_self]
    rw [hd₁_eq, hM_eq] at hlt
    have hmax_eq : max d₀ d₁ = d₀ := by
      by_contra hne
      have hle : d₀ ≤ d₁ := le_of_not_gt fun hgt ↦ hne (max_eq_left hgt.le)
      rw [max_eq_right hle] at hlt
      nlinarith [(hβ_bounds d₁ hd₁_pos.le).2]
    rw [hmax_eq] at hlt
    exact (le_mul_of_one_le_left hd₁_pos.le hα_n).trans hlt.le

/-- Consecutive Picard displacements $d(T^{[n]} x_1, T^{[n+1]} x_1)$ converge to $0$ under
$\alpha$-admissibility and $1 \le \alpha(x_1, Tx_1)$. -/
theorem IsCiricAlphaGeraghtyContractionWith.tendsto_dist_iterate_succ_zero
    (hT : IsCiricAlphaGeraghtyContractionWith α β T) (hα : IsAlphaAdmissible α T) {x₁ : X}
    (hx₁ : 1 ≤ α x₁ (T x₁)) :
    Tendsto (fun n ↦ dist (T^[n] x₁) (T^[n + 1] x₁)) atTop (nhds 0) := by
  let d : ℕ → ℝ := fun n ↦ dist (T^[n] x₁) (T^[n + 1] x₁)
  have hd_step : ∀ n, d (n + 1) ≤ β (d n) * d n := hT.dist_iterate_succ_step_le hα hx₁
  have hd_anti : Antitone d := antitone_nat_of_succ_le fun n ↦ by
    nlinarith [hd_step n, ((isGeraghtyFunction_iff.mp hT.1).1 (d n) dist_nonneg).2,
      (dist_nonneg : 0 ≤ d n)]
  have hbdd : BddBelow (range d) := ⟨0, by rintro _ ⟨n, rfl⟩; exact dist_nonneg⟩
  let r : ℝ := ⨅ n, d n
  have htend : Tendsto d atTop (nhds r) := tendsto_atTop_ciInf hd_anti hbdd
  have hr_nn : 0 ≤ r := le_ciInf fun _ ↦ dist_nonneg
  rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
  · rwa [← hr0] at htend
  · exact False.elim (not_tendsto_pos_of_eventually_le_geraghty_mul hT.1 hr_pos tendsto_const_nhds
      htend (Eventually.of_forall fun n ↦ (ciInf_le hbdd (n + 1)).trans (hd_step n)))

/-- Every Picard orbit of a triangular $\alpha$-admissible `IsCiricAlphaGeraghtyContractionWith`
map from $x_1$ with $1 \le \alpha(x_1, Tx_1)$ is Cauchy. -/
theorem IsCiricAlphaGeraghtyContractionWith.cauchySeq_iterate
    (hT : IsCiricAlphaGeraghtyContractionWith α β T) (htri : IsTriangularAlphaAdmissible α T)
    {x₁ : X} (hx₁ : 1 ≤ α x₁ (T x₁)) : CauchySeq (fun n ↦ T^[n] x₁) := by
  let u : ℕ → X := fun n ↦ T^[n] x₁
  have hstep := hT.tendsto_dist_iterate_succ_zero htri.1 hx₁
  by_contra hnot
  obtain ⟨ε, hε, m, n, hord, ht1, _, _, _, ht5⟩ :=
    exists_subseq_five_dist_tendsto_nhdsWithin_Ioi_of_not_cauchySeq hstep hnot
  have ht1_nhds := tendsto_nhds_of_tendsto_nhdsWithin ht1
  have ht5_nhds := tendsto_nhds_of_tendsto_nhdsWithin ht5
  have hm_top : Tendsto m atTop atTop := tendsto_atTop_mono (fun k ↦ (hord k).1.le) tendsto_id
  have hn_top : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun k ↦ ((hord k).1.trans (hord k).2).le) tendsto_id
  let M_seq : ℕ → ℝ := fun k ↦ ciricThreeDist T (u (m k)) (u (n k))
  have hM_tend : Tendsto M_seq atTop (nhds ε) := by
    have h := (ht1_nhds.max (hstep.comp hm_top)).max (hstep.comp hn_top)
    rw [show max (max ε 0) 0 = ε by simp [hε.le]] at h
    exact h.congr fun k ↦ by
      dsimp only [Function.comp_def, M_seq, u]
      rw [ciricThreeDist_apply, iterate_succ_apply', iterate_succ_apply']
  have hle : ∀ᶠ k in atTop, dist (u (m k + 1)) (u (n k + 1)) ≤ β (M_seq k) * M_seq k :=
    (eventually_mem_of_tendsto_nhdsWithin ht5).mono fun k hk ↦ by
      have hd_pos : 0 < dist (T (u (m k))) (T (u (n k))) := by
        simpa only [u, iterate_succ_apply'] using hε.trans (mem_Ioi.mp hk)
      have hα_k : 1 ≤ α (u (m k)) (u (n k)) := htri.one_le_iterate_of_lt hx₁ (hord k).2
      simpa only [u, iterate_succ_apply', M_seq] using
        (le_mul_of_one_le_left hd_pos.le hα_k).trans (hT.2 (u (m k)) (u (n k)) hα_k hd_pos).le
  exact not_tendsto_pos_of_eventually_le_geraghty_mul hT.1 hε ht5_nhds hM_tend hle

end OrbitCauchy

section ExistenceTheorems

variable {X : Type*} [MetricSpace X] [CompleteSpace X] {α : X → X → ℝ} {T : X → X}

/-- Fixed-point existence and Picard convergence for a continuous, triangular $\alpha$-admissible
`IsCiricAlphaGeraghtyContractionWith` map on a complete metric space. -/
theorem IsCiricAlphaGeraghtyContractionWith.exists_fixedPt_and_tendsto_of_continuous {β : ℝ → ℝ}
    (hT : IsCiricAlphaGeraghtyContractionWith α β T) (hcont : Continuous T)
    (htri : IsTriangularAlphaAdmissible α T) {x₁ : X} (hx₁ : 1 ≤ α x₁ (T x₁)) :
    ∃ x : X, IsFixedPt T x ∧ Tendsto (fun n ↦ T^[n] x₁) atTop (nhds x) := by
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (hT.cauchySeq_iterate htri hx₁)
  have hc : Tendsto (fun n ↦ T (T^[n] x₁)) atTop (nhds (T x)) := (hcont.tendsto x).comp hx
  have hc' : Tendsto (fun n ↦ T^[n + 1] x₁) atTop (nhds (T x)) := by
    simpa only [iterate_succ_apply'] using hc
  exact ⟨x, tendsto_nhds_unique hc' ((tendsto_add_atTop_iff_nat 1).mpr hx), hx⟩

/-- Fixed-point existence and Picard convergence for a triangular $\alpha$-admissible
`IsCiricAlphaGeraghtyContractionWith` map under sequential $\alpha$-regularity. -/
theorem IsCiricAlphaGeraghtyContractionWith.exists_fixedPt_and_tendsto_of_subseq {β : ℝ → ℝ}
    (hT : IsCiricAlphaGeraghtyContractionWith α β T) (htri : IsTriangularAlphaAdmissible α T)
    {x₁ : X} (hx₁ : 1 ≤ α x₁ (T x₁))
    (hsubseq : ∀ (u : ℕ → X) (x : X), (∀ n, 1 ≤ α (u n) (u (n + 1))) →
      Tendsto u atTop (nhds x) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, 1 ≤ α (u (φ k)) x) :
    ∃ x : X, IsFixedPt T x ∧ Tendsto (fun n ↦ T^[n] x₁) atTop (nhds x) := by
  let u : ℕ → X := fun n ↦ T^[n] x₁
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (hT.cauchySeq_iterate htri hx₁)
  obtain ⟨φ, hφ_mono, hφ_α⟩ := hsubseq u x (htri.one_le_iterate_succ hx₁) hx
  refine ⟨x, ?_, hx⟩
  rw [IsFixedPt, ← dist_eq_zero, dist_comm]
  by_contra hne
  have hd_pos : 0 < dist x (T x) := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
  have hu_φ : Tendsto (fun k ↦ u (φ k)) atTop (nhds x) := hx.comp hφ_mono.tendsto_atTop
  have hu_φ_succ : Tendsto (fun k ↦ u (φ k + 1)) atTop (nhds x) :=
    ((tendsto_add_atTop_iff_nat 1).mpr hx).comp hφ_mono.tendsto_atTop
  have hstep_φ := (hT.tendsto_dist_iterate_succ_zero htri.1 hx₁).comp hφ_mono.tendsto_atTop
  have ha_tend : Tendsto (fun k ↦ dist (u (φ k + 1)) (T x)) atTop (nhds (dist x (T x))) :=
    hu_φ_succ.dist tendsto_const_nhds
  let M_seq : ℕ → ℝ := fun k ↦ ciricThreeDist T (u (φ k)) x
  have hM_tend : Tendsto M_seq atTop (nhds (dist x (T x))) := by
    have h0 : Tendsto (fun k ↦ dist (u (φ k)) x) atTop (nhds 0) := by
      simpa using hu_φ.dist (tendsto_const_nhds (x := x))
    have h := (h0.max hstep_φ).max (tendsto_const_nhds (x := dist x (T x)))
    rw [show max (max 0 0) (dist x (T x)) = dist x (T x) by simp [dist_nonneg]] at h
    exact h.congr fun k ↦ by
      dsimp only [Function.comp_def, M_seq, u]
      rw [ciricThreeDist_apply, iterate_succ_apply']
  have hle : ∀ᶠ k in atTop, dist (u (φ k + 1)) (T x) ≤ β (M_seq k) * M_seq k :=
    (ha_tend.eventually (isOpen_Ioi.mem_nhds hd_pos)).mono fun k hk ↦ by
      have hk' : 0 < dist (T (u (φ k))) (T x) := by
        simpa only [u, iterate_succ_apply'] using mem_Ioi.mp hk
      simpa only [u, iterate_succ_apply', M_seq] using
        (le_mul_of_one_le_left hk'.le (hφ_α k)).trans (hT.2 (u (φ k)) x (hφ_α k) hk').le
  exact not_tendsto_pos_of_eventually_le_geraghty_mul hT.1 hd_pos ha_tend hM_tend hle

/-- Fixed-point existence and Picard convergence for a continuous, triangular $\alpha$-admissible
`IsZAlphaGGeraghtyContractionWith` map on a complete metric space. -/
theorem IsZAlphaGGeraghtyContractionWith.exists_fixedPt_and_tendsto_of_continuous
    {G ζ : ℝ → ℝ → ℝ} {c : ℝ} {β : ℝ → ℝ} (hζ : IsCGSimulationFunction G c ζ)
    (hT : IsZAlphaGGeraghtyContractionWith c ζ α β T)
    (hpos : (∀ r > 0, 0 < β r) ∨ (∀ t > 0, ζ t 0 < c)) (hcont : Continuous T)
    (htri : IsTriangularAlphaAdmissible α T) {x₁ : X} (hx₁ : 1 ≤ α x₁ (T x₁)) :
    ∃ x : X, IsFixedPt T x ∧ Tendsto (fun n ↦ T^[n] x₁) atTop (nhds x) :=
  (hT.isCiricAlphaGeraghtyContractionWith hζ hpos).exists_fixedPt_and_tendsto_of_continuous
    hcont htri hx₁

/-- Fixed-point existence and Picard convergence for a continuous, triangular $\alpha$-admissible
`IsZAlphaGGeraghtyContraction` map when $\zeta(t, 0) < c$ for all $t > 0$. -/
theorem IsZAlphaGGeraghtyContraction.exists_fixedPt_and_tendsto_of_continuous {G ζ : ℝ → ℝ → ℝ}
    {c : ℝ} (hζ : IsCGSimulationFunction G c ζ) (hT : IsZAlphaGGeraghtyContraction c ζ α T)
    (hζ0 : ∀ t > 0, ζ t 0 < c) (hcont : Continuous T) (htri : IsTriangularAlphaAdmissible α T)
    {x₁ : X} (hx₁ : 1 ≤ α x₁ (T x₁)) :
    ∃ x : X, IsFixedPt T x ∧ Tendsto (fun n ↦ T^[n] x₁) atTop (nhds x) :=
  let ⟨_, hβT⟩ := hT
  hβT.exists_fixedPt_and_tendsto_of_continuous hζ (Or.inr hζ0) hcont htri hx₁

/-- Fixed-point existence and Picard convergence for a triangular $\alpha$-admissible
`IsZAlphaGGeraghtyContractionWith` map under sequential $\alpha$-regularity. -/
theorem IsZAlphaGGeraghtyContractionWith.exists_fixedPt_and_tendsto_of_subseq {G ζ : ℝ → ℝ → ℝ}
    {c : ℝ} {β : ℝ → ℝ} (hζ : IsCGSimulationFunction G c ζ)
    (hT : IsZAlphaGGeraghtyContractionWith c ζ α β T)
    (hpos : (∀ r > 0, 0 < β r) ∨ (∀ t > 0, ζ t 0 < c)) (htri : IsTriangularAlphaAdmissible α T)
    {x₁ : X} (hx₁ : 1 ≤ α x₁ (T x₁))
    (hsubseq : ∀ (u : ℕ → X) (x : X), (∀ n, 1 ≤ α (u n) (u (n + 1))) →
      Tendsto u atTop (nhds x) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, 1 ≤ α (u (φ k)) x) :
    ∃ x : X, IsFixedPt T x ∧ Tendsto (fun n ↦ T^[n] x₁) atTop (nhds x) :=
  (hT.isCiricAlphaGeraghtyContractionWith hζ hpos).exists_fixedPt_and_tendsto_of_subseq
    htri hx₁ hsubseq

/-- Fixed-point existence and Picard convergence for a triangular $\alpha$-admissible
`IsZAlphaGGeraghtyContraction` map under sequential $\alpha$-regularity when $\zeta(t, 0) < c$ for
all $t > 0$. -/
theorem IsZAlphaGGeraghtyContraction.exists_fixedPt_and_tendsto_of_subseq {G ζ : ℝ → ℝ → ℝ}
    {c : ℝ} (hζ : IsCGSimulationFunction G c ζ) (hT : IsZAlphaGGeraghtyContraction c ζ α T)
    (hζ0 : ∀ t > 0, ζ t 0 < c) (htri : IsTriangularAlphaAdmissible α T) {x₁ : X}
    (hx₁ : 1 ≤ α x₁ (T x₁))
    (hsubseq : ∀ (u : ℕ → X) (x : X), (∀ n, 1 ≤ α (u n) (u (n + 1))) →
      Tendsto u atTop (nhds x) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, 1 ≤ α (u (φ k)) x) :
    ∃ x : X, IsFixedPt T x ∧ Tendsto (fun n ↦ T^[n] x₁) atTop (nhds x) :=
  let ⟨_, hβT⟩ := hT
  hβT.exists_fixedPt_and_tendsto_of_subseq hζ (Or.inr hζ0) htri hx₁ hsubseq

end ExistenceTheorems

end MetricFixedPointTheorems

section UniquenessAndCounterexample

open Set Filter Function

/-- Common $\alpha$-witness condition for fixed points: for all fixed points $x, y$ of $T$, there
exists $z \in X$ with $1 \le \alpha(x, z)$ and $1 \le \alpha(y, z)$. -/
def HasFixedPtCommonAlphaWitness {X : Type*} (α : X → X → ℝ) (T : X → X) : Prop :=
  ∀ x y : X, IsFixedPt T x → IsFixedPt T y → ∃ z : X, 1 ≤ α x z ∧ 1 ≤ α y z

lemma hasFixedPtCommonAlphaWitness_def {X : Type*} (α : X → X → ℝ) (T : X → X) :
    HasFixedPtCommonAlphaWitness α T =
      ∀ x y : X, IsFixedPt T x → IsFixedPt T y → ∃ z : X, 1 ≤ α x z ∧ 1 ≤ α y z := rfl

@[grind =]
lemma hasFixedPtCommonAlphaWitness_iff {X : Type*} {α : X → X → ℝ} {T : X → X} :
    HasFixedPtCommonAlphaWitness α T ↔
      ∀ x y : X, IsFixedPt T x → IsFixedPt T y → ∃ z : X, 1 ≤ α x z ∧ 1 ≤ α y z := Iff.rfl

/-- Planar map $T(u, v) = (-u, \max(-1/20, \min(1/20, v)))$ whose 2-cycle
$((-1/10, 0), (1/10, 0))$ separates `HasFixedPtCommonAlphaWitness` from uniqueness. -/
noncomputable def commonWitnessCounterexampleMap (p : ℝ × ℝ) : ℝ × ℝ :=
  (-p.1, max (-(1 / 20)) (min (1 / 20) p.2))

lemma commonWitnessCounterexampleMap_def :
    commonWitnessCounterexampleMap =
      fun p : ℝ × ℝ ↦ (-p.1, max (-(1 / 20)) (min (1 / 20) p.2)) := rfl

@[simp, grind =]
lemma commonWitnessCounterexampleMap_apply (p : ℝ × ℝ) :
    commonWitnessCounterexampleMap p = (-p.1, max (-(1 / 20)) (min (1 / 20) p.2)) := rfl

/-- Admissibility weight on $\mathbb{R} \times \mathbb{R}$ equal to $1$ on $((0, 0), (0, 0))$ and
on $(\{0\} \times [-1/20, 1/20]) \times \{(-1/10, 0), (1/10, 0)\}$, and $0$ otherwise. -/
noncomputable def commonWitnessCounterexampleAlpha (p q : ℝ × ℝ) : ℝ :=
  if (p = (0, 0) ∧ q = (0, 0)) ∨
      (p.1 = 0 ∧ |p.2| ≤ 1 / 20 ∧ (q = (-(1 / 10), 0) ∨ q = (1 / 10, 0))) then 1
  else 0

lemma commonWitnessCounterexampleAlpha_def :
    commonWitnessCounterexampleAlpha = fun p q : ℝ × ℝ ↦
      if (p = (0, 0) ∧ q = (0, 0)) ∨
          (p.1 = 0 ∧ |p.2| ≤ 1 / 20 ∧ (q = (-(1 / 10), 0) ∨ q = (1 / 10, 0))) then 1
      else 0 := rfl

lemma commonWitnessCounterexampleAlpha_apply (p q : ℝ × ℝ) :
    commonWitnessCounterexampleAlpha p q =
      if (p = (0, 0) ∧ q = (0, 0)) ∨
          (p.1 = 0 ∧ |p.2| ≤ 1 / 20 ∧ (q = (-(1 / 10), 0) ∨ q = (1 / 10, 0))) then 1
      else 0 := rfl

private lemma commonWitnessCounterexampleAlpha_one_le_iff {p q : ℝ × ℝ} :
    1 ≤ commonWitnessCounterexampleAlpha p q ↔
      (p = (0, 0) ∧ q = (0, 0)) ∨
        (p.1 = 0 ∧ |p.2| ≤ 1 / 20 ∧ (q = (-(1 / 10), 0) ∨ q = (1 / 10, 0))) := by
  rw [commonWitnessCounterexampleAlpha_apply]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ le_rfl⟩
  · exact ⟨fun h1 ↦ False.elim (by norm_num at h1), fun h' ↦ False.elim (h h')⟩

private lemma isFixedPt_commonWitnessCounterexampleMap_iff {p : ℝ × ℝ} :
    IsFixedPt commonWitnessCounterexampleMap p ↔ p.1 = 0 ∧ |p.2| ≤ 1 / 20 := by
  rw [IsFixedPt, commonWitnessCounterexampleMap_apply, Prod.ext_iff, abs_le]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2 ▸ le_max_left _ _, ?_⟩, fun ⟨hp1, hlo, hhi⟩ ↦
    ⟨by linarith, by rw [min_eq_right hhi, max_eq_right hlo]⟩⟩
  linarith [max_le (by norm_num : -(1 / 20 : ℝ) ≤ 1 / 20) (min_le_left (1 / 20) p.2)]

/-- `commonWitnessCounterexampleMap` and `commonWitnessCounterexampleAlpha` satisfy all continuous,
sequential, contractive, admissibility, and `HasFixedPtCommonAlphaWitness` hypotheses on
$\mathbb{R} \times \mathbb{R}$ while admitting two distinct fixed points $(0, 1/20)$ and
$(0, -1/20)$. -/
theorem commonWitnessCounterexample_all_hypotheses_and_two_fixedPts :
    IsCGSimulationFunction (fun s t ↦ s - t) 0 (fun t s ↦ 8 / 9 * s - t) ∧
      (∀ p q : ℝ × ℝ, 0 ≤ commonWitnessCounterexampleAlpha p q) ∧
      (∀ r > 0, 0 < invAddOneGeraghty r) ∧
      (∀ t > 0, (8 / 9 : ℝ) * 0 - t < 0) ∧
      IsZAlphaGGeraghtyContractionWith 0 (fun t s ↦ 8 / 9 * s - t) commonWitnessCounterexampleAlpha
        invAddOneGeraghty commonWitnessCounterexampleMap ∧
      Continuous commonWitnessCounterexampleMap ∧
      IsTriangularAlphaAdmissible commonWitnessCounterexampleAlpha
        commonWitnessCounterexampleMap ∧
      1 ≤ commonWitnessCounterexampleAlpha (0, 0) (commonWitnessCounterexampleMap (0, 0)) ∧
      (∀ (u : ℕ → ℝ × ℝ) (x : ℝ × ℝ),
        (∀ n, 1 ≤ commonWitnessCounterexampleAlpha (u n) (u (n + 1))) →
        Tendsto u atTop (nhds x) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, 1 ≤ commonWitnessCounterexampleAlpha (u (φ k)) x) ∧
      HasFixedPtCommonAlphaWitness commonWitnessCounterexampleAlpha
        commonWitnessCounterexampleMap ∧
      IsFixedPt commonWitnessCounterexampleMap (0, 1 / 20) ∧
      IsFixedPt commonWitnessCounterexampleMap (0, -(1 / 20)) ∧
      ((0, (1 / 20 : ℝ)) : ℝ × ℝ) ≠ (0, -(1 / 20)) := by
  refine ⟨isCGSimulationFunction_linearSub (by norm_num),
    fun p q ↦ by rw [commonWitnessCounterexampleAlpha_apply]; split_ifs <;> norm_num,
    fun r hr ↦ by rw [invAddOneGeraghty_of_pos hr]; positivity,
    fun t ht ↦ by linarith,
    ⟨isGeraghtyFunction_invAddOneGeraghty, fun p q ↦ ?_⟩,
    continuous_fst.neg.prodMk (continuous_const.max (continuous_const.min continuous_snd)),
    ?_, ?_, ?_, ?_,
    isFixedPt_commonWitnessCounterexampleMap_iff.mpr ⟨rfl, by norm_num⟩,
    isFixedPt_commonWitnessCounterexampleMap_iff.mpr ⟨rfl, by norm_num⟩,
    fun h ↦ by have h2 := congrArg Prod.snd h; norm_num at h2⟩
  · let M : ℝ := ciricThreeDist commonWitnessCounterexampleMap p q
    have hM_nn : 0 ≤ M := ciricThreeDist_nonneg commonWitnessCounterexampleMap p q
    have hβ_nn : 0 ≤ invAddOneGeraghty M :=
      ((isGeraghtyFunction_iff.mp isGeraghtyFunction_invAddOneGeraghty).1 M hM_nn).1
    rw [commonWitnessCounterexampleAlpha_apply]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩ | ⟨hp1, hp2, hq⟩
      · dsimp only; rw [dist_self, mul_zero, sub_zero]
        exact mul_nonneg (by norm_num) (mul_nonneg hβ_nn hM_nn)
      · have hTp : commonWitnessCounterexampleMap p = p :=
          isFixedPt_commonWitnessCounterexampleMap_iff.mpr ⟨hp1, hp2⟩
        have hd_le :
            dist (commonWitnessCounterexampleMap p) (commonWitnessCounterexampleMap q) ≤
              1 / 10 := by
          rw [hTp, Prod.dist_eq]
          rcases hq with rfl | rfl <;>
            · simp only [commonWitnessCounterexampleMap_apply, Real.dist_eq, hp1]
              refine max_le (by norm_num) ?_
              rw [show max (-(1 / 20) : ℝ) (min (1 / 20) 0) = 0 by norm_num, sub_zero]; linarith
        have hM_ge : 1 / 5 ≤ M := by
          refine le_trans ?_
            (dist_apply_right_le_ciricThreeDist commonWitnessCounterexampleMap p q)
          rcases hq with rfl | rfl <;>
            · simp only [commonWitnessCounterexampleMap_apply, Prod.dist_eq, Real.dist_eq]
              norm_num
        have hM_pos : 0 < M := by linarith
        dsimp only; rw [invAddOneGeraghty_of_pos hM_pos, one_mul]
        have hfrac : (1 / 6 : ℝ) ≤ 1 / (M + 1) * M := by
          rw [one_div_mul_eq_div, div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
        linarith
    · dsimp only; rw [zero_mul, sub_zero]
      exact mul_nonneg (by norm_num) (mul_nonneg hβ_nn hM_nn)
  · rw [isTriangularAlphaAdmissible_iff, isAlphaAdmissible_iff]
    refine ⟨fun p q hpq ↦ ?_, fun p r q hpr hrq ↦ ?_⟩
    · rw [commonWitnessCounterexampleAlpha_one_le_iff] at hpq ⊢
      rcases hpq with ⟨rfl, rfl⟩ | ⟨hp1, hp2, hq⟩
      · exact Or.inl ⟨by ext <;> norm_num, by ext <;> norm_num⟩
      · right
        rw [isFixedPt_commonWitnessCounterexampleMap_iff.mpr ⟨hp1, hp2⟩]
        refine ⟨hp1, hp2, ?_⟩
        rcases hq with rfl | rfl
        · right; ext <;> norm_num
        · left; ext <;> norm_num
    · rw [commonWitnessCounterexampleAlpha_one_le_iff] at hpr hrq ⊢
      have hr1 : r.1 = 0 := hrq.elim (fun h ↦ congrArg Prod.fst h.1) fun h ↦ h.1
      rcases hpr with ⟨rfl, rfl⟩ | ⟨_, _, hrz⟩
      · exact hrq
      · exfalso; rcases hrz with rfl | rfl <;> norm_num at hr1
  · exact commonWitnessCounterexampleAlpha_one_le_iff.mpr (Or.inl ⟨rfl, by ext <;> norm_num⟩)
  · intro u x hu hx
    have hu0 : ∀ n, u n = (0, 0) := fun n ↦ by
      have h1 := commonWitnessCounterexampleAlpha_one_le_iff.mp (hu n)
      have h2 := commonWitnessCounterexampleAlpha_one_le_iff.mp (hu (n + 1))
      have hn1 : (u (n + 1)).1 = 0 := h2.elim (fun h ↦ congrArg Prod.fst h.1) fun h ↦ h.1
      refine h1.elim (fun h ↦ h.1) fun ⟨_, _, hz⟩ ↦ False.elim ?_
      rcases hz with hz | hz <;> (rw [hz] at hn1; norm_num at hn1)
    have hconst : Tendsto u atTop (nhds (0, 0)) := by
      simpa only [funext hu0] using (tendsto_const_nhds (x := ((0 : ℝ), (0 : ℝ))))
    have hx0 : x = (0, 0) := tendsto_nhds_unique hx hconst
    exact ⟨id, strictMono_id, fun k ↦ by
      rw [id_eq, hu0 k, hx0, commonWitnessCounterexampleAlpha_one_le_iff]; exact Or.inl ⟨rfl, rfl⟩⟩
  · intro x y hx hy
    obtain ⟨hx1, hx2⟩ := isFixedPt_commonWitnessCounterexampleMap_iff.mp hx
    obtain ⟨hy1, hy2⟩ := isFixedPt_commonWitnessCounterexampleMap_iff.mp hy
    exact ⟨(-(1 / 10), 0),
      commonWitnessCounterexampleAlpha_one_le_iff.mpr (Or.inr ⟨hx1, hx2, Or.inl rfl⟩),
      commonWitnessCounterexampleAlpha_one_le_iff.mpr (Or.inr ⟨hy1, hy2, Or.inl rfl⟩)⟩

/-- Orbit-admissible $\alpha$-witness condition: any two fixed points $x, y$ of $T$ satisfy
$1 \le \alpha(x, y)$, $1 \le \alpha(y, x)$, or admit a common witness $z$ with
$1 \le \alpha(x, z)$, $1 \le \alpha(y, z)$, and $1 \le \alpha(z, Tz)$. -/
def HasFixedPtOrbitAlphaWitness {X : Type*} (α : X → X → ℝ) (T : X → X) : Prop :=
  ∀ x y : X, IsFixedPt T x → IsFixedPt T y →
    1 ≤ α x y ∨ 1 ≤ α y x ∨ ∃ z : X, 1 ≤ α x z ∧ 1 ≤ α y z ∧ 1 ≤ α z (T z)

lemma hasFixedPtOrbitAlphaWitness_def {X : Type*} (α : X → X → ℝ) (T : X → X) :
    HasFixedPtOrbitAlphaWitness α T =
      ∀ x y : X, IsFixedPt T x → IsFixedPt T y →
        1 ≤ α x y ∨ 1 ≤ α y x ∨ ∃ z : X, 1 ≤ α x z ∧ 1 ≤ α y z ∧ 1 ≤ α z (T z) := rfl

@[grind =]
lemma hasFixedPtOrbitAlphaWitness_iff {X : Type*} {α : X → X → ℝ} {T : X → X} :
    HasFixedPtOrbitAlphaWitness α T ↔
      ∀ x y : X, IsFixedPt T x → IsFixedPt T y →
        1 ≤ α x y ∨ 1 ≤ α y x ∨ ∃ z : X, 1 ≤ α x z ∧ 1 ≤ α y z ∧ 1 ≤ α z (T z) := Iff.rfl

private lemma IsCiricAlphaGeraghtyContractionWith.tendsto_iterate_of_isFixedPt_of_one_le_alpha
    {X : Type*} [PseudoMetricSpace X] {α : X → X → ℝ} {β : ℝ → ℝ} {T : X → X}
    (hT : IsCiricAlphaGeraghtyContractionWith α β T) (hα : IsAlphaAdmissible α T) {x z : X}
    (hx : IsFixedPt T x) (hzx : 1 ≤ α x z) (hzz : 1 ≤ α z (T z)) :
    Tendsto (fun n ↦ T^[n] z) atTop (nhds x) := by
  have hα_orb : ∀ n, 1 ≤ α x (T^[n] z) := fun n ↦ by
    induction n with
    | zero => exact hzx
    | succ n ih => have h := hα x (T^[n] z) ih; rwa [hx.eq, ← iterate_succ_apply' T n z] at h
  let u : ℕ → ℝ := fun n ↦ dist (T^[n] z) x
  let s : ℕ → ℝ := fun n ↦ dist (T^[n] z) (T^[n + 1] z)
  let w : ℕ → ℝ := fun n ↦ max (u n) (s n)
  have hs_tend := hT.tendsto_dist_iterate_succ_zero hα hzz
  have hs_step : ∀ n, s (n + 1) ≤ s n := fun n ↦ by
    nlinarith [hT.dist_iterate_succ_step_le hα hzz n,
      ((isGeraghtyFunction_iff.mp hT.1).1 (s n) dist_nonneg).2, (dist_nonneg : 0 ≤ s n)]
  have hM_eq : ∀ n, ciricThreeDist T x (T^[n] z) = w n := fun n ↦ by
    simp only [ciricThreeDist_apply, hx.eq, dist_self, iterate_succ_apply', dist_comm x (T^[n] z),
      u, s, w, max_eq_left (dist_nonneg : 0 ≤ u n)]
  have hu_step : ∀ n, u (n + 1) ≤ β (w n) * w n := fun n ↦ by
    have hw_nn : 0 ≤ w n := le_trans dist_nonneg (le_max_left _ _)
    have hu_eq : dist (T x) (T (T^[n] z)) = u (n + 1) := by
      rw [hx.eq, ← iterate_succ_apply' T n z, dist_comm]
    rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ u (n + 1)) with hu0 | hu_pos
    · change dist (T^[n + 1] z) x ≤ β (w n) * w n
      rw [← hu0]; exact mul_nonneg ((isGeraghtyFunction_iff.mp hT.1).1 (w n) hw_nn).1 hw_nn
    · have h2 := hT.2 x (T^[n] z) (hα_orb n) (hu_eq ▸ hu_pos)
      rw [hu_eq, hM_eq n] at h2
      exact (le_mul_of_one_le_left hu_pos.le (hα_orb n)).trans h2.le
  have hw_anti : Antitone w := antitone_nat_of_succ_le fun n ↦ by
    have hw_nn : 0 ≤ w n := le_trans dist_nonneg (le_max_left _ _)
    exact max_le (by nlinarith [hu_step n, ((isGeraghtyFunction_iff.mp hT.1).1 (w n) hw_nn).2])
      ((hs_step n).trans (le_max_right _ _))
  have hbdd : BddBelow (range w) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact le_trans dist_nonneg (le_max_left _ _)⟩
  let r : ℝ := ⨅ n, w n
  have hw_tend : Tendsto w atTop (nhds r) := tendsto_atTop_ciInf hw_anti hbdd
  have hr_eq : r = 0 := (eq_or_lt_of_le
      (le_ciInf fun _ ↦ le_trans dist_nonneg (le_max_left _ _) : 0 ≤ r)).elim Eq.symm fun hr_pos ↦
    False.elim <| not_tendsto_pos_of_eventually_le_geraghty_mul hT.1 hr_pos tendsto_const_nhds
      hw_tend <| (((tendsto_add_atTop_iff_nat 1).mpr hs_tend).eventually
        (Iio_mem_nhds hr_pos)).mono fun n hsn ↦ by
        have hge : r ≤ w (n + 1) := ciInf_le hbdd (n + 1)
        have hmax : w (n + 1) = u (n + 1) := by
          by_contra hne
          linarith [max_eq_right (le_of_not_gt fun hgt ↦ hne (max_eq_left hgt.le))]
        exact (hmax ▸ hge).trans (hu_step n)
  rw [hr_eq] at hw_tend
  exact tendsto_iff_dist_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hw_tend (fun _ ↦ dist_nonneg) (fun _ ↦ le_max_left _ _))

/-- Fixed-point uniqueness for an $\alpha$-admissible `IsCiricAlphaGeraghtyContractionWith` map
satisfying `HasFixedPtOrbitAlphaWitness`. -/
theorem IsCiricAlphaGeraghtyContractionWith.fixedPt_unique_of_hasFixedPtOrbitAlphaWitness
    {X : Type*} [MetricSpace X] {α : X → X → ℝ} {β : ℝ → ℝ} {T : X → X}
    (hT : IsCiricAlphaGeraghtyContractionWith α β T) (hα : IsAlphaAdmissible α T)
    (hU : HasFixedPtOrbitAlphaWitness α T) {x y : X} (hx : IsFixedPt T x) (hy : IsFixedPt T y) :
    x = y := by
  have hdir : ∀ {p q : X}, IsFixedPt T p → IsFixedPt T q → 1 ≤ α p q → p = q :=
    fun {p q} hp hq hpq ↦ by
      by_contra hne
      have hlt := hT.dist_lt_ciricThreeDist_of_ne hne hpq
      rw [hp.eq, hq.eq, ciricThreeDist_eq_dist_of_isFixedPt hp hq] at hlt
      exact lt_irrefl _ hlt
  rcases hU x y hx hy with hxy | hyx | ⟨z, hzx, hzy, hzz⟩
  · exact hdir hx hy hxy
  · exact (hdir hy hx hyx).symm
  · exact tendsto_nhds_unique
      (hT.tendsto_iterate_of_isFixedPt_of_one_le_alpha hα hx hzx hzz)
      (hT.tendsto_iterate_of_isFixedPt_of_one_le_alpha hα hy hzy hzz)

section UniqueFixedPointTheorems

variable {X : Type*} [MetricSpace X] [CompleteSpace X] {α : X → X → ℝ} {T : X → X}

/-- Unique fixed point and Picard convergence for a continuous, triangular $\alpha$-admissible
`IsCiricAlphaGeraghtyContractionWith` map under `HasFixedPtOrbitAlphaWitness`. -/
theorem IsCiricAlphaGeraghtyContractionWith.existsUnique_fixedPt_and_tendsto_of_continuous
    {β : ℝ → ℝ} (hT : IsCiricAlphaGeraghtyContractionWith α β T) (hcont : Continuous T)
    (htri : IsTriangularAlphaAdmissible α T) (hU : HasFixedPtOrbitAlphaWitness α T) {x₁ : X}
    (hx₁ : 1 ≤ α x₁ (T x₁)) :
    ∃ x : X, IsFixedPt T x ∧ Tendsto (fun n ↦ T^[n] x₁) atTop (nhds x) ∧
      ∀ y : X, IsFixedPt T y → y = x :=
  let ⟨x, hx, htend⟩ := hT.exists_fixedPt_and_tendsto_of_continuous hcont htri hx₁
  ⟨x, hx, htend, fun _ hy ↦ hT.fixedPt_unique_of_hasFixedPtOrbitAlphaWitness htri.1 hU hy hx⟩

/-- Unique fixed point and Picard convergence for a triangular $\alpha$-admissible
`IsCiricAlphaGeraghtyContractionWith` map under sequential $\alpha$-regularity and
`HasFixedPtOrbitAlphaWitness`. -/
theorem IsCiricAlphaGeraghtyContractionWith.existsUnique_fixedPt_and_tendsto_of_subseq {β : ℝ → ℝ}
    (hT : IsCiricAlphaGeraghtyContractionWith α β T) (htri : IsTriangularAlphaAdmissible α T)
    (hU : HasFixedPtOrbitAlphaWitness α T) {x₁ : X} (hx₁ : 1 ≤ α x₁ (T x₁))
    (hsubseq : ∀ (u : ℕ → X) (x : X), (∀ n, 1 ≤ α (u n) (u (n + 1))) →
      Tendsto u atTop (nhds x) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, 1 ≤ α (u (φ k)) x) :
    ∃ x : X, IsFixedPt T x ∧ Tendsto (fun n ↦ T^[n] x₁) atTop (nhds x) ∧
      ∀ y : X, IsFixedPt T y → y = x :=
  let ⟨x, hx, htend⟩ := hT.exists_fixedPt_and_tendsto_of_subseq htri hx₁ hsubseq
  ⟨x, hx, htend, fun _ hy ↦ hT.fixedPt_unique_of_hasFixedPtOrbitAlphaWitness htri.1 hU hy hx⟩

/-- Unique fixed point and Picard convergence for a continuous, triangular $\alpha$-admissible
`IsZAlphaGGeraghtyContractionWith` map under `HasFixedPtOrbitAlphaWitness`. -/
theorem IsZAlphaGGeraghtyContractionWith.existsUnique_fixedPt_and_tendsto_of_continuous
    {G ζ : ℝ → ℝ → ℝ} {c : ℝ} {β : ℝ → ℝ} (hζ : IsCGSimulationFunction G c ζ)
    (hT : IsZAlphaGGeraghtyContractionWith c ζ α β T)
    (hpos : (∀ r > 0, 0 < β r) ∨ (∀ t > 0, ζ t 0 < c)) (hcont : Continuous T)
    (htri : IsTriangularAlphaAdmissible α T) (hU : HasFixedPtOrbitAlphaWitness α T) {x₁ : X}
    (hx₁ : 1 ≤ α x₁ (T x₁)) :
    ∃ x : X, IsFixedPt T x ∧ Tendsto (fun n ↦ T^[n] x₁) atTop (nhds x) ∧
      ∀ y : X, IsFixedPt T y → y = x :=
  (hT.isCiricAlphaGeraghtyContractionWith hζ hpos).existsUnique_fixedPt_and_tendsto_of_continuous
    hcont htri hU hx₁

/-- Unique fixed point and Picard convergence for a continuous, triangular $\alpha$-admissible
`IsZAlphaGGeraghtyContraction` map under `HasFixedPtOrbitAlphaWitness` when $\zeta(t, 0) < c$ for
all $t > 0$. -/
theorem IsZAlphaGGeraghtyContraction.existsUnique_fixedPt_and_tendsto_of_continuous
    {G ζ : ℝ → ℝ → ℝ} {c : ℝ} (hζ : IsCGSimulationFunction G c ζ)
    (hT : IsZAlphaGGeraghtyContraction c ζ α T) (hζ0 : ∀ t > 0, ζ t 0 < c) (hcont : Continuous T)
    (htri : IsTriangularAlphaAdmissible α T) (hU : HasFixedPtOrbitAlphaWitness α T) {x₁ : X}
    (hx₁ : 1 ≤ α x₁ (T x₁)) :
    ∃ x : X, IsFixedPt T x ∧ Tendsto (fun n ↦ T^[n] x₁) atTop (nhds x) ∧
      ∀ y : X, IsFixedPt T y → y = x :=
  let ⟨_, hβT⟩ := hT
  hβT.existsUnique_fixedPt_and_tendsto_of_continuous hζ (Or.inr hζ0) hcont htri hU hx₁

/-- Unique fixed point and Picard convergence for a triangular $\alpha$-admissible
`IsZAlphaGGeraghtyContractionWith` map under sequential $\alpha$-regularity and
`HasFixedPtOrbitAlphaWitness`. -/
theorem IsZAlphaGGeraghtyContractionWith.existsUnique_fixedPt_and_tendsto_of_subseq
    {G ζ : ℝ → ℝ → ℝ} {c : ℝ} {β : ℝ → ℝ} (hζ : IsCGSimulationFunction G c ζ)
    (hT : IsZAlphaGGeraghtyContractionWith c ζ α β T)
    (hpos : (∀ r > 0, 0 < β r) ∨ (∀ t > 0, ζ t 0 < c)) (htri : IsTriangularAlphaAdmissible α T)
    (hU : HasFixedPtOrbitAlphaWitness α T) {x₁ : X} (hx₁ : 1 ≤ α x₁ (T x₁))
    (hsubseq : ∀ (u : ℕ → X) (x : X), (∀ n, 1 ≤ α (u n) (u (n + 1))) →
      Tendsto u atTop (nhds x) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, 1 ≤ α (u (φ k)) x) :
    ∃ x : X, IsFixedPt T x ∧ Tendsto (fun n ↦ T^[n] x₁) atTop (nhds x) ∧
      ∀ y : X, IsFixedPt T y → y = x :=
  (hT.isCiricAlphaGeraghtyContractionWith hζ hpos).existsUnique_fixedPt_and_tendsto_of_subseq
    htri hU hx₁ hsubseq

/-- Unique fixed point and Picard convergence for a triangular $\alpha$-admissible
`IsZAlphaGGeraghtyContraction` map under sequential $\alpha$-regularity and
`HasFixedPtOrbitAlphaWitness` when $\zeta(t, 0) < c$ for all $t > 0$. -/
theorem IsZAlphaGGeraghtyContraction.existsUnique_fixedPt_and_tendsto_of_subseq {G ζ : ℝ → ℝ → ℝ}
    {c : ℝ} (hζ : IsCGSimulationFunction G c ζ) (hT : IsZAlphaGGeraghtyContraction c ζ α T)
    (hζ0 : ∀ t > 0, ζ t 0 < c) (htri : IsTriangularAlphaAdmissible α T)
    (hU : HasFixedPtOrbitAlphaWitness α T) {x₁ : X} (hx₁ : 1 ≤ α x₁ (T x₁))
    (hsubseq : ∀ (u : ℕ → X) (x : X), (∀ n, 1 ≤ α (u n) (u (n + 1))) →
      Tendsto u atTop (nhds x) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, 1 ≤ α (u (φ k)) x) :
    ∃ x : X, IsFixedPt T x ∧ Tendsto (fun n ↦ T^[n] x₁) atTop (nhds x) ∧
      ∀ y : X, IsFixedPt T y → y = x :=
  let ⟨_, hβT⟩ := hT
  hβT.existsUnique_fixedPt_and_tendsto_of_subseq hζ (Or.inr hζ0) htri hU hx₁ hsubseq

end UniqueFixedPointTheorems

end UniquenessAndCounterexample

section PiecewiseThirdExample

open Set Filter Function

/-- Piecewise self-map $T : [0, \infty) \to [0, \infty)$ defined by $Tx = x / 3$ on $[0, 1]$ and
$Tx = 3x$ on $(1, \infty)$. -/
noncomputable def piecewiseThirdMap (x : Ici (0 : ℝ)) : Ici (0 : ℝ) :=
  if (x : ℝ) ≤ 1 then ⟨(x : ℝ) / 3, div_nonneg x.2 (by norm_num)⟩
  else ⟨3 * (x : ℝ), mul_nonneg (by norm_num) x.2⟩

lemma piecewiseThirdMap_def :
    piecewiseThirdMap = fun x : Ici (0 : ℝ) ↦
      if (x : ℝ) ≤ 1 then ⟨(x : ℝ) / 3, div_nonneg x.2 (by norm_num)⟩
      else ⟨3 * (x : ℝ), mul_nonneg (by norm_num) x.2⟩ := rfl

lemma piecewiseThirdMap_apply (x : Ici (0 : ℝ)) :
    piecewiseThirdMap x =
      if (x : ℝ) ≤ 1 then ⟨(x : ℝ) / 3, div_nonneg x.2 (by norm_num)⟩
      else ⟨3 * (x : ℝ), mul_nonneg (by norm_num) x.2⟩ := rfl

@[simp, grind =]
lemma coe_piecewiseThirdMap_of_le_one {x : Ici (0 : ℝ)} (hx : (x : ℝ) ≤ 1) :
    (piecewiseThirdMap x : ℝ) = (x : ℝ) / 3 := by simp [piecewiseThirdMap, hx]

@[simp, grind =]
lemma coe_piecewiseThirdMap_of_gt_one {x : Ici (0 : ℝ)} (hx : 1 < (x : ℝ)) :
    (piecewiseThirdMap x : ℝ) = 3 * (x : ℝ) := by simp [piecewiseThirdMap, not_le.mpr hx]

/-- Cutoff weight $\alpha : [0, \infty) \to [0, \infty) \to \mathbb{R}$ equal to $1$ on $[0, 1]^2$
and $0$ otherwise. -/
noncomputable def unitIntervalCutoffAlpha (x y : Ici (0 : ℝ)) : ℝ :=
  if (x : ℝ) ≤ 1 ∧ (y : ℝ) ≤ 1 then 1 else 0

lemma unitIntervalCutoffAlpha_def :
    unitIntervalCutoffAlpha =
      fun x y : Ici (0 : ℝ) ↦ if (x : ℝ) ≤ 1 ∧ (y : ℝ) ≤ 1 then 1 else 0 := rfl

lemma unitIntervalCutoffAlpha_apply (x y : Ici (0 : ℝ)) :
    unitIntervalCutoffAlpha x y = if (x : ℝ) ≤ 1 ∧ (y : ℝ) ≤ 1 then 1 else 0 := rfl

private lemma unitIntervalCutoffAlpha_one_le_iff {x y : Ici (0 : ℝ)} :
    1 ≤ unitIntervalCutoffAlpha x y ↔ (x : ℝ) ≤ 1 ∧ (y : ℝ) ≤ 1 := by
  rw [unitIntervalCutoffAlpha_apply]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ le_rfl⟩
  · exact ⟨fun h1 ↦ False.elim (by norm_num at h1), fun h' ↦ False.elim (h h')⟩

/-- `piecewiseThirdMap` is discontinuous on $[0, \infty)$ at $x = 1$. -/
theorem not_continuous_piecewiseThirdMap : ¬ Continuous piecewiseThirdMap := by
  intro hcont
  let u : ℕ → Ici (0 : ℝ) := fun n ↦ ⟨1 + 1 / ((n : ℝ) + 1), show (0 : ℝ) ≤ _ by positivity⟩
  have hu_coe : Tendsto (fun n ↦ (u n : ℝ)) atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [add_zero] at h
  have hTu : Tendsto (fun n ↦ (piecewiseThirdMap (u n) : ℝ)) atTop
      (nhds (piecewiseThirdMap ⟨1, zero_le_one⟩ : ℝ)) :=
    continuous_subtype_val.tendsto _ |>.comp
      ((hcont.tendsto ⟨1, zero_le_one⟩).comp (tendsto_subtype_rng.mpr hu_coe))
  have hgt : ∀ n, 1 < (u n : ℝ) := fun n ↦ by
    dsimp only [u]; linarith [div_pos zero_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have h3 : Tendsto (fun n ↦ (piecewiseThirdMap (u n) : ℝ)) atTop (nhds 3) := by
    have hmul : Tendsto (fun n ↦ 3 * (u n : ℝ)) atTop (nhds (3 * 1)) := hu_coe.const_mul 3
    rw [mul_one] at hmul
    exact hmul.congr fun n ↦ (coe_piecewiseThirdMap_of_gt_one (hgt n)).symm
  have heq : (piecewiseThirdMap ⟨1, zero_le_one⟩ : ℝ) = 3 := tendsto_nhds_unique hTu h3
  rw [coe_piecewiseThirdMap_of_le_one le_rfl] at heq; norm_num at heq

/-- Because $\frac{1}{1 + 0} = 1 \notin [0, 1)$, $t \mapsto \frac{1}{1 + t}$ does not satisfy
`IsGeraghtyFunction`. -/
theorem not_isGeraghtyFunction_inv_one_add : ¬ IsGeraghtyFunction (fun t : ℝ ↦ 1 / (1 + t)) := by
  intro h; have hlt := ((isGeraghtyFunction_iff.mp h).1 0 le_rfl).2; norm_num at hlt

/-- $t \mapsto \frac{1}{1 + t}$ belongs to `IsGeraghtyFunctionPos` on $(0, \infty)$. -/
theorem isGeraghtyFunctionPos_inv_one_add : IsGeraghtyFunctionPos (fun t : ℝ ↦ 1 / (1 + t)) :=
  isGeraghtyFunction_invAddOneGeraghty.isGeraghtyFunctionPos.congr fun _ ht ↦ by
    rw [invAddOneGeraghty_of_pos (mem_Ioi.mp ht), add_comm]

private lemma isZAlphaGGeraghtyContractionWith_of_eq_div_three_on_Icc
    {T : Ici (0 : ℝ) → Ici (0 : ℝ)}
    (hT : ∀ x : Ici (0 : ℝ), (x : ℝ) ≤ 1 → (T x : ℝ) = (x : ℝ) / 3) :
    IsZAlphaGGeraghtyContractionWith 0 (fun t s ↦ 8 / 9 * s - t) unitIntervalCutoffAlpha
      invAddOneGeraghty T := by
  refine ⟨isGeraghtyFunction_invAddOneGeraghty, fun x y ↦ ?_⟩
  let M : ℝ := ciricThreeDist T x y
  have hM_nn : 0 ≤ M := ciricThreeDist_nonneg T x y
  have hβ_nn : 0 ≤ invAddOneGeraghty M :=
    ((isGeraghtyFunction_iff.mp isGeraghtyFunction_invAddOneGeraghty).1 M hM_nn).1
  rw [unitIntervalCutoffAlpha_apply]
  split_ifs with hxy
  · rcases eq_or_ne x y with rfl | hne
    · dsimp only; rw [dist_self, mul_zero, sub_zero]
      exact mul_nonneg (by norm_num) (mul_nonneg hβ_nn hM_nn)
    · let d : ℝ := dist x y
      have hd_pos : 0 < d := dist_pos.mpr hne
      have hd_le_one : d ≤ 1 := by
        dsimp only [d]; rw [Subtype.dist_eq, Real.dist_eq, abs_le]
        exact ⟨by linarith [mem_Ici.mp x.2, hxy.2], by linarith [mem_Ici.mp y.2, hxy.1]⟩
      have hd_le_M : d ≤ M := dist_le_ciricThreeDist T x y
      have hM_pos : 0 < M := hd_pos.trans_le hd_le_M
      have hdist_T : dist (T x) (T y) = d / 3 := by
        dsimp only [d]; rw [Subtype.dist_eq, hT x hxy.1, hT y hxy.2, Subtype.dist_eq, Real.dist_eq,
          Real.dist_eq, show (x : ℝ) / 3 - (y : ℝ) / 3 = ((x : ℝ) - (y : ℝ)) / 3 by ring,
          abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      dsimp only; rw [one_mul, hdist_T, invAddOneGeraghty_of_pos hM_pos, sub_nonneg]
      rw [one_div_mul_eq_div, ← mul_div_assoc, le_div_iff₀ (by linarith : 0 < M + 1)]
      nlinarith
  · dsimp only; rw [zero_mul, sub_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg hβ_nn hM_nn)

private lemma isTriangularAlphaAdmissible_of_eq_div_three_on_Icc {T : Ici (0 : ℝ) → Ici (0 : ℝ)}
    (hT : ∀ x : Ici (0 : ℝ), (x : ℝ) ≤ 1 → (T x : ℝ) = (x : ℝ) / 3) :
    IsTriangularAlphaAdmissible unitIntervalCutoffAlpha T := by
  rw [isTriangularAlphaAdmissible_iff, isAlphaAdmissible_iff]
  refine ⟨fun x y hxy ↦ ?_, fun _ _ _ hxz hzy ↦ unitIntervalCutoffAlpha_one_le_iff.mpr
    ⟨(unitIntervalCutoffAlpha_one_le_iff.mp hxz).1,
      (unitIntervalCutoffAlpha_one_le_iff.mp hzy).2⟩⟩
  obtain ⟨hx, hy⟩ := unitIntervalCutoffAlpha_one_le_iff.mp hxy
  exact unitIntervalCutoffAlpha_one_le_iff.mpr
    ⟨by rw [hT x hx]; linarith, by rw [hT y hy]; linarith⟩

/-- `piecewiseThirdMap` satisfies `IsZAlphaGGeraghtyContractionWith` with
$\zeta(t, s) = \frac{8}{9}s - t$, `unitIntervalCutoffAlpha`, and `invAddOneGeraghty`. -/
theorem isZAlphaGGeraghtyContractionWith_piecewiseThirdMap :
    IsZAlphaGGeraghtyContractionWith 0 (fun t s ↦ 8 / 9 * s - t) unitIntervalCutoffAlpha
      invAddOneGeraghty piecewiseThirdMap :=
  isZAlphaGGeraghtyContractionWith_of_eq_div_three_on_Icc fun _ ↦ coe_piecewiseThirdMap_of_le_one

/-- `piecewiseThirdMap` is triangular `unitIntervalCutoffAlpha`-admissible. -/
theorem isTriangularAlphaAdmissible_piecewiseThirdMap :
    IsTriangularAlphaAdmissible unitIntervalCutoffAlpha piecewiseThirdMap :=
  isTriangularAlphaAdmissible_of_eq_div_three_on_Icc fun _ ↦ coe_piecewiseThirdMap_of_le_one

/-- Sequential $\alpha$-regularity of `unitIntervalCutoffAlpha` on $[0, \infty)$. -/
theorem unitIntervalCutoffAlpha_subseq_regular (u : ℕ → Ici (0 : ℝ)) (x : Ici (0 : ℝ))
    (hu : ∀ n, 1 ≤ unitIntervalCutoffAlpha (u n) (u (n + 1))) (hx : Tendsto u atTop (nhds x)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, 1 ≤ unitIntervalCutoffAlpha (u (φ k)) x :=
  have hu_le : ∀ n, (u n : ℝ) ≤ 1 := fun n ↦ (unitIntervalCutoffAlpha_one_le_iff.mp (hu n)).1
  have hx_le : (x : ℝ) ≤ 1 := le_of_tendsto' (continuous_subtype_val.tendsto x |>.comp hx) hu_le
  ⟨id, strictMono_id, fun k ↦ unitIntervalCutoffAlpha_one_le_iff.mpr ⟨hu_le k, hx_le⟩⟩

/-- `piecewiseThirdMap` satisfies `HasFixedPtOrbitAlphaWitness` with respect to
`unitIntervalCutoffAlpha`. -/
theorem hasFixedPtOrbitAlphaWitness_piecewiseThirdMap :
    HasFixedPtOrbitAlphaWitness unitIntervalCutoffAlpha piecewiseThirdMap := by
  have hle_one : ∀ {p : Ici (0 : ℝ)}, IsFixedPt piecewiseThirdMap p → (p : ℝ) ≤ 1 :=
    fun {p} hp ↦ by
      by_contra hgt
      have heq : (piecewiseThirdMap p : ℝ) = (p : ℝ) := congrArg Subtype.val hp.eq
      rw [coe_piecewiseThirdMap_of_gt_one (not_le.mp hgt)] at heq; linarith
  exact fun _ _ hx hy ↦ Or.inl (unitIntervalCutoffAlpha_one_le_iff.mpr ⟨hle_one hx, hle_one hy⟩)

/-- Unique fixed point $0$ and Picard convergence $T^{[n]}(1) \to 0$ for `piecewiseThirdMap`. -/
theorem existsUnique_fixedPt_and_tendsto_piecewiseThirdMap :
    IsFixedPt piecewiseThirdMap ⟨0, le_rfl⟩ ∧
      Tendsto (fun n ↦ piecewiseThirdMap^[n] ⟨1, zero_le_one⟩) atTop (nhds ⟨0, le_rfl⟩) ∧
      ∀ y : Ici (0 : ℝ), IsFixedPt piecewiseThirdMap y → y = ⟨0, le_rfl⟩ := by
  have : CompleteSpace (Ici (0 : ℝ)) := isClosed_Ici.completeSpace_coe
  have hx₁ : 1 ≤ unitIntervalCutoffAlpha ⟨1, zero_le_one⟩ (piecewiseThirdMap ⟨1, zero_le_one⟩) :=
    unitIntervalCutoffAlpha_one_le_iff.mpr
      ⟨le_rfl, by rw [coe_piecewiseThirdMap_of_le_one le_rfl]; norm_num⟩
  obtain ⟨x, _, htend, huniq⟩ :=
    isZAlphaGGeraghtyContractionWith_piecewiseThirdMap.existsUnique_fixedPt_and_tendsto_of_subseq
      (isCGSimulationFunction_linearSub (by norm_num)) (Or.inr fun _ ht ↦ by linarith)
      isTriangularAlphaAdmissible_piecewiseThirdMap hasFixedPtOrbitAlphaWitness_piecewiseThirdMap
      hx₁ unitIntervalCutoffAlpha_subseq_regular
  have h0 : IsFixedPt piecewiseThirdMap ⟨0, le_rfl⟩ := by
    ext; rw [coe_piecewiseThirdMap_of_le_one zero_le_one]; norm_num
  have hx0 : x = ⟨0, le_rfl⟩ := (huniq ⟨0, le_rfl⟩ h0).symm
  subst hx0
  exact ⟨h0, htend, huniq⟩

/-- Continuous modification $T_{\mathrm{cont}}(x) = x / 3$ on $[0, 1]$ and $3x - 8 / 3$ on
$(1, \infty)$. -/
noncomputable def piecewiseThirdContMap (x : Ici (0 : ℝ)) : Ici (0 : ℝ) :=
  if h : (x : ℝ) ≤ 1 then ⟨(x : ℝ) / 3, show (0 : ℝ) ≤ _ from div_nonneg x.2 (by norm_num)⟩
  else ⟨3 * (x : ℝ) - 8 / 3, show (0 : ℝ) ≤ 3 * (x : ℝ) - 8 / 3 by linarith [not_le.mp h]⟩

lemma piecewiseThirdContMap_def :
    piecewiseThirdContMap = fun x : Ici (0 : ℝ) ↦
      if h : (x : ℝ) ≤ 1 then ⟨(x : ℝ) / 3, show (0 : ℝ) ≤ _ from div_nonneg x.2 (by norm_num)⟩
      else ⟨3 * (x : ℝ) - 8 / 3, show (0 : ℝ) ≤ 3 * (x : ℝ) - 8 / 3 by linarith [not_le.mp h]⟩ :=
  rfl

lemma piecewiseThirdContMap_apply (x : Ici (0 : ℝ)) :
    piecewiseThirdContMap x =
      if h : (x : ℝ) ≤ 1 then ⟨(x : ℝ) / 3, show (0 : ℝ) ≤ _ from div_nonneg x.2 (by norm_num)⟩
      else ⟨3 * (x : ℝ) - 8 / 3, show (0 : ℝ) ≤ 3 * (x : ℝ) - 8 / 3 by linarith [not_le.mp h]⟩ :=
  rfl

@[simp, grind =]
lemma coe_piecewiseThirdContMap_of_le_one {x : Ici (0 : ℝ)} (hx : (x : ℝ) ≤ 1) :
    (piecewiseThirdContMap x : ℝ) = (x : ℝ) / 3 := by simp [piecewiseThirdContMap, hx]

@[simp, grind =]
lemma coe_piecewiseThirdContMap_of_gt_one {x : Ici (0 : ℝ)} (hx : 1 < (x : ℝ)) :
    (piecewiseThirdContMap x : ℝ) = 3 * (x : ℝ) - 8 / 3 := by
  simp [piecewiseThirdContMap, not_le.mpr hx]

/-- `piecewiseThirdContMap` is continuous on $[0, \infty)$. -/
theorem continuous_piecewiseThirdContMap : Continuous piecewiseThirdContMap := by
  have hmax : Continuous (fun x : Ici (0 : ℝ) ↦ max ((x : ℝ) / 3) (3 * (x : ℝ) - 8 / 3)) :=
    (continuous_subtype_val.div_const 3).max
      ((continuous_const.mul continuous_subtype_val).sub continuous_const)
  refine (hmax.subtype_mk fun x ↦ show (0 : ℝ) ≤ _ from
    le_trans (div_nonneg x.2 (by norm_num)) (le_max_left _ _)).congr fun x ↦ ?_
  ext
  change max ((x : ℝ) / 3) (3 * (x : ℝ) - 8 / 3) = (piecewiseThirdContMap x : ℝ)
  by_cases hx : (x : ℝ) ≤ 1
  · rw [coe_piecewiseThirdContMap_of_le_one hx, max_eq_left (by linarith)]
  · rw [coe_piecewiseThirdContMap_of_gt_one (not_le.mp hx), max_eq_right (by linarith)]

/-- `piecewiseThirdContMap` is strictly expansive on $[2, 3]$, hence not globally nonexpansive. -/
theorem dist_lt_dist_piecewiseThirdContMap_two_three :
    dist (⟨2, by norm_num⟩ : Ici (0 : ℝ)) ⟨3, by norm_num⟩ <
      dist (piecewiseThirdContMap ⟨2, by norm_num⟩) (piecewiseThirdContMap ⟨3, by norm_num⟩) := by
  rw [Subtype.dist_eq, Subtype.dist_eq, coe_piecewiseThirdContMap_of_gt_one (by norm_num),
    coe_piecewiseThirdContMap_of_gt_one (by norm_num), Real.dist_eq, Real.dist_eq]; norm_num

/-- `piecewiseThirdContMap` satisfies `IsZAlphaGGeraghtyContractionWith` with
$\zeta(t, s) = \frac{8}{9}s - t$, `unitIntervalCutoffAlpha`, and `invAddOneGeraghty`. -/
theorem isZAlphaGGeraghtyContractionWith_piecewiseThirdContMap :
    IsZAlphaGGeraghtyContractionWith 0 (fun t s ↦ 8 / 9 * s - t) unitIntervalCutoffAlpha
      invAddOneGeraghty piecewiseThirdContMap :=
  isZAlphaGGeraghtyContractionWith_of_eq_div_three_on_Icc fun _ ↦
    coe_piecewiseThirdContMap_of_le_one

/-- `piecewiseThirdContMap` is triangular `unitIntervalCutoffAlpha`-admissible. -/
theorem isTriangularAlphaAdmissible_piecewiseThirdContMap :
    IsTriangularAlphaAdmissible unitIntervalCutoffAlpha piecewiseThirdContMap :=
  isTriangularAlphaAdmissible_of_eq_div_three_on_Icc fun _ ↦ coe_piecewiseThirdContMap_of_le_one

/-- Fixed point $0$, Picard convergence $T_{\mathrm{cont}}^{[n]}(1) \to 0$, and uniqueness on
$[0, 1]$ for `piecewiseThirdContMap` via the continuous fixed-point theorem. -/
theorem tendsto_iterate_piecewiseThirdContMap_one :
    IsFixedPt piecewiseThirdContMap ⟨0, le_rfl⟩ ∧
      Tendsto (fun n ↦ piecewiseThirdContMap^[n] ⟨1, zero_le_one⟩) atTop (nhds ⟨0, le_rfl⟩) ∧
      ∀ y : Ici (0 : ℝ), (y : ℝ) ≤ 1 → IsFixedPt piecewiseThirdContMap y → y = ⟨0, le_rfl⟩ := by
  have : CompleteSpace (Ici (0 : ℝ)) := isClosed_Ici.completeSpace_coe
  have hx₁ :
      1 ≤ unitIntervalCutoffAlpha ⟨1, zero_le_one⟩ (piecewiseThirdContMap ⟨1, zero_le_one⟩) :=
    unitIntervalCutoffAlpha_one_le_iff.mpr
      ⟨le_rfl, by rw [coe_piecewiseThirdContMap_of_le_one le_rfl]; norm_num⟩
  obtain ⟨x, hx_fp, htend⟩ :=
    IsZAlphaGGeraghtyContractionWith.exists_fixedPt_and_tendsto_of_continuous
      (isCGSimulationFunction_linearSub (by norm_num))
      isZAlphaGGeraghtyContractionWith_piecewiseThirdContMap (Or.inr fun _ ht ↦ by linarith)
      continuous_piecewiseThirdContMap isTriangularAlphaAdmissible_piecewiseThirdContMap hx₁
  have huniq_Icc : ∀ y : Ici (0 : ℝ), (y : ℝ) ≤ 1 → IsFixedPt piecewiseThirdContMap y →
      y = ⟨0, le_rfl⟩ := fun y hy hy_fp ↦ Subtype.ext <| by
    have heq : (piecewiseThirdContMap y : ℝ) = (y : ℝ) := congrArg Subtype.val hy_fp.eq
    rw [coe_piecewiseThirdContMap_of_le_one hy] at heq; linarith
  have horb_le : ∀ n, ((piecewiseThirdContMap^[n] ⟨1, zero_le_one⟩ : Ici (0 : ℝ)) : ℝ) ≤ 1 :=
    fun n ↦ (unitIntervalCutoffAlpha_one_le_iff.mp
      (isTriangularAlphaAdmissible_piecewiseThirdContMap.one_le_iterate_succ hx₁ n)).1
  have hx_le : (x : ℝ) ≤ 1 :=
    le_of_tendsto' (continuous_subtype_val.tendsto x |>.comp htend) horb_le
  have hx0 : x = ⟨0, le_rfl⟩ := huniq_Icc x hx_le hx_fp
  subst hx0
  exact ⟨hx_fp, htend, huniq_Icc⟩

/-- Outside $[0, 1]$, `piecewiseThirdContMap` also fixes $4 / 3$, showing that extra fixed points
can occur outside the $\alpha \ge 1$ region when `HasFixedPtOrbitAlphaWitness` is absent. -/
theorem isFixedPt_piecewiseThirdContMap_four_thirds :
    IsFixedPt piecewiseThirdContMap ⟨4 / 3, by norm_num⟩ := by
  ext; rw [coe_piecewiseThirdContMap_of_gt_one (by norm_num)]; norm_num

end PiecewiseThirdExample

end Papers.arxiv_1810_10868
