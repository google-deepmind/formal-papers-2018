module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jleli, Bessem Samet, "On a new
   generalization of metric spaces", arXiv:1803.00240v1, https://arxiv.org/abs/1803.00240. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Topology.BMetricSpace.Basic
public import PaperLib.Topology.MetricSpace.FMetricSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# $\mathcal{F}$-Metric Spaces: Definitions, Examples, and Comparisons

This module formalizes the foundational definitions, examples, and comparisons with metric,
$s$-relaxed$_p$, bounded $2$-metric, and $b$-metric spaces from Mohamed Jleli and Bessem Samet,
*On a new generalization of metric spaces* (`arXiv:1803.00240v1`):

1. **Control functions and $\mathcal{F}$-metric spaces**: polygonal-chain equivalence for
   `FMetric.IsFMetricWith` and the embedding of standard `MetricSpace` instances via
   $(t \mapsto \ln t, 0)$.
2. **Piecewise quadratic-Euclidean $\mathcal{F}$-metric on $\mathbb{N}$**: `ex1Dist`, which fails
   the triangle inequality ($D(1, 3) = 4 > 1 + 1 = D(1, 2) + D(2, 3)$) yet satisfies
   $D(x, y) \le 3 \sum_{i=1}^{N-1} D(u_i, u_{i+1})$ and hence is an $\mathcal{F}$-metric with
   $(t \mapsto \ln t, \ln 3)$.
3. **Comparison with $s$-relaxed$_p$ metrics and bounded $2$-metric spaces**: `IsSRelaxedPMetric`,
   its equivalence with `Metric.IsMetricType`, its embedding into $\mathcal{F}$-metric spaces via
   $(t \mapsto \ln t, \ln K)$, and the bounded $2$-metric supremum distance $D_\sigma$.
4. **Exponential $\mathcal{F}$-metric on $\mathbb{N}$**: `ex2Dist`, which is an $\mathcal{F}$-metric
   with witness $(t \mapsto -1/t, 1)$ yet fails both the $s$-relaxed$_p$ metric condition and the
   $b$-metric condition for every $K \ge 1$.
5. **Squared distance on $[0, 1]$**: `unitIntervalSqDist`, which is a $b$-metric with $K = 2$ yet is
   not an $\mathcal{F}$-metric for any $(f, \alpha) \in \mathcal{F} \times [0, +\infty)$.

## Main declarations

- `Papers.arxiv_1803_00240.isFMetricWith_iff_polygonalChain`,
  `Papers.arxiv_1803_00240.metricSpace_isFMetricWith`,
  `Papers.arxiv_1803_00240.metricSpace_isFMetric`.
- `Papers.arxiv_1803_00240.ex1Dist`, `Papers.arxiv_1803_00240.ex1Dist_not_triangle`,
  `Papers.arxiv_1803_00240.ex1Dist_chain_bound`,
  `Papers.arxiv_1803_00240.ex1Dist_isFMetricWith`,
  `Papers.arxiv_1803_00240.ex1Dist_isFMetric`.
- `Papers.arxiv_1803_00240.IsSRelaxedPMetric`,
  `Papers.arxiv_1803_00240.isSRelaxedPMetric_iff_isMetricType`,
  `Papers.arxiv_1803_00240.IsSRelaxedPMetric.isFMetricWith`,
  `Papers.arxiv_1803_00240.ex1Dist_isSRelaxedPMetric_three`,
  `Papers.arxiv_1803_00240.boundedTwoMetric_isSRelaxedPMetric_two`,
  `Papers.arxiv_1803_00240.boundedTwoMetric_isFMetric`.
- `Papers.arxiv_1803_00240.ex2Dist`,
  `Papers.arxiv_1803_00240.ex2Dist_not_isSRelaxedPMetric`,
  `Papers.arxiv_1803_00240.ex2Dist_not_isBMetric`,
  `Papers.arxiv_1803_00240.ex2Dist_isFMetricWith`,
  `Papers.arxiv_1803_00240.ex2Dist_isFMetric`.
- `Papers.arxiv_1803_00240.unitIntervalSqDist`,
  `Papers.arxiv_1803_00240.unitIntervalSqDist_isBMetric`,
  `Papers.arxiv_1803_00240.unitIntervalSqDist_not_isFMetric`,
  `Papers.arxiv_1803_00240.bMetric_not_isFMetric_witness`.

## Source correspondence

- `main.tex` (`arXiv:1803.00240v1`, Section 2):
  - Definition 2.1 (`main.tex:97-108`) and metric embedding (`main.tex:111-120`).
  - Example 2.1 (Eq. (2.1), Eq. (2.2), `main.tex:126-186`).
  - Example 2.2 (`main.tex:188-197`) and Remark 2.1 (`main.tex:199-201`).
  - Example 2.3 (`main.tex:204-222`): bounded $2$-metric spaces.
  - Example 2.4 (Eq. (2.3), `main.tex:227-265`) and Remark 2.2 (`main.tex:307-310`).
  - Proposition 2.1 (`main.tex:277-304`): $b$-metric space that is not an
    $\mathcal{F}$-metric space.

## Formalization notes

None for Section 2.
-/

@[expose] public section

open Filter Set PaperLib

namespace Papers.arxiv_1803_00240

/-! ### Definition 2.1 and Metric Space Embedding -/

section BasicDefinitions

variable {X : Type*}

/-- Finite polygonal chain equivalence for `FMetric.IsFMetricWith`, matching condition `(D3)`
over all finite sequences $(u_i)_{i=1}^N$ with $N \ge 2$ and $(u_1, u_N) = (x, y)$. -/
theorem isFMetricWith_iff_polygonalChain {f : ℝ → ℝ} {α : ℝ} {D : X → X → ℝ} :
    FMetric.IsFMetricWith f α D ↔
      FMetric.IsControlFunction f ∧ 0 ≤ α ∧ (∀ x y, 0 ≤ D x y) ∧
        (∀ x y, D x y = 0 ↔ x = y) ∧ (∀ x y, D x y = D y x) ∧
        ∀ (x y : X) (N : ℕ) (hN : 2 ≤ N) (u : Fin N → X),
          u ⟨0, by omega⟩ = x → u ⟨N - 1, by omega⟩ = y → 0 < D x y →
            f (D x y) ≤
              f (∑ i : Fin (N - 1), D (u ⟨i.1, by omega⟩) (u ⟨i.1 + 1, by omega⟩)) + α :=
  FMetric.isFMetricWith_iff_fin

/-- Every metric space $(X, d)$ is an $\mathcal{F}$-metric space with witness
$(t \mapsto \ln t, 0)$. -/
theorem metricSpace_isFMetricWith [MetricSpace X] :
    FMetric.IsFMetricWith FMetric.logControl 0 (dist : X → X → ℝ) :=
  FMetric.isFMetricWith_dist

/-- Every metric space $(X, d)$ is an $\mathcal{F}$-metric space. -/
theorem metricSpace_isFMetric [MetricSpace X] :
    FMetric.IsFMetric (dist : X → X → ℝ) :=
  FMetric.isFMetric_dist

end BasicDefinitions

/-! ### Example 2.1: Piecewise Quadratic-Euclidean $\mathcal{F}$-Metric on $\mathbb{N}$ -/

section ExampleOne

/-- Piecewise distance on $\mathbb{N}$ defined by $D(x, y) = (x - y)^2$ when $x, y \le 3$ and
$D(x, y) = |x - y|$ otherwise. -/
def ex1Dist (x y : ℕ) : ℝ :=
  if x ≤ 3 ∧ y ≤ 3 then ((x : ℝ) - y) ^ 2 else |(x : ℝ) - y|

/-- Definitional unfolding of `ex1Dist`. -/
lemma ex1Dist_def (x y : ℕ) :
    ex1Dist x y = if x ≤ 3 ∧ y ≤ 3 then ((x : ℝ) - y) ^ 2 else |(x : ℝ) - y| := rfl

/-- Pointwise evaluation of `ex1Dist`. -/
@[simp, grind =]
lemma ex1Dist_apply (x y : ℕ) :
    ex1Dist x y = if x ≤ 3 ∧ y ≤ 3 then ((x : ℝ) - y) ^ 2 else |(x : ℝ) - y| := rfl

/-- Nonnegativity of `ex1Dist`. -/
lemma ex1Dist_nonneg (x y : ℕ) : 0 ≤ ex1Dist x y := by
  rw [ex1Dist_apply]
  split_ifs <;> positivity

/-- Point separation `(D1)` for `ex1Dist`. -/
lemma ex1Dist_eq_zero_iff (x y : ℕ) : ex1Dist x y = 0 ↔ x = y := by
  rw [ex1Dist_apply]
  split_ifs with h
  · constructor
    · intro hsq
      have hsub : (x : ℝ) - y = 0 := sq_eq_zero_iff.mp hsq
      exact Nat.cast_injective (sub_eq_zero.mp hsub)
    · rintro rfl
      simp
  · constructor
    · intro habs
      have hsub : (x : ℝ) - y = 0 := abs_eq_zero.mp habs
      exact Nat.cast_injective (sub_eq_zero.mp hsub)
    · rintro rfl
      simp

/-- Symmetry `(D2)` for `ex1Dist`. -/
lemma ex1Dist_symm (x y : ℕ) : ex1Dist x y = ex1Dist y x := by
  simp only [ex1Dist_apply, and_comm]
  split_ifs
  · ring
  · exact abs_sub_comm _ _

/-- `ex1Dist` violates the triangle inequality at $(1, 2, 3)$:
$D(1, 3) = 4 > 1 + 1 = D(1, 2) + D(2, 3)$. -/
theorem ex1Dist_not_triangle :
    ex1Dist 1 2 + ex1Dist 2 3 < ex1Dist 1 3 := by
  simp only [ex1Dist_apply]
  norm_num

/-- `ex1Dist` is not a standard metric ($K = 1$ metric type) on $\mathbb{N}$. -/
theorem ex1Dist_not_isMetricType_one :
    ¬ Metric.IsMetricType 1 ex1Dist := by
  intro hd
  have htri := hd.triangle 1 3 2
  rw [one_mul] at htri
  linarith [ex1Dist_not_triangle]

private lemma int_abs_le_sq (z : ℤ) : |(z : ℝ)| ≤ (z : ℝ) ^ 2 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
    calc
      |(z : ℝ)| ≤ |(z : ℝ)| * |(z : ℝ)| := le_mul_of_one_le_right (abs_nonneg _) h1
      _ = |(z : ℝ)| ^ 2 := (sq _).symm
      _ = (z : ℝ) ^ 2 := sq_abs (z : ℝ)

private lemma nat_abs_sub_le_ex1Dist (a b : ℕ) : |(a : ℝ) - b| ≤ ex1Dist a b := by
  rw [ex1Dist_apply]
  split_ifs
  · have hab := int_abs_le_sq ((a : ℤ) - b)
    simpa using hab
  · exact le_rfl

private lemma nat_abs_sub_le_chain_sum_aux :
    ∀ (m : ℕ) (u : Fin (m + 2) → ℕ),
      |(u ⟨0, by omega⟩ : ℝ) - u ⟨m + 1, by omega⟩| ≤
        ∑ i : Fin (m + 1), |(u ⟨i.1, by omega⟩ : ℝ) - u ⟨i.1 + 1, by omega⟩|
  | 0, u => by
    rw [Fin.sum_univ_one]
    rfl
  | m + 1, u => by
    have hih := nat_abs_sub_le_chain_sum_aux m (fun i ↦ u ⟨i.1, by omega⟩)
    rw [Fin.sum_univ_castSucc]
    have htri : |(u ⟨0, by omega⟩ : ℝ) - u ⟨m + 2, by omega⟩| ≤
        |(u ⟨0, by omega⟩ : ℝ) - u ⟨m + 1, by omega⟩| +
          |(u ⟨m + 1, by omega⟩ : ℝ) - u ⟨m + 2, by omega⟩| := by
      have heq : (u ⟨0, by omega⟩ : ℝ) - u ⟨m + 2, by omega⟩ =
          ((u ⟨0, by omega⟩ : ℝ) - u ⟨m + 1, by omega⟩) +
            ((u ⟨m + 1, by omega⟩ : ℝ) - u ⟨m + 2, by omega⟩) := by ring
      rw [heq]
      exact abs_add_le _ _
    have hcast :
        (∑ i : Fin (m + 1),
          |(u ⟨(Fin.castSucc i).1, by omega⟩ : ℝ) -
            u ⟨(Fin.castSucc i).1 + 1, by omega⟩|) =
        ∑ i : Fin (m + 1), |(u ⟨i.1, by omega⟩ : ℝ) - u ⟨i.1 + 1, by omega⟩| := rfl
    have hlast : |(u ⟨(Fin.last (m + 1)).1, by omega⟩ : ℝ) -
        u ⟨(Fin.last (m + 1)).1 + 1, by omega⟩| =
        |(u ⟨m + 1, by omega⟩ : ℝ) - u ⟨m + 2, by omega⟩| := by
      simp
    have hih' : |(u ⟨0, by omega⟩ : ℝ) - u ⟨m + 1, by omega⟩| ≤
        ∑ i : Fin (m + 1), |(u ⟨i.1, by omega⟩ : ℝ) - u ⟨i.1 + 1, by omega⟩| := hih
    linarith

/-- Polygonal chain bound for `ex1Dist`: along every finite chain $(u_i)_{i=1}^N$ ($N \ge 2$)
from $x$ to $y$, $D(x, y) \le 3 \sum_{i=1}^{N-1} D(u_i, u_{i+1})$, proved via the index
partition $I = \{i \mid u_i \le 3 \land u_{i+1} \le 3\}$ and $J = I^c$. -/
theorem ex1Dist_chain_bound (x y : ℕ) (N : ℕ) (hN : 2 ≤ N) (u : Fin N → ℕ)
    (hx : u ⟨0, by omega⟩ = x) (hy : u ⟨N - 1, by omega⟩ = y) :
    ex1Dist x y ≤
      3 * ∑ i : Fin (N - 1), ex1Dist (u ⟨i.1, by omega⟩) (u ⟨i.1 + 1, by omega⟩) := by
  classical
  let p : Fin (N - 1) → Prop := fun i ↦ u ⟨i.1, by omega⟩ ≤ 3 ∧ u ⟨i.1 + 1, by omega⟩ ≤ 3
  let I : Finset (Fin (N - 1)) := Finset.univ.filter p
  let J : Finset (Fin (N - 1)) := Finset.univ.filter (fun i ↦ ¬ p i)
  have hpart_abs :
      (∑ i : Fin (N - 1), |(u ⟨i.1, by omega⟩ : ℝ) - u ⟨i.1 + 1, by omega⟩|) =
        (∑ i ∈ I, |(u ⟨i.1, by omega⟩ : ℝ) - u ⟨i.1 + 1, by omega⟩|) +
          (∑ j ∈ J, |(u ⟨j.1, by omega⟩ : ℝ) - u ⟨j.1 + 1, by omega⟩|) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ p _).symm
  have hpart_D :
      (∑ i : Fin (N - 1), ex1Dist (u ⟨i.1, by omega⟩) (u ⟨i.1 + 1, by omega⟩)) =
        (∑ i ∈ I, ((u ⟨i.1, by omega⟩ : ℝ) - u ⟨i.1 + 1, by omega⟩) ^ 2) +
          (∑ j ∈ J, |(u ⟨j.1, by omega⟩ : ℝ) - u ⟨j.1 + 1, by omega⟩|) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p
      (fun i ↦ ex1Dist (u ⟨i.1, by omega⟩) (u ⟨i.1 + 1, by omega⟩))]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hpi : p i := (Finset.mem_filter.mp hi).2
      rw [ex1Dist_apply]
      split_ifs with h
      · rfl
      · exact False.elim (h hpi)
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hpj : ¬ p j := (Finset.mem_filter.mp hj).2
      rw [ex1Dist_apply]
      split_ifs with h
      · exact False.elim (hpj h)
      · rfl
  have hI_le :
      (∑ i ∈ I, |(u ⟨i.1, by omega⟩ : ℝ) - u ⟨i.1 + 1, by omega⟩|) ≤
        (∑ i ∈ I, ((u ⟨i.1, by omega⟩ : ℝ) - u ⟨i.1 + 1, by omega⟩) ^ 2) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hpi : p i := (Finset.mem_filter.mp hi).2
    have hle := nat_abs_sub_le_ex1Dist (u ⟨i.1, by omega⟩) (u ⟨i.1 + 1, by omega⟩)
    rw [ex1Dist_apply] at hle
    split_ifs at hle with h
    · exact hle
    · exact False.elim (h hpi)
  have habs_chain : |(x : ℝ) - y| ≤
      ∑ i : Fin (N - 1), ex1Dist (u ⟨i.1, by omega⟩) (u ⟨i.1 + 1, by omega⟩) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
    have h1 := nat_abs_sub_le_chain_sum_aux m u
    have h0 : u ⟨0, by omega⟩ = x := hx
    have hlast : u ⟨m + 1, by omega⟩ = y := hy
    rw [h0, hlast] at h1
    have hsum_eq :
        (∑ i : Fin (m + 2 - 1), |(u ⟨i.1, by omega⟩ : ℝ) - u ⟨i.1 + 1, by omega⟩|) =
          ∑ i : Fin (m + 1), |(u ⟨i.1, by omega⟩ : ℝ) - u ⟨i.1 + 1, by omega⟩| := rfl
    linarith
  have hsum_nn : 0 ≤ ∑ i : Fin (N - 1), ex1Dist (u ⟨i.1, by omega⟩) (u ⟨i.1 + 1, by omega⟩) :=
    Finset.sum_nonneg fun i _ ↦ ex1Dist_nonneg _ _
  rw [ex1Dist_apply]
  split_ifs with hxy
  · have hbound3 : |(x : ℝ) - y| ≤ 3 := by
      have hx3 : (x : ℝ) ≤ 3 := by exact_mod_cast hxy.1
      have hy3 : (y : ℝ) ≤ 3 := by exact_mod_cast hxy.2
      have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
      have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y
      rw [abs_le]
      constructor <;> linarith
    have hsq : ((x : ℝ) - y) ^ 2 ≤ 3 * |(x : ℝ) - y| := by
      calc
        ((x : ℝ) - y) ^ 2 = |(x : ℝ) - y| ^ 2 := (sq_abs _).symm
        _ = |(x : ℝ) - y| * |(x : ℝ) - y| := sq _
        _ ≤ 3 * |(x : ℝ) - y| := mul_le_mul_of_nonneg_right hbound3 (abs_nonneg _)
    linarith
  · linarith

/-- `ex1Dist` is an $\mathcal{F}$-metric on $\mathbb{N}$ with witness $(t \mapsto \ln t, \ln 3)$. -/
theorem ex1Dist_isFMetricWith :
    FMetric.IsFMetricWith FMetric.logControl (Real.log 3) ex1Dist := by
  refine isFMetricWith_iff_polygonalChain.mpr
    ⟨FMetric.isControlFunction_log, Real.log_nonneg (by norm_num), ex1Dist_nonneg,
      ex1Dist_eq_zero_iff, ex1Dist_symm, fun x y N hN u hx hy hxy ↦ ?_⟩
  simp only [FMetric.logControl_apply]
  have hchain := ex1Dist_chain_bound x y N hN u hx hy
  set S : ℝ := ∑ i : Fin (N - 1), ex1Dist (u ⟨i.1, by omega⟩) (u ⟨i.1 + 1, by omega⟩)
  have hS_pos : 0 < S := by linarith
  calc
    Real.log (ex1Dist x y) ≤ Real.log (3 * S) := Real.log_le_log hxy hchain
    _ = Real.log 3 + Real.log S := Real.log_mul (by norm_num) hS_pos.ne'
    _ = Real.log S + Real.log 3 := add_comm _ _

/-- `ex1Dist` is an $\mathcal{F}$-metric on $\mathbb{N}$. -/
theorem ex1Dist_isFMetric : FMetric.IsFMetric ex1Dist :=
  ex1Dist_isFMetricWith.isFMetric

end ExampleOne

/-! ### Example 2.2, Remark 2.1, and Example 2.3: $s$-Relaxed$_p$ and Bounded $2$-Metrics -/

section SRelaxedAndTwoMetric

variable {X : Type*}

/-- Definition of an $s$-relaxed$_p$ metric with constant $K \ge 1$:
$d$ satisfies `(D1)`, `(D2)`, and $d(x, y) \le K \sum_{i=1}^{N-1} d(u_i, u_{i+1})$ along every
finite polygonal chain $(u_i)_{i=1}^N$ ($N \ge 2$) from $x$ to $y$. -/
def IsSRelaxedPMetric (K : ℝ) (d : X → X → ℝ) : Prop :=
  1 ≤ K ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
    (∀ x y, d x y = d y x) ∧
    ∀ (x y : X) (N : ℕ) (hN : 2 ≤ N) (u : Fin N → X),
      u ⟨0, by omega⟩ = x → u ⟨N - 1, by omega⟩ = y →
        d x y ≤ K * ∑ i : Fin (N - 1), d (u ⟨i.1, by omega⟩) (u ⟨i.1 + 1, by omega⟩)

/-- Definitional unfolding of `IsSRelaxedPMetric`. -/
lemma isSRelaxedPMetric_def (K : ℝ) (d : X → X → ℝ) :
    IsSRelaxedPMetric K d =
      (1 ≤ K ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
        (∀ x y, d x y = d y x) ∧
        ∀ (x y : X) (N : ℕ) (hN : 2 ≤ N) (u : Fin N → X),
          u ⟨0, by omega⟩ = x → u ⟨N - 1, by omega⟩ = y →
            d x y ≤ K * ∑ i : Fin (N - 1), d (u ⟨i.1, by omega⟩) (u ⟨i.1 + 1, by omega⟩)) :=
  rfl

private lemma exists_fin_chain_of_list_gen (d : X → X → ℝ) (y : X) :
    ∀ (zs : List X) (x : X),
      ∃ (N : ℕ) (hN : 2 ≤ N) (u : Fin N → X),
        u ⟨0, by omega⟩ = x ∧ u ⟨N - 1, by omega⟩ = y ∧
          (∑ i : Fin (N - 1), d (u ⟨i.1, by omega⟩) (u ⟨i.1 + 1, by omega⟩)) =
            QuasiUniformity.chainSum d x zs y
  | [], x => by
    refine ⟨2, le_rfl, fun i ↦ if i.1 = 0 then x else y, rfl, rfl, ?_⟩
    rw [Fin.sum_univ_one, QuasiUniformity.chainSum_nil]
    rfl
  | z :: zs, x => by
    obtain ⟨N', hN', u', hx', hy', hsum'⟩ := exists_fin_chain_of_list_gen d y zs z
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN'
    let u : Fin (m + 3) → X := fun i ↦ if i.1 = 0 then x else u' ⟨i.1 - 1, by omega⟩
    refine ⟨m + 3, by omega, u, rfl, ?_, ?_⟩
    · have hy'' : u' ⟨m + 1, by omega⟩ = y := hy'
      change u' ⟨m + 1, by omega⟩ = y
      exact hy''
    · rw [QuasiUniformity.chainSum_cons, ← hsum']
      change (∑ i : Fin (m + 2), d (u ⟨i.1, by omega⟩) (u ⟨i.1 + 1, by omega⟩)) =
        d x z + ∑ i : Fin (m + 1), d (u' ⟨i.1, by omega⟩) (u' ⟨i.1 + 1, by omega⟩)
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, zero_add]
      have h0 : u ⟨0, by omega⟩ = x := rfl
      have h1 : u ⟨1, by omega⟩ = z := hx'
      rw [h0, h1]
      congr 1

private lemma exists_list_chain_of_fin_gen (d : X → X → ℝ) :
    ∀ (m : ℕ) (u : Fin (m + 2) → X),
      ∃ zs : List X,
        QuasiUniformity.chainSum d (u ⟨0, by omega⟩) zs (u ⟨m + 1, by omega⟩) =
          ∑ i : Fin (m + 1), d (u ⟨i.1, by omega⟩) (u ⟨i.1 + 1, by omega⟩)
  | 0, u => by
    refine ⟨[], ?_⟩
    rw [QuasiUniformity.chainSum_nil, Fin.sum_univ_one]
    rfl
  | m + 1, u => by
    obtain ⟨zs, hzs⟩ := exists_list_chain_of_fin_gen d m (fun j ↦ u ⟨j.1 + 1, by omega⟩)
    refine ⟨u ⟨1, by omega⟩ :: zs, ?_⟩
    rw [QuasiUniformity.chainSum_cons, hzs]
    symm
    rw [Fin.sum_univ_succ]
    rfl

/-- Equivalence between `IsSRelaxedPMetric K d` and `1 ≤ K ∧ Metric.IsMetricType K d`. -/
theorem isSRelaxedPMetric_iff_isMetricType {K : ℝ} {d : X → X → ℝ} :
    IsSRelaxedPMetric K d ↔ 1 ≤ K ∧ Metric.IsMetricType K d := by
  rw [isSRelaxedPMetric_def, Metric.isMetricType_iff_axioms]
  refine ⟨fun ⟨hK, hnn, hzero, hsymm, hchain⟩ ↦ ⟨hK, lt_of_lt_of_le zero_lt_one hK, hnn,
    hzero, hsymm, fun x y zs ↦ ?_⟩,
    fun ⟨hK, _, hnn, hzero, hsymm, hchain⟩ ↦ ⟨hK, hnn, hzero, hsymm,
      fun x y N hN u hx hy ↦ ?_⟩⟩
  · obtain ⟨N, hN, u, hx, hy, hsum⟩ := exists_fin_chain_of_list_gen d y zs x
    rw [← hsum]
    exact hchain x y N hN u hx hy
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
    obtain ⟨zs, hzs⟩ := exists_list_chain_of_fin_gen d m u
    have h0 : u ⟨0, by omega⟩ = x := hx
    have h1 : u ⟨m + 1, by omega⟩ = y := hy
    rcases h0 with rfl
    rcases h1 with rfl
    change d (u ⟨0, by omega⟩) (u ⟨m + 1, by omega⟩) ≤
      K * ∑ i : Fin (m + 1), d (u ⟨i.1, by omega⟩) (u ⟨i.1 + 1, by omega⟩)
    rw [← hzs]
    exact hchain (u ⟨0, by omega⟩) (u ⟨m + 1, by omega⟩) zs

/-- Any $s$-relaxed$_p$ metric with constant $K \ge 1$ satisfies `(D3)` with $f(t) = \ln t$ and
$\alpha = \ln K$, and hence is an $\mathcal{F}$-metric. -/
theorem IsSRelaxedPMetric.isFMetricWith {K : ℝ} {d : X → X → ℝ} (hd : IsSRelaxedPMetric K d) :
    FMetric.IsFMetricWith FMetric.logControl (Real.log K) d := by
  obtain ⟨hK, hnn, hzero, hsymm, hchain⟩ := hd
  refine isFMetricWith_iff_polygonalChain.mpr
    ⟨FMetric.isControlFunction_log, Real.log_nonneg hK, hnn, hzero, hsymm,
      fun x y N hN u hx hy hxy ↦ ?_⟩
  simp only [FMetric.logControl_apply]
  set S : ℝ := ∑ i : Fin (N - 1), d (u ⟨i.1, by omega⟩) (u ⟨i.1 + 1, by omega⟩)
  have hbound : d x y ≤ K * S := hchain x y N hN u hx hy
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hS_pos : 0 < S := by
    rcases lt_or_ge 0 S with hS_pos | hS0
    · exact hS_pos
    · have hKS : K * S ≤ 0 := (mul_le_mul_of_nonneg_left hS0 hK_pos.le).trans_eq (mul_zero K)
      exact absurd (hxy.trans_le (hbound.trans hKS)) (lt_irrefl 0)
  calc
    Real.log (d x y) ≤ Real.log (K * S) := Real.log_le_log hxy hbound
    _ = Real.log K + Real.log S := Real.log_mul hK_pos.ne' hS_pos.ne'
    _ = Real.log S + Real.log K := add_comm _ _

/-- Any $s$-relaxed$_p$ metric with constant $K \ge 1$ is an $\mathcal{F}$-metric. -/
theorem IsSRelaxedPMetric.isFMetric {K : ℝ} {d : X → X → ℝ} (hd : IsSRelaxedPMetric K d) :
    FMetric.IsFMetric d :=
  hd.isFMetricWith.isFMetric

/-- `ex1Dist` is an $s$-relaxed$_p$ metric on $\mathbb{N}$ with constant $K = 3$. -/
theorem ex1Dist_isSRelaxedPMetric_three :
    IsSRelaxedPMetric 3 ex1Dist :=
  ⟨by norm_num, ex1Dist_nonneg, ex1Dist_eq_zero_iff, ex1Dist_symm, ex1Dist_chain_bound⟩

/-- For every bounded $2$-metric $\sigma$ on $X$, the supremum distance
$D_\sigma(x, y) = \sup_{a \in X} \sigma(a, x, y)$ is an $s$-relaxed$_p$ metric with $K = 2$. -/
theorem boundedTwoMetric_isSRelaxedPMetric_two {σ : X → X → X → ℝ}
    (hσ : FMetric.IsBoundedTwoMetric σ) :
    IsSRelaxedPMetric 2 (FMetric.twoMetricSupDist σ) :=
  isSRelaxedPMetric_iff_isMetricType.mpr ⟨by norm_num, hσ.isMetricType_two_twoMetricSupDist⟩

/-- For every bounded $2$-metric $\sigma$ on $X$, the supremum distance $D_\sigma$ is an
$\mathcal{F}$-metric. -/
theorem boundedTwoMetric_isFMetric {σ : X → X → X → ℝ}
    (hσ : FMetric.IsBoundedTwoMetric σ) :
    FMetric.IsFMetric (FMetric.twoMetricSupDist σ) :=
  hσ.isFMetric_twoMetricSupDist

end SRelaxedAndTwoMetric

/-! ### Example 2.4 and Remark 2.2: Exponential $\mathcal{F}$-Metric on $\mathbb{N}$ -/

section ExampleTwo

/-- Exponential distance on $\mathbb{N}$ defined by $D(x, y) = \exp(|x - y|)$ for $x \ne y$ and
$D(x, x) = 0$. -/
noncomputable def ex2Dist (x y : ℕ) : ℝ :=
  if x = y then 0 else Real.exp |(x : ℝ) - y|

/-- Definitional unfolding of `ex2Dist`. -/
lemma ex2Dist_def (x y : ℕ) :
    ex2Dist x y = if x = y then 0 else Real.exp |(x : ℝ) - y| := rfl

/-- Pointwise evaluation of `ex2Dist`. -/
@[simp, grind =]
lemma ex2Dist_apply (x y : ℕ) :
    ex2Dist x y = if x = y then 0 else Real.exp |(x : ℝ) - y| := rfl

/-- Nonnegativity of `ex2Dist`. -/
lemma ex2Dist_nonneg (x y : ℕ) : 0 ≤ ex2Dist x y := by
  rw [ex2Dist_apply]
  split_ifs <;> positivity

/-- Point separation `(D1)` for `ex2Dist`. -/
lemma ex2Dist_eq_zero_iff (x y : ℕ) : ex2Dist x y = 0 ↔ x = y := by
  rw [ex2Dist_apply]
  split_ifs with h
  · simp [h]
  · constructor
    · intro hexp
      exact False.elim ((Real.exp_pos _).ne' hexp)
    · intro hxy
      exact False.elim (h hxy)

/-- Symmetry `(D2)` for `ex2Dist`. -/
lemma ex2Dist_symm (x y : ℕ) : ex2Dist x y = ex2Dist y x := by
  rw [ex2Dist_apply, ex2Dist_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 h1.symm)
  · exact False.elim (h1 h2.symm)
  · exact congrArg Real.exp (abs_sub_comm (x : ℝ) y)

/-- For distinct points $x \ne y$ in $\mathbb{N}$, `ex2Dist x y ≥ 1`. -/
lemma ex2Dist_one_le_of_ne {x y : ℕ} (hxy : x ≠ y) : 1 ≤ ex2Dist x y := by
  rw [ex2Dist_apply]
  split_ifs with h
  · exact False.elim (hxy h)
  · exact Real.one_le_exp_iff.mpr (abs_nonneg _)

private lemma ex2Dist_two_mul (n : ℕ) (hn : 1 ≤ n) :
    ex2Dist (2 * n) 0 = Real.exp n * Real.exp n := by
  have hne : 2 * n ≠ 0 := by omega
  rw [ex2Dist_apply]
  split_ifs with h
  · exact False.elim (hne h)
  · have hnn : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ) - (0 : ℕ) := by
      have hle : ((0 : ℕ) : ℝ) ≤ (2 * n : ℕ) := by exact_mod_cast (by omega : 0 ≤ 2 * n)
      linarith
    have habs : |((2 * n : ℕ) : ℝ) - (0 : ℕ)| = (n : ℝ) + n := by
      rw [abs_of_nonneg hnn]
      push_cast
      ring
    rw [habs, Real.exp_add]

private lemma ex2Dist_step_n (n : ℕ) (hn : 1 ≤ n) :
    ex2Dist (2 * n) n = Real.exp n := by
  have hne : 2 * n ≠ n := by omega
  rw [ex2Dist_apply]
  split_ifs with h
  · exact False.elim (hne h)
  · have hnn : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ) - n := by
      have hle : (n : ℝ) ≤ (2 * n : ℕ) := by exact_mod_cast (by omega : n ≤ 2 * n)
      linarith
    have habs : |((2 * n : ℕ) : ℝ) - n| = n := by
      rw [abs_of_nonneg hnn]
      push_cast
      ring
    rw [habs]

private lemma ex2Dist_n_zero (n : ℕ) (hn : 1 ≤ n) :
    ex2Dist n 0 = Real.exp n := by
  have hne : n ≠ 0 := by omega
  rw [ex2Dist_apply]
  split_ifs with h
  · exact False.elim (hne h)
  · have hnn : (0 : ℝ) ≤ (n : ℝ) - (0 : ℕ) := by
      have hle : ((0 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : 0 ≤ n)
      linarith
    have habs : |(n : ℝ) - (0 : ℕ)| = n := by
      rw [abs_of_nonneg hnn]
      simp
    rw [habs]

private lemma not_forall_exp_le (C : ℝ) : ¬ ∀ n : ℕ, 1 ≤ n → Real.exp n ≤ C := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (Real.tendsto_exp_atTop.eventually (eventually_gt_atTop C))
  let k : ℕ := Nat.ceil (max N 1)
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by
    intro hk0
    have hle : max N 1 ≤ (k : ℝ) := Nat.le_ceil _
    rw [hk0, Nat.cast_zero] at hle
    linarith [le_max_right N 1])
  have hkN : N ≤ (k : ℝ) := (le_max_left N 1).trans (Nat.le_ceil (max N 1))
  linarith [h k hk1, hN (k : ℝ) hkN]

/-- `ex2Dist` is not an $s$-relaxed$_p$ metric on $\mathbb{N}$ for any $K \ge 1$. -/
theorem ex2Dist_not_isSRelaxedPMetric (K : ℝ) : ¬ IsSRelaxedPMetric K ex2Dist := by
  intro hK
  obtain ⟨_, hmt⟩ := isSRelaxedPMetric_iff_isMetricType.mp hK
  refine not_forall_exp_le (2 * K) fun n hn ↦ ?_
  have htri := hmt.triangle (2 * n) 0 n
  rw [ex2Dist_two_mul n hn, ex2Dist_step_n n hn, ex2Dist_n_zero n hn] at htri
  have hexp_pos : 0 < Real.exp n := Real.exp_pos n
  have hmul : Real.exp n * Real.exp n ≤ (2 * K) * Real.exp n := by linarith
  exact le_of_mul_le_mul_right hmul hexp_pos

/-- `ex2Dist` is not a $b$-metric on $\mathbb{N}$ for any constant $K \in \mathbb{R}$. -/
theorem ex2Dist_not_isBMetric (K : ℝ) : ¬ BMetric.IsBMetric K ex2Dist := by
  intro hK
  refine not_forall_exp_le (2 * K) fun n hn ↦ ?_
  have htri := hK.triangle (2 * n) 0 n
  rw [ex2Dist_two_mul n hn, ex2Dist_step_n n hn, ex2Dist_n_zero n hn] at htri
  have hexp_pos : 0 < Real.exp n := Real.exp_pos n
  have hmul : Real.exp n * Real.exp n ≤ (2 * K) * Real.exp n := by linarith
  exact le_of_mul_le_mul_right hmul hexp_pos

private lemma one_le_chainSum_ex2Dist :
    ∀ (zs : List ℕ) (x y : ℕ), x ≠ y → 1 ≤ QuasiUniformity.chainSum ex2Dist x zs y
  | [], x, y, hxy => by
    rw [QuasiUniformity.chainSum_nil]
    exact ex2Dist_one_le_of_ne hxy
  | z :: zs, x, y, hxy => by
    rw [QuasiUniformity.chainSum_cons]
    by_cases hxz : x = z
    · subst hxz
      rw [ex2Dist_apply]
      split_ifs with h
      · rw [zero_add]
        exact one_le_chainSum_ex2Dist zs x y hxy
      · exact False.elim (h rfl)
    · have h1 : 1 ≤ ex2Dist x z := ex2Dist_one_le_of_ne hxz
      have h2 : 0 ≤ QuasiUniformity.chainSum ex2Dist z zs y :=
        QuasiUniformity.chainSum_nonneg ex2Dist_nonneg z zs y
      linarith

/-- `ex2Dist` is an $\mathcal{F}$-metric on $\mathbb{N}$ with witness $(t \mapsto -1/t, 1)$. -/
theorem ex2Dist_isFMetricWith :
    FMetric.IsFMetricWith FMetric.negInvControl 1 ex2Dist := by
  refine ⟨FMetric.isControlFunction_neg_inv, zero_le_one, ex2Dist_nonneg,
    ex2Dist_eq_zero_iff, ex2Dist_symm, fun x y zs hxy ↦ ?_⟩
  have hne : x ≠ y := (ex2Dist_eq_zero_iff x y).not.mp hxy.ne'
  have hS1 : 1 ≤ QuasiUniformity.chainSum ex2Dist x zs y :=
    one_le_chainSum_ex2Dist zs x y hne
  have hS_pos : 0 < QuasiUniformity.chainSum ex2Dist x zs y := lt_of_lt_of_le zero_lt_one hS1
  have hinv_le : 1 / QuasiUniformity.chainSum ex2Dist x zs y ≤ 1 :=
    div_le_one_of_le₀ hS1 hS_pos.le
  simp only [FMetric.negInvControl_apply, neg_div]
  have hneg_lt : -(1 / ex2Dist x y) < 0 := neg_neg_of_pos (one_div_pos.mpr hxy)
  linarith

/-- `ex2Dist` is an $\mathcal{F}$-metric on $\mathbb{N}$. -/
theorem ex2Dist_isFMetric : FMetric.IsFMetric ex2Dist :=
  ex2Dist_isFMetricWith.isFMetric

end ExampleTwo

/-! ### Proposition 2.1: A $b$-Metric Space That Is Not an $\mathcal{F}$-Metric Space -/

section PropositionOne

/-- Squared Euclidean distance $d(x, y) = (x - y)^2$ on the closed unit interval $[0, 1]$. -/
def unitIntervalSqDist (x y : Set.Icc (0 : ℝ) 1) : ℝ :=
  ((x : ℝ) - y) ^ 2

/-- Definitional unfolding of `unitIntervalSqDist`. -/
lemma unitIntervalSqDist_def (x y : Set.Icc (0 : ℝ) 1) :
    unitIntervalSqDist x y = ((x : ℝ) - y) ^ 2 := rfl

/-- Pointwise evaluation of `unitIntervalSqDist`. -/
@[simp, grind =]
lemma unitIntervalSqDist_apply (x y : Set.Icc (0 : ℝ) 1) :
    unitIntervalSqDist x y = ((x : ℝ) - y) ^ 2 := rfl

/-- `unitIntervalSqDist` is a $b$-metric on $[0, 1]$ with constant $K = 2$. -/
theorem unitIntervalSqDist_isBMetric :
    BMetric.IsBMetric 2 unitIntervalSqDist := by
  rw [BMetric.isBMetric_iff]
  refine ⟨by norm_num, fun x y ↦ sq_nonneg _, fun x y ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩,
    fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · exact Subtype.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp h))
  · subst h
    simp
  · simp only [unitIntervalSqDist_apply]
    ring
  · simp only [unitIntervalSqDist_apply]
    nlinarith [sq_nonneg ((x : ℝ) + y - 2 * z)]

/-- `unitIntervalSqDist` on $[0, 1]$ is not an $\mathcal{F}$-metric for any
$(f, \alpha) \in \mathcal{F} \times [0, +\infty)$. -/
theorem unitIntervalSqDist_not_isFMetric :
    ¬ FMetric.IsFMetric unitIntervalSqDist := by
  rintro ⟨f, α, hf⟩
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let x₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have h01 : unitIntervalSqDist x₀ x₁ = 1 := by
    simp [x₀, x₁]
  have hpos01 : 0 < unitIntervalSqDist x₀ x₁ := by
    rw [h01]
    exact zero_lt_one
  have hbound : ∀ k : ℕ, f 1 ≤ f (1 / ((k : ℝ) + 1)) + α := by
    intro k
    let denom : ℝ := (k : ℝ) + 1
    have hdenom : 0 < denom := by positivity
    let u : Fin (k + 2) → Set.Icc (0 : ℝ) 1 := fun i ↦
      ⟨(i.1 : ℝ) / denom, by positivity,
        div_le_one_of_le₀ (by
          have hi : i.1 ≤ k + 1 := Nat.lt_succ_iff.mp i.2
          change (i.1 : ℝ) ≤ (k : ℝ) + 1
          exact_mod_cast hi) hdenom.le⟩
    have hu0 : u ⟨0, by omega⟩ = x₀ := by
      ext
      simp [u, x₀]
    have hu1 : u ⟨k + 1, by omega⟩ = x₁ := by
      ext
      simp [u, x₁, denom, div_self hdenom.ne']
    have hchain := hf.chain_le_fin (N := k + 2) (by omega) u hu0 hu1 hpos01
    have hsum :
        (∑ i : Fin (k + 2 - 1),
          unitIntervalSqDist (u ⟨i.1, by omega⟩) (u ⟨i.1 + 1, by omega⟩)) =
        1 / denom := by
      have hterm : ∀ i : Fin (k + 2 - 1),
          unitIntervalSqDist (u ⟨i.1, by omega⟩) (u ⟨i.1 + 1, by omega⟩) =
            (1 / denom) ^ 2 := by
        intro i
        simp only [unitIntervalSqDist_apply, u]
        push_cast
        ring
      simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hcard : ((k + 2 - 1 : ℕ) : ℝ) = denom := by
        have hsub : k + 2 - 1 = k + 1 := by omega
        rw [hsub]
        push_cast [denom]
        ring
      rw [hcard]
      field_simp
    rwa [h01, hsum] at hchain
  let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have ht_pos : ∀ k, 0 < t k := fun k ↦ by positivity
  have hbot : Tendsto (f ∘ t) atTop atBot :=
    hf.isControlFunction.tendsto_atBot_of_tendsto_zero ht_pos
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hbot.eventually (eventually_lt_atBot (f 1 - α)))
  have hN1 := hbound N
  have hN2 : f (t N) < f 1 - α := hN N le_rfl
  linarith

/-- Witness showing there exists a $b$-metric space (namely $([0, 1], (x - y)^2)$ with $K = 2$)
that is not an $\mathcal{F}$-metric space. -/
theorem bMetric_not_isFMetric_witness :
    BMetric.IsBMetric 2 unitIntervalSqDist ∧ ¬ FMetric.IsFMetric unitIntervalSqDist :=
  ⟨unitIntervalSqDist_isBMetric, unitIntervalSqDist_not_isFMetric⟩

end PropositionOne

end Papers.arxiv_1803_00240
