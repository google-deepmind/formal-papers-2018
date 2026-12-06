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

public import Mathlib.Order.Interval.Basic
public import Papers.arxiv_1811_07313.Defs

import Mathlib.Tactic

/-!
# Concrete Weak Partial ($b$-)Metric Spaces, Completeness, and Topological Counterexamples

This module formalizes the concrete distance spaces and counterexamples accompanying Sections 2–3 of
Tanzeela Kanwal and Azhar Hussain, *"Weak partial $b$-metric space and Nadler's theorem"*
(`arXiv:1811.07313v1`):

1. **Closed bounded real intervals**: `intervalMaxMinDist` on `NonemptyInterval ℝ` defined
   by $q([a, b], [c, d]) = \max\{b, d\} - \min\{a, c\}$, shown to be a Matthews strong partial
   metric (`isStrongPartialMetric_intervalMaxMinDist`) satisfying the ordinary triangle
   inequality (`intervalMaxMinDist_triangle`), refuting one-sided separation `(WP1)` on
   unrestricted intervals (`not_isWeakPartialMetric_intervalMaxMinDist`), and forming a weak
   partial metric on constant-length intervals
   (`isWeakPartialMetric_intervalMaxMinDist_constLength`).
2. **Nonnegative real spaces with $s = 2$**: `sqAddOneDist`
   ($\sigma(x, y) = |x - y|^2 + 1$) and `halfSqAddMaxDist`
   ($\sigma(x, y) = \frac{1}{2}|x - y|^2 + \max\{x, y\}$) on $\{r : \mathbb{R} // 0 \le r\}$,
   establishing `IsWeakPartialBMetric 2`, failure of `IsWeakPartialBMetric 1`, explicit formulas and
   `IsBMetric 2` for their symmetrizations $\sigma^s$, and completeness (`IsWeakPartialBComplete`).
3. **Symmetrization and double-limit counterexample on $\mathbb{N}$**:
   `hubWeakPartialMetric`, a complete weak partial ($b$-)metric space whose symmetrization
   $\sigma^s$ is not a $b$-metric for any constant $s \in \mathbb{R}$ and in which $x_n = n + 1$
   satisfies $\sigma^s(x_n, 0) \to 0$ while $\sigma(x_n, x_m)$ does not converge to $\sigma(0, 0)$.
4. **Topological closure counterexample on a depth-$2$ tree**: `treeWeakPartialMetric` on
   `Option (ℕ × ℕ)`, a complete weak partial ($b$-)metric space in which the root `none` lies in
   the `wpbTopology`-closure of `treeLeafSet` while
   $\sigma(\mathrm{none}, \text{treeLeafSet}) = 2 \ne 1 = \sigma(\mathrm{none}, \mathrm{none})$.

## Main declarations

- `Papers.arxiv_1811_07313.intervalMaxMinDist`,
  `Papers.arxiv_1811_07313.isStrongPartialMetric_intervalMaxMinDist`,
  `Papers.arxiv_1811_07313.intervalMaxMinDist_triangle`,
  `Papers.arxiv_1811_07313.not_isWeakPartialMetric_intervalMaxMinDist`,
  `Papers.arxiv_1811_07313.isWeakPartialMetric_intervalMaxMinDist_constLength`.
- `Papers.arxiv_1811_07313.sqAddOneDist`,
  `Papers.arxiv_1811_07313.isWeakPartialBMetric_two_sqAddOneDist`,
  `Papers.arxiv_1811_07313.not_isWeakPartialBMetric_one_sqAddOneDist`,
  `Papers.arxiv_1811_07313.symmDist_sqAddOneDist_eq`,
  `Papers.arxiv_1811_07313.isBMetric_two_symmDist_sqAddOneDist`,
  `Papers.arxiv_1811_07313.isWeakPartialBComplete_sqAddOneDist`.
- `Papers.arxiv_1811_07313.halfSqAddMaxDist`,
  `Papers.arxiv_1811_07313.isWeakPartialBMetric_two_halfSqAddMaxDist`,
  `Papers.arxiv_1811_07313.not_isWeakPartialBMetric_one_halfSqAddMaxDist`,
  `Papers.arxiv_1811_07313.symmDist_halfSqAddMaxDist_eq`,
  `Papers.arxiv_1811_07313.isBMetric_two_symmDist_halfSqAddMaxDist`,
  `Papers.arxiv_1811_07313.isWeakPartialBComplete_halfSqAddMaxDist`.
- `Papers.arxiv_1811_07313.hubWeakPartialMetric`,
  `Papers.arxiv_1811_07313.isWeakPartialMetric_hubWeakPartialMetric`,
  `Papers.arxiv_1811_07313.isWeakPartialBMetric_hubWeakPartialMetric`,
  `Papers.arxiv_1811_07313.isWeakPartialBComplete_hubWeakPartialMetric`,
  `Papers.arxiv_1811_07313.not_isBMetric_symmDist_hubWeakPartialMetric`,
  `Papers.arxiv_1811_07313.convergesTo_symmDist_succ_hubWeakPartialMetric`,
  `Papers.arxiv_1811_07313.not_tendsto_pair_succ_hubWeakPartialMetric`.
- `Papers.arxiv_1811_07313.treeWeakPartialMetric`,
  `Papers.arxiv_1811_07313.isWeakPartialMetric_treeWeakPartialMetric`,
  `Papers.arxiv_1811_07313.isWeakPartialBMetric_treeWeakPartialMetric`,
  `Papers.arxiv_1811_07313.isWeakPartialBComplete_treeWeakPartialMetric`,
  `Papers.arxiv_1811_07313.treeLeafSet`, `Papers.arxiv_1811_07313.nonempty_treeLeafSet`,
  `Papers.arxiv_1811_07313.mem_closure_wpbTopology_none_treeLeafSet`,
  `Papers.arxiv_1811_07313.ptSetDist_none_treeLeafSet_eq`,
  `Papers.arxiv_1811_07313.ptSetDist_none_treeLeafSet_ne_self`.

## Source correspondence

- `arXiv:1811.07313v1`, Section 2 (Example 2.1, lines 80–83): `intervalMaxMinDist`,
  `isStrongPartialMetric_intervalMaxMinDist`, `intervalMaxMinDist_triangle`,
  `not_isWeakPartialMetric_intervalMaxMinDist`,
  `isWeakPartialMetric_intervalMaxMinDist_constLength`.
- `arXiv:1811.07313v1`, Section 3 (Example 3.1(i)–(ii), lines 143–150): `sqAddOneDist`,
  `isWeakPartialBMetric_two_sqAddOneDist`, `not_isWeakPartialBMetric_one_sqAddOneDist`,
  `symmDist_sqAddOneDist_eq`, `isBMetric_two_symmDist_sqAddOneDist`,
  `isWeakPartialBComplete_sqAddOneDist`, `halfSqAddMaxDist`,
  `isWeakPartialBMetric_two_halfSqAddMaxDist`, `not_isWeakPartialBMetric_one_halfSqAddMaxDist`,
  `symmDist_halfSqAddMaxDist_eq`, `isBMetric_two_symmDist_halfSqAddMaxDist`,
  `isWeakPartialBComplete_halfSqAddMaxDist`.
- `arXiv:1811.07313v1`, Section 3 (Remark 3.1 and Eq. (1), lines 156–163):
  `hubWeakPartialMetric`, `isWeakPartialMetric_hubWeakPartialMetric`,
  `isWeakPartialBMetric_hubWeakPartialMetric`, `isWeakPartialBComplete_hubWeakPartialMetric`,
  `not_isBMetric_symmDist_hubWeakPartialMetric`,
  `convergesTo_symmDist_succ_hubWeakPartialMetric`,
  `not_tendsto_pair_succ_hubWeakPartialMetric`.
- `arXiv:1811.07313v1`, Sections 2–3 (Remark 2.1, Remark 3.2, lines 90–93, 175–178):
  `treeWeakPartialMetric`, `isWeakPartialMetric_treeWeakPartialMetric`,
  `isWeakPartialBMetric_treeWeakPartialMetric`, `isWeakPartialBComplete_treeWeakPartialMetric`,
  `treeLeafSet`, `nonempty_treeLeafSet`, `mem_closure_wpbTopology_none_treeLeafSet`,
  `ptSetDist_none_treeLeafSet_eq`, `ptSetDist_none_treeLeafSet_ne_self`.

## Implementation notes

See `README.md` (`## Formalization Notes`) for details on Example 2.1, Example 3.1(ii),
Remark 3.1 / Eq. (1), Remark 2.1, and Remark 3.2.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_1811_07313

/-! ### Closed Bounded Real Intervals -/

/-- The span distance $q([a, b], [c, d]) = \max\{b, d\} - \min\{a, c\}$ on nonempty closed bounded
real intervals `NonemptyInterval ℝ` (Section 2, Example 2.1, `main.tex:80-83`). -/
@[expose]
noncomputable def intervalMaxMinDist (I J : NonemptyInterval ℝ) : ℝ :=
  max I.snd J.snd - min I.fst J.fst

lemma intervalMaxMinDist_def (I J : NonemptyInterval ℝ) :
    intervalMaxMinDist I J = max I.snd J.snd - min I.fst J.fst := rfl

@[simp, grind =]
lemma intervalMaxMinDist_apply (I J : NonemptyInterval ℝ) :
    intervalMaxMinDist I J = max I.snd J.snd - min I.fst J.fst := rfl

private lemma intervalMaxMinDist_self (I : NonemptyInterval ℝ) :
    intervalMaxMinDist I I = I.snd - I.fst := by
  simp

/-- On `NonemptyInterval ℝ`, `intervalMaxMinDist` is a Matthews strong partial metric: it is
nonnegative, satisfies $(q(I, I) = q(I, J) \wedge q(J, J) = q(I, J)) \iff I = J$, obeys small
self-distance and symmetry, and satisfies $q(I, J) \le q(I, K) + q(K, J) - q(K, K)$
(repaired Section 2, Example 2.1). -/
theorem isStrongPartialMetric_intervalMaxMinDist : IsStrongPartialMetric intervalMaxMinDist := by
  refine isStrongPartialMetric_iff.mpr ⟨fun I J ↦ ?_, fun I J ↦ ?_, fun I J ↦ ?_, fun I J ↦ ?_,
    fun I J K ↦ ?_⟩
  · simp only [intervalMaxMinDist_apply]
    linarith [min_le_left I.fst J.fst, I.fst_le_snd, le_max_left I.snd J.snd]
  · constructor
    · rintro ⟨hI, hJ⟩
      simp only [intervalMaxMinDist_apply, max_self, min_self] at hI hJ
      have hIsnd : I.snd ≤ max I.snd J.snd := le_max_left _ _
      have hIfst : min I.fst J.fst ≤ I.fst := min_le_left _ _
      have hJsnd : J.snd ≤ max I.snd J.snd := le_max_right _ _
      have hJfst : min I.fst J.fst ≤ J.fst := min_le_right _ _
      exact NonemptyInterval.toProd_injective (Prod.ext (by linarith) (by linarith))
    · rintro rfl
      exact ⟨rfl, rfl⟩
  · simp only [intervalMaxMinDist_apply, max_self, min_self]
    linarith [le_max_left I.snd J.snd, min_le_left I.fst J.fst]
  · simp only [intervalMaxMinDist_apply, max_comm, min_comm]
  · simp only [intervalMaxMinDist_apply, max_self, min_self]
    have hmax : max I.snd J.snd + K.snd ≤ max I.snd K.snd + max K.snd J.snd := by
      rcases le_total I.snd J.snd with hIJ | hJI
      · rw [max_eq_right hIJ]
        linarith [le_max_right I.snd K.snd, le_max_right K.snd J.snd]
      · rw [max_eq_left hJI]
        linarith [le_max_left I.snd K.snd, le_max_left K.snd J.snd]
    have hmin : min I.fst K.fst + min K.fst J.fst ≤ min I.fst J.fst + K.fst := by
      rcases le_total I.fst J.fst with hIJ | hJI
      · rw [min_eq_left hIJ]
        linarith [min_le_left I.fst K.fst, min_le_left K.fst J.fst]
      · rw [min_eq_right hJI]
        linarith [min_le_right I.fst K.fst, min_le_right K.fst J.fst]
    linarith

/-- Ordinary triangle inequality for `intervalMaxMinDist` on `NonemptyInterval ℝ`. -/
theorem intervalMaxMinDist_triangle (I J K : NonemptyInterval ℝ) :
    intervalMaxMinDist I J ≤ intervalMaxMinDist I K + intervalMaxMinDist K J := by
  have htri := isStrongPartialMetric_intervalMaxMinDist.triangle I J K
  have hnn := isStrongPartialMetric_intervalMaxMinDist.nonneg K K
  linarith

/-- `intervalMaxMinDist` is not a weak partial metric on unrestricted `NonemptyInterval ℝ`, since
nested distinct intervals such as $[0, 3]$ and $[1, 2]$ violate one-sided separation
$q(I, I) = q(I, J) \iff I = J$ (refuting literal Section 2, Example 2.1). -/
theorem not_isWeakPartialMetric_intervalMaxMinDist : ¬ IsWeakPartialMetric intervalMaxMinDist := by
  intro h
  rw [isWeakPartialMetric_iff] at h
  let I : NonemptyInterval ℝ := ⟨(0, 3), by norm_num⟩
  let J : NonemptyInterval ℝ := ⟨(1, 2), by norm_num⟩
  have heq : intervalMaxMinDist I I = intervalMaxMinDist I J := by
    norm_num [intervalMaxMinDist_apply, I, J]
  have hIJ : I = J := (h.2.1 I J).mp heq
  have hfst : I.fst = J.fst := congrArg (fun K ↦ K.fst) hIJ
  norm_num [I, J] at hfst

/-- Restricted to closed bounded intervals of any fixed nonnegative length $L \ge 0$,
`intervalMaxMinDist` satisfies all axioms of a weak partial metric. -/
theorem isWeakPartialMetric_intervalMaxMinDist_constLength {L : ℝ} (hL : 0 ≤ L) :
    IsWeakPartialMetric
      (fun I J : {I : NonemptyInterval ℝ // I.snd - I.fst = L} ↦ intervalMaxMinDist I.1 J.1) := by
  refine isWeakPartialMetric_iff.mpr ⟨fun I J ↦ ?_, fun I J ↦ ?_,
    fun I J ↦ isStrongPartialMetric_intervalMaxMinDist.self_le I.1 J.1,
    fun I J ↦ isStrongPartialMetric_intervalMaxMinDist.symm I.1 J.1,
    fun I J K ↦ intervalMaxMinDist_triangle I.1 J.1 K.1⟩
  · calc
      0 ≤ L := hL
      _ = intervalMaxMinDist I.1 I.1 := by rw [intervalMaxMinDist_self, I.2]
      _ ≤ intervalMaxMinDist I.1 J.1 := isStrongPartialMetric_intervalMaxMinDist.self_le I.1 J.1
  · constructor
    · intro h1
      have h2 : intervalMaxMinDist J.1 J.1 = intervalMaxMinDist I.1 J.1 :=
        (intervalMaxMinDist_self J.1).trans
          (J.2.trans (I.2.symm.trans ((intervalMaxMinDist_self I.1).symm.trans h1)))
      exact Subtype.ext (isStrongPartialMetric_intervalMaxMinDist.self_eq_iff.mp ⟨h1, h2⟩)
    · rintro rfl
      rfl

/-! ### Nonnegative Real Weak Partial $b$-Metric Spaces with Constant $s = 2$ -/

private lemma isBMetric_two_sub_sq_nonnegReal :
    IsBMetric 2 (fun x y : {r : ℝ // 0 ≤ r} ↦ ((x : ℝ) - (y : ℝ)) ^ 2) := by
  refine isBMetric_iff.mpr ⟨by norm_num, fun x y ↦ sq_nonneg _, fun x y ↦ ?_, fun x y ↦ by ring,
    fun x y z ↦ ?_⟩
  · rw [sq_eq_zero_iff, sub_eq_zero, Subtype.ext_iff]
  · linarith [sq_nonneg (((x : ℝ) - (z : ℝ)) - ((z : ℝ) - (y : ℝ)))]

private lemma exists_tendsto_nonnegReal_of_cauchy_sq {x : ℕ → {r : ℝ // 0 ≤ r}}
    (hx : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ((x m : ℝ) - (x n : ℝ)) ^ 2 < ε) :
    ∃ l : {r : ℝ // 0 ≤ r}, Tendsto (fun n ↦ (x n : ℝ)) atTop (nhds (l : ℝ)) := by
  have hcauchy : CauchySeq (fun n ↦ (x n : ℝ)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases hx (ε ^ 2) (sq_pos_of_pos hε) with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    simpa [abs_of_pos hε] using sq_lt_sq.mp (hN m hm n hn)
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨l, hl⟩
  exact ⟨⟨l, ge_of_tendsto' hl fun n ↦ (x n).2⟩, hl⟩

/-- The shifted squared distance $\sigma(x, y) = |x - y|^2 + 1$ on $\mathbb{R}^+ = [0, \infty)$
(Section 3, Example 3.1 (i), `main.tex:145-146`). -/
@[expose]
noncomputable def sqAddOneDist (x y : {r : ℝ // 0 ≤ r}) : ℝ :=
  |(x : ℝ) - (y : ℝ)| ^ 2 + 1

lemma sqAddOneDist_def (x y : {r : ℝ // 0 ≤ r}) :
    sqAddOneDist x y = |(x : ℝ) - (y : ℝ)| ^ 2 + 1 := rfl

@[simp, grind =]
lemma sqAddOneDist_apply (x y : {r : ℝ // 0 ≤ r}) :
    sqAddOneDist x y = |(x : ℝ) - (y : ℝ)| ^ 2 + 1 := rfl

private lemma sqAddOneDist_eq_add_one :
    sqAddOneDist = fun x y : {r : ℝ // 0 ≤ r} ↦ ((x : ℝ) - (y : ℝ)) ^ 2 + 1 := by
  ext x y
  simp [sq_abs]

/-- On $[0, \infty)$, $\sigma(x, y) = |x - y|^2 + 1$ is a weak partial $b$-metric with constant
$s = 2$ (Section 3, Example 3.1 (i)). -/
theorem isWeakPartialBMetric_two_sqAddOneDist : IsWeakPartialBMetric 2 sqAddOneDist := by
  rw [sqAddOneDist_eq_add_one]
  exact isBMetric_two_sub_sq_nonnegReal.isWeakPartialBMetric_add_const zero_le_one

/-- On $[0, \infty)$, $\sigma(x, y) = |x - y|^2 + 1$ is not a weak partial $b$-metric with constant
$s = 1$. -/
theorem not_isWeakPartialBMetric_one_sqAddOneDist : ¬ IsWeakPartialBMetric 1 sqAddOneDist := by
  intro h
  let x : {r : ℝ // 0 ≤ r} := ⟨0, by norm_num⟩
  let y : {r : ℝ // 0 ≤ r} := ⟨4, by norm_num⟩
  let z : {r : ℝ // 0 ≤ r} := ⟨2, by norm_num⟩
  have htri := h.triangle x y z
  norm_num [sqAddOneDist_apply, x, y, z] at htri

/-- The symmetrized distance associated with `sqAddOneDist` equals $((x : \mathbb{R}) - y)^2$. -/
theorem symmDist_sqAddOneDist_eq (x y : {r : ℝ // 0 ≤ r}) :
    symmDist sqAddOneDist x y = ((x : ℝ) - (y : ℝ)) ^ 2 := by
  rw [symmDist_def]
  simp only [sqAddOneDist_apply, sq_abs, sub_self]
  ring

/-- The symmetrized distance `symmDist sqAddOneDist` is a $b$-metric on $[0, \infty)$ with constant
$s = 2$. -/
theorem isBMetric_two_symmDist_sqAddOneDist : IsBMetric 2 (symmDist sqAddOneDist) := by
  have heq : symmDist sqAddOneDist = fun x y : {r : ℝ // 0 ≤ r} ↦ ((x : ℝ) - (y : ℝ)) ^ 2 := by
    ext x y
    exact symmDist_sqAddOneDist_eq x y
  rw [heq]
  exact isBMetric_two_sub_sq_nonnegReal

/-- The weak partial $b$-metric space $([0, \infty), |x - y|^2 + 1)$ is complete. -/
theorem isWeakPartialBComplete_sqAddOneDist : IsWeakPartialBComplete sqAddOneDist := by
  rw [isWeakPartialBComplete_iff, isComplete_iff]
  intro x hx
  rw [isCauchySeq_iff] at hx
  have hsq : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ((x m : ℝ) - (x n : ℝ)) ^ 2 < ε := by
    intro ε hε
    rcases hx ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    simpa only [symmDist_sqAddOneDist_eq] using hN m hm n hn
  rcases exists_tendsto_nonnegReal_of_cauchy_sq hsq with ⟨l, hl⟩
  refine ⟨l, convergesTo_iff.mpr ?_⟩
  have hsub : Tendsto (fun n ↦ (x n : ℝ) - (l : ℝ)) atTop (nhds 0) := by
    simpa using hl.sub_const (l : ℝ)
  simpa only [symmDist_sqAddOneDist_eq, zero_pow (by decide : 2 ≠ 0)] using hsub.pow 2

/-- The distance $\sigma(x, y) = \frac{1}{2}|x - y|^2 + \max\{x, y\}$ on
$\mathbb{R}^+ = [0, \infty)$ (Section 3, Example 3.1 (ii), `main.tex:147-148`). -/
@[expose]
noncomputable def halfSqAddMaxDist (x y : {r : ℝ // 0 ≤ r}) : ℝ :=
  (1 / 2 : ℝ) * |(x : ℝ) - (y : ℝ)| ^ 2 + max (x : ℝ) (y : ℝ)

lemma halfSqAddMaxDist_def (x y : {r : ℝ // 0 ≤ r}) :
    halfSqAddMaxDist x y = (1 / 2 : ℝ) * |(x : ℝ) - (y : ℝ)| ^ 2 + max (x : ℝ) (y : ℝ) := rfl

@[simp, grind =]
lemma halfSqAddMaxDist_apply (x y : {r : ℝ // 0 ≤ r}) :
    halfSqAddMaxDist x y = (1 / 2 : ℝ) * |(x : ℝ) - (y : ℝ)| ^ 2 + max (x : ℝ) (y : ℝ) := rfl

/-- On $[0, \infty)$, $\sigma(x, y) = \frac{1}{2}|x - y|^2 + \max\{x, y\}$ is a weak partial
$b$-metric with constant $s = 2$. -/
theorem isWeakPartialBMetric_two_halfSqAddMaxDist : IsWeakPartialBMetric 2 halfSqAddMaxDist := by
  refine isWeakPartialBMetric_iff.mpr ⟨by norm_num, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_,
    fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [halfSqAddMaxDist_apply, sq_abs]
    have h1 : 0 ≤ (1 / 2 : ℝ) * ((x : ℝ) - (y : ℝ)) ^ 2 := by positivity
    have h2 : 0 ≤ max (x : ℝ) (y : ℝ) := x.2.trans (le_max_left _ _)
    linarith
  · constructor
    · intro h
      simp only [halfSqAddMaxDist_apply, sq_abs, sub_self, max_self] at h
      have hsq : 0 ≤ ((x : ℝ) - (y : ℝ)) ^ 2 := sq_nonneg _
      have hmax : (x : ℝ) ≤ max (x : ℝ) (y : ℝ) := le_max_left _ _
      have hzero : ((x : ℝ) - (y : ℝ)) ^ 2 = 0 := by linarith
      exact Subtype.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hzero))
    · rintro rfl
      rfl
  · simp only [halfSqAddMaxDist_apply, sq_abs, sub_self, max_self]
    have hsq : 0 ≤ (1 / 2 : ℝ) * ((x : ℝ) - (y : ℝ)) ^ 2 := by positivity
    linarith [le_max_left (x : ℝ) (y : ℝ)]
  · simp only [halfSqAddMaxDist_apply, abs_sub_comm, max_comm]
  · simp only [halfSqAddMaxDist_apply, sq_abs]
    have hsq : (1 / 2 : ℝ) * ((x : ℝ) - (y : ℝ)) ^ 2 ≤
        ((x : ℝ) - (z : ℝ)) ^ 2 + ((z : ℝ) - (y : ℝ)) ^ 2 := by
      linarith [sq_nonneg (((x : ℝ) - (z : ℝ)) - ((z : ℝ) - (y : ℝ)))]
    have hxz0 : 0 ≤ max (x : ℝ) (z : ℝ) := x.2.trans (le_max_left _ _)
    have hzy0 : 0 ≤ max (z : ℝ) (y : ℝ) := z.2.trans (le_max_left _ _)
    have hmax : max (x : ℝ) (y : ℝ) ≤ 2 * max (x : ℝ) (z : ℝ) + 2 * max (z : ℝ) (y : ℝ) :=
      max_le (by linarith [le_max_left (x : ℝ) (z : ℝ)])
        (by linarith [le_max_right (z : ℝ) (y : ℝ)])
    linarith

/-- On $[0, \infty)$, $\sigma(x, y) = \frac{1}{2}|x - y|^2 + \max\{x, y\}$ is not a weak partial
$b$-metric with constant $s = 1$. -/
theorem not_isWeakPartialBMetric_one_halfSqAddMaxDist :
    ¬ IsWeakPartialBMetric 1 halfSqAddMaxDist := by
  intro h
  let x : {r : ℝ // 0 ≤ r} := ⟨0, by norm_num⟩
  let y : {r : ℝ // 0 ≤ r} := ⟨4, by norm_num⟩
  let z : {r : ℝ // 0 ≤ r} := ⟨2, by norm_num⟩
  have htri := h.triangle x y z
  norm_num [halfSqAddMaxDist_apply, x, y, z] at htri

/-- Explicit formula for the symmetrized distance of `halfSqAddMaxDist`:
$\sigma^s(x, y) = \frac{1}{2}(x - y)^2 + \frac{1}{2}|x - y|$. -/
theorem symmDist_halfSqAddMaxDist_eq (x y : {r : ℝ // 0 ≤ r}) :
    symmDist halfSqAddMaxDist x y =
      (1 / 2 : ℝ) * ((x : ℝ) - (y : ℝ)) ^ 2 + (1 / 2 : ℝ) * |(x : ℝ) - (y : ℝ)| := by
  rw [symmDist_def]
  simp only [halfSqAddMaxDist_apply, sq_abs, sub_self, max_self]
  rcases le_total (x : ℝ) (y : ℝ) with hxy | hyx
  · rw [max_eq_right hxy, abs_of_nonpos (sub_nonpos.mpr hxy)]
    ring
  · rw [max_eq_left hyx, abs_of_nonneg (sub_nonneg.mpr hyx)]
    ring

/-- The symmetrized distance `symmDist halfSqAddMaxDist` is a $b$-metric on $[0, \infty)$ with
constant $s = 2$. -/
theorem isBMetric_two_symmDist_halfSqAddMaxDist : IsBMetric 2 (symmDist halfSqAddMaxDist) := by
  refine isWeakPartialBMetric_two_halfSqAddMaxDist.isBMetric_symmDist_iff.mpr fun x y z ↦ ?_
  simp only [symmDist_halfSqAddMaxDist_eq]
  have hsq : (1 / 2 : ℝ) * ((x : ℝ) - (y : ℝ)) ^ 2 ≤
      ((x : ℝ) - (z : ℝ)) ^ 2 + ((z : ℝ) - (y : ℝ)) ^ 2 := by
    linarith [sq_nonneg (((x : ℝ) - (z : ℝ)) - ((z : ℝ) - (y : ℝ)))]
  have habs := abs_sub_le (x : ℝ) (z : ℝ) (y : ℝ)
  have habs1 : 0 ≤ |(x : ℝ) - (z : ℝ)| := abs_nonneg _
  have habs2 : 0 ≤ |(z : ℝ) - (y : ℝ)| := abs_nonneg _
  linarith

/-- The weak partial $b$-metric space $([0, \infty), \frac{1}{2}|x - y|^2 + \max\{x, y\})$ is
complete. -/
theorem isWeakPartialBComplete_halfSqAddMaxDist : IsWeakPartialBComplete halfSqAddMaxDist := by
  rw [isWeakPartialBComplete_iff, isComplete_iff]
  intro x hx
  rw [isCauchySeq_iff] at hx
  have hsq : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ((x m : ℝ) - (x n : ℝ)) ^ 2 < ε := by
    intro ε hε
    rcases hx (ε / 2) (half_pos hε) with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hlt := hN m hm n hn
    rw [symmDist_halfSqAddMaxDist_eq] at hlt
    have habs : 0 ≤ (1 / 2 : ℝ) * |(x m : ℝ) - (x n : ℝ)| := by positivity
    linarith
  rcases exists_tendsto_nonnegReal_of_cauchy_sq hsq with ⟨l, hl⟩
  refine ⟨l, convergesTo_iff.mpr ?_⟩
  have hsub : Tendsto (fun n ↦ (x n : ℝ) - (l : ℝ)) atTop (nhds 0) := by
    simpa using hl.sub_const (l : ℝ)
  have hterm1 : Tendsto (fun n ↦ (1 / 2 : ℝ) * ((x n : ℝ) - (l : ℝ)) ^ 2) atTop (nhds 0) := by
    simpa using (hsub.pow 2).const_mul (1 / 2 : ℝ)
  have hterm2 : Tendsto (fun n ↦ (1 / 2 : ℝ) * |(x n : ℝ) - (l : ℝ)|) atTop (nhds 0) := by
    have habs : Tendsto (fun n ↦ |(x n : ℝ) - (l : ℝ)|) atTop (nhds 0) := by
      simpa using hsub.abs
    simpa using habs.const_mul (1 / 2 : ℝ)
  simpa only [symmDist_halfSqAddMaxDist_eq, add_zero] using hterm1.add hterm2

/-! ### Shared Bounds and Two-Coloring Completeness Criterion for Discrete Counterexamples -/

private lemma isWeakPartialMetric_of_bounds {X : Type*} {q : X → X → ℝ}
    (hself : ∀ x, q x x = 1) (hsymm : ∀ x y, q x y = q y x)
    (hgt : ∀ x y, x ≠ y → 1 < q x y) (hle : ∀ x y, q x y ≤ 2) :
    IsWeakPartialMetric q := by
  have hone : ∀ x y, 1 ≤ q x y := fun x y ↦ by
    by_cases hxy : x = y
    · rw [hxy, hself]
    · exact (hgt x y hxy).le
  refine isWeakPartialMetric_iff.mpr ⟨fun x y ↦ by linarith [hone x y], fun x y ↦ ?_,
    fun x y ↦ by rw [hself]; exact hone x y, hsymm,
    fun x y z ↦ by linarith [hle x y, hone x z, hone z y]⟩
  constructor
  · intro heq
    by_contra hxy
    exact (hgt x y hxy).ne' (heq.symm.trans (hself x))
  · rintro rfl
    rfl

private lemma convergesTo_symmDist_of_eventually_const {X : Type*} {q : X → X → ℝ}
    {u : ℕ → X} {l : X} {K : ℕ} (hK : ∀ i ≥ K, u i = l) :
    ConvergesTo (symmDist q) u l := by
  rw [convergesTo_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop K] with i hi
  rw [hK i hi, symmDist_self]

private lemma isWeakPartialBComplete_of_two_coloring {X : Type*} {q : X → X → ℝ}
    (hq : IsWeakPartialMetric q) (c : X → Bool)
    (hc : ∀ x y, c x = c y → x ≠ y → 1 ≤ symmDist q x y) :
    IsWeakPartialBComplete q := by
  have hσ : IsWeakPartialBMetric 1 q := hq.isWeakPartialBMetric
  rw [isWeakPartialBComplete_iff, isComplete_iff]
  intro u hu
  rw [isCauchySeq_iff] at hu
  rcases hu 1 zero_lt_one with ⟨N, hN⟩
  have heq_of_color : ∀ {i j}, N ≤ i → N ≤ j → c (u i) = c (u j) → u i = u j := by
    intro i j hi hj hcol
    by_contra hne
    exact (hN i hi j hj).not_ge (hc (u i) (u j) hcol hne)
  by_cases hconst : ∀ i ≥ N, u i = u N
  · exact ⟨u N, convergesTo_symmDist_of_eventually_const hconst⟩
  · push Not at hconst
    rcases hconst with ⟨i₁, hi₁, hne₁⟩
    have hcol_ne : c (u i₁) ≠ c (u N) := fun hcol ↦ hne₁ (heq_of_color hi₁ le_rfl hcol)
    have htwo : ∀ i ≥ N, u i = u N ∨ u i = u i₁ := by
      intro i hi
      cases hci : c (u i) <;> cases hcN : c (u N) <;> cases hci₁ : c (u i₁)
      · exact Or.inl (heq_of_color hi le_rfl (hci.trans hcN.symm))
      · exact Or.inl (heq_of_color hi le_rfl (hci.trans hcN.symm))
      · exact Or.inr (heq_of_color hi hi₁ (hci.trans hci₁.symm))
      · exact False.elim (hcol_ne (hci₁.trans hcN.symm))
      · exact False.elim (hcol_ne (hci₁.trans hcN.symm))
      · exact Or.inr (heq_of_color hi hi₁ (hci.trans hci₁.symm))
      · exact Or.inl (heq_of_color hi le_rfl (hci.trans hcN.symm))
      · exact Or.inl (heq_of_color hi le_rfl (hci.trans hcN.symm))
    have hδ : 0 < symmDist q (u N) (u i₁) := hσ.symmDist_pos_of_ne hne₁.symm
    rcases hu (symmDist q (u N) (u i₁)) hδ with ⟨M, hM⟩
    let K := max N M
    refine ⟨u K, convergesTo_symmDist_of_eventually_const (K := K) fun i hi ↦ ?_⟩
    have hiN : N ≤ i := (le_max_left N M).trans hi
    have hKN : N ≤ K := le_max_left N M
    have hlt : symmDist q (u i) (u K) < symmDist q (u N) (u i₁) :=
      hM i ((le_max_right N M).trans hi) K (le_max_right N M)
    rcases htwo i hiN with hi_eq | hi_eq <;> rcases htwo K hKN with hK_eq | hK_eq
    · exact hi_eq.trans hK_eq.symm
    · rw [hi_eq, hK_eq] at hlt
      exact False.elim (hlt.ne rfl)
    · rw [hi_eq, hK_eq, hσ.symmDist_symm] at hlt
      exact False.elim (hlt.ne rfl)
    · exact hi_eq.trans hK_eq.symm

private lemma one_lt_one_add_one_div_succ (n : ℕ) : (1 : ℝ) < 1 + 1 / ((n : ℝ) + 1) := by
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

private lemma one_add_one_div_succ_le_two (n : ℕ) : 1 + 1 / ((n : ℝ) + 1) ≤ (2 : ℝ) := by
  have hge : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 := by simpa using one_div_le_one_div_of_le zero_lt_one hge
  linarith

/-! ### Symmetrization and Double-Limit Counterexample on $\mathbb{N}$ -/

/-- The hub weak partial metric on $\mathbb{N}$: self-distances equal $1$, distances between the
hub $0$ and $n \ne 0$ equal $1 + \frac{1}{n + 1}$, and distances between distinct nonzero points
equal $2$. -/
@[expose]
noncomputable def hubWeakPartialMetric (n m : ℕ) : ℝ :=
  if n = m then 1
  else if n = 0 then 1 + 1 / ((m : ℝ) + 1)
  else if m = 0 then 1 + 1 / ((n : ℝ) + 1)
  else 2

lemma hubWeakPartialMetric_def (n m : ℕ) :
    hubWeakPartialMetric n m =
      if n = m then 1
      else if n = 0 then 1 + 1 / ((m : ℝ) + 1)
      else if m = 0 then 1 + 1 / ((n : ℝ) + 1)
      else 2 := rfl

@[simp, grind =]
lemma hubWeakPartialMetric_self (n : ℕ) : hubWeakPartialMetric n n = 1 := by
  simp [hubWeakPartialMetric_def]

/-- `hubWeakPartialMetric` is a weak partial metric on $\mathbb{N}$. -/
theorem isWeakPartialMetric_hubWeakPartialMetric : IsWeakPartialMetric hubWeakPartialMetric := by
  refine isWeakPartialMetric_of_bounds hubWeakPartialMetric_self (fun n m ↦ ?_) (fun n m hnm ↦ ?_)
    (fun n m ↦ ?_)
  · by_cases hnm : n = m
    · rw [hnm]
    · have hmn : m ≠ n := Ne.symm hnm
      by_cases hn : n = 0
      · subst hn
        simp [hubWeakPartialMetric_def, hnm, hmn]
      · by_cases hm : m = 0
        · subst hm
          simp [hubWeakPartialMetric_def, hnm, hmn]
        · simp [hubWeakPartialMetric_def, hnm, hmn, hn, hm]
  · rw [hubWeakPartialMetric_def, ite_eq_right hnm]
    split_ifs
    · exact one_lt_one_add_one_div_succ m
    · exact one_lt_one_add_one_div_succ n
    · norm_num
  · rw [hubWeakPartialMetric_def]
    split_ifs
    · norm_num
    · exact one_add_one_div_succ_le_two m
    · exact one_add_one_div_succ_le_two n
    · norm_num

/-- `hubWeakPartialMetric` is a weak partial $b$-metric on $\mathbb{N}$ for every constant
$s \ge 1$. -/
theorem isWeakPartialBMetric_hubWeakPartialMetric {s : ℝ} (hs : 1 ≤ s) :
    IsWeakPartialBMetric s hubWeakPartialMetric :=
  isWeakPartialMetric_hubWeakPartialMetric.isWeakPartialBMetric.mono_const hs

/-- $(\mathbb{N}, \text{hubWeakPartialMetric})$ is a complete weak partial ($b$-)metric space. -/
theorem isWeakPartialBComplete_hubWeakPartialMetric :
    IsWeakPartialBComplete hubWeakPartialMetric := by
  refine isWeakPartialBComplete_of_two_coloring isWeakPartialMetric_hubWeakPartialMetric
    (fun n ↦ decide (n = 0)) fun n m hcol hne ↦ ?_
  rw [symmDist_of_const_self 1 hubWeakPartialMetric_self, hubWeakPartialMetric_def,
    ite_eq_right hne]
  by_cases hn : n = 0
  · have hm : m = 0 := by simpa [hn] using hcol.symm
    exact False.elim (hne (hn.trans hm.symm))
  · have hm : m ≠ 0 := by
      intro hm0
      simp [hn, hm0] at hcol
    rw [ite_eq_right hn, ite_eq_right hm]
    norm_num

/-- In $(\mathbb{N}, \text{symmDist hubWeakPartialMetric})$, the sequence $x_n = n + 1$ converges
to $0$. -/
theorem convergesTo_symmDist_succ_hubWeakPartialMetric :
    ConvergesTo (symmDist hubWeakPartialMetric) (fun n ↦ n + 1) 0 := by
  rw [convergesTo_iff]
  have heq : (fun n : ℕ ↦ symmDist hubWeakPartialMetric (n + 1) 0) =
      fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
    ext n
    rw [symmDist_of_const_self 1 hubWeakPartialMetric_self, hubWeakPartialMetric_def]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    ring
  rw [heq]
  exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)

/-- The symmetrized distance `symmDist hubWeakPartialMetric` is not a $b$-metric on $\mathbb{N}$
for any constant $s \in \mathbb{R}$ (refuting Section 3, Remark 3.1, label: `E1`). -/
theorem not_isBMetric_symmDist_hubWeakPartialMetric (s : ℝ) :
    ¬ IsBMetric s (symmDist hubWeakPartialMetric) := by
  intro hd
  have hcauchy := hd.isCauchySeq_of_convergesTo convergesTo_symmDist_succ_hubWeakPartialMetric
  have hsucc := hd.tendsto_succ_of_isCauchySeq hcauchy
  have hconst : (fun n : ℕ ↦ symmDist hubWeakPartialMetric (n + 1) (n + 2)) = fun _ ↦ (1 : ℝ) := by
    ext n
    rw [symmDist_of_const_self 1 hubWeakPartialMetric_self, hubWeakPartialMetric_def]
    have hne : n + 1 ≠ n + 2 := by omega
    simp only [hne, Nat.succ_ne_zero, ↓reduceIte]
    norm_num
  rw [hconst] at hsucc
  exact zero_ne_one (tendsto_nhds_unique hsucc tendsto_const_nhds)

/-- Although $\sigma^s(n + 1, 0) \to 0$ in `hubWeakPartialMetric`, the double sequence
$(p_1, p_2) \mapsto \sigma(p_1 + 1, p_2 + 1)$ does not converge to $\sigma(0, 0) = 1$
(refuting Section 3, Remark 3.1, Eq. (1), label: `E1`). -/
theorem not_tendsto_pair_succ_hubWeakPartialMetric :
    ¬ Tendsto (fun p : ℕ × ℕ ↦ hubWeakPartialMetric (p.1 + 1) (p.2 + 1)) atTop
        (nhds (hubWeakPartialMetric 0 0)) := by
  intro h
  have hφ : Tendsto (fun n : ℕ ↦ (n, n + 1)) atTop atTop :=
    tendsto_atTop.mpr fun ⟨a, b⟩ ↦ eventually_atTop.mpr ⟨max a b, fun n hn ↦
      ⟨(le_max_left a b).trans hn, ((le_max_right a b).trans hn).trans (Nat.le_succ n)⟩⟩
  have hcomp := h.comp hφ
  have hconst : (fun n : ℕ ↦ hubWeakPartialMetric (n + 1) (n + 1 + 1)) = fun _ ↦ (2 : ℝ) := by
    ext n
    rw [hubWeakPartialMetric_def]
    simp
  rw [Function.comp_def, hconst, hubWeakPartialMetric_self] at hcomp
  have heq : (1 : ℝ) = 2 := tendsto_nhds_unique hcomp (tendsto_const_nhds (x := (2 : ℝ)))
  norm_num at heq

/-! ### Topological Closure Counterexample on a Complete Depth-$2$ Tree -/

/-- Symmetric weak partial metric on the depth-$2$ tree `Option (ℕ × ℕ)` with root `none`, branch
centers `some (n, 0)`, and leaves `some (n, k + 1)`: self-distances equal $1$, root-to-branch
distances equal $1 + \frac{1}{n + 1}$, intra-branch center-to-leaf distances equal
$1 + \frac{1}{k + 1}$, and all other distinct pairs have distance $2$. -/
@[expose]
noncomputable def treeWeakPartialMetric (x y : Option (ℕ × ℕ)) : ℝ :=
  if x = y then 1
  else match x, y with
    | none, some (n, 0) => 1 + 1 / ((n : ℝ) + 1)
    | some (n, 0), none => 1 + 1 / ((n : ℝ) + 1)
    | some (n, 0), some (m, k + 1) => if n = m then 1 + 1 / ((k : ℝ) + 1) else 2
    | some (m, k + 1), some (n, 0) => if n = m then 1 + 1 / ((k : ℝ) + 1) else 2
    | _, _ => 2

lemma treeWeakPartialMetric_def (x y : Option (ℕ × ℕ)) :
    treeWeakPartialMetric x y =
      if x = y then 1
      else match x, y with
        | none, some (n, 0) => 1 + 1 / ((n : ℝ) + 1)
        | some (n, 0), none => 1 + 1 / ((n : ℝ) + 1)
        | some (n, 0), some (m, k + 1) => if n = m then 1 + 1 / ((k : ℝ) + 1) else 2
        | some (m, k + 1), some (n, 0) => if n = m then 1 + 1 / ((k : ℝ) + 1) else 2
        | _, _ => 2 := rfl

@[simp, grind =]
lemma treeWeakPartialMetric_self (x : Option (ℕ × ℕ)) : treeWeakPartialMetric x x = 1 := by
  simp [treeWeakPartialMetric_def]

/-- `treeWeakPartialMetric` is a weak partial metric on `Option (ℕ × ℕ)`. -/
theorem isWeakPartialMetric_treeWeakPartialMetric :
    IsWeakPartialMetric treeWeakPartialMetric := by
  refine isWeakPartialMetric_of_bounds treeWeakPartialMetric_self (fun x y ↦ ?_)
    (fun x y hxy ↦ ?_) (fun x y ↦ ?_)
  · by_cases hxy : x = y
    · rw [hxy]
    · have hyx : y ≠ x := Ne.symm hxy
      rw [treeWeakPartialMetric_def, treeWeakPartialMetric_def, ite_eq_right hxy,
        ite_eq_right hyx]
      rcases x with _ | ⟨n₁, _ | k₁⟩ <;> rcases y with _ | ⟨n₂, _ | k₂⟩ <;> rfl
  · rw [treeWeakPartialMetric_def, ite_eq_right hxy]
    rcases x with _ | ⟨n₁, _ | k₁⟩ <;> rcases y with _ | ⟨n₂, _ | k₂⟩
    · exact False.elim (hxy rfl)
    · exact one_lt_one_add_one_div_succ n₂
    · norm_num
    · exact one_lt_one_add_one_div_succ n₁
    · norm_num
    · change 1 < if n₁ = n₂ then 1 + 1 / ((k₂ : ℝ) + 1) else 2
      split_ifs
      · exact one_lt_one_add_one_div_succ k₂
      · norm_num
    · norm_num
    · change 1 < if n₂ = n₁ then 1 + 1 / ((k₁ : ℝ) + 1) else 2
      split_ifs
      · exact one_lt_one_add_one_div_succ k₁
      · norm_num
    · norm_num
  · rw [treeWeakPartialMetric_def]
    split_ifs
    · norm_num
    · rcases x with _ | ⟨n₁, _ | k₁⟩ <;> rcases y with _ | ⟨n₂, _ | k₂⟩
      · norm_num
      · exact one_add_one_div_succ_le_two n₂
      · norm_num
      · exact one_add_one_div_succ_le_two n₁
      · norm_num
      · change (if n₁ = n₂ then 1 + 1 / ((k₂ : ℝ) + 1) else 2) ≤ (2 : ℝ)
        split_ifs
        · exact one_add_one_div_succ_le_two k₂
        · norm_num
      · norm_num
      · change (if n₂ = n₁ then 1 + 1 / ((k₁ : ℝ) + 1) else 2) ≤ (2 : ℝ)
        split_ifs
        · exact one_add_one_div_succ_le_two k₁
        · norm_num
      · norm_num

/-- `treeWeakPartialMetric` is a weak partial $b$-metric on `Option (ℕ × ℕ)` for every constant
$s \ge 1$. -/
theorem isWeakPartialBMetric_treeWeakPartialMetric {s : ℝ} (hs : 1 ≤ s) :
    IsWeakPartialBMetric s treeWeakPartialMetric :=
  isWeakPartialMetric_treeWeakPartialMetric.isWeakPartialBMetric.mono_const hs

private def treeParity : Option (ℕ × ℕ) → Bool
  | none => true
  | some (_, 0) => false
  | some (_, _ + 1) => true

/-- `(Option (ℕ × ℕ), treeWeakPartialMetric)` is a complete weak partial ($b$-)metric space. -/
theorem isWeakPartialBComplete_treeWeakPartialMetric :
    IsWeakPartialBComplete treeWeakPartialMetric := by
  refine isWeakPartialBComplete_of_two_coloring isWeakPartialMetric_treeWeakPartialMetric
    treeParity fun x y hcol hne ↦ ?_
  rw [symmDist_of_const_self 1 treeWeakPartialMetric_self, treeWeakPartialMetric_def,
    ite_eq_right hne]
  rcases x with _ | ⟨n₁, _ | k₁⟩ <;> rcases y with _ | ⟨n₂, _ | k₂⟩ <;>
    simp [treeParity] at hcol <;> norm_num

/-- The set of leaf nodes `some (n, k + 1)` in `Option (ℕ × ℕ)`. -/
@[expose]
def treeLeafSet : Set (Option (ℕ × ℕ)) :=
  {p | ∃ n k : ℕ, p = some (n, k + 1)}

lemma treeLeafSet_def : treeLeafSet = {p | ∃ n k : ℕ, p = some (n, k + 1)} := rfl

@[grind =]
lemma mem_treeLeafSet_iff {p : Option (ℕ × ℕ)} :
    p ∈ treeLeafSet ↔ ∃ n k : ℕ, p = some (n, k + 1) := Iff.rfl

/-- `treeLeafSet` is nonempty. -/
theorem nonempty_treeLeafSet : treeLeafSet.Nonempty :=
  ⟨some (0, 1), 0, 0, rfl⟩

/-- The root `none` belongs to the closure of `treeLeafSet` in
`wpbTopology treeWeakPartialMetric` (Section 2, Remark 2.1; Section 3, Remark 3.2, label: `R1`). -/
theorem mem_closure_wpbTopology_none_treeLeafSet :
    none ∈ @closure _ (wpbTopology treeWeakPartialMetric) treeLeafSet := by
  rw [@mem_closure_iff (Option (ℕ × ℕ)) (wpbTopology treeWeakPartialMetric)]
  intro U hU hnone
  rcases isOpen_wpbTopology_iff.mp hU none hnone with ⟨r₁, hr₁, hsub₁⟩
  rcases exists_nat_gt (1 / r₁) with ⟨n, hn⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn_lt : 1 / ((n : ℝ) + 1) < r₁ := by
    rw [div_lt_iff₀ hn_pos]
    have hmul := (div_lt_iff₀ hr₁).mp (by linarith : 1 / r₁ < (n : ℝ) + 1)
    linarith
  have hmid_ball : some (n, 0) ∈ wpbBall treeWeakPartialMetric none r₁ := by
    rw [mem_wpbBall_iff, treeWeakPartialMetric_self, treeWeakPartialMetric_def]
    have hne : (none : Option (ℕ × ℕ)) ≠ some (n, 0) := by simp
    rw [ite_eq_right hne]
    change 1 + 1 / ((n : ℝ) + 1) < 1 + r₁
    linarith
  rcases isOpen_wpbTopology_iff.mp hU (some (n, 0)) (hsub₁ hmid_ball) with ⟨r₂, hr₂, hsub₂⟩
  rcases exists_nat_gt (1 / r₂) with ⟨k, hk⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk_lt : 1 / ((k : ℝ) + 1) < r₂ := by
    rw [div_lt_iff₀ hk_pos]
    have hmul := (div_lt_iff₀ hr₂).mp (by linarith : 1 / r₂ < (k : ℝ) + 1)
    linarith
  have hleaf_ball : some (n, k + 1) ∈ wpbBall treeWeakPartialMetric (some (n, 0)) r₂ := by
    rw [mem_wpbBall_iff, treeWeakPartialMetric_self, treeWeakPartialMetric_def]
    have hne : (some (n, 0) : Option (ℕ × ℕ)) ≠ some (n, k + 1) := by simp
    rw [ite_eq_right hne]
    change (if n = n then 1 + 1 / ((k : ℝ) + 1) else 2) < 1 + r₂
    simp only [↓reduceIte]
    linarith
  exact ⟨some (n, k + 1), hsub₂ hleaf_ball, n, k, rfl⟩

/-- Every leaf in `treeLeafSet` lies at distance $2$ from `none`, so
$\sigma(\mathrm{none}, \text{treeLeafSet}) = 2$. -/
theorem ptSetDist_none_treeLeafSet_eq :
    ptSetDist treeWeakPartialMetric none treeLeafSet = 2 := by
  have hσ := isWeakPartialBMetric_treeWeakPartialMetric le_rfl
  refine le_antisymm ?_ ?_
  · have hmem : some (0, 1) ∈ treeLeafSet := ⟨0, 0, rfl⟩
    exact (hσ.ptSetDist_le_of_mem none hmem).trans_eq (by simp [treeWeakPartialMetric_def])
  · rw [hσ.le_ptSetDist_iff_wpb nonempty_treeLeafSet]
    rintro u ⟨n, k, rfl⟩
    simp [treeWeakPartialMetric_def]

/-- Point-to-set distance from `none` to `treeLeafSet` strictly exceeds the self-distance
$\sigma(\mathrm{none}, \mathrm{none}) = 1$, refuting the converse of
$\sigma(u, U) = \sigma(u, u) \implies u \in \overline{U}$ for general complete weak partial
($b$-)metric spaces (Section 2, Remark 2.1; Section 3, Remark 3.2, label: `R1`). -/
theorem ptSetDist_none_treeLeafSet_ne_self :
    ptSetDist treeWeakPartialMetric none treeLeafSet ≠ treeWeakPartialMetric none none := by
  rw [ptSetDist_none_treeLeafSet_eq, treeWeakPartialMetric_self]
  norm_num

end Papers.arxiv_1811_07313
