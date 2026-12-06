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

public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Tactic

/-!
# Weak Partial $b$-Metric Spaces, Induced Topology, and Closed-Bounded Hyperspace

This module formalizes weak partial metrics, weak partial $b$-metrics, sequential convergence, the
symmetrized distance $\sigma^s$, open balls, the ball-generated topology, point-to-set distances,
and the closed-bounded hyperspace $CB^\sigma(X)$ from Sections 2–3 of Tanzeela Kanwal and Azhar
Hussain, *"Weak partial $b$-metric space and Nadler's theorem"* (`arXiv:1811.07313v1`):

1. **Bakhtin–Czerwik $b$-metric preliminaries and multivalued fixed points**: `IsBMetric`,
   `ConvergesTo`, `IsCauchySeq`, `IsComplete`, `IsBoundedSet`, `ptSetDist`, and
   `IsMultivaluedFixedPt`.
2. **Weak and strong partial ($b$-)metrics**: `IsWeakPartialMetric`, `IsWeakPartialBMetric`,
   `isWeakPartialBMetric_one_iff`, separation/order accessors, `IsBMetric` bridges, constant
   shifts, and `IsStrongPartialMetric`.
3. **Convergence, symmetrized distance $\sigma^s$, Cauchyness, and completeness**:
   `WeakPartialBConvergesTo`, `symmDist`, `IsWeakPartialBMetric.convergesTo_symmDist_iff`,
   `IsWeakPartialBMetric.tendsto_pair_of_convergesTo_symmDist_of_self_zero`, strong
   partial-metric symmetrization/double-limit equivalences, `IsWeakPartialBCauchy`, and
   `IsWeakPartialBComplete`.
4. **Open balls, topology, point-to-set distance, and $CB^\sigma(X)$**: `wpbBall`, `wpbTopology`,
   `IsWPBClosed`, `IsWeakPartialBMetric.isWPBClosed_iff_ptSetDist_eq_self`,
   `IsStrongPartialMetric.mem_closure_wpbTopology_iff_ptSetDist_eq_self`,
   `IsWPBClosedBoundedSet`, `IsWPBClosedBoundedMap`, and `WPBClosedBoundeds`.

## Main declarations

- `Papers.arxiv_1811_07313.IsBMetric`, `Papers.arxiv_1811_07313.ConvergesTo`,
  `Papers.arxiv_1811_07313.IsCauchySeq`, `Papers.arxiv_1811_07313.IsComplete`,
  `Papers.arxiv_1811_07313.IsBoundedSet`, `Papers.arxiv_1811_07313.ptSetDist`,
  `Papers.arxiv_1811_07313.IsMultivaluedFixedPt`.
- `Papers.arxiv_1811_07313.IsWeakPartialMetric`, `Papers.arxiv_1811_07313.IsWeakPartialBMetric`,
  `Papers.arxiv_1811_07313.isWeakPartialBMetric_one_iff`,
  `Papers.arxiv_1811_07313.IsStrongPartialMetric`.
- `Papers.arxiv_1811_07313.WeakPartialBConvergesTo`, `Papers.arxiv_1811_07313.symmDist`,
  `Papers.arxiv_1811_07313.IsWeakPartialBCauchy`,
  `Papers.arxiv_1811_07313.IsWeakPartialBComplete`,
  `Papers.arxiv_1811_07313.IsWeakPartialBMetric.convergesTo_symmDist_iff`,
  `Papers.arxiv_1811_07313.IsStrongPartialMetric.isBMetric_one_symmDist`,
  `Papers.arxiv_1811_07313.IsStrongPartialMetric.convergesTo_symmDist_iff_pair`.
- `Papers.arxiv_1811_07313.wpbBall`, `Papers.arxiv_1811_07313.wpbTopology`,
  `Papers.arxiv_1811_07313.IsWPBClosed`,
  `Papers.arxiv_1811_07313.IsWeakPartialBMetric.isWPBClosed_iff_ptSetDist_eq_self`,
  `Papers.arxiv_1811_07313.IsStrongPartialMetric.mem_closure_wpbTopology_iff_ptSetDist_eq_self`,
  `Papers.arxiv_1811_07313.IsWPBClosedBoundedSet`,
  `Papers.arxiv_1811_07313.IsWPBClosedBoundedMap`, `Papers.arxiv_1811_07313.WPBClosedBoundeds`.

## Source correspondence

- `arXiv:1811.07313v1`, Section 2 (Definition 2.1, lines 70–80) & Section 3 (Definition 3.1,
  lines 131–143): `IsWeakPartialMetric`, `IsWeakPartialBMetric`, `isWeakPartialBMetric_one_iff`,
  and `IsBMetric` bridges.
- `arXiv:1811.07313v1`, Section 3 (Definition 3.2, Remark 3.1 and Eq. (1), Definition 3.3,
  lines 152–171): `WeakPartialBConvergesTo`, `symmDist`, `IsWeakPartialBCauchy`,
  `IsWeakPartialBComplete`, `IsWeakPartialBMetric.convergesTo_symmDist_iff`,
  `IsWeakPartialBMetric.tendsto_pair_of_convergesTo_symmDist_of_self_zero`,
  `IsStrongPartialMetric.isBMetric_one_symmDist`,
  `IsStrongPartialMetric.convergesTo_symmDist_iff_pair`.
- `arXiv:1811.07313v1`, Sections 2–3 (Remark 2.1, Remark 3.2, lines 87–94, 172–179): `wpbBall`,
  `wpbTopology`, `IsWPBClosed`,
  `IsWeakPartialBMetric.ptSetDist_symmDist_eq_zero_of_ptSetDist_eq_zero`,
  `IsWeakPartialBMetric.mem_closure_wpbTopology_of_ptSetDist_eq_self`,
  `IsWeakPartialBMetric.isWPBClosed_iff_ptSetDist_eq_self`, `IsWPBClosedBoundedSet`,
  `IsWPBClosedBoundedMap`, `WPBClosedBoundeds`.

## Implementation notes

See `README.md` (`## Formalization Notes`) for counterexamples and repaired formulations for
Remark 2.1, Remark 3.1 / Eq. (1), and Remark 3.2.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_1811_07313

/-! ### Bakhtin–Czerwik $b$-Metrics, Sequential Preliminaries, and Multivalued Fixed Points -/

section BMetricPreliminaries

variable {X : Type*}

/-- A function $d : X \times X \to \mathbb{R}$ is a *$b$-metric* with constant $s$ if $s \ge 1$,
$d$ is nonnegative, $d(x, y) = 0 \iff x = y$, $d$ is symmetric, and
$d(x, y) \le s (d(x, z) + d(z, y))$ for all $x, y, z \in X$. -/
@[expose]
def IsBMetric (s : ℝ) (d : X → X → ℝ) : Prop :=
  1 ≤ s ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
    (∀ x y, d x y = d y x) ∧ ∀ x y z, d x y ≤ s * (d x z + d z y)

/-- Unfolding characterization of `IsBMetric`. -/
@[grind =]
lemma isBMetric_iff {s : ℝ} {d : X → X → ℝ} :
    IsBMetric s d ↔
      1 ≤ s ∧ (∀ x y, 0 ≤ d x y) ∧ (∀ x y, d x y = 0 ↔ x = y) ∧
        (∀ x y, d x y = d y x) ∧ ∀ x y z, d x y ≤ s * (d x z + d z y) := Iff.rfl

/-- The constant $s$ of a $b$-metric satisfies $1 \le s$. -/
lemma IsBMetric.one_le {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) : 1 ≤ s := hd.1

/-- The constant $s$ of a $b$-metric is strictly positive. -/
lemma IsBMetric.pos {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) : 0 < s :=
  zero_lt_one.trans_le hd.one_le

/-- The constant $s$ of a $b$-metric is nonnegative. -/
lemma IsBMetric.s_nonneg {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) : 0 ≤ s := hd.pos.le

/-- Every $b$-metric takes nonnegative values. -/
lemma IsBMetric.nonneg {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) (x y : X) : 0 ≤ d x y :=
  hd.2.1 x y

/-- A $b$-metric vanishes if and only if its arguments are equal. -/
lemma IsBMetric.eq_zero_iff {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) {x y : X} :
    d x y = 0 ↔ x = y := hd.2.2.1 x y

/-- Self-distance vanishes in any $b$-metric space. -/
lemma IsBMetric.self {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) (x : X) : d x x = 0 :=
  hd.eq_zero_iff.mpr rfl

/-- Symmetry of a $b$-metric. -/
lemma IsBMetric.symm {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) (x y : X) : d x y = d y x :=
  hd.2.2.2.1 x y

/-- Relaxed triangle inequality of a $b$-metric with constant $s$. -/
lemma IsBMetric.triangle {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) (x y z : X) :
    d x y ≤ s * (d x z + d z y) :=
  hd.2.2.2.2 x y z

/-- Every metric space $(X, \mathrm{dist})$ is a $b$-metric space with constant $s = 1$. -/
theorem isBMetric_dist [MetricSpace X] : IsBMetric 1 (dist : X → X → ℝ) := by
  refine ⟨le_rfl, fun _ _ ↦ dist_nonneg, fun _ _ ↦ dist_eq_zero, dist_comm, fun x y z ↦ ?_⟩
  simpa using dist_triangle x z y

/-- Sequential convergence in $(X, d)$: $\lim_{n \to \infty} d(x_n, l) = 0$. -/
@[expose]
def ConvergesTo (d : X → X → ℝ) (x : ℕ → X) (l : X) : Prop :=
  Tendsto (fun n ↦ d (x n) l) atTop (nhds 0)

/-- Unfolding characterization of `ConvergesTo`. -/
@[grind =]
lemma convergesTo_iff {d : X → X → ℝ} {x : ℕ → X} {l : X} :
    ConvergesTo d x l ↔ Tendsto (fun n ↦ d (x n) l) atTop (nhds 0) := Iff.rfl

/-- Shifting a sequence by $k$ steps preserves convergence in $(X, d)$. -/
theorem ConvergesTo.shift {d : X → X → ℝ} {x : ℕ → X} {l : X}
    (hx : ConvergesTo d x l) (k : ℕ) : ConvergesTo d (fun n ↦ x (n + k)) l :=
  hx.comp (tendsto_add_atTop_nat k)

/-- A sequence $(x_n)_{n \in \mathbb{N}}$ is *Cauchy* in $(X, d)$ if for every $\varepsilon > 0$
there exists $N \in \mathbb{N}$ such that $d(x_m, x_n) < \varepsilon$ for all $m, n \ge N$. -/
@[expose]
def IsCauchySeq (d : X → X → ℝ) (x : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, d (x m) (x n) < ε

/-- Unfolding characterization of `IsCauchySeq`. -/
@[grind =]
lemma isCauchySeq_iff {d : X → X → ℝ} {x : ℕ → X} :
    IsCauchySeq d x ↔ ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, d (x m) (x n) < ε := Iff.rfl

/-- Every convergent sequence in a $b$-metric space is Cauchy. -/
theorem IsBMetric.isCauchySeq_of_convergesTo {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    {x : ℕ → X} {l : X} (hx : ConvergesTo d x l) : IsCauchySeq d x := by
  intro ε hε
  have hδ : 0 < ε / (2 * s) := div_pos hε (mul_pos (by norm_num) hd.pos)
  rcases Metric.tendsto_atTop.mp hx (ε / (2 * s)) hδ with ⟨N, hN⟩
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hm' : d (x m) l < ε / (2 * s) := by
    have h := hN m hm
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg _ _)] at h
  have hn' : d (x n) l < ε / (2 * s) := by
    have h := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg _ _)] at h
  have htri : d (x m) (x n) ≤ s * (d (x m) l + d l (x n)) := hd.triangle (x m) (x n) l
  rw [hd.symm l (x n)] at htri
  have hmul : s * (d (x m) l + d (x n) l) < s * (2 * (ε / (2 * s))) :=
    mul_lt_mul_of_pos_left (by linarith) hd.pos
  have hsne : s ≠ 0 := hd.pos.ne'
  have heq : s * (2 * (ε / (2 * s))) = ε := by field_simp [hsne]
  linarith

/-- Consecutive distances along a Cauchy sequence in a $b$-metric space tend to $0$. -/
theorem IsBMetric.tendsto_succ_of_isCauchySeq {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    {x : ℕ → X} (hx : IsCauchySeq d x) :
    Tendsto (fun n ↦ d (x n) (x (n + 1))) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases hx ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg _ _)]
  exact hN n hn (n + 1) (Nat.le_succ_of_le hn)

/-- A distance space $(X, d)$ is *complete* if every Cauchy sequence in $(X, d)$ converges. -/
@[expose]
def IsComplete (d : X → X → ℝ) : Prop :=
  ∀ x : ℕ → X, IsCauchySeq d x → ∃ l : X, ConvergesTo d x l

/-- Unfolding characterization of `IsComplete`. -/
@[grind =]
lemma isComplete_iff {d : X → X → ℝ} :
    IsComplete d ↔ ∀ x : ℕ → X, IsCauchySeq d x → ∃ l : X, ConvergesTo d x l := Iff.rfl

/-- A subset $A \subseteq X$ is *$d$-bounded* if there exists $M \ge 0$ with $d(x, y) \le M$ for
all $x, y \in A$. -/
@[expose]
def IsBoundedSet (d : X → X → ℝ) (A : Set X) : Prop :=
  ∃ M ≥ 0, ∀ x ∈ A, ∀ y ∈ A, d x y ≤ M

/-- Unfolding characterization of `IsBoundedSet`. -/
@[grind =]
lemma isBoundedSet_iff {d : X → X → ℝ} {A : Set X} :
    IsBoundedSet d A ↔ ∃ M ≥ 0, ∀ x ∈ A, ∀ y ∈ A, d x y ≤ M := Iff.rfl

/-- Every subset of a $d$-bounded set is $d$-bounded. -/
theorem IsBoundedSet.subset {d : X → X → ℝ} {A B : Set X} (hB : IsBoundedSet d B) (hAB : A ⊆ B) :
    IsBoundedSet d A := by
  rcases hB with ⟨M, hM0, hM⟩
  exact ⟨M, hM0, fun x hx y hy ↦ hM x (hAB hx) y (hAB hy)⟩

/-- Point-to-set distance $d(x, A) = \inf_{a \in A} d(x, a)$ in $(X, d)$. -/
@[expose]
noncomputable def ptSetDist (d : X → X → ℝ) (x : X) (A : Set X) : ℝ :=
  sInf ((fun a ↦ d x a) '' A)

/-- Definitional unfolding of `ptSetDist`. -/
lemma ptSetDist_def (d : X → X → ℝ) (x : X) (A : Set X) :
    ptSetDist d x A = sInf ((fun a ↦ d x a) '' A) := rfl

/-- Distance to a singleton equals pairwise distance: $d(x, \{y\}) = d(x, y)$. -/
@[simp]
theorem ptSetDist_singleton (d : X → X → ℝ) (x y : X) :
    ptSetDist d x ({y} : Set X) = d x y := by
  simp [ptSetDist_def]

/-- A point $x \in X$ is a *multivalued fixed point* of $T : X \to \mathcal{P}(X)$ if
$x \in T(x)$. -/
@[expose]
def IsMultivaluedFixedPt (T : X → Set X) (x : X) : Prop := x ∈ T x

/-- Characterization of `IsMultivaluedFixedPt`. -/
@[simp, grind =]
lemma isMultivaluedFixedPt_iff {T : X → Set X} {x : X} :
    IsMultivaluedFixedPt T x ↔ x ∈ T x := Iff.rfl

/-- Multivalued fixed points of a singleton map $y \mapsto \{f(y)\}$ coincide with ordinary fixed
points of $f$. -/
lemma isMultivaluedFixedPt_singleton_iff {f : X → X} {x : X} :
    IsMultivaluedFixedPt (fun y ↦ {f y}) x ↔ Function.IsFixedPt f x := by
  simp [Function.IsFixedPt, eq_comm]

end BMetricPreliminaries

/-! ### Weak Partial Metrics, Weak Partial $b$-Metrics, and Strong Partial Metrics -/

section WeakPartialBMetric

variable {X : Type*}

/-- A function $q : X \times X \to \mathbb{R}$ is a *weak partial metric* (Section 2,
Definition 2.1, `main.tex:69-79`) if it is nonnegative, satisfies $q(x, x) = q(x, y) \iff x = y$
and $q(x, x) \le q(x, y)$, is symmetric, and obeys the ordinary triangle inequality
$q(x, y) \le q(x, z) + q(z, y)$. -/
@[expose]
def IsWeakPartialMetric (q : X → X → ℝ) : Prop :=
  (∀ x y, 0 ≤ q x y) ∧ (∀ x y, q x x = q x y ↔ x = y) ∧
    (∀ x y, q x x ≤ q x y) ∧ (∀ x y, q x y = q y x) ∧ ∀ x y z, q x y ≤ q x z + q z y

lemma isWeakPartialMetric_def (q : X → X → ℝ) :
    IsWeakPartialMetric q =
      ((∀ x y, 0 ≤ q x y) ∧ (∀ x y, q x x = q x y ↔ x = y) ∧
        (∀ x y, q x x ≤ q x y) ∧ (∀ x y, q x y = q y x) ∧ ∀ x y z, q x y ≤ q x z + q z y) := rfl

@[grind =]
lemma isWeakPartialMetric_iff {q : X → X → ℝ} :
    IsWeakPartialMetric q ↔
      (∀ x y, 0 ≤ q x y) ∧ (∀ x y, q x x = q x y ↔ x = y) ∧
        (∀ x y, q x x ≤ q x y) ∧ (∀ x y, q x y = q y x) ∧ ∀ x y z, q x y ≤ q x z + q z y :=
  Iff.rfl

/-- A function $\sigma : X \times X \to \mathbb{R}$ is a *weak partial $b$-metric* with constant
$s$ (Section 3, Definition 3.1, label: `D1`, `main.tex:131-142`) if $1 \le s$, $\sigma$ is
nonnegative, $\sigma(x, x) = \sigma(x, y) \iff x = y$, $\sigma(x, x) \le \sigma(x, y)$, $\sigma$
is symmetric, and $\sigma(x, y) \le s (\sigma(x, z) + \sigma(z, y))$ for all $x, y, z \in X$. -/
@[expose]
def IsWeakPartialBMetric (s : ℝ) (σ : X → X → ℝ) : Prop :=
  1 ≤ s ∧ (∀ x y, 0 ≤ σ x y) ∧ (∀ x y, σ x x = σ x y ↔ x = y) ∧
    (∀ x y, σ x x ≤ σ x y) ∧ (∀ x y, σ x y = σ y x) ∧ ∀ x y z, σ x y ≤ s * (σ x z + σ z y)

lemma isWeakPartialBMetric_def (s : ℝ) (σ : X → X → ℝ) :
    IsWeakPartialBMetric s σ =
      (1 ≤ s ∧ (∀ x y, 0 ≤ σ x y) ∧ (∀ x y, σ x x = σ x y ↔ x = y) ∧
        (∀ x y, σ x x ≤ σ x y) ∧ (∀ x y, σ x y = σ y x) ∧
          ∀ x y z, σ x y ≤ s * (σ x z + σ z y)) := rfl

@[grind =]
lemma isWeakPartialBMetric_iff {s : ℝ} {σ : X → X → ℝ} :
    IsWeakPartialBMetric s σ ↔
      1 ≤ s ∧ (∀ x y, 0 ≤ σ x y) ∧ (∀ x y, σ x x = σ x y ↔ x = y) ∧
        (∀ x y, σ x x ≤ σ x y) ∧ (∀ x y, σ x y = σ y x) ∧
          ∀ x y z, σ x y ≤ s * (σ x z + σ z y) := Iff.rfl

/-- A weak partial $b$-metric with constant $s = 1$ is equivalently a weak partial metric. -/
@[simp, grind =]
theorem isWeakPartialBMetric_one_iff {q : X → X → ℝ} :
    IsWeakPartialBMetric 1 q ↔ IsWeakPartialMetric q := by
  simp [IsWeakPartialBMetric, IsWeakPartialMetric]

/-- Every weak partial metric is a weak partial $b$-metric with constant $s = 1$. -/
theorem IsWeakPartialMetric.isWeakPartialBMetric {q : X → X → ℝ} (hq : IsWeakPartialMetric q) :
    IsWeakPartialBMetric 1 q :=
  isWeakPartialBMetric_one_iff.mpr hq

/-- The constant $s$ of a weak partial $b$-metric satisfies $1 \le s$. -/
lemma IsWeakPartialBMetric.one_le {s : ℝ} {σ : X → X → ℝ} (hσ : IsWeakPartialBMetric s σ) :
    1 ≤ s := hσ.1

/-- The constant $s$ of a weak partial $b$-metric is strictly positive. -/
lemma IsWeakPartialBMetric.pos {s : ℝ} {σ : X → X → ℝ} (hσ : IsWeakPartialBMetric s σ) :
    0 < s := zero_lt_one.trans_le hσ.one_le

/-- The constant $s$ of a weak partial $b$-metric is nonnegative. -/
lemma IsWeakPartialBMetric.s_nonneg {s : ℝ} {σ : X → X → ℝ} (hσ : IsWeakPartialBMetric s σ) :
    0 ≤ s := hσ.pos.le

/-- Every weak partial $b$-metric takes nonnegative values. -/
lemma IsWeakPartialBMetric.nonneg {s : ℝ} {σ : X → X → ℝ} (hσ : IsWeakPartialBMetric s σ)
    (x y : X) : 0 ≤ σ x y := hσ.2.1 x y

/-- In a weak partial $b$-metric space, $\sigma(x, x) = \sigma(x, y)$ holds if and only if
$x = y$. -/
lemma IsWeakPartialBMetric.self_eq_iff {s : ℝ} {σ : X → X → ℝ} (hσ : IsWeakPartialBMetric s σ)
    {x y : X} : σ x x = σ x y ↔ x = y := hσ.2.2.1 x y

/-- Small self-distance in the first argument: $\sigma(x, x) \le \sigma(x, y)$. -/
lemma IsWeakPartialBMetric.self_le {s : ℝ} {σ : X → X → ℝ} (hσ : IsWeakPartialBMetric s σ)
    (x y : X) : σ x x ≤ σ x y := hσ.2.2.2.1 x y

/-- Symmetry of a weak partial $b$-metric. -/
lemma IsWeakPartialBMetric.symm {s : ℝ} {σ : X → X → ℝ} (hσ : IsWeakPartialBMetric s σ)
    (x y : X) : σ x y = σ y x := hσ.2.2.2.2.1 x y

/-- Small self-distance in the second argument: $\sigma(y, y) \le \sigma(x, y)$. -/
lemma IsWeakPartialBMetric.self_le_right {s : ℝ} {σ : X → X → ℝ} (hσ : IsWeakPartialBMetric s σ)
    (x y : X) : σ y y ≤ σ x y := by
  rw [hσ.symm x y]
  exact hσ.self_le y x

/-- Distinct points satisfy $\sigma(x, x) < \sigma(x, y)$. -/
lemma IsWeakPartialBMetric.self_lt_of_ne {s : ℝ} {σ : X → X → ℝ} (hσ : IsWeakPartialBMetric s σ)
    {x y : X} (hxy : x ≠ y) : σ x x < σ x y :=
  lt_of_le_of_ne (hσ.self_le x y) (mt hσ.self_eq_iff.mp hxy)

/-- Distinct points in a weak partial $b$-metric space have strictly positive distance. -/
lemma IsWeakPartialBMetric.pos_of_ne {s : ℝ} {σ : X → X → ℝ} (hσ : IsWeakPartialBMetric s σ)
    {x y : X} (hxy : x ≠ y) : 0 < σ x y :=
  lt_of_le_of_lt (hσ.nonneg x x) (hσ.self_lt_of_ne hxy)

/-- Zero weak partial $b$-distance forces equality of points. -/
lemma IsWeakPartialBMetric.eq_of_eq_zero {s : ℝ} {σ : X → X → ℝ} (hσ : IsWeakPartialBMetric s σ)
    {x y : X} (h : σ x y = 0) : x = y := by
  have hxx : σ x x = 0 := le_antisymm ((hσ.self_le x y).trans_eq h) (hσ.nonneg x x)
  exact hσ.self_eq_iff.mp (hxx.trans h.symm)

/-- Relaxed triangle inequality of a weak partial $b$-metric with constant $s$. -/
lemma IsWeakPartialBMetric.triangle {s : ℝ} {σ : X → X → ℝ} (hσ : IsWeakPartialBMetric s σ)
    (x y z : X) : σ x y ≤ s * (σ x z + σ z y) := hσ.2.2.2.2.2 x y z

/-- Monotonicity in the constant $s$: if $\sigma$ is a weak partial $b$-metric with constant $s$
and $s \le s'$, then $\sigma$ is also a weak partial $b$-metric with constant $s'$. -/
theorem IsWeakPartialBMetric.mono_const {s : ℝ} {σ : X → X → ℝ} (hσ : IsWeakPartialBMetric s σ)
    {s' : ℝ} (hss' : s ≤ s') : IsWeakPartialBMetric s' σ := by
  refine ⟨hσ.one_le.trans hss', hσ.nonneg, fun _ _ ↦ hσ.self_eq_iff, hσ.self_le, hσ.symm,
    fun x y z ↦ ?_⟩
  calc
    σ x y ≤ s * (σ x z + σ z y) := hσ.triangle x y z
    _ ≤ s' * (σ x z + σ z y) :=
      mul_le_mul_of_nonneg_right hss' (add_nonneg (hσ.nonneg x z) (hσ.nonneg z y))

/-- Every $b$-metric with constant $s$ is a weak partial $b$-metric with the same constant $s$. -/
theorem IsBMetric.isWeakPartialBMetric {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) :
    IsWeakPartialBMetric s d := by
  refine ⟨hd.one_le, hd.nonneg, fun x y ↦ ?_, fun x y ↦ ?_, hd.symm, hd.triangle⟩
  · rw [hd.self x, eq_comm]
    exact hd.eq_zero_iff
  · rw [hd.self x]
    exact hd.nonneg x y

/-- A weak partial $b$-metric with constant $s$ is a $b$-metric with constant $s$ if and only if
all self-distances vanish. -/
theorem IsWeakPartialBMetric.isBMetric_iff_forall_self_zero {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) : IsBMetric s σ ↔ ∀ x, σ x x = 0 := by
  constructor
  · exact fun hd x ↦ hd.self x
  · intro h0
    refine isBMetric_iff.mpr ⟨hσ.one_le, hσ.nonneg, fun x y ↦ ?_, hσ.symm, hσ.triangle⟩
    rw [← h0 x, eq_comm]
    exact hσ.self_eq_iff

/-- Matthews's strong partial metric: $q : X \times X \to \mathbb{R}$ is nonnegative, satisfies
$(q(x, x) = q(x, y) \wedge q(y, y) = q(x, y)) \iff x = y$, $q(x, x) \le q(x, y)$, symmetry, and
the strong partial triangle inequality $q(x, y) \le q(x, z) + q(z, y) - q(z, z)$. -/
@[expose]
def IsStrongPartialMetric (q : X → X → ℝ) : Prop :=
  (∀ x y, 0 ≤ q x y) ∧ (∀ x y, q x x = q x y ∧ q y y = q x y ↔ x = y) ∧
    (∀ x y, q x x ≤ q x y) ∧ (∀ x y, q x y = q y x) ∧
    ∀ x y z, q x y ≤ q x z + q z y - q z z

lemma isStrongPartialMetric_def (q : X → X → ℝ) :
    IsStrongPartialMetric q =
      ((∀ x y, 0 ≤ q x y) ∧ (∀ x y, q x x = q x y ∧ q y y = q x y ↔ x = y) ∧
        (∀ x y, q x x ≤ q x y) ∧ (∀ x y, q x y = q y x) ∧
        ∀ x y z, q x y ≤ q x z + q z y - q z z) := rfl

@[grind =]
lemma isStrongPartialMetric_iff {q : X → X → ℝ} :
    IsStrongPartialMetric q ↔
      (∀ x y, 0 ≤ q x y) ∧ (∀ x y, q x x = q x y ∧ q y y = q x y ↔ x = y) ∧
        (∀ x y, q x x ≤ q x y) ∧ (∀ x y, q x y = q y x) ∧
        ∀ x y z, q x y ≤ q x z + q z y - q z z := Iff.rfl

/-- Every strong partial metric takes nonnegative values. -/
lemma IsStrongPartialMetric.nonneg {q : X → X → ℝ} (hq : IsStrongPartialMetric q) (x y : X) :
    0 ≤ q x y := hq.1 x y

/-- Equality characterization in a strong partial metric space. -/
lemma IsStrongPartialMetric.self_eq_iff {q : X → X → ℝ} (hq : IsStrongPartialMetric q) {x y : X} :
    q x x = q x y ∧ q y y = q x y ↔ x = y := hq.2.1 x y

/-- Small self-distance in the first argument for a strong partial metric. -/
lemma IsStrongPartialMetric.self_le {q : X → X → ℝ} (hq : IsStrongPartialMetric q) (x y : X) :
    q x x ≤ q x y := hq.2.2.1 x y

/-- Symmetry of a strong partial metric. -/
lemma IsStrongPartialMetric.symm {q : X → X → ℝ} (hq : IsStrongPartialMetric q) (x y : X) :
    q x y = q y x := hq.2.2.2.1 x y

/-- Small self-distance in the second argument for a strong partial metric. -/
lemma IsStrongPartialMetric.self_le_right {q : X → X → ℝ} (hq : IsStrongPartialMetric q)
    (x y : X) : q y y ≤ q x y := by
  rw [hq.symm x y]
  exact hq.self_le y x

/-- Strong partial-metric triangle inequality $q(x, y) \le q(x, z) + q(z, y) - q(z, z)$. -/
lemma IsStrongPartialMetric.triangle {q : X → X → ℝ} (hq : IsStrongPartialMetric q) (x y z : X) :
    q x y ≤ q x z + q z y - q z z := hq.2.2.2.2 x y z

end WeakPartialBMetric

/-! ### Convergence, Symmetrized Distance $\sigma^s$, Cauchy Sequences, and Completeness -/

section ConvergenceAndSymmDist

variable {X : Type*}

/-- Sequential convergence in $(X, \sigma)$ (Section 3, Definition 3.2, `main.tex:151-155`): a
sequence $(x_n)_{n \in \mathbb{N}}$ converges to $l \in X$ if
$\lim_{n \to \infty} \sigma(l, x_n) = \sigma(l, l)$. -/
@[expose]
def WeakPartialBConvergesTo (σ : X → X → ℝ) (x : ℕ → X) (l : X) : Prop :=
  Tendsto (fun n ↦ σ l (x n)) atTop (nhds (σ l l))

lemma weakPartialBConvergesTo_def (σ : X → X → ℝ) (x : ℕ → X) (l : X) :
    WeakPartialBConvergesTo σ x l = Tendsto (fun n ↦ σ l (x n)) atTop (nhds (σ l l)) := rfl

@[grind =]
lemma weakPartialBConvergesTo_iff {σ : X → X → ℝ} {x : ℕ → X} {l : X} :
    WeakPartialBConvergesTo σ x l ↔ Tendsto (fun n ↦ σ l (x n)) atTop (nhds (σ l l)) := Iff.rfl

/-- By symmetry of a weak partial $b$-metric, convergence to $l$ is equivalent to
$\lim_{n \to \infty} \sigma(x_n, l) = \sigma(l, l)$. -/
theorem IsWeakPartialBMetric.weakPartialBConvergesTo_iff_right {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {x : ℕ → X} {l : X} :
    WeakPartialBConvergesTo σ x l ↔ Tendsto (fun n ↦ σ (x n) l) atTop (nhds (σ l l)) := by
  rw [weakPartialBConvergesTo_iff]
  simp_rw [hσ.symm l]

/-- Every constant sequence converges to its constant value under `WeakPartialBConvergesTo`. -/
theorem weakPartialBConvergesTo_const (σ : X → X → ℝ) (l : X) :
    WeakPartialBConvergesTo σ (fun _ ↦ l) l :=
  tendsto_const_nhds

/-- The symmetrized distance $\sigma^s(x, y) = \sigma(x, y) - \frac{\sigma(x, x) + \sigma(y, y)}{2}$
associated with $\sigma : X \times X \to \mathbb{R}$ (Section 3, Remark 3.1, label: `E1`,
`main.tex:156-163`). -/
@[expose]
noncomputable def symmDist (σ : X → X → ℝ) (x y : X) : ℝ :=
  σ x y - (σ x x + σ y y) / 2

lemma symmDist_def (σ : X → X → ℝ) (x y : X) :
    symmDist σ x y = σ x y - (σ x x + σ y y) / 2 := rfl

@[simp, grind =]
lemma symmDist_self (σ : X → X → ℝ) (x : X) : symmDist σ x x = 0 := by
  rw [symmDist_def]
  ring

/-- Decomposition of $\sigma^s(x, y)$ as the average of $\sigma(x, y) - \sigma(x, x)$ and
$\sigma(x, y) - \sigma(y, y)$. -/
lemma symmDist_eq_half_add (σ : X → X → ℝ) (x y : X) :
    symmDist σ x y = ((σ x y - σ x x) + (σ x y - σ y y)) / 2 := by
  rw [symmDist_def]
  ring

/-- Nonnegativity of $\sigma^s$ for any weak partial $b$-metric $\sigma$. -/
theorem IsWeakPartialBMetric.symmDist_nonneg {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) (x y : X) : 0 ≤ symmDist σ x y := by
  rw [symmDist_eq_half_add]
  linarith [hσ.self_le x y, hσ.self_le_right x y]

/-- Separation of $\sigma^s$ for a weak partial $b$-metric: $\sigma^s(x, y) = 0 \iff x = y$. -/
theorem IsWeakPartialBMetric.symmDist_eq_zero_iff {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {x y : X} : symmDist σ x y = 0 ↔ x = y := by
  constructor
  · intro h
    rw [symmDist_eq_half_add] at h
    have h1 : 0 ≤ σ x y - σ x x := sub_nonneg.mpr (hσ.self_le x y)
    have h2 : 0 ≤ σ x y - σ y y := sub_nonneg.mpr (hσ.self_le_right x y)
    have hxx : σ x x = σ x y := by linarith
    exact hσ.self_eq_iff.mp hxx
  · rintro rfl
    exact symmDist_self σ x

/-- Distinct points have strictly positive symmetrized distance $\sigma^s(x, y) > 0$. -/
theorem IsWeakPartialBMetric.symmDist_pos_of_ne {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {x y : X} (hxy : x ≠ y) : 0 < symmDist σ x y :=
  lt_of_le_of_ne (hσ.symmDist_nonneg x y) (Ne.symm (mt hσ.symmDist_eq_zero_iff.mp hxy))

/-- Symmetry of $\sigma^s$ for a weak partial $b$-metric. -/
theorem IsWeakPartialBMetric.symmDist_symm {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) (x y : X) : symmDist σ x y = symmDist σ y x := by
  rw [symmDist_def, symmDist_def, hσ.symm x y, add_comm]

/-- Upper bound $\sigma^s(x, y) \le \sigma(x, y)$ for any weak partial $b$-metric $\sigma$. -/
theorem IsWeakPartialBMetric.symmDist_le {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) (x y : X) : symmDist σ x y ≤ σ x y := by
  rw [symmDist_def]
  linarith [hσ.nonneg x x, hσ.nonneg y y]

/-- Exact characterization of convergence in $(X, \sigma^s)$ for a weak partial $b$-metric:
$\sigma^s(x_n, l) \to 0$ if and only if both $\sigma(x_n, l) \to \sigma(l, l)$ and
$\sigma(x_n, x_n) \to \sigma(l, l)$. -/
theorem IsWeakPartialBMetric.convergesTo_symmDist_iff {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {x : ℕ → X} {l : X} :
    ConvergesTo (symmDist σ) x l ↔
      Tendsto (fun n ↦ σ (x n) l) atTop (nhds (σ l l)) ∧
        Tendsto (fun n ↦ σ (x n) (x n)) atTop (nhds (σ l l)) := by
  rw [convergesTo_iff]
  constructor
  · intro h
    have h2 : Tendsto (fun n ↦ 2 * symmDist σ (x n) l) atTop (nhds 0) := by
      simpa using h.const_mul 2
    have hsub_l : Tendsto (fun n ↦ σ (x n) l - σ l l) atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun n ↦ ?_)
        (fun n ↦ ?_)
      · exact sub_nonneg.mpr (hσ.self_le_right (x n) l)
      · rw [symmDist_eq_half_add]
        linarith [hσ.self_le (x n) l]
    have hsub_n : Tendsto (fun n ↦ σ (x n) l - σ (x n) (x n)) atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun n ↦ ?_)
        (fun n ↦ ?_)
      · exact sub_nonneg.mpr (hσ.self_le (x n) l)
      · rw [symmDist_eq_half_add]
        linarith [hσ.self_le_right (x n) l]
    have hxl : Tendsto (fun n ↦ σ (x n) l) atTop (nhds (σ l l)) := by
      simpa using hsub_l.add_const (σ l l)
    have hxx : Tendsto (fun n ↦ σ (x n) (x n)) atTop (nhds (σ l l)) := by
      have hdiff := hxl.sub hsub_n
      simpa using hdiff
    exact ⟨hxl, hxx⟩
  · rintro ⟨hxl, hxx⟩
    have hcomb :
        Tendsto (fun n ↦ σ (x n) l - (σ (x n) (x n) + σ l l) / 2) atTop
          (nhds (σ l l - (σ l l + σ l l) / 2)) :=
      hxl.sub ((hxx.add_const (σ l l)).div_const 2)
    have hzero : σ l l - (σ l l + σ l l) / 2 = 0 := by ring
    rw [hzero] at hcomb
    simpa [symmDist_def] using hcomb

/-- Convergence in the symmetrized distance $\sigma^s$ implies `WeakPartialBConvergesTo` in
$(X, \sigma)$. -/
theorem IsWeakPartialBMetric.weakPartialBConvergesTo_of_convergesTo_symmDist {s : ℝ}
    {σ : X → X → ℝ} (hσ : IsWeakPartialBMetric s σ) {x : ℕ → X} {l : X}
    (h : ConvergesTo (symmDist σ) x l) : WeakPartialBConvergesTo σ x l :=
  hσ.weakPartialBConvergesTo_iff_right.mpr (hσ.convergesTo_symmDist_iff.mp h).1

private lemma tendsto_fst_atTop_nat : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop :=
  tendsto_atTop.mpr fun a ↦ eventually_atTop.mpr ⟨(a, 0), fun _ hp ↦ hp.1⟩

private lemma tendsto_snd_atTop_nat : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop :=
  tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨(0, b), fun _ hp ↦ hp.2⟩

/-- If $x_n \to l$ in $(X, \sigma^s)$ and $\sigma(l, l) = 0$, then the double sequence
$\sigma(x_m, x_n)$ converges to $0$ as $(m, n) \to \infty$. -/
theorem IsWeakPartialBMetric.tendsto_pair_of_convergesTo_symmDist_of_self_zero {s : ℝ}
    {σ : X → X → ℝ} (hσ : IsWeakPartialBMetric s σ) {x : ℕ → X} {l : X}
    (h : ConvergesTo (symmDist σ) x l) (hl : σ l l = 0) :
    Tendsto (fun p : ℕ × ℕ ↦ σ (x p.1) (x p.2)) atTop (nhds 0) := by
  have hxl : Tendsto (fun n ↦ σ (x n) l) atTop (nhds 0) := by
    simpa [hl] using (hσ.convergesTo_symmDist_iff.mp h).1
  have hupper : Tendsto (fun p : ℕ × ℕ ↦ s * (σ (x p.1) l + σ (x p.2) l)) atTop (nhds 0) := by
    have hsum := (hxl.comp tendsto_fst_atTop_nat).add (hxl.comp tendsto_snd_atTop_nat)
    simpa using hsum.const_mul s
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun p ↦ hσ.nonneg (x p.1) (x p.2)) (fun p ↦ ?_)
  calc
    σ (x p.1) (x p.2) ≤ s * (σ (x p.1) l + σ l (x p.2)) := hσ.triangle (x p.1) (x p.2) l
    _ = s * (σ (x p.1) l + σ (x p.2) l) := by rw [hσ.symm l (x p.2)]

/-- Under a weak partial $b$-metric with constant $s$, $\sigma^s$ is a $b$-metric with constant $s$
if and only if $\sigma^s$ satisfies the $b$-triangle inequality with constant $s$. -/
theorem IsWeakPartialBMetric.isBMetric_symmDist_iff {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) :
    IsBMetric s (symmDist σ) ↔
      ∀ x y z, symmDist σ x y ≤ s * (symmDist σ x z + symmDist σ z y) := by
  rw [isBMetric_iff]
  exact ⟨fun h ↦ h.2.2.2.2, fun htri ↦
    ⟨hσ.one_le, hσ.symmDist_nonneg, fun _ _ ↦ hσ.symmDist_eq_zero_iff, hσ.symmDist_symm, htri⟩⟩

/-- When all self-distances equal $c$, the symmetrized distance simplifies to
$\sigma^s(x, y) = \sigma(x, y) - c$. -/
lemma symmDist_of_const_self {σ : X → X → ℝ} (c : ℝ) (hc : ∀ x, σ x x = c) (x y : X) :
    symmDist σ x y = σ x y - c := by
  rw [symmDist_def, hc x, hc y]
  ring

/-- If all self-distances of a weak partial $b$-metric $\sigma$ vanish, then $\sigma^s = \sigma$ is
a $b$-metric with constant $s$. -/
theorem IsWeakPartialBMetric.isBMetric_symmDist_of_forall_self_zero {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) (h0 : ∀ x, σ x x = 0) : IsBMetric s (symmDist σ) := by
  have heq : symmDist σ = σ := by
    ext x y
    simpa using symmDist_of_const_self 0 h0 x y
  rw [heq]
  exact hσ.isBMetric_iff_forall_self_zero.mpr h0

/-- Adding any nonnegative constant $c \ge 0$ to a $b$-metric $d$ produces a weak partial
$b$-metric with the same constant $s$. -/
theorem IsBMetric.isWeakPartialBMetric_add_const {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    {c : ℝ} (hc : 0 ≤ c) : IsWeakPartialBMetric s (fun x y ↦ d x y + c) := by
  refine ⟨hd.one_le, fun x y ↦ add_nonneg (hd.nonneg x y) hc, fun x y ↦ ?_, fun x y ↦ ?_,
    fun x y ↦ by simp [hd.symm x y], fun x y z ↦ ?_⟩
  · dsimp only
    constructor
    · intro h
      exact hd.eq_zero_iff.mp (by linarith [hd.self x])
    · rintro rfl
      rfl
  · dsimp only
    linarith [hd.self x, hd.nonneg x y]
  · have htri := hd.triangle x y z
    have h1 := hd.one_le
    nlinarith

/-- Adding a constant $c$ to a $b$-metric $d$ leaves `symmDist` unchanged and equal to $d$. -/
lemma IsBMetric.symmDist_add_const_eq {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d) (c : ℝ) :
    symmDist (fun x y ↦ d x y + c) = d := by
  ext x y
  rw [symmDist_def, hd.self x, hd.self y]
  ring

/-- For any constant shift $d + c$ of a $b$-metric $d$, the symmetrized distance is a $b$-metric
with constant $s$. -/
theorem IsBMetric.isBMetric_symmDist_add_const {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    (c : ℝ) : IsBMetric s (symmDist (fun x y ↦ d x y + c)) := by
  rw [hd.symmDist_add_const_eq c]
  exact hd

/-- Matthews's symmetrization theorem: for every strong partial metric $q$, `symmDist q` is an
ordinary metric (`IsBMetric 1 (symmDist q)`). -/
theorem IsStrongPartialMetric.isBMetric_one_symmDist {q : X → X → ℝ}
    (hq : IsStrongPartialMetric q) : IsBMetric 1 (symmDist q) := by
  refine isBMetric_iff.mpr ⟨le_rfl, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · rw [symmDist_eq_half_add]
    linarith [hq.self_le x y, hq.self_le_right x y]
  · constructor
    · intro h
      rw [symmDist_eq_half_add] at h
      have h1 : 0 ≤ q x y - q x x := sub_nonneg.mpr (hq.self_le x y)
      have h2 : 0 ≤ q x y - q y y := sub_nonneg.mpr (hq.self_le_right x y)
      exact hq.self_eq_iff.mp ⟨by linarith, by linarith⟩
    · rintro rfl
      exact symmDist_self q x
  · rw [symmDist_def, symmDist_def, hq.symm x y, add_comm]
  · simp only [symmDist_def, one_mul]
    linarith [hq.triangle x y z]

/-- Under Matthews's strong partial-metric axioms, convergence in `symmDist q` is equivalent to
$\lim_{m,n\to\infty} q(x_m, x_n) = q(l, l)$ and $\lim_{n\to\infty} q(x_n, l) = q(l, l)$. -/
theorem IsStrongPartialMetric.convergesTo_symmDist_iff_pair {q : X → X → ℝ}
    (hq : IsStrongPartialMetric q) {x : ℕ → X} {l : X} :
    ConvergesTo (symmDist q) x l ↔
      Tendsto (fun p : ℕ × ℕ ↦ q (x p.1) (x p.2)) atTop (nhds (q l l)) ∧
        Tendsto (fun n ↦ q (x n) l) atTop (nhds (q l l)) := by
  rw [convergesTo_iff]
  constructor
  · intro h
    have h2 : Tendsto (fun n ↦ 2 * symmDist q (x n) l) atTop (nhds 0) := by
      simpa using h.const_mul 2
    have hsub_l : Tendsto (fun n ↦ q (x n) l - q l l) atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
        (fun n ↦ sub_nonneg.mpr (hq.self_le_right (x n) l)) (fun n ↦ ?_)
      rw [symmDist_eq_half_add]
      linarith [hq.self_le (x n) l]
    have hsub_n : Tendsto (fun n ↦ q (x n) l - q (x n) (x n)) atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
        (fun n ↦ sub_nonneg.mpr (hq.self_le (x n) l)) (fun n ↦ ?_)
      rw [symmDist_eq_half_add]
      linarith [hq.self_le_right (x n) l]
    have hxl : Tendsto (fun n ↦ q (x n) l) atTop (nhds (q l l)) := by
      simpa using hsub_l.add_const (q l l)
    have hxx : Tendsto (fun n ↦ q (x n) (x n)) atTop (nhds (q l l)) := by
      simpa using hxl.sub hsub_n
    have hlow : Tendsto (fun p : ℕ × ℕ ↦ q (x p.1) (x p.1)) atTop (nhds (q l l)) :=
      hxx.comp tendsto_fst_atTop_nat
    have hhigh :
        Tendsto (fun p : ℕ × ℕ ↦ q (x p.1) l + q (x p.2) l - q l l) atTop (nhds (q l l)) := by
      have hsum :=
        ((hxl.comp tendsto_fst_atTop_nat).add (hxl.comp tendsto_snd_atTop_nat)).sub_const (q l l)
      simpa using hsum
    have hpair : Tendsto (fun p : ℕ × ℕ ↦ q (x p.1) (x p.2)) atTop (nhds (q l l)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh
        (fun p ↦ hq.self_le (x p.1) (x p.2)) (fun p ↦ ?_)
      have htri := hq.triangle (x p.1) (x p.2) l
      rwa [hq.symm l (x p.2)] at htri
    exact ⟨hpair, hxl⟩
  · rintro ⟨hpair, hxl⟩
    have hdiag : Tendsto (fun n : ℕ ↦ (n, n)) atTop atTop :=
      tendsto_atTop.mpr fun ⟨a, b⟩ ↦ eventually_atTop.mpr
        ⟨max a b, fun n hn ↦ ⟨(le_max_left a b).trans hn, (le_max_right a b).trans hn⟩⟩
    have hxx : Tendsto (fun n ↦ q (x n) (x n)) atTop (nhds (q l l)) := hpair.comp hdiag
    have hcomb :
        Tendsto (fun n ↦ q (x n) l - (q (x n) (x n) + q l l) / 2) atTop
          (nhds (q l l - (q l l + q l l) / 2)) :=
      hxl.sub ((hxx.add_const (q l l)).div_const 2)
    have hzero : q l l - (q l l + q l l) / 2 = 0 := by ring
    rw [hzero] at hcomb
    simpa [symmDist_def] using hcomb

/-- A sequence $(x_n)_{n \in \mathbb{N}}$ is *Cauchy* in $(X, \sigma)$ if it is Cauchy in
$(X, \sigma^s)$ (Section 3, Definition 3.3 (1), `main.tex:164-170`). -/
@[expose]
def IsWeakPartialBCauchy (σ : X → X → ℝ) (x : ℕ → X) : Prop :=
  IsCauchySeq (symmDist σ) x

lemma isWeakPartialBCauchy_def (σ : X → X → ℝ) (x : ℕ → X) :
    IsWeakPartialBCauchy σ x = IsCauchySeq (symmDist σ) x := rfl

@[grind =]
lemma isWeakPartialBCauchy_iff {σ : X → X → ℝ} {x : ℕ → X} :
    IsWeakPartialBCauchy σ x ↔ IsCauchySeq (symmDist σ) x := Iff.rfl

/-- Any sequence whose pairwise weak partial $b$-distances $\sigma(x_m, x_n)$ tend to $0$ is
Cauchy in $(X, \sigma)$. -/
theorem IsWeakPartialBMetric.isWeakPartialBCauchy_of_forall_eps {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {x : ℕ → X}
    (h : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, σ (x m) (x n) < ε) :
    IsWeakPartialBCauchy σ x := by
  rw [isWeakPartialBCauchy_iff, isCauchySeq_iff]
  intro ε hε
  rcases h ε hε with ⟨N, hN⟩
  exact ⟨N, fun m hm n hn ↦ (hσ.symmDist_le (x m) (x n)).trans_lt (hN m hm n hn)⟩

/-- A weak partial $b$-metric space $(X, \sigma)$ is *complete* if $(X, \sigma^s)$ is complete
(Section 3, Definition 3.3 (2), `main.tex:164-170`). -/
@[expose]
def IsWeakPartialBComplete (σ : X → X → ℝ) : Prop :=
  IsComplete (symmDist σ)

lemma isWeakPartialBComplete_def (σ : X → X → ℝ) :
    IsWeakPartialBComplete σ = IsComplete (symmDist σ) := rfl

@[grind =]
lemma isWeakPartialBComplete_iff {σ : X → X → ℝ} :
    IsWeakPartialBComplete σ ↔ IsComplete (symmDist σ) := Iff.rfl

end ConvergenceAndSymmDist

/-! ### Open Balls, Weak Partial $b$-Topology, Point-to-Set Distance, and $CB^\sigma(X)$ -/

section TopologyAndHyperspace

variable {X : Type*}

/-- The open ball $B_\sigma(x, r) = \{y \in X \mid \sigma(x, y) < \sigma(x, x) + r\}$ in a weak
partial $b$-metric space. -/
@[expose]
def wpbBall (σ : X → X → ℝ) (x : X) (r : ℝ) : Set X :=
  {y | σ x y < σ x x + r}

lemma wpbBall_def (σ : X → X → ℝ) (x : X) (r : ℝ) :
    wpbBall σ x r = {y | σ x y < σ x x + r} := rfl

@[simp, grind =]
lemma mem_wpbBall_iff {σ : X → X → ℝ} {x y : X} {r : ℝ} :
    y ∈ wpbBall σ x r ↔ σ x y < σ x x + r := Iff.rfl

/-- Every center belongs to its open weak partial $b$-ball of strictly positive radius. -/
lemma mem_wpbBall_self (σ : X → X → ℝ) (x : X) {r : ℝ} (hr : 0 < r) :
    x ∈ wpbBall σ x r := by
  simp [hr]

/-- Monotonicity of `wpbBall` with respect to the radius. -/
lemma wpbBall_subset_wpbBall {σ : X → X → ℝ} {x : X} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    wpbBall σ x r₁ ⊆ wpbBall σ x r₂ :=
  fun _ hy ↦ lt_of_lt_of_le hy (add_le_add_right hr _)

/-- The ball-generated topology $\tau_\sigma$ on $X$: a subset $U \subseteq X$ is open if every
$x \in U$ admits some $r > 0$ with $B_\sigma(x, r) \subseteq U$. -/
@[expose, instance_reducible]
def wpbTopology (σ : X → X → ℝ) : TopologicalSpace X where
  IsOpen U := ∀ x ∈ U, ∃ r > 0, wpbBall σ x r ⊆ U
  isOpen_univ := fun _ _ ↦ ⟨1, zero_lt_one, subset_univ _⟩
  isOpen_inter := by
    intro U V hU hV x ⟨hxU, hxV⟩
    rcases hU x hxU with ⟨r₁, hr₁, hsub₁⟩
    rcases hV x hxV with ⟨r₂, hr₂, hsub₂⟩
    exact ⟨min r₁ r₂, lt_min hr₁ hr₂, subset_inter
      ((wpbBall_subset_wpbBall (min_le_left _ _)).trans hsub₁)
      ((wpbBall_subset_wpbBall (min_le_right _ _)).trans hsub₂)⟩
  isOpen_sUnion := by
    intro S hS x ⟨U, hUS, hxU⟩
    rcases hS U hUS x hxU with ⟨r, hr, hsub⟩
    exact ⟨r, hr, hsub.trans (subset_sUnion_of_mem hUS)⟩

lemma isOpen_wpbTopology_iff {σ : X → X → ℝ} {U : Set X} :
    @IsOpen X (wpbTopology σ) U ↔ ∀ x ∈ U, ∃ r > 0, wpbBall σ x r ⊆ U := Iff.rfl

/-- A subset $U \subseteq X$ is *closed* in $(X, \sigma)$ if it is closed in `wpbTopology σ`. -/
@[expose]
def IsWPBClosed (σ : X → X → ℝ) (U : Set X) : Prop :=
  @IsClosed X (wpbTopology σ) U

lemma isWPBClosed_def (σ : X → X → ℝ) (U : Set X) :
    IsWPBClosed σ U = @IsClosed X (wpbTopology σ) U := rfl

@[grind =]
lemma isWPBClosed_iff {σ : X → X → ℝ} {U : Set X} :
    IsWPBClosed σ U ↔ @IsClosed X (wpbTopology σ) U := Iff.rfl

/-- In a weak partial $b$-metric space, the set $\{\sigma(x, u) \mid u \in U\}$ is bounded below. -/
theorem IsWeakPartialBMetric.bddBelow_image_dist_wpb {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) (x : X) (U : Set X) :
    BddBelow ((fun u ↦ σ x u) '' U) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨u, _, rfl⟩
  exact hσ.nonneg x u

/-- For any nonempty $U \subseteq X$, $\sigma(x, x) \le \sigma(x, U)$. -/
theorem IsWeakPartialBMetric.self_le_ptSetDist {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {U : Set X} (hU : U.Nonempty) (x : X) :
    σ x x ≤ ptSetDist σ x U := by
  rw [ptSetDist_def]
  refine le_csInf (hU.image _) ?_
  rintro _ ⟨u, _, rfl⟩
  exact hσ.self_le x u

/-- Point-to-set distance $\sigma(x, U)$ is nonnegative for every nonempty $U \subseteq X$. -/
theorem IsWeakPartialBMetric.ptSetDist_nonneg_wpb {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {U : Set X} (hU : U.Nonempty) (x : X) :
    0 ≤ ptSetDist σ x U :=
  (hσ.nonneg x x).trans (hσ.self_le_ptSetDist hU x)

/-- For every $u \in U$, $\sigma(x, U) \le \sigma(x, u)$. -/
theorem IsWeakPartialBMetric.ptSetDist_le_of_mem {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {U : Set X} {u : X} (x : X) (hu : u ∈ U) :
    ptSetDist σ x U ≤ σ x u := by
  rw [ptSetDist_def]
  exact csInf_le (hσ.bddBelow_image_dist_wpb x U) ⟨u, hu, rfl⟩

/-- Greatest-lower-bound characterization of $\sigma(x, U)$ for nonempty $U \subseteq X$. -/
theorem IsWeakPartialBMetric.le_ptSetDist_iff_wpb {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {U : Set X} (hU : U.Nonempty) {x : X} {r : ℝ} :
    r ≤ ptSetDist σ x U ↔ ∀ u ∈ U, r ≤ σ x u := by
  rw [ptSetDist_def, le_csInf_iff (hσ.bddBelow_image_dist_wpb x U) (hU.image _)]
  simp

/-- Approximation witness for point-to-set distance: if $U$ is nonempty and $\sigma(x, U) < r$,
then there exists $u \in U$ with $\sigma(x, u) < r$. -/
theorem IsWeakPartialBMetric.exists_dist_lt_of_ptSetDist_lt_wpb {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {U : Set X} (hU : U.Nonempty) {x : X} {r : ℝ}
    (hr : ptSetDist σ x U < r) : ∃ u ∈ U, σ x u < r := by
  rw [ptSetDist_def, csInf_lt_iff (hσ.bddBelow_image_dist_wpb x U) (hU.image _)] at hr
  rcases hr with ⟨_, ⟨u, hu, rfl⟩, hlt⟩
  exact ⟨u, hu, hlt⟩

/-- If $u \in U$, then $\sigma(u, U) = \sigma(u, u)$. -/
theorem IsWeakPartialBMetric.ptSetDist_eq_self_of_mem {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {U : Set X} {u : X} (hu : u ∈ U) :
    ptSetDist σ u U = σ u u :=
  le_antisymm (hσ.ptSetDist_le_of_mem u hu) (hσ.self_le_ptSetDist ⟨u, hu⟩ u)

/-- Relaxed $b$-triangle inequality for point-to-set distance in a weak partial $b$-metric space:
$\sigma(x, U) \le s (\sigma(x, y) + \sigma(y, U))$ for nonempty $U \subseteq X$. -/
theorem IsWeakPartialBMetric.ptSetDist_le_mul_add_wpb {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {U : Set X} (hU : U.Nonempty) (x y : X) :
    ptSetDist σ x U ≤ s * (σ x y + ptSetDist σ y U) := by
  have hle : ptSetDist σ x U / s - σ x y ≤ ptSetDist σ y U := by
    rw [hσ.le_ptSetDist_iff_wpb hU]
    intro u hu
    have hxu : ptSetDist σ x U ≤ s * (σ x y + σ y u) :=
      (hσ.ptSetDist_le_of_mem x hu).trans (hσ.triangle x u y)
    have hdiv : ptSetDist σ x U / s ≤ σ x y + σ y u :=
      (div_le_iff₀ hσ.pos).mpr (by linarith)
    linarith
  have hmul : (ptSetDist σ x U / s - σ x y) * s ≤ ptSetDist σ y U * s :=
    mul_le_mul_of_nonneg_right hle hσ.s_nonneg
  have hsne : s ≠ 0 := hσ.pos.ne'
  have hrew : (ptSetDist σ x U / s - σ x y) * s = ptSetDist σ x U - s * σ x y := by
    field_simp [hsne]
  linarith

/-- For any nonempty $U \subseteq X$, $\sigma(x, U) = 0$ implies $\sigma^s(x, U) = 0$. -/
theorem IsWeakPartialBMetric.ptSetDist_symmDist_eq_zero_of_ptSetDist_eq_zero {s : ℝ}
    {σ : X → X → ℝ} (hσ : IsWeakPartialBMetric s σ) {U : Set X} (hU : U.Nonempty) {x : X}
    (hx : ptSetDist σ x U = 0) : ptSetDist (symmDist σ) x U = 0 := by
  have hbdd : BddBelow ((fun u ↦ symmDist σ x u) '' U) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, _, rfl⟩
    exact hσ.symmDist_nonneg x u
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt : ptSetDist σ x U < ε := by linarith
    rcases hσ.exists_dist_lt_of_ptSetDist_lt_wpb hU hlt with ⟨u, huU, hxu⟩
    have hle1 : ptSetDist (symmDist σ) x U ≤ symmDist σ x u := by
      rw [ptSetDist_def]
      exact csInf_le hbdd ⟨u, huU, rfl⟩
    linarith [hσ.symmDist_le x u]
  · rw [ptSetDist_def]
    refine le_csInf (hU.image _) ?_
    rintro _ ⟨u, _, rfl⟩
    exact hσ.symmDist_nonneg x u

/-- Ball-intersection characterization of $\sigma(u, U) = \sigma(u, u)$ for nonempty
$U \subseteq X$. -/
theorem IsWeakPartialBMetric.ptSetDist_eq_self_iff_forall_wpbBall {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {U : Set X} (hU : U.Nonempty) (u : X) :
    ptSetDist σ u U = σ u u ↔ ∀ r > 0, (wpbBall σ u r ∩ U).Nonempty := by
  constructor
  · intro heq r hr
    have hlt : ptSetDist σ u U < σ u u + r := by linarith
    rcases hσ.exists_dist_lt_of_ptSetDist_lt_wpb hU hlt with ⟨y, hyU, huy⟩
    exact ⟨y, huy, hyU⟩
  · intro hballs
    refine le_antisymm ?_ (hσ.self_le_ptSetDist hU u)
    refine le_of_forall_pos_le_add fun r hr ↦ ?_
    rcases hballs r hr with ⟨y, hyB, hyU⟩
    exact (hσ.ptSetDist_le_of_mem u hyU).trans (mem_wpbBall_iff.mp hyB).le

/-- If $U \subseteq X$ is nonempty and $\sigma(u, U) = \sigma(u, u)$, then $u$ belongs to the
closure of $U$ in `wpbTopology σ` (Section 2, Remark 2.1; Section 3, Remark 3.2, label: `R1`). -/
theorem IsWeakPartialBMetric.mem_closure_wpbTopology_of_ptSetDist_eq_self {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {U : Set X} (hU : U.Nonempty) {u : X}
    (hu : ptSetDist σ u U = σ u u) : u ∈ @closure X (wpbTopology σ) U := by
  rw [@mem_closure_iff X (wpbTopology σ)]
  intro V hV huV
  rcases isOpen_wpbTopology_iff.mp hV u huV with ⟨r, hr, hsub⟩
  rcases (hσ.ptSetDist_eq_self_iff_forall_wpbBall hU u).mp hu r hr with ⟨y, hyB, hyU⟩
  exact ⟨y, hsub hyB, hyU⟩

/-- Exact characterization of closedness for nonempty subsets $U \subseteq X$ in `wpbTopology σ`:
$U$ is closed if and only if every $u \in X$ with $\sigma(u, U) = \sigma(u, u)$ belongs to $U$
(Section 2, Remark 2.1; Section 3, Remark 3.2, label: `R1`). -/
theorem IsWeakPartialBMetric.isWPBClosed_iff_ptSetDist_eq_self {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {U : Set X} (hU : U.Nonempty) :
    IsWPBClosed σ U ↔ ∀ u, ptSetDist σ u U = σ u u → u ∈ U := by
  constructor
  · intro hclosed u hu
    have hcl := hσ.mem_closure_wpbTopology_of_ptSetDist_eq_self hU hu
    rwa [@IsClosed.closure_eq X (wpbTopology σ) U hclosed] at hcl
  · intro hcond
    rw [isWPBClosed_iff, ← @isOpen_compl_iff X U (wpbTopology σ), isOpen_wpbTopology_iff]
    intro u hucompl
    have hne_dist : ptSetDist σ u U ≠ σ u u := fun heq ↦ hucompl (hcond u heq)
    have hlt : σ u u < ptSetDist σ u U :=
      lt_of_le_of_ne (hσ.self_le_ptSetDist hU u) hne_dist.symm
    refine ⟨ptSetDist σ u U - σ u u, sub_pos.mpr hlt, fun y hy hyU ↦ ?_⟩
    have hy_lt : σ u y < ptSetDist σ u U := by
      have hy' := mem_wpbBall_iff.mp hy
      linarith
    exact hy_lt.not_ge (hσ.ptSetDist_le_of_mem u hyU)

/-- Membership criterion for nonempty closed subsets $U \subseteq X$ in a weak partial $b$-metric
space: $u \in U \iff \sigma(u, U) = \sigma(u, u)$ (Section 2, Remark 2.1; Section 3, Remark 3.2,
label: `R1`). -/
theorem IsWPBClosed.mem_iff_ptSetDist_eq_self {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {U : Set X} (hU : IsWPBClosed σ U) (hne : U.Nonempty)
    {u : X} : u ∈ U ↔ ptSetDist σ u U = σ u u :=
  ⟨fun hu ↦ hσ.ptSetDist_eq_self_of_mem hu, (hσ.isWPBClosed_iff_ptSetDist_eq_self hne).mp hU u⟩

/-- Every open ball `wpbBall q x r` of a strong partial metric $q$ is an open set in
`wpbTopology q`. -/
theorem IsStrongPartialMetric.isOpen_wpbBall {q : X → X → ℝ} (hq : IsStrongPartialMetric q)
    (x : X) (r : ℝ) : @IsOpen X (wpbTopology q) (wpbBall q x r) := by
  rw [isOpen_wpbTopology_iff]
  intro y hy
  have hy' : q x y < q x x + r := mem_wpbBall_iff.mp hy
  refine ⟨q x x + r - q x y, sub_pos.mpr hy', fun z hz ↦ ?_⟩
  rw [mem_wpbBall_iff] at hz ⊢
  linarith [hq.triangle x z y]

/-- Under Matthews's strong partial-metric axioms, $u$ belongs to the closure of a nonempty set
$U$ in `wpbTopology q` if and only if $q(u, U) = q(u, u)$ (Section 2, Remark 2.1; Section 3,
Remark 3.2, label: `R1`). -/
theorem IsStrongPartialMetric.mem_closure_wpbTopology_iff_ptSetDist_eq_self {q : X → X → ℝ}
    (hq : IsStrongPartialMetric q) {U : Set X} (hU : U.Nonempty) {u : X} :
    u ∈ @closure X (wpbTopology q) U ↔ ptSetDist q u U = q u u := by
  have hbdd : BddBelow ((fun y ↦ q u y) '' U) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    exact hq.nonneg u y
  have hself_le : q u u ≤ ptSetDist q u U := by
    rw [ptSetDist_def]
    refine le_csInf (hU.image _) ?_
    rintro _ ⟨y, _, rfl⟩
    exact hq.self_le u y
  rw [@mem_closure_iff X (wpbTopology q)]
  constructor
  · intro hcl
    refine le_antisymm ?_ hself_le
    refine le_of_forall_pos_le_add fun r hr ↦ ?_
    rcases hcl (wpbBall q u r) (hq.isOpen_wpbBall u r) (mem_wpbBall_self q u hr) with
      ⟨y, hyB, hyU⟩
    have hle : ptSetDist q u U ≤ q u y := by
      rw [ptSetDist_def]
      exact csInf_le hbdd ⟨y, hyU, rfl⟩
    exact hle.trans (mem_wpbBall_iff.mp hyB).le
  · intro heq V hV huV
    rcases isOpen_wpbTopology_iff.mp hV u huV with ⟨r, hr, hsub⟩
    have hlt : ptSetDist q u U < q u u + r := by linarith
    rw [ptSetDist_def, csInf_lt_iff hbdd (hU.image _)] at hlt
    rcases hlt with ⟨_, ⟨y, hyU, rfl⟩, huy⟩
    exact ⟨y, hsub huy, hyU⟩

/-- Every singleton in a weak partial $b$-metric space is closed in `wpbTopology σ`. -/
theorem IsWeakPartialBMetric.isWPBClosed_singleton {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) (x : X) : IsWPBClosed σ ({x} : Set X) := by
  rw [hσ.isWPBClosed_iff_ptSetDist_eq_self (singleton_nonempty x)]
  intro u hu
  rw [ptSetDist_singleton] at hu
  exact mem_singleton_iff.mpr (hσ.self_eq_iff.mp hu.symm)

/-- Every singleton in a weak partial $b$-metric space is bounded with respect to $\sigma$. -/
theorem IsWeakPartialBMetric.isBoundedSet_singleton_wpb {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) (x : X) : IsBoundedSet σ ({x} : Set X) := by
  rw [isBoundedSet_iff]
  refine ⟨σ x x, hσ.nonneg x x, fun a ha b hb ↦ ?_⟩
  rw [mem_singleton_iff.mp ha, mem_singleton_iff.mp hb]

/-- A subset $U \subseteq X$ belongs to $CB^\sigma(X)$ (`IsWPBClosedBoundedSet σ U`) if it is
nonempty, closed in `wpbTopology σ`, and bounded with respect to $\sigma$. -/
@[expose]
def IsWPBClosedBoundedSet (σ : X → X → ℝ) (U : Set X) : Prop :=
  U.Nonempty ∧ IsWPBClosed σ U ∧ IsBoundedSet σ U

lemma isWPBClosedBoundedSet_def (σ : X → X → ℝ) (U : Set X) :
    IsWPBClosedBoundedSet σ U = (U.Nonempty ∧ IsWPBClosed σ U ∧ IsBoundedSet σ U) := rfl

@[grind =]
lemma isWPBClosedBoundedSet_iff {σ : X → X → ℝ} {U : Set X} :
    IsWPBClosedBoundedSet σ U ↔ U.Nonempty ∧ IsWPBClosed σ U ∧ IsBoundedSet σ U := Iff.rfl

/-- Every set in $CB^\sigma(X)$ is nonempty. -/
lemma IsWPBClosedBoundedSet.nonempty {σ : X → X → ℝ} {U : Set X}
    (hU : IsWPBClosedBoundedSet σ U) : U.Nonempty := hU.1

/-- Every set in $CB^\sigma(X)$ is closed in `wpbTopology σ`. -/
lemma IsWPBClosedBoundedSet.isWPBClosed {σ : X → X → ℝ} {U : Set X}
    (hU : IsWPBClosedBoundedSet σ U) : IsWPBClosed σ U := hU.2.1

/-- Every set in $CB^\sigma(X)$ is bounded with respect to $\sigma$. -/
lemma IsWPBClosedBoundedSet.isBoundedSet {σ : X → X → ℝ} {U : Set X}
    (hU : IsWPBClosedBoundedSet σ U) : IsBoundedSet σ U := hU.2.2

/-- Membership criterion for $U \in CB^\sigma(X)$: $u \in U \iff \sigma(u, U) = \sigma(u, u)$. -/
theorem IsWPBClosedBoundedSet.mem_iff_ptSetDist_eq_self {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) {U : Set X} (hU : IsWPBClosedBoundedSet σ U) {u : X} :
    u ∈ U ↔ ptSetDist σ u U = σ u u :=
  hU.isWPBClosed.mem_iff_ptSetDist_eq_self hσ hU.nonempty

/-- Every singleton $\{x\}$ in a weak partial $b$-metric space belongs to $CB^\sigma(X)$. -/
theorem IsWeakPartialBMetric.isWPBClosedBoundedSet_singleton {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) (x : X) : IsWPBClosedBoundedSet σ ({x} : Set X) :=
  ⟨singleton_nonempty x, hσ.isWPBClosed_singleton x, hσ.isBoundedSet_singleton_wpb x⟩

/-- A multivalued map $T : X \to \mathcal{P}(X)$ maps into $CB^\sigma(X)$
(`IsWPBClosedBoundedMap σ T`) if $T(x) \in CB^\sigma(X)$ for every $x \in X$. -/
@[expose]
def IsWPBClosedBoundedMap (σ : X → X → ℝ) (T : X → Set X) : Prop :=
  ∀ x, IsWPBClosedBoundedSet σ (T x)

lemma isWPBClosedBoundedMap_def (σ : X → X → ℝ) (T : X → Set X) :
    IsWPBClosedBoundedMap σ T = (∀ x, IsWPBClosedBoundedSet σ (T x)) := rfl

@[grind =]
lemma isWPBClosedBoundedMap_iff {σ : X → X → ℝ} {T : X → Set X} :
    IsWPBClosedBoundedMap σ T ↔ ∀ x, IsWPBClosedBoundedSet σ (T x) := Iff.rfl

/-- Every value $T(x)$ of a $CB^\sigma(X)$-valued map is nonempty. -/
lemma IsWPBClosedBoundedMap.nonempty {σ : X → X → ℝ} {T : X → Set X}
    (hT : IsWPBClosedBoundedMap σ T) (x : X) : (T x).Nonempty := (hT x).nonempty

/-- Every value $T(x)$ of a $CB^\sigma(X)$-valued map is closed in `wpbTopology σ`. -/
lemma IsWPBClosedBoundedMap.isWPBClosed {σ : X → X → ℝ} {T : X → Set X}
    (hT : IsWPBClosedBoundedMap σ T) (x : X) : IsWPBClosed σ (T x) := (hT x).isWPBClosed

/-- Every value $T(x)$ of a $CB^\sigma(X)$-valued map is bounded with respect to $\sigma$. -/
lemma IsWPBClosedBoundedMap.isBoundedSet {σ : X → X → ℝ} {T : X → Set X}
    (hT : IsWPBClosedBoundedMap σ T) (x : X) : IsBoundedSet σ (T x) := (hT x).isBoundedSet

/-- Every singleton-valued map $x \mapsto \{f(x)\}$ on a weak partial $b$-metric space maps into
$CB^\sigma(X)$. -/
theorem IsWeakPartialBMetric.isWPBClosedBoundedMap_singleton {s : ℝ} {σ : X → X → ℝ}
    (hσ : IsWeakPartialBMetric s σ) (f : X → X) :
    IsWPBClosedBoundedMap σ (fun x ↦ ({f x} : Set X)) :=
  fun x ↦ hσ.isWPBClosedBoundedSet_singleton (f x)

/-- The bundled hyperspace $CB^\sigma(X)$ of nonempty closed bounded subsets of $(X, \sigma)$. -/
@[ext]
structure WPBClosedBoundeds {X : Type*} (σ : X → X → ℝ) where
  /-- The underlying subset of $X$. -/
  carrier : Set X
  /-- Proof that `carrier` is nonempty, closed in `wpbTopology σ`, and $\sigma$-bounded. -/
  isWPBClosedBoundedSet' : IsWPBClosedBoundedSet σ carrier

namespace WPBClosedBoundeds

/-- `WPBClosedBoundeds σ` embeds into `Set X` via its underlying carrier. -/
instance instSetLike (σ : X → X → ℝ) : SetLike (WPBClosedBoundeds σ) X where
  coe := carrier
  coe_injective U V h := by cases U; cases V; congr

@[simp, norm_cast]
lemma coe_mk {σ : X → X → ℝ} (U : Set X) (hU : IsWPBClosedBoundedSet σ U) :
    ((mk U hU : WPBClosedBoundeds σ) : Set X) = U := rfl

/-- The underlying set of a member of `WPBClosedBoundeds σ` satisfies `IsWPBClosedBoundedSet σ`. -/
lemma isWPBClosedBoundedSet {σ : X → X → ℝ} (U : WPBClosedBoundeds σ) :
    IsWPBClosedBoundedSet σ (U : Set X) := U.isWPBClosedBoundedSet'

/-- Every member of `WPBClosedBoundeds σ` is nonempty. -/
lemma nonempty {σ : X → X → ℝ} (U : WPBClosedBoundeds σ) : (U : Set X).Nonempty :=
  U.isWPBClosedBoundedSet'.nonempty

/-- Every member of `WPBClosedBoundeds σ` is closed in `wpbTopology σ`. -/
lemma isWPBClosed {σ : X → X → ℝ} (U : WPBClosedBoundeds σ) : IsWPBClosed σ (U : Set X) :=
  U.isWPBClosedBoundedSet'.isWPBClosed

/-- Every member of `WPBClosedBoundeds σ` is bounded with respect to $\sigma$. -/
lemma isBoundedSet {σ : X → X → ℝ} (U : WPBClosedBoundeds σ) : IsBoundedSet σ (U : Set X) :=
  U.isWPBClosedBoundedSet'.isBoundedSet

/-- The singleton $\{x\}$ as an element of `WPBClosedBoundeds σ` under `hσ`. -/
@[expose]
def singleton {s : ℝ} {σ : X → X → ℝ} (hσ : IsWeakPartialBMetric s σ) (x : X) :
    WPBClosedBoundeds σ :=
  ⟨{x}, hσ.isWPBClosedBoundedSet_singleton x⟩

lemma singleton_def {s : ℝ} {σ : X → X → ℝ} (hσ : IsWeakPartialBMetric s σ) (x : X) :
    singleton hσ x = ⟨{x}, hσ.isWPBClosedBoundedSet_singleton x⟩ := rfl

@[simp, grind =]
lemma coe_singleton {s : ℝ} {σ : X → X → ℝ} (hσ : IsWeakPartialBMetric s σ) (x : X) :
    ((singleton hσ x : WPBClosedBoundeds σ) : Set X) = {x} := rfl

/-- For bundled $U \in CB^\sigma(X)$, $u \in U \iff \sigma(u, U) = \sigma(u, u)$. -/
theorem mem_iff_ptSetDist_eq_self {s : ℝ} {σ : X → X → ℝ} (hσ : IsWeakPartialBMetric s σ)
    (U : WPBClosedBoundeds σ) {u : X} : u ∈ U ↔ ptSetDist σ u (U : Set X) = σ u u :=
  U.isWPBClosedBoundedSet'.mem_iff_ptSetDist_eq_self hσ

end WPBClosedBoundeds

end TopologyAndHyperspace

end Papers.arxiv_1811_07313
