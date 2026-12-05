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

public import PaperLib.Topology.MetricSpace.FMetricSpace.InducedTopology
public import Papers.arxiv_1803_00240.ExamplesAndComparisons

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Topological $\mathcal{F}$-Metric Spaces ($\mathrm{arXiv:1803.00240v1}$ §4)

This module formalizes Section 4 of Mohamed Jleli and Bessem Samet, *On a new generalization of
metric spaces* (`arXiv:1803.00240v1`), under standard Lean axioms and stated on the canonical
shared carriers from `PaperLib.Topology.BMetricSpace.Basic` and
`PaperLib.Topology.FMetricSpace.InducedTopology`:

1. **Open balls and the topology $\tau_{\mathcal{F}}$**: `isOpen_tauF_iff`, `isClosed_tauF_iff`,
   `isClosed_tauF_iff_bBall`, and `tauF_isTopology`, together with explicit verification of the
   topology axioms on `BMetric.inducedTopology D`.
2. **Sequential closedness and closed balls**: `isClosed_tauF_iff_seq`,
   `hasLimsupLowerBound_iff_real`, `isClosed_closedBall_of_hasLimsupLowerBound`, and
   `isClosed_closedBall_of_limsup_le`, together with documentation of Remark 4.1 on necessary and
   sufficient conditions for closed balls to be $\mathcal{F}$-closed.
3. **Closure and neighborhoods**: `closure_eq_sInter_isClosed`, `subset_closure_tauF`,
   `isClosed_closure_tauF`, `closure_minimal_tauF`, `bBall_inter_nonempty_of_mem_closure`,
   `mem_closure_tauF_iff_bBall`, `bBall_mem_nhds_tauF`, `tauF_firstCountableTopology`, and
   `tauF_t2Space`.
4. **Convergence and uniqueness of limits**: `tendsto_tauF_iff_forall_isOpen`,
   `tendsto_tauF_iff_convergesTo`, `convergesTo_iff_eps`, `convergesTo_unique`, and
   `tendsto_tauF_unique`.
5. **Cauchy sequences, completeness, and Example 4.1**: `isCauchySeq_iff_paper`,
   `isComplete_iff_paper`, `ex2Dist_isComplete` (proving completeness of $(\mathbb{N}, D)$ from
   Example 2.4), `isCauchySeq_of_convergesTo`, `isCauchySeq_of_tendsto_tauF`, and
   `isComplete_subtype_of_isClosed_tauF`.
6. **Compactness, sequential compactness, and total boundedness**: `isSeqCompact_iff_paper`,
   `isTotallyBounded_iff_fin`, `isCompact_tauF_iff_isSeqCompact`,
   `isClosed_of_isCompact_tauF`, and `isTotallyBounded_of_isCompact_tauF`.

## Main declarations

- `Papers.arxiv_1803_00240.isOpen_tauF_iff`,
  `Papers.arxiv_1803_00240.isClosed_tauF_iff`,
  `Papers.arxiv_1803_00240.tauF_isTopology`.
- `Papers.arxiv_1803_00240.isClosed_tauF_iff_seq`,
  `Papers.arxiv_1803_00240.hasLimsupLowerBound_iff_real`,
  `Papers.arxiv_1803_00240.isClosed_closedBall_of_hasLimsupLowerBound`,
  `Papers.arxiv_1803_00240.isClosed_closedBall_of_limsup_le`.
- `Papers.arxiv_1803_00240.closure_eq_sInter_isClosed`,
  `Papers.arxiv_1803_00240.bBall_inter_nonempty_of_mem_closure`,
  `Papers.arxiv_1803_00240.mem_closure_tauF_iff_bBall`,
  `Papers.arxiv_1803_00240.bBall_mem_nhds_tauF`,
  `Papers.arxiv_1803_00240.tauF_firstCountableTopology`,
  `Papers.arxiv_1803_00240.tauF_t2Space`.
- `Papers.arxiv_1803_00240.tendsto_tauF_iff_convergesTo`,
  `Papers.arxiv_1803_00240.convergesTo_unique`.
- `Papers.arxiv_1803_00240.isCauchySeq_iff_paper`,
  `Papers.arxiv_1803_00240.isComplete_iff_paper`,
  `Papers.arxiv_1803_00240.ex2Dist_isComplete`,
  `Papers.arxiv_1803_00240.isCauchySeq_of_convergesTo`,
  `Papers.arxiv_1803_00240.isComplete_subtype_of_isClosed_tauF`.
- `Papers.arxiv_1803_00240.isCompact_tauF_iff_isSeqCompact`,
  `Papers.arxiv_1803_00240.isClosed_of_isCompact_tauF`,
  `Papers.arxiv_1803_00240.isTotallyBounded_of_isCompact_tauF`.

## Source correspondence

- `main.tex` (`arXiv:1803.00240v1`, Section 4, lines 459–885):
  - Definition 4.1 (`main.tex:463-470`) and Proposition 4.1 (`main.tex:475-477`).
  - Proposition 4.2 (`main.tex:480-489`).
  - Proposition 4.3 (Eq. (4.2), `main.tex:518-528`) and Remark 4.1
    (`main.tex:546-548`).
  - Definition 4.2 (`main.tex:552-554`) and Proposition 4.4 (`main.tex:558-563`).
  - Definition 4.3 (`main.tex:614-616`), Proposition 4.5 (`main.tex:620-626`), and
    Proposition 4.6 (`main.tex:633-638`).
  - Definition 4.4 (`main.tex:657-666`), Example 4.1 (`main.tex:669-691`), and
    Proposition 4.7 (`main.tex:693-695`).
  - Definition 4.5 (`main.tex:748-750`), Proposition 4.8 (`main.tex:753-762`),
    Definition 4.6 (`main.tex:857-862`), Definition 4.7 (`main.tex:864-870`), and
    Proposition 4.9 (`main.tex:876-883`).

## Formalization notes

None for Section 4.
-/

public section

open Filter Set PaperLib
open scoped Topology

namespace Papers.arxiv_1803_00240

/-! ### Definition 4.1 and Proposition 4.1: Open Balls and $\tau_{\mathcal{F}}$ -/

section BallTopology

variable {X : Type*}

/-- A subset $\mathcal{O} \subseteq X$ is open in $\tau_{\mathcal{F}}$
(`BMetric.inducedTopology D`) if and only if for every $x \in \mathcal{O}$ there exists $r > 0$
such that the open ball $B(x, r)$ (`BMetric.bBall D x r`) is contained in $\mathcal{O}$. -/
theorem isOpen_tauF_iff {D : X → X → ℝ} {O : Set X} :
    @IsOpen X (BMetric.inducedTopology D) O ↔
      ∀ x ∈ O, ∃ r > 0, BMetric.bBall D x r ⊆ O :=
  BMetric.isOpen_inducedTopology_iff

/-- A subset $\mathcal{C} \subseteq X$ is $\mathcal{F}$-closed if and only if its complement
$X \setminus \mathcal{C}$ is $\mathcal{F}$-open. -/
theorem isClosed_tauF_iff {D : X → X → ℝ} {C : Set X} :
    @IsClosed X (BMetric.inducedTopology D) C ↔
      @IsOpen X (BMetric.inducedTopology D) Cᶜ :=
  (@isOpen_compl_iff X C (BMetric.inducedTopology D)).symm

/-- Ball characterization of $\mathcal{F}$-closed subsets: $\mathcal{C}$ is $\mathcal{F}$-closed
if and only if every point outside $\mathcal{C}$ admits an open ball disjoint from $\mathcal{C}$.
-/
theorem isClosed_tauF_iff_bBall {D : X → X → ℝ} {C : Set X} :
    @IsClosed X (BMetric.inducedTopology D) C ↔
      ∀ x ∈ Cᶜ, ∃ r > 0, BMetric.bBall D x r ⊆ Cᶜ :=
  isClosed_tauF_iff.trans isOpen_tauF_iff

/-- The whole space $X$ is $\mathcal{F}$-open. -/
theorem isOpen_tauF_univ (D : X → X → ℝ) :
    @IsOpen X (BMetric.inducedTopology D) Set.univ :=
  @isOpen_univ X (BMetric.inducedTopology D)

/-- The intersection of two $\mathcal{F}$-open subsets is $\mathcal{F}$-open. -/
theorem isOpen_tauF_inter {D : X → X → ℝ} {U V : Set X}
    (hU : @IsOpen X (BMetric.inducedTopology D) U)
    (hV : @IsOpen X (BMetric.inducedTopology D) V) :
    @IsOpen X (BMetric.inducedTopology D) (U ∩ V) :=
  @IsOpen.inter X (BMetric.inducedTopology D) U V hU hV

/-- Arbitrary unions of $\mathcal{F}$-open subsets are $\mathcal{F}$-open. -/
theorem isOpen_tauF_sUnion {D : X → X → ℝ} {S : Set (Set X)}
    (hS : ∀ U ∈ S, @IsOpen X (BMetric.inducedTopology D) U) :
    @IsOpen X (BMetric.inducedTopology D) (⋃₀ S) :=
  @isOpen_sUnion X (BMetric.inducedTopology D) S hS

/-- The family $\tau_{\mathcal{F}}$ of $\mathcal{F}$-open subsets forms a topology on $X$,
realized canonically by `BMetric.inducedTopology D`. -/
theorem tauF_isTopology (D : X → X → ℝ) :
    ∃ τ : TopologicalSpace X,
      τ = BMetric.inducedTopology D ∧
      ∀ O : Set X, @IsOpen X τ O ↔ ∀ x ∈ O, ∃ r > 0, BMetric.bBall D x r ⊆ O :=
  ⟨BMetric.inducedTopology D, rfl, fun _ ↦ isOpen_tauF_iff⟩

end BallTopology

/-! ### Sequential Closedness and Closed Balls -/

section ClosedSetsAndBalls

variable {X : Type*}

/-- Sequential characterization of $\mathcal{F}$-closed subsets: in any $\mathcal{F}$-metric
space $(X, D)$, a subset $A \subseteq X$ is $\mathcal{F}$-closed if and only if for every
sequence $(x_n) \subset A$ and $x \in X$ with $\lim_{n \to +\infty} D(x_n, x) = 0$, we have
$x \in A$. -/
theorem isClosed_tauF_iff_seq {D : X → X → ℝ} (hD : FMetric.IsFMetric D) {A : Set X} :
    @IsClosed X (BMetric.inducedTopology D) A ↔
      ∀ (x : ℕ → X) (l : X), (∀ n, x n ∈ A) → BMetric.ConvergesTo D x l → l ∈ A :=
  hD.isClosed_inducedTopology_iff_seq

/-- Equivalence between the $[0, +\infty]$-valued $\limsup$ lower-bound property
`FMetric.HasLimsupLowerBound D` and the real-valued $\limsup$ inequality
$D(x, y) \le \limsup_{n \to +\infty} D(x_n, y)$ restricted to sequences for which
$n \mapsto D(x_n, y)$ is eventually bounded above. -/
theorem hasLimsupLowerBound_iff_real {D : X → X → ℝ} (hD : FMetric.IsFMetric D) :
    FMetric.HasLimsupLowerBound D ↔
      ∀ (x : ℕ → X) (l : X), BMetric.ConvergesTo D x l →
        ∀ y : X, IsBoundedUnder (· ≤ ·) atTop (fun n ↦ D (x n) y) →
          D l y ≤ limsup (fun n ↦ D (x n) y) atTop :=
  FMetric.hasLimsupLowerBound_iff_real hD.nonneg

/-- Under the $\limsup$ lower-bound property `FMetric.HasLimsupLowerBound D`, every closed ball
`FMetric.closedBall D a r` of radius $r > 0$ is $\mathcal{F}$-closed. -/
theorem isClosed_closedBall_of_hasLimsupLowerBound {D : X → X → ℝ} (hD : FMetric.IsFMetric D)
    (hlim : FMetric.HasLimsupLowerBound D) (a : X) {r : ℝ} (hr : 0 < r) :
    @IsClosed X (BMetric.inducedTopology D) (FMetric.closedBall D a r) :=
  hD.isClosed_closedBall hlim a hr

/-- Real-valued $\limsup$ criterion for closedness of closed balls: if
$D(x, y) \le \limsup_{n \to +\infty} D(x_n, y)$ whenever $D(x_n, x) \to 0$ and
$n \mapsto D(x_n, y)$ is eventually bounded above, then `FMetric.closedBall D a r` is
$\mathcal{F}$-closed for every $r > 0$. -/
theorem isClosed_closedBall_of_limsup_le {D : X → X → ℝ} (hD : FMetric.IsFMetric D)
    (hlim : ∀ (x : ℕ → X) (l : X), BMetric.ConvergesTo D x l →
      ∀ y : X, IsBoundedUnder (· ≤ ·) atTop (fun n ↦ D (x n) y) →
        D l y ≤ limsup (fun n ↦ D (x n) y) atTop)
    (a : X) {r : ℝ} (hr : 0 < r) :
    @IsClosed X (BMetric.inducedTopology D) (FMetric.closedBall D a r) :=
  hD.isClosed_closedBall ((hasLimsupLowerBound_iff_real hD).mpr hlim) a hr

end ClosedSetsAndBalls

/-! ### Definition 4.2 and Proposition 4.4: Closure and Neighborhoods -/

section ClosureAndNeighborhoods

variable {X : Type*}

/-- The $\tau_{\mathcal{F}}$-closure $\overline{A}$ equals the intersection of all
$\mathcal{F}$-closed subsets containing $A$. -/
theorem closure_eq_sInter_isClosed {D : X → X → ℝ} (A : Set X) :
    @closure X (BMetric.inducedTopology D) A =
      ⋂₀ {C : Set X | @IsClosed X (BMetric.inducedTopology D) C ∧ A ⊆ C} := by
  let _ : TopologicalSpace X := BMetric.inducedTopology D
  refine subset_antisymm ?_ ?_
  · intro x hx C ⟨hC, hAC⟩
    exact closure_minimal hAC hC hx
  · exact sInter_subset_of_mem ⟨isClosed_closure, subset_closure⟩

/-- Every subset $A$ is contained in its $\tau_{\mathcal{F}}$-closure. -/
theorem subset_closure_tauF {D : X → X → ℝ} (A : Set X) :
    A ⊆ @closure X (BMetric.inducedTopology D) A :=
  @subset_closure X (BMetric.inducedTopology D) A

/-- The $\tau_{\mathcal{F}}$-closure $\overline{A}$ is $\mathcal{F}$-closed. -/
theorem isClosed_closure_tauF {D : X → X → ℝ} (A : Set X) :
    @IsClosed X (BMetric.inducedTopology D) (@closure X (BMetric.inducedTopology D) A) :=
  @isClosed_closure X (BMetric.inducedTopology D) A

/-- Minimality of the $\tau_{\mathcal{F}}$-closure: $\overline{A}$ is contained in every
$\mathcal{F}$-closed superset of $A$. -/
theorem closure_minimal_tauF {D : X → X → ℝ} {A C : Set X} (hAC : A ⊆ C)
    (hC : @IsClosed X (BMetric.inducedTopology D) C) :
    @closure X (BMetric.inducedTopology D) A ⊆ C :=
  @closure_minimal X (BMetric.inducedTopology D) A C hAC hC

/-- For any subset $A \subseteq X$ of an $\mathcal{F}$-metric space $(X, D)$, if
$x \in \overline{A}$ and $r > 0$, then $B(x, r) \cap A \neq \emptyset$. -/
theorem bBall_inter_nonempty_of_mem_closure {D : X → X → ℝ} (hD : FMetric.IsFMetric D)
    {A : Set X} {x : X} (hx : x ∈ @closure X (BMetric.inducedTopology D) A)
    {r : ℝ} (hr : 0 < r) :
    (BMetric.bBall D x r ∩ A).Nonempty :=
  hD.bBall_inter_nonempty_of_mem_closure hx hr

/-- Ball characterization of $\tau_{\mathcal{F}}$-closure: $x \in \overline{A}$ if and only if
every open ball $B(x, r)$ ($r > 0$) intersects $A$. -/
theorem mem_closure_tauF_iff_bBall {D : X → X → ℝ} (hD : FMetric.IsFMetric D)
    {A : Set X} {x : X} :
    x ∈ @closure X (BMetric.inducedTopology D) A ↔
      ∀ r > 0, (BMetric.bBall D x r ∩ A).Nonempty := by
  refine ⟨fun hx _ hr ↦ bBall_inter_nonempty_of_mem_closure hD hx hr, fun hx ↦ ?_⟩
  let _ : TopologicalSpace X := BMetric.inducedTopology D
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU
  obtain ⟨r, hr, hball⟩ := isOpen_tauF_iff.mp hVopen x hxV
  obtain ⟨y, hyB, hyA⟩ := hx r hr
  exact ⟨y, hVU (hball hyB), hyA⟩

/-- Every open ball $B(x, r)$ with $r > 0$ belongs to the $\tau_{\mathcal{F}}$-neighborhood filter
of $x$. -/
theorem bBall_mem_nhds_tauF {D : X → X → ℝ} (hD : FMetric.IsFMetric D)
    (x : X) {r : ℝ} (hr : 0 < r) :
    BMetric.bBall D x r ∈ @nhds X (BMetric.inducedTopology D) x :=
  hD.bBall_mem_nhds_inducedTopology x hr

/-- The topology $\tau_{\mathcal{F}}$ induced by any $\mathcal{F}$-metric is first-countable. -/
theorem tauF_firstCountableTopology {D : X → X → ℝ} (hD : FMetric.IsFMetric D) :
    @FirstCountableTopology X (BMetric.inducedTopology D) :=
  hD.firstCountableTopology_inducedTopology

/-- The topology $\tau_{\mathcal{F}}$ induced by any $\mathcal{F}$-metric is Hausdorff
(`T2Space`). -/
theorem tauF_t2Space {D : X → X → ℝ} (hD : FMetric.IsFMetric D) :
    @T2Space X (BMetric.inducedTopology D) :=
  hD.t2Space_inducedTopology

end ClosureAndNeighborhoods

/-! ### Convergence and Uniqueness -/

section ConvergenceAndUniqueness

variable {X : Type*}

/-- A sequence $(x_n)$ converges to $x$ in $\tau_{\mathcal{F}}$ if and only if every
$\mathcal{F}$-open neighborhood $\mathcal{O}_x$ of $x$ eventually contains $x_n$. -/
theorem tendsto_tauF_iff_forall_isOpen {D : X → X → ℝ} {x : ℕ → X} {l : X} :
    Tendsto x atTop (@nhds X (BMetric.inducedTopology D) l) ↔
      ∀ O : Set X, @IsOpen X (BMetric.inducedTopology D) O → l ∈ O →
        ∃ N : ℕ, ∀ n ≥ N, x n ∈ O := by
  let _ : TopologicalSpace X := BMetric.inducedTopology D
  rw [tendsto_nhds]
  exact ⟨fun h O hO hlO ↦ eventually_atTop.mp (h O hO hlO),
    fun h O hO hlO ↦ eventually_atTop.mpr (h O hO hlO)⟩

/-- In any $\mathcal{F}$-metric space $(X, D)$, a sequence $(x_n)$ is $\mathcal{F}$-convergent to
$x$ in $\tau_{\mathcal{F}}$ if and only if $\lim_{n \to +\infty} D(x_n, x) = 0$. -/
theorem tendsto_tauF_iff_convergesTo {D : X → X → ℝ} (hD : FMetric.IsFMetric D)
    {x : ℕ → X} {l : X} :
    Tendsto x atTop (@nhds X (BMetric.inducedTopology D) l) ↔ BMetric.ConvergesTo D x l :=
  hD.tendsto_inducedTopology_iff_convergesTo

/-- $\varepsilon$-$N$ characterization of `BMetric.ConvergesTo` for an $\mathcal{F}$-metric. -/
theorem convergesTo_iff_eps {D : X → X → ℝ} (hD : FMetric.IsFMetric D)
    {x : ℕ → X} {l : X} :
    BMetric.ConvergesTo D x l ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, D (x n) l < ε :=
  hD.convergesTo_iff_eps

/-- Limits of $\mathcal{F}$-convergent sequences are unique. -/
theorem convergesTo_unique {D : X → X → ℝ} (hD : FMetric.IsFMetric D)
    {x : ℕ → X} {l₁ l₂ : X} (hl₁ : BMetric.ConvergesTo D x l₁)
    (hl₂ : BMetric.ConvergesTo D x l₂) : l₁ = l₂ :=
  hD.convergesTo_unique hl₁ hl₂

/-- Topological limits in $\tau_{\mathcal{F}}$ are unique. -/
theorem tendsto_tauF_unique {D : X → X → ℝ} (hD : FMetric.IsFMetric D)
    {x : ℕ → X} {l₁ l₂ : X}
    (hl₁ : Tendsto x atTop (@nhds X (BMetric.inducedTopology D) l₁))
    (hl₂ : Tendsto x atTop (@nhds X (BMetric.inducedTopology D) l₂)) : l₁ = l₂ :=
  hD.convergesTo_unique
    ((tendsto_tauF_iff_convergesTo hD).mp hl₁)
    ((tendsto_tauF_iff_convergesTo hD).mp hl₂)

end ConvergenceAndUniqueness

/-! ### Cauchy Sequences, Completeness, and Exponential Witness -/

section CauchyAndCompleteness

variable {X : Type*}

/-- `BMetric.IsCauchySeq D x` coincides with the bivariate limit
$\lim_{n, m \to +\infty} D(x_n, x_m) = 0$. -/
theorem isCauchySeq_iff_paper {D : X → X → ℝ} (hD : FMetric.IsFMetric D) {x : ℕ → X} :
    BMetric.IsCauchySeq D x ↔
      Tendsto (fun p : ℕ × ℕ ↦ D (x p.1) (x p.2)) atTop (nhds 0) := by
  rw [BMetric.isCauchySeq_iff, Metric.tendsto_atTop]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h ε hε
    refine ⟨(N, N), fun p hp ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hD.nonneg (x p.1) (x p.2))]
    exact hN p.1 hp.1 p.2 hp.2
  · obtain ⟨P, hP⟩ := h ε hε
    refine ⟨max P.1 P.2, fun m hm n hn ↦ ?_⟩
    have hle : P ≤ (m, n) := ⟨(le_max_left P.1 P.2).trans hm, (le_max_right P.1 P.2).trans hn⟩
    have hdist := hP (m, n) hle
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hD.nonneg (x m) (x n))] at hdist

/-- `BMetric.IsComplete D` holds if and only if every sequence satisfying
$\lim_{n, m \to +\infty} D(x_n, x_m) = 0$ is $\tau_{\mathcal{F}}$-convergent to some limit in
$X$. -/
theorem isComplete_iff_paper {D : X → X → ℝ} (hD : FMetric.IsFMetric D) :
    BMetric.IsComplete D ↔
      ∀ x : ℕ → X, Tendsto (fun p : ℕ × ℕ ↦ D (x p.1) (x p.2)) atTop (nhds 0) →
        ∃ l : X, Tendsto x atTop (@nhds X (BMetric.inducedTopology D) l) := by
  rw [BMetric.isComplete_iff]
  refine ⟨fun hc x hx ↦ ?_, fun hc x hx ↦ ?_⟩
  · obtain ⟨l, hl⟩ := hc x ((isCauchySeq_iff_paper hD).mpr hx)
    exact ⟨l, (tendsto_tauF_iff_convergesTo hD).mpr hl⟩
  · obtain ⟨l, hl⟩ := hc x ((isCauchySeq_iff_paper hD).mp hx)
    exact ⟨l, (tendsto_tauF_iff_convergesTo hD).mp hl⟩

/-- The exponential $\mathcal{F}$-metric space $(\mathbb{N}, \mathrm{ex2Dist})$ is
$\mathcal{F}$-complete: any $\mathcal{F}$-Cauchy sequence $(x_n)$ satisfies
$\mathrm{ex2Dist}(x_n, x_m) < 1/2$ for $n, m \ge N$, forcing $x_n = x_N$ for $n \ge N$ because
distinct natural numbers satisfy $\mathrm{ex2Dist}(x_n, x_N) \ge 1$. -/
theorem ex2Dist_isComplete : BMetric.IsComplete ex2Dist := by
  intro x hx
  obtain ⟨N, hN⟩ := hx (1 / 2) (by norm_num)
  have hconst : ∀ n ≥ N, x n = x N := by
    intro n hn
    by_contra hne
    have h1 : 1 ≤ ex2Dist (x n) (x N) := ex2Dist_one_le_of_ne hne
    have hlt : ex2Dist (x n) (x N) < 1 / 2 := hN n hn N le_rfl
    linarith
  refine ⟨x N, ?_⟩
  rw [BMetric.convergesTo_iff, Metric.tendsto_atTop]
  intro ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [hconst n hn, (ex2Dist_eq_zero_iff (x N) (x N)).mpr rfl, Real.dist_eq, sub_zero, abs_zero]
  exact hε

/-- Every $\mathcal{F}$-convergent sequence in an $\mathcal{F}$-metric space is
$\mathcal{F}$-Cauchy. -/
theorem isCauchySeq_of_convergesTo {D : X → X → ℝ} (hD : FMetric.IsFMetric D)
    {x : ℕ → X} {l : X} (hx : BMetric.ConvergesTo D x l) :
    BMetric.IsCauchySeq D x :=
  hD.isCauchySeq_of_convergesTo hx

/-- Every sequence convergent in $\tau_{\mathcal{F}}$ is $\mathcal{F}$-Cauchy. -/
theorem isCauchySeq_of_tendsto_tauF {D : X → X → ℝ} (hD : FMetric.IsFMetric D)
    {x : ℕ → X} {l : X} (hx : Tendsto x atTop (@nhds X (BMetric.inducedTopology D) l)) :
    BMetric.IsCauchySeq D x :=
  hD.isCauchySeq_of_convergesTo ((tendsto_tauF_iff_convergesTo hD).mp hx)

/-- Every $\mathcal{F}$-closed subset of an $\mathcal{F}$-complete space is $\mathcal{F}$-complete
with respect to the restricted $\mathcal{F}$-metric. -/
theorem isComplete_subtype_of_isClosed_tauF {D : X → X → ℝ} (hD : FMetric.IsFMetric D)
    (hc : BMetric.IsComplete D) {Y : Set X}
    (hY : @IsClosed X (BMetric.inducedTopology D) Y) :
    BMetric.IsComplete (fun x y : Y ↦ D x.1 y.1) :=
  hD.isComplete_subtype_of_isClosed hc hY

end CauchyAndCompleteness

/-! ### Compactness and Total Boundedness -/

section CompactnessAndTotalBoundedness

variable {X : Type*}

/-- Characterization of sequential $\mathcal{F}$-compactness `FMetric.IsSeqCompact D A`. -/
theorem isSeqCompact_iff_paper {D : X → X → ℝ} {A : Set X} :
    FMetric.IsSeqCompact D A ↔
      ∀ x : ℕ → X, (∀ n, x n ∈ A) →
        ∃ (φ : ℕ → ℕ) (l : X), StrictMono φ ∧ l ∈ A ∧ BMetric.ConvergesTo D (x ∘ φ) l :=
  FMetric.isSeqCompact_iff

/-- Equivalence between `FMetric.IsTotallyBounded D A` and covering $A$ by finitely many open balls
centered at an indexed family $(x_i)_{i=1}^n \subset A$. -/
theorem isTotallyBounded_iff_fin {D : X → X → ℝ} {A : Set X} :
    FMetric.IsTotallyBounded D A ↔
      ∀ r > 0, ∃ (n : ℕ) (x : Fin n → X),
        (∀ i, x i ∈ A) ∧ A ⊆ ⋃ i, BMetric.bBall D (x i) r := by
  classical
  rw [FMetric.isTotallyBounded_iff]
  refine ⟨fun h r hr ↦ ?_, fun h r hr ↦ ?_⟩
  · obtain ⟨s, hsA, hscov⟩ := h r hr
    refine ⟨s.card, fun i ↦ (s.equivFin.symm i).1, fun i ↦ hsA (s.equivFin.symm i).2, ?_⟩
    intro y hy
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (hscov hy)
    refine mem_iUnion.mpr ⟨s.equivFin ⟨z, hz⟩, ?_⟩
    simpa [s.equivFin.symm_apply_apply ⟨z, hz⟩] using hyz
  · obtain ⟨n, x, hxA, hxcov⟩ := h r hr
    refine ⟨Finset.univ.image x, ?_, ?_⟩
    · intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact hxA i
    · intro y hy
      obtain ⟨i, hyi⟩ := mem_iUnion.mp (hxcov hy)
      exact mem_iUnion₂.mpr ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i), hyi⟩

/-- A nonempty subset $A \subseteq X$ is $\mathcal{F}$-compact with respect to
$\tau_{\mathcal{F}}$ if and only if it is sequentially $\mathcal{F}$-compact. -/
theorem isCompact_tauF_iff_isSeqCompact {D : X → X → ℝ} (hD : FMetric.IsFMetric D)
    {A : Set X} (hA : A.Nonempty) :
    @IsCompact X (BMetric.inducedTopology D) A ↔ FMetric.IsSeqCompact D A :=
  hD.isCompact_iff_isSeqCompact hA

/-- Every $\mathcal{F}$-compact subset $A \subseteq X$ is $\mathcal{F}$-closed (since
$\tau_{\mathcal{F}}$ is Hausdorff). -/
theorem isClosed_of_isCompact_tauF {D : X → X → ℝ} (hD : FMetric.IsFMetric D)
    {A : Set X} (hc : @IsCompact X (BMetric.inducedTopology D) A) :
    @IsClosed X (BMetric.inducedTopology D) A := by
  let _ : TopologicalSpace X := BMetric.inducedTopology D
  have _ : T2Space X := hD.t2Space_inducedTopology
  exact hc.isClosed

/-- Every nonempty $\mathcal{F}$-compact subset $A \subseteq X$ is $\mathcal{F}$-totally
bounded. -/
theorem isTotallyBounded_of_isCompact_tauF {D : X → X → ℝ} (hD : FMetric.IsFMetric D)
    {A : Set X} (hA : A.Nonempty)
    (hc : @IsCompact X (BMetric.inducedTopology D) A) :
    FMetric.IsTotallyBounded D A :=
  hD.isTotallyBounded_of_isCompact hA hc

end CompactnessAndTotalBoundedness

end Papers.arxiv_1803_00240
