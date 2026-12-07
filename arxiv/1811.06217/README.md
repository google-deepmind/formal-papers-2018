# Maximum-Width Empty Square and Rectangular Annulus (`arXiv:1811.06217`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sang Won Bae, Arpita Baral, and Priya Ranjan Sinha Mahapatra,
*"Maximum-Width Empty Square and Rectangular Annulus"* (`arXiv:1811.06217`), proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Maximum-Width Empty Square and Rectangular Annulus*
- **Author(s)**: Sang Won Bae, Arpita Baral, Priya Ranjan Sinha Mahapatra
- **Copyright**: Copyright © 2018 Sang Won Bae, Arpita Baral, Priya Ranjan Sinha Mahapatra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1811.06217 (`arXiv:1811.06217v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Given a finite set $P \subset \mathbb{R}^2$ of $n \ge 2$ distinct points in the plane, an
axis-parallel **square annulus** (resp. **rectangular annulus**) is the closed region between two
nested concentric axis-parallel squares (resp. nested axis-parallel rectangles) that is **empty**
of points of $P$ in its interior while containing at least one point of $P$ in its closed inner
region and at least one point of $P$ outside its closed inner region (valid non-degeneracy).

This formalization establishes every observation, lemma, data-structure bound, and theorem of
`arXiv:1811.06217` — including a fully self-contained, unconditional formalization of Chazelle's
(1988) `O(n log n)`-time, `O(n)`-word-space, `O(log n)`-query orthogonal segment-dragging
structure via packed-word wavelet trees — with explicit unit-cost word-RAM time and peak-space
accounting via `TimeSpaceM` (bridged to upstream `Cslib.Algorithms.Lean.TimeM` via
`TimeSpaceM.toTimeM`).

All public declarations reside in `namespace Papers.arxiv_1811_06217` and are re-exported by
`Papers/arxiv_1811_06217.lean`.

## Module Structure

| Module | Role |
| :--- | :--- |
| `Papers/arxiv_1811_06217.lean` | Top-level umbrella re-exporting all 20 submodules |
| `Papers/arxiv_1811_06217/RectDefs.lean` | Section 2 rectangular carriers (`Rect`, `RectAnnulus`, `ExtRect`, `ExtRectAnnulus`), `dist_prod_eq_max_abs`, and finite realization |
| `Papers/arxiv_1811_06217/Defs.lean` | Section 2 square/strip/L-corridor carriers (`Square`, `SquareAnnulus`, `AxisStrip`, `AxisLCorridor`, `ExtSquareAnnulus`) and positive-width existence |
| `Papers/arxiv_1811_06217/CostModel.lean` | `TimeSpaceM` cost monad (bridged to `Cslib.Algorithms.Lean.TimeM`), `O(n log n)` merge sort, `O(log n)` binary search, and `isBigO_clog_log` |
| `Papers/arxiv_1811_06217/WaveletTree.lean` | Packed-word bitvectors (`PackedBitVec`) and wavelet trees (`WaveletNode`) with `O(n log n)` build, `O(n)` word space, and `O(log n)` `rangeSucc`/`rangePred` |
| `Papers/arxiv_1811_06217/SegmentDragging.lean` | Unconditional Chazelle (1988) orthogonal segment-dragging structures `SegDragStruct` (vertical drag) and `SegDrag2D` (4-way quadrant drag) |
| `Papers/arxiv_1811_06217/RangeGapTreeCore.lean` | Augmented balanced binary tree core (`GapSummary`, `GapNode`) supporting `O(log n)` activation and range gap summaries |
| `Papers/arxiv_1811_06217/RangeGapTree.lean` | Complete `RangeGapTree` (`𝒳_{ij}`) with `O(n)` empty build, `O(log n)` insertion, `rangeMaxGap`, `leftmostValidLeft`, and `rightmostValidRight` |
| `Papers/arxiv_1811_06217/SquareAnnulusConfig.lean` | Canonical square-annulus configurations (`obs_sq_conf_of_exists`) and `O(n)` widest-strip algorithm (`computeWidestStripGivenSorted`) |
| `Papers/arxiv_1811_06217/LCorridor.lean` | Widest empty axis-parallel L-shaped corridor (`computeWidestLCorridor`), **Theorem 1** (`thm_L_corridor`), and 5-point witness `lCorridor_nonvacuity_witness` |
| `Papers/arxiv_1811_06217/PWLFunc.lean` | Piecewise-linear envelopes `envF`, `envG`, `envH`, `PWLFunc.eval`, and linear-time pointwise maximum `PWLFunc.pwlMax` |
| `Papers/arxiv_1811_06217/SquareEnvelopeG.lean` | `O(n)`-time, `O(n)`-space construction of the `x`-envelope `G` (`computeG`) |
| `Papers/arxiv_1811_06217/SquareEnvelope.lean` | `O(n)`-time, `O(n)`-space construction of `H` and `F = max G H` (`computeH`, `computeF`) and **Lemma 1** (`lem_sq_GH`) |
| `Papers/arxiv_1811_06217/SquareAnnulusMin.lean` | Case-1 counterexample `sq_unguarded_envF_counterexample`, active center domain `buildActiveDomain`, and linear-time valid minimizer `minValidF` |
| `Papers/arxiv_1811_06217/SquareAnnulus.lean` | Complete `O(n³)`-time, `O(n)`-space square-annulus algorithm (`computeMaxEmptySquareAnnulus`), **Observation 1** (`obs_sq_conf`), **Theorem 2** (`thm_sq`), and `squareAnnulus_nonvacuity_witness` |
| `Papers/arxiv_1811_06217/RectAnnulusConfig.lean` | 4-way coordinate symmetries (`negY`, `swap`), constructive Observations 2–4, `RectDecisionPred` (`D_{ij}(w)`), **Observation 5** (`obs_dera`), and `topAnchored_width_reduction` |
| `Papers/arxiv_1811_06217/RectDecisionCounterexamples.lean` | Literal Algorithm 1 specification and 4 compiling general-position Case-1 counterexamples (`alg_ours_literal_*_counterexample`) |
| `Papers/arxiv_1811_06217/RectDecision.lean` | Repaired Algorithm 1 (`decideRectAnnulus`) and **Lemma 2** (`lem_correct_alg1`) in `O(T)` time and `O(1)` extra space |
| `Papers/arxiv_1811_06217/RectDecisionTrees.lean` | Concrete tree oracle instantiation (`decideRectAnnulusWithTrees`) and **Lemma 3** (`lem_decision_with_trees`) in `O(log n)` time |
| `Papers/arxiv_1811_06217/RectAnnulusOpt.lean` | Repaired Algorithm 2 (`optTopAnchoredFixedTop`) and **Lemma 4** (`lem_correct_opt`) in `O(n log n)` time and `O(n)` space |
| `Papers/arxiv_1811_06217/RectAnnulus.lean` | 4-orientation sweep + `O(n)` finite realization (`computeMaxEmptyRectAnnulus`), unconditional **Observations 2–4**, **Theorem 3** (`thm_rect`), and `rectAnnulus_nonvacuity_witness` |

## Correspondence Table

Every declaration below is in `namespace Papers.arxiv_1811_06217`.

| Source Item (`main.tex`) | Lean Declaration | Module | Status |
| :--- | :--- | :--- | :--- |
| Section 2 definitions (`sec:problemdef`, L216–304) | `Square`, `SquareAnnulus`, `AxisStrip`, `AxisLCorridor`, `ExtSquareAnnulus`, `Rect`, `RectAnnulus`, `ExtRect`, `ExtRectAnnulus` | `Defs.lean` | Faithful |
| Observation 1 (`obs:sq_conf`, L317–337) | `obs_sq_conf` | `SquareAnnulus.lean` | Faithful (unconditional for `2 ≤ P.card`) |
| Theorem 1 (`thm:L-corridor`, L394–414) | `thm_L_corridor` | `LCorridor.lean` | Faithful (`O(n² log n)` time, `O(n)` space) |
| Lemma 1 (`lem:sq_GH`, L508–533) | `lem_sq_GH` | `SquareEnvelope.lean` | Faithful (`O(n)` time, `O(n)` space) |
| Theorem 2 (`thm:sq`, L546–563) | `thm_sq` | `SquareAnnulus.lean` | Repaired (see Formalization Notes §1; `O(n³)` time, `O(n)` space) |
| Observation 2 (`obs:rect_conf1`, L582–615) | `obs_rect_conf1` | `RectAnnulus.lean` | Faithful (unconditional for `2 ≤ P.card`) |
| Observation 3 (`obs:rect_conf_uniform`, L631–649) | `obs_rect_conf_uniform` | `RectAnnulus.lean` | Faithful (unconditional for `2 ≤ P.card`) |
| Observation 4 (`obs:rect_conf_anchored`, L665–688) | `obs_rect_conf_anchored` | `RectAnnulus.lean` | Faithful (unconditional for `2 ≤ P.card`) |
| Observation 5 (`obs:dera`, L755–758) | `obs_dera` | `RectAnnulusConfig.lean` | Faithful |
| Algorithm 1 & Lemma 2 (`alg:ours`, `lem:correct-alg1`, L800–942) | `decideRectAnnulus`, `lem_correct_alg1` | `RectDecision.lean` | Repaired (see Formalization Notes §2; `O(T)` time, `O(1)` extra space) |
| Lemma 3 (`lem:decision_with_trees`, L982–987) | `decideRectAnnulusWithTrees`, `lem_decision_with_trees` | `RectDecisionTrees.lean` | Faithful (`O(log n)` time, `O(1)` extra space) |
| Algorithm 2 & Lemma 4 (`alg:ours1`, `lem:correct_opt`, L1007–1102) | `optTopAnchoredFixedTop`, `lem_correct_opt` | `RectAnnulusOpt.lean` | Faithful / generalizes beyond general position (`O(n log n)` time, `O(n)` space) |
| Theorem 3 (`thm:rect`, L1121–1134) | `thm_rect` | `RectAnnulus.lean` | Faithful (`O(n² log n)` time, `O(n)` space) |

## Formalization Notes

All theorems, observations, and lemmas of `arXiv:1811.06217` hold unconditionally as stated (in fact
without requiring the paper's general-position assumption on distinct coordinates). During
formalization, two edge-case details in the paper's intermediate algorithmic descriptions were
identified and sharpened while preserving all stated asymptotic complexity bounds; each discrepancy
is backed by a compiling counterexample proved under standard Lean axioms.

### 1. Square-annulus envelope minimization domain (`main.tex:456–464`, `arXiv:1811.06217`)

In Section 3.3 (`main.tex:456–464`), the paper minimizes the upper envelope
$F(c) = \max_{p \in P_{ij}} f_p(c)$ over the full center segment $C \subset \ell$, where
$f_p(c) = \|p - c\|_\infty$ if $\|p - c\|_\infty < r$ and $f_p(c) = 0$ otherwise. At any center
$c \in C$ for which $P_{ij} \cap \mathrm{int}(S(c)) = \emptyset$, we have $F(c) = 0$, which yields
a zero-radius inner square containing no points of $P$ (violating the validity requirement that at
least one point of $P$ lies inside the inner square).

- **Compiling counterexample**: `Papers.arxiv_1811_06217.sq_unguarded_envF_counterexample`
  (`SquareAnnulusMin.lean`) exhibits an 8-point C-shaped configuration `cShapePts` with
  $p_i = (0, 6)$ and $p_j = (0, 0)$ ($y_{\mathrm{mid}} = 3$, $r = 3$, $C = [-3, 3]$) where
  `envF 3 3 [(4, 2), (4, 4)] 0 = 0`, producing an invalid annulus of claimed width $3$, whereas
  every valid empty square annulus for `cShapePts` has width $\le 2$.
- **Sharp repair**: `buildActiveDomain` and `minValidF` (`SquareAnnulusMin.lean`) restrict the
  minimization of $F$ to the open active domain $C \cap \bigcup_{p \in P_{ij}} (x(p) - r, x(p) + r)$
  where at least one point of $P_{ij}$ lies strictly inside $S(c)$ (handling the boundary
  degenerate case via `computeWidestStripGivenSorted` and `computeWidestLCorridor`). Merging the
  sorted equal-length open intervals takes $O(n)$ time and $O(n)$ space, preserving the $O(n^3)$
  time and $O(n)$ space bounds of **Theorem 2** (`thm_sq`).

### 2. Rectangular-annulus decision procedure `Algorithm 1` (`alg:ours`, `main.tex:800–831`, `arXiv:1811.06217`)

Four edge cases arise in the literal pseudocode of Algorithm 1 (`main.tex:807–827`), each witnessed
by a compiling general-position counterexample in `RectDecisionCounterexamples.lean`:

1. **Closed vs. open `y`-range neighbor queries (`main.tex:810, 812`)**: querying closed vertical
   intervals $[y(p_i) - w, y(p_i)]$ and $[y(p_j), y(p_j) + w]$ treats points lying on the inner
   horizontal boundary $y = y(p_i) - w$ (which are allowed inside $R_{\mathrm{in}}$) as obstacles.
   - *Counterexample*: `Papers.arxiv_1811_06217.alg_ours_literal_closed_y_counterexample`
     (3 general-position points, $w = 3$: `RectDecisionPred` holds, yet literal line 6 rejects).
2. **Missing horizontal non-overlap condition $r - l \ge 2w$ (`main.tex:820–826`)**: checking only
   $g_l \ge w$ and $g_r \ge w$ allows $l + w > r - w$ (inverted inner horizontal boundaries).
   - *Counterexample*: `Papers.arxiv_1811_06217.alg_ours_literal_overlap_counterexample`
     (5 general-position points, $w = 4$: `¬RectDecisionPred`, yet literal `alg:ours` accepts with
     $r - l = 5.5 < 8$).
3. **Maximum gap vs. extreme valid boundaries (`main.tex:820–826`)**: even if $r - l \ge 2w$ is
   checked on the maximum-gap pairs $(l, l')$ and $(r', r)$, both range maximum-gap queries may
   select the same central gap with $r - l < 2w$, missing valid outermost boundaries $L_{\min}$
   and $R_{\max}$ with $R_{\max} - L_{\min} \ge 2w$.
   - *Counterexample*: `Papers.arxiv_1811_06217.alg_ours_literal_same_gap_counterexample`
     (8 general-position points, $w = 4$: `RectDecisionPred` holds, yet every pair of literal
     maximum-gap outputs satisfies $r - l < 8$).
4. **Missing inner nonemptiness check $P \cap R_{\mathrm{in}} \neq \emptyset$ (`main.tex:824–827`)**:
   without verifying that at least one point of $P$ lies inside the closed inner rectangle
   $[l + w, r - w] \times [y(p_j) + w, y(p_i) - w]$, the literal procedure can accept an invalid
   hollow annulus.
   - *Counterexample*: `Papers.arxiv_1811_06217.alg_ours_literal_empty_inner_counterexample`
     (4 general-position points, $w = 4$: `¬RectDecisionPred`, yet literal `alg:ours` accepts with
     $r - l = 20 \ge 8$).

- **Sharp repair**: `decideRectAnnulus` (`RectDecision.lean`) uses open `y`-slab segment-dragging
  queries (including exact tie-handling when slab points share $x$-coordinates with $p_i$ or $p_j$),
  queries the leftmost valid left boundary $L_{\min}$ (`RangeGapTree.leftmostValidLeft`) and
  rightmost valid right boundary $R_{\max}$ (`RangeGapTree.rightmostValidRight`) in $O(\log n)$
  time using the same augmented binary tree structure, enforces $L_{\min} + 2w \le R_{\max}$, and
  verifies $P \cap R_{\mathrm{in}} \neq \emptyset$ via one closed orthogonal segment-dragging query
  in $\mathcal{D}$. This uses at most $14 T + 25$ time and $\max(\text{space}, 4)$ extra space,
  proving **Lemma 2** (`lem_correct_alg1`), **Lemma 3** (`lem_decision_with_trees`), **Lemma 4**
  (`lem_correct_opt`), and **Theorem 3** (`thm_rect`) with the exact complexity bounds of the paper.

### 3. General-position-free treatment and cost model

- **No general-position assumption required**: `optTopAnchoredFixedTop` (`RectAnnulusOpt.lean`)
  groups points strictly below $p_i$ by distinct $y$-levels so that every level forms a valid strip
  $P_{ij}$ even when multiple points share a $y$-coordinate, and evaluates both $j = \infty$
  (`jOpt = none`) and finite $p_j$ (`jOpt = some pj`). Likewise, `computeWidestLCorridor`
  (`LCorridor.lean`) includes bounding-box sentinel coordinates to cover degenerate strip-like
  L-corridors uniformly.
- **Cost model**: Algorithm time and peak working-space bounds are proved explicitly in the
  unit-cost word-RAM monad `TimeSpaceM` (`CostModel.lean`), whose time projection embeds directly
  into upstream `Cslib.Algorithms.Lean.TimeM` via `TimeSpaceM.toTimeM`.
- **Non-vacuity witnesses**: `lCorridor_nonvacuity_witness` (`LCorridor.lean`),
  `squareAnnulus_nonvacuity_witness` (`SquareAnnulus.lean`), and `rectAnnulus_nonvacuity_witness`
  (`RectAnnulus.lean`) verify joint non-vacuity and strictly positive optimal width on the concrete
  5-point general-position planar set `[(0, 0), (5, 1), (4, 6), (1, 5), (2, 3)]`.
