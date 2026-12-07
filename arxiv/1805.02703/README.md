# Formalization of *A note on small sets of reals* (`arXiv:1805.02703v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Tomek Bartoszyński and Saharon Shelah,
*"A note on small sets of reals"* (`arXiv:1805.02703v1`, compiled source
`main.tex`).

Every definition, lemma, and theorem in the compiled paper is formalized inside
`namespace Papers.arxiv_1805_02703` and verified **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms, zero external megatheorems, and zero
unproved hypotheses.

## Formalization Notes

All numbered theorem and lemma statements in Tomek Bartoszyński and Saharon Shelah, *"A note on
small sets of reals"* (`arXiv:1805.02703v1`, compiled source `main.tex`)
hold unconditionally as stated. During formalization, four localized discrepancies in intermediate
proof steps were identified and repaired under standard Lean axioms, with concrete counterexamples
verified on genuine carriers in `Papers/arxiv_1805_02703/ErrataCounterexamples.lean`.

---

### 1. Overlapping cylinder extensions in the proof of Theorem 9 (`main.tex:509-517`)

- **Location**: `arXiv:1805.02703v1`, Section 2, proof of Theorem 9 (`main.tex:413-421`), displayed inequality at `main.tex:509-517`.
- **Source claim**: For each $m \in \omega$ and each $n \in \omega$ with $I_n \cap I'_m \neq \emptyset$, letting $J''_{n,m} = \{v \in 2^{I_n \cap I'_m} : \forall u \in 2^{I'_m \setminus I_n},\ v^\frown u \in J'_m\}$, the proof writes
  $$\sum_{n \in \omega,\, I_n \cap I'_m \neq \emptyset} \frac{\lvert J''_{n,m}\rvert \cdot 2^{\lvert I'_m \setminus I_n\rvert}}{2^{\lvert I'_m\rvert}} \le \frac{\lvert J'_m\rvert}{2^{\lvert I'_m\rvert}}$$
  and sums over $m \in \omega$ to conclude $\sum_{m, n} \lvert J''_{n,m}\rvert / 2^{\lvert I_n \cap I'_m\rvert} \le \sum_m \lvert J'_m\rvert / 2^{\lvert I'_m\rvert} < \infty$.
- **Note**: For distinct $n_1 \neq n_2$, the blocks $I_{n_1} \cap I'_m$ and $I_{n_2} \cap I'_m$ are disjoint subsets of $I'_m$, so the cylinder extensions $J''_{n_1,m} \times 2^{I'_m \setminus I_{n_1}}$ and $J''_{n_2,m} \times 2^{I'_m \setminus I_{n_2}}$ intersect inside $J'_m$ (as independent product events) rather than being disjoint. For instance, taking $I'_0 = \{0, 1\}$, $I_0 = \{0\}$, $I_1 = \{1\}$, and $J'_0 = \{(0,0), (0,1), (1,0)\}$ gives $\lvert J''_{0,0}\rvert = \lvert J''_{1,0}\rvert = 1$, so the left-hand side equals $\frac{1}{2} + \frac{1}{2} = 1 > \frac{3}{4} = \lvert J'_0\rvert / 2^{\lvert I'_0\rvert}$. Extending across all $m \ge 0$ with disjoint subblocks of size $m + 1$ inside blocks $I'_m$ of size $2m + 2$ yields summable small-block partitions where both every per-$m$ slice inequality and the global series inequality fail (`2 > 5/3`).
- **Lean counterexample**: `Papers.arxiv_1805_02703.coreFinset_overlap_zero_sum_gt`, `Papers.arxiv_1805_02703.coreFinset_overlap_slice_gt`, `Papers.arxiv_1805_02703.tsum_coreFinset_overlap_gt`, and `Papers.arxiv_1805_02703.exists_partition_coreFinset_overlap_counterexample`.
- **Formalization**: Because the coordinate slices $I_n \cap I'_m$ are pairwise disjoint inside $I'_m$, a random assignment on $I'_m$ avoids every cylinder $J''_{n,m} \times 2^{I'_m \setminus I_n}$ with exact probability $\prod_n (1 - p_{n,m})$, where $p_{n,m} = \lvert J''_{n,m}\rvert / 2^{\lvert I_n \cap I'_m\rvert}$. Therefore
  $$1 - \frac{\lvert J'_m\rvert}{2^{\lvert I'_m\rvert}} \le \prod_{n} (1 - p_{n,m}) \le \frac{1}{1 + \sum_n p_{n,m}},$$
  which yields $\sum_n p_{n,m} \le 2 \cdot \lvert J'_m\rvert / 2^{\lvert I'_m\rvert}$ for all sufficiently large $m$ (whenever $\lvert J'_m\rvert / 2^{\lvert I'_m\rvert} \le \frac{1}{2}$), preserving summability and the unchanged Theorem 9 (`Papers.arxiv_1805_02703.sum_card_coreFinset_div_le_two_mul`, `Papers.arxiv_1805_02703.exists_common_refinement_between_small`).

---

### 2. Intersection cardinality of $I^0_n \cap I^1_n$ in the proof of Theorem 11 (`main.tex:601`)

- **Location**: `arXiv:1805.02703v1`, Section 3, proof of Theorem 11, item (4) at `main.tex:601`.
- **Source claim**: For $k^0_n = n(n+1)$, $k^1_n = n^2$, $I^0_n = [k^0_n, k^0_{n+1})$, and $I^1_n = [k^1_n, k^1_{n+1})$, item (4) states $\lvert I^0_n \cap I^1_n\rvert = \lvert I^1_n \cap I^0_{n-1}\rvert = n$ for $n > 1$.
- **Note**: Since $n^2 \le n(n+1) < (n+1)^2 < (n+1)(n+2)$, the intersection is $I^0_n \cap I^1_n = [n(n+1), (n+1)^2)$, which has cardinality $(n+1)^2 - n(n+1) = n + 1$ (matching item (5) at `main.tex:602`), whereas $\lvert I^1_n \cap I^0_{n-1}\rvert = \lvert [n^2, n(n+1))\rvert = n$.
- **Lean counterexample & exact identity**: `Papers.arxiv_1805_02703.card_Ico_pronic_inter_sq`, `Papers.arxiv_1805_02703.card_Ico_pronic_inter_sq_ne`, and `Papers.arxiv_1805_02703.card_blockZero_inter_blockOne`.

---

### 3. Index step in the Case 1 / Case 2 exhaustiveness check of Theorem 11 (`main.tex:741-742`)

- **Location**: `arXiv:1805.02703v1`, Section 3, proof of Theorem 11, `main.tex:736-743` (alongside minor typos $\frac{3\lvert I^1_m\rvert}{4}$ at `main.tex:729` and $\frac{3\lvert I^j_k\rvert}{4} \le \dots$ at `main.tex:730`).
- **Source claim**: Starting from $\lvert I^2_n \cap I^1_m\rvert > \frac{3\lvert I^1_m\rvert}{4}$, `main.tex:741-742` infers $\lvert I^2_n \cap I^0_{m+1}\rvert > \frac{\lvert I^1_{m+1}\rvert}{4}$ (or $\frac{\lvert I^0_{m+1}\rvert}{4}$).
- **Note**: Because $(m+1)^2 < (m+1)(m+2)$, the intervals $I^1_m = [m^2, (m+1)^2)$ and $I^0_{m+1} = [(m+1)(m+2), (m+2)(m+3))$ are disjoint (`I^1_m ∩ I^0_{m+1} = ∅`). Taking $I^2_n = I^1_m$ gives $\lvert I^2_n \cap I^1_m\rvert = 2m + 1 > \frac{3}{4}(2m+1)$ while $\lvert I^2_n \cap I^0_{m+1}\rvert = 0$.
- **Lean counterexample**: `Papers.arxiv_1805_02703.disjoint_Ico_sq_succ_pronic` and `Papers.arxiv_1805_02703.sq_block_inter_succ_pronic_counterexample`.
- **Formalization**: Stepping upward along overlapping half-intervals $(0, m) \to (1, m+1) \to (0, m+1) \to (1, m+2) \to \dots$ uses $I^0_m \cap I^1_{m+1} = [(m+1)^2, (m+1)(m+2))$ (size $m+1$) and $I^1_m \cap I^0_m = [m(m+1), (m+1)^2)$ (size $m+1$): $\lvert F \cap I^0_m\rvert > \frac{3}{4}\lvert I^0_m\rvert$ implies $\lvert F \cap I^1_{m+1}\rvert \ge \frac{1}{4}\lvert I^1_{m+1}\rvert$, and $\lvert F \cap I^1_m\rvert > \frac{3}{4}\lvert I^1_m\rvert$ implies $\lvert F \cap I^0_m\rvert \ge \frac{1}{4}\lvert I^0_m\rvert$. Since $I^2_n$ is finite, this upward walk terminates in finitely many steps at a block split in $[\frac{1}{4}, \frac{3}{4}]$ (`Papers.arxiv_1805_02703.exists_balanced_block_of_overshoot_zero`, `Papers.arxiv_1805_02703.exists_balanced_inter_of_gt_three_fourths`).

---

### 4. Interval-coarsening ratio in the proof of Theorem 13 (`main.tex:776-797`)

- **Location**: `arXiv:1805.02703v1`, Section 3, proof of Theorem 13 ($\mathcal{S}^\star \subsetneq \mathcal{S}$), `main.tex:776-797`.
- **Source claim**: Given any strictly increasing sequence $\{k_n : n \in \omega\}$ with $I_n = [k_n, k_{n+1})$, by combining consecutive intervals $I_n$ one may assume that for every $n \in \omega$ there exist $i \in \{0, 1\}$ and $m \in \omega$ such that $\bar{I}^i_m \subseteq I_n \cup I_{n+1}$ and both $\lvert I_n \cap \bar{I}^i_m\rvert$ and $\lvert I_{n+1} \cap \bar{I}^i_m\rvert$ lie in $[\frac{1}{4}\lvert \bar{I}^i_m\rvert, \frac{3}{4}\lvert \bar{I}^i_m\rvert]$, where $\bar{I}^0_m = \{2k : k \in I^0_m\}$ and $\bar{I}^1_m = \{2k + 1 : k \in I^1_m\}$.
- **Note**: Coarsening consecutive intervals replaces $\{k_n\}$ by a subsequence $\{k_{d_s}\}$, so the boundary between $I'_s$ and $I'_{s+1}$ is still one of the original cutpoints $B = k_{d_{s+1}}$. When $k_0 = 0$ and, for $n \ge 1$ with $M_n = 2 \cdot 10^n$,
  $$k_n = 2\bigl(M_n(M_n + 1) + \tfrac{3}{2}M_n + 1\bigr) + 1 = 2\bigl(2 \cdot 10^n(2 \cdot 10^n + 1) + 3 \cdot 10^n + 1\bigr) + 1,$$
  every nonzero cutpoint $k_n$ splits at most two blocks nontrivially: $\bar{I}^0_{M_n}$ (of size $4 \cdot 10^n + 2$) into $3 \cdot 10^n + 2$ and $10^n$ elements, where $(3 \cdot 10^n + 2)/(4 \cdot 10^n + 2) > \frac{3}{4}$, and $\bar{I}^1_{M_n + 1}$ (of size $4 \cdot 10^n + 3$) into $10^n$ and $3 \cdot 10^n + 3$ elements, where $10^n / (4 \cdot 10^n + 3) < \frac{1}{4}$. Every other block $\bar{I}^i_m$ lies entirely below $k_n$ or entirely above $k_n$. Hence no coarsening of $\{I_n\}$ ever splits any $\bar{I}^i_m$ within $[\frac{1}{4}, \frac{3}{4}]$.
- **Lean counterexample**: `Papers.arxiv_1805_02703.not_exists_coarsening_one_fourth_three_fourths` (on `Papers.arxiv_1805_02703.badCutSeq`).
- **Formalization**: Lemma 12 (`exists_hitting_finset_general_ratio`, `exists_hitting_finset_inv_sq_one_fifth_of_ge`) holds with identical proof for split ratios in $[\frac{1}{5}, \frac{4}{5}]$ (still for all $m \ge 140$ with density $< 1/m^2$), and *every* cutpoint $K \ge 24$ splits either an even block $\bar{I}^0_m$ or an adjacent odd block $\bar{I}^1_m$ / $\bar{I}^1_{m+1}$ inside $[\frac{1}{5}, \frac{4}{5}]$ (`Papers.arxiv_1805_02703.exists_interleavedSmallBlock_split`, `Papers.arxiv_1805_02703.exists_coarsening_one_fifth_four_fifths`), completing the proof of Theorem 13 (`Papers.arxiv_1805_02703.smallStarSets_ssubset_smallSets`).

## Source & Attribution

- **Title**: *A note on small sets of reals*
- **Author(s)**: Tomek Bartoszynski, Saharon Shelah
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1805.02703v1 (`arXiv:1805.02703v1`); arXiv math.LO (2018-05-07)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Canonical Carriers

The paper studies combinatorial refinements of the $\sigma$-ideal $\mathcal{N}$ of Lebesgue/Haar
measure-zero subsets of Cantor space $2^\omega$:

- **Cantor space and fair product measure**: modeled directly on `ℕ → Bool` equipped with the
  product topology (`TauCeti.Topology.Instances.CantorSpace`, `PiNat.wordCylinder`) and the fair
  product probability measure `cantorUniformMeasure := Measure.infinitePi fun _ : ℕ ↦ uniformBoolPMF.toMeasure`
  (`Mathlib.Probability.ProductMeasure`, `Mathlib.Probability.ProbabilityMassFunction.Constructions`,
  using `PMF.ofFintype`) together with finite-coordinate cylinders `MeasureTheory.cylinder`.
- **Small sets ($\mathcal{S}$) and small$^\star$ sets ($\mathcal{S}^\star$)**: a set
  $X \subseteq 2^\omega$ is *small* (`IsSmall`, `smallSets`) if it is covered by a limsup cylinder
  set $(I_n, J_n)_{n \in \omega}$ (`limsupBlockSet`) with pairwise disjoint finite coordinate blocks
  $I_n \subset \mathbb{N}$ and $\sum_n \lvert J_n \rvert / 2^{\lvert I_n \rvert} < \infty$
  (`IsSmallBlockSeq`), and *small$^\star$* (`IsSmallStar`, `smallStarSets`) when the blocks are
  consecutive intervals $I_n = [k_n, k_{n+1})$ for a strictly increasing sequence $k_n$.
- **Main results**: while Bartoszyński's decomposition theorem (Theorem 6) gives
  $\mathcal{S}^\star \oplus \mathcal{S}^\star = \mathcal{S} \oplus \mathcal{S} = \mathcal{N} =
  \mathcal{N} \oplus \mathcal{N}$ (Theorems 3 and 5), neither $\mathcal{S}^\star$ nor $\mathcal{S}$
  is closed under binary unions, and the strict hierarchy $\mathcal{S}^\star \subsetneq \mathcal{S}
  \subsetneq \mathcal{N}$ (Theorems 11 and 13) holds unconditionally.

Note on introductory background remarks (`main.tex:190-198`): the three bullet points in the
introduction summarizing external literature results (Bartoszyński 1988, Bartoszyński–Judah,
Bartoszyński 1992, and Talagrand 2013 on sets of size $< 2^{\aleph_0}$, countable unions of closed
null sets, and measurable filters) are expository context rather than numbered theorems or steps
used in the paper's proofs; all numbered definitions, lemmas, and theorems in Sections 1–3 are
formalized in full.

## Module Structure & Source Correspondence

| File | Source lines (`main.tex`) | Key Lean declarations (`Papers.arxiv_1805_02703`) |
|:--- |:--- |:--- |
| `Defs.lean` | `131–212` | `cantorUniformMeasure`, `cantorNullSets`, `limsupBlockSet`, `IsSmallBlockSeq`, `IsPartition`, `IsSmall`, `smallSets`, `IsSmallStar`, `smallStarSets` (Definition 1), `idealSum`, `idealIter`, `idealClosure` (Definition 2), `smallStarSets_subset_smallSets`, `smallSets_subset_cantorNullSets`, `isSmall_iff_exists_isPartition`, `isSmallStar_iff_zero`, `idealSum_self_of_ideal`, `mem_idealClosure_mono`, `mem_idealClosure_union`, `cantorNullSets_idealSum_self` |
| `NullDecomposition.lean` | `215–370` | `mem_cantorNullSets_iff_exists_seq` (Lemma 4), `bartoszynski_null_decomposition` (Theorem 6), `exists_eq_union_smallStarSets_of_mem_cantorNullSets`, `idealSum_smallStarSets_eq_cantorNullSets`, `idealSum_smallSets_eq_cantorNullSets` (Theorem 3 / Theorem 5) |
| `PartitionRefinement.lean` | `375–526` | `limsupBlockSet_grouped_eq`, `isSmallBlockSeq_grouped` (Lemma 7), `isSmall_union_of_finer` (Lemma 8), `limsupBlockSet_subset_iff` (Lemma 10), `exists_common_refinement_between_small` (Theorem 9), `not_limsupBlockSet_subset_of_split_blocks` |
| `ProbabilisticHitting.lean` | `539–588`, `606–610` | `HitsSplitsInRatio`, `exists_hitting_finset_prob` (Lemma 12), `exists_hitting_finset_general_ratio`, `exists_hitting_finset_inv_sq_one_fifth_of_ge`, `exists_hitting_finset_inv_sq_one_fifth` |
| `SmallVsNull.lean` | `533–536`, `590–748` | `blockZero`, `blockOne`, `hitZero`, `hitOne`, `nonSmallNullWitness`, `not_isSmall_nonSmallNullWitness`, `exists_null_not_isSmall`, `smallSets_ssubset_cantorNullSets` (Theorem 11), `not_isSmall_union_closed` |
| `SmallStarVsSmall.lean` | `751–800` | `evenInterleavedBlock`, `oddInterleavedBlock`, `interleavedSmallBlock`, `interleavedSmallHit`, `smallNotSmallStarWitness`, `not_isSmallStar_smallNotSmallStarWitness`, `exists_isSmall_not_isSmallStar`, `smallStarSets_ssubset_smallSets` (Theorem 13), `not_forall_isSmallStar_union` |
| `ErrataCounterexamples.lean` | `509–517`, `601`, `741–742`, `776–797` | `exists_partition_coreFinset_overlap_counterexample`, `card_Ico_pronic_inter_sq_ne`, `sq_block_inter_succ_pronic_counterexample`, `not_exists_coarsening_one_fourth_three_fourths`, and sharp amended bounds |

All stated theorems and lemmas in `arXiv:1805.02703v1` (2018-05-07) hold exactly as written; four
localized proof-step discrepancies encountered during formalization and their machine-checked
repairs are documented in `## Formalization Notes`.
