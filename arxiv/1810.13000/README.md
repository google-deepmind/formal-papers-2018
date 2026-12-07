# Number of Orbits of Discrete Interval Exchanges (`arXiv:1810.13000`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mélodie Lapointe, *Number of Orbits of Discrete Interval Exchanges* (`arXiv:1810.13000`), formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_1810_13000`.

## Formalization Notes

The notes below record mathematical discrepancies identified when formalizing Mélodie Lapointe, *Number of Orbits of Discrete Interval Exchanges* (`arXiv:1810.13000`; source file `number_orbits_diet.tex`). Each entry cites the exact compiled location, supplies a compiling counterexample in Lean 4 on the paper's actual compositions and symmetric discrete interval exchanges, and documents the amended statement proved in the formalization.

### 1. Section 4, Definition of $\delta_t$ (line 545)

- **Source text (`number_orbits_diet.tex`, line 545)**: In the recursive definition of the tree of circular compositions, the parameter is printed as $\delta_t = n - \sum_{j \le t} \lambda_j$, omitting the factor of $2$ (whereas lines 495, 518, and 531 write $\delta_t = n - 2 \sum_{j \le t} \lambda_j$).
- **Counterexample**: [`deltaParam_comp1124_erratum`](Papers/arxiv_1810_13000/TreeEnumeration.lean) evaluates the formula without the factor of $2$ on $(1, 1, 2, 4)$ at index $t = 4$, obtaining $0 \neq -8 = \delta_4$ (required for the Type 2 step identity $s_{t+1} = \delta_t$ on line 531).
- **Formalization**: [`deltaParam`](Papers/arxiv_1810_13000/Tree.lean) uses $n - 2 \sum_{j < t} \lambda_j$, proved consistent with line 531 in [`transParam_insertBlock_self_eq_deltaParam`](Papers/arxiv_1810_13000/Tree.lean).

### 2. Section 4, Lemma  (line 613)

- **Source claim (`number_orbits_diet.tex`, line 613)**: States unconditionally that for any circular composition $\lambda$ and index $t$ with $\lambda_t = |s_t|$, the adjacent index $d \in \{t-1, t+1\}$ with $\lambda_d = |s_d|$ satisfies $\lambda_d \neq \lambda_t$.
- **Counterexample**: [`ones_two_blocksFun_eq_erratum`](Papers/arxiv_1810_13000/TreeEnumeration.lean) shows that the root composition $\lambda = (1, 1)$ is circular with $|s_0| = \lambda_0 = 1$ and $|s_1| = \lambda_1 = 1$, yet $\lambda_1 = \lambda_0 = 1$. In the proof (lines 633–634), removing both adjacent blocks of $(1, 1)$ leaves the empty composition, whose discrete interval exchange has $0$ orbits rather than at least $1$, giving $\lambda_{t+1} + \gamma(()) = 1$ instead of $> 1$.
- **Formalization**: [`blocksFun_ne_of_adjacent_abs_transParam_eq`](Papers/arxiv_1810_13000/TreeEnumeration.lean) and [`exists_adjacent_abs_transParam_eq_and_blocksFun_ne`](Papers/arxiv_1810_13000/TreeEnumeration.lean) include the missing exclusion $\lambda \neq (1, 1)$ (`c.blocks ≠ [1, 1]`).

### 3. Section 4, Corollary  (line 657) and Tree Enumeration Theorem (line 679)

- **Source claims (`number_orbits_diet.tex`, lines 657 & 679)**: Corollary  states that every circular composition other than $(1, 1)$ has a unique parent in the tree of circular compositions, and the Tree Enumeration Theorem states that every circular composition appears exactly once in the tree.
- **Counterexample**: [`single_one_not_in_tree`](Papers/arxiv_1810_13000/TreeEnumeration.lean) proves that the length-$1$ composition $(1)$ (`Composition.single 1 zero_lt_one`) is circular and distinct from $(1, 1)$, yet has no parent in the tree and does not occur at any valid path (since the root $(1, 1)$ has length $2$ and both Type 1 and Type 2 rules yield compositions of length $\ge 2$).
- **Formalization**: [`existsUnique_parent_of_isCircular`](Papers/arxiv_1810_13000/TreeEnumeration.lean), [`existsUnique_treePath_of_isCircular`](Papers/arxiv_1810_13000/TreeEnumeration.lean), and [`circularTreeEquiv`](Papers/arxiv_1810_13000/TreeEnumeration.lean) state the parent and tree-enumeration bijections for circular compositions of length $r \ge 2$ (`2 ≤ c.length`).

### 4. Section 4, Proof of Corollary  (line 661)

- **Source text (`number_orbits_diet.tex`, line 661)**: Asserts that a pivot index $t$ satisfying $\lambda_t \ge |s_t|$ for a circular composition has "$s_t$ is positive".
- **Counterexample**: [`compOneTwo_transParam_neg`](Papers/arxiv_1810_13000/TreeEnumeration.lean) proves that for the circular composition $(1, 2) \neq (1, 1)$, the unique index $t$ with $|s_t| \le \lambda_t$ has $s_1 = -1 < 0$. Only $s_t \neq 0$ (i.e., $|s_t| > 0$) holds in general and suffices for the proof.
- **Formalization**: [`transParam_ne_zero_of_isCircular`](Papers/arxiv_1810_13000/Tree.lean) proves $s_t \neq 0$ for every circular composition of length $\ge 2$.

### 5. Section 5, Theorem  (line 736) and Proof of Corollary  (line 758)

- **Source text (`number_orbits_diet.tex`, lines 736 & 758)**: States that the orbit of $x \in \llbracket 1, n \rrbracket$ under $T_{(\lambda_1, \lambda_2, \lambda_3)}$ equals
  $$\{ x + kd \mid k \in \mathbb{N} \text{ and } (1 - x)/d \le k \le (n - x)/d \},$$
  restricting $k$ to $\mathbb{N}$ rather than $\mathbb{Z}$ (even though line 740 immediately evaluates the formula with $k = -1$ on $(9, 1, 4)$).
- **Counterexample**: [`not_orbit_comp914_nat_mul`](Papers/arxiv_1810_13000/CyclicType.lean) proves for $(9, 1, 4)$ ($d = 5$) that $4$ lies in the orbit of $9$ (in 0-indexed coordinates, `3` and `8` lie in the same cycle of `dietPerm comp914`), yet $4 \neq 9 + 5k$ for all $k \in \mathbb{N}$.
- **Formalization**: [`orbit_dietPerm_three_eq`](Papers/arxiv_1810_13000/CyclicType.lean) and [`sameCycle_dietPerm_three_iff`](Papers/arxiv_1810_13000/CyclicType.lean) quantify over $k \in \mathbb{Z}$ and prove both set inclusions completely.

### 6. Section 5, Cycle Decomposition Example $T_{(9, 1, 4)}$ (line 740)

- **Source text (`number_orbits_diet.tex`, line 740)**: Prints the cycle decomposition of $T_{(9, 1, 4)}$ as $(1, 6, 11)(2, 7, 12)(3, 8, 14)(4, 9, 14)(5, 10)$, duplicating $14$ in the third and fourth cycles and omitting $13$.
- **Counterexample**: [`dietPerm_comp914_seven_and_thirteen`](Papers/arxiv_1810_13000/CyclicType.lean) proves (in 0-indexed coordinates) $T_{(9, 1, 4)}(7) = 12$ and $T_{(9, 1, 4)}(13) = 3$, corresponding to $8 \mapsto 13$ and $14 \mapsto 4$ in $1$-indexed notation.
- **Formalization**: [`dietPerm_comp914_eq_formPerm`](Papers/arxiv_1810_13000/CyclicType.lean) proves the exact cycle decomposition $(1, 6, 11)(2, 7, 12)(3, 8, 13)(4, 9, 14)(5, 10)$.

### 7. Section 5, Proof of Corollary  (line 759)

- **Source text (`number_orbits_diet.tex`, line 759)**: States that for $n = qd + r$ with $0 \le r < d$, the orbit cardinality of $x \in \llbracket 1, n \rrbracket$ is $\lfloor n/d \rfloor$ when $x \bmod d < r$ and $\lfloor n/d \rfloor + 1$ when $x \bmod d \ge r$.
- **Counterexample**: [`card_orbit_comp914_zero_and_four`](Papers/arxiv_1810_13000/CyclicType.lean) evaluates $T_{(9, 1, 4)}$ ($n = 14, d = 5, q = 2, r = 4$): 1-indexed $x = 1$ (0-indexed `0`, with $1 \bmod 5 = 1 < 4$) has orbit cardinality $3 = q + 1$ rather than $q = 2$, while 1-indexed $x = 5$ (0-indexed `4`, also with $5 \bmod 5 = 0 < 4$) has orbit cardinality $2 = q$. Thus the inequalities `< r` and `≥ r` in line 759 are inverted relative to $0$-indexed residues (`x.1 % d < r` gives cardinality $q + 1$, corresponding in $1$-indexed coordinates to $1 \le ((x - 1) \bmod d) + 1 \le r$).
- **Formalization**: [`fullCycleType_dietPerm_three`](Papers/arxiv_1810_13000/CyclicType.lean) proves the cycle-type formula $(q + 1)^r q^{d - r}$ of Corollary  directly by counting modular residue fibers on `Fin n`.

## Source & Attribution

- **Title**: *Number of orbits of Discrete Interval Exchanges*
- **Author(s)**: Mélodie Lapointe
- **Copyright**: Copyright © 2019 by the author(s) (Mélodie Lapointe; retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1810.13000 (`arXiv:1810.13000v3`); DOI: https://doi.org/10.23638/DMTCS-21-3-17; Discrete Mathematics & Theoretical Computer Science, Vol. 21 no. 3 , Combinatorics (May 16, 2019) dmtcs:4951
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axiom footprint**: Every theorem in `Papers.arxiv_1810_13000` and its supporting `PaperLib.NumberTheory.CalkinWilf.Basic` module relies strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized results or unfinished proofs.
- **Compiled-source coverage**: Formalizes all definitions, lemmas, propositions, theorems, corollaries, and concrete examples in `number_orbits_diet.tex` (Sections 1–5). The open conjecture remarked in the closing paragraph (`k ≤ ⌈(r - 1)/2⌉` distinct cycle lengths for compositions of length `r ≥ 4`) is an unproved research conjecture rather than a claimed result of the paper.
- **Minor statement repairs**: Seven discrepancies identified in the compiled LaTeX source (mainly in Section 4 and Section 5 edge cases and signs) are documented with compiling counterexamples and amended statements in `## Formalization Notes`.
- **Canonical carriers**: Built directly over Mathlib's `Composition n` (augmented via `PaperLib.Combinatorics.Enumerative.Composition`), `Equiv.Perm (Fin n)` and `Equiv.Perm.IsCycleNotation` / `Equiv.Perm.fullCycleType` / `TauCeti.orbitCount` from `TauCeti`, `ZMod`, and the reusable Calkin–Wilf tree bijection in `PaperLib.NumberTheory.CalkinWilf.Basic`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_1810_13000.lean](Papers/arxiv_1810_13000/) | Umbrella module re-exporting all six formalization modules |
| [Defs.lean](Papers/arxiv_1810_13000/Defs.lean) | Section 2: `dietBlock`, `transParam`, `dietPerm`, `IsCircular`, `comp3542`, and composition edit operations (`eraseBlock`, `subBlock`, `addBlock`, `insertBlock`) |
| [OrbitCounting.lean](Papers/arxiv_1810_13000/OrbitCounting.lean) | Section 3: pivot existence (`exists_abs_transParam_le`), `ShortlexLT` well-foundedness, recursive orbit function `dietOrbitRec`, zero-pivot deletion (`orbitCount_dietPerm_of_transParam_eq_zero`), and general permutation word substitution (`IsWordPartition`, `substPerm`) |
| [Substitution.lean](Papers/arxiv_1810_13000/Substitution.lean) | Section 3: substitution morphism `dietSubst`, identity `substPerm_dietPerm_dietSubst`, orbit invariance under `addBlock`/`subBlock`/`eraseBlock`, main theorem `dietOrbitRec_eq_orbitCount`, and worked examples `(2,1,2,1)`, `(3,2,4,5)`, `(5,1,2)`, `(3,5,4,2)` |
| [CyclicType.lean](Papers/arxiv_1810_13000/CyclicType.lean) | Section 1 & 5: length-1, length-2 (`fullCycleType_dietPerm_two`), and length-3 (`dvd_transParam_three`, `orbit_dietPerm_three_eq`, `fullCycleType_dietPerm_three`, `isCircular_three_iff_gcd_eq_one`) cyclic types/orbits plus `(9, 1, 4)` counterexamples |
| [Tree.lean](Papers/arxiv_1810_13000/Tree.lean) | Section 4: Raney / Calkin–Wilf length-2 bijection (`calkinWilf_lengthTwoEquiv`, `raneyPathToRoot_calkinWilf`), `deltaParam`, `Type2Cond`, `TreeStep`, `ValidTreeChild`, `evalTreePath`, and `(1, 1, 2)`/`(1, 1, 4)`/`(1, 1, 2, 4)` examples |
| [TreeEnumeration.lean](Papers/arxiv_1810_13000/TreeEnumeration.lean) | Section 4: uniqueness lemmas (`lt_abs_transParam_of_abs_transParam_lt`, `exists_adjacent_abs_transParam_eq`, `blocksFun_ne_of_adjacent_abs_transParam_eq`), unique parent (`existsUnique_parent_of_isCircular`), Tree Enumeration Theorem (`existsUnique_treePath_of_isCircular`, `circularTreeEquiv`), and Section 4 counterexamples |

## Key Paper Results

| Source Label | Lean Declaration(s) |
|:--- |:--- |
| Def  (Sec. 2) | `dietBlock`, `transParam`, `transParam_strictAnti`, `dietPerm`, `dietPerm_symm_eq_dietPerm_reverse`, `IsCircular` |
| Lemma  (Sec. 3) | `exists_abs_transParam_le`, `card_filter_abs_transParam_le_two`, `card_filter_abs_transParam_le_comp2121` |
| Eq.  (Sec. 3) | `dietOrbitRec`, `wellFounded_shortlexLT` |
| Lemma  (Sec. 3) | `orbitCount_dietPerm_of_transParam_eq_zero`, `orbitCount_dietPerm_comp3245` |
| Def  & Lemma  (Sec. 3) | `dietSubst`, `substPerm_dietPerm_dietSubst`, `substPerm_dietPerm_comp512` |
| Lemma  (Sec. 3) | `orbitCount_dietPerm_addBlock`, `orbitCount_dietPerm_subBlock`, `orbitCount_dietPerm_eraseBlock_of_abs_transParam_eq` |
| Theorem  & Cor. (Sec. 3) | `dietOrbitRec_eq_orbitCount`, `isCircular_iff_dietOrbitRec_eq_one`, `dietOrbitRec_comp3542` |
| Raney / Calkin–Wilf tree (Sec. 4) | `calkinWilf_lengthTwoEquiv`, `raneyPathToRoot_calkinWilf`, `calkinWilf_eq_evalTreePath` |
| Lemmas ,  (Sec. 4) | `lt_abs_transParam_of_abs_transParam_lt`, `exists_adjacent_abs_transParam_eq`, `blocksFun_ne_of_adjacent_abs_transParam_eq` |
| Cor.  & Tree Enumeration Thm (Sec. 4) | `existsUnique_parent_of_isCircular`, `existsUnique_treePath_of_isCircular`, `circularTreeEquiv`, `evalTreePath_length` |
| Lemma  (Sec. 1 & 5) | `fullCycleType_dietPerm_two`, `orbitCount_dietPerm_two`, `isCircular_compTwo_iff` |
| Lemma  (Sec. 5) | `dvd_transParam_three`, `dvd_transParam_of_length_three` |
| Theorem  (Sec. 5) | `sameCycle_dietPerm_three_iff`, `orbit_dietPerm_three_eq`, `image_add_one_orbit_dietPerm_three_eq` |
| Cor.  & Pak–Redlich (Sec. 1 & 5) | `fullCycleType_dietPerm_three`, `orbitCount_dietPerm_three`, `isCircular_three_iff_gcd_eq_one` |

## Verification

Verified on the frozen repository `HEAD` via:

- `lake build --no-ansi -q PaperLib.NumberTheory.CalkinWilf.Basic 'Papers.arxiv_1810_13000'`
- `lake exe runLinter --no-build` and `lake exe module-system` on `PaperLib.NumberTheory.CalkinWilf.Basic` and all modules under `Papers.arxiv_1810_13000`
- `lake exe axioms --module PaperLib.NumberTheory.CalkinWilf.Basic` and `lake exe axioms --module 'Papers.arxiv_1810_13000'` (only `[propext, Classical.choice, Quot.sound]`)
