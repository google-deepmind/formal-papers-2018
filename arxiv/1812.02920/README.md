# Prime Structures in a Morita Context (`arXiv:1812.02920v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mete Burak Calci, Sait Halicioglu, Abdullah Harmanci, and Burcu Ungor,
*"Prime Structures in a Morita Context"* (`arXiv:1812.02920v1`, published in *Bol. Soc. Mat. Mex.*
26, 991–1001 (2020), DOI: `10.1007/s40590-020-00295-y`).

## Formalization Notes

The notes below record four minor properness discrepancies in `main.tex`
(`arXiv:1812.02920v1`, *"Prime Structures in a Morita Context"*, by Mete Burak Calci, Sait
Halicioglu, Abdullah Harmanci, and Burcu Ungor). Throughout Section 2, the paper's standing
assumption is an arbitrary Morita context $T = \begin{pmatrix} R & V \\ W & S \end{pmatrix}$ over
associative rings $R, S$ with $1 \neq 0$, without requiring $VW = R$ or $WV = S$ until
Theorems 2.13 and 2.14. When $VW \neq R$ or $WV \neq S$ (for instance in the zero-pairing context
$K_0(\mathbb{Q})$), four statements in Section 2 admit boundary cases where an annihilator
submodule or diagonal ideal equals the whole module or ring, whereas prime submodules, prime
ideals, and (under line 68) semiprime ideals are required to be proper.

### 1. Proposition 2.3 (, `main.tex`, lines 279–361)

- **Compiled claim**: If $U$ is a prime right ideal of $(R, V, W, S)$, then $C_1(U)$ is a prime
  submodule of $(R \oplus W)_R$ and $C_2(U)$ is a prime submodule of $(V \oplus S)_S$.
- **Counterexample under standing assumptions**: In $K_0(\mathbb{Q})$ (`centralScale ℚ 0 _`),
  let $U = \{x \in T \mid x_{22} = 0\}$ (`brZeroRightIdealRat`). Since $T / U \cong \mathbb{Q}$
  as right $T$-modules, $U$ is a prime right ideal of $T$ (`isNoncommPrime_brZeroRightIdealRat`),
  yet its first column is $C_1(U) = \mathbb{Q} \oplus \mathbb{Q} = R \oplus W = \top$
  (`fstColSubmodule_brZeroRightIdealRat_eq_top`), which is improper and hence not a prime
  $R$-submodule (`not_isNoncommPrime_fstColSubmodule_brZeroRightIdealRat`,
  [`not_forall_isNoncommPrime_fstColSubmodule_zeroPairing_rat`](Papers/arxiv_1812_02920/ColumnPrimality.lean)).
- **Repair** ([`ColumnPrimality.lean`](Papers/arxiv_1812_02920/ColumnPrimality.lean)):
  - $C_1(U)$ is a prime $R$-submodule of $R \oplus W$ if and only if $C_1(U) \neq \top$
    (`isNoncommPrime_fstColSubmodule_iff_ne_top`), which holds for every proper right ideal
    $U \neq \top$ whenever $1 \in WV$ (`isNoncommPrime_fstColSubmodule_of_one_mem_sndTraceIdeal`).
  - Symmetrically, $C_2(U)$ is a prime $S$-submodule of $V \oplus S$ if and only if
    $C_2(U) \neq \top$ (`isNoncommPrime_sndColSubmodule_iff_ne_top`), which holds whenever
    $1 \in VW$ (`isNoncommPrime_sndColSubmodule_of_one_mem_fstTraceIdeal`).
  - Unconditionally, at least one of $C_1(U)$ or $C_2(U)$ is prime
    (`isNoncommPrime_fstColSubmodule_or_sndColSubmodule`), and both are prime whenever $VW = R$
    and $WV = S$ (`isNoncommPrime_colSubmodules_of_isStrict`).

### 2. Proposition 2.6 (, `main.tex`, lines 449–472)

- **Compiled claim**: If $I$ and $J$ are prime ideals of $R$ and $S$, respectively, then
  1. $\{v \in V \mid vW \subseteq I\}$ is a prime left $R$-submodule of $V$;
  2. $\{v \in V \mid Wv \subseteq J\}$ is a prime right $S$-submodule of $V$;
  3. $\{w \in W \mid Vw \subseteq I\}$ is a prime right $R$-submodule of $W$; and
  4. $\{w \in W \mid wV \subseteq J\}$ is a prime left $S$-submodule of $W$.
- **Counterexample under standing assumptions**: In $K_0(\mathbb{Q})$, $I = \{0\}$ is a prime
  two-sided ideal of $\mathbb{Q}$, yet $VW = \{0\} \subseteq I$, so
  $\{v \in V \mid vW \subseteq I\} = V = \top$ is improper and hence not a prime left
  $\mathbb{Q}$-submodule of $V$
  ([`not_isNoncommPrime_fstAnnSubmodule_zeroPairing_rat`](Papers/arxiv_1812_02920/BoundaryPrimes.lean)); symmetrically,
  all four annihilators degenerate to $\top$ when $VW \subseteq I$ or $WV \subseteq J$.
- **Repair** ([`PrimeIdeals.lean`](Papers/arxiv_1812_02920/PrimeIdeals.lean)): For prime two-sided ideals $I$ of $R$ and
  $J$ of $S$, the four annihilator submodules are prime if and only if $VW \nsubseteq I$
  (equivalently $\neq \top$) for parts (1) and (3), and $WV \nsubseteq J$ (equivalently $\neq \top$)
  for parts (2) and (4) (`isNoncommPrime_fstAnnSubmodule_iff`,
  `isNoncommPrime_sndAnnOpSubmodule_iff`, `isNoncommPrime_fstAnnOpSubmodule_iff`,
  `isNoncommPrime_sndAnnSubmodule_iff`). These properness conditions hold automatically whenever
  $1 \in VW$ or $1 \in WV$, respectively (`isNoncommPrime_fstAnnSubmodule_of_one_mem_fstTraceIdeal`,
  `isNoncommPrime_sndAnnOpSubmodule_of_one_mem_sndTraceIdeal`,
  `isNoncommPrime_fstAnnOpSubmodule_of_one_mem_fstTraceIdeal`,
  `isNoncommPrime_sndAnnSubmodule_of_one_mem_sndTraceIdeal`).

### 3. Theorem 2.7 `(1) ⇒ (2)` (, `main.tex`, lines 477–755)

- **Compiled claim**: If $H = (I, V_1, W_1, J)$ is a prime ideal of $T$, then $I$ is a prime ideal
  of $R$, $J$ is a prime ideal of $S$, $V_1 = \{v \in V \mid vW \subseteq I\} =
  \{v \in V \mid Wv \subseteq J\}$, and $W_1 = \{w \in W \mid Vw \subseteq I\} =
  \{w \in W \mid wV \subseteq J\}$.
- **Counterexample under standing assumptions**: In $K_0(\mathbb{Q})$,
  $H = \{x \in T \mid x_{22} = 0\}$ (`zeroPairingBrZeroTwoSidedIdeal ℚ`) is a prime two-sided
  ideal of $T$ (since $T / H \cong \mathbb{Q}$ is a field), yet its top-left component is
  $I = \mathbb{Q} = \top$, which is improper and hence not a prime ideal of $\mathbb{Q}$
  ([`not_fstIdeal_isPrime_of_isPrime_zeroPairing_rat`](Papers/arxiv_1812_02920/BoundaryPrimes.lean)).
- **Exact unconditional structure and repairs** ([`PrimeIdeals.lean`](Papers/arxiv_1812_02920/PrimeIdeals.lean),
  [`BoundaryPrimes.lean`](Papers/arxiv_1812_02920/BoundaryPrimes.lean)):
  - Unconditionally for any prime two-sided ideal $H = (I, V_1, W_1, J)$ of $T$: the four
    off-diagonal annihilator equalities hold (`trSubmodule_eq_fstAnnSubmodule_of_isPrime`,
    `trSubmodule_coe_eq_sndAnnOpSubmodule_of_isPrime`, `blSubmodule_eq_sndAnnSubmodule_of_isPrime`,
    `blSubmodule_coe_eq_fstAnnOpSubmodule_of_isPrime`), each of $I$ and $J$ is either $\top$ or
    prime (`fstIdeal_eq_top_or_isPrime_of_isPrime`, `sndIdeal_eq_top_or_isPrime_of_isPrime`), at
    least one of $I$ or $J$ is prime (`fstIdeal_isPrime_or_sndIdeal_isPrime_of_isPrime`), and if
    both $I \neq \top$ and $J \neq \top$ then both $I$ and $J$ are prime
    (`fstIdeal_isPrime_and_sndIdeal_isPrime_of_isPrime_of_ne_top`).
  - Boundary equivalences: when $J = S$, $H$ is prime iff $I$ is prime
    (`isPrime_iff_fstIdeal_isPrime_of_sndIdeal_eq_top`); symmetrically, when $I = R$, $H$ is prime
    iff $J$ is prime (`isPrime_iff_sndIdeal_isPrime_of_fstIdeal_eq_top`).
  - As shown by Example 2.8 in `main.tex` (lines 760–804, formalized as
    `not_isPrime_zmodSixExampleIdeal` in [`BoundaryPrimes.lean`](Papers/arxiv_1812_02920/BoundaryPrimes.lean)), even when
    $I$ and $J$ are both prime and the annihilator equalities hold, `(2) ⇒ (1)` fails in general
    without $VW = R$ and $WV = S$.
  - When $VW = R$ and $WV = S$ (`C.IsStrict`), every proper ideal $H \neq \top$ has $I \neq \top$
    and $J \neq \top$ (`fstIdeal_ne_top_and_sndIdeal_ne_top_of_isStrict`), so the full
    equivalence `(1) ↔ (2)` holds verbatim (`isPrime_iff_of_isStrict`,
    `isPrime_blockTwoSidedIdeal_iff_of_isStrict`).

### 4. Theorem 2.11 `(1) ⇒ (2)` under properness (, `main.tex`, lines 68–71 and 895–1043)

- **Compiled claim**: Line 68 of `main.tex` defines a *semiprime ideal* to be proper ($I \neq R$).
  Theorem  states unconditionally that an ideal $(I, V_1, W_1, J)$ of $T$
  is semiprime if and only if $I$ and $J$ are semiprime ideals of $R$ and $S$, respectively, and
  $V_1 = \{v \in V \mid vW \subseteq I\} = \{v \in V \mid Wv \subseteq J\}$,
  $W_1 = \{w \in W \mid Vw \subseteq I\} = \{w \in W \mid wV \subseteq J\}$.
- **Counterexample under the properness convention of line 68**: In $K_0(\mathbb{Q})$,
  $H = \{x \in T \mid x_{22} = 0\}$ is a proper prime (hence proper semiprime) two-sided ideal of
  $T$, yet its top-left component is $I = \mathbb{Q} = \top$, violating properness of $I$
  ([`not_fstIdeal_ne_top_of_isSemiprime_zeroPairing_rat`](Papers/arxiv_1812_02920/SemiprimeIdeals.lean)).
- **Repair** ([`SemiprimeIdeals.lean`](Papers/arxiv_1812_02920/SemiprimeIdeals.lean)):
  - Allowing improper semiprime ideals (`TwoSidedIdeal.IsSemiprime`, where $\top$ is trivially
    semiprime), `(1) ↔ (2)` holds unconditionally (`isSemiprime_blockTwoSidedIdeal_iff`,
    `isSemiprime_iff`).
  - Retaining explicit properness (`H ≠ ⊤`), $H$ is proper and semiprime if and only if $I$ and $J$
    satisfy `IsSemiprime`, at least one of $I \neq \top$ or $J \neq \top$ holds, and the annihilator
    equalities hold (`isSemiprime_and_ne_top_iff`).
  - When $VW = R$ and $WV = S$ (`C.IsStrict`), properness of $H$ forces both $I \neq \top$ and
    $J \neq \top$ (`fstIdeal_ne_top_and_sndIdeal_ne_top_of_isStrict`), so the properness-aware
    equivalence holds verbatim (`isSemiprime_and_ne_top_iff_of_isStrict`).

## Source & Attribution

- **Title**: *Prime Structures in a Morita Context*
- **Author(s)**: Mete Burak Calci, Sait Halicioglu, Abdullah Harmanci, Burcu Ungor
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1812.02920 (`arXiv:1812.02920v1`); DOI: https://doi.org/10.1007/s40590-020-00295-y; Bol. Soc. Mat. Mex. 26, 991-1001 (2020)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, construction, lemma, proposition, theorem, corollary, and worked example in
`main.tex` (`arXiv:1812.02920v1`) is formalized and proved under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
Four properness discrepancies in the statements of Proposition 2.3, Proposition 2.6, Theorem 2.7
`(1) ⇒ (2)`, and (under the properness convention of line 68) Theorem 2.11 `(1) ⇒ (2)` are
documented with explicit counterexamples over `K_0(ℚ)` and adjusted formulations in
`## Formalization Notes`.

## Module Map

| Module | Paper Coverage | Main Declarations |
|:--- |:--- |:--- |
| [`Papers.arxiv_1812_02920`](Papers/arxiv_1812_02920/) | Umbrella export | Imports all seven modules below |
| [`Ideals.lean`](Papers/arxiv_1812_02920/Ideals.lean) | Section 1 (`K_s(R)`), Lemma 2.1, Lemma 2.2 | `centralScale`, `isStrict_centralScale_iff_isUnit`, `rightIdealOrderIso`, `leftIdealOrderIso`, `twoSidedIdealOrderIso`, `mk_fstCol_mem_of_mem_fstColSubmodule`, `mk_sndCol_mem_of_mem_sndColSubmodule` |
| [`ColumnPrimality.lean`](Papers/arxiv_1812_02920/ColumnPrimality.lean) | Proposition 2.3, Example 2.4, Lemma 2.5 | `isNoncommPrime_fstColSubmodule_iff_ne_top`, `isNoncommPrime_sndColSubmodule_iff_ne_top`, `isNoncommPrime_colSubmodules_of_isStrict`, `not_forall_isNoncommPrime_fstColSubmodule_zeroPairing_rat`, `not_isNoncommPrime_zmodEightExampleRightIdeal`, `setOf_forall_fstPairing_mem_eq_of_isSemiprime` |
| [`PrimeIdeals.lean`](Papers/arxiv_1812_02920/PrimeIdeals.lean) | Proposition 2.6, Theorem 2.7 | `isNoncommPrime_fstAnnSubmodule_iff`, `isNoncommPrime_sndAnnSubmodule_iff`, `isPrime_iff_fstIdeal_isPrime_of_sndIdeal_eq_top`, `isPrime_iff_sndIdeal_isPrime_of_fstIdeal_eq_top`, `isPrime_of_isStrict`, `isPrime_blockTwoSidedIdeal_of_isStrict`, `isPrime_iff_of_isStrict`, `isPrime_blockTwoSidedIdeal_iff_of_isStrict` |
| [`BoundaryPrimes.lean`](Papers/arxiv_1812_02920/BoundaryPrimes.lean) | Properness counterexamples, boundary liftings, Example 2.8 | `not_isNoncommPrime_fstAnnSubmodule_zeroPairing_rat`, `not_fstIdeal_isPrime_of_isPrime_zeroPairing_rat`, `exists_isPrime_fstIdeal_eq`, `exists_isPrime_sndIdeal_eq`, `not_isPrime_zmodSixExampleIdeal` |
| [`PrimeRadical.lean`](Papers/arxiv_1812_02920/PrimeRadical.lean) | Theorem 2.9 (Sands), Proposition 2.10 | `isIdealQuadruple_primeRadical`, `primeRadical_bot_eq_blockTwoSidedIdeal`, `fstAnnSubmodule_primeRadical_coe_eq`, `sndAnnSubmodule_primeRadical_coe_eq`, `quotientPairing`, `quotientMatrixRingEquiv`, `primeRadicalQuotientRingEquiv` |
| [`SemiprimeIdeals.lean`](Papers/arxiv_1812_02920/SemiprimeIdeals.lean) | Theorem 2.11, Example 2.12 | `isSemiprime_blockTwoSidedIdeal_iff`, `isSemiprime_iff`, `isSemiprime_and_ne_top_iff`, `isSemiprime_and_ne_top_iff_of_isStrict`, `not_fstIdeal_ne_top_of_isSemiprime_zeroPairing_rat`, `not_isSemiprime_zmodFourExampleIdeal` |
| [`PrimeContext.lean`](Papers/arxiv_1812_02920/PrimeContext.lean) | Theorem 2.13, Theorem 2.14, concrete strict witness | `isPrimeModule_of_isPrimeRing_matrixRing`, `isPrimeRing_snd_of_isPrimeRing_fst`, `isPrimeRing_matrixRing_of_isPrimeRing_fst`, `isPrimeRing_tfae`, `isSemiprimeRing_fst_and_snd_of_isSemiprimeRing_matrixRing`, `isSemiprimeRing_snd_of_isSemiprimeRing_fst`, `isSemiprimeRing_matrixRing_of_isSemiprimeRing_fst`, `isSemiprimeRing_tfae`, `isPrimeRing_centralScale_matrix_rat` |

General noncommutative prime submodules and prime modules over associative rings are defined
reusably in [`PaperLib/RingTheory/Submodule/NoncommPrime.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/Submodule/NoncommPrime.lean)
(`Submodule.IsNoncommPrime`, `IsPrimeModule`).
