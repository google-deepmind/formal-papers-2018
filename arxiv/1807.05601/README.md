# Formalization of `arXiv:1807.05601` — *Some remarks regarding $l$ elements defined in algebras obtained by the Cayley-Dickson process*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Cristina Flaut and Diana Savin's paper
*Some remarks regarding $l$ elements defined in algebras obtained by the Cayley-Dickson process*
(`arXiv:1807.05601v1`, `main.tex`). All formal results are proved
with zero `sorry` and zero custom axioms under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), building on `Mathlib`, `TauCeti`, and reusable mathematical
modules under `PaperLib`.

## Formalization Notes

The notes below record mathematical statement discrepancies and minor formalization notes observed while
formalizing Cristina Flaut and Diana Savin, *Some remarks regarding $l$ elements defined in algebras
obtained by the Cayley-Dickson process* (`arXiv:1807.05601v1`,
`main.tex`).

### 1. Proposition 3.1(2): Invertibility of $l$-elements over finite fields $\mathbb{Z}_q$

- **Source location**: `main.tex` (`arXiv:1807.05601v1`), Section 3,
  Proposition 3.1, lines 381–402 (statement) and lines 445–450 (proof).
- **Note**: Proposition 3.1 fixes $v \in \mathbb{R}$, prime $q$, and
  $K \in \{\mathbb{Q}, \mathbb{R}, \mathbb{Z}_q\}$, forms the Cayley–Dickson algebra
  $A_t = \bigl(\frac{-1,\dots,-1,v}{K}\bigr)$ ($t \ge 2$), and states in part (2) that if
  $v \in \mathbb{R} \setminus (-1, 1)$, then the $n$-th $l$-element $P_n$ is invertible in $A_t$ for
  all $n \in \mathbb{N}$. The proof uses the strict inequality
  $p_{2n + 2^{t+1} - 1 - 2^{t-1}} > p_{2n + 2^{t-1} - 1}$ in $\mathbb{N}$ to deduce
  $\mathbf{n}(P_n) = S_{t-1}(p_a - v p_b) \neq 0$.

  While that inequality prevents $\mathbf{n}(P_n) = 0$ over the ordered fields $\mathbb{R}$ and
  $\mathbb{Q}$ (assuming $v \in K \setminus (-1, 1)$ and the Section 2 standing condition
  $1 \le l$), it does not prevent vanishing modulo $q$ when $K = \mathbb{Z}_q$, even for integer
  $v = -1 \in \mathbb{R} \setminus (-1, 1)$ (where $-1 \neq 0$ in $\mathbb{Z}_q$, $\mathrm{char}(\mathbb{Z}_q) \neq 2$
  for odd prime $q$, and $A_t = \bigl(\frac{-1,\dots,-1}{\mathbb{Z}_q}\bigr)$ is directly defined):
  - At $q = 3$, $l = 2$, $t \ge 2$, we have $M_2 = 2^2 + 2 = 6 \equiv 0 \pmod{3}$, so
    $3 \mid S_t$ and $\mathbf{n}(P_n) = S_t p_{2n + 2^t - 1} = 0$ in $\mathbb{Z}_3$ for every
    $n \in \mathbb{N}$. For $t = 2$, $\mathbb{H}_{\mathbb{Z}_3}(-1, -1)$ is a composition algebra, so
    no Pell quaternion $P_n$ is invertible (matching Example 4.4 of the paper).
  - Even under $\gcd(q, S_t) = 1$ (e.g. $q = 5$, $l = 2$, $t = 2$, $n = 0$, where $\gcd(5, 6) = 1$),
    $\mathbf{n}(P_0) = 6 p_3 = 30 \equiv 0 \pmod{5}$, so $P_0$ is not invertible in
    $\mathbb{H}_{\mathbb{Z}_5}(-1, -1)$ (matching Example 4.6 of the paper at $n = 0$).
- **Compiling Lean counterexamples** (`Papers/arxiv_1807_05601/LElements.lean`):
  - `Papers.arxiv_1807_05601.cdNorm_lElem_zmod_three_eq_zero`: proves
    `cdNorm (lElem (ZMod 3) (negOneSnocParam t (-1 : ZMod 3)) 2 n) = 0` for every `2 ≤ t` and
    `n : ℕ`.
  - `Papers.arxiv_1807_05601.not_exists_isTwoSidedInverse_lElem_zmod_three`: verifies all
    standing hypotheses (`Nat.Prime 3`, `ringChar (ZMod 3) ≠ 2`, `(-1 : ℝ) ∉ Set.Ioo (-1 : ℝ) 1`,
    `(-1 : ZMod 3) ≠ 0`) and proves that no `lElem (ZMod 3) (negOneSnocParam 2 (-1 : ZMod 3)) 2 n`
    has a two-sided inverse.
  - `Papers.arxiv_1807_05601.not_exists_isTwoSidedInverse_lElem_zmod_five_zero`: verifies all
    standing hypotheses together with `Nat.Coprime 5 (lSeqProd 2 2)` and proves
    that `lElem (ZMod 5) (negOneSnocParam 2 (-1 : ZMod 5)) 2 0` has no two-sided inverse.
- **Amended theorems** (`Papers/arxiv_1807_05601/LElements.lean`):
  - `Papers.arxiv_1807_05601.cdNorm_lElem_negOneSnocParam_ne_zero`,
    `Papers.arxiv_1807_05601.isTwoSidedInverse_lElem_negOneSnocParam`, and
    `Papers.arxiv_1807_05601.exists_isTwoSidedInverse_lElem_negOneSnocParam` establish
    invertibility over any linearly ordered field `K` under `1 ≤ l`, `2 ≤ t`, and `1 ≤ |v|`.
  - `Papers.arxiv_1807_05601.exists_isTwoSidedInverse_lElem_real_of_not_mem_Ioo` and
    `Papers.arxiv_1807_05601.exists_isTwoSidedInverse_lElem_rat_of_not_mem_Ioo` specialize the
    ordered-field statement to `ℝ` and `ℚ` for `v ∉ Set.Ioo (-1) 1`. Over `ZMod q` with `v = -1`,
    Theorem 3.2(2) (`Papers.arxiv_1807_05601.exists_isTwoSidedInverse_lElem_zmod_of_even`) gives
    the sharp finite-field invertibility condition via even rank of apparition and
    `Nat.Coprime q (lSeqProd l t)`.

### 2. Example 4.1: Splitting condition for $\mathbb{H}_{\mathbb{Q}}(-1, q)$ at $q = 2$

- **Source location**: `main.tex` (`arXiv:1807.05601v1`), Section 4,
  Example 4.1, lines 554–557.
- **Note**: Example 4.1 asserts that for a prime positive integer $q$, the
  rational quaternion algebra $\mathbb{H}_{\mathbb{Q}}(-1, q)$ splits if and only if
  $q \equiv 1 \pmod{4}$ (referencing `[La; 04]`). That equivalence holds for odd primes $q$, but
  omits the even prime $q = 2$: although $2 \not\equiv 1 \pmod{4}$, we have $2 = 1^2 + 1^2$, so
  $X^2 + Y^2 - 2 Z^2 = 0$ has the nontrivial rational solution $(1, 1, 1)$ and
  $\mathbb{H}_{\mathbb{Q}}(-1, 2) \simeq_{\mathbb{Q}} M_2(\mathbb{Q})$ splits. (The invertibility of
  every $l$-quaternion $P_n$ in $\mathbb{H}_{\mathbb{Q}}(-1, q)$, established in the remainder of
  Example 4.1, holds for every integer $q \ge 1$ and $l \ge 1$.)
- **Compiling Lean counterexample** (`Papers/arxiv_1807_05601/Examples.lean`):
  - `Papers.arxiv_1807_05601.quaternion_rat_neg_one_two_split_counterexample`: proves
    `Nat.Prime 2 ∧ 2 % 4 ≠ 1 ∧ Nonempty (ℍ[ℚ, (-1 : ℚ), (2 : ℚ)] ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ) ∧ Nonempty (Tower ℚ 2 ![-1, (2 : ℚ)] ≃+* Matrix (Fin 2) (Fin 2) ℚ)`.
- **Amended theorems** (`PaperLib/Algebra/CayleyDickson/Ladder.lean` and
  `Papers/arxiv_1807_05601/Examples.lean`):
  - `TauCeti.QuaternionAlgebra.nonempty_algEquiv_matrix_rat_neg_one_prime_iff` and
    `TauCeti.CayleyDickson.Tower.nonempty_ringEquiv_matrix_rat_neg_one_prime_iff` prove the exact
    prime splitting characterization `q = 2 ∨ q % 4 = 1`.
  - `Papers.arxiv_1807_05601.lElem_rat_neg_one_invertible` and
    `Papers.arxiv_1807_05601.rat_neg_one_prime_split_and_lElem_invertible` combine the repaired
    splitting equivalence `q = 2 ∨ q % 4 = 1`, injectivity of `n ↦ lElem ℚ ![-1, (q : ℚ)] l n`, and
    invertibility of every $l$-quaternion for `1 ≤ l` and `q.Prime`.

### 3. Minor Formalization Notes

The following routine notational and boundary conventions in `arXiv:1807.05601v1` are handled
explicitly in the formalization without affecting the mathematical content of the paper:

- **Basis indexing in Sections 1, 3, and 4** (`main.tex`, lines 161, 378, 388, 581, 584): Section 1
  writes the basis of $A_t$ as $\{1, e_2, \dots, e_n\}$ ($n = 2^t$), whereas Equation `(1.5)`,
  Equation `(3.1)`, Proposition 3.1, and Example 4.2 index the imaginary basis vectors from $e_1$
  to $e_{2^t - 1}$; Equations `(3.1)` and Proposition 3.1 also print $e_{t-1}$ as a typo for the
  last basis vector $e_{2^t - 1}$. In Lean, the canonical basis is indexed uniformly by
  `basis K γ i` for `i : Fin (2 ^ t)` (`basis K γ 0 = 1`), matching `1, e_1, ..., e_{2^t - 1}`.
- **Standing positivity assumption `1 ≤ l` and index bounds**: Section 2's standing condition
  that $l$ is a nonzero natural number (`main.tex`, line 233) is made explicit where required
  (`lNum_pos`, `lNum_strictMono_of_two_le`, `cdNorm_lElem_negOneSnocParam_ne_zero`,
  `dvd_lNum_iff_of_isLeast`, etc.). In Proposition 2.2(2) (`main.tex`, line 264), `lNum_add` carries
  the explicit natural-number guard `1 ≤ m` (preventing truncated `0 - 1 = 0`), while `lNum_add_one`
  gives the unrestricted shifted version.
- **Generalized index ranges in Proposition 2.3 and Theorem 3.2(2)–(3)**: `lNum_add_two_pow`
  holds from `k ≥ 2` (specializing to `k ≥ 3` in `lNum_add_two_pow_of_three_le`), and
  `exists_isTwoSidedInverse_lElem_zmod_of_even` holds for all `n : ℕ` without requiring `n ≥ d`.
  In Theorem 3.2(3), the formal proof establishes `P_n ≠ 0` and `P_n ≠ 1` explicitly from
  coprimality of consecutive $l$-numbers (`lElem_ne_zero`, `lElem_ne_one`) before deducing
  $\mathbf{n}(P_n) = \mathbf{n}(P_n - 1) = 0$, and works directly with `-1 ≠ 0` in `ZMod q`
  (covering `q = 2` alongside odd primes).

## Source & Attribution

- **Title**: *Some remarks regarding l elements defined in algebras obtained by the Cayley-Dickson process*
- **Authors / Creators**: Cristina Flaut and Diana Savin
- **Source Preprint**: `arXiv:1807.05601v1` (2018-07-15) — https://arxiv.org/abs/1807.05601 (DOI: `10.1016/j.chaos.2018.11.002`)
- **Copyright**: Copyright © 2018 Cristina Flaut and Diana Savin (retained under the Creative Commons license below)
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work and this formalization are provided without warranties (see Section 5, Disclaimer of Warranties and Limitation of Liability, in https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modification / Adaptation Notice**: This Lean 4 formalization (the modules in `Papers/arxiv_1807_05601/` and `README.md`) is an AI-generated adaptation translating and formalizing the mathematical definitions, statements, and proofs of the source preprint into Lean 4.
- **Non-Endorsement**: No endorsement of this adapted formalization by the original authors or their institutions is implied.

## Scope

The formalization covers Sections 1–4 of `arXiv:1807.05601v1`, including:

- Cayley–Dickson doubling, scalar involutions, quadraticity, flexibility, power-associativity, the
  associative/alternative/composition algebraic ladder across dimension $2^t$, real octonion and
  quaternion division algebras vs. sedenion zero divisors, finite-field quaternion splitting, and
  the rational prime quaternion splitting characterization.
- The $(l, 1, 0, 1)$-recurrence of $l$-numbers `Papers.arxiv_1807_05601.lNum`, its Binet formula,
  divisibility and addition identities, power-of-two sum relations, and companion doubling factors
  `Papers.arxiv_1807_05601.lSeqFactor` and `Papers.arxiv_1807_05601.lSeqProd`.
- $l$-elements `Papers.arxiv_1807_05601.lElem`, explicit norm evaluations, ordered-field
  invertibility (`Proposition 3.1`), rank-of-apparition divisibility and `ZMod q` invertibility
  and non-idempotence (`Theorem 3.2`), and all worked examples (`Examples 4.1–4.9`).
- Compiling Lean counterexamples and sharp amended theorems for the two statement discrepancies in
  `Proposition 3.1(2)` (finite fields $\mathbb{Z}_q$) and `Example 4.1` (prime $q = 2$); see
  `## Formalization Notes`.

## Module Overview

### Paper Modules (`Papers.arxiv_1807_05601`)

| Module | Scope |
|:--- |:--- |
| `Papers/arxiv_1807_05601/LNumbers.lean` | Section 2: `lNum`, `lSeqFactor`, bridges (`lucasU`, `horadam`, `lucasSeqInt`, `Nat.fib`, `Int.kPellStdSeq`), Remark 2.1, Propositions 2.2–2.3, Remark 2.4 |
| `Papers/arxiv_1807_05601/LElements.lean` | Sections 1 & 3: basis/norm identities, `lSeqProd`, `IsNontrivialIdempotent`, `lElem`, Proposition 3.1 + `ZMod` counterexamples, Theorem 3.2 |
| `Papers/arxiv_1807_05601/Examples.lean` | Section 4: $l$-element sequence injectivity, Examples 4.1–4.9 (`ℍ[ℚ, -1, q]`, real octonions/sedenions, `ℍ[ZMod q, -1, -1]`, Pell mod `3, 5, 7`) |

### Supporting Reusable Infrastructure (`PaperLib`)

- `PaperLib/Algebra/CayleyDickson/{Basic,Tower,Basis,Ladder}.lean`: scalar involutions,
  parameterized Cayley–Dickson doubling `Double R A γ`, iterated towers
  `TauCeti.CayleyDickson.Tower R t γ`, canonical basis multiplication, division characterizations,
  alternative/composition/sedenion ladder, finite-field splitting, and rational prime splitting.
- `PaperLib/Algebra/LinearRecurrence/Horadam.lean`: general Horadam sequences and real Binet
  representations.
- `PaperLib/Data/Int/KPell.lean`: $k$-Pell sequences (`Int.kPellStdSeq`).
- `PaperLib/NumberTheory/LehmerSequence/LucasBridge.lean`: Lucas/Lehmer rank of apparition and
  divisibility characterization (`IsLucasPair.dvd_lucasSeqInt_iff`).
- `PaperLib/Algebra/NonAssociative/Division.lean`: unital nonassociative two-sided inverses and
  division ring interfaces (`NonAssocRing.IsTwoSidedInverse`, `NonAssocRing.IsDivisionRing`).

## Source Correspondence

From `main.tex` (`arXiv:1807.05601v1`):

| Source Item (`main.tex` lines) | Lean Declarations | Module |
|:--- |:--- |:--- |
| Sec. 1: Scalar involutions & doubling `(1.1)`–`(1.2)` (98–160) | `StructurableAlgebra.IsScalarInvolution`, `TauCeti.CayleyDickson.Double`, `TauCeti.CayleyDickson.Tower` | `PaperLib.Algebra.CayleyDickson.{Basic,Tower}` |
| Sec. 1: Basis laws `(1.3)`–`(1.4)` & invertibility (161–174) | `Papers.arxiv_1807_05601.basis_sq_eq_smul_one_ne_zero`, `Papers.arxiv_1807_05601.basis_mul_anticomm_unique`, `TauCeti.CayleyDickson.Tower.exists_isTwoSidedInverse_of_cdNorm_ne_zero` | `LElements`, `PaperLib.Algebra.CayleyDickson.Tower` |
| Sec. 1: Norm `(1.5)`, division/split/ladder properties (176–221) | `Papers.arxiv_1807_05601.cdNorm_two_eq`, `twoEquivQuaternion`, `isDivisionRing_iff_noZeroDivisors`, `cdNorm_mul_of_le_three`, `exists_cdNorm_mul_ne_of_four_le`, `isDivisionRing_real_of_le_three`, `nonempty_algEquiv_matrix_of_finiteField`, `not_isDivisionRing_of_finiteField_of_two_le` | `LElements`, `PaperLib.Algebra.CayleyDickson.{Basis,Ladder}` |
| Sec. 2: $l$-numbers `(2.1)`, Fibonacci/Pell cases (232–241) | `Papers.arxiv_1807_05601.lNum`, `Papers.arxiv_1807_05601.lNum_one_eq_fib`, `Papers.arxiv_1807_05601.lNum_two_eq_kPell` | `LNumbers` |
| Sec. 2: Remark 2.1 (243–257) | `Papers.arxiv_1807_05601.lNum_sq_add_lNum_succ_sq`, `Papers.arxiv_1807_05601.lNum_binet` | `LNumbers` |
| Sec. 2: Proposition 2.2 (259–284) | `Papers.arxiv_1807_05601.lNum_dvd_of_dvd`, `Papers.arxiv_1807_05601.lNum_add`, `Papers.arxiv_1807_05601.lNum_add_one` | `LNumbers` |
| Sec. 2: Proposition 2.3, `(2.2)`–`(2.4)` (287–349) | `Papers.arxiv_1807_05601.lNum_add_four`, `Papers.arxiv_1807_05601.lNum_add_eight`, `Papers.arxiv_1807_05601.lNum_add_two_pow`, `Papers.arxiv_1807_05601.lNum_add_two_pow_of_three_le` | `LNumbers` |
| Sec. 2: Remark 2.4, `(2.5)` (350–357) | `Papers.arxiv_1807_05601.lSeqFactor`, `Papers.arxiv_1807_05601.lSeqFactor_two`, `Papers.arxiv_1807_05601.lSeqFactor_succ`, `Papers.arxiv_1807_05601.lSeqFactor_pos` | `LNumbers` |
| Sec. 3: $S_t$, $l$-elements `(3.1)`, idempotents (367–379, 462–463) | `Papers.arxiv_1807_05601.lSeqProd`, `Papers.arxiv_1807_05601.lElem`, `Papers.arxiv_1807_05601.IsNontrivialIdempotent` | `LElements` |
| Sec. 3: Proposition 3.1, `(3.2)`–`(3.3)` (381–460) | `Papers.arxiv_1807_05601.cdNorm_lElem_negOneSnocParam`, `Papers.arxiv_1807_05601.exists_isTwoSidedInverse_lElem_negOneSnocParam`, `Papers.arxiv_1807_05601.cdNorm_lElem_neg_one`, `Papers.arxiv_1807_05601.not_exists_isTwoSidedInverse_lElem_zmod_{three,five_zero}` | `LElements` |
| Sec. 3: Theorem 3.2 (465–542) | `Papers.arxiv_1807_05601.dvd_lNum_iff_of_isLeast`, `Papers.arxiv_1807_05601.exists_isTwoSidedInverse_lElem_zmod_of_even`, `Papers.arxiv_1807_05601.lElem_mul_self_ne_lElem_zmod_of_odd_dvd`, `Papers.arxiv_1807_05601.not_isNontrivialIdempotent_lElem_zmod_of_odd_dvd` | `LElements` |
| Sec. 4: Example 4.1 (554–573) | `Papers.arxiv_1807_05601.lElem_injective_of_two_le`, `Papers.arxiv_1807_05601.quaternion_rat_neg_one_two_split_counterexample`, `Papers.arxiv_1807_05601.cdNorm_lElem_rat_neg_one_snoc`, `Papers.arxiv_1807_05601.lElem_rat_neg_one_invertible`, `Papers.arxiv_1807_05601.rat_neg_one_prime_split_and_lElem_invertible` | `Examples` |
| Sec. 4: Example 4.2 (575–601) | `Papers.arxiv_1807_05601.real_octonion_division_and_sedenion_zeroDivisor`, `Papers.arxiv_1807_05601.real_sedenion_lElem_one_norm_and_invertible`, `Papers.arxiv_1807_05601.zmod_quaternion_split_and_zeroDivisor_iff` | `Examples` |
| Sec. 4: Examples 4.3–4.4 (603–615) | `Papers.arxiv_1807_05601.cdNorm_lElem_zmod_two`, `Papers.arxiv_1807_05601.pell_quaternion_zmod_three_zeroDivisor` | `Examples` |
| Sec. 4: Examples 4.5–4.7 (617–628) | `Papers.arxiv_1807_05601.isLeast_pos_five_dvd_lNum_two`, `Papers.arxiv_1807_05601.five_dvd_lNum_two_iff`, `Papers.arxiv_1807_05601.pell_quaternion_zmod_five_zeroDivisor_iff`, `Papers.arxiv_1807_05601.pell_quaternion_zmod_five_not_idempotent` | `Examples` |
| Sec. 4: Examples 4.8–4.9 (630–639) | `Papers.arxiv_1807_05601.isLeast_pos_seven_dvd_lNum_two`, `Papers.arxiv_1807_05601.seven_dvd_lNum_two_iff`, `Papers.arxiv_1807_05601.pell_quaternion_zmod_seven_no_zeroDivisor_and_invertible` | `Examples` |

## Building

Build the paper package with:

```bash
lake build
```
