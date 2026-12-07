# Primitive Abundant and Weird Numbers with Many Prime Factors (`arXiv:1802.07178v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies found while formalizing the compiled source (`main.tex`, `arXiv:1802.07178v2`). Each entry states the exact source location, gives a compiling Lean counterexample on genuine natural numbers satisfying the source's stated hypotheses, and points to the amended theorem in `Papers.arxiv_1802_07178`.

### 1. Proposition 2.7(3) (`main.tex`, line 287): limit at $p = 2$

- **Source text (`main.tex`, line 287)**:
  > "for any prime $p$, $c(p^e)$ is increasing in $e$ and $\lim_{e \to +\infty} c(p^e) = \frac{p}{p-2}$"
- **Note**: The limit statement omits the hypothesis $p > 2$ (odd prime). At $p = 2$, $2$ is prime, the denominator $p - 2$ vanishes, and $c(2^e) = \sigma_1(2^e) / (2^{e+1} - \sigma_1(2^e)) = 2^{e+1} - 1 \to +\infty$ as $e \to \infty$.
- **Lean counterexample (`Papers/arxiv_1802_07178/Basic.lean`)**:
  - `center_two_pow`: $c(2^e) = 2^{e+1} - 1$.
  - `tendsto_center_two_pow_atTop`: $\lim_{e \to \infty} c(2^e) = +\infty$.
  - `not_tendsto_center_two_pow_div_sub_two`: $\neg \mathrm{Tendsto}\ (e \mapsto c(2^e))\ \mathrm{atTop}\ (\mathcal{N}\ ((2 : \mathbb{R}) / (2 - 2)))$.
- **Amended statement (`Papers/arxiv_1802_07178/Basic.lean`)**:
  - `strictMono_center_prime_pow`: holds for every prime $p$ (including $p = 2$).
  - `tendsto_center_prime_pow`: assumes `hp : p.Prime` and `hp2 : 2 < p`, proving $\lim_{e \to \infty} c(p^e) = p / (p - 2)$.

### 2. Example after Proposition 2.4 (`main.tex`, line 253): $110$ and $1430$

- **Source text (`main.tex`, line 253)**:
  > "$2 \cdot 7 \cdot 11 \cdot 13$ is primitive abundant but $2 \cdot 5 \cdot 11 \cdot 13$ is not, since $2 \cdot 5 \cdot 11$ is already abundant."
- **Note**: $2 \cdot 5 \cdot 11 = 110$ is deficient rather than abundant ($\sigma_1(110) = 3 \cdot 6 \cdot 12 = 216 < 220 = 2 \cdot 110$), and every prime quotient of $2 \cdot 5 \cdot 11 \cdot 13 = 1430$ is deficient ($\sigma_1(2 \cdot 5 \cdot 13) = 252 < 260$, $\sigma_1(2 \cdot 11 \cdot 13) = 504 < 572$, $\sigma_1(5 \cdot 11 \cdot 13) = 1008 < 1430$) while $\sigma_1(1430) = 3024 > 2860 = 2 \cdot 1430$, so $1430$ is in fact primitive abundant.
- **Lean counterexample & repaired witness (`Papers/arxiv_1802_07178/Structure.lean`)**:
  - `erratum_110_deficient_and_1430_primitiveAbundant`: proves `(110 : ℕ).Deficient ∧ PrimitiveAbundant 1430`.
  - `primitiveAbundant_two_seven_eleven_thirteen`: confirms `PrimitiveAbundant (2 * 7 * 11 * 13)` holds as stated.

### 3. Remark 2.10 (`main.tex`, line 351): $8 \cdot 7 = 56$

- **Source text (`main.tex`, line 351)**:
  > "Consider $m=8$ and $p=7$. Although $7 < \sigma(8) - 1$, it turns out that $8 \cdot 7$ is primitive abundant."
- **Note**: Under the paper's definition of a primitive abundant number (`main.tex`, line 212: abundant and every proper divisor is deficient), $8 \cdot 7 = 56$ is not primitive abundant because its proper divisor $28 = 4 \cdot 7$ is perfect ($\sigma_1(28) = 56$), hence not deficient.
- **Lean counterexample & repaired witness (`Papers/arxiv_1802_07178/Structure.lean`)**:
  - `not_primitiveAbundant_fifty_six`: proves `¬ PrimitiveAbundant (8 * 7)`.
  - `primitiveAbundant_eighty_eight`: proves `PrimitiveAbundant (8 * 11)`, giving a valid witness for Remark 2.10 with $p = 11 < \sigma_1(8) - 1 = 14$.

### 4. Remark 3.4 (`main.tex`, line 560): reversed inequality for $c(m \cdot p)$

- **Source text (`main.tex`, line 560)**:
  > "We have $[c(m\cdot 19)]=17$, hence for primes $p\ge 19$ we get $c(m\cdot p)\ge c(m\cdot 19)>17$ by (4) in Proposition 2.7, and we have no primes $q>p$ making $mpq$ abundant."
- **Note**: Here $m = 3^8 \cdot 5$ has $8 < c(m) < 9$, so Proposition 2.7(4) implies that $p \mapsto c(m \cdot p)$ is strictly **decreasing** for primes $p > c(m)$. Thus for primes $p \ge 19$ one has $c(m \cdot p) \le c(m \cdot 19) < 18$ rather than $c(m \cdot p) \ge c(m \cdot 19) > 17$. (In fact $c(m \cdot 23) < 17 < c(m \cdot 19) < 18$, which is why no prime $q > p \ge 19$ can satisfy $q < c(m \cdot p)$.)
- **Lean counterexample & amended statement (`Papers/arxiv_1802_07178/EnumerateCompleteness.lean`)**:
  - `erratum_center_3_pow_8_mul_5_mul_primes`: proves `center (3 ^ 8 * 5 * 23) < 17 ∧ (17 : ℚ) < center (3 ^ 8 * 5 * 19) ∧ center (3 ^ 8 * 5 * 19) < 18`.
  - `not_primitiveAbundant_3_pow_8_mul_5_mul_primes`: proves the full conclusion of Remark 3.4 (no primes $5 \le p \le q$ make $3^8 \cdot 5 \cdot p \cdot q$ primitive abundant), using the corrected decreasing bound `center (3 ^ 8 * 5 * p) < 18` from `center_mul_lt_of_lt`.

## Source & Attribution

- **Title**: *Primitive abundant and weird numbers with many prime factors*
- **Author(s)**: Gianluca Amato, Maximilian F. Hasler, Giuseppe Melfi, Maurizio Parton
- **Copyright**: Copyright © 2018 Gianluca Amato, Maximilian F. Hasler, Giuseppe Melfi, Maurizio Parton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1802.07178 (`arXiv:1802.07178v2`, updated 2018-02-27); DOI: https://doi.org/10.1016/j.jnt.2019.02.027; Journal of Number Theory, vol. 201 (2019) pp. 436-459
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical theory, structure theorems, enumeration algorithms, and non-squarefree weirdness bounds of Gianluca Amato, Maximilian F. Hasler, Giuseppe Melfi, and Maurizio Parton (*Primitive abundant and weird numbers with many prime factors*, `arXiv:1802.07178v2`, `main.tex`) inside `namespace Papers.arxiv_1802_07178`.

All declarations in `Papers.arxiv_1802_07178` and its supporting `PaperLib` modules (`PaperLib.NumberTheory.ExplicitPrimeBounds.Nagura` and `PaperLib.NumberTheory.ArithmeticFunction.PrimitiveWeird`) compile under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and pure kernel-checked proofs.

### Verified Results and Computational Scope

- **Sections 2–3 (Structure and enumeration of PANs)**: All definitions, propositions, theorems, and corollaries of Sections 2 and 3 are proved unconditionally under standard Lean axioms, including Nagura's prime-interval theorem ($p \in (x, \frac{3}{2}x)$ for $x \ge 8$), Dickson-style finiteness at fixed $\Omega(n)$, completeness of both the squarefree and general early-stopping conditions, and soundness/completeness of the computable algorithms `sfpanList` (Algorithm 1) and `pndnList` (Algorithm 2). Small table counts ($\omega \le 3$ in Table 1 and $\Omega \le 3$ in Table 2) are proved directly; larger SageMath/`primecount` enumeration counts ($\omega \ge 4$ in Table 1 and $\Omega \ge 4$ in Table 2) are outside the scope of kernel verification.
- **Section 4.1 (PWNs, index sequences, and explicit witnesses)**: Characterization of PWNs as weird PANs, the abundance subset-sum criterion, and index sequences (Definition 4.4) with left-inverse and specification theorems are proved. Representative entries from Table 3 (including the 6-prime witness `w_ex6` with certified index sequence `[1^2, 2, 1, 1, 1, -2]` and 7-prime `w_t4_7`), **all five** $\Omega = 7$ odd-square PWNs in Table 5 (`w_t5_1`–`w_t5_5`), and the explicit 2-square odd PWN `w_two_sq` ($\Omega = 12$, $\omega = 9$, 60-digit prime factor `p₉` verified via a kernel-checked $(N+1)$ Lucas/Pell certificate) from Section 4.2 / Table 6 are certified. Huge multi-thousand-digit index-sequence entries in Table 4 (up to $\omega = 16$, 14,712 digits) and entries in Tables 5–6 written only with $P_i$-digit placeholders (including the $\Omega = 15$ 3-square witness used for $\Omega_3 \le 15$) do not have their decimal prime factors listed in `main.tex` and are left outside kernel verification.
- **Section 4.2 & Section 5 (Theorem 4.7 and $\Omega_n$ bounds)**: All three assertions of Theorem 4.7 are proved unconditionally via verified branch-and-bound and interval-DP certificates, establishing $\Omega_1 = 7$, $8 \le \Omega_2 \le 12$, $8 \le \Omega_n$ for all $n \ge 2$, and $8 \le \Omega(w)$ for any PWN $w$ with an odd prime factor of multiplicity $\ge 3$. All six open questions of Section 5 (Open Questions 5.1–5.6, including the Benkoski–Erdős Conjecture 1.1 `Nat.InfinitelyManyPrimitiveWeirdConjecture`, Erdős's bounded-abundancy problem `Nat.WeirdAbundancyBoundedConjecture`, odd weird nonexistence `Nat.WeirdNumbersEvenConjecture`, and the OEIS A002975 criterion) are formalized cleanly.
- **Formalization notes and pseudocode notes**: Four factual mathematical discrepancies in `main.tex` are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`. In addition, Algorithm 2 in `main.tex` has typographical slips (`j = 1` for `k = 1`, `e^r` for `e_r`, and an implicit $m > 1$ guard before accessing $\bar p_r$); `pndnList` formalizes the corrected recursion cleanly.

## Module Mapping

| Module | Source Section(s) | Main Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_1802_07178.Basic` | Sec. 2.0–2.1 | `abundance`, `deficiency`, `NonDeficient`, `PrimitiveAbundant`, `center`, Equation (1) & submultiplicativity of $\sigma_\ell$, Proposition 2.1, Corollaries 2.2–2.3, Propositions 2.4–2.5, Definition 2.6, Proposition 2.7(1)–(4), $p = 2$ formalization-note counterexample |
| `Papers.arxiv_1802_07178.Structure` | Sec. 2.1–2.2 | Equations (2)–(3) (`center_div_prime_eq`, `center_div_prime_eq_int_form`), Theorem 2.8, Corollary 2.9, Remark 2.10, Corollary 2.11, Proposition 2.12, Example 2.13, Theorem 2.14, Section 2 examples and formalization-note witnesses |
| `Papers.arxiv_1802_07178.Enumerate` | Sec. 3 (Intro, 3.2) | Lemma 3.1, Theorem 3.2 (fixed-$\Omega$ finiteness), uniqueness of squarefree perfect `6`, Theorem 3.3 (deficient sequence completion via `Nagura`), Remark 3.4 abundance identity, Corollary 3.5 |
| `Papers.arxiv_1802_07178.EnumerateCompleteness` | Sec. 3.2–3.3 | Remark 3.4 ($3^8 \cdot 5 \cdot p \cdot q$ obstruction and $c(m \cdot p)$ formalization-note witness), Theorem 3.6, Theorem 3.7, $3^6 \cdot 5 \cdot 11 \cdot p$ obstruction |
| `Papers.arxiv_1802_07178.EnumerateSfpan` | Sec. 3.1–3.2 | `enumPrimeBound`, Algorithm 1 (`sfpanList`), early-stopping soundness, full soundness and completeness (`mem_sfpanList_iff`), Table 1 checks ($\omega \le 3$) |
| `Papers.arxiv_1802_07178.EnumerateAlgorithms` | Sec. 3.3 | Algorithm 2 (`pndnList`), early-stopping soundness, combined soundness and completeness (`pndnList_spec`), Table 2 checks ($\Omega \le 3$) |
| `Papers.arxiv_1802_07178.WeirdWitnesses` | Sec. 4.1–4.2 | Pure kernel-checked Lucas/Pratt and $(N + 1)$ Pell/Lucas primality certificates, `checkPrimitiveAbundant`, `checkWeirdSplit`, Tables 3, 5, and 6 witnesses (`w_ex6`, `w_t4_7`, `w_t5_1`–`w_t5_5`, `w_two_sq`) |
| `Papers.arxiv_1802_07178.OddSquareCert` | Sec. 4.2, Sec. 5 | Verified interval-DP, gap-inversion, and branch-and-bound decision procedures supporting Theorem 4.7 |
| `Papers.arxiv_1802_07178.OddSquarePatterns` | Sec. 1, Sec. 4.2, Sec. 5 | Full proof of Theorem 4.7 ($\Omega < 7$ and $\Omega = 7$ exclusions), $\Omega_1 = 7$, $8 \le \Omega_2$, $8 \le \Omega_n$ ($n \ge 2$), $8 \le \Omega$ for odd cubes |
| `Papers.arxiv_1802_07178.Weird` | Sec. 1, Sec. 4.1, Sec. 5 | Conjecture 1.1 (Benkoski–Erdős), Propositions 4.1–4.2, Definition 4.4 (`IndexSeq`) and `w_ex6` index verification, unified $\Omega_1/\Omega_2/\Omega_n$ bounds, Section 5 Open Questions 5.1–5.6 |

### Supporting Upstream Modules

- `PaperLib.NumberTheory.ExplicitPrimeBounds.Nagura`: Unconditional proof of $\exists p \text{ prime},\ x < p < \frac{3}{2} x$ for real $x \ge 8$ (`Nat.exists_prime_lt_and_lt_three_halves_mul`), rational/natural corollaries, and $x = 7$ sharpness.
- `PaperLib.NumberTheory.ArithmeticFunction.PrimitiveWeird`: `Nat.PrimitiveWeird`, excess subset-sum and primitivity characterizations, large-prime preservation (`Nat.Weird.mul_prime_of_sigma_lt`), and canonical open-conjecture predicates `Nat.InfinitelyManyPrimitiveWeirdConjecture` and `Nat.WeirdAbundancyBoundedConjecture`.
