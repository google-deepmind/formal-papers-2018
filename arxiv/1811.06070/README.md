# Formalization of *Effective Primality Test for $p2^n+1$, $p$ prime, $n>1$*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Missing $p \neq 3$ Restriction in Theorem 1 and Proth-Regime Remark 1

- **Source location**: `main.tex` (`arXiv:1811.06070`, submitted 2018-11-14), Theorem 1 (lines 76–81), its necessity proof (line 82), and Remark 1 (line 103, Proth regime $p < 2^n$).
- **Note**: Theorem 1 is stated for all primes $p$ and integers $n > 1$ with $R = p 2^n + 1$:
  $$3^{(R - 1) / 2} \equiv -1 \pmod{R} \iff R \text{ is prime or } R \mid GF(3, n - 1) \text{ and } R \text{ is primover},$$
  and Remark 1 (line 103) similarly asserts that when Proth's size condition $p < 2^n$ holds, $R$ is prime if and only if $3^{(R - 1) / 2} \equiv -1 \pmod{R}$. At the beginning of the necessity proof (line 82), the text remarks that when $p = 3$ Proth's theorem applies and the equivalence remains satisfied, and then treats $k = p \equiv \pm 1 \pmod{3}$. However, when $p = 3$ and $n > 1$, we have $R = 3 \cdot 2^n + 1 \equiv 1 \pmod{3}$ and $R \equiv 1 \pmod{4}$, so quadratic reciprocity gives
  $$\left(\frac{3}{R}\right) = (-1)^{\frac{3 - 1}{2}\frac{R - 1}{2}}\left(\frac{R}{3}\right) = (+1)\left(\frac{1}{3}\right) = +1.$$
  By Euler's criterion, whenever $R = 3 \cdot 2^n + 1$ ($n > 1$) is prime, $3^{(R - 1) / 2} \equiv +1 \not\equiv -1 \pmod{R}$ (base $3$ is a quadratic residue rather than a nonresidue, so Proth's nonresidue hypothesis $\left(\frac{3}{R}\right) = -1$ does not hold).
- **Counterexample (`Papers.arxiv_1811_06070.counterexample_theorem_one_p_eq_three`)**: Take $p = 3$ and $n = 2$, so $p < 2^n$ ($3 < 4$) and $R = 3 \cdot 2^2 + 1 = 13$. Here $p = 3$ is prime, $n = 2 > 1$, and $R = 13$ is prime (so the right-hand sides of Theorem 1 and Remark 1 hold), while $13 \nmid GF(3, 1) = 10$ and
  $$3^{(13 - 1) / 2} = 3^6 = 729 \equiv 1 \not\equiv -1 \pmod{13}.$$
- **Amended statements (`Papers.arxiv_1811_06070.theorem_one`, `Papers.arxiv_1811_06070.remark_one_proth`)**: Adding the hypothesis $p \neq 3$ (which the Corollary on line 128 already imposes via $p > 3$) makes both biconditionals hold for all primes $p \neq 3$ and all $n > 1$ (whereas the large-prime clause `remark_one_large_prime` and one-way certificate `remark_two_not_fermat_factor` require no extra restriction).

## Source & Attribution

- **Title**: *Effective Primality Test for $p2^n+1$, $p$ prime, $n>1$*
- **Author(s)**: Tejas R. Rao
- **Copyright**: Copyright © 2018 Tejas R. Rao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1811.06070 (`arXiv:1811.06070v1`); arXiv math.NT (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the compiled mathematical results (Theorem 1, Remarks 1 and 2, Theorem 2, and the concluding Corollary) of Tejas R. Rao's preprint `arXiv:1811.06070` (`main.tex`, lines 1–160) in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Theorem 1 (`Papers.arxiv_1811_06070.theorem_one`)**: For every prime $p \neq 3$ and integer $n > 1$, setting $R = p 2^n + 1$ and $GF(3, z) = 3^{2^z} + 1$,
  $$3^{(R - 1) / 2} \equiv -1 \pmod{R} \iff R \text{ is prime or } (R \mid GF(3, n - 1) \text{ and } R \text{ is primover to base } 3).$$
  The hypothesis $p \neq 3$ repairs the boundary case $p = 3$ noted in `## Formalization Notes` (for $p = 3, n = 2$, $R = 13$ is prime while $3^6 \equiv 1 \not\equiv -1 \pmod{13}$, formalized in `counterexample_theorem_one_p_eq_three`).
- **Remarks 1 & 2 (`remark_one_proth`, `remark_one_large_prime`, `remark_two_not_fermat_factor`)**: For $n > 1$, the base-$3$ congruence $3^{(R - 1) / 2} \equiv -1 \pmod{R}$ is equivalent to $R$ being prime when $p \neq 3$ is prime and $p < 2^n$ (Proth's regime, repaired at $p = 3$; see `## Formalization Notes`) or when $p$ is any prime with $p > \lfloor GF(3, n) / 2 \rfloor$; moreover, for every prime $p$ and $n > 1$, passing $3^{(R - 1) / 2} \equiv -1 \pmod{R}$ with $R \nmid GF(3, n - 1)$ certifies that $R$ is prime.
- **Theorem 2 (`Papers.arxiv_1811_06070.theorem_two`)**: Every odd divisor $f$ of $GF(3, n) = 3^{2^n} + 1$ has either the form $f = k 2^{n + 1} + 1$ with $k$ odd and $3 \nmid k$, or the form $f = 3 m 2^{n + 2} + 1$ for some $m \in \mathbb{N}$.
- **Corollary (`Papers.arxiv_1811_06070.corollary_composite_factor_form`, `corollary_composite_factors`)**: Every factor $f$ of a composite solution $R = p 2^n + 1$ ($p$ prime, $p > 3$, $n > 2$, $3^{(R - 1) / 2} \equiv -1 \pmod{R}$) has the form $f = k 2^n + 1$ ($k \in \mathbb{N}$), and every nontrivial factor $f > 1$ is primover to base $3$ with multiplicative order $\mathrm{ord}_f(3) = 2^n$.

## Module Map

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Standing notation ($R = p 2^n + 1$, $GF(3, z)$) | `Papers/arxiv_1811_06070/PrimalityTest.lean` | `prothPrimeCand`, `Nat.genFermatNumber` |
| Theorem 1 & $p = 3$ boundary witness | `Papers/arxiv_1811_06070/PrimalityTest.lean` | `jacobiSym_three_prothPrimeCand`, `theorem_one`, `counterexample_theorem_one_p_eq_three` |
| Remarks 1 & 2 | `Papers/arxiv_1811_06070/PrimalityTest.lean` | `remark_one_proth`, `remark_one_large_prime`, `remark_two_not_fermat_factor` |
| Theorem 2 | `Papers/arxiv_1811_06070/FactorForm.lean` | `theorem_two`, `witness_gf_three_one_factor_5`, `witness_gf_three_three_factor_193` |
| Corollary | `Papers/arxiv_1811_06070/FactorForm.lean` | `corollary_composite_factor_form`, `corollary_composite_factors` |
| Umbrella export | `Papers/arxiv_1811_06070.lean` | Re-exports `PrimalityTest` and `FactorForm` |

## Shared Reusable Modules

- `PaperLib.NumberTheory.CompositeSequence.Overpseudoprime`: Euler–Jacobi probable primes/pseudoprimes, primover numbers (`Nat.IsPrimover`), overpseudoprimes (`Nat.Overpseudoprime`), and the inclusion theorem showing every odd primover number is an Euler–Jacobi probable prime.
- `PaperLib.NumberTheory.CompositeSequence.GeneralizedFermat`: generalized Fermat numbers $F_n(a) = a^{2^n} + 1$ (`Nat.genFermatNumber`), multiplicative order and primover properties of odd divisors of $F_n(a)$, and Proth's primality theorem (`Nat.proth_primality`, `Nat.proth_primality_iff`).
