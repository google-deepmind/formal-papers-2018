# Formalization of *Relaxing the Size Constraints on Proth's Criterion* (`arXiv:1812.11965v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record verified statement discrepancies between `main.tex` of `arXiv:1812.11965v1`
and the Lean 4 formalization.

### 1. Theorem 1 (`main.tex`, lines 79–87): Omitted Parity Hypothesis (`m` even)

#### Source Statement
Theorem 1 (`main.tex`, lines 79–87) states:
> For $N = m p^z + 1$, if $2 p^z + 1 > \sqrt{N}$, $a^{N-1} \equiv 1 \pmod{N}$, and
> $a^{m p^{z-1}} \not\equiv 1 \pmod{N}$, then $N$ is prime.

The proof (lines 88–92) deduces $n_i \ge 2 p^z + 1$ from $n_i \equiv 1 \pmod{p^z}$ for a prime
factor $n_i \mid N$, and then concludes $N / n_i = 1$ from $N / n_i \equiv 1 \pmod{p^z}$ and
$N / n_i < 2 p^z + 1$.

#### Note
In addition to the standing assumptions from lines 70–75 ($p$ prime, $m, z \ge 1$), the proof
requires $m$ to be even (equivalently, when $p$ is odd, $N$ odd):

1. When $m$ is odd and $p$ is odd, $N = m p^z + 1$ is even, so $N / n_i = p^z + 1 < 2 p^z + 1$
   satisfies $N / n_i \equiv 1 \pmod{p^z}$ without equaling $1$.
2. When $m$ is odd and $p = 2$, $N$ is odd, yet $n_i = 2^z + 1$ (a Fermat prime) or
   $N / n_i = 2^z + 1$ satisfies $\equiv 1 \pmod{2^z}$ while falling strictly below $2 \cdot 2^z + 1$.
3. By contrast, assuming `Even m` by itself suffices for **every** prime $p$, including $p = 2$:
   writing $m = 2t$ yields $N = t \cdot 2^{z+1} + 1$ and $m \cdot 2^{z-1} = t \cdot 2^z$, so
   $2^{z+1} \mid \mathrm{ord}_{n_i}(a) \mid n_i - 1$ and $2^{z+1} \mid N/n_i - 1$, giving
   $n_i \ge 2 \cdot 2^z + 1$ even when $p = 2$ (witnessed at $41 = 10 \cdot 2^2 + 1$, `witness_bls_even_p_two_41`).

#### Lean Counterexamples
Both failure modes when `Even m` is omitted are verified in
`Papers/arxiv_1812_11965/BrillhartLehmerSelfridge.lean`:

- `Papers.arxiv_1812_11965.theorem_1_counterexample_p_two`: $N = 15 = 7 \cdot 2^1 + 1$
  ($p = 2$ prime, $N$ odd, $m = 7$ odd, $z = 1$, $a = 4$), which is composite while satisfying
  $2 \cdot 2^1 + 1 = 5 > \sqrt{15}$, $4^{14} \equiv 1 \pmod{15}$, and
  $4^7 \equiv 4 \not\equiv 1 \pmod{15}$.
- `Papers.arxiv_1812_11965.theorem_1_counterexample_m_odd`: $N = 66 = 13 \cdot 5^1 + 1$
  ($p = 5$ odd prime, $m = 13$ odd, $z = 1$, $a = 25$), which is composite while satisfying
  $2 \cdot 5^1 + 1 = 11 > \sqrt{66}$, $25^{65} \equiv 1 \pmod{66}$, and
  $25^{13} \equiv 49 \not\equiv 1 \pmod{66}$.

#### Amended Statement
`Papers.arxiv_1812_11965.bls_prime_power_criterion` proves Theorem 1 under the sharp hypotheses
`hp : p.Prime`, `hm_pos : 0 < m`, `hm_even : Even m`, and `hz : 1 ≤ z` (and `bls_criterion`
similarly takes `hp`, `hm_pos`, `hm_even` for `z = 1`).

### 2. Introductory Summary of Proth's Criterion (`main.tex`, lines 66–70)

#### Source Statement
Lines 66–70 state:
> $N = k 2^n + 1$, where $k$ is odd and $2^n > k$ is prime if and only if
> $a^{\frac{N-1}{2}} \equiv 1 \pmod N$, for all $a$ where $\left(\frac{a}{N}\right) = -1$.

#### Discrepancies and Repairs
1. **Sign typo ($1$ vs $-1$)**: Line 68 writes $1 \pmod N$ instead of $-1 \pmod N$ (later lines
   96, 103, and 121 correctly write $-1 \pmod N$). At the prime $N = 3 = 1 \cdot 2^1 + 1$ with
   $a = 2$, $\left(\frac{2}{3}\right) = -1$ yet $2^1 \equiv 2 \not\equiv 1 \pmod{3}$
   (`Papers.arxiv_1812_11965.proth_intro_one_counterexample_three`).
2. **Universal quantification over $a$ at odd squares**: Quantifying "for all $a$ where
   $\left(\frac{a}{N}\right) = -1$" inside a biconditional becomes vacuously true when $N$ is an
   odd square of Proth form, such as $N = 9 = 1 \cdot 2^3 + 1$ (`k = 1 < 8 = 2^3`), because
   $\left(\frac{a}{9}\right) = \left(\frac{a}{3}\right)^2 \in \{0, 1\}$ for every integer $a$
   (`Papers.arxiv_1812_11965.proth_forall_vacuous_nine`).

`Papers.arxiv_1812_11965.proth_criterion_iff` states the standard existential criterion
(`∃ a : ℤ, jacobiSym a N = -1 ∧ (a : ZMod N) ^ ((N - 1) / 2) = -1`). Note also that in Theorem 3
(line 122), $\mathbb{N}$ denotes the positive integers $\mathbb{Z}_{>0}$ (`ℕ+`), consistent with
line 129 (`2^n u + 1` prime) and with the classical Proth regime (`not_exists_prothLowerRoot_of_sqrt_lt`)
where `prothLowerRoot k n = 0`.

## Source & Attribution

- **Title**: *Relaxing the size constraints on the criterion of Proth* (titled *Relaxing the size
  constraints on Proth's criterion* in `main.tex`)
- **Author(s)**: Tejas R. Rao
- **Copyright**: Copyright © 2018 Tejas R. Rao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1812.11965 (`arXiv:1812.11965v1`); arXiv math.NT (submitted
  2018-12-27)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization covers every theorem and corollary in `main.tex` of `arXiv:1812.11965v1`,
verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Brillhart–Lehmer–Selfridge prime-power test (Theorem 1)**: Formalized with the sharp parity
  hypothesis `Even m` (covering both odd primes and `p = 2`) in
  `Papers.arxiv_1812_11965.bls_prime_power_criterion`, alongside its `z = 1` specialization
  (`bls_criterion`), prime witnesses (`witness_bls_37`, `witness_bls_even_p_two_41`), and explicit
  Lean counterexamples (`theorem_1_counterexample_p_two` at `N = 15`,
  `theorem_1_counterexample_m_odd` at `N = 66`) showing why `Even m` cannot be omitted or weakened
  to `Odd N` or `Odd p` alone; see `## Formalization Notes`.
- **Cubic-bound Proth primality test (Theorems 2 and 3)**:
  - `proth_cubic_prime_or_semiprime` (Theorem 2): for `N = k * 2 ^ n + 1` with `k` odd and
    `2 ^ n > N ^ (1 / 3)`, `a ^ ((N - 1) / 2) ≡ -1 [MOD N]` implies `N` is prime or semiprime.
  - `proth_cubic_iff` (Theorem 3): when additionally `jacobiSym a N = -1`, `N` is prime if and
    only if `a ^ ((N - 1) / 2) ≡ -1 [MOD N]` and the lower quadratic root `prothLowerRoot k n` is
    not a positive integer (`ℕ+`).
  - `proth_cubic_semiprime_factors` (line 129): when the first congruence holds and
    `u : ℕ+` equals `prothLowerRoot k n`, `N` is semiprime with prime factors `2 ^ n * u + 1` and
    `2 ^ n * (k % 2 ^ n - u) + 1`.
  - `not_exists_prothLowerRoot_of_sqrt_lt` and `proth_criterion_iff`: specialization to the
    classical Proth regime `2 ^ n > N ^ (1 / 2)` (`k < 2 ^ n`), together with counterexamples
    (`proth_forall_vacuous_nine`, `proth_intro_one_counterexample_three`) to the introductory
    summary on lines 66–70; see `## Formalization Notes`.
  - Concrete witnesses in the strictly relaxed cubic regime (`N ^ (1 / 3) < 2 ^ n ≤ k`):
    `witness_proth_cubic_prime_73` (`N = 73 = 9 * 2 ^ 3 + 1`, prime) and
    `witness_proth_cubic_semiprime_1649` (`N = 1649 = 103 * 2 ^ 4 + 1 = 17 * 97`, semiprime).

## Module Mapping

| Source location (`main.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Lines 70–75, Theorem 1 (79–87) | `Papers/arxiv_1812_11965/BrillhartLehmerSelfridge.lean` | `bls_prime_power_criterion`, `bls_criterion`, `theorem_1_counterexample_p_two`, `theorem_1_counterexample_m_odd`, `witness_bls_37`, `witness_bls_even_p_two_41` |
| Lines 66–70, Theorem 2 (100–105), Theorem 3 (118–128), Line 129 | `Papers/arxiv_1812_11965/ProthCubic.lean` | `prothDiscriminant`, `prothLowerRoot`, `prothUpperRoot`, `proth_cubic_prime_or_semiprime`, `proth_cubic_iff`, `proth_cubic_semiprime_factors`, `not_exists_prothLowerRoot_of_sqrt_lt`, `proth_criterion_iff`, `witness_proth_cubic_prime_73`, `witness_proth_cubic_semiprime_1649`, `proth_forall_vacuous_nine`, `proth_intro_one_counterexample_three` |
