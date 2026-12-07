# Arithmetical Properties at the Level of Idempotence (`arXiv:1804.08103v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) of the preprint *Arithmetical properties at the level
of idempotence* by Fethi Bouzeffour and Wissem Jedidi (`arXiv:1804.08103v1`). No additional axioms,
megatheorems, or open-conjecture hypotheses are assumed.

## Formalization Notes

The notes below record mathematical statement and display discrepancies encountered while formalizing
Fethi Bouzeffour and Wissem Jedidi, *"Arithmetical properties at the level of idempotence"*,
`arXiv:1804.08103v1` (https://arxiv.org/abs/1804.08103). Each item cites the exact compiled location
in `arXiv:1804.08103v1`, gives a compiling Lean 4 counterexample on canonical carriers satisfying
the paper's standing assumptions, and points to the amended theorem proved in Lean with standard
axioms.

---

### 1. Divisor Coherence in Root-of-Unity Coprime Power Sums (`arXiv:1804.08103v1`, Section 1, eq. (1.3), lines 183–185)

- **Compiled source text**: Replacing the root of unity in Ramanujan's sum by an element $s \in \mathcal{A}$ satisfying $s^n = e$ makes the sum $\sum_{\gcd(k, n) = 1,\, 1 \le k \le n} s^k$ a multiplicative function.
- **Note**: When $s = s(n)$ varies with the level $n$ (anticipating the operator family $S(n)$ of Sections 3–4), requiring $s(n)^n = e$ independently at each positive integer $n$ is not sufficient for coprime multiplicativity without the cross-level power compatibility $s(n)^d = s(n / d)$ for divisors $d \mid n$. For example, in $\mathcal{A} = \mathbb{C}$, setting $s(2) = -1$ and $s(n) = 1$ for $n \ne 2$ satisfies $s(n)^n = 1$ for all $n \ge 1$, yet gives $\sum_{\gcd(k, 6) = 1} s(6)^k = 2 \ne (-1) \cdot 2 = (-2)$.
- **Counterexample**: `Papers.arxiv_1804_08103.ArithmeticFunction.exists_pow_self_eq_one_not_isWeaklyMultiplicative_coprimePowSum` (`Papers/arxiv_1804_08103/SpectralIdentities.lean`).
- **Amended statements**: `Papers.arxiv_1804_08103.ArithmeticFunction.isMultiplicative_coprimePowSum` (under $s(1) = 1$ and $s(n)^d = s(n / d)$ for $d \mid n$, over any semiring $A$), `Papers.arxiv_1804_08103.ArithmeticFunction.coprimePowSum_const_one` (constant $s = 1$), and `Papers.arxiv_1804_08103.ArithmeticFunction.operatorRamanujanSum_zero_eq_coprimePowSum` (`Papers/arxiv_1804_08103/SpectralIdentities.lean`).

---

### 2. Prime-Power Factorization in Non-Commutative Algebras (`arXiv:1804.08103v1`, Section 2.1, Proposition 2.2, lines 203–211)

- **Compiled source text**: For an arithmetical function $f : \mathbb{N} \to \mathcal{A}$ into an associative unital $\mathbb{C}$-algebra $\mathcal{A}$, $f$ is multiplicative if and only if $f(n) = f(p_1^{\alpha_1}) \cdots f(p_k^{\alpha_k})$ for every standard prime-power factorization $n = p_1^{\alpha_1} \cdots p_k^{\alpha_k}$.
- **Note**: Over a non-commutative unital $\mathbb{C}$-algebra such as $\mathcal{A} = M_2(\mathbb{C})$, the ordered prime-power product formula for all $n \ge 1$ (even with $f(1) = I_2$) does not imply $f(n m) = f(n) f(m)$ when $\gcd(n, m) = 1$ and the prime factors of $n$ and $m$ interleave in order (e.g. $n = 3, m = 2$), unless prime-power values for distinct primes commute. In addition, under Definition 2.1's unnormalized multiplicativity ($f(1)$ idempotent rather than $f(1) = e$), $f(1)$ need not equal the empty product $e$ and must act as a two-sided identity on all $f(p^a)$ ($a \ge 1$).
- **Counterexamples**: `Papers.arxiv_1804_08103.ArithmeticFunction.exists_eq_primePowProd_of_pos_not_isWeaklyMultiplicative_matrix` (on $M_2(\mathbb{C})$ with $f(1) = I_2$, failing at $3 \cdot 2 = 6$), `Papers.arxiv_1804_08103.ArithmeticFunction.zero_isWeaklyMultiplicative_and_apply_one_ne_primePowProd`, and `Papers.arxiv_1804_08103.ArithmeticFunction.exists_eq_primePowProd_of_two_le_not_isWeaklyMultiplicative` (`Papers/arxiv_1804_08103/Convolutions.lean`).
- **Amended statements**: `Papers.arxiv_1804_08103.ArithmeticFunction.isWeaklyMultiplicative_iff_eq_primePowProd` and `Papers.arxiv_1804_08103.ArithmeticFunction.isMultiplicative_iff_commute_prime_pow_and_eq_primePowProd` (`Papers/arxiv_1804_08103/Convolutions.lean`).

---

### 3. Commutativity of Convolutions from Prime-Power Commutativity (`arXiv:1804.08103v1`, Section 2.1, lines 222–223)

- **Compiled source text**: If $f(p^n)$ commutes with $g(q^m)$ for all integers $n, m$ and all primes $p, q$, then $f * g = g * f$, $f \mathbin{\square} g = g \mathbin{\square} f$, and $f \sqcup g = g \sqcup f$.
- **Note**: Prime-power values determine composite values only when $f$ and $g$ are weakly multiplicative; arbitrary functions supported on composite integers (such as $6 = 2 \cdot 3$ in $M_2(\mathbb{C})$) vanish on all prime powers $p^a$ ($a \ge 0$) yet fail to commute under $\square$.
- **Counterexample**: `Papers.arxiv_1804_08103.ArithmeticFunction.exists_supported_six_commute_prime_pow_not_lcmMul_comm` (`Papers/arxiv_1804_08103/Convolutions.lean`).
- **Amended statements**: `Papers.arxiv_1804_08103.ArithmeticFunction.IsWeaklyMultiplicative.mul_comm_of_prime_pow`, `Papers.arxiv_1804_08103.ArithmeticFunction.IsWeaklyMultiplicative.lcmMul_comm_of_prime_pow`, and `Papers.arxiv_1804_08103.ArithmeticFunction.IsWeaklyMultiplicative.unitaryMul_comm_of_prime_pow` (`Papers/arxiv_1804_08103/Convolutions.lean`).

---

### 4. Dirichlet Product of Multiplicative Functions in Non-Commutative Algebras (`arXiv:1804.08103v1`, Section 2.1, Proposition 2.3(4), line 243)

- **Compiled source text**: If $f$ and $g$ are multiplicative functions on $\mathcal{A}$, then $f * g$ is also a multiplicative function.
- **Note**: For coprime $m, n$, rearranging $\sum_{a_1 a_2 = m} \sum_{b_1 b_2 = n} f(a_1) g(a_2) f(b_1) g(b_2)$ into $\sum f(a_1 b_1) g(a_2 b_2)$ requires $g(a_2)$ and $f(b_1)$ to commute on coprime arguments. In $\mathcal{A} = M_2(\mathbb{C})$, normalized multiplicative functions $f(n) = E_{01}^{v_3(n)}$ and $g(n) = E_{10}^{v_2(n)}$ satisfy $(f * g)(6) \ne (f * g)(2)(f * g)(3)$.
- **Counterexample**: `Papers.arxiv_1804_08103.ArithmeticFunction.exists_isMultiplicative_not_isWeaklyMultiplicative_mul_matrix` (`Papers/arxiv_1804_08103/Convolutions.lean`).
- **Amended statements**: `Papers.arxiv_1804_08103.ArithmeticFunction.IsWeaklyMultiplicative.mul_of_commute`, `Papers.arxiv_1804_08103.ArithmeticFunction.IsMultiplicative.mul_of_commute`, `Papers.arxiv_1804_08103.ArithmeticFunction.IsWeaklyMultiplicative.mul_of_mem_range_algebraMap_left`, `Papers.arxiv_1804_08103.ArithmeticFunction.IsWeaklyMultiplicative.mul_of_mem_range_algebraMap_right`, and `Papers.arxiv_1804_08103.ArithmeticFunction.IsWeaklyMultiplicative.smul_dirichlet` (`Papers/arxiv_1804_08103/Convolutions.lean`).

---

### 5. Norm Composition of Multiplicative Functions (`arXiv:1804.08103v1`, Section 2.1, Proposition 2.4(1), line 247)

- **Compiled source text**: If $\mathcal{A}$ is equipped with a norm $\|\cdot\|$ and $f$ is a multiplicative function on $\mathcal{A}$, then $n \mapsto \|f(n)\|$ is a multiplicative function.
- **Note**: Normed algebras satisfy submultiplicativity $\|x y\| \le \|x\| \|y\|$, whereas exact norm multiplicativity fails whenever nonzero orthogonal idempotents exist. On $M_2(\mathbb{C})$ equipped with the $\ell^\infty$ operator norm (and in any normed ring into which $M_2(\mathbb{C})$ embeds as a ring), $f(n) = \mathrm{diag}(\mathbf{1}_{3 \nmid n}, \mathbf{1}_{2 \nmid n})$ is normalized multiplicative with $\|f(2)\| = \|f(3)\| = 1$, while $f(6) = 0$ gives $\|f(6)\| = 0 \ne 1$.
- **Counterexamples**: `Papers.arxiv_1804_08103.ArithmeticFunction.exists_isMultiplicative_not_isWeaklyMultiplicative_normFun` and `Papers.arxiv_1804_08103.ArithmeticFunction.exists_isMultiplicative_not_isWeaklyMultiplicative_normFun_of_injective` (`Papers/arxiv_1804_08103/Convolutions.lean`).
- **Amended statements**: `Papers.arxiv_1804_08103.ArithmeticFunction.IsWeaklyMultiplicative.normFun_mul_le_of_coprime` (submultiplicativity over any `SeminormedRing`), `Papers.arxiv_1804_08103.ArithmeticFunction.IsWeaklyMultiplicative.normFun`, and `Papers.arxiv_1804_08103.ArithmeticFunction.IsMultiplicative.normFun` (under `NormMulClass`, in `Papers/arxiv_1804_08103/Convolutions.lean`).

---

### 6. Modular Orthogonality in Arithmetic Systems of Idempotents (`arXiv:1804.08103v1`, Section 2.2, Definition 2.2, lines 253–261)

- **Compiled source text**: Condition I) states $P_i(n) P_j(n) = \delta_{ij} P_i(n)$ for all $i, j = 1, 2, \dots$, alongside Condition II) $P_{j+n}(n) = P_j(n)$.
- **Note**: Interpreting $\delta_{ij}$ as strict index equality $i = j$ across all $i, j \ge 1$ rather than congruence $i \equiv j \pmod n$ (or restricting $i, j$ to a single period $\{0, \dots, n-1\}$ or $\{1, \dots, n\}$) implies $P_j(n) = P_j(n) P_j(n) = P_j(n) P_{j+n}(n) = 0$ for all $n \ge 1$ and $j \ge 1$.
- **Counterexample**: `Papers.arxiv_1804_08103.ArithmeticFunction.eq_zero_of_unrestricted_kronecker_mul` (`Papers/arxiv_1804_08103/IdempotentSystem.lean`).
- **Amended definition and equivalences**: `Papers.arxiv_1804_08103.ArithmeticFunction.IsArithmeticIdempotentSystem`, `Papers.arxiv_1804_08103.ArithmeticFunction.isArithmeticIdempotentSystem_iff_lt`, and `Papers.arxiv_1804_08103.ArithmeticFunction.isArithmeticIdempotentSystem_iff_Icc` (`Papers/arxiv_1804_08103/IdempotentSystem.lean`).

---

### 7. Congruence Modulo $\mathrm{lcm}(n, m)$ in the Chinese Remainder Theorem (`arXiv:1804.08103v1`, Section 2.2, Lemma 2.6, lines 284–293)

- **Compiled source text**: States that any two solutions of $x \equiv a \pmod n$, $x \equiv b \pmod m$ are "incongruent mod $\mathrm{lcm}(n, m)$" (applied on line 299 as uniqueness modulo $\mathrm{lcm}(n, m)$).
- **Note**: This is a wording slip for "congruent mod $\mathrm{lcm}(n, m)$": for $n = m = 2$ and $a = b = 0$, the distinct solutions $x_1 = 0$ and $x_2 = 2$ satisfy $x_1 \equiv x_2 \pmod{\mathrm{lcm}(2, 2)}$.
- **Counterexample**: `Papers.arxiv_1804_08103.Int.exists_ne_modEq_solutions_modEq_lcm` (`Papers/arxiv_1804_08103/Convolutions.lean`).
- **Amended statements**: `Papers.arxiv_1804_08103.Int.modEq_lcm_of_modEq_and_modEq` and `Papers.arxiv_1804_08103.Nat.modEq_crtSol_iff` (`Papers/arxiv_1804_08103/Convolutions.lean`).

---

### 8. Normalization Factor $1 / d$ in Scalar Ramanujan–Fourier Expansions (`arXiv:1804.08103v1`, Section 3, lines 387–396)

- **Compiled source text**: States that an even function $\alpha$ $(\bmod\, d)$ expands as $\alpha(n) = \sum_{r \mid d} (\mathcal{R}_\alpha)(r)\, c_r(n)$ with $(\mathcal{R}_\alpha)(r) = \sum_{\delta \mid d} \alpha(d / \delta)\, c_\delta(d / r)$.
- **Note**: With the unnormalized transform $(\mathcal{R}_\alpha)(r)$ defined on line 395 (which matches the operator identity of Theorem 3.5 without normalization because Lemma 3.4 absorbs $1 / n$), the scalar expansion of $\alpha$ requires a factor of $1 / d$: $\alpha(n) = \frac{1}{d} \sum_{r \mid d} (\mathcal{R}_\alpha)(r)\, c_r(n)$. At $d = 2$ and $\alpha(n) = 1$ ($\zeta$), the unnormalized sum at $n = 1$ equals $2 \ne 1 = \alpha(1)$.
- **Counterexamples**: `Papers.arxiv_1804_08103.ArithmeticFunction.sum_divisors_ramanujanTransform_two_zeta_one_ne_apply` and `Papers.arxiv_1804_08103.ArithmeticFunction.sum_divisors_ramanujanTransform_zeta_one_ne_apply` (`Papers/arxiv_1804_08103/RamanujanFourier.lean`).
- **Amended statements**: `Papers.arxiv_1804_08103.ArithmeticFunction.IsEvenMod.eq_inv_mul_sum_ramanujanTransform` and `Papers.arxiv_1804_08103.ArithmeticFunction.IsEvenMod.eq_sum_ramanujanCoeff` (`Papers/arxiv_1804_08103/RamanujanFourier.lean`).

---

### 9. Prime-Power Evaluation of $T_j(p^k)$ and Set Cardinality $\tau(n)$ (`arXiv:1804.08103v1`, Section 3, Proof of Corollary 3.2, lines 466–470, and Theorem 3.3, lines 482–488)

- **Compiled source text**:
  1. In the proof of Corollary 3.2 (lines 466–470), $T_j(p^k)$ is written as $e - P_j(p)$ for $k = 1$ and $0$ otherwise, before concluding $T_j(n) = \prod_{p \mid n} (e - P_j(p))$ on line 478.
  2. Theorem 3.3 (lines 482–488) states that $\{T_{r, j}(n) : r \mid n\}$ is a set of $\tau(n)$ orthogonal idempotents satisfying $\sum_{r \mid n} T_{r, j}(n) = e$ and $T_{r, j}(n) T_{r', j}(n) = \delta_{r, r'} T_{r, j}(n)$.
- **Note**:
  1. By Proposition 3.1, $T_j(p^k) = (\nu_0 * \mu P_j)(p^k) = \mu(1) P_j(1) + \mu(p) P_j(p) = e - P_j(p)$ for **all** $k \ge 1$ (since $\mu(p^l) = 0$ for $l \ge 2$); this explains why Corollary 3.2's product formula $T_j(n) = \prod_{p \mid n} (e - P_j(p))$ holds for all $n \ge 1$, whereas $T_0(2^2) \ne 0$ on both $\mathbb{N} \to \mathbb{C}$ and $L(H_R)$ ($R > 0$).
  2. Equation (3.7) holds unconditionally for every orthogonal idempotent system, while having $\tau(n)$ distinct elements as a set requires the strata not to vanish (for instance $P_k(n) \ne 0$ for all $k$, which holds on $L(H_R)$ for $R > 0$; on $\mathbb{C}$ at $n = 4$, evaluating `modEqIndicator ℂ` at $0$ gives $\#\{T_{r, 0}(4) : r \mid 4\} = 2 < 3 = \tau(4)$).
- **Counterexamples**: `Papers.arxiv_1804_08103.ArithmeticFunction.coprimeStratumIdempotent_modEqIndicator_four_ne_zero`, `Papers.arxiv_1804_08103.Complex.coprimeStratumIdempotent_projOp_zero_four_ne_zero`, and `Papers.arxiv_1804_08103.ArithmeticFunction.exists_isOrthogonalIdempotentSystem_card_image_gcdStratumIdempotent_lt` (`Papers/arxiv_1804_08103/RamanujanOperators.lean`, `Papers/arxiv_1804_08103/SpectralIdentities.lean`).
- **Amended statements**: `Papers.arxiv_1804_08103.ArithmeticFunction.coprimeStratumIdempotent_apply_prime_pow`, `Papers.arxiv_1804_08103.ArithmeticFunction.sum_divisors_gcdStratumIdempotent`, `Papers.arxiv_1804_08103.ArithmeticFunction.gcdStratumIdempotent_mul_eq_ite`, `Papers.arxiv_1804_08103.ArithmeticFunction.card_image_gcdStratumIdempotent_eq_sigma_zero`, and `Papers.arxiv_1804_08103.Complex.ncard_image_gcdStratumIdempotent_projOp` (`Papers/arxiv_1804_08103/RamanujanOperators.lean`, `Papers/arxiv_1804_08103/SpectralIdentities.lean`).

---

### 10. Finite-Truncation Determinant and Trace Identities (`arXiv:1804.08103v1`, Section 4, eqs. (4.6)–(4.8), lines 616–630)

- **Compiled source text**: Comparing traces and determinants of $[C_0(n)]_N$ and $[T_0(n)]_N$ on $\mathrm{span}\{e_1, \dots, e_N\} \subset H_R$, lines 616–630 state:
  - Eq. (4.6): $\prod_{k=1}^N c_n(k) = \prod_{p \mid n} (1 - p)^{\lfloor N / p \rfloor}$ if $n$ is squarefree, and $0$ otherwise.
  - Eq. (4.7): $\sum_{\gcd(k, n) = 1,\, 1 \le k \le n} \lfloor (N - k) / n \rfloor = N \omega(n) - \sum_{p \mid n} \lfloor N / p \rfloor = \sum_{r \mid n} \mu(r) \lfloor N / r \rfloor$.
  - Eq. (4.8): $\sum_{k=1}^N c_n(k) = \sum_{l=1}^k \big( p_l^{\alpha_l} \lfloor N / p_l^{\alpha_l} \rfloor - p_l^{\alpha_l - 1} \lfloor N / p_l^{\alpha_l - 1} \rfloor \big) = \sum_{d \mid n} d \mu(n / d) \lfloor N / d \rfloor$.
- **Note**:
  - In eq. (4.6), for each prime $p \mid n$ of a squarefree integer $n$, the $\lfloor N / p \rfloor$ multiples of $p$ in $\{1, \dots, N\}$ have $c_p(k) = p - 1 = -(1 - p)$ and the $N - \lfloor N / p \rfloor$ non-multiples have $c_p(k) = -1$, contributing an overall sign $(-1)^{N \omega(n)}$ (at $n = 2, N = 3$, $\prod_{k=1}^3 c_2(k) = 1 \ne -1 = (1 - 2)^{\lfloor 3 / 2 \rfloor}$).
  - In eq. (4.7), the trace $\mathrm{tr}([T_0(n)]_N) = \#\{1 \le m \le N : \gcd(m, n) = 1\}$ equals $\sum_{r \mid n} \mu(r) \lfloor N / r \rfloor$ for all $n \ge 1$. However, counting $1 \le m \le N$ congruent to $k \pmod n$ ($1 \le k \le n$) gives $\lfloor (N + n - k) / n \rfloor$ rather than $\lfloor (N - k) / n \rfloor$ (at $n = 2, N = 3$, $\lfloor (3 - 1) / 2 \rfloor = 1 \ne 2$), and the middle expression $N \omega(n) - \sum_{p \mid n} \lfloor N / p \rfloor$ sums traces across the product $T_0(n) = \prod_{p \mid n} (e - P_0(p))$, holding when $n = p^a$ is a prime power rather than composite $n$ (at $n = 6, N = 6$, $6 \omega(6) - (3 + 2) = 7 \ne 2$).
  - In eq. (4.8), the outer identity $\sum_{k=1}^N c_n(k) = \sum_{d \mid n} d \mu(n / d) \lfloor N / d \rfloor$ holds for all $n \ge 1$, whereas the middle prime-power sum similarly holds when $n = p^a$ is a prime power rather than composite $n$ (at $n = 6, N = 5$, $\sum_{k=1}^5 c_6(k) = -2 \ne -3$).
- **Counterexamples**: `Papers.arxiv_1804_08103.ZMod.prod_Icc_intRamanujanSum_two_three_ne_unsigned`, `Papers.arxiv_1804_08103.Nat.sum_coprime_sub_div_two_three_ne`, `Papers.arxiv_1804_08103.Nat.omega_sub_sum_primeFactors_div_six_ne`, and `Papers.arxiv_1804_08103.ZMod.sum_Icc_intRamanujanSum_six_five_ne_sum_primeFactors` (`Papers/arxiv_1804_08103/SpectralIdentities.lean`).
- **Amended statements**: `Papers.arxiv_1804_08103.ZMod.prod_Icc_intRamanujanSum`, `Papers.arxiv_1804_08103.Complex.det_operatorRamanujanTruncMatrix_eq_ite`, `Papers.arxiv_1804_08103.Nat.card_Icc_coprime_eq_sum_divisors_moebius`, `Papers.arxiv_1804_08103.Nat.card_Icc_coprime_eq_sum_coprime_div`, `Papers.arxiv_1804_08103.Nat.card_Icc_coprime_prime_pow`, `Papers.arxiv_1804_08103.Complex.trace_coprimeStratumTruncMatrix_eq_sum_divisors`, `Papers.arxiv_1804_08103.Complex.trace_coprimeStratumTruncMatrix_eq_sum_coprime_div`, `Papers.arxiv_1804_08103.ZMod.sum_Icc_intRamanujanSum_eq_sum_divisors`, `Papers.arxiv_1804_08103.ZMod.sum_Icc_intRamanujanSum_prime_pow`, and `Papers.arxiv_1804_08103.Complex.trace_operatorRamanujanTruncMatrix_eq_sum_divisors` (`Papers/arxiv_1804_08103/SpectralIdentities.lean`).

---

### 11. Cauchy–Hadamard Radius $R^{-1}$ and Operator Representation of $I U^*$ (`arXiv:1804.08103v1`, Section 4, lines 662 and 701)

- **Compiled source text**:
  1. In the proof of Proposition 4.1 (line 662), membership $\sum_{m=1}^\infty a_m z^m \in H_R$ is written as $\limsup_{m \to \infty} |a_m|^{1/m} \le R$ (before canceling $R$ to obtain the statement's bound $\limsup_{m \to \infty} |(\nu_0 * \alpha)(m)|^{1/m} \le 1$).
  2. Line 701 states $\mathcal{P}(\mu * v_1) = I U^*$.
- **Note**:
  1. By the Cauchy–Hadamard formula, analyticity on $B(0, R)$ corresponds to $\limsup_{m \to \infty} |a_m|^{1/m} \le R^{-1}$; on $H_{1/2}$, the function $f(z) = z / (1 / 2 - z) = \sum_{m=1}^\infty 2^m z^m \in H_0$ has $\limsup_{m \to \infty} |a_m|^{1/m} = 2 > 1 / 2$. Proposition 4.1 itself holds unconditionally and is proved directly via seminorm bounds on $H_0$ and testing against $z / (R - z)$.
  2. Since $\mu * \nu_1 = \varphi$, Proposition 4.1 and eq. (4.14) give $\mathcal{P}(\mu * \nu_1) = \mathcal{P}(\varphi) = \theta$, which maps $z^2 \mapsto 2 z^2$ whereas $(I U^*)(z^2) = \frac{1}{2} z^2$. Replacing $\nu_1(n) = n$ by the reciprocal function $\nu_{-1}(n) = n^{-1}$ yields $(\zeta * (\mu * \nu_{-1}))(m) = m^{-1}$ and hence $\mathcal{P}(\mu * \nu_{-1}) = I U^*$.
- **Counterexamples**: `Papers.arxiv_1804_08103.Complex.limsup_nnnorm_taylorCoeffDisk_testGeomDiskZero_half_gt` (`Papers/arxiv_1804_08103/SpectralIdentities.lean`), `Papers.arxiv_1804_08103.Complex.diagSeriesOp_moebius_mul_pow_one_monomialDiskZero_two_ne`, and `Papers.arxiv_1804_08103.Complex.diagSeriesOp_moebius_mul_pow_one_ne_integralBackwardShiftOp` (`Papers/arxiv_1804_08103/DiagonalOperators.lean`).
- **Amended statements**: `Papers.arxiv_1804_08103.Complex.limsup_nnnorm_taylorCoeffDisk_rpow_le`, `Papers.arxiv_1804_08103.Complex.hasUnitRootGrowth_tfae`, and `Papers.arxiv_1804_08103.Complex.diagSeriesOp_moebius_mul_invId` (`Papers/arxiv_1804_08103/HolomorphicDisk.lean`, `Papers/arxiv_1804_08103/DiagonalOperators.lean`).

## Source & Attribution

- **Title**: *Arithmetical properties at the level of idempotence*
- **Authors**: Fethi Bouzeffour, Wissem Jedidi
- **Public-Domain Dedication / Copyright**: Dedicated to the public domain by the authors (2018)
  under the CC0 1.0 Universal Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1804.08103 (`arXiv:1804.08103v1`, submitted 2018-04-22)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication —
  https://creativecommons.org/publicdomain/zero/1.0/ (legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided "as-is", without warranties of any kind
  (see Section 4(b) of the CC0 1.0 Universal legal code).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_1804_08103/*.lean`, module root `Papers.arxiv_1804_08103`) and accompanying documentation (`README.md`)
  are an AI-generated formalization adapted from `arXiv:1804.08103v1`, translating the paper's
  definitions, theorems, proofs, and repaired non-commutative and analytic statements into Lean 4.
  No endorsement by or affiliation with the original authors is implied.

## Mathematical Overview

Bouzeffour and Jedidi extend classical multiplicative number theory and arithmetic convolutions to
functions $f : \mathbb{N} \to \mathcal{A}$ taking values in a (generally non-commutative) unital
associative algebra $\mathcal{A}$ over $\mathbb{C}$:

1. **Non-commutative multiplicativity and convolutions (Section 2.1)**: Under unnormalized coprime
   multiplicativity $f(n m) = f(n) f(m)$ ($\gcd(n, m) = 1$), $f(1)$ is idempotent rather than
   necessarily $1$. Dirichlet ($*$), least-common-multiple ($\square$), and unitary ($\sqcup$)
   convolutions are associative over arbitrary semirings, admit two-sided Dirichlet inverses over
   rings whenever $f(1)$ is a unit, and satisfy sharp prime-power and coprime commutativity criteria
   over non-commutative algebras.
2. **Arithmetic systems of (orthogonal) idempotents (Section 2.2 & Definition 3.1)**: A family
   $\{P_j(n)\}_{j \ge 0,\, n \ge 1}$ of $n$-periodic, modulo-$n$ orthogonal idempotents refining
   along arithmetic progressions satisfies the non-coprime Chinese Remainder Theorem product law
   $P_k(n) P_l(m) = P_j(\mathrm{lcm}(n, m))$ when $\gcd(n, m) \mid l - k$ (and $0$ otherwise),
   making each $n \mapsto P_j(n)$ weakly multiplicative (and normalized multiplicative when
   $\sum_{j=0}^{n-1} P_j(n) = 1$) and intertwining scalar $\square$- and $\sqcup$-convolutions.
3. **Operator Ramanujan sums and gcd-stratum idempotents (Section 3)**: From the discrete Fourier
   generator $S(n) = \sum_{j=1}^n \varepsilon_n^j P_j(n)$, the operator Ramanujan sum $C_j(n)$ and
   gcd-stratum operators $T_{r, j}(n)$ satisfy $C_j = \mu * (\nu_1 P_j)$, $T_j = \nu_0 * (\mu P_j)$,
   ordered prime-factor product formulas, divisor-indexed orthogonal idempotence
   $\sum_{r \mid n} T_{r, j}(n) = 1$, mutual Ramanujan-sum inversion, and the operator
   Ramanujan–Fourier identity $\sum_{r \mid n} \alpha(n / r) C_j(r) =
   \sum_{r \mid n} (\mathcal{R}\alpha)(r) T_{r, j}(n)$.
4. **Holomorphic disk spaces $H_R$, $H_0$ and diagonal operator calculus (Section 4)**: On the
   complete locally convex space $H_R$ of holomorphic functions on $B(0, R) \subset \mathbb{C}$
   equipped with compact convergence (and its subspace $H_0 = \{f \in H_R : f(0) = 0\}$), the
   rotation $S(n) f(z) = f(e^{2\pi i / n} z)$ and spectral projections $P_j(n)$ instantiate an
   orthogonal idempotent system on the non-commutative continuous endomorphism algebra $L(H_R)$.
   Restricting $C_0(n)$ and $T_0(n)$ to $\mathrm{span}\{z, \dots, z^N\}$ yields determinant and
   trace identities for Ramanujan sums, while the projection series
   $\mathcal{P}(\alpha) f = \sum_{n=1}^\infty \alpha(n) P_0(n) f$ defines a continuous linear
   endomorphism of $H_0$ if and only if $\limsup_{m \to \infty} |(\zeta * \alpha)(m)|^{1/m} \le 1$,
   satisfying $\mathcal{P}(\alpha \mathbin{\square} \beta) = \mathcal{P}(\alpha)\mathcal{P}(\beta)$
   and representing $\theta = \mathcal{P}(\varphi)$, $\theta^r = \mathcal{P}(J_r)$,
   $e_1 \otimes e_1 = \mathcal{P}(\mu)$, and $I U^* = \mathcal{P}(\mu * \nu_{-1})$.

## Section-to-Module Mapping

| Paper section (`arXiv:1804.08103v1`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1 (eqs. (1.1)–(1.3)) & Section 2.1 (Definition 2.1, Lemma 2.1, Propositions 2.2–2.4) | `Papers/arxiv_1804_08103/Convolutions.lean`, `Papers/arxiv_1804_08103/SpectralIdentities.lean` | `Papers.arxiv_1804_08103.ArithmeticFunction.IsWeaklyMultiplicative`, `Papers.arxiv_1804_08103.ArithmeticFunction.primePowProd`, `Papers.arxiv_1804_08103.ArithmeticFunction.lcmMul`, `Papers.arxiv_1804_08103.ArithmeticFunction.lcmCount`, `Papers.arxiv_1804_08103.ArithmeticFunction.existsUnique_dirichlet_inv`, `Papers.arxiv_1804_08103.ArithmeticFunction.conjUnits`, `Papers.arxiv_1804_08103.ArithmeticFunction.normFun`, `Papers.arxiv_1804_08103.ArithmeticFunction.detFun`, `Papers.arxiv_1804_08103.Nat.crtSol`, `Papers.arxiv_1804_08103.ArithmeticFunction.coprimePowSum` |
| Section 2.2 (Definition 2.2, Theorem 2.5, Lemma 2.6, Corollary 2.7, Proposition 2.8) & Section 3 (Definition 3.1) | `Papers/arxiv_1804_08103/IdempotentSystem.lean` | `Papers.arxiv_1804_08103.ArithmeticFunction.IsArithmeticIdempotentSystem`, `Papers.arxiv_1804_08103.ArithmeticFunction.IsOrthogonalIdempotentSystem`, `Papers.arxiv_1804_08103.ArithmeticFunction.IsArithmeticIdempotentSystem.mul_apply_eq_ite`, `Papers.arxiv_1804_08103.ArithmeticFunction.weightedIdempotent`, `Papers.arxiv_1804_08103.ArithmeticFunction.IsArithmeticIdempotentSystem.weightedIdempotent_lcmMul`, `Papers.arxiv_1804_08103.ArithmeticFunction.modEqIndicator` |
| Section 1 & Section 3 (Ramanujan sums, dual divisor orthogonality, even functions $(\bmod\, d)$) | `Papers/arxiv_1804_08103/RamanujanFourier.lean` | `Papers.arxiv_1804_08103.Complex.sum_Icc_coprime_exp_pow_eq_intRamanujanSum`, `Papers.arxiv_1804_08103.ZMod.sum_divisors_intRamanujanSum_div_eq_ite`, `Papers.arxiv_1804_08103.ArithmeticFunction.IsEvenMod`, `Papers.arxiv_1804_08103.ArithmeticFunction.ramanujanTransform`, `Papers.arxiv_1804_08103.ArithmeticFunction.ramanujanCoeff`, `Papers.arxiv_1804_08103.ArithmeticFunction.IsEvenMod.eq_sum_ramanujanCoeff` |
| Section 3 (Proposition 3.1, Corollary 3.2, Theorem 3.3, Lemma 3.4, Theorem 3.5) | `Papers/arxiv_1804_08103/RamanujanOperators.lean` | `Papers.arxiv_1804_08103.ArithmeticFunction.dftGenerator`, `Papers.arxiv_1804_08103.ArithmeticFunction.operatorRamanujanSum`, `Papers.arxiv_1804_08103.ArithmeticFunction.gcdStratumIdempotent`, `Papers.arxiv_1804_08103.ArithmeticFunction.coprimeStratumIdempotent`, `Papers.arxiv_1804_08103.ArithmeticFunction.operatorRamanujanSum_eq_moebius_mul`, `Papers.arxiv_1804_08103.ArithmeticFunction.coprimeStratumIdempotent_eq_zeta_mul`, `Papers.arxiv_1804_08103.ArithmeticFunction.sum_divisors_evenMod_smul_operatorRamanujanSum` |
| Section 4 ($H_R$, $H_0$, $S(n)$, $P_j(n)$, and operators $\theta, I, U, U^*, I U^*$) | `Papers/arxiv_1804_08103/HolomorphicDisk.lean` | `Papers.arxiv_1804_08103.Complex.HolomorphicDisk`, `Papers.arxiv_1804_08103.Complex.HolomorphicDiskZero`, `Papers.arxiv_1804_08103.Complex.taylorCoeffDiskCLM`, `Papers.arxiv_1804_08103.Complex.hasSum_taylorCoeffDisk_monomialDisk`, `Papers.arxiv_1804_08103.Complex.rotOp`, `Papers.arxiv_1804_08103.Complex.projOp`, `Papers.arxiv_1804_08103.Complex.projOpZero`, `Papers.arxiv_1804_08103.Complex.eulerOp`, `Papers.arxiv_1804_08103.Complex.integralOp`, `Papers.arxiv_1804_08103.Complex.shiftOp`, `Papers.arxiv_1804_08103.Complex.backwardShiftOp`, `Papers.arxiv_1804_08103.Complex.integralBackwardShiftOp` |
| Section 4 (eqs. (4.4)–(4.8): $L(H_R)$ instantiation, truncations $[C_0(n)]_N$ & $[T_0(n)]_N$, traces & determinants) | `Papers/arxiv_1804_08103/SpectralIdentities.lean` | `Papers.arxiv_1804_08103.Complex.isOrthogonalIdempotentSystem_projOp`, `Papers.arxiv_1804_08103.Complex.ncard_image_gcdStratumIdempotent_projOp`, `Papers.arxiv_1804_08103.Complex.operatorRamanujanSum_projOp_zero_monomialDisk`, `Papers.arxiv_1804_08103.Complex.coprimeStratumIdempotent_projOp_zero_monomialDisk`, `Papers.arxiv_1804_08103.Complex.operatorRamanujanTruncMatrix`, `Papers.arxiv_1804_08103.Complex.coprimeStratumTruncMatrix`, `Papers.arxiv_1804_08103.ZMod.prod_Icc_intRamanujanSum`, `Papers.arxiv_1804_08103.Nat.card_Icc_coprime_eq_sum_divisors_moebius`, `Papers.arxiv_1804_08103.ZMod.sum_Icc_intRamanujanSum_eq_sum_divisors` |
| Section 4 (Proposition 4.1, eqs. (4.9)–(4.14), $\mathcal{P}(\alpha)$ and concrete operator representations) | `Papers/arxiv_1804_08103/DiagonalOperators.lean` | `Papers.arxiv_1804_08103.ArithmeticFunction.HasUnitRootGrowth`, `Papers.arxiv_1804_08103.Complex.hasUnitRootGrowth_tfae`, `Papers.arxiv_1804_08103.Complex.diagSeriesOp`, `Papers.arxiv_1804_08103.Complex.diagSeriesOp_lcmMul`, `Papers.arxiv_1804_08103.Complex.diagSeriesOp_totient`, `Papers.arxiv_1804_08103.Complex.diagSeriesOp_jordanTotient`, `Papers.arxiv_1804_08103.Complex.diagSeriesOp_moebius`, `Papers.arxiv_1804_08103.Complex.diagSeriesOp_moebius_mul_invId` |
