# On Non-Commutativity in Quantum Theory (II): Toy Models for Non-Commutative Kinematics (`arXiv:1803.04916v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Luca Curcuraci, *"On non-commutativity in quantum theory (II): toy models
for non-commutative kinematics"* (`arXiv:1803.04916v2`).

## Formalization Notes

The notes below record statement discrepancies and clarifications identified during the Lean 4
formalization of Luca Curcuraci, *"On non-commutativity in quantum theory (II): toy models for
non-commutative kinematics"* (`arXiv:1803.04916v2`, `b2.tex`), together with the corresponding
counterexamples and amended statements proved in `Papers/arxiv_1803_04916/`.

---

### 1. Section 3.A, Equation (3) (`b2.tex` lines 312–330)

- **Compiled source statement (`arXiv:1803.04916v2`, Section 3.A, lines 312–330)**:
  From $d = (N - 2n) l$ (`b2.tex` line 310), where $n$ is the number of $-l$ steps (with probability
  $p$) and $N - n$ is the number of $+l$ steps (with probability $1 - p$), line 314 solves
  $$n = \frac{1}{2}\left(\frac{d}{l} + N\right)$$
  and evaluates the binomial probability at $Y_0 = 0$ on line 321 as
  $$P[S_N = d] = \binom{N}{\frac{d + N}{2 l}} p^{\frac{d + N l}{2 l}} (1 - p)^{\frac{N l - d}{2 l}}.$$
  Restoring a general initial position $Y_0 = y_0 \in \mathbb{Z}_l$ ("Restoring $Y_0$ (hence we simply
  translate the final position $d$ by $Y_0 = y_0$), we can write that"), Equation (3) on line 327
  prints
  $$P[S_N - y_0 = d - y_0] = \binom{N}{\frac{d + N}{2 l}} p^{\frac{d + N}{2 l}} (1 - p)^{\frac{N - d}{2 l}},$$
  identifying the left-hand side on line 330 with $P[S_N = d \mid Y_0 = y_0]$.
- **Note**:
  1. **Missing $y_0$-translation (and missing $l$-factors)**: On the right-hand side of Equation (3),
     $d$ was not shifted to $d - y_0$ (and $l$ multiplying $N$ was omitted before setting $l = 1$
     on line 334, as well as in the binomial denominator on line 321). When $y_0 \neq 0$, the
     printed expression is supported on $[-N l, N l]$ centered at $0$ instead of
     $[y_0 - N l, y_0 + N l]$ centered at $y_0$.
  2. **Sign discrepancy swapping $p \leftrightarrow 1 - p$**: Because $d = (N - 2n) l$ gives
     $n = \frac{1}{2}(N - d / l)$ rather than $\frac{1}{2}(d / l + N)$, line 314 exchanges the
     counts of $-l$ and $+l$ steps, swapping the exponents of $p$ and $1 - p$ in lines 320–321
     and Equation (3) (line 327). Thus Equation (3) disagrees with the true random-walk kernel
     even when $y_0 = 0$ whenever $p \neq 1 / 2$ and $d \neq 0$.
- **Lean counterexamples**:
  `Papers.arxiv_1803_04916.literalEq3Formula` in `Papers/arxiv_1803_04916/RandomWalk.lean`
  formalizes the literal printed right-hand side of Equation (3) at $l = 1$:
  - `Papers.arxiv_1803_04916.intBinomialWalkKernel_ne_literalEq3Formula_unshifted` shows that at
    $l = 1, N = 1, p = 1 / 2, y_0 = 2, d = 3$, the walk starting at $y_0 = 2$ reaches $d = 3$ with
    probability $1 / 2$, whereas `literalEq3Formula 1 (1 / 2) 3 = 0`.
  - `Papers.arxiv_1803_04916.intBinomialWalkKernel_ne_literalEq3Formula_swapped` shows that even
    at $y_0 = 0$ ($l = 1, N = 1, p = 1 / 3, d = 1$), the true walk probability is $1 - p = 2 / 3$,
    whereas `literalEq3Formula 1 (1 / 3) 1 = 1 / 3`.
- **Formalized statement**:
  `Papers.arxiv_1803_04916.intBinomialWalkKernel_eq_choose`,
  `Papers.arxiv_1803_04916.intBinomialWalkKernel_shift`,
  `Papers.arxiv_1803_04916.sum_intBinomialWalkKernel_eq_one`, and
  `Papers.arxiv_1803_04916.prob_intRandomWalkPos_bernoulliPi_eq_intBinomialWalkKernel` in
  `Papers/arxiv_1803_04916/RandomWalk.lean` prove the translation-invariant conditional binomial
  distribution in terms of the relative displacement $d - y_0 = (N - 2n) l$ for $0 \le n \le N$
  with the true step count $n$ of $-l$ jumps.

---

### 2. Section 3.A, Equation (6) (`b2.tex` lines 352–358)

- **Compiled source statement (`arXiv:1803.04916v2`, Section 3.A, Equation (6), lines 352–358)**:
  For a space process $\mathbb{S}^A$ consisting of $M$ independent random walks
  $\{S_N^{(i)}\}_{i=1}^M$, the two-time joint distribution at times $N$ and $T$ is written as a
  double product over all pairs $(i, j) \in \{1, \dots, M\}^2$:
  $$\tilde{P}^A[\mathbb{S}^A_N = \mathbf{S}_N, \mathbb{S}^A_T = \mathbf{S}'_T] =
    \prod_{i, j = 1}^M P[S_N^{(i)} = s_i(N), S_T^{(j)} = s'_j(T)],$$
  where the accompanying text notes that for $i \neq j$ the factor is constructed by independence
  of the walks while for $i = j$ it is the two-time joint distribution of the $i$-th walk.
- **Note**:
  Because the $M$ random walks are mutually independent, the joint event
  $\{\mathbb{S}^A_N = \mathbf{S}_N, \mathbb{S}^A_T = \mathbf{S}'_T\} =
  \bigcap_{i=1}^M \{S_N^{(i)} = s_i(N), S_T^{(i)} = s'_i(T)\}$ factors as the single product over
  the diagonal index $i \in \{1, \dots, M\}$. Including the $M(M - 1)$ off-diagonal factors
  $P[S_N^{(i)} = s_i(N)] P[S_T^{(j)} = s'_j(T)]$ for $i \neq j$ multiplies the true two-time joint
  probability by $\left(\prod_{i=1}^M P[S_N^{(i)} = s_i(N)] P[S_T^{(i)} = s'_i(T)]\right)^{M - 1}$.
- **Lean counterexample**:
  `Papers.arxiv_1803_04916.doubleProdEq6_eq_trueJoint_mul_marginals_pow` and
  `Papers.arxiv_1803_04916.exists_doubleProdEq6_ne_trueJoint` in
  `Papers/arxiv_1803_04916/RandomWalk.lean` prove the exact redundant-factor identity and exhibit
  an $M = 2$ independent random-walk space process with single-walk marginal probabilities $1/2$
  (hence space-process single-time marginals $1/4$ at times $N = 1$ and $T = 2$) where the true
  two-time joint probability is $1/16$ while the double product in Equation (6) evaluates to
  $(1/16) \cdot (1/4) \cdot (1/4) = 1/256 \neq 1/16$.
- **Formalized statement**:
  `Papers.arxiv_1803_04916.spaceProcess_twoTime_prob_eq_prod` in
  `Papers/arxiv_1803_04916/RandomWalk.lean` proves the single-product two-time factorization
  $$\tilde{P}^A[\mathbb{S}^A_N = \mathbf{S}_N, \mathbb{S}^A_T = \mathbf{S}'_T] =
    \prod_{i = 1}^M P_i[S_N^{(i)} = s_i(N), S_T^{(i)} = s'_i(T)]$$
  on the product probability space `Measure.pi P`.

---

### 3. Section 3.D, Theorem 2, Equation (18) (`b2.tex` lines 631–656)

- **Compiled source statement (`arXiv:1803.04916v2`, Section 3.D, Theorem 2 proof, lines 631–656)**:
  To lower-bound the conditional velocity entropy
  $$H_{\mathbf{S}_N}(V_N \mid X_N = a) = -\sum_c \alpha_{\mathbf{S}_N}(c, a) \log \alpha_{\mathbf{S}_N}(c, a)$$
  for the convex mixture $\alpha_{\mathbf{S}_N}(c, a) = \sum_{i=1}^M \gamma(i) \sum_{j=1}^M
  \eta(i, j) P_{\mathbf{S}_N}[I_N = j \mid X_N = a]$ with $\eta(i, j) =
  P_{\mathbf{S}_N}[S_{N+1}^{(i)} = a + c \mid S_N^{(j)} = a]$, lines 635–638 pull $\min_{i, j}$
  inside the sum over $c$, defining Equation (18):
  $$D_1 := \min_a \left[ \sum_c \min_{i, j} \left( -P_{\mathbf{S}_N}[S_{N+1}^{(i)} = a + c \mid S_N^{(j)} = a]
    \log P_{\mathbf{S}_N}[S_{N+1}^{(i)} = a + c \mid S_N^{(j)} = a] \right) \right]$$
  and asserting on line 654 that $D_1 > 0$ for non-deterministic random walks ($p_i \in (0, 1)$).
- **Note**:
  For a fixed space configuration $\mathbf{S}_N = (s_1, \dots, s_M)$, the $i$-th walk at time
  $N + 1$ is supported on $\{s_i - 1, s_i + 1\}$. When two walks occupy separated sites (for
  example, $s_1 = 0$ and $s_2 = 3$), their step supports $\{-1, 1\}$ and $\{2, 4\}$ are disjoint, so
  for every velocity outcome $c \in \mathbb{Z}$ at least one walk $i$ has transition probability
  $0$. Taking the minimum over $i$ inside $\sum_c$ therefore yields $0$ for every term of the sum,
  making the printed formula $D_1$ in Equation (18) vanish identically even when every $p_i \in
  (0, 1)$. Interchanging $\sum_c$ and $\sum_{i=1}^M \gamma(i)$ before taking the minimum over $i$
  (by concavity of Shannon entropy on convex mixtures of probability distributions, under the
  paper's standing reduction on lines 600 and 754 that the origin displacement is quotiented out and
  next-step selection weights $\gamma(i)$ form a probability distribution independent of the
  $(N+1)$-st walk coin flips) places $\min_i$ outside $\sum_c$ and gives the strictly positive
  lower bound $\min_{1 \le i \le M} h_2(p_i) > 0$.
- **Lean counterexample**:
  `Papers.arxiv_1803_04916.literalEq18Bound_eq_zero_of_separated` and
  `Papers.arxiv_1803_04916.literalEq18Bound_lt_modelAEntropyBound` in
  `Papers/arxiv_1803_04916/DiscreteEntropicUncertainty.lean` prove that for $M = 2$ walks at
  $s = (0, 3)$ with any step probabilities $p_0, p_1 \in (0, 1)$, the inner-minimum expression in
  Equation (18) evaluates to $0 < \min_{i \in \mathrm{Fin}\, 2} h_2(p_i)$.
- **Formalized statement**:
  `Papers.arxiv_1803_04916.modelAEntropyBound_le_sum_negMulLog_walkStepMixture`,
  `Papers.arxiv_1803_04916.modelAEntropyBound_le_condEntropyRVReal`,
  `Papers.arxiv_1803_04916.entropic_uncertainty_modelA`,
  `Papers.arxiv_1803_04916.entropic_uncertainty_modelA_canonical`, and
  `Papers.arxiv_1803_04916.modelAEntropyBound_const` in
  `Papers/arxiv_1803_04916/DiscreteEntropicUncertainty.lean` prove unconditionally on the conditioned
  Model A product probability space `modelACondSpaceMeasure` that
  $$H_{\mathbf{S}_N}(X_N) + H_{\mathbf{S}_N}(V_N) \ge H_{\mathbf{S}_N}(V_N \mid X_N) \ge
    D := \min_{i \in \mathrm{Fin}\, M} \mathrm{Real.binEntropy}(p_i) > 0,$$
  recovering the paper's binary-entropy formula $D = -p_0 \log p_0 - (1 - p_0) \log(1 - p_0) > 0$
  on line 738 in the identically distributed case $p_1 = \dots = p_M = p_0 \in (0, 1)$.

---

### 4. Section 3.E, Equation (21) (`b2.tex` lines 793–800)

- **Compiled source statement (`arXiv:1803.04916v2`, Section 3.E, Equation (21), lines 793–800)**:
  From the entropic uncertainty relation $H_{\mathbf{S}_N}(X_N) + H_{\mathbf{S}_N}(V_N) \ge D > 0$,
  the text cites Maassen and Uffink (1988) to assert Equation (21):
  $$\max_{x_N, v_N} |\langle x_N \mid v_N \rangle| \le e^{-\frac{D}{2}} < 1,$$
  concluding that $\hat{X}_N$ and $\hat{V}_N$ cannot be diagonalized in a common orthonormal basis.
- **Note**:
  Maassen and Uffink (1988) prove the reverse implication: if two orthonormal bases $\{|x_N\rangle\}$
  and $\{|v_N\rangle\}$ have maximum overlap $c = \max_{x_N, v_N} |\langle x_N \mid v_N \rangle|$,
  then $H(p_X(\psi)) + H(p_V(\psi)) \ge -2 \log c$ for every unit state $|\psi\rangle$ (so
  $c \le e^{-D / 2}$ is a *sufficient* condition for $H(p_X) + H(p_V) \ge D$). Knowing that
  $H(p_X(\psi)) + H(p_V(\psi)) \ge D > 0$ holds does imply the qualitative strict overlap bound
  $\max_{x_N, v_N} |\langle x_N \mid v_N \rangle| < 1$ (and hence non-colinearity of the bases and
  non-commutativity for distinct eigenvalues), but it does not force the quantitative upper bound
  $\max_{x_N, v_N} |\langle x_N \mid v_N \rangle| \le e^{-D / 2}$ when the two-state bases are
  unbalanced.
- **Lean counterexample**:
  `Papers.arxiv_1803_04916.rotFin2PiDiv3_entropic_uncertainty` and
  `Papers.arxiv_1803_04916.exists_rotFin2_maxBasisOverlap_gt_exp_neg_half_binEntropy` in
  `Papers/arxiv_1803_04916/HilbertSpaceOperators.lean` construct the $\pi / 3$-rotated orthonormal
  basis `rotFin2PiDiv3` on `EuclideanSpace ℂ (Fin 2)` (corresponding to $p = \cos^2(\pi / 3) =
  1/4$), where:
  1. every basis state has entropy sum $D = \mathrm{Real.binEntropy}(1/4) > 0$, and
  2. every unit vector $\psi \in \mathrm{EuclideanSpace}\,\mathbb{C}\,(\mathrm{Fin}\,2)$ satisfies
     the universal entropic uncertainty relation $1/3 \le H_X(\psi) + H_V(\psi)$,
  yet the maximum basis overlap is $\sqrt{3/4} < 1$, which exceeds both $\exp(-D / 2)$ (since
  $(\sqrt{3/4})^8 = 81/256 > 27/256 = \exp(-4\,D)$) and $\exp(-(1/3) / 2)$ (since
  $(\sqrt{3/4})^6 = 27/64 > e^{-1} = (\exp(-(1/3) / 2))^6$).
- **Formalized statement**:
  `Papers.arxiv_1803_04916.neg_two_mul_log_maxBasisOverlap_le_basis_entropy`,
  `Papers.arxiv_1803_04916.basis_entropic_uncertainty_of_maxBasisOverlap_le`,
  `Papers.arxiv_1803_04916.maxBasisOverlap_lt_one_of_basis_entropy_pos`,
  `Papers.arxiv_1803_04916.diagObservableOp_conjugatedObservableOp_ne_comm`, and
  `Papers.arxiv_1803_04916.diagObservableOp_conjugatedObservableOp_ne_comm_of_basis_entropy_pos`
  in `Papers/arxiv_1803_04916/HilbertSpaceOperators.lean` prove both the Maassen–Uffink min-entropy
  bound $H(p_X(|a\rangle)) + H(p_V(|a\rangle)) \ge -2 \log(\max_{x, v} |\langle x \mid w_v \rangle|)$
  (yielding the lower bound $D$ whenever $\max_{x, v} |\langle x \mid w_v \rangle| \le e^{-D / 2}$)
  and the converse qualitative bound $\max_{x, v} |\langle x \mid w_v \rangle| < 1$ from any
  positive basis-entropy lower bound $D > 0$, together with operator non-commutativity
  $[\hat{X}_N, \hat{V}_N] \neq 0$.

---

### 5. Appendix C, Proposition 4(iii) (`b2.tex` lines 1447–1455)

- **Compiled source statement (`arXiv:1803.04916v2`, Appendix C, Proposition 4(iii), lines 1447–1455)**:
  For an integrable random variable $X \in L_1(\Omega, P)$ and sub-$\sigma$-algebras
  $\mathcal{F}, \mathcal{G} \subset \mathcal{E}$, item iii) states:
  $$\mathbb{E}[\mathbb{E}[X \mid \mathcal{F}] \mid \mathcal{G}] = \mathbb{E}[X \mid \mathcal{G}],
    \quad \text{when } \mathcal{F} \subset \mathcal{G},$$
  followed immediately by the remark on line 1455: *"Note that ii)
  [$\mathbb{E}[\mathbb{E}[X \mid \mathcal{F}]] = \mathbb{E}[X]$] is just a particular case of iii)
  when $\mathcal{G}$ is the trivial $\sigma$-algebra."*
- **Note**:
  As indicated by the author's own remark taking $\mathcal{G}$ to be the trivial $\sigma$-algebra,
  the outer conditioning $\sigma$-algebra $\mathcal{G}$ must be coarser than the inner
  $\sigma$-algebra $\mathcal{F}$ ($\mathcal{G} \subset \mathcal{F}$) for
  $\mathbb{E}[\mathbb{E}[X \mid \mathcal{F}] \mid \mathcal{G}] = \mathbb{E}[X \mid \mathcal{G}]$
  to hold. When $\mathcal{F} \subset \mathcal{G}$, $\mathbb{E}[X \mid \mathcal{F}]$ is already
  $\mathcal{G}$-measurable, so
  $\mathbb{E}[\mathbb{E}[X \mid \mathcal{F}] \mid \mathcal{G}] = \mathbb{E}[X \mid \mathcal{F}]$
  rather than $\mathbb{E}[X \mid \mathcal{G}]$.
- **Lean counterexample**:
  `Papers.arxiv_1803_04916.exists_condExp_condExp_ne_outer_of_lt` in
  `Papers/arxiv_1803_04916/ConditionalProbability.lean` shows that on $\Omega = \mathrm{Bool}$ with
  the uniform probability measure, taking $\mathcal{F} = \bot$ (the trivial $\sigma$-algebra),
  $\mathcal{G} = \top$ (the full $\sigma$-algebra), and $X(b) = \text{if } b \text{ then } 1
  \text{ else } 0$, we have $\mathcal{F} \le \mathcal{G}$ while
  $\mathbb{E}[\mathbb{E}[X \mid \mathcal{F}] \mid \mathcal{G}] = 1/2$ is not a.e. equal to
  $\mathbb{E}[X \mid \mathcal{G}] = X$.
- **Formalized statement**:
  `Papers.arxiv_1803_04916.condExp_tower_of_le_outer` and
  `Papers.arxiv_1803_04916.condExp_tower_of_le_inner` in
  `Papers/arxiv_1803_04916/ConditionalProbability.lean` prove both tower identities: for
  $m_1 \le m_2 \le m_0$, $P[P[X \mid m_2] \mid m_1] =^{\mathrm{ae}}_P P[X \mid m_1]$ and
  $P[P[X \mid m_1] \mid m_2] =^{\mathrm{ae}}_P P[X \mid m_1]$.

---

### 6. Section 4.A, Wiener Process Covariance (`b2.tex` line 864)

- **Compiled source statement (`arXiv:1803.04916v2`, Section 4.A, line 864)**:
  *"A Wiener process $W_t$ starting at $y$ is a Gaussian process with mean $\mathbb{E}[W_t] = y$,
  and covariance $\mathbb{E}[W_t W_s] = \min(t, s)$."*
- **Note**:
  The covariance of a process $W_t = y + B_t$ with mean $\mathbb{E}[W_t] = y$ is the centered
  second moment $\mathrm{Cov}(W_t, W_s) = \mathbb{E}[(W_t - y)(W_s - y)] = \min(t, s)$. Writing
  the uncentered cross-moment $\mathbb{E}[W_t W_s] = \min(t, s)$ holds only when $y = 0$; for any
  nonzero starting point $y \neq 0$, $\mathbb{E}[W_t W_s] = y^2 + \min(t, s) > \min(t, s)$.
- **Lean counterexample**:
  `Papers.arxiv_1803_04916.expectation_mul_add_isBrownianReal_ne_min_of_ne_zero` in
  `Papers/arxiv_1803_04916/WienerSpace.lean` proves that for any Brownian motion `IsBrownianReal B P`,
  any nonzero starting point $y \neq 0$, and all times $t, s \in \mathbb{R}_{\ge 0}$,
  $\mathbb{E}[(y + B_t)(y + B_s)] \neq \min(t, s)$.
- **Formalized statement**:
  `Papers.arxiv_1803_04916.covariance_wiener_eq_min`,
  `Papers.arxiv_1803_04916.covariance_add_isBrownianReal_eq_min`,
  `Papers.arxiv_1803_04916.expectation_mul_wiener_eq_sq_add_min`, and
  `Papers.arxiv_1803_04916.expectation_mul_add_isBrownianReal_eq_sq_add_min` in
  `Papers/arxiv_1803_04916/WienerSpace.lean` prove both the centered covariance identity
  $\mathbb{E}[(W_t - y)(W_s - y)] = \min(t, s)$ and the exact uncentered second-moment identity
  $\mathbb{E}[W_t W_s] = y^2 + \min(t, s)$.

---

### 7. Appendix B, 1-D $0$-Simplex T-Distance Semimetricity (`b2.tex` lines 1329 and 1338)

- **Compiled source statement (`arXiv:1803.04916v2`, Appendix B, lines 1329 and 1338)**:
  Line 1329 states that the T-distance $d_2(A, B)$ *"is automatically symmetric, hence it is a
  semi-metric."* The subsequent 1-D Remark on line 1338 states: *"The distances presented here can
  be applied in the 1-D case. The NNG-distance can be applied without problems while for the
  $T$-distance we recall that a $0$-simplex is simply a point (thus $d_2(A, B)$ is just the numbers
  of points between $A$ and $B$)."*
- **Note**:
  Symmetry and non-negativity alone do not establish semimetric definiteness ($d_2(A, B) = 0
  \implies A = B$). In 1-D, where the $0$-simplices are the singleton points of the finite
  configuration $P \subset \mathbb{R}$, any two distinct adjacent points $A < B$ in $P$ have no
  point of $P$ strictly in the open interval $(A, B)$, so $d_2(A, B) = 0$ even though $A \neq B$.
  Thus the 1-D $0$-simplex specialization of $d_2$ is not a semimetric (`Metric.IsSemimetric`).
- **Lean counterexample**:
  `Papers.arxiv_1803_04916.exists_triangularDistance_singletons_real_not_isSemimetric` in
  `Papers/arxiv_1803_04916/PointDistances.lean` constructs the 2-point configuration $P = \{0, 1\}
  \subset \mathbb{R}$ with $0$-simplices $\{\{0\}, \{1\}\}$ and proves $0 \neq 1$,
  $d_2(0, 1) = 0$, and $\neg\,\mathrm{Metric.IsSemimetric}\,d_2$ on $P$.
- **Formalized statement**:
  `Papers.arxiv_1803_04916.isSemimetric_triangularDistance` and
  `Papers.arxiv_1803_04916.isSemimetric_triangularDistance_on` in
  `Papers/arxiv_1803_04916/PointDistances.lean` establish the sharp condition under which $d_2$ is
  a semimetric on a point set $P$: every open segment between distinct points $x \neq y$ in $P$
  must intersect at least one simplex of the triangulation (which holds for triangulations in
  $d \ge 2$ where every edge/segment between distinct vertices enters at least one simplex, and
  fails for 1-D $0$-simplices whenever two distinct points are adjacent).

---

### 8. Appendix C, Propositions 2 and 3 (`b2.tex` lines 1352–1403)

- **Compiled source statement (`arXiv:1803.04916v2`, Appendix C, Definition 16 and Propositions 2–3, lines 1352–1403)**:
  Given a probability space $(\Omega, \mathcal{E}, P)$ and a family of mutually disjoint sets
  $\{B_i\}_{i \in I} \subset \mathcal{E}$ with $P(B_i) > 0$, let $\mathcal{E}_0 =
  \sigma(\{B_i\}_{i \in I})$ and define $P(A \mid \mathcal{E}_0)(\omega) = P(A \mid B_i)$ for
  $\omega \in B_i$. Proposition 2 states that
  $$\int_B P(A \mid \mathcal{E}_0)(\omega)\,P(d\omega) = \int_B \chi_A(\omega)\,P(d\omega)$$
  for all $B \in \mathcal{E}_0$ (arguing on line 1377 that any generic element of $\mathcal{E}_0$
  is a union of elements of $\{B_i\}_{i \in I}$), and Proposition 3 concludes that any
  $\mathcal{E}_0$-measurable $f_A : \Omega \to \mathbb{R}$ satisfying this integral identity on all
  $B \in \mathcal{E}_0$ equals $P(A \mid \mathcal{E}_0)$ everywhere on $\Omega$.
- **Note**:
  Because $\mathcal{E}_0 = \sigma(\{B_i\}_{i \in I})$ is closed under complements, the uncovered
  complement $S = (\bigcup_{i \in I} B_i)^c$ belongs to $\mathcal{E}_0$. When the family
  $\{B_i\}_{i \in I}$ does not cover $\Omega$ ($\bigcup_{i \in I} B_i \neq \Omega$), Definition 16
  leaves $P(A \mid \mathcal{E}_0)$ unspecified on $S$ (the formal indicator sum `partitionCondProb`
  evaluates to $0$ on $S$), so the integral identity in Proposition 2 fails on $S \in \mathcal{E}_0$
  whenever $P(A \cap S) > 0$ (for example, on $\mathrm{Fin}\,4$ with the uniform probability
  measure, $B_0 = \{0, 1\}$, and $A = \Omega$, we have $B_0^c = \{2, 3\} \in \mathcal{E}_0$ with
  $\int_{B_0^c} P(\Omega \mid \mathcal{E}_0)\,dP = 0 \neq 1/2 = \int_{B_0^c} \mathbf{1}_\Omega\,dP$),
  and Proposition 3's atom-wise proof only determines $f_A$ on $\bigcup_{i \in I} B_i$. Requiring
  the family $\{B_i\}_{i \in I}$ to be a covering partition ($\bigcup_{i \in I} B_i = \Omega$,
  together with countability of $I$ and Definition 16's $P(B_i) > 0$) restores both full-$\mathcal{E}_0$
  statements.
- **Formalized statement**:
  `Papers.arxiv_1803_04916.setIntegral_partitionCondProb_of_measurable_generateFrom` and
  `Papers.arxiv_1803_04916.eq_partitionCondProb_of_measurable_generateFrom_all` in
  `Papers/arxiv_1803_04916/ConditionalProbability.lean` prove Proposition 2 and global
  Proposition 3 under the explicit covering hypothesis `hB_cover : ⋃ i, B i = Set.univ` (alongside
  `[Countable I]` and `hB_nz : ∀ i, P.real (B i) ≠ 0`), while
  `Papers.arxiv_1803_04916.setIntegral_partitionCondProb_countable_biUnion` and
  `Papers.arxiv_1803_04916.eq_partitionCondProb_of_measurable_generateFrom` prove the
  countable-union integral identity and atom-wise uniqueness without assuming covering.

## Source & Attribution

- **Title**: On non-commutativity in quantum theory (II): toy models for non-commutative kinematics.
- **Author**: Luca Curcuraci (Department of Physics, University of Trieste & Istituto Nazionale di
  Fisica Nucleare, Trieste Section)
- **Copyright / Public Domain Dedication**: Dedicated to the public domain by the author (2018)
  under the CC0 1.0 Universal Public Domain Dedication
- **Source**: https://arxiv.org/abs/1803.04916 (formalized version: `arXiv:1803.04916v2`,
  `b2.tex`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: The work is provided "as-is", without warranties of any kind, as set
  forth in Section 4(b) of the CC0 1.0 Universal legal code
  (https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_1803_04916/*.lean`)
  and companion documentation (`README.md`) are an AI-generated formalization adapted from
  `arXiv:1803.04916v2`. No endorsement by or affiliation with the original author is implied.

## Mathematical Scope

All definitions, propositions, lemmas, and theorems in this formalization are verified in Lean 4
under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`), zero `sorry`s, and zero
external megatheorem axioms.

The paper studies two Kolmogorov probabilistic models of a point particle jumping across a
stochastically evolving discrete random space of $M$ points on the real line — Model A in discrete
time ($M$ independent random walks on a lattice $\mathbb{Z}_l$) and Model B in continuous time ($M$
independent 1-D Wiener processes) — and shows how removing the space process by conditioning at a
fixed time leads to an interference correction term in the law of total probability, an entropic
uncertainty relation between position and velocity, and a representation by non-commuting
self-adjoint operators on a common Hilbert space. It also includes three appendices on a quantum
ruler measurement model (Appendix A), semimetric distances on finite point configurations including
W. A. Wilson's 1931 semimetric metrization theorem, the nearest-neighbor greedy distance $d_1$, and
the triangular intersection distance $d_2$ (Appendix B), and measure-theoretic conditional
probability and disintegration (Appendix C).

Companion general topology infrastructure for W. A. Wilson's 1931 Condition II semimetric
metrization theorem is developed in `PaperLib.Topology.MetricSpace.WilsonSemimetric` and imported
directly by `Papers.arxiv_1803_04916.PointDistances`.

Statement discrepancies and clarifications in `arXiv:1803.04916v2` (Equations (3), (6), (18), (21),
Section 4.A Wiener covariance for $y \neq 0$, Appendix B 1-D $0$-simplex T-distance semimetricity,
and Appendix C Propositions 2, 3, and 4(iii)) are documented with compiling counterexamples and
amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`arXiv:1803.04916v2`) | Lean 4 Module | Main Formalized Content |
|:--- |:--- |:--- |
| Section 3.A: 1-D lattice $\mathbb{Z}_l$, random walk $S_N$, conditional binomial distribution (Eq. (3)), total walk probability (Eq. (4)), and space process $\mathbb{S}^A$ (Eqs. (5)–(6)) | `Papers/arxiv_1803_04916/RandomWalk.lean` | Lattice $\mathbb{Z}_l$, random walk `intRandomWalkPos`, binomial transition kernel `intBinomialWalkKernel`, inductive `Measure.pi` Bernoulli derivation (`prob_intRandomWalkPos_bernoulliPi_eq_intBinomialWalkKernel`), Eq. (3) discrepancy (`literalEq3Formula`, `_unshifted`, `_swapped`), Eq. (4) total probability over $\mathbb{Z}$ (`tsum_intRandomWalkTotalProb_eq_one`, `prob_intRandomWalkPos_total_eq_intRandomWalkTotalProb`), single- and two-time product laws for $\mathbb{S}^A$, and Eq. (6) double-product comparison (`exists_doubleProdEq6_ne_trueJoint`) |
| Sections 3.B–3.C: Model A particle process $\mathscr{P}_N = (X_N, V_N)$, Proposition 1, removal of space, and Theorem 1 | `Papers/arxiv_1803_04916/DiscreteModel.lean` | Particle position $X_N$ and velocity $V_N = X_{N+1} - X_N$, non-independence of both $X_N$ and $V_N$ from $\mathbb{S}^A_N$ (`discretePosition_non_indep`, `discreteVelocity_non_indep`), Proposition 1 ($P[V_N = c \mid X_N = a] = \alpha(a + c, a)$), Eq. (10) `prob_discreteVelocity_eq_tsum_transitionProb`, conditioned measure `condSpaceMeasure`, conditional Bayes symmetry, Theorem 1 interference decomposition `condProb_discreteVelocity_eq_tsum_add_velocityInterference`, summability and zero-sum conservation (`summable_velocityInterference`, `tsum_velocityInterference_eq_zero`), $[-1, 1]$ bounds, and an explicit $M = 2$ product-space witness (`exists_modelA_velocityInterference_ne_zero_and_noBayes`) |
| Section 3.D & discretized Section 4.C: Theorem 2, binary-entropy specialization, and discretized Model B EUR (Eq. (30)) | `Papers/arxiv_1803_04916/DiscreteEntropicUncertainty.lean` | Walk-step Shannon entropy $h_2(p_i)$, fiber entropy on general measurable spaces, mixture concavity, unconditional Model A entropic uncertainty relation ($H_{\mathbf{S}_N}(X_N) + H_{\mathbf{S}_N}(V_N) \ge D := \min_i h_2(p_i) > 0$, `entropic_uncertainty_modelA`, `entropic_uncertainty_modelA_canonical`), Eq. (18) discrepancy (`literalEq18Bound_lt_modelAEntropyBound`), and unconditional discretized Model B entropic uncertainty (`entropic_uncertainty_discretizedModelB`) |
| Sections 3.E & discretized 4.D: Finite-dimensional Hilbert space representation, Maassen–Uffink overlap bound (Eq. (21)), density-matrix trace expectations, quantum interference, and discretized Model B operators (Eq. (32)) | `Papers/arxiv_1803_04916/HilbertSpaceOperators.lean` | $M^2$-dimensional complex Hilbert spaces $\mathcal{H}(X_N)$ and $\mathcal{H}(V_N)$, unitary equivalence $\hat{U}$, self-adjoint observables `diagObservableOp` and `conjugatedObservableOp`, Born probabilities, Maassen–Uffink overlap bound, strict non-colinearity $\max_{x, v} \lvert\langle x \mid w_v \rangle\rvert < 1$, non-commutativity $[\hat{X}_N, \hat{V}_N] \neq 0$, Eq. (21) $\pi / 3$ rotation counterexample (`rotFin2PiDiv3_entropic_uncertainty`, `exists_rotFin2_maxBasisOverlap_gt_exp_neg_half_binEntropy`), trace expectation identity (`trace_rankOne_comp_conjugatedObservableOp_eq_sum_bornVelocityProb`), quantum interference bridge, and discretized Model B operator non-commutativity (`discretizedPositionOp`, `discretizedVelocityOp`) |
| Sections 4.D–4.E: Continuous-spectrum Hilbert-space operators on $L^2(\mathbb{R})$, shrinking-partition limit (Eq. (33)), Eq. (34) $[\hat{X}_t, \hat{V}_t] \neq 0$, and Hilbert-space Ehrenfest weak limit (Section 4.E) | `Papers/arxiv_1803_04916/ContinuousOperators.lean` | Canonical separable Hilbert space `ModelBL2` ($L^2(\mathbb{R}, \mathbb{C})$), spectral projections `spectralProjOp` and Eq. (33) shrinking-bin limit (`tendsto_re_inner_spectralProjOp_equalWidthBin_zero`), bounded continuous-spectrum position operator `boundedPositionOp` (self-adjoint, zero point spectrum on $\mathrm{ran}(\hat{P}_\Lambda)$, positive-density spectral points in `spectrum ℂ`), unbounded `LinearPMap` position operator `unboundedPositionOp` (symmetric, unbounded, zero point spectrum, compression $\hat{X}_t(\Lambda) = \hat{P}_\Lambda \hat{X}_t \hat{P}_\Lambda$), unitarily conjugated velocity operators `boundedVelocityOp` and `unboundedVelocityOp`, explicit unitary `parityMixUnitary`, bounded and Eq. (34) unbounded non-commutativity (`boundedPositionOp_boundedVelocityOp_ne_comm`, `unboundedPositionOp_unboundedVelocityOp_ne_comm`), and Hilbert-space Ehrenfest weak limit (`tendsto_re_inner_hilbertMeanVelocityOp_ehrenfest`) |
| Section 4.A & Section 4.C interval transitions: 1-D Wiener transition density, continuous space process $\mathbb{S}^B$ (Definition 7, Eq. (22)), and bridges to Mathlib Brownian motion | `Papers/arxiv_1803_04916/WienerSpace.lean` | 1-D Wiener Gaussian transition density `wienerTransitionDensity`, normalization to $1$, initial-distribution marginal probability, centered Wiener covariance $\mathrm{Cov}(W_t, W_s) = \min(t, s)$ and non-zero-start cross-moment discrepancy (`expectation_mul_add_isBrownianReal_ne_min_of_ne_zero`), `IsPreBrownianReal` and `IsBrownianReal` bridges, Definition 7 path space `WienerPathSpace` / `ContinuousSpaceProduct` and identity space process `continuousSpaceProcessId`, $M$-component product density `continuousSpaceDensity`, box-integral identities, and interval transition probability `wienerIntervalTransitionProb` |
| Sections 4.B–4.E: Model B continuous particle process $\mathscr{P}_t(t') = (X_t, V_t(t'))$, Theorem 3, signed-measure & Radon–Nikodym interference, shrinking-partition limit (Eq. (33)), and Ehrenfest weak limit | `Papers/arxiv_1803_04916/ContinuousModel.lean` | Continuous position $X_t$ and mean velocity $V_t(t') = (X_{t'} - X_t) / (t' - t)$, Theorem 3 disintegration defect `continuousInterferenceSetFn`, canonical `MeasureTheory.SignedMeasure` representation `continuousInterferenceSignedMeasure`, Radon–Nikodym density `continuousInterferenceRN` derived unconditionally via `ProbabilityTheory.condDistrib` (`contV1_of_condDistrib`) and via regular conditional probability kernels with Lebesgue density (`contV1_of_condDistrib_withDensity`), Lebesgue density ratio `continuousInterferenceDensity_ae_eq_joint_div`, bounded restrictions and `PartitionOutcome` discretizations, shrinking-bin limit $\lim_{N \to \infty} P[X_t\rvert_\Lambda \in \Delta_{N,k}^X] = 0$, and Ehrenfest difference-quotient weak limit |
| Section 2 & Appendix A: Quantum ruler detection probability (Eq. (35), Figure 4), support vanishing, and 1-D / 3-D Gaussian dense limits | `Papers/arxiv_1803_04916/QuantumRuler.lean` | Spin-flip detection probability `quantumRulerDetectionProb` and `quantumRulerDetectionProbDensity`, coordinate marginal factorization, vanishing outside support (`quantumRulerDetectionProb_eq_zero_of_support_subset`), Dirac localization, complex wave-function bridge `quantumRulerWaveDetectionProb`, $N$-fold product-Gaussian marginalization, and 1-D and 3-D (`Fin 3 → ℝ`) Gaussian dense-limit convergence (`tendsto_quantumRulerDetectionProbDensity_gaussian_denseLimit`, `tendsto_quantumRulerWaveDetectionProb_gaussian_denseLimit`, `tendsto_quantumRulerDetectionProb_gaussian_denseLimit_fin3`) |
| Appendix B: Semimetrics (Definition 11), Wilson's 1931 metrization theorem, NNG-distance $d_1$ (Figures 5–6), and T-distance $d_2$ (Figures 7–8) | `Papers/arxiv_1803_04916/PointDistances.lean` | Semimetric characterization, metric distances, and Wilson's Condition II semimetric metrization theorem (`wilson_semimetric_homeomorphic_metricSpace`); greedy nearest-neighbor chains, step count `nngStepCount`, symmetrized NNG-distance `nngDistance`, semimetric proof, Figure 6 asymmetry witness (`exists_nngStepCount_ne_comm`), and triangle-inequality violation (`exists_nngDistance_not_triangle`); open-segment triangular intersection distance `triangularDistance`, symmetry, subtype semimetric proofs (`isSemimetric_triangularDistance`, `isSemimetric_triangularDistance_on`), 1-D $0$-simplex specialization and definiteness counterexample (`exists_triangularDistance_singletons_real_not_isSemimetric`), and 8-vertex / 9-triangle Figure 8 violation (`exists_triangularDistance_figure8_violation`: $d_2(A, C) + d_2(C, B) = 2 < 5 = d_2(A, B)$) |
| Appendix C: Elementary and partition conditional probability, Propositions 2 & 3, conditional expectation (Definition 17), Proposition 4, regular conditional probabilities (Definition 19, Eq. (37)), Theorem 5, Theorem 6, and conditional density ratio (Eq. (36)) | `Papers/arxiv_1803_04916/ConditionalProbability.lean` | Elementary conditional probability `elemCondProb`, arbitrary pairwise-disjoint family `partitionCondProb` and `partitionCondExp`, $\mathcal{E}_0$-measurability (`measurable_partitionCondProb`, `measurable_partitionCondExp`), full-$\mathcal{E}_0$ set-integral identities (`setIntegral_partitionCondProb_of_measurable_generateFrom`, `setIntegral_partitionCondExp_of_measurable_generateFrom`), global uniqueness on $\mathcal{E}_0$ (Proposition 3, `eq_partitionCondProb_of_measurable_generateFrom_all`), sub-$\sigma$-algebra conditional expectation and pull-out / total-expectation / tower properties (Proposition 4), regular conditional probability kernel `IsRegularCondProbKernel`, existence and a.e. uniqueness via `ProbabilityTheory.condDistrib` (Theorem 5), disintegration of conditional expectation (Theorem 6), and a.e. conditional density ratio `condDensity_ae_eq_joint_div_marginal` |
