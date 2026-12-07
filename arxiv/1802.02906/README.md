# Improved Results on the Oscillation of the Modulus of the Rudin–Shapiro Polynomials (`arXiv:1802.02906v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`,
`Classical.choice`, and `Quot.sound`) of Tamás Erdélyi, *Improved results on the oscillation of the
modulus of the Rudin-Shapiro polynomials on the unit circle*
(`main.tex` from [`arXiv:1802.02906v2`](https://arxiv.org/abs/1802.02906v2),
posted September 20, 2018, manuscript dated September 12, 2018; *Proceedings of the American
Mathematical Society*, publication date 2023-04-07, DOI `10.1090/proc/14490`).

## Formalization Notes

All references below are to the compiled AmSTeX source `main.tex`
([`arXiv:1802.02906v2`](https://arxiv.org/abs/1802.02906v2), posted September 20, 2018,
manuscript dated September 12, 2018; published in *Proceedings of the American Mathematical
Society*, DOI `10.1090/proc/14490`).

### Statement Discrepancies with Lean Counterexamples

#### 1. Missing sign $(-1)^{k-1}$ in the reversal identity (Section 1, line 117)

- **Source text**: Line 117 writes
  $$Q_k(-z) = P_k^*(z) = z^{n-1} P_k(1/z), \qquad z \in \partial D \quad (n = 2^k).$$
- **Note**: For $k = 0$ and all odd $k \ge 1$, the factor $(-1)^{k-1}$ equals $+1$ and
  the stated equality holds. For every even $k = 2m \ge 2$, however, the exact identity carries
  a minus sign:
  $$Q_k(-z) = (-1)^{k-1} z^{2^k - 1} P_k(z^{-1}).$$
  In particular, at $k = 2$ and $z = 1$, $P_2(X) = 1 + X + X^2 - X^3$ and
  $Q_2(X) = 1 + X - X^2 + X^3$, so $Q_2(-1) = -2$ whereas $1^3 P_2(1) = +2$. Equation (1.2) on
  line 119, $|Q_k(-z)| = |P_k(z)|$, is unaffected by the sign factor and holds for all $k \ge 0$.
- **Counterexamples & repair ([`LittlewoodRudinShapiro.lean`](Papers/arxiv_1802_02906/LittlewoodRudinShapiro.lean))**:
  - `Papers.arxiv_1802_02906.erratum_reversal_counterexample_values` and
    `Papers.arxiv_1802_02906.erratum_reversal_counterexample` ($k = 2, z = 1$);
  - `Papers.arxiv_1802_02906.erratum_reversal_fails_all_even_pos` (failure at $z = 1$ for all
    $k = 2m \ge 2$);
  - `Papers.arxiv_1802_02906.erratum_reversal_repaired` (exact signed identity for all $k \ge 1$,
    proved from `Polynomial.eval_rudinShapiroQ_neg_eq_pow_eval_inv`).

#### 2. Missing Jordan-measurability (null-boundary) hypothesis in Conjecture 1.2 (Section 1, line 149)

- **Source text**: Conjecture 1.2 (lines 141–150) asserts
  $$\lim_{k \to \infty} m\!\left(\left\{t \in K : \frac{P_k(e^{it})}{\sqrt{2^{k+1}}} \in E\right\}\right) = \lim_{k \to \infty} m\!\left(\left\{t \in K : \frac{Q_k(e^{it})}{\sqrt{2^{k+1}}} \in E\right\}\right) = 2 m(E)$$
  *"for any measurable set $E \subset D := \{z \in \mathbb{C} : |z| < 1\}$."*
- **Note**: As is standard in weak-convergence and equidistribution theory (including
  Rodgers's theorem [R-16]), the limit holds for every Jordan-measurable subset $E \subseteq D$
  (i.e., with $\mathrm{vol}(\partial E) = 0$), and does not hold for arbitrary Borel-measurable
  subsets of $D$: taking $E \subseteq D$ to be the union of the smooth unit-circle image curves
  $\{P_k(e^{it}) / \sqrt{2^{k+1}} : t \in \mathbb{R}\}$ and
  $\{Q_k(e^{it}) / \sqrt{2^{k+1}} : t \in \mathbb{R}\}$ over all $k \in \mathbb{N}$ intersected
  with $D$ gives a Borel-measurable subset of two-dimensional Lebesgue measure $0$ whose preimage
  on $K = \mathbb{R}/2\pi\mathbb{Z}$ (and on $[0, 2\pi)$) under both normalized polynomials has
  full one-dimensional measure $2\pi$ for every $k \in \mathbb{N}$ (and therefore does not converge
  to $2\,\mathrm{vol}(E) = 0$).
- **Counterexamples & repair ([`MontgomeryConjecture.lean`](Papers/arxiv_1802_02906/MontgomeryConjecture.lean))**:
  - `Papers.arxiv_1802_02906.erratum_conjecture_1_2_counterexample_addCircle` (and
    `Polynomial.exists_measurableSet_subset_ball_not_tendsto_montgomery`);
  - `Papers.arxiv_1802_02906.not_conjecture_1_2_literal_addCircle` and
    `Papers.arxiv_1802_02906.not_conjecture_1_2_literal_Ico`;
  - `Papers.arxiv_1802_02906.conjecture_1_2_repaired` (and
    `conjecture_1_2_{addCircle,Ico}_{P,Q}{,_ennreal}`) under
    `MeasureTheory.volume (frontier E) = 0`.

#### 3. Omitted $k \ge 2$ condition in Theorem 2.1's "Moreover" clause and Lemma 3.1 (Sections 2–3, lines 165–166 and 180)

- **Source text**: Theorem 2.1 (lines 163–167) states that $R_k(t) = n$ has at least $n/4 + 1$
  distinct zeros in $K$, and adds: *"Moreover, with the notation $t_j := 2\pi j / n$, there are
  at least $n/2 + 2$ values of $j \in \{0, 1, \ldots, n - 1\}$ for which the interval
  $[t_j, t_{j+1}]$ has at least one zero of the equation $R_k(t) = n$."* Similarly, Lemma 3.1
  (line 180) writes *"Let $n \ge 2$ be an integer, $n := 2^k$"* while evaluating $P_{k-2}(z_j)$ and
  $Q_{k-2}(z_j)$.
- **Note**: While the global lower bound $n/4 + 1$ in Theorem 2.1 holds for every
  $k \ge 0$, the dyadic-interval bound $n/2 + 2$ requires $k \ge 2$ (as stated at the beginning of
  the proof on line 191): for $k \in \{0, 1\}$, there are only $n = 2^k < 2^k / 2 + 2$ dyadic
  intervals $[t_j, t_{j+1}]$ ($0 \le j \le n - 1$) in total ($1 < 2.5$ at $k = 0$ and $2 < 3$ at
  $k = 1$). Likewise, $P_{k-2}$ and $Q_{k-2}$ in Lemma 3.1 require $k \ge 2$ ($n \ge 4$), since
  $k - 2 = -1 \notin \mathbb{N}$ when $k = 1$ ($n = 2$).
- **Counterexamples & repair ([`DyadicNodes.lean`](Papers/arxiv_1802_02906/DyadicNodes.lean), [`MeanLevelZeros.lean`](Papers/arxiv_1802_02906/MeanLevelZeros.lean))**:
  - `Papers.arxiv_1802_02906.theorem_2_1_intervals_false_of_lt_two`,
    `Papers.arxiv_1802_02906.not_theorem_2_1_intervals_one`, and
    `Papers.arxiv_1802_02906.not_lemma_3_1_odd_one`;
  - `Papers.arxiv_1802_02906.theorem_2_1_intervals_P`,
    `Papers.arxiv_1802_02906.theorem_2_1_intervals_Q`, and
    `Papers.arxiv_1802_02906.lemma_3_1` (assuming `2 ≤ k`);
  - `Papers.arxiv_1802_02906.theorem_2_1_zeros_P`,
    `Papers.arxiv_1802_02906.theorem_2_1_zeros_Q`,
    `Papers.arxiv_1802_02906.theorem_2_1_zeros_Ico_P`, and
    `Papers.arxiv_1802_02906.theorem_2_1_zeros_Ico_Q` (for all `k : ℕ`).

#### 4. Omitted $\eta \ne 0$ restriction and sign in intermediate steps of Theorem 2.2's proof (Section 4, lines 242–246)

- **Source text**: In the proof of Theorem 2.2 (lines 222–248), line 225 reduces to $\eta > 0$
  (remarking that $\eta = 0$ is contained in Theorem 2.1), after which line 242 states that *"for
  every $\eta \in (-1/2, 1/2)$ the number of distinct zeros of $|R_k(t) - n| = |\eta|n$ in $K$ is
  exactly twice the number of distinct zeros of $R_k(t) = (1 + \eta)n$ in $K$,"* and lines 243–247
  assert at least
  $$\frac{1}{2}\bigl(m - (1 + \varepsilon)\eta n\bigr) \ge (1/2 - |\eta| - \varepsilon)n/2$$
  distinct values of $\nu \in \{1, 2, \ldots, m\}$ for which $R_k(t) - n = \eta n$ has a zero in
  the **open** dyadic interval $(t_{j_\nu}, t_{j_\nu + 1})$ *"for every $\eta \in (-1/2, 1/2)$."*
- **Note**: At $\eta = 0$, the two equations $|R_k(t) - n| = 0$ and $R_k(t) = n$ coincide
  (so their zero counts on $K$ are equal and positive rather than differing by a factor of $2$),
  and at $k = 2$, $|P_2(e^{it})|^2 = 4 + 8 \cos t \sin^2 t$ has all four of its level-$4$ zeros at
  the dyadic endpoints $\{0, \pi/2, \pi, 3\pi/2\}$ and none in any open dyadic interval
  $(t_j, t_{j+1})$. In addition, for $\eta < 0$, line 244 requires $|\eta|$ in place of $\eta$
  (matching line 233). Theorem 2.2 itself holds unconditionally for all $\eta \in (-1/2, 1/2)$ by
  applying Theorem 2.1 at $\eta = 0$ and the antipodal open-interval argument for $\eta \ne 0$.
- **Counterexamples & repair ([`ModulusOscillation.lean`](Papers/arxiv_1802_02906/ModulusOscillation.lean))**:
  - `Papers.arxiv_1802_02906.not_ncard_abs_sub_eq_two_mul_zero` and
    `Papers.arxiv_1802_02906.no_open_dyadic_zero_rsModSqP_two` ($k = 2, \eta = 0$);
  - `Papers.arxiv_1802_02906.ncard_abs_sub_eq_two_mul_ncard_level_P`,
    `Papers.arxiv_1802_02906.ncard_abs_sub_eq_two_mul_ncard_level_Q`,
    `Papers.arxiv_1802_02906.theorem_2_2_open_intervals_P`, and
    `Papers.arxiv_1802_02906.theorem_2_2_open_intervals_Q` (assuming `η ≠ 0`);
  - `Papers.arxiv_1802_02906.theorem_2_2_zeros_P`,
    `Papers.arxiv_1802_02906.theorem_2_2_zeros_Q`,
    `Papers.arxiv_1802_02906.theorem_2_2_zeros_Ico_P`, and
    `Papers.arxiv_1802_02906.theorem_2_2_zeros_Ico_Q` (for all `η` with `|η| < 1 / 2`).

### Minor Typographical Notes

- **Line 127**: $2^{k+1)/2}$ omits an opening parenthesis for $2^{(k+1)/2}$.
- **Lines 201, 214, 217, 227**: the index range is written $\nu = 0, 1, \ldots, m$ alongside
  $0 \le j_1 < j_2 < \cdots < j_m \le n - 1$ ($\nu = 1, \ldots, m$, as written on lines 233, 236,
  and 245).
- **Lines 208 and 211**: minor parenthesis slips in $(4(R_{k-2}(t_{j_\nu})) - n/4)$ and
  $(|n - |P_k(e^{it_{j_\nu}})|^2)$.

## Source & Attribution

- **Title**: *Improved results on the oscillation of the modulus of the Rudin-Shapiro polynomials on the unit circle*
- **Author(s)**: Tamás Erdélyi
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1802.02906v2 (`arXiv:1802.02906v2`, posted September 20, 2018, manuscript dated September 12, 2018); DOI: https://doi.org/10.1090/proc/14490; *Proceedings of the American Mathematical Society*
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized source scope**: Every mathematical definition, identity, conjecture, lemma, and
  theorem in the compiled AmSTeX body of `main.tex` (`arXiv:1802.02906v2`, lines 1–350
  through `\enddocument`), including complete proofs from first principles of B. Rodgers's
  resolutions of Saffari's Conjecture 1.1 and Montgomery's Conjecture 1.2, Lemma 3.1, Theorem 2.1,
  Theorem 2.2, and the subsumption of the earlier $A n^{0.5394282}$ oscillation bound for
  $|\eta| \le 2^{-11}$. Introductory historical background remarks citing Beller–Newman [BN-73]
  ($M_0(f_n) \ge \sqrt{n} - c / \log n$) and Littlewood's general trigonometric zero theorem [L-66]
  are external literature context not proved in the paper.
- **Statement discrepancies**: Four subtle index, sign, or regularity discrepancies in the source
  text are documented with compiling counterexamples and sharp amended theorems in
  `## Formalization Notes`.

## Section-to-Module Mapping

All paper declarations live inside `namespace Papers.arxiv_1802_02906`:

| Paper Section | Compiled Source Lines | Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Sec. 1 ($M_q$, $M_\infty$, $M_0$, Jensen formula) | `main.tex:60–77` | [`CircleMeans.lean`](Papers/arxiv_1802_02906/CircleMeans.lean) | `circleLqMean`, `circleSupMean`, `isGreatest_circleSupMean`, `tendsto_circleLqMean_atTop_circleSupMean`, `circleMahlerMeasure`, `circleMahlerMeasure_eq_exp_integral`, `mahlerMeasure_eq_prod_roots_Icc` |
| Sec. 1 (Hardy–Littlewood–Pólya $q \to 0^+$ limit) | `main.tex:63–69` | [`MahlerCircleMeans.lean`](Papers/arxiv_1802_02906/MahlerCircleMeans.lean) | `circleMahlerMeasure_le_circleLqMean`, `tendsto_circleLqMean_nhdsGT_zero_circleMahlerMeasure`, `tendsto_circleLqMean_nhdsGT_zero_of_measurableOn_sphere`, `tendsto_circleLpNorm_nhdsGT_zero_mahlerMeasure` |
| Sec. 1 ($\mathcal{P}_n^c$, $\mathcal{T}_n$, $\mathcal{L}_n \subset \mathcal{K}_n$, eqs. (1.1)–(1.2)) | `main.tex:78–120` | [`LittlewoodRudinShapiro.lean`](Papers/arxiv_1802_02906/LittlewoodRudinShapiro.lean) | `IsRealTrigPoly`, `ncard_zeros_Ico_le_two_mul_of_isRealTrigPoly`, `isRealTrigPoly_norm_eval_exp_sq`, `IsLittlewoodClass`, `mahlerMeasure_le_circleLpNorm_two_eq_sqrt`, `isLittlewoodClass_rudinShapiroP`, `norm_eval_rudinShapiroP_le_sqrt_two_mul`, `eq_1_1_step`, `eq_1_1`, `eq_1_2`, `erratum_reversal_repaired`, `erratum_reversal_counterexample` |
| Sec. 1 (Conjecture 1.1: Saffari's conjecture) | `main.tex:120–139` | [`SaffariConjecture.lean`](Papers/arxiv_1802_02906/SaffariConjecture.lean) | `saffari_circleLpNorm_eq`, `saffari_circleLqMean_eq`, `saffari_isEquivalent_P`, `saffari_isEquivalent_Q`, `conjecture_1_1_lq`, `conjecture_1_1_circleLqMean`, `conjecture_1_1_distribution` |
| Sec. 1 (Conjecture 1.1: moment/distribution equivalence) | `main.tex:128–135` | [`SaffariEquivalence.lean`](Papers/arxiv_1802_02906/SaffariEquivalence.lean) | `tendsto_rpow_average_iff_tendsto_volume_Icc`, `circleLpNorm_isEquivalent_iff_tendsto_volume_addCircle`, `conjecture_1_1_equiv_P`, `conjecture_1_1_equiv_Q`, `conjecture_1_1_equiv`, `conjecture_1_1_circleLqMean_equiv` |
| Sec. 1 (Conjecture 1.2: Montgomery's conjecture) | `main.tex:140–153` | [`MontgomeryConjecture.lean`](Papers/arxiv_1802_02906/MontgomeryConjecture.lean) | `conjecture_1_2_addCircle_P`, `conjecture_1_2_addCircle_Q`, `conjecture_1_2_Ico_P`, `conjecture_1_2_Ico_Q`, `conjecture_1_2_repaired`, `conjecture_1_2_ball_witness`, `conjecture_1_2_annulus_witness`, `conjecture_1_2_rect_witness`, `erratum_conjecture_1_2_counterexample_addCircle` |
| Secs. 2–4 ($R_k$, dyadic nodes, Lemma 3.1, eqs. (4.2)–(4.3)) | `main.tex:156, 180–186, 202–214` | [`DyadicNodes.lean`](Papers/arxiv_1802_02906/DyadicNodes.lean) | `rsModSqP`, `rsModSqQ`, `rsModSqPCircle`, `rsModSqQCircle`, `dyadicAngle`, `dyadicNode`, `lemma_3_1_even`, `lemma_3_1_odd`, `lemma_3_1`, `not_lemma_3_1_odd_one`, `dyadic_product_identity_P`, `dyadic_product_identity_Q` |
| Secs. 2 & 4 (Theorem 2.1 and Proof) | `main.tex:163–167, 190–220` | [`MeanLevelZeros.lean`](Papers/arxiv_1802_02906/MeanLevelZeros.lean) | `dyadic_tuple_signChanges_P_le`, `goodDyadicIndicesP`, `dyadicZeroIntervalsP`, `theorem_2_1_intervals_P`, `theorem_2_1_intervals_Q`, `theorem_2_1_zeros_P`, `theorem_2_1_zeros_Q`, `theorem_2_1_zeros_Ico_P`, `theorem_2_1_zeros_ncard_P`, `theorem_2_1_zeros_encard_P`, `theorem_2_1_intervals_false_of_lt_two` |
| Secs. 2 & 4 (Theorem 2.2 and Proof) | `main.tex:157–161, 169–172, 222–248` | [`ModulusOscillation.lean`](Papers/arxiv_1802_02906/ModulusOscillation.lean) | `antipodal_norm_sq_P`, `ncard_abs_sub_eq_two_mul_ncard_level_P`, `not_ncard_abs_sub_eq_two_mul_zero`, `theorem_2_2_open_intervals_P`, `theorem_2_2_open_intervals_Q`, `theorem_2_2_zeros_P`, `theorem_2_2_zeros_Q`, `theorem_2_2_zeros_ncard_P`, `exists_pos_const_subsumes_ac18_bound`, `no_open_dyadic_zero_rsModSqP_two` |

## Supporting Reusable Infrastructure (`PaperLib`)

The paper's equidistribution inputs are developed under standard Lean axioms in
`PaperLib/Analysis/Polynomial/RudinShapiro/`:

- `Basic.lean` & `DyadicSpectrum.lean`: unimodular polynomials (`Polynomial.IsUnimodularPoly`),
  complex Rudin–Shapiro polynomials (`Polynomial.rudinShapiroP`, `Polynomial.rudinShapiroQ`),
  signed reversal-negation symmetries, normalized circle functions (`Polynomial.rudinShapiroNormP`,
  `Polynomial.rudinShapiroNormQ`), dyadic Fourier vanishing, and level-set root bounds.
- `HomogeneousRigidity.lean` & `BihomogeneousRigidity.lean`: homogeneous and bihomogeneous Laurent
  functional-equation rigidity and finite-dimensional Hilbert contraction iteration.
- `BombieriWalsh.lean`, `TransferOperator.lean` & `MixedMoments.lean`: Bombieri-weighted bihomogeneous
  Hilbert spaces, Walsh substitution unitarity, Rodgers's transfer-operator contraction and
  eigenvector classification, and Rodgers's mixed-moment convergence theorem.
- `ContinuousEquidistribution.lean`, `SaffariDistribution.lean` & `MontgomeryDistribution.lean`:
  complex Stone–Weierstrass unit-disk equidistribution, Saffari's $L^q$-mean and uniform
  squared-modulus distribution theorems, and Montgomery's equidistribution theorem for
  Jordan-measurable subsets of the open unit disk.
