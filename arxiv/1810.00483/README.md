# Mean values of arithmetic functions in short intervals and in arithmetic progressions in the large-degree limit

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ofir Gorodetsky's paper *"Mean values of arithmetic functions in short intervals and in arithmetic progressions in the large-degree limit"* (`arXiv:1810.00483v2`), proving uniform short-interval and arithmetic-progression mean-value and variance bounds for arbitrary factorization functions over $\mathbb{F}_q[T]$, together with large-degree asymptotic equivalences for degree-$d$ divisor indicators and Hooley's $\Delta_q$ function.

## Formalization Notes

The notes below record minor statement discrepancies encountered while formalizing `MeanValue.tex` (`arXiv:1810.00483v2`), together with the corresponding Lean 4 counterexamples and formalized statements in `namespace Papers.arxiv_1810_00483`.

---

### 1. Short-Interval Norm Bound in Section 1.1 (`MeanValue.tex`, lines 113–117)

- **Source text** (`MeanValue.tex`, `arXiv:1810.00483v2`, Section 1.1, lines 113–117):
  > A short interval of size $q^{h+1}$ around $f_0 \in \mathbb{F}_q[T]$ is the subset
  > $$I(f_0, h) := \{ f \in \mathbb{F}_q[T] : \|f - f_0\| \le q^{h+1} \} = \{ f \in \mathbb{F}_q[T] : \deg(f - f_0) \le h \},$$
  > where $\|f\| := |\mathbb{F}_q[T]/(f)| = q^{\deg(f)}$ for $f \neq 0$ and $\|0\| := 0$.
- **Note**: Because $\|g\| = q^{\deg(g)}$ for $g \neq 0$ (and $\|0\| = 0$), the degree condition $\deg(f - f_0) \le h$ — which has cardinality $q^{h+1}$ and is used throughout Sections 3.2 and 4 via fixing the top $n - h - 1$ next-to-leading coefficients — is equivalent to $\|f - f_0\| \le q^h$ (or strictly $\|f - f_0\| < q^{h+1}$). The polynomial $f = f_0 + T^{h+1}$ satisfies $\|f - f_0\| = q^{h+1} \le q^{h+1}$ while $\deg(f - f_0) = h + 1 > h$.
- **Lean formalization & counterexample**: `shortIntervalPoly` and `shortInterval` (`Papers/arxiv_1810_00483/Defs.lean`) are defined by `f - f₀ = 0 ∨ (f - f₀).natDegree ≤ h` (giving exact cardinality `|Fq| ^ (h + 1)` in `card_shortInterval`), accompanied by the norm characterizations `mem_shortIntervalPoly_iff_polyNorm_le` (`polyNorm (f - f₀) ≤ |Fq| ^ h`) and `mem_shortIntervalPoly_iff_polyNorm_lt` (`polyNorm (f - f₀) < |Fq| ^ (h + 1)`), and the counterexample `Papers.arxiv_1810_00483.not_polyNorm_le_succ_iff_degree_le` valid over every finite field `Fq` and every `h : ℕ`.

---

### 2. $\limsup$ vs. $\liminf$ in Corollaries 1.4 and 1.5 (`MeanValue.tex`, Section 1.3, lines 185–191 & 217–227)

- **Source text** (`MeanValue.tex`, `arXiv:1810.00483v2`, Section 1.3):
  - Corollary 1.4 (lines 185–191): states that as $n \to \infty$, $\sum_{f \in I(f_0, h),\, \text{$f$ has a divisor of degree $d$}} 1 \sim q^{h+1} H_q(n, d) / q^n$ uniformly in $d$, *"as long as $\limsup_{n \to \infty} \frac{h}{n} > 1/2$."*
  - Corollary 1.5, first part (lines 217–222): states that as $n \to \infty$, $\langle \Delta_q \rangle_{I(f_0, h)} \sim \langle \Delta_q \rangle_{\mathcal{M}_n}$ *"as long as $\limsup_{n \to \infty} \frac{h}{n} > 1/2$."* (By contrast, the arithmetic-progression part in lines 223–227 writes $\limsup_{n \to \infty} \frac{\deg(M)}{n} < 1/2$, which uniformly bounds $\deg(M)/n$ away from $1/2$ for all large $n$.)
- **Note**: In Section 1.2 (line 145), $\limsup_{n \to \infty} (h + 1)/n > 1/2$ characterizes when Theorem 1.1 is non-trivial along an infinite subsequence of degrees $n$. However, asymptotic equivalence $A(n) \sim B(n)$ as $n \to \infty$ requires $A(n) / B(n) \to 1$ along the entire sequence of degrees $n$. Taking $h(n) = 0$ when $3 \mid n$ and $h(n) = n - 1$ otherwise (so $0 \le h(n) \le n - 1$ for all $n \ge 1$ and $\limsup_{n \to \infty} h(n) / n = 1 > 1/2$), along $n = 3k$:
  - Over $\mathbb{F}_2$ with $d = 2$ and $f_0(n) = T^n + T^{n-3} + T^3$ for $6 \le n$ with $3 \mid n$, both elements of $I(f_0(n), 0) = \{f_0(n), f_0(n) + 1\}$ have a degree-$2$ divisor ($T^2 \mid f_0(n)$ and $T^2 + T + 1 \mid f_0(n) + 1$), giving short-interval sum $2$, whereas $2^{h(n)+1} H_2(n, 2) / 2^n = 2 H_2(n, 2) / 2^n \le 31 / 16$.
  - Over $\mathbb{F}_3$ with $f_0(3k) = T^k (T - 1)^k (T - 2)^k$, the center polynomial satisfies $\Delta_3(f_0(3k)) \ge (\lfloor k/2 \rfloor + 1)^2$, so $\langle \Delta_3 \rangle_{I(f_0(3k), 0)} \ge \frac{1}{3}(\lfloor k/2 \rfloor + 1)^2$ grows quadratically in $n = 3k$ while $\langle \Delta_3 \rangle_{\mathcal{M}_n} \le \langle d_2 \rangle_{\mathcal{M}_n} = n + 1$ grows at most linearly.
- **Lean formalization & counterexamples**:
  - Compiling counterexamples under all standing assumptions (`Fq = ZMod 2` and `Fq = ZMod 3`, `f₀ n ∈ monicOfDeg Fq n`, `∀ n ≥ 1, h n ≤ n - 1`, `limsup (h n / n) = 1 > 1/2`):
    - `Papers.arxiv_1810_00483.not_hasDivisorOfDeg_asymptotic_of_limsup` (`Papers/arxiv_1810_00483/DivisorBounds.lean`)
    - `Papers.arxiv_1810_00483.not_hooleyDelta_shortInterval_asymptotic_of_limsup` (`Papers/arxiv_1810_00483/DivisorBounds.lean`)
  - Repaired short-interval asymptotic corollaries under `1 / 2 < Filter.liminf (fun n ↦ (h n : ℝ) / (n : ℝ)) Filter.atTop` (parallel to `Filter.limsup (fun n ↦ ((M n).natDegree : ℝ) / (n : ℝ)) Filter.atTop < 1 / 2` in the arithmetic-progression part):
    - `Papers.arxiv_1810_00483.isEquivalent_sum_shortInterval_hasDivisorOfDeg` (`Papers/arxiv_1810_00483/MainResults.lean`)
    - `Papers.arxiv_1810_00483.isEquivalent_card_shortInterval_hasDivisorOfDeg` (`Papers/arxiv_1810_00483/MainResults.lean`)
    - `Papers.arxiv_1810_00483.isEquivalent_meanValue_shortInterval_polyHooleyDelta` (`Papers/arxiv_1810_00483/MainResults.lean`)

---

## Source & Attribution

- **Title**: *Mean values of arithmetic functions in short intervals and in arithmetic progressions in the large-degree limit*
- **Author(s)**: Ofir Gorodetsky
- **Copyright**: Copyright © 2018 Ofir Gorodetsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1810.00483 (`arXiv:1810.00483v2`); DOI: https://doi.org/10.1112/mtk.12032; *Mathematika* 66 (2020), no. 2, 373–394
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, theorem, corollary, and diagram example in `MeanValue.tex` (`arXiv:1810.00483v2`, Sections 1–6) is formalized unconditionally under standard Lean axioms inside `namespace Papers.arxiv_1810_00483`, building on the Hayes congruence-monoid, character-orthogonality, Hayes $L$-function, and unconditional Weil–Rhin Riemann Hypothesis infrastructure in `PaperLib.NumberTheory.FunctionField.{HayesCharacter,HayesLFunction,HayesWeilRH}`.

- **Statement notes**: see `## Formalization Notes` for documented statement discrepancies in Section 1.1 (short-interval norm inequality) and Section 1.3 ($\limsup$ vs. $\liminf$ in Corollaries 1.4 and 1.5), backed by compiling finite-field counterexamples.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `PaperLib/NumberTheory/FunctionField/HayesCharacter.lean` | Reusable Hayes congruence monoid `Polynomial.MonicModHayes`, unit characterization and cardinality $q^\ell \Phi(M)$, `Polynomial.HayesCharacter`, short-interval/Dirichlet decomposition, and character orthogonality |
| `PaperLib/NumberTheory/FunctionField/HayesLFunction.lean` | Formal $L$-series `Polynomial.hayesLSeries`, polynomial truncation `Polynomial.hayesLPoly`, Euler product, and logarithmic derivative identity |
| `PaperLib/NumberTheory/FunctionField/HayesWeilRH.lean` | Unconditional Weil–Rhin Riemann Hypothesis (`PaperLib.Polynomial.norm_inv_root_hayesLPoly_eq_one_or_sqrt`) and inverse-root factorization (`PaperLib.Polynomial.hayesLPoly_eq_prod_and_norm_mem`) under standard Lean axioms |
| `Papers/arxiv_1810_00483/PolyTypes.lean` | `MonicPoly`, `monicOfDeg`, extended factorization types `ExtFactType`, `polyFactType`, `polyDegreePart`, and `monicPolyFactTypePartitionEquiv` |
| `Papers/arxiv_1810_00483/Defs.lean` | `IsFactorizationFunction`, `evalOnFactType`, `factTypeInd`, `polyVonMangoldt`, `polyMoebius`, `polySquarefreeInd`, `polyDivisorCountFunc`, `hasDivisorOfDegInd`, `countWithDivisorOfDeg`, `polyHooleyDelta`, `shortInterval`, `monicCoprimePolys`, `arithProg`, `meanValue`, `maxNormOn`, `degreeSum` |
| `Papers/arxiv_1810_00483/BrickTabloids.lean` | `BrickTabloid`, Figure 1 verification (`card_brickTabloid_fig1`, `weights_brickTabloid_fig1`, `brickTabloidTotalWeight_fig1`), Eğecioğlu–Remmel transition formula `msymm_eq_sum_connCoeff_psumPart`, and Lemma 5.3 (`sum_brickTabloidTotalWeight_le_sum_choose`) |
| `Papers/arxiv_1810_00483/AnalyticLemmas.lean` | `permExpect`, `cycleWeightProd`, Lemma 5.4 (`permExpect_cycleWeightProd_eq_coeff`), `rescale_permExpect_cycleWeightProd_eq`, Lemma 5.5 (`sum_divisors_two_pow_mul_rpow_le`, `sum_divisorsAntidiagonal_lt_two_pow_mul_pow_le`), Lemma 5.6 (`sum_divisorsAntidiagonal_ne_two_pow_mul_pow_le_set`, `sum_divisorsAntidiagonal_gt_one_lt_two_pow_mul_pow_add_le`), and Lemma 5.7 (`sum_choose_three_le`) |
| `Papers/arxiv_1810_00483/GenFuncBounds.lean` | `genFuncZ`, `paperGenFuncZ20` (Lemma 5.8 with $c_1 = c_2 = 20$), `paperGenFuncZ` ($c_1 = c_2 = 10$), and binomial, saddle-point, and uniform subexponential coefficient bounds |
| `Papers/arxiv_1810_00483/DivisorBounds.lean` | Symmetry and Cauchy–Schwarz lower bound $H_q(n, d) \ge q^n / (8n)$, sub-power divisor and Hooley $\Delta_q$ bounds, $\langle \Delta_q \rangle \ge 1$, and $\limsup$ counterexamples |
| `Papers/arxiv_1810_00483/HayesCharacters.lean` | `hayesEval`, `genArithProg`, `finsetVariance`, Lemma 3.2 (`lemshort_indicator`, `sum_genArithProg_eq_meanValue_add`, `finsetVariance_sum_genArithProg`), Lemma 5.1 (`degreeSum_hayesEval_mul_factTypeInd_eq_prod`), and Lemma 5.2 (`degreeSum_factTypeOfPartition_eq_aeval_msymm`) |
| `Papers/arxiv_1810_00483/ExpSumBound.lean` | Lemma 3.1 (`norm_sum_irreducibles_hayesEval_le`), Section 6 generating-series majorization, and Theorem 2.1 (`norm_degreeSum_mul_hayesEval_le_choose`, `norm_degreeSum_mul_hayesEval_le_choose_twenty`, `exists_norm_degreeSum_mul_hayesEval_le_subexp`) |
| `Papers/arxiv_1810_00483/MainResults.lean` | Main mean-value and variance theorems (Theorems 1.1–1.3), asymptotic equivalences for `hasDivisorOfDegInd` and `polyHooleyDelta` (Corollaries 1.4–1.5), and non-vacuity witnesses over `ZMod 2` and `ZMod 3` |

## Principal Theorem Map (`namespace Papers.arxiv_1810_00483`)

- **Theorem 1.1 (Section 1.2)**: `exists_norm_meanValue_shortInterval_sub_le`
- **Theorem 1.2 (Section 1.2)**: `exists_norm_meanValue_arithProg_sub_le`
- **Theorem 1.3 (Section 1.2)**: `exists_variance_shortInterval_le`, `exists_finsetVariance_shortInterval_le`, `exists_variance_arithProg_le`, `exists_finsetVariance_arithProg_le`
- **Corollary 1.4 (Section 1.3)**: `exists_norm_sum_shortInterval_hasDivisorOfDegInd_sub_le`, `isEquivalent_sum_shortInterval_hasDivisorOfDeg`, `isEquivalent_card_shortInterval_hasDivisorOfDeg` (with $\limsup$ counterexample `not_hasDivisorOfDeg_asymptotic_of_limsup`)
- **Corollary 1.5 (Section 1.3)**: `isEquivalent_meanValue_shortInterval_polyHooleyDelta`, `isEquivalent_meanValue_arithProg_polyHooleyDelta` (with $\limsup$ counterexample `not_hooleyDelta_shortInterval_asymptotic_of_limsup`)
- **Theorem 2.1 (Section 2)**: `norm_degreeSum_mul_hayesEval_le_choose` (sharper constant $10$), `norm_degreeSum_mul_hayesEval_le_choose_twenty` (paper constant $20$), `exists_norm_degreeSum_mul_hayesEval_le_subexp`
- **Lemma 3.1 (Section 3.1.2)**: `norm_sum_irreducibles_hayesEval_le_of_ne_one`, `norm_sum_irreducibles_one_hayesEval_le_of_ne_one`, `norm_sum_irreducibles_hayesEval_le`
- **Lemma 3.2 (Section 3.2)**: `lemshort_indicator`, `sum_genArithProg_eq_meanValue_add`, `finsetVariance_sum_genArithProg`
- **Lemma 5.1 (Section 5.1)**: `degreeSum_hayesEval_mul_factTypeInd_eq_prod`
- **Lemma 5.2 (Section 5.2)**: `degreeSum_factTypeOfPartition_eq_aeval_msymm`, `msymm_eq_sum_connCoeff_psumPart`, `degreeSum_factTypeOfPartition_eq_sum_connCoeff`
- **Lemma 5.3 (Section 5.2)**: `sum_brickTabloidTotalWeight_le_sum_choose`
- **Lemma 5.4 (Section 5.3)**: `permExpect_cycleWeightProd_eq_coeff`, `permExpect_cycleWeightProd_eq_coeff_complex`, `permExpect_cycleWeightProd_eq_coeff_real`
- **Lemma 5.5 (Section 5.4)**: `sum_divisors_two_pow_mul_rpow_le`, `sum_divisorsAntidiagonal_two_pow_mul_pow_le`, `sum_divisorsAntidiagonal_lt_two_pow_mul_pow_le`
- **Lemma 5.6 (Section 5.4)**: `sum_divisorsAntidiagonal_ne_two_pow_mul_pow_le`, `sum_divisorsAntidiagonal_ne_two_pow_mul_pow_le_set`, `sum_divisorsAntidiagonal_gt_one_lt_two_pow_mul_pow_add_le`
- **Lemma 5.7 (Section 5.4)**: `sum_choose_three_le`
- **Lemma 5.8 (Section 5.5)**: `abs_coeff_genFuncZ_le_choose`, `abs_coeff_genFuncZ_le_nat_choose`, `abs_coeff_genFuncZ_le_exp`, `abs_coeff_genFuncZ_le_subexp`, `abs_coeff_paperGenFuncZ20_le_choose`, `abs_coeff_paperGenFuncZ20_le_nat_choose`, `abs_coeff_paperGenFuncZ20_le_exp`, `abs_coeff_paperGenFuncZ20_le_subexp`, `abs_coeff_paperGenFuncZ_le_choose`, `abs_coeff_paperGenFuncZ_le_nat_choose`, `abs_coeff_paperGenFuncZ_le_exp`, `abs_coeff_paperGenFuncZ_le_subexp`
