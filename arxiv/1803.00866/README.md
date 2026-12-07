# Formalization of *Quasi-isometric embeddings from the generalised Thompson's group $T_n$ to $T$*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Quasi-isometric embeddings from the generalised Thompson's group $T_n$ to $T$*
- **Author(s)**: Xiaobing Sheng
- **Copyright**: Copyright © 2018 Xiaobing Sheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1803.00866 (`arXiv:1803.00866v1`); DOI: https://doi.org/10.3836/tjm/1502179371; Tokyo Journal of Mathematics, vol. 45, No. 2, 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes Xiaobing Sheng's paper *Quasi-isometric embeddings from the generalised Thompson's group $T_n$ to $T$* (`arXiv:1803.00866v1`, `paper00.tex`) in Lean 4 under the namespace `Papers.arxiv_1803_00866`.

To match the paper's diagrammatic left-to-right composition of tree pairs and interval/circle maps (`paper00.tex:310-313, 609, 632, 691, 904`), the groups `FnGroup n` and `TnGroup n` are modeled as `(ThompsonGroupVn.thompsonFn (Fin n))ᵐᵒᵖ` and `(ThompsonGroupVn.thompsonTn (Fin n))ᵐᵒᵖ`, respectively, and proved multiplicatively equivalent to the explicit piecewise-linear interval and circle homeomorphism subgroups `ThompsonFInterval n hn` and `ThompsonTCircle n hn` (`fnGroupMulEquivThompsonFInterval`, `tnGroupMulEquivThompsonTCircle`, and `mulEquivThompsonT : ThompsonT ≃* (ThompsonGroupV.thompsonT)ᵐᵒᵖ`).

### Module Structure

- [`Defs.lean`](Papers/arxiv_1803_00866/Defs.lean): Canonical definitions of `FnGroup`, `TnGroup`, `ThompsonF`, `ThompsonT`, `IsNAdicSubdiv`, `IsDyadicSubdiv`, `xGen`, `cGen`, `fnInclTn`, generating sets `sigmaFn`, `sigmaFnInf`, `sigmaTn`, `sigmaTnInf`, word lengths `wordLenFn`, `wordLenTn`, `caretCount`, and the caret-substitution embeddings `psiStar`, `phiStar`, `phiStarGeneral`.
- [`TorsionAndEmbedding.lean`](Papers/arxiv_1803_00866/TorsionAndEmbedding.lean): Piecewise-linear interval/circle realization, $F_n \hookrightarrow F_2$ (`lemma_2_1_fn_embed_f2`), torsion classification and order divisibility in $T_n$ (`theorem_3_1_torsion_rep_t2`, `prop_3_1_1_torsion_rep_tn`, `prop_3_1_2_torsion_order_dvd`), infinite presentations and pumping identities (`fn_inf_relator`, `lemma_3_2_pumping_left`, `lemma_3_2_pumping_right`), $T_n \hookrightarrow T_2$ (`theorem_3_3_tn_embed_t2`), and non-embedding of $T_2 = T$ into $T_n$ for $n \ge 3$ (`theorem_3_4_no_embed_t2_tn`, `theorem_3_4_no_embed_t_tn`).
- [`WordMetric.lean`](Papers/arxiv_1803_00866/WordMetric.lean): The $\mathbf{pcq}$ factorization (`IsPCQFactorization`, `def_3_1_exists_pcq`, `isPCQFactorization_succ`), word-length bounds for $c_k^\ell$ (`prop_3_4_1_cGen_pow_wordLen_lt`), linear equivalence of word length and caret count in $T_n$ (`theorem_3_5_wordLen_le_nine_mul_caretCount_add`, `theorem_3_5_wordLen_bounds`), and the word-length comparison between $F_n$ and $T_n$ (`lemma_3_6_repaired`).
- [`QuasiIsometricEmbeddings.lean`](Papers/arxiv_1803_00866/QuasiIsometricEmbeddings.lean): Finite generation (`closure_sigmaFn_eq_top`, `closure_sigmaTn_eq_top`), undistorted embedding of $F_n$ into $T_n$ (`theorem_3_7_wordLen_equiv`, `theorem_3_7_fn_undistorted_in_tn`), quasi-isometric embeddings $\phi_* : T_n \hookrightarrow T_2$ (`theorem_3_8_wordLen_bounds`, `theorem_3_8_tn_to_t2_qi`) and $\phi_* : T_{l(m-1)+1} \hookrightarrow T_m$ (`phiStarGeneral_injective`, `corollary_3_8_1_wordLen_bounds`, `corollary_3_8_1_general_qi`), plus counterexamples to intermediate proof bounds at `paper00.tex:1031, 1034`.

Underlying general $n$-ary Thompson group foundations are formalized in the paper-independent `PaperLib.GroupTheory.Thompson.*` modules (`ArityLeaf`, `ArityRefinement`, `ArityPrefixSubst`, `ArityCantorCoding`, `ArityPiecewiseLinear`, `ArityReduction`, `ArityCircle`, `ArityGenerators`, `ArityNormalForm`, `ArityWordMetric`).

## Statement Correspondence

| Source Claim (`paper00.tex`) | Lean Declaration (`Papers.arxiv_1803_00866`) |
| --- | --- |
| §2.1 Dyadic / $n$-adic subdivisions & $F, F_n$ (`L142-214`) | `IsDyadicSubdiv`, `IsNAdicSubdiv`, `FnGroup`, `ThompsonFInterval`, `fnGroupMulEquivThompsonFInterval` |
| §2.2 Dyadic circle & $T, T_n$ (`L336-416`) | `TnGroup`, `ThompsonT`, `mulEquivThompsonT`, `ThompsonTCircle`, `tnGroupMulEquivThompsonTCircle` |
| Lemma 2.1 (`L441-444`): $F_n \hookrightarrow F_2$ | `lemma_2_1_fn_embed_f2`, `psiStar_injective` |
| Theorem 3.1 (`L495-499`): Torsion reps in $T_2$ | `theorem_3_1_torsion_rep_t2`, `theorem_3_1_iff` |
| Proposition 3.1.1 (`L505-508`): Torsion reps in $T_n$ | `prop_3_1_1_torsion_rep_tn`, `prop_3_1_1_iff` |
| Proposition 3.1.2 (`L580-582`): Torsion orders divide $l(n-1)+1$ | `prop_3_1_2_torsion_order_dvd` |
| Lemma 3.2 (`L687-694`): $c_k^\ell$ pumping relations | `lemma_3_2_pumping_left`, `lemma_3_2_pumping_right` |
| Theorem 3.3 (`L723-725`): $T_n \hookrightarrow T_2$ | `theorem_3_3_tn_embed_t2`, `phiStar_injective` |
| Theorem 3.4 (`L762-765`): No $T_2 \hookrightarrow T_n$ for $n > 2$ | `theorem_3_4_no_embed_t2_tn`, `theorem_3_4_no_embed_t_tn` |
| Definition 3.1 (`L789-818`): $\mathbf{pcq}$ factorization | `IsPCQFactorization`, `def_3_1_exists_pcq`, `isPCQFactorization_succ` |
| Proposition 3.4.1 (`L844-847`): $\lvert c_k^\ell \rvert_\Sigma < 3k + n$ | `prop_3_4_1_cGen_pow_wordLen_lt`, `prop_3_4_1_cGen_pow_wordLen_lt'` |
| Theorem 3.5 (`L886-893`): Caret-count vs. word-length bounds | `theorem_3_5_wordLen_le_nine_mul_caretCount_add`, `theorem_3_5_wordLen_bounds` |
| Lemma 3.6 (`L980-994`): $\lvert \omega \rvert_{\Sigma_n}$ vs. $\lvert \omega \rvert_\Sigma$ | `lemma_3_6_repaired` |
| Theorem 3.7 (`L1014-1016`): $F_n \hookrightarrow T_n$ is undistorted | `theorem_3_7_wordLen_equiv`, `theorem_3_7_fn_undistorted_in_tn` |
| Theorem 3.8 (`L1022-1024`): $\phi_* : T_n \hookrightarrow T_2$ is quasi-isometric | `theorem_3_8_wordLen_bounds`, `theorem_3_8_tn_to_t2_qi` |
| Corollary 3.8.1 (`L1043-1046`): $\phi_* : T_{l(m-1)+1} \hookrightarrow T_m$ is quasi-isometric | `phiStarGeneral_injective`, `corollary_3_8_1_wordLen_bounds`, `corollary_3_8_1_general_qi` |

## Formalization Notes

1. **Dyadic subdivision index bound (`paper00.tex:139, 144`, `arXiv:1803.00866v1`)**:
   The text defines dyadic subintervals $\bigl[\frac{\ell}{2^k}, \frac{\ell+1}{2^k}\bigr]$ under the strict inequality $\ell + 1 < 2^k$. Since the final subinterval ends at $1 = (\ell + 1)/2^k$, that condition forces $\ell + 1 = 2^k$ and admits no subdivision at all (`Papers.arxiv_1803_00866.not_exists_isStrictLtDyadicSubdiv`), whereas Figure 1 (`qi01.eps`) includes $[3/4, 1]$ with $\ell + 1 = 4 = 2^2$. The formalization replaces the strict inequality by the sharp bound $\ell + 1 \le 2^k$ (`IsDyadicSubdiv`, `isDyadicSubdiv_le_pow`, `exists_isDyadicSubdiv`, and `IsNAdicSubdiv`, `isNAdicSubdiv_le_pow`).

2. **Piecewise formula vs. order-3 generator $C(t)$ (`paper00.tex:87, 355-363, 375-379`, `arXiv:1803.00866v1`)**:
   The piecewise formula displayed for $C(t)$ at `paper00.tex:355-363` translates by $\pm 1/2 \bmod 1$ and hence has order $2$ (`Papers.arxiv_1803_00866.c0_sq_eq_one`, `orderOf_c0`, `c0_circle_apply`), whereas `paper00.tex:87` states $C^3 = 1$ and Figure 6 (`qi06.eps`, `paper00.tex:375-379`) depicts the 3-interval cyclic rotation of order $3$, represented by `cGen 2 1` (`Papers.arxiv_1803_00866.c1_cube_eq_one`, `orderOf_c1`).

3. **Exponent and order indexing in Lemma 3.2 (`paper00.tex:687-694`, `arXiv:1803.00866v1`)**:
   The identity $c_k^\ell = c_{k-1}^\ell x_d$ requires $0 < \ell$ (at $\ell = 0$ it gives $1 = x_d$, disproved in `Papers.arxiv_1803_00866.lemma_3_2_counterexample_zero`), and the formula $\mathrm{ord}\,c_{k-1} = (k-1)(n-1)+1$ is off by one caret relative to the paper's tree convention (`cGen n (k - 1)` is built from $k$-caret all-right trees and has order $k(n-1)+1$; see `orderOf_cGen_pred`, `lemma_3_2_counterexample_order`, and `lemma_3_2_counterexample_order_forall`). Under the sharp condition $0 < \ell < k(n-1)+1$ (`1 ≤ k`), both pumping identities are proved in `lemma_3_2_pumping_left` and `lemma_3_2_pumping_right`.

4. **Factor labels $p$ and $q$ in Definition 3.1 (`paper00.tex:802, 813, 904`, `arXiv:1803.00866v1`)**:
   The prose at `paper00.tex:802, 813` swaps the tree pairs $(\mathcal{R}, \mathcal{T}_+)$ and $(\mathcal{T}_-, \mathcal{R})$ assigned to $p$ and $q$. Figure 13 (`qi14.eps`) and the factorization $\omega = p c q$ at `paper00.tex:904` use $p = (\mathcal{T}_-, \mathcal{R})$ and $q = (\mathcal{R}, \mathcal{T}_+)$ under diagrammatic composition; this consistent assignment is proved in `IsPCQFactorization`, `def_3_1_exists_pcq`, `isPCQFactorization_succ`, and `def_3_1_pcq_swap_note`.

5. **Nontriviality condition at $\omega = 1$ in Lemma 3.6 (`paper00.tex:980-994`, `arXiv:1803.00866v1`)**:
   The stated upper bound $|\omega|_{\Sigma} \le 45(n-1)^2 |\omega|_{\Sigma_n} - 1$ (`paper00.tex:987`) fails at $\omega = 1$ because $0 \le -1$ is false (`Papers.arxiv_1803_00866.lemma_3_6_counterexample_one`). Adding the sharp hypothesis $\omega \neq 1$ yields the full two-sided comparison (`lemma_3_6_repaired`), while at $\omega = 1$ both word lengths vanish, so Theorem 3.7 (`theorem_3_7_wordLen_equiv`, `theorem_3_7_fn_undistorted_in_tn`) holds unconditionally for all $\omega \in F_n$.

6. **Intermediate caret-count and word-length estimates in the proof of Theorem 3.8 (`paper00.tex:1031, 1034`, `arXiv:1803.00866v1`)**:
   The intermediate proof equality $(n - 1) N_{\Sigma}(\omega) = N_{\{x_0, x_1, c_0\}}(\phi_*(\omega))$ at `paper00.tex:1031` can fail strictly when binary caret substitution induces caret cancellations (`Papers.arxiv_1803_00866.proof_step_1031_counterexample` at $n = 4$, where $(4-1) \cdot 2 = 6 \neq N_{\{x_0, x_1, c_0\}}(\phi_*(\omega)) \le 5$), and the deduced lower bound $\frac{n - 1}{45}|\omega|_{\Sigma} - \frac{(n - 1)(n + 3)}{15} \le |\phi_*(\omega)|_{\{x_0, x_1, c_0\}}$ at `paper00.tex:1034` fails for large $n$ (`Papers.arxiv_1803_00866.proof_step_1034_counterexample` at $n = 1351$). Replacing the equality by the sharp bounds $N_{\Sigma}(\omega) \le N_{\{x_0, x_1, c_0\}}(\phi_*(\omega)) \le (n - 1) N_{\Sigma}(\omega)$ yields Theorem 3.8 (`theorem_3_8_wordLen_bounds`, `theorem_3_8_tn_to_t2_qi`) and Corollary 3.8.1 (`corollary_3_8_1_wordLen_bounds`, `corollary_3_8_1_general_qi`) with explicit constants $L = 45(n-1)$ and $L = 45l(m-1)$ respectively (plus `corollary_3_8_1_m_one_trivial` at $m = 1$).
