# Formalization of *A note on an Counter Example of Dacorogna* (`arXiv:1811.11511v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Reference: Yan Tang and Shiqing Zhang, *"A note on an Counter Example of Dacorogna"*, `Tang-Zhang.tex` (`arXiv:1811.11511v1`).

---

### 1. Omitted Weak-Convergence Qualifier in Theorem 1.1

- **Source location**: `Tang-Zhang.tex` (`arXiv:1811.11511v1`), Section 1, Theorem 1.1, line 71.
- **Note**: Theorem 1.1 states: *"The normed vector space $X$ is reflexive if and only if any bounded sequence in $X$ has a convergence subsequence"*, omitting the qualifier *"weakly"* before *"convergence subsequence"*. Under the literal norm-topology reading, the forward implication does not hold for any infinite-dimensional reflexive Banach space.
- **Lean counterexample under the paper's standing assumptions**:
  In [`Papers/arxiv_1811_11511/DirectMethod.lean`](Papers/arxiv_1811_11511/DirectMethod.lean), the theorem `Papers.arxiv_1811_11511.surjective_inclusionInDoubleDual_lp_two_and_not_exists_norm_subseq` uses the reflexive real Hilbert sequence space `X = lp (fun _ : ℕ ↦ ℝ) 2` ($\ell^2(\mathbb{N}, \mathbb{R})$) and its orthonormal unit basis sequence `Papers.arxiv_1811_11511.ellTwoUnitBasis` (`e_n = lp.single 2 n 1`). It proves that:
  1. `Surjective (NormedSpace.inclusionInDoubleDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2))` ($\ell^2(\mathbb{N}, \mathbb{R})$ is a reflexive Banach space),
  2. `IsBounded (range ellTwoUnitBasis)` (every `‖e_n‖ = 1`), and
  3. `¬ ∃ x, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (fun n ↦ ellTwoUnitBasis (σ n)) atTop (𝓝 x)` (since `dist (e_n) (e_m) = Real.sqrt 2` for `n ≠ m`).

  Moreover, `Papers.arxiv_1811_11511.finiteDimensional_iff_forall_isBounded_tendsto_subseq` proves that a real normed vector space satisfies the literal norm-convergent subsequence property if and only if it is finite-dimensional.
- **Formalized statement**: Restoring weak convergence (`toWeakSpace 𝕜 X`), `Papers.arxiv_1811_11511.surjective_inclusionInDoubleDual_iff_forall_isBounded_tendsto_subseq_toWeakSpace` and `Papers.arxiv_1811_11511.complete_and_surjective_inclusionInDoubleDual_iff_tendsto_subseq_toWeakSpace` (along with the `ℝ`-specialized versions `Papers.arxiv_1811_11511.surjective_inclusionInDoubleDual_iff_tendsto_subseq_toWeakSpace_real` and `Papers.arxiv_1811_11511.complete_and_surjective_inclusionInDoubleDual_real_iff_tendsto_subseq_weak`) prove the intended Eberlein–Šmulian characterization for every real or complex normed vector space.

## Source & Attribution

- **Title**: *A note on an Counter Example of Dacorogna*
- **Authors**: Yan Tang, Shiqing Zhang
- **Copyright**: Copyright © 2018 Yan Tang and Shiqing Zhang (retained by the authors under the CC BY 4.0 license)
- **Source**: <https://arxiv.org/abs/1811.11511> (`arXiv:1811.11511v1`, submitted 2018-11-28, `math.FA`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: This formalization and accompanying documentation are provided "as-is", without warranties of any kind (see Section 5 of <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_1811_11511/*.lean`), together with `README.md`, are an AI-generated adaptation derived from the source preprint, translating and formalizing its mathematical definitions, theorems, examples, and proofs into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Verification Status

This formalization covers all formalizable mathematical content of `Tang-Zhang.tex` (`arXiv:1811.11511v1`), Sections 1 and 2:

- All theorems, examples, and counterexamples are proved in Lean 4 (`v4.36.0`) using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.
- Section 1's Eberlein–Šmulian statement (Theorem 1.1) omits the qualifier *"weakly"* before *"convergence subsequence"* in the preprint text; both a formal counterexample to the literal norm-convergence reading in $\ell^2(\mathbb{N}, \mathbb{R})$ and the repaired weak-convergence theorem are formalized (see `## Formalization Notes`).

---

## Module Organization & Source Correspondence

All declarations live in `namespace Papers.arxiv_1811_11511`.

| Source location (`Tang-Zhang.tex`, `arXiv:1811.11511v1`) | Lean module | Main declarations (in `Papers.arxiv_1811_11511`) |
|:--- |:--- |:--- |
| Section 1, line 67 (finite-dimensional reflexivity & Heine–Borel; reflexivity of $L^p(\Omega)$ and $W^{1,p}(\Omega)$ for $1 < p < \infty$; non-reflexivity of $C(\Omega)$) | [`Papers/arxiv_1811_11511/DirectMethod.lean`](Papers/arxiv_1811_11511/DirectMethod.lean) | `completeSpace_and_surjective_inclusionInDoubleDual_of_finiteDimensional`, `isCompact_of_isBounded_of_isClosed_of_finiteDimensional`, `completeSpace_and_surjective_inclusionInDoubleDual_Lp`, `completeSpace_and_surjective_inclusionInDoubleDual_Wkp_one`, `completeSpace_and_not_surjective_inclusionInDoubleDual_continuousMap` |
| Section 1, line 71 (Theorem 1.1: Eberlein–Šmulian reflexivity theorem, norm-subsequence counterexample, and finite-dimensionality sharpness) | [`Papers/arxiv_1811_11511/DirectMethod.lean`](Papers/arxiv_1811_11511/DirectMethod.lean) | `surjective_inclusionInDoubleDual_iff_forall_isBounded_tendsto_subseq_toWeakSpace`, `complete_and_surjective_inclusionInDoubleDual_iff_tendsto_subseq_toWeakSpace`, `surjective_inclusionInDoubleDual_lp_two_and_not_exists_norm_subseq`, `finiteDimensional_iff_forall_isBounded_tendsto_subseq` |
| Section 1, lines 75–78 (Theorem 1.2: direct method of the calculus of variations on reflexive spaces, plus infinite-dimensional witness) | [`Papers/arxiv_1811_11511/DirectMethod.lean`](Papers/arxiv_1811_11511/DirectMethod.lean) | `IsWeakClosed`, `isWeakClosed_of_isClosed_of_convex`, `IsCoerciveOn`, `IsWeakLowerSemicontinuous`, `exists_isMinOn_and_eq_iInf_of_surjective_inclusionInDoubleDual`, `exists_eq_iInf_and_mem_real_of_reflexive`, `exists_isMinOn_real_of_surjective_inclusionInDoubleDual`, `ellTwo_hyperplane_directMethod_witness` |
| Section 1, lines 80–110 & Section 2, lines 113–119 (Dacorogna's variational problem on $C([0,1], \mathbb{R})$, $L^\infty$ norm equivalence, inequality chain, non-attainment, and verification $u_N \notin X$) | [`Papers/arxiv_1811_11511/DacorognaExample.lean`](Papers/arxiv_1811_11511/DacorognaExample.lean) | `dacorognaFunctional`, `dacorognaSet`, `norm_eq_eLpNorm_top_toReal`, `one_le_norm_of_mem_dacorognaSet`, `not_exists_norm_eq_integral_abs_and_dacorognaFunctional_eq_one`, `not_exists_mem_dacorognaSet_norm_eq_one`, `dacorognaCandidateSeq`, `dacorognaFunctional_dacorognaCandidateSeq`, `dacorognaCandidateSeq_notMem_dacorognaSet`, `norm_dacorognaCandidateSeq` |
| Section 2, lines 121–160 (Tang–Zhang's revised five-piece sequence $u_n \in X$ for $n \ge 3$, norm $\|u_n\|_{L^\infty} = 1 + 2/(n-2) \to 1$, $\inf(P) = 1$, convexity/weak closedness/coercivity/weak LSC, non-reflexivity of $C([0,1], \mathbb{R})$, and non-attainment) | [`Papers/arxiv_1811_11511/Corrections.lean`](Papers/arxiv_1811_11511/Corrections.lean) | `tangZhangBump`, `tangZhangSeq`, `tangZhangSeq_piece_one`–`five`, `tangZhangSeq_mem_dacorognaSet`, `norm_tangZhangSeq`, `tendsto_norm_tangZhangSeq`, `sInf_norm_dacorognaSet_eq_one`, `iInf_norm_dacorognaSet_eq_one`, `isWeakClosed_dacorognaSet`, `isCoerciveOn_norm_dacorognaSet`, `isWeakLowerSemicontinuous_norm_dacorognaSet`, `completeSpace_and_not_surjective_continuousMap_unitInterval`, `not_exists_isMinOn_dacorognaSet`, `not_exists_eq_iInf_norm_dacorognaSet`, `dacorogna_tang_zhang_counterexample` |

---

## Building

```bash
lake build --no-ansi -q Papers_arxiv_1811_11511
```
