# A Simple Proof of the Johnson--Lindenstrauss Extension Theorem

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Manor Mendel's note proving the Johnson--Lindenstrauss Lipschitz extension theorem via Gaussian linear isometric embeddings into $L^2(\Omega)$, explicit finite-domain McShane extensions, and the logarithmic upper bound on the expected maximum of arbitrarily dependent squared standard Gaussians, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Formalization notes for Manor Mendel, *A Simple Proof of the Johnson--Lindenstrauss Extension Theorem* (`arXiv:1803.03606`; *American Mathematical Monthly* 126 (2019) no. 9, 838--840).

None.

## Source & Attribution

- **Title**: *A Simple proof of Johnson-Lindenstrauss extension theorem*
- **Author(s)**: Manor Mendel
- **Copyright**: Copyright © 2018 Manor Mendel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1803.03606 (`arXiv:1803.03606v3`, submitted 2018-03-11, updated 2019-04-24); DOI: https://doi.org/10.1080/00029890.2019.1642071; American Mathematical Monthly 126 (2019) no. 9, 838-840
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

Let $T \subset X$ be a finite subset of a metric space $X$ with $|T| = n$, let $\mathcal{H}$ be a real inner product space (in particular, any real Hilbert space), and let $f : T \to \mathcal{H}$ be any mapping. Theorem 1 (`Papers.arxiv_1803_03606.johnson_lindenstrauss_extension`) constructs an extension $F : X \to \mathcal{H}$ satisfying $F|_T = f$ and

$$\mathrm{Lip}(F) \le 4 \sqrt{\log n} \cdot \mathrm{Lip}(f).$$

The formalization reproduces Mendel's argument without dimension reduction or Kirszbraun's extension theorem:

1. **Finite-domain Lipschitz seminorms and explicit McShane extension**: On a finite metric space $T$, the optimal Lipschitz constant `Metric.lipschitzSeminorm` agrees with the supremum (and finite maximum over off-diagonal pairs when $n \ge 2$) of difference quotients $d_Y(f(x), f(y)) / d_X(x, y)$. For any $q : T \to \mathbb{R}$ and $L \ge 0$, the explicit formula $Q(x) = \min_{t \in T} (q(t) + L \, d_X(x, t))$ extends $q$ when $q$ is $L$-Lipschitz, is globally $L$-Lipschitz, preserves $\mathrm{Lip}(q)$ when $L = \mathrm{Lip}(q)$, and varies continuously in $(q, L)$.
2. **Expected maximum of squared dependent standard Gaussians**: For $m \ge 2$ standard Gaussian random variables $G_1, \dots, G_m$ with arbitrary joint dependence, combining the Gaussian tail bound $\Pr[G_i^2 \ge t] \le 2 e^{-t/2}$, the union bound, and a split layercake integral at $s = 2 \log m$ yields $\mathbb{E}[\max_{1 \le i \le m} G_i^2] \le 2 \log m + 4 \le 8 \log m$.
3. **Isometric reduction and Gaussian $L^2(\Omega)$ extension**: Spanning $\mathrm{range}(f) \subset \mathcal{H}$ embeds the image isometrically into $\mathbb{R}^n$. After rescaling to $\mathrm{Lip}(f) = 1$ (handling $|T| \in \{0, 1\}$ and $\mathrm{Lip}(f) = 0$ directly), $k(x) = \sum_{i=1}^n x_i g_i$ gives a linear isometric embedding $k : \mathbb{R}^n \to_{\mathrm{li}} L^2(\Omega)$ for i.i.d. standard Gaussians $g_1, \dots, g_n$. Applying the explicit finite-domain McShane extension $U_\omega$ to $u_\omega = (k \circ f)_\omega$ for each $\omega \in \Omega$ produces $U : X \to L^2(\Omega)$ with $\mathrm{Lip}(U) \le \sqrt{8 \log(n(n-1))} \le 4\sqrt{\log n}$, and $F = k^{-1} \circ P \circ U$ (via the orthogonal projection $P$ onto $k(\mathbb{R}^n)$) recovers the extension into $\mathbb{R}^n$ and hence into $\mathcal{H}$.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_1803_03606.LipschitzFinite` | Finite-domain difference-quotient formulas (`lipschitzSeminorm_eq_sSup_quotient_of_finite`, `lipschitzSeminorm_eq_finset_sup'_of_finite`) and explicit McShane extension (`mcshaneExt`, `mcshaneExt_eq_on`, `lipschitzWith_mcshaneExt`, `lipschitzSeminorm_mcshaneExt_eq`, `continuous_mcshaneExt`, `abs_mcshaneExt_le`). |
| `Papers.arxiv_1803_03606.GaussianMaxSq` | Gaussian tail and union bounds (`measureReal_sq_ge_le_of_hasLaw_gaussianReal`, `measureReal_sup'_sq_ge_le`) and split layercake expectation bounds (`integral_sup'_sq_le_add_exp`, `integral_sup'_sq_le_two_log_add_four`, `integral_sup'_sq_le_mul_log`). |
| `Papers.arxiv_1803_03606.JohnsonLindenstraussExt` | Gaussian linear isometry (`gaussianLinearIsometry`), Euclidean extension (`exists_extension_euclidean`), main Hilbert-space theorem (`johnson_lindenstrauss_extension`), existential-constant corollary (`exists_const_johnson_lindenstrauss_extension`), and intended-domain witness (`exists_nontrivial_johnson_lindenstrauss_extension_witness`). |
