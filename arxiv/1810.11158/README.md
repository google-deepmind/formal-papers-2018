# Formalization of `arxiv:1810.11158`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title:** *Size-Noise Tradeoffs in Generative Networks*
- **Authors:** Bolton Bailey and Matus Telgarsky (NeurIPS 2018)
- **Source:** <https://arxiv.org/abs/1810.11158v1>
- **Source license:** `LicenseRef-arXiv-nonexclusive-distrib-1.0` (arXiv non-exclusive license to distribute; contributed with coauthor participation under Apache-2.0)
- **Formalization license:** Apache-2.0

## Main Results

All 25 numbered definitions, lemmas, propositions, and theorems in `arXiv:1810.11158v1` are formalized `sorry`-free under standard Lean axioms.

| Source Result | Module | Lean Declaration |
| :--- | :--- | :--- |
| Definition 1.1 (Wasserstein-1 distance) | `Defs` | `Papers.arxiv_1810_11158.wasserstein1` |
| Theorem 2.1 (`onedtentmapconstruction`) | `TentMap` | `Papers.arxiv_1810_11158.onedtentmapconstruction` |
| Theorem 2.2 (`multidtentmapconstruction`) | `TentMap` | `Papers.arxiv_1810_11158.multidtentmapconstruction` |
| Lemma 2.1 (`MultidimAffinePiece`) | `AffineComplexity` | `Papers.arxiv_1810_11158.multidimAffinePiece`, `multidimAffinePiece_hidden`, `multidimAffinePiece_euclid` |
| Theorem 2.3 (`distributiondimensionalitygap`) | `DimensionalityGap` | `Papers.arxiv_1810_11158.distributiondimensionalitygap` |
| Theorem 2.4 (`nlderrorlowerbound`) | `DimensionalityGap` | `Papers.arxiv_1810_11158.nlderrorlowerbound` |
| Theorem 3.1 (`powerseries`) | `NormalCdfApprox` | `Papers.arxiv_1810_11158.powerseries` |
| Theorem 3.2 (`normalcdfapprox`) | `NormalCdfApprox` | `Papers.arxiv_1810_11158.normalcdfapprox` |
| Theorem 3.3 (Normal-to-uniform transport) | `NormalCdfApprox` | `Papers.arxiv_1810_11158.normal_to_uniform` |
| Lemma 3.1 (`stepimpliesgiveup`) | `InverseApprox` | `Papers.arxiv_1810_11158.stepimpliesgiveup` |
| Lemma 3.2 (`inverseapprox`) | `InverseApprox` | `Papers.arxiv_1810_11158.inverseapprox`, `inverseapprox_of_deriv` |
| Theorem 3.4 (`inversenormalcdfapprox`) | `InverseApprox` | `Papers.arxiv_1810_11158.inversenormalcdfapprox` |
| Proposition 3.1 (`cdfdifference`) | `UniformToNormal` | `Papers.arxiv_1810_11158.cdfdifference` |
| Theorem 3.5 (`uniformtonormal`) | `UniformToNormal` | `Papers.arxiv_1810_11158.uniformtonormal` |
| Theorem 3.6 (Box–Muller approximation) | `BoxMuller` | `Papers.arxiv_1810_11158.box_muller_approx` |
| Proposition 4.1 (`piecewiseaffinecdf`) | `ManyToOne` | `Papers.arxiv_1810_11158.piecewiseaffinecdf` |
| Lemma 4.1 (`affineapproxbound`) | `ManyToOne` | `Papers.arxiv_1810_11158.affineapproxbound` |
| Theorem 4.1 (Uniform-to-normal lower bound) | `ManyToOne` | `Papers.arxiv_1810_11158.uniform_to_normal_lower_bound`, `uniform_to_normal_nodes_lower_bound` |
| Theorem 4.2 (`berryesseennonuniform`) | `BerryEsseenTransport` | `Papers.arxiv_1810_11158.berryesseennonuniform` |
| Definition A.1 (`k`-piece tent map) | `TentMap` | `Papers.arxiv_1810_11158.tentMap` |
| Lemma A.1 (Iterated tent-map transport) | `TentMap` | `Papers.arxiv_1810_11158.iteratedTentMap_wasserstein1_le` |
| Lemma A.2 (Hyperplane–orthant intersection bound) | `AffineComplexity` | `Papers.arxiv_1810_11158.card_affineSignPatterns_le`, `hyperplane_orthants_le` |
| Definition A.2 (Wasserstein distance to a set) | `Defs` | `Papers.arxiv_1810_11158.wassersteinSet` |
| Lemma A.3 (`cylinderlemma`) | `DimensionalityGap` | `Papers.arxiv_1810_11158.cylinderlemma` |
| Lemma B.1 (`compositionlemma`) | `Defs` | `Papers.arxiv_1810_11158.composition_approx` |

## Formalization Notes

During formalization of `arXiv:1810.11158v1`, we noted the following minor discrepancies and conventions in v1:

1. **Hidden-layer vs. affine-layer convention (Theorems 2.1–2.2):** Section 1.2 indexes affine layers `1, ..., L`, whereas the tent-map construction in Appendix A.1 uses `L ≥ 1` hidden ReLU layers (so `L + 1` affine maps) and requires `N ≥ (d + n) L` hidden nodes so that `k = ⌊(N - d L) / (n L)⌋ ≥ 1`. Both theorems are stated with `L ≥ 1` hidden layers (equivalently `Φ.length = L + 1`) and `N ≥ (d + n) L`.
2. **Inverse-slope constant in Lemma 3.2 (`inverseapprox`):** The statement of Lemma 3.2 in v1 writes `f' > L` with inverse approximation error `(b - a) 2^{-t} + ε L`, whereas the proof uses `|f⁻¹(y₁) - f⁻¹(y₂)| ≤ L |y₁ - y₂|` (i.e., `f' ≥ 1 / L`, equivalently error `(b - a) 2^{-t} + ε / m` when `f' ≥ m > 0`). We prove the sharp form in `inverseapprox` and `inverseapprox_of_deriv`, and include a formal counterexample `inverseapprox_v1_counterexample` (`f(x) = x / 100`) to the literal `ε L` bound. (The v1 proof also contains minor typographical slips such as `x_{0,high} := a`, `(x_{i,low} + x_{i,low})/2`, and `2^{t+1}`.)
3. **Exact agreement in Lemma 3.1 (`stepimpliesgiveup`):** Replacing each step unit `H(z)` by the 2-ReLU ramp `(σ(z) - σ(z - δ)) / δ` agrees *identically* with the ReLU/Step network whenever no step pre-activation lies in `(0, δ)`. Exhausting `[0, 1]` by `δ_k = 1 / (k + 1)` yields a pure ReLU network of size `≤ 2 N` achieving error `ε` directly (stronger than the paper's `2 ε`) without appealing to Egorov's theorem.
4. **Continuity hypothesis in Proposition 4.1 (`piecewiseaffinecdf`):** The bound of at most `N_A + 2` affine pieces on the CDF holds for *continuous* piecewise affine `f : [0, 1] → ℝ` (which is the case applied to ReLU networks in Theorem 4.1). A discontinuous piecewise affine map with `N_A = 2` pieces can induce a CDF requiring `5 > N_A + 2` pieces, as witnessed formally by `piecewiseaffinecdf_discontinuous_counterexample` (`f(t) = t` for `t < 1/2`, `t + 10` for `t ≥ 1/2`).
5. **Asymptotic and scaling notation in Theorems 4.1–4.2:** Theorem 4.1 in v1 writes `O(log(1/ε))` where the proof establishes an `Ω(log(1/ε))` lower bound; we formalize the explicit `Ω(log(1/ε))` lower bound (`uniform_to_normal_lower_bound` and `uniform_to_normal_nodes_lower_bound`). Theorem 4.2 in v1 writes `1 / √12` for the normalization factor of `∑ (X_i - 1/2)` where variance standardization requires `√(12 / n)`; we formalize the standardized sum `√(12 / n) ∑ (X_i - 1/2)` via `PaperLib`'s non-uniform Berry–Esseen (Bikelis) inequality.
6. **Composition order in Lemma B.1 (`compositionlemma`):** The statement in v1 writes `f ∘ g` where the domain/codomain types `f : A → B`, `g : B → C` and the proof use `g ∘ f`; `composition_approx` formalizes `g ∘ f`.
