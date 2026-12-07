# Formalization of Jan Moser (`arXiv:1810.01697v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Jan Moser's paper *"Jacob's ladders and new synergetic formula generating infinite set of $\zeta$-cooperative three-parametric invariants"* (`arXiv:1810.01697v1`, `main.tex`).

## Formalization Notes

The notes below record the discrepancies identified in `main.tex` (`arXiv:1810.01697v1`, Jan Moser, 2018) while formalizing the paper in Lean 4.

### 1. Statement Discrepancies (with Compiling Disproofs)

#### 1.1 Eq. `(1.1)` (`main.tex:281`): `\cos^2(\alpha_0^{1, k_1})` vs. `\sin^2(\alpha_0^{1, k_1})`

- **Printed statement (`main.tex:281`)**: In the second summand of `(1.1)`, the paper prints `\cos^2(\alpha_0^{1, k_1})` rather than `\sin^2(\alpha_0^{1, k_1})`.
- **Expected statement**: By `(2.9)` (`main.tex:467`), Theorem 1 `(4.4)` (`main.tex:586`), and Remark 5 (`main.tex:620-626`), `(1.1)` is the `(Δ₃, Δ₄) = (1/3, 1/5)` specialization of `(4.4)`, so the second summand carries `\sin^2(\alpha_0^{1, k_1})`.
- **Amended formalization**: `exactSecondaryFormula_oneThird_oneFifth` and `exactSecondaryFormula_invariant` in [SecondaryHybridFormulas.lean](Papers/arxiv_1810_01697/SecondaryHybridFormulas.lean).
- **Disproof & witness**: `printed_eq_1_1_false` and `printed_eq_1_1_counterexample` in [Counterexamples.lean](Papers/arxiv_1810_01697/Counterexamples.lean) prove under all standing assumptions that for every `U ∈ (0, \pi / 4]` and `L ≥ L_0`, replacing `\sin^2(\alpha_0^{1, k_1})` by `\cos^2(\alpha_0^{1, k_1})` makes the left-hand side strictly exceed `\frac{81}{250}\sqrt{10}` (with explicit canonical witness `RiemannZeta.standardLadderCutoff`, `U = \pi / 4`, `k_1 = 1`, `k_2 = 2`).

#### 1.2 Theorem 2 / Eq. `(5.4)` (`main.tex:668`): denominator `\alpha_0^{3, k_3} - \pi L` vs. `\alpha_0^{4, k_4} - \pi L`

- **Printed statement (`main.tex:668`)**: The leading prefactor of `(5.4)` is printed as `\frac{\alpha_0^{3, k_3} - \pi L}{\alpha_0^{3, k_3} - \pi L}`, which equals `1`.
- **Expected statement**: Eliminating `U` and `\prod \tilde{Z}^2(\beta_r^k)` via ECHF2 `(3.7)` (`main.tex:525-532`) and `(5.2)` (`main.tex:640-646`) gives `\frac{\alpha_0^{3, k_3} - \pi L}{\alpha_0^{4, k_4} - \pi L}`.
- **Amended formalization**: `theorem2_secondaryHybrid` and `theorem2_invariant` in [TernaryHybridFormulas.lean](Papers/arxiv_1810_01697/TernaryHybridFormulas.lean).
- **Disproof & witness**: `printed_eq_5_4_false` and `printed_eq_5_4_counterexample` in [Counterexamples.lean](Papers/arxiv_1810_01697/Counterexamples.lean) prove that the printed form fails at `k_3 = k_4 = 1` on at least one of `(Δ₃, Δ₄) = (1, 2)` or `(1, 3)` by using strict monotonicity of `\varphi_1` and comparing `(3.5)` at `Δ = 1, 2, 3`.

#### 1.3 Exact Ternary Complete Hybrid Formula / Eq. `(6.1)` (`main.tex:723`): denominator `\alpha_0^{3, k_3} - \pi L` vs. `\alpha_0^{4, k_4} - \pi L`

- **Printed statement (`main.tex:723`)**: Substituting `(4.4)` into `(5.4)` reproduces the repeated denominator `\alpha_0^{3, k_3} - \pi L` inside `\left(\frac{\alpha_0^{3, k_3} - \pi L}{\alpha_0^{3, k_3} - \pi L}\right)^{\frac{\Delta_3 \Delta_4}{\Delta_3 - \Delta_4}}` (`= 1`).
- **Expected statement**: The denominator is `\alpha_0^{4, k_4} - \pi L`, matching the corrected Theorem 2 `(5.4)`.
- **Amended formalization**: `exactTernaryCompleteHybridFormula` in [TernaryHybridFormulas.lean](Papers/arxiv_1810_01697/TernaryHybridFormulas.lean).
- **Disproof & witness**: `printed_eq_6_1_false` and `printed_eq_6_1_counterexample` in [Counterexamples.lean](Papers/arxiv_1810_01697/Counterexamples.lean) refute the printed identity on the same parameter choices `(Δ₃, Δ₄) ∈ {(1, 2), (1, 3)}`.

### 2. Typographic and Unbound-Notation Discrepancies

#### 2.1 Eq. `(1.7)` (`main.tex:343-344`): unbound superscripts `k_3, k_4` vs. `k_2`

- **Printed statement (`main.tex:343-344`)**: Inside the first product `\prod_{r=1}^{k_2}` of `(1.7)`, the factors are printed as `|\zeta(\frac{1}{2} + i\alpha_r^{3, k_3})|^3 / |\zeta(\frac{1}{2} + i\alpha_r^{4, k_4})|^5`, whereas `(1.7)` explicitly derives from `(1.1)` and `(1.3)` and binds only `1 ≤ k_1, k_2 ≤ k_0` (`main.tex:353`), leaving `k_3, k_4` unbound (and potentially smaller than `k_2`).
- **Formalization**: `asymptoticSecondaryFormula` and `tendsto_asymptoticSecondaryFormula` in [AsymptoticHybridFormula.lean](Papers/arxiv_1810_01697/AsymptoticHybridFormula.lean) use `\alpha_r^{3, k_2}` and `\alpha_r^{4, k_2}`, matching `(1.1)`.

#### 2.2 Eq. `(2.6)` (`main.tex:434`): omitted superscript `2` on `\alpha_0^{k_2}`

- **Printed statement (`main.tex:434`)**: Lemma 2 writes `\alpha_0^{k_2}` in the tuple `(2.6)`, whereas `(2.7)` and `(2.8)` (`main.tex:439, 445, 447`) write `\alpha_0^{2, k_2}`.
- **Formalization**: `lemma2_cosSq` in [ExactHybridFormulas.lean](Papers/arxiv_1810_01697/ExactHybridFormulas.lean) consistently uses `alpha2 μ U L k₂ 0`.

### 3. Parameter Generalizations

- **Eq. `(3.7)` (`main.tex:533`) and Theorem 2 `(5.4)` (`main.tex:662`)**: Both source statements restrict to `Δ₃ ≠ Δ₄`, whereas the identities hold for all `Δ₃, Δ₄ > 0` (`exactCompleteHybridFormula2` and `theorem2_secondaryHybrid`, collapsing to `1 = 1` at `Δ₃ = Δ₄` as recorded in `theorem2_degenerate_eq` for Remark 6).
- **Eq. `(1.7)` (`main.tex:353`)**: The asymptotic equivalence holds for arbitrary `1 ≤ k₁, k₂ : ℕ` without needing an ambient `k₀` upper bound (`asymptoticSecondaryFormula`).

## Source & Attribution

- **Title**: *Jacob's ladders and new synergetic formula generating infinite set of $\zeta$-cooperative three-parametric invariants*
- **Author(s)**: Jan Moser
- **Copyright**: Copyright © 2018 Jan Moser (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1810.01697 (`arXiv:1810.01697v1`); arXiv math.CA (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Axiom Basis

All formalizable mathematical statements, definitions, lemmas, theorems, and remarks in `arXiv:1810.01697v1` (all 177 declarations across 7 modules) are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)—with 0 external theorem axioms—inside `namespace Papers.arxiv_1810_01697` on top of the canonical Jacob's-ladder and critical-line moment infrastructure in `PaperLib.NumberTheory.CriticalLineMoments.ZetaFactorization` (both `RiemannZeta.hardyLittlewood_ingham_secondMoment` and `RiemannZeta.kober_atkinson_laplaceSecondMoment` are proved theorems in `PaperLib.NumberTheory.CriticalLineMoments.Moments`).

- **Amended statements & generalizations**: Amended statements are formalized for `(1.1)`, `(1.7)`, `(5.4)`, and `(6.1)` (with compiling disproofs and concrete witnesses on `RiemannZeta.standardLadderCutoff` for `(1.1)`, `(5.4)`, and `(6.1)` in [Counterexamples.lean](Papers/arxiv_1810_01697/Counterexamples.lean); see `## Formalization Notes`). In addition, `(3.7)`, Theorem 2 `(5.4)`, and `(1.7)` hold in slightly greater generality (`Δ₃, Δ₄ > 0` without `Δ₃ ≠ Δ₄` for `(3.7)` and `(5.4)`, and all `1 ≤ k₁, k₂` for `(1.7)`).

## Module Layout & Main Declarations

| Module | Paper Section / Eqs. | Key Declarations |
|:--- |:--- |:--- |
| [Basic.lean](Papers/arxiv_1810_01697/Basic.lean) | `(1.3)`, `(1.5)`, `(1.6)`, `(2.1)`, `(2.4)`, `(2.5)`, `(2.8)`, `(3.1)`, `(3.4)` | `omega`, `tildeZ`, `tildeZSq`, `sinSqWeight`, `cosSqWeight`, `shiftedPowWeight`, `alpha1`, `alpha2`, `alphaPow`, `betaPt`, `disconnectedComponent`, `disconnectedSet`, `omega_asymptotic_logLog`, `disconnectedSet_gap_isEquivalent_primeCounting`, `disconnectedSet_gap_isEquivalent_div_log` |
| [ExactFactorization.lean](Papers/arxiv_1810_01697/ExactFactorization.lean) | General $\tilde{Z}^2$-factorization, `(1.2)`, `(1.4)` | `zetaFactorization_tildeZSq_exact`, `exists_L0_exact_setup` |
| [ExactHybridFormulas.lean](Papers/arxiv_1810_01697/ExactHybridFormulas.lean) | Sec. 2–3: Lemmas 1–3, ECHF1 `(2.9)`, `(3.5)`, ECHF2 `(3.7)` | `lemma1_sinSq`, `lemma2_cosSq`, `exactCompleteHybridFormula1`, `lemma3_shiftedPow`, `shiftedPow_factorization_eq`, `exactCompleteHybridFormula2_eq_U`, `exactCompleteHybridFormula2` |
| [SecondaryHybridFormulas.lean](Papers/arxiv_1810_01697/SecondaryHybridFormulas.lean) | Sec. 4 `(4.2)`, Theorem 1 `(4.4)`, Remark 4, repaired `(1.1)`, Remarks 2 & 5, `(1.4)`–`(1.5)` | `betaProd_eq_of_echf2`, `theorem1Invariant`, `theorem1_secondaryHybrid`, `theorem1_invariant`, `exactSecondaryInvariant`, `exactSecondaryFormula_oneThird_oneFifth`, `exactSecondaryFormula_invariant`, `nodes_mem_disconnectedSet` |
| [AsymptoticHybridFormula.lean](Papers/arxiv_1810_01697/AsymptoticHybridFormula.lean) | Sec. 1 `sInf` form of `(1.6)`, repaired `(1.7)` | `disconnectedComponent_sInf_isEquivalent_primeCounting`, `disconnectedComponent_sInf_isEquivalent_div_log`, `tendsto_disconnectedComponent_sInf_atTop`, `asymptoticSecondaryFormula`, `tendsto_asymptoticSecondaryFormula` |
| [TernaryHybridFormulas.lean](Papers/arxiv_1810_01697/TernaryHybridFormulas.lean) | Sec. 5 `(5.2)`, amended Theorem 2 `(5.4)`, Remarks 6–7, Sec. 6 repaired `(6.1)` | `betaProd_eq_of_echf1`, `theorem2Invariant`, `theorem2_secondaryHybrid`, `theorem2_degenerate_eq`, `theorem2_invariant`, `exactTernaryCompleteHybridFormula` |
| [Counterexamples.lean](Papers/arxiv_1810_01697/Counterexamples.lean) | Disproofs of printed `(1.1)`, `(5.4)`, `(6.1)` & non-vacuity | `printed_eq_1_1_false`, `printed_eq_1_1_counterexample`, `printed_eq_5_4_false`, `printed_eq_5_4_counterexample`, `printed_eq_6_1_false`, `printed_eq_6_1_counterexample`, `intended_domain_joint_nonvacuity` |

## Build & Verification

```bash
lake build
```
