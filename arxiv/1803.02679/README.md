# Inner Product in Highest-Weight Representation

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chuanzhong Li, Zhisheng Liu, and Bao Shou, *Inner Product in Highest-Weight Representation*, `arXiv:1803.02679v2` (`2024-07-09`, `inner_product.tex`).

## Source & Attribution

- **Title**: *Inner Product in Highest-Weight Representation*
- **Author(s)**: Chuanzhong Li, Zhisheng Liu, Bao Shou
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1803.02679 (`arXiv:1803.02679v2`, submitted 2018-03-07, updated 2024-07-09); arXiv math-ph (2018)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, lemma, proposition, conjecture, algorithm, example, and appendix calculation in the compiled text of `arXiv:1803.02679v2` (`inner_product.tex`) is formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

All declarations live in `namespace Papers.arxiv_1803_02679` and are stated directly on canonical carriers:

- Mathlib's Chevalley--Serre basis `LieAlgebra.Basis ι H` of a finite-dimensional split semisimple Lie algebra `L` over a characteristic-zero field `K`,
- TauCeti's Verma and irreducible highest-weight modules `TauCeti.VermaModule b.base lam`, `TauCeti.irreducibleQuotient b.base lam`, minuscule predicate `TauCeti.IsMinuscule`, and concrete simple Lie algebras and fundamental modules `TauCeti.DynkinType` (`A_l`, `B_l`, `C_l`, `D_l`, `E_6`, `E_7`, `E_8`, `F_4`, `G_2`),
- `PaperLib.LinearAlgebra.RootSystem.WeightLattice` (`PaperLib.RootPairing.IsMinusculeWeight`) and the Chevalley involution, contravariant anti-automorphism, and nondegenerate Shapovalov bilinear form `PaperLib.LieAlgebra.Basis.irreducibleShapovalovForm` in `PaperLib.Algebra.Lie.ShapovalovForm`.

Every section, theorem, lemma, proposition, conjecture, algorithm, example, Table 1 minuscule classification across all simple Dynkin types (with equivalence to `HasMinusculeStrings` and `PaperLib.RootPairing.IsMinusculeWeight` over arbitrary characteristic-zero splitting fields without assuming algebraic closure), and Appendix A calculation is formalized. Four discrepancies in `arXiv:1803.02679v2` (transposed pairings in the Section 3.2 `G_2` display, an `A_2` counterexample to Conjecture 1, missing single-step unit-label and full-power hypotheses in Proposition 3 with `A_2` and `B_2` counterexamples, and a final multiplication slip in Appendix A) are documented with compiling Lean witnesses and repaired statements in [Formalization Notes](#formalization-notes).

## Section-to-Module Map

| Source section / result (`arXiv:1803.02679v2`) | Lean module | Key declarations (`Papers.arxiv_1803_02679.*`) |
| --- | --- | --- |
| Shapovalov contravariant bilinear form on `L(Λ)` | `PaperLib/Algebra/Lie/ShapovalovForm.lean` | `PaperLib.LieAlgebra.Basis.chevalleyInvolution`, `shapovalovAntiAut`, `vermaShapovalovForm`, `irreducibleShapovalovForm`, `irreducibleShapovalovForm_nondegenerate` |
| §1 Eq. (1.2): Mikhaylov path superposition & inner product | `Basic.lean` | `lowerWord`, `raiseWord`, `pathWeight`, `pathState`, `IsWeightPath`, `pathInner`, `mikhaylovCoeff`, `mikhaylovState`, `shapovalovForm_mikhaylovState_self`, `pathInner_eq_raiseWord_reverse` |
| §1 Example 1 (Fig. 1): `A_3` fundamental rep `ρ_2` | `Minuscule.lean` | `a3Path1`, `a3Path2`, `a3LowestPath`, `a3Path1_state_eq_a3Path2`, `a3Path_inner_eq_one`, `a3LowestPath_inner_eq_one` |
| §2 Weight-system algorithm (`L256--269`, Example 2, Figs. 1 & 3) | `WeightSystem.lean` | `WeightSystemMem`, `weightSystemMem_iff_genWeightSpace_ne_bot`, `exists_isWeightPath_of_weightSystemMem`, `algWeightClosure`, `isWeightClosureClosed`, `genWeightSpace_ne_bot_iff_mem_algWeightClosure`, `a3Omega2_weightSystem_exact`, `g2Omega2_weightSystem_exact` |
| §2 Eqs. (2.1)--(2.2): Chevalley relations & shifted Cartan action | `Basic.lean` | `lie_e_f_eq_ite`, `lie_e_f_eq_lie_h_add`, `lie_e_f_comm_of_ne`, `lie_cartan_lowerWord`, `lie_cartan_pathState` |
| §2 Eqs. (2.5)--(2.7): simple-root `𝔰𝔩_2` weight strings | `SpecialStates.lean` | `weightString_apply_h'_eq_sub` |
| §3.1 Theorem 1 (`L301--321`): orthogonality across distinct levels | `Basic.lean` | `pathInner_eq_zero_of_length_ne` |
| §3.1 Lemma 2 (`L326--332`) & Theorem 3 (`L335--351`): orthogonality of distinct weights | `Basic.lean` | `pathWeight_eq_iff_count_eq`, `pathInner_eq_zero_of_weight_ne`, `pathInner_eq_zero_of_count_ne` |
| §3.2 Eqs. (3.1)--(3.6), Prop. 1 & Prop. 2 | `Basic.lean` | `lie_e_lowerWord`, `lie_e_lowerPow_of_lie_e_eq_zero`, `lie_e_lowerPow_lowerWord`, `lie_e_blockWord`, `lie_e_blockWord_cutoff` |
| §3.2 Theorem 4 (`L447--543`, Fig. 2): raising closure of weight-diagram paths | `Recursion.lean` | `lie_e_pathState_mem_genWeightSpace`, `lie_e_pathState_mem_span_weightPaths`, `raiseWord_pathState_mem_span_weightPaths` |
| §3.2 Algorithm 1 (`L550--556`): executable recursive inner-product algorithm | `Recursion.lean` | `algWeight`, `algRaise`, `algInner`, `algInnerFast`, `algRaise_sound`, `algInner_sound`, `algInnerFast_sound`, `pathInner_cons_blockWord`, `pathInner_cons_blockWord_cutoff` |
| §3.2 Theorem 5 (`L564--586`, Fig. 3): path dependence on `G_2` `(0, 1)` | `Examples.lean` | `g2Basis`, `g2Omega2`, `g2ZeroPathSec3_1`, `g2ZeroPathSec3_2`, `g2ZeroPathSec3_1_norm`, `g2ZeroPathSec3_2_1_inner`, `g2ZeroPathSec3_2_norm`, `g2ZeroPathStates_linearIndependent`, `exists_valid_weightPaths_same_weight_pathInner_ne` |
| §4.1 Conjecture 1 (`L616--620`): step-coefficient positivity & unitarity | `SpecialStates.lean` | `blockStepCoeff`, `ConjectureOneHolds`, `pathInner_nonneg_of_conjectureOneHolds`, `pathInner_self_nonneg_of_conjectureOneHolds`, `blockStepCoeff_nonneg_of_string_length_le_two`, `conjectureOneHolds_sl2`, `conjectureOne_counterexample_A2` |
| §4.1 Proposition 3 (Eqs. (4.5)--(4.6), `L657--683`) & `n_0 ≠ Λ^0_{i_0}` (`L690--703`) | `SpecialStates.lean` | `specialStateWord`, `singleStepFactor`, `SingleStepAnnihilated`, `SingleStepUnitLabel`, `specialState_norm_general`, `specialState_norm_repaired`, `specialState_suffix_norm_repaired`, `specialState_norm_prepend_pow`, `prop3_unguarded_counterexample_A2`, `prop3_unguarded_counterexample_B2_fundamental` |
| §4.2 `A_4` `ρ_2` diagram & Table 1 (`L710--738`): minuscule weights | `Minuscule.lean` | `IsMinusculeFundamentalNode`, `a4PathMid_inner_eq_one`, `a4PathLowest_inner_eq_one` |
| §4.2 Theorem 6 (`L750--781`, Eqs. (4.7)--(4.8)): minuscule unit inner product | `Minuscule.lean` | `HasMinusculeStrings`, `IsMinuscule.hasMinusculeStrings`, `pathState_eq_of_hasMinusculeStrings`, `pathInner_eq_one_of_hasMinusculeStrings`, `pathState_eq_of_isMinuscule`, `pathInner_eq_one_of_isMinuscule` |
| §4.2 Table 1 full simple classification & arbitrary char-0 equivalence | `MinusculeClassification.lean` | `hasMinusculeStrings_iff_isMinusculeWeight`, `isMinuscule_iff_isMinusculeWeight`, `pathInner_eq_one_of_isMinusculeWeight`, `isMinusculeFundamentalNode_iff_isMinusculeWeight_simplyConnected`, `isMinusculeFundamentalNode_iff_hasMinusculeStrings`, `pathInner_fundamentalModule_eq_one_of_isMinusculeFundamentalNode`, `not_hasMinusculeStrings_B2_zero`, `not_hasMinusculeStrings_G2_zero`, `not_hasMinusculeStrings_G2_one` |
| Appendix A (`L905--1082`, Figs. 4 & 5, Eq. (A.1)): `G_2` `(0, 1)` worked computations | `Examples.lean` | `g2Path3m1_norm` .. `g2Path2m1_norm`, `g2PathA` .. `g2PathD`, `g2PathA_reduction_steps`, `g2PathA_norm`, `g2PathB_norm`, `g2PathC_norm`, `g2PathD_norm`, `g2PathA_g2PathD_inner` |

## Entry Point

Import the individual modules under `Papers.arxiv_1803_02679`:

- `Papers.arxiv_1803_02679.Basic`
- `Papers.arxiv_1803_02679.Recursion`
- `Papers.arxiv_1803_02679.Examples`
- `Papers.arxiv_1803_02679.SpecialStates`
- `Papers.arxiv_1803_02679.WeightSystem`
- `Papers.arxiv_1803_02679.Minuscule`
- `Papers.arxiv_1803_02679.MinusculeClassification`

## Formalization Notes

The following discrepancies were identified in the compiled LaTeX source of Chuanzhong Li, Zhisheng Liu, and Bao Shou, *Inner Product in Highest-Weight Representation* (`arXiv:1803.02679v2`, `inner_product.tex`). Each item is verified by compiling Lean witnesses on genuine Lie-algebra highest-weight modules under standard Lean axioms.

### 1. Transposed values in the Section 3.2 `G_2` `(0, 1)` display (`L584--585`)

- **Source location**: Section 3.2, unnumbered display equations following Theorem 5 (`L574--586`), `inner_product.tex` (`arXiv:1803.02679v2`).
- **Discrepancy**: For the two zero-weight states in the second fundamental representation `(0, 1)` of `G_2`,
  $$|\upsilon^{5,1}_{(0,0)}\rangle = E_2^- E_1^- E_1^- E_1^- E_2^- |\Lambda_2\rangle, \qquad |\upsilon^{5,2}_{(0,0)}\rangle = E_1^- E_2^- E_1^- E_1^- E_2^- |\Lambda_2\rangle,$$
  lines `L584--585` display $\langle \upsilon^{5,2}_{(0,0)} | \upsilon^{5,1}_{(0,0)} \rangle = 24$ and $\langle \upsilon^{5,2}_{(0,0)} | \upsilon^{5,2}_{(0,0)} \rangle = 36$, transposing the two entries. The exact Shapovalov pairings are $\langle \upsilon^{5,2}_{(0,0)} | \upsilon^{5,1}_{(0,0)} \rangle = 36$ and $\langle \upsilon^{5,2}_{(0,0)} | \upsilon^{5,2}_{(0,0)} \rangle = 24$, which agree with the authors' own detailed calculation in Appendix A (`L974--1008`, Eq. (A.1), where the superscripts `1` and `2` are interchanged).
- **Lean witnesses (`Examples.lean`)**:
  - `g2ZeroPathSec3_2_1_inner`: `pathInner g2Basis g2Omega2 g2ZeroPathSec3_2 g2ZeroPathSec3_1 = 36` (with `g2ZeroPathSec3_2_1_inner_ne_24 : ... ≠ 24`).
  - `g2ZeroPathSec3_2_norm`: `pathInner g2Basis g2Omega2 g2ZeroPathSec3_2 g2ZeroPathSec3_2 = 24` (with `g2ZeroPathSec3_2_norm_ne_36 : ... ≠ 36`).
  - Theorem 5 (path dependence of the inner product) remains true, as `72 ≠ 36` and `72 ≠ 24` (`g2ZeroPath_inner_path_dependent`, `exists_valid_weightPaths_same_weight_pathInner_ne`).

### 2. Counterexample to Conjecture 1 for general dominant integral weights (`L616--618`)

- **Source location**: Section 4.1, Conjecture 1 (`L616--618`), `inner_product.tex` (`arXiv:1803.02679v2`, explicitly stated by the authors as an unproved conjecture).
- **Discrepancy**: Conjecture 1 asserts that every block coefficient $n_k (\Lambda^k_i - (n_k - 1))$ appearing on the right-hand side of Eq. (3.6) (`L433--436`) is nonnegative. While this holds whenever every simple-root string has length at most $3$ (i.e., $p + q \le 2$; proved in `blockStepCoeff_nonneg_of_string_length_le_two`) and for every dominant integral weight of $\mathfrak{sl}_2$ (`conjectureOneHolds_sl2`), it does not hold in general for dominant integral highest weights. In type `A_2` with highest weight $\Lambda = 2\omega_1 + \omega_2$ and valid weight-diagram path $w = [0, 1, 0, 0]$ ($E_1^- E_2^- (E_1^-)^2 |\Lambda\rangle$), the raising operator $E_1^+$ does not annihilate the suffix state $E_2^- (E_1^-)^2 |\Lambda\rangle$, yet the leading block coefficient is $1 \cdot ((-1) - 0) = -1 < 0$ (even though the resulting state norm is positive, $\langle v_w | v_w \rangle = 4 > 0$).
- **Lean witnesses (`SpecialStates.lean`)**:
  - `conjectureOne_counterexample_A2`: proves `IsDominantIntegral a2Basis.base a2Weight21`, `IsWeightPath a2Basis a2Weight21 [0, 1, 0, 0]`, `⁅a2Basis.e 0, pathState a2Basis a2Weight21 [1, 0, 0]⁆ ≠ 0`, `blockStepCoeff a2Basis a2Weight21 0 1 [1, 0, 0] = -1`, `¬ ConjectureOneHolds a2Basis a2Weight21`, and `pathInner a2Basis a2Weight21 [0, 1, 0, 0] [0, 1, 0, 0] = 4`.
  - Conditional positivity under `ConjectureOneHolds` (`L619--620`) and the $p + q \le 2$ case are proved in `pathInner_nonneg_of_conjectureOneHolds`, `pathInner_self_nonneg_of_conjectureOneHolds`, `shapovalovForm_sum_self_nonneg_of_conjectureOneHolds`, and `blockStepCoeff_nonneg_of_string_length_le_two`.

### 3. Omitted hypotheses in Proposition 3 (`L657--683`)

- **Source location**: Section 4.1, Proposition 3 (Eqs. (4.5)--(4.6), `L657--683`), `inner_product.tex` (`arXiv:1803.02679v2`).
- **Discrepancy**: Proposition 3 states that if $|\lambda\rangle = \prod_{b=1}^{m_1} E_{j_b}^- (E_{i_1}^-)^{n_1} \cdots \prod_{b=1}^{m_l} E_{j_b}^- (E_{i_l}^-)^{n_l} \prod_{b=1}^{m_{l+1}} E_{j_b}^- |\Lambda\rangle$ satisfies the raising-annihilation constraints $E_{i_k}^+ |\Lambda^k\rangle = 0$ and $E_{j_{m_0-1}}^+ |\lambda'\rangle = 0$, then $\langle \lambda | \lambda \rangle = \prod_{k=1}^l (\Lambda^k_{i_k}!)^2$. Two hypotheses used implicitly in the proof are missing from the statement:
  1. $n_k = \Lambda^k_{i_k}$ for each repeated power block (invoked in the proof at `L670` without being listed in `L658--668`).
  2. Each single-step lowering operator $E_{j_b}^-$ in the separating segments acts on a weight whose $j_b$-th Dynkin label equals $1$ (used silently at `L674--675` when peeling $E_{j_b}^+ E_{j_b}^-$ with factor $1$ instead of $\Lambda'_{j_b}$).

  Without condition (2), the stated formula $\prod_{k=1}^l (\Lambda^k_{i_k}!)^2$ fails even for dominant integral highest weights where condition (1) holds, including fundamental representations of classical Lie algebras:
  - In type `A_2` with highest weight $\Lambda = 2\omega_1 + 2\omega_2$ and path `[1, 0, 0]` ($E_2^- (E_1^-)^2 |\Lambda\rangle$), $n_1 = \Lambda_1 = 2$ and all annihilation constraints hold, yet $\langle v | v \rangle = 16 \ne (2!)^2 = 4$ because $(\Lambda - 2\alpha_1)(h_2) = 4$.
  - In type `B_2` ($\mathfrak{so}_5$) with fundamental highest weight $\Lambda = \omega_1 = (1, 0)$ and path `[1, 0]` ($E_2^- E_1^- |\omega_1\rangle$), $n_1 = \Lambda_1 = 1$ and all annihilation constraints hold, yet $\langle v | v \rangle = 2 \ne (1!)^2 = 1$ because $(\omega_1 - \alpha_1)(h_2) = 2$.
- **Lean witnesses & repaired theorems (`SpecialStates.lean`)**:
  - Counterexamples: `prop3_unguarded_counterexample_A2` (`16 ≠ (2!)^2`) and `prop3_unguarded_counterexample_B2_fundamental` (`2 ≠ (1!)^2`).
  - General exact formula retaining the single-step Cartan label product `singleStepFactor` (without assuming unit labels): `specialState_norm_general`.
  - Repaired statements with explicit `SingleStepUnitLabel` and $n_k = \Lambda^k_{i_k}$ hypotheses: `specialState_norm_repaired` and `specialState_suffix_norm_repaired` (plus the leading-power extension `specialState_norm_prepend_pow` for `L690--703`).

### 4. Final arithmetic slip in Appendix A (`L1075--1077`)

- **Source location**: Appendix A (`L1055--1080`), `inner_product.tex` (`arXiv:1803.02679v2`).
- **Discrepancy**: In the worked evaluation of the lowest-weight path norm $\langle \upsilon^a_{(0,-1)} | \upsilon^a_{(0,-1)} \rangle$ for the second fundamental representation `(0, 1)` of `G_2`, lines `L1075--1076` correctly reduce the norm to $36 \langle \upsilon^a_{(0,0)} | \upsilon^b_{(0,0)} \rangle$ and cite Eq. (A.1) ($\langle \upsilon^a_{(0,0)} | \upsilon^b_{(0,0)} \rangle = 36$), but line `L1077` writes $12 \times 36$ (`= 432`) instead of $36 \times 36 = 1296$.
- **Lean witnesses (`Examples.lean`)**:
  - `g2PathA_reduction_steps`: verifies each stepwise reduction (`1296 = 3 * 432 = 12 * 108 = 36 * 36`).
  - `g2PathA_norm`: `pathInner g2Basis g2Omega2 g2PathA g2PathA = 1296`.
  - `g2PathA_norm_ne_432`: `pathInner g2Basis g2Omega2 g2PathA g2PathA ≠ 12 * 36`.
