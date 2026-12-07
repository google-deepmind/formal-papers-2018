# $\epsilon$-MSR Codes: Contacting Fewer Code Blocks for Exact Repair (`arXiv:1807.01166v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Venkatesan Guruswami, Satyanarayana V. Lokam, and Sai Vikneshwar Mani Jayaraman, *$\epsilon$-MSR Codes: Contacting Fewer Code Blocks for Exact Repair* (`arXiv:1807.01166v1`).

## Formalization Notes

### 1. Helper-node count and parameter range in Theorem 3.4

- **Location**: `tau-optimal-repair.tex`, lines 176–180 (Theorem 3.4 in `arXiv:1807.01166v1`).
- **Source statement**: Given positive integers $r$, $s \le r$, $u > 3$, and $\epsilon > 0$, Theorem 3.4 asserts an $(\mathcal{N}, \mathcal{K} = \mathcal{N} - r, \mathcal{T} = \mathcal{N} - s, \mathcal{L})_{\mathbb{B}}$ $\epsilon$-MSR code with the $(\mathcal{T} = \mathcal{N} - s, \mathcal{T}')$-repair property, constructed in the proof (line 180) by combining the outer AG code of length $M = \mathcal{N}$ with the inner $(n = q, k = q - r, t = s + k - 1, \ell = s^q)_{\mathbb{B}}$ Ye–Barg MSR code from Construction 3.1.
- **Note**: In Construction 3.1 (`tau-optimal-repair.tex`, line 4) and Lemma 3.2 (`tau-optimal-repair.tex`, line 76), the number of contacted helper blocks is $\mathcal{T} = M - n + t$. Substituting $M = \mathcal{N}$, $n = q$, and $t = s + (q - r) - 1$ yields
  $$\mathcal{T} = \mathcal{N} - q + (s + q - r - 1) = \mathcal{N} - r + s - 1,$$
  which also matches the relation $s = \mathcal{T} - \mathcal{K} + 1 = (\mathcal{N} - r + s - 1) - (\mathcal{N} - r) + 1$ in Definition 1.2 (`introduction.tex`, line 32). Moreover, the inner Ye–Barg requirement $t < n - 1$ (and $\mathcal{T} < \mathcal{N} - 1$) requires strict inequality $s < r$ rather than $s \le r$. Writing $\mathcal{T} = \mathcal{N} - s$ underestimates the required helper count whenever $2s > r + 1$ (for example, $r = 4, s = 3$ gives $\mathcal{T} = \mathcal{N} - 2 > \mathcal{N} - 3 = \mathcal{N} - s$, leaving $2 > r - s$ uncontacted helpers beyond the $r - s$ interpolation equations in Claim 3.1 / Appendix A.3), and for $s = 1$ gives $\mathcal{T} = \mathcal{N} - 1$, violating $\mathcal{T} < \mathcal{N} - 1$.
- **Formalization & Counterexample**:
  - Counterexample: `Papers.arxiv_1807_01166.ttPrimeHelperCount_counterexample` (`Papers/arxiv_1807_01166/Main.lean`) verifies the parameter failure for $r = 4, s = 3$ on the RTGE–Ye–Barg carrier (`C_out = ⊤` over `ZMod 5`, $M = n = 5$).
  - Sharp statements: `Papers.arxiv_1807_01166.exists_ttPrimeEpsMSR_of_functionField` and `Papers.arxiv_1807_01166.exists_infinite_ttPrimeEpsMSR_family` (`Papers/arxiv_1807_01166/Main.lean`) prove the full construction for all $1 \le s < r$ with the sharp helper count $\mathcal{T} = \mathcal{N} - r + s - 1$ and explicit prime-field upper bound $|\mathbb{B}| \le (2 (q r)^2 + 2) \mathcal{N}$.

### 2. Subpacketization equation in Definition 1.2

- **Location**: `introduction.tex`, lines 31–32 (Definition 1.2 in `arXiv:1807.01166v1`).
- **Source statement**: Definition 1.2 writes $\mathcal{C} = [n, k \ell, d_{\min} = n - k + 1, \ell = s^n]$ with $s = \mathcal{T} - k + 1$, carrying over the Ye–Barg exponential subpacketization $\ell = s^n$ from Definition A.1.
- **Note**: The paper's actual $\epsilon$-MSR codes (Construction 3.1, Lemma 3.2, Theorem 3.4) achieve logarithmic subpacketization $\mathcal{L} = N s^q = O_{s,q,u}(\log \mathcal{N}) \neq s^{\mathcal{N}}$. Keeping $\ell = s^n$ inside the definition of $(\mathcal{T}, \mathcal{T}')$-repair excludes the paper's own construction.
- **Formalization & Counterexample**:
  - Counterexample: `Papers.arxiv_1807_01166.ttPrimeSubpacket_typo_counterexample` (`Papers/arxiv_1807_01166/Defs.lean`) verifies that $\mathcal{L} = N s^q \neq s^{\mathcal{N}}$ both concretely on `Fin 3 × (Fin 5 → Fin 2)` ($3 \cdot 2^5 = 96 \neq 32 = 2^5$) and for all $N \ge 2$ when $s = 1$.
  - Sharp definitions: `Papers.arxiv_1807_01166.HasTTPrimeRepair` and `Papers.arxiv_1807_01166.HasBalancedTTPrimeRepair` (`Papers/arxiv_1807_01166/Defs.lean`) omit the $\ell = s^n$ constraint, and `hasBalancedTTPrimeRepair_rtgeCode` / `hasTTPrimeRepair_rtgeCode` (`Papers/arxiv_1807_01166/Construction.lean`) establish Lemma 3.2 directly for all RTGE–Ye–Barg parameters.

### 3. Lower bound $u + 2 \le \sqrt{q}$ for large $\epsilon$ in Theorem 3.3

- **Location**: `tau-optimal-repair.tex`, lines 90–92 and line 172 (Theorem 3.3 in `arXiv:1807.01166v1`).
- **Source statement**: Theorem 3.3 assumes only $u > 3$, $\epsilon > 0$, and a square prime power $q > 2 (u + 1)^2 (r / \epsilon)^2$, and in line 172 invokes $2 (u + 1)^2 (r / \epsilon)^2 \ge ((u + 1)(r - 1)/\epsilon + 1)^2$.
- **Note**: For very large $\epsilon$ (such as $u = 4, r = 2, \epsilon = 100$), $q = 4$ ($q_0 = 2$) satisfies $q > 2 (u + 1)^2 (r / \epsilon)^2 = 0.02$, yet line 172 fails and no linear code of length $N = (q_0 - 1) g = g$ can have dimension $K = u g = 4g$ for any $g \ge 1$. The AG construction requires $u + 2 \le q_0$ (which holds automatically from $q > 2 (u + 1)^2 (r / \epsilon)^2$ whenever $\epsilon \le r$, in particular for the coding-theoretic regime $0 < \epsilon < r - 1$).
- **Formalization & Counterexample**:
  - Counterexample: `Papers.arxiv_1807_01166.theorem_ag1_largeEps_counterexample` (`Papers/arxiv_1807_01166/AGCodes.lean`) verifies the failure of line 172 and the impossibility of `Module.finrank k C = 4 * g` at $q_0 = 2, u = 4, r = 2, \epsilon = 100$.
  - Sharp statements: `Papers.arxiv_1807_01166.exists_agCode_family_over_field` and `Papers.arxiv_1807_01166.exists_agCode_family` (`Papers/arxiv_1807_01166/AGCodes.lean`) assume the sharp condition `u + 2 ≤ q₀` (with corollary `exists_agCode_family_of_le_r` deriving `u + 2 ≤ q₀` automatically when `ε ≤ r`). Note that Theorem 3.4 (`exists_infinite_ttPrimeEpsMSR_family` in `Main.lean`) chooses `q₀` existentially and holds unconditionally for all `ε > 0`.

## Source & Attribution

- **Title**: *$\epsilon$-MSR Codes: Contacting Fewer Code Blocks for Exact Repair*
- **Author(s)**: Venkatesan Guruswami, Satyanarayana V. Lokam, Sai Vikneshwar Mani Jayaraman
- **Copyright**: Copyright © 2018 Venkatesan Guruswami, Satyanarayana V. Lokam, Sai Vikneshwar Mani Jayaraman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1807.01166 (`arXiv:1807.01166v1`); arXiv cs.IT (2018)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every declaration in `Papers.arxiv_1807_01166` is proved with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Definitions & Parity-Check Characterization (`Defs.lean`)**: Formalizes $\epsilon$-MSR array codes (`IsEpsMSRCode`, `IsGeneralEpsMSRCode`, Definition 1.1), specialization to MSR codes at $\epsilon = 0$ (`IsEpsMSRCode.isMSRCode_of_zero`), the $(\mathcal{T}, \mathcal{T}')$-repair and load-balanced $(\mathcal{T}, \mathcal{T}')$-repair properties (`HasTTPrimeRepair`, `HasBalancedTTPrimeRepair`, `ttPrimeSubpacket_typo_counterexample`, Definition 1.2), the $t$-optimal repair property (`HasTOptimalRepair`, Definition A.1), and the thick-column rank characterization of vector MDS codes (`isMDSArrayCode_arrayCheckedBy_iff`, Section 2.1).
- **Ye–Barg Inner Code (`YeBarg.lean`)**: Formalizes Ye–Barg Construction IV (`yeBargParityCheck`, `yeBargCode`, Construction A.1), existence of $sn$ distinct scalars (`exists_injective_yeBargScalars`), the MDS property (`isMDSArrayCode_yeBargCode`), and $t$-optimal repair via shifted annihilator polynomials and Vandermonde interpolation (`hasTOptimalRepair_yeBargCode`, `isMSRCode_yeBargCode`, Lemma A.1).
- **Block-Diagonal Construction & Single-Node Repair (`Construction.lean`)**: Formalizes the Rawat–Tamo–Guruswami–Efremenko block-diagonal construction instantiated with the Ye–Barg inner code (`rtgeParityCheck`, `rtgeCode`, Constructions 2.1 and 3.1), existence of injective product scalars over fields of size $|F| > M(ns)^2 + 1$ (`exists_rtgeScalars`), the MDS property (`isMDSArrayCode_rtgeCode`, Lemma A.2 / Appendix A.2), exact cardinality of compulsory helper sets (`compulsoryHelperSet`, `ncard_compulsoryHelperSet`), single-node linear repair via polynomial interpolation (`singleNodeRepair_rtgeCode`, Claim 3.1 / Appendix A.3), and load-balanced $(\mathcal{T}, \mathcal{T}')$-repair (`balancedTTPrimeRepair_rtgeCode`, `hasBalancedTTPrimeRepair_rtgeCode`, `hasTTPrimeRepair_rtgeCode`, Lemma 3.2).
- **Garcia–Stichtenoth Tower Genus (`GarciaStichtenothGenus.lean`)**: Proves the exact genus formula `genus_fullField_eq` (`gsGenus r n = (r^((n + 2) / 2) - 1) * (r^((n + 1) / 2) - 1)`), strict monotonicity (`gsGenus_strictMono`), and upper bound (`gsGenus_le`) for the full second Garcia–Stichtenoth tower `FunctionField.GarciaStichtenoth.fullField K r n` directly from `PaperLib.FieldTheory.FunctionField.GarciaStichtenothTower` and `TauCeti`.
- **Algebraic-Geometry Outer Codes & Full-Weight Bound (`AGCodes.lean`)**: Formalizes unit-scaled functional Goppa codes $C_{\mathcal{L}}(R, G, \mathbf{v})$ (`scaledGoppaEvalLinearMap`, `scaledGoppaEvalCode`, Appendix A.4), monomial equivalence to unscaled Goppa codes (`isMonomialEquivalent_goppaEvalCode_scaledGoppaEvalCode`), Riemann–Roch dimension and designed distance bounds (`proposition_rr`, Proposition A.3), the Jin–Xing truncated inclusion-exclusion bound showing at least $q^{(u-1)g}$ full-weight codewords (`card_fullWeight_ge_of_functionField`), unconditional explicit infinite AG-code families instantiated via the Garcia–Stichtenoth optimal tower (`exists_finiteField_card_eq_sq`, `exists_agCode_family_over_field`, `exists_agCode_family`, `exists_agCode_family_of_le_r`, `theorem_ag1_largeEps_counterexample`, Theorem 3.3), square prime-power threshold existence (`exists_primePower_sq_gt_threshold`), and logarithmic subpacketization and field-size scaling identities (`subpacketization_and_fieldSize_scaling`, Theorem 3.4).
- **Unconditional End-to-End Infinite Family (`Main.lean`)**: Constructs prime fields $B = \mathbb{Z}/p\mathbb{Z}$ with $M < |B| \le 2 M$ via Bertrand's postulate (`exists_primeField_card_between`), composes the outer AG code and inner Ye–Barg/RTGE construction for any optimal function field (`exists_ttPrimeEpsMSR_of_functionField`) and unconditionally for arbitrarily large code lengths $\mathcal{N}$ via the Garcia–Stichtenoth tower (`exists_infinite_ttPrimeEpsMSR_family`, Theorem 3.4) for all $1 \le s < r$, $u \ge 4$, and $\epsilon > 0$, achieving sharp helper count $\mathcal{T} = \mathcal{N} - r + s - 1$, logarithmic subpacketization $\mathcal{L} \le C_{\mathrm{sub}} \log \mathcal{N}$, and linear prime-field size $|\mathbb{B}| \le C_{\mathrm{field}} \mathcal{N}$ (together with the counterexample `ttPrimeHelperCount_counterexample` for $\mathcal{T} = \mathcal{N} - s$; see `## Formalization Notes`).

## Module Map

- `Papers/arxiv_1807_01166.lean` — Root umbrella importing all modules below.
- `Papers/arxiv_1807_01166/Defs.lean` — Core coding-theoretic definitions and parity-check MDS criterion.
- `Papers/arxiv_1807_01166/YeBarg.lean` — Ye–Barg Construction IV and $t$-optimal repair proof.
- `Papers/arxiv_1807_01166/Construction.lean` — RTGE block-diagonal construction, MDS proof, and $(\mathcal{T}, \mathcal{T}')$-repair proof.
- `Papers/arxiv_1807_01166/GarciaStichtenothGenus.lean` — Exact genus formula and monotonicity for the Garcia–Stichtenoth optimal tower.
- `Papers/arxiv_1807_01166/AGCodes.lean` — Scaled functional AG codes, Riemann–Roch parameters, Jin–Xing full-weight bound, and unconditional Garcia–Stichtenoth AG-code family (Theorem 3.3).
- `Papers/arxiv_1807_01166/Main.lean` — Bertrand prime-field construction, end-to-end single-curve and unconditional infinite-family $\epsilon$-MSR code instantiations (Theorem 3.4), and counterexample for $\mathcal{T} = \mathcal{N} - s$.
