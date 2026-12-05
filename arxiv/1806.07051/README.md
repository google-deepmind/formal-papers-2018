# Systematization of a 256-bit lightweight block cipher Marvin (`arXiv:1806.07051`)

Lean 4 formalization of the mathematical definitions, cipher constructions, S-box properties,
Wide Trail propagation theorem, and concrete refutations of false security and component claims
in *Systematization of a 256-bit lightweight block cipher Marvin* (`arXiv:1806.07051`), verified
entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

> **Scope note (Refuted Key Claims):** All sound definitions, cipher constructions (Algorithms 1–3),
> confirmed S-box metrics (bijectivity, algebraic degree 3, linear correlation $2^{-1}$), general
> involutive XLS decryption, and the cited Daemen–Rijmen [5] Wide Trail Four-Round Propagation
> Theorem are formalized in full. Several literal claims in `arXiv:1806.07051`—namely that
> Algorithm 3 is involutive with differential probability $2^{-2}$, that the linear layer $L$
> commutes with the nonlinear S-box layer $S$, that `PermuteSets` spreads a 1-bit change to 4
> blocks with branch number 5, and that four rounds of Marvin necessarily activate at least 40
> S-boxes with differential characteristic probability $\le 2^{-80}$—are mathematically false and
> are formally disproved under standard Lean axioms (see `## Refuted Key Results` and
> `## Formalization Notes`). Downstream claims specific to Marvin that depend strictly on these
> refuted intermediate steps are not asserted as unconditional theorems for Marvin.

## Source & Attribution

- **Title**: *Systematization of a 256-bit lightweight block cipher Marvin*
- **Author(s)**: Sukanya Saha, Krishnendu Rarhi, Abhishek Bhattacharya
- **Copyright**: Copyright © 2018 Sukanya Saha, Krishnendu Rarhi, Abhishek Bhattacharya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1806.07051 (`arXiv:1806.07051`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Algorithm 3 / Section 2.2.1 involutivity claim (main.tex:189, arXiv:1806.07051)**: disproved by `Papers.arxiv_1806_07051.not_involutive_marvinSBox`, `Papers.arxiv_1806_07051.orderOf_marvinSBoxEquiv`, and `Papers.arxiv_1806_07051.not_involutive_marvinSBoxLayer`. Standing-hypothesis non-vacuity: `Papers.arxiv_1806_07051.marvin_standing_hypotheses_nonvacuity`. Downstream results not formalized (depend on refuted Algorithm 3 involutivity): Section 4 (main.tex:313) claim that concrete Marvin decryption reuses Algorithm 3's S-box circuit unmodified.
- **Algorithm 3 / Section 2.2.1 differential probability `2⁻²` claim (main.tex:190, arXiv:1806.07051)**: disproved by `Papers.arxiv_1806_07051.marvinSBox_diffUniformity_eq_eight`, `Papers.arxiv_1806_07051.marvinSBox_maxDiffProb_eq_half`, and `Papers.arxiv_1806_07051.marvinSBox_maxDiffProb_ne_quarter`. Downstream results not formalized (depend on refuted Algorithm 3 differential probability `2⁻²`): concrete Marvin 4-round differential bound `2⁻⁸⁰` (main.tex:300) and 28-round bound `2⁻⁵⁶⁰` (main.tex:302) instantiated on Algorithm 3's S-box.
- **Section 3 commutativity claim `L ∘ S = S ∘ L` (main.tex:275, arXiv:1806.07051)**: disproved universally for every `16 × 16` binary matrix of branch number `≥ 3` by `Papers.arxiv_1806_07051.not_commute_matrixLBox_marvinSBox`. Downstream results not formalized (depend on refuted `L ∘ S = S ∘ L`): reordering of four Marvin rounds `(L ∘ PermuteSets ∘ S)⁴` into `pᵃ ∘ pᵇ ∘ pᵃ ∘ pᵇ` (main.tex:278) and direct application of the Wide Trail theorem to Marvin (main.tex:292).
- **Section 2.2.2 / Section 3 `PermuteSets` branch-number-5 claim (main.tex:231, main.tex:293, arXiv:1806.07051)**: disproved universally for every coordinate permutation on `MarvinState` by `Papers.arxiv_1806_07051.xlsCoordPermEquiv_oneBit_blockWeight`, `Papers.arxiv_1806_07051.xlsCoordPermEquiv_blockBranchNumber_eq_two`, `Papers.arxiv_1806_07051.marvin_coordPerm_setBranchNumber_eq_two`, and `Papers.arxiv_1806_07051.marvin_coordPerm_blockBranchNumber_ne_five`. Downstream results not formalized (depend on refuted `B(PermuteSets, Ξ) = 5`): Marvin active S-box product `8 × 5 = 40` (main.tex:294).
- **Theorem 3 (unnumbered Section 3 Marvin 4-round bound, main.tex:294, arXiv:1806.07051)**: the Section 3 claim of `40` active S-boxes and differential bound `2⁻⁸⁰` over four Marvin rounds is disproved on a genuine `RM(2, 5)` involutive branch-8 L-box (`rm25LBox`) and Set-preserving block-spreading `concretePermuteSets` by `Papers.arxiv_1806_07051.exists_marvin_fourRound_trail_lt_forty` (`16 < 40` active S-boxes and characteristic probability `2⁻²⁴ > 2⁻⁸⁰`). Downstream results not formalized (depend on refuted 4-round Marvin active S-box bound): Marvin-specific 4-round margins `2⁻⁴⁰` / `2⁻⁸⁰` (main.tex:298, main.tex:300) and 28-round margin `2⁻⁵⁶⁰` (main.tex:302).

## Formalization Notes

1. **Algorithm 3 S-box involutivity and differential uniformity (`main.tex:189-209`, `arXiv:1806.07051`)**:
   Algorithm 3 defines a 4-bit permutation (`marvinSBoxFun`) using 4 AND and 4 XOR gates.
   Direct computation shows it is bijective with exact algebraic degree `3`
   (`marvinSBox_algebraicDegree_eq_three`) and maximum nontrivial Walsh–Hadamard magnitude `8`
   (maximum linear correlation `2⁻¹`, `marvinSBox_maxLinearCorr_eq_half`; squared correlation
   `2⁻²`, `marvinSBox_maxLinearPotential_eq_quarter`). However, it is not involutive: on
   `0x3 = ![0, 0, 1, 1]`, `S(0x3) = 0xb` and `S(0xb) = 0x5 ≠ 0x3` (`not_involutive_marvinSBox`,
   lifting to the state S-box layer in `not_involutive_marvinSBoxLayer`), and its exact
   permutation order is `6` (`orderOf_marvinSBoxEquiv`, with two 3-cycles `(0x3, 0xb, 0x5)` and
   `(0x6, 0xe, 0x9)`). Furthermore, because input bit `a` enters only through `x = a ⊕ (b & c)`
   and `q = x & c`, flipping `a` whenever `c = 0` flips only `b' = x`, yielding 8 solutions out
   of 16 for the differential `(1000 → 0100)` (`marvinSBox_ddtCount_e0_e1`). Hence its
   differential uniformity is `8` and its maximum nontrivial differential probability is `2⁻¹`,
   not `2⁻²` (`marvinSBox_diffUniformity_eq_eight`, `marvinSBox_maxDiffProb_eq_half`,
   `marvinSBox_maxDiffProb_ne_quarter`).
2. **Non-commutativity of the L-box and S-box layers (`main.tex:275-278`, `arXiv:1806.07051`)**:
   Section 3 reorders four rounds of `L ∘ PermuteSets ∘ S` by asserting that the linear diffusion
   layer `L` commutes with the S-box layer `S`. In fact, any `l × l` binary matrix `M` (`l > 0`)
   with differential branch number `≥ 3` has every column of weight `≥ 2` and hence by counting
   at least one row of weight `≥ 2` (`exists_row_two_ones_of_branchNumber_ge_three`). Commuting
   with a columnwise S-box fixing `0` then forces `S` to be `F₂`-linear
   (`additive_of_commute_matrixLBox_sbox`), contradicting the nonlinearity of `marvinSBoxFun`
   (`not_commute_matrixLBox_marvinSBox`).
3. **Branch number of coordinate/Set permutations (`main.tex:219-239, 293`, `arXiv:1806.07051`)**:
   Any permutation of the 256 state bits (including every permutation of 4-bit Sets) maps a
   1-bit difference in a single block to a 1-bit difference in a single block
   (`xlsCoordPermEquiv_oneBit_blockWeight`), never spreading 1 bit to 4 blocks. Consequently,
   every coordinate permutation on `MarvinState` has exact branch number `2`—never `5`—with
   respect to blocks, 4-bit bundles, and 4-bit Sets (`xlsCoordPermEquiv_blockBranchNumber_eq_two`,
   `xlsCoordPermEquiv_bundleBranchNumber_eq_two`, `marvin_coordPerm_setBranchNumber_eq_two`,
   `marvin_coordPerm_blockBranchNumber_ne_five`).
4. **Missing figure files (`main.tex:68-81, 144-149, 212-217, 234-239, 246-251`) and concrete
   4-round counterexample (`main.tex:294-303`)**:
   The staged source `main.tex` references six figure files
   (`spn-str`, `fiest`, `new-cipher1`, `4bitsbox`, `perm`, `matrix`) that are absent from the
   staged source directory. Our refutations of `L ∘ S = S ∘ L` and `B(PermuteSets, Ξ) = 5` are
   universal and hold for *every* branch-`≥ 3` matrix `L` and *every* coordinate permutation
   `PermuteSets`. To verify joint non-vacuity of the paper's standing assumptions on `L` and
   `PermuteSets` (`marvin_standing_hypotheses_nonvacuity`), we construct an explicit symmetric involutive `16 × 16` binary matrix `rm25LBox`
   from the self-dual `[32, 16, 8]` binary Reed–Muller code `RM(2, 5)` (proving exact branch
   number `8` directly via a Shannon/Plotkin multivariate-polynomial weight bound
   `two_pow_sub_le_hammingNorm_of_totalDegree_le` over `Mathlib.Algebra.MvPolynomial`) together
   with a concrete Set-preserving, all-4-block-spreading permutation `concretePermuteSets`. For
   this valid Marvin instantiation, four rounds `(L ∘ P ∘ S)⁴` admit an explicit nontrivial
   differential trail (`marvinCounterexampleTrail`) activating only `16 < 40` S-boxes with
   characteristic probability `2⁻²⁴ > 2⁻⁸⁰` (`exists_marvin_fourRound_trail_lt_forty`).
5. **Pseudocode indexing conventions and implementation remarks (`main.tex:116-133, 158-179, 305-315`)**:
   Algorithms 1 and 2 in `main.tex` contain minor loop-bound and index-transposition typos (such
   as `For I = 0 TO L` for `l` columns and an unclosed `For J = 0 TO b` loop in Algorithm 2); we
   formalize the intended `s × l` and `b × s × l` column-S-box / row-L-box structure described in
   the accompanying text (`main.tex:135, 181-184, 268-272`). Section 4's empirical ARM Cortex-M3
   cycle estimate (`> 5200 cycles`) and prose mention of `GF(2^8)` round constants carry no
   formal mathematical statement; Section 4's algebraic decryption claim (`main.tex:313-315`) is
   proved in full generality for involutive `S` and `L` (`xlsEncryptEquiv_symm_of_involutive`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_1806_07051.Defs` | `LSState`, `XLSState`, `MarvinState`, Algorithms 1–3, DDT/Walsh metrics, weights, branch numbers, `DiffTrail4`, `LinearTrail4` |
| `Papers.arxiv_1806_07051.SBox` | Bijectivity, order `6`, algebraic degree `3`, linear correlation `2⁻¹`, and refutations of involutivity and `2⁻²` differential probability for Algorithm 3 |
| `Papers.arxiv_1806_07051.CipherStructure` | `Cslib.Crypto.SPN` bridges, `TauCeti` minimum-distance bridge, Section 4 involutive decryption, universal refutations of `L ∘ S = S ∘ L` and `B(PermuteSets) = 5` |
| `Papers.arxiv_1806_07051.WideTrail` | General Daemen–Rijmen [5] Four-Round Propagation Theorem (differential & linear), characteristic bounds, and `4`-/`28`-round parameter specializations |
| `Papers.arxiv_1806_07051.NonVacuityAndCounterexample` | `RM(2, 5)` symmetric involutive branch-8 `rm25LBox`, `concretePermuteSets`, 16-active-S-box 4-round counterexample, and unconditional non-vacuity witnesses |
| `Papers.arxiv_1806_07051` | Root re-export umbrella |

## Upstream Reuse

* `CslibFrontier.Crypto.Protocols.Cipher.FeistelNetworks` (`Cslib.Crypto.SPN.SPNState`,
  `spnSubstituteEquiv`, `spnRoundsEquiv`, `spnNetworkEquiv`, `bijective_spnNetworkEquiv`)
* `TauCeti.InformationTheory.Coding.MinimumDistance.Basic` (`Set.hammingMinDist`,
  `Set.hammingMinDist_eq_sInf_hammingNorm`)
* `Mathlib.InformationTheory.Hamming` (`hammingNorm`)
* `Mathlib.Algebra.MvPolynomial.{Basic, Degrees, Eval}` (`MvPolynomial`, `MvPolynomial.totalDegree`,
  `MvPolynomial.eval`, `MvPolynomial.X`)
