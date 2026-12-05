module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Gawrychowski, Florin Manea, Radosław
   Serafin, "Fast and Longest Rollercoasters", arXiv:1810.07422,
   https://arxiv.org/abs/1810.07422. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_07422.Runs
public import Papers.arxiv_1810_07422.Defs
public import Papers.arxiv_1810_07422.MaxQueue
public import Papers.arxiv_1810_07422.PatienceLIS
public import Papers.arxiv_1810_07422.AlternatingDecomp
public import Papers.arxiv_1810_07422.NK2Sweeps
public import Papers.arxiv_1810_07422.NK2OppSweep
public import Papers.arxiv_1810_07422.NK2SameDirSweep
public import Papers.arxiv_1810_07422.NK2Core
public import Papers.arxiv_1810_07422.NK2Phases
public import Papers.arxiv_1810_07422.RollercoasterNK2
public import Papers.arxiv_1810_07422.MongeDefs
public import Papers.arxiv_1810_07422.MongeSMAWK
public import Papers.arxiv_1810_07422.UnitMongeCore
public import Papers.arxiv_1810_07422.UnitMongeCompress
public import Papers.arxiv_1810_07422.DominanceCount
public import Papers.arxiv_1810_07422.UnitMongeMul
public import Papers.arxiv_1810_07422.TiskinCombing
public import Papers.arxiv_1810_07422.TiskinLIS
public import Papers.arxiv_1810_07422.RollercoasterNLog2Props
public import Papers.arxiv_1810_07422.RollercoasterNLog2
public import Papers.arxiv_1810_07422.RollercoasterNLog2Recovery
public import Papers.arxiv_1810_07422.LowerBoundFamily
public import Papers.arxiv_1810_07422.LowerBound

/-!
# Fast and Longest Rollercoasters (`arXiv:1810.07422`)

Complete Lean 4 formalization of Paweł Gawrychowski, Florin Manea, and Radosław Serafin,
*Fast and Longest Rollercoasters* (`arXiv:1810.07422`), proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) across 24 submodules.

## Main definitions

* `Papers.arxiv_1810_07422.IsKRollercoaster`,
  `Papers.arxiv_1810_07422.IsKRollercoasterSubseq`,
  `Papers.arxiv_1810_07422.maxKRollercoasterLength`: $k$-rollercoasters, $k$-rollercoaster
  subsequences, and longest $k$-rollercoaster length.
* `Papers.arxiv_1810_07422.MaxQueue`: real-time worst-case $O(1)$ max-queue (Lemma 3).
* `Papers.arxiv_1810_07422.patienceLISCap`, `Papers.arxiv_1810_07422.patienceLISRange`:
  Algorithm 1 (patience sorting with capped piles and range LIS/LDS).
* `Papers.arxiv_1810_07422.alternatingKDecomp`: alternating $k$-decomposition (Lemma 1).
* `Papers.arxiv_1810_07422.rollercoasterNK2`: Algorithm 2 ($O(nk^2)$ DP and $O(n)$ traceback).
* `Papers.arxiv_1810_07422.IsAntiMonge`,
  `Papers.arxiv_1810_07422.IsFallingStaircaseAntiMonge`,
  `Papers.arxiv_1810_07422.distributionMatrix`,
  `Papers.arxiv_1810_07422.IsPermutationMatrix`, `Papers.arxiv_1810_07422.smawk`: Monge,
  anti-Monge, unit-Monge, distribution matrices, and SMAWK column/row maxima.
* `Papers.arxiv_1810_07422.buildTiskinLISOracle`,
  `Papers.arxiv_1810_07422.buildTiskinLDSOracle`: Tiskin's $O(n \log^2 n)$-time,
  $O(\log n)$-query implicit LIS/LDS-in-range oracle.
* `Papers.arxiv_1810_07422.computeRollercoasterNLog2`,
  `Papers.arxiv_1810_07422.findLongestRollercoasterNLog2`: Algorithm 3 ($O(n \log^2 n)$ DP) and
  Section 5 $O(n \log n)$ recovery of an explicit longest $k$-rollercoaster.
* `Papers.arxiv_1810_07422.fredmanPerm`, `Papers.arxiv_1810_07422.uPerm`: Fredman's family
  $\Gamma$ and the block permutation family $U(n, k)$ for the comparison lower bound.

## Main results

* `Papers.arxiv_1810_07422.erdosSzekeres_theorem`,
  `Papers.arxiv_1810_07422.dilworth_sequence_theorem` (**Theorems 1–2**).
* `Papers.arxiv_1810_07422.alternatingKDecomp_spec`,
  `Papers.arxiv_1810_07422.prop_alternations`,
  `Papers.arxiv_1810_07422.lemma_split_inc`, `Papers.arxiv_1810_07422.lemma_split_dec`,
  `Papers.arxiv_1810_07422.MaxQueue.pushBack_spec`,
  `Papers.arxiv_1810_07422.rollercoaster_nk2_theorem` (**Lemmas 1–3, Proposition 1,
  Theorem 3**, and Section 5 $O(n)$ reconstruction).
* `Papers.arxiv_1810_07422.obs_monge_row_col_shift`,
  `Papers.arxiv_1810_07422.obs_antiMonge_iff_two_by_two`,
  `Papers.arxiv_1810_07422.revFallingStaircase_rowMaxima_spec`,
  `Papers.arxiv_1810_07422.fallingStaircase_colMaxima_spec`,
  `Papers.arxiv_1810_07422.lisMatrix_isAntiMonge`,
  `Papers.arxiv_1810_07422.tiskin_perm_matrix_exists`,
  `Papers.arxiv_1810_07422.buildTiskinLISOracle_spec` (**Observations 1–2, Lemmas 4–5,
  Corollary 1, Definitions 1–2, Tiskin Theorem 4.10**).
* `Papers.arxiv_1810_07422.rollercoaster_glue_inc`,
  `Papers.arxiv_1810_07422.longest_rollercoaster_last_run_is_lis`,
  `Papers.arxiv_1810_07422.prop_inc_recurrence`,
  `Papers.arxiv_1810_07422.obs_inc_bounded_eq`,
  `Papers.arxiv_1810_07422.prop_incStepMatrix_fallingStaircaseAntiMonge`,
  `Papers.arxiv_1810_07422.prop_inc_split_colMax`,
  `Papers.arxiv_1810_07422.computeMidStep_spec`,
  `Papers.arxiv_1810_07422.rollercoaster_nlog2_theorem`,
  `Papers.arxiv_1810_07422.recoverRollercoasterNLog2_spec`,
  `Papers.arxiv_1810_07422.findLongestRollercoasterNLog2_spec` (**Lemmas 6–8, Propositions 2–4,
  Observation 3, Theorem 4**, and Section 5 $O(n \log n)$ reconstruction).
* `Papers.arxiv_1810_07422.prop_gamma_unique_split`,
  `Papers.arxiv_1810_07422.prop_U_unique_partition`,
  `Papers.arxiv_1810_07422.fredman_lemma`,
  `Papers.arxiv_1810_07422.leaf_consistent_unique_U`,
  `Papers.arxiv_1810_07422.rollercoaster_comparison_lower_bound`,
  `Papers.arxiv_1810_07422.rollercoaster_comparison_lower_bound_real` (**Propositions 5–6,
  Lemmas 9–10, Theorem 5**).

## References

* Paweł Gawrychowski, Florin Manea, Radosław Serafin,
  *Fast and Longest Rollercoasters*, `arXiv:1810.07422`, 2018.
-/

public section

namespace Papers.arxiv_1810_07422

/-- Cross-section consistency uniting Theorem 3 (Algorithm 2), Theorem 4 (Algorithm 3), and
Section 5 reconstruction: on any injective sequence `S : Fin n → α` and `k ≥ 3`, the $O(nk^2)$
and $O(n \log^2 n)$ algorithms compute the exact same optimal $k$-rollercoaster length and
reconstruct valid $k$-rollercoasters of equal length `maxKRollercoasterLength k S`. -/
theorem longest_rollercoaster_algorithms_agree {α : Type*} [LinearOrder α] {n k : ℕ}
    {S : Fin n → α} (hk : 3 ≤ k) (hS : Function.Injective S) :
    (rollercoasterNK2 k S).ret.1 = (computeRollercoasterNLog2 k S).ret.1 ∧
      (rollercoasterNK2 k S).ret.2.length = (findLongestRollercoasterNLog2 k S).ret.length := by
  have h1 := rollercoaster_nk2_theorem hk hS
  have h2 := rollercoaster_nlog2_theorem hk hS
  have h3 := findLongestRollercoasterNLog2_spec hk hS
  exact ⟨h1.1.trans h2.1.symm, h1.2.2.1.trans h3.2.1.symm⟩

/-! ### Non-degenerate concrete joint-hypothesis witnesses -/

/-- The running example `(3, 6, 8, 10, 9, 5, 1, 2, 4, 7, 11)` from Section 1 (`main.tex:125`),
a $3$-rollercoaster of length $11$ with three runs `(3, 6, 8, 10)`, `(10, 9, 5, 1)`, and
`(1, 2, 4, 7, 11)`. -/
private def paperExampleSeq (i : Fin 11) : ℕ :=
  [3, 6, 8, 10, 9, 5, 1, 2, 4, 7, 11][i.val]

private theorem paperExampleSeq_injective : Function.Injective paperExampleSeq := by
  decide

/-- Non-degenerate witness instantiating Theorem 3 (`rollercoaster_nk2_theorem`), Theorem 4
(`rollercoaster_nlog2_theorem`), and Section 5 reconstruction (`findLongestRollercoasterNLog2_spec`)
on the paper's 11-element example with `k = 3`. -/
example :
    (rollercoasterNK2 3 paperExampleSeq).ret.1 = maxKRollercoasterLength 3 paperExampleSeq ∧
      IsKRollercoasterSubseq 3 paperExampleSeq (rollercoasterNK2 3 paperExampleSeq).ret.2 ∧
      (computeRollercoasterNLog2 3 paperExampleSeq).ret.1 =
        maxKRollercoasterLength 3 paperExampleSeq ∧
      IsKRollercoasterSubseq 3 paperExampleSeq
        (findLongestRollercoasterNLog2 3 paperExampleSeq).ret ∧
      (findLongestRollercoasterNLog2 3 paperExampleSeq).ret.length =
        maxKRollercoasterLength 3 paperExampleSeq := by
  have hnk2 := rollercoaster_nk2_theorem (k := 3) (by omega) paperExampleSeq_injective
  have hnlog2 := rollercoaster_nlog2_theorem (k := 3) (by omega) paperExampleSeq_injective
  have hrec := findLongestRollercoasterNLog2_spec (k := 3) (by omega) paperExampleSeq_injective
  exact ⟨hnk2.1, hnk2.2.1, hnlog2.1, hrec.1, hrec.2.1⟩

/-- The sequence `(3, 4, 1, 2)` from Figure 2 (`tab:monge`, `main.tex:554`). -/
private def mongeExampleSeq (i : Fin 4) : ℕ :=
  [3, 4, 1, 2][i.val]

private theorem mongeExampleSeq_injective : Function.Injective mongeExampleSeq := by
  decide

/-- Non-degenerate witness instantiating Lemma 5 (`lisMatrix_isAntiMonge`) and Tiskin's
representation theorem (`tiskin_perm_matrix_exists`, `buildTiskinLISOracle_spec`) on `(3, 4, 1, 2)`.
-/
example :
    IsAntiMonge (lisMatrix mongeExampleSeq) ∧
      (∀ i j : Fin 5, ((buildTiskinLISOracle mongeExampleSeq).ret.query i j).ret =
        lisMatrix mongeExampleSeq i j) := by
  have hanti := lisMatrix_isAntiMonge mongeExampleSeq_injective
  have horacle := buildTiskinLISOracle_spec mongeExampleSeq_injective
  exact ⟨hanti, fun i j => (horacle.2 i j).1⟩

/-- Non-degenerate witness instantiating the Section 6 lower-bound family `U(12, 4)`
(`uPerm_maxKRollercoasterLength`, `uPerm_ldsLength_lt`, `prop_U_unique_partition`) and Theorem 5
(`rollercoaster_comparison_lower_bound_real`) at `n = 12, k = 4`. -/
example (alg : Cslib.FreeM (Cslib.Query.LEQuery (Fin 12)) ℕ)
    (hcorrect : ∀ σ : Equiv.Perm (Fin 12),
      alg.eval (Cslib.Query.LEQuery.keyOracle σ) = maxKRollercoasterLength 4 σ) :
    let u : UParam 12 4 := fun _ _ => ⟨2, by omega⟩
    maxKRollercoasterLength 4 (uPerm (by omega) u) = 7 ∧
      ldsLength (uPerm (by omega) u) < 4 ∧
      ∃ σ : Equiv.Perm (Fin 12),
        (1 / 18 : ℝ) * (12 : ℝ) * Real.logb 2 (4 : ℝ) ≤
          (alg.countQueries (Cslib.Query.LEQuery.keyOracle σ) : ℝ) := by
  intro u
  have hlen := uPerm_maxKRollercoasterLength (n := 12) (k := 4) (by omega) (by omega) u
  have hlds := uPerm_ldsLength_lt (n := 12) (k := 4) (by omega) u
  have hlb := rollercoaster_comparison_lower_bound_real (n := 12) (k := 4) (by omega) (by omega)
    alg hcorrect
  exact ⟨hlen, hlds, hlb⟩

end Papers.arxiv_1810_07422
