module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorraine A. K. Ayad, Panagiotis
   Charalampopoulos, Costas S. Iliopoulos, Solon P. Pissis, "Longest Common Prefixes with
   $k$-Errors and Applications", arXiv:1801.04425, https://arxiv.org/abs/1801.04425. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1801_04425.PLCPAlgorithm
public import Papers.arxiv_1801_04425.PLCPEditAlgorithm
public import Papers.arxiv_1801_04425.GenomeMappability
public import Papers.arxiv_1801_04425.LCSBounds
public import Papers.arxiv_1801_04425.OverlapsBounds

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Degenerate Joint Witnesses

This module establishes non-vacuity of the standing parameter regime (`main.tex:221`) and all
main solution specifications on concrete, non-degenerate DNA-alphabet (`σ = 4`) strings with
genuine matches, mismatches, and overlaps:

- `standingRegime_witness_dna`: `σ = 4`, `n = 16`, `k = 1` and `n = 256`, `k = 2` satisfy
  `4 ≤ n`, `1 ≤ k`, and `k ≤ log_2 n / log_2(log_2 n)`.
- `plcp_hamming_edit_witness`: concrete non-constant length-`8` DNA string on which
  `solvePlcpHamming` and `solvePlcpEdit` satisfy `IsPlcpHammingSolution` and `IsPlcpEditSolution`
  with non-trivial `k = 1` LCP `≥ 4`.
- `genomeMappability_witness`: concrete `GenomeMappabilityDS` over the same DNA string, answering
  online queries and matching `gmQueryCode_exec` on `Cslib.WordRAM`.
- `lcs_and_overlaps_witness`: concrete pairs and collections of DNA strings with positive
  `lens` summing to `16`, inhabiting `solveLcsEdit_spec` and `solveOverlapsEdit_spec` with
  non-trivial common substrings and suffix/prefix overlaps.
-/

public section

namespace Papers.arxiv_1801_04425

section ConcreteWitnesses

/-- Concrete non-degenerate DNA string (`σ = 4`, length `8`) with genuine matches and mismatches:
suffixes at `0` (`[0, 1, 2, 3, 0, 1, 0, 3]`) and `4` (`[0, 1, 0, 3]`) agree at `3` of `4`
positions (`1` substitution). -/
@[expose] def dnaWordX : List (Fin 4) := [0, 1, 2, 3, 0, 1, 0, 3]

/-- Second concrete non-degenerate DNA string (`σ = 4`, length `8`). -/
@[expose] def dnaWordY : List (Fin 4) := [0, 1, 3, 0, 2, 1, 0, 3]

/-- Concrete 4-string DNA collection of positive lengths `[4, 4, 4, 4]` summing to `16`. -/
@[expose] def dnaCollection : List (List (Fin 4)) :=
  [[0, 1, 2, 3], [2, 0, 3, 1], [3, 1, 0, 2], [0, 2, 1, 3]]

/-- Joint standing-regime witness: `σ = 4`, `(n, k) = (16, 1)` and `(256, 2)` satisfy
`4 ≤ n`, `1 ≤ k`, and `k ≤ log_2 n / log_2(log_2 n)` (`main.tex:221`). -/
theorem standingRegime_witness_dna :
    (4 ≤ (16 : ℕ) ∧ 1 ≤ (1 : ℕ) ∧
      ((1 : ℕ) : ℝ) ≤ Real.logb 2 (16 : ℕ) / Real.logb 2 (Real.logb 2 (16 : ℕ))) ∧
    (4 ≤ (256 : ℕ) ∧ 1 ≤ (2 : ℕ) ∧
      ((2 : ℕ) : ℝ) ≤ Real.logb 2 (256 : ℕ) / Real.logb 2 (Real.logb 2 (256 : ℕ))) := by
  have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  have h16 : Real.logb 2 ((16 : ℕ) : ℝ) = 4 := by
    rw [show ((16 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow, hlog2]; norm_num
  have h4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow, hlog2]; norm_num
  have h256 : Real.logb 2 ((256 : ℕ) : ℝ) = 8 := by
    rw [show ((256 : ℕ) : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, Real.logb_pow, hlog2]; norm_num
  have h8 : Real.logb 2 (8 : ℝ) = 3 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow, hlog2]; norm_num
  refine ⟨⟨by decide, by decide, ?_⟩, ⟨by decide, by decide, ?_⟩⟩
  · rw [h16, h4]; norm_num
  · rw [h256, h8]; norm_num

/-- Non-degenerate joint witness for `IsPlcpHammingSolution` and `IsPlcpEditSolution` on `dnaWordX`
with `k = 1`, showing `plcpHamming 1 dnaWordX 0 ≥ 4` and `plcpEdit 1 dnaWordX 0 ≥ 4`. -/
theorem plcp_hamming_edit_witness :
    let seedH : Fin (2 ^ (Nat.clog 2 (4 + 1) * 2 - 1)) := ⟨0, by decide⟩
    let seedE : Fin (2 ^ (Nat.clog 2 (4 + 1) * (2 + 1) - 1)) := ⟨0, by decide⟩
    let rH := solvePlcpHamming 4 1 2 dnaWordX seedH
    let rE := solvePlcpEdit 4 1 2 dnaWordX seedE
    IsPlcpHammingSolution 1 dnaWordX rH.plcpArr rH.posArr ∧
    IsPlcpEditSolution 1 dnaWordX rE.plcpArr rE.posArr ∧
    4 ≤ plcpHamming 1 dnaWordX 0 ∧
    4 ≤ plcpEdit 1 dnaWordX 0 := by
  dsimp only
  let seedH : Fin (2 ^ (Nat.clog 2 (4 + 1) * 2 - 1)) := ⟨0, by decide⟩
  let seedE : Fin (2 ^ (Nat.clog 2 (4 + 1) * (2 + 1) - 1)) := ⟨0, by decide⟩
  have hham04 : 4 ≤ lcpHamming 1 (dnaWordX.drop 0) (dnaWordX.drop 4) := by
    rw [le_lcpHamming_iff]
    refine ⟨by decide, by decide, ?_⟩
    decide
  have hplcpH : 4 ≤ plcpHamming 1 dnaWordX 0 :=
    hham04.trans (le_plcpHamming_of_ne (by decide) (by decide))
  have hedit04 : 4 ≤ lcpEdit 1 (dnaWordX.drop 0) (dnaWordX.drop 4) :=
    hham04.trans (lcpHamming_le_lcpEdit 1 _ _)
  have hplcpE : 4 ≤ plcpEdit 1 dnaWordX 0 :=
    hedit04.trans (le_plcpEdit_of_not_excl (by decide) (by rw [not_exclWindow_iff]; omega))
  exact ⟨solvePlcpHamming_spec (by decide) (by decide) dnaWordX seedH,
    solvePlcpEdit_spec (by decide) (by decide) dnaWordX seedE, hplcpH, hplcpE⟩

/-- Non-degenerate witness for `GenomeMappabilityDS` (`thm:gmDS`) on `dnaWordX` (`k = 1`),
verifying exact online query responses for every `μ : ℕ` in `O(n)` build time and `O(1)` query
time. -/
theorem genomeMappability_witness :
    let seedE : Fin (2 ^ (Nat.clog 2 (4 + 1) * (2 + 1) - 1)) := ⟨0, by decide⟩
    let plcp := (solvePlcpEdit 4 1 2 dnaWordX seedE).plcpArr
    let ds := buildGenomeMappabilityDS plcp
    ds.n = 8 ∧
    ds.buildSteps ≤ 10 * 8 + 4 ∧
    ds.wordSpace ≤ 4 * 8 + 6 ∧
    ∀ μ : ℕ, (ds.query μ).1 = genomeMappabilityQuery (uniqueSubstringsEdit 1 dnaWordX) 8 μ ∧
      (ds.query μ).2 = 1 := by
  dsimp only
  let seedE : Fin (2 ^ (Nat.clog 2 (4 + 1) * (2 + 1) - 1)) := ⟨0, by decide⟩
  have hsol := solvePlcpEdit_spec (k := 1) (lam := 2) (by decide) (by decide) dnaWordX seedE
  have hgm := theorem_gmDS_edit hsol.len_plcp hsol.plcp_eq
  have hlen : dnaWordX.length = 8 := rfl
  rw [hlen] at hgm
  exact ⟨(buildGenomeMappabilityDS_spec _).1.trans (hsol.len_plcp.trans hlen), hgm⟩

/-- Non-degenerate joint witnesses for `solveLcsEdit` (`thm:lcs`) on `(dnaWordX, dnaWordY)` and
`solveOverlapsEdit` (`thm:ove`) on `dnaCollection` (`lens = [4, 4, 4, 4]`, sum `16`). -/
theorem lcs_and_overlaps_witness :
    let seed : Fin (2 ^ (Nat.clog 2 (4 + 1) * (2 + 1) - 1)) := ⟨0, by decide⟩
    let rLcs := solveLcsEdit 4 1 2 dnaWordX dnaWordY seed
    let rOve := solveOverlapsEdit 4 1 2 dnaCollection seed
    rLcs.lcs = lcsWithErrors (lambdaEdit 1 dnaWordX dnaWordY) 8 ∧
    4 ≤ rLcs.lcs ∧
    (∃ hlen : rOve.overlapsArr.length = 4,
      ∀ a (ha : a < 4), rOve.overlapsArr[a]'(ha.trans_eq hlen.symm) =
        maxOverlapEdit 1 dnaCollection a) ∧
    2 ≤ maxOverlapEdit 1 dnaCollection 0 := by
  dsimp only
  let seed : Fin (2 ^ (Nat.clog 2 (4 + 1) * (2 + 1) - 1)) := ⟨0, by decide⟩
  have hlcs_sp := solveLcsEdit_spec (k := 1) (lam := 2) (by decide) (by decide) dnaWordX dnaWordY
    seed
  have hove_sp := solveOverlapsEdit_spec (k := 1) (lam := 2) (by decide) (by decide) dnaCollection
    seed
  have hlam4 : 4 ≤ lambdaEdit 1 dnaWordX dnaWordY 4 := by
    have hh : 4 ≤ lcpHamming 1 (dnaWordX.drop 4) (dnaWordY.drop 4) := by
      rw [le_lcpHamming_iff]
      refine ⟨by decide, by decide, ?_⟩
      decide
    have he : 4 ≤ lcpEdit 1 (dnaWordX.drop 4) (dnaWordY.drop 4) :=
      hh.trans (lcpHamming_le_lcpEdit 1 _ _)
    exact he.trans (le_lambdaEdit_of_lt (by decide))
  have hlcs_ge4 : 4 ≤ lcsWithErrors (lambdaEdit 1 dnaWordX dnaWordY) 8 :=
    hlam4.trans (le_lcsWithErrors_of_lt (by decide))
  have hove_ge2 : 2 ≤ maxOverlapEdit 1 dnaCollection 0 := by
    have hmatch : hasEditPrefixMatch 1 ((dnaCollection.getD 0 []).drop 2)
        (dnaCollection.getD 1 []) ((dnaCollection.getD 0 []).length - 2) = true := by
      rw [hasEditPrefixMatch_eq_true_iff]
      refine ⟨2, by decide, ?_⟩
      have hlen : (((dnaCollection.getD 0 []).drop 2).take
          ((dnaCollection.getD 0 []).length - 2)).length =
          ((dnaCollection.getD 1 []).take 2).length := by decide
      have hham : hammingPrefixCount (((dnaCollection.getD 0 []).drop 2).take
          ((dnaCollection.getD 0 []).length - 2))
          ((dnaCollection.getD 1 []).take 2) ≤ 1 := by decide
      exact (levenshteinDist_le_hammingPrefixCount hlen).trans hham
    exact le_maxOverlapEdit_of_witness (by decide) (by decide) (by decide) hmatch
  have hlcs_eq : (solveLcsEdit 4 1 2 dnaWordX dnaWordY seed).lcs =
      lcsWithErrors (lambdaEdit 1 dnaWordX dnaWordY) 8 := by
    have h := hlcs_sp.2.2.2
    rw [show dnaWordX.length = 8 from rfl] at h
    exact h
  have hove_eq : ∃ hlen : (solveOverlapsEdit 4 1 2 dnaCollection seed).overlapsArr.length = 4,
      ∀ a (ha : a < 4),
        (solveOverlapsEdit 4 1 2 dnaCollection seed).overlapsArr[a]'(ha.trans_eq hlen.symm) =
          maxOverlapEdit 1 dnaCollection a := by
    obtain ⟨hlen, hall⟩ := hove_sp
    have hclen : dnaCollection.length = 4 := rfl
    refine ⟨hlen.trans hclen, fun a ha => ?_⟩
    simpa using hall a (ha.trans_eq hclen.symm)
  exact ⟨hlcs_eq, hlcs_eq.symm ▸ hlcs_ge4, hove_eq, hove_ge2⟩

end ConcreteWitnesses

end Papers.arxiv_1801_04425
