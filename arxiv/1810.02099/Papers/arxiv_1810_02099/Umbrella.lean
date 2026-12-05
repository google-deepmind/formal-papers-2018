module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorraine A. K Ayad, Giulia Bernardini,
   Roberto Grossi, Costas S. Iliopoulos, Nadia Pisanti, Solon P. Pissis, Giovanna Rosone,
   "Longest Property-Preserved Common Factor", arXiv:1810.02099,
   https://arxiv.org/abs/1810.02099. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_02099.Defs
public import Papers.arxiv_1810_02099.SquareFree
public import Papers.arxiv_1810_02099.Periodic
public import Papers.arxiv_1810_02099.Palindromic
public import Papers.arxiv_1810_02099.WordRAM.Theorem1SquareFree
public import Papers.arxiv_1810_02099.WordRAM.Theorem2Periodic
public import Papers.arxiv_1810_02099.WordRAM.Theorem3Palindromic

import Mathlib.Tactic.FinCases

/-!
# Longest Property-Preserved Common Factor (`arXiv:1810.02099`)

Lean 4 formalization of Lorraine A. K Ayad, Giulia Bernardini, Roberto Grossi, Costas S. Iliopoulos,
Nadia Pisanti, Solon P. Pissis, and Giovanna Rosone, *"Longest Property-Preserved Common Factor"*
(`arXiv:1810.02099`).

## Main results

- **Preliminaries (Section 1)**: squares (`IsSquare`), square-free strings (`IsSquareFree`),
  periods and minimal periods (`IsPeriod`, `minPeriod`), periodic strings (`IsPeriodic`), maximal
  repetitions / runs (`Run`, `IsRun`), Bannai–I–Inenaga–Nakashima–Takeda–Tsuruta Runs Theorem
  (`card_runs_lt_length`), maximal palindromes, and matching statistics (`IsMatchingStats`).
- **Square-Free-Preserved Matching Statistics (Section 2)**: Observation 1 (`observation_sq`),
  Fact 1 (`IsSquareFree.of_isInfix`), correctness of arrays `C`, `S`, `L_x` and `SQMS_y`
  (`arrayL_eq_longestSqFreeAt`, `sqms_eq_of_isMatchingStats`, `longestCommonSqFreeLen_eq_max_sqms`),
  Example 1 (`example1_sqms`), and **Theorem 1** (`theorem_sqms`, `theorem_sqms_const_alphabet`):
  uniform width-blind Word-RAM preprocessing (`O(|x| + 1)` time and space for constant alphabet
  `σ = O(1)`) and online `SQMS_y` querying (`O(|y| + 1)` time).
- **Longest Periodic-Preserved Common Factor (Section 3)**: Observation 2
  (`observation_run_of_a_period`), correctness of both Algorithm 1 (`lpcf_eq_alg1`) and Algorithm 2
  (`lpcf_eq_alg2`), Examples 2 and 3 (`example2_lpcf`, `example3_lpcf`), and **Theorem 2**
  (`theorem_lpcf`, `theorem_lpcf_fixed_exp`): uniform width-blind Word-RAM algorithm computing
  `LPCF_{k'}` in `O(N)` time on polynomial integer alphabets `{1, …, N ^ c}`.
- **Longest Palindromic-Preserved Common Factor (Section 4)**: Observation 3 (`observation_pal`),
  correctness of `lPalcf` for odd, even, and general palindromes (`lpalcf_eq_alg`), Example 4
  (`example4_lpalcf`), and **Theorem 3** (`theorem_lpalcf`, `theorem_lpalcf_fixed_exp`): uniform
  width-blind Word-RAM algorithm computing `LPALCF` in `O(|x| + |y|)` time on polynomial integer
  alphabets `{1, …, (|x| + |y|) ^ c}`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1810_02099

open Cslib.WordRAM

/-! ## Non-Degenerate Joint-Hypothesis Witnesses for Theorems 1–3 -/

/-- Non-degenerate joint-hypothesis witness for Theorem 1 (`theorem_sqms_const_alphabet`) on
Example 1 (`x = aababaababb`, `y = babababbaaab`, `σ = 2`, `w = w' = 16`): all preprocessing and
online query hypotheses hold simultaneously with `longestCommonSqFreeLen x y ≥ 3`. -/
theorem theorem_sqms_witness :
    let x : List ℕ := [1, 1, 2, 1, 2, 1, 1, 2, 1, 2, 2]
    let y : List ℕ := [2, 1, 2, 1, 2, 1, 2, 2, 1, 1, 1, 2]
    ∃ r₁ r₂ C₁ C₂ S : ℕ, ∃ preprocProg : Program .standard r₁, ∃ queryProg : Program .standard r₂,
      ¬preprocProg.ReadsWidth ∧ ¬queryProg.ReadsWidth ∧
      ∃ ds t₁ t₂,
        ExecutesList 16 preprocProg (State.init (sqmsPreprocInput 2 x)) ds t₁ ∧
        ds.length ≤ S * (x.length + 1) ∧
        t₁ ≤ C₁ * (x.length + 1) ∧
        ExecutesList 16 queryProg (State.init (sqmsQueryInput ds y)) (sqms x y) t₂ ∧
        t₂ ≤ C₂ * (y.length + 1) ∧
        3 ≤ longestCommonSqFreeLen x y := by
  intro x y
  have hx : ∀ a ∈ x, 1 ≤ a ∧ a ≤ 2 := by decide
  have hfit : Fits 16 (103 * x.length + x.length * 2 + 2 + 55) := by decide
  obtain ⟨r₁, r₂, C₁, C₂, p₁, p₂, hnw₁, hnw₂, h⟩ := theorem_sqms
  obtain ⟨ds, t₁, hex₁, hlen, ht₁, hq⟩ := h 16 2 x (by omega) hx hfit
  have hy_in : InputFits 16 y := ⟨by decide, by decide⟩
  have hfit' : Fits 16 (3 + ds.length + 3 * y.length + 2) := by
    rw [hlen]; dsimp [x, y]; decide
  obtain ⟨t₂, hex₂, ht₂, _⟩ := hq 16 y le_rfl hy_in hfit'
  have h3 : 3 ≤ longestCommonSqFreeLen x y := by
    have hinf_x : [2, 1, 2] <:+: x := by decide
    have hinf_y : [2, 1, 2] <:+: y := by decide
    have hsf : IsSquareFree ([2, 1, 2] : List ℕ) := by decide
    exact length_le_longestCommonSqFreeLen hinf_x hinf_y hsf
  refine ⟨r₁, r₂, C₁ * 3, C₂, 10, p₁, p₂, hnw₁, hnw₂, ds, t₁, t₂, hex₁, ?_, ?_, hex₂, ht₂, h3⟩
  · rw [hlen]; dsimp [x]; decide
  · rw [Nat.mul_assoc, Nat.mul_comm 3]; exact ht₁

/-- Non-degenerate joint-hypothesis witness for Theorem 2 (`theorem_lpcf_fixed_exp`) on
Example 2 (`xs = [ababbabba, ababaab]`, `k' = 2`, `c = 1`, `w = 16`): all hypotheses hold
simultaneously with `4 ≤ lpcf xs 2`. -/
theorem theorem_lpcf_witness :
    let xs : List (List ℕ) :=
      [[1, 2, 1, 2, 2, 1, 2, 2, 1], [1, 2, 1, 2, 1, 1, 2]]
    ∃ r C : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧
      ∃ t, Executes 16 prog (State.init (lpcfInput 1 2 xs)) (lpcf xs 2) t ∧
        t ≤ C * ((xs.map List.length).sum + 1) ∧
        4 ≤ lpcf xs 2 := by
  intro xs
  obtain ⟨r, C, prog, hnw, h⟩ := theorem_lpcf_fixed_exp 1
  have hne : ∀ x ∈ xs, x ≠ [] := by decide
  have hbd : ∀ x ∈ xs, ∀ a ∈ x, 1 ≤ a ∧ a ≤ (xs.map List.length).sum ^ 1 := by decide
  have hin : InputFits 16 (lpcfInput 1 2 xs) := ⟨by decide, by decide⟩
  have hfit : Fits 16 (292 * (xs.map List.length).sum + 65) := by decide
  have hfc : Fits 16 (1 + 2) := by decide
  obtain ⟨t, hex, ht⟩ := h 16 2 xs (by omega) (by decide) hne hbd hin hfit hfc
  have h4 : 4 ≤ lpcf xs 2 := by
    have hcom : IsCommonFactorAtLeast xs 2 [1, 2, 1, 2] := by
      refine ⟨Finset.univ, by decide, fun i _ => ?_⟩
      fin_cases i <;> decide
    exact length_le_lpcf (by omega) (by decide) hcom
  exact ⟨r, C, prog, hnw, t, hex, ht, h4⟩

/-- Non-degenerate joint-hypothesis witness for Theorem 3 (`theorem_lpalcf_fixed_exp`) on
Example 4 (`x = ababaa`, `y = bababb`, `c = 1`, `w = 16`): all hypotheses hold simultaneously with
`3 ≤ lpalcf x y`. -/
theorem theorem_lpalcf_witness :
    let x : List ℕ := [1, 2, 1, 2, 1, 1]
    let y : List ℕ := [2, 1, 2, 1, 2, 2]
    ∃ r C : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧
      ∃ t, Executes 16 prog (State.init (lpalcfInput 1 x y)) (lpalcf x y) t ∧
        t ≤ C * (x.length + y.length + 1) ∧
        3 ≤ lpalcf x y := by
  intro x y
  obtain ⟨r, C, prog, hnw, h⟩ := theorem_lpalcf_fixed_exp 1
  have hx : ∀ a ∈ x, 1 ≤ a ∧ a ≤ (x.length + y.length) ^ 1 := by decide
  have hy : ∀ a ∈ y, 1 ≤ a ∧ a ≤ (x.length + y.length) ^ 1 := by decide
  have hin : InputFits 16 (lpalcfInput 1 x y) := ⟨by decide, by decide⟩
  have hfit : Fits 16 (33 * (x.length + y.length) + 74) := by decide
  have hfc : Fits 16 (1 + 2) := by decide
  obtain ⟨t, hex, ht⟩ := h 16 x y hx hy hin hfit hfc
  have h3 : 3 ≤ lpalcf x y :=
    length_le_lpalcf (by decide : [1, 2, 1] <:+: x) (by decide : [1, 2, 1] <:+: y)
      (by decide : ([1, 2, 1] : List ℕ).Palindrome)
  exact ⟨r, C, prog, hnw, t, hex, ht, h3⟩

end Papers.arxiv_1810_02099
