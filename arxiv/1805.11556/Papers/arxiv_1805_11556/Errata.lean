module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marcos Costa Santos Carreira, "An exact solution for choosing the largest measurement from a sample
drawn from an uniform distribution", arXiv:1805.11556 (20-Apr-2018 preprint; later metadata title
"The pre-commitment best-choice problem: exact finite-n formulas", 2026-05-29),
https://arxiv.org/abs/1805.11556. Original paper copyright (c) 2018-2026 Marcos Costa Santos
Carreira, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_1805_11556.GeneralFormulas
public import Papers.arxiv_1805_11556.GilbertMosteller
public import Papers.arxiv_1805_11556.Optimality

/-!
# Statement Discrepancies and Verified Repairs for `arXiv:1805.11556v2`

Formalized counterexamples, exact evaluations, and verified repairs on genuine uniform product
carriers (`stdUniformPi`) and valid nonincreasing threshold vectors (`thresholdSimplex`) for the
statement discrepancies identified in Marcos Costa Santos Carreira (`arXiv:1805.11556v2`).

## Main declarations

* **Eq. (16) (`\label{eq:PWnr}`, Section 4, line 960)**:
  `ProbabilityTheory.BestChoice.kCounterEx16`, `kCounterEx16_def`, `kCounterEx16_apply`,
  `kCounterEx16_mem_thresholdSimplex`, `erratum_eqPWnr_prob_eval`,
  `erratum_eqPWnr_paperRaw_ne`, `erratum_eqPWnr_last_round_ne`, and
  `erratum_eqPWnr_raw_zero_denom`.
* **Table `\label{tab:g(i)-for-n=00003D6}` (Section 4, line 923)**:
  `ProbabilityTheory.BestChoice.erratum_table_g_n6_r5_i1`.
* **Gilbert–Mosteller model comparison and `n = 3` Eq. (8) substitution (Section 1, lines 56–63;
  Section 3, lines 590–601 and 630)**:
  `ProbabilityTheory.BestChoice.erratum_gm_n3_precommit_vs_adaptive` and
  `ProbabilityTheory.BestChoice.erratum_gm_n3_line630_eval`.
* **Naive vs. Gilbert–Mosteller boundary (Section 1, line 275)**:
  `ProbabilityTheory.BestChoice.kNaiveVec_mem_thresholdSimplex`,
  `ProbabilityTheory.BestChoice.erratum_naive_vs_gm_boundary`, and
  `ProbabilityTheory.BestChoice.erratum_naive_vs_gm_boundary_general`.

## Source correspondence

All references are to `AnExactSolution.tex` (`arXiv:1805.11556v2`):

* Section 4, Eq. (16) (`\label{eq:PWnr}`, line 960): `kCounterEx16`, `erratum_eqPWnr_prob_eval`,
  `erratum_eqPWnr_paperRaw_ne`, `erratum_eqPWnr_last_round_ne`, `erratum_eqPWnr_raw_zero_denom`.
* Section 4, `\label{tab:g(i)-for-n=00003D6}` (line 923): `erratum_table_g_n6_r5_i1`.
* Section 1 (lines 56–63) & Section 3 (lines 590–601, 630): `erratum_gm_n3_precommit_vs_adaptive`,
  `erratum_gm_n3_line630_eval`.
* Section 1 (`\label{eq:knaive}`, lines 272–277): `kNaiveVec_mem_thresholdSimplex`,
  `erratum_naive_vs_gm_boundary`, `erratum_naive_vs_gm_boundary_general`.

## Formalization notes

* **Eq. (16) (`\label{eq:PWnr}`, Section 4, line 960)**: Dividing `PC(n, r - 1)` (`\label{eq:PCnr}`)
  by `n - r + 1` shifts the index parameter from `r` to `r - 1`, producing the denominator
  `(n - r + i)(n - r + i + 1)` and exponent `expF i j n (r - 1)` (`pwFormula`). The printed
  expression (`pwFormulaPaperRaw`) retains `(n - r + i - 1)(n - r + i)` and `expF i j n r`, which
  both differs numerically on `kCounterEx16 = ![1 / 2, 1 / 4, 0] ∈ thresholdSimplex 3` at `r = 2`
  (`23 / 192 ≠ 43 / 192`) and `r = 3` (`3 / 32 ≠ 35 / 384`), and exhibits a zero denominator
  `(n - r + i - 1) = 0` at `r = n, i = 1`.
* **Table `\label{tab:g(i)-for-n=00003D6}` (`n = 6, r = 5, i = 1`, line 923)**: The table writes
  `\frac{1}{3} = \frac{1}{1 \cdot 2}`; the right-hand side and Eq. (14) (`coeffG 1 6 5`) evaluate
  to `1 / 2 ≠ 1 / 3` (matching Table 8 for `n = 6, r = 5`).
* **Gilbert–Mosteller model comparison and Eq. (8) substitution (lines 56–63, 590–601, 630)**:
  At `k = gmDecisionNumbers 3 ∈ thresholdSimplex 3`, pre-commitment strictly underperforms
  Gilbert–Mosteller's adaptive rule (`≈ 0.677560 < 0.684293`) due to round 3 (`r = 2`), where
  `gmWinAt` exceeds `winAt` by the positive probability of the event
  `k 1 ≤ x 1 ∧ x 1 < x 0 ∧ x 0 < k 0 ∧ x 0 < x 2`. Moreover, substituting `(k₁, k₂) =`
  `(gmIndiffNumber 3, gmIndiffNumber 2)` into Eq. (8) (`pwin3`) yields `≈ 0.677560` (matching
  Table 15), rather than `0.67785` printed on line 630.
* **Naive vs. Gilbert–Mosteller boundary (Section 1, line 275)**: For `n > 2`, strict inequality
  `kNaiveVec n i < gmDecisionNumbers n i` holds for `(i : ℕ) + 2 < n`, while equality holds on
  the final two rounds (`1 / 2` at `i = n - 2` and `0` at `i = n - 1`) and `≤` holds everywhere.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Papers.arxiv_1805_11556

namespace ProbabilityTheory.BestChoice

/-! ### Eq. (16) (`\label{eq:PWnr}`) counterexample and repair -/

/-- Printed (uncorrected) expression for `PW(n, r)` from Eq. (16) (`\label{eq:PWnr}`), retaining
`(n - r + i - 1)(n - r + i)` and `expF i j n r`. -/
def pwFormulaPaperRaw (n r : ℕ) (k : ℕ → ℝ) : ℝ :=
  if 1 ≤ r ∧ r ≤ n then
    1 / (n - r + 1 : ℝ) * (∏ j ∈ Finset.Icc 1 (r - 1), k j) -
      ∑ i ∈ Finset.Icc 1 (r - 1),
        (1 / (((n - r + i - 1 : ℕ) : ℝ) * ((n - r + i : ℕ) : ℝ)) *
          ∏ j ∈ Finset.Icc 1 (r - 1), k j ^ expF i j n r) -
      k r ^ n / n
  else 0

theorem pwFormulaPaperRaw_def (n r : ℕ) (k : ℕ → ℝ) :
    pwFormulaPaperRaw n r k =
      if 1 ≤ r ∧ r ≤ n then
        1 / (n - r + 1 : ℝ) * (∏ j ∈ Finset.Icc 1 (r - 1), k j) -
          ∑ i ∈ Finset.Icc 1 (r - 1),
            (1 / (((n - r + i - 1 : ℕ) : ℝ) * ((n - r + i : ℕ) : ℝ)) *
              ∏ j ∈ Finset.Icc 1 (r - 1), k j ^ expF i j n r) -
          k r ^ n / n
      else 0 := by rfl

/-- Counterexample threshold vector `(1 / 2, 1 / 4, 0)` in `thresholdSimplex 3` exhibiting the
discrepancy between the printed expression `pwFormulaPaperRaw` and the exact win probability
`pwFormula`. -/
def kCounterEx16 : Fin 3 → ℝ := ![1 / 2, 1 / 4, 0]

theorem kCounterEx16_def : kCounterEx16 = ![1 / 2, 1 / 4, 0] := by rfl

@[simp]
theorem kCounterEx16_apply (i : Fin 3) :
    kCounterEx16 i = (![1 / 2, 1 / 4, 0] : Fin 3 → ℝ) i := by rfl

/-- The counterexample threshold vector `kCounterEx16` satisfies all standing assumptions: entries
in `[0, 1]`, antitone ordering, and zero final threshold. -/
theorem kCounterEx16_mem_thresholdSimplex : kCounterEx16 ∈ thresholdSimplex 3 := by
  rw [mem_thresholdSimplex_iff]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun _ ↦ by simp [kCounterEx16_apply]⟩
  · fin_cases i <;> norm_num [kCounterEx16_apply]
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢
    norm_num [kCounterEx16_apply]

private lemma threshOfVec_kCounterEx16 :
    threshOfVec kCounterEx16 1 = 1 / 2 ∧
      threshOfVec kCounterEx16 2 = 1 / 4 ∧
      threshOfVec kCounterEx16 3 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [kCounterEx16_apply] using threshOfVec_apply_succ kCounterEx16 0
  · simpa [kCounterEx16_apply] using threshOfVec_apply_succ kCounterEx16 1
  · simpa [kCounterEx16_apply] using threshOfVec_apply_succ kCounterEx16 2

/-- Exact round-2 (`0`-indexed `r = 1`) win probability evaluation on `kCounterEx16`: both
`(stdUniformPi 3).real {x | winAt kCounterEx16 1 x}` and `pwFormula 3 2` equal `43 / 192`. -/
theorem erratum_eqPWnr_prob_eval :
    (stdUniformPi 3).real {x | winAt kCounterEx16 1 x} = 43 / 192 ∧
      pwFormula 3 2 (threshOfVec kCounterEx16) = 43 / 192 := by
  have hk := (mem_thresholdSimplex_iff).mp kCounterEx16_mem_thresholdSimplex
  obtain ⟨h1, h2, h3⟩ := threshOfVec_kCounterEx16
  have ht := (probabilities_n3 (threshOfVec kCounterEx16) h3).2.2.2.2.1
  have hpw : pwFormula 3 2 (threshOfVec kCounterEx16) = 43 / 192 := by
    rw [h1, h2] at ht
    linarith
  have hprob : (stdUniformPi 3).real {x | winAt kCounterEx16 1 x} = 43 / 192 := by
    rw [measureReal_winAt_eq_pwFormula hk.2.1 hk.1 1]
    simpa using hpw
  exact ⟨hprob, hpw⟩

/-- Discrepancy at `n = 3`, round 2 (`0`-indexed `r = 1`) on `kCounterEx16`: the printed
expression `pwFormulaPaperRaw 3 2` evaluates to `23 / 192`, differing from the true probability
`43 / 192`. -/
theorem erratum_eqPWnr_paperRaw_ne :
    pwFormulaPaperRaw 3 2 (threshOfVec kCounterEx16) = 23 / 192 ∧
      pwFormulaPaperRaw 3 2 (threshOfVec kCounterEx16) ≠
        (stdUniformPi 3).real {x | winAt kCounterEx16 1 x} := by
  obtain ⟨h1, h2, _⟩ := threshOfVec_kCounterEx16
  have hraw : pwFormulaPaperRaw 3 2 (threshOfVec kCounterEx16) = 23 / 192 := by
    rw [pwFormulaPaperRaw_def]
    have hIcc : Finset.Icc 1 (2 - 1) = {1} := by decide
    simp only [Nat.reduceLeDiff, and_self, ↓reduceIte, hIcc, Finset.prod_singleton,
      Finset.sum_singleton, expF_self, h1, h2]
    norm_num
  have hne : pwFormulaPaperRaw 3 2 (threshOfVec kCounterEx16) ≠
      (stdUniformPi 3).real {x | winAt kCounterEx16 1 x} := by
    rw [hraw, erratum_eqPWnr_prob_eval.1]
    norm_num
  exact ⟨hraw, hne⟩

/-- Discrepancy at `n = 3`, round 3 (`0`-indexed `r = 2`) on `kCounterEx16`: the true win
probability and `pwFormula 3 3` equal `35 / 384`, whereas `pwFormulaPaperRaw 3 3` evaluates to
`3 / 32` (with a zero denominator factor `(3 - 3 + 1 - 1) = 0` in the `i = 1` summand). -/
theorem erratum_eqPWnr_last_round_ne :
    (stdUniformPi 3).real {x | winAt kCounterEx16 2 x} = 35 / 384 ∧
      pwFormula 3 3 (threshOfVec kCounterEx16) = 35 / 384 ∧
      pwFormulaPaperRaw 3 3 (threshOfVec kCounterEx16) = 3 / 32 ∧
      pwFormulaPaperRaw 3 3 (threshOfVec kCounterEx16) ≠
        (stdUniformPi 3).real {x | winAt kCounterEx16 2 x} ∧
      ((3 - 3 + 1 - 1 : ℕ) : ℝ) * ((3 - 3 + 1 : ℕ) : ℝ) = 0 := by
  have hk := (mem_thresholdSimplex_iff).mp kCounterEx16_mem_thresholdSimplex
  obtain ⟨h1, h2, h3⟩ := threshOfVec_kCounterEx16
  have ht := (probabilities_n3 (threshOfVec kCounterEx16) h3).2.2.2.2.2.2.2.2.1
  have hpw : pwFormula 3 3 (threshOfVec kCounterEx16) = 35 / 384 := by
    rw [h1, h2] at ht
    linarith
  have hprob : (stdUniformPi 3).real {x | winAt kCounterEx16 2 x} = 35 / 384 := by
    rw [measureReal_winAt_eq_pwFormula hk.2.1 hk.1 2]
    simpa using hpw
  have hraw : pwFormulaPaperRaw 3 3 (threshOfVec kCounterEx16) = 3 / 32 := by
    rw [pwFormulaPaperRaw_def]
    have hIcc : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
    simp only [Nat.reduceLeDiff, and_self, ↓reduceIte, hIcc,
      Finset.prod_pair (by decide : (1 : ℕ) ≠ 2),
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), expF_def, h1, h2, h3]
    norm_num
  have hne : pwFormulaPaperRaw 3 3 (threshOfVec kCounterEx16) ≠
      (stdUniformPi 3).real {x | winAt kCounterEx16 2 x} := by
    rw [hraw, hprob]
    norm_num
  exact ⟨hprob, hpw, hraw, hne, by norm_num⟩

/-- For any `n ≥ 2`, the `i = 1` summand of `pwFormulaPaperRaw n n` has vanishing denominator
`(n - n + 1 - 1) * (n - n + 1) = 0`. -/
theorem erratum_eqPWnr_raw_zero_denom {n : ℕ} (hn : 2 ≤ n) (k : ℕ → ℝ) :
    ((n - n + 1 - 1 : ℕ) : ℝ) * ((n - n + 1 : ℕ) : ℝ) = 0 ∧
      pwFormulaPaperRaw n n k =
        (∏ j ∈ Finset.Icc 1 (n - 1), k j) -
          ∑ i ∈ Finset.Icc 2 (n - 1),
            (1 / (((i - 1 : ℕ) : ℝ) * (i : ℝ)) *
              ∏ j ∈ Finset.Icc 1 (n - 1), k j ^ expF i j n n) -
          k n ^ n / n := by
  have hzero : ((n - n + 1 - 1 : ℕ) : ℝ) * ((n - n + 1 : ℕ) : ℝ) = 0 := by simp
  refine ⟨hzero, ?_⟩
  have hcond : 1 ≤ n ∧ n ≤ n := ⟨by omega, le_rfl⟩
  rw [pwFormulaPaperRaw_def]
  simp only [hcond, and_self, ↓reduceIte, Nat.sub_self, zero_add]
  have hsplit : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp only [Nat.sub_self, Nat.cast_zero, zero_mul, div_zero, zero_add, Nat.cast_one]
  ring_nf

/-! ### Table `\label{tab:g(i)-for-n=00003D6}` discrepancy (`n = 6, r = 5, i = 1`) -/

/-- Entry `(n = 6, r = 5, i = 1)` of `\label{tab:g(i)-for-n=00003D6}`: `coeffG 1 6 5` equals
`1 / 2`, differing from the printed left-hand side `1 / 3` on line 923 of `AnExactSolution.tex`. -/
theorem erratum_table_g_n6_r5_i1 :
    coeffG 1 6 5 = 1 / 2 ∧ (1 / 3 : ℝ) ≠ coeffG 1 6 5 := by
  have hval : coeffG 1 6 5 = 1 / 2 := by
    rw [coeffG_def]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-! ### Gilbert–Mosteller comparison and `n = 3` Eq. (8) substitution -/

/-- For `n = 3` at the Gilbert–Mosteller decision numbers `k = gmDecisionNumbers 3`, the
pre-commitment stopping rule strictly underperforms the adaptive stopping rule because round-3
adaptive winning `gmWinAt k 2` exceeds pre-commitment winning `winAt k 2` by the positive
probability of `{x | k 1 ≤ x 1 ∧ x 1 < x 0 ∧ x 0 < k 0 ∧ x 0 < x 2}`. -/
theorem erratum_gm_n3_precommit_vs_adaptive :
    gmDecisionNumbers 3 ∈ thresholdSimplex 3 ∧
      (stdUniformPi 3).real {x | x (precommitStopIdx (gmDecisionNumbers 3) x) = sampleMax x} <
        (stdUniformPi 3).real {x | x (gmStopIdx (gmDecisionNumbers 3) x) = sampleMax x} ∧
      (stdUniformPi 3).real {x | winAt (gmDecisionNumbers 3) 2 x} <
        (stdUniformPi 3).real {x | gmWinAt (gmDecisionNumbers 3) 2 x} ∧
      (stdUniformPi 3).real {x | gmWinAt (gmDecisionNumbers 3) 2 x} -
        (stdUniformPi 3).real {x | winAt (gmDecisionNumbers 3) 2 x} =
          (stdUniformPi 3).real
            {x : Fin 3 → ℝ | gmDecisionNumbers 3 1 ≤ x 1 ∧ x 1 < x 0 ∧
              x 0 < gmDecisionNumbers 3 0 ∧ x 0 < x 2} ∧
      0 < (stdUniformPi 3).real
        {x : Fin 3 → ℝ | gmDecisionNumbers 3 1 ≤ x 1 ∧ x 1 < x 0 ∧
          x 0 < gmDecisionNumbers 3 0 ∧ x 0 < x 2} := by
  set k := gmDecisionNumbers 3
  have hmem : k ∈ thresholdSimplex 3 := gmDecisionNumbers_mem_thresholdSimplex 3
  obtain ⟨hk_mem, hk_anti, hk_last⟩ := (mem_thresholdSimplex_iff).mp hmem
  have hk01 : k 1 < k 0 := strictAnti_gmDecisionNumbers 3 (by decide : (0 : Fin 3) < 1)
  have hdiff_set := measureReal_gmWinAt_two_sub_winAt hk_anti
  have hdiff_pos := measureReal_gmWinAt_two_sub_winAt_pos hk_anti hk_mem hk01
  have hr2_lt : (stdUniformPi 3).real {x | winAt k 2 x} <
      (stdUniformPi 3).real {x | gmWinAt k 2 x} := sub_pos.mp hdiff_pos
  have hevent_pos : 0 < (stdUniformPi 3).real
      {x : Fin 3 → ℝ | k 1 ≤ x 1 ∧ x 1 < x 0 ∧ x 0 < k 0 ∧ x 0 < x 2} := by
    linarith
  have hpre_sum : (stdUniformPi 3).real {x | x (precommitStopIdx k x) = sampleMax x} =
      (stdUniformPi 3).real {x | winAt k 0 x} + (stdUniformPi 3).real {x | winAt k 1 x} +
        (stdUniformPi 3).real {x | winAt k 2 x} := by
    rw [measureReal_precommitStopIdx_win_eq_pwTotalFormula hk_anti hk_mem (hk_last (by decide)),
      pwTotalFormula_def, show Finset.Icc 1 3 = {1, 2, 3} by decide,
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_pair (by decide : (2 : ℕ) ≠ 3),
      measureReal_winAt_eq_pwFormula hk_anti hk_mem 0,
      measureReal_winAt_eq_pwFormula hk_anti hk_mem 1,
      measureReal_winAt_eq_pwFormula hk_anti hk_mem 2]
    norm_num [add_assoc]
  have hgm_sum : (stdUniformPi 3).real {x | x (gmStopIdx k x) = sampleMax x} =
      (stdUniformPi 3).real {x | gmWinAt k 0 x} + (stdUniformPi 3).real {x | gmWinAt k 1 x} +
        (stdUniformPi 3).real {x | gmWinAt k 2 x} := by
    rw [measureReal_gmStopIdx_win_eq_gmTotalProb hk_anti hk_mem (hk_last (by decide)),
      gmTotalProb_def, Fin.sum_univ_three,
      measureReal_gmWinAt hk_anti hk_mem 0,
      measureReal_gmWinAt hk_anti hk_mem 1,
      measureReal_gmWinAt hk_anti hk_mem 2]
  have h0 : (stdUniformPi 3).real {x | winAt k 0 x} =
      (stdUniformPi 3).real {x | gmWinAt k 0 x} :=
    measureReal_winAt_eq_gmWinAt_zero k
  have h1 : (stdUniformPi 3).real {x | winAt k 1 x} =
      (stdUniformPi 3).real {x | gmWinAt k 1 x} :=
    measureReal_winAt_eq_gmWinAt_one (by decide : 1 < 3) k
  have htot_lt : (stdUniformPi 3).real {x | x (precommitStopIdx k x) = sampleMax x} <
      (stdUniformPi 3).real {x | x (gmStopIdx k x) = sampleMax x} := by
    linarith
  exact ⟨hmem, htot_lt, hr2_lt, hdiff_set, hevent_pos⟩

/-- Certified evaluation for `n = 3` at `gmDecisionNumbers 3` (line 630 of `AnExactSolution.tex`):
the operational pre-commitment win probability equals `pwin3 (gmIndiffNumber 3) (gmIndiffNumber 2)`
and lies within `1e-5` of `0.677560`, differing from the printed `0.67785`. -/
theorem erratum_gm_n3_line630_eval :
    (stdUniformPi 3).real {x | x (precommitStopIdx (gmDecisionNumbers 3) x) = sampleMax x} =
      pwin3 (gmIndiffNumber 3) (gmIndiffNumber 2) ∧
    |(stdUniformPi 3).real {x | x (precommitStopIdx (gmDecisionNumbers 3) x) = sampleMax x} -
      0.677560| < 1e-5 ∧
    (stdUniformPi 3).real {x | x (precommitStopIdx (gmDecisionNumbers 3) x) = sampleMax x} ≠
      0.67785 := by
  have hmem : gmDecisionNumbers 3 ∈ thresholdSimplex 3 := gmDecisionNumbers_mem_thresholdSimplex 3
  obtain ⟨hk_mem, hk_anti, hk_last⟩ := (mem_thresholdSimplex_iff).mp hmem
  have heq :
      (stdUniformPi 3).real {x | x (precommitStopIdx (gmDecisionNumbers 3) x) = sampleMax x} =
        pwin3 (gmIndiffNumber 3) (gmIndiffNumber 2) := by
    rw [measureReal_precommitStopIdx_win_eq_pwTotalFormula hk_anti hk_mem (hk_last (by decide)),
      pwTotalFormula_three_of_mem hmem]
    simp [gmDecisionNumbers_apply]
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]
    exact abs_pwin3_gm_sub
  · rw [heq]
    intro h
    have habs := abs_pwin3_gm_sub
    rw [h] at habs
    norm_num at habs

/-! ### Naive vs. Gilbert–Mosteller boundary (Section 1, line 275) -/

/-- The naive decreasing threshold vector `kNaiveVec n` satisfies all standing assumptions of
`thresholdSimplex n`. -/
theorem kNaiveVec_mem_thresholdSimplex (n : ℕ) : kNaiveVec n ∈ thresholdSimplex n := by
  rw [mem_thresholdSimplex_iff]
  refine ⟨fun i ↦ Set.Ico_subset_Icc_self (by
    rw [kNaiveVec_apply]
    exact kNaive_mem_Ico (Nat.succ_pos _) i.isLt), kNaiveVec_antitone n, fun hn ↦ ?_⟩
  rw [kNaiveVec_apply]
  have hsub : (⟨n - 1, Nat.sub_lt hn one_pos⟩ : Fin n).1 + 1 = n := by dsimp; omega
  rw [hsub, kNaive_last]

/-- Boundary comparison for `n = 3` (Section 1, line 275): `kNaiveVec 3 0 < gmDecisionNumbers 3 0`,
whereas equality holds at the penultimate round (`1 / 2`) and final round (`0`), and non-strict
inequality `≤` holds for all `n` and `i`. -/
theorem erratum_naive_vs_gm_boundary :
    kNaiveVec 3 ∈ thresholdSimplex 3 ∧
      kNaiveVec 3 0 < gmDecisionNumbers 3 0 ∧
      kNaiveVec 3 1 = gmDecisionNumbers 3 1 ∧
      kNaiveVec 3 1 = 1 / 2 ∧
      ¬ kNaiveVec 3 1 < gmDecisionNumbers 3 1 ∧
      kNaiveVec 3 2 = gmDecisionNumbers 3 2 ∧
      kNaiveVec 3 2 = 0 ∧
      ¬ kNaiveVec 3 2 < gmDecisionNumbers 3 2 ∧
      (∀ n (i : Fin n), kNaiveVec n i ≤ gmDecisionNumbers n i) := by
  have h1_naive : kNaiveVec 3 1 = 1 / 2 := by
    rw [kNaiveVec_apply, kNaive_def]
    norm_num
  have h1_gm : gmDecisionNumbers 3 1 = 1 / 2 := by
    rw [gmDecisionNumbers_apply]
    simpa using gmIndiffNumber_two
  have h2_naive : kNaiveVec 3 2 = 0 := by simp [kNaiveVec_apply]
  have h2_gm : gmDecisionNumbers 3 2 = 0 := by simp [gmDecisionNumbers_apply]
  have h1_eq : kNaiveVec 3 1 = gmDecisionNumbers 3 1 := h1_naive.trans h1_gm.symm
  have h2_eq : kNaiveVec 3 2 = gmDecisionNumbers 3 2 := h2_naive.trans h2_gm.symm
  exact ⟨kNaiveVec_mem_thresholdSimplex 3, kNaiveVec_three_zero_lt, h1_eq, h1_naive,
    by rw [h1_eq]; exact lt_irrefl _, h2_eq, h2_naive, by rw [h2_eq]; exact lt_irrefl _,
    kNaiveVec_le_gmDecisionNumbers⟩

/-- General boundary comparison for all `n > 2`: strict inequality `kNaiveVec n i <`
`gmDecisionNumbers n i` holds whenever `(i : ℕ) + 2 < n`, equality holds at `i = n - 2` (`1 / 2`)
and `i = n - 1` (`0`), and non-strict inequality `≤` holds everywhere. -/
theorem erratum_naive_vs_gm_boundary_general {n : ℕ} (hn : 2 < n) :
    (∀ i : Fin n, (i : ℕ) + 2 < n → kNaiveVec n i < gmDecisionNumbers n i) ∧
      kNaiveVec n ⟨n - 2, by omega⟩ = gmDecisionNumbers n ⟨n - 2, by omega⟩ ∧
      kNaiveVec n ⟨n - 2, by omega⟩ = 1 / 2 ∧
      kNaiveVec n ⟨n - 1, by omega⟩ = gmDecisionNumbers n ⟨n - 1, by omega⟩ ∧
      kNaiveVec n ⟨n - 1, by omega⟩ = 0 ∧
      (∀ i : Fin n, kNaiveVec n i ≤ gmDecisionNumbers n i) := by
  have hpen_naive : kNaiveVec n ⟨n - 2, by omega⟩ = 1 / 2 := by
    rw [kNaiveVec_apply, kNaive_def]
    have hcond : 1 ≤ n - 2 + 1 ∧ n - 2 + 1 ≤ n := ⟨by omega, by omega⟩
    simp only [hcond, and_self, ↓reduceIte, show n - (n - 2 + 1) + 1 = 2 by omega]
    norm_num
  have hpen_gm : gmDecisionNumbers n ⟨n - 2, by omega⟩ = 1 / 2 := by
    rw [gmDecisionNumbers_apply, show n - (⟨n - 2, by omega⟩ : Fin n).1 = 2 by dsimp; omega,
      gmIndiffNumber_two]
  have hlast_naive : kNaiveVec n ⟨n - 1, by omega⟩ = 0 := by
    rw [kNaiveVec_apply, show (⟨n - 1, by omega⟩ : Fin n).1 + 1 = n by dsimp; omega, kNaive_last]
  have hlast_gm : gmDecisionNumbers n ⟨n - 1, by omega⟩ = 0 := by
    rw [gmDecisionNumbers_apply, show n - (⟨n - 1, by omega⟩ : Fin n).1 = 1 by dsimp; omega,
      gmIndiffNumber_one]
  exact ⟨fun _ hi ↦ kNaiveVec_lt_gmDecisionNumbers hi, hpen_naive.trans hpen_gm.symm, hpen_naive,
    hlast_naive.trans hlast_gm.symm, hlast_naive, kNaiveVec_le_gmDecisionNumbers n⟩

end ProbabilityTheory.BestChoice
