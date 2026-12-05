module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marcos Costa Santos Carreira, "The pre-commitment best-choice problem: exact finite-n formulas",
arXiv:1805.11556 (v2), https://arxiv.org/abs/1805.11556. Original paper copyright (c) 2018-2026
Marcos Costa Santos Carreira, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_1805_11556.Bellman
public import Papers.arxiv_1805_11556.ConditionedMax
public import Papers.arxiv_1805_11556.Defs
public import Papers.arxiv_1805_11556.GeneralFormulas
public import Papers.arxiv_1805_11556.GilbertMosteller
public import Papers.arxiv_1805_11556.Indifference
public import Papers.arxiv_1805_11556.Optimality
public import Papers.arxiv_1805_11556.Suboptimality
public import Papers.arxiv_1805_11556.UniformOrder

/-!
# The Pre-Commitment Best-Choice Problem: Exact Finite-$n$ Formulas (`arXiv:1805.11556v2`)

Lean 4 formalization of Marcos Costa Santos Carreira, *"The pre-commitment best-choice problem:
exact finite-n formulas"*, `arXiv:1805.11556v2` (`PreCommitment.tex`, licensed under CC BY 4.0).

## Scope

* Formalized entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) —
  no `sorry`, no extra axioms, and no open-conjecture assumptions.
* Covers all mathematical definitions, exact finite-$n$ probability formulas (Eqs. (4)–(13)),
  Gilbert–Mosteller indifference numbers (Eq. (1)) and adaptive vs. pre-commitment comparisons,
  optimal pre-commitment thresholds and constant-free approximation (Eq. (14)), the single-threshold
  Poisson limit (Eq. (3)), Proposition 1 and the candidate-completion coupling (Eq. (15)), the
  Remark 1 scaling-limit consistency check, and the conditional expected remaining maximum selection
  effect (Section 1). Monte Carlo simulation experiments and plots (Sections 6–7, Table 1) are
  represented via exact analytical formulas and certified enclosures.

## Module Structure

* `Papers.arxiv_1805_11556.Defs`: Sample/remaining maxima, 4-outcome round partition
  (`continueBefore`, `winAt`, `falsePosAt`, `falseNegAt`, `continueAfter`), operational stopping
  index (`precommitStopIdx`), closed-form algebraic formulas (`pcFormula`, `pwFormula`,
  `pfnFormula`, `pfpFormula`, `pwTotalFormula`, `pwIdentical`, `pwIdenticalTotal`), digamma
  harmonic identity, and `kNaive` / `kApp1` threshold strategies.
* `Papers.arxiv_1805_11556.Indifference`: Gilbert–Mosteller indifference polynomial, unique root
  existence and strict monotonicity (`gmIndiffNumber`, `gmDecisionNumbers`), exact values and
  enclosures (Eq. (1)), and the Poisson asymptotic series (`gmSingleKAsymp`, Eq. (3)).
* `Papers.arxiv_1805_11556.UniformOrder`: Product uniform measure `stdUniformPi`, i.i.d.
  transfer, `sampleMax` beta law and mean `n / (n + 1)`, master Fubini identity for `continueBefore`
  against `remMax`, and coordinate permutation symmetry.
* `Papers.arxiv_1805_11556.GeneralFormulas`: Exact closed-form round and total win probabilities
  (Eqs. (4)–(13)), small-`n` specializations, and equal first-round error property at `1 - 1 / n`.
* `Papers.arxiv_1805_11556.GilbertMosteller`: Adaptive running-record stopping rule `gmStopIdx`,
  exact Gilbert–Mosteller win probabilities, `n = 1..3` evaluations, and comparisons against
  pre-commitment and naive thresholds.
* `Papers.arxiv_1805_11556.ConditionedMax`: Chebyshev monotone-covariance proof of the Section 1
  conditioning selection effect (`E[remMax r | continueBefore k r] > (n - r) / (n - r + 1)`),
  exact `r = 1` closed form, and certified evaluations.
* `Papers.arxiv_1805_11556.Optimality`: Compactness and attainment on `thresholdSimplex n`, exact
  `n = 2` and `n = 3` optimizations, `n = 4` bounds, and dominated-convergence proof of the
  single-threshold Poisson limit (Eq. (3)).
* `Papers.arxiv_1805_11556.Bellman`: Natural filtration, general adapted stopping class `v(n)`,
  candidate-completion coupling (Eq. (15)), and exact Bellman backward induction proving optimality
  of the Gilbert–Mosteller adaptive rule.
* `Papers.arxiv_1805_11556.Suboptimality`: Exact `n = 2` boundary equality `v_pc(2) = v(2) = 3 / 4`,
  strict suboptimality `v_pc(n) < v(n)` for `n ≥ 3`, monotonicity and limit `v_∞`, combined
  Proposition 1 (`proposition_subopt`), and the Remark 1 scaling-limit consistency check.

## Main unified results

* `Papers.arxiv_1805_11556.exists_optimal_precommitStopIdx_winProb`: existence of an optimal
  decreasing threshold vector maximizing the operational pre-commitment win probability for `n`
  i.i.d. `Uniform(0, 1)` draws.
* `Papers.arxiv_1805_11556.existsUnique_optimal_precommitStopIdx_three`: uniqueness, certified
  enclosures, and strict superiority over Gilbert–Mosteller thresholds for the `n = 3` optimal
  pre-commitment strategy.
* `Papers.arxiv_1805_11556.tendsto_precommitWin_const_one_sub_div`: convergence of the
  operational constant-threshold win probability under `stdUniformPi n` at `1 - μ / n` to the
  Poisson asymptotic limit `gmSingleKAsymp μ` (Eq. (3)).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_1805_11556

/-- **Operational pre-commitment optimality (Section 6)**: for any `n ≥ 1` and any `n` i.i.d.
`Uniform(0, 1)` random variables `a : Fin n → Ω → ℝ` on `(Ω, P)`, there exists a threshold vector
`k* ∈ thresholdSimplex n` maximizing the operational pre-commitment probability of selecting the
sample maximum over all `k ∈ thresholdSimplex n`. -/
theorem exists_optimal_precommitStopIdx_winProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} [NeZero n] {a : Fin n → Ω → ℝ} (ha_indep : iIndepFun a P)
    (ha_law : ∀ i, HasLaw (a i) (TauCeti.Probability.uniformMeasure 0 1) P) :
    ∃ kStar ∈ thresholdSimplex n, ∀ k ∈ thresholdSimplex n,
      P.real {ω | a (precommitStopIdx k (fun i ↦ a i ω)) ω = sampleMax (fun i ↦ a i ω)} ≤
        P.real {ω | a (precommitStopIdx kStar (fun i ↦ a i ω)) ω = sampleMax (fun i ↦ a i ω)} := by
  obtain ⟨kStar, hkStar, hmax⟩ := exists_max_pwTotalFormula n
  refine ⟨kStar, hkStar, fun k hk ↦ ?_⟩
  obtain ⟨hk_mem, hk_anti, hk_last⟩ := (mem_thresholdSimplex_iff).mp hk
  obtain ⟨hkS_mem, hkS_anti, hkS_last⟩ := (mem_thresholdSimplex_iff).mp hkStar
  rw [measureReal_precommitStopIdx_win_iid ha_indep ha_law hk_anti hk_mem
      (hk_last (NeZero.pos n)),
    measureReal_precommitStopIdx_win_iid ha_indep ha_law hkS_anti hkS_mem
      (hkS_last (NeZero.pos n))]
  exact hmax k hk

/-- **Unique `n = 3` optimal pre-commitment strategy (Section 6)**: there exists a unique
threshold vector `k* ∈ thresholdSimplex 3` maximizing the operational pre-commitment win
probability under `stdUniformPi 3`, satisfying `|k* 0 - 0.672608| < 1e-5`,
`|k* 1 - 0.545532| < 1e-5`, `|P(win) - 0.679846| < 1e-5`, and strictly outperforming the
Gilbert–Mosteller thresholds `gmDecisionNumbers 3`. -/
theorem existsUnique_optimal_precommitStopIdx_three :
    ∃! kStar ∈ thresholdSimplex 3,
      (∀ k ∈ thresholdSimplex 3,
        (stdUniformPi 3).real {x | x (precommitStopIdx k x) = sampleMax x} ≤
          (stdUniformPi 3).real {x | x (precommitStopIdx kStar x) = sampleMax x}) ∧
      |kStar 0 - 0.672608| < 1e-5 ∧
      |kStar 1 - 0.545532| < 1e-5 ∧
      |(stdUniformPi 3).real {x | x (precommitStopIdx kStar x) = sampleMax x} - 0.679846| < 1e-5 ∧
      (stdUniformPi 3).real
          {x | x (precommitStopIdx (gmDecisionNumbers 3) x) = sampleMax x} <
        (stdUniformPi 3).real {x | x (precommitStopIdx kStar x) = sampleMax x} := by
  obtain ⟨kStar, ⟨hkStar, hmaxStar⟩, huniq⟩ := existsUnique_max_pwTotalFormula_three
  have hprob_eq : ∀ {k : Fin 3 → ℝ}, k ∈ thresholdSimplex 3 →
      (stdUniformPi 3).real {x | x (precommitStopIdx k x) = sampleMax x} =
        pwTotalFormula 3 (threshOfVec k) := by
    intro k hk
    obtain ⟨hk_mem, hk_anti, hk_last⟩ := (mem_thresholdSimplex_iff).mp hk
    exact measureReal_precommitStopIdx_win_eq_pwTotalFormula hk_anti hk_mem (hk_last (by decide))
  refine ⟨kStar, ⟨hkStar, fun k hk ↦ ?_, ?_, ?_, ?_, ?_⟩,
    fun k' ⟨hk', hmax', _⟩ ↦ huniq k' ⟨hk', ?_⟩⟩
  · rw [hprob_eq hk, hprob_eq hkStar]
    exact hmaxStar k hk
  · exact abs_max_pwTotalFormula_three_zero_sub hkStar hmaxStar
  · exact abs_max_pwTotalFormula_three_one_sub hkStar hmaxStar
  · rw [hprob_eq hkStar, pwTotalFormula_three_of_mem hkStar]
    exact abs_max_pwTotalFormula_three_val_sub hkStar hmaxStar
  · rw [hprob_eq (gmDecisionNumbers_mem_thresholdSimplex 3), hprob_eq hkStar,
      pwTotalFormula_three_of_mem (gmDecisionNumbers_mem_thresholdSimplex 3),
      pwTotalFormula_three_of_mem hkStar]
    simpa [gmDecisionNumbers_apply] using pwin3_gm_lt_opt hkStar hmaxStar
  · intro k hk
    rw [← hprob_eq hk, ← hprob_eq hk']
    exact hmax' k hk

/-- **Operational single-threshold Poisson asymptotic limit (Sections 1 & 5, Eq. (3))**: for every
`μ > 0`, as `m → ∞` (`n = m + 1`), the operational pre-commitment win probability under
`stdUniformPi (m + 1)` with constant threshold `1 - μ / (m + 1)` converges to `gmSingleKAsymp μ`. -/
theorem tendsto_precommitWin_const_one_sub_div {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun m : ℕ ↦
        (stdUniformPi (m + 1)).real
          {x | x (precommitStopIdx (constThreshVec (m + 1) (1 - μ / ((m + 1 : ℕ) : ℝ))) x) =
            sampleMax x})
      atTop (𝓝 (gmSingleKAsymp μ)) := by
  have hev : ∀ᶠ m : ℕ in atTop,
      (stdUniformPi (m + 1)).real
          {x | x (precommitStopIdx (constThreshVec (m + 1) (1 - μ / ((m + 1 : ℕ) : ℝ))) x) =
            sampleMax x} =
        pwIdenticalTotal (m + 1) (1 - μ / ((m + 1 : ℕ) : ℝ)) := by
    obtain ⟨N, hN⟩ := exists_nat_ge μ
    filter_upwards [Filter.eventually_ge_atTop N] with m hm
    have hμn : μ ≤ ((m + 1 : ℕ) : ℝ) := hN.trans (by exact_mod_cast Nat.le_succ_of_le hm)
    have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hmem : (1 - μ / ((m + 1 : ℕ) : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
      have hle1 : μ / ((m + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hμn
      have hge0 : 0 ≤ μ / ((m + 1 : ℕ) : ℝ) := div_nonneg hμ.le hn_pos.le
      exact ⟨by linarith, by linarith⟩
    exact measureReal_precommitWin_const_eq_pwIdenticalTotal hmem
  exact ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_pwIdenticalTotal_one_sub_div hμ)).congr'
    (hev.mono fun _ h ↦ h.symm)

end Papers.arxiv_1805_11556
