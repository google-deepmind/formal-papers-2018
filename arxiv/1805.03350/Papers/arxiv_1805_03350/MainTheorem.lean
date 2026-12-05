module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Jose Besa, William E. Devanny, David
   Eppstein, Michael T. Goodrich, Timothy Johnson, "Optimally Sorting Evolving Data",
   arXiv:1805.03350, https://arxiv.org/abs/1805.03350. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_1805_03350.Defs
public import Papers.arxiv_1805_03350.InsertionBasics
import Papers.arxiv_1805_03350.BallsAndBins
import Papers.arxiv_1805_03350.CounterMaintenance
import Papers.arxiv_1805_03350.FrozenState
import Papers.arxiv_1805_03350.GoodSwaps
import Papers.arxiv_1805_03350.Probability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorems for Repeated Insertion Sort (Lemma 5 & Theorem 1)

This module proves **Lemma 5** (`lem:many-invs`, Sections 3 and 4 of
`main.tex`, `arXiv:1805.03350`) and **Theorem 1** (`thm:ins-sort`,
Sections 1.3 and 3.1): repeated insertion sort converges after `(1 + 1 / ε) n^2` steps to an
asymptotically optimal `O(n)` Kendall tau distance with exponentially high probability.

## Main results

* `Papers.«arxiv-1805.03350».round_steps_ge_of_many_inversions`: **Lemma 5** (`lem:many-invs`):
  if a round starts with `I ≥ (12 c^2 + 2 c) n` inversions (`c > 0`), it takes at least `c n` steps
  with exponentially high probability `1 - exp(-c₁ n^{1/6})`.
* `Papers.«arxiv-1805.03350».round_steps_ge_of_many_inversions_at`: Markov-shifted form of
  Lemma 5 at any fixed start time `t_s` inside a longer trajectory.
* `Papers.«arxiv-1805.03350».repeated_insertion_sort_optimal_kendall_tau`: **Theorem 1**
  (`thm:ins-sort`) stated directly in terms of `swapProb`.
* `Papers.«arxiv-1805.03350».repeated_insertion_sort_optimal_kendall_tau_dist`: **Theorem 1**
  (`thm:ins-sort`) stated in terms of the state distribution `insDist`.
-/

public section

namespace Papers.arxiv_1805_03350

/-! ### Elementary `n^{1/6}` Exponential-Absorption Helpers -/

private lemma rpow_sixth_pow_six {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 6 : ℝ)) ^ (6 : ℕ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma rpow_sixth_le_self {x : ℝ} (hx : 1 ≤ x) : x ^ (1 / 6 : ℝ) ≤ x := by
  have hx0 : 0 ≤ x := by linarith
  have hu0 : 0 ≤ x ^ (1 / 6 : ℝ) := Real.rpow_nonneg hx0 _
  by_contra hlt
  push Not at hlt
  have hpow : x ^ (6 : ℕ) < (x ^ (1 / 6 : ℝ)) ^ (6 : ℕ) :=
    pow_lt_pow_left₀ hlt hx0 (by norm_num)
  rw [rpow_sixth_pow_six hx0] at hpow
  have h1 : x ≤ x ^ (6 : ℕ) := by
    calc x = x ^ (1 : ℕ) := (pow_one x).symm
      _ ≤ x ^ (6 : ℕ) := pow_le_pow_right₀ hx (by norm_num)
  linarith

private lemma three_fourths_rpow_sixth_le_pred {n : ℕ} (hn : 10 ≤ n) :
    (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) ^ (1 / 6 : ℝ) := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn10 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp0 : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
  by_contra hlt
  push Not at hlt
  have hpow : (((n - 1 : ℕ) : ℝ) ^ (1 / 6 : ℝ)) ^ (6 : ℕ) <
      ((3 / 4 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)) ^ (6 : ℕ) :=
    pow_lt_pow_left₀ hlt (Real.rpow_nonneg hp0 _) (by norm_num)
  rw [rpow_sixth_pow_six hp0, mul_pow, rpow_sixth_pow_six hn0, hsub] at hpow
  have hconst : (3 / 4 : ℝ) ^ (6 : ℕ) ≤ 1 / 2 := by norm_num
  nlinarith

private lemma two_mul_exp_pred_sixth_le_exp {c₁ : ℝ} (hc₁ : 0 < c₁) :
    ∃ N₀ : ℕ, 10 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      2 * Real.exp (-c₁ * ((n - 1 : ℕ) : ℝ) ^ (1 / 6 : ℝ)) ≤
        Real.exp (-(c₁ / 2) * (n : ℝ) ^ (1 / 6 : ℝ)) := by
  obtain ⟨M, hM⟩ := exists_nat_gt ((4 / c₁) ^ (6 : ℕ))
  refine ⟨max M 10, le_max_right _ _, fun n hn ↦ ?_⟩
  have hn10 : 10 ≤ n := le_trans (le_max_right _ _) hn
  have hnM : M ≤ n := le_trans (le_max_left _ _) hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hu_ge : 4 / c₁ ≤ (n : ℝ) ^ (1 / 6 : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hpow : ((n : ℝ) ^ (1 / 6 : ℝ)) ^ (6 : ℕ) < (4 / c₁) ^ (6 : ℕ) :=
      pow_lt_pow_left₀ hlt (Real.rpow_nonneg hn0 _) (by norm_num)
    rw [rpow_sixth_pow_six hn0] at hpow
    have hMn : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnM
    linarith
  have hcu : 1 ≤ (c₁ / 4) * (n : ℝ) ^ (1 / 6 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hu_ge (show (0 : ℝ) ≤ c₁ / 4 by positivity)
    have h2 : c₁ / 4 * (4 / c₁) = 1 := by field_simp
    linarith
  have hexp_half : 2 * Real.exp (-(c₁ / 4) * (n : ℝ) ^ (1 / 6 : ℝ)) ≤ 1 := by
    have h1 : Real.exp (-(c₁ / 4) * (n : ℝ) ^ (1 / 6 : ℝ)) ≤ Real.exp (-1) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h3 : 2 * Real.exp (-1) ≤ 1 := by
      rw [Real.exp_neg]
      have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      calc 2 * (Real.exp 1)⁻¹ ≤ Real.exp 1 * (Real.exp 1)⁻¹ :=
            mul_le_mul_of_nonneg_right h2 (le_of_lt (inv_pos.mpr hpos))
        _ = 1 := mul_inv_cancel₀ (ne_of_gt hpos)
    linarith
  have hpred := three_fourths_rpow_sixth_le_pred hn10
  have hexp_cmp : Real.exp (-c₁ * ((n - 1 : ℕ) : ℝ) ^ (1 / 6 : ℝ)) ≤
      Real.exp (-(c₁ / 4) * (n : ℝ) ^ (1 / 6 : ℝ)) *
        Real.exp (-(c₁ / 2) * (n : ℝ) ^ (1 / 6 : ℝ)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_left hpred (le_of_lt hc₁)
    linarith
  calc 2 * Real.exp (-c₁ * ((n - 1 : ℕ) : ℝ) ^ (1 / 6 : ℝ))
    _ ≤ 2 * (Real.exp (-(c₁ / 4) * (n : ℝ) ^ (1 / 6 : ℝ)) *
          Real.exp (-(c₁ / 2) * (n : ℝ) ^ (1 / 6 : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp_cmp (by norm_num)
    _ = (2 * Real.exp (-(c₁ / 4) * (n : ℝ) ^ (1 / 6 : ℝ))) *
          Real.exp (-(c₁ / 2) * (n : ℝ) ^ (1 / 6 : ℝ)) := by ring
    _ ≤ 1 * Real.exp (-(c₁ / 2) * (n : ℝ) ^ (1 / 6 : ℝ)) :=
        mul_le_mul_of_nonneg_right hexp_half (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-(c₁ / 2) * (n : ℝ) ^ (1 / 6 : ℝ)) := one_mul _

/-- For any constants `A` and `c₁ > 0` and degree `d`, `A * n^d * exp(-c₁ n^{1/6})` is eventually
dominated by `exp(-(c₁ / 2) n^{1/6})`. -/
theorem poly_mul_exp_sixth_le_exp {A c₁ : ℝ} (hc₁ : 0 < c₁) (d : ℕ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      A * (n : ℝ) ^ d * Real.exp (-c₁ * (n : ℝ) ^ (1 / 6 : ℝ)) ≤
        Real.exp (-(c₁ / 2) * (n : ℝ) ^ (1 / 6 : ℝ)) := by
  let k : ℕ := 6 * d + 1
  let B : ℝ := max A 0 * (k.factorial : ℝ) / (c₁ / 2) ^ k + 1
  obtain ⟨M, hM⟩ := exists_nat_gt (B ^ (6 : ℕ))
  refine ⟨max M 1, le_max_right _ _, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnM : M ≤ n := le_trans (le_max_left _ _) hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  let u : ℝ := (n : ℝ) ^ (1 / 6 : ℝ)
  have hu0 : 0 ≤ u := Real.rpow_nonneg hn0 _
  have hu6 : u ^ (6 : ℕ) = (n : ℝ) := rpow_sixth_pow_six hn0
  have hB0 : 0 ≤ B := by positivity
  have hu_ge : B ≤ u := by
    by_contra hlt
    push Not at hlt
    have hpow : u ^ (6 : ℕ) < B ^ (6 : ℕ) := pow_lt_pow_left₀ hlt hu0 (by norm_num)
    rw [hu6] at hpow
    have hMn : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnM
    linarith
  have hpoly_le : A * (n : ℝ) ^ d ≤ ((c₁ / 2) * u) ^ k / (k.factorial : ℝ) := by
    have hnd : (n : ℝ) ^ d = u ^ (6 * d) := by rw [← hu6, ← pow_mul]
    rw [hnd]
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hck_pos : (0 : ℝ) < (c₁ / 2) ^ k := by positivity
    rw [le_div_iff₀ hfac_pos]
    have hA_le : max A 0 * (k.factorial : ℝ) ≤ (c₁ / 2) ^ k * u := by
      have h1 : max A 0 * (k.factorial : ℝ) / (c₁ / 2) ^ k ≤ u := by linarith [hu_ge]
      rw [div_le_iff₀ hck_pos] at h1
      linarith
    have hA' : A * (k.factorial : ℝ) ≤ (c₁ / 2) ^ k * u := by
      have hle : A ≤ max A 0 := le_max_left A 0
      have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hfac_pos)
      linarith
    have huk : ((c₁ / 2) * u) ^ k = ((c₁ / 2) ^ k * u) * u ^ (6 * d) := by
      rw [mul_pow]
      have : u ^ k = u * u ^ (6 * d) := by
        dsimp only [k]; rw [pow_succ, mul_comm]
      rw [this]; ring
    rw [huk]
    have hmul := mul_le_mul_of_nonneg_right hA' (pow_nonneg hu0 (6 * d))
    linarith
  have hexp_k : ((c₁ / 2) * u) ^ k / (k.factorial : ℝ) ≤ Real.exp ((c₁ / 2) * u) :=
    Real.pow_div_factorial_le_exp ((c₁ / 2) * u) (by positivity) k
  have hle : A * (n : ℝ) ^ d ≤ Real.exp ((c₁ / 2) * u) := hpoly_le.trans hexp_k
  calc A * (n : ℝ) ^ d * Real.exp (-c₁ * u)
    _ ≤ Real.exp ((c₁ / 2) * u) * Real.exp (-c₁ * u) :=
        mul_le_mul_of_nonneg_right hle (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-(c₁ / 2) * u) := by
        rw [← Real.exp_add]; congr 1; ring

/-! ### Trajectory Shift, `ballsBinsProb`, and `insDist` Helpers -/

private lemma ballsBinsProb_mono {m n : ℕ} {hn : 1 ≤ n} {P Q : (Fin m → Fin n) → Prop}
    (h : ∀ ω, P ω → Q ω) : ballsBinsProb m n hn P ≤ ballsBinsProb m n hn Q := by
  rw [ballsBinsProb_eq, ballsBinsProb_eq]
  have hle_one : (ballsBinsPMF m n hn).toOuterMeasure {ω | Q ω} ≤ 1 := by
    calc (ballsBinsPMF m n hn).toOuterMeasure {ω | Q ω}
      _ ≤ (ballsBinsPMF m n hn).toOuterMeasure Set.univ :=
          (ballsBinsPMF m n hn).toOuterMeasure.mono (Set.subset_univ _)
      _ = 1 := by
          rw [PMF.toOuterMeasure_apply]; simpa using (ballsBinsPMF m n hn).tsum_coe
  exact ENNReal.toReal_mono (ne_of_lt (lt_of_le_of_lt hle_one ENNReal.one_lt_top))
    ((ballsBinsPMF m n hn).toOuterMeasure.mono h)

theorem nextRoundEnd_shift {n : ℕ} (s₀ : InsState n) (ω : ℕ → Fin (n - 1)) (t_s : ℕ) :
    s₀.nextRoundEnd ω t_s =
      t_s + (s₀.run ω t_s).nextRoundEnd (fun k ↦ ω (t_s + k)) 0 := by
  have hspec := InsState.nextRoundEnd_spec s₀ ω t_s
  have hspec1 := InsState.nextRoundEnd_spec (s₀.run ω t_s) (fun k ↦ ω (t_s + k)) 0
  set t₁ := s₀.nextRoundEnd ω t_s
  set d := (s₀.run ω t_s).nextRoundEnd (fun k ↦ ω (t_s + k)) 0
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := hspec1.2.2.1 (t₁ - 1 - t_s) (Nat.zero_le _) (by omega)
    have hrun : (s₀.run ω t_s).run (fun k ↦ ω (t_s + k)) (t₁ - 1 - t_s) = s₀.run ω (t₁ - 1) := by
      have h := InsState.run_add s₀ ω t_s (t₁ - 1 - t_s)
      have hadd : t_s + (t₁ - 1 - t_s) = t₁ - 1 := by omega
      rw [hadd] at h
      exact h.symm
    rw [hrun, hspec.2.2.2.1] at h1
    exact Bool.noConfusion h1
  · have h1 := hspec.2.2.1 (t_s + (d - 1)) (by omega) (by omega)
    rw [InsState.run_add] at h1
    rw [hspec1.2.2.2.1] at h1
    exact Bool.noConfusion h1

theorem goodSwapCount_shift {n : ℕ} (s₀ : InsState n) (ω : ℕ → Fin (n - 1))
    (t' a b : ℕ) :
    s₀.goodSwapCount ω (t' + a) (t' + b) =
      (s₀.run ω t').goodSwapCount (fun k ↦ ω (t' + k)) a b := by
  rw [InsState.goodSwapCount_eq_card, InsState.goodSwapCount_eq_card]
  refine Finset.card_bij (fun x _ ↦ x - t') ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Ico] at hx ⊢
    have hadd : t' + (x - t') = x := by omega
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [← InsState.run_add, hadd]
    exact hx.2
  · intro x hx y hy hxy
    simp only [Finset.mem_filter, Finset.mem_Ico] at hx hy
    omega
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_Ico] at hy
    refine ⟨t' + y, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [InsState.run_add]
    exact hy.2

theorem insDist_toOuterMeasure_toReal {n : ℕ} (s₀ : InsState n) (t : ℕ)
    (P : InsState n → Prop) :
    ((insDist s₀ t).toOuterMeasure {s | P s}).toReal =
      swapProb n t s₀.two_le (fun ω ↦ P (s₀.runFin ω t)) := by
  classical
  rw [insDist_eq, swapProb_eq_toOuterMeasure]
  congr 1
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  have h1 : ∀ s : InsState n,
      ({s' | P s'}.indicator (fun x ↦ ((swapSpacePMF n t s₀.two_le).map
          (fun ω ↦ s₀.runFin ω t)) x) s) =
      ∑' ω : Fin t → Fin (n - 1),
        if P s ∧ s = s₀.runFin ω t then swapSpacePMF n t s₀.two_le ω else 0 := by
    intro s
    rw [Set.indicator_apply, PMF.map_apply]
    by_cases hPs : P s
    · simp [hPs]
    · simp [hPs]
  simp_rw [h1]
  rw [tsum_comm]
  refine tsum_congr fun ω ↦ ?_
  rw [Set.indicator_apply]
  by_cases hP : P (s₀.runFin ω t)
  · simp only [Set.mem_ofPred_eq, hP, ↓reduceIte]
    rw [tsum_eq_single (s₀.runFin ω t)]
    · simp [hP]
    · intro s hs; simp [hs]
  · simp only [Set.mem_ofPred_eq, hP, ↓reduceIte]
    refine tsum_eq_zero_iff.mpr fun s ↦ ?_
    by_cases hs : s = s₀.runFin ω t
    · subst hs; simp [hP]
    · simp [hs]

/-! ### Lemma 5 (`lem:many-invs`) -/

/-- **Lemma 5 (`lem:many-invs`)**:
For any constant `c > 0`, there exist `c₁ > 0` and `N₀ ≥ 2` such that for all `n ≥ N₀` and any
round-start state `s₀ : InsState n` with at least `(12 c^2 + 2 c) n` inversions, the insertion-sort
round finishes in fewer than `c n` steps with probability at most `exp(-c₁ n^{1/6})`. -/
theorem round_steps_ge_of_many_inversions {c : ℝ} (hc : 0 < c) :
    ∃ (c₁ : ℝ), 0 < c₁ ∧ ∃ (N₀ : ℕ), 2 ≤ N₀ ∧ ∀ (n : ℕ), N₀ ≤ n →
      ∀ (s₀ : InsState n), s₀.atRoundStart →
        (12 * c ^ 2 + 2 * c) * (n : ℝ) ≤ (s₀.invCount : ℝ) →
        swapProb n (n * n) s₀.two_le
          (fun ω ↦
            (s₀.nextRoundEnd (InsState.extendSwaps s₀.two_le ω) 0 : ℝ) < c * (n : ℝ)) ≤
          Real.exp (-c₁ * (n : ℝ) ^ (1 / 6 : ℝ)) := by
  by_cases hc1 : c < 1
  · -- When `c < 1`, `c * n ≤ n - 1 ≤ t_e` deterministically once `n ≥ ⌈1 / (1 - c)⌉ + 2`.
    refine ⟨1, zero_lt_one, max (Nat.ceil (1 / (1 - c)) + 1) 2, le_max_right _ _, ?_⟩
    intro n hn s₀ hstart _
    have hn_ge : 1 / (1 - c) ≤ (n : ℝ) := by
      have h1 : (Nat.ceil (1 / (1 - c)) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show Nat.ceil (1 / (1 - c)) ≤ n by
          have := le_trans (le_max_left _ _) hn; omega)
      exact (Nat.le_ceil _).trans h1
    have hcn_le : c * (n : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by have := s₀.two_le; omega)]; simp
      rw [hsub]
      have h1 : 1 ≤ (1 - c) * (n : ℝ) := by
        have hpos : 0 < 1 - c := by linarith
        rw [div_le_iff₀ hpos] at hn_ge
        linarith
      linarith
    have hzero : swapProb n (n * n) s₀.two_le
        (fun ω ↦
          (s₀.nextRoundEnd (InsState.extendSwaps s₀.two_le ω) 0 : ℝ) < c * (n : ℝ)) = 0 := by
      rw [swapProb_eq_card_div]
      have hempty : (Finset.univ.filter fun ω : Fin (n * n) → Fin (n - 1) ↦
          (s₀.nextRoundEnd (InsState.extendSwaps s₀.two_le ω) 0 : ℝ) < c * (n : ℝ)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ω _
        push Not
        let ω' := InsState.extendSwaps s₀.two_le ω
        have hround : s₀.IsRound ω' 0 (s₀.nextRoundEnd ω' 0) :=
          InsState.isRound_nextRoundEnd s₀ ω' (by rwa [InsState.run_zero])
        have hge : n - 1 ≤ s₀.nextRoundEnd ω' 0 := by
          have := InsState.round_steps_ge_pred hround; omega
        exact hcn_le.trans (by exact_mod_cast hge)
      simp [hempty]
    rw [hzero]
    exact le_of_lt (Real.exp_pos _)
  · -- Main case `1 ≤ c`: Lemma 6 + Lemma 7 + Lemma 8 + Theorem 3 (`balls_bins_pred_sum_sq_whp`).
    have hc_ge1 : 1 ≤ c := le_of_not_gt hc1
    obtain ⟨c₀, hc₀, N₁, hN₁, hbb⟩ := balls_bins_pred_sum_sq_whp hc_ge1
    obtain ⟨N₂, hN₂, habs⟩ := two_mul_exp_pred_sixth_le_exp hc₀
    let N₀ : ℕ := max (max N₁ N₂) (Nat.ceil c + 2)
    refine ⟨c₀ / 2, by positivity, N₀, by omega, ?_⟩
    intro n hn s₀ hstart hinv
    have hnN1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hnN2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn_c : Nat.ceil c + 2 ≤ n := le_trans (le_max_right _ _) hn
    have hn10 : 10 ≤ n := le_trans hN₂ hnN2
    let m : ℕ := Nat.floor (c * (n : ℝ))
    let κ : ℕ := Nat.ceil (3 * c ^ 2 * ((n - 1 : ℕ) : ℝ))
    have hm_le_real : (m : ℝ) ≤ c * (n : ℝ) := Nat.floor_le (by positivity)
    have hm_le_sq : m ≤ n * n := by
      have hc_le_n : c ≤ (n : ℝ) :=
        (Nat.le_ceil c).trans (by exact_mod_cast (show Nat.ceil c ≤ n by omega))
      have hreal : (m : ℝ) ≤ ((n * n : ℕ) : ℝ) := by
        push_cast; nlinarith
      exact_mod_cast hreal
    have h4κ_lt : (4 * κ : ℝ) < 12 * c ^ 2 * (n : ℝ) - 4 := by
      have hκ_lt : (κ : ℝ) < 3 * c ^ 2 * ((n - 1 : ℕ) : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
      rw [hsub] at hκ_lt
      have hc2 : 1 ≤ c ^ 2 := by nlinarith
      linarith
    -- On `{t_e < c * n}`, Lemma 6 forces `4 * κ ≤ badInvCount` at step `k = t_e - 1 ≤ m`.
    have hmono : swapProb n (n * n) s₀.two_le
        (fun ω ↦
          (s₀.nextRoundEnd (InsState.extendSwaps s₀.two_le ω) 0 : ℝ) < c * (n : ℝ)) ≤
        swapProb n (n * n) s₀.two_le
          (fun ω ↦
            let ω_m : Fin m → Fin (n - 1) := fun j ↦ ω ⟨j.val, by omega⟩
            ∃ k ≤ m,
              (∀ j < k,
                (s₀.run (InsState.extendSwaps s₀.two_le ω_m) j).compFinishesRound = false) ∧
              4 * κ ≤ badInvCount (s₀.run (InsState.extendSwaps s₀.two_le ω_m) k)) := by
      refine swapProb_mono fun ω hlt ↦ ?_
      let ω' := InsState.extendSwaps s₀.two_le ω
      let t_e := s₀.nextRoundEnd ω' 0
      let ω_m : Fin m → Fin (n - 1) := fun j ↦ ω ⟨j.val, by omega⟩
      let ω_m' := InsState.extendSwaps s₀.two_le ω_m
      have hround : s₀.IsRound ω' 0 t_e :=
        InsState.isRound_nextRoundEnd s₀ ω' (by rwa [InsState.run_zero])
      rcases (InsState.isRound_iff s₀ ω' 0 t_e).mp hround with ⟨hte_pos, _, hnf, _⟩
      have hte_le_m : t_e ≤ m := Nat.le_floor (le_of_lt hlt)
      have h6 := inversions_start_le_two_mul_steps_add_bad hround
      rw [InsState.run_zero, Nat.sub_zero] at h6
      have hbad : 4 * κ ≤ badInvCount (s₀.run ω' (t_e - 1)) := by
        have h6r : (s₀.invCount : ℝ) ≤
            2 * ((t_e - 1 : ℕ) : ℝ) + (badInvCount (s₀.run ω' (t_e - 1)) : ℝ) + 1 := by
          exact_mod_cast h6
        have hsub_te : ((t_e - 1 : ℕ) : ℝ) = (t_e : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ t_e)]; simp
        rw [hsub_te] at h6r
        have hbad_r : (4 * κ : ℝ) ≤ (badInvCount (s₀.run ω' (t_e - 1)) : ℝ) := by linarith
        exact_mod_cast hbad_r
      have hrun_eq : ∀ j ≤ t_e - 1, s₀.run ω_m' j = s₀.run ω' j := fun j hj ↦
        InsState.run_congr s₀ j fun i hi ↦ by
          dsimp only [ω_m', ω']
          rw [InsState.extendSwaps_of_lt _ _ (show i < m by omega),
            InsState.extendSwaps_of_lt _ _ (show i < n * n by omega)]
      refine ⟨t_e - 1, by omega, fun j hj ↦ ?_, ?_⟩
      · rw [hrun_eq j (le_of_lt hj)]
        exact hnf j (Nat.zero_le j) (by omega)
      · rwa [hrun_eq (t_e - 1) le_rfl]
    -- Restrict from `n * n` to `m`, apply `badInvCount_round_tail_prob` and Theorem 3.
    have hrest := swapProb_restrict s₀.two_le hm_le_sq
      (fun ω_m ↦ ∃ k ≤ m,
        (∀ j < k,
          (s₀.run (InsState.extendSwaps s₀.two_le ω_m) j).compFinishesRound = false) ∧
        4 * κ ≤ badInvCount (s₀.run (InsState.extendSwaps s₀.two_le ω_m) k))
    have htail := badInvCount_round_tail_prob hstart m κ
    have hbb_mono : ballsBinsProb m (n - 1) (by omega)
        (fun η ↦ κ ≤ ∑ i : Fin (n - 1), (binCount η i) ^ 2) ≤
        ballsBinsProb m (n - 1) (by omega)
          (fun η ↦ 3 * c ^ 2 * ((n - 1 : ℕ) : ℝ) ≤
            ∑ i : Fin (n - 1), ((binCount η i : ℕ) : ℝ) ^ 2) := by
      refine ballsBinsProb_mono fun η hη ↦ ?_
      have hceil : 3 * c ^ 2 * ((n - 1 : ℕ) : ℝ) ≤ (κ : ℝ) := Nat.le_ceil _
      have hcast : (κ : ℝ) ≤ ∑ i : Fin (n - 1), ((binCount η i : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast hη
      exact hceil.trans hcast
    have hbb_n := hbb n m s₀.two_le hnN1 hm_le_real
    have habs_n := habs n hnN2
    calc swapProb n (n * n) s₀.two_le
          (fun ω ↦ (s₀.nextRoundEnd (InsState.extendSwaps s₀.two_le ω) 0 : ℝ) < c * (n : ℝ))
      _ ≤ swapProb n m s₀.two_le
            (fun ω_m ↦ ∃ k ≤ m,
              (∀ j < k,
                (s₀.run (InsState.extendSwaps s₀.two_le ω_m) j).compFinishesRound = false) ∧
              4 * κ ≤ badInvCount (s₀.run (InsState.extendSwaps s₀.two_le ω_m) k)) :=
          hrest ▸ hmono
      _ ≤ 2 * ballsBinsProb m (n - 1) (by omega)
            (fun η ↦ κ ≤ ∑ i : Fin (n - 1), (binCount η i) ^ 2) := htail
      _ ≤ 2 * ballsBinsProb m (n - 1) (by omega)
            (fun η ↦ 3 * c ^ 2 * ((n - 1 : ℕ) : ℝ) ≤
              ∑ i : Fin (n - 1), ((binCount η i : ℕ) : ℝ) ^ 2) := by linarith
      _ ≤ 2 * Real.exp (-c₀ * ((n - 1 : ℕ) : ℝ) ^ (1 / 6 : ℝ)) := by linarith
      _ ≤ Real.exp (-(c₀ / 2) * (n : ℝ) ^ (1 / 6 : ℝ)) := habs_n

/-- Markov-shifted version of **Lemma 5** (`lem:many-invs`) at any fixed time `t_s` inside a
horizon `T ≥ t_s + n^2`: the probability that `t_s` starts a round with at least
`(12 c^2 + 2 c) n` inversions yet finishes in fewer than `c n` steps is at most
`exp(-c₁ n^{1/6})`. -/
theorem round_steps_ge_of_many_inversions_at {c : ℝ} (hc : 0 < c) :
    ∃ (c₁ : ℝ), 0 < c₁ ∧ ∃ (N₀ : ℕ), 2 ≤ N₀ ∧ ∀ (n T t_s : ℕ), N₀ ≤ n → t_s + n * n ≤ T →
      ∀ (s₀ : InsState n),
        swapProb n T s₀.two_le
          (fun ω ↦
            let ω' := InsState.extendSwaps s₀.two_le ω
            (s₀.run ω' t_s).atRoundStart ∧
            (12 * c ^ 2 + 2 * c) * (n : ℝ) ≤ ((s₀.run ω' t_s).invCount : ℝ) ∧
            ((s₀.nextRoundEnd ω' t_s - t_s : ℕ) : ℝ) < c * (n : ℝ)) ≤
          Real.exp (-c₁ * (n : ℝ) ^ (1 / 6 : ℝ)) := by
  obtain ⟨c₁, hc₁, N₀, hN₀, hL5⟩ := round_steps_ge_of_many_inversions hc
  refine ⟨c₁, hc₁, N₀, hN₀, fun n T t_s hn hle s₀ ↦ ?_⟩
  let P : (Fin (t_s + n * n) → Fin (n - 1)) → Prop := fun ω ↦
    let ω' := InsState.extendSwaps s₀.two_le ω
    (s₀.run ω' t_s).atRoundStart ∧
    (12 * c ^ 2 + 2 * c) * (n : ℝ) ≤ ((s₀.run ω' t_s).invCount : ℝ) ∧
    ((s₀.nextRoundEnd ω' t_s - t_s : ℕ) : ℝ) < c * (n : ℝ)
  have hrest_eq : swapProb n T s₀.two_le
      (fun ω ↦
        let ω' := InsState.extendSwaps s₀.two_le ω
        (s₀.run ω' t_s).atRoundStart ∧
        (12 * c ^ 2 + 2 * c) * (n : ℝ) ≤ ((s₀.run ω' t_s).invCount : ℝ) ∧
        ((s₀.nextRoundEnd ω' t_s - t_s : ℕ) : ℝ) < c * (n : ℝ)) =
      swapProb n (t_s + n * n) s₀.two_le P := by
    rw [← swapProb_restrict s₀.two_le hle P]
    congr 1; funext ω
    let ω₁ := InsState.extendSwaps s₀.two_le ω
    let ω₂ := InsState.extendSwaps s₀.two_le (fun k : Fin (t_s + n * n) ↦ ω ⟨k.val, by omega⟩)
    have hrun_ts : s₀.run ω₁ t_s = s₀.run ω₂ t_s :=
      InsState.run_congr s₀ t_s fun k hk ↦ by
        dsimp only [ω₁, ω₂]
        rw [InsState.extendSwaps_of_lt _ _ (show k < T by omega),
          InsState.extendSwaps_of_lt _ _ (show k < t_s + n * n by omega)]
    have hnext_eq : s₀.nextRoundEnd ω₁ t_s = s₀.nextRoundEnd ω₂ t_s := by
      have hsp1 := InsState.nextRoundEnd_spec s₀ ω₁ t_s
      have hsp2 := InsState.nextRoundEnd_spec s₀ ω₂ t_s
      have hagree : ∀ j ≤ t_s + n * n, s₀.run ω₁ j = s₀.run ω₂ j := fun j hj ↦
        InsState.run_congr s₀ j fun k hk ↦ by
          dsimp only [ω₁, ω₂]
          rw [InsState.extendSwaps_of_lt _ _ (show k < T by omega),
            InsState.extendSwaps_of_lt _ _ (show k < t_s + n * n by omega)]
      have hbd1 : s₀.nextRoundEnd ω₁ t_s ≤ t_s + n * n := by
        have := hsp1.2.1
        have htri : n * (n - 1) / 2 ≤ n * n :=
          le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left n (Nat.sub_le n 1))
        omega
      have hbd2 : s₀.nextRoundEnd ω₂ t_s ≤ t_s + n * n := by
        have := hsp2.2.1
        have htri : n * (n - 1) / 2 ≤ n * n :=
          le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left n (Nat.sub_le n 1))
        omega
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := hsp2.2.2.1 (s₀.nextRoundEnd ω₁ t_s - 1) (by omega) (by omega)
        rw [← hagree _ (by omega), hsp1.2.2.2.1] at h1
        exact Bool.noConfusion h1
      · have h1 := hsp1.2.2.1 (s₀.nextRoundEnd ω₂ t_s - 1) (by omega) (by omega)
        rw [hagree _ (by omega), hsp2.2.2.2.1] at h1
        exact Bool.noConfusion h1
    dsimp only [P]
    rw [hrun_ts, hnext_eq]
  rw [hrest_eq]
  refine swapProb_le_of_prefix_cond s₀.two_le P fun ω₁ ↦ ?_
  let s₁ : InsState n := s₀.runFin ω₁ t_s
  by_cases hcond : s₁.atRoundStart ∧ (12 * c ^ 2 + 2 * c) * (n : ℝ) ≤ (s₁.invCount : ℝ)
  · have hrew : (fun ω₂ : Fin (n * n) → Fin (n - 1) ↦
        P fun k ↦ if hk : k.val < t_s then ω₁ ⟨k.val, hk⟩ else ω₂ ⟨k.val - t_s, by omega⟩) =
        (fun ω₂ : Fin (n * n) → Fin (n - 1) ↦
          (s₁.nextRoundEnd (InsState.extendSwaps s₁.two_le ω₂) 0 : ℝ) < c * (n : ℝ)) := by
      funext ω₂
      let ω_full : Fin (t_s + n * n) → Fin (n - 1) := fun k ↦
        if hk : k.val < t_s then ω₁ ⟨k.val, hk⟩ else ω₂ ⟨k.val - t_s, by omega⟩
      have hrun_ts : s₀.run (InsState.extendSwaps s₀.two_le ω_full) t_s = s₁ := by
        dsimp only [s₁]; rw [InsState.runFin_eq]
        refine InsState.run_congr s₀ t_s fun k hk ↦ ?_
        rw [InsState.extendSwaps_of_lt _ _ (show k < t_s + n * n by omega),
          InsState.extendSwaps_of_lt _ _ hk]
        simp [ω_full, hk]
      have hshift := nextRoundEnd_shift s₀ (InsState.extendSwaps s₀.two_le ω_full) t_s
      have htail_eq :
          s₁.nextRoundEnd (fun k ↦ InsState.extendSwaps s₀.two_le ω_full (t_s + k)) 0 =
            s₁.nextRoundEnd (InsState.extendSwaps s₁.two_le ω₂) 0 := by
        have hsp1 := InsState.nextRoundEnd_spec s₁
          (fun k ↦ InsState.extendSwaps s₀.two_le ω_full (t_s + k)) 0
        have hsp2 := InsState.nextRoundEnd_spec s₁ (InsState.extendSwaps s₁.two_le ω₂) 0
        have hagree : ∀ j ≤ n * n,
            s₁.run (fun k ↦ InsState.extendSwaps s₀.two_le ω_full (t_s + k)) j =
              s₁.run (InsState.extendSwaps s₁.two_le ω₂) j := fun j hj ↦
          InsState.run_congr s₁ j fun k hk ↦ by
            rw [InsState.extendSwaps_of_lt _ _ (show t_s + k < t_s + n * n by omega),
              InsState.extendSwaps_of_lt _ _ (show k < n * n by omega)]
            have hnot : ¬ (t_s + k < t_s) := by omega
            simp only [ω_full, hnot, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp; omega
        have htri : n * (n - 1) / 2 ≤ n * n :=
          le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left n (Nat.sub_le n 1))
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 := hsp2.2.2.1
            (s₁.nextRoundEnd (fun k ↦ InsState.extendSwaps s₀.two_le ω_full (t_s + k)) 0 - 1)
            (Nat.zero_le _) (by omega)
          rw [← hagree _ (by have := hsp1.2.1; omega), hsp1.2.2.2.1] at h1
          exact Bool.noConfusion h1
        · have h1 := hsp1.2.2.1
            (s₁.nextRoundEnd (InsState.extendSwaps s₁.two_le ω₂) 0 - 1)
            (Nat.zero_le _) (by omega)
          rw [hagree _ (by have := hsp2.2.1; omega), hsp2.2.2.2.1] at h1
          exact Bool.noConfusion h1
      dsimp only [P]
      rw [hshift, Nat.add_sub_cancel_left, hrun_ts, htail_eq]
      exact propext ⟨fun h ↦ h.2.2, fun h ↦ ⟨hcond.1, hcond.2, h⟩⟩
    rw [hrew]
    exact hL5 n hn s₁ hcond.1 hcond.2
  · have hfalse : swapProb n (n * n) s₀.two_le (fun ω₂ ↦
        P fun k ↦ if hk : k.val < t_s then ω₁ ⟨k.val, hk⟩ else ω₂ ⟨k.val - t_s, by omega⟩) ≤
        swapProb n (n * n) s₀.two_le (fun _ ↦ False) := by
      refine swapProb_mono fun ω₂ hP ↦ ?_
      let ω_full : Fin (t_s + n * n) → Fin (n - 1) := fun k ↦
        if hk : k.val < t_s then ω₁ ⟨k.val, hk⟩ else ω₂ ⟨k.val - t_s, by omega⟩
      have hrun_ts : s₀.run (InsState.extendSwaps s₀.two_le ω_full) t_s = s₁ := by
        dsimp only [s₁]; rw [InsState.runFin_eq]
        refine InsState.run_congr s₀ t_s fun k hk ↦ ?_
        rw [InsState.extendSwaps_of_lt _ _ (show k < t_s + n * n by omega),
          InsState.extendSwaps_of_lt _ _ hk]
        simp [ω_full, hk]
      dsimp only [P] at hP
      rw [hrun_ts] at hP
      exact hcond ⟨hP.1, hP.2.1⟩
    have hzero : swapProb n (n * n) s₀.two_le (fun _ ↦ False) = 0 := by
      rw [swapProb_eq_card_div]; simp
    rw [hzero] at hfalse
    exact hfalse.trans (le_of_lt (Real.exp_pos _))

/-! ### Deterministic Epoch Reduction and Theorem 1 (`thm:ins-sort`) -/

/-- Single-round inversion drop under the good-grid and Lemma 5 conditions:
if a round `[a, b]` has length `b - a ≥ 40000 * n` and satisfies the `(1 / 40000)` good-swap lower
bound, then `I_b ≤ I_a - (1 / 40000) * (b - a)`. -/
theorem round_invCount_drop_of_long_and_good {n a b : ℕ} {s₀ : InsState n} {ω : ℕ → Fin (n - 1)}
    (hround : s₀.IsRound ω a b)
    (hlen : 40000 * n ≤ b - a)
    (hgood : (1 / 40000 : ℝ) * ((b - a : ℕ) : ℝ) ≤ ((s₀.goodSwapCount ω a b : ℕ) : ℝ)) :
    ((s₀.run ω b).invCount : ℝ) ≤
      ((s₀.run ω a).invCount : ℝ) - (1 / 40000 : ℝ) * ((b - a : ℕ) : ℝ) := by
  have hab : a ≤ b := le_of_lt ((InsState.isRound_iff s₀ ω a b).mp hround).1
  have htel := InsState.invCount_telescope_int s₀ ω hab
  have htel_r : ((s₀.run ω b).invCount : ℝ) = ((s₀.run ω a).invCount : ℝ)
      - ((s₀.fixedInvCount ω a b : ℕ) : ℝ) + ((b - a : ℕ) : ℝ)
      - 2 * ((s₀.goodSwapCount ω a b : ℕ) : ℝ) := by
    exact_mod_cast htel
  have hF := InsState.round_steps_le_fixed_add hround
  have hFr : ((b - a : ℕ) : ℝ) ≤ ((s₀.fixedInvCount ω a b : ℕ) : ℝ) + (n : ℝ) := by
    have h1 : b - a ≤ s₀.fixedInvCount ω a b + n := by omega
    exact_mod_cast h1
  have hlen_r : 40000 * (n : ℝ) ≤ ((b - a : ℕ) : ℝ) := by exact_mod_cast hlen
  linarith

/-- Deterministic core of Theorem 1: on any trajectory whose `[t', t' + W']` grid epochs all have
`> n / 400000` good swaps and every high-inversion round starting in `[t', t)` lasts at least
`40000 * n` steps (with `t = t' + 40001 * n^2`), the final inversion count satisfies
`I_t < (12 * 40000^2 + 2 * 40000 + 2) * n`. -/
private lemma invCount_lt_of_good_epoch {n t' t : ℕ} (hn64 : 64 ≤ n)
    (ht_eq : t = t' + 40001 * n * n) (s₀ : InsState n) (ω : ℕ → Fin (n - 1))
    (hgrid : ∀ g ∈ Finset.range ((40001 * n * n + n) / (n / 32)),
      (n : ℝ) / 400000 <
        ((s₀.goodSwapCount ω (t' + g * (n / 32)) (t' + (g + 1) * (n / 32)) : ℕ) : ℝ))
    (hlong : ∀ s ∈ Finset.Ico t' t,
      (s₀.run ω s).atRoundStart →
      (12 * (40000 : ℝ) ^ 2 + 2 * 40000) * (n : ℝ) ≤ ((s₀.run ω s).invCount : ℝ) →
      (40000 : ℝ) * (n : ℝ) ≤ ((s₀.nextRoundEnd ω s - s : ℕ) : ℝ)) :
    ((s₀.run ω t).invCount : ℝ) <
      (12 * (40000 : ℝ) ^ 2 + 2 * 40000 + 2) * (n : ℝ) := by
  let L : ℕ := n / 32
  let W' : ℕ := 40001 * n * n + n
  let Kgrid : ℕ := W' / L
  let C_K : ℝ := 12 * (40000 : ℝ) ^ 2 + 2 * 40000
  have hLpos : 0 < L := by omega
  have hKgrid_ge : 40001 * n * n ≤ Kgrid * L := by
    have h1 := Nat.div_add_mod W' L
    have h2 := Nat.mod_lt W' hLpos
    have hmul : Kgrid * L = L * Kgrid := mul_comm _ _
    have hLn : L ≤ n := by omega
    dsimp only [Kgrid, W'] at h1 h2 hmul ⊢
    omega
  have h40 : 40001 * n * n = 40001 * (n * n) := by ring
  have hlen_decomp : t' + n * (n - 1) ≤ t := by
    have h1 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    omega
  obtain ⟨t₀, m, ht'_le, _, hstart0, htm_le, htm_lt, _, hspan⟩ :=
    InsState.exists_epoch_round_decomposition s₀ ω hlen_decomp
  let tb : ℕ → ℕ := s₀.roundBoundary ω t₀
  have htb_mono : StrictMono tb := InsState.roundBoundary_strictMono s₀ ω t₀
  have htb0 : tb 0 = t₀ := InsState.roundBoundary_zero s₀ ω t₀
  have htm_le' : tb m ≤ t := htm_le
  have htb_ge : ∀ j, t₀ ≤ tb j := fun j ↦ by
    cases j with
    | zero => rw [htb0]
    | succ k => rw [← htb0]; exact le_of_lt (htb_mono (Nat.zero_lt_succ k))
  have htb_le : ∀ j ≤ m, tb j ≤ t := fun j hj ↦
    (htb_mono.monotone hj).trans htm_le'
  -- Helper: any round `[tb j, tb (j + 1)]` with `j < m` and `C_K * n ≤ I_{tb j}` drops by
  -- at least `(1 / 40000) * (tb (j + 1) - tb j)`.
  have hstep_drop : ∀ j < m, C_K * (n : ℝ) ≤ ((s₀.run ω (tb j)).invCount : ℝ) →
      ((s₀.run ω (tb (j + 1))).invCount : ℝ) ≤
        ((s₀.run ω (tb j)).invCount : ℝ) - (1 / 40000 : ℝ) * ((tb (j + 1) - tb j : ℕ) : ℝ) := by
    intro j hj hbig
    have hround : s₀.IsRound ω (tb j) (tb (j + 1)) :=
      InsState.roundBoundary_isRound s₀ ω hstart0 j
    have hmem : tb j ∈ Finset.Ico t' t := by
      rw [Finset.mem_Ico]
      have hlt_m : tb j < tb m := htb_mono hj
      have hge0 : t₀ ≤ tb j := htb_ge j
      omega
    have hstart_j : (s₀.run ω (tb j)).atRoundStart :=
      InsState.roundBoundary_atRoundStart s₀ ω hstart0 j
    have hlong_j := hlong (tb j) hmem hstart_j hbig
    have hlen_nat : 40000 * n ≤ tb (j + 1) - tb j := by
      have hsucc : tb (j + 1) = s₀.nextRoundEnd ω (tb j) :=
        InsState.roundBoundary_succ s₀ ω t₀ j
      rw [hsucc]
      exact_mod_cast hlong_j
    -- Apply `goodSwapCount_ge_of_grid` on shifted trajectory starting at `t'`.
    have hgood_j : (1 / 40000 : ℝ) * ((tb (j + 1) - tb j : ℕ) : ℝ) ≤
        ((s₀.goodSwapCount ω (tb j) (tb (j + 1)) : ℕ) : ℝ) := by
      let a := tb j - t'
      let b := tb (j + 1) - t'
      have ha_eq : t' + a = tb j := by have := htb_ge j; omega
      have hb_eq : t' + b = tb (j + 1) := by have := htb_ge (j + 1); omega
      have hba_eq : b - a = tb (j + 1) - tb j := by omega
      have hab : a + 3 * L ≤ b := by omega
      have hbK : b ≤ Kgrid * L := by
        have hle_t : tb (j + 1) ≤ t := htb_le (j + 1) (by omega)
        omega
      have hgrid_shift : ∀ g ∈ Finset.range Kgrid,
          (n : ℝ) / 400000 <
            (((s₀.run ω t').goodSwapCount (fun k ↦ ω (t' + k))
              (g * L) ((g + 1) * L) : ℕ) : ℝ) := fun g hg ↦ by
        rw [← goodSwapCount_shift s₀ ω t' (g * L) ((g + 1) * L)]
        exact hgrid g hg
      have hge := goodSwapCount_ge_of_grid hn64 rfl (s₀.run ω t') (fun k ↦ ω (t' + k))
        hgrid_shift hab hbK
      rw [← goodSwapCount_shift s₀ ω t' a b, ha_eq, hb_eq, hba_eq] at hge
      exact hge
    exact round_invCount_drop_of_long_and_good hround hlen_nat hgood_j
  -- Part 1: There exists `k ≤ m` with `I_{tb k} < C_K * n`.
  have hex_low : ∃ k ≤ m, ((s₀.run ω (tb k)).invCount : ℝ) < C_K * (n : ℝ) := by
    by_contra hall
    push Not at hall
    have htele : ∀ j ≤ m,
        ((s₀.run ω (tb j)).invCount : ℝ) ≤
          ((s₀.run ω t₀).invCount : ℝ) - (1 / 40000 : ℝ) * ((tb j - t₀ : ℕ) : ℝ) := by
      intro j hj
      induction j with
      | zero => rw [htb0]; simp
      | succ k ih =>
        have ih' := ih (by omega)
        have hdrop := hstep_drop k (by omega) (hall k (by omega))
        have hmono_k : t₀ ≤ tb k := htb_ge k
        have hlt_k : tb k < tb (k + 1) := htb_mono (Nat.lt_succ_self k)
        have hadd_sub : ((tb (k + 1) - t₀ : ℕ) : ℝ) =
            ((tb k - t₀ : ℕ) : ℝ) + ((tb (k + 1) - tb k : ℕ) : ℝ) := by
          have : tb (k + 1) - t₀ = (tb k - t₀) + (tb (k + 1) - tb k) := by omega
          exact_mod_cast this
        linarith
    have hm_bound := htele m le_rfl
    have hspan_ge : 40000 * (n * n) ≤ tb m - t₀ := by
      have htri : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      have hsub_t : t - t' = 40001 * (n * n) := by omega
      have hspan' : (t - t') - n * (n - 1) ≤ tb m - t₀ := hspan
      omega
    have hspan_r : 40000 * ((n : ℝ) ^ 2) ≤ ((tb m - t₀ : ℕ) : ℝ) := by
      have hcast : ((40000 * (n * n) : ℕ) : ℝ) ≤ ((tb m - t₀ : ℕ) : ℝ) := by
        exact_mod_cast hspan_ge
      push_cast at hcast
      linarith
    have hinv0_lt : ((s₀.run ω t₀).invCount : ℝ) < (n : ℝ) ^ 2 := by
      have hlt : (s₀.run ω t₀).invCount < n * n := by
        rw [InsState.invCount_eq_kendallTau]
        exact kendallTau_lt_sq (by omega) (s₀.run ω t₀).l (s₀.run ω t₀).l'
      have hcast : ((s₀.run ω t₀).invCount : ℝ) < ((n * n : ℕ) : ℝ) := by exact_mod_cast hlt
      push_cast at hcast
      linarith
    have hnn : (0 : ℝ) ≤ ((s₀.run ω (tb m)).invCount : ℝ) := Nat.cast_nonneg _
    linarith
  -- Part 2: Once `I_{tb k} < C_K * n`, induction shows `I_{tb ℓ} < (C_K + 1) * n` for all
  -- `k ≤ ℓ ≤ m`.
  obtain ⟨k, hkm, hk_low⟩ := hex_low
  have hstay : ∀ d : ℕ, k + d ≤ m →
      ((s₀.run ω (tb (k + d))).invCount : ℝ) < (C_K + 1) * (n : ℝ) := by
    intro d
    induction d with
    | zero =>
      intro _
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      simp only [Nat.add_zero]
      linarith
    | succ d ih =>
      intro hkd
      have ih' := ih (by omega)
      have hkd_lt : k + d < m := by omega
      have hadd_eq : k + (d + 1) = (k + d) + 1 := by omega
      rw [hadd_eq]
      by_cases hlow : ((s₀.run ω (tb (k + d))).invCount : ℝ) < C_K * (n : ℝ)
      · have hround : s₀.IsRound ω (tb (k + d)) (tb ((k + d) + 1)) :=
          InsState.roundBoundary_isRound s₀ ω hstart0 (k + d)
        have hinc := InsState.inversions_le_add_pred_within_round hround
          (le_of_lt ((InsState.isRound_iff s₀ ω _ _).mp hround).1) le_rfl
        have hinc_r : ((s₀.run ω (tb ((k + d) + 1))).invCount : ℝ) ≤
            ((s₀.run ω (tb (k + d))).invCount : ℝ) + (n : ℝ) := by
          have : (s₀.run ω (tb ((k + d) + 1))).invCount ≤
              (s₀.run ω (tb (k + d))).invCount + n := by omega
          exact_mod_cast this
        linarith
      · push Not at hlow
        have hdrop := hstep_drop (k + d) hkd_lt hlow
        have hlen_nn : (0 : ℝ) ≤ ((tb ((k + d) + 1) - tb (k + d) : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
  have hm_stay : ((s₀.run ω (tb m)).invCount : ℝ) < (C_K + 1) * (n : ℝ) := by
    have h := hstay (m - k) (by omega)
    have heq : k + (m - k) = m := by omega
    rwa [heq] at h
  -- Final partial round `[tb m, t] ⊆ [tb m, tb (m + 1)]`: Lemma 3(3) adds at most `n - 1 < n`.
  have hlast_round : s₀.IsRound ω (tb m) (tb (m + 1)) :=
    InsState.roundBoundary_isRound s₀ ω hstart0 m
  have htail := InsState.inversions_le_add_pred_within_round hlast_round htm_le (le_of_lt htm_lt)
  have htail_r : ((s₀.run ω t).invCount : ℝ) ≤ ((s₀.run ω (tb m)).invCount : ℝ) + (n : ℝ) := by
    have : (s₀.run ω t).invCount ≤ (s₀.run ω (tb m)).invCount + n := by omega
    exact_mod_cast this
  dsimp only [C_K] at hm_stay
  linarith

/-- **Theorem 1 (`thm:ins-sort`)**:
There exist constants `0 < ε < 1` (`ε = 1 / 40000`), `C > 0`, `c₁ > 0`, and `N₀ ≥ 2` such that,
when running the repeated insertion-sort algorithm from any initial state `s₀ : InsState n` with
`n ≥ N₀`, for every step `t > (1 + 1 / ε) n^2`, the Kendall tau distance `I_t` between the
maintained list `l_t` and the underlying total order `l'_t` exceeds `C * n` with probability at
most `exp(-c₁ n^{1/6})`. -/
theorem repeated_insertion_sort_optimal_kendall_tau :
    ∃ (ε : ℝ), 0 < ε ∧ ε < 1 ∧
      ∃ (C c₁ : ℝ), 0 < C ∧ 0 < c₁ ∧ ∃ (N₀ : ℕ), 2 ≤ N₀ ∧
        ∀ (n : ℕ), N₀ ≤ n → ∀ (s₀ : InsState n) (t : ℕ),
          (1 + 1 / ε) * (n : ℝ) ^ 2 < (t : ℝ) →
          swapProb n t s₀.two_le
            (fun ω ↦ C * (n : ℝ) < ((s₀.runFin ω t).invCount : ℝ)) ≤
            Real.exp (-c₁ * (n : ℝ) ^ (1 / 6 : ℝ)) := by
  let ε : ℝ := 1 / 40000
  let c : ℝ := 40000
  let C_K : ℝ := 12 * c ^ 2 + 2 * c
  let C : ℝ := C_K + 2
  obtain ⟨c₅, hc₅, N₅, hN₅, hL5⟩ := round_steps_ge_of_many_inversions_at (c := c) (by norm_num)
  let c_min : ℝ := min c₅ (1 / 4000000000)
  have hc_min : 0 < c_min := lt_min hc₅ (by norm_num)
  let A : ℝ := 64 * 40002 * Real.exp 1 + 40001
  obtain ⟨N_abs, hN_abs, habs⟩ := poly_mul_exp_sixth_le_exp (A := A) (c₁ := c_min) hc_min 2
  refine ⟨ε, by norm_num, by norm_num, C, c_min / 2, by positivity, by positivity,
    max (max N₅ N_abs) 64, by omega, ?_⟩
  intro n hn s₀ t ht
  have hn64 : 64 ≤ n := le_trans (le_max_right _ _) hn
  have hnN5 : N₅ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnNabs : N_abs ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have h1eps : 1 + 1 / ε = (40001 : ℝ) := by norm_num [ε]
  rw [h1eps] at ht
  let W : ℕ := 40001 * n * n
  let W' : ℕ := W + n
  let L : ℕ := n / 32
  let Kgrid : ℕ := W' / L
  have hW_lt_t : W < t := by
    have hW_real : (W : ℝ) < (t : ℝ) := by
      dsimp only [W]; push_cast; linarith
    exact_mod_cast hW_real
  let t' : ℕ := t - W
  have ht_eq : t = t' + W := by omega
  let T : ℕ := t + n * n
  have ht_le_T : t ≤ T := by omega
  have hW'_le_T : t' + W' ≤ T := by
    have hnn : n ≤ n * n := Nat.le_mul_self n
    omega
  -- Step 1: lift event from horizon `t` to `T = t + n * n` via `swapProb_restrict`.
  have hlift : swapProb n t s₀.two_le
      (fun ω ↦ C * (n : ℝ) < ((s₀.runFin ω t).invCount : ℝ)) =
      swapProb n T s₀.two_le
        (fun ω ↦ C * (n : ℝ) < ((s₀.run (InsState.extendSwaps s₀.two_le ω) t).invCount : ℝ)) := by
    rw [← swapProb_restrict s₀.two_le ht_le_T
      (fun ω ↦ C * (n : ℝ) < ((s₀.runFin ω t).invCount : ℝ))]
    congr 1; funext ω
    have hrun_eq : s₀.runFin (fun k : Fin t ↦ ω ⟨k.val, by omega⟩) t =
        s₀.run (InsState.extendSwaps s₀.two_le ω) t := by
      rw [InsState.runFin_eq]
      refine InsState.run_congr s₀ t fun k hk ↦ ?_
      rw [InsState.extendSwaps_of_lt _ _ hk,
        InsState.extendSwaps_of_lt _ _ (show k < T by omega)]
    rw [hrun_eq]
  rw [hlift]
  -- Step 2: union bound by `BadGrid ∨ BadRounds` using `invCount_lt_of_good_epoch`.
  let BadGrid : (Fin T → Fin (n - 1)) → Prop := fun ω ↦
    ∃ g ∈ Finset.range Kgrid,
      ((s₀.goodSwapCount (InsState.extendSwaps s₀.two_le ω)
        (t' + g * L) (t' + (g + 1) * L) : ℕ) : ℝ) ≤ (n : ℝ) / 400000
  let BadRounds : (Fin T → Fin (n - 1)) → Prop := fun ω ↦
    ∃ s ∈ Finset.Ico t' t,
      let ω' := InsState.extendSwaps s₀.two_le ω
      (s₀.run ω' s).atRoundStart ∧
      C_K * (n : ℝ) ≤ ((s₀.run ω' s).invCount : ℝ) ∧
      ((s₀.nextRoundEnd ω' s - s : ℕ) : ℝ) < c * (n : ℝ)
  have hsub : swapProb n T s₀.two_le
      (fun ω ↦ C * (n : ℝ) < ((s₀.run (InsState.extendSwaps s₀.two_le ω) t).invCount : ℝ)) ≤
      swapProb n T s₀.two_le BadGrid + swapProb n T s₀.two_le BadRounds := by
    refine le_trans (swapProb_mono fun ω hbad ↦ ?_) (swapProb_or_le BadGrid BadRounds)
    by_contra hnor
    push Not at hnor
    rcases hnor with ⟨hG, hR⟩
    have hG' : ∀ g ∈ Finset.range ((40001 * n * n + n) / (n / 32)),
        (n : ℝ) / 400000 <
          ((s₀.goodSwapCount (InsState.extendSwaps s₀.two_le ω)
            (t' + g * (n / 32)) (t' + (g + 1) * (n / 32)) : ℕ) : ℝ) := fun g hg ↦ by
      by_contra hle; push Not at hle; exact hG ⟨g, hg, hle⟩
    have hR' : ∀ s ∈ Finset.Ico t' t,
        (s₀.run (InsState.extendSwaps s₀.two_le ω) s).atRoundStart →
        (12 * (40000 : ℝ) ^ 2 + 2 * 40000) * (n : ℝ) ≤
          ((s₀.run (InsState.extendSwaps s₀.two_le ω) s).invCount : ℝ) →
        (40000 : ℝ) * (n : ℝ) ≤
          ((s₀.nextRoundEnd (InsState.extendSwaps s₀.two_le ω) s - s : ℕ) : ℝ) :=
      fun s hs hst hinv ↦ by
        by_contra hlt; push Not at hlt; exact hR ⟨s, hs, hst, hinv, hlt⟩
    have hlt := invCount_lt_of_good_epoch hn64 ht_eq s₀ (InsState.extendSwaps s₀.two_le ω) hG' hR'
    exact not_lt_of_gt hbad hlt
  -- Step 3: bound `Pr[BadGrid]` via prefix conditioning at `t'` + `good_swaps_grid_whp`.
  have hGrid_le : swapProb n T s₀.two_le BadGrid ≤
      64 * 40002 * Real.exp 1 * (n : ℝ) ^ 2 * Real.exp (-c_min * (n : ℝ) ^ (1 / 6 : ℝ)) := by
    let Qgrid : (Fin (t' + W') → Fin (n - 1)) → Prop := fun ω ↦
      ∃ g ∈ Finset.range Kgrid,
        ((s₀.goodSwapCount (InsState.extendSwaps s₀.two_le ω)
          (t' + g * L) (t' + (g + 1) * L) : ℕ) : ℝ) ≤ (n : ℝ) / 400000
    have hQeq : swapProb n T s₀.two_le BadGrid = swapProb n (t' + W') s₀.two_le Qgrid := by
      rw [← swapProb_restrict s₀.two_le hW'_le_T Qgrid]
      congr 1; funext ω
      dsimp only [BadGrid, Qgrid]
      refine propext (exists_congr fun g ↦ and_congr_right fun hg ↦ ?_)
      have hg_lt : g < Kgrid := Finset.mem_range.mp hg
      have hgl_le : (g + 1) * L ≤ W' :=
        le_trans (Nat.mul_le_mul_right L (by omega : g + 1 ≤ Kgrid)) (Nat.div_mul_le_self W' L)
      have hcnt_eq :
          s₀.goodSwapCount (InsState.extendSwaps s₀.two_le ω) (t' + g * L) (t' + (g + 1) * L) =
          s₀.goodSwapCount (InsState.extendSwaps s₀.two_le
            (fun k : Fin (t' + W') ↦ ω ⟨k.val, by omega⟩)) (t' + g * L) (t' + (g + 1) * L) := by
        rw [InsState.goodSwapCount_eq_card, InsState.goodSwapCount_eq_card]
        congr 1; refine Finset.filter_congr fun x hx ↦ ?_
        have hx' := Finset.mem_Ico.mp hx
        have hrun : s₀.run (InsState.extendSwaps s₀.two_le ω) x =
            s₀.run (InsState.extendSwaps s₀.two_le
              (fun k : Fin (t' + W') ↦ ω ⟨k.val, by omega⟩)) x :=
          InsState.run_congr s₀ x fun k hk ↦ by
            rw [InsState.extendSwaps_of_lt _ _ (show k < T by omega),
              InsState.extendSwaps_of_lt _ _ (show k < t' + W' by omega)]
        rw [hrun, InsState.extendSwaps_of_lt _ _ (show x < T by omega),
          InsState.extendSwaps_of_lt _ _ (show x < t' + W' by omega)]
      rw [hcnt_eq]
    rw [hQeq]
    have hraw : swapProb n (t' + W') s₀.two_le Qgrid ≤
        (Kgrid : ℝ) * (Real.exp 1 * Real.sqrt L * Real.exp (-((n : ℝ) / 4000000000))) := by
      refine swapProb_le_of_prefix_cond s₀.two_le Qgrid fun ω₁ ↦ ?_
      let s₁ : InsState n := s₀.runFin ω₁ t'
      have hcond_eq : (fun ω₂ : Fin W' → Fin (n - 1) ↦ Qgrid fun k ↦
          if hk : k.val < t' then ω₁ ⟨k.val, hk⟩ else ω₂ ⟨k.val - t', by omega⟩) =
          (fun ω₂ : Fin W' → Fin (n - 1) ↦ ∃ g ∈ Finset.range Kgrid,
            ((s₁.goodSwapCount (InsState.extendSwaps s₁.two_le ω₂)
              (g * L) ((g + 1) * L) : ℕ) : ℝ) ≤ (n : ℝ) / 400000) := by
        funext ω₂
        let ω_full : Fin (t' + W') → Fin (n - 1) := fun k ↦
          if hk : k.val < t' then ω₁ ⟨k.val, hk⟩ else ω₂ ⟨k.val - t', by omega⟩
        have hrun_t' : s₀.run (InsState.extendSwaps s₀.two_le ω_full) t' = s₁ := by
          dsimp only [s₁]; rw [InsState.runFin_eq]
          refine InsState.run_congr s₀ t' fun k hk ↦ ?_
          rw [InsState.extendSwaps_of_lt _ _ (show k < t' + W' by omega),
            InsState.extendSwaps_of_lt _ _ hk]
          simp [ω_full, hk]
        dsimp only [Qgrid]
        refine propext (exists_congr fun g ↦ and_congr_right fun hg ↦ ?_)
        have hg_lt : g < Kgrid := Finset.mem_range.mp hg
        have hgl_le : (g + 1) * L ≤ W' :=
          le_trans (Nat.mul_le_mul_right L (by omega : g + 1 ≤ Kgrid)) (Nat.div_mul_le_self W' L)
        rw [goodSwapCount_shift, hrun_t']
        have hcnt_eq :
            s₁.goodSwapCount (fun k ↦ InsState.extendSwaps s₀.two_le ω_full (t' + k))
              (g * L) ((g + 1) * L) =
            s₁.goodSwapCount (InsState.extendSwaps s₁.two_le ω₂) (g * L) ((g + 1) * L) := by
          rw [InsState.goodSwapCount_eq_card, InsState.goodSwapCount_eq_card]
          congr 1; refine Finset.filter_congr fun x hx ↦ ?_
          have hx' := Finset.mem_Ico.mp hx
          have hagree : ∀ k < W',
              InsState.extendSwaps s₀.two_le ω_full (t' + k) =
                InsState.extendSwaps s₁.two_le ω₂ k := fun k hk ↦ by
            rw [InsState.extendSwaps_of_lt _ _ (show t' + k < t' + W' by omega),
              InsState.extendSwaps_of_lt _ _ hk]
            have hnot : ¬ (t' + k < t') := by omega
            simp only [ω_full, hnot, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp; omega
          have hrun : s₁.run (fun k ↦ InsState.extendSwaps s₀.two_le ω_full (t' + k)) x =
              s₁.run (InsState.extendSwaps s₁.two_le ω₂) x :=
            InsState.run_congr s₁ x fun k hk ↦ hagree k (by omega)
          rw [hrun, hagree x (by omega)]
        rw [hcnt_eq]
      rw [hcond_eq]
      exact good_swaps_grid_whp (T := W') hn64 s₁
    -- Bound `Kgrid ≤ 64 * 40002 * n`, `√L ≤ n`, and `exp(-n / 4e9) ≤ exp(-c_min * n^{1/6})`.
    have hK_le : (Kgrid : ℝ) ≤ 64 * 40002 * (n : ℝ) := by
      have hL_ge : n ≤ 64 * L := by omega
      have hKL : Kgrid * L ≤ W' := Nat.div_mul_le_self W' L
      have hW'_le : W' ≤ 40002 * (n * n) := by
        have hnn : n ≤ n * n := Nat.le_mul_self n
        have h40 : 40001 * n * n = 40001 * (n * n) := by ring
        dsimp only [W', W]; omega
      have h1 : Kgrid * n ≤ 64 * (40002 * (n * n)) := by
        calc Kgrid * n ≤ Kgrid * (64 * L) := Nat.mul_le_mul_left Kgrid hL_ge
          _ = 64 * (Kgrid * L) := by ring
          _ ≤ 64 * W' := Nat.mul_le_mul_left 64 hKL
          _ ≤ 64 * (40002 * (n * n)) := Nat.mul_le_mul_left 64 hW'_le
      have hKn : Kgrid ≤ 64 * 40002 * n :=
        Nat.le_of_mul_le_mul_right (by linarith : Kgrid * n ≤ (64 * 40002 * n) * n) (by omega)
      exact_mod_cast hKn
    have hsqrt_le : Real.sqrt L ≤ (n : ℝ) := by
      have hLn : (L : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show L ≤ n by omega)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      have h1 : (L : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      calc Real.sqrt L ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
        _ = (n : ℝ) := Real.sqrt_sq (Nat.cast_nonneg n)
    have hexp_le : Real.exp (-((n : ℝ) / 4000000000)) ≤
        Real.exp (-c_min * (n : ℝ) ^ (1 / 6 : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hc_le : c_min ≤ 1 / 4000000000 := min_le_right _ _
      have hu_le : (n : ℝ) ^ (1 / 6 : ℝ) ≤ (n : ℝ) :=
        rpow_sixth_le_self (by exact_mod_cast (show 1 ≤ n by omega))
      have h1 : c_min * (n : ℝ) ^ (1 / 6 : ℝ) ≤ (1 / 4000000000 : ℝ) * (n : ℝ) :=
        mul_le_mul hc_le hu_le (Real.rpow_nonneg (Nat.cast_nonneg n) _) (by norm_num)
      linarith
    have hpref : (Kgrid : ℝ) * (Real.exp 1 * Real.sqrt L) ≤
        64 * 40002 * Real.exp 1 * (n : ℝ) ^ 2 := by
      have h1 : (Kgrid : ℝ) * Real.sqrt L ≤ 64 * 40002 * (n : ℝ) ^ 2 := by
        calc (Kgrid : ℝ) * Real.sqrt L
          _ ≤ (64 * 40002 * (n : ℝ)) * (n : ℝ) :=
              mul_le_mul hK_le hsqrt_le (Real.sqrt_nonneg _) (by positivity)
          _ = 64 * 40002 * (n : ℝ) ^ 2 := by ring
      have he : 0 ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
      calc (Kgrid : ℝ) * (Real.exp 1 * Real.sqrt L)
        _ = Real.exp 1 * ((Kgrid : ℝ) * Real.sqrt L) := by ring
        _ ≤ Real.exp 1 * (64 * 40002 * (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h1 he
        _ = 64 * 40002 * Real.exp 1 * (n : ℝ) ^ 2 := by ring
    refine hraw.trans ?_
    calc (Kgrid : ℝ) * (Real.exp 1 * Real.sqrt L * Real.exp (-((n : ℝ) / 4000000000)))
      _ = ((Kgrid : ℝ) * (Real.exp 1 * Real.sqrt L)) * Real.exp (-((n : ℝ) / 4000000000)) := by
          ring
      _ ≤ (64 * 40002 * Real.exp 1 * (n : ℝ) ^ 2) * Real.exp (-c_min * (n : ℝ) ^ (1 / 6 : ℝ)) :=
          mul_le_mul hpref hexp_le (le_of_lt (Real.exp_pos _)) (by positivity)
  -- Step 4: bound `Pr[BadRounds]` via union bound over `s ∈ [t', t)` + Lemma 5.
  have hRounds_le : swapProb n T s₀.two_le BadRounds ≤
      40001 * (n : ℝ) ^ 2 * Real.exp (-c_min * (n : ℝ) ^ (1 / 6 : ℝ)) := by
    have hunion := swapProb_exists_finset_le (T := T) (hn := s₀.two_le) (Finset.Ico t' t)
      (fun s ω ↦
        let ω' := InsState.extendSwaps s₀.two_le ω
        (s₀.run ω' s).atRoundStart ∧
        C_K * (n : ℝ) ≤ ((s₀.run ω' s).invCount : ℝ) ∧
        ((s₀.nextRoundEnd ω' s - s : ℕ) : ℝ) < c * (n : ℝ))
    refine hunion.trans ?_
    have hsum_le : ∑ s ∈ Finset.Ico t' t,
        swapProb n T s₀.two_le
          (fun ω ↦
            let ω' := InsState.extendSwaps s₀.two_le ω
            (s₀.run ω' s).atRoundStart ∧
            C_K * (n : ℝ) ≤ ((s₀.run ω' s).invCount : ℝ) ∧
            ((s₀.nextRoundEnd ω' s - s : ℕ) : ℝ) < c * (n : ℝ)) ≤
        ∑ _s ∈ Finset.Ico t' t, Real.exp (-c_min * (n : ℝ) ^ (1 / 6 : ℝ)) := by
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have hs' := Finset.mem_Ico.mp hs
      have h5 := hL5 n T s hnN5 (by omega) s₀
      have hexp_cmp : Real.exp (-c₅ * (n : ℝ) ^ (1 / 6 : ℝ)) ≤
          Real.exp (-c_min * (n : ℝ) ^ (1 / 6 : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hle : c_min ≤ c₅ := min_le_left _ _
        have hmul := mul_le_mul_of_nonneg_right hle
          (Real.rpow_nonneg (Nat.cast_nonneg n) (1 / 6 : ℝ))
        linarith
      exact h5.trans hexp_cmp
    refine hsum_le.trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hcard : ((t - t' : ℕ) : ℝ) = 40001 * (n : ℝ) ^ 2 := by
      have : t - t' = 40001 * n * n := by omega
      rw [this]; push_cast; ring
    rw [hcard]
  -- Step 5: combine and absorb `A * n^2` into the exponential decay.
  have htot : swapProb n T s₀.two_le BadGrid + swapProb n T s₀.two_le BadRounds ≤
      A * (n : ℝ) ^ 2 * Real.exp (-c_min * (n : ℝ) ^ (1 / 6 : ℝ)) := by
    have hsum : 64 * 40002 * Real.exp 1 * (n : ℝ) ^ 2 * Real.exp (-c_min * (n : ℝ) ^ (1 / 6 : ℝ)) +
        40001 * (n : ℝ) ^ 2 * Real.exp (-c_min * (n : ℝ) ^ (1 / 6 : ℝ)) =
        A * (n : ℝ) ^ 2 * Real.exp (-c_min * (n : ℝ) ^ (1 / 6 : ℝ)) := by
      dsimp only [A]; ring
    linarith
  exact (hsub.trans htot).trans (habs n hnNabs)

/-- **Theorem 1 (`thm:ins-sort`, `insDist` distribution form)**:
Stated directly in terms of the evolving state distribution `insDist s₀ t`: for every step
`t > (1 + 1 / ε) n^2`, the probability under `insDist s₀ t` that `kendallTau s.l s.l' > C * n` is
at most `exp(-c₁ n^{1/6})`. -/
theorem repeated_insertion_sort_optimal_kendall_tau_dist :
    ∃ (ε : ℝ), 0 < ε ∧ ε < 1 ∧
      ∃ (C c₁ : ℝ), 0 < C ∧ 0 < c₁ ∧ ∃ (N₀ : ℕ), 2 ≤ N₀ ∧
        ∀ (n : ℕ), N₀ ≤ n → ∀ (s₀ : InsState n) (t : ℕ),
          (1 + 1 / ε) * (n : ℝ) ^ 2 < (t : ℝ) →
          ((insDist s₀ t).toOuterMeasure
              {s | C * (n : ℝ) < (kendallTau s.l s.l' : ℝ)}).toReal ≤
            Real.exp (-c₁ * (n : ℝ) ^ (1 / 6 : ℝ)) := by
  obtain ⟨ε, hε0, hε1, C, c₁, hC, hc₁, N₀, hN₀, hmain⟩ :=
    repeated_insertion_sort_optimal_kendall_tau
  refine ⟨ε, hε0, hε1, C, c₁, hC, hc₁, N₀, hN₀, fun n hn s₀ t ht ↦ ?_⟩
  rw [insDist_toOuterMeasure_toReal]
  simp_rw [← InsState.invCount_eq_kendallTau]
  exact hmain n hn s₀ t ht

end Papers.arxiv_1805_03350
