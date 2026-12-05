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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_1805_03350.Defs
public import Papers.arxiv_1805_03350.QuicksortDefs
import Papers.arxiv_1805_03350.GoodSwaps
import Papers.arxiv_1805_03350.InsertionBasics
import Papers.arxiv_1805_03350.MainTheorem
import Papers.arxiv_1805_03350.QuicksortEvolving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Faster Convergence via Quicksort Followed by Repeated Insertion Sort (Algorithm 2 & Theorem 2)

This module formalizes **Algorithm 2** (`alg:quick-ins-sort`, Section 3.2 of
`main.tex`, `arXiv:1805.03350`) — running a single pass of
randomized quicksort followed by repeated insertion sort — and proves **Theorem 2**
(`thm:faster-conv`): for every `t = Ω(n log n)`, the Kendall tau distance `I_t` is `O(n)` with
high probability (with explicit failure probability `≤ 2 / n^2 + exp(-c₁ n^{1/6})`), unconditionally
under standard Lean axioms.

## Main definitions

* `Papers.«arxiv-1805.03350».quickThenInsertionSortDist`: distribution of `(l_t, l'_t)` under
  **Algorithm 2** (`alg:quick-ins-sort`) at time `t`.

## Main results

* `Papers.«arxiv-1805.03350».quick_then_insertion_sort_faster_convergence`: quantitative version of
  **Theorem 2** (`thm:faster-conv`), giving failure probability `≤ 2 / n^2 + exp(-c₁ n^{1/6})` for
  all `t > C_conv * n * Real.log n`.
* `Papers.«arxiv-1805.03350».quick_then_insertion_sort_faster_convergence_whp`: asymptotic
  with-high-probability form (`∀ δ > 0, ∃ N₀, ∀ n ≥ N₀, ... ≤ δ`) matching the definition of
  *with high probability* in `main.tex:344`.
-/

public section

namespace Papers.arxiv_1805_03350

open scoped ENNReal

/-! ### Algorithm 2 (`alg:quick-ins-sort`) -/

/-- Distribution of `(l_t, l'_t)` at time `t` when running **Algorithm 2** (`alg:quick-ins-sort`):
a single evolving-data randomized quicksort pass followed by repeated insertion sort. -/
noncomputable def quickThenInsertionSortDist {n : ℕ} (hn : 2 ≤ n)
    (l₀ l'₀ : Equiv.Perm (Fin n)) (t : ℕ) :
    PMF (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :=
  (quicksortJointPMF (List.ofFn l₀) hn l'₀).bind fun res ↦
    if h : res.swaps.length ≤ t ∧ res.out.Perm (List.finRange n) then
      (insDist (InsState.init hn (listToPerm res.out h.2) res.l')
        (t - res.swaps.length)).map fun s ↦ (s.l, s.l')
    else
      PMF.pure (l₀, res.l')

/-! ### Elementary `Nat.clog` and `PMF.bind` Helpers -/

private lemma half_le_log_two_qc : (1 : ℝ) / 2 ≤ Real.log 2 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h1 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  rw [Real.exp_neg] at h1
  have hpos : (0 : ℝ) < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hmul : (1 : ℝ) / 2 * Real.exp (1 / 2 : ℝ) ≤ 1 := by
    calc (1 : ℝ) / 2 * Real.exp (1 / 2 : ℝ)
      _ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ * Real.exp (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hpos)
  linarith

private lemma clog_two_le_three_mul_log {n : ℕ} (hn : 65 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ 3 * Real.log (n : ℝ) := by
  have hclog_pos : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
  have hpow_lt : 2 ^ (Nat.clog 2 n - 1) < n := by
    by_contra hge
    push Not at hge
    have hle : Nat.clog 2 n ≤ Nat.clog 2 n - 1 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hge
    omega
  have hpow_lt_r : ((2 : ℝ) ^ (Nat.clog 2 n - 1)) < (n : ℝ) := by exact_mod_cast hpow_lt
  have hlog_lt : ((Nat.clog 2 n - 1 : ℕ) : ℝ) * Real.log 2 < Real.log (n : ℝ) := by
    have h1 := Real.log_lt_log (by positivity) hpow_lt_r
    rwa [Real.log_pow] at h1
  have hlog2 := half_le_log_two_qc
  have hsub : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
    rw [Nat.cast_sub hclog_pos]; simp
  rw [hsub] at hlog_lt
  have h1_le_logn : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h2 : Real.exp 1 ≤ 4 := by
      have h3 : (2 : ℝ) / 3 ≤ Real.exp (-(1 / 3 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
      rw [Real.exp_neg] at h3
      have hpos : (0 : ℝ) < Real.exp (1 / 3 : ℝ) := Real.exp_pos _
      have h4 : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
        have hmul : (2 : ℝ) / 3 * Real.exp (1 / 3 : ℝ) ≤ 1 := by
          calc (2 : ℝ) / 3 * Real.exp (1 / 3 : ℝ)
            _ ≤ (Real.exp (1 / 3 : ℝ))⁻¹ * Real.exp (1 / 3 : ℝ) :=
                mul_le_mul_of_nonneg_right h3 (le_of_lt hpos)
            _ = 1 := inv_mul_cancel₀ (ne_of_gt hpos)
        linarith
      have h5 : Real.exp 1 = (Real.exp (1 / 3 : ℝ)) ^ 3 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [h5]
      have h6 : (Real.exp (1 / 3 : ℝ)) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (le_of_lt hpos) h4 3
      linarith [show (3 / 2 : ℝ) ^ 3 ≤ 4 by norm_num]
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
    linarith
  have hnn : (0 : ℝ) ≤ (Nat.clog 2 n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (Nat.clog 2 n : ℝ) := by exact_mod_cast hclog_pos
    linarith
  have hhalf : ((Nat.clog 2 n : ℝ) - 1) * (1 / 2 : ℝ) ≤ ((Nat.clog 2 n : ℝ) - 1) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2 hnn
  linarith

private lemma pmf_bind_toOuterMeasure {α β : Type*} (p : PMF α) (g : α → PMF β) (S : Set β) :
    (p.bind g).toOuterMeasure S = pmfExp p (fun a ↦ (g a).toOuterMeasure S) := by
  have h := pmfExp_indicator (p.bind g) S 1
  rw [one_mul] at h
  rw [← h, pmfExp_bind]
  congr 1; funext a
  rw [pmfExp_indicator, one_mul]

private lemma pmf_map_toOuterMeasure {α β : Type*} (p : PMF α) (f : α → β) (S : Set β) :
    (p.map f).toOuterMeasure S = p.toOuterMeasure (f ⁻¹' S) := by
  have h1 := pmfExp_indicator (p.map f) S 1
  have h2 := pmfExp_indicator p (f ⁻¹' S) 1
  rw [one_mul] at h1 h2
  rw [← h1, ← h2, pmfExp_map]
  rfl

private lemma rpow_sixth_le_self_qc {x : ℝ} (hx : 1 ≤ x) : x ^ (1 / 6 : ℝ) ≤ x := by
  have hx0 : 0 ≤ x := by linarith
  by_contra hlt
  push Not at hlt
  have hpow : x ^ (6 : ℕ) < (x ^ (1 / 6 : ℝ)) ^ (6 : ℕ) :=
    pow_lt_pow_left₀ hlt hx0 (by norm_num)
  have h6 : (x ^ (1 / 6 : ℝ)) ^ (6 : ℕ) = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  rw [h6] at hpow
  have h1 : x ≤ x ^ (6 : ℕ) := by
    calc x = x ^ (1 : ℕ) := (pow_one x).symm
      _ ≤ x ^ (6 : ℕ) := pow_le_pow_right₀ hx (by norm_num)
  linarith

/-! ### Regime 1: Fast `O(n log n)` Convergence Starting from `O(n log n)` Inversions -/

/-- Deterministic fast-convergence core: if repeated insertion sort starts at a round start `s₀`
with `I₀` inversions and runs for `τ > 60000 * I₀ + 20000 * n` steps on a trajectory whose grid
epochs in `[0, τ + n]` are good and whose high-inversion rounds starting in `[0, τ)` last at least
`40000 * n` steps, then `I_τ < (12 * 40000^2 + 2 * 40000 + 2) * n`. -/
private lemma invCount_lt_of_good_fast_epoch {n τ I₀ : ℕ} (hn64 : 64 ≤ n)
    (s₀ : InsState n) (hstart : s₀.atRoundStart) (hinv0 : s₀.invCount ≤ I₀)
    (hτ_gt : 60000 * I₀ + 20000 * n < τ) (ω : ℕ → Fin (n - 1))
    (hgrid : ∀ g ∈ Finset.range ((τ + n) / (n / 32)),
      (n : ℝ) / 400000 <
        ((s₀.goodSwapCount ω (g * (n / 32)) ((g + 1) * (n / 32)) : ℕ) : ℝ))
    (hlong : ∀ s ∈ Finset.Ico 0 τ,
      (s₀.run ω s).atRoundStart →
      (12 * (40000 : ℝ) ^ 2 + 2 * 40000) * (n : ℝ) ≤ ((s₀.run ω s).invCount : ℝ) →
      (40000 : ℝ) * (n : ℝ) ≤ ((s₀.nextRoundEnd ω s - s : ℕ) : ℝ)) :
    ((s₀.run ω τ).invCount : ℝ) <
      (12 * (40000 : ℝ) ^ 2 + 2 * 40000 + 2) * (n : ℝ) := by
  classical
  let L : ℕ := n / 32
  let W' : ℕ := τ + n
  let Kgrid : ℕ := W' / L
  let C_K : ℝ := 12 * (40000 : ℝ) ^ 2 + 2 * 40000
  have hLpos : 0 < L := by omega
  have hKgrid_ge : τ ≤ Kgrid * L := by
    have h1 := Nat.div_add_mod W' L
    have h2 := Nat.mod_lt W' hLpos
    have hmul : Kgrid * L = L * Kgrid := mul_comm _ _
    have hLn : L ≤ n := by omega
    dsimp only [Kgrid, W'] at h1 h2 hmul ⊢
    omega
  let tb : ℕ → ℕ := s₀.roundBoundary ω 0
  have htb_mono : StrictMono tb := InsState.roundBoundary_strictMono s₀ ω 0
  have htb0 : tb 0 = 0 := InsState.roundBoundary_zero s₀ ω 0
  have hex : ∃ k, τ < tb k := by
    refine ⟨τ + 1, ?_⟩
    have hge : ∀ k, k ≤ tb k := fun k ↦ by
      induction k with
      | zero => rw [htb0]
      | succ k ih =>
        have hlt : tb k < tb (k + 1) := htb_mono (Nat.lt_succ_self k); omega
    have := hge (τ + 1); omega
  let k₁ : ℕ := Nat.find hex
  have hk₁_gt : τ < tb k₁ := Nat.find_spec hex
  have hk₁_pos : 1 ≤ k₁ := by
    by_contra h0
    have hz : k₁ = 0 := by omega
    rw [hz, htb0] at hk₁_gt; omega
  let m : ℕ := k₁ - 1
  have hm_succ : m + 1 = k₁ := by omega
  have htm_le : tb m ≤ τ := by
    have hmin := Nat.find_min hex (show m < k₁ by omega)
    omega
  have htm_lt : τ < tb (m + 1) := hm_succ ▸ hk₁_gt
  have hstart0 : (s₀.run ω 0).atRoundStart := by rwa [InsState.run_zero]
  have htb_le : ∀ j ≤ m, tb j ≤ τ := fun j hj ↦ (htb_mono.monotone hj).trans htm_le
  -- Any complete round `[tb j, tb (j + 1)]` (`j < m`) with `C_K * n ≤ I_{tb j}` drops inversions.
  have hstep_drop : ∀ j < m, C_K * (n : ℝ) ≤ ((s₀.run ω (tb j)).invCount : ℝ) →
      ((s₀.run ω (tb (j + 1))).invCount : ℝ) ≤
        ((s₀.run ω (tb j)).invCount : ℝ) - (1 / 40000 : ℝ) * ((tb (j + 1) - tb j : ℕ) : ℝ) := by
    intro j hj hbig
    have hround : s₀.IsRound ω (tb j) (tb (j + 1)) :=
      InsState.roundBoundary_isRound s₀ ω hstart0 j
    have hmem : tb j ∈ Finset.Ico 0 τ := by
      rw [Finset.mem_Ico]
      have hlt_m : tb j < tb m := htb_mono hj
      omega
    have hstart_j : (s₀.run ω (tb j)).atRoundStart :=
      InsState.roundBoundary_atRoundStart s₀ ω hstart0 j
    have hlong_j := hlong (tb j) hmem hstart_j hbig
    have hlen_nat : 40000 * n ≤ tb (j + 1) - tb j := by
      have hsucc : tb (j + 1) = s₀.nextRoundEnd ω (tb j) := InsState.roundBoundary_succ s₀ ω 0 j
      rw [hsucc]; exact_mod_cast hlong_j
    have hgood_j : (1 / 40000 : ℝ) * ((tb (j + 1) - tb j : ℕ) : ℝ) ≤
        ((s₀.goodSwapCount ω (tb j) (tb (j + 1)) : ℕ) : ℝ) := by
      have hab : tb j + 3 * L ≤ tb (j + 1) := by omega
      have hbK : tb (j + 1) ≤ Kgrid * L := le_trans (htb_le (j + 1) (by omega)) hKgrid_ge
      exact goodSwapCount_ge_of_grid hn64 rfl s₀ ω hgrid hab hbK
    exact round_invCount_drop_of_long_and_good hround hlen_nat hgood_j
  -- Part 1: There exists `k ≤ m` with `I_{tb k} < C_K * n`.
  have hex_low : ∃ k ≤ m, ((s₀.run ω (tb k)).invCount : ℝ) < C_K * (n : ℝ) := by
    by_contra hall
    push Not at hall
    have htele : ∀ j ≤ m,
        ((s₀.run ω (tb j)).invCount : ℝ) ≤
          (s₀.invCount : ℝ) - (1 / 40000 : ℝ) * (tb j : ℝ) := by
      intro j hj
      induction j with
      | zero => rw [htb0, InsState.run_zero]; simp
      | succ k ih =>
        have ih' := ih (by omega)
        have hdrop := hstep_drop k (by omega) (hall k (by omega))
        have hlt_k : tb k < tb (k + 1) := htb_mono (Nat.lt_succ_self k)
        have hsub_r : ((tb (k + 1) - tb k : ℕ) : ℝ) = (tb (k + 1) : ℝ) - (tb k : ℝ) :=
          Nat.cast_sub (le_of_lt hlt_k)
        rw [hsub_r] at hdrop
        linarith
    have hm_bound := htele m le_rfl
    have htm_bound : (tb m : ℝ) ≤ 40000 * (I₀ : ℝ) := by
      have hnn : (0 : ℝ) ≤ ((s₀.run ω (tb m)).invCount : ℝ) := Nat.cast_nonneg _
      have hi0 : (s₀.invCount : ℝ) ≤ (I₀ : ℝ) := by exact_mod_cast hinv0
      linarith
    -- Bound the partial last round `τ - tb m ≤ 20000 * (I₀ + n)`:
    have htail_bound : ((τ - tb m : ℕ) : ℝ) ≤ 20000 * ((I₀ : ℝ) + (n : ℝ)) := by
      by_cases hshort : τ - tb m < 3 * L
      · have hle_n : τ - tb m ≤ n := by omega
        have h1 : ((τ - tb m : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle_n
        have hI0_nn : (0 : ℝ) ≤ (I₀ : ℝ) := Nat.cast_nonneg _
        linarith
      · push Not at hshort
        have hgood_tail : (1 / 40000 : ℝ) * ((τ - tb m : ℕ) : ℝ) ≤
            ((s₀.goodSwapCount ω (tb m) τ : ℕ) : ℝ) :=
          goodSwapCount_ge_of_grid hn64 rfl s₀ ω hgrid (by omega) hKgrid_ge
        have hlast_round : s₀.IsRound ω (tb m) (tb (m + 1)) :=
          InsState.roundBoundary_isRound s₀ ω hstart0 m
        rcases (InsState.isRound_iff s₀ ω (tb m) (tb (m + 1))).mp hlast_round with
          ⟨_, _, hnf, _⟩
        have hnf_part : ∀ t, tb m ≤ t → t < τ → (s₀.run ω t).compFinishesRound = false :=
          fun t h1 h2 ↦ hnf t h1 (by omega)
        have hni := (InsState.nonFixing_and_i_bounds s₀ ω htm_le hnf_part).1
        have hi_lt : (s₀.run ω τ).i < n := (s₀.run ω τ).hi_lt
        have hFle : s₀.fixedInvCount ω (tb m) τ ≤ τ - tb m :=
          InsState.fixedInvCount_le s₀ ω (tb m) τ
        have hF_ge : ((τ - tb m : ℕ) : ℝ) - (n : ℝ) ≤ ((s₀.fixedInvCount ω (tb m) τ : ℕ) : ℝ) := by
          have hnat : τ - tb m ≤ s₀.fixedInvCount ω (tb m) τ + n := by omega
          have hreal : ((τ - tb m : ℕ) : ℝ) ≤
              ((s₀.fixedInvCount ω (tb m) τ : ℕ) : ℝ) + (n : ℝ) := by
            exact_mod_cast hnat
          linarith
        have htel := InsState.invCount_telescope_int s₀ ω htm_le
        have htel_r : ((s₀.run ω τ).invCount : ℝ) = ((s₀.run ω (tb m)).invCount : ℝ)
            - ((s₀.fixedInvCount ω (tb m) τ : ℕ) : ℝ) + ((τ - tb m : ℕ) : ℝ)
            - 2 * ((s₀.goodSwapCount ω (tb m) τ : ℕ) : ℝ) := by exact_mod_cast htel
        have hI_tm_le : ((s₀.run ω (tb m)).invCount : ℝ) ≤ (I₀ : ℝ) := by
          have hi0 : (s₀.invCount : ℝ) ≤ (I₀ : ℝ) := by exact_mod_cast hinv0
          have htm_nn : (0 : ℝ) ≤ (tb m : ℝ) := Nat.cast_nonneg _
          linarith
        have hIτ_nn : (0 : ℝ) ≤ ((s₀.run ω τ).invCount : ℝ) := Nat.cast_nonneg _
        linarith
    have hτ_le : (τ : ℝ) ≤ 60000 * (I₀ : ℝ) + 20000 * (n : ℝ) := by
      have hsub_r : ((τ - tb m : ℕ) : ℝ) = (τ : ℝ) - (tb m : ℝ) := Nat.cast_sub htm_le
      linarith
    have hτ_gt_r : 60000 * (I₀ : ℝ) + 20000 * (n : ℝ) < (τ : ℝ) := by exact_mod_cast hτ_gt
    linarith
  -- Part 2: Once `I_{tb k} < C_K * n`, maintain `I_{tb ℓ} < (C_K + 1) * n` up to `m`, then `τ`.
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
  have hlast_round : s₀.IsRound ω (tb m) (tb (m + 1)) :=
    InsState.roundBoundary_isRound s₀ ω hstart0 m
  have htail := InsState.inversions_le_add_pred_within_round hlast_round htm_le (le_of_lt htm_lt)
  have htail_r : ((s₀.run ω τ).invCount : ℝ) ≤ ((s₀.run ω (tb m)).invCount : ℝ) + (n : ℝ) := by
    have : (s₀.run ω τ).invCount ≤ (s₀.run ω (tb m)).invCount + n := by omega
    exact_mod_cast this
  dsimp only [C_K] at hm_stay
  linarith

/-- Probabilistic Regime 1 bound: starting from a round-start state `s₀` with `≤ I₀` inversions,
for any `τ` with `60000 * I₀ + 20000 * n < τ ≤ M_cap * n^2`, repeated insertion sort reaches
`≤ C * n` inversions at time `τ` with exponentially high probability. -/
private lemma insertion_sort_fast_regime_whp (M_cap : ℕ) :
    ∃ (c₁ : ℝ), 0 < c₁ ∧ ∃ (N₀ : ℕ), 64 ≤ N₀ ∧
      ∀ (n : ℕ), N₀ ≤ n → ∀ (s₀ : InsState n) (I₀ τ : ℕ),
        s₀.atRoundStart → s₀.invCount ≤ I₀ →
        60000 * I₀ + 20000 * n < τ → τ ≤ M_cap * n * n →
        swapProb n τ s₀.two_le
          (fun ω ↦ (12 * (40000 : ℝ) ^ 2 + 2 * 40000 + 2) * (n : ℝ) <
            ((s₀.runFin ω τ).invCount : ℝ)) ≤
          Real.exp (-c₁ * (n : ℝ) ^ (1 / 6 : ℝ)) := by
  let c : ℝ := 40000
  let C_K : ℝ := 12 * c ^ 2 + 2 * c
  let C : ℝ := C_K + 2
  obtain ⟨c₅, hc₅, N₅, hN₅, hL5⟩ := round_steps_ge_of_many_inversions_at (c := c) (by norm_num)
  let c_min : ℝ := min c₅ (1 / 4000000000)
  have hc_min : 0 < c_min := lt_min hc₅ (by norm_num)
  let A : ℝ := 64 * ((M_cap + 1 : ℕ) : ℝ) * Real.exp 1 + (M_cap : ℝ)
  obtain ⟨N_abs, hN_abs, habs⟩ := poly_mul_exp_sixth_le_exp (A := A) (c₁ := c_min) hc_min 2
  refine ⟨c_min / 2, by positivity, max (max N₅ N_abs) 64, le_max_right _ _, ?_⟩
  intro n hn s₀ I₀ τ hstart hinv0 hτ_gt hτ_le
  have hn64 : 64 ≤ n := le_trans (le_max_right _ _) hn
  have hnN5 : N₅ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnNabs : N_abs ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  let W' : ℕ := τ + n
  let L : ℕ := n / 32
  let Kgrid : ℕ := W' / L
  let T : ℕ := τ + n * n
  have hτ_le_T : τ ≤ T := by omega
  have hW'_le_T : W' ≤ T := by have := Nat.le_mul_self n; omega
  have hlift : swapProb n τ s₀.two_le
      (fun ω ↦ C * (n : ℝ) < ((s₀.runFin ω τ).invCount : ℝ)) =
      swapProb n T s₀.two_le
        (fun ω ↦ C * (n : ℝ) < ((s₀.run (InsState.extendSwaps s₀.two_le ω) τ).invCount : ℝ)) := by
    rw [← swapProb_restrict s₀.two_le hτ_le_T
      (fun ω ↦ C * (n : ℝ) < ((s₀.runFin ω τ).invCount : ℝ))]
    congr 1; funext ω
    have hrun_eq : s₀.runFin (fun k : Fin τ ↦ ω ⟨k.val, by omega⟩) τ =
        s₀.run (InsState.extendSwaps s₀.two_le ω) τ := by
      rw [InsState.runFin_eq]
      refine InsState.run_congr s₀ τ fun k hk ↦ ?_
      rw [InsState.extendSwaps_of_lt _ _ hk,
        InsState.extendSwaps_of_lt _ _ (show k < T by omega)]
    rw [hrun_eq]
  rw [hlift]
  let BadGrid : (Fin T → Fin (n - 1)) → Prop := fun ω ↦
    ∃ g ∈ Finset.range Kgrid,
      ((s₀.goodSwapCount (InsState.extendSwaps s₀.two_le ω)
        (g * L) ((g + 1) * L) : ℕ) : ℝ) ≤ (n : ℝ) / 400000
  let BadRounds : (Fin T → Fin (n - 1)) → Prop := fun ω ↦
    ∃ s ∈ Finset.Ico 0 τ,
      let ω' := InsState.extendSwaps s₀.two_le ω
      (s₀.run ω' s).atRoundStart ∧
      C_K * (n : ℝ) ≤ ((s₀.run ω' s).invCount : ℝ) ∧
      ((s₀.nextRoundEnd ω' s - s : ℕ) : ℝ) < c * (n : ℝ)
  have hsub : swapProb n T s₀.two_le
      (fun ω ↦ C * (n : ℝ) < ((s₀.run (InsState.extendSwaps s₀.two_le ω) τ).invCount : ℝ)) ≤
      swapProb n T s₀.two_le BadGrid + swapProb n T s₀.two_le BadRounds := by
    refine le_trans (swapProb_mono fun ω hbad ↦ ?_) (swapProb_or_le BadGrid BadRounds)
    by_contra hnor
    push Not at hnor
    rcases hnor with ⟨hG, hR⟩
    have hG' : ∀ g ∈ Finset.range ((τ + n) / (n / 32)),
        (n : ℝ) / 400000 <
          ((s₀.goodSwapCount (InsState.extendSwaps s₀.two_le ω)
            (g * (n / 32)) ((g + 1) * (n / 32)) : ℕ) : ℝ) := fun g hg ↦ by
      by_contra hle; push Not at hle; exact hG ⟨g, hg, hle⟩
    have hR' : ∀ s ∈ Finset.Ico 0 τ,
        (s₀.run (InsState.extendSwaps s₀.two_le ω) s).atRoundStart →
        (12 * (40000 : ℝ) ^ 2 + 2 * 40000) * (n : ℝ) ≤
          ((s₀.run (InsState.extendSwaps s₀.two_le ω) s).invCount : ℝ) →
        (40000 : ℝ) * (n : ℝ) ≤
          ((s₀.nextRoundEnd (InsState.extendSwaps s₀.two_le ω) s - s : ℕ) : ℝ) :=
      fun s hs hst hinv ↦ by
        by_contra hlt; push Not at hlt; exact hR ⟨s, hs, hst, hinv, hlt⟩
    have hlt := invCount_lt_of_good_fast_epoch hn64 s₀ hstart hinv0 hτ_gt
      (InsState.extendSwaps s₀.two_le ω) hG' hR'
    exact not_lt_of_gt hbad hlt
  have hGrid_le : swapProb n T s₀.two_le BadGrid ≤
      64 * ((M_cap + 1 : ℕ) : ℝ) * Real.exp 1 * (n : ℝ) ^ 2 *
        Real.exp (-c_min * (n : ℝ) ^ (1 / 6 : ℝ)) := by
    let Qgrid : (Fin W' → Fin (n - 1)) → Prop := fun ω ↦
      ∃ g ∈ Finset.range Kgrid,
        ((s₀.goodSwapCount (InsState.extendSwaps s₀.two_le ω)
          (g * L) ((g + 1) * L) : ℕ) : ℝ) ≤ (n : ℝ) / 400000
    have hQeq : swapProb n T s₀.two_le BadGrid = swapProb n W' s₀.two_le Qgrid := by
      rw [← swapProb_restrict s₀.two_le hW'_le_T Qgrid]
      congr 1; funext ω
      dsimp only [BadGrid, Qgrid]
      refine propext (exists_congr fun g ↦ and_congr_right fun hg ↦ ?_)
      have hg_lt : g < Kgrid := Finset.mem_range.mp hg
      have hgl_le : (g + 1) * L ≤ W' :=
        le_trans (Nat.mul_le_mul_right L (by omega : g + 1 ≤ Kgrid)) (Nat.div_mul_le_self W' L)
      have hcnt_eq :
          s₀.goodSwapCount (InsState.extendSwaps s₀.two_le ω) (g * L) ((g + 1) * L) =
          s₀.goodSwapCount (InsState.extendSwaps s₀.two_le
            (fun k : Fin W' ↦ ω ⟨k.val, by omega⟩)) (g * L) ((g + 1) * L) := by
        rw [InsState.goodSwapCount_eq_card, InsState.goodSwapCount_eq_card]
        congr 1; refine Finset.filter_congr fun x hx ↦ ?_
        have hx' := Finset.mem_Ico.mp hx
        have hrun : s₀.run (InsState.extendSwaps s₀.two_le ω) x =
            s₀.run (InsState.extendSwaps s₀.two_le
              (fun k : Fin W' ↦ ω ⟨k.val, by omega⟩)) x :=
          InsState.run_congr s₀ x fun k hk ↦ by
            rw [InsState.extendSwaps_of_lt _ _ (show k < T by omega),
              InsState.extendSwaps_of_lt _ _ (show k < W' by omega)]
        rw [hrun, InsState.extendSwaps_of_lt _ _ (show x < T by omega),
          InsState.extendSwaps_of_lt _ _ (show x < W' by omega)]
      rw [hcnt_eq]
    rw [hQeq]
    have hraw := good_swaps_grid_whp (T := W') hn64 s₀
    have hK_le : (Kgrid : ℝ) ≤ 64 * ((M_cap + 1 : ℕ) : ℝ) * (n : ℝ) := by
      have hL_ge : n ≤ 64 * L := by omega
      have hKL : Kgrid * L ≤ W' := Nat.div_mul_le_self W' L
      have hW'_le : W' ≤ (M_cap + 1) * (n * n) := by
        have hnn : n ≤ n * n := Nat.le_mul_self n
        have hmul : (M_cap + 1) * (n * n) = M_cap * n * n + n * n := by ring
        dsimp only [W']; omega
      have h1 : Kgrid * n ≤ 64 * ((M_cap + 1) * (n * n)) := by
        calc Kgrid * n ≤ Kgrid * (64 * L) := Nat.mul_le_mul_left Kgrid hL_ge
          _ = 64 * (Kgrid * L) := by ring
          _ ≤ 64 * W' := Nat.mul_le_mul_left 64 hKL
          _ ≤ 64 * ((M_cap + 1) * (n * n)) := Nat.mul_le_mul_left 64 hW'_le
      have hKn : Kgrid ≤ 64 * (M_cap + 1) * n :=
        Nat.le_of_mul_le_mul_right (by linarith : Kgrid * n ≤ (64 * (M_cap + 1) * n) * n) (by omega)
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
        rpow_sixth_le_self_qc (by exact_mod_cast (show 1 ≤ n by omega))
      have h1 : c_min * (n : ℝ) ^ (1 / 6 : ℝ) ≤ (1 / 4000000000 : ℝ) * (n : ℝ) :=
        mul_le_mul hc_le hu_le (Real.rpow_nonneg (Nat.cast_nonneg n) _) (by norm_num)
      linarith
    have hpref : (Kgrid : ℝ) * (Real.exp 1 * Real.sqrt L) ≤
        64 * ((M_cap + 1 : ℕ) : ℝ) * Real.exp 1 * (n : ℝ) ^ 2 := by
      have h1 : (Kgrid : ℝ) * Real.sqrt L ≤ 64 * ((M_cap + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 := by
        calc (Kgrid : ℝ) * Real.sqrt L
          _ ≤ (64 * ((M_cap + 1 : ℕ) : ℝ) * (n : ℝ)) * (n : ℝ) :=
              mul_le_mul hK_le hsqrt_le (Real.sqrt_nonneg _) (by positivity)
          _ = 64 * ((M_cap + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2 := by ring
      have he : 0 ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
      calc (Kgrid : ℝ) * (Real.exp 1 * Real.sqrt L)
        _ = Real.exp 1 * ((Kgrid : ℝ) * Real.sqrt L) := by ring
        _ ≤ Real.exp 1 * (64 * ((M_cap + 1 : ℕ) : ℝ) * (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 he
        _ = 64 * ((M_cap + 1 : ℕ) : ℝ) * Real.exp 1 * (n : ℝ) ^ 2 := by ring
    refine hraw.trans ?_
    calc (Kgrid : ℝ) * (Real.exp 1 * Real.sqrt L * Real.exp (-((n : ℝ) / 4000000000)))
      _ = ((Kgrid : ℝ) * (Real.exp 1 * Real.sqrt L)) * Real.exp (-((n : ℝ) / 4000000000)) := by
          ring
      _ ≤ (64 * ((M_cap + 1 : ℕ) : ℝ) * Real.exp 1 * (n : ℝ) ^ 2) *
            Real.exp (-c_min * (n : ℝ) ^ (1 / 6 : ℝ)) :=
          mul_le_mul hpref hexp_le (le_of_lt (Real.exp_pos _)) (by positivity)
  have hRounds_le : swapProb n T s₀.two_le BadRounds ≤
      (M_cap : ℝ) * (n : ℝ) ^ 2 * Real.exp (-c_min * (n : ℝ) ^ (1 / 6 : ℝ)) := by
    have hunion := swapProb_exists_finset_le (T := T) (hn := s₀.two_le) (Finset.Ico 0 τ)
      (fun s ω ↦
        let ω' := InsState.extendSwaps s₀.two_le ω
        (s₀.run ω' s).atRoundStart ∧
        C_K * (n : ℝ) ≤ ((s₀.run ω' s).invCount : ℝ) ∧
        ((s₀.nextRoundEnd ω' s - s : ℕ) : ℝ) < c * (n : ℝ))
    refine hunion.trans ?_
    have hsum_le : ∑ s ∈ Finset.Ico 0 τ,
        swapProb n T s₀.two_le
          (fun ω ↦
            let ω' := InsState.extendSwaps s₀.two_le ω
            (s₀.run ω' s).atRoundStart ∧
            C_K * (n : ℝ) ≤ ((s₀.run ω' s).invCount : ℝ) ∧
            ((s₀.nextRoundEnd ω' s - s : ℕ) : ℝ) < c * (n : ℝ)) ≤
        ∑ _s ∈ Finset.Ico 0 τ, Real.exp (-c_min * (n : ℝ) ^ (1 / 6 : ℝ)) := by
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
    rw [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul]
    have hτ_r : (τ : ℝ) ≤ (M_cap : ℝ) * (n : ℝ) ^ 2 := by
      have hcast : (τ : ℝ) ≤ ((M_cap * n * n : ℕ) : ℝ) := by exact_mod_cast hτ_le
      push_cast at hcast; linarith
    exact mul_le_mul_of_nonneg_right hτ_r (le_of_lt (Real.exp_pos _))
  have htot : swapProb n T s₀.two_le BadGrid + swapProb n T s₀.two_le BadRounds ≤
      A * (n : ℝ) ^ 2 * Real.exp (-c_min * (n : ℝ) ^ (1 / 6 : ℝ)) := by
    have hsum : 64 * ((M_cap + 1 : ℕ) : ℝ) * Real.exp 1 * (n : ℝ) ^ 2 *
          Real.exp (-c_min * (n : ℝ) ^ (1 / 6 : ℝ)) +
        (M_cap : ℝ) * (n : ℝ) ^ 2 * Real.exp (-c_min * (n : ℝ) ^ (1 / 6 : ℝ)) =
        A * (n : ℝ) ^ 2 * Real.exp (-c_min * (n : ℝ) ^ (1 / 6 : ℝ)) := by
      dsimp only [A]; ring
    linarith
  exact (hsub.trans htot).trans (habs n hnNabs)

/-! ### Theorem 2 (`thm:faster-conv`) -/

/-- **Theorem 2 (`thm:faster-conv`, quantitative rate)**:
There exist constants `C_conv, C, c₁ > 0` and `N₀ ≥ 65` such that, when running **Algorithm 2**
(`quick_then_insertion_sort`) from any initial `(l₀, l'₀)` on `n ≥ N₀` items, for every step
`t > C_conv * n * Real.log n`, the Kendall tau distance `I_t` exceeds `C * n` with probability at
most `2 / n^2 + exp(-c₁ n^{1/6})`. -/
theorem quick_then_insertion_sort_faster_convergence :
    ∃ (C_conv C c₁ : ℝ), 0 < C_conv ∧ 0 < C ∧ 0 < c₁ ∧ ∃ (N₀ : ℕ), 65 ≤ N₀ ∧
      ∀ (n : ℕ) (hn : 2 ≤ n), N₀ ≤ n →
        ∀ (l₀ l'₀ : Equiv.Perm (Fin n)) (t : ℕ),
          C_conv * (n : ℝ) * Real.log (n : ℝ) < (t : ℝ) →
          ((quickThenInsertionSortDist hn l₀ l'₀ t).toOuterMeasure
              {p | C * (n : ℝ) < (kendallTau p.1 p.2 : ℝ)}).toReal ≤
            2 / (n : ℝ) ^ 2 + Real.exp (-c₁ * (n : ℝ) ^ (1 / 6 : ℝ)) := by
  obtain ⟨ε, hε0, _, C_thm1, c_thm1, hC_thm1, hc_thm1, N_thm1, _, hthm1⟩ :=
    repeated_insertion_sort_optimal_kendall_tau_dist
  let M_cap : ℕ := max (Nat.ceil (1 + 1 / ε)) 1
  obtain ⟨c_fast, hc_fast, N_fast, _, hfast⟩ := insertion_sort_fast_regime_whp M_cap
  let C_conv : ℝ := 1000000000
  let C_inv : ℝ := max C_thm1 (12 * (40000 : ℝ) ^ 2 + 2 * 40000 + 2)
  let c_out : ℝ := min c_fast c_thm1
  have hc_out : 0 < c_out := lt_min hc_fast hc_thm1
  refine ⟨C_conv, C_inv, c_out, by positivity, by positivity, hc_out,
    max (max N_fast N_thm1) 65, le_max_right _ _, ?_⟩
  intro n hn hn_ge l₀ l'₀ t ht
  have hn65 : 65 ≤ n := le_trans (le_max_right _ _) hn_ge
  have hn_fast : N_fast ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_ge
  have hn_thm1 : N_thm1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_ge
  let L_log : ℕ := Nat.clog 2 n
  let T₀ : ℕ := 87 * n * L_log
  let I₀ : ℕ := 5280 * n * L_log
  have hL_ge1 : 1 ≤ L_log := Nat.clog_pos (by norm_num) (by omega)
  have ht_gt_need : T₀ + 60000 * I₀ + 20000 * n < t := by
    have hclog := clog_two_le_three_mul_log hn65
    have hsum_le : ((T₀ + 60000 * I₀ + 20000 * n : ℕ) : ℝ) ≤
        316820087 * (n : ℝ) * (L_log : ℝ) := by
      have h1 : T₀ + 60000 * I₀ + 20000 * n ≤ 316820087 * n * L_log := by
        dsimp only [T₀, I₀]
        have : 20000 * n ≤ 20000 * n * L_log :=
          Nat.le_mul_of_pos_right _ (by omega : 0 < L_log)
        nlinarith
      have h2 : ((T₀ + 60000 * I₀ + 20000 * n : ℕ) : ℝ) ≤
          ((316820087 * n * L_log : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h2 ⊢; linarith
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hreal : ((T₀ + 60000 * I₀ + 20000 * n : ℕ) : ℝ) < (t : ℝ) := by
      have hmul : 316820087 * (n : ℝ) * (L_log : ℝ) ≤
          316820087 * (n : ℝ) * (3 * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hclog (by positivity)
      dsimp only [C_conv] at ht
      nlinarith
    exact_mod_cast hreal
  -- Split `quickThenInsertionSortDist` over good vs. bad quicksort outcomes.
  let P := quicksortJointPMF (List.ofFn l₀) hn l'₀
  let BadQS : Set (QSResult n) :=
    {res | T₀ < res.swaps.length ∨
      ∃ h : res.out.Perm (List.finRange n), I₀ < kendallTau (listToPerm res.out h) res.l'}
  let E : Set (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :=
    {p | C_inv * (n : ℝ) < (kendallTau p.1 p.2 : ℝ)}
  unfold quickThenInsertionSortDist
  rw [pmf_bind_toOuterMeasure]
  have hcond : ∀ res ∈ P.support,
      (if h : res.swaps.length ≤ t ∧ res.out.Perm (List.finRange n) then
        (insDist (InsState.init hn (listToPerm res.out h.2) res.l')
          (t - res.swaps.length)).map fun s ↦ (s.l, s.l')
      else PMF.pure (l₀, res.l')).toOuterMeasure E ≤
      BadQS.indicator (fun _ ↦ (1 : ℝ≥0∞)) res +
        ENNReal.ofReal (Real.exp (-c_out * (n : ℝ) ^ (1 / 6 : ℝ))) := by
    intro res hsupp
    by_cases hbad : res ∈ BadQS
    · rw [Set.indicator_of_mem hbad]
      have hle1 : ∀ (q : PMF (Equiv.Perm (Fin n) × Equiv.Perm (Fin n))),
          q.toOuterMeasure E ≤ 1 := fun q ↦
        calc q.toOuterMeasure E ≤ q.toOuterMeasure Set.univ :=
              q.toOuterMeasure.mono (Set.subset_univ _)
          _ = 1 := by rw [PMF.toOuterMeasure_apply]; simpa using q.tsum_coe
      exact (hle1 _).trans le_self_add
    · rw [Set.indicator_of_notMem hbad, zero_add]
      have hnodup : (List.ofFn l₀).Nodup := List.nodup_ofFn.mpr l₀.injective
      have hperm_l0 : res.out.Perm (List.ofFn l₀) :=
        (quicksortJointPMF_support (List.ofFn l₀) hn l'₀ hnodup hsupp).1
      have hperm : res.out.Perm (List.finRange n) := hperm_l0.trans (listOfFn_perm_finRange l₀)
      have hT_le : res.swaps.length ≤ T₀ := by
        by_contra hgt; push Not at hgt; exact hbad (Or.inl hgt)
      have hI_le : kendallTau (listToPerm res.out hperm) res.l' ≤ I₀ := by
        by_contra hgt; push Not at hgt; exact hbad (Or.inr ⟨hperm, hgt⟩)
      have hgood_h : res.swaps.length ≤ t ∧ res.out.Perm (List.finRange n) := ⟨by omega, hperm⟩
      rw [dite_eq_left_of_eq_true (eq_true hgood_h)]
      let s_qs : InsState n := InsState.init hn (listToPerm res.out hperm) res.l'
      let τ : ℕ := t - res.swaps.length
      rw [pmf_map_toOuterMeasure]
      have hpre_eq : (fun s : InsState n ↦ (s.l, s.l')) ⁻¹' E =
          {s | C_inv * (n : ℝ) < (kendallTau s.l s.l' : ℝ)} := rfl
      rw [hpre_eq]
      have hne_top : (insDist s_qs τ).toOuterMeasure
          {s | C_inv * (n : ℝ) < (kendallTau s.l s.l' : ℝ)} ≠ ⊤ := by
        have hle1 : (insDist s_qs τ).toOuterMeasure
            {s | C_inv * (n : ℝ) < (kendallTau s.l s.l' : ℝ)} ≤ 1 :=
          calc _ ≤ (insDist s_qs τ).toOuterMeasure Set.univ :=
                (insDist s_qs τ).toOuterMeasure.mono (Set.subset_univ _)
            _ = 1 := by rw [PMF.toOuterMeasure_apply]; simp
        exact ne_of_lt (lt_of_le_of_lt hle1 ENNReal.one_lt_top)
      rw [← ENNReal.ofReal_toReal hne_top]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hτ_le : τ ≤ M_cap * n * n
      · -- Regime 1: `60000 * I₀ + 20000 * n < τ ≤ M_cap * n^2`.
        rw [insDist_toOuterMeasure_toReal]
        simp_rw [← InsState.invCount_eq_kendallTau]
        have hmono : swapProb n τ s_qs.two_le
            (fun ω ↦ C_inv * (n : ℝ) < ((s_qs.runFin ω τ).invCount : ℝ)) ≤
            swapProb n τ s_qs.two_le
              (fun ω ↦ (12 * (40000 : ℝ) ^ 2 + 2 * 40000 + 2) * (n : ℝ) <
                ((s_qs.runFin ω τ).invCount : ℝ)) := by
          refine swapProb_mono fun ω hlt ↦ ?_
          have hC_ge : (12 * (40000 : ℝ) ^ 2 + 2 * 40000 + 2) ≤ C_inv := le_max_right _ _
          have hmul := mul_le_mul_of_nonneg_right hC_ge (Nat.cast_nonneg n)
          linarith
        have hinv_s : s_qs.invCount ≤ I₀ := by
          rw [InsState.invCount_eq_kendallTau]
          simpa [s_qs] using hI_le
        have hf := hfast n hn_fast s_qs I₀ τ (InsState.init_atRoundStart _ _ _) hinv_s
          (by omega) hτ_le
        have hexp_cmp : Real.exp (-c_fast * (n : ℝ) ^ (1 / 6 : ℝ)) ≤
            Real.exp (-c_out * (n : ℝ) ^ (1 / 6 : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hle : c_out ≤ c_fast := min_le_left _ _
          have hmul := mul_le_mul_of_nonneg_right hle
            (Real.rpow_nonneg (Nat.cast_nonneg n) (1 / 6 : ℝ))
          linarith
        exact (hmono.trans hf).trans hexp_cmp
      · -- Regime 2: `τ > M_cap * n^2 ≥ (1 + 1 / ε) * n^2`, apply Theorem 1 directly!
        push Not at hτ_le
        have hτ_gt_th1 : (1 + 1 / ε) * (n : ℝ) ^ 2 < (τ : ℝ) := by
          have hM_ge : 1 + 1 / ε ≤ (M_cap : ℝ) :=
            (Nat.le_ceil _).trans (by exact_mod_cast le_max_left (Nat.ceil (1 + 1 / ε)) 1)
          have hmul1 : (1 + 1 / ε) * (n : ℝ) ^ 2 ≤ (M_cap : ℝ) * (n : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hM_ge (by positivity)
          have hcast : ((M_cap * n * n : ℕ) : ℝ) < (τ : ℝ) := by exact_mod_cast hτ_le
          push_cast at hcast
          linarith
        have hmono : ((insDist s_qs τ).toOuterMeasure
            {s | C_inv * (n : ℝ) < (kendallTau s.l s.l' : ℝ)}).toReal ≤
            ((insDist s_qs τ).toOuterMeasure
              {s | C_thm1 * (n : ℝ) < (kendallTau s.l s.l' : ℝ)}).toReal := by
          rw [insDist_toOuterMeasure_toReal, insDist_toOuterMeasure_toReal]
          refine swapProb_mono fun ω hlt ↦ ?_
          have hC_ge : C_thm1 ≤ C_inv := le_max_left _ _
          have hmul := mul_le_mul_of_nonneg_right hC_ge (Nat.cast_nonneg n)
          linarith
        have ht1 := hthm1 n hn_thm1 s_qs τ hτ_gt_th1
        have hexp_cmp : Real.exp (-c_thm1 * (n : ℝ) ^ (1 / 6 : ℝ)) ≤
            Real.exp (-c_out * (n : ℝ) ^ (1 / 6 : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hle : c_out ≤ c_thm1 := min_le_right _ _
          have hmul := mul_le_mul_of_nonneg_right hle
            (Real.rpow_nonneg (Nat.cast_nonneg n) (1 / 6 : ℝ))
          linarith
        exact (hmono.trans ht1).trans hexp_cmp
  have hsum_enn : pmfExp P (fun res ↦
      (if h : res.swaps.length ≤ t ∧ res.out.Perm (List.finRange n) then
        (insDist (InsState.init hn (listToPerm res.out h.2) res.l')
          (t - res.swaps.length)).map fun s ↦ (s.l, s.l')
      else PMF.pure (l₀, res.l')).toOuterMeasure E) ≤
      P.toOuterMeasure BadQS + ENNReal.ofReal (Real.exp (-c_out * (n : ℝ) ^ (1 / 6 : ℝ))) := by
    calc pmfExp P _ ≤ pmfExp P (fun res ↦ BadQS.indicator (fun _ ↦ (1 : ℝ≥0∞)) res +
            ENNReal.ofReal (Real.exp (-c_out * (n : ℝ) ^ (1 / 6 : ℝ)))) :=
          pmfExp_mono_support P hcond
      _ = 1 * P.toOuterMeasure BadQS +
            ENNReal.ofReal (Real.exp (-c_out * (n : ℝ) ^ (1 / 6 : ℝ))) := by
          rw [pmfExp_add, pmfExp_indicator, pmfExp_const]
      _ = P.toOuterMeasure BadQS +
            ENNReal.ofReal (Real.exp (-c_out * (n : ℝ) ^ (1 / 6 : ℝ))) := by rw [one_mul]
  have hBadQS_le : (P.toOuterMeasure BadQS).toReal ≤ 2 / (n : ℝ) ^ 2 :=
    quicksort_evolving_time_and_inversions_whp hn65 l₀ l'₀
  have hBadQS_ne_top : P.toOuterMeasure BadQS ≠ ⊤ := by
    have hle1 : P.toOuterMeasure BadQS ≤ 1 :=
      calc P.toOuterMeasure BadQS ≤ P.toOuterMeasure Set.univ :=
            P.toOuterMeasure.mono (Set.subset_univ _)
        _ = 1 := by rw [PMF.toOuterMeasure_apply]; simp
    exact ne_of_lt (lt_of_le_of_lt hle1 ENNReal.one_lt_top)
  have htot_enn : pmfExp P (fun res ↦
      (if h : res.swaps.length ≤ t ∧ res.out.Perm (List.finRange n) then
        (insDist (InsState.init hn (listToPerm res.out h.2) res.l')
          (t - res.swaps.length)).map fun s ↦ (s.l, s.l')
      else PMF.pure (l₀, res.l')).toOuterMeasure E) ≤
      ENNReal.ofReal (2 / (n : ℝ) ^ 2 + Real.exp (-c_out * (n : ℝ) ^ (1 / 6 : ℝ))) := by
    refine hsum_enn.trans ?_
    rw [ENNReal.ofReal_add (by positivity) (le_of_lt (Real.exp_pos _))]
    refine add_le_add_left ?_ _
    rw [← ENNReal.ofReal_toReal hBadQS_ne_top]
    exact ENNReal.ofReal_le_ofReal hBadQS_le
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) htot_enn

/-- **Theorem 2 (`thm:faster-conv`, asymptotic w.h.p. form)**:
Matches the definition of *with high probability* in `main.tex:344` (probability tending to `1` as
`n → ∞`): there exist `C_conv, C > 0` such that for every `δ > 0`, for all sufficiently large `n`
and all `t > C_conv * n * Real.log n`, `Pr[I_t > C * n] ≤ δ` under **Algorithm 2**. -/
theorem quick_then_insertion_sort_faster_convergence_whp :
    ∃ (C_conv C : ℝ), 0 < C_conv ∧ 0 < C ∧
      ∀ (δ : ℝ), 0 < δ → ∃ (N₀ : ℕ), 2 ≤ N₀ ∧
        ∀ (n : ℕ) (hn : 2 ≤ n), N₀ ≤ n →
          ∀ (l₀ l'₀ : Equiv.Perm (Fin n)) (t : ℕ),
            C_conv * (n : ℝ) * Real.log (n : ℝ) < (t : ℝ) →
            ((quickThenInsertionSortDist hn l₀ l'₀ t).toOuterMeasure
                {p | C * (n : ℝ) < (kendallTau p.1 p.2 : ℝ)}).toReal ≤ δ := by
  obtain ⟨C_conv, C, c₁, hC_conv, hC, hc₁, N₁, hN₁, hquant⟩ :=
    quick_then_insertion_sort_faster_convergence
  refine ⟨C_conv, C, hC_conv, hC, fun δ hδ ↦ ?_⟩
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt (4 / δ)
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt ((2 / (c₁ * δ)) ^ (6 : ℕ))
  refine ⟨max (max N₁ M₁) M₂, by omega, fun n hn hn_ge l₀ l'₀ t ht ↦ ?_⟩
  have hnN1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_ge
  have hnM1 : M₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_ge
  have hnM2 : M₂ ≤ n := le_trans (le_max_right _ _) hn_ge
  have h1 := hquant n hn hnN1 l₀ l'₀ t ht
  have hterm1 : 2 / (n : ℝ) ^ 2 ≤ δ / 2 := by
    have hn_gt : 4 / δ < (n : ℝ) := lt_of_lt_of_le hM₁ (by exact_mod_cast hnM1)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h4 : 4 < δ * (n : ℝ) := by rwa [div_lt_iff₀ hδ, mul_comm] at hn_gt
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
    nlinarith
  have hterm2 : Real.exp (-c₁ * (n : ℝ) ^ (1 / 6 : ℝ)) ≤ δ / 2 := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hu_ge : 2 / (c₁ * δ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) := by
      by_contra hlt
      push Not at hlt
      have hpow : ((n : ℝ) ^ (1 / 6 : ℝ)) ^ (6 : ℕ) < (2 / (c₁ * δ)) ^ (6 : ℕ) :=
        pow_lt_pow_left₀ hlt (Real.rpow_nonneg hn0 _) (by norm_num)
      have h6 : ((n : ℝ) ^ (1 / 6 : ℝ)) ^ (6 : ℕ) = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
      rw [h6] at hpow
      have hM2n : (M₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnM2
      linarith
    have hcu : 2 / δ ≤ c₁ * (n : ℝ) ^ (1 / 6 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hu_ge (le_of_lt hc₁)
      have h2 : c₁ * (2 / (c₁ * δ)) = 2 / δ := by field_simp
      linarith
    have hexp_ge : 2 / δ ≤ Real.exp (c₁ * (n : ℝ) ^ (1 / 6 : ℝ)) :=
      hcu.trans (by linarith [Real.add_one_le_exp (c₁ * (n : ℝ) ^ (1 / 6 : ℝ))])
    have hpos_e : 0 < Real.exp (c₁ * (n : ℝ) ^ (1 / 6 : ℝ)) := Real.exp_pos _
    have hrew : Real.exp (-c₁ * (n : ℝ) ^ (1 / 6 : ℝ)) =
        (Real.exp (c₁ * (n : ℝ) ^ (1 / 6 : ℝ)))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hrew]
    have hmul : 2 / δ * (Real.exp (c₁ * (n : ℝ) ^ (1 / 6 : ℝ)))⁻¹ ≤ 1 := by
      calc 2 / δ * (Real.exp (c₁ * (n : ℝ) ^ (1 / 6 : ℝ)))⁻¹
        _ ≤ Real.exp (c₁ * (n : ℝ) ^ (1 / 6 : ℝ)) *
              (Real.exp (c₁ * (n : ℝ) ^ (1 / 6 : ℝ)))⁻¹ :=
            mul_le_mul_of_nonneg_right hexp_ge (le_of_lt (inv_pos.mpr hpos_e))
        _ = 1 := mul_inv_cancel₀ (ne_of_gt hpos_e)
    have hmul2 := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ δ / 2 by positivity)
    have hsimp : δ / 2 * (2 / δ * (Real.exp (c₁ * (n : ℝ) ^ (1 / 6 : ℝ)))⁻¹) =
        (Real.exp (c₁ * (n : ℝ) ^ (1 / 6 : ℝ)))⁻¹ := by field_simp
    linarith
  linarith

end Papers.arxiv_1805_03350
