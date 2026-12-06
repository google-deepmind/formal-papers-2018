module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Li, Cong Fang, Wotao Yin, Zhouchen
   Lin, "Decentralized Accelerated Gradient Methods With Increasing Penalty Parameters",
   arXiv:1810.01053 (updated 2020-08-18), https://arxiv.org/abs/1810.01053. Original paper
   copyright (c) 2018-2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_1810_01053.NonsmoothExtraction

import Mathlib.Analysis.Complex.Exponential

/-!
# Counterexamples to Theorem 3 and Corollary 1 Under Uncoupled Inner Warm-Start

Formalizes concrete 2-agent uniform-network counterexamples showing that both Theorem 3
(`APM.tex` lines 817–827) and Corollary 1 (`APM.tex` lines 832–842, even with the repaired
`1 + log K` harmonic bound) strictly fail under the literal uncoupled warm-start
`IsAPMRawTrajectory` (`z^{k+1,0} = z^{k,T_k}`, Algorithm 2, `APM.tex` line 801), thereby justifying
the coupled sliding-anchor warm-start `IsAPMTrajectory` used in Lemma 11's proof (`APM.tex`
line 1430).

## Main declarations

- `apm_theorem3_raw_warmstart_counterexample`: refutes Theorem 3 under `IsAPMRawTrajectory` at
  horizon `K = 100000` with exact integer `T_k = K (1 - σ₂(W)) = K`.
- `apm_corollary1_raw_warmstart_counterexample`: refutes Corollary 1 (even with `1 + log K`) under
  `IsAPMRawTrajectory` at horizon `K = 1000000` with exact integer
  `T_k = (1 - σ₂(W)) / θ_k = k + 1`.
-/

public section

noncomputable section

open Filter Optimization Set Topology
open scoped NNReal Matrix MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_1810_01053

section RawTrajectoryHelpers

private lemma hilbertSubdiff_norm_pos_fin1 {u q : EuclideanSpace ℝ (Fin 1)}
    (hq : q ∈ hilbertSubdiff (fun v : EuclideanSpace ℝ (Fin 1) ↦ ‖v‖) u) (hu : 0 < u 0) :
    q = WithLp.toLp 2 ![1] := by
  rw [mem_hilbertSubdiff_iff] at hq
  have hn : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ = |v 0| := fun v ↦ by
    rw [PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]
  have hi : ∀ v : EuclideanSpace ℝ (Fin 1), ⟪q, v - u⟫_ℝ = q 0 * (v 0 - u 0) := fun v ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]; simp [mul_comm]
  have h0 := hq 0
  have h2 := hq ((2 : ℝ) • u)
  rw [hn, hn, hi] at h0 h2
  simp only [PiLp.zero_apply, abs_zero, zero_sub, PiLp.smul_apply, smul_eq_mul] at h0 h2
  rw [abs_of_pos hu] at h0
  rw [abs_of_pos hu, abs_of_pos (by linarith : 0 < 2 * u 0)] at h2
  ext j; fin_cases j; simp; nlinarith

private lemma harmonic_sum_le_one_add_log {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.range K, ((k : ℝ) + 1)⁻¹ ≤ 1 + Real.log (K : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  induction m with
  | zero => simp
  | succ r ih =>
    have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have hr2_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) + 1 := by positivity
    have hstep : (((r + 1 : ℕ) : ℝ) + 1)⁻¹ ≤
        Real.log (((r + 1 : ℕ) : ℝ) + 1) - Real.log ((r + 1 : ℕ) : ℝ) := by
      let u : ℝ := (((r + 1 : ℕ) : ℝ) + 1)⁻¹
      have hexp := Real.add_one_le_exp (-u)
      rw [show -u + 1 = ((r + 1 : ℕ) : ℝ) / (((r + 1 : ℕ) : ℝ) + 1) by
        dsimp [u]; field_simp [hr2_pos.ne']; ring] at hexp
      have hlog := Real.log_le_log (div_pos hr1_pos hr2_pos) hexp
      rw [Real.log_exp, Real.log_div hr1_pos.ne' hr2_pos.ne'] at hlog
      dsimp [u] at hlog; linarith
    rw [Finset.sum_range_succ, show ((r + 1 + 1 : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) + 1 by
      push_cast; ring]
    linarith [ih (Nat.succ_pos r)]

private lemma exp_three_halves_le_five : Real.exp (3 / 2 : ℝ) ≤ 5 := by
  have h1 : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
  have hpow : (7 / 8 : ℝ) ^ 12 ≤ Real.exp (-(3 / 2 : ℝ)) :=
    (pow_le_pow_left₀ (by norm_num) h1 12).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)
  rw [Real.exp_neg] at hpow
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < (7 / 8) ^ 12) hpow
  rw [inv_inv, ← inv_pow, show ((7 / 8 : ℝ)⁻¹) = 8 / 7 by norm_num] at hinv
  exact hinv.trans (by norm_num)

private lemma exp_four_thirds_le_four : Real.exp (4 / 3 : ℝ) ≤ 4 := by
  have h1 : (14 / 15 : ℝ) ≤ Real.exp (-(1 / 15 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 15 : ℝ))]
  have hpow : (14 / 15 : ℝ) ^ 20 ≤ Real.exp (-(4 / 3 : ℝ)) :=
    (pow_le_pow_left₀ (by norm_num) h1 20).trans_eq (by rw [← Real.exp_nat_mul]; ring_nf)
  rw [Real.exp_neg] at hpow
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < (14 / 15) ^ 20) hpow
  rw [inv_inv, ← inv_pow, show ((14 / 15 : ℝ)⁻¹) = 15 / 14 by norm_num] at hinv
  exact hinv.trans (by norm_num)

private lemma log_million_lt_18 : Real.log (1000000 : ℝ) < 18 := by
  have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hpow : (1000000 : ℝ) < Real.exp 18 := by
    calc (1000000 : ℝ) < (3 / 2 : ℝ) ^ 36 := by norm_num
      _ ≤ (Real.exp (1 / 2 : ℝ)) ^ 36 := pow_le_pow_left₀ (by norm_num) h1 36
      _ = Real.exp 18 := by rw [← Real.exp_nat_mul]; norm_num
  exact (Real.log_lt_log (by norm_num) hpow).trans_eq (Real.log_exp 18)

private lemma geom_avg_bounds {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    a ^ N ≤ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, a ^ (t + 1) ∧
      (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, a ^ (t + 1) ≤ (1 + a ^ N) / 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlow : (N : ℝ) * a ^ N ≤ ∑ t ∈ Finset.range N, a ^ (t + 1) := by
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      Finset.sum_le_sum fun t ht ↦ pow_le_pow_of_le_one ha0.le ha1 (Finset.mem_range.mp ht)
  have hpair : ∀ t ∈ Finset.range N, a ^ (t + 1) + a ^ (N - t) ≤ 1 + a ^ N := fun t ht ↦ by
    have ht_lt : t < N := Finset.mem_range.mp ht
    have hprod : 0 ≤ (1 - a ^ (t + 1)) * (1 - a ^ (N - 1 - t)) :=
      mul_nonneg (sub_nonneg.mpr (pow_le_one₀ ha0.le ha1))
        (sub_nonneg.mpr (pow_le_one₀ ha0.le ha1))
    have hpow_add : a ^ (t + 1) * a ^ (N - 1 - t) = a ^ N := by
      rw [← pow_add, show t + 1 + (N - 1 - t) = N by omega]
    have hpow_step : a ^ (N - t) ≤ a ^ (N - 1 - t) :=
      pow_le_pow_of_le_one ha0.le ha1 (by omega)
    nlinarith
  have href : ∑ t ∈ Finset.range N, a ^ (N - t) = ∑ t ∈ Finset.range N, a ^ (t + 1) :=
    (Finset.sum_congr rfl fun t ht ↦ by
      have ht_lt : t < N := Finset.mem_range.mp ht
      rw [show N - t = N - 1 - t + 1 by omega]).trans
      (Finset.sum_range_reflect (fun t ↦ a ^ (t + 1)) N)
  have hsum_pair := Finset.sum_le_sum hpair
  rw [Finset.sum_add_distrib, href, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_pair
  exact ⟨(le_inv_mul_iff₀ hN_pos).mpr (by linarith), (inv_mul_le_iff₀ hN_pos).mpr (by linarith)⟩

private lemma raw_step_bounds_succ (k' : ℕ) {u v yVal avg_a aT : ℝ}
    (haT_pos : 0 < aT) (haT_le1 : aT ≤ 1)
    (havg_ge : aT ≤ avg_a) (havg_le : avg_a ≤ (1 + aT) / 2)
    (haT_lb0 : k' = 0 → (1 / 5 : ℝ) ≤ aT)
    (haT_lbS : ∀ k'', k' = k'' + 1 → (1 / 4 : ℝ) ≤ aT)
    (huv : |u - v| ≤ 7 / ((k' : ℝ) + 2))
    (hy_bd : |yVal - u| ≤ ((k' : ℝ) / ((k' : ℝ) + 2)) * (10 / ((k' : ℝ) + 1))) :
    let zStar : ℝ := yVal - (((k' + 1 : ℕ) : ℝ) + 2)⁻¹
    let uNext : ℝ := zStar + avg_a * (v - zStar)
    let vNext : ℝ := zStar + aT * (v - zStar)
    |u - uNext| ≤ 10 / (((k' + 1 : ℕ) : ℝ) + 1) ∧
      |uNext - vNext| ≤ 7 / (((k' + 1 : ℕ) : ℝ) + 2) := by
  dsimp only
  let n : ℝ := (k' : ℝ)
  have hn0 : 0 ≤ n := Nat.cast_nonneg k'
  let zStar : ℝ := yVal - (((k' + 1 : ℕ) : ℝ) + 2)⁻¹
  let uNext : ℝ := zStar + avg_a * (v - zStar)
  let vNext : ℝ := zStar + aT * (v - zStar)
  let zx : ℝ := (n / (n + 2)) * (10 / (n + 1)) + 1 / (n + 3)
  have havg_le1 : avg_a ≤ 1 := havg_le.trans (by linarith)
  have havg_nn : 0 ≤ avg_a := haT_pos.le.trans havg_ge
  have hdiff_u : uNext - u = avg_a * (v - u) + (1 - avg_a) * (zStar - u) := by
    dsimp [uNext]; ring
  have hdiff_uv : uNext - vNext = (avg_a - aT) * (v - zStar) := by
    dsimp [uNext, vNext]; ring
  have hzx_bd : |zStar - u| ≤ zx := by
    have hinv_eq : (((k' + 1 : ℕ) : ℝ) + 2)⁻¹ = 1 / (n + 3) := by
      dsimp [n]; push_cast; ring
    calc |zStar - u| = |(yVal - u) - (((k' + 1 : ℕ) : ℝ) + 2)⁻¹| := by
          dsimp [zStar]; ring_nf
      _ ≤ |yVal - u| + |(((k' + 1 : ℕ) : ℝ) + 2)⁻¹| := abs_sub _ _
      _ ≤ (n / (n + 2)) * (10 / (n + 1)) + 1 / (n + 3) := by
          rw [hinv_eq, abs_of_pos (by positivity : (0 : ℝ) < 1 / (n + 3))]
          exact add_le_add hy_bd le_rfl
  have huv_bd : |v - u| ≤ 7 / (n + 2) := by rw [abs_sub_comm]; exact huv
  have hvu_diff_bd : |uNext - u| ≤ avg_a * (7 / (n + 2)) + (1 - avg_a) * zx := by
    calc |uNext - u| = |avg_a * (v - u) + (1 - avg_a) * (zStar - u)| := by rw [hdiff_u]
      _ ≤ |avg_a * (v - u)| + |(1 - avg_a) * (zStar - u)| := abs_add_le _ _
      _ = avg_a * |v - u| + (1 - avg_a) * |zStar - u| := by
          simp only [abs_mul, abs_of_nonneg havg_nn, abs_of_nonneg (sub_nonneg.mpr havg_le1)]
      _ ≤ avg_a * (7 / (n + 2)) + (1 - avg_a) * zx :=
          add_le_add (mul_le_mul_of_nonneg_left huv_bd havg_nn)
            (mul_le_mul_of_nonneg_left hzx_bd (sub_nonneg.mpr havg_le1))
  have hv_zStar_bd : |v - zStar| ≤ 7 / (n + 2) + zx := by
    calc |v - zStar| = |(v - u) - (zStar - u)| := by ring_nf
      _ ≤ |v - u| + |zStar - u| := abs_sub _ _
      _ ≤ 7 / (n + 2) + zx := add_le_add huv_bd hzx_bd
  cases k' with
  | zero =>
    have haT_lb : (1 / 5 : ℝ) ≤ aT := haT_lb0 rfl
    have hn_zero : n = 0 := by simp [n]
    have hzx0 : zx = 1 / 3 := by dsimp [zx]; rw [hn_zero]; norm_num
    have h7_0 : (7 : ℝ) / (n + 2) = 7 / 2 := by rw [hn_zero]; norm_num
    have h10_0 : (10 : ℝ) / (((0 + 1 : ℕ) : ℝ) + 1) = 5 := by norm_num
    have h7_next : (7 : ℝ) / (((0 + 1 : ℕ) : ℝ) + 2) = 7 / 3 := by norm_num
    have h_u_step : |u - uNext| ≤ 10 / (((0 + 1 : ℕ) : ℝ) + 1) := by
      rw [abs_sub_comm, h10_0]; nlinarith
    have h_uv_step : |uNext - vNext| ≤ 7 / (((0 + 1 : ℕ) : ℝ) + 2) := by
      rw [h7_next, hdiff_uv, abs_mul, abs_of_nonneg (sub_nonneg.mpr havg_ge)]
      have hdiff_le : avg_a - aT ≤ 2 / 5 := by linarith
      have hsum_bd : |v - zStar| ≤ 23 / 6 := by linarith
      nlinarith [abs_nonneg (v - zStar)]
    exact ⟨h_u_step, h_uv_step⟩
  | succ k'' =>
    have haT_lb : (1 / 4 : ℝ) ≤ aT := haT_lbS k'' rfl
    have havg_ge_quarter : (1 / 4 : ℝ) ≤ avg_a := haT_lb.trans havg_ge
    have h_u_step : |u - uNext| ≤ 10 / (((k'' + 1 + 1 : ℕ) : ℝ) + 1) := by
      have hrhs_eq : 10 / (((k'' + 1 + 1 : ℕ) : ℝ) + 1) = 10 / (n + 2) := by
        dsimp [n]; push_cast; ring
      rw [abs_sub_comm, hrhs_eq]
      have hquarter_bd : (1 / 4 : ℝ) * (7 / (n + 2)) + (3 / 4 : ℝ) * zx ≤ 10 / (n + 2) := by
        rw [← sub_nonneg]
        have hid : 10 / (n + 2) - ((1 / 4 : ℝ) * (7 / (n + 2)) + (3 / 4 : ℝ) * zx) =
            (3 / 4 : ℝ) * (11 * n + 31) / ((n + 1) * (n + 2) * (n + 3)) := by
          dsimp [zx]
          field_simp [(by positivity : n + 1 ≠ 0), (by positivity : n + 2 ≠ 0),
            (by positivity : n + 3 ≠ 0)]
          ring
        rw [hid]; positivity
      have hlin_comb : avg_a * (7 / (n + 2)) + (1 - avg_a) * zx =
          ((4 * avg_a - 1) / 3) * (7 / (n + 2)) +
            ((4 - 4 * avg_a) / 3) * ((1 / 4 : ℝ) * (7 / (n + 2)) + (3 / 4 : ℝ) * zx) := by
        ring
      have h7_le : 7 / (n + 2) ≤ 10 / (n + 2) :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      calc |uNext - u| ≤ avg_a * (7 / (n + 2)) + (1 - avg_a) * zx := hvu_diff_bd
        _ = ((4 * avg_a - 1) / 3) * (7 / (n + 2)) +
              ((4 - 4 * avg_a) / 3) * ((1 / 4 : ℝ) * (7 / (n + 2)) + (3 / 4 : ℝ) * zx) :=
            hlin_comb
        _ ≤ ((4 * avg_a - 1) / 3) * (10 / (n + 2)) +
              ((4 - 4 * avg_a) / 3) * (10 / (n + 2)) :=
            add_le_add (mul_le_mul_of_nonneg_left h7_le (by linarith))
              (mul_le_mul_of_nonneg_left hquarter_bd (by linarith))
        _ = 10 / (n + 2) := by ring
    have h_uv_step : |uNext - vNext| ≤ 7 / (((k'' + 1 + 1 : ℕ) : ℝ) + 2) := by
      have hrhs_eq : 7 / (((k'' + 1 + 1 : ℕ) : ℝ) + 2) = 7 / (n + 3) := by
        dsimp [n]; push_cast; ring
      rw [hrhs_eq, hdiff_uv, abs_mul, abs_of_nonneg (sub_nonneg.mpr havg_ge)]
      have hdiff_le : avg_a - aT ≤ 3 / 8 := by linarith
      have hmul : (avg_a - aT) * |v - zStar| ≤ (3 / 8 : ℝ) * (7 / (n + 2) + zx) :=
        mul_le_mul hdiff_le hv_zStar_bd (abs_nonneg _) (by norm_num)
      have hquad : (3 / 8 : ℝ) * (7 / (n + 2) + zx) ≤ 7 / (n + 3) := by
        rw [← sub_nonneg]
        have hid : 7 / (n + 3) - (3 / 8 : ℝ) * (7 / (n + 2) + zx) =
            (53 * (n + 1) * (n + 2) - 3 * (17 * n + 7) * (n + 3)) /
              (8 * (n + 1) * (n + 2) * (n + 3)) := by
          dsimp [zx]
          field_simp [(by positivity : n + 1 ≠ 0), (by positivity : n + 2 ≠ 0),
            (by positivity : n + 3 ≠ 0)]
          ring
        have hnum : 0 ≤ 53 * (n + 1) * (n + 2) - 3 * (17 * n + 7) * (n + 3) := by
          have hsq : 0 ≤ ((4 * n - 15) ^ 2 + 119) / 8 := by positivity
          linarith [show 53 * (n + 1) * (n + 2) - 3 * (17 * n + 7) * (n + 3) =
            ((4 * n - 15) ^ 2 + 119) / 8 by ring]
        rw [hid]
        exact div_nonneg hnum (by positivity)
      exact hmul.trans hquad
    exact ⟨h_u_step, h_uv_step⟩

private lemma apm_raw_trajectory_consensus_lower_bound {K : ℕ} (hK : 1 ≤ K) {x0val : ℝ}
    (hinit : 10 * (1 + Real.log (K : ℝ)) + 11 < x0val)
    {T : ℕ → ℕ} (hT : ∀ k, 1 ≤ T k)
    {η : ℕ → ℝ} (hη : ∀ k, η k * (T k : ℝ) = ((k : ℝ) + 1)⁻¹)
    {x : ℕ → Matrix (Fin 2) (Fin 1) ℝ} {z gh : ℕ → ℕ → Matrix (Fin 2) (Fin 1) ℝ}
    (hx₀ : x 0 = consensusMat 2 (WithLp.toLp 2 ![x0val]))
    (htraj : IsAPMRawTrajectory (fun _ _ ↦ 0)
      (fun (_ : Fin 2) (u : EuclideanSpace ℝ (Fin 1)) ↦ ‖u‖)
      ((1 / 2 : ℝ) • Matrix.of (fun _ _ ↦ 1)) 1 1 (fun k ↦ (k + 1 : ℝ)⁻¹)
      (fun k ↦ (k + 1 : ℝ)⁻¹) η T x z gh) :
    ∃ u : ℝ, x K = consensusMat 2 (WithLp.toLp 2 ![u]) ∧
      x0val - 10 * (1 + Real.log (K : ℝ)) ≤ u := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • Matrix.of (fun _ _ ↦ 1)
  let g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  let h : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ u ↦ ‖u‖
  let θ : ℕ → ℝ := fun k ↦ (k + 1 : ℝ)⁻¹
  obtain ⟨hg, _⟩ := isGossipWeightMatrix_two_agent_uniform
  rw [isAPMRawTrajectory_iff] at htraj
  rcases htraj with ⟨hz00, hstep_all⟩
  have hind : ∀ k ≤ K, ∃ u v : ℝ,
      x k = consensusMat 2 (WithLp.toLp 2 ![u]) ∧
      z k 0 = consensusMat 2 (WithLp.toLp 2 ![v]) ∧
      |u - v| ≤ 7 / ((k : ℝ) + 1) ∧
      x0val - 10 * ∑ j ∈ Finset.range k, ((j : ℝ) + 1)⁻¹ ≤ u ∧
      (∀ hk1 : 1 ≤ k, ∃ uPrev : ℝ,
        x (k - 1) = consensusMat 2 (WithLp.toLp 2 ![uPrev]) ∧ |uPrev - u| ≤ 10 / (k : ℝ)) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨x0val, x0val, hx₀, ?_, ?_, ?_, fun h0 ↦ by omega⟩
      · rw [hz00, hx₀]
      · norm_num
      · simp
    | succ k ih =>
      obtain ⟨u, v, hxk, hzk0, huv, hu_lb, hu_prev⟩ := ih (Nat.le_of_succ_le hk)
      have hk_lt : k < K := hk
      have hharm_k : ∑ j ∈ Finset.range k, ((j : ℝ) + 1)⁻¹ ≤ 1 + Real.log (K : ℝ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk_lt.le)
          fun _ _ _ ↦ by positivity).trans (harmonic_sum_le_one_add_log hK)
      have hu_gt11 : 11 < u := by linarith
      have hv_pos : 0 < v := by
        have h7 : |u - v| ≤ 7 := huv.trans (div_le_self (by norm_num) (by linarith))
        linarith [(abs_sub_le_iff.mp h7).1]
      obtain ⟨yVal, hy_eq, hy_bd⟩ : ∃ yVal : ℝ,
          apmExtrap θ x k = consensusMat 2 (WithLp.toLp 2 ![yVal]) ∧
          |yVal - u| ≤ match k with
            | 0 => 0
            | k' + 1 => ((k' : ℝ) / ((k' : ℝ) + 2)) * (10 / ((k' : ℝ) + 1)) := by
        cases k with
        | zero =>
          refine ⟨u, ?_, by simp⟩
          rw [apmExtrap_zero, hxk]
        | succ k' =>
          obtain ⟨uPrev, hxPrev, hPrev_diff⟩ := hu_prev (by omega)
          let c : ℝ := (k' : ℝ) / ((k' : ℝ) + 2)
          have hc_eq : θ (k' + 1) * (1 - θ k') / θ k' = c := by
            dsimp [θ, c]
            have h1 : (k' : ℝ) + 1 ≠ 0 := by positivity
            have h2 : (k' : ℝ) + 1 + 1 ≠ 0 := by positivity
            field_simp [h1, h2]
            push_cast; ring
          refine ⟨u + c * (u - uPrev), ?_, ?_⟩
          · rw [Nat.add_sub_cancel] at hxPrev
            rw [apmExtrap_succ, hxk, hxPrev, hc_eq]
            ext i j; simp [consensusMat_apply]
          · have hsub : u + c * (u - uPrev) - u = c * (u - uPrev) := by ring
            rw [hsub, abs_mul, abs_of_nonneg (by dsimp [c]; positivity), abs_sub_comm u uPrev]
            simpa [Nat.cast_succ] using
              mul_le_mul_of_nonneg_left hPrev_diff (by dsimp [c]; positivity)
      let zStar : ℝ := yVal - ((k : ℝ) + 2)⁻¹
      have hzStar_pos : 0 < zStar := by
        have hyu10 : |yVal - u| ≤ 10 := by
          cases k with
          | zero => linarith [hy_bd]
          | succ k' =>
            dsimp only at hy_bd
            have hk' : (0 : ℝ) ≤ k' := Nat.cast_nonneg k'
            have hc1 : (k' : ℝ) / ((k' : ℝ) + 2) ≤ 1 :=
              (div_le_one (by positivity)).mpr (by linarith)
            have hc2 : 10 / ((k' : ℝ) + 1) ≤ 10 := div_le_self (by norm_num) (by linarith)
            have hm := mul_le_mul hc1 hc2 (by positivity) (by norm_num)
            exact hy_bd.trans (hm.trans_eq (one_mul 10))
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hinv_half : ((k : ℝ) + 2)⁻¹ ≤ (2 : ℝ)⁻¹ :=
          inv_anti₀ (by norm_num) (by linarith)
        linarith [(abs_sub_le_iff.mp hyu10).2]
      have hTk1 : 1 ≤ T k := hT k
      have hTk_pos : (0 : ℝ) < T k := Nat.cast_pos.mpr hTk1
      have hηk_pos : 0 < η k := by
        have hmul := hη k
        have hpos : 0 < η k * (T k : ℝ) := by rw [hmul]; positivity
        exact pos_of_mul_pos_left hpos hTk_pos.le
      let a : ℝ := (1 + η k * ((k : ℝ) + 2))⁻¹
      have ha_pos : 0 < a := by dsimp [a]; positivity
      have ha_lt1 : a < 1 := by
        dsimp [a]
        exact inv_lt_one_of_one_lt₀
          (by linarith [mul_pos hηk_pos (by positivity : (0 : ℝ) < k + 2)])
      have hs0 : apmSmoothPenGrad 1 (θ k) W g (apmExtrap θ x k) = 0 := by
        rw [hy_eq, apmSmoothPenGrad_apply,
          gossipSqrt_mul_consensusMat hg.isNetworkWeightMatrix, Matrix.mul_zero, smul_zero,
          add_zero]
        ext i j; simp [aggSmoothGrad_def, g]
      obtain ⟨_, hzNext0, hinner, hxNext⟩ := hstep_all k
      have hz_formula : ∀ t ≤ T k,
          z k t = consensusMat 2 (WithLp.toLp 2 ![zStar + a ^ t * (v - zStar)]) := by
        intro t ht
        induction t with
        | zero => simp [hzk0]
        | succ t iht =>
          have ht_lt : t < T k := ht
          have hzt := iht (Nat.le_of_succ_le ht)
          obtain ⟨hsub_t, hstep_t⟩ := hinner t ht_lt
          rw [isAggSubgrad_iff] at hsub_t
          have ha_t_pos : 0 < a ^ t := pow_pos ha_pos t
          have ha_t_le1 : a ^ t ≤ 1 := pow_le_one₀ ha_pos.le ha_lt1.le
          have hzt_val_pos : 0 < zStar + a ^ t * (v - zStar) := by
            have hconv : zStar + a ^ t * (v - zStar) = (1 - a ^ t) * zStar + a ^ t * v := by ring
            rw [hconv]
            exact add_pos_of_nonneg_of_pos
              (mul_nonneg (sub_nonneg.mpr ha_t_le1) hzStar_pos.le) (mul_pos ha_t_pos hv_pos)
          have hgh_t : gh k t = consensusMat 2 (WithLp.toLp 2 ![1]) := by
            ext i j; fin_cases j
            have hpos_i : 0 < agentRow (z k t) i 0 := by
              rw [hzt]; simp [hzt_val_pos]
            exact congrArg (fun q : EuclideanSpace ℝ (Fin 1) ↦ q 0)
              (hilbertSubdiff_norm_pos_fin1 (hsub_t i) hpos_i)
          rw [hstep_t, hs0, hy_eq, hzt, hgh_t, apmInnerStep_def]
          ext i j; fin_cases j
          simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul, add_zero,
            consensusMat_apply]
          have hθk_inv : (1 : ℝ) / θ k = (k : ℝ) + 1 := by dsimp [θ]; rw [one_div, inv_inv]
          have hden_ne : (1 : ℝ) + 1 / θ k + (η k)⁻¹ ≠ 0 := by
            have : 0 < θ k := by dsimp [θ]; positivity
            positivity
          have h1a_ne : 1 + η k * ((k : ℝ) + 2) ≠ 0 := by positivity
          rw [hθk_inv, show a ^ (t + 1) = a ^ t * a by rw [pow_succ]]
          dsimp [a, zStar]
          field_simp [hηk_pos.ne', hden_ne, h1a_ne]
          ring
      let avg_a : ℝ := (T k : ℝ)⁻¹ * ∑ t ∈ Finset.range (T k), a ^ (t + 1)
      let vNext : ℝ := zStar + a ^ T k * (v - zStar)
      let uNext : ℝ := zStar + avg_a * (v - zStar)
      have hvNext_eq : z (k + 1) 0 = consensusMat 2 (WithLp.toLp 2 ![vNext]) := by
        rw [hzNext0, hz_formula (T k) le_rfl]
      have huNext_eq : x (k + 1) = consensusMat 2 (WithLp.toLp 2 ![uNext]) := by
        rw [hxNext]
        ext i j
        have hj : j = 0 := Subsingleton.elim j 0
        subst hj
        simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
        have hsum_t : ∑ t ∈ Finset.range (T k), z k (t + 1) i 0 =
            ∑ t ∈ Finset.range (T k), (zStar + a ^ (t + 1) * (v - zStar)) := by
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          rw [hz_formula (t + 1) (Finset.mem_range.mp ht)]
          simp [consensusMat_apply]
        rw [hsum_t, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.sum_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hTk_pos.ne', one_mul,
          ← mul_assoc]
        simp [consensusMat_apply, uNext, avg_a]
      obtain ⟨havg_ge, havg_le⟩ := geom_avg_bounds ha_pos ha_lt1.le hTk1
      have haT_pos : 0 < a ^ T k := pow_pos ha_pos _
      have haT_le1 : a ^ T k ≤ 1 := pow_le_one₀ ha_pos.le ha_lt1.le
      have havg_le1 : avg_a ≤ 1 := havg_le.trans (by linarith)
      have hdiff_u : uNext - u = avg_a * (v - u) + (1 - avg_a) * (zStar - u) := by
        dsimp [uNext]; ring
      have hdiff_uv : uNext - vNext = (avg_a - a ^ T k) * (v - zStar) := by
        dsimp [uNext, vNext]; ring
      have haT_exp_lb : (Real.exp (((k : ℝ) + 2) / ((k : ℝ) + 1)))⁻¹ ≤ a ^ T k := by
        let r : ℝ := η k * ((k : ℝ) + 2)
        have hpow_le : (1 + r) ^ T k ≤ Real.exp (((k : ℝ) + 2) / ((k : ℝ) + 1)) := by
          calc (1 + r) ^ T k ≤ (Real.exp r) ^ T k :=
                pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp r]) (T k)
            _ = Real.exp ((T k : ℝ) * r) := (Real.exp_nat_mul r (T k)).symm
            _ = Real.exp (((k : ℝ) + 2) / ((k : ℝ) + 1)) := by
                congr 1; dsimp [r]
                calc (T k : ℝ) * (η k * ((k : ℝ) + 2)) = (η k * (T k : ℝ)) * ((k : ℝ) + 2) := by
                      ring
                  _ = ((k : ℝ) + 1)⁻¹ * ((k : ℝ) + 2) := by rw [hη k]
                  _ = ((k : ℝ) + 2) / ((k : ℝ) + 1) := by ring
        have hinv := inv_anti₀ (by positivity : 0 < (1 + r) ^ T k) hpow_le
        rwa [← inv_pow] at hinv
      have hbounds_next :
          |u - uNext| ≤ 10 / ((k : ℝ) + 1) ∧ |uNext - vNext| ≤ 7 / ((k : ℝ) + 2) := by
        cases k with
        | zero =>
          have hvu0 : v = u := by
            have hm :
                consensusMat 2 (WithLp.toLp 2 ![v]) = consensusMat 2 (WithLp.toLp 2 ![u]) := by
              rw [← hzk0, hz00, hxk]
            simpa [consensusMat_apply] using
              congrArg (fun M : Matrix (Fin 2) (Fin 1) ℝ ↦ M 0 0) hm
          have hzx0 : |zStar - u| ≤ 1 / 2 := by
            have hy0 : yVal = u := by
              have hm : consensusMat 2 (WithLp.toLp 2 ![yVal]) =
                  consensusMat 2 (WithLp.toLp 2 ![u]) := by
                rw [← hy_eq, apmExtrap_zero, hxk]
              simpa [consensusMat_apply] using
                congrArg (fun M : Matrix (Fin 2) (Fin 1) ℝ ↦ M 0 0) hm
            dsimp [zStar]; rw [hy0]; norm_num
          have h1 : |u - uNext| ≤ 10 / ((0 : ℝ) + 1) := by
            rw [abs_sub_comm, hdiff_u, hvu0, sub_self, mul_zero, zero_add, abs_mul,
              abs_of_nonneg (sub_nonneg.mpr havg_le1)]
            have hmul : (1 - avg_a) * |zStar - u| ≤ 1 * (1 / 2) :=
              mul_le_mul (by linarith) hzx0 (abs_nonneg _) (by norm_num)
            linarith
          have h2 : |uNext - vNext| ≤ 7 / ((0 : ℝ) + 2) := by
            rw [hdiff_uv, hvu0, abs_mul, abs_of_nonneg (sub_nonneg.mpr havg_ge), abs_sub_comm]
            have hmul : (avg_a - a ^ T 0) * |zStar - u| ≤ 1 * (1 / 2) :=
              mul_le_mul (by linarith) hzx0 (abs_nonneg _) (by norm_num)
            linarith
          exact ⟨by simpa using h1, by simpa using h2⟩
        | succ k' =>
          dsimp only at hy_bd
          have haT_lb0 : k' = 0 → (1 / 5 : ℝ) ≤ a ^ T (k' + 1) := by
            intro hk0; subst hk0
            have hinv5 : (5 : ℝ)⁻¹ ≤ (Real.exp (3 / 2 : ℝ))⁻¹ :=
              inv_anti₀ (Real.exp_pos _) exp_three_halves_le_five
            have harg : (((0 + 1 : ℕ) : ℝ) + 2) / (((0 + 1 : ℕ) : ℝ) + 1) = 3 / 2 := by norm_num
            exact (by norm_num : (1 / 5 : ℝ) = (5 : ℝ)⁻¹).symm ▸
              hinv5.trans (harg ▸ haT_exp_lb)
          have haT_lbS : ∀ k'', k' = k'' + 1 → (1 / 4 : ℝ) ≤ a ^ T (k' + 1) := by
            intro k'' hk''; subst hk''
            have harg_le : (((k'' + 2 : ℕ) : ℝ) + 2) / (((k'' + 2 : ℕ) : ℝ) + 1) ≤ 4 / 3 := by
              rw [div_le_iff₀ (by positivity)]; push_cast; linarith
            have hinv4 : (4 : ℝ)⁻¹ ≤ (Real.exp (4 / 3 : ℝ))⁻¹ :=
              inv_anti₀ (Real.exp_pos _) exp_four_thirds_le_four
            have hinv_exp : (Real.exp (4 / 3 : ℝ))⁻¹ ≤
                (Real.exp ((((k'' + 2 : ℕ) : ℝ) + 2) / (((k'' + 2 : ℕ) : ℝ) + 1)))⁻¹ :=
              inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr harg_le)
            exact (by norm_num : (1 / 4 : ℝ) = (4 : ℝ)⁻¹).symm ▸
              hinv4.trans (hinv_exp.trans haT_exp_lb)
          have huv' : |u - v| ≤ 7 / ((k' : ℝ) + 2) := by
            refine huv.trans_eq ?_; push_cast; ring
          exact raw_step_bounds_succ k' haT_pos haT_le1 havg_ge havg_le haT_lb0 haT_lbS huv' hy_bd
      refine ⟨uNext, vNext, huNext_eq, hvNext_eq, ?_, ?_, ?_⟩
      · rw [Nat.cast_succ, add_assoc, one_add_one_eq_two]
        exact hbounds_next.2
      · rw [Finset.sum_range_succ, mul_add, sub_add_eq_sub_sub]
        have hu_diff : u - uNext ≤ 10 * ((k : ℝ) + 1)⁻¹ :=
          ((le_abs_self _).trans hbounds_next.1).trans_eq (div_eq_mul_inv 10 ((k : ℝ) + 1))
        linarith
      · intro _
        refine ⟨u, hxk, ?_⟩
        rw [Nat.cast_succ]
        exact hbounds_next.1
  obtain ⟨uK, _, hxK, _, _, huK_lb, _⟩ := hind K le_rfl
  exact ⟨uK, hxK, le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (harmonic_sum_le_one_add_log hK) (by norm_num)) x0val) huK_lb⟩

private noncomputable abbrev rawW : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • Matrix.of (fun _ _ ↦ 1)

private noncomputable abbrev rawF : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0

private noncomputable abbrev rawG :
    Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0

private noncomputable abbrev rawH : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ u ↦ ‖u‖

private noncomputable abbrev rawObj : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun i u ↦ rawF i u + rawH i u

private noncomputable abbrev rawTheta : ℕ → ℝ := fun k ↦ (k + 1 : ℝ)⁻¹

private noncomputable abbrev rawX0 : Matrix (Fin 2) (Fin 1) ℝ :=
  consensusMat 2 (WithLp.toLp 2 ![300])

private lemma raw_warmstart_two_agent_lower_bound {K : ℕ} (hK : 1 ≤ K)
    (hlog : Real.log (K : ℝ) < 18) {T : ℕ → ℕ} (hT : ∀ k, 1 ≤ T k)
    {η : ℕ → ℝ} (hη : ∀ k, η k * (T k : ℝ) = ((k : ℝ) + 1)⁻¹) :
    IsSmoothStronglyConvexFamily 0 1 rawF rawG ∧
      IsConvexLipschitzFamily 1 rawH ∧
      IsMinOn (distAvgObj rawObj) Set.univ 0 ∧
      (∀ i, ‖agentRow rawX0 i - 0‖ ^ 2 ≤ (300 : ℝ) ^ 2) ∧
      (∀ i, ‖rawG i 0‖ ^ 2 ≤ (0 : ℝ) ^ 2) ∧
      (∃ x z gh, x 0 = rawX0 ∧ IsAPMRawTrajectory rawG rawH rawW 1 1 rawTheta rawTheta η T x z gh) ∧
      ∀ x z gh, x 0 = rawX0 →
        IsAPMRawTrajectory rawG rawH rawW 1 1 rawTheta rawTheta η T x z gh →
        (110 : ℝ) ≤ distAvgObj rawObj (rowAvg (x K)) - distAvgObj rawObj 0 := by
  have hn1d : ∀ u : EuclideanSpace ℝ (Fin 1), ‖u‖ = |u 0| := fun u ↦ by
    rw [PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]
  have hf : IsSmoothStronglyConvexFamily 0 1 rawF rawG := by
    refine ⟨le_rfl, zero_le_one, fun _ ↦ ?_,
      fun _ ↦ ⟨zero_le_one, fun _ ↦ ?_, fun _ _ ↦ by simp [rawG]⟩⟩
    · rw [strongConvexOn_zero]; exact convexOn_const 0 convex_univ
    · simpa [rawF, rawG] using hasFDerivAt_const (0 : ℝ) _
  have hh : IsConvexLipschitzFamily 1 rawH :=
    ⟨zero_le_one, fun _ ↦ convexOn_norm convex_univ,
      fun _ u v ↦ by simpa [rawH] using abs_norm_sub_norm_le v u⟩
  have hmin : IsMinOn (distAvgObj rawObj) Set.univ 0 := by
    rw [isMinOn_univ_iff]; intro u; rw [distAvgObj_apply, distAvgObj_apply]
    simp only [rawObj, rawF, rawH, zero_add, norm_zero, Finset.sum_const_zero, mul_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hx₀_bd : ∀ i : Fin 2, ‖agentRow rawX0 i - 0‖ ^ 2 ≤ (300 : ℝ) ^ 2 := fun i ↦ by
    simp [rawX0, hn1d]
  refine ⟨hf, hh, hmin, hx₀_bd, fun _ ↦ by simp [rawG],
    exists_isAPMRawTrajectory rawG hh rawW 1 1 rawTheta rawTheta η hT rawX0,
    fun x z gh hx₀_eq htraj ↦ ?_⟩
  obtain ⟨u, hxK, hu_lb⟩ :=
    apm_raw_trajectory_consensus_lower_bound hK (by linarith) hT hη hx₀_eq htraj
  have havg : rowAvg (x K) = WithLp.toLp 2 ![u] := by
    ext j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    rw [rowAvg_apply, hxK]
    simp [consensusMat_apply]
  have hu_pos : 0 < u := by linarith
  rw [havg, distAvgObj_apply, distAvgObj_apply]
  simp only [rawObj, rawF, rawH, zero_add, hn1d, PiLp.zero_apply, abs_zero,
    Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, abs_of_pos hu_pos]
  linarith

end RawTrajectoryHelpers

/-- Counterexample refuting Theorem 3 under the literal uncoupled warm-start `IsAPMRawTrajectory`
(`z^{k+1,0} = z^{k,T_k}`, `APM.tex` line 801): on the 2-agent uniform network (`σ₂(W) = 0`), with
`f = 0`, `h_i(u) = ‖u‖` (`L = M = β₀ = 1`), `xStar₀ = 0`, `R₁ = 300`, `R₂ = 0`, `K = 100000`,
`x₀ = consensusMat 2 ![300]`, exact `T_k = K (1 - σ₂(W)) = K`, and
`η_k = θ_k / (K M √(1 - σ₂(W)))`, every valid `IsAPMRawTrajectory` strictly violates Theorem 3's
objective suboptimality bound at `x K`. -/
theorem apm_theorem3_raw_warmstart_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let W : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • Matrix.of (fun _ _ ↦ 1)
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
    let g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let h : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ u ↦ ‖u‖
    let F : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i u ↦ f i u + h i u
    let L : ℝ := 1
    let M : ℝ := 1
    let β₀ : ℝ := 1
    let R₁ : ℝ := 300
    let R₂ : ℝ := 0
    let K : ℕ := 100000
    let θ : ℕ → ℝ := fun k ↦ (k + 1 : ℝ)⁻¹
    let T : ℕ → ℕ := fun _ ↦ K
    let η : ℕ → ℝ := fun k ↦ θ k / (K : ℝ)
    let x₀ : Matrix (Fin 2) (Fin 1) ℝ := consensusMat 2 (WithLp.toLp 2 ![300])
    ∃ hg : IsGossipWeightMatrix G W (by decide),
      let σ₂ := secondSingularValue hg.isNetworkWeightMatrix.1 (by decide)
      β₀ = max M L / Real.sqrt (1 - σ₂) ∧
      IsSmoothStronglyConvexFamily 0 L f g ∧
      IsConvexLipschitzFamily M h ∧
      IsMinOn (distAvgObj F) Set.univ 0 ∧
      1 ≤ R₁ ∧ 0 ≤ R₂ ∧ 1 ≤ K ∧
      (∀ i, ‖agentRow x₀ i - 0‖ ^ 2 ≤ R₁ ^ 2) ∧
      (∀ i, ‖g i 0‖ ^ 2 ≤ R₂ ^ 2) ∧
      (∀ k, (T k : ℝ) = (K : ℝ) * (1 - σ₂)) ∧
      (∀ k, η k = θ k / ((K : ℝ) * M * Real.sqrt (1 - σ₂))) ∧
      (∀ k, θ k / (η k * (T k : ℝ)) = M / Real.sqrt (1 - σ₂)) ∧
      (∀ k, η k / θ k ≤ 1 / ((K : ℝ) * M * Real.sqrt (1 - σ₂))) ∧
      (∃ x z gh, x 0 = x₀ ∧ IsAPMRawTrajectory g h W L β₀ θ θ η T x z gh) ∧
      ∀ x z gh, x 0 = x₀ → IsAPMRawTrajectory g h W L β₀ θ θ η T x z gh →
        (β₀ / (K : ℝ)) * (31 + 8 / ((K : ℝ) * Real.sqrt (1 - σ₂))) * (R₁ + R₂ / L) ^ 2 <
          distAvgObj F (rowAvg (x K)) - distAvgObj F 0 := by
  dsimp only
  obtain ⟨hg, hσ₂⟩ := isGossipWeightMatrix_two_agent_uniform
  have hlog : Real.log (100000 : ℝ) < 18 :=
    (Real.log_le_log (by norm_num) (by norm_num : (100000 : ℝ) ≤ 1000000)).trans_lt
      log_million_lt_18
  obtain ⟨hf, hh, hmin, hx₀, hg₀, hex, hlb⟩ :=
    raw_warmstart_two_agent_lower_bound (K := 100000) (by norm_num) hlog
      (T := fun _ ↦ 100000) (fun _ ↦ by norm_num)
      (η := fun k ↦ (k + 1 : ℝ)⁻¹ / (100000 : ℝ)) (fun k ↦ by ring)
  refine ⟨hg, by rw [hσ₂]; norm_num, hf, hh, hmin, by norm_num, le_rfl, by norm_num, hx₀, hg₀,
    fun _ ↦ by rw [hσ₂]; norm_num,
    fun k ↦ by rw [hσ₂, sub_zero, Real.sqrt_one]; simp,
    fun k ↦ by
      rw [hσ₂, sub_zero, Real.sqrt_one]
      have hk1 : ((k : ℝ) + 1)⁻¹ ≠ 0 := by positivity
      simp; field_simp [hk1],
    fun k ↦ by
      rw [hσ₂, sub_zero, Real.sqrt_one]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      exact le_of_eq (by field_simp [hk1]),
    hex, fun x z gh hx₀_eq htr ↦ ?_⟩
  have h110 := hlb x z gh hx₀_eq htr
  rw [hσ₂, sub_zero, Real.sqrt_one]; norm_num at *; linarith

/-- Counterexample refuting Corollary 1 (even with the repaired `1 + log K` harmonic bound) under
the literal uncoupled warm-start `IsAPMRawTrajectory` (`z^{k+1,0} = z^{k,T_k}`, `APM.tex` line 801):
on the 2-agent uniform network (`σ₂(W) = 0`), with `f = 0`, `h_i(u) = ‖u‖` (`L = M = β₀ = 1`),
`xStar₀ = 0`, `R₁ = 300`, `R₂ = 0`, `K = 1000000`, `x₀ = consensusMat 2 ![300]`, exact
`T_k = (1 - σ₂(W)) / θ_k = k + 1`, and `η_k = θ_k^2 / (M √(1 - σ₂(W)))`, every valid
`IsAPMRawTrajectory` strictly violates both the `1 + log K` and `log K` bounds at `x K`. -/
theorem apm_corollary1_raw_warmstart_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let W : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • Matrix.of (fun _ _ ↦ 1)
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
    let g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let h : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ u ↦ ‖u‖
    let F : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i u ↦ f i u + h i u
    let L : ℝ := 1
    let M : ℝ := 1
    let β₀ : ℝ := 1
    let R₁ : ℝ := 300
    let R₂ : ℝ := 0
    let K : ℕ := 1000000
    let θ : ℕ → ℝ := fun k ↦ (k + 1 : ℝ)⁻¹
    let T : ℕ → ℕ := fun k ↦ k + 1
    let η : ℕ → ℝ := fun k ↦ θ k ^ 2
    let x₀ : Matrix (Fin 2) (Fin 1) ℝ := consensusMat 2 (WithLp.toLp 2 ![300])
    ∃ hg : IsGossipWeightMatrix G W (by decide),
      let σ₂ := secondSingularValue hg.isNetworkWeightMatrix.1 (by decide)
      β₀ = max M L / Real.sqrt (1 - σ₂) ∧
      IsSmoothStronglyConvexFamily 0 L f g ∧
      IsConvexLipschitzFamily M h ∧
      IsMinOn (distAvgObj F) Set.univ 0 ∧
      1 ≤ R₁ ∧ 0 ≤ R₂ ∧ 1 ≤ K ∧
      (∀ i, ‖agentRow x₀ i - 0‖ ^ 2 ≤ R₁ ^ 2) ∧
      (∀ i, ‖g i 0‖ ^ 2 ≤ R₂ ^ 2) ∧
      (∀ k, (T k : ℝ) = (1 - σ₂) / θ k) ∧
      (∀ k, η k = θ k ^ 2 / (M * Real.sqrt (1 - σ₂))) ∧
      (∀ k, θ k / (η k * (T k : ℝ)) = M / Real.sqrt (1 - σ₂)) ∧
      (∀ k, (1 - σ₂) / θ k ≤ (T k : ℝ)) ∧
      (∃ x z gh, x 0 = x₀ ∧ IsAPMRawTrajectory g h W L β₀ θ θ η T x z gh) ∧
      ∀ x z gh, x 0 = x₀ → IsAPMRawTrajectory g h W L β₀ θ θ η T x z gh →
        (β₀ * (1 + Real.log (K : ℝ)) / (K : ℝ)) *
            (31 + 8 / ((K : ℝ) * Real.sqrt (1 - σ₂))) * (R₁ + R₂ / L) ^ 2 <
          distAvgObj F (rowAvg (x K)) - distAvgObj F 0 := by
  dsimp only
  obtain ⟨hg, hσ₂⟩ := isGossipWeightMatrix_two_agent_uniform
  obtain ⟨hf, hh, hmin, hx₀, hg₀, hex, hlb⟩ :=
    raw_warmstart_two_agent_lower_bound (K := 1000000) (by norm_num) log_million_lt_18
      (T := fun k ↦ k + 1) (fun _ ↦ by omega)
      (η := fun k ↦ ((k + 1 : ℝ)⁻¹) ^ 2)
      (fun k ↦ by
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        rw [Nat.cast_add_one]
        field_simp [hk1])
  refine ⟨hg, by rw [hσ₂]; norm_num, hf, hh, hmin, by norm_num, le_rfl, by norm_num, hx₀, hg₀,
    fun k ↦ by rw [hσ₂]; simp,
    fun k ↦ by rw [hσ₂, sub_zero, Real.sqrt_one]; simp,
    fun k ↦ by
      rw [hσ₂, sub_zero, Real.sqrt_one]
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      simp; field_simp [hk1],
    fun k ↦ by rw [hσ₂]; simp,
    hex, fun x z gh hx₀_eq htr ↦ ?_⟩
  have h110 := hlb x z gh hx₀_eq htr
  have hrhs_lt : (1 * (1 + Real.log (1000000 : ℝ)) / (1000000 : ℝ)) *
      (31 + 8 / ((1000000 : ℝ) * 1)) * ((300 : ℝ) + 0 / 1) ^ 2 < 110 := by
    have hlog := log_million_lt_18
    norm_num; linarith
  rw [hσ₂, sub_zero, Real.sqrt_one]
  exact hrhs_lt.trans_le h110

end Papers.arxiv_1810_01053
