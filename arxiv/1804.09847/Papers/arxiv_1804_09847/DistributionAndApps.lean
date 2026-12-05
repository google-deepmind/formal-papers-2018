module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allysa Lumley, "Complex Moments and the
   distribution of Values of $L(1,\chi_D)$ over Function Fields with Applications to Class
   Numbers", arXiv:1804.09847, https://arxiv.org/abs/1804.09847, DOI:
   https://doi.org/10.1112/S0025579318000396. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1804_09847.DistributionAndAppsCore

/-!
# Distribution of $L(1, \chi_D)$ and Class-Number Tail Applications

This module formalizes `Theorem 1.2` and `Corollary 1.8` of Allysa Lumley,
*Complex Moments and the distribution of Values of $L(1, \chi_D)$ over Function Fields with
Applications to Class Numbers* (`arXiv:1804.09847`, Section 5):

- `distfuncchi_upper` and `distfuncchi_lower`: upper- and lower-tail distribution asymptotics for
  $L(1, \chi_D)$ across $D \in \mathcal{H}_n$ (`|Fq| % 4 = 1`) with the sharp base-$q$ error factor
  $q^\tau (\log_q n)^2 \log_2 n / n$, together with uniform positive-ratio bounds
  (`distfuncchi_upper_ratio_bounds`, `distfuncchi_lower_ratio_bounds`).
- `disthD_upper` and `disthD_lower`: large-$\tau$ tail asymptotics for the quadratic class number
  $h_D$ across $D \in \mathcal{H}_{2g+1}$, together with full-range specializations
  (`disthD_upper_all_tau`, `disthD_lower_all_tau`).

All proofs rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_1804_09847

open Complex Filter MeasureTheory Polynomial Set Topology
open scoped BigOperators Real

/-! ### 1. Unified Smooth-Perron Tail Distribution Engine -/

section DistHelpers

variable {Fq : Type*} [Field Fq] [Finite Fq]

/-- Case A (`1 ≤ τ ≤ τ₁`) of `distfuncchi_generic`, using the fixed vertical line `c = 3`. -/
private lemma distfuncchi_small_tau
    {f : Fq[X] → ℝ} {Y : RandOmega Fq → ℝ} {P : ℝ → ℝ}
    {n N : ℕ} {lam τ₁ τ τ' C_mom C_sh0 B_q C_sm C_err C_tot E_nt c_lo c_hi : ℝ}
    (hne : (Hn Fq n).Nonempty) (hf_pos : ∀ D ∈ Hn Fq n, 0 < f D)
    (hP_pos : ∀ {u : ℝ}, 0 < u → 0 < P u) (hP_anti : AntitoneOn P (Set.Ioi 0))
    (hP_le_J_3 : ∀ {u : ℝ}, 0 < u →
      P u ≤ (1 / (2 * Real.pi)) * ∫ t : ℝ,
        ((∫ ω, (Y ω : ℂ) ^ (((3 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)) *
          (((Real.exp Real.eulerMascheroniConstant * u : ℝ) : ℂ) ^
            (-(((3 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) *
          ((Complex.exp ((lam : ℂ) * (((3 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) - 1) /
            ((lam : ℂ) * (((3 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) ^ N /
          (((3 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re)
    (hJ_le_P_3 : ∀ {u : ℝ}, 0 < u →
      (1 / (2 * Real.pi)) * ∫ t : ℝ,
        ((∫ ω, (Y ω : ℂ) ^ (((3 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)) *
          (((Real.exp Real.eulerMascheroniConstant * u : ℝ) : ℂ) ^
            (-(((3 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) *
          ((Complex.exp ((lam : ℂ) * (((3 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) - 1) /
            ((lam : ℂ) * (((3 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) ^ N /
          (((3 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re ≤
        P (Real.exp (-lam * (N : ℝ)) * u))
    (hdiff_3 : ∀ {u : ℝ}, 0 < u →
      let A := Real.exp Real.eulerMascheroniConstant * u
      let JM := (1 / (2 * Real.pi)) * ∫ t : ℝ,
        ((((Hn Fq n).card : ℂ)⁻¹ *
            ∑ D ∈ Hn Fq n, (f D : ℂ) ^ (((3 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) *
          ((A : ℂ) ^ (-(((3 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) *
          ((Complex.exp ((lam : ℂ) * (((3 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) - 1) /
            ((lam : ℂ) * (((3 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) ^ N /
          (((3 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re
      let JX := (1 / (2 * Real.pi)) * ∫ t : ℝ,
        (((∫ ω, (Y ω : ℂ) ^ (((3 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)) *
          ((A : ℂ) ^ (-(((3 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) *
          ((Complex.exp ((lam : ℂ) * (((3 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) - 1) /
            ((lam : ℂ) * (((3 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) ^ N) /
          (((3 : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re
      |JM - JX| ≤ ((3 * Real.exp 10 + C_mom) / (n : ℝ) ^ 8) *
        (∫ ω, Y ω ^ (3 : ℝ) ∂(randSpaceMeasure Fq)) * A ^ (-(3 : ℝ)))
    (hsh_sm : ∀ {u lam' : ℝ}, 1 ≤ u → u ≤ 2 * τ₁ → 0 ≤ lam' → lam' ≤ 1 →
      |P (Real.exp (-lam') * u) - P u| ≤ C_sh0 * lam' * P u)
    (hn1 : 1 ≤ n) (hN_ge1 : 1 ≤ N) (hlam_pos : 0 < lam)
    (hτ₁_ge2 : 2 ≤ τ₁) (hτ1 : 1 ≤ τ) (hτ_small : τ ≤ τ₁)
    (hτ'_eq : τ' = Real.exp (lam * (N : ℝ)) * τ)
    (hC_mom : 0 < C_mom) (hC_sh0 : 0 < C_sh0) (hB_q_pos : 0 < B_q)
    (hC_sm_pos : 0 < C_sm) (_hC_err_pos : 0 < C_err) (hC_tot_pos : 0 < C_tot)
    (hE3_nn : 0 ≤ ∫ ω, Y ω ^ (3 : ℝ) ∂(randSpaceMeasure Fq))
    (hC_sm_eq : C_sm = (3 * Real.exp 10 + C_mom) *
      ((∫ ω, Y ω ^ (3 : ℝ) ∂(randSpaceMeasure Fq)) / P (2 * τ₁) + 1))
    (hE_nt_eq : E_nt = (Nat.card Fq : ℝ) ^ τ * (logQ Fq n) ^ 2 * logQ2 Fq n / (n : ℝ))
    (hE_nt_nn : 0 ≤ E_nt) (hE_nt_le1 : E_nt ≤ 1)
    (hn7_le_E : 1 / (n : ℝ) ^ 7 ≤ E_nt) (hqτ_ge1 : 1 ≤ (Nat.card Fq : ℝ) ^ τ)
    (hlamN_le : lam * (N : ℝ) ≤ B_q * ((logQ Fq n) ^ 2 * logQ2 Fq n / (n : ℝ)))
    (hlamN_small : lam * (N : ℝ) ≤ min (Real.log 2) (1 / (2 * C_sh0)))
    (hlamN_le_log2 : lam * (N : ℝ) ≤ Real.log 2) (hlamN_le1 : lam * (N : ℝ) ≤ 1)
    (herr_half : max C_sm C_err / (n : ℝ) ^ 7 ≤ 1 / 2)
    (hC_sum : C_sh0 * B_q + max C_sm C_err ≤ C_tot)
    (hc_lo_le : c_lo ≤ (1 / 2) * (1 / 2)) (hc_hi_ge : 1 + C_tot ≤ c_hi) :
    |empTail (Hn Fq n) f τ - P τ| ≤ C_tot * E_nt * P τ ∧
    c_lo * P τ ≤ empTail (Hn Fq n) f τ ∧ empTail (Hn Fq n) f τ ≤ c_hi * P τ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP_sm_pos : 0 < P (2 * τ₁) := hP_pos (by linarith only [hτ₁_ge2])
  have hτ'_ge : τ ≤ τ' := by
    rw [hτ'_eq]
    exact le_mul_of_one_le_left (by linarith only [hτ1]) (Real.one_le_exp (by positivity))
  have hτ'_pos : 0 < τ' := by linarith only [hτ1, hτ'_ge]
  have hP_τ_pos : 0 < P τ := hP_pos (by linarith only [hτ1])
  have hP_τ'_pos : 0 < P τ' := hP_pos hτ'_pos
  have hP_τ'_le : P τ' ≤ P τ :=
    hP_anti (Set.mem_Ioi.mpr (by linarith only [hτ1])) (Set.mem_Ioi.mpr hτ'_pos) hτ'_ge
  have hτ'_le : τ' ≤ 2 * τ₁ := by
    have hexp2 : Real.exp (lam * (N : ℝ)) ≤ 2 :=
      (Real.exp_le_exp.mpr hlamN_le_log2).trans_eq (Real.exp_log (by norm_num))
    rw [hτ'_eq]
    exact mul_le_mul hexp2 hτ_small (by linarith only [hτ1]) (by norm_num)
  have hA_pow_le1 : ∀ {u : ℝ}, 1 ≤ u →
      (Real.exp Real.eulerMascheroniConstant * u) ^ (-3 : ℝ) ≤ 1 := by
    intro u hu
    have h1 : 1 ≤ Real.exp Real.eulerMascheroniConstant * u :=
      one_le_mul_of_one_le_of_one_le
        (Real.one_le_exp (by linarith only [Real.one_half_lt_eulerMascheroniConstant])) hu
    exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  have hsm_err : ∀ {u : ℝ}, 1 ≤ u → u ≤ 2 * τ₁ →
      ((3 * Real.exp 10 + C_mom) / (n : ℝ) ^ 8) *
        (∫ ω, Y ω ^ (3 : ℝ) ∂(randSpaceMeasure Fq)) *
        (Real.exp Real.eulerMascheroniConstant * u) ^ (-3 : ℝ) ≤
        (C_sm / (n : ℝ) ^ 7) * P u := by
    intro u hu1 hu2
    have hPu_ge : P (2 * τ₁) ≤ P u :=
      hP_anti (Set.mem_Ioi.mpr (by linarith only [hu1]))
        (Set.mem_Ioi.mpr (by linarith only [hτ₁_ge2])) hu2
    have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hn78 : (n : ℝ) ^ 7 ≤ (n : ℝ) ^ 8 := pow_le_pow_right₀ hn1_r (by decide)
    have hE3_le : ∫ ω, Y ω ^ (3 : ℝ) ∂(randSpaceMeasure Fq) ≤
        ((∫ ω, Y ω ^ (3 : ℝ) ∂(randSpaceMeasure Fq)) / P (2 * τ₁) + 1) * P u := by
      calc ∫ ω, Y ω ^ (3 : ℝ) ∂(randSpaceMeasure Fq)
          = ((∫ ω, Y ω ^ (3 : ℝ) ∂(randSpaceMeasure Fq)) / P (2 * τ₁)) * P (2 * τ₁) := by
            field_simp [hP_sm_pos.ne']
        _ ≤ ((∫ ω, Y ω ^ (3 : ℝ) ∂(randSpaceMeasure Fq)) / P (2 * τ₁) + 1) * P u :=
          mul_le_mul (by linarith only []) hPu_ge hP_sm_pos.le (by positivity)
    calc ((3 * Real.exp 10 + C_mom) / (n : ℝ) ^ 8) *
          (∫ ω, Y ω ^ (3 : ℝ) ∂(randSpaceMeasure Fq)) *
          (Real.exp Real.eulerMascheroniConstant * u) ^ (-3 : ℝ)
        ≤ ((3 * Real.exp 10 + C_mom) / (n : ℝ) ^ 7) *
            (∫ ω, Y ω ^ (3 : ℝ) ∂(randSpaceMeasure Fq)) * 1 := by
          gcongr; exact hA_pow_le1 hu1
      _ ≤ ((3 * Real.exp 10 + C_mom) / (n : ℝ) ^ 7) *
            (((∫ ω, Y ω ^ (3 : ℝ) ∂(randSpaceMeasure Fq)) / P (2 * τ₁) + 1) * P u) := by
          rw [mul_one]; gcongr
      _ = (C_sm / (n : ℝ) ^ 7) * P u := by rw [hC_sm_eq]; ring
  have hsm_diff_τ :=
    (hdiff_3 (by linarith only [hτ1])).trans (hsm_err hτ1 (by linarith only [hτ_small, hτ₁_ge2]))
  have hsm_diff_τ' :=
    (hdiff_3 hτ'_pos).trans (hsm_err (by linarith only [hτ1, hτ'_ge]) hτ'_le)
  have hJM_τ := empTail_smoothPerron_bounds hne hf_pos
    (c := 3) (lam := lam) (N := N) (τ := τ) (by norm_num) hlam_pos hN_ge1 (by linarith only [hτ1])
  have hJM_τ' := empTail_smoothPerron_bounds hne hf_pos
    (c := 3) (lam := lam) (N := N) (τ := τ') (by norm_num) hlam_pos hN_ge1 hτ'_pos
  have hJX_τ := hJ_le_P_3 (by linarith only [hτ1])
  have hJX_τ' := hP_le_J_3 hτ'_pos
  have hτ'_back : Real.exp (-lam * (N : ℝ)) * τ' = τ := by
    rw [hτ'_eq, ← mul_assoc, ← Real.exp_add]; simp
  rw [hτ'_back] at hJM_τ'
  have hsh_up := (abs_le.mp (hsh_sm hτ1 (by linarith only [hτ_small, hτ₁_ge2])
    (by positivity) hlamN_le1)).2
  have hsh_lo_raw := (abs_le.mp (hsh_sm (by linarith only [hτ1, hτ'_ge] : 1 ≤ τ') hτ'_le
    (by positivity) hlamN_le1)).2
  rw [show Real.exp (-(lam * (N : ℝ))) * τ' = τ by
    rw [hτ'_eq, ← mul_assoc, ← Real.exp_add]; simp] at hsh_lo_raw
  have hlamN_E : lam * (N : ℝ) ≤ B_q * E_nt := by
    refine hlamN_le.trans ?_
    rw [hE_nt_eq]
    have hnn : 0 ≤ (logQ Fq n) ^ 2 * logQ2 Fq n / (n : ℝ) :=
      nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ lam * (N : ℝ)).trans hlamN_le) hB_q_pos
    have h1 : (logQ Fq n) ^ 2 * logQ2 Fq n / (n : ℝ) ≤
        (Nat.card Fq : ℝ) ^ τ * ((logQ Fq n) ^ 2 * logQ2 Fq n / (n : ℝ)) :=
      le_mul_of_one_le_left hnn hqτ_ge1
    have heq : (Nat.card Fq : ℝ) ^ τ * ((logQ Fq n) ^ 2 * logQ2 Fq n / (n : ℝ)) =
        (Nat.card Fq : ℝ) ^ τ * (logQ Fq n) ^ 2 * logQ2 Fq n / (n : ℝ) := by ring
    rw [← heq]; exact mul_le_mul_of_nonneg_left h1 hB_q_pos.le
  have hCsm_E : C_sm / (n : ℝ) ^ 7 ≤ max C_sm C_err * E_nt := by
    calc C_sm / (n : ℝ) ^ 7 = C_sm * (1 / (n : ℝ) ^ 7) := by ring
      _ ≤ max C_sm C_err * E_nt := by gcongr; exact le_max_left _ _
  have hsh_up : P (Real.exp (-lam * (N : ℝ)) * τ) - P τ ≤ (C_sh0 * B_q) * E_nt * P τ := by
    have : Real.exp (-(lam * (N : ℝ))) * τ = Real.exp (-lam * (N : ℝ)) * τ := by
      congr 2; ring
    rw [this] at hsh_up
    exact hsh_up.trans (by rw [mul_assoc C_sh0 B_q]; gcongr)
  have hsh_lo : P τ - P τ' ≤ (C_sh0 * B_q) * E_nt * P τ' :=
    hsh_lo_raw.trans (by rw [mul_assoc C_sh0 B_q]; gcongr)
  have hPτ'_ge : (1 / 2) * P τ ≤ P τ' := by
    have hlam_sh : C_sh0 * (lam * (N : ℝ)) ≤ 1 / 2 := by
      have h := hlamN_small.trans (min_le_right _ _)
      have := mul_le_mul_of_nonneg_left h hC_sh0.le
      rwa [show C_sh0 * (1 / (2 * C_sh0)) = 1 / 2 by field_simp [hC_sh0.ne']] at this
    have h2 : P τ - P τ' ≤ (1 / 2) * P τ :=
      hsh_lo_raw.trans (mul_le_mul hlam_sh hP_τ'_le hP_τ'_pos.le (by norm_num))
    linarith only [h2]
  have hCsm_half : C_sm / (n : ℝ) ^ 7 ≤ 1 / 2 :=
    (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)).trans herr_half
  exact distfuncchi_combine_tail hP_τ_pos hP_τ'_pos hP_τ'_le hE_nt_nn hE_nt_le1
    hC_tot_pos (by positivity) hC_sum hCsm_E hCsm_half
    hJM_τ.1 hJM_τ'.2 hJX_τ hJX_τ' hsm_diff_τ hsm_diff_τ' hsh_up hsh_lo hPτ'_ge
    hc_lo_le hc_hi_ge

/-- Unified proof of `Theorem 1.2` (both asymptotic error bound and positive ratio
bounds) for a general tail pair `(f, Y, P, k, L2)`. -/
private lemma distfuncchi_generic
    {f : Fq[X] → ℝ} (hf_pos : ∀ {n : ℕ}, 1 ≤ n → ∀ D ∈ Hn Fq n, 0 < f D)
    {Y : RandOmega Fq → ℝ} (hY_meas : Measurable Y) (hY_pos : ∀ ω, 0 < Y ω)
    (hY_int : ∀ c : ℝ, Integrable (fun ω => Y ω ^ c) (randSpaceMeasure Fq))
    {P : ℝ → ℝ} (hP_pos : ∀ {τ : ℝ}, 0 < τ → 0 < P τ)
    (hP_anti : AntitoneOn P (Set.Ioi 0))
    (hP_le_J : ∀ {c lam τ : ℝ} {N : ℕ}, 0 < c → 0 < lam → 1 ≤ N → 0 < τ →
      P τ ≤ (1 / (2 * Real.pi)) * ∫ t : ℝ,
        ((∫ ω, (Y ω : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)) *
          (((Real.exp Real.eulerMascheroniConstant * τ : ℝ) : ℂ) ^
            (-((c : ℂ) + (t : ℂ) * Complex.I))) *
          ((Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) - 1) /
            ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))) ^ N /
          ((c : ℂ) + (t : ℂ) * Complex.I)).re)
    (hJ_le_P : ∀ {c lam τ : ℝ} {N : ℕ}, 0 < c → 0 < lam → 1 ≤ N → 0 < τ →
      (1 / (2 * Real.pi)) * ∫ t : ℝ,
        ((∫ ω, (Y ω : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)) *
          (((Real.exp Real.eulerMascheroniConstant * τ : ℝ) : ℂ) ^
            (-((c : ℂ) + (t : ℂ) * Complex.I))) *
          ((Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) - 1) /
            ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))) ^ N /
          ((c : ℂ) + (t : ℂ) * Complex.I)).re ≤
        P (Real.exp (-lam * (N : ℝ)) * τ))
    {k L2 : ℝ → ℝ}
    (hk_asymp : ∃ τ₀ c₁ c₂ : ℝ, 1 < τ₀ ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ {τ : ℝ}, τ₀ ≤ τ →
      c₁ * (Nat.card Fq : ℝ) ^ τ ≤ k τ ∧ k τ ≤ c₂ * (Nat.card Fq : ℝ) ^ τ)
    (hL2_asymp : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ y : ℝ, 3 ≤ |y| →
      c₁ / (|y| * Real.log |y|) ≤ L2 y ∧ L2 y ≤ c₂ / (|y| * Real.log |y|))
    (hsaddle : ∃ τ₀ C : ℝ, 1 < τ₀ ∧ 0 < C ∧ ∀ {τ : ℝ}, τ₀ ≤ τ →
      let κ := k τ
      let M := (∫ ω, Y ω ^ κ ∂(randSpaceMeasure Fq)) *
        (Real.exp Real.eulerMascheroniConstant * τ) ^ (-κ) /
        (κ * Real.sqrt (2 * Real.pi * L2 κ))
      |P τ - M| ≤ C * Real.sqrt (logQ Fq κ / κ) * M)
    (hshift_lg : ∃ τ₀ C : ℝ, 1 < τ₀ ∧ 0 < C ∧ ∀ {τ lam : ℝ}, τ₀ ≤ τ → 0 ≤ lam →
      lam ≤ (k τ)⁻¹ → |P (Real.exp (-lam) * τ) - P τ| ≤ C * (lam * k τ) * P τ)
    (hshift_sm : ∀ {τ₀ : ℝ}, 1 ≤ τ₀ → ∃ C : ℝ, 0 < C ∧ ∀ {τ lam : ℝ}, 1 ≤ τ → τ ≤ τ₀ →
      0 ≤ lam → lam ≤ 1 → |P (Real.exp (-lam) * τ) - P τ| ≤ C * lam * P τ)
    (hmom_rel : ∃ n₀ : ℕ, Nat.card Fq + 2 ≤ n₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, n₀ ≤ n →
      ∀ {z : ℂ}, ‖z‖ ≤ (n : ℝ) / (260 * logQ Fq n * Real.log (logQ Fq n)) →
        ‖((Hn Fq n).card : ℂ)⁻¹ * (∑ D ∈ Hn Fq n, (f D : ℂ) ^ z) -
            ∫ ω, (Y ω : ℂ) ^ z ∂(randSpaceMeasure Fq)‖ ≤
          (C / (n : ℝ) ^ 11) * ∫ ω, Y ω ^ z.re ∂(randSpaceMeasure Fq)) :
    ∃ n₀ : ℕ, ∃ C c₁ c₂ : ℝ, 0 < C ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ {n : ℕ}, n₀ ≤ n →
      ∀ {τ : ℝ}, 1 ≤ τ → τ ≤ logQ Fq n - 2 * logQ2 Fq n - logQ3 Fq n →
        |empTail (Hn Fq n) f τ - P τ| ≤
          C * ((Nat.card Fq : ℝ) ^ τ * (logQ Fq n) ^ 2 * logQ2 Fq n / (n : ℝ)) * P τ ∧
        c₁ * P τ ≤ empTail (Hn Fq n) f τ ∧ empTail (Hn Fq n) f τ ≤ c₂ * P τ := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_real (Fq := Fq)
  have hq_pos : 0 < q := by linarith
  have hlq_pos : 0 < Real.log q := Real.log_pos (by linarith)
  obtain ⟨τ_k, c_k1, c_k2, hτ_k, hc_k1, hc_k12, hk_bd⟩ := hk_asymp
  have hc_k2 : 0 < c_k2 := lt_of_lt_of_le hc_k1 hc_k12
  obtain ⟨c_L1, c_L2, hc_L1, hc_L12, hL2_bd⟩ := hL2_asymp
  have hc_L2 : 0 < c_L2 := lt_of_lt_of_le hc_L1 hc_L12
  obtain ⟨τ_s, C_s, hτ_s, hC_s, hsad⟩ := hsaddle
  obtain ⟨τ_sh, C_sh, hτ_sh, hC_sh, hsh_lg⟩ := hshift_lg
  obtain ⟨n_mom, hn_mom_q, C_mom, hC_mom, hmom⟩ := hmom_rel
  -- Threshold τ₁ separating small and large τ
  set R_k : ℝ := max 3 ((8 * C_s ^ 2 / Real.log q) ^ 2)
  have hR_k_pos : 0 < R_k := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set τ_r : ℝ := max 2 (logQ Fq (R_k / c_k1) + 1)
  set τ₁ : ℝ := max (max (2 * max τ_k τ_sh) (2 * τ_s)) (2 * τ_r)
  have hτ₁_ge2 : 2 ≤ τ₁ := le_trans (by linarith [le_max_left 2 (logQ Fq (R_k / c_k1) + 1)])
    (le_max_right _ _)
  have hτ₁_half_k : τ_k ≤ τ₁ / 2 := by
    have : 2 * max τ_k τ_sh ≤ τ₁ := (le_max_left _ _).trans (le_max_left _ _)
    linarith [le_max_left τ_k τ_sh]
  have hτ₁_half_sh : τ_sh ≤ τ₁ / 2 := by
    have : 2 * max τ_k τ_sh ≤ τ₁ := (le_max_left _ _).trans (le_max_left _ _)
    linarith [le_max_right τ_k τ_sh]
  have hτ₁_half_s : τ_s ≤ τ₁ / 2 := by
    have : 2 * τ_s ≤ τ₁ := (le_max_right _ _).trans (le_max_left _ _)
    linarith
  have hτ₁_half_r : τ_r ≤ τ₁ / 2 := by
    have : 2 * τ_r ≤ τ₁ := le_max_right _ _
    linarith
  obtain ⟨C_sh0, hC_sh0, hsh_sm⟩ := hshift_sm (τ₀ := 2 * τ₁) (by linarith)
  -- Constants depending only on Fq and the fixed threshold τ₁
  set B_q : ℝ := 1560 * Real.exp 10 * (Real.log q) ^ 2
  have hB_q_pos : 0 < B_q := by positivity
  set K : ℕ := max 1 (Nat.ceil (2 * c_k2 * B_q))
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  have hK_ge : 2 * c_k2 * B_q ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  set C_iter : ℝ := (K : ℝ) * (1 + C_sh) ^ K * C_sh
  have hC_iter_pos : 0 < C_iter := by positivity
  set E3 : ℝ := ∫ ω, Y ω ^ (3 : ℝ) ∂(randSpaceMeasure Fq)
  have hE3_nn : 0 ≤ E3 := integral_nonneg fun ω => Real.rpow_nonneg (hY_pos ω).le 3
  set P_sm_min : ℝ := P (2 * τ₁)
  have hP_sm_pos : 0 < P_sm_min := hP_pos (by linarith)
  set C_sm : ℝ := (3 * Real.exp 10 + C_mom) * (E3 / P_sm_min + 1)
  have hC_sm_pos : 0 < C_sm := by positivity
  set C_err : ℝ := (3 * Real.exp 10 + C_mom) * (2 * Real.sqrt (2 * Real.pi * c_L2))
  have hC_err_pos : 0 < C_err := by positivity
  set C_tot : ℝ := max (C_sh0 * B_q) C_iter + max C_sm C_err
  have hC_tot_pos : 0 < C_tot := by positivity
  set c_lo : ℝ := min (1 / 4) (1 / (2 * (1 + C_iter)))
  set c_hi : ℝ := 1 + max (C_sh0 * B_q) C_iter + max C_sm C_err
  have hc_lo_pos : 0 < c_lo := by positivity
  have hc_lo_le_hi : c_lo ≤ c_hi :=
    (min_le_left _ _).trans (by linarith [le_max_left (C_sh0 * B_q) C_iter, le_max_left C_sm C_err])
  -- Choose explicit n₀ large enough for all asymptotic inequalities
  set M_logQ : ℝ := max (max q 2)
    (max (2 * c_k2 * 520 * Real.log q * max 1 (6 * Real.exp 10)) 1)
  set M_sqrt : ℝ := max
    (max (max (520 * 64 / Real.log q * (18 * Real.exp 10))
      (B_q * 4096 / (Real.log q) ^ 3 * max (1 / Real.log 2) (2 * C_sh0)))
      (2 * B_q * 4096 / (Real.log q) ^ 4 * (Real.log q / Real.log 2)))
    (max (max C_mom (2 * max C_sm C_err)) 4)
  set n₀ : ℕ := max (max n_mom (max 3 (Nat.ceil (q ^ M_logQ) + 1)))
    (Nat.ceil (M_sqrt ^ 2) + 1)
  refine ⟨n₀, C_tot, c_lo, c_hi, hC_tot_pos, hc_lo_pos, hc_lo_le_hi,
    fun {n} hn {τ} hτ1 hτ_hi => ?_⟩
  have hn_mom : n_mom ≤ n :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn_3 : 3 ≤ n :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := by
    have h3 : Real.exp 1 ≤ (n : ℝ) := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_3
      linarith [Real.exp_one_lt_d9]
    exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) h3)
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hlogn_ge1
  have hlogQ_geM : M_logQ ≤ logQ Fq n := by
    have h1 : q ^ M_logQ ≤ (n : ℝ) := by
      have hn_ceil : Nat.ceil (q ^ M_logQ) + 1 ≤ n :=
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hn
      have h2 : q ^ M_logQ ≤ (Nat.ceil (q ^ M_logQ) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (q ^ M_logQ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : _ ≤ n)
      linarith
    rw [logQ_def, le_div_iff₀ hlq_pos, ← Real.log_rpow hq_pos]
    exact Real.log_le_log (Real.rpow_pos_of_pos hq_pos _) h1
  have hlogQ_geq : q ≤ logQ Fq n :=
    ((le_max_left q 2).trans (le_max_left _ _)).trans hlogQ_geM
  have hlogQ_ge2 : 2 ≤ logQ Fq n :=
    ((le_max_right q 2).trans (le_max_left _ _)).trans hlogQ_geM
  have hlogQ_pos : 0 < logQ Fq n := by linarith
  have hlogQ2_ge1 : 1 ≤ logQ2 Fq n := by
    rw [logQ2_def, logQ_def Fq (logQ Fq n), one_le_div hlq_pos]
    exact Real.log_le_log hq_pos hlogQ_geq
  have hlogQ2_pos : 0 < logQ2 Fq n := by linarith
  have hllogQ_eq : Real.log (logQ Fq n) = Real.log q * logQ2 Fq n := by
    rw [logQ2_def, logQ_def Fq (logQ Fq n), mul_div_cancel₀ _ hlq_pos.ne']
  have hllogQ_pos : 0 < Real.log (logQ Fq n) := by rw [hllogQ_eq]; positivity
  have hlogQ2_le : logQ2 Fq n ≤ logQ Fq n := by
    rw [logQ2_def, logQ_def Fq (logQ Fq n)]
    have h2 : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) hq2
    have h3 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog_half : Real.log (logQ Fq n) ≤ (1 / 2) * logQ Fq n := by
      have h := Real.log_le_sub_one_of_pos (by linarith : 0 < logQ Fq n / 2)
      rw [Real.log_div hlogQ_pos.ne' (by norm_num)] at h
      linarith [Real.log_two_lt_d9]
    rw [div_le_iff₀ hlq_pos]; nlinarith only [h2, h3, hlog_half, hlogQ_pos]
  have hsqrt_geM : M_sqrt ≤ Real.sqrt (n : ℝ) := by
    have hM_nn : 0 ≤ M_sqrt :=
      le_trans (by norm_num) ((le_max_right _ _).trans (le_max_right _ _))
    have h1 : M_sqrt ^ 2 ≤ (n : ℝ) := by
      have hn_ceil : Nat.ceil (M_sqrt ^ 2) + 1 ≤ n := (le_max_right _ _).trans hn
      have h2 : M_sqrt ^ 2 ≤ (Nat.ceil (M_sqrt ^ 2) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (M_sqrt ^ 2) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : _ ≤ n)
      linarith
    rw [← Real.sqrt_sq hM_nn]
    exact Real.sqrt_le_sqrt h1
  obtain ⟨hlogn_sq_div, hlogn_3_div, hlogn_4_div⟩ :=
    log_pows_div_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n)) hlogn_ge1
  -- Set smooth Perron parameters Y_cut, N, lam
  set Y_cut : ℝ := (n : ℝ) / (520 * logQ Fq n * Real.log (logQ Fq n))
  set N : ℕ := Nat.floor (Real.log (n : ℝ))
  set lam : ℝ := 3 * Real.exp 10 / Y_cut
  have hY_cut_eq : Y_cut = (n : ℝ) / (520 * Real.log q * logQ Fq n * logQ2 Fq n) := by
    dsimp only [Y_cut]; rw [hllogQ_eq]; ring
  have hY_cut_pos : 0 < Y_cut := by dsimp only [Y_cut]; positivity
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  have hN_ge1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hlogn_ge1).ne'
  have hN_le : (N : ℝ) ≤ Real.log (n : ℝ) := Nat.floor_le hlogn_pos.le
  have hN_gt : Real.log (n : ℝ) - 1 < (N : ℝ) := Nat.sub_one_lt_floor _
  have hY_cut_le_n : Y_cut ≤ (n : ℝ) := by
    dsimp only [Y_cut]
    have hden : 1 ≤ 520 * logQ Fq n * Real.log (logQ Fq n) := by
      have h1 : (1 / 2 : ℝ) ≤ Real.log q := by
        linarith only [Real.log_two_gt_d9, Real.log_le_log (by norm_num) hq2]
      rw [hllogQ_eq]
      calc (1 : ℝ) ≤ 520 * 2 * ((1 / 2) * 1) := by norm_num
        _ ≤ 520 * logQ Fq n * (Real.log q * logQ2 Fq n) := by gcongr
    exact div_le_self hn_pos.le hden
  have hY_cut_ge : 18 * Real.exp 10 ≤ Y_cut := by
    have hden_le : 520 * logQ Fq n * Real.log (logQ Fq n) ≤
        (520 / Real.log q) * (Real.log (n : ℝ)) ^ 2 := by
      rw [hllogQ_eq, logQ_def]
      have h2 : logQ2 Fq n ≤ Real.log (n : ℝ) / Real.log q := by
        rw [← logQ_def]; exact hlogQ2_le
      have hprod : (Real.log (n : ℝ) / Real.log q) * (Real.log q * logQ2 Fq n) =
          Real.log (n : ℝ) * logQ2 Fq n := by field_simp [hlq_pos.ne']
      calc 520 * (Real.log (n : ℝ) / Real.log q) * (Real.log q * logQ2 Fq n)
          = 520 * (Real.log (n : ℝ) * logQ2 Fq n) := by rw [mul_assoc, hprod]
        _ ≤ 520 * (Real.log (n : ℝ) * (Real.log (n : ℝ) / Real.log q)) := by gcongr
        _ = (520 / Real.log q) * (Real.log (n : ℝ)) ^ 2 := by ring
    have hM1 : 520 * 64 / Real.log q * (18 * Real.exp 10) ≤ Real.sqrt (n : ℝ) :=
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hsqrt_geM
    have hdiv : (520 / Real.log q) * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ≤
        1 / (18 * Real.exp 10) := by
      calc (520 / Real.log q) * (Real.log (n : ℝ)) ^ 2 / (n : ℝ)
          = (520 / Real.log q) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) := by ring
        _ ≤ (520 / Real.log q) * (64 / Real.sqrt (n : ℝ)) := by gcongr
        _ = (520 * 64 / Real.log q) / Real.sqrt (n : ℝ) := by ring
        _ ≤ 1 / (18 * Real.exp 10) := by
            rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hn_pos) (by positivity)]; linarith only [hM1]
    dsimp only [Y_cut]
    rw [le_div_iff₀ (by positivity)]
    have h1 := (div_le_iff₀ hn_pos).mp hdiv
    have h2 := mul_le_mul_of_nonneg_left (hden_le.trans h1)
      (by positivity : (0 : ℝ) ≤ 18 * Real.exp 10)
    exact h2.trans_eq (by field_simp [(Real.exp_pos 10).ne'])
  have hY_cut_ge3 : 3 ≤ Y_cut := le_trans (by linarith [Real.add_one_le_exp (10 : ℝ)]) hY_cut_ge
  have hlam_3 : lam * 3 ≤ 1 / 2 := by
    dsimp only [lam]
    rw [div_mul_eq_mul_div, div_le_iff₀ hY_cut_pos]; linarith
  -- Bound on lam * N
  have hlamN_le : lam * (N : ℝ) ≤ B_q * ((logQ Fq n) ^ 2 * logQ2 Fq n / (n : ℝ)) := by
    have hN_logQ : (N : ℝ) ≤ Real.log q * logQ Fq n := by
      rw [logQ_def, mul_div_cancel₀ _ hlq_pos.ne']; exact hN_le
    dsimp only [lam]
    rw [hY_cut_eq]
    have heq : 3 * Real.exp 10 / ((n : ℝ) / (520 * Real.log q * logQ Fq n * logQ2 Fq n)) *
        (Real.log q * logQ Fq n) =
        B_q * ((logQ Fq n) ^ 2 * logQ2 Fq n / (n : ℝ)) := by
      dsimp only [B_q]; field_simp [hn_pos.ne', hlq_pos.ne', hlogQ_pos.ne', hlogQ2_pos.ne']; ring
    rw [← heq]; gcongr
  have hlamN_small : lam * (N : ℝ) ≤ min (Real.log 2) (1 / (2 * C_sh0)) := by
    have hM2 : B_q * 4096 / (Real.log q) ^ 3 * max (1 / Real.log 2) (2 * C_sh0) ≤
        Real.sqrt (n : ℝ) :=
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hsqrt_geM
    have h1 : B_q * ((logQ Fq n) ^ 2 * logQ2 Fq n / (n : ℝ)) ≤
        (B_q * 4096 / (Real.log q) ^ 3) / Real.sqrt (n : ℝ) := by
      have h2 : (logQ Fq n) ^ 2 * logQ2 Fq n ≤ (Real.log (n : ℝ)) ^ 3 / (Real.log q) ^ 3 := by
        calc (logQ Fq n) ^ 2 * logQ2 Fq n ≤ (logQ Fq n) ^ 2 * logQ Fq n := by gcongr
          _ = (Real.log (n : ℝ)) ^ 3 / (Real.log q) ^ 3 := by rw [logQ_def]; ring
      calc B_q * ((logQ Fq n) ^ 2 * logQ2 Fq n / (n : ℝ))
          ≤ B_q * (((Real.log (n : ℝ)) ^ 3 / (Real.log q) ^ 3) / (n : ℝ)) := by gcongr
        _ = (B_q / (Real.log q) ^ 3) * ((Real.log (n : ℝ)) ^ 3 / (n : ℝ)) := by ring
        _ ≤ (B_q / (Real.log q) ^ 3) * (4096 / Real.sqrt (n : ℝ)) := by gcongr
        _ = (B_q * 4096 / (Real.log q) ^ 3) / Real.sqrt (n : ℝ) := by ring
    refine (hlamN_le.trans h1).trans (le_min ?_ ?_)
    · rw [div_le_iff₀ (Real.sqrt_pos.mpr hn_pos)]
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h2 : B_q * 4096 / (Real.log q) ^ 3 * (1 / Real.log 2) ≤ Real.sqrt (n : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) hM2
      have h3 := mul_le_mul_of_nonneg_right h2 hl2.le
      rw [mul_assoc, one_div_mul_cancel hl2.ne', mul_one] at h3; linarith
    · rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hn_pos) (by positivity), one_mul]
      exact le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) hM2
  have hlamN_le_log2 : lam * (N : ℝ) ≤ Real.log 2 := hlamN_small.trans (min_le_left _ _)
  have hlamN_le1 : lam * (N : ℝ) ≤ 1 := hlamN_le_log2.trans (by linarith [Real.log_two_lt_d9])
  -- Upper bound on q ^ τ across the entire τ range
  set E_nt : ℝ := q ^ τ * (logQ Fq n) ^ 2 * logQ2 Fq n / (n : ℝ)
  have hqτ_pos : 0 < q ^ τ := Real.rpow_pos_of_pos hq_pos τ
  have hqτ_ge1 : 1 ≤ q ^ τ := Real.one_le_rpow (by linarith) (by linarith)
  have hE_nt_le1 : E_nt ≤ 1 := by
    have hq_hi : q ^ (logQ Fq n - 2 * logQ2 Fq n - logQ3 Fq n) =
        (n : ℝ) / ((logQ Fq n) ^ 2 * logQ2 Fq n) := by
      have h1 : q ^ (logQ Fq n) = (n : ℝ) := rpow_logQ_eq_dist (Fq := Fq) hn_pos
      have h2 : q ^ (2 * logQ2 Fq n) = (logQ Fq n) ^ 2 := by
        rw [mul_comm, Real.rpow_mul hq_pos.le, logQ2_def, rpow_logQ_eq_dist (Fq := Fq) hlogQ_pos]
        norm_cast
      have h3 : q ^ (logQ3 Fq n) = logQ2 Fq n := by
        rw [logQ3_def, rpow_logQ_eq_dist (Fq := Fq) hlogQ2_pos]
      rw [Real.rpow_sub hq_pos, Real.rpow_sub hq_pos, h1, h2, h3, div_div]
    have hle : q ^ τ ≤ (n : ℝ) / ((logQ Fq n) ^ 2 * logQ2 Fq n) :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hτ_hi).trans_eq hq_hi
    dsimp only [E_nt]
    rw [div_le_one hn_pos, mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp hle
  have hE_nt_ge_invn : 1 / (n : ℝ) ≤ E_nt := by
    dsimp only [E_nt]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    calc (1 : ℝ) = 1 * 1 ^ 2 * 1 := by norm_num
      _ ≤ q ^ τ * (logQ Fq n) ^ 2 * logQ2 Fq n := by gcongr; linarith only [hlogQ_ge2]
  have hτ_le_logQ : τ ≤ logQ Fq n := by
    have hlogQ3_nn : 0 ≤ logQ3 Fq n := by
      rw [logQ3_def, logQ_def Fq (logQ2 Fq n)]
      exact div_nonneg (Real.log_nonneg hlogQ2_ge1) hlq_pos.le
    linarith only [hτ_hi, hlogQ2_ge1, hlogQ3_nn]
  -- Shifted τ' = exp(lam * N) * τ satisfies q ^ τ' ≤ 2 * q ^ τ
  set τ' : ℝ := Real.exp (lam * (N : ℝ)) * τ
  have hτ'_ge : τ ≤ τ' := le_mul_of_one_le_left (by linarith only [hτ1])
    (Real.one_le_exp (by positivity))
  have hτ'_pos : 0 < τ' := by linarith only [hτ1, hτ'_ge]
  have hqτ'_le : q ^ τ' ≤ 2 * q ^ τ := by
    have hexp_sub : Real.exp (lam * (N : ℝ)) - 1 ≤ 2 * (lam * (N : ℝ)) := by
      have h := Real.abs_exp_sub_one_le (x := lam * (N : ℝ))
        (by rw [abs_of_nonneg (by positivity)]; exact hlamN_le1)
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))),
        abs_of_nonneg (by positivity)] at h
      exact h
    have hdiff_le : (Real.exp (lam * (N : ℝ)) - 1) * τ ≤ Real.log 2 / Real.log q := by
      have hM3 : 2 * B_q * 4096 / (Real.log q) ^ 4 * (Real.log q / Real.log 2) ≤
          Real.sqrt (n : ℝ) :=
        ((le_max_right _ _).trans (le_max_left _ _)).trans hsqrt_geM
      calc (Real.exp (lam * (N : ℝ)) - 1) * τ
          ≤ (2 * (lam * (N : ℝ))) * logQ Fq n := by gcongr
        _ ≤ 2 * (B_q * ((logQ Fq n) ^ 2 * logQ2 Fq n / (n : ℝ))) * logQ Fq n := by gcongr
        _ ≤ 2 * (B_q * ((logQ Fq n) ^ 2 * logQ Fq n / (n : ℝ))) * logQ Fq n := by gcongr
        _ = (2 * B_q / (Real.log q) ^ 4) * ((Real.log (n : ℝ)) ^ 4 / (n : ℝ)) := by
            rw [logQ_def]; ring
        _ ≤ (2 * B_q / (Real.log q) ^ 4) * (4096 / Real.sqrt (n : ℝ)) := by gcongr
        _ = (2 * B_q * 4096 / (Real.log q) ^ 4) / Real.sqrt (n : ℝ) := by ring
        _ ≤ Real.log 2 / Real.log q := by
            have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
            rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hn_pos) hlq_pos]
            have h1 := mul_le_mul_of_nonneg_right hM3 hl2.le
            have heq : 2 * B_q * 4096 / (Real.log q) ^ 4 * (Real.log q / Real.log 2) *
                Real.log 2 = 2 * B_q * 4096 / (Real.log q) ^ 4 * Real.log q := by
              field_simp [hl2.ne']
            linarith only [h1, heq]
    have hq_diff : q ^ ((Real.exp (lam * (N : ℝ)) - 1) * τ) ≤ 2 := by
      rw [Real.rpow_def_of_pos hq_pos, ← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      apply Real.exp_le_exp.mpr
      have h1 := mul_le_mul_of_nonneg_left hdiff_le hlq_pos.le
      rwa [mul_div_cancel₀ _ hlq_pos.ne'] at h1
    rw [show τ' = τ + (Real.exp (lam * (N : ℝ)) - 1) * τ by dsimp only [τ']; ring,
      Real.rpow_add hq_pos, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left hq_diff hqτ_pos.le
  -- Common error factor in abs_smoothPerron_diff_le
  have hδ_le1 : C_mom / (n : ℝ) ^ 11 ≤ 1 := by
    have hMn : C_mom ≤ Real.sqrt (n : ℝ) :=
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hsqrt_geM
    have hsq_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) :=
      sqrt_le_self_of_one_le_dist (by exact_mod_cast (by omega : 1 ≤ n))
    have hn_le_n11 : (n : ℝ) ≤ (n : ℝ) ^ 11 :=
      le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ n)) (by decide)
    rw [div_le_one (by positivity)]; linarith only [hMn, hsq_le_n, hn_le_n11]
  have htail_factor : (3 / (N : ℝ)) * (3 / (lam * Y_cut)) ^ N ≤
      3 * Real.exp 10 / (n : ℝ) ^ 10 := by
    have h3 : 3 / (lam * Y_cut) = Real.exp (-10) := by
      dsimp only [lam]
      rw [div_mul_cancel₀ _ hY_cut_pos.ne', Real.exp_neg]
      field_simp [(Real.exp_pos 10).ne']
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
    have hpow : (Real.exp (-10)) ^ N ≤ Real.exp 10 / (n : ℝ) ^ 10 := by
      rw [← Real.exp_nat_mul, show (N : ℝ) * (-10) = -(10 * (N : ℝ)) by ring,
        show (n : ℝ) ^ 10 = Real.exp (10 * Real.log (n : ℝ)) by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn_pos, mul_comm]; norm_cast,
        ← Real.exp_sub]
      exact Real.exp_le_exp.mpr (by linarith only [hN_gt])
    rw [h3]
    calc (3 / (N : ℝ)) * (Real.exp (-10)) ^ N
        ≤ 3 * (Real.exp 10 / (n : ℝ) ^ 10) :=
          mul_le_mul (div_le_self (by norm_num) hN1) hpow (by positivity) (by norm_num)
      _ = 3 * Real.exp 10 / (n : ℝ) ^ 10 := by ring
  have hmain_factor : ∀ {c : ℝ}, 3 ≤ c →
      (Y_cut / c) * 4 ^ N * (C_mom / (n : ℝ) ^ 11) ≤ C_mom / (n : ℝ) ^ 8 := by
    intro c hc3
    have h4N : (4 : ℝ) ^ N ≤ (n : ℝ) ^ 2 := four_pow_le_sq_of_le_log hn_pos hN_le
    calc (Y_cut / c) * 4 ^ N * (C_mom / (n : ℝ) ^ 11)
        ≤ (n : ℝ) * (n : ℝ) ^ 2 * (C_mom / (n : ℝ) ^ 11) := by
          gcongr
          exact (div_le_self hY_cut_pos.le (by linarith only [hc3])).trans hY_cut_le_n
      _ = C_mom / (n : ℝ) ^ 8 := by field_simp [hn_pos.ne']
  have hcomb_factor : ∀ {c : ℝ}, 3 ≤ c →
      (3 / (N : ℝ)) * (3 / (lam * Y_cut)) ^ N + (Y_cut / c) * 4 ^ N * (C_mom / (n : ℝ) ^ 11) ≤
        (3 * Real.exp 10 + C_mom) / (n : ℝ) ^ 8 := by
    intro c hc3
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn8_le_n10 : (n : ℝ) ^ 8 ≤ (n : ℝ) ^ 10 := pow_le_pow_right₀ hn1 (by decide)
    have h1 : 3 * Real.exp 10 / (n : ℝ) ^ 10 ≤ 3 * Real.exp 10 / (n : ℝ) ^ 8 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hn8_le_n10
    linarith only [htail_factor, hmain_factor hc3, h1,
      show 3 * Real.exp 10 / (n : ℝ) ^ 8 + C_mom / (n : ℝ) ^ 8 =
        (3 * Real.exp 10 + C_mom) / (n : ℝ) ^ 8 by ring]
  -- Helper applying abs_smoothPerron_diff_le at any (u, c) with 3 ≤ c ≤ Y_cut and lam * c ≤ 1/2
  have hdiff_at : ∀ {u c : ℝ}, 0 < u → 3 ≤ c → c ≤ Y_cut → lam * c ≤ 1 / 2 →
      let A := Real.exp Real.eulerMascheroniConstant * u
      let JM := (1 / (2 * Real.pi)) * ∫ t : ℝ,
        ((((Hn Fq n).card : ℂ)⁻¹ * ∑ D ∈ Hn Fq n, (f D : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)) *
          ((A : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) *
          ((Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) - 1) /
            ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))) ^ N /
          ((c : ℂ) + (t : ℂ) * Complex.I)).re
      let JX := (1 / (2 * Real.pi)) * ∫ t : ℝ,
        (((∫ ω, (Y ω : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) ∂(randSpaceMeasure Fq)) *
          ((A : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) *
          ((Complex.exp ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) - 1) /
            ((lam : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I))) ^ N) /
          ((c : ℂ) + (t : ℂ) * Complex.I)).re
      |JM - JX| ≤ ((3 * Real.exp 10 + C_mom) / (n : ℝ) ^ 8) *
        (∫ ω, Y ω ^ c ∂(randSpaceMeasure Fq)) * A ^ (-c) := by
    intro u c hu hc3 hcY hlamc
    have hA : 0 < Real.exp Real.eulerMascheroniConstant * u := mul_pos (Real.exp_pos _) hu
    have hne : (Hn Fq n).Nonempty := Finset.card_pos.mp (card_Hn_pos (Fq := Fq) n)
    have hstep := abs_smoothPerron_diff_le hne (fun D hD => hf_pos (by omega) D hD)
      hY_meas hY_pos (by linarith only [hc3]) hlam_pos hlamc hN_ge1 hA hY_cut_pos
      (by positivity) hδ_le1 (hY_int c) (fun t ht => by
        have hnorm : ‖(c : ℂ) + (t : ℂ) * Complex.I‖ ≤
            (n : ℝ) / (260 * logQ Fq n * Real.log (logQ Fq n)) := by
          have h1 : ‖(c : ℂ) + (t : ℂ) * Complex.I‖ ≤ c + |t| := by
            calc ‖(c : ℂ) + (t : ℂ) * Complex.I‖
                ≤ ‖(c : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
              _ = c + |t| := by
                simp [Complex.norm_real, Real.norm_of_nonneg (by linarith only [hc3] : 0 ≤ c)]
          have h2 : 2 * Y_cut = (n : ℝ) / (260 * logQ Fq n * Real.log (logQ Fq n)) := by
            dsimp only [Y_cut]; ring
          linarith only [h1, h2, hcY, ht]
        simpa using hmom hn_mom hnorm)
    have hE_nn : 0 ≤ ∫ ω, Y ω ^ c ∂(randSpaceMeasure Fq) :=
      integral_nonneg fun ω => Real.rpow_nonneg (hY_pos ω).le c
    refine hstep.trans ?_
    gcongr
    exact hcomb_factor hc3
  have hn7_le_invn : 1 / (n : ℝ) ^ 7 ≤ 1 / (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    exact div_le_div_of_nonneg_left zero_le_one hn_pos (le_self_pow₀ hn1 (by decide))
  have herr_half : max C_sm C_err / (n : ℝ) ^ 7 ≤ 1 / 2 := by
    have hM4 : 2 * max C_sm C_err ≤ Real.sqrt (n : ℝ) :=
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hsqrt_geM
    have hsq_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ 7 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      exact (sqrt_le_self_of_one_le_dist hn1).trans (le_self_pow₀ hn1 (by decide))
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hM4, hsq_le]
  have hP_τ_pos : 0 < P τ := hP_pos (by linarith only [hτ1])
  have hP_τ'_le : P τ' ≤ P τ :=
    hP_anti (Set.mem_Ioi.mpr (by linarith only [hτ1])) (Set.mem_Ioi.mpr hτ'_pos) hτ'_ge
  have hP_τ'_pos : 0 < P τ' := hP_pos hτ'_pos
  -- Case split: small τ (1 ≤ τ ≤ τ₁) vs large τ (τ₁ < τ)
  by_cases hτ_small : τ ≤ τ₁
  · -- CASE A: Small τ ∈ [1, τ₁], fixed vertical line c = 3
    have hne : (Hn Fq n).Nonempty := Finset.card_pos.mp (card_Hn_pos (Fq := Fq) n)
    exact distfuncchi_small_tau hne (fun D hD => hf_pos (by omega) D hD) hP_pos hP_anti
      (fun {u} hu => hP_le_J (c := 3) (by norm_num) hlam_pos hN_ge1 hu)
      (fun {u} hu => hJ_le_P (c := 3) (by norm_num) hlam_pos hN_ge1 hu)
      (fun {u} hu => hdiff_at (u := u) (c := 3) hu le_rfl hY_cut_ge3 hlam_3)
      hsh_sm (by omega : 1 ≤ n) hN_ge1 hlam_pos hτ₁_ge2 hτ1 hτ_small rfl hC_mom hC_sh0 hB_q_pos
      hC_sm_pos hC_err_pos hC_tot_pos hE3_nn rfl rfl (by positivity) hE_nt_le1
      (hn7_le_invn.trans hE_nt_ge_invn) hqτ_ge1 hlamN_le hlamN_small hlamN_le_log2 hlamN_le1
      herr_half (add_le_add (le_max_left _ _) le_rfl)
      ((min_le_left _ _).trans (by norm_num))
      (by dsimp only [c_hi, C_tot]; ring : 1 + C_tot = c_hi).le
  · -- CASE B: Large τ > τ₁, saddle-point vertical line c = k u
    push Not at hτ_small
    have hlogQ_big : 2 * c_k2 * 520 * Real.log q * max 1 (6 * Real.exp 10) ≤ logQ Fq n :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hlogQ_geM
    have hsaddle_u : ∀ {u : ℝ}, τ ≤ u → u ≤ τ' →
        3 ≤ k u ∧ k u ≤ Y_cut ∧ lam * k u ≤ 1 / 2 ∧
        ((3 * Real.exp 10 + C_mom) / (n : ℝ) ^ 8) *
          (∫ ω, Y ω ^ k u ∂(randSpaceMeasure Fq)) *
          (Real.exp Real.eulerMascheroniConstant * u) ^ (-k u) ≤
          (C_err / (n : ℝ) ^ 7) * P u := by
      intro u hu_lo hu_hi
      have hu_pos : 0 < u := by linarith only [hτ1, hu_lo]
      have hu_ge_k : τ_k ≤ u := hτ₁_half_k.trans (by linarith only [hτ₁_ge2, hτ_small, hu_lo])
      have hu_ge_s : τ_s ≤ u := hτ₁_half_s.trans (by linarith only [hτ₁_ge2, hτ_small, hu_lo])
      have hu_ge_r : τ_r ≤ u := hτ₁_half_r.trans (by linarith only [hτ₁_ge2, hτ_small, hu_lo])
      obtain ⟨hku_lo, hku_hi⟩ := hk_bd hu_ge_k
      have hu_ge_logR : logQ Fq (R_k / c_k1) ≤ u :=
        le_trans (by linarith only [le_max_right 2 (logQ Fq (R_k / c_k1) + 1)]) hu_ge_r
      have hq_u_le : q ^ u ≤ 2 * q ^ τ :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hq2]) hu_hi).trans hqτ'_le
      exact distfuncchi_saddle_step hY_pos hP_pos hn_pos hc_k1 hc_k2 hc_L1 hc_L2 hC_s hC_mom
        hu_pos hY_cut_pos hY_cut_le_n hY_cut_eq rfl hlogQ_pos hlogQ2_pos hku_lo hku_hi
        hu_ge_logR hq_u_le hE_nt_le1 hlogQ_big hL2_bd (hsad hu_ge_s)
    -- Apply hsaddle_u at u = τ and u = τ'
    obtain ⟨hkτ_3, hkτ_Y, hlam_kτ, hsad_τ⟩ := hsaddle_u le_rfl hτ'_ge
    obtain ⟨hkτ'_3, hkτ'_Y, hlam_kτ', hsad_τ'⟩ := hsaddle_u hτ'_ge le_rfl
    have hlg_diff_τ :=
      (hdiff_at (u := τ) (c := k τ) (by linarith only [hτ1]) hkτ_3 hkτ_Y hlam_kτ).trans hsad_τ
    have hlg_diff_τ' :=
      (hdiff_at (u := τ') (c := k τ') hτ'_pos hkτ'_3 hkτ'_Y hlam_kτ').trans hsad_τ'
    have hne : (Hn Fq n).Nonempty := Finset.card_pos.mp (card_Hn_pos (Fq := Fq) n)
    have hJM_τ := empTail_smoothPerron_bounds hne (fun D hD => hf_pos (by omega) D hD)
      (c := k τ) (lam := lam) (N := N) (τ := τ) (by linarith only [hkτ_3]) hlam_pos hN_ge1
      (by linarith only [hτ1])
    have hJM_τ' := empTail_smoothPerron_bounds hne (fun D hD => hf_pos (by omega) D hD)
      (c := k τ') (lam := lam) (N := N) (τ := τ') (by linarith only [hkτ'_3]) hlam_pos hN_ge1
      hτ'_pos
    have hJX_τ := hJ_le_P (c := k τ) (lam := lam) (N := N) (τ := τ)
      (by linarith only [hkτ_3]) hlam_pos hN_ge1 (by linarith only [hτ1])
    have hJX_τ' := hP_le_J (c := k τ') (lam := lam) (N := N) (τ := τ')
      (by linarith only [hkτ'_3]) hlam_pos hN_ge1 hτ'_pos
    have hτ'_back : Real.exp (-lam * (N : ℝ)) * τ' = τ := by
      dsimp only [τ']; rw [← mul_assoc, ← Real.exp_add]; simp
    rw [hτ'_back] at hJM_τ'
    -- Iterated K-step shift bound for both P (e^{-lam N} τ) / P τ and P τ / P τ'
    obtain ⟨hP_shift_up, hP_shift_lo⟩ := distfuncchi_iterated_shifts hP_pos hK_pos hc_k2 hC_sh
      hτ₁_ge2 hτ1 hτ_small rfl (by positivity) hlamN_le_log2 hlamN_le rfl (by positivity)
      hE_nt_le1 hK_ge hqτ'_le
      (fun {w} hw => by
        obtain ⟨hlo, hhi⟩ := hk_bd (hτ₁_half_k.trans hw)
        exact ⟨lt_of_lt_of_le (by positivity) hlo, hhi⟩)
      (fun {w v} hw hv1 hv2 => hsh_lg (hτ₁_half_sh.trans hw) hv1 hv2)
    rw [← neg_mul] at hP_shift_up
    have hCerr_E : C_err / (n : ℝ) ^ 7 ≤ max C_sm C_err * E_nt := by
      calc C_err / (n : ℝ) ^ 7 = C_err * (1 / (n : ℝ) ^ 7) := by ring
        _ ≤ max C_sm C_err * E_nt := by
          gcongr
          · exact le_max_right _ _
          · exact hn7_le_invn.trans hE_nt_ge_invn
    have hCerr_half : C_err / (n : ℝ) ^ 7 ≤ 1 / 2 :=
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)).trans herr_half
    have hPτ'_ge : (1 / (1 + C_iter)) * P τ ≤ P τ' := by
      have h2 : P τ ≤ (1 + C_iter) * P τ' := by
        have : 1 + C_iter * E_nt ≤ 1 + C_iter := by
          linarith only [mul_le_of_le_one_right hC_iter_pos.le hE_nt_le1]
        exact hP_shift_lo.trans (mul_le_mul_of_nonneg_right this hP_τ'_pos.le)
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]; linarith only [h2]
    exact distfuncchi_combine_tail hP_τ_pos hP_τ'_pos hP_τ'_le (by positivity) hE_nt_le1
      hC_tot_pos hC_iter_pos.le (add_le_add (le_max_right _ _) le_rfl) hCerr_E hCerr_half
      hJM_τ.1 hJM_τ'.2 hJX_τ hJX_τ' hlg_diff_τ hlg_diff_τ'
      (by linarith only [hP_shift_up]) (by linarith only [hP_shift_lo]) hPτ'_ge
      ((min_le_right _ _).trans_eq (by field_simp))
      (by dsimp only [c_hi, C_tot]; ring : 1 + C_tot = c_hi).le

/-- Combined upper-tail `Theorem 1.2` and ratio bounds. -/
private lemma distfuncchi_upper_combined (hq : Nat.card Fq % 4 = 1) :
    ∃ n₀ : ℕ, ∃ C c₁ c₂ : ℝ, 0 < C ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ {n : ℕ}, n₀ ≤ n →
      ∀ {τ : ℝ}, 1 ≤ τ → τ ≤ logQ Fq n - 2 * logQ2 Fq n - logQ3 Fq n →
        |probL1ChiDGt Fq n τ - PhiX Fq τ| ≤
          C * ((Nat.card Fq : ℝ) ^ τ * (logQ Fq n) ^ 2 * logQ2 Fq n / (n : ℝ)) * PhiX Fq τ ∧
        c₁ * PhiX Fq τ ≤ probL1ChiDGt Fq n τ ∧ probL1ChiDGt Fq n τ ≤ c₂ * PhiX Fq τ := by
  have hodd : ¬ 2 ∣ Nat.card Fq := by omega
  obtain ⟨n_rel, hn_rel, C_rel, hC_rel, hrel⟩ := relatechitoX Fq hq
  have hmom_real : ∃ n₀ : ℕ, Nat.card Fq + 2 ≤ n₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, n₀ ≤ n →
      ∀ {z : ℂ}, ‖z‖ ≤ (n : ℝ) / (260 * logQ Fq n * Real.log (logQ Fq n)) →
        ‖((Hn Fq n).card : ℂ)⁻¹ * (∑ D ∈ Hn Fq n, (L1ChiDReal Fq D : ℂ) ^ z) -
            ∫ ω, (L1Model (Fq := Fq) ω : ℂ) ^ z ∂(randSpaceMeasure Fq)‖ ≤
          (C / (n : ℝ) ^ 11) * ∫ ω, L1Model (Fq := Fq) ω ^ z.re ∂(randSpaceMeasure Fq) := by
    refine ⟨n_rel, hn_rel, C_rel, hC_rel, fun {n} hn {z} hz => ?_⟩
    have hsum : (∑ D ∈ Hn Fq n, (L1ChiDReal Fq D : ℂ) ^ z) =
        ∑ D ∈ Hn Fq n, (L1ChiD Fq D) ^ z :=
      Finset.sum_congr rfl fun D hD => by rw [L1ChiD_eq_ofReal hodd (by omega) hD]
    rw [hsum]; exact hrel hn hz
  obtain ⟨n₀, C, c₁, c₂, hC, hc₁, hc₁₂, hmain⟩ := distfuncchi_generic (Fq := Fq)
    (f := L1ChiDReal Fq)
    (fun hn D hD => L1ChiDReal_pos hodd hn hD)
    measurable_L1Model L1Model_pos integrable_L1Model_rpow
    (fun hτ => PhiX_pos Fq hτ)
    (fun _ _ _ _ h => PhiX_antitone h)
    (fun hc hlam hN hτ => PhiX_le_smoothPerron_integral Fq hc hlam hN hτ)
    (fun hc hlam hN hτ => smoothPerron_integral_le_PhiX Fq hc hlam hN hτ)
    (kappa_asymp_q_rpow Fq) (curlyLRealDeriv2_asymp Fq) (distnsig1X_PhiX Fq)
    (distnsig1X_PhiX_shift Fq) (fun hτ₀ => PhiX_shift_small_tau Fq hτ₀) hmom_real
  refine ⟨n₀, C, c₁, c₂, hC, hc₁, hc₁₂, fun {n} hn {τ} hτ1 hτ_hi => ?_⟩
  have heq : probL1ChiDGt Fq n τ = empTail (Hn Fq n) (L1ChiDReal Fq) τ := by
    rw [probL1ChiDGt_def, empTail_def]
  rw [heq]
  exact hmain hn hτ1 hτ_hi

/-- Combined lower-tail `Theorem 1.2` and ratio bounds. -/
private lemma distfuncchi_lower_combined (hq : Nat.card Fq % 4 = 1) :
    ∃ n₀ : ℕ, ∃ C c₁ c₂ : ℝ, 0 < C ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ {n : ℕ}, n₀ ≤ n →
      ∀ {τ : ℝ}, 1 ≤ τ → τ ≤ logQ Fq n - 2 * logQ2 Fq n - logQ3 Fq n →
        |probL1ChiDLt Fq n τ - PsiX Fq τ| ≤
          C * ((Nat.card Fq : ℝ) ^ τ * (logQ Fq n) ^ 2 * logQ2 Fq n / (n : ℝ)) * PsiX Fq τ ∧
        c₁ * PsiX Fq τ ≤ probL1ChiDLt Fq n τ ∧ probL1ChiDLt Fq n τ ≤ c₂ * PsiX Fq τ := by
  have hodd : ¬ 2 ∣ Nat.card Fq := by omega
  obtain ⟨n₀, C, c₁, c₂, hC, hc₁, hc₁₂, hmain⟩ := distfuncchi_generic (Fq := Fq)
    (f := fun D => zetaPolyAtTwo Fq / L1ChiDReal Fq D)
    (fun hn D hD => div_pos zetaPolyAtTwo_pos (L1ChiDReal_pos hodd hn hD))
    (measurable_const.div measurable_L1Model)
    (fun ω => div_pos zetaPolyAtTwo_pos (L1Model_pos ω))
    integrable_zetaPolyAtTwo_div_L1Model_rpow
    (fun hτ => PsiX_pos Fq hτ) PsiX_antitoneOn
    (fun hc hlam hN hτ => PsiX_le_smoothPerron_integral Fq hc hlam hN hτ)
    (fun hc hlam hN hτ => smoothPerron_integral_le_PsiX Fq hc hlam hN hτ)
    (kappaPsi_asymp_q_rpow Fq) (curlyLPsiRealDeriv2_asymp Fq) (distnsig1X_PsiX Fq)
    (distnsig1X_PsiX_shift Fq) (fun hτ₀ => PsiX_shift_small_tau Fq hτ₀)
    (relatechitoX_inv hq)
  refine ⟨max n₀ 1, C, c₁, c₂, hC, hc₁, hc₁₂, fun {n} hn {τ} hτ1 hτ_hi => ?_⟩
  have hA : 0 < Real.exp Real.eulerMascheroniConstant * τ :=
    mul_pos (Real.exp_pos _) (by linarith)
  have hfilt :
      (Hn Fq n).filter (fun D =>
        L1ChiDReal Fq D < zetaPolyAtTwo Fq / (Real.exp Real.eulerMascheroniConstant * τ)) =
      (Hn Fq n).filter (fun D =>
        Real.exp Real.eulerMascheroniConstant * τ < zetaPolyAtTwo Fq / L1ChiDReal Fq D) := by
    refine Finset.filter_congr fun D hD => ?_
    have hL : 0 < L1ChiDReal Fq D := L1ChiDReal_pos hodd ((le_max_right _ _).trans hn) hD
    rw [lt_div_iff₀ hA, lt_div_iff₀ hL, mul_comm]
  have heq : probL1ChiDLt Fq n τ =
      empTail (Hn Fq n) (fun D => zetaPolyAtTwo Fq / L1ChiDReal Fq D) τ := by
    rw [probL1ChiDLt_def, empTail_def, hfilt]
  rw [heq]
  exact hmain ((le_max_left _ _).trans hn) hτ1 hτ_hi

end DistHelpers

/-! ### 2. `Theorem 1.2` -/

/-- **`Theorem 1.2` (upper tail, sharp base-`q` error term)**: for `|Fq| % 4 = 1`,
sufficiently large `n`, and `1 ≤ τ ≤ log_q n - 2 log_2 n - log_3 n`,
`|probL1ChiDGt Fq n τ - PhiX Fq τ| ≤ C (q^τ (log_q n)^2 log_2 n / n) PhiX Fq τ`. -/
theorem distfuncchi_upper (Fq : Type*) [Field Fq] [Finite Fq] (hq : Nat.card Fq % 4 = 1) :
    ∃ n₀ : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, n₀ ≤ n →
      ∀ {τ : ℝ}, 1 ≤ τ → τ ≤ logQ Fq n - 2 * logQ2 Fq n - logQ3 Fq n →
        |probL1ChiDGt Fq n τ - PhiX Fq τ| ≤
          C * ((Nat.card Fq : ℝ) ^ τ * (logQ Fq n) ^ 2 * logQ2 Fq n / (n : ℝ)) * PhiX Fq τ := by
  obtain ⟨n₀, C, _, _, hC, _, _, h⟩ := distfuncchi_upper_combined (Fq := Fq) hq
  exact ⟨n₀, C, hC, fun {n} hn {τ} hτ1 hτ_hi => (h hn hτ1 hτ_hi).1⟩

/-- **`Theorem 1.2` (lower tail, sharp base-`q` error term)**: for `|Fq| % 4 = 1`,
sufficiently large `n`, and `1 ≤ τ ≤ log_q n - 2 log_2 n - log_3 n`,
`|probL1ChiDLt Fq n τ - PsiX Fq τ| ≤ C (q^τ (log_q n)^2 log_2 n / n) PsiX Fq τ`. -/
theorem distfuncchi_lower (Fq : Type*) [Field Fq] [Finite Fq] (hq : Nat.card Fq % 4 = 1) :
    ∃ n₀ : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, n₀ ≤ n →
      ∀ {τ : ℝ}, 1 ≤ τ → τ ≤ logQ Fq n - 2 * logQ2 Fq n - logQ3 Fq n →
        |probL1ChiDLt Fq n τ - PsiX Fq τ| ≤
          C * ((Nat.card Fq : ℝ) ^ τ * (logQ Fq n) ^ 2 * logQ2 Fq n / (n : ℝ)) * PsiX Fq τ := by
  obtain ⟨n₀, C, _, _, hC, _, _, h⟩ := distfuncchi_lower_combined (Fq := Fq) hq
  exact ⟨n₀, C, hC, fun {n} hn {τ} hτ1 hτ_hi => (h hn hτ1 hτ_hi).1⟩

/-- Uniform positive-ratio bounds for the upper tail `probL1ChiDGt` vs `PhiX` across the full
range `1 ≤ τ ≤ log_q n - 2 log_2 n - log_3 n`. -/
theorem distfuncchi_upper_ratio_bounds (Fq : Type*) [Field Fq] [Finite Fq]
    (hq : Nat.card Fq % 4 = 1) :
    ∃ n₀ : ℕ, ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ {n : ℕ}, n₀ ≤ n →
      ∀ {τ : ℝ}, 1 ≤ τ → τ ≤ logQ Fq n - 2 * logQ2 Fq n - logQ3 Fq n →
        c₁ * PhiX Fq τ ≤ probL1ChiDGt Fq n τ ∧ probL1ChiDGt Fq n τ ≤ c₂ * PhiX Fq τ := by
  obtain ⟨n₀, _, c₁, c₂, _, hc₁, hc₁₂, h⟩ := distfuncchi_upper_combined (Fq := Fq) hq
  exact ⟨n₀, c₁, c₂, hc₁, hc₁₂, fun {n} hn {τ} hτ1 hτ_hi => (h hn hτ1 hτ_hi).2⟩

/-- Uniform positive-ratio bounds for the lower tail `probL1ChiDLt` vs `PsiX` across the full
range `1 ≤ τ ≤ log_q n - 2 log_2 n - log_3 n`. -/
theorem distfuncchi_lower_ratio_bounds (Fq : Type*) [Field Fq] [Finite Fq]
    (hq : Nat.card Fq % 4 = 1) :
    ∃ n₀ : ℕ, ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ {n : ℕ}, n₀ ≤ n →
      ∀ {τ : ℝ}, 1 ≤ τ → τ ≤ logQ Fq n - 2 * logQ2 Fq n - logQ3 Fq n →
        c₁ * PsiX Fq τ ≤ probL1ChiDLt Fq n τ ∧ probL1ChiDLt Fq n τ ≤ c₂ * PsiX Fq τ := by
  obtain ⟨n₀, _, c₁, c₂, _, hc₁, hc₁₂, h⟩ := distfuncchi_lower_combined (Fq := Fq) hq
  exact ⟨n₀, c₁, c₂, hc₁, hc₁₂, fun {n} hn {τ} hτ1 hτ_hi => (h hn hτ1 hτ_hi).2⟩

/-! ### 3. `Corollary 1.8` (Class-Number Tail Distribution) -/

section ClassNumberHelpers

variable {Fq : Type*} [Field Fq] [Finite Fq]

/-- For sufficiently large `g`, the upper endpoint `log_q g - 2 log_2 g - log_3 g` is bounded by
its value at `2 * g + 1`, and `log_q (2g+1) ≤ 2 log_q g`, `log_2 (2g+1) ≤ 2 log_2 g`. -/
private lemma tau_range_g_le_two_g_add_one :
    ∃ g₀ : ℕ, 1 ≤ g₀ ∧ ∀ {g : ℕ}, g₀ ≤ g →
      logQ Fq g - 2 * logQ2 Fq g - logQ3 Fq g ≤
        logQ Fq (2 * g + 1 : ℕ) - 2 * logQ2 Fq (2 * g + 1 : ℕ) -
          logQ3 Fq (2 * g + 1 : ℕ) ∧
      (logQ Fq (2 * g + 1 : ℕ)) ^ 2 * logQ2 Fq (2 * g + 1 : ℕ) / ((2 * g + 1 : ℕ) : ℝ) ≤
        8 * ((logQ Fq g) ^ 2 * logQ2 Fq g / (g : ℝ)) := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_real (Fq := Fq)
  have hq_pos : 0 < q := by linarith
  have hlq_pos : 0 < Real.log q := Real.log_pos (by linarith)
  set M_g : ℝ := max (max q (logQ Fq 3))
    (max (3 * logQ Fq 3 / (Real.log q * logQ Fq 2) * max 1 (1 / Real.log q)) 2)
  set g₀ : ℕ := max 2 (Nat.ceil (q ^ M_g) + 1)
  refine ⟨g₀, le_trans (by decide) (le_max_left _ _), fun {g} hg => ?_⟩
  have hg2 : 2 ≤ g := (le_max_left _ _).trans hg
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2g_pos : (0 : ℝ) < ((2 * g + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogQ_geM : M_g ≤ logQ Fq g := by
    have h1 : q ^ M_g ≤ (g : ℝ) := by
      have hceil : Nat.ceil (q ^ M_g) + 1 ≤ g := (le_max_right _ _).trans hg
      have h2 : q ^ M_g ≤ (Nat.ceil (q ^ M_g) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (q ^ M_g) : ℝ) ≤ (g : ℝ) := by exact_mod_cast (by omega : _ ≤ g)
      linarith
    rw [logQ_def, le_div_iff₀ hlq_pos, ← Real.log_rpow hq_pos]
    exact Real.log_le_log (Real.rpow_pos_of_pos hq_pos _) h1
  have hlogQ_geq : q ≤ logQ Fq g := ((le_max_left _ _).trans (le_max_left _ _)).trans hlogQ_geM
  have hlogQ_ge3 : logQ Fq 3 ≤ logQ Fq g :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hlogQ_geM
  have hlogQ_pos : 0 < logQ Fq g := lt_of_lt_of_le hq_pos hlogQ_geq
  have hlogQ2_ge1 : 1 ≤ logQ2 Fq g := by
    rw [logQ2_def, logQ_def Fq (logQ Fq g), one_le_div hlq_pos]
    exact Real.log_le_log hq_pos hlogQ_geq
  have hlogQ2_pos : 0 < logQ2 Fq g := by linarith
  have hlogQ_diff_lo : logQ Fq 2 ≤ logQ Fq (2 * g + 1 : ℕ) - logQ Fq g := by
    rw [logQ_def, logQ_def, logQ_def, ← sub_div, ← Real.log_div h2g_pos.ne' hg_pos.ne']
    gcongr
    rw [le_div_iff₀ hg_pos]
    have : (2 * g : ℝ) ≤ ((2 * g + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * g ≤ 2 * g + 1)
    linarith
  have hlogQ_diff_hi : logQ Fq (2 * g + 1 : ℕ) - logQ Fq g ≤ logQ Fq 3 := by
    rw [logQ_def, logQ_def, logQ_def, ← sub_div, ← Real.log_div h2g_pos.ne' hg_pos.ne']
    gcongr
    rw [div_le_iff₀ hg_pos]
    have : 2 * g + 1 ≤ 3 * g := by omega
    exact_mod_cast this
  have hlQ2_pos : 0 < logQ Fq 2 := by rw [logQ_def]; positivity
  have hlQ3_pos : 0 < logQ Fq 3 := by rw [logQ_def]; positivity
  have hlogQ_2g_pos : 0 < logQ Fq (2 * g + 1 : ℕ) := by linarith
  have hlogQ2_diff : logQ2 Fq (2 * g + 1 : ℕ) - logQ2 Fq g ≤
      logQ Fq 3 / (Real.log q * logQ Fq g) := by
    rw [logQ2_def, logQ2_def, logQ_def Fq (logQ Fq (2 * g + 1 : ℕ)), logQ_def Fq (logQ Fq g),
      ← sub_div, ← Real.log_div hlogQ_2g_pos.ne' hlogQ_pos.ne']
    have h1 : Real.log (logQ Fq (2 * g + 1 : ℕ) / logQ Fq g) ≤
        logQ Fq (2 * g + 1 : ℕ) / logQ Fq g - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hlogQ_2g_pos hlogQ_pos)
    have h2 : logQ Fq (2 * g + 1 : ℕ) / logQ Fq g - 1 =
        (logQ Fq (2 * g + 1 : ℕ) - logQ Fq g) / logQ Fq g := by
      field_simp [hlogQ_pos.ne']
    calc Real.log (logQ Fq (2 * g + 1 : ℕ) / logQ Fq g) / Real.log q
        ≤ ((logQ Fq (2 * g + 1 : ℕ) - logQ Fq g) / logQ Fq g) / Real.log q := by
          gcongr; linarith
      _ ≤ (logQ Fq 3 / logQ Fq g) / Real.log q := by gcongr
      _ = logQ Fq 3 / (Real.log q * logQ Fq g) := by rw [div_div, mul_comm (logQ Fq g)]
  have hlogQ2_mono : logQ2 Fq g ≤ logQ2 Fq (2 * g + 1 : ℕ) := by
    rw [logQ2_def, logQ2_def, logQ_def Fq (logQ Fq g), logQ_def Fq (logQ Fq (2 * g + 1 : ℕ))]
    gcongr; linarith
  have hlogQ2_2g_pos : 0 < logQ2 Fq (2 * g + 1 : ℕ) := lt_of_lt_of_le hlogQ2_pos hlogQ2_mono
  have hlogQ3_diff : logQ3 Fq (2 * g + 1 : ℕ) - logQ3 Fq g ≤
      (logQ2 Fq (2 * g + 1 : ℕ) - logQ2 Fq g) / Real.log q := by
    rw [logQ3_def, logQ3_def, logQ_def Fq (logQ2 Fq (2 * g + 1 : ℕ)), logQ_def Fq (logQ2 Fq g),
      ← sub_div, ← Real.log_div hlogQ2_2g_pos.ne' hlogQ2_pos.ne']
    have h1 : Real.log (logQ2 Fq (2 * g + 1 : ℕ) / logQ2 Fq g) ≤
        logQ2 Fq (2 * g + 1 : ℕ) / logQ2 Fq g - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hlogQ2_2g_pos hlogQ2_pos)
    have h2 : logQ2 Fq (2 * g + 1 : ℕ) / logQ2 Fq g - 1 =
        (logQ2 Fq (2 * g + 1 : ℕ) - logQ2 Fq g) / logQ2 Fq g := by
      field_simp [hlogQ2_pos.ne']
    have h3 : (logQ2 Fq (2 * g + 1 : ℕ) - logQ2 Fq g) / logQ2 Fq g ≤
        logQ2 Fq (2 * g + 1 : ℕ) - logQ2 Fq g :=
      div_le_self (by linarith) hlogQ2_ge1
    gcongr; linarith
  have hM_big : 3 * logQ Fq 3 / (Real.log q * logQ Fq 2) * max 1 (1 / Real.log q) ≤ logQ Fq g :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hlogQ_geM
  have h2_diff : logQ2 Fq (2 * g + 1 : ℕ) - logQ2 Fq g ≤ logQ Fq 2 / 3 := by
    refine hlogQ2_diff.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 := le_trans (le_mul_of_one_le_right (by positivity) (le_max_left _ _)) hM_big
    have h2 := (div_le_iff₀ (by positivity)).mp h1
    linarith
  have h3_diff : logQ3 Fq (2 * g + 1 : ℕ) - logQ3 Fq g ≤ logQ Fq 2 / 3 := by
    refine hlogQ3_diff.trans ?_
    calc (logQ2 Fq (2 * g + 1 : ℕ) - logQ2 Fq g) / Real.log q
        ≤ (logQ Fq 3 / (Real.log q * logQ Fq g)) / Real.log q := by gcongr
      _ = logQ Fq 3 / (Real.log q * Real.log q * logQ Fq g) := by rw [div_div]; ring
      _ ≤ logQ Fq 2 / 3 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have h1 := le_trans
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) hM_big
          have h2 : 3 * logQ Fq 3 / (Real.log q * Real.log q * logQ Fq 2) ≤ logQ Fq g := by
            have heq : 3 * logQ Fq 3 / (Real.log q * logQ Fq 2) * (1 / Real.log q) =
                3 * logQ Fq 3 / (Real.log q * Real.log q * logQ Fq 2) := by ring
            rwa [heq] at h1
          have h3 := (div_le_iff₀ (by positivity)).mp h2
          linarith
  constructor
  · linarith
  · have hlogQ_2g_le : logQ Fq (2 * g + 1 : ℕ) ≤ 2 * logQ Fq g := by linarith
    have hlogQ2_2g_le : logQ2 Fq (2 * g + 1 : ℕ) ≤ 2 * logQ2 Fq g := by
      have h1 : logQ Fq 2 / 3 ≤ 1 := by
        rw [logQ_def, div_div, div_le_one (by positivity)]
        have : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) hq2
        linarith
      linarith
    have hg_le_2g : (g : ℝ) ≤ ((2 * g + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : g ≤ 2 * g + 1)
    calc (logQ Fq (2 * g + 1 : ℕ)) ^ 2 * logQ2 Fq (2 * g + 1 : ℕ) / ((2 * g + 1 : ℕ) : ℝ)
        ≤ (2 * logQ Fq g) ^ 2 * (2 * logQ2 Fq g) / (g : ℝ) := by gcongr
      _ = 8 * ((logQ Fq g) ^ 2 * logQ2 Fq g / (g : ℝ)) := by ring

/-- Generic bridge combining an asymptotic `P τ = exp(-A (1 + E₀))` with uniform positive-ratio
bounds `c₁ P τ ≤ prob ≤ c₂ P τ` into `prob = exp(-A (1 + E))` with `|E| ≤ C' (log_q τ / τ)`. -/
private lemma disthD_from_asymp_and_ratio
    {prob : ℕ → ℝ → ℝ} {P : ℝ → ℝ}
    (hP_pos : ∀ {τ : ℝ}, 0 < τ → 0 < P τ)
    (hasymp : ∃ τ₀ C : ℝ, (Nat.card Fq : ℝ) < τ₀ ∧ 0 < C ∧ ∀ {τ : ℝ}, τ₀ ≤ τ →
      ∃ E : ℝ, |E| ≤ C * (logQ Fq τ / τ) ∧
        P τ = Real.exp (-C1 Fq (fracLogQ Fq (kappa Fq τ)) *
          ((Nat.card Fq : ℝ) ^ (τ - C0 Fq (fracLogQ Fq (kappa Fq τ))) / τ) * (1 + E)))
    (hratio : ∃ n₀ : ℕ, ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ {n : ℕ}, n₀ ≤ n →
      ∀ {τ : ℝ}, 1 ≤ τ → τ ≤ logQ Fq n - 2 * logQ2 Fq n - logQ3 Fq n →
        c₁ * P τ ≤ prob n τ ∧ prob n τ ≤ c₂ * P τ) :
    ∃ τ₀ C : ℝ, (Nat.card Fq : ℝ) < τ₀ ∧ 0 < C ∧ ∃ g₀ : ℕ, ∀ {g : ℕ}, g₀ ≤ g →
      ∀ {τ : ℝ}, τ₀ ≤ τ → τ ≤ logQ Fq g - 2 * logQ2 Fq g - logQ3 Fq g →
        ∃ E : ℝ, |E| ≤ C * (logQ Fq τ / τ) ∧
          prob (2 * g + 1) τ =
            Real.exp (-C1 Fq (fracLogQ Fq (kappa Fq τ)) *
              ((Nat.card Fq : ℝ) ^ (τ - C0 Fq (fracLogQ Fq (kappa Fq τ))) / τ) * (1 + E)) := by
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := two_le_card_fq_real (Fq := Fq)
  have hq_pos : 0 < q := by linarith
  have hlq_pos : 0 < Real.log q := Real.log_pos (by linarith)
  obtain ⟨τ₀, C_a, hτ₀_q, hC_a, hP_as⟩ := hasymp
  obtain ⟨n₀, c₁, c₂, hc₁, hc₁₂, hrat⟩ := hratio
  obtain ⟨g_rng, _, hrng⟩ := tau_range_g_le_two_g_add_one (Fq := Fq)
  obtain ⟨M_G2, hM_G2, hG2_bd⟩ := bounded_G2_on_Ico (Fq := Fq)
  set c_min : ℝ := -modelG q
  have hc_min_pos : 0 < c_min := neg_pos.mpr (modelG_neg hq_pos)
  set M_R : ℝ := max |Real.log c₁| |Real.log c₂|
  have hM_R_nn : 0 ≤ M_R := le_trans (abs_nonneg _) (le_max_left _ _)
  set C_fin : ℝ := C_a + (M_R * q ^ M_G2 / c_min) * (2 / (Real.log q) ^ 2)
  have hC_fin_pos : 0 < C_fin := by positivity
  refine ⟨τ₀, C_fin, hτ₀_q, hC_fin_pos, max n₀ g_rng, fun {g} hg {τ} hτ₀ hτ_hi => ?_⟩
  have hτ_gtq : q < τ := lt_of_lt_of_le hτ₀_q hτ₀
  have hτ_pos : 0 < τ := lt_trans hq_pos hτ_gtq
  have hτ1 : 1 ≤ τ := by linarith
  have hn_ge : n₀ ≤ 2 * g + 1 := by
    have : n₀ ≤ g := (le_max_left _ _).trans hg
    omega
  have hτ_hi' : τ ≤ logQ Fq (2 * g + 1 : ℕ) - 2 * logQ2 Fq (2 * g + 1 : ℕ) -
      logQ3 Fq (2 * g + 1 : ℕ) :=
    hτ_hi.trans (hrng ((le_max_right _ _).trans hg)).1
  obtain ⟨hprob_lo, hprob_hi⟩ := hrat hn_ge hτ1 hτ_hi'
  obtain ⟨E₀, hE₀_bd, hP_eq⟩ := hP_as hτ₀
  have hPτ_pos : 0 < P τ := hP_pos hτ_pos
  set r_val : ℝ := prob (2 * g + 1) τ / P τ
  have hr_lo : c₁ ≤ r_val := (le_div_iff₀ hPτ_pos).mpr hprob_lo
  have hr_hi : r_val ≤ c₂ := (div_le_iff₀ hPτ_pos).mpr hprob_hi
  have hr_pos : 0 < r_val := lt_of_lt_of_le hc₁ hr_lo
  set R : ℝ := Real.log r_val
  have hR_bd : |R| ≤ M_R := by
    have h1 : Real.log c₁ ≤ R := Real.log_le_log hc₁ hr_lo
    have h2 : R ≤ Real.log c₂ := Real.log_le_log hr_pos hr_hi
    rw [abs_le]
    exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (by linarith [neg_abs_le (Real.log c₁)]),
      le_trans h2 ((le_abs_self _).trans (le_max_right _ _))⟩
  set c1 : ℝ := C1 Fq (fracLogQ Fq (kappa Fq τ))
  set c0 : ℝ := C0 Fq (fracLogQ Fq (kappa Fq τ))
  set A : ℝ := c1 * (q ^ (τ - c0) / τ)
  have hc1_gt : c_min < c1 := by
    have h := (C1_neg_bounds_of_pos (Fq := Fq) (kappa Fq τ)).2
    dsimp only [c_min, c1]; linarith
  have hc1_pos : 0 < c1 := lt_trans hc_min_pos hc1_gt
  have hc0_le : c0 ≤ M_G2 := by
    obtain ⟨h1, h2⟩ := fracLogQ_mem_Ico (Fq := Fq) (kappa Fq τ)
    have h := hG2_bd _ h1 h2.le
    dsimp only [c0]; rw [C0_def]; exact (abs_le.mp h).2
  have hA_ge : c_min * (q ^ (-M_G2) * (q ^ τ / τ)) ≤ A := by
    have hq_ge : q ^ (-M_G2) * q ^ τ ≤ q ^ (τ - c0) := by
      rw [← Real.rpow_add hq_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    dsimp only [A]
    calc c_min * (q ^ (-M_G2) * (q ^ τ / τ))
        = c_min * ((q ^ (-M_G2) * q ^ τ) / τ) := by ring
      _ ≤ c1 * (q ^ (τ - c0) / τ) := by gcongr
  have hA_pos : 0 < A := lt_of_lt_of_le (by positivity) hA_ge
  have hτ_div_q : τ / q ^ τ ≤ (2 / (Real.log q) ^ 2) * (logQ Fq τ / τ) := by
    have hpow2 : (τ * Real.log q) ^ 2 / 2 ≤ q ^ τ := by
      rw [Real.rpow_def_of_pos hq_pos, mul_comm (Real.log q)]
      simpa using Real.pow_div_factorial_le_exp (τ * Real.log q) (by positivity) 2
    have hlogQ_ge1 : 1 ≤ logQ Fq τ := by
      rw [logQ_def, one_le_div hlq_pos]; exact Real.log_le_log hq_pos hτ_gtq.le
    have h1 : τ / q ^ τ ≤ (2 / (Real.log q) ^ 2) * (1 / τ) := by
      rw [show (2 / (Real.log q) ^ 2) * (1 / τ) = 2 / ((Real.log q) ^ 2 * τ) by ring,
        div_le_div_iff₀ (Real.rpow_pos_of_pos hq_pos τ) (by positivity)]
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hlogQ_ge1 hτ_pos.le) (by positivity))
  refine ⟨E₀ - R / A, ?_, ?_⟩
  · have hR_div_A : |R / A| ≤ (M_R * q ^ M_G2 / c_min) * (2 / (Real.log q) ^ 2) *
        (logQ Fq τ / τ) := by
      rw [abs_div, abs_of_pos hA_pos]
      calc |R| / A ≤ M_R / (c_min * (q ^ (-M_G2) * (q ^ τ / τ))) :=
            div_le_div₀ hM_R_nn hR_bd (by positivity) hA_ge
        _ = (M_R * q ^ M_G2 / c_min) * (τ / q ^ τ) := by
            rw [Real.rpow_neg hq_pos.le]
            field_simp [hc_min_pos.ne', (Real.rpow_pos_of_pos hq_pos M_G2).ne',
              (Real.rpow_pos_of_pos hq_pos τ).ne', hτ_pos.ne']
        _ ≤ (M_R * q ^ M_G2 / c_min) * ((2 / (Real.log q) ^ 2) * (logQ Fq τ / τ)) :=
            mul_le_mul_of_nonneg_left hτ_div_q (by positivity)
        _ = (M_R * q ^ M_G2 / c_min) * (2 / (Real.log q) ^ 2) * (logQ Fq τ / τ) := by ring
    calc |E₀ - R / A| ≤ |E₀| + |R / A| := abs_sub _ _
      _ ≤ C_a * (logQ Fq τ / τ) +
            (M_R * q ^ M_G2 / c_min) * (2 / (Real.log q) ^ 2) * (logQ Fq τ / τ) :=
          add_le_add hE₀_bd hR_div_A
      _ = C_fin * (logQ Fq τ / τ) := by dsimp only [C_fin]; ring
  · have hprob_eq : prob (2 * g + 1) τ = Real.exp R * P τ := by
      rw [Real.exp_log hr_pos]; dsimp only [r_val]; field_simp [hPτ_pos.ne']
    rw [hprob_eq, hP_eq, ← Real.exp_add]
    congr 1
    have hA_ne : c1 * (q ^ (τ - c0) / τ) ≠ 0 := hA_pos.ne'
    dsimp only [A]
    field_simp [hA_ne]; ring

private lemma card_filter_quadClassNumber_gt (hq : Nat.card Fq % 4 = 1) (g : ℕ) (τ : ℝ) :
    (((Hn Fq (2 * g + 1)).filter (fun D =>
        Real.exp Real.eulerMascheroniConstant * τ * (Nat.card Fq : ℝ) ^ g <
          (quadClassNumber Fq D : ℝ))).card : ℝ) =
      ((Hn Fq (2 * g + 1)).card : ℝ) * probL1ChiDGt Fq (2 * g + 1) τ := by
  have hq_pos : (0 : ℝ) < (Nat.card Fq : ℝ) :=
    lt_of_lt_of_le (by norm_num) (two_le_card_fq_real (Fq := Fq))
  have hcard_pos : (0 : ℝ) < ((Hn Fq (2 * g + 1)).card : ℝ) :=
    Nat.cast_pos.mpr (card_Hn_pos (Fq := Fq) (2 * g + 1))
  have hqg_pos : (0 : ℝ) < (Nat.card Fq : ℝ) ^ g := pow_pos hq_pos g
  have hfilt :
      (Hn Fq (2 * g + 1)).filter (fun D =>
        Real.exp Real.eulerMascheroniConstant * τ * (Nat.card Fq : ℝ) ^ g <
          (quadClassNumber Fq D : ℝ)) =
      (Hn Fq (2 * g + 1)).filter (fun D =>
        Real.exp Real.eulerMascheroniConstant * τ < L1ChiDReal Fq D) := by
    refine Finset.filter_congr fun D hD => ?_
    rw [quadClassNumber_eq_ramified hq hD, mul_comm ((Nat.card Fq : ℝ) ^ g),
      mul_lt_mul_iff_left₀ hqg_pos]
  rw [probL1ChiDGt_def, mul_div_cancel₀ _ hcard_pos.ne', hfilt]

private lemma card_filter_quadClassNumber_lt (hq : Nat.card Fq % 4 = 1) (g : ℕ) (τ : ℝ) :
    (((Hn Fq (2 * g + 1)).filter (fun D =>
        (quadClassNumber Fq D : ℝ) <
          (zetaPolyAtTwo Fq / (Real.exp Real.eulerMascheroniConstant * τ)) *
            (Nat.card Fq : ℝ) ^ g)).card : ℝ) =
      ((Hn Fq (2 * g + 1)).card : ℝ) * probL1ChiDLt Fq (2 * g + 1) τ := by
  have hq_pos : (0 : ℝ) < (Nat.card Fq : ℝ) :=
    lt_of_lt_of_le (by norm_num) (two_le_card_fq_real (Fq := Fq))
  have hcard_pos : (0 : ℝ) < ((Hn Fq (2 * g + 1)).card : ℝ) :=
    Nat.cast_pos.mpr (card_Hn_pos (Fq := Fq) (2 * g + 1))
  have hqg_pos : (0 : ℝ) < (Nat.card Fq : ℝ) ^ g := pow_pos hq_pos g
  have hfilt :
      (Hn Fq (2 * g + 1)).filter (fun D =>
        (quadClassNumber Fq D : ℝ) <
          (zetaPolyAtTwo Fq / (Real.exp Real.eulerMascheroniConstant * τ)) *
            (Nat.card Fq : ℝ) ^ g) =
      (Hn Fq (2 * g + 1)).filter (fun D =>
        L1ChiDReal Fq D < zetaPolyAtTwo Fq / (Real.exp Real.eulerMascheroniConstant * τ)) := by
    refine Finset.filter_congr fun D hD => ?_
    rw [quadClassNumber_eq_ramified hq hD, mul_comm ((Nat.card Fq : ℝ) ^ g),
      mul_lt_mul_iff_left₀ hqg_pos]
  rw [probL1ChiDLt_def, mul_div_cancel₀ _ hcard_pos.ne', hfilt]

end ClassNumberHelpers

/-- **`Corollary 1.8` (upper tail)**: for `|Fq| % 4 = 1`, sufficiently large `τ` and `g`,
and `τ ≤ log_q g - 2 log_2 g - log_3 g`,
`|{D ∈ \mathcal{H}_{2g+1} : h_D > e^γ τ q^g}| =
  |\mathcal{H}_{2g+1}| exp(-C₁(q^{{log_q κ(τ)}}) · (q^{τ - C₀(q^{{log_q κ(τ)}})} / τ) ·
    (1 + O(log_q τ / τ)))`. -/
theorem disthD_upper (Fq : Type*) [Field Fq] [Finite Fq] (hq : Nat.card Fq % 4 = 1) :
    ∃ τ₀ C : ℝ, (Nat.card Fq : ℝ) < τ₀ ∧ 0 < C ∧ ∃ g₀ : ℕ, ∀ {g : ℕ}, g₀ ≤ g →
      ∀ {τ : ℝ}, τ₀ ≤ τ → τ ≤ logQ Fq g - 2 * logQ2 Fq g - logQ3 Fq g →
        ∃ E : ℝ, |E| ≤ C * (logQ Fq τ / τ) ∧
          (((Hn Fq (2 * g + 1)).filter (fun D =>
              Real.exp Real.eulerMascheroniConstant * τ * (Nat.card Fq : ℝ) ^ g <
                (quadClassNumber Fq D : ℝ))).card : ℝ) =
            ((Hn Fq (2 * g + 1)).card : ℝ) *
              Real.exp (-C1 Fq (fracLogQ Fq (kappa Fq τ)) *
                ((Nat.card Fq : ℝ) ^ (τ - C0 Fq (fracLogQ Fq (kappa Fq τ))) / τ) * (1 + E)) := by
  obtain ⟨τ₀, C, hτ₀, hC, g₀, hmain⟩ := disthD_from_asymp_and_ratio (Fq := Fq)
    (fun hτ => PhiX_pos Fq hτ) (PhiX_asymp Fq) (distfuncchi_upper_ratio_bounds Fq hq)
  refine ⟨τ₀, C, hτ₀, hC, g₀, fun {g} hg {τ} hτ₀' hτ_hi => ?_⟩
  obtain ⟨E, hE, hprob⟩ := hmain hg hτ₀' hτ_hi
  exact ⟨E, hE, by rw [card_filter_quadClassNumber_gt hq g τ, hprob]⟩

/-- **`Corollary 1.8` (lower tail)**: for `|Fq| % 4 = 1`, sufficiently large `τ` and `g`,
and `τ ≤ log_q g - 2 log_2 g - log_3 g`,
`|{D ∈ \mathcal{H}_{2g+1} : h_D < (ζ_A(2) / (e^γ τ)) q^g}| =
  |\mathcal{H}_{2g+1}| exp(-C₁(q^{{log_q κ(τ)}}) · (q^{τ - C₀(q^{{log_q κ(τ)}})} / τ) ·
    (1 + O(log_q τ / τ)))`. -/
theorem disthD_lower (Fq : Type*) [Field Fq] [Finite Fq] (hq : Nat.card Fq % 4 = 1) :
    ∃ τ₀ C : ℝ, (Nat.card Fq : ℝ) < τ₀ ∧ 0 < C ∧ ∃ g₀ : ℕ, ∀ {g : ℕ}, g₀ ≤ g →
      ∀ {τ : ℝ}, τ₀ ≤ τ → τ ≤ logQ Fq g - 2 * logQ2 Fq g - logQ3 Fq g →
        ∃ E : ℝ, |E| ≤ C * (logQ Fq τ / τ) ∧
          (((Hn Fq (2 * g + 1)).filter (fun D =>
              (quadClassNumber Fq D : ℝ) <
                (zetaPolyAtTwo Fq / (Real.exp Real.eulerMascheroniConstant * τ)) *
                  (Nat.card Fq : ℝ) ^ g)).card : ℝ) =
            ((Hn Fq (2 * g + 1)).card : ℝ) *
              Real.exp (-C1 Fq (fracLogQ Fq (kappa Fq τ)) *
                ((Nat.card Fq : ℝ) ^ (τ - C0 Fq (fracLogQ Fq (kappa Fq τ))) / τ) * (1 + E)) := by
  obtain ⟨τ₀, C, hτ₀, hC, g₀, hmain⟩ := disthD_from_asymp_and_ratio (Fq := Fq)
    (fun hτ => PsiX_pos Fq hτ) (PsiX_asymp Fq) (distfuncchi_lower_ratio_bounds Fq hq)
  refine ⟨τ₀, C, hτ₀, hC, g₀, fun {g} hg {τ} hτ₀' hτ_hi => ?_⟩
  obtain ⟨E, hE, hprob⟩ := hmain hg hτ₀' hτ_hi
  exact ⟨E, hE, by rw [card_filter_quadClassNumber_lt hq g τ, hprob]⟩

/-- Full-range (`1 ≤ τ ≤ log_q g - 2 log_2 g - log_3 g`) class-number upper-tail specialization
of `Theorem 1.2` via Artin's class number formula (`quadClassNumber_eq_ramified`). -/
theorem disthD_upper_all_tau (Fq : Type*) [Field Fq] [Finite Fq] (hq : Nat.card Fq % 4 = 1) :
    ∃ g₀ : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {g : ℕ}, g₀ ≤ g →
      ∀ {τ : ℝ}, 1 ≤ τ → τ ≤ logQ Fq g - 2 * logQ2 Fq g - logQ3 Fq g →
        |(((Hn Fq (2 * g + 1)).filter (fun D =>
              Real.exp Real.eulerMascheroniConstant * τ * (Nat.card Fq : ℝ) ^ g <
                (quadClassNumber Fq D : ℝ))).card : ℝ) /
              ((Hn Fq (2 * g + 1)).card : ℝ) -
            PhiX Fq τ| ≤
          C * ((Nat.card Fq : ℝ) ^ τ * (logQ Fq g) ^ 2 * logQ2 Fq g / (g : ℝ)) * PhiX Fq τ := by
  obtain ⟨n₀, C, hC, hdist⟩ := distfuncchi_upper Fq hq
  obtain ⟨g_rng, _, hrng⟩ := tau_range_g_le_two_g_add_one (Fq := Fq)
  refine ⟨max n₀ g_rng, 8 * C, by positivity, fun {g} hg {τ} hτ1 hτ_hi => ?_⟩
  have hn_ge : n₀ ≤ 2 * g + 1 := by
    have : n₀ ≤ g := (le_max_left _ _).trans hg
    omega
  obtain ⟨hτ_le, hfac_le⟩ := hrng ((le_max_right _ _).trans hg)
  have hcard_pos : (0 : ℝ) < ((Hn Fq (2 * g + 1)).card : ℝ) :=
    Nat.cast_pos.mpr (card_Hn_pos (Fq := Fq) (2 * g + 1))
  rw [card_filter_quadClassNumber_gt hq g τ, mul_div_cancel_left₀ _ hcard_pos.ne']
  have hstep := hdist hn_ge hτ1 (hτ_hi.trans hτ_le)
  have hq_pos : (0 : ℝ) < (Nat.card Fq : ℝ) :=
    lt_of_lt_of_le (by norm_num) (two_le_card_fq_real (Fq := Fq))
  have hqτ_nn : 0 ≤ (Nat.card Fq : ℝ) ^ τ := Real.rpow_nonneg hq_pos.le τ
  have hPhi_nn : 0 ≤ PhiX Fq τ := (PhiX_pos Fq (by linarith)).le
  have hrew :
      C * ((Nat.card Fq : ℝ) ^ τ * (logQ Fq (2 * g + 1 : ℕ)) ^ 2 * logQ2 Fq (2 * g + 1 : ℕ) /
            ((2 * g + 1 : ℕ) : ℝ)) * PhiX Fq τ =
      C * ((Nat.card Fq : ℝ) ^ τ *
          ((logQ Fq (2 * g + 1 : ℕ)) ^ 2 * logQ2 Fq (2 * g + 1 : ℕ) /
            ((2 * g + 1 : ℕ) : ℝ))) * PhiX Fq τ := by ring
  rw [hrew] at hstep
  calc |probL1ChiDGt Fq (2 * g + 1) τ - PhiX Fq τ|
      ≤ C * ((Nat.card Fq : ℝ) ^ τ *
          ((logQ Fq (2 * g + 1 : ℕ)) ^ 2 * logQ2 Fq (2 * g + 1 : ℕ) / ((2 * g + 1 : ℕ) : ℝ))) *
          PhiX Fq τ := hstep
    _ ≤ C * ((Nat.card Fq : ℝ) ^ τ * (8 * ((logQ Fq g) ^ 2 * logQ2 Fq g / (g : ℝ)))) *
          PhiX Fq τ := by gcongr
    _ = 8 * C * ((Nat.card Fq : ℝ) ^ τ * (logQ Fq g) ^ 2 * logQ2 Fq g / (g : ℝ)) *
          PhiX Fq τ := by ring

/-- Full-range (`1 ≤ τ ≤ log_q g - 2 log_2 g - log_3 g`) class-number lower-tail specialization
of `Theorem 1.2` via Artin's class number formula (`quadClassNumber_eq_ramified`). -/
theorem disthD_lower_all_tau (Fq : Type*) [Field Fq] [Finite Fq] (hq : Nat.card Fq % 4 = 1) :
    ∃ g₀ : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {g : ℕ}, g₀ ≤ g →
      ∀ {τ : ℝ}, 1 ≤ τ → τ ≤ logQ Fq g - 2 * logQ2 Fq g - logQ3 Fq g →
        |(((Hn Fq (2 * g + 1)).filter (fun D =>
              (quadClassNumber Fq D : ℝ) <
                (zetaPolyAtTwo Fq / (Real.exp Real.eulerMascheroniConstant * τ)) *
                  (Nat.card Fq : ℝ) ^ g)).card : ℝ) /
              ((Hn Fq (2 * g + 1)).card : ℝ) -
            PsiX Fq τ| ≤
          C * ((Nat.card Fq : ℝ) ^ τ * (logQ Fq g) ^ 2 * logQ2 Fq g / (g : ℝ)) * PsiX Fq τ := by
  obtain ⟨n₀, C, hC, hdist⟩ := distfuncchi_lower Fq hq
  obtain ⟨g_rng, _, hrng⟩ := tau_range_g_le_two_g_add_one (Fq := Fq)
  refine ⟨max n₀ g_rng, 8 * C, by positivity, fun {g} hg {τ} hτ1 hτ_hi => ?_⟩
  have hn_ge : n₀ ≤ 2 * g + 1 := by
    have : n₀ ≤ g := (le_max_left _ _).trans hg
    omega
  obtain ⟨hτ_le, hfac_le⟩ := hrng ((le_max_right _ _).trans hg)
  have hcard_pos : (0 : ℝ) < ((Hn Fq (2 * g + 1)).card : ℝ) :=
    Nat.cast_pos.mpr (card_Hn_pos (Fq := Fq) (2 * g + 1))
  rw [card_filter_quadClassNumber_lt hq g τ, mul_div_cancel_left₀ _ hcard_pos.ne']
  have hstep := hdist hn_ge hτ1 (hτ_hi.trans hτ_le)
  have hq_pos : (0 : ℝ) < (Nat.card Fq : ℝ) :=
    lt_of_lt_of_le (by norm_num) (two_le_card_fq_real (Fq := Fq))
  have hqτ_nn : 0 ≤ (Nat.card Fq : ℝ) ^ τ := Real.rpow_nonneg hq_pos.le τ
  have hPsi_nn : 0 ≤ PsiX Fq τ := (PsiX_pos Fq (by linarith)).le
  have hrew :
      C * ((Nat.card Fq : ℝ) ^ τ * (logQ Fq (2 * g + 1 : ℕ)) ^ 2 * logQ2 Fq (2 * g + 1 : ℕ) /
            ((2 * g + 1 : ℕ) : ℝ)) * PsiX Fq τ =
      C * ((Nat.card Fq : ℝ) ^ τ *
          ((logQ Fq (2 * g + 1 : ℕ)) ^ 2 * logQ2 Fq (2 * g + 1 : ℕ) /
            ((2 * g + 1 : ℕ) : ℝ))) * PsiX Fq τ := by ring
  rw [hrew] at hstep
  calc |probL1ChiDLt Fq (2 * g + 1) τ - PsiX Fq τ|
      ≤ C * ((Nat.card Fq : ℝ) ^ τ *
          ((logQ Fq (2 * g + 1 : ℕ)) ^ 2 * logQ2 Fq (2 * g + 1 : ℕ) / ((2 * g + 1 : ℕ) : ℝ))) *
          PsiX Fq τ := hstep
    _ ≤ C * ((Nat.card Fq : ℝ) ^ τ * (8 * ((logQ Fq g) ^ 2 * logQ2 Fq g / (g : ℝ)))) *
          PsiX Fq τ := by gcongr
    _ = 8 * C * ((Nat.card Fq : ℝ) ^ τ * (logQ Fq g) ^ 2 * logQ2 Fq g / (g : ℝ)) *
          PsiX Fq τ := by ring

end Papers.arxiv_1804_09847
