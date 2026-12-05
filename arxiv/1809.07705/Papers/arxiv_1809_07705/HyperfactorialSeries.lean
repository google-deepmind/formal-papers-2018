/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Mabud Ali Sarkar, "On
   convergence and rational summation of power series in p-adic field", arXiv:1809.07705 (v9),
   https://arxiv.org/abs/1809.07705. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1809_07705.RationalSummation

import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Polynomial-Exponent Hyperfactorial Series and Telescoping Rational Summation

This module formalizes Corollary 4.8.1 and Theorem 4.9 (Equations (11)–(14)) of Absos Ali Shaikh
and Mabud Ali Sarkar, *On convergence and rational summation of power series in p-adic field*
(`arXiv:1809.07705v9`, Section 4).

## Main declarations

* `cor_4_8_1_real`, `cor_4_8_1_padic`: everywhere convergence over $\mathbb{R}$ and
  $\mathbb{Q}_p$ when the exponent parameter $N$ in $\phi_{\gamma, \delta}^{\epsilon, q}$ is
  replaced by a polynomial $P_k(n)$ of degree $k \ge 1$ (Corollary 4.8.1).
* `summationFormulaTerm`, `summationFormulaTerm_eq_sub`: the $n$-th summand of Equation (14)
  and its telescoping representation $(a_{n+1}(x) - a_n(x)) / x^\delta$ for $x \neq 0$.
* `thm_4_9_real`, `thm_4_9_padic`: exact rational evaluation of the series in Equation (14) to
  $-(\delta!)^{\delta-1} / (q + (\delta!)^{N\delta}) \in \mathbb{Q}$ for all nonzero $x$ in
  $\mathbb{R}$ and in $\mathbb{Q}_p$ (Theorem 4.9).
-/

@[expose] public section

namespace Papers.arxiv_1809_07705

open scoped Topology
open Filter

/-! ### Corollary 4.8.1: Polynomial exponent $P_k(n)$ -/

private lemma leadingCoeff_mul_pow_le_eval (P : Polynomial ℕ) (n : ℕ) :
    P.leadingCoeff * n ^ P.natDegree ≤ P.eval n := by
  by_cases hP : P = 0
  · simp [hP]
  · rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    exact Finset.single_le_sum (f := fun i ↦ P.coeff i * n ^ i)
      (fun _ _ ↦ Nat.zero_le _) (Polynomial.natDegree_mem_support_of_ne_zero hP)

private lemma one_le_eval_of_one_le_degree {P : Polynomial ℕ} (hP : 1 ≤ P.degree)
    {n : ℕ} (hn : 1 ≤ n) : 1 ≤ P.eval n := by
  have hne : P ≠ 0 := by
    rintro rfl
    simp at hP
  have hnatDeg : 1 ≤ P.natDegree := Polynomial.le_natDegree_of_coe_le_degree hP
  have hlead : 1 ≤ P.leadingCoeff :=
    Nat.one_le_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hne)
  have hmon := leadingCoeff_mul_pow_le_eval P n
  have hpow : 1 ≤ n ^ P.natDegree := Nat.one_le_pow _ _ hn
  nlinarith

private lemma two_le_eval_of_one_le_degree {P : Polynomial ℕ} (hP : 1 ≤ P.degree)
    {n : ℕ} (hn : 2 ≤ n) : 2 ≤ P.eval n := by
  have hne : P ≠ 0 := by
    rintro rfl
    simp at hP
  have hnatDeg : 1 ≤ P.natDegree := Polynomial.le_natDegree_of_coe_le_degree hP
  have hlead : 1 ≤ P.leadingCoeff :=
    Nat.one_le_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hne)
  have hmon := leadingCoeff_mul_pow_le_eval P n
  have hpow : n ≤ n ^ P.natDegree := Nat.le_self_pow (by omega) n
  nlinarith

private lemma summable_norm_phiTerm_padic {p : ℕ} [Fact p.Prime] {γ δ N : ℕ} (hγ : 0 < γ)
    (hN : 1 ≤ N) {ε q : ℚ} (hε : ε = 1 ∨ ε = -1) (hq : 0 < q) (x : ℚ_[p]) :
    Summable (fun n ↦ ‖phiTerm ℚ_[p] γ δ N ε q x n‖) := by
  have hq_ne : algebraMap ℚ ℚ_[p] q ≠ 0 := by
    rw [eq_ratCast]
    exact Rat.cast_ne_zero.mpr hq.ne'
  have hq_norm_pos : 0 < ‖algebraMap ℚ ℚ_[p] q‖ := norm_pos_iff.mpr hq_ne
  have hm_tendsto : Tendsto (fun n ↦ γ * n + δ) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by nlinarith : ∀ n, n ≤ γ * n + δ) tendsto_id
  have hfac_norm_tendsto : Tendsto (fun n ↦ ‖(Nat.factorial (γ * n + δ) : ℚ_[p])‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp
      ((TauCeti.tendsto_padic_natCast_factorial p).comp hm_tendsto)
  have hev_den : ∀ᶠ n in atTop,
      ‖algebraMap ℚ ℚ_[p] q + ((Nat.factorial (γ * n + δ) : ℚ_[p]) ^ (N * (γ * n + δ)))‖ =
        ‖algebraMap ℚ ℚ_[p] q‖ := by
    have hev1 : ∀ᶠ n in atTop,
        ‖(Nat.factorial (γ * n + δ) : ℚ_[p])‖ < min 1 ‖algebraMap ℚ ℚ_[p] q‖ :=
      (tendsto_order.mp hfac_norm_tendsto).2 _ (lt_min zero_lt_one hq_norm_pos)
    have hev2 : ∀ᶠ n in atTop, 1 ≤ N * (γ * n + δ) := by
      refine (tendsto_id.eventually_ge_atTop 1).mono fun n hn1 ↦ ?_
      have hn_le : n ≤ γ * n + δ := by nlinarith
      exact hn1.trans (hn_le.trans (Nat.le_mul_of_pos_left _ hN))
    filter_upwards [hev1, hev2] with n hn1 hn2
    have hpow_lt : ‖(Nat.factorial (γ * n + δ) : ℚ_[p]) ^ (N * (γ * n + δ))‖ <
        ‖algebraMap ℚ ℚ_[p] q‖ := by
      rw [norm_pow]
      calc
        ‖(Nat.factorial (γ * n + δ) : ℚ_[p])‖ ^ (N * (γ * n + δ))
            ≤ ‖(Nat.factorial (γ * n + δ) : ℚ_[p])‖ ^ 1 :=
              pow_le_pow_of_le_one (norm_nonneg _)
                (hn1.le.trans (min_le_left _ _)) hn2
        _ = ‖(Nat.factorial (γ * n + δ) : ℚ_[p])‖ := pow_one _
        _ < ‖algebraMap ℚ ℚ_[p] q‖ := hn1.trans_le (min_le_right _ _)
    refine le_antisymm
      ((IsUltrametricDist.norm_add_le_max _ _).trans_eq (max_eq_left hpow_lt.le)) ?_
    have hb := IsUltrametricDist.norm_add_le_max
      (algebraMap ℚ ℚ_[p] q + ((Nat.factorial (γ * n + δ) : ℚ_[p]) ^ (N * (γ * n + δ))))
      (-((Nat.factorial (γ * n + δ) : ℚ_[p]) ^ (N * (γ * n + δ))))
    rw [add_neg_cancel_right, norm_neg] at hb
    exact (le_max_iff.mp hb).resolve_right (not_le_of_gt hpow_lt)
  have hev_num : ∀ᶠ n in atTop,
      ‖((Nat.factorial (γ * n + δ) : ℚ_[p]) ^ (γ * n + δ)) *
        (x ^ (γ * n + δ) / (Nat.factorial (γ * n + δ) : ℚ_[p]))‖ ≤ (1 / 2 : ℝ) ^ n := by
    have hev_m : ∀ᶠ n in atTop, 2 ≤ γ * n + δ := hm_tendsto.eventually_ge_atTop 2
    have hev_small : ∀ᶠ n in atTop,
        ‖(Nat.factorial (γ * n + δ) : ℚ_[p])‖ * (‖x‖ + 1) ^ 2 ≤ 1 / 4 := by
      have hmul := hfac_norm_tendsto.mul_const ((‖x‖ + 1) ^ 2)
      rw [zero_mul] at hmul
      exact ((tendsto_order.mp hmul).2 (1 / 4) (by norm_num)).mono fun _ h ↦ h.le
    filter_upwards [hev_m, hev_small] with n hm2 hsm
    set m := γ * n + δ
    have hfac_ne : (Nat.factorial m : ℚ_[p]) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hfac_le_one : ‖(Nat.factorial m : ℚ_[p])‖ ≤ 1 := by
      simpa [PadicInt.norm_def] using PadicInt.norm_le_one (Nat.factorial m : ℤ_[p])
    have hsimp : ((Nat.factorial m : ℚ_[p]) ^ m) * (x ^ m / (Nat.factorial m : ℚ_[p])) =
        (Nat.factorial m : ℚ_[p]) ^ (m - 1) * x ^ m := by
      obtain ⟨m', hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [hm_eq, Nat.succ_sub_one, pow_succ, mul_assoc, mul_div_cancel₀ _ (by rwa [← hm_eq])]
    rw [hsimp, norm_mul, norm_pow, norm_pow]
    have hexp_ge : m ≤ 2 * (m - 1) := by omega
    have hfac_sq : ‖(Nat.factorial m : ℚ_[p])‖ ^ (2 * (m - 1)) ≤ ‖(Nat.factorial m : ℚ_[p])‖ ^ m :=
      pow_le_pow_of_le_one (norm_nonneg _) hfac_le_one hexp_ge
    have hprod_le : ‖(Nat.factorial m : ℚ_[p])‖ * ‖x‖ ^ 2 ≤ 1 / 4 := by
      have h1 : ‖x‖ ^ 2 ≤ (‖x‖ + 1) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right zero_le_one) 2
      calc
        ‖(Nat.factorial m : ℚ_[p])‖ * ‖x‖ ^ 2
            ≤ ‖(Nat.factorial m : ℚ_[p])‖ * (‖x‖ + 1) ^ 2 :=
              mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ ≤ 1 / 4 := hsm
    have hsq_le :
        (‖(Nat.factorial m : ℚ_[p])‖ ^ (m - 1) * ‖x‖ ^ m) ^ 2 ≤ ((1 / 2 : ℝ) ^ m) ^ 2 := by
      calc
        (‖(Nat.factorial m : ℚ_[p])‖ ^ (m - 1) * ‖x‖ ^ m) ^ 2
            = ‖(Nat.factorial m : ℚ_[p])‖ ^ (2 * (m - 1)) * (‖x‖ ^ 2) ^ m := by
                rw [mul_pow, ← pow_mul, ← pow_mul]
                ring
        _ ≤ ‖(Nat.factorial m : ℚ_[p])‖ ^ m * (‖x‖ ^ 2) ^ m :=
              mul_le_mul_of_nonneg_right hfac_sq (by positivity)
        _ = (‖(Nat.factorial m : ℚ_[p])‖ * ‖x‖ ^ 2) ^ m := (mul_pow _ _ _).symm
        _ ≤ (1 / 4 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hprod_le m
        _ = ((1 / 2 : ℝ) ^ m) ^ 2 := by
              rw [← pow_mul, mul_comm m 2, pow_mul]
              norm_num
    have hle_half_m : ‖(Nat.factorial m : ℚ_[p])‖ ^ (m - 1) * ‖x‖ ^ m ≤ (1 / 2 : ℝ) ^ m :=
      le_of_sq_le_sq hsq_le (by positivity)
    have hn_le_m : n ≤ m := by dsimp [m]; nlinarith
    exact hle_half_m.trans (pow_le_pow_of_le_one (by positivity) (by norm_num) hn_le_m)
  have hbound : ∀ᶠ n in atTop,
      ‖phiTerm ℚ_[p] γ δ N ε q x n‖ ≤ ‖algebraMap ℚ ℚ_[p] q‖⁻¹ * (1 / 2 : ℝ) ^ n := by
    filter_upwards [hev_den, hev_num] with n hden hnum
    rw [phiTerm_def]
    have hε_norm : ‖algebraMap ℚ ℚ_[p] (ε ^ n)‖ = 1 := by
      rcases hε with rfl | rfl <;> simp
    rw [norm_mul, norm_mul, hε_norm, one_mul, norm_div, hden, div_eq_inv_mul, mul_assoc,
      ← norm_mul]
    exact mul_le_mul_of_nonneg_left hnum (by positivity)
  have hgeom : Summable (fun n ↦ ‖algebraMap ℚ ℚ_[p] q‖⁻¹ * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_norm_bounded_eventually hgeom (Nat.cofinite_eq_atTop ▸ ?_)
  simpa only [Real.norm_eq_abs, abs_norm] using hbound

/-- Corollary 4.8.1 (real case, `arXiv:1809.07705`, Section 4): if $P_k(n) \in \mathbb{N}[n]$ has
degree $k \ge 1$, $\epsilon = \pm 1$, $q > 0$, $\gamma \ge 1$, and $\delta \ge 0$, then
$\phi_{\gamma, \delta}^{\epsilon, q}(x)$ with exponent $P_k(n)(\gamma n + \delta)$ converges for
all $x \in \mathbb{R}$. -/
theorem cor_4_8_1_real {γ δ : ℕ} (hγ : 0 < γ) {P : Polynomial ℕ} (hP : 1 ≤ P.degree)
    {ε q : ℚ} (hε : ε = 1 ∨ ε = -1) (hq : 0 < q) (x : ℝ) :
    Summable (phiPolyTerm ℝ γ δ P ε q x) := by
  have hbase := (thm_4_8_real (δ := δ) hγ (by decide : 1 ≤ 2) hε hq x).norm
  have hev : ∀ᶠ n in atTop, ‖phiPolyTerm ℝ γ δ P ε q x n‖ ≤ ‖phiTerm ℝ γ δ 2 ε q x n‖ := by
    rw [eventually_atTop]
    refine ⟨2, fun n hn ↦ ?_⟩
    rw [phiPolyTerm_def, phiTerm_def, phiTerm_def]
    set m := γ * n + δ
    have hPn : 2 ≤ P.eval n := two_le_eval_of_one_le_degree hP hn
    have hq_pos : (0 : ℝ) < algebraMap ℚ ℝ q := by
      rw [eq_ratCast]
      exact_mod_cast hq
    have hfac_ge_one : (1 : ℝ) ≤ (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hpow_le : (Nat.factorial m : ℝ) ^ (2 * m) ≤ (Nat.factorial m : ℝ) ^ (P.eval n * m) :=
      pow_le_pow_right₀ hfac_ge_one (Nat.mul_le_mul_right m hPn)
    have hden_pos : 0 < algebraMap ℚ ℝ q + (Nat.factorial m : ℝ) ^ (2 * m) := by positivity
    have hden_le : algebraMap ℚ ℝ q + (Nat.factorial m : ℝ) ^ (2 * m) ≤
        algebraMap ℚ ℝ q + (Nat.factorial m : ℝ) ^ (P.eval n * m) := by linarith
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_div, norm_div, norm_div,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.factorial m : ℝ) ^ m),
      Real.norm_of_nonneg hden_pos.le, Real.norm_of_nonneg (hden_pos.trans_le hden_le).le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  exact Summable.of_norm_bounded_eventually hbase (Nat.cofinite_eq_atTop ▸ hev)

/-- Corollary 4.8.1 ($p$-adic case, `arXiv:1809.07705`, Section 4): if $P_k(n) \in \mathbb{N}[n]$
has degree $k \ge 1$, $\epsilon = \pm 1$, $q > 0$, $\gamma \ge 1$, and $\delta \ge 0$, then
$\phi_{\gamma, \delta}^{\epsilon, q}(x)$ with exponent $P_k(n)(\gamma n + \delta)$ converges for
all $x \in \mathbb{Q}_p$ and every prime $p$. -/
theorem cor_4_8_1_padic {p : ℕ} [Fact p.Prime] {γ δ : ℕ} (hγ : 0 < γ)
    {P : Polynomial ℕ} (hP : 1 ≤ P.degree) {ε q : ℚ} (hε : ε = 1 ∨ ε = -1)
    (hq : 0 < q) (x : ℚ_[p]) :
    Summable (phiPolyTerm ℚ_[p] γ δ P ε q x) := by
  have hbase := summable_norm_phiTerm_padic (p := p) (δ := δ) hγ (le_refl 1) hε hq x
  have hq_ne : algebraMap ℚ ℚ_[p] q ≠ 0 := by
    rw [eq_ratCast]
    exact Rat.cast_ne_zero.mpr hq.ne'
  have hq_norm_pos : 0 < ‖algebraMap ℚ ℚ_[p] q‖ := norm_pos_iff.mpr hq_ne
  have hm_tendsto : Tendsto (fun n ↦ γ * n + δ) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by nlinarith : ∀ n, n ≤ γ * n + δ) tendsto_id
  have hfac_norm_tendsto : Tendsto (fun n ↦ ‖(Nat.factorial (γ * n + δ) : ℚ_[p])‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp
      ((TauCeti.tendsto_padic_natCast_factorial p).comp hm_tendsto)
  have hev_small : ∀ᶠ n in atTop,
      ‖(Nat.factorial (γ * n + δ) : ℚ_[p])‖ < min 1 ‖algebraMap ℚ ℚ_[p] q‖ :=
    (tendsto_order.mp hfac_norm_tendsto).2 _ (lt_min zero_lt_one hq_norm_pos)
  have hev_n1 : ∀ᶠ n in atTop, 1 ≤ n := eventually_ge_atTop 1
  have hev_m1 : ∀ᶠ n in atTop, 1 ≤ γ * n + δ := hm_tendsto.eventually_ge_atTop 1
  have hev : ∀ᶠ n in atTop,
      ‖phiPolyTerm ℚ_[p] γ δ P ε q x n‖ ≤ ‖phiTerm ℚ_[p] γ δ 1 ε q x n‖ := by
    filter_upwards [hev_small, hev_n1, hev_m1] with n hsm hn1 hm1
    rw [phiPolyTerm_def, phiTerm_def, phiTerm_def]
    set m := γ * n + δ
    have hPn : 1 ≤ P.eval n := one_le_eval_of_one_le_degree hP hn1
    have hpow1 : ‖(Nat.factorial m : ℚ_[p]) ^ (1 * m)‖ < ‖algebraMap ℚ ℚ_[p] q‖ := by
      rw [norm_pow]
      calc
        ‖(Nat.factorial m : ℚ_[p])‖ ^ (1 * m) ≤ ‖(Nat.factorial m : ℚ_[p])‖ ^ 1 :=
          pow_le_pow_of_le_one (norm_nonneg _) (hsm.le.trans (min_le_left _ _)) (by omega)
        _ = ‖(Nat.factorial m : ℚ_[p])‖ := pow_one _
        _ < ‖algebraMap ℚ ℚ_[p] q‖ := hsm.trans_le (min_le_right _ _)
    have hpowP : ‖(Nat.factorial m : ℚ_[p]) ^ (P.eval n * m)‖ < ‖algebraMap ℚ ℚ_[p] q‖ := by
      rw [norm_pow]
      calc
        ‖(Nat.factorial m : ℚ_[p])‖ ^ (P.eval n * m) ≤ ‖(Nat.factorial m : ℚ_[p])‖ ^ 1 :=
          pow_le_pow_of_le_one (norm_nonneg _) (hsm.le.trans (min_le_left _ _))
            (by nlinarith)
        _ = ‖(Nat.factorial m : ℚ_[p])‖ := pow_one _
        _ < ‖algebraMap ℚ ℚ_[p] q‖ := hsm.trans_le (min_le_right _ _)
    have hden1 : ‖algebraMap ℚ ℚ_[p] q + (Nat.factorial m : ℚ_[p]) ^ (1 * m)‖ =
        ‖algebraMap ℚ ℚ_[p] q‖ := by
      refine le_antisymm
        ((IsUltrametricDist.norm_add_le_max _ _).trans_eq (max_eq_left hpow1.le)) ?_
      have hb := IsUltrametricDist.norm_add_le_max
        (algebraMap ℚ ℚ_[p] q + (Nat.factorial m : ℚ_[p]) ^ (1 * m))
        (-((Nat.factorial m : ℚ_[p]) ^ (1 * m)))
      rw [add_neg_cancel_right, norm_neg] at hb
      exact (le_max_iff.mp hb).resolve_right (not_le_of_gt hpow1)
    have hdenP : ‖algebraMap ℚ ℚ_[p] q + (Nat.factorial m : ℚ_[p]) ^ (P.eval n * m)‖ =
        ‖algebraMap ℚ ℚ_[p] q‖ := by
      refine le_antisymm
        ((IsUltrametricDist.norm_add_le_max _ _).trans_eq (max_eq_left hpowP.le)) ?_
      have hb := IsUltrametricDist.norm_add_le_max
        (algebraMap ℚ ℚ_[p] q + (Nat.factorial m : ℚ_[p]) ^ (P.eval n * m))
        (-((Nat.factorial m : ℚ_[p]) ^ (P.eval n * m)))
      rw [add_neg_cancel_right, norm_neg] at hb
      exact (le_max_iff.mp hb).resolve_right (not_le_of_gt hpowP)
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_div, norm_div, norm_div, hden1, hdenP]
  exact Summable.of_norm_bounded_eventually hbase (Nat.cofinite_eq_atTop ▸ hev)

/-! ### Theorem 4.9: Telescoping rational summation formula -/

/-- General $n$-th summand of the rational summation formula (14) in Theorem 4.9 of
`arXiv:1809.07705` over a field $K$ (`ℝ` or `ℚ_[p]`), where $(\gamma n + \delta + 1)_\gamma =
\prod_{j=0}^{\gamma - 1} (\gamma n + \delta + 1 + j)$. -/
noncomputable def summationFormulaTerm (K : Type*) [Field K] [CharZero K]
    (γ δ N : ℕ) (q : ℚ) (x : K) (n : ℕ) : K :=
  let m := γ * n + δ
  let m' := γ * (n + 1) + δ
  let poch := ∏ j ∈ Finset.range γ, (((m + 1 + j : ℕ) : K))
  ((Nat.factorial m : K) ^ ((m : ℤ) - 1)) * x ^ (γ * n) *
    ((((Nat.factorial m' : K) ^ γ) * (poch ^ ((m : ℤ) - 1)) /
      (algebraMap ℚ K q + (Nat.factorial m' : K) ^ (N * m'))) * x ^ γ -
      1 / (algebraMap ℚ K q + (Nat.factorial m : K) ^ (N * m)))

private noncomputable def telescopingTerm (K : Type*) [Field K] [CharZero K]
    (γ δ N : ℕ) (q : ℚ) (x : K) (n : ℕ) : K :=
  let m := γ * n + δ
  ((Nat.factorial m : K) ^ ((m : ℤ) - 1)) /
    (algebraMap ℚ K q + (Nat.factorial m : K) ^ (N * m)) * x ^ m

private lemma factorial_mul_range_prod (K : Type*) [CommSemiring K] (m γ : ℕ) :
    (Nat.factorial m : K) * (∏ j ∈ Finset.range γ, (((m + 1 + j : ℕ) : K))) =
      (Nat.factorial (m + γ) : K) := by
  induction γ with
  | zero => simp
  | succ γ ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, Nat.add_right_comm m 1 γ,
      ← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul, mul_comm]

/-- Key telescoping identity (Equations (11)–(13) of `arXiv:1809.07705`): for $\gamma \ge 1$ and
$x \neq 0$, the $n$-th summand of Equation (14) equals $(a_{n+1}(x) - a_n(x)) / x^\delta$, where
$a_n(x) = \frac{((\gamma n+\delta)!)^{\gamma n+\delta-1}}
{q + ((\gamma n+\delta)!)^{N(\gamma n+\delta)}} x^{\gamma n + \delta}$. -/
theorem summationFormulaTerm_eq_sub {K : Type*} [Field K] [CharZero K]
    {γ : ℕ} (hγ : 0 < γ) (δ N : ℕ) (q : ℚ) {x : K} (hx : x ≠ 0) (n : ℕ) :
    summationFormulaTerm K γ δ N q x n =
      (let m := γ * n + δ
       let m' := γ * (n + 1) + δ
       (((Nat.factorial m' : K) ^ ((m' : ℤ) - 1)) /
         (algebraMap ℚ K q + (Nat.factorial m' : K) ^ (N * m')) * x ^ m') / x ^ δ -
       (((Nat.factorial m : K) ^ ((m : ℤ) - 1)) /
         (algebraMap ℚ K q + (Nat.factorial m : K) ^ (N * m)) * x ^ m) / x ^ δ) := by
  have _ := hγ
  dsimp only [summationFormulaTerm]
  set m := γ * n + δ
  set m' := γ * (n + 1) + δ
  set poch := ∏ j ∈ Finset.range γ, (((m + 1 + j : ℕ) : K))
  have hm' : m' = m + γ := by dsimp [m', m]; ring
  have hpoch : (Nat.factorial m : K) * poch = (Nat.factorial m' : K) := by
    rw [hm']
    exact factorial_mul_range_prod K m γ
  have hfac'_ne : (Nat.factorial m' : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m')
  have hexp_eq : (γ : ℤ) + ((m : ℤ) - 1) = (m' : ℤ) - 1 := by omega
  have hexp_fac : ((Nat.factorial m : K) ^ ((m : ℤ) - 1)) *
      (((Nat.factorial m' : K) ^ γ) * (poch ^ ((m : ℤ) - 1))) =
      ((Nat.factorial m' : K) ^ ((m' : ℤ) - 1)) := by
    calc
      ((Nat.factorial m : K) ^ ((m : ℤ) - 1)) *
          (((Nat.factorial m' : K) ^ γ) * (poch ^ ((m : ℤ) - 1)))
          = ((Nat.factorial m' : K) ^ γ) * (((Nat.factorial m : K) * poch) ^ ((m : ℤ) - 1)) := by
              rw [mul_zpow]
              ring
      _ = ((Nat.factorial m' : K) ^ (γ : ℤ)) * ((Nat.factorial m' : K) ^ ((m : ℤ) - 1)) := by
            rw [hpoch, zpow_natCast]
      _ = ((Nat.factorial m' : K) ^ ((γ : ℤ) + ((m : ℤ) - 1))) := (zpow_add₀ hfac'_ne _ _).symm
      _ = ((Nat.factorial m' : K) ^ ((m' : ℤ) - 1)) := by rw [hexp_eq]
  have hxδ : x ^ δ ≠ 0 := pow_ne_zero δ hx
  have hx_m : x ^ (γ * n) = x ^ m / x ^ δ := by
    dsimp [m]
    rw [pow_add, mul_div_cancel_right₀ _ hxδ]
  have hx_m' : x ^ m * x ^ γ = x ^ m' := by
    rw [hm', ← pow_add]
  rw [mul_sub, hx_m]
  congr 1
  · calc
      ((Nat.factorial m : K) ^ ((m : ℤ) - 1)) * (x ^ m / x ^ δ) *
          ((((Nat.factorial m' : K) ^ γ) * (poch ^ ((m : ℤ) - 1)) /
            (algebraMap ℚ K q + (Nat.factorial m' : K) ^ (N * m'))) * x ^ γ)
          = (((Nat.factorial m : K) ^ ((m : ℤ) - 1)) *
              (((Nat.factorial m' : K) ^ γ) * (poch ^ ((m : ℤ) - 1))) /
              (algebraMap ℚ K q + (Nat.factorial m' : K) ^ (N * m'))) *
            (x ^ m * x ^ γ) / x ^ δ := by ring
      _ = (((Nat.factorial m' : K) ^ ((m' : ℤ) - 1)) /
              (algebraMap ℚ K q + (Nat.factorial m' : K) ^ (N * m')) * x ^ m') / x ^ δ := by
            rw [hexp_fac, hx_m']
  · ring

private lemma norm_telescopingTerm_eq_phiTerm {K : Type*} [NormedField K] [CharZero K]
    (γ δ N : ℕ) (q : ℚ) (x : K) (n : ℕ) :
    ‖telescopingTerm K γ δ N q x n‖ = ‖phiTerm K γ δ N (-1) q x n‖ := by
  dsimp only [telescopingTerm]
  rw [phiTerm_def]
  set m := γ * n + δ
  have hneg1 : ‖algebraMap ℚ K ((-1 : ℚ) ^ n)‖ = 1 := by
    rw [map_pow, map_neg, map_one, norm_pow, norm_neg, norm_one, one_pow]
  have hfac_ne : (Nat.factorial m : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hnum : ((Nat.factorial m : K) ^ m) * (x ^ m / (Nat.factorial m : K)) =
      ((Nat.factorial m : K) ^ ((m : ℤ) - 1)) * x ^ m := by
    calc
      ((Nat.factorial m : K) ^ m) * (x ^ m / (Nat.factorial m : K))
          = ((Nat.factorial m : K) ^ (m : ℤ) * (Nat.factorial m : K)⁻¹) * x ^ m := by
              rw [zpow_natCast]
              ring
      _ = ((Nat.factorial m : K) ^ ((m : ℤ) - 1)) * x ^ m := by
            rw [sub_eq_add_neg, zpow_add₀ hfac_ne, zpow_neg_one]
  calc
    ‖((Nat.factorial m : K) ^ ((m : ℤ) - 1)) /
        (algebraMap ℚ K q + (Nat.factorial m : K) ^ (N * m)) * x ^ m‖
        = ‖(((Nat.factorial m : K) ^ ((m : ℤ) - 1)) * x ^ m) /
            (algebraMap ℚ K q + (Nat.factorial m : K) ^ (N * m))‖ := by ring_nf
    _ = ‖(((Nat.factorial m : K) ^ m) * (x ^ m / (Nat.factorial m : K))) /
            (algebraMap ℚ K q + (Nat.factorial m : K) ^ (N * m))‖ := by rw [hnum]
    _ = ‖algebraMap ℚ K ((-1 : ℚ) ^ n) *
          (((Nat.factorial m : K) ^ m) / (algebraMap ℚ K q + (Nat.factorial m : K) ^ (N * m))) *
          (x ^ m / (Nat.factorial m : K))‖ := by
        rw [norm_mul, norm_mul, hneg1, one_mul, norm_div, norm_div, norm_mul]
        ring

private lemma hasSum_sub_of_summable {α : Type*} [NormedAddCommGroup α] [CompleteSpace α]
    {b : ℕ → α} (hb : Summable b) :
    HasSum (fun n ↦ b (n + 1) - b n) (-b 0) := by
  have hsub_sum : Summable (fun n ↦ b (n + 1) - b n) :=
    (hb.comp_injective (add_left_injective 1)).sub hb
  rw [hsub_sum.hasSum_iff_tendsto_nat]
  have htel : (fun M ↦ ∑ n ∈ Finset.range M, (b (n + 1) - b n)) = fun M ↦ b M - b 0 := by
    ext M
    exact Finset.sum_range_sub b M
  rw [htel]
  simpa using hb.tendsto_atTop_zero.sub_const (b 0)

/-- Theorem 4.9 (real case, `arXiv:1809.07705`, Section 4): for $\gamma \ge 1$, $\delta \ge 0$,
$N \ge 1$, $q > 0$, and every $x \neq 0$ in $\mathbb{R}$, the series in Equation (14) converges
to the rational number $-(\delta!)^{\delta-1} / (q + (\delta!)^{N\delta})$. -/
theorem thm_4_9_real {γ δ N : ℕ} (hγ : 0 < γ) (hN : 1 ≤ N)
    {q : ℚ} (hq : 0 < q) {x : ℝ} (hx : x ≠ 0) :
    HasSum (summationFormulaTerm ℝ γ δ N q x)
      (algebraMap ℚ ℝ (-(((Nat.factorial δ : ℚ) ^ ((δ : ℤ) - 1)) /
        (q + (Nat.factorial δ : ℚ) ^ (N * δ))))) := by
  have hphi := (thm_4_8_real (δ := δ) hγ hN (Or.inr rfl) hq x).norm
  have htel_sum : Summable (telescopingTerm ℝ γ δ N q x) := by
    refine Summable.of_norm_bounded hphi fun n ↦ ?_
    rw [norm_telescopingTerm_eq_phiTerm]
  have hdiv_sum : Summable (fun n ↦ telescopingTerm ℝ γ δ N q x n / x ^ δ) :=
    htel_sum.div_const (x ^ δ)
  have hsub := hasSum_sub_of_summable hdiv_sum
  have hcongr : (fun n ↦ telescopingTerm ℝ γ δ N q x (n + 1) / x ^ δ -
      telescopingTerm ℝ γ δ N q x n / x ^ δ) = summationFormulaTerm ℝ γ δ N q x := by
    ext n
    exact (summationFormulaTerm_eq_sub hγ δ N q hx n).symm
  rw [hcongr] at hsub
  convert hsub using 1
  dsimp only [telescopingTerm]
  simp only [Nat.mul_zero, Nat.zero_add, map_neg, map_div₀, map_zpow₀,
    map_pow, map_natCast, map_add]
  rw [mul_div_cancel_right₀ _ (pow_ne_zero δ hx)]

/-- Theorem 4.9 ($p$-adic case, `arXiv:1809.07705`, Section 4): for $\gamma \ge 1$, $\delta \ge 0$,
$N \ge 1$, $q > 0$, and every $x \neq 0$ in $\mathbb{Q}_p$, the series in Equation (14) converges
in $\mathbb{Q}_p$ to the rational number $-(\delta!)^{\delta-1} / (q + (\delta!)^{N\delta})$. -/
theorem thm_4_9_padic {p : ℕ} [Fact p.Prime] {γ δ N : ℕ} (hγ : 0 < γ) (hN : 1 ≤ N)
    {q : ℚ} (hq : 0 < q) {x : ℚ_[p]} (hx : x ≠ 0) :
    HasSum (summationFormulaTerm ℚ_[p] γ δ N q x)
      (algebraMap ℚ ℚ_[p] (-(((Nat.factorial δ : ℚ) ^ ((δ : ℤ) - 1)) /
        (q + (Nat.factorial δ : ℚ) ^ (N * δ))))) := by
  have hphi := summable_norm_phiTerm_padic (p := p) (δ := δ) hγ hN (Or.inr rfl) hq x
  have htel_sum : Summable (telescopingTerm ℚ_[p] γ δ N q x) := by
    refine Summable.of_norm_bounded hphi fun n ↦ ?_
    rw [norm_telescopingTerm_eq_phiTerm]
  have hdiv_sum : Summable (fun n ↦ telescopingTerm ℚ_[p] γ δ N q x n / x ^ δ) :=
    htel_sum.div_const (x ^ δ)
  have hsub := hasSum_sub_of_summable hdiv_sum
  have hcongr : (fun n ↦ telescopingTerm ℚ_[p] γ δ N q x (n + 1) / x ^ δ -
      telescopingTerm ℚ_[p] γ δ N q x n / x ^ δ) = summationFormulaTerm ℚ_[p] γ δ N q x := by
    ext n
    exact (summationFormulaTerm_eq_sub hγ δ N q hx n).symm
  rw [hcongr] at hsub
  convert hsub using 1
  dsimp only [telescopingTerm]
  simp only [Nat.mul_zero, Nat.zero_add, map_neg, map_div₀, map_zpow₀,
    map_pow, map_natCast, map_add]
  rw [mul_div_cancel_right₀ _ (pow_ne_zero δ hx)]

end Papers.arxiv_1809_07705
