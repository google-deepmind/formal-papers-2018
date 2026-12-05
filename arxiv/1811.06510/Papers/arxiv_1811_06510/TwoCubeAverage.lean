module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup Rao, Amir Yehudayoff,
   "Anti-concentration in most directions", arXiv:1811.06510v2 (v2, 2019-03-04),
   https://arxiv.org/abs/1811.06510. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1811_06510.StrictConvexity
public import Papers.arxiv_1811_06510.TwoCubeConditioning

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Average-Direction Two-Cube Fourier Decay (Lemma 11)

This module formalizes Lemma 11 (Section 4.2) from Rao and Yehudayoff,
*"Anti-concentration in most directions"* (`arXiv:1811.06510v2`, `CC BY 4.0`):

* For every `κ > 0` and `0 < c₀ ≤ 1`, there exists `c > 0` such that for any `0 < ν ≤ 1`,
  `η : ℝ`, non-degenerate two-cube `A = twoCube u v ⊆ ℤ^n` (`∀ j, u j ≠ v j`) with
  differences `d_j = u_j - v_j`, `PMF`s `Y` on `ℤ^n` and `X` supported in `A`, and `y : Fin n → ℤ`:
  `(E_X[∏_{j ∈ J(y)} (1 - c₀ ν sin^2(φ_j(X, y) + X_j η))]) ^ (1 + ν) ≤
    E_X[exp(-c ν ∑_{j ∈ G(X, y)} sin^2(d_j η))]`.

Following lines 1369–1449 of the paper, we first prove the generalized statement
`lemma_techU2_gen` for arbitrary `J : Finset (Fin n)` and arbitrary suffix-measurable phase
functions `φ j` depending only on `x_{> j}`, by reverse coordinate induction (`Fin.snoc` /
`Fin.init`) combining `clm_minPhi_prob` (Claim 9) and `one_good_choice_sq`
(Claim 7), and then specialize to `J = goodJ Y κ y` and `φ j x = condPhase Y η x j y`.

## Main declarations

* `Papers.arxiv_1811_06510.lemma_techU2_gen`:
  generalized reverse-coordinate induction bound over arbitrary index sets `J` and
  suffix-measurable phase functions `φ`.
* `Papers.arxiv_1811_06510.lemma_techU2`:
  Section 4.2 Lemma 11 specialized to `goodJ Y κ y` and `condPhase Y η · j y`.

## Source correspondence

* `main.tex` (`arXiv:1811.06510v2`):
  * Lemma 11 (lines 1375–1450): `lemma_techU2_gen`, `lemma_techU2`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_1811_06510

section AverageDirectionTwoCubeBound

private lemma rpow_mean_two_le_avg {p1 p2 a b ν : ℝ} (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2)
    (hsum : p1 + p2 = 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hν : 0 < ν) :
    (p1 * a + p2 * b) ^ (1 + ν) ≤ p1 * a ^ (1 + ν) + p2 * b ^ (1 + ν) := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 2))
    ![p1, p2] ![a, b]
    (by rintro i _; fin_cases i <;> [exact hp1; exact hp2])
    (by simp [Fin.sum_univ_two, hsum])
    (by rintro i _; fin_cases i <;> [exact ha; exact hb])
    (by linarith only [hν] : (1 : ℝ) ≤ 1 + ν)
  simpa [Fin.sum_univ_two] using h

private lemma two_branch_avg_step_wlog {κ c₀ c₁ ν su sv dη pu pv Zu Zv : ℝ}
    (hκ0 : 0 < κ) (hc₀0 : 0 < c₀) (hc₀1 : c₀ ≤ 1) (hc₁0 : 0 < c₁) (hc₁1 : c₁ ≤ 1 / 2)
    (hminPhi : ∀ {p₁ pm₁ α₁ αm₁ ζ : ℝ}, 0 ≤ p₁ → 0 ≤ pm₁ → p₁ + pm₁ = 1 →
      κ ≤ min p₁ pm₁ → 0 ≤ αm₁ → 2 * αm₁ ≤ α₁ → 0 < ζ → ζ ≤ 1 →
        (p₁ * α₁ + pm₁ * αm₁) ^ (1 + ζ) ≤
          (1 - c₁ * ζ) * (p₁ * α₁ ^ (1 + ζ) + pm₁ * αm₁ ^ (1 + ζ)))
    (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    (hpu0 : 0 ≤ pu) (hpv0 : 0 ≤ pv) (hp_sum : pu + pv = 1) (hκ_min : κ ≤ min pu pv)
    (hZu0 : 0 ≤ Zu) (hZv0 : 0 ≤ Zv) (hZv_le : Zv ≤ Zu)
    (hsu0 : 0 ≤ su) (hsu1 : su ≤ 1) (hsv0 : 0 ≤ sv) (hsv1 : sv ≤ 1)
    (hd0 : 0 ≤ dη) (hd1 : dη ≤ 1) (hone : dη / 4 ≤ max su sv) :
    (pu * (1 - c₀ * ν * su) * Zu + pv * (1 - c₀ * ν * sv) * Zv) ^ (1 + ν) ≤
      Real.exp (-(min c₁ (κ * c₀ / 8)) * ν * dη) * (pu * Zu ^ (1 + ν) + pv * Zv ^ (1 + ν)) := by
  set c : ℝ := min c₁ (κ * c₀ / 8)
  have hc0 : 0 < c := lt_min hc₁0 (div_pos (mul_pos hκ0 hc₀0) (by norm_num))
  have hc_c₁ : c ≤ c₁ := min_le_left _ _
  have hc_κ : c ≤ κ * c₀ / 8 := min_le_right _ _
  have hc_half : c ≤ 1 / 2 := hc_c₁.trans hc₁1
  have h1su0 : 0 ≤ 1 - c₀ * ν * su := by
    have h1 : c₀ * ν ≤ 1 := mul_le_mul hc₀1 hν1 hν0.le zero_le_one |>.trans_eq (one_mul 1)
    have h2 : c₀ * ν * su ≤ 1 := mul_le_mul h1 hsu1 hsu0 zero_le_one |>.trans_eq (one_mul 1)
    linarith only [h2]
  have h1su1 : 1 - c₀ * ν * su ≤ 1 := by
    have h1 : 0 ≤ c₀ * ν * su := mul_nonneg (mul_nonneg hc₀0.le hν0.le) hsu0
    linarith only [h1]
  have h1sv0 : 0 ≤ 1 - c₀ * ν * sv := by
    have h1 : c₀ * ν ≤ 1 := mul_le_mul hc₀1 hν1 hν0.le zero_le_one |>.trans_eq (one_mul 1)
    have h2 : c₀ * ν * sv ≤ 1 := mul_le_mul h1 hsv1 hsv0 zero_le_one |>.trans_eq (one_mul 1)
    linarith only [h2]
  have h1sv1 : 1 - c₀ * ν * sv ≤ 1 := by
    have h1 : 0 ≤ c₀ * ν * sv := mul_nonneg (mul_nonneg hc₀0.le hν0.le) hsv0
    linarith only [h1]
  have hLHS_nn : 0 ≤ pu * (1 - c₀ * ν * su) * Zu + pv * (1 - c₀ * ν * sv) * Zv :=
    add_nonneg (mul_nonneg (mul_nonneg hpu0 h1su0) hZu0)
      (mul_nonneg (mul_nonneg hpv0 h1sv0) hZv0)
  have hRHS_nn : 0 ≤ pu * Zu ^ (1 + ν) + pv * Zv ^ (1 + ν) :=
    add_nonneg (mul_nonneg hpu0 (Real.rpow_nonneg hZu0 _))
      (mul_nonneg hpv0 (Real.rpow_nonneg hZv0 _))
  by_cases himb : 2 * Zv < Zu
  · have hle_mean : pu * (1 - c₀ * ν * su) * Zu + pv * (1 - c₀ * ν * sv) * Zv ≤
        pu * Zu + pv * Zv := by
      have ha : pu * (1 - c₀ * ν * su) * Zu ≤ pu * 1 * Zu :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1su1 hpu0) hZu0
      have hb : pv * (1 - c₀ * ν * sv) * Zv ≤ pv * 1 * Zv :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1sv1 hpv0) hZv0
      linarith only [ha, hb]
    have hrpow1 : (pu * (1 - c₀ * ν * su) * Zu + pv * (1 - c₀ * ν * sv) * Zv) ^ (1 + ν) ≤
        (pu * Zu + pv * Zv) ^ (1 + ν) :=
      Real.rpow_le_rpow hLHS_nn hle_mean (by linarith only [hν0])
    have hrpow2 := hminPhi hpu0 hpv0 hp_sum hκ_min hZv0 himb.le hν0 hν1
    have hc_le : c * ν * dη ≤ c₁ * ν := by
      calc c * ν * dη ≤ c₁ * ν * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hc_c₁ hν0.le) hd1 hd0
            (mul_nonneg hc₁0.le hν0.le)
        _ = c₁ * ν := mul_one _
    have hexp : 1 - c₁ * ν ≤ Real.exp (-c * ν * dη) := by
      have hlin : 1 - c₁ * ν ≤ (-c * ν * dη) + 1 := by linarith only [hc_le]
      exact hlin.trans (Real.add_one_le_exp (-c * ν * dη))
    exact hrpow1.trans (hrpow2.trans (mul_le_mul_of_nonneg_right hexp hRHS_nn))
  · have hZu_le : Zu ≤ 2 * Zv := le_of_not_gt himb
    have hpu_ge : κ ≤ pu := hκ_min.trans (min_le_left _ _)
    have hpv_ge : κ ≤ pv := hκ_min.trans (min_le_right _ _)
    have hE_le_Zu : pu * Zu + pv * Zv ≤ Zu := by
      calc pu * Zu + pv * Zv ≤ pu * Zu + pv * Zu :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hZv_le hpv0)
        _ = (pu + pv) * Zu := by ring
        _ = Zu := by rw [hp_sum, one_mul]
    have hdrop : pu * (1 - c₀ * ν * su) * Zu + pv * (1 - c₀ * ν * sv) * Zv ≤
        (pu * Zu + pv * Zv) - (κ * c₀ / 8) * ν * dη * Zu := by
      rcases le_max_iff.mp hone with hdu | hdv
      · have hsub1 : pu * c₀ * ν * su * Zu ≥ κ * c₀ * ν * (dη / 4) * (Zu / 2) := by
          have ha : κ * c₀ * ν ≤ pu * c₀ * ν :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpu_ge hc₀0.le) hν0.le
          have hb : (dη / 4) * (Zu / 2) ≤ su * Zu :=
            mul_le_mul hdu (by linarith only [hZu0]) (by linarith only [hZu0]) hsu0
          have hc : (κ * c₀ * ν) * ((dη / 4) * (Zu / 2)) ≤ (pu * c₀ * ν) * (su * Zu) :=
            mul_le_mul ha hb (mul_nonneg (by linarith only [hd0]) (by linarith only [hZu0]))
              (mul_nonneg (mul_nonneg hpu0 hc₀0.le) hν0.le)
          linarith only [hc]
        have hsub2 : pv * (1 - c₀ * ν * sv) * Zv ≤ pv * Zv := by
          have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1sv1 hpv0) hZv0
          linarith only [h]
        have heq : pu * (1 - c₀ * ν * su) * Zu = pu * Zu - pu * c₀ * ν * su * Zu := by ring
        have heq2 : κ * c₀ * ν * (dη / 4) * (Zu / 2) = (κ * c₀ / 8) * ν * dη * Zu := by ring
        linarith only [hsub1, hsub2, heq, heq2]
      · have hsub1 : pv * c₀ * ν * sv * Zv ≥ κ * c₀ * ν * (dη / 4) * (Zu / 2) := by
          have ha : κ * c₀ * ν ≤ pv * c₀ * ν :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpv_ge hc₀0.le) hν0.le
          have hb : (dη / 4) * (Zu / 2) ≤ sv * Zv :=
            mul_le_mul hdv (by linarith only [hZu_le]) (by linarith only [hZu0]) hsv0
          have hc : (κ * c₀ * ν) * ((dη / 4) * (Zu / 2)) ≤ (pv * c₀ * ν) * (sv * Zv) :=
            mul_le_mul ha hb (mul_nonneg (by linarith only [hd0]) (by linarith only [hZu0]))
              (mul_nonneg (mul_nonneg hpv0 hc₀0.le) hν0.le)
          linarith only [hc]
        have hsub2 : pu * (1 - c₀ * ν * su) * Zu ≤ pu * Zu := by
          have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1su1 hpu0) hZu0
          linarith only [h]
        have heq : pv * (1 - c₀ * ν * sv) * Zv = pv * Zv - pv * c₀ * ν * sv * Zv := by ring
        have heq2 : κ * c₀ * ν * (dη / 4) * (Zu / 2) = (κ * c₀ / 8) * ν * dη * Zu := by ring
        linarith only [hsub1, hsub2, heq, heq2]
    have hc_mul_le : c * ν * dη * (pu * Zu + pv * Zv) ≤ (κ * c₀ / 8) * ν * dη * Zu := by
      have ha : c * ν * dη ≤ (κ * c₀ / 8) * ν * dη :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_κ hν0.le) hd0
      have hκc0 : 0 ≤ (κ * c₀ / 8) * ν * dη :=
        mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hκ0.le hc₀0.le) (by norm_num)) hν0.le) hd0
      exact mul_le_mul ha hE_le_Zu (add_nonneg (mul_nonneg hpu0 hZu0) (mul_nonneg hpv0 hZv0)) hκc0
    have hlin_bd : pu * (1 - c₀ * ν * su) * Zu + pv * (1 - c₀ * ν * sv) * Zv ≤
        (1 - c * ν * dη) * (pu * Zu + pv * Zv) := by
      have : (1 - c * ν * dη) * (pu * Zu + pv * Zv) =
          (pu * Zu + pv * Zv) - c * ν * dη * (pu * Zu + pv * Zv) := by ring
      linarith only [hdrop, hc_mul_le, this]
    have h1mc0 : 0 ≤ 1 - c * ν * dη := by
      have h1 : c * ν ≤ 1 / 2 := mul_le_mul hc_half hν1 hν0.le (by norm_num) |>.trans_eq (mul_one _)
      have h2 : c * ν * dη ≤ 1 / 2 := mul_le_mul h1 hd1 hd0 (by norm_num) |>.trans_eq (mul_one _)
      linarith only [h2]
    have h1mc1 : 1 - c * ν * dη ≤ 1 := by
      have h1 : 0 ≤ c * ν * dη := mul_nonneg (mul_nonneg hc0.le hν0.le) hd0
      linarith only [h1]
    have hE_nn : 0 ≤ pu * Zu + pv * Zv :=
      add_nonneg (mul_nonneg hpu0 hZu0) (mul_nonneg hpv0 hZv0)
    have hrpow_bd : (pu * (1 - c₀ * ν * su) * Zu + pv * (1 - c₀ * ν * sv) * Zv) ^ (1 + ν) ≤
        ((1 - c * ν * dη) * (pu * Zu + pv * Zv)) ^ (1 + ν) :=
      Real.rpow_le_rpow hLHS_nn hlin_bd (by linarith only [hν0])
    have hfac_bd : (1 - c * ν * dη) ^ (1 + ν) ≤ Real.exp (-c * ν * dη) := by
      have hpow1 : (1 - c * ν * dη) ^ (1 + ν) ≤ (1 - c * ν * dη) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge' h1mc0 h1mc1 (by linarith only [hν0])
          (by linarith only [hν0])
      rw [Real.rpow_one] at hpow1
      have hlin : 1 - c * ν * dη ≤ (-c * ν * dη) + 1 := by ring_nf; rfl
      exact hpow1.trans (hlin.trans (Real.add_one_le_exp (-c * ν * dη)))
    have hjensen := rpow_mean_two_le_avg hpu0 hpv0 hp_sum hZu0 hZv0 hν0
    calc
      (pu * (1 - c₀ * ν * su) * Zu + pv * (1 - c₀ * ν * sv) * Zv) ^ (1 + ν)
        ≤ ((1 - c * ν * dη) * (pu * Zu + pv * Zv)) ^ (1 + ν) := hrpow_bd
      _ = (1 - c * ν * dη) ^ (1 + ν) * (pu * Zu + pv * Zv) ^ (1 + ν) :=
          Real.mul_rpow h1mc0 hE_nn
      _ ≤ Real.exp (-c * ν * dη) * (pu * Zu ^ (1 + ν) + pv * Zv ^ (1 + ν)) :=
          mul_le_mul hfac_bd hjensen (Real.rpow_nonneg hE_nn _) (Real.exp_pos _).le

private lemma two_branch_avg_step {κ c₀ c₁ ν su sv dη pu pv Zu Zv : ℝ}
    (hκ0 : 0 < κ) (hc₀0 : 0 < c₀) (hc₀1 : c₀ ≤ 1) (hc₁0 : 0 < c₁) (hc₁1 : c₁ ≤ 1 / 2)
    (hminPhi : ∀ {p₁ pm₁ α₁ αm₁ ζ : ℝ}, 0 ≤ p₁ → 0 ≤ pm₁ → p₁ + pm₁ = 1 →
      κ ≤ min p₁ pm₁ → 0 ≤ αm₁ → 2 * αm₁ ≤ α₁ → 0 < ζ → ζ ≤ 1 →
        (p₁ * α₁ + pm₁ * αm₁) ^ (1 + ζ) ≤
          (1 - c₁ * ζ) * (p₁ * α₁ ^ (1 + ζ) + pm₁ * αm₁ ^ (1 + ζ)))
    (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    (hpu0 : 0 ≤ pu) (hpv0 : 0 ≤ pv) (hp_sum : pu + pv = 1) (hκ_min : κ ≤ min pu pv)
    (hZu0 : 0 ≤ Zu) (hZv0 : 0 ≤ Zv)
    (hsu0 : 0 ≤ su) (hsu1 : su ≤ 1) (hsv0 : 0 ≤ sv) (hsv1 : sv ≤ 1)
    (hd0 : 0 ≤ dη) (hd1 : dη ≤ 1) (hone : dη / 4 ≤ max su sv) :
    (pu * (1 - c₀ * ν * su) * Zu + pv * (1 - c₀ * ν * sv) * Zv) ^ (1 + ν) ≤
      Real.exp (-(min c₁ (κ * c₀ / 8)) * ν * dη) * (pu * Zu ^ (1 + ν) + pv * Zv ^ (1 + ν)) := by
  rcases le_total Zv Zu with hle | hle
  · exact two_branch_avg_step_wlog hκ0 hc₀0 hc₀1 hc₁0 hc₁1 hminPhi hν0 hν1
      hpu0 hpv0 hp_sum hκ_min hZu0 hZv0 hle hsu0 hsu1 hsv0 hsv1 hd0 hd1 hone
  · have hswap := two_branch_avg_step_wlog hκ0 hc₀0 hc₀1 hc₁0 hc₁1 hminPhi hν0 hν1
      hpv0 hpu0 (by linarith only [hp_sum]) (by rwa [min_comm]) hZv0 hZu0 hle
      hsv0 hsv1 hsu0 hsu1 hd0 hd1 (by rwa [max_comm])
    rw [add_comm (pu * (1 - c₀ * ν * su) * Zu), add_comm (pu * Zu ^ (1 + ν))]
    exact hswap

private lemma factor_nonneg {c₀ ν s : ℝ} (_hc₀0 : 0 ≤ c₀) (hc₀1 : c₀ ≤ 1)
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ 1 - c₀ * ν * s := by
  have h1 : c₀ * ν ≤ 1 := mul_le_mul hc₀1 hν1 hν0 zero_le_one |>.trans_eq (one_mul 1)
  have h2 : c₀ * ν * s ≤ 1 := mul_le_mul h1 hs1 hs0 zero_le_one |>.trans_eq (one_mul 1)
  linarith only [h2]

private lemma prod_castSucc_filter_eq {n : ℕ} (J : Finset (Fin (n + 1))) (a : ℤ)
    (z : Fin n → ℤ) (c₀ ν η : ℝ) (φ : Fin (n + 1) → (Fin (n + 1) → ℤ) → ℝ) :
    ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.castSucc ∈ J),
        (1 - c₀ * ν * Real.sin (φ i.castSucc (Fin.snoc z a) + (z i : ℝ) * η) ^ 2) =
      ∏ j ∈ J.erase (Fin.last n),
        (1 - c₀ * ν * Real.sin (φ j (Fin.snoc z a) +
          (((Fin.snoc z a : Fin (n + 1) → ℤ) j) : ℝ) * η) ^ 2) := by
  classical
  refine Finset.prod_bij (fun i _ ↦ i.castSucc) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi
    exact Finset.mem_erase.mpr ⟨Fin.castSucc_lt_last i |>.ne, hi.2⟩
  · intro i₁ _ i₂ _ h
    exact Fin.castSucc_inj.mp h
  · intro w hw
    rw [Finset.mem_erase] at hw
    cases w using Fin.lastCases with
    | last => exact absurd rfl hw.1
    | cast i =>
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.2⟩, rfl⟩
  · intro i _
    simp

/-- **Generalized average-direction Fourier decay lemma (Lemma 11, generalized form)**:
for every `κ > 0` and `0 < c₀ ≤ 1`, taking `c = min c₁ (κ * c₀ / 8) > 0` from `clm_minPhi_prob`,
for any `n : ℕ`, `0 < ν ≤ 1`, `η : ℝ`, non-degenerate two-cube endpoints `u, v : Fin n → ℤ`,
distribution `X` supported in `twoCube u v`, arbitrary coordinate subset `J : Finset (Fin n)`, and
suffix-measurable phase family `φ : Fin n → (Fin n → ℤ) → ℝ` (depending on `x` only via `x_{> j}`),
`(E_X[∏_{j ∈ J} (1 - c₀ ν sin^2(φ_j(X) + X_j η))]) ^ (1 + ν) ≤
  E_X[exp(-c ν ∑_{j ∈ J ∩ J'(X)} sin^2(d_j η))]`. -/
theorem lemma_techU2_gen {κ c₀ : ℝ} (hκ : 0 < κ) (hc₀0 : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (ν : ℝ), 0 < ν → ν ≤ 1 →
      ∀ (η : ℝ) (u v : Fin n → ℤ), (∀ j : Fin n, u j ≠ v j) →
      ∀ (X : PMF (Fin n → ℤ)), X.support ⊆ twoCube u v →
      ∀ (J : Finset (Fin n)) (φ : Fin n → (Fin n → ℤ) → ℝ),
        (∀ (j : Fin n) (x₁ x₂ : Fin n → ℤ),
          (∀ i : Fin n, j < i → x₁ i = x₂ i) → φ j x₁ = φ j x₂) →
        (∑ x ∈ twoCubeFinset u v, (X x).toReal *
            ∏ j ∈ J, (1 - c₀ * ν * Real.sin (φ j x + (x j : ℝ) * η) ^ 2)) ^ (1 + ν) ≤
          ∑ x ∈ twoCubeFinset u v, (X x).toReal *
            Real.exp (-c * ν * ∑ j ∈ J ∩ revGoodJ u v X κ x,
              Real.sin ((twoCubeDiff u v j : ℝ) * η) ^ 2) := by
  classical
  obtain ⟨c₁, hc₁0, hc₁1, hminPhi⟩ := clm_minPhi_prob hκ
  let c : ℝ := min c₁ (κ * c₀ / 8)
  have hc0 : 0 < c := lt_min hc₁0 (div_pos (mul_pos hκ hc₀0) (by norm_num))
  refine ⟨c, hc0, ?_⟩
  intro n
  induction n with
  | zero =>
    intro ν hν0 _ η u v _ X hX J φ _
    have hsum1 : ∑ x ∈ twoCubeFinset u v, (X x).toReal = 1 :=
      sum_twoCubeFinset_toReal_eq_one hX
    have hJ : J = ∅ := by ext j; exact j.elim0
    simp [hJ, hsum1]
  | succ n ih =>
    intro ν hν0 hν1 η u v huv X hX J φ hφ
    let u' := Fin.init u
    let v' := Fin.init v
    have huv' : ∀ i : Fin n, u' i ≠ v' i := fun i ↦ huv i.castSucc
    let J' : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.castSucc ∈ J
    let φ' : ℤ → Fin n → (Fin n → ℤ) → ℝ := fun a i z ↦ φ i.castSucc (Fin.snoc z a)
    have hφ' : ∀ (a : ℤ) (i : Fin n) (z₁ z₂ : Fin n → ℤ),
        (∀ k : Fin n, i < k → z₁ k = z₂ k) → φ' a i z₁ = φ' a i z₂ := by
      intro a i z₁ z₂ hz
      refine hφ i.castSucc _ _ fun k hk ↦ ?_
      cases k using Fin.lastCases with
      | last => simp
      | cast m =>
        have him : i < m := Fin.castSucc_lt_castSucc_iff.mp hk
        simpa [Fin.snoc_castSucc] using hz m him
    let φ₀ : ℝ := φ (Fin.last n) (fun _ ↦ 1)
    have hφ₀_const : ∀ w : Fin (n + 1) → ℤ, φ (Fin.last n) w = φ₀ := fun w ↦
      hφ (Fin.last n) w _ fun i hi ↦ absurd hi (not_lt_of_ge (Fin.le_last i))
    let p_fn : ℤ → ℝ := fun a ↦ suffixBranchMass u v X (Fin.last n) (fun _ ↦ 1) a
    let pu : ℝ := p_fn (u (Fin.last n))
    let pv : ℝ := p_fn (v (Fin.last n))
    have hpu0 : 0 ≤ pu := suffixBranchMass_nonneg u v X (Fin.last n) _ _
    have hpv0 : 0 ≤ pv := suffixBranchMass_nonneg u v X (Fin.last n) _ _
    have hsum_p : pu + pv = 1 := by
      change suffixMass u v X (Fin.last n) (fun _ ↦ 1) = 1
      rw [suffixMass_eq_sum (huv (Fin.last n))]
      have hfilt : (twoCubeFinset u v).filter (fun w ↦ ∀ i : Fin (n + 1), Fin.last n < i →
          w i = 1) = twoCubeFinset u v := by
        ext w
        rw [Finset.mem_filter]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun i hi ↦
          absurd hi (not_lt_of_ge (Fin.le_last i))⟩⟩
      rw [hfilt]
      exact sum_twoCubeFinset_toReal_eq_one hX
    have hγlast_const : ∀ w : Fin (n + 1) → ℤ,
        revCondMinProb u v X (Fin.last n) w = min pu pv := by
      intro w
      rw [revCondMinProb_eq_of_suffix u v X (x₂ := fun _ ↦ 1)
        (fun i hi ↦ absurd hi (not_lt_of_ge (Fin.le_last i)))]
      have h1 : suffixMass u v X (Fin.last n) (fun _ ↦ 1) = 1 := by
        rw [suffixMass_def]
        exact hsum_p
      rw [revCondMinProb_def, h1, div_one, div_one]
    let Z : ℤ → ℝ := fun a ↦
      if h : 0 < p_fn a then
        ∑ z ∈ twoCubeFinset u' v', (condInitPMF u v X a h z).toReal *
          ∏ i ∈ J', (1 - c₀ * ν * Real.sin (φ' a i z + (z i : ℝ) * η) ^ 2)
      else 0
    have hZ_nn : ∀ a : ℤ, 0 ≤ Z a := by
      intro a
      dsimp only [Z]
      split_ifs with ha
      · refine Finset.sum_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
        refine Finset.prod_nonneg fun i _ ↦ factor_nonneg hc₀0.le hc₀1 hν0.le hν1
          (sq_nonneg _) (Real.sin_sq_le_one _)
      · exact le_rfl
    have hbranch_eq : ∀ a : ℤ, a = u (Fin.last n) ∨ a = v (Fin.last n) →
        ∑ z ∈ twoCubeFinset u' v', (X (Fin.snoc z a)).toReal *
            ∏ i ∈ J', (1 - c₀ * ν * Real.sin (φ' a i z + (z i : ℝ) * η) ^ 2) =
          p_fn a * Z a := by
      intro a ha
      by_cases hpos : 0 < p_fn a
      · have hpne : p_fn a ≠ 0 := hpos.ne'
        dsimp only [Z]
        split_ifs
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        rw [condInitPMF_toReal X hpos hz]
        change (X (Fin.snoc z a)).toReal * _ =
          p_fn a * ((X (Fin.snoc z a)).toReal / p_fn a * _)
        rw [← mul_assoc, mul_div_cancel₀ _ hpne]
      · have hp0 : p_fn a = 0 := le_antisymm (le_of_not_gt hpos)
          (suffixBranchMass_nonneg u v X (Fin.last n) _ _)
        dsimp only [Z]
        split_ifs
        rw [hp0, zero_mul]
        have hs : ∑ z ∈ twoCubeFinset u' v', (X (Fin.snoc z a)).toReal = 0 :=
          (suffixBranchMass_last_eq_sum X ha).symm.trans hp0
        have hz0 : ∀ z ∈ twoCubeFinset u' v', (X (Fin.snoc z a)).toReal = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)).mp hs
        exact Finset.sum_eq_zero fun z hz ↦ by rw [hz0 z hz, zero_mul]
    have hbranch_ih : ∀ a : ℤ, a = u (Fin.last n) ∨ a = v (Fin.last n) →
        p_fn a * Z a ^ (1 + ν) ≤
          ∑ z ∈ twoCubeFinset u' v', (X (Fin.snoc z a)).toReal *
            Real.exp (-c * ν * ∑ j ∈ (J ∩ revGoodJ u v X κ (Fin.snoc z a)).erase (Fin.last n),
              Real.sin ((twoCubeDiff u v j : ℝ) * η) ^ 2) := by
      intro a ha
      rcases eq_or_lt_of_le (suffixBranchMass_nonneg u v X (Fin.last n) (fun _ ↦ 1) a) with
        hp0 | hpos
      · have hp0' : p_fn a = 0 := hp0.symm
        have hs : ∑ z ∈ twoCubeFinset u' v', (X (Fin.snoc z a)).toReal = 0 :=
          (suffixBranchMass_last_eq_sum X ha).symm.trans hp0'
        have hz0 : ∀ z ∈ twoCubeFinset u' v', (X (Fin.snoc z a)).toReal = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)).mp hs
        rw [hp0', zero_mul]
        exact Eq.le (Eq.symm (Finset.sum_eq_zero fun z hz ↦ by rw [hz0 z hz, zero_mul]))
      · let Xa := condInitPMF u v X a hpos
        have hZa : Z a = ∑ z ∈ twoCubeFinset u' v', (Xa z).toReal *
            ∏ i ∈ J', (1 - c₀ * ν * Real.sin (φ' a i z + (z i : ℝ) * η) ^ 2) := by
          dsimp only [Z, Xa, p_fn]
          split_ifs with hneg
          · rfl
          · exact absurd hpos hneg
        have ih_a := ih ν hν0 hν1 η u' v' huv' Xa (condInitPMF_support_subset X hpos) J'
          (φ' a) (hφ' a)
        rw [← hZa] at ih_a
        have hmul := mul_le_mul_of_nonneg_left ih_a hpos.le
        refine hmul.trans_eq ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        have hsum_eq :
            ∑ i ∈ J' ∩ revGoodJ u' v' Xa κ z, Real.sin ((twoCubeDiff u' v' i : ℝ) * η) ^ 2 =
              ∑ j ∈ (J ∩ revGoodJ u v X κ (Fin.snoc z a)).erase (Fin.last n),
                Real.sin ((twoCubeDiff u v j : ℝ) * η) ^ 2 := by
          refine Finset.sum_bij (fun i _ ↦ i.castSucc) ?_ ?_ ?_ ?_
          · intro i hi
            rw [Finset.mem_inter, mem_revGoodJ_iff] at hi
            rw [Finset.mem_erase, Finset.mem_inter, mem_revGoodJ_iff]
            refine ⟨(Fin.castSucc_lt_last i).ne, (Finset.mem_filter.mp hi.1).2, ?_⟩
            dsimp only [u', v', Xa] at hi
            rw [← revCondMinProb_condInitPMF X ha hpos i z]
            exact hi.2
          · intro i₁ _ i₂ _ h
            exact Fin.castSucc_inj.mp h
          · intro w hw
            rw [Finset.mem_erase, Finset.mem_inter, mem_revGoodJ_iff] at hw
            cases w using Fin.lastCases with
            | last => exact absurd rfl hw.1
            | cast i =>
              refine ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.2.1⟩,
                mem_revGoodJ_iff.mpr ?_⟩, rfl⟩
              dsimp only [u', v', Xa]
              rw [revCondMinProb_condInitPMF X ha hpos i z]
              exact hw.2.2
          · intro i _
            simp [twoCubeDiff_apply, u', v', Fin.init]
        rw [condInitPMF_toReal X hpos hz, hsum_eq, ← mul_assoc]
        change p_fn a * ((X (Fin.snoc z a)).toReal / p_fn a) * _ = _
        rw [mul_div_cancel₀ _ hpos.ne']
    let Zu := Z (u (Fin.last n))
    let Zv := Z (v (Fin.last n))
    have hZu0 : 0 ≤ Zu := hZ_nn (u (Fin.last n))
    have hZv0 : 0 ≤ Zv := hZ_nn (v (Fin.last n))
    have h1u := hbranch_ih (u (Fin.last n)) (Or.inl rfl)
    have h1v := hbranch_ih (v (Fin.last n)) (Or.inr rfl)
    by_cases hlast : Fin.last n ∈ J
    · have hLHS_eq :
          ∑ x ∈ twoCubeFinset u v, (X x).toReal *
              ∏ j ∈ J, (1 - c₀ * ν * Real.sin (φ j x + (x j : ℝ) * η) ^ 2) =
            pu * (1 - c₀ * ν * Real.sin (φ₀ + (u (Fin.last n) : ℝ) * η) ^ 2) * Zu +
              pv * (1 - c₀ * ν * Real.sin (φ₀ + (v (Fin.last n) : ℝ) * η) ^ 2) * Zv := by
        rw [sum_twoCubeFinset_snoc (huv (Fin.last n))]
        have hpart : ∀ a : ℤ, ∀ z : Fin n → ℤ,
            ∏ j ∈ J, (1 - c₀ * ν * Real.sin (φ j (Fin.snoc z a) +
                (((Fin.snoc z a : Fin (n + 1) → ℤ) j) : ℝ) * η) ^ 2) =
              (1 - c₀ * ν * Real.sin (φ₀ + (a : ℝ) * η) ^ 2) *
                ∏ i ∈ J', (1 - c₀ * ν * Real.sin (φ' a i z + (z i : ℝ) * η) ^ 2) := by
          intro a z
          rw [← Finset.mul_prod_erase J _ hlast, hφ₀_const (Fin.snoc z a), Fin.snoc_last,
            ← prod_castSucc_filter_eq J a z c₀ ν η φ]
        have hu_sum : ∑ z ∈ twoCubeFinset u' v', (X (Fin.snoc z (u (Fin.last n)))).toReal *
              ∏ j ∈ J, (1 - c₀ * ν * Real.sin (φ j (Fin.snoc z (u (Fin.last n))) +
                (((Fin.snoc z (u (Fin.last n)) : Fin (n + 1) → ℤ) j) : ℝ) * η) ^ 2) =
            pu * (1 - c₀ * ν * Real.sin (φ₀ + (u (Fin.last n) : ℝ) * η) ^ 2) * Zu := by
          have h1 : ∑ z ∈ twoCubeFinset u' v', (X (Fin.snoc z (u (Fin.last n)))).toReal *
                ∏ j ∈ J, (1 - c₀ * ν * Real.sin (φ j (Fin.snoc z (u (Fin.last n))) +
                  (((Fin.snoc z (u (Fin.last n)) : Fin (n + 1) → ℤ) j) : ℝ) * η) ^ 2) =
              (1 - c₀ * ν * Real.sin (φ₀ + (u (Fin.last n) : ℝ) * η) ^ 2) *
                ∑ z ∈ twoCubeFinset u' v', (X (Fin.snoc z (u (Fin.last n)))).toReal *
                  ∏ i ∈ J', (1 - c₀ * ν * Real.sin (φ' (u (Fin.last n)) i z +
                    (z i : ℝ) * η) ^ 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [hpart (u (Fin.last n)) z]
            ring
          rw [h1, hbranch_eq (u (Fin.last n)) (Or.inl rfl)]
          dsimp only [pu, Zu]
          ring
        have hv_sum : ∑ z ∈ twoCubeFinset u' v', (X (Fin.snoc z (v (Fin.last n)))).toReal *
              ∏ j ∈ J, (1 - c₀ * ν * Real.sin (φ j (Fin.snoc z (v (Fin.last n))) +
                (((Fin.snoc z (v (Fin.last n)) : Fin (n + 1) → ℤ) j) : ℝ) * η) ^ 2) =
            pv * (1 - c₀ * ν * Real.sin (φ₀ + (v (Fin.last n) : ℝ) * η) ^ 2) * Zv := by
          have h1 : ∑ z ∈ twoCubeFinset u' v', (X (Fin.snoc z (v (Fin.last n)))).toReal *
                ∏ j ∈ J, (1 - c₀ * ν * Real.sin (φ j (Fin.snoc z (v (Fin.last n))) +
                  (((Fin.snoc z (v (Fin.last n)) : Fin (n + 1) → ℤ) j) : ℝ) * η) ^ 2) =
              (1 - c₀ * ν * Real.sin (φ₀ + (v (Fin.last n) : ℝ) * η) ^ 2) *
                ∑ z ∈ twoCubeFinset u' v', (X (Fin.snoc z (v (Fin.last n)))).toReal *
                  ∏ i ∈ J', (1 - c₀ * ν * Real.sin (φ' (v (Fin.last n)) i z +
                    (z i : ℝ) * η) ^ 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [hpart (v (Fin.last n)) z]
            ring
          rw [h1, hbranch_eq (v (Fin.last n)) (Or.inr rfl)]
          dsimp only [pv, Zv]
          ring
        rw [hu_sum, hv_sum]
      by_cases hκ_min : κ ≤ min pu pv
      · have hgood_last : ∀ w : Fin (n + 1) → ℤ,
            Fin.last n ∈ J ∩ revGoodJ u v X κ w := fun w ↦
          Finset.mem_inter.mpr ⟨hlast, mem_revGoodJ_iff.mpr (by rwa [hγlast_const w])⟩
        let dη : ℝ := Real.sin ((twoCubeDiff u v (Fin.last n) : ℝ) * η) ^ 2
        have hd0 : 0 ≤ dη := sq_nonneg _
        have hd1 : dη ≤ 1 := Real.sin_sq_le_one _
        have hone : dη / 4 ≤ max (Real.sin (φ₀ + (u (Fin.last n) : ℝ) * η) ^ 2)
            (Real.sin (φ₀ + (v (Fin.last n) : ℝ) * η) ^ 2) := by
          have h := one_good_choice_sq φ₀ η (u (Fin.last n)) (v (Fin.last n))
          have hd_eq : η * ((u (Fin.last n) : ℝ) - (v (Fin.last n) : ℝ)) =
              (twoCubeDiff u v (Fin.last n) : ℝ) * η := by
            rw [twoCubeDiff_apply]
            push_cast
            ring
          have hu_eq : φ₀ + η * (u (Fin.last n) : ℝ) = φ₀ + (u (Fin.last n) : ℝ) * η := by ring
          have hv_eq : φ₀ + η * (v (Fin.last n) : ℝ) = φ₀ + (v (Fin.last n) : ℝ) * η := by ring
          rwa [hd_eq, hu_eq, hv_eq] at h
        have hstep := two_branch_avg_step hκ hc₀0 hc₀1 hc₁0 hc₁1 hminPhi hν0 hν1
          hpu0 hpv0 hsum_p hκ_min hZu0 hZv0 (sq_nonneg _) (Real.sin_sq_le_one _)
          (sq_nonneg _) (Real.sin_sq_le_one _) hd0 hd1 hone
        have hexp_branch : ∀ a : ℤ,
            Real.exp (-c * ν * dη) *
              ∑ z ∈ twoCubeFinset u' v', (X (Fin.snoc z a)).toReal *
                Real.exp (-c * ν * ∑ j ∈ (J ∩ revGoodJ u v X κ (Fin.snoc z a)).erase
                  (Fin.last n), Real.sin ((twoCubeDiff u v j : ℝ) * η) ^ 2) =
              ∑ z ∈ twoCubeFinset u' v', (X (Fin.snoc z a)).toReal *
                Real.exp (-c * ν * ∑ j ∈ J ∩ revGoodJ u v X κ (Fin.snoc z a),
                  Real.sin ((twoCubeDiff u v j : ℝ) * η) ^ 2) := by
          intro a
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          have hsum_ins := Finset.add_sum_erase (J ∩ revGoodJ u v X κ (Fin.snoc z a))
            (fun j ↦ Real.sin ((twoCubeDiff u v j : ℝ) * η) ^ 2)
            (hgood_last (Fin.snoc z a))
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          dsimp only [dη]
          rw [← mul_add, hsum_ins]
        rw [hLHS_eq]
        refine hstep.trans ?_
        rw [mul_add]
        have hcomb : Real.exp (-c * ν * dη) * (pu * Zu ^ (1 + ν)) +
            Real.exp (-c * ν * dη) * (pv * Zv ^ (1 + ν)) ≤
            Real.exp (-c * ν * dη) * (∑ z ∈ twoCubeFinset u' v',
              (X (Fin.snoc z (u (Fin.last n)))).toReal *
                Real.exp (-c * ν * ∑ j ∈ (J ∩ revGoodJ u v X κ
                  (Fin.snoc z (u (Fin.last n)))).erase (Fin.last n),
                  Real.sin ((twoCubeDiff u v j : ℝ) * η) ^ 2)) +
            Real.exp (-c * ν * dη) * (∑ z ∈ twoCubeFinset u' v',
              (X (Fin.snoc z (v (Fin.last n)))).toReal *
                Real.exp (-c * ν * ∑ j ∈ (J ∩ revGoodJ u v X κ
                  (Fin.snoc z (v (Fin.last n)))).erase (Fin.last n),
                  Real.sin ((twoCubeDiff u v j : ℝ) * η) ^ 2)) :=
          add_le_add (mul_le_mul_of_nonneg_left h1u (Real.exp_pos _).le)
            (mul_le_mul_of_nonneg_left h1v (Real.exp_pos _).le)
        refine hcomb.trans_eq ?_
        rw [hexp_branch, hexp_branch]
        exact (sum_twoCubeFinset_snoc (huv (Fin.last n)) fun x ↦ (X x).toReal *
          Real.exp (-c * ν * ∑ j ∈ J ∩ revGoodJ u v X κ x,
            Real.sin ((twoCubeDiff u v j : ℝ) * η) ^ 2)).symm
      · have hnot_last : ∀ w : Fin (n + 1) → ℤ,
            Fin.last n ∉ J ∩ revGoodJ u v X κ w := fun w hw ↦ by
          rw [Finset.mem_inter, mem_revGoodJ_iff, hγlast_const w] at hw
          exact hκ_min hw.2
        have h1su0 := factor_nonneg hc₀0.le hc₀1 hν0.le hν1 (sq_nonneg _)
          (Real.sin_sq_le_one (φ₀ + (u (Fin.last n) : ℝ) * η))
        have h1sv0 := factor_nonneg hc₀0.le hc₀1 hν0.le hν1 (sq_nonneg _)
          (Real.sin_sq_le_one (φ₀ + (v (Fin.last n) : ℝ) * η))
        have h1su1 : 1 - c₀ * ν * Real.sin (φ₀ + (u (Fin.last n) : ℝ) * η) ^ 2 ≤ 1 := by
          have : 0 ≤ c₀ * ν * Real.sin (φ₀ + (u (Fin.last n) : ℝ) * η) ^ 2 := by positivity
          linarith only [this]
        have h1sv1 : 1 - c₀ * ν * Real.sin (φ₀ + (v (Fin.last n) : ℝ) * η) ^ 2 ≤ 1 := by
          have : 0 ≤ c₀ * ν * Real.sin (φ₀ + (v (Fin.last n) : ℝ) * η) ^ 2 := by positivity
          linarith only [this]
        have hLHS_nn : 0 ≤ pu * (1 - c₀ * ν * Real.sin (φ₀ + (u (Fin.last n) : ℝ) * η) ^ 2) *
            Zu + pv * (1 - c₀ * ν * Real.sin (φ₀ + (v (Fin.last n) : ℝ) * η) ^ 2) * Zv :=
          add_nonneg (mul_nonneg (mul_nonneg hpu0 h1su0) hZu0)
            (mul_nonneg (mul_nonneg hpv0 h1sv0) hZv0)
        have hle_mean : pu * (1 - c₀ * ν * Real.sin (φ₀ + (u (Fin.last n) : ℝ) * η) ^ 2) * Zu +
            pv * (1 - c₀ * ν * Real.sin (φ₀ + (v (Fin.last n) : ℝ) * η) ^ 2) * Zv ≤
            pu * Zu + pv * Zv := by
          have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1su1 hpu0) hZu0
          have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1sv1 hpv0) hZv0
          linarith only [ha, hb]
        have hrpow := Real.rpow_le_rpow hLHS_nn hle_mean (by linarith only [hν0] : (0 : ℝ) ≤ 1 + ν)
        have hjensen := rpow_mean_two_le_avg hpu0 hpv0 hsum_p hZu0 hZv0 hν0
        have herase_eq : ∀ w : Fin (n + 1) → ℤ,
            (J ∩ revGoodJ u v X κ w).erase (Fin.last n) = J ∩ revGoodJ u v X κ w :=
          fun w ↦ Finset.erase_eq_of_notMem (hnot_last w)
        rw [hLHS_eq]
        refine (hrpow.trans hjensen).trans ?_
        have hsum_ih := add_le_add h1u h1v
        simp_rw [herase_eq] at hsum_ih
        exact hsum_ih.trans_eq (sum_twoCubeFinset_snoc (huv (Fin.last n)) fun x ↦ (X x).toReal *
          Real.exp (-c * ν * ∑ j ∈ J ∩ revGoodJ u v X κ x,
            Real.sin ((twoCubeDiff u v j : ℝ) * η) ^ 2)).symm
    · have hnot_last : ∀ w : Fin (n + 1) → ℤ, Fin.last n ∉ J ∩ revGoodJ u v X κ w :=
        fun w hw ↦ hlast (Finset.mem_inter.mp hw).1
      have hLHS_eq :
          ∑ x ∈ twoCubeFinset u v, (X x).toReal *
              ∏ j ∈ J, (1 - c₀ * ν * Real.sin (φ j x + (x j : ℝ) * η) ^ 2) =
            pu * Zu + pv * Zv := by
        rw [sum_twoCubeFinset_snoc (huv (Fin.last n))]
        have hpart : ∀ a : ℤ, ∀ z : Fin n → ℤ,
            ∏ j ∈ J, (1 - c₀ * ν * Real.sin (φ j (Fin.snoc z a) +
                (((Fin.snoc z a : Fin (n + 1) → ℤ) j) : ℝ) * η) ^ 2) =
              ∏ i ∈ J', (1 - c₀ * ν * Real.sin (φ' a i z + (z i : ℝ) * η) ^ 2) := by
          intro a z
          have h1 := prod_castSucc_filter_eq J a z c₀ ν η φ
          rw [Finset.erase_eq_of_notMem hlast] at h1
          exact h1.symm
        have hu_sum : ∑ z ∈ twoCubeFinset u' v', (X (Fin.snoc z (u (Fin.last n)))).toReal *
              ∏ j ∈ J, (1 - c₀ * ν * Real.sin (φ j (Fin.snoc z (u (Fin.last n))) +
                (((Fin.snoc z (u (Fin.last n)) : Fin (n + 1) → ℤ) j) : ℝ) * η) ^ 2) =
            pu * Zu := by
          have h1 : ∑ z ∈ twoCubeFinset u' v', (X (Fin.snoc z (u (Fin.last n)))).toReal *
                ∏ j ∈ J, (1 - c₀ * ν * Real.sin (φ j (Fin.snoc z (u (Fin.last n))) +
                  (((Fin.snoc z (u (Fin.last n)) : Fin (n + 1) → ℤ) j) : ℝ) * η) ^ 2) =
              ∑ z ∈ twoCubeFinset u' v', (X (Fin.snoc z (u (Fin.last n)))).toReal *
                ∏ i ∈ J', (1 - c₀ * ν * Real.sin (φ' (u (Fin.last n)) i z +
                  (z i : ℝ) * η) ^ 2) := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [hpart (u (Fin.last n)) z]
          rw [h1, hbranch_eq (u (Fin.last n)) (Or.inl rfl)]
        have hv_sum : ∑ z ∈ twoCubeFinset u' v', (X (Fin.snoc z (v (Fin.last n)))).toReal *
              ∏ j ∈ J, (1 - c₀ * ν * Real.sin (φ j (Fin.snoc z (v (Fin.last n))) +
                (((Fin.snoc z (v (Fin.last n)) : Fin (n + 1) → ℤ) j) : ℝ) * η) ^ 2) =
            pv * Zv := by
          have h1 : ∑ z ∈ twoCubeFinset u' v', (X (Fin.snoc z (v (Fin.last n)))).toReal *
                ∏ j ∈ J, (1 - c₀ * ν * Real.sin (φ j (Fin.snoc z (v (Fin.last n))) +
                  (((Fin.snoc z (v (Fin.last n)) : Fin (n + 1) → ℤ) j) : ℝ) * η) ^ 2) =
              ∑ z ∈ twoCubeFinset u' v', (X (Fin.snoc z (v (Fin.last n)))).toReal *
                ∏ i ∈ J', (1 - c₀ * ν * Real.sin (φ' (v (Fin.last n)) i z +
                  (z i : ℝ) * η) ^ 2) := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [hpart (v (Fin.last n)) z]
          rw [h1, hbranch_eq (v (Fin.last n)) (Or.inr rfl)]
        rw [hu_sum, hv_sum]
      have hjensen := rpow_mean_two_le_avg hpu0 hpv0 hsum_p hZu0 hZv0 hν0
      have herase_eq : ∀ w : Fin (n + 1) → ℤ,
          (J ∩ revGoodJ u v X κ w).erase (Fin.last n) = J ∩ revGoodJ u v X κ w :=
        fun w ↦ Finset.erase_eq_of_notMem (hnot_last w)
      rw [hLHS_eq]
      refine hjensen.trans ?_
      have hsum_ih := add_le_add h1u h1v
      simp_rw [herase_eq] at hsum_ih
      exact hsum_ih.trans_eq (sum_twoCubeFinset_snoc (huv (Fin.last n)) fun x ↦ (X x).toReal *
        Real.exp (-c * ν * ∑ j ∈ J ∩ revGoodJ u v X κ x,
          Real.sin ((twoCubeDiff u v j : ℝ) * η) ^ 2)).symm

/-- **Average-direction two-cube Fourier decay lemma (Lemma 11)**:
for every `κ > 0` and `0 < c₀ ≤ 1`, there exists `c > 0` such that for any `0 < ν ≤ 1`,
`η : ℝ`, `Y : PMF (Fin n → ℤ)`, `y : Fin n → ℤ`, non-degenerate two-cube endpoints
`u, v : Fin n → ℤ` with differences `d_j = u_j - v_j`, and `X : PMF (Fin n → ℤ)` supported in
`twoCube u v`:
`(E_X[∏_{j ∈ goodJ Y κ y} (1 - c₀ ν sin^2(φ_j(X, y) + X_j η))]) ^ (1 + ν) ≤
  E_X[exp(-c ν ∑_{j ∈ G(X, y)} sin^2(d_j η))]`. -/
theorem lemma_techU2 {κ c₀ : ℝ} (hκ : 0 < κ) (hc₀0 : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (ν : ℝ), 0 < ν → ν ≤ 1 →
      ∀ (η : ℝ) (Y : PMF (Fin n → ℤ)) (y : Fin n → ℤ)
        (u v : Fin n → ℤ), (∀ j : Fin n, u j ≠ v j) →
      ∀ (X : PMF (Fin n → ℤ)), X.support ⊆ twoCube u v →
        (∑ x ∈ twoCubeFinset u v, (X x).toReal *
            ∏ j ∈ goodJ Y κ y,
              (1 - c₀ * ν * Real.sin (condPhase Y η (fun i ↦ (x i : ℝ)) j y +
                (x j : ℝ) * η) ^ 2)) ^ (1 + ν) ≤
          ∑ x ∈ twoCubeFinset u v, (X x).toReal *
            Real.exp (-c * ν * ∑ j ∈ twoCubeGoodG u v X Y κ x y,
              Real.sin ((twoCubeDiff u v j : ℝ) * η) ^ 2) := by
  obtain ⟨c, hc0, hgen⟩ := lemma_techU2_gen hκ hc₀0 hc₀1
  refine ⟨c, hc0, fun n ν hν0 hν1 η Y y u v huv X hX ↦ ?_⟩
  have h := hgen n ν hν0 hν1 η u v huv X hX (goodJ Y κ y)
    (fun j x ↦ condPhase Y η (fun i ↦ (x i : ℝ)) j y)
    (fun j x₁ x₂ hx ↦ condPhase_eq_of_prefix_suffix Y η
      (fun i hi ↦ congrArg (Int.cast : ℤ → ℝ) (hx i hi)) (fun _ _ ↦ rfl))
  refine h.trans_eq ?_
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [twoCubeGoodG_def, Finset.inter_comm]

end AverageDirectionTwoCubeBound

end Papers.arxiv_1811_06510
