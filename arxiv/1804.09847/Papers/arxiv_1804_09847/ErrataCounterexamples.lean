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

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_1804_09847.ModelDistribution
public import Papers.arxiv_1804_09847.PrelimAndGRH

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counterexamples over `ZMod 5`

This module formalizes counterexamples on the canonical finite field carrier `ZMod 5`
(`|ZMod 5| = 5 ≡ 1 (mod 4)`) illustrating two discrepancies in the source statements
(Lumley, `arXiv:1804.09847`), paired with their sharp repairs proved in
`ModelDistribution.lean` and `PrelimAndGRH.lean`:

1. **Unadjusted `e^τ` shift bound (`Theorem 1.3`, `Eq. (1.11)`)**:
   `counterexample_PhiX_shift_exp_tau` and `counterexample_PsiX_shift_exp_tau` show that for
   `Fq = ZMod 5` (where `q = 5 > e`), the claimed shift bound
   `|Φ_X(e^{-λ} τ) - Φ_X(τ)| ≤ C (λ e^τ) Φ_X(τ)` for `0 < λ < e^{-τ}` (and its `Ψ_X`
   counterpart) fails; the sharp repair replaces `e^τ` by `q^τ` (`PhiX_shift_repaired`,
   `PsiX_shift_repaired`).
2. **Unquantified uniform square orthogonality error (`Lemma 2.4(1)`)**:
   `counterexample_orthogonality_isSquare_uniform` shows that the error bound
   `O(√|H_n|)` cannot hold uniformly over all monic squares `f ∈ (ZMod 5)[X]` without an
   explicit `f`-dependent factor (such as `∏_{P | f} (1 - |P|^{-1/2})⁻¹` in
   `orthogonality_isSquare`).

All proofs rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_1804_09847

open Polynomial
open scoped BigOperators

section Counterexamples

local instance instFactPrimeFiveErrata : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Non-vacuity of the canonical finite field carrier `ZMod 5`: it satisfies
`|ZMod 5| = 5` and `|ZMod 5| % 4 = 1`. -/
theorem card_zmod_five_mod_four :
    Nat.card (ZMod 5) = 5 ∧ Nat.card (ZMod 5) % 4 = 1 := by
  have h : Nat.card (ZMod 5) = 5 := Nat.card_zmod 5
  exact ⟨h, by omega⟩

/-! ### 1. Counterexamples to the Unadjusted `e^τ` Shift Bound -/

private lemma mul_sqrt_logQ_div_le_half_errata {Fq : Type*} [Field Fq] [Finite Fq]
    {C κ : ℝ} (hC : 0 < C)
    (hκ : max 4 ((8 * C ^ 2 / Real.log (Nat.card Fq : ℝ)) ^ 2) ≤ κ) :
    C * Real.sqrt (logQ Fq κ / κ) ≤ 1 / 2 := by
  have hq2 : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := two_le_card_fq_real (Fq := Fq)
  have hlogq : 0 < Real.log (Nat.card Fq : ℝ) := Real.log_pos (by linarith)
  have hκ4 : 4 ≤ κ := (le_max_left 4 _).trans hκ
  have hκ0 : 0 < κ := by linarith
  have hlog_le : Real.log κ ≤ 2 * Real.sqrt κ := by
    have h1 : Real.log (Real.sqrt κ) ≤ Real.sqrt κ - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hκ0)
    have h2 : Real.log κ = 2 * Real.log (Real.sqrt κ) := by
      rw [Real.log_sqrt hκ0.le]; ring
    linarith
  have hlogQ_div : logQ Fq κ / κ ≤ 2 / (Real.log (Nat.card Fq : ℝ) * Real.sqrt κ) := by
    rw [logQ_def, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc Real.log κ * (Real.log (Nat.card Fq : ℝ) * Real.sqrt κ)
        ≤ (2 * Real.sqrt κ) * (Real.log (Nat.card Fq : ℝ) * Real.sqrt κ) :=
          mul_le_mul_of_nonneg_right hlog_le (by positivity)
      _ = 2 * (Real.log (Nat.card Fq : ℝ) * κ) := by
          nlinarith [Real.mul_self_sqrt hκ0.le]
  have hκ_sq : 8 * C ^ 2 / Real.log (Nat.card Fq : ℝ) ≤ Real.sqrt κ :=
    Real.le_sqrt_of_sq_le ((le_max_right 4 _).trans hκ)
  have hsq_le : C ^ 2 * (logQ Fq κ / κ) ≤ (1 / 2 : ℝ) ^ 2 := by
    calc C ^ 2 * (logQ Fq κ / κ)
        ≤ C ^ 2 * (2 / (Real.log (Nat.card Fq : ℝ) * Real.sqrt κ)) :=
          mul_le_mul_of_nonneg_left hlogQ_div (by positivity)
      _ ≤ C ^ 2 * (2 / (Real.log (Nat.card Fq : ℝ) *
            (8 * C ^ 2 / Real.log (Nat.card Fq : ℝ)))) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_left hκ_sq hlogq.le)) (by positivity)
      _ = (1 / 2 : ℝ) ^ 2 := by field_simp [hC.ne', hlogq.ne']; norm_num
  have hnn : 0 ≤ logQ Fq κ / κ := by
    rw [logQ_def]
    exact div_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hlogq.le) hκ0.le
  nlinarith [Real.sq_sqrt hnn, Real.sqrt_nonneg (logQ Fq κ / κ)]

private lemma convex_conj_shift_lower_bound {L L1 kfun : ℝ → ℝ}
    (hL_deriv : ∀ r : ℝ, HasDerivAt L (L1 r) r) (hL1_mono : StrictMono L1)
    (hk_eq : ∀ τ : ℝ, L1 (kfun τ) = Real.log τ + Real.eulerMascheroniConstant)
    (hk_mono : StrictMonoOn kfun (Set.Ioi 0)) {τ lam : ℝ} (hτ : 0 < τ) (hlam : 0 < lam) :
    lam * kfun (Real.exp (-lam) * τ) ≤
      (L (kfun (Real.exp (-lam) * τ)) -
          kfun (Real.exp (-lam) * τ) *
            (Real.log (Real.exp (-lam) * τ) + Real.eulerMascheroniConstant)) -
        (L (kfun τ) - kfun τ * (Real.log τ + Real.eulerMascheroniConstant)) := by
  set τ' := Real.exp (-lam) * τ
  have hτ'_pos : 0 < τ' := mul_pos (Real.exp_pos _) hτ
  have hτ'_lt : τ' < τ := by
    have hexp : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith
  set κ₁ := kfun τ'
  set κ₀ := kfun τ
  have hκ_lt : κ₁ < κ₀ := hk_mono hτ'_pos hτ hτ'_lt
  have hL_cont : ContinuousOn L (Set.Icc κ₁ κ₀) :=
    (continuous_iff_continuousAt.mpr fun r => (hL_deriv r).continuousAt).continuousOn
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope L L1 hκ_lt hL_cont
    (fun r _ => hL_deriv r)
  have hL_diff : L κ₀ - L κ₁ = L1 ξ * (κ₀ - κ₁) := by
    rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hκ_lt).ne']
  have hL1_le : L1 ξ ≤ Real.log τ + Real.eulerMascheroniConstant := by
    rw [← hk_eq τ]
    exact (hL1_mono hξ.2).le
  have hconv : L κ₀ - L κ₁ ≤ (Real.log τ + Real.eulerMascheroniConstant) * (κ₀ - κ₁) := by
    rw [hL_diff]
    exact mul_le_mul_of_nonneg_right hL1_le (sub_nonneg.mpr hκ_lt.le)
  have hlogτ' : Real.log τ' = Real.log τ - lam := by
    rw [show τ' = Real.exp (-lam) * τ from rfl,
      Real.log_mul (Real.exp_pos _).ne' hτ.ne', Real.log_exp]
    ring
  rw [hlogτ']
  linarith

private lemma prefactor_ratio_lower_bound {a₁ a₂ R κ₁ κ₀ L2_1 L2_0 : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hR : 0 < R) (hκ₁_4 : 4 ≤ κ₁) (hκ₁_R : R ≤ κ₁)
    (hκ_le : κ₁ ≤ κ₀) (hκ₀_R : κ₀ ≤ R * κ₁) (hL2_1_pos : 0 < L2_1) (hL2_0_pos : 0 < L2_0)
    (hL2_1 : L2_1 ≤ a₂ / (κ₁ * Real.log κ₁)) (hL2_0 : a₁ / (κ₀ * Real.log κ₀) ≤ L2_0) :
    Real.sqrt (a₁ / (2 * a₂)) * (κ₁ * Real.sqrt (2 * Real.pi * L2_1)) ≤
      κ₀ * Real.sqrt (2 * Real.pi * L2_0) := by
  have hκ₁_pos : 0 < κ₁ := by linarith
  have hκ₀_pos : 0 < κ₀ := by linarith
  have hlogκ₁ : 0 < Real.log κ₁ := Real.log_pos (by linarith)
  have hlogκ₀ : 0 < Real.log κ₀ := Real.log_pos (by linarith)
  have hlog_le : Real.log κ₀ ≤ 2 * Real.log κ₁ := by
    have h1 : Real.log κ₀ ≤ Real.log (R * κ₁) := Real.log_le_log hκ₀_pos hκ₀_R
    rw [Real.log_mul hR.ne' hκ₁_pos.ne'] at h1
    linarith [Real.log_le_log hR hκ₁_R]
  have hsq : (Real.sqrt (a₁ / (2 * a₂)) * (κ₁ * Real.sqrt (2 * Real.pi * L2_1))) ^ 2 ≤
      (κ₀ * Real.sqrt (2 * Real.pi * L2_0)) ^ 2 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ a₁ / (2 * a₂)),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi * L2_1),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi * L2_0)]
    have h1 : a₁ / (2 * a₂) * (κ₁ ^ 2 * (2 * Real.pi * L2_1)) ≤
        Real.pi * a₁ * (κ₁ / Real.log κ₁) := by
      calc a₁ / (2 * a₂) * (κ₁ ^ 2 * (2 * Real.pi * L2_1))
          ≤ a₁ / (2 * a₂) * (κ₁ ^ 2 * (2 * Real.pi * (a₂ / (κ₁ * Real.log κ₁)))) := by gcongr
        _ = Real.pi * a₁ * (κ₁ / Real.log κ₁) := by
            field_simp [ha₂.ne', hκ₁_pos.ne', hlogκ₁.ne']
    have h2 : 2 * Real.pi * a₁ * (κ₀ / Real.log κ₀) ≤
        κ₀ ^ 2 * (2 * Real.pi * L2_0) := by
      calc 2 * Real.pi * a₁ * (κ₀ / Real.log κ₀)
          = κ₀ ^ 2 * (2 * Real.pi * (a₁ / (κ₀ * Real.log κ₀))) := by
            field_simp [hκ₀_pos.ne', hlogκ₀.ne']
        _ ≤ κ₀ ^ 2 * (2 * Real.pi * L2_0) := by gcongr
    have h3 : κ₁ / Real.log κ₁ ≤ 2 * (κ₀ / Real.log κ₀) := by
      rw [show 2 * (κ₀ / Real.log κ₀) = (2 * κ₀) / Real.log κ₀ by ring,
        div_le_div_iff₀ hlogκ₁ hlogκ₀]
      calc κ₁ * Real.log κ₀ ≤ κ₁ * (2 * Real.log κ₁) :=
            mul_le_mul_of_nonneg_left hlog_le hκ₁_pos.le
        _ ≤ κ₀ * (2 * Real.log κ₁) :=
            mul_le_mul_of_nonneg_right hκ_le (by positivity)
        _ = 2 * κ₀ * Real.log κ₁ := by ring
    have h4 : Real.pi * a₁ * (κ₁ / Real.log κ₁) ≤ 2 * Real.pi * a₁ * (κ₀ / Real.log κ₀) := by
      have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ Real.pi * a₁)
      linarith
    exact h1.trans (h4.trans h2)
  exact le_of_sq_le_sq hsq (by positivity)

private lemma counterexample_tail_shift_exp_tau {Fq : Type*} [Field Fq] [Finite Fq]
    (hq3 : 3 ≤ Nat.card Fq) {P L L1 L2 kfun : ℝ → ℝ}
    (hP_pos : ∀ {τ : ℝ}, 0 < τ → 0 < P τ)
    (hL_deriv : ∀ r : ℝ, HasDerivAt L (L1 r) r) (hL1_mono : StrictMono L1)
    (hL2_pos : ∀ r : ℝ, 0 < L2 r)
    (hL2_asymp : ∃ a₁ a₂ : ℝ, 0 < a₁ ∧ a₁ ≤ a₂ ∧ ∀ y : ℝ, 3 ≤ |y| →
      a₁ / (|y| * Real.log |y|) ≤ L2 y ∧ L2 y ≤ a₂ / (|y| * Real.log |y|))
    (hk_eq : ∀ τ : ℝ, L1 (kfun τ) = Real.log τ + Real.eulerMascheroniConstant)
    (hk_mono : StrictMonoOn kfun (Set.Ioi 0))
    (hk_rpow : ∃ τ₁ c₁ c₂ : ℝ, 1 < τ₁ ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ {τ : ℝ}, τ₁ ≤ τ →
      c₁ * (Nat.card Fq : ℝ) ^ τ ≤ kfun τ ∧ kfun τ ≤ c₂ * (Nat.card Fq : ℝ) ^ τ)
    (hP_asymp : ∃ τ₂ C₂ : ℝ, 1 < τ₂ ∧ 0 < C₂ ∧ ∀ {τ : ℝ}, τ₂ ≤ τ →
      let κ := kfun τ
      let M := Real.exp (L κ) * (Real.exp Real.eulerMascheroniConstant * τ) ^ (-κ) /
        (κ * Real.sqrt (2 * Real.pi * L2 κ))
      |P τ - M| ≤ C₂ * Real.sqrt (logQ Fq κ / κ) * M) :
    ¬ ∃ τ₀ C : ℝ, 0 < C ∧ ∀ {τ lam : ℝ}, τ₀ ≤ τ → 0 < lam → lam < Real.exp (-τ) →
      |P (Real.exp (-lam) * τ) - P τ| ≤ C * (lam * Real.exp τ) * P τ := by
  rintro ⟨τ₀, C, hC, hclaim⟩
  obtain ⟨a₁, a₂, ha₁, ha₁₂, hL2⟩ := hL2_asymp
  obtain ⟨τ₁, c₁, c₂, hτ₁, hc₁, hc₁₂, hkr⟩ := hk_rpow
  obtain ⟨τ₂, C₂, hτ₂, hC₂, hasymp⟩ := hP_asymp
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq3_r : (3 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq3
  have hq_pos : 0 < q := by linarith
  have hlogq : 0 < Real.log q := Real.log_pos (by linarith)
  have ha₂ : 0 < a₂ := lt_of_lt_of_le ha₁ ha₁₂
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  set rho : ℝ := q / Real.exp 1
  have hrho_gt1 : 1 < rho := by
    rw [show rho = q / Real.exp 1 from rfl, one_lt_div (Real.exp_pos 1)]
    linarith [Real.exp_one_lt_d9]
  have hlog_rho : 0 < Real.log rho := Real.log_pos hrho_gt1
  set R : ℝ := c₂ * q / c₁
  have hR_pos : 0 < R := by positivity
  set K_min : ℝ := max (max 4 R) ((8 * C₂ ^ 2 / Real.log q) ^ 2)
  set c_pref : ℝ := Real.sqrt (a₁ / (2 * a₂))
  have hc_pref : 0 < c_pref := Real.sqrt_pos.mpr (by positivity)
  set τ_A : ℝ := max (max τ₀ 2) (max τ₁ τ₂ + 1)
  set τ_B : ℝ := K_min / ((c₁ / q) * Real.log q)
  set τ_C : ℝ := (3 * (1 + C / 2) / c_pref + 1) / ((c₁ / (2 * q)) * Real.log rho)
  set τ : ℝ := max τ_A (max τ_B τ_C)
  have hτ_A : τ_A ≤ τ := le_max_left _ _
  have hτ_B : τ_B ≤ τ := (le_max_left _ _).trans (le_max_right _ _)
  have hτ_C : τ_C ≤ τ := (le_max_right _ _).trans (le_max_right _ _)
  have hτ0 : τ₀ ≤ τ := ((le_max_left τ₀ 2).trans (le_max_left _ _)).trans hτ_A
  have hτ2 : 2 ≤ τ := ((le_max_right τ₀ 2).trans (le_max_left _ _)).trans hτ_A
  have hτ_pos : 0 < τ := by linarith
  set lam : ℝ := (1 / 2 : ℝ) * Real.exp (-τ)
  have hlam_pos : 0 < lam := by positivity
  have hlam_lt : lam < Real.exp (-τ) := by
    have := Real.exp_pos (-τ); dsimp only [lam]; linarith
  set τ' : ℝ := Real.exp (-lam) * τ
  have hτ'_ge_sub : τ - 1 / 2 ≤ τ' := by
    have h1 : 1 - lam ≤ Real.exp (-lam) := by linarith [Real.add_one_le_exp (-lam)]
    have h2 : τ * Real.exp (-τ) ≤ 1 := by
      have hexp : τ ≤ Real.exp τ := by linarith [Real.add_one_le_exp τ]
      calc τ * Real.exp (-τ) = τ / Real.exp τ := by rw [Real.exp_neg, div_eq_mul_inv]
        _ ≤ 1 := (div_le_one (Real.exp_pos τ)).mpr hexp
    have hlamτ : lam * τ ≤ 1 / 2 := by dsimp only [lam]; linarith
    have hmul : (1 - lam) * τ ≤ Real.exp (-lam) * τ :=
      mul_le_mul_of_nonneg_right h1 hτ_pos.le
    dsimp only [τ']; linarith
  have hτ'_pos : 0 < τ' := by linarith
  have hτ'_lt : τ' < τ := by
    have hexp : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    dsimp only [τ']; nlinarith
  have hτ'_ge1 : τ₁ ≤ τ' := by
    have : max τ₁ τ₂ + 1 ≤ τ := (le_max_right _ _).trans hτ_A
    linarith [le_max_left τ₁ τ₂]
  have hτ'_ge2 : τ₂ ≤ τ' := by
    have : max τ₁ τ₂ + 1 ≤ τ := (le_max_right _ _).trans hτ_A
    linarith [le_max_right τ₁ τ₂]
  have hτ_ge1 : τ₁ ≤ τ := hτ'_ge1.trans hτ'_lt.le
  have hτ_ge2 : τ₂ ≤ τ := hτ'_ge2.trans hτ'_lt.le
  set κ₁ := kfun τ'
  set κ₀ := kfun τ
  have hκ_lt : κ₁ < κ₀ := hk_mono hτ'_pos hτ_pos hτ'_lt
  have hqτ'_ge : q ^ τ / q ≤ q ^ τ' := by
    have hsub : τ - 1 ≤ τ' := by linarith
    calc q ^ τ / q = q ^ (τ - 1) := by
          rw [Real.rpow_sub hq_pos, Real.rpow_one]
      _ ≤ q ^ τ' := Real.rpow_le_rpow_of_exponent_le (by linarith) hsub
  have hκ₁_lo : (c₁ / q) * q ^ τ ≤ κ₁ := by
    have h1 := (hkr hτ'_ge1).1
    calc (c₁ / q) * q ^ τ = c₁ * (q ^ τ / q) := by ring
      _ ≤ c₁ * q ^ τ' := mul_le_mul_of_nonneg_left hqτ'_ge hc₁.le
      _ ≤ κ₁ := h1
  have hκ₀_hi : κ₀ ≤ c₂ * q ^ τ := (hkr hτ_ge1).2
  have hκ₀_le_R : κ₀ ≤ R * κ₁ := by
    have h1 : R * ((c₁ / q) * q ^ τ) = c₂ * q ^ τ := by
      dsimp only [R]; field_simp [hc₁.ne', hq_pos.ne']
    have h2 : R * ((c₁ / q) * q ^ τ) ≤ R * κ₁ := mul_le_mul_of_nonneg_left hκ₁_lo hR_pos.le
    linarith
  have hqτ_lin : Real.log q * τ ≤ q ^ τ := by
    rw [Real.rpow_def_of_pos hq_pos]
    linarith [Real.add_one_le_exp (Real.log q * τ)]
  have hκ₁_ge_K : K_min ≤ κ₁ := by
    have h1 : K_min ≤ (c₁ / q) * Real.log q * τ := by
      have hpos : 0 < (c₁ / q) * Real.log q := by positivity
      have := (div_le_iff₀ hpos).mp hτ_B
      linarith
    calc K_min ≤ (c₁ / q) * (Real.log q * τ) := by linarith
      _ ≤ (c₁ / q) * q ^ τ := mul_le_mul_of_nonneg_left hqτ_lin (by positivity)
      _ ≤ κ₁ := hκ₁_lo
  have hκ₁_4 : 4 ≤ κ₁ := ((le_max_left 4 R).trans (le_max_left _ _)).trans hκ₁_ge_K
  have hκ₁_R : R ≤ κ₁ := ((le_max_right 4 R).trans (le_max_left _ _)).trans hκ₁_ge_K
  have hκ₁_pos : 0 < κ₁ := by linarith
  have hκ₀_pos : 0 < κ₀ := by linarith
  have hκ₁_err : C₂ * Real.sqrt (logQ Fq κ₁ / κ₁) ≤ 1 / 2 :=
    mul_sqrt_logQ_div_le_half_errata hC₂
      (max_le hκ₁_4 ((le_max_right _ _).trans hκ₁_ge_K))
  have hκ₀_err : C₂ * Real.sqrt (logQ Fq κ₀ / κ₀) ≤ 1 / 2 :=
    mul_sqrt_logQ_div_le_half_errata hC₂
      (max_le (hκ₁_4.trans hκ_lt.le) (((le_max_right _ _).trans hκ₁_ge_K).trans hκ_lt.le))
  set M₁ := Real.exp (L κ₁) * (Real.exp Real.eulerMascheroniConstant * τ') ^ (-κ₁) /
    (κ₁ * Real.sqrt (2 * Real.pi * L2 κ₁))
  set M₀ := Real.exp (L κ₀) * (Real.exp Real.eulerMascheroniConstant * τ) ^ (-κ₀) /
    (κ₀ * Real.sqrt (2 * Real.pi * L2 κ₀))
  have hM₁_pos : 0 < M₁ := by
    have := hL2_pos κ₁; have := Real.pi_pos; positivity
  have hM₀_pos : 0 < M₀ := by
    have := hL2_pos κ₀; have := Real.pi_pos; positivity
  have hP₁_ge : (1 / 2 : ℝ) * M₁ ≤ P τ' := by
    have h := (abs_le.mp (hasymp hτ'_ge2)).1
    have hmul := mul_le_mul_of_nonneg_right hκ₁_err hM₁_pos.le
    linarith
  have hP₀_le : P τ ≤ (3 / 2 : ℝ) * M₀ := by
    have h := (abs_le.mp (hasymp hτ_ge2)).2
    have hmul := mul_le_mul_of_nonneg_right hκ₀_err hM₀_pos.le
    linarith
  have hnum_eq : ∀ {x : ℝ} (hx : 0 < x) (r : ℝ),
      Real.exp (L r) * (Real.exp Real.eulerMascheroniConstant * x) ^ (-r) =
        Real.exp (L r - r * (Real.log x + Real.eulerMascheroniConstant)) := fun {x} hx r => by
    have hAx : 0 < Real.exp Real.eulerMascheroniConstant * x := mul_pos (Real.exp_pos _) hx
    rw [Real.rpow_def_of_pos hAx, ← Real.exp_add,
      Real.log_mul (Real.exp_pos _).ne' hx.ne', Real.log_exp]
    congr 1; ring
  have hexp_ratio : Real.exp (lam * κ₁) *
      (Real.exp (L κ₀) * (Real.exp Real.eulerMascheroniConstant * τ) ^ (-κ₀)) ≤
      Real.exp (L κ₁) * (Real.exp Real.eulerMascheroniConstant * τ') ^ (-κ₁) := by
    rw [hnum_eq hτ_pos κ₀, hnum_eq hτ'_pos κ₁, ← Real.exp_add]
    exact Real.exp_le_exp.mpr
      (by linarith [convex_conj_shift_lower_bound hL_deriv hL1_mono hk_eq hk_mono hτ_pos hlam_pos])
  have hpref : c_pref * (κ₁ * Real.sqrt (2 * Real.pi * L2 κ₁)) ≤
      κ₀ * Real.sqrt (2 * Real.pi * L2 κ₀) := by
    have hL2_1 := (hL2 κ₁ (by rw [abs_of_pos hκ₁_pos]; linarith)).2
    have hL2_0 := (hL2 κ₀ (by rw [abs_of_pos hκ₀_pos]; linarith)).1
    rw [abs_of_pos hκ₁_pos] at hL2_1
    rw [abs_of_pos hκ₀_pos] at hL2_0
    exact prefactor_ratio_lower_bound ha₁ ha₂ hR_pos hκ₁_4 hκ₁_R hκ_lt.le hκ₀_le_R
      (hL2_pos κ₁) (hL2_pos κ₀) hL2_1 hL2_0
  have hM_ratio : c_pref * Real.exp (lam * κ₁) * M₀ ≤ M₁ := by
    set D₁ := κ₁ * Real.sqrt (2 * Real.pi * L2 κ₁)
    set D₀ := κ₀ * Real.sqrt (2 * Real.pi * L2 κ₀)
    have hD₁ : 0 < D₁ := by have := hL2_pos κ₁; have := Real.pi_pos; positivity
    have hD₀ : 0 < D₀ := by have := hL2_pos κ₀; have := Real.pi_pos; positivity
    set N₁ := Real.exp (L κ₁) * (Real.exp Real.eulerMascheroniConstant * τ') ^ (-κ₁)
    set N₀ := Real.exp (L κ₀) * (Real.exp Real.eulerMascheroniConstant * τ) ^ (-κ₀)
    have hN₀ : 0 < N₀ := by positivity
    change c_pref * Real.exp (lam * κ₁) * (N₀ / D₀) ≤ N₁ / D₁
    rw [show c_pref * Real.exp (lam * κ₁) * (N₀ / D₀) =
      (c_pref * Real.exp (lam * κ₁) * N₀) / D₀ by ring, div_le_div_iff₀ hD₀ hD₁]
    calc c_pref * Real.exp (lam * κ₁) * N₀ * D₁
        = (Real.exp (lam * κ₁) * N₀) * (c_pref * D₁) := by ring
      _ ≤ N₁ * D₀ := mul_le_mul hexp_ratio hpref (by positivity) (by positivity)
  have hP_ratio : (1 / 3 : ℝ) * c_pref * Real.exp (lam * κ₁) * P τ ≤ P τ' := by
    calc (1 / 3 : ℝ) * c_pref * Real.exp (lam * κ₁) * P τ
        ≤ (1 / 3 : ℝ) * c_pref * Real.exp (lam * κ₁) * ((3 / 2 : ℝ) * M₀) := by gcongr
      _ = (1 / 2 : ℝ) * (c_pref * Real.exp (lam * κ₁) * M₀) := by ring
      _ ≤ (1 / 2 : ℝ) * M₁ := by gcongr
      _ ≤ P τ' := hP₁_ge
  have hclaim_at := hclaim hτ0 hlam_pos hlam_lt
  have hlam_exp : lam * Real.exp τ = 1 / 2 := by
    dsimp only [lam]
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [hlam_exp] at hclaim_at
  have hP_up : P τ' ≤ (1 + C / 2) * P τ := by
    have := (abs_le.mp hclaim_at).2
    dsimp only [τ']; linarith
  have hexp_le : Real.exp (lam * κ₁) ≤ 3 * (1 + C / 2) / c_pref := by
    have hPτ_pos : 0 < P τ := hP_pos hτ_pos
    have h1 : (1 / 3 : ℝ) * c_pref * Real.exp (lam * κ₁) ≤ 1 + C / 2 :=
      le_of_mul_le_mul_right (hP_ratio.trans hP_up) hPτ_pos
    rw [le_div_iff₀ hc_pref]; linarith
  have hlamκ_ge : (c₁ / (2 * q)) * (Real.log rho * τ) ≤ lam * κ₁ := by
    have hrho_eq : Real.exp (-τ) * q ^ τ = rho ^ τ := by
      rw [Real.rpow_def_of_pos hq_pos, Real.rpow_def_of_pos (by linarith : 0 < rho),
        ← Real.exp_add, show rho = q / Real.exp 1 from rfl,
        Real.log_div hq_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
      congr 1; ring
    have hrho_lin : Real.log rho * τ ≤ rho ^ τ := by
      rw [Real.rpow_def_of_pos (by linarith : 0 < rho)]
      linarith [Real.add_one_le_exp (Real.log rho * τ)]
    calc (c₁ / (2 * q)) * (Real.log rho * τ)
        ≤ (c₁ / (2 * q)) * rho ^ τ := mul_le_mul_of_nonneg_left hrho_lin (by positivity)
      _ = (1 / 2 : ℝ) * Real.exp (-τ) * ((c₁ / q) * q ^ τ) := by rw [← hrho_eq]; ring
      _ ≤ lam * κ₁ := mul_le_mul_of_nonneg_left hκ₁_lo hlam_pos.le
  have hlamκ_gt : 3 * (1 + C / 2) / c_pref + 1 ≤ lam * κ₁ := by
    have hpos : 0 < (c₁ / (2 * q)) * Real.log rho := by positivity
    have h1 := (div_le_iff₀ hpos).mp hτ_C
    linarith
  have hlin_exp : lam * κ₁ ≤ Real.exp (lam * κ₁) := by
    linarith [Real.add_one_le_exp (lam * κ₁)]
  linarith

/-- **Counterexample to unadjusted `e^τ` shift (`Theorem 1.3`, `Eq. (1.11)`)**:
over `ZMod 5` (`|ZMod 5| = 5 ≡ 1 (mod 4)`, `5 > e`), the unadjusted upper-tail shift bound
`|Φ_X(e^{-λ} τ) - Φ_X(τ)| ≤ C (λ e^τ) Φ_X(τ)` for `0 < λ < e^{-τ}` fails for every
`τ₀ : ℝ` and `C > 0`. The sharp repair (`PhiX_shift_repaired`) replaces `e^τ` by `q^τ`. -/
theorem counterexample_PhiX_shift_exp_tau :
    ¬ ∃ τ₀ C : ℝ, 0 < C ∧ ∀ {τ lam : ℝ}, τ₀ ≤ τ → 0 < lam → lam < Real.exp (-τ) →
      |PhiX (ZMod 5) (Real.exp (-lam) * τ) - PhiX (ZMod 5) τ| ≤
        C * (lam * Real.exp τ) * PhiX (ZMod 5) τ := by
  refine counterexample_tail_shift_exp_tau (Fq := ZMod 5)
    (by rw [Nat.card_zmod]; decide)
    (fun hτ => PhiX_pos (ZMod 5) hτ)
    hasDerivAt_curlyLReal strictMono_curlyLRealDeriv1 curlyLRealDeriv2_pos
    (curlyLRealDeriv2_asymp (ZMod 5)) (curlyLRealDeriv1_kappa (ZMod 5))
    strictMonoOn_kappa (kappa_asymp_q_rpow (ZMod 5)) ?_
  obtain ⟨τ₂, C₂, hτ₂, hC₂, h⟩ := distnsig1X_PhiX (ZMod 5)
  refine ⟨τ₂, C₂, hτ₂, hC₂, fun hτ => ?_⟩
  simpa only [exp_curlyLReal_eq_integral_real] using h hτ

/-- **Counterexample to unadjusted `e^τ` shift (`Theorem 1.3`, `Eq. (1.11)`,
lower-tail analogue)**: over `ZMod 5` (`|ZMod 5| = 5 ≡ 1 (mod 4)`, `5 > e`), the unadjusted
lower-tail shift bound `|Ψ_X(e^{-λ} τ) - Ψ_X(τ)| ≤ C (λ e^τ) Ψ_X(τ)` for `0 < λ < e^{-τ}`
fails for every `τ₀ : ℝ` and `C > 0`. The sharp repair (`PsiX_shift_repaired`) replaces
`e^τ` by `q^τ`. -/
theorem counterexample_PsiX_shift_exp_tau :
    ¬ ∃ τ₀ C : ℝ, 0 < C ∧ ∀ {τ lam : ℝ}, τ₀ ≤ τ → 0 < lam → lam < Real.exp (-τ) →
      |PsiX (ZMod 5) (Real.exp (-lam) * τ) - PsiX (ZMod 5) τ| ≤
        C * (lam * Real.exp τ) * PsiX (ZMod 5) τ := by
  refine counterexample_tail_shift_exp_tau (Fq := ZMod 5)
    (by rw [Nat.card_zmod]; decide)
    (fun hτ => PsiX_pos (ZMod 5) hτ)
    hasDerivAt_curlyLPsiReal strictMono_curlyLPsiRealDeriv1 curlyLPsiRealDeriv2_pos
    (curlyLPsiRealDeriv2_asymp (ZMod 5)) (curlyLPsiRealDeriv1_kappaPsi (ZMod 5))
    strictMonoOn_kappaPsi (kappaPsi_asymp_q_rpow (ZMod 5)) ?_
  obtain ⟨τ₂, C₂, hτ₂, hC₂, h⟩ := distnsig1X_PsiX (ZMod 5)
  refine ⟨τ₂, C₂, hτ₂, hC₂, fun hτ => ?_⟩
  simpa only [exp_curlyLPsiReal_eq_integral_real] using h hτ

/-! ### 2. Counterexample to the Unquantified Uniform Square Orthogonality Bound -/

private lemma exists_monic_irred_dvd_of_natDegree_pos {F : Type*} [Field F] {D : F[X]}
    (hD : 1 ≤ D.natDegree) :
    ∃ P : F[X], P.Monic ∧ Irreducible P ∧ P ∣ D ∧ 1 ≤ P.natDegree ∧
      P.natDegree ≤ D.natDegree := by
  have hD0 : D ≠ 0 := fun h => by simp [h] at hD
  have hDnu : ¬ IsUnit D := fun hu => by
    have hdeg0 : D.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨p, hp_irred, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hDnu hD0
  have hp0 : p ≠ 0 := hp_irred.ne_zero
  set P : F[X] := C p.leadingCoeff⁻¹ * p
  have hPm : P.Monic := by
    dsimp only [P]; rw [mul_comm]; exact Polynomial.monic_mul_leadingCoeff_inv hp0
  have hcu : IsUnit (C p.leadingCoeff⁻¹) :=
    Polynomial.isUnit_C.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0)).isUnit
  have hassoc : Associated p P := by
    refine ⟨hcu.unit, ?_⟩
    dsimp only [P]; rw [IsUnit.unit_spec, mul_comm]
  have hPi : Irreducible P := hassoc.irreducible hp_irred
  have hPdvd : P ∣ D := hassoc.dvd_dvd.2.trans hp_dvd
  have hPdeg1 : 1 ≤ P.natDegree := by
    by_contra! hlt
    have h0 : P.natDegree = 0 := by omega
    have hPeq : P = C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
    have hc0 : P.coeff 0 ≠ 0 := fun hc => hPm.ne_zero (by rw [hPeq, hc, map_zero])
    exact hPi.not_isUnit (by rw [hPeq]; exact Polynomial.isUnit_C.mpr hc0.isUnit)
  exact ⟨P, hPm, hPi, hPdvd, hPdeg1, Polynomial.natDegree_le_of_dvd hPdvd hD0⟩

/-- **Counterexample to unquantified uniform orthogonality (`Lemma 2.4(1)`)**:
over `ZMod 5` (`|ZMod 5| = 5 ≡ 1 (mod 4)`), the error term in the square orthogonality
estimate cannot be bounded by `C * √|H_n|` uniformly in all monic squares `f ∈ (ZMod 5)[X]`
without an explicit `f`-dependent factor (such as `∏_{P | f} (1 - |P|^{-1/2})⁻¹` in
`orthogonality_isSquare`). -/
theorem counterexample_orthogonality_isSquare_uniform :
    ¬ ∃ n₀ : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, n₀ ≤ n →
      ∀ {f : (ZMod 5)[X]}, f.Monic → IsSquare f →
        ‖(∑ D ∈ Hn (ZMod 5) n, dirichletEval (chiD (ZMod 5) D) f) -
          ((Hn (ZMod 5) n).card : ℂ) *
            ∏ P ∈ monicIrredDivisors f, (1 + (polyNorm P : ℂ)⁻¹)⁻¹‖ ≤
          C * Real.sqrt ((Hn (ZMod 5) n).card : ℝ) := by
  rintro ⟨n₀, C, hC, hclaim⟩
  set K : ℝ := Real.exp (Real.eulerMascheroniConstant + 9)
  have hK_pos : 0 < K := Real.exp_pos _
  set k : ℕ := max (max n₀ 2) (Nat.ceil (9 * (C * K) ^ 2) + 1)
  have hk_n0 : n₀ ≤ k := (le_max_left n₀ 2).trans (le_max_left _ _)
  have hk_2 : 2 ≤ k := (le_max_right n₀ 2).trans (le_max_left _ _)
  have hk_ceil : Nat.ceil (9 * (C * K) ^ 2) + 1 ≤ k := le_max_right _ _
  set n : ℕ := 2 * k + 1
  have hn_n0 : n₀ ≤ n := by omega
  have hn_2 : 2 ≤ n := by omega
  have hn_1 : 1 ≤ n := by omega
  set S : Finset (ZMod 5)[X] := (Finset.Icc 1 n).biUnion (monicIrredPolysOfNatDegree (ZMod 5))
  have hS_mem : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ 1 ≤ P.natDegree ∧ P.natDegree ≤ n := by
    intro P hP
    obtain ⟨d, hd, hPd⟩ := Finset.mem_biUnion.mp hP
    obtain ⟨hPm, hPi, hPdeg⟩ := (mem_monicIrredPolysOfNatDegree d).mp hPd
    obtain ⟨hd1, hdn⟩ := Finset.mem_Icc.mp hd
    exact ⟨hPm, hPi, by omega, by omega⟩
  set g : (ZMod 5)[X] := ∏ P ∈ S, P
  set f : (ZMod 5)[X] := g ^ 2
  have hg_monic : g.Monic :=
    Polynomial.monic_prod_of_monic S id fun P hP => (hS_mem P hP).1
  have hf_monic : f.Monic := hg_monic.pow 2
  have hf_sq : IsSquare f := ⟨g, sq g⟩
  have hdiv_eq : monicIrredDivisors f = S := by
    ext P
    rw [mem_monicIrredDivisors hf_monic.ne_zero]
    constructor
    · rintro ⟨hPm, hPi, hPf⟩
      have hPg : P ∣ g := hPi.prime.dvd_of_dvd_pow hPf
      obtain ⟨Q, hQS, hPQ⟩ := (Prime.dvd_finsetProd_iff hPi.prime id).mp hPg
      obtain ⟨hQm, hQi, _, _⟩ := hS_mem Q hQS
      have heq : P = Q := Polynomial.eq_of_monic_of_associated hPm hQm
        (hPi.associated_of_dvd hQi hPQ)
      exact heq ▸ hQS
    · intro hPS
      obtain ⟨hPm, hPi, _, _⟩ := hS_mem P hPS
      have hPg : P ∣ g := Finset.dvd_prod_of_mem id hPS
      exact ⟨hPm, hPi, hPg.trans (dvd_pow_self g (by decide : 2 ≠ 0))⟩
  have hsum_zero : ∑ D ∈ Hn (ZMod 5) n, dirichletEval (chiD (ZMod 5) D) f = 0 := by
    refine Finset.sum_eq_zero fun D hD => ?_
    obtain ⟨_, _, hDdeg⟩ := (mem_Hn (Fq := ZMod 5)).mp hD
    obtain ⟨P, hPm, hPi, hPD, hPdeg1, hPdegn⟩ :=
      exists_monic_irred_dvd_of_natDegree_pos (by omega : 1 ≤ D.natDegree)
    have hPS : P ∈ S := Finset.mem_biUnion.mpr
      ⟨P.natDegree, Finset.mem_Icc.mpr ⟨hPdeg1, by omega⟩,
        (mem_monicIrredPolysOfNatDegree P.natDegree).mpr ⟨hPm, hPi, rfl⟩⟩
    have hPf : P ∣ f := (Finset.dvd_prod_of_mem id hPS).trans (dvd_pow_self g (by decide : 2 ≠ 0))
    have hncop : ¬ IsCoprime f D := fun hcop =>
      hPi.not_isUnit (hcop.isUnit_of_dvd' hPf hPD)
    exact (dirichletEval_eq_zero_iff (chiD (ZMod 5) D) f).mpr hncop
  have hbound := hclaim hn_n0 hf_monic hf_sq
  rw [hsum_zero, zero_sub, norm_neg, hdiv_eq] at hbound
  have hprod_cast :
      (∏ P ∈ S, (1 + (polyNorm P : ℂ)⁻¹)⁻¹) =
        ((∏ P ∈ S, (1 + (polyNorm P : ℝ)⁻¹)⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  have hprod_pos : 0 < ∏ P ∈ S, (1 + (polyNorm P : ℝ)⁻¹)⁻¹ :=
    Finset.prod_pos fun P hP => by
      have hP0 : (0 : ℝ) < (polyNorm P : ℝ) := by
        have hPm := (hS_mem P hP).1
        rw [polyNorm_of_ne_zero hPm.ne_zero, Nat.card_zmod]
        positivity
      positivity
  rw [hprod_cast, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hprod_pos.le)] at hbound
  have hinv_le : ∀ P ∈ S, (polyNorm P : ℝ)⁻¹ ≤ 1 / 5 := fun P hP => by
    obtain ⟨hPm, _, hPdeg1, _⟩ := hS_mem P hP
    have hge : (5 : ℝ) ≤ (polyNorm P : ℝ) := by
      rw [polyNorm_of_ne_zero hPm.ne_zero, Nat.card_zmod, Nat.cast_pow, Nat.cast_ofNat]
      calc (5 : ℝ) = 5 ^ 1 := (pow_one 5).symm
        _ ≤ 5 ^ P.natDegree := pow_le_pow_right₀ (by norm_num) hPdeg1
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 5) hge
  have hprod_ge_sub :
      ∏ P ∈ S, (1 - (polyNorm P : ℝ)⁻¹) ≤ ∏ P ∈ S, (1 + (polyNorm P : ℝ)⁻¹)⁻¹ := by
    have hlog_le : ∀ P ∈ S,
        Real.log (1 - (polyNorm P : ℝ)⁻¹) ≤ Real.log ((1 + (polyNorm P : ℝ)⁻¹)⁻¹) := fun P hP => by
      refine Real.log_le_log (by linarith [hinv_le P hP]) ?_
      have hadd_pos : 0 < 1 + (polyNorm P : ℝ)⁻¹ := by positivity
      rw [inv_eq_one_div (1 + (polyNorm P : ℝ)⁻¹), le_div_iff₀ hadd_pos]
      nlinarith [sq_nonneg (polyNorm P : ℝ)⁻¹]
    calc ∏ P ∈ S, (1 - (polyNorm P : ℝ)⁻¹)
        = Real.exp (∑ P ∈ S, Real.log (1 - (polyNorm P : ℝ)⁻¹)) := by
          rw [Real.exp_sum]
          exact Finset.prod_congr rfl fun P hP => (Real.exp_log (by linarith [hinv_le P hP])).symm
      _ ≤ Real.exp (∑ P ∈ S, Real.log ((1 + (polyNorm P : ℝ)⁻¹)⁻¹)) :=
          Real.exp_le_exp.mpr (Finset.sum_le_sum hlog_le)
      _ = ∏ P ∈ S, (1 + (polyNorm P : ℝ)⁻¹)⁻¹ := by
          rw [Real.exp_sum]
          exact Finset.prod_congr rfl fun P _ => Real.exp_log (by positivity)
  have hprod_ge_mertens :
      (K * (n : ℝ))⁻¹ ≤ ∏ P ∈ S, (1 - (polyNorm P : ℝ)⁻¹) := by
    have hmert := mertens_poly_effective (ZMod 5) hn_1
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_1
    have hhalf : 1 / (2 * (n : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have height : 8 / (n : ℝ) ^ 2 ≤ 8 :=
      div_le_self (by norm_num) (one_le_pow₀ hn_r)
    have hsum_le :
        -∑ P ∈ S, Real.log (1 - (polyNorm P : ℝ)⁻¹) ≤
          Real.log (n : ℝ) + (Real.eulerMascheroniConstant + 9) := by
      have h1 := (abs_le.mp hmert).2
      linarith
    have hprod_eq : ∏ P ∈ S, (1 - (polyNorm P : ℝ)⁻¹) =
        Real.exp (∑ P ∈ S, Real.log (1 - (polyNorm P : ℝ)⁻¹)) := by
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun P hP =>
        (Real.exp_log (by linarith [hinv_le P hP])).symm
    rw [hprod_eq]
    calc (K * (n : ℝ))⁻¹ = Real.exp (-(Real.log (n : ℝ) + (Real.eulerMascheroniConstant + 9))) := by
          rw [Real.exp_neg, Real.exp_add, Real.exp_log (by linarith : (0 : ℝ) < (n : ℝ)),
            mul_comm]
      _ ≤ Real.exp (∑ P ∈ S, Real.log (1 - (polyNorm P : ℝ)⁻¹)) :=
          Real.exp_le_exp.mpr (by linarith)
  set H : ℝ := ((Hn (ZMod 5) n).card : ℝ)
  have hH_eq : H = 4 * (5 : ℝ) ^ (2 * k) := by
    have hc : (Hn (ZMod 5) n).card = 5 ^ (2 * k) * 4 := by
      rw [card_Hn_of_two_le hn_2, Nat.card_zmod]
      have hsub : n - 1 = 2 * k := by omega
      rw [hsub]
    dsimp only [H]; rw [hc]; push_cast; ring
  have hH_pos : 0 < H := by rw [hH_eq]; positivity
  have hsqrtH_pos : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH_pos
  have hstep1 : H * (K * (n : ℝ))⁻¹ ≤ C * Real.sqrt H :=
    (mul_le_mul_of_nonneg_left (hprod_ge_mertens.trans hprod_ge_sub) hH_pos.le).trans hbound
  have hstep2 : Real.sqrt H * (K * (n : ℝ))⁻¹ ≤ C := by
    have hmul : Real.sqrt H * Real.sqrt H = H := Real.mul_self_sqrt hH_pos.le
    nlinarith
  have hsqrtH_le : Real.sqrt H ≤ C * K * (n : ℝ) := by
    have hKn_pos : 0 < K * (n : ℝ) := mul_pos hK_pos (by exact_mod_cast (by omega : 0 < n))
    have h1 := mul_le_mul_of_nonneg_right hstep2 hKn_pos.le
    rw [mul_assoc, inv_mul_cancel₀ hKn_pos.ne', mul_one] at h1
    linarith
  have hH_le : H ≤ (C * K) ^ 2 * (n : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ hsqrtH_pos.le hsqrtH_le 2
    rw [Real.sq_sqrt hH_pos.le] at hsq
    linarith [show (C * K * (n : ℝ)) ^ 2 = (C * K) ^ 2 * (n : ℝ) ^ 2 by ring]
  have h5_ge_k3 : (k : ℝ) ^ 3 ≤ (5 : ℝ) ^ (2 * k) := by
    have hnat : k ^ 3 ≤ 5 ^ (2 * k) := by
      calc k ^ 3 ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3
        _ = (2 ^ 3) ^ k := by rw [← pow_mul, mul_comm, pow_mul]
        _ ≤ (5 ^ 2) ^ k := Nat.pow_le_pow_left (by decide : 2 ^ 3 ≤ 5 ^ 2) k
        _ = 5 ^ (2 * k) := by rw [← pow_mul]
    exact_mod_cast hnat
  have hn_le_3k : (n : ℝ) ≤ 3 * (k : ℝ) := by
    have : n ≤ 3 * k := by omega
    exact_mod_cast this
  have hn_sq_le : (n : ℝ) ^ 2 ≤ 9 * (k : ℝ) ^ 2 := by
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity, show (0 : ℝ) ≤ (k : ℝ) by positivity]
  have hk_gt : 9 * (C * K) ^ 2 < (k : ℝ) := by
    have hceil : 9 * (C * K) ^ 2 ≤ (Nat.ceil (9 * (C * K) ^ 2) : ℝ) := Nat.le_ceil _
    have hcast : (Nat.ceil (9 * (C * K) ^ 2) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk_ceil
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h4k3_le : 4 * (k : ℝ) ^ 3 ≤ 9 * (C * K) ^ 2 * (k : ℝ) ^ 2 := by
    calc 4 * (k : ℝ) ^ 3 ≤ 4 * (5 : ℝ) ^ (2 * k) := by nlinarith
      _ = H := hH_eq.symm
      _ ≤ (C * K) ^ 2 * (n : ℝ) ^ 2 := hH_le
      _ ≤ (C * K) ^ 2 * (9 * (k : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hn_sq_le (sq_nonneg _)
      _ = 9 * (C * K) ^ 2 * (k : ℝ) ^ 2 := by ring
  nlinarith [sq_pos_of_pos hk_pos]

end Counterexamples

end Papers.arxiv_1804_09847
