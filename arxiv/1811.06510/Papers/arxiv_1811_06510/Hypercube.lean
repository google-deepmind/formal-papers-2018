module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup Rao, Amir Yehudayoff,
   "Anti-concentration in most directions", arXiv:1811.06510v4 (v2, 2019-03-04),
   https://arxiv.org/abs/1811.06510. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_1811_06510.HypercubeEncoding

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Main Anti-Concentration Theorems on the Hypercube

This module formalizes Section 3.3 and Theorem 1 from Rao and Yehudayoff,
*"Anti-concentration in most directions"* (`arXiv:1811.06510v4`, `CC BY 4.0`):

1. **Hypercube Fourier decay theorem (`thm_tech_repaired`, Theorem 3)**: for every `δ > 0`
   and `β : ℝ`, there exists `c > 0` such that for every `n : ℕ`, every `B ⊆ {±1}^n` with
   `|B| ≥ 2^{β n}`, and every `θ ∈ [0, 1]`, at most `2^{n(1 - β + δ)}` directions `x ∈ {±1}^n`
   satisfy `‖E_Y[exp(2π i θ ⟨x, Y⟩)]‖ > 2 exp(-c n sin^2(4π θ))` (formalizing the repaired `≤`
   inequality matching lines 622 and 1006, and generalizing `β > 0` to arbitrary `β : ℝ`).
2. **Main hypercube anti-concentration theorem (`thm_main`, Theorem 1)**: for every `δ > 0`
   and `β : ℝ`, there exists `C > 0` such that for all `n ≥ 1` and `B ⊆ {±1}^n` with
   `|B| ≥ 2^{β n}`, all but at most `2^{n(1 - β + δ)}` directions `x ∈ {±1}^n` satisfy
   `max_{k ∈ ℤ} Pr_Y[⟨x, Y⟩ = k] ≤ C / √n`.

## Main declarations

* `Papers.arxiv_1811_06510.thm_tech_repaired`:
  hypercube Fourier bound for fixed `θ ∈ [0, 1]` (Theorem 3, repaired `>` to `≤`).
* `Papers.arxiv_1811_06510.thm_main`:
  pointwise anti-concentration in most directions on `{±1}^n` (Theorem 1, guarded by `1 ≤ n`).

## Source correspondence

* `main.tex` (`arXiv:1811.06510v4`):
  * Theorem 1 (lines 197–204): `thm_main` (generalizes `β > 0` to `β : ℝ`).
  * Theorem 3 (lines 599–611, proof lines 978–1010): `thm_tech_repaired`.
  * Proof of Theorem 1 (lines 617–678): `thm_main`.

## Formalization notes

* Theorem 3 (line 608): the compiled statement writes strict `>` instead of `≤` (contra both the
  Proof of Theorem 1 on line 622 and the Proof of Theorem 3 on line 1006). `thm_tech_repaired`
  proves the intended `≤` statement; see `README.md` (`## Formalization Notes`) and
  `Papers/arxiv_1811_06510/Errata.lean` for a compiling counterexample to the literal `>`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_1811_06510

section HypercubeFourierTheorem

private lemma norm_sum_div_card_eq_norm_expect_uniform {n : ℕ} {B : Finset (Fin n → ℤ)}
    (hBsub : B ⊆ pmOneFinset n) (hBne : B.Nonempty) (x : Fin n → ℤ) (θ : ℝ) :
    ‖(∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ * ((dotProduct x y : ℤ) : ℂ))) /
        (B.card : ℂ)‖ =
      ‖∑ y ∈ pmOneFinset n, ((uniformFinsetPMF B hBne y).toReal : ℂ) *
        Complex.exp (Complex.I * (2 * Real.pi * θ) * realIntInner (fun i ↦ (x i : ℝ)) y)‖ := by
  classical
  have hsum :
      ∑ y ∈ pmOneFinset n, ((uniformFinsetPMF B hBne y).toReal : ℂ) *
          Complex.exp (Complex.I * (2 * Real.pi * θ) * realIntInner (fun i ↦ (x i : ℝ)) y) =
        (∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ * ((dotProduct x y : ℤ) : ℂ))) /
          (B.card : ℂ) := by
    have hsplit : ∑ y ∈ pmOneFinset n, ((uniformFinsetPMF B hBne y).toReal : ℂ) *
        Complex.exp (Complex.I * (2 * Real.pi * θ) * realIntInner (fun i ↦ (x i : ℝ)) y) =
        ∑ y ∈ B, ((B.card : ℂ)⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * θ * ((dotProduct x y : ℤ) : ℂ))) := by
      rw [← Finset.sum_subset hBsub]
      · refine Finset.sum_congr rfl fun y hy ↦ ?_
        rw [uniformFinsetPMF_toReal hBne y]
        simp only [hy, ↓reduceIte, Complex.ofReal_inv, Complex.ofReal_natCast]
        congr 2
        have hinner : realIntInner (fun i ↦ (x i : ℝ)) y = ((dotProduct x y : ℤ) : ℝ) := by
          rw [realIntInner_def, dotProduct]
          push_cast
          rfl
        rw [hinner]
        push_cast
        ring
      · intro y _ hyB
        rw [uniformFinsetPMF_toReal hBne y]
        simp only [hyB, ↓reduceIte, Complex.ofReal_zero, zero_mul]
    rw [hsplit, ← Finset.mul_sum, div_eq_inv_mul]
  rw [hsum]

private lemma norm_sum_div_card_le_one {n : ℕ} {B : Finset (Fin n → ℤ)} (hBne : B.Nonempty)
    (x : Fin n → ℤ) (θ : ℝ) :
    ‖(∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ * ((dotProduct x y : ℤ) : ℂ))) /
        (B.card : ℂ)‖ ≤ 1 := by
  have hBpos : (0 : ℝ) < B.card := Nat.cast_pos.mpr hBne.card_pos
  rw [norm_div, Complex.norm_natCast, div_le_one hBpos]
  calc
    ‖∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ * ((dotProduct x y : ℤ) : ℂ))‖
      ≤ ∑ y ∈ B, ‖Complex.exp (2 * Real.pi * Complex.I * θ * ((dotProduct x y : ℤ) : ℂ))‖ :=
        norm_sum_le _ _
    _ = ∑ _y ∈ B, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have harg : 2 * Real.pi * Complex.I * θ * ((dotProduct x y : ℤ) : ℂ) =
            ((2 * Real.pi * θ * ((dotProduct x y : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
    _ = B.card := by simp

/-- **Hypercube Fourier decay theorem (Theorem 3, repaired from `>` to `≤`)**: for every
`δ > 0` and `β : ℝ`, there is `c > 0` such that for any `n : ℕ`, any `B ⊆ pmOneFinset n` with
`2^{β n} ≤ B.card`, and any `θ ∈ [0, 1]`, at most `2^{n(1 - β + δ)}` directions
`x ∈ pmOneFinset n` satisfy `‖E_Y[exp(2π i θ ⟨x, Y⟩)]‖ > 2 exp(-c n sin^2(4π θ))`. -/
theorem thm_tech_repaired (β : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (B : Finset (Fin n → ℤ)),
      B ⊆ pmOneFinset n → (2 : ℝ) ^ (β * (n : ℝ)) ≤ (B.card : ℝ) →
      ∀ θ : ℝ, θ ∈ Set.Icc (0 : ℝ) 1 →
        (((pmOneFinset n).filter fun x ↦
            2 * Real.exp (-c * (n : ℝ) * Real.sin (4 * Real.pi * θ) ^ 2) <
              ‖(∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ *
                ((dotProduct x y : ℤ) : ℂ))) / (B.card : ℂ)‖).card : ℝ) ≤
          (2 : ℝ) ^ ((n : ℝ) * (1 - β + δ)) := by
  classical
  let lam : ℝ := min 1 (δ / 6)
  have hlam0 : 0 < lam := lt_min one_pos (by linarith)
  have hlam1 : lam ≤ 1 := min_le_left _ _
  have h6lam : 6 * lam ≤ δ := by
    have : lam ≤ δ / 6 := min_le_right _ _
    linarith
  obtain ⟨κ, τ, hκ0, _, hκ1, hτ0, hτ1, _, hp1, hHκ, hHτ⟩ := exists_kappa_tau_of_lambda hlam0 hlam1
  let c : ℝ := min (κ * τ / 8) (lam * Real.log 2 / 2)
  have hc_pos : 0 < c := by
    refine lt_min (by positivity) ?_
    exact div_pos (mul_pos hlam0 (Real.log_pos (by norm_num))) (by norm_num)
  refine ⟨c, hc_pos, fun n B hBsub hBcard θ _ ↦ ?_⟩
  have hBposR : (0 : ℝ) < B.card := lt_of_lt_of_le (by positivity) hBcard
  have hBne : B.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hBposR)
  have hrhs_mono : (2 : ℝ) ^ ((n : ℝ) * (1 - β + 6 * lam)) ≤
      (2 : ℝ) ^ ((n : ℝ) * (1 - β + δ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  rcases le_or_gt (lam * (n : ℝ)) 1 with hsmall | hlarge
  · have hempty : ((pmOneFinset n).filter fun x ↦
        2 * Real.exp (-c * (n : ℝ) * Real.sin (4 * Real.pi * θ) ^ 2) <
          ‖(∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ *
            ((dotProduct x y : ℤ) : ℂ))) / (B.card : ℂ)‖) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hlt := (Finset.mem_filter.mp hx).2
      have hle1 := norm_sum_div_card_le_one hBne x θ
      have hsin1 : Real.sin (4 * Real.pi * θ) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      have hexp_ge : (1 : ℝ) ≤ 2 * Real.exp (-c * (n : ℝ) * Real.sin (4 * Real.pi * θ) ^ 2) := by
        have hcn : c * (n : ℝ) * Real.sin (4 * Real.pi * θ) ^ 2 ≤ Real.log 2 := by
          have hc_le : c ≤ lam * Real.log 2 / 2 := min_le_right _ _
          have h1 : c * (n : ℝ) * Real.sin (4 * Real.pi * θ) ^ 2 ≤ c * (n : ℝ) := by
            calc
              c * (n : ℝ) * Real.sin (4 * Real.pi * θ) ^ 2 ≤ c * (n : ℝ) * 1 :=
                  mul_le_mul_of_nonneg_left hsin1 (mul_nonneg hc_pos.le (Nat.cast_nonneg _))
              _ = c * (n : ℝ) := mul_one _
          have h2 : c * (n : ℝ) ≤ (lam * (n : ℝ)) * Real.log 2 / 2 := by
            calc
              c * (n : ℝ) ≤ (lam * Real.log 2 / 2) * (n : ℝ) :=
                  mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg _)
              _ = (lam * (n : ℝ)) * Real.log 2 / 2 := by ring
          have h3 : (lam * (n : ℝ)) * Real.log 2 / 2 ≤ 1 * Real.log 2 / 2 := by
            gcongr
          have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          linarith
        have hneg : -Real.log 2 ≤ -c * (n : ℝ) * Real.sin (4 * Real.pi * θ) ^ 2 := by linarith
        have he := Real.exp_le_exp.mpr hneg
        rw [Real.exp_neg, Real.exp_log (by norm_num)] at he
        linarith
      linarith
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity
  · let Y := uniformFinsetPMF B hBne
    let η : ℝ := 2 * Real.pi * θ
    let BadX := (pmOneFinset n).filter fun x ↦
      (2 : ℝ) ^ (-(lam * n)) ≤
        ((B.filter fun y ↦ ((goodG Y κ η x y).card : ℝ) ≤ τ * n).card : ℝ) / (B.card : ℝ)
    have hBadX_le := card_badX_le hBsub hBne hlam0 hlarge hBcard hκ0 hκ1 hp1 hHκ
      hτ0 hτ1 hHτ η
    have hsub : (pmOneFinset n).filter (fun x ↦
        2 * Real.exp (-c * (n : ℝ) * Real.sin (4 * Real.pi * θ) ^ 2) <
          ‖(∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ *
            ((dotProduct x y : ℤ) : ℂ))) / (B.card : ℂ)‖) ⊆ BadX := by
      intro x hx
      rw [Finset.mem_filter] at hx
      by_contra hxBad
      have hx_good : ((B.filter fun y ↦ ((goodG Y κ η x y).card : ℝ) ≤ τ * n).card : ℝ) /
          (B.card : ℝ) < (2 : ℝ) ^ (-(lam * n)) := by
        rw [Finset.mem_filter, not_and, not_le] at hxBad
        exact hxBad hx.1
      let BadY_x := B.filter fun y ↦ ((goodG Y κ η x y).card : ℝ) ≤ τ * n
      let GoodY_x := B.filter fun y ↦ τ * n < ((goodG Y κ η x y).card : ℝ)
      have hBpart : B = BadY_x ∪ GoodY_x := by
        ext y; simp only [BadY_x, GoodY_x, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hy
          rcases le_or_gt ((goodG Y κ η x y).card : ℝ) (τ * n) with h | h
          · exact Or.inl ⟨hy, h⟩
          · exact Or.inr ⟨hy, h⟩
        · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
      have hBdisj : Disjoint BadY_x GoodY_x := Finset.disjoint_left.mpr fun y hy1 hy2 ↦ by
        linarith [(Finset.mem_filter.mp hy1).2, (Finset.mem_filter.mp hy2).2]
      have hfourier := norm_expect_exp_le_sqrt_expect_exp_neg_sum (fun i ↦ (x i : ℝ)) Y
        (uniformFinsetPMF_support_subset hBne hBsub) η
      dsimp only [Y, η] at hfourier
      have hnorm_eq := norm_sum_div_card_eq_norm_expect_uniform hBsub hBne x θ
      have hcoe : (2 * Real.pi * (θ : ℂ)) = ((2 * Real.pi * θ : ℝ) : ℂ) := by push_cast; rfl
      rw [← hcoe, ← hnorm_eq] at hfourier
      let term : (Fin n → ℤ) → ℝ := fun y ↦ Real.exp (-∑ j : Fin n,
        condMinProb Y j y * Real.sin (condPhase Y η (fun i ↦ (x i : ℝ)) j y +
          (x j : ℝ) * η) ^ 2)
      have hterm_le1 : ∀ y : Fin n → ℤ, term y ≤ 1 := fun y ↦ by
        refine Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun j _ ↦ ?_))
        exact mul_nonneg (condMinProb_nonneg Y j y) (sq_nonneg _)
      have hterm_good : ∀ y ∈ GoodY_x,
          term y ≤ Real.exp (-(κ * τ * (n : ℝ) * Real.sin (4 * Real.pi * θ) ^ 2 / 4)) := by
        intro y hy
        refine Real.exp_le_exp.mpr (neg_le_neg ?_)
        have hy_gt : τ * (n : ℝ) < ((goodG Y κ η x y).card : ℝ) := (Finset.mem_filter.mp hy).2
        have hsum_sub : ∑ j ∈ goodG Y κ η x y,
              condMinProb Y j y * Real.sin (condPhase Y η (fun i ↦ (x i : ℝ)) j y +
                (x j : ℝ) * η) ^ 2 ≤
            ∑ j : Fin n, condMinProb Y j y * Real.sin (condPhase Y η (fun i ↦ (x i : ℝ)) j y +
              (x j : ℝ) * η) ^ 2 := by
          refine Finset.sum_le_univ_sum_of_nonneg fun j ↦ ?_
          exact mul_nonneg (condMinProb_nonneg Y j y) (sq_nonneg _)
        have hterm_ge : ∀ j ∈ goodG Y κ η x y,
            κ * (Real.sin (4 * Real.pi * θ) ^ 2 / 4) ≤
              condMinProb Y j y * Real.sin (condPhase Y η (fun i ↦ (x i : ℝ)) j y +
                (x j : ℝ) * η) ^ 2 := by
          intro j hj
          rw [mem_goodG_iff, mem_goodJ_iff] at hj
          have h2η : 2 * η = 4 * Real.pi * θ := by dsimp [η]; ring
          rw [h2η] at hj
          exact mul_le_mul hj.1 hj.2 (by positivity) (condMinProb_nonneg Y j y)
        calc
          κ * τ * (n : ℝ) * Real.sin (4 * Real.pi * θ) ^ 2 / 4
            = (τ * (n : ℝ)) * (κ * (Real.sin (4 * Real.pi * θ) ^ 2 / 4)) := by ring
          _ ≤ ((goodG Y κ η x y).card : ℝ) * (κ * (Real.sin (4 * Real.pi * θ) ^ 2 / 4)) := by
              gcongr
          _ = ∑ _j ∈ goodG Y κ η x y, κ * (Real.sin (4 * Real.pi * θ) ^ 2 / 4) := by
              simp [nsmul_eq_mul]
          _ ≤ ∑ j ∈ goodG Y κ η x y,
                condMinProb Y j y * Real.sin (condPhase Y η (fun i ↦ (x i : ℝ)) j y +
                  (x j : ℝ) * η) ^ 2 := Finset.sum_le_sum hterm_ge
          _ ≤ ∑ j : Fin n, condMinProb Y j y * Real.sin (condPhase Y η (fun i ↦ (x i : ℝ)) j y +
                (x j : ℝ) * η) ^ 2 := hsum_sub
      have hsplit_sum :
          ∑ y ∈ pmOneFinset n, (Y y).toReal * term y =
            (∑ y ∈ BadY_x, (B.card : ℝ)⁻¹ * term y) +
              ∑ y ∈ GoodY_x, (B.card : ℝ)⁻¹ * term y := by
        have hsub_sum : ∑ y ∈ pmOneFinset n, (Y y).toReal * term y =
            ∑ y ∈ B, (B.card : ℝ)⁻¹ * term y := by
          rw [← Finset.sum_subset hBsub]
          · refine Finset.sum_congr rfl fun y hy ↦ ?_
            rw [uniformFinsetPMF_toReal hBne y]
            simp only [hy, ↓reduceIte]
          · intro y _ hyB
            rw [uniformFinsetPMF_toReal hBne y]
            simp only [hyB, ↓reduceIte, zero_mul]
        rw [hsub_sum]
        have hsp : ∑ y ∈ B, (B.card : ℝ)⁻¹ * term y =
            (∑ y ∈ BadY_x, (B.card : ℝ)⁻¹ * term y) + ∑ y ∈ GoodY_x, (B.card : ℝ)⁻¹ * term y := by
          rw [← Finset.sum_union hBdisj, ← hBpart]
        exact hsp
      have hbad_bd : ∑ y ∈ BadY_x, (B.card : ℝ)⁻¹ * term y ≤ (2 : ℝ) ^ (-(lam * n)) := by
        calc
          ∑ y ∈ BadY_x, (B.card : ℝ)⁻¹ * term y ≤ ∑ _y ∈ BadY_x, (B.card : ℝ)⁻¹ * 1 :=
              Finset.sum_le_sum fun y _ ↦
                mul_le_mul_of_nonneg_left (hterm_le1 y) (inv_nonneg.mpr hBposR.le)
          _ = (BadY_x.card : ℝ) / (B.card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← div_eq_mul_inv]
          _ ≤ (2 : ℝ) ^ (-(lam * n)) := hx_good.le
      have hgood_bd : ∑ y ∈ GoodY_x, (B.card : ℝ)⁻¹ * term y ≤
          Real.exp (-(κ * τ * (n : ℝ) * Real.sin (4 * Real.pi * θ) ^ 2 / 4)) := by
        have hG_le_B : (GoodY_x.card : ℝ) ≤ (B.card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        calc
          ∑ y ∈ GoodY_x, (B.card : ℝ)⁻¹ * term y
            ≤ ∑ _y ∈ GoodY_x, (B.card : ℝ)⁻¹ *
                Real.exp (-(κ * τ * (n : ℝ) * Real.sin (4 * Real.pi * θ) ^ 2 / 4)) :=
                Finset.sum_le_sum fun y hy ↦
                  mul_le_mul_of_nonneg_left (hterm_good y hy) (inv_nonneg.mpr hBposR.le)
          _ = ((GoodY_x.card : ℝ) / (B.card : ℝ)) *
                Real.exp (-(κ * τ * (n : ℝ) * Real.sin (4 * Real.pi * θ) ^ 2 / 4)) := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ 1 * Real.exp (-(κ * τ * (n : ℝ) * Real.sin (4 * Real.pi * θ) ^ 2 / 4)) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              exact (div_le_one hBposR).mpr hG_le_B
          _ = Real.exp (-(κ * τ * (n : ℝ) * Real.sin (4 * Real.pi * θ) ^ 2 / 4)) := one_mul _
      have hsqrt_le : ‖(∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ *
            ((dotProduct x y : ℤ) : ℂ))) / (B.card : ℂ)‖ ≤
          Real.sqrt (Real.exp (-(κ * τ * (n : ℝ) * Real.sin (4 * Real.pi * θ) ^ 2 / 4))) +
            Real.sqrt ((2 : ℝ) ^ (-(lam * n))) := by
        let a₁ := Real.exp (-(κ * τ * (n : ℝ) * Real.sin (4 * Real.pi * θ) ^ 2 / 4))
        let a₂ : ℝ := (2 : ℝ) ^ (-(lam * n))
        have ha₁ : 0 ≤ a₁ := (Real.exp_pos _).le
        have ha₂ : 0 ≤ a₂ := by positivity
        have hadd_sq : Real.sqrt (a₁ + a₂) ≤ Real.sqrt a₁ + Real.sqrt a₂ := by
          rw [Real.sqrt_le_iff]
          refine ⟨by positivity, ?_⟩
          nlinarith [Real.sqrt_nonneg a₁, Real.sqrt_nonneg a₂,
            Real.mul_self_sqrt ha₁, Real.mul_self_sqrt ha₂]
        calc
          ‖(∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ *
              ((dotProduct x y : ℤ) : ℂ))) / (B.card : ℂ)‖
            ≤ Real.sqrt (∑ y ∈ pmOneFinset n, (Y y).toReal * term y) := hfourier
          _ ≤ Real.sqrt (a₁ + a₂) := by
              refine Real.sqrt_le_sqrt ?_
              rw [hsplit_sum]
              linarith
          _ ≤ Real.sqrt a₁ + Real.sqrt a₂ := hadd_sq
      have hs1 : Real.sqrt (Real.exp (-(κ * τ * (n : ℝ) * Real.sin (4 * Real.pi * θ) ^ 2 / 4))) ≤
          Real.exp (-c * (n : ℝ) * Real.sin (4 * Real.pi * θ) ^ 2) := by
        rw [Real.sqrt_le_iff]
        refine ⟨(Real.exp_pos _).le, ?_⟩
        rw [← Real.exp_nat_mul]
        push_cast
        refine Real.exp_le_exp.mpr ?_
        have hc1 : c ≤ κ * τ / 8 := min_le_left _ _
        have hle : c * (n : ℝ) * Real.sin (4 * Real.pi * θ) ^ 2 ≤
            (κ * τ / 8) * (n : ℝ) * Real.sin (4 * Real.pi * θ) ^ 2 := by
          gcongr
        linarith
      have hs2 : Real.sqrt ((2 : ℝ) ^ (-(lam * n))) ≤
          Real.exp (-c * (n : ℝ) * Real.sin (4 * Real.pi * θ) ^ 2) := by
        have h2exp : (2 : ℝ) ^ (-(lam * n)) = Real.exp (-(lam * Real.log 2 * (n : ℝ))) := by
          rw [Real.rpow_def_of_pos (by norm_num)]
          congr 1; ring
        rw [h2exp, Real.sqrt_le_iff]
        refine ⟨(Real.exp_pos _).le, ?_⟩
        rw [← Real.exp_nat_mul]
        push_cast
        refine Real.exp_le_exp.mpr ?_
        have hc2 : c ≤ lam * Real.log 2 / 2 := min_le_right _ _
        have hsin1 : Real.sin (4 * Real.pi * θ) ^ 2 ≤ 1 := Real.sin_sq_le_one _
        have hle1 : c * (n : ℝ) * Real.sin (4 * Real.pi * θ) ^ 2 ≤ c * (n : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hsin1 (mul_nonneg hc_pos.le (Nat.cast_nonneg _))
        have hle2 : c * (n : ℝ) ≤ (lam * Real.log 2 / 2) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hc2 (Nat.cast_nonneg _)
        linarith
      linarith [hx.2]
    have hcard_le : (((pmOneFinset n).filter fun x ↦
          2 * Real.exp (-c * (n : ℝ) * Real.sin (4 * Real.pi * θ) ^ 2) <
            ‖(∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ *
              ((dotProduct x y : ℤ) : ℂ))) / (B.card : ℂ)‖).card : ℝ) ≤
        (BadX.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hcard_le.trans (hBadX_le.trans hrhs_mono)

end HypercubeFourierTheorem

section HypercubeMainTheorem

private lemma integral_exp_neg_mul_sin_sq_le {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    ∫ θ in (0 : ℝ)..1, Real.exp (-c * (n : ℝ) * Real.sin (4 * Real.pi * θ) ^ 2) ≤
      8 * Real.sqrt (Real.pi / (16 * c)) / Real.sqrt (n : ℝ) := by
  let g : ℝ → ℝ := fun θ ↦ Real.exp (-c * (n : ℝ) * Real.sin (4 * Real.pi * θ) ^ 2)
  have hg_cont : Continuous g := by fun_prop
  have hg_half : ∀ θ : ℝ, g (θ + 1 / 2) = g θ := fun θ ↦ by
    dsimp [g]
    have harg : 4 * Real.pi * (θ + 1 / 2) = 4 * Real.pi * θ + 2 * Real.pi := by ring
    rw [harg, Real.sin_add_two_pi]
  have hg_quarter : ∀ θ : ℝ, g (θ + 1 / 4) = g θ := fun θ ↦ by
    dsimp [g]
    have harg : 4 * Real.pi * (θ + 1 / 4) = 4 * Real.pi * θ + Real.pi := by ring
    rw [harg, Real.sin_add_pi, neg_sq]
  have hg_refl : ∀ θ : ℝ, g (1 / 4 - θ) = g θ := fun θ ↦ by
    dsimp [g]
    have harg : 4 * Real.pi * (1 / 4 - θ) = Real.pi - 4 * Real.pi * θ := by ring
    rw [harg, Real.sin_pi_sub]
  have hi1 : ∫ θ in (0 : ℝ)..1, g θ = 2 * ∫ θ in (0 : ℝ)..(1 / 2), g θ := by
    have hadj := (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) 0 (1 / 2))
      (hg_cont.intervalIntegrable (μ := volume) (1 / 2) 1)).symm
    have hshift : ∫ θ in (1 / 2 : ℝ)..1, g θ = ∫ θ in (0 : ℝ)..(1 / 2), g θ := by
      have h := intervalIntegral.integral_comp_add_right g (1 / 2) (a := 0) (b := 1 / 2)
      simp only [zero_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun θ _ ↦ hg_half θ
    linarith
  have hi2 : ∫ θ in (0 : ℝ)..(1 / 2), g θ = 2 * ∫ θ in (0 : ℝ)..(1 / 4), g θ := by
    have hadj := (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) 0 (1 / 4))
      (hg_cont.intervalIntegrable (μ := volume) (1 / 4) (1 / 2))).symm
    have hshift : ∫ θ in (1 / 4 : ℝ)..(1 / 2), g θ = ∫ θ in (0 : ℝ)..(1 / 4), g θ := by
      have h := intervalIntegral.integral_comp_add_right g (1 / 4) (a := 0) (b := 1 / 4)
      simp only [zero_add, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun θ _ ↦ hg_quarter θ
    linarith
  have hi3 : ∫ θ in (0 : ℝ)..(1 / 4), g θ = 2 * ∫ θ in (0 : ℝ)..(1 / 8), g θ := by
    have hadj := (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) 0 (1 / 8))
      (hg_cont.intervalIntegrable (μ := volume) (1 / 8) (1 / 4))).symm
    have href : ∫ θ in (1 / 8 : ℝ)..(1 / 4), g θ = ∫ θ in (0 : ℝ)..(1 / 8), g θ := by
      have h := intervalIntegral.integral_comp_sub_left g (1 / 4) (a := 0) (b := 1 / 8)
      simp only [sub_zero, show (1 / 4 : ℝ) - 1 / 8 = 1 / 8 by norm_num] at h
      rw [← h]
      refine intervalIntegral.integral_congr fun θ _ ↦ hg_refl θ
    linarith
  have hi8 : ∫ θ in (0 : ℝ)..1, g θ = 8 * ∫ θ in (0 : ℝ)..(1 / 8), g θ := by linarith
  let h : ℝ → ℝ := fun θ ↦ Real.exp (-(16 * c * (n : ℝ)) * θ ^ 2)
  have hh_cont : Continuous h := by fun_prop
  have hmono : ∫ θ in (0 : ℝ)..(1 / 8), g θ ≤ ∫ θ in (0 : ℝ)..(1 / 8), h θ := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      (hg_cont.intervalIntegrable 0 (1 / 8)) (hh_cont.intervalIntegrable 0 (1 / 8)) ?_
    intro θ ⟨hθ0, hθ1⟩
    refine Real.exp_le_exp.mpr ?_
    have h4pi0 : 0 ≤ 4 * Real.pi * θ := by positivity
    have h4pi1 : 4 * Real.pi * θ ≤ Real.pi / 2 := by nlinarith [Real.pi_pos, hθ1]
    have hsin_ge : 8 * θ ≤ Real.sin (4 * Real.pi * θ) := by
      have hm := Real.mul_le_sin h4pi0 h4pi1
      have hpi : 2 / Real.pi * (4 * Real.pi * θ) = 8 * θ := by
        have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp
        ring
      linarith
    have hsq : 64 * θ ^ 2 ≤ Real.sin (4 * Real.pi * θ) ^ 2 := by
      have hsq' : (8 * θ) ^ 2 ≤ Real.sin (4 * Real.pi * θ) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hsin_ge 2
      linarith
    have h16 : 16 * θ ^ 2 ≤ Real.sin (4 * Real.pi * θ) ^ 2 := by nlinarith [sq_nonneg θ]
    have hn0 : (0 : ℝ) ≤ c * (n : ℝ) := mul_nonneg hc.le (Nat.cast_nonneg _)
    calc
      -c * (n : ℝ) * Real.sin (4 * Real.pi * θ) ^ 2
        = -(c * (n : ℝ) * Real.sin (4 * Real.pi * θ) ^ 2) := by ring
      _ ≤ -(c * (n : ℝ) * (16 * θ ^ 2)) := neg_le_neg (mul_le_mul_of_nonneg_left h16 hn0)
      _ = -(16 * c * (n : ℝ)) * θ ^ 2 := by ring
  have hpos_b : 0 < 16 * c * (n : ℝ) := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hset : ∫ θ in (0 : ℝ)..(1 / 8), h θ ≤ ∫ θ : ℝ, h θ := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact MeasureTheory.setIntegral_le_integral (integrable_exp_neg_mul_sq hpos_b)
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  have hgauss : ∫ θ : ℝ, h θ = Real.sqrt (Real.pi / (16 * c)) / Real.sqrt (n : ℝ) := by
    change ∫ θ : ℝ, Real.exp (-(16 * c * (n : ℝ)) * θ ^ 2) = _
    rw [integral_gaussian]
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hdiv : Real.pi / (16 * c * (n : ℝ)) = (Real.pi / (16 * c)) / (n : ℝ) := by ring
    rw [hdiv, Real.sqrt_div (div_nonneg Real.pi_pos.le (by positivity))]
  calc
    ∫ θ in (0 : ℝ)..1, g θ = 8 * ∫ θ in (0 : ℝ)..(1 / 8), g θ := hi8
    _ ≤ 8 * ∫ θ in (0 : ℝ)..(1 / 8), h θ := by linarith
    _ ≤ 8 * ∫ θ : ℝ, h θ := by linarith
    _ = 8 * Real.sqrt (Real.pi / (16 * c)) / Real.sqrt (n : ℝ) := by rw [hgauss]; ring

/-- **Main hypercube anti-concentration theorem (Theorem 1)**: for every `δ > 0` and `β : ℝ`,
there exists `C > 0` such that for every `n ≥ 1` and every `B ⊆ pmOneFinset n` with
`2^{β n} ≤ B.card`, all but at most `2^{n(1 - β + δ)}` directions `x ∈ pmOneCube n` satisfy
`Pr_{Y ∈ B}[⟨x, Y⟩ = k] ≤ C / √n` for every `k : ℤ`. -/
theorem thm_main (β : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (B : Finset (Fin n → ℤ)),
      B ⊆ pmOneFinset n → (2 : ℝ) ^ (β * (n : ℝ)) ≤ (B.card : ℝ) →
      ((({x ∈ pmOneCube n | ∃ k : ℤ, C / Real.sqrt (n : ℝ) <
          ((B.filter fun y ↦ dotProduct x y = k).card : ℝ) / (B.card : ℝ)}).ncard : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) * (1 - β + δ)) := by
  classical
  obtain ⟨c, hc_pos, htech⟩ := thm_tech_repaired β (half_pos hδ)
  let a : ℝ := (δ / 2) * Real.log 2
  have ha_pos : 0 < a := mul_pos (half_pos hδ) (Real.log_pos (by norm_num))
  let I : ℝ := 8 * Real.sqrt (Real.pi / (16 * c))
  have hI_nonneg : 0 ≤ I := by positivity
  let C : ℝ := 1 / a + 2 * I
  have hC_pos : 0 < C := add_pos_of_pos_of_nonneg (div_pos one_pos ha_pos) (by positivity)
  refine ⟨C, hC_pos, fun n hn B hBsub hBcard ↦ ?_⟩
  let A_set (θ : ℝ) (x : Fin n → ℤ) : Prop :=
    2 * Real.exp (-c * (n : ℝ) * Real.sin (4 * Real.pi * θ) ^ 2) <
      ‖(∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ *
        ((dotProduct x y : ℤ) : ℂ))) / (B.card : ℂ)‖
  let badInd (x : Fin n → ℤ) (θ : ℝ) : ℝ := if A_set θ x then 1 else 0
  have hmeas_ind : ∀ x : Fin n → ℤ, Measurable (badInd x) := by
    intro x
    have hf1 : Continuous fun θ : ℝ ↦
        2 * Real.exp (-c * (n : ℝ) * Real.sin (4 * Real.pi * θ) ^ 2) := by fun_prop
    have hf2 : Continuous fun θ : ℝ ↦
        ‖(∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ *
          ((dotProduct x y : ℤ) : ℂ))) / (B.card : ℂ)‖ := by fun_prop
    exact Measurable.ite (measurableSet_lt hf1.measurable hf2.measurable)
      measurable_const measurable_const
  have hint_ind : ∀ x : Fin n → ℤ, IntervalIntegrable (badInd x) volume 0 1 := by
    intro x
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
      (hmeas_ind x).aestronglyMeasurable ?_
    refine Eventually.of_forall fun θ ↦ ?_
    dsimp [badInd]
    split_ifs <;> norm_num
  have hsum_ind :
      ∑ x ∈ pmOneFinset n, ∫ θ in (0 : ℝ)..1, badInd x θ ≤
        (2 : ℝ) ^ ((n : ℝ) * (1 - β + δ / 2)) := by
    rw [← intervalIntegral.integral_finsetSum (fun x _ ↦ hint_ind x)]
    have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        ∑ x ∈ pmOneFinset n, badInd x θ ≤ (2 : ℝ) ^ ((n : ℝ) * (1 - β + δ / 2)) := by
      intro θ hθ
      have hcard_eq : ∑ x ∈ pmOneFinset n, badInd x θ =
          (((pmOneFinset n).filter fun x ↦ A_set θ x).card : ℝ) := by
        dsimp [badInd]
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
          mul_one, mul_zero, add_zero]
      rw [hcard_eq]
      exact htech n B hBsub hBcard θ hθ
    have hpt' : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        (∑ x ∈ pmOneFinset n, badInd x) θ ≤ (2 : ℝ) ^ ((n : ℝ) * (1 - β + δ / 2)) := fun θ hθ ↦ by
      rw [Finset.sum_apply]
      exact hpt θ hθ
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (IntervalIntegrable.sum (pmOneFinset n) fun x _ ↦ hint_ind x)
      (intervalIntegrable_const (c := (2 : ℝ) ^ ((n : ℝ) * (1 - β + δ / 2)))) hpt'
    simpa only [Finset.sum_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      one_mul] using hmono
  let BadX := (pmOneFinset n).filter fun x ↦
    (2 : ℝ) ^ (-(δ / 2 * (n : ℝ))) < ∫ θ in (0 : ℝ)..1, badInd x θ
  have hBadX_le : (BadX.card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (1 - β + δ)) := by
    have hmarkov : (BadX.card : ℝ) * (2 : ℝ) ^ (-(δ / 2 * (n : ℝ))) ≤
        (2 : ℝ) ^ ((n : ℝ) * (1 - β + δ / 2)) := by
      calc
        (BadX.card : ℝ) * (2 : ℝ) ^ (-(δ / 2 * (n : ℝ)))
          = ∑ _x ∈ BadX, (2 : ℝ) ^ (-(δ / 2 * (n : ℝ))) := by simp [nsmul_eq_mul]
        _ ≤ ∑ x ∈ BadX, ∫ θ in (0 : ℝ)..1, badInd x θ :=
            Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2.le
        _ ≤ ∑ x ∈ pmOneFinset n, ∫ θ in (0 : ℝ)..1, badInd x θ := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
            intro x _ _
            refine intervalIntegral.integral_nonneg (by norm_num) fun θ _ ↦ ?_
            dsimp [badInd]; split_ifs <;> norm_num
        _ ≤ (2 : ℝ) ^ ((n : ℝ) * (1 - β + δ / 2)) := hsum_ind
    calc
      (BadX.card : ℝ)
        = (2 : ℝ) ^ (δ / 2 * (n : ℝ)) *
            ((BadX.card : ℝ) * (2 : ℝ) ^ (-(δ / 2 * (n : ℝ)))) := by
            rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (δ / 2 * (n : ℝ))) _, mul_assoc,
              ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ (2 : ℝ) ^ (δ / 2 * (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) * (1 - β + δ / 2)) :=
          mul_le_mul_of_nonneg_left hmarkov (by positivity)
      _ = (2 : ℝ) ^ (δ / 2 * (n : ℝ) + (n : ℝ) * (1 - β + δ / 2)) := by
          rw [← Real.rpow_add (by norm_num)]
      _ = (2 : ℝ) ^ ((n : ℝ) * (1 - β + δ)) := by congr 1; ring
  have hsub : (pmOneFinset n).filter (fun x ↦
      ∃ k : ℤ, C / Real.sqrt (n : ℝ) <
        ((B.filter fun y ↦ dotProduct x y = k).card : ℝ) / (B.card : ℝ)) ⊆ BadX := by
    intro x hx
    rw [Finset.mem_filter] at hx
    by_contra hxBad
    have hx_good : ∫ θ in (0 : ℝ)..1, badInd x θ ≤ (2 : ℝ) ^ (-(δ / 2 * (n : ℝ))) := by
      rw [Finset.mem_filter, not_and, not_lt] at hxBad
      exact hxBad hx.1
    obtain ⟨k, hk⟩ := hx.2
    have hBne : B.Nonempty :=
      Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hBcard))
    have hfour := prob_dotProduct_eq_le_integral B x k
    have hf_cont : Continuous fun θ : ℝ ↦
        ‖(∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ *
          ((dotProduct x y : ℤ) : ℂ))) / (B.card : ℂ)‖ := by fun_prop
    have hg_cont : Continuous fun θ : ℝ ↦
        2 * Real.exp (-c * (n : ℝ) * Real.sin (4 * Real.pi * θ) ^ 2) := by fun_prop
    have hpt_bd : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        ‖(∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ *
          ((dotProduct x y : ℤ) : ℂ))) / (B.card : ℂ)‖ ≤
        badInd x θ + 2 * Real.exp (-c * (n : ℝ) * Real.sin (4 * Real.pi * θ) ^ 2) := by
      intro θ _
      dsimp [badInd]
      split_ifs with hA
      · have hle1 := norm_sum_div_card_le_one hBne x θ
        linarith [Real.exp_pos (-c * (n : ℝ) * Real.sin (4 * Real.pi * θ) ^ 2)]
      · rw [zero_add]
        exact le_of_not_gt hA
    have hint_f : IntervalIntegrable (fun θ : ℝ ↦
        ‖(∑ y ∈ B, Complex.exp (2 * Real.pi * Complex.I * θ *
          ((dotProduct x y : ℤ) : ℂ))) / (B.card : ℂ)‖) volume 0 1 :=
      hf_cont.intervalIntegrable 0 1
    have hint_rhs : IntervalIntegrable (fun θ : ℝ ↦
        badInd x θ + 2 * Real.exp (-c * (n : ℝ) * Real.sin (4 * Real.pi * θ) ^ 2)) volume 0 1 :=
      (hint_ind x).add (hg_cont.intervalIntegrable 0 1)
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      hint_f hint_rhs hpt_bd
    rw [intervalIntegral.integral_add (hint_ind x) (hg_cont.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul] at hmono
    have hgauss := integral_exp_neg_mul_sin_sq_le hc_pos hn
    have hexp_bd : (2 : ℝ) ^ (-(δ / 2 * (n : ℝ))) ≤ (1 / a) / Real.sqrt (n : ℝ) := by
      have h2e : (2 : ℝ) ^ (-(δ / 2 * (n : ℝ))) = Real.exp (-(a * (n : ℝ))) := by
        rw [Real.rpow_def_of_pos (by norm_num)]
        congr 1
        dsimp [a]
        ring
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        rw [Real.sqrt_le_iff]
        exact ⟨hn_pos.le, by nlinarith⟩
      have hadd := Real.add_one_le_exp (a * (n : ℝ))
      have hasqrt : a * Real.sqrt (n : ℝ) ≤ Real.exp (a * (n : ℝ)) := by nlinarith
      rw [h2e, Real.exp_neg, inv_eq_one_div, div_div,
        div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      linarith [hasqrt]
    have hfin : ((B.filter fun y ↦ dotProduct x y = k).card : ℝ) / (B.card : ℝ) ≤
        C / Real.sqrt (n : ℝ) := by
      calc
        ((B.filter fun y ↦ dotProduct x y = k).card : ℝ) / (B.card : ℝ)
          ≤ (∫ θ in (0 : ℝ)..1, badInd x θ) +
              2 * ∫ θ in (0 : ℝ)..1, Real.exp (-c * (n : ℝ) * Real.sin (4 * Real.pi * θ) ^ 2) :=
              hfour.trans hmono
        _ ≤ (2 : ℝ) ^ (-(δ / 2 * (n : ℝ))) + 2 * (I / Real.sqrt (n : ℝ)) := by
              have h2g : 2 * ∫ θ in (0 : ℝ)..1,
                  Real.exp (-c * (n : ℝ) * Real.sin (4 * Real.pi * θ) ^ 2) ≤
                  2 * (I / Real.sqrt (n : ℝ)) := by
                dsimp [I]; linarith
              linarith
        _ ≤ (1 / a) / Real.sqrt (n : ℝ) + 2 * (I / Real.sqrt (n : ℝ)) := by linarith
        _ = C / Real.sqrt (n : ℝ) := by dsimp [C]; ring
    linarith
  have hcoe : {x ∈ pmOneCube n | ∃ k : ℤ, C / Real.sqrt (n : ℝ) <
      ((B.filter fun y ↦ dotProduct x y = k).card : ℝ) / (B.card : ℝ)} =
      (((pmOneFinset n).filter fun x ↦ ∃ k : ℤ, C / Real.sqrt (n : ℝ) <
        ((B.filter fun y ↦ dotProduct x y = k).card : ℝ) / (B.card : ℝ) :
        Finset (Fin n → ℤ)) : Set (Fin n → ℤ)) := by
    ext x
    simp
  rw [hcoe, Set.ncard_coe_finset]
  have hcard_le : (((pmOneFinset n).filter fun x ↦
        ∃ k : ℤ, C / Real.sqrt (n : ℝ) <
          ((B.filter fun y ↦ dotProduct x y = k).card : ℝ) / (B.card : ℝ)).card : ℝ) ≤
      (BadX.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hcard_le.trans hBadX_le

end HypercubeMainTheorem

end Papers.arxiv_1811_06510
