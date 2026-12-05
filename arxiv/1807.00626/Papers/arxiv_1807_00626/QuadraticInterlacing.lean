/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zilin Jiang, Amir Yehudayoff, "An
   isoperimetric inequality for Hamming balls and local expansion in hypercubes",
   arXiv:1807.00626 (v3), https://arxiv.org/abs/1807.00626 (DOI: https://doi.org/10.37236/9860).
   Original paper copyright (c) 2018-2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Positivity

/-!
# Quadratic Root Interlacing and Local Expansion Inequalities

Formalization of the monic quadratic root-interlacing criterion and the Appendix B constant
inequalities from Zilin Jiang and Amir Yehudayoff, *An isoperimetric inequality for Hamming balls
and local expansion in hypercubes* (`arXiv:1807.00626v3`, `iso_ball.tex`).

## Main declarations

- `Papers.arxiv_1807_00626.quadratic_root_interlace`: root interlacing for two monic real quadratic
  polynomials from `(C₁ - C₂) ^ 2 + (B₁ - B₂) * (B₁ * C₂ - B₂ * C₁) < 0`.
- `Papers.arxiv_1807_00626.exists_roots_monic_quadratic_neg_pos`: existence and ordering
  `x⁻ < 0 < x⁺ < xStar` for roots of a monic real quadratic negative at `0` and positive at
  `xStar > 0`.
- `Papers.arxiv_1807_00626.exists_roots_monic_quadratic_pos_neg`: existence and ordering
  `0 < x⁻ < xStar < x⁺` for roots of a monic real quadratic positive at `0` and negative at
  `xStar > 0`.
- `Papers.arxiv_1807_00626.localExpansion_c_lt_c0`: strict inequality `c < c₀` for the induction
  constants.
- `Papers.arxiv_1807_00626.localExpansion_denom_pos`: positivity of `(r + s) * c₀ - s * c`.
- `Papers.arxiv_1807_00626.localExpansion_factor_pos`: positivity of `(t + r) / (r * c) - 1 / c₀`.
- `Papers.arxiv_1807_00626.localExpansion_alpha_const_lt`: strict ratio inequality
  `(r * c₀ - t) / ((r + s) * c₀ - s * c) < (t + r) / (s * c)` for `2 ≤ r ≤ s`.
- `Papers.arxiv_1807_00626.localExpansion_discriminant_lt`: strict quadratic-discriminant
  inequality in `c`, `c₀`, and `t` for `2 ≤ r ≤ s`.

## Source correspondence

From `iso_ball.tex` (`arXiv:1807.00626v3`):

- Proposition 8 (lines 426–428, proof lines 430–436): `quadratic_root_interlace`
  (omitting the geometrically natural but mathematically unused ordering assumptions
  `x₁⁻ < x₂⁻` and `x₁⁺ < x₂⁺`).
- Section 3, Claim 2 proof root existence (line 662):
  `exists_roots_monic_quadratic_neg_pos`, `exists_roots_monic_quadratic_pos_neg`.
- Eq. (10) (`c < c₀`, lines 494–496): `localExpansion_c_lt_c0`.
- Positivity of `(r + s) * c₀ - s * c` (line 594) and `(t + r) / (r * c) - 1 / c₀`
  (lines 680–685): `localExpansion_denom_pos`, `localExpansion_factor_pos`.
- Eq. (17) (lines 599–601) and Appendix B (lines 840–869): `localExpansion_alpha_const_lt`.
- Eq. (18) (lines 692–694) and Appendix B (lines 871–902): `localExpansion_discriminant_lt`
  (proved directly via algebraic reduction and the strict `c < c₀` bound
  `2 / (c ^ 2 + c₀ ^ 2) < 1 / (c * c₀)`).
-/

public section

namespace Papers.arxiv_1807_00626

section QuadraticInterlacing

open Polynomial

private lemma eval_monic_quadratic (B c x : ℝ) :
    (X ^ 2 + C B * X + C c).eval x = x ^ 2 + B * x + c := by
  simp

private lemma monic_quadratic_eq_mul_of_roots {B c r₁ r₂ : ℝ} (h : r₁ < r₂)
    (hr₁ : (X ^ 2 + C B * X + C c).IsRoot r₁)
    (hr₂ : (X ^ 2 + C B * X + C c).IsRoot r₂) (x : ℝ) :
    x ^ 2 + B * x + c = (x - r₁) * (x - r₂) := by
  rw [IsRoot.def, eval_monic_quadratic] at hr₁ hr₂
  have hdiff : (r₁ - r₂) * (r₁ + r₂ + B) = 0 := by linarith [sq r₁, sq r₂]
  have hB : B = -(r₁ + r₂) := by
    have hne : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr h.ne
    linarith [(mul_eq_zero.mp hdiff).resolve_left hne]
  have hc : c = r₁ * r₂ := by nlinarith
  rw [hB, hc]
  ring

/-- If two monic real quadratics `X ^ 2 + C B₁ * X + C C₁` and `X ^ 2 + C B₂ * X + C C₂` have
distinct real roots `x₁m < x₁p` and `x₂m < x₂p` respectively, and satisfy
`(C₁ - C₂) ^ 2 + (B₁ - B₂) * (B₁ * C₂ - B₂ * C₁) < 0`, then `x₂m < x₁p`. -/
theorem quadratic_root_interlace {B₁ C₁ B₂ C₂ x₁m x₁p x₂m x₂p : ℝ}
    (h₁ : x₁m < x₁p)
    (hr₁m : (X ^ 2 + C B₁ * X + C C₁).IsRoot x₁m)
    (hr₁p : (X ^ 2 + C B₁ * X + C C₁).IsRoot x₁p)
    (h₂ : x₂m < x₂p)
    (hr₂m : (X ^ 2 + C B₂ * X + C C₂).IsRoot x₂m)
    (hr₂p : (X ^ 2 + C B₂ * X + C C₂).IsRoot x₂p)
    (hcond : (C₁ - C₂) ^ 2 + (B₁ - B₂) * (B₁ * C₂ - B₂ * C₁) < 0) :
    x₂m < x₁p := by
  have hB_ne : B₁ - B₂ ≠ 0 := by
    intro h0
    have hsq : 0 ≤ (C₁ - C₂) ^ 2 := sq_nonneg _
    rw [h0, zero_mul, add_zero] at hcond
    linarith
  let x₀ : ℝ := -(C₁ - C₂) / (B₁ - B₂)
  have hp1_neg : x₀ ^ 2 + B₁ * x₀ + C₁ < 0 := by
    have hid : x₀ ^ 2 + B₁ * x₀ + C₁ =
        ((C₁ - C₂) ^ 2 + (B₁ - B₂) * (B₁ * C₂ - B₂ * C₁)) / (B₁ - B₂) ^ 2 := by
      dsimp only [x₀]
      field_simp
      ring
    rw [hid]
    exact div_neg_of_neg_of_pos hcond (sq_pos_of_ne_zero hB_ne)
  have hp2_eq : x₀ ^ 2 + B₂ * x₀ + C₂ = x₀ ^ 2 + B₁ * x₀ + C₁ := by
    have hlin : (B₁ - B₂) * x₀ + (C₁ - C₂) = 0 := by
      dsimp only [x₀]
      field_simp
      ring
    linarith
  have hprod1 : (x₀ - x₁m) * (x₀ - x₁p) < 0 := by
    rwa [← monic_quadratic_eq_mul_of_roots h₁ hr₁m hr₁p x₀]
  have hprod2 : (x₀ - x₂m) * (x₀ - x₂p) < 0 := by
    rw [← monic_quadratic_eq_mul_of_roots h₂ hr₂m hr₂p x₀, hp2_eq]
    exact hp1_neg
  have hx0_lt : x₀ < x₁p := by
    by_contra hle
    have hge : x₁p ≤ x₀ := not_lt.mp hle
    nlinarith
  have hx2_lt : x₂m < x₀ := by
    by_contra hle
    have hge : x₀ ≤ x₂m := not_lt.mp hle
    nlinarith
  exact lt_trans hx2_lt hx0_lt

/-- A monic real quadratic polynomial that is negative at `0` and positive at `xStar > 0` has two
roots `xm` and `xp` satisfying `xm < 0 < xp < xStar`. -/
theorem exists_roots_monic_quadratic_neg_pos {B c xStar : ℝ}
    (hxStar : 0 < xStar)
    (h0 : (X ^ 2 + C B * X + C c).eval 0 < 0)
    (hx : 0 < (X ^ 2 + C B * X + C c).eval xStar) :
    ∃ xm xp : ℝ, xm < 0 ∧ 0 < xp ∧ xp < xStar ∧
      (X ^ 2 + C B * X + C c).IsRoot xm ∧ (X ^ 2 + C B * X + C c).IsRoot xp := by
  rw [eval_monic_quadratic] at h0 hx
  have hc : c < 0 := by linarith
  let d : ℝ := B ^ 2 - 4 * c
  have hd : 0 < d := by dsimp only [d]; nlinarith [sq_nonneg B]
  let xm : ℝ := (-B - Real.sqrt d) / 2
  let xp : ℝ := (-B + Real.sqrt d) / 2
  have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd.le
  have hrm : (X ^ 2 + C B * X + C c).IsRoot xm := by
    rw [IsRoot.def, eval_monic_quadratic]
    dsimp only [xm]
    calc
      ((-B - Real.sqrt d) / 2) ^ 2 + B * ((-B - Real.sqrt d) / 2) + c
          = (Real.sqrt d ^ 2 - d) / 4 := by dsimp only [d]; ring
      _ = 0 := by rw [hsq]; ring
  have hrp : (X ^ 2 + C B * X + C c).IsRoot xp := by
    rw [IsRoot.def, eval_monic_quadratic]
    dsimp only [xp]
    calc
      ((-B + Real.sqrt d) / 2) ^ 2 + B * ((-B + Real.sqrt d) / 2) + c
          = (Real.sqrt d ^ 2 - d) / 4 := by dsimp only [d]; ring
      _ = 0 := by rw [hsq]; ring
  have hnegB : -B < Real.sqrt d := by
    apply Real.lt_sqrt_of_sq_lt
    dsimp only [d]
    linarith
  have hposB : B < Real.sqrt d := by
    apply Real.lt_sqrt_of_sq_lt
    dsimp only [d]
    linarith
  have hxm_neg : xm < 0 := by dsimp only [xm]; linarith
  have hxp_pos : 0 < xp := by dsimp only [xp]; linarith
  have hxp_lt : xp < xStar := by
    have hprod : (xStar - xm) * (xStar - xp) = xStar ^ 2 + B * xStar + c := by
      dsimp only [xm, xp]
      calc
        (xStar - (-B - Real.sqrt d) / 2) * (xStar - (-B + Real.sqrt d) / 2)
            = xStar ^ 2 + B * xStar + (B ^ 2 - Real.sqrt d ^ 2) / 4 := by ring
        _ = xStar ^ 2 + B * xStar + c := by rw [hsq]; dsimp only [d]; ring
    have hfac : 0 < xStar - xm := sub_pos.mpr (lt_trans hxm_neg hxStar)
    have hmul : 0 < (xStar - xm) * (xStar - xp) := by linarith
    have hfac2 : 0 < xStar - xp := pos_of_mul_pos_right hmul hfac.le
    linarith
  exact ⟨xm, xp, hxm_neg, hxp_pos, hxp_lt, hrm, hrp⟩

/-- A monic real quadratic polynomial that is positive at `0` and negative at `xStar > 0` has two
roots `xm` and `xp` satisfying `0 < xm < xStar < xp`. -/
theorem exists_roots_monic_quadratic_pos_neg {B c xStar : ℝ}
    (hxStar : 0 < xStar)
    (h0 : 0 < (X ^ 2 + C B * X + C c).eval 0)
    (hx : (X ^ 2 + C B * X + C c).eval xStar < 0) :
    ∃ xm xp : ℝ, 0 < xm ∧ xm < xStar ∧ xStar < xp ∧
      (X ^ 2 + C B * X + C c).IsRoot xm ∧ (X ^ 2 + C B * X + C c).IsRoot xp := by
  rw [eval_monic_quadratic] at h0 hx
  have hc : 0 < c := by linarith
  let d : ℝ := B ^ 2 - 4 * c
  have hbd : (2 * xStar + B) ^ 2 < d := by
    dsimp only [d]
    linarith
  have hd : 0 < d := lt_of_le_of_lt (sq_nonneg _) hbd
  let xm : ℝ := (-B - Real.sqrt d) / 2
  let xp : ℝ := (-B + Real.sqrt d) / 2
  have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd.le
  have hrm : (X ^ 2 + C B * X + C c).IsRoot xm := by
    rw [IsRoot.def, eval_monic_quadratic]
    dsimp only [xm]
    calc
      ((-B - Real.sqrt d) / 2) ^ 2 + B * ((-B - Real.sqrt d) / 2) + c
          = (Real.sqrt d ^ 2 - d) / 4 := by dsimp only [d]; ring
      _ = 0 := by rw [hsq]; ring
  have hrp : (X ^ 2 + C B * X + C c).IsRoot xp := by
    rw [IsRoot.def, eval_monic_quadratic]
    dsimp only [xp]
    calc
      ((-B + Real.sqrt d) / 2) ^ 2 + B * ((-B + Real.sqrt d) / 2) + c
          = (Real.sqrt d ^ 2 - d) / 4 := by dsimp only [d]; ring
      _ = 0 := by rw [hsq]; ring
  have h1 : 2 * xStar + B < Real.sqrt d := Real.lt_sqrt_of_sq_lt hbd
  have h2 : -(2 * xStar + B) < Real.sqrt d := by
    apply Real.lt_sqrt_of_sq_lt
    linarith [hbd]
  have hxStar_lt : xStar < xp := by dsimp only [xp]; linarith
  have hxm_lt : xm < xStar := by dsimp only [xm]; linarith
  have hxp_pos : 0 < xp := lt_trans hxStar hxStar_lt
  have hprod : xm * xp = c := by
    dsimp only [xm, xp]
    calc
      ((-B - Real.sqrt d) / 2) * ((-B + Real.sqrt d) / 2)
          = (B ^ 2 - Real.sqrt d ^ 2) / 4 := by ring
      _ = c := by rw [hsq]; dsimp only [d]; ring
  have hxm_pos : 0 < xm := pos_of_mul_pos_left (hprod ▸ hc) hxp_pos.le
  exact ⟨xm, xp, hxm_pos, hxm_lt, hxStar_lt, hrm, hrp⟩

end QuadraticInterlacing

section LocalExpansionConstants

private lemma localExpansion_c_pos {r s : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) :
    0 < Real.sqrt ((r + s : ℝ) / (r * s)) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  exact Real.sqrt_pos.mpr (div_pos (by positivity) (by positivity))

private lemma localExpansion_c0_pos {r s : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) :
    0 < Real.sqrt (((r + s - 1 : ℕ) : ℝ) / (r * (s - 1 : ℕ))) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hs1 : (0 : ℝ) < (s - 1 : ℕ) := by exact_mod_cast (by omega : 0 < s - 1)
  have h1 : (0 : ℝ) < (r + s - 1 : ℕ) := by exact_mod_cast (by omega : 0 < r + s - 1)
  exact Real.sqrt_pos.mpr (div_pos h1 (mul_pos hr0 hs1))

private lemma localExpansion_c_sq {r s : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) :
    Real.sqrt ((r + s : ℝ) / (r * s)) ^ 2 = ((r : ℝ) + s) / ((r : ℝ) * s) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  rw [Real.sq_sqrt (div_nonneg (by positivity) (by positivity))]

private lemma localExpansion_c0_sq {r s : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) :
    Real.sqrt (((r + s - 1 : ℕ) : ℝ) / (r * (s - 1 : ℕ))) ^ 2 =
      ((r : ℝ) + s - 1) / ((r : ℝ) * (s - 1)) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hs1 : (0 : ℝ) < (s - 1 : ℕ) := by exact_mod_cast (by omega : 0 < s - 1)
  have h1 : 1 ≤ r + s := by omega
  have h2 : 1 ≤ s := by omega
  rw [Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (mul_nonneg hr0.le hs1.le)),
    Nat.cast_sub h1, Nat.cast_sub h2]
  push_cast
  ring

private lemma localExpansion_t_nonneg {r s : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) :
    0 ≤ (s : ℝ) / (r + 1) - (r : ℝ) / (s + 1) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hrs' : (r : ℝ) ≤ s := by exact_mod_cast hrs
  have hr1 : (0 : ℝ) < r + 1 := by linarith
  have hs1 : (0 : ℝ) < s + 1 := by linarith
  rw [sub_nonneg, div_le_div_iff₀ hs1 hr1]
  nlinarith

/-- Strict inequality `c < c₀` between the induction square-root constants for `2 ≤ r ≤ s`. -/
theorem localExpansion_c_lt_c0 {r s : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) :
    Real.sqrt ((r + s : ℝ) / (r * s)) <
      Real.sqrt (((r + s - 1 : ℕ) : ℝ) / (r * (s - 1 : ℕ))) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have h1 : 1 ≤ r + s := by omega
  have h2 : 1 ≤ s := by omega
  have hs2 : 2 ≤ s := by omega
  apply Real.sqrt_lt_sqrt (div_nonneg (by positivity) (by positivity))
  rw [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_add, Nat.cast_one]
  have hr_pos : 0 < (r : ℝ) * s := mul_pos hr0 hs0
  have hrs1_pos : 0 < (r : ℝ) * (s - 1) := by
    have hs_ge2 : (2 : ℝ) ≤ s := by exact_mod_cast hs2
    exact mul_pos hr0 (by linarith)
  rw [div_lt_div_iff₀ hr_pos hrs1_pos]
  nlinarith

/-- Positivity of `(r + s) * c₀ - s * c` for `2 ≤ r ≤ s`. -/
theorem localExpansion_denom_pos {r s : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) :
    0 < (r + s : ℝ) * Real.sqrt (((r + s - 1 : ℕ) : ℝ) / (r * (s - 1 : ℕ))) -
      (s : ℝ) * Real.sqrt ((r + s : ℝ) / (r * s)) := by
  have hc := localExpansion_c_pos hr hrs
  have hlt := localExpansion_c_lt_c0 hr hrs
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hs0 : (0 : ℝ) ≤ s := by exact_mod_cast (Nat.zero_le s)
  nlinarith

/-- Positivity of `(t + r) / (r * c) - 1 / c₀` for `2 ≤ r ≤ s`. -/
theorem localExpansion_factor_pos {r s : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) :
    0 < ((s : ℝ) / (r + 1) - (r : ℝ) / (s + 1) + r) /
        (r * Real.sqrt ((r + s : ℝ) / (r * s))) -
      1 / Real.sqrt (((r + s - 1 : ℕ) : ℝ) / (r * (s - 1 : ℕ))) := by
  have hc := localExpansion_c_pos hr hrs
  have hc0 := localExpansion_c0_pos hr hrs
  have hlt := localExpansion_c_lt_c0 hr hrs
  have ht := localExpansion_t_nonneg hr hrs
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hrc : 0 < (r : ℝ) * Real.sqrt ((r + s : ℝ) / (r * s)) := mul_pos hr0 hc
  rw [sub_pos, div_lt_div_iff₀ hc0 hrc]
  nlinarith

/-- Strict ratio comparison
`((r : ℝ) * c₀ - t) / ((r + s) * c₀ - s * c) < (t + r) / (s * c)` for `2 ≤ r ≤ s`, where
`c = √((r + s) / (r * s))`, `c₀ = √((r + s - 1) / (r * (s - 1)))`, and
`t = s / (r + 1) - r / (s + 1)`. -/
theorem localExpansion_alpha_const_lt {r s : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) :
    ((r : ℝ) * Real.sqrt (((r + s - 1 : ℕ) : ℝ) / (r * (s - 1 : ℕ))) -
        ((s : ℝ) / (r + 1) - (r : ℝ) / (s + 1))) /
      ((r + s : ℝ) * Real.sqrt (((r + s - 1 : ℕ) : ℝ) / (r * (s - 1 : ℕ))) -
        (s : ℝ) * Real.sqrt ((r + s : ℝ) / (r * s))) <
      ((s : ℝ) / (r + 1) - (r : ℝ) / (s + 1) + r) /
        ((s : ℝ) * Real.sqrt ((r + s : ℝ) / (r * s))) := by
  let c : ℝ := Real.sqrt ((r + s : ℝ) / (r * s))
  let c₀ : ℝ := Real.sqrt (((r + s - 1 : ℕ) : ℝ) / (r * (s - 1 : ℕ)))
  let t : ℝ := (s : ℝ) / (r + 1) - (r : ℝ) / (s + 1)
  have hc : 0 < c := localExpansion_c_pos hr hrs
  have hc0 : 0 < c₀ := localExpansion_c0_pos hr hrs
  have hlt : c < c₀ := localExpansion_c_lt_c0 hr hrs
  have ht : 0 ≤ t := localExpansion_t_nonneg hr hrs
  have hden : 0 < (r + s : ℝ) * c₀ - s * c := localExpansion_denom_pos hr hrs
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hsc : 0 < (s : ℝ) * c := mul_pos hs0 hc
  rw [div_lt_div_iff₀ hden hsc]
  have hstep1 : (r : ℝ) * s * c * (c₀ + 1) < (r : ℝ) * s * c₀ * (c + 1) := by
    have hcc0 : c * (c₀ + 1) < c₀ * (c + 1) := by linarith
    simpa only [mul_assoc] using mul_lt_mul_of_pos_left hcc0 (mul_pos hr0 hs0)
  have hpoly : (r : ℝ) * s * (c + 1) ≤ (t + r) * (r + s) := by
    have hsq_le : (r * s * c) ^ 2 ≤ (t * (r + s) + r ^ 2) ^ 2 := by
      have hc2 : c ^ 2 = ((r : ℝ) + s) / ((r : ℝ) * s) := localExpansion_c_sq hr hrs
      have hdiff_id : (t * (r + s) + r ^ 2) ^ 2 - (r * s * c) ^ 2 =
          (t * (r + s) + r ^ 2) ^ 2 - r * s * (r + s) := by
        have hmul : (r * s * c) ^ 2 = r * s * (r + s) := by
          calc
            (r * s * c) ^ 2 = r ^ 2 * s ^ 2 * c ^ 2 := by ring
            _ = r ^ 2 * s ^ 2 * (((r : ℝ) + s) / ((r : ℝ) * s)) := by rw [hc2]
            _ = r * s * (r + s) := by field_simp
        rw [hmul]
      let k : ℝ := ((r - 2 : ℕ) : ℝ)
      let d : ℝ := ((s - r : ℕ) : ℝ)
      have hk : (r : ℝ) = k + 2 := by
        dsimp only [k]
        exact_mod_cast (by omega : r = r - 2 + 2)
      have hd : (s : ℝ) = k + 2 + d := by
        dsimp only [k, d]
        exact_mod_cast (by omega : s = r - 2 + 2 + (s - r))
      have hk0 : 0 ≤ k := Nat.cast_nonneg _
      have hd0 : 0 ≤ d := Nat.cast_nonneg _
      have hr1 : (0 : ℝ) < r + 1 := by linarith
      have hs1 : (0 : ℝ) < s + 1 := by linarith
      have hden_pos : 0 < (r + 1 : ℝ) ^ 2 * (s + 1) ^ 2 := by positivity
      have hcleared : 0 ≤ ((t * (r + s) + r ^ 2) ^ 2 - r * s * (r + s)) *
          ((r + 1 : ℝ) ^ 2 * (s + 1) ^ 2) := by
        have hid : ((t * (r + s) + r ^ 2) ^ 2 - r * s * (r + s)) *
            ((r + 1 : ℝ) ^ 2 * (s + 1) ^ 2) =
            (648 * k + 1836 * k ^ 2 + 2214 * k ^ 3 + 1473 * k ^ 4 + 584 * k ^ 5 +
                138 * k ^ 6 + 18 * k ^ 7 + k ^ 8) +
              (468 + 1860 * k + 2821 * k ^ 2 + 2212 * k ^ 3 + 988 * k ^ 4 + 254 * k ^ 5 +
                35 * k ^ 6 + 2 * k ^ 7) * d +
              (718 + 1639 * k + 1496 * k ^ 2 + 694 * k ^ 3 + 171 * k ^ 4 + 21 * k ^ 5 +
                k ^ 6) * d ^ 2 +
              (432 + 646 * k + 343 * k ^ 2 + 74 * k ^ 3 + 5 * k ^ 4) * d ^ 3 +
              (127 + 119 * k + 30 * k ^ 2 + k ^ 3) * d ^ 4 +
              (18 + 8 * k) * d ^ 5 + d ^ 6 := by
          dsimp only [t]
          field_simp
          rw [hk, hd]
          ring
        rw [hid]
        positivity
      have hnonneg := nonneg_of_mul_nonneg_left hcleared hden_pos
      linarith
    have h1 : 0 ≤ r * s * c := by positivity
    have h2 : 0 ≤ t * (r + s) + r ^ 2 := by positivity
    have hlin : (r : ℝ) * s * c ≤ t * (r + s) + r ^ 2 := by
      nlinarith [sq_nonneg ((t * (r + s) + r ^ 2) - r * s * c)]
    linarith
  have hstep2 : (r : ℝ) * s * c₀ * (c + 1) ≤ (t + r) * (r + s) * c₀ := by nlinarith
  linarith

/-- Strict quadratic-discriminant inequality
`(s / (2 * r) + (t + r) / (r * c) - 1 / c₀) ^ 2 <`
`  (s / r) * (1 + (t + r) / (s * c) + 1 / c₀) * ((t + r) / (r * c) - 1 / c₀)`
for `2 ≤ r ≤ s`, where `c = √((r + s) / (r * s))`, `c₀ = √((r + s - 1) / (r * (s - 1)))`, and
`t = s / (r + 1) - r / (s + 1)`. -/
theorem localExpansion_discriminant_lt {r s : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) :
    ((s : ℝ) / (2 * r) +
        ((s : ℝ) / (r + 1) - (r : ℝ) / (s + 1) + r) /
          (r * Real.sqrt ((r + s : ℝ) / (r * s))) -
        1 / Real.sqrt (((r + s - 1 : ℕ) : ℝ) / (r * (s - 1 : ℕ)))) ^ 2 <
      ((s : ℝ) / r) *
        (1 + ((s : ℝ) / (r + 1) - (r : ℝ) / (s + 1) + r) /
            (s * Real.sqrt ((r + s : ℝ) / (r * s))) +
          1 / Real.sqrt (((r + s - 1 : ℕ) : ℝ) / (r * (s - 1 : ℕ)))) *
        (((s : ℝ) / (r + 1) - (r : ℝ) / (s + 1) + r) /
            (r * Real.sqrt ((r + s : ℝ) / (r * s))) -
          1 / Real.sqrt (((r + s - 1 : ℕ) : ℝ) / (r * (s - 1 : ℕ)))) := by
  let c : ℝ := Real.sqrt ((r + s : ℝ) / (r * s))
  let c₀ : ℝ := Real.sqrt (((r + s - 1 : ℕ) : ℝ) / (r * (s - 1 : ℕ)))
  let t : ℝ := (s : ℝ) / (r + 1) - (r : ℝ) / (s + 1)
  have hc : 0 < c := localExpansion_c_pos hr hrs
  have hc0 : 0 < c₀ := localExpansion_c0_pos hr hrs
  have hlt : c < c₀ := localExpansion_c_lt_c0 hr hrs
  have ht : 0 ≤ t := localExpansion_t_nonneg hr hrs
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hc2 : c ^ 2 = ((r : ℝ) + s) / ((r : ℝ) * s) := localExpansion_c_sq hr hrs
  have hc02 : c₀ ^ 2 = ((r : ℝ) + s - 1) / ((r : ℝ) * (s - 1)) := localExpansion_c0_sq hr hrs
  have hamgm : 2 / (c ^ 2 + c₀ ^ 2) < 1 / (c * c₀) := by
    have hsq : 2 * (c * c₀) < c ^ 2 + c₀ ^ 2 := by
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hlt.ne)]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hcore : (s : ℝ) ^ 2 / 4 + r * (r + s) / c₀ ^ 2 < (r + s) * (t + r) / (c * c₀) := by
    have hstrict : (r + s : ℝ) * (t + r) * (2 / (c ^ 2 + c₀ ^ 2)) <
        (r + s : ℝ) * (t + r) / (c * c₀) := by
      have hpos : 0 < (r + s : ℝ) * (t + r) := by positivity
      calc
        (r + s : ℝ) * (t + r) * (2 / (c ^ 2 + c₀ ^ 2))
            < (r + s : ℝ) * (t + r) * (1 / (c * c₀)) := mul_lt_mul_of_pos_left hamgm hpos
        _ = (r + s : ℝ) * (t + r) / (c * c₀) := by rw [mul_one_div]
    have hle : (s : ℝ) ^ 2 / 4 + r * (r + s) / c₀ ^ 2 ≤
        (r + s : ℝ) * (t + r) * (2 / (c ^ 2 + c₀ ^ 2)) := by
      let k : ℝ := ((r - 2 : ℕ) : ℝ)
      let d : ℝ := ((s - r : ℕ) : ℝ)
      have hk : (r : ℝ) = k + 2 := by
        dsimp only [k]
        exact_mod_cast (by omega : r = r - 2 + 2)
      have hd : (s : ℝ) = k + 2 + d := by
        dsimp only [k, d]
        exact_mod_cast (by omega : s = r - 2 + 2 + (s - r))
      have hk0 : 0 ≤ k := Nat.cast_nonneg _
      have hd0 : 0 ≤ d := Nat.cast_nonneg _
      let D : ℝ := ((r : ℝ) + s) * (s - 1) + s * (r + s - 1)
      have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
      have hrs' : (r : ℝ) ≤ s := by exact_mod_cast hrs
      have hsm1 : (0 : ℝ) < s - 1 := by linarith
      have hrsm1 : (0 : ℝ) < (r : ℝ) + s - 1 := by linarith
      have hD : 0 < D := by dsimp only [D]; positivity
      have hcsum : c ^ 2 + c₀ ^ 2 = D / (r * s * (s - 1)) := by
        rw [hc2, hc02]
        dsimp only [D]
        field_simp
      rw [hcsum, hc02]
      have hden_pos : 0 < 4 * ((r : ℝ) + s - 1) * D * (r + 1) * (s + 1) := by positivity
      have hpoly : 0 ≤ ((r + s : ℝ) * (t + r) * (2 / (D / (r * s * (s - 1)))) -
            ((s : ℝ) ^ 2 / 4 + r * (r + s) / (((r : ℝ) + s - 1) / ((r : ℝ) * (s - 1))))) *
          (4 * ((r : ℝ) + s - 1) * D * (r + 1) * (s + 1)) := by
        have hid : ((r + s : ℝ) * (t + r) * (2 / (D / (r * s * (s - 1)))) -
              ((s : ℝ) ^ 2 / 4 + r * (r + s) / (((r : ℝ) + s - 1) / ((r : ℝ) * (s - 1))))) *
            (4 * ((r : ℝ) + s - 1) * D * (r + 1) * (s + 1)) =
            (72 + 300 * k + 446 * k ^ 2 + 325 * k ^ 3 + 126 * k ^ 4 + 25 * k ^ 5 + 2 * k ^ 6) +
              (864 + 3304 * k + 5180 * k ^ 2 + 4250 * k ^ 3 + 1923 * k ^ 4 + 455 * k ^ 5 +
                44 * k ^ 6) * d +
              (2026 + 6401 * k + 7858 * k ^ 2 + 4704 * k ^ 3 + 1377 * k ^ 4 + 158 * k ^ 5) *
                d ^ 2 +
              (1926 + 4610 * k + 4053 * k ^ 2 + 1555 * k ^ 3 + 220 * k ^ 4) * d ^ 3 +
              (808 + 1393 * k + 791 * k ^ 2 + 148 * k ^ 3) * d ^ 4 +
              (150 + 170 * k + 48 * k ^ 2) * d ^ 5 +
              (10 + 6 * k) * d ^ 6 := by
          dsimp only [t, D]
          field_simp
          rw [hk, hd]
          ring
        rw [hid]
        positivity
      have hnonneg := nonneg_of_mul_nonneg_left hpoly hden_pos
      linarith
    exact lt_of_le_of_lt hle hstrict
  have hdiff_id : ((s : ℝ) / r) * (1 + (t + r) / (s * c) + 1 / c₀) * ((t + r) / (r * c) - 1 / c₀) -
      ((s : ℝ) / (2 * r) + (t + r) / (r * c) - 1 / c₀) ^ 2 =
      ((r + s : ℝ) * (t + r) / (c * c₀) - (r * (r + s) / c₀ ^ 2 + s ^ 2 / 4)) / r ^ 2 := by
    field_simp
    ring
  have hdiff_pos : 0 < ((s : ℝ) / r) * (1 + (t + r) / (s * c) + 1 / c₀) *
      ((t + r) / (r * c) - 1 / c₀) -
      ((s : ℝ) / (2 * r) + (t + r) / (r * c) - 1 / c₀) ^ 2 := by
    rw [hdiff_id]
    exact div_pos (by linarith) (sq_pos_of_pos hr0)
  linarith

end LocalExpansionConstants

end Papers.arxiv_1807_00626
