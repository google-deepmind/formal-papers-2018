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

public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import Papers.arxiv_1810_01053.SmoothOuter

/-!
# Nesterov Momentum Weight Bounds and Initial-Step Scalar SOS Certificates

Establishes the equivalence between the outer-loop Nesterov weight recurrence
`(1 - θ_{k + 1}) / θ_{k + 1}^2 = 1 / θ_k^2` (`θ_0 = 1`) and `(TauCeti.nesterovWeight k)⁻¹`,
proves explicit rational and affine upper/lower bounds on `TauCeti.nesterovWeight`, and certifies
the consensus-subspace and consensus-orthogonal scalar sum-of-squares inequalities used for step
`k = 2` of the smooth non-strongly convex outer-loop Lyapunov analysis in `APM.tex` (Huan Li,
Cong Fang, Wotao Yin, and Zhouchen Lin, *Decentralized Accelerated Gradient Methods With
Increasing Penalty Parameters*, arXiv:1810.01053).

## Main declarations

- **Nesterov momentum recurrence & growth bounds**:
  `apmc_theta_eq_inv_nesterovWeight`, `apmc_theta_le_one`, `inv_add_one_le_apmc_theta`,
  `apmc_theta_le_two_div_add_two`, `apmc_nesterovWeight_small_bounds`,
  `apmc_nesterovWeight_le_affine`.
- **Scalar SOS certificates for two-step non-strongly convex Lyapunov initialization**:
  `ns_step_two_consensus_scalar_le`, `ns_step_two_perp_scalar_le`.

## Source correspondence

Read against `APM.tex`:
- Nesterov momentum sequence `(1 - θ_k) / θ_k^2 = 1 / θ_{k - 1}^2` and bounds
  `1 / (k + 1) ≤ θ_k ≤ 2 / (k + 2)` (lines 1181, 1219):
  `apmc_theta_eq_inv_nesterovWeight`, `inv_add_one_le_apmc_theta`,
  `apmc_theta_le_two_div_add_two`, `apmc_nesterovWeight_le_affine`.
- Initial-step energy control for Theorem 5 (lines 1180–1218):
  `ns_step_two_consensus_scalar_le`, `ns_step_two_perp_scalar_le`.
-/

public section

noncomputable section

open Optimization Set
open scoped Matrix MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_1810_01053

/-! ### 1. Nesterov Momentum Recurrence Equivalence and Explicit Bounds -/

section NesterovWeights

/-- Any positive sequence `θ : ℕ → ℝ` satisfying `θ 0 = 1` and
`(1 - θ (k + 1)) / θ (k + 1)^2 = 1 / θ k^2` equals `(TauCeti.nesterovWeight k)⁻¹` at every `k`. -/
theorem apmc_theta_eq_inv_nesterovWeight {θ : ℕ → ℝ}
    (hθ0 : θ 0 = 1) (hθ_pos : ∀ k, 0 < θ k)
    (hrec : ∀ k, (1 - θ (k + 1)) / θ (k + 1) ^ 2 = 1 / θ k ^ 2) :
    ∀ k, θ k = (TauCeti.nesterovWeight k)⁻¹
  | 0 => by simp [hθ0]
  | k + 1 => by
    have ih := apmc_theta_eq_inv_nesterovWeight hθ0 hθ_pos hrec k
    set u := (θ (k + 1))⁻¹
    set t := TauCeti.nesterovWeight (k + 1)
    have hu_pos : 0 < u := inv_pos.mpr (hθ_pos (k + 1))
    have ht_ge1 : 1 ≤ t := TauCeti.one_le_nesterovWeight (k + 1)
    have hk_ge1 : 1 ≤ TauCeti.nesterovWeight k := TauCeti.one_le_nesterovWeight k
    have hu_quad : u ^ 2 - u = TauCeti.nesterovWeight k ^ 2 := by
      have h1 := hrec k
      have hθ1 : θ (k + 1) ≠ 0 := (hθ_pos (k + 1)).ne'
      have htk : TauCeti.nesterovWeight k ≠ 0 := (TauCeti.nesterovWeight_pos k).ne'
      have hlhs : u ^ 2 - u = (1 - θ (k + 1)) / θ (k + 1) ^ 2 := by
        dsimp [u]; field_simp [hθ1]
      have hrhs : 1 / θ k ^ 2 = TauCeti.nesterovWeight k ^ 2 := by
        rw [ih]; field_simp [htk]
      rw [hlhs, h1, hrhs]
    have ht_quad : t ^ 2 - t = TauCeti.nesterovWeight k ^ 2 := TauCeti.nesterovWeight_sq_sub k
    have hfac : (u - t) * (u + t - 1) = 0 := by linear_combination hu_quad - ht_quad
    have hu_gt1 : 1 < u := by
      by_contra hle
      push Not at hle
      nlinarith [hu_quad, hk_ge1]
    have hsum_ne : u + t - 1 ≠ 0 := by linarith
    have hut : u = t := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hsum_ne)
    calc θ (k + 1) = u⁻¹ := (inv_inv (θ (k + 1))).symm
      _ = t⁻¹ := by rw [hut]

/-- Every term of a sequence `θ` satisfying `θ 0 = 1`, `0 < θ k`, and
`(1 - θ (k + 1)) / θ (k + 1)^2 = 1 / θ k^2` is at most `1`. -/
theorem apmc_theta_le_one {θ : ℕ → ℝ}
    (hθ0 : θ 0 = 1) (hθ_pos : ∀ k, 0 < θ k)
    (hrec : ∀ k, (1 - θ (k + 1)) / θ (k + 1) ^ 2 = 1 / θ k ^ 2) (k : ℕ) :
    θ k ≤ 1 := by
  rw [apmc_theta_eq_inv_nesterovWeight hθ0 hθ_pos hrec k]
  exact inv_le_one_of_one_le₀ (TauCeti.one_le_nesterovWeight k)

private lemma nesterovWeight_succ_le_of_le {k : ℕ} {a b : ℝ}
    (hb : (1 / 2 : ℝ) ≤ b)
    (hk : TauCeti.nesterovWeight k ≤ a) (hsq : 1 + 4 * a ^ 2 ≤ (2 * b - 1) ^ 2) :
    TauCeti.nesterovWeight (k + 1) ≤ b := by
  rw [TauCeti.nesterovWeight_succ]
  have hrad : 1 + 4 * TauCeti.nesterovWeight k ^ 2 ≤ (2 * b - 1) ^ 2 := by
    have h1 : TauCeti.nesterovWeight k ^ 2 ≤ a ^ 2 :=
      pow_le_pow_left₀ (TauCeti.nesterovWeight_pos k).le hk 2
    linarith
  have hrt : Real.sqrt (1 + 4 * TauCeti.nesterovWeight k ^ 2) ≤ 2 * b - 1 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, hrad⟩
  linarith

private lemma nesterovWeight_le_add_one (k : ℕ) : TauCeti.nesterovWeight k ≤ (k : ℝ) + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    refine nesterovWeight_succ_le_of_le (by linarith) ih ?_
    nlinarith

/-- Lower bound `((k : ℝ) + 1)⁻¹ ≤ θ k` for the Nesterov outer-loop weight sequence. -/
theorem inv_add_one_le_apmc_theta {θ : ℕ → ℝ}
    (hθ0 : θ 0 = 1) (hθ_pos : ∀ k, 0 < θ k)
    (hrec : ∀ k, (1 - θ (k + 1)) / θ (k + 1) ^ 2 = 1 / θ k ^ 2) (k : ℕ) :
    ((k : ℝ) + 1)⁻¹ ≤ θ k := by
  rw [apmc_theta_eq_inv_nesterovWeight hθ0 hθ_pos hrec k]
  exact inv_anti₀ (TauCeti.nesterovWeight_pos k) (nesterovWeight_le_add_one k)

/-- Upper bound `θ k ≤ 2 / ((k : ℝ) + 2)` for the Nesterov outer-loop weight sequence. -/
theorem apmc_theta_le_two_div_add_two {θ : ℕ → ℝ}
    (hθ0 : θ 0 = 1) (hθ_pos : ∀ k, 0 < θ k)
    (hrec : ∀ k, (1 - θ (k + 1)) / θ (k + 1) ^ 2 = 1 / θ k ^ 2) (k : ℕ) :
    θ k ≤ 2 / ((k : ℝ) + 2) := by
  rw [apmc_theta_eq_inv_nesterovWeight hθ0 hθ_pos hrec k]
  have h1 := inv_anti₀ (by positivity : (0 : ℝ) < ((k : ℝ) + 2) / 2)
    (TauCeti.half_add_two_le_nesterovWeight k)
  simpa only [inv_div] using h1

private lemma nesterovWeight_one_le : TauCeti.nesterovWeight 1 ≤ 233 / 144 :=
  nesterovWeight_succ_le_of_le (a := 1) (by norm_num) (by simp) (by norm_num)

private lemma nesterovWeight_two_le : TauCeti.nesterovWeight 2 ≤ 1371 / 625 :=
  nesterovWeight_succ_le_of_le (by norm_num) nesterovWeight_one_le (by norm_num)

private lemma nesterovWeight_three_le : TauCeti.nesterovWeight 3 ≤ 11 / 4 :=
  nesterovWeight_succ_le_of_le (by norm_num) nesterovWeight_two_le (by norm_num)

private lemma nesterovWeight_four_le : TauCeti.nesterovWeight 4 ≤ 33 / 10 :=
  nesterovWeight_succ_le_of_le (by norm_num) nesterovWeight_three_le (by norm_num)

private lemma nesterovWeight_five_le : TauCeti.nesterovWeight 5 ≤ 77 / 20 :=
  nesterovWeight_succ_le_of_le (by norm_num) nesterovWeight_four_le (by norm_num)

private lemma nesterovWeight_six_le : TauCeti.nesterovWeight 6 ≤ 22 / 5 :=
  nesterovWeight_succ_le_of_le (by norm_num) nesterovWeight_five_le (by norm_num)

/-- Tight rational upper bounds on `TauCeti.nesterovWeight k` for `2 ≤ k ≤ 6`. -/
theorem apmc_nesterovWeight_small_bounds :
    TauCeti.nesterovWeight 2 ≤ 1371 / 625 ∧
      TauCeti.nesterovWeight 3 ≤ 11 / 4 ∧
      TauCeti.nesterovWeight 4 ≤ 33 / 10 ∧
      TauCeti.nesterovWeight 5 ≤ 77 / 20 ∧
      TauCeti.nesterovWeight 6 ≤ 22 / 5 :=
  ⟨nesterovWeight_two_le, nesterovWeight_three_le, nesterovWeight_four_le,
    nesterovWeight_five_le, nesterovWeight_six_le⟩

/-- Affine upper bound `TauCeti.nesterovWeight k ≤ (11 / 20) * k + 6 / 5` for all `k : ℕ`. -/
theorem apmc_nesterovWeight_le_affine (k : ℕ) :
    TauCeti.nesterovWeight k ≤ (11 / 20 : ℝ) * (k : ℝ) + 6 / 5 := by
  match k with
  | 0 => simp; norm_num
  | 1 => exact nesterovWeight_one_le.trans (by norm_num)
  | 2 => exact nesterovWeight_two_le.trans (by norm_num)
  | 3 => exact nesterovWeight_three_le.trans (by norm_num)
  | u + 4 =>
    have ih := apmc_nesterovWeight_le_affine (u + 3)
    have hu : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
    refine nesterovWeight_succ_le_of_le (k := u + 3) (by push_cast; linarith) ih ?_
    push_cast
    nlinarith

end NesterovWeights

/-! ### 2. Scalar SOS Certificates for Two-Step Lyapunov Initialization -/

section ScalarSOS

/-- Scalar sum-of-squares inequality certifying the consensus-subspace component of the two-step
smooth non-strongly convex Lyapunov bound at `t₁ = (1 + √5) / 2`. -/
theorem ns_step_two_consensus_scalar_le (x0 xs0 xs1 d0 d1 : ℝ) :
    let s5 := Real.sqrt 5
    let t1 := (1 + s5) / 2
    let g0 := x0 - xs0
    let x1 := xs0 + d0
    let g1 := x1 - xs1
    let x2 := xs1 + d1
    let w2 := t1 * x2 - (t1 - 1) * x1
    (9 / 5 : ℝ) * (g0 * x0 - (1 / 2) * (-g0) ^ 2) +
        (9 / 5 : ℝ) * (g1 * (x1 - x0) - (1 / 2) * (g0 - g1) ^ 2) +
        t1 * (g1 * x1 - (1 / 2) * (-g1) ^ 2) +
        (4 / 5 : ℝ) * (-(1 / 2) * g1 ^ 2) +
        t1 ^ 2 * (g1 * (x2 - x1) + (1 / 2) * (x2 - x1) ^ 2) +
        (1 / 2) * w2 ^ 2 ≤
      (9 / 10 : ℝ) * x0 ^ 2 + (67 / 20 : ℝ) * ((1 / 2) * d0 ^ 2) +
        32 * ((1 / 2) * d1 ^ 2) := by
  intro s5 t1 g0 x1 g1 x2 w2
  have hs5 : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_ub : s5 < (2237 : ℝ) / 1000 := by
    rw [show s5 = Real.sqrt 5 from rfl, Real.sqrt_lt' (by norm_num)]
    norm_num
  have hs5_nn : 0 ≤ s5 := Real.sqrt_nonneg 5
  obtain ⟨wC0, hwC0_eq⟩ : ∃ v : ℝ,
      ((10 / 9 : ℝ)) = v := ⟨_, rfl⟩
  obtain ⟨lC0, hlC0_eq⟩ : ∃ v : ℝ,
      ((9 / 10 : ℝ) * x0 + (-9 / 10 : ℝ) * xs0) = v := ⟨_, rfl⟩
  have hwC0 : 0 ≤ wC0 := by rw [← hwC0_eq]; linarith
  obtain ⟨wC1, hwC1_eq⟩ : ∃ v : ℝ,
      (((15500 / 16929 : ℝ) + (-2500 / 16929 : ℝ) * s5)) = v := ⟨_, rfl⟩
  obtain ⟨lC1, hlC1_eq⟩ : ∃ v : ℝ,
      (((-279 / 200 : ℝ) + (-9 / 40 : ℝ) * s5) * xs0 +
        ((279 / 200 : ℝ) + (9 / 40 : ℝ) * s5) * xs1 +
        ((-27 / 40 : ℝ) + (-9 / 40 : ℝ) * s5) * d1 +
        ((-117 / 200 : ℝ) + (-9 / 40 : ℝ) * s5) * d0) = v := ⟨_, rfl⟩
  have hwC1 : 0 ≤ wC1 := by rw [← hwC1_eq]; linarith
  obtain ⟨wC2, hwC2_eq⟩ : ∃ v : ℝ,
      (((2262500 / 1179387 : ℝ) + (-1937500 / 3538161 : ℝ) * s5)) = v := ⟨_, rfl⟩
  obtain ⟨lC2, hlC2_eq⟩ : ∃ v : ℝ,
      (((279 / 500 : ℝ) + (9 / 100 : ℝ) * s5) * xs0 +
        ((-63 / 100 : ℝ) + (-81 / 200 : ℝ) * s5) * d1 +
        ((-279 / 400 : ℝ) + (-9 / 80 : ℝ) * s5) * d0) = v := ⟨_, rfl⟩
  have hwC2 : 0 ≤ wC2 := by rw [← hwC2_eq]; linarith
  obtain ⟨wC3, hwC3_eq⟩ : ∃ v : ℝ,
      (((74500000 / 222129171 : ℝ) + (-158000000 / 1999162539 : ℝ) * s5)) = v := ⟨_, rfl⟩
  obtain ⟨lC3, hlC3_eq⟩ : ∃ v : ℝ,
      (((27549 / 4000 : ℝ) + (2529 / 4000 : ℝ) * s5) * d1 +
        ((-81 / 250 : ℝ) + (-567 / 2000 : ℝ) * s5) * d0) = v := ⟨_, rfl⟩
  have hwC3 : 0 ≤ wC3 := by rw [← hwC3_eq]; linarith
  obtain ⟨wC4, hwC4_eq⟩ : ∃ v : ℝ,
      (((425740880000000 / 1400240764203633 : ℝ) +
          (769276720000000 / 4200722292610899 : ℝ) * s5))
        = v := ⟨_, rfl⟩
  obtain ⟨lC4, hlC4_eq⟩ : ∃ v : ℝ,
      (((-125109 / 160000 : ℝ) + (68031 / 160000 : ℝ) * s5) * d0) = v := ⟨_, rfl⟩
  have hwC4 : 0 ≤ wC4 := by rw [← hwC4_eq]; linarith
  have hid : (9 / 10 : ℝ) * x0 ^ 2 + (67 / 20 : ℝ) * ((1 / 2) * d0 ^ 2) +
      32 * ((1 / 2) * d1 ^ 2) -
      ((9 / 5 : ℝ) * (g0 * x0 - (1 / 2) * (-g0) ^ 2) +
        (9 / 5 : ℝ) * (g1 * (x1 - x0) - (1 / 2) * (g0 - g1) ^ 2) +
        t1 * (g1 * x1 - (1 / 2) * (-g1) ^ 2) +
        (4 / 5 : ℝ) * (-(1 / 2) * g1 ^ 2) +
        t1 ^ 2 * (g1 * (x2 - x1) + (1 / 2) * (x2 - x1) ^ 2) +
        (1 / 2) * w2 ^ 2) =
      wC0 * lC0 ^ 2 + wC1 * lC1 ^ 2 + wC2 * lC2 ^ 2 + wC3 * lC3 ^ 2 + wC4 * lC4 ^ 2 := by
    dsimp only [t1, g0, x1, g1, x2, w2]
    rw [← hwC0_eq, ← hwC1_eq, ← hwC2_eq, ← hwC3_eq, ← hwC4_eq,
      ← hlC0_eq, ← hlC1_eq, ← hlC2_eq, ← hlC3_eq, ← hlC4_eq]
    linear_combination (((59975 / 698896 : ℝ) + (8325 / 698896 : ℝ) * s5) * xs0 ^ 2 +
      ((-155 / 1672 : ℝ) + (-25 / 1672 : ℝ) * s5) * xs0 * xs1 +
      ((43717 / 349448 : ℝ) + (-8725 / 349448 : ℝ) * s5) * xs0 * d1 +
      ((-10445 / 174724 : ℝ) + (675 / 174724 : ℝ) * s5) * xs0 * d0 +
      ((155 / 3344 : ℝ) + (25 / 3344 : ℝ) * s5) * xs1 ^ 2 +
      ((-493 / 1672 : ℝ) + (-25 / 1672 : ℝ) * s5) * xs1 * d1 +
      ((-65 / 1672 : ℝ) + (-25 / 1672 : ℝ) * s5) * xs1 * d0 +
      ((44156890011 / 165066655072 : ℝ) + (5318819071 / 41266663768 : ℝ) * s5) * d1 ^ 2 +
      ((4796087557 / 20633331884 : ℝ) + (3014120711 / 82533327536 : ℝ) * s5) * d1 * d0 +
      ((94124001863701239 / 867112058425360880 : ℝ) +
        (-21416346396749573 / 1734224116850721760 : ℝ) * s5) * d0 ^ 2) * hs5
  have hnn : 0 ≤ wC0 * lC0 ^ 2 + wC1 * lC1 ^ 2 + wC2 * lC2 ^ 2 +
      wC3 * lC3 ^ 2 + wC4 * lC4 ^ 2 := by positivity
  exact sub_nonneg.mp (hid ▸ hnn)

private def nsPerpD0 (r : ℝ) : ℝ :=
  (9 / 10 : ℝ) * r
private def nsPerpL0 (r x0 gp xs0 : ℝ) : ℝ :=
  (-9 / 10 : ℝ) * r ^ 2 * xs0 + (9 / 10 : ℝ) * r * x0 + (-9 / 10 : ℝ) * r * gp +
  (-9 / 10 : ℝ) * r * xs0
private def nsPerpR0 (s5 r x0 gp xs0 xs1 d1 d0 : ℝ) : ℝ :=
  (9 / 5 : ℝ) * r ^ 3 * xs0 ^ 2 + ((-27 / 10 : ℝ) + (-9 / 10 : ℝ) * s5) * r ^ 3 * xs0 * xs1 +
  ((73 / 10 : ℝ) + (16 / 5 : ℝ) * s5) * r ^ 3 * xs1 ^ 2 + (-9 / 5 : ℝ) * r ^ 2 * x0 * xs0 +
  (9 / 5 : ℝ) * r ^ 2 * gp * xs0 + ((16 / 5 : ℝ) + (7 / 5 : ℝ) * s5) * r ^ 2 * gp * xs1 +
  (27 / 5 : ℝ) * r ^ 2 * xs0 ^ 2 + ((-46 / 5 : ℝ) + (-14 / 5 : ℝ) * s5) * r ^ 2 * xs0 * xs1 +
  (9 / 5 : ℝ) * r ^ 2 * xs0 * d0 + ((153 / 20 : ℝ) + (61 / 20 : ℝ) * s5) * r ^ 2 * xs1 ^ 2 +
  ((-47 / 10 : ℝ) + (-19 / 10 : ℝ) * s5) * r ^ 2 * xs1 * d0 +
  ((89 / 4 : ℝ) + (29 / 4 : ℝ) * s5) * r ^ 2 * d1 ^ 2 + (67 / 40 : ℝ) * r ^ 2 * d0 ^ 2 +
  (9 / 10 : ℝ) * r * x0 ^ 2 + (-9 / 5 : ℝ) * r * x0 * gp + (-9 / 5 : ℝ) * r * x0 * xs0 +
  ((31 / 20 : ℝ) + (1 / 4 : ℝ) * s5) * r * gp ^ 2 +
  ((13 / 10 : ℝ) + (-1 / 2 : ℝ) * s5) * r * gp * xs0 +
  ((13 / 10 : ℝ) + (1 / 2 : ℝ) * s5) * r * gp * xs1 +
  ((-1 / 2 : ℝ) + (-1 / 2 : ℝ) * s5) * r * gp * d0 +
  ((57 / 20 : ℝ) + (1 / 4 : ℝ) * s5) * r * xs0 ^ 2 +
  ((-31 / 10 : ℝ) + (-1 / 2 : ℝ) * s5) * r * xs0 * xs1 + (1 : ℝ) * r * xs0 * d1 +
  ((3 / 10 : ℝ) + (1 / 2 : ℝ) * s5) * r * xs0 * d0 +
  ((31 / 20 : ℝ) + (1 / 4 : ℝ) * s5) * r * xs1 ^ 2 +
  ((-3 / 2 : ℝ) + (-1 / 2 : ℝ) * s5) * r * xs1 * d1 +
  ((-13 / 10 : ℝ) + (-1 / 2 : ℝ) * s5) * r * xs1 * d0 +
  ((29 / 2 : ℝ) + (-1 / 2 : ℝ) * s5) * r * d1 ^ 2 + (1 : ℝ) * r * d1 * d0 +
  ((37 / 40 : ℝ) + (1 / 4 : ℝ) * s5) * r * d0 ^ 2 + (2 / 5 : ℝ) * gp ^ 2
private def nsPerpD1 (s5 r : ℝ) : ℝ :=
  ((117 / 200 : ℝ) + (9 / 40 : ℝ) * s5) * r ^ 2 + (9 / 25 : ℝ) * r
private def nsPerpL1 (s5 r gp xs0 xs1 d0 : ℝ) : ℝ :=
  ((36 / 25 : ℝ) + (63 / 100 : ℝ) * s5) * r ^ 3 * xs1 +
  ((117 / 200 : ℝ) + (9 / 40 : ℝ) * s5) * r ^ 2 * gp +
  ((-9 / 40 : ℝ) + (-9 / 40 : ℝ) * s5) * r ^ 2 * xs0 +
  ((117 / 200 : ℝ) + (9 / 40 : ℝ) * s5) * r ^ 2 * xs1 +
  ((-9 / 40 : ℝ) + (-9 / 40 : ℝ) * s5) * r ^ 2 * d0 + (9 / 25 : ℝ) * r * gp
private def nsPerpR1 (s5 r gp xs0 xs1 d1 d0 : ℝ) : ℝ :=
  (81 / 100 : ℝ) * r ^ 4 * xs0 ^ 2 +
  ((-243 / 100 : ℝ) + (-81 / 100 : ℝ) * s5) * r ^ 4 * xs0 * xs1 +
  ((657 / 100 : ℝ) + (72 / 25 : ℝ) * s5) * r ^ 4 * xs1 ^ 2 +
  ((72 / 25 : ℝ) + (63 / 50 : ℝ) * s5) * r ^ 3 * gp * xs1 + (81 / 25 : ℝ) * r ^ 3 * xs0 ^ 2 +
  ((-207 / 25 : ℝ) + (-63 / 25 : ℝ) * s5) * r ^ 3 * xs0 * xs1 +
  (81 / 50 : ℝ) * r ^ 3 * xs0 * d0 +
  ((1377 / 200 : ℝ) + (549 / 200 : ℝ) * s5) * r ^ 3 * xs1 ^ 2 +
  ((-423 / 100 : ℝ) + (-171 / 100 : ℝ) * s5) * r ^ 3 * xs1 * d0 +
  ((801 / 40 : ℝ) + (261 / 40 : ℝ) * s5) * r ^ 3 * d1 ^ 2 + (603 / 400 : ℝ) * r ^ 3 * d0 ^ 2 +
  ((117 / 200 : ℝ) + (9 / 40 : ℝ) * s5) * r ^ 2 * gp ^ 2 +
  ((-9 / 20 : ℝ) + (-9 / 20 : ℝ) * s5) * r ^ 2 * gp * xs0 +
  ((117 / 100 : ℝ) + (9 / 20 : ℝ) * s5) * r ^ 2 * gp * xs1 +
  ((-9 / 20 : ℝ) + (-9 / 20 : ℝ) * s5) * r ^ 2 * gp * d0 +
  ((351 / 200 : ℝ) + (9 / 40 : ℝ) * s5) * r ^ 2 * xs0 ^ 2 +
  ((-279 / 100 : ℝ) + (-9 / 20 : ℝ) * s5) * r ^ 2 * xs0 * xs1 +
  (9 / 10 : ℝ) * r ^ 2 * xs0 * d1 + ((27 / 100 : ℝ) + (9 / 20 : ℝ) * s5) * r ^ 2 * xs0 * d0 +
  ((279 / 200 : ℝ) + (9 / 40 : ℝ) * s5) * r ^ 2 * xs1 ^ 2 +
  ((-27 / 20 : ℝ) + (-9 / 20 : ℝ) * s5) * r ^ 2 * xs1 * d1 +
  ((-117 / 100 : ℝ) + (-9 / 20 : ℝ) * s5) * r ^ 2 * xs1 * d0 +
  ((261 / 20 : ℝ) + (-9 / 20 : ℝ) * s5) * r ^ 2 * d1 ^ 2 + (9 / 10 : ℝ) * r ^ 2 * d1 * d0 +
  ((333 / 400 : ℝ) + (9 / 40 : ℝ) * s5) * r ^ 2 * d0 ^ 2 + (9 / 25 : ℝ) * r * gp ^ 2
private def nsPerpD2 (s5 r : ℝ) : ℝ :=
  ((1053 / 2000 : ℝ) + (81 / 400 : ℝ) * s5) * r ^ 5 +
  ((243 / 100 : ℝ) + (81 / 100 : ℝ) * s5) * r ^ 4 +
  ((4761 / 2000 : ℝ) + (189 / 400 : ℝ) * s5) * r ^ 3 +
  ((351 / 500 : ℝ) + (9 / 100 : ℝ) * s5) * r ^ 2
private def nsPerpL2 (s5 r xs0 xs1 d1 d0 : ℝ) : ℝ :=
  ((1053 / 2000 : ℝ) + (81 / 400 : ℝ) * s5) * r ^ 5 * xs0 +
  ((-162 / 125 : ℝ) + (-567 / 1000 : ℝ) * s5) * r ^ 5 * xs1 +
  ((243 / 100 : ℝ) + (81 / 100 : ℝ) * s5) * r ^ 4 * xs0 +
  ((-7209 / 2000 : ℝ) + (-2997 / 2000 : ℝ) * s5) * r ^ 4 * xs1 +
  ((1053 / 2000 : ℝ) + (81 / 400 : ℝ) * s5) * r ^ 4 * d0 +
  ((4761 / 2000 : ℝ) + (189 / 400 : ℝ) * s5) * r ^ 3 * xs0 +
  ((-4833 / 2000 : ℝ) + (-1593 / 2000 : ℝ) * s5) * r ^ 3 * xs1 +
  ((117 / 400 : ℝ) + (9 / 80 : ℝ) * s5) * r ^ 3 * d1 +
  ((711 / 2000 : ℝ) + (27 / 400 : ℝ) * s5) * r ^ 3 * d0 +
  ((351 / 500 : ℝ) + (9 / 100 : ℝ) * s5) * r ^ 2 * xs0 +
  ((-279 / 500 : ℝ) + (-9 / 100 : ℝ) * s5) * r ^ 2 * xs1 + (9 / 50 : ℝ) * r ^ 2 * d1 +
  ((27 / 500 : ℝ) + (9 / 100 : ℝ) * s5) * r ^ 2 * d0
private def nsPerpR2 (s5 r xs0 xs1 d1 d0 : ℝ) : ℝ :=
  ((1053 / 2000 : ℝ) + (81 / 400 : ℝ) * s5) * r ^ 5 * xs0 ^ 2 +
  ((-324 / 125 : ℝ) + (-567 / 500 : ℝ) * s5) * r ^ 5 * xs0 * xs1 +
  ((6723 / 2000 : ℝ) + (2997 / 2000 : ℝ) * s5) * r ^ 5 * xs1 ^ 2 +
  ((243 / 100 : ℝ) + (81 / 100 : ℝ) * s5) * r ^ 4 * xs0 ^ 2 +
  ((-7209 / 1000 : ℝ) + (-2997 / 1000 : ℝ) * s5) * r ^ 4 * xs0 * xs1 +
  ((1053 / 1000 : ℝ) + (81 / 200 : ℝ) * s5) * r ^ 4 * xs0 * d0 +
  ((567 / 80 : ℝ) + (6237 / 2000 : ℝ) * s5) * r ^ 4 * xs1 ^ 2 +
  ((-324 / 125 : ℝ) + (-567 / 500 : ℝ) * s5) * r ^ 4 * xs1 * d0 +
  ((8469 / 400 : ℝ) + (3699 / 400 : ℝ) * s5) * r ^ 4 * d1 ^ 2 +
  ((7839 / 8000 : ℝ) + (603 / 1600 : ℝ) * s5) * r ^ 4 * d0 ^ 2 +
  ((4761 / 2000 : ℝ) + (189 / 400 : ℝ) * s5) * r ^ 3 * xs0 ^ 2 +
  ((-4833 / 1000 : ℝ) + (-1593 / 1000 : ℝ) * s5) * r ^ 3 * xs0 * xs1 +
  ((117 / 200 : ℝ) + (9 / 40 : ℝ) * s5) * r ^ 3 * xs0 * d1 +
  ((711 / 1000 : ℝ) + (27 / 200 : ℝ) * s5) * r ^ 3 * xs0 * d0 +
  ((6561 / 2000 : ℝ) + (2601 / 2000 : ℝ) * s5) * r ^ 3 * xs1 ^ 2 +
  ((-36 / 25 : ℝ) + (-63 / 100 : ℝ) * s5) * r ^ 3 * xs1 * d1 +
  ((-54 / 25 : ℝ) + (-108 / 125 : ℝ) * s5) * r ^ 3 * xs1 * d0 +
  ((1593 / 100 : ℝ) + (279 / 50 : ℝ) * s5) * r ^ 3 * d1 ^ 2 +
  ((117 / 200 : ℝ) + (9 / 40 : ℝ) * s5) * r ^ 3 * d1 * d0 +
  ((8703 / 8000 : ℝ) + (387 / 1600 : ℝ) * s5) * r ^ 3 * d0 ^ 2 +
  ((351 / 500 : ℝ) + (9 / 100 : ℝ) * s5) * r ^ 2 * xs0 ^ 2 +
  ((-279 / 250 : ℝ) + (-9 / 50 : ℝ) * s5) * r ^ 2 * xs0 * xs1 +
  (9 / 25 : ℝ) * r ^ 2 * xs0 * d1 + ((27 / 250 : ℝ) + (9 / 50 : ℝ) * s5) * r ^ 2 * xs0 * d0 +
  ((279 / 500 : ℝ) + (9 / 100 : ℝ) * s5) * r ^ 2 * xs1 ^ 2 +
  ((-27 / 50 : ℝ) + (-9 / 50 : ℝ) * s5) * r ^ 2 * xs1 * d1 +
  ((-117 / 250 : ℝ) + (-9 / 50 : ℝ) * s5) * r ^ 2 * xs1 * d0 +
  ((261 / 50 : ℝ) + (-9 / 50 : ℝ) * s5) * r ^ 2 * d1 ^ 2 + (9 / 25 : ℝ) * r ^ 2 * d1 * d0 +
  ((333 / 1000 : ℝ) + (9 / 100 : ℝ) * s5) * r ^ 2 * d0 ^ 2
private def nsPerpD3 (s5 r : ℝ) : ℝ :=
  ((60507 / 20000 : ℝ) + (26973 / 20000 : ℝ) * s5) * r ^ 7 +
  ((154467 / 20000 : ℝ) + (68121 / 20000 : ℝ) * s5) * r ^ 6 +
  ((128709 / 20000 : ℝ) + (54027 / 20000 : ℝ) * s5) * r ^ 5 +
  ((11727 / 5000 : ℝ) + (4041 / 5000 : ℝ) * s5) * r ^ 4 +
  ((279 / 1250 : ℝ) + (9 / 250 : ℝ) * s5) * r ^ 3
private def nsPerpL3 (s5 r xs1 d1 d0 : ℝ) : ℝ :=
  ((60507 / 20000 : ℝ) + (26973 / 20000 : ℝ) * s5) * r ^ 7 * xs1 +
  ((154467 / 20000 : ℝ) + (68121 / 20000 : ℝ) * s5) * r ^ 6 * xs1 +
  ((-43983 / 20000 : ℝ) + (-19521 / 20000 : ℝ) * s5) * r ^ 6 * d0 +
  ((128709 / 20000 : ℝ) + (54027 / 20000 : ℝ) * s5) * r ^ 5 * xs1 +
  ((-4131 / 4000 : ℝ) + (-1863 / 4000 : ℝ) * s5) * r ^ 5 * d1 +
  ((-2349 / 625 : ℝ) + (-16281 / 10000 : ℝ) * s5) * r ^ 5 * d0 +
  ((11727 / 5000 : ℝ) + (4041 / 5000 : ℝ) * s5) * r ^ 4 * xs1 +
  ((-4671 / 4000 : ℝ) + (-441 / 800 : ℝ) * s5) * r ^ 4 * d1 +
  ((-38637 / 20000 : ℝ) + (-14661 / 20000 : ℝ) * s5) * r ^ 4 * d0 +
  ((279 / 1250 : ℝ) + (9 / 250 : ℝ) * s5) * r ^ 3 * xs1 +
  ((-9 / 25 : ℝ) + (-99 / 500 : ℝ) * s5) * r ^ 3 * d1 +
  ((-1863 / 5000 : ℝ) + (-81 / 1000 : ℝ) * s5) * r ^ 3 * d0
private def nsPerpR3 (s5 r xs1 d1 d0 : ℝ) : ℝ :=
  ((60507 / 20000 : ℝ) + (26973 / 20000 : ℝ) * s5) * r ^ 7 * xs1 ^ 2 +
  ((76221 / 4000 : ℝ) + (33291 / 4000 : ℝ) * s5) * r ^ 7 * d1 ^ 2 +
  ((70551 / 80000 : ℝ) + (5427 / 16000 : ℝ) * s5) * r ^ 7 * d0 ^ 2 +
  ((154467 / 20000 : ℝ) + (68121 / 20000 : ℝ) * s5) * r ^ 6 * xs1 ^ 2 +
  ((-43983 / 10000 : ℝ) + (-19521 / 10000 : ℝ) * s5) * r ^ 6 * xs1 * d0 +
  ((45279 / 500 : ℝ) + (38313 / 1000 : ℝ) * s5) * r ^ 6 * d1 ^ 2 +
  ((1053 / 2000 : ℝ) + (81 / 400 : ℝ) * s5) * r ^ 6 * d1 * d0 +
  ((322623 / 80000 : ℝ) + (891 / 640 : ℝ) * s5) * r ^ 6 * d0 ^ 2 +
  ((128709 / 20000 : ℝ) + (54027 / 20000 : ℝ) * s5) * r ^ 5 * xs1 ^ 2 +
  ((-4131 / 2000 : ℝ) + (-1863 / 2000 : ℝ) * s5) * r ^ 5 * xs1 * d1 +
  ((-4698 / 625 : ℝ) + (-16281 / 5000 : ℝ) * s5) * r ^ 5 * xs1 * d0 +
  ((413217 / 4000 : ℝ) + (153207 / 4000 : ℝ) * s5) * r ^ 5 * d1 ^ 2 +
  ((3807 / 2000 : ℝ) + (243 / 400 : ℝ) * s5) * r ^ 5 * d1 * d0 +
  ((454743 / 80000 : ℝ) + (25947 / 16000 : ℝ) * s5) * r ^ 5 * d0 ^ 2 +
  ((11727 / 5000 : ℝ) + (4041 / 5000 : ℝ) * s5) * r ^ 4 * xs1 ^ 2 +
  ((-4671 / 2000 : ℝ) + (-441 / 400 : ℝ) * s5) * r ^ 4 * xs1 * d1 +
  ((-38637 / 10000 : ℝ) + (-14661 / 10000 : ℝ) * s5) * r ^ 4 * xs1 * d0 +
  ((208287 / 4000 : ℝ) + (50787 / 4000 : ℝ) * s5) * r ^ 4 * d1 ^ 2 +
  ((81 / 40 : ℝ) + (81 / 200 : ℝ) * s5) * r ^ 4 * d1 * d0 +
  ((253971 / 80000 : ℝ) + (12807 / 16000 : ℝ) * s5) * r ^ 4 * d0 ^ 2 +
  ((279 / 1250 : ℝ) + (9 / 250 : ℝ) * s5) * r ^ 3 * xs1 ^ 2 +
  ((-18 / 25 : ℝ) + (-99 / 250 : ℝ) * s5) * r ^ 3 * xs1 * d1 +
  ((-1863 / 2500 : ℝ) + (-81 / 500 : ℝ) * s5) * r ^ 3 * xs1 * d0 +
  ((1233 / 125 : ℝ) + (477 / 500 : ℝ) * s5) * r ^ 3 * d1 ^ 2 +
  (81 / 125 : ℝ) * r ^ 3 * d1 * d0 +
  ((513 / 800 : ℝ) + (927 / 4000 : ℝ) * s5) * r ^ 3 * d0 ^ 2
private def nsPerpD4 (s5 r : ℝ) : ℝ :=
  ((581013 / 5000 : ℝ) + (41553 / 800 : ℝ) * s5) * r ^ 9 +
  ((1679049 / 5000 : ℝ) + (2996433 / 20000 : ℝ) * s5) * r ^ 8 +
  ((6891723 / 20000 : ℝ) + (1522881 / 10000 : ℝ) * s5) * r ^ 7 +
  ((6688107 / 40000 : ℝ) + (2822553 / 40000 : ℝ) * s5) * r ^ 6 +
  ((18639 / 500 : ℝ) + (250713 / 20000 : ℝ) * s5) * r ^ 5 +
  ((27549 / 10000 : ℝ) + (2529 / 10000 : ℝ) * s5) * r ^ 4
private def nsPerpL4 (s5 r d1 d0 : ℝ) : ℝ :=
  ((581013 / 5000 : ℝ) + (41553 / 800 : ℝ) * s5) * r ^ 9 * d1 +
  ((1679049 / 5000 : ℝ) + (2996433 / 20000 : ℝ) * s5) * r ^ 8 * d1 +
  ((60507 / 40000 : ℝ) + (26973 / 40000 : ℝ) * s5) * r ^ 8 * d0 +
  ((6891723 / 20000 : ℝ) + (1522881 / 10000 : ℝ) * s5) * r ^ 7 * d1 +
  ((2349 / 1000 : ℝ) + (10287 / 10000 : ℝ) * s5) * r ^ 7 * d0 +
  ((6688107 / 40000 : ℝ) + (2822553 / 40000 : ℝ) * s5) * r ^ 6 * d1 +
  ((9801 / 20000 : ℝ) + (567 / 4000 : ℝ) * s5) * r ^ 6 * d0 +
  ((18639 / 500 : ℝ) + (250713 / 20000 : ℝ) * s5) * r ^ 5 * d1 +
  ((-3807 / 8000 : ℝ) + (-13041 / 40000 : ℝ) * s5) * r ^ 5 * d0 +
  ((27549 / 10000 : ℝ) + (2529 / 10000 : ℝ) * s5) * r ^ 4 * d1 +
  ((-81 / 625 : ℝ) + (-567 / 5000 : ℝ) * s5) * r ^ 4 * d0
private def nsPerpR4 (s5 r d1 d0 : ℝ) : ℝ :=
  ((581013 / 5000 : ℝ) + (41553 / 800 : ℝ) * s5) * r ^ 9 * d1 ^ 2 +
  ((4053969 / 800000 : ℝ) + (1807191 / 800000 : ℝ) * s5) * r ^ 9 * d0 ^ 2 +
  ((1679049 / 5000 : ℝ) + (2996433 / 20000 : ℝ) * s5) * r ^ 8 * d1 ^ 2 +
  ((60507 / 20000 : ℝ) + (26973 / 20000 : ℝ) * s5) * r ^ 8 * d1 * d0 +
  ((5223123 / 400000 : ℝ) + (92259 / 16000 : ℝ) * s5) * r ^ 8 * d0 ^ 2 +
  ((6891723 / 20000 : ℝ) + (1522881 / 10000 : ℝ) * s5) * r ^ 7 * d1 ^ 2 +
  ((2349 / 500 : ℝ) + (10287 / 5000 : ℝ) * s5) * r ^ 7 * d1 * d0 +
  ((2334663 / 200000 : ℝ) + (123849 / 25000 : ℝ) * s5) * r ^ 7 * d0 ^ 2 +
  ((6688107 / 40000 : ℝ) + (2822553 / 40000 : ℝ) * s5) * r ^ 6 * d1 ^ 2 +
  ((9801 / 10000 : ℝ) + (567 / 2000 : ℝ) * s5) * r ^ 6 * d1 * d0 +
  ((4074903 / 800000 : ℝ) + (300789 / 160000 : ℝ) * s5) * r ^ 6 * d0 ^ 2 +
  ((18639 / 500 : ℝ) + (250713 / 20000 : ℝ) * s5) * r ^ 5 * d1 ^ 2 +
  ((-3807 / 4000 : ℝ) + (-13041 / 20000 : ℝ) * s5) * r ^ 5 * d1 * d0 +
  ((70839 / 50000 : ℝ) + (45297 / 100000 : ℝ) * s5) * r ^ 5 * d0 ^ 2 +
  ((27549 / 10000 : ℝ) + (2529 / 10000 : ℝ) * s5) * r ^ 4 * d1 ^ 2 +
  ((-162 / 625 : ℝ) + (-567 / 2500 : ℝ) * s5) * r ^ 4 * d1 * d0 +
  ((153 / 25000 : ℝ) + (99 / 5000 : ℝ) * s5) * r ^ 4 * d0 ^ 2
private def nsPerpD5 (s5 r : ℝ) : ℝ :=
  ((38927871 / 200000 : ℝ) + (2784051 / 32000 : ℝ) * s5) * r ^ 11 +
  ((56739123 / 100000 : ℝ) + (101275353 / 400000 : ℝ) * s5) * r ^ 10 +
  ((490782969 / 800000 : ℝ) + (217280637 / 800000 : ℝ) * s5) * r ^ 9 +
  ((538452999 / 1600000 : ℝ) + (230317371 / 1600000 : ℝ) * s5) * r ^ 8 +
  ((37051821 / 320000 : ℝ) + (71235297 / 1600000 : ℝ) * s5) * r ^ 7 +
  ((491697 / 25000 : ℝ) + (4926231 / 800000 : ℝ) * s5) * r ^ 6 +
  ((-125109 / 400000 : ℝ) + (68031 / 400000 : ℝ) * s5) * r ^ 5
private def nsPerpL5 (s5 r d0 : ℝ) : ℝ :=
  ((38927871 / 200000 : ℝ) + (2784051 / 32000 : ℝ) * s5) * r ^ 11 * d0 +
  ((56739123 / 100000 : ℝ) + (101275353 / 400000 : ℝ) * s5) * r ^ 10 * d0 +
  ((490782969 / 800000 : ℝ) + (217280637 / 800000 : ℝ) * s5) * r ^ 9 * d0 +
  ((538452999 / 1600000 : ℝ) + (230317371 / 1600000 : ℝ) * s5) * r ^ 8 * d0 +
  ((37051821 / 320000 : ℝ) + (71235297 / 1600000 : ℝ) * s5) * r ^ 7 * d0 +
  ((491697 / 25000 : ℝ) + (4926231 / 800000 : ℝ) * s5) * r ^ 6 * d0 +
  ((-125109 / 400000 : ℝ) + (68031 / 400000 : ℝ) * s5) * r ^ 5 * d0
private def nsPerpR5 (s5 r d0 : ℝ) : ℝ :=
  ((38927871 / 200000 : ℝ) + (2784051 / 32000 : ℝ) * s5) * r ^ 11 * d0 ^ 2 +
  ((56739123 / 100000 : ℝ) + (101275353 / 400000 : ℝ) * s5) * r ^ 10 * d0 ^ 2 +
  ((490782969 / 800000 : ℝ) + (217280637 / 800000 : ℝ) * s5) * r ^ 9 * d0 ^ 2 +
  ((538452999 / 1600000 : ℝ) + (230317371 / 1600000 : ℝ) * s5) * r ^ 8 * d0 ^ 2 +
  ((37051821 / 320000 : ℝ) + (71235297 / 1600000 : ℝ) * s5) * r ^ 7 * d0 ^ 2 +
  ((491697 / 25000 : ℝ) + (4926231 / 800000 : ℝ) * s5) * r ^ 6 * d0 ^ 2 +
  ((-125109 / 400000 : ℝ) + (68031 / 400000 : ℝ) * s5) * r ^ 5 * d0 ^ 2
private lemma nsPerpD0_pos {r : ℝ} (hr : 0 < r) : 0 < nsPerpD0 r := by
  dsimp only [nsPerpD0]; positivity
private lemma nsPerpD1_pos {s5 r : ℝ} (hs5 : 0 ≤ s5) (hr : 0 < r) :
    0 < nsPerpD1 s5 r := by
  dsimp only [nsPerpD1]; positivity
private lemma nsPerpD2_pos {s5 r : ℝ} (hs5 : 0 ≤ s5) (hr : 0 < r) :
    0 < nsPerpD2 s5 r := by
  dsimp only [nsPerpD2]; positivity
private lemma nsPerpD3_pos {s5 r : ℝ} (hs5 : 0 ≤ s5) (hr : 0 < r) :
    0 < nsPerpD3 s5 r := by
  dsimp only [nsPerpD3]; positivity
private lemma nsPerpD4_pos {s5 r : ℝ} (hs5 : 0 ≤ s5) (hr : 0 < r) :
    0 < nsPerpD4 s5 r := by
  dsimp only [nsPerpD4]; positivity
private lemma nsPerpD5_pos {s5 r : ℝ} (hs5 : (2236 : ℝ) / 1000 < s5) (hr : 0 < r) :
    0 < nsPerpD5 s5 r := by
  have hc : 0 < (-125109 / 400000 : ℝ) + (68031 / 400000 : ℝ) * s5 := by linarith
  have hs5_nn : 0 ≤ s5 := by linarith
  dsimp only [nsPerpD5]; positivity
private lemma nsPerpR5_nonneg {s5 r d0 : ℝ}
    (hs5_sq : s5 ^ 2 = 5) (hs5_lb : (2236 : ℝ) / 1000 < s5) (hr : 0 < r) :
    0 ≤ nsPerpR5 s5 r d0 := by
  have hid : nsPerpD5 s5 r * nsPerpR5 s5 r d0 = (nsPerpL5 s5 r d0) ^ 2 := by
    dsimp only [nsPerpD5, nsPerpR5, nsPerpL5]
    linear_combination ((0 : ℝ)) * hs5_sq
  exact nonneg_of_mul_nonneg_right (by rw [hid]; positivity) (nsPerpD5_pos hs5_lb hr)
private lemma nsPerpR4_nonneg {s5 r d1 d0 : ℝ}
    (hs5_sq : s5 ^ 2 = 5) (hs5_nn : 0 ≤ s5) (hr : 0 < r)
    (hnext : 0 ≤ nsPerpR5 s5 r d0) :
    0 ≤ nsPerpR4 s5 r d1 d0 := by
  have hDprev : 0 < nsPerpD3 s5 r := nsPerpD3_pos hs5_nn hr
  have hDj : 0 < nsPerpD4 s5 r := nsPerpD4_pos hs5_nn hr
  have hid : nsPerpD4 s5 r * nsPerpR4 s5 r d1 d0 =
      (nsPerpL4 s5 r d1 d0) ^ 2 + nsPerpD3 s5 r * nsPerpR5 s5 r d0 := by
    dsimp only [nsPerpD4, nsPerpR4, nsPerpL4, nsPerpD3, nsPerpR5]
    linear_combination ((15411789 / 100000000 : ℝ) * r ^ 17 * d0 ^ 2 +
      (348330051 / 320000000 : ℝ) * r ^ 16 * d0 ^ 2 +
      (4010785227 / 1600000000 : ℝ) * r ^ 15 * d0 ^ 2 +
      (284229081 / 160000000 : ℝ) * r ^ 14 * d0 ^ 2 +
      (528691941 / 1600000000 : ℝ) * r ^ 13 * d0 ^ 2 +
      (1101650949 / 800000000 : ℝ) * r ^ 12 * d0 ^ 2 +
      (697939497 / 400000000 : ℝ) * r ^ 11 * d0 ^ 2 +
      (700432677 / 1600000000 : ℝ) * r ^ 10 * d0 ^ 2 +
      (-28127007 / 400000000 : ℝ) * r ^ 9 * d0 ^ 2 +
      (-1397493 / 100000000 : ℝ) * r ^ 8 * d0 ^ 2) * hs5_sq
  exact nonneg_of_mul_nonneg_right (by rw [hid]; positivity) hDj
private lemma nsPerpR3_nonneg {s5 r xs1 d1 d0 : ℝ}
    (hs5_sq : s5 ^ 2 = 5) (hs5_nn : 0 ≤ s5) (hr : 0 < r)
    (hnext : 0 ≤ nsPerpR4 s5 r d1 d0) :
    0 ≤ nsPerpR3 s5 r xs1 d1 d0 := by
  have hDprev : 0 < nsPerpD2 s5 r := nsPerpD2_pos hs5_nn hr
  have hDj : 0 < nsPerpD3 s5 r := nsPerpD3_pos hs5_nn hr
  have hid : nsPerpD3 s5 r * nsPerpR3 s5 r xs1 d1 d0 =
      (nsPerpL3 s5 r xs1 d1 d0) ^ 2 + nsPerpD2 s5 r * nsPerpR4 s5 r d1 d0 := by
    dsimp only [nsPerpD3, nsPerpR3, nsPerpL3, nsPerpD2, nsPerpR4]
    linear_combination ((56509893 / 80000000 : ℝ) * r ^ 14 * d1 ^ 2 +
      (608578677 / 80000000 : ℝ) * r ^ 13 * d1 ^ 2 + (177147 / 5000000 : ℝ) * r ^ 13 * d0 ^ 2 +
      (223185537 / 8000000 : ℝ) * r ^ 12 * d1 ^ 2 +
      (60551469 / 400000000 : ℝ) * r ^ 12 * d0 ^ 2 +
      (3575715111 / 80000000 : ℝ) * r ^ 11 * d1 ^ 2 +
      (-2158569 / 20000000 : ℝ) * r ^ 11 * d1 * d0 +
      (27707103 / 200000000 : ℝ) * r ^ 11 * d0 ^ 2 +
      (2712866337 / 80000000 : ℝ) * r ^ 10 * d1 ^ 2 +
      (-23983371 / 40000000 : ℝ) * r ^ 10 * d1 * d0 +
      (452709 / 400000000 : ℝ) * r ^ 10 * d0 ^ 2 + (484662609 / 40000000 : ℝ) * r ^ 9 * d1 ^ 2 +
      (-8136369 / 8000000 : ℝ) * r ^ 9 * d1 * d0 + (6226389 / 100000000 : ℝ) * r ^ 9 * d0 ^ 2 +
      (4001481 / 3200000 : ℝ) * r ^ 8 * d1 ^ 2 + (-7128891 / 10000000 : ℝ) * r ^ 8 * d1 * d0 +
      (3273939 / 25000000 : ℝ) * r ^ 8 * d0 ^ 2 + (-4757859 / 20000000 : ℝ) * r ^ 7 * d1 ^ 2 +
      (-497907 / 2500000 : ℝ) * r ^ 7 * d1 * d0 + (59049 / 1250000 : ℝ) * r ^ 7 * d0 ^ 2 +
      (-27621 / 1000000 : ℝ) * r ^ 6 * d1 ^ 2 + (-729 / 62500 : ℝ) * r ^ 6 * d1 * d0) * hs5_sq
  exact nonneg_of_mul_nonneg_right (by rw [hid]; positivity) hDj
private lemma nsPerpR2_nonneg {s5 r xs0 xs1 d1 d0 : ℝ}
    (hs5_sq : s5 ^ 2 = 5) (hs5_nn : 0 ≤ s5) (hr : 0 < r)
    (hnext : 0 ≤ nsPerpR3 s5 r xs1 d1 d0) :
    0 ≤ nsPerpR2 s5 r xs0 xs1 d1 d0 := by
  have hDprev : 0 < nsPerpD1 s5 r := nsPerpD1_pos hs5_nn hr
  have hDj : 0 < nsPerpD2 s5 r := nsPerpD2_pos hs5_nn hr
  have hid : nsPerpD2 s5 r * nsPerpR2 s5 r xs0 xs1 d1 d0 =
      (nsPerpL2 s5 r xs0 xs1 d1 d0) ^ 2 + nsPerpD1 s5 r * nsPerpR3 s5 r xs1 d1 d0 := by
    dsimp only [nsPerpD2, nsPerpR2, nsPerpL2, nsPerpD1, nsPerpR3]
    linear_combination ((-72171 / 4000000 : ℝ) * r ^ 10 * xs1 ^ 2 +
      (-19683 / 125000 : ℝ) * r ^ 9 * xs1 ^ 2 +
      (-417717 / 1000000 : ℝ) * r ^ 8 * xs1 ^ 2 + (729 / 25000 : ℝ) * r ^ 8 * xs1 * d0 +
      (-104247 / 250000 : ℝ) * r ^ 7 * xs1 ^ 2 + (2187 / 25000 : ℝ) * r ^ 7 * xs1 * d0 +
      (2349 / 10000 : ℝ) * r ^ 7 * d1 ^ 2 + (-7371 / 62500 : ℝ) * r ^ 6 * xs1 ^ 2 +
      (-81 / 5000 : ℝ) * r ^ 6 * xs1 * d1 + (2187 / 25000 : ℝ) * r ^ 6 * xs1 * d0 +
      (567 / 1250 : ℝ) * r ^ 6 * d1 ^ 2 + (81 / 10000 : ℝ) * r ^ 5 * xs1 ^ 2 +
      (-81 / 2500 : ℝ) * r ^ 5 * xs1 * d1 + (729 / 25000 : ℝ) * r ^ 5 * xs1 * d0 +
      (81 / 400 : ℝ) * r ^ 5 * d1 ^ 2 + (-81 / 5000 : ℝ) * r ^ 4 * xs1 * d1 +
      (-81 / 5000 : ℝ) * r ^ 4 * d1 ^ 2) * hs5_sq
  exact nonneg_of_mul_nonneg_right (by rw [hid]; positivity) hDj
private lemma nsPerpR1_nonneg {s5 r gp xs0 xs1 d1 d0 : ℝ}
    (hs5_sq : s5 ^ 2 = 5) (hs5_nn : 0 ≤ s5) (hr : 0 < r)
    (hnext : 0 ≤ nsPerpR2 s5 r xs0 xs1 d1 d0) :
    0 ≤ nsPerpR1 s5 r gp xs0 xs1 d1 d0 := by
  have hDprev : 0 < nsPerpD0 r := nsPerpD0_pos hr
  have hDj : 0 < nsPerpD1 s5 r := nsPerpD1_pos hs5_nn hr
  have hid : nsPerpD1 s5 r * nsPerpR1 s5 r gp xs0 xs1 d1 d0 =
      (nsPerpL1 s5 r gp xs0 xs1 d0) ^ 2 + nsPerpD0 r * nsPerpR2 s5 r xs0 xs1 d1 d0 := by
    dsimp only [nsPerpD1, nsPerpR1, nsPerpL1, nsPerpD0, nsPerpR2]
    linear_combination ((-729 / 4000 : ℝ) * r ^ 6 * xs0 * xs1 +
      (2511 / 10000 : ℝ) * r ^ 6 * xs1 ^ 2 +
      (-567 / 2000 : ℝ) * r ^ 5 * xs0 * xs1 + (2673 / 8000 : ℝ) * r ^ 5 * xs1 ^ 2 +
      (-81 / 800 : ℝ) * r ^ 5 * xs1 * d0 + (2349 / 1600 : ℝ) * r ^ 5 * d1 ^ 2 +
      (-81 / 800 : ℝ) * r ^ 4 * xs1 * d1 + (-81 / 800 : ℝ) * r ^ 4 * d1 ^ 2) * hs5_sq
  exact nonneg_of_mul_nonneg_right (by rw [hid]; positivity) hDj
private lemma nsPerpR0_nonneg {s5 r x0 gp xs0 xs1 d1 d0 : ℝ}
    (hs5_sq : s5 ^ 2 = 5) (hr : 0 < r)
    (hnext : 0 ≤ nsPerpR1 s5 r gp xs0 xs1 d1 d0) :
    0 ≤ nsPerpR0 s5 r x0 gp xs0 xs1 d1 d0 := by
  have hD0 : 0 < nsPerpD0 r := nsPerpD0_pos hr
  have hid : nsPerpD0 r * nsPerpR0 s5 r x0 gp xs0 xs1 d1 d0 = (nsPerpL0 r x0 gp xs0) ^ 2 +
    nsPerpR1 s5 r gp xs0 xs1 d1 d0 := by
    dsimp only [nsPerpD0, nsPerpR0, nsPerpL0, nsPerpR1]
    linear_combination ((0 : ℝ)) * hs5_sq
  exact nonneg_of_mul_nonneg_right (by rw [hid]; positivity) hD0

/-- Scalar sum-of-squares inequality certifying the consensus-orthogonal component of the two-step
smooth non-strongly convex Lyapunov bound at `t₁ = (1 + √5) / 2` for any positive penalty ratio
`r = β₀ / L > 0`. -/
theorem ns_step_two_perp_scalar_le (x0 xs0 xs1 d0 d1 gp r : ℝ) (hr : 0 < r) :
    let s5 := Real.sqrt 5
    let t1 := (1 + s5) / 2
    let g0 := x0 - (1 + r) * xs0
    let x1 := xs0 + d0
    let g1 := x1 - (1 + r * t1 ^ 2) * xs1
    let x2 := xs1 + d1
    let w2 := t1 * x2 - (t1 - 1) * x1
    let rhsF := (9 / 5 : ℝ) * (g0 * x0 - (1 / 2) * (gp - g0) ^ 2) +
      (9 / 5 : ℝ) * (g1 * (x1 - x0) - (1 / 2) * (g0 - g1) ^ 2) +
      t1 * (g1 * x1 - (1 / 2) * (gp - g1) ^ 2) +
      (4 / 5 : ℝ) * (gp * (-x1) - (1 / 2) * (g1 - gp) ^ 2) +
      t1 ^ 2 * (g1 * (x2 - x1) + (1 / 2) * (x2 - x1) ^ 2)
    rhsF - t1 ^ 2 * gp * x2 + (r * t1 ^ 2 * x2 + gp) ^ 2 / (2 * r) + (1 / 2) * w2 ^ 2 ≤
      (9 / 10 : ℝ) * (gp ^ 2 / r + x0 ^ 2) +
        (67 / 20 : ℝ) * ((1 + r) / 2 * d0 ^ 2) +
        32 * ((1 + r * t1 ^ 2) / 2 * d1 ^ 2) := by
  intro s5 t1 g0 x1 g1 x2 w2 rhsF
  have hs5 : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_nn : 0 ≤ s5 := Real.sqrt_nonneg 5
  have hs5_lb : (2236 : ℝ) / 1000 < s5 := by
    rw [show s5 = Real.sqrt 5 from rfl, Real.lt_sqrt (by norm_num)]
    norm_num
  have hR5 := nsPerpR5_nonneg (d0 := d0) hs5 hs5_lb hr
  have hR4 := nsPerpR4_nonneg (d1 := d1) hs5 hs5_nn hr hR5
  have hR3 := nsPerpR3_nonneg (xs1 := xs1) hs5 hs5_nn hr hR4
  have hR2 := nsPerpR2_nonneg (xs0 := xs0) hs5 hs5_nn hr hR3
  have hR1 := nsPerpR1_nonneg (gp := gp) hs5 hs5_nn hr hR2
  have hR0 := nsPerpR0_nonneg (x0 := x0) hs5 hr hR1
  have hR0_raw : r * ((9 / 10 : ℝ) * x0 ^ 2 +
      (67 / 20 : ℝ) * ((1 + r) / 2 * d0 ^ 2) +
      32 * ((1 + r * t1 ^ 2) / 2 * d1 ^ 2) - rhsF +
      t1 ^ 2 * gp * x2 - (1 / 2) * w2 ^ 2) +
      (9 / 10 : ℝ) * gp ^ 2 - (r * t1 ^ 2 * x2 + gp) ^ 2 / 2 =
      nsPerpR0 s5 r x0 gp xs0 xs1 d1 d0 := by
    dsimp only [rhsF, w2, x2, g1, x1, g0, t1]
    dsimp only [nsPerpR0]
    linear_combination (((-9 / 20 : ℝ) * r ^ 3 * xs0 * xs1 +
      ((179 / 80 : ℝ) + (51 / 80 : ℝ) * s5) * r ^ 3 * xs1 ^ 2 +
      ((23 / 40 : ℝ) + (1 / 8 : ℝ) * s5) * r ^ 2 * gp * xs1 +
      ((-33 / 20 : ℝ) + (-1 / 4 : ℝ) * s5) * r ^ 2 * xs0 * xs1 +
      ((61 / 40 : ℝ) + (1 / 4 : ℝ) * s5) * r ^ 2 * xs1 ^ 2 +
      ((-6 / 5 : ℝ) + (-1 / 4 : ℝ) * s5) * r ^ 2 * xs1 * d0 +
      ((7 / 2 : ℝ) + (-1 / 8 : ℝ) * s5) * r ^ 2 * d1 ^ 2 + (1 / 4 : ℝ) * r * xs0 * d1 +
      (-1 / 4 : ℝ) * r * xs1 * d1 + (-1 / 4 : ℝ) * r * d1 ^ 2 + (1 / 4 : ℝ) * r * d1 * d0) +
      (r ^ 2 * (-1 / 16 * d0 * xs1 - 1 / 32 * d1 ^ 2 - 1 / 16 * xs0 * xs1 + 1 / 32 * xs1 ^ 2) +
        r ^ 3 * xs1 ^ 2 * (51 / 320 + 1 / 64 * s5)) * (s5 ^ 2 - 5)) * hs5
  have hrew : r * (((9 / 10 : ℝ) * (gp ^ 2 / r + x0 ^ 2) +
      (67 / 20 : ℝ) * ((1 + r) / 2 * d0 ^ 2) +
      32 * ((1 + r * t1 ^ 2) / 2 * d1 ^ 2)) -
      (rhsF - t1 ^ 2 * gp * x2 + (r * t1 ^ 2 * x2 + gp) ^ 2 / (2 * r) +
        (1 / 2) * w2 ^ 2)) = nsPerpR0 s5 r x0 gp xs0 xs1 d1 d0 := by
    rw [← hR0_raw]; field_simp [ne_of_gt hr]; ring
  rw [← hrew] at hR0
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hR0 hr)

end ScalarSOS

end Papers.arxiv_1810_01053
