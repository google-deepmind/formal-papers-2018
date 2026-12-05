module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Golibjon Botirov, Benedikt Jahnel, "Phase
   transitions for a model with uncountable spin space on the Cayley tree: the general case",
   arXiv:1803.02867v1, https://arxiv.org/abs/1803.02867v1. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1803_02867.BifurcationAnalysis

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-Point Classification of $V_{k,n}$ and Positive Hammerstein Solutions

Complete classification of all fixed points of the 2-dimensional reduced operator $V_{k,n}$ on
$\mathbb{R}^2$ for $k \ge 2$, $n \in \mathbb{N}$, and $0 \le \theta < 1$, together with the
classification of strictly positive fixed points of the Hammerstein integral operator $H_k$
(Proposition 3.3 and Table 1 of Golibjon Botirov and Benedikt Jahnel, *Phase transitions for a
model with uncountable spin space on the Cayley tree: the general case*, `arXiv:1803.02867v1`).

## Main declarations (`Papers.arxiv_1803_02867.*`)

- `branchX0`, `branchY0`: coordinates $x_0 = F_2(z_0)^{1/(1-k)} > 0$ and
  $y_0 = F_1(z_0) F_2(z_0)^{k/(1-k)} > 0$ of the nontrivial fixed-point branch induced by the
  unique positive root $z_0$ of $P(z)$ for $\theta_{\rm c} < \theta < 1$.
- `oddAxisY`: positive ordinate $y_* > 0$ of the $x = 0$ fixed-point branch $(0, \pm y_*)$
  present for odd $k \ge 3$ and $0 < \theta < 1$.
- `proposition2_fixedPoints_even`, `proposition2_fixedPoints_odd`: complete characterization of
  fixed points of $V_{k,n}$ on $\mathbb{R}^2$ for even and odd $k \ge 2$.
- `proposition2_positive_fixedPoints`: Proposition 3.3 (and Table 1),
  proving a unique strictly positive fixed point of $H_k$ for $0 \le \theta \le \theta_{\rm c}$ and
  exactly three distinct strictly positive fixed points for $\theta_{\rm c} < \theta < 1$.
- `erratum_odd_k_zero_x_counterexample`: explicit witness $(0, \sqrt{10})$ for $(k, n, \theta) =
  (3, 0, \tfrac{1}{2})$ showing the omitted $x = 0$ fixed-point branch of $V_{k,n}$ for odd $k$
  does not produce a positive Hammerstein solution.

## Source correspondence

- Proposition 3.3, Table 1, and Section 4 (proof of Proposition 3.3): `branchX0`, `branchY0`,
  `oddAxisY`, `proposition2_fixedPoints_even`, `proposition2_fixedPoints_odd`,
  `proposition2_positive_fixedPoints`.
- See `README.md#formalization-notes`: `erratum_odd_k_zero_x_counterexample`.
-/

public section

open Polynomial MeasureTheory Set Filter
open scoped BigOperators

namespace Papers.arxiv_1803_02867

/-! ### 1. Power-Equation Helpers and Symmetries of $V_{k,n}$ -/

section PowerHelpers

private lemma rpow_inv_one_sub_pow_sub_one {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : 0 < c) :
    (c ^ ((1 - (k : ℝ))⁻¹)) ^ (k - 1) = c⁻¹ := by
  have hk1 : (1 : ℝ) - (k : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le, hcast]
  have hexp : (1 - (k : ℝ))⁻¹ * ((k : ℝ) - 1) = -1 := by
    field_simp [hk1]
    ring
  rw [hexp, Real.rpow_neg_one]

private lemma pow_sub_one_eq_inv_iff_of_even {k : ℕ} (hk : 2 ≤ k) (hk_even : Even k)
    {c : ℝ} (hc : 0 < c) (x : ℝ) :
    x ^ (k - 1) = c⁻¹ ↔ x = c ^ ((1 - (k : ℝ))⁻¹) := by
  constructor
  · intro hx
    have hodd : Odd (k - 1) := by
      rcases hk_even with ⟨s, rfl⟩
      exact ⟨s - 1, by omega⟩
    have hx_pos : 0 < x := by
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hneg
      · rw [zero_pow (by omega : k - 1 ≠ 0)] at hx
        have : 0 < c⁻¹ := inv_pos.mpr hc
        linarith
      · have hpow_neg : x ^ (k - 1) < 0 := by
          simpa [zero_pow (by omega : k - 1 ≠ 0)] using hodd.strictMono_pow hneg
        have : 0 < c⁻¹ := inv_pos.mpr hc
        linarith
    apply hodd.strictMono_pow.injective
    dsimp only
    rw [hx, rpow_inv_one_sub_pow_sub_one hk hc]
  · rintro rfl
    exact rpow_inv_one_sub_pow_sub_one hk hc

private lemma pow_sub_one_eq_inv_iff_of_odd {k : ℕ} (hk : 2 ≤ k) (hk_odd : Odd k)
    {c : ℝ} (hc : 0 < c) (x : ℝ) :
    x ^ (k - 1) = c⁻¹ ↔ x = c ^ ((1 - (k : ℝ))⁻¹) ∨ x = -(c ^ ((1 - (k : ℝ))⁻¹)) := by
  obtain ⟨s, rfl⟩ := hk_odd
  have hs1 : 1 ≤ s := by omega
  have hsub : 2 * s + 1 - 1 = 2 * s := by omega
  have hexp_eq : 2 * s = 2 * s + 1 - 1 := hsub.symm
  rw [hsub]
  have hev : Even (2 * s) := ⟨s, by ring⟩
  have hr_pos : 0 < c ^ ((1 - ((2 * s + 1 : ℕ) : ℝ))⁻¹) := Real.rpow_pos_of_pos hc _
  constructor
  · intro hx
    have habs_pow : |x| ^ (2 * s) = (c ^ ((1 - ((2 * s + 1 : ℕ) : ℝ))⁻¹)) ^ (2 * s) := by
      rw [hev.pow_abs, hx]
      conv_rhs => rw [hexp_eq]
      exact (rpow_inv_one_sub_pow_sub_one hk hc).symm
    have habs_eq : |x| = c ^ ((1 - ((2 * s + 1 : ℕ) : ℝ))⁻¹) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := pow_lt_pow_left₀ hlt (abs_nonneg x) (by omega : 2 * s ≠ 0)
        linarith
      · have := pow_lt_pow_left₀ hgt hr_pos.le (by omega : 2 * s ≠ 0)
        linarith
    exact abs_eq hr_pos.le |>.mp habs_eq
  · rintro (rfl | rfl)
    · conv_lhs => rw [hexp_eq]
      exact rpow_inv_one_sub_pow_sub_one hk hc
    · rw [hev.neg_pow]
      conv_lhs => rw [hexp_eq]
      exact rpow_inv_one_sub_pow_sub_one hk hc

end PowerHelpers

/-! ### 2. Nontrivial Branch $(x_0, y_0)$ and Basic Fixed Points of $V_{k,n}$ -/

section BranchFixedPoints

/-- First coordinate $x_0(z_0) = F_2(z_0)^{1/(1-k)}$ of the nontrivial fixed-point branch of
$V_{k,n}$. -/
@[expose] noncomputable def branchX0 (k n : ℕ) (z₀ : ℝ) : ℝ :=
  ((reducedEvenPoly k n).eval z₀) ^ ((1 - (k : ℝ))⁻¹)

/-- Definitional unfolding of `branchX0`. -/
theorem branchX0_def (k n : ℕ) (z₀ : ℝ) :
    branchX0 k n z₀ = ((reducedEvenPoly k n).eval z₀) ^ ((1 - (k : ℝ))⁻¹) := rfl

/-- Second coordinate $y_0(z_0) = F_1(z_0) F_2(z_0)^{k/(1-k)}$ of the nontrivial fixed-point
branch of $V_{k,n}$. -/
@[expose] noncomputable def branchY0 (k n : ℕ) (z₀ : ℝ) : ℝ :=
  (reducedOddPoly k n).eval z₀ * ((reducedEvenPoly k n).eval z₀) ^ ((k : ℝ) / (1 - (k : ℝ)))

/-- Definitional unfolding of `branchY0`. -/
theorem branchY0_def (k n : ℕ) (z₀ : ℝ) :
    branchY0 k n z₀ =
      (reducedOddPoly k n).eval z₀ *
        ((reducedEvenPoly k n).eval z₀) ^ ((k : ℝ) / (1 - (k : ℝ))) := rfl

/-- Strict positivity $x_0(z_0) > 0$. -/
theorem branchX0_pos (k n : ℕ) (z₀ : ℝ) : 0 < branchX0 k n z₀ :=
  Real.rpow_pos_of_pos (reducedEvenPoly_eval_pos k n z₀) _

private lemma reducedPolyP_eval_zero (k n : ℕ) (θ : ℝ) :
    (reducedPolyP k n θ).eval 0 = 0 := by
  rw [reducedPolyP_eval_eq_mul_Q, zero_mul]

private lemma theta_mul_reducedOddPoly_eval {k : ℕ} (n : ℕ) {θ z₀ : ℝ}
    (hz₀_eval : (reducedPolyP k n θ).eval z₀ = 0) :
    θ * (reducedOddPoly k n).eval z₀ = z₀ * (reducedEvenPoly k n).eval z₀ := by
  rw [reducedPolyP_eval] at hz₀_eval
  linarith

/-- Strict positivity $y_0(z_0) > 0$ at any positive root $z_0 > 0$ of $P(z)$ for $\theta > 0$. -/
theorem branchY0_pos (k n : ℕ) {θ z₀ : ℝ} (hθ0 : 0 < θ) (hz₀_pos : 0 < z₀)
    (hz₀_eval : (reducedPolyP k n θ).eval z₀ = 0) :
    0 < branchY0 k n z₀ := by
  have hE_pos : 0 < (reducedEvenPoly k n).eval z₀ := reducedEvenPoly_eval_pos k n z₀
  have hrel : θ * (reducedOddPoly k n).eval z₀ = z₀ * (reducedEvenPoly k n).eval z₀ :=
    theta_mul_reducedOddPoly_eval n hz₀_eval
  have hO_pos : 0 < (reducedOddPoly k n).eval z₀ := by
    have hprod : 0 < θ * (reducedOddPoly k n).eval z₀ := by
      rw [hrel]
      exact mul_pos hz₀_pos hE_pos
    exact pos_of_mul_pos_right hprod hθ0.le
  rw [branchY0_def]
  exact mul_pos hO_pos (Real.rpow_pos_of_pos hE_pos _)

/-- Consistency identity $\theta y_0(z_0) / x_0(z_0) = z_0$ at any root $z_0$ of $P(z)$. -/
theorem theta_mul_branchY0_div_branchX0 {k : ℕ} (hk : 2 ≤ k) (n : ℕ) {θ z₀ : ℝ}
    (hz₀_eval : (reducedPolyP k n θ).eval z₀ = 0) :
    θ * branchY0 k n z₀ / branchX0 k n z₀ = z₀ := by
  have hk1 : (1 : ℝ) - (k : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hE_pos : 0 < (reducedEvenPoly k n).eval z₀ := reducedEvenPoly_eval_pos k n z₀
  have hrel : θ * (reducedOddPoly k n).eval z₀ = z₀ * (reducedEvenPoly k n).eval z₀ :=
    theta_mul_reducedOddPoly_eval n hz₀_eval
  rw [branchX0_def, branchY0_def]
  set E := (reducedEvenPoly k n).eval z₀
  set O := (reducedOddPoly k n).eval z₀
  have hdiv_rpow :
      E ^ ((k : ℝ) / (1 - (k : ℝ))) / E ^ ((1 - (k : ℝ))⁻¹) = E⁻¹ := by
    rw [← Real.rpow_sub hE_pos]
    have hexp : (k : ℝ) / (1 - (k : ℝ)) - (1 - (k : ℝ))⁻¹ = -1 := by
      field_simp [hk1]
      ring
    rw [hexp, Real.rpow_neg_one]
  calc θ * (O * E ^ ((k : ℝ) / (1 - (k : ℝ)))) / E ^ ((1 - (k : ℝ))⁻¹)
    _ = (θ * O) * (E ^ ((k : ℝ) / (1 - (k : ℝ))) / E ^ ((1 - (k : ℝ))⁻¹)) := by ring
    _ = (z₀ * E) * E⁻¹ := by rw [hrel, hdiv_rpow]
    _ = z₀ := by field_simp [hE_pos.ne']

private lemma branchX0_pow_k {k : ℕ} (n : ℕ) (z₀ : ℝ) :
    (branchX0 k n z₀) ^ k = ((reducedEvenPoly k n).eval z₀) ^ ((k : ℝ) / (1 - (k : ℝ))) := by
  have hE_pos : 0 < (reducedEvenPoly k n).eval z₀ := reducedEvenPoly_eval_pos k n z₀
  rw [branchX0_def, ← Real.rpow_natCast, ← Real.rpow_mul hE_pos.le]
  congr 1
  ring

private lemma branchX0_pow_k_mul_even {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (z₀ : ℝ) :
    (branchX0 k n z₀) ^ k * (reducedEvenPoly k n).eval z₀ = branchX0 k n z₀ := by
  have hk1 : (1 : ℝ) - (k : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hE_pos : 0 < (reducedEvenPoly k n).eval z₀ := reducedEvenPoly_eval_pos k n z₀
  rw [branchX0_pow_k, branchX0_def]
  set E := (reducedEvenPoly k n).eval z₀
  conv_lhs => rhs; rw [← Real.rpow_one E]
  rw [← Real.rpow_add hE_pos]
  congr 1
  field_simp [hk1]
  ring

/-- The point $(x_0(z_0), y_0(z_0))$ is a fixed point of $V_{k,n}$ whenever $P(z_0) = 0$. -/
theorem reducedOp_branchX0_branchY0 {k : ℕ} (hk : 2 ≤ k) (n : ℕ) {θ z₀ : ℝ}
    (hz₀_eval : (reducedPolyP k n θ).eval z₀ = 0) :
    reducedOp k n θ (branchX0 k n z₀, branchY0 k n z₀) =
      (branchX0 k n z₀, branchY0 k n z₀) := by
  have hx_ne : branchX0 k n z₀ ≠ 0 := (branchX0_pos k n z₀).ne'
  rw [reducedOp_eq_eval_of_ne_zero k n θ hx_ne,
    theta_mul_branchY0_div_branchX0 hk n hz₀_eval,
    branchX0_pow_k_mul_even hk n z₀, branchX0_pow_k, branchY0_def]
  ring_nf

/-- The reflected point $(x_0(z_0), -y_0(z_0))$ is also a fixed point of $V_{k,n}$ whenever
$P(z_0) = 0$. -/
theorem reducedOp_branchX0_neg_branchY0 {k : ℕ} (hk : 2 ≤ k) (n : ℕ) {θ z₀ : ℝ}
    (hz₀_eval : (reducedPolyP k n θ).eval z₀ = 0) :
    reducedOp k n θ (branchX0 k n z₀, -branchY0 k n z₀) =
      (branchX0 k n z₀, -branchY0 k n z₀) := by
  have hx_ne : branchX0 k n z₀ ≠ 0 := (branchX0_pos k n z₀).ne'
  have hz_neg : θ * (-branchY0 k n z₀) / branchX0 k n z₀ = -z₀ := by
    calc θ * (-branchY0 k n z₀) / branchX0 k n z₀
      _ = -(θ * branchY0 k n z₀ / branchX0 k n z₀) := by ring
      _ = -z₀ := by rw [theta_mul_branchY0_div_branchX0 hk n hz₀_eval]
  rw [reducedOp_eq_eval_of_ne_zero k n θ hx_ne, hz_neg,
    reducedEvenPoly_eval_neg, reducedOddPoly_eval_neg,
    branchX0_pow_k_mul_even hk n z₀, branchX0_pow_k, branchY0_def]
  ring_nf

/-- Odd central symmetry $V_{k,n}(-x, -y) = -V_{k,n}(x, y)$ when $k$ is odd. -/
theorem reducedOp_neg_of_odd {k : ℕ} (hk_odd : Odd k) (n : ℕ) (θ x y : ℝ) :
    reducedOp k n θ (-x, -y) = -reducedOp k n θ (x, y) := by
  ext
  · simp only [Prod.fst_neg, reducedOp_fst, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : 2 * j ≤ k
    · have hodd_sub : Odd (k - 2 * j) := by
        rcases hk_odd with ⟨s, rfl⟩
        exact ⟨s - j, by omega⟩
      have hev_pow : Even (2 * j) := ⟨j, by ring⟩
      rw [hodd_sub.neg_pow, show θ * -y = -(θ * y) by ring, hev_pow.neg_pow]
      ring
    · have hch : Nat.choose k (2 * j) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hch]
  · simp only [Prod.snd_neg, reducedOp_snd, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : 2 * j + 1 ≤ k
    · have hev_sub : Even (k - (2 * j + 1)) := by
        rcases hk_odd with ⟨s, rfl⟩
        exact ⟨s - j, by omega⟩
      have hodd_pow : Odd (2 * j + 1) := ⟨j, rfl⟩
      rw [hev_sub.neg_pow, show θ * -y = -(θ * y) by ring, hodd_pow.neg_pow]
      ring
    · have hch : Nat.choose k (2 * j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hch]

/-- $(0, 0)$ is a fixed point of $V_{k,n}$ for every $k \ge 2$. -/
theorem reducedOp_zero_zero {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (θ : ℝ) :
    reducedOp k n θ (0, 0) = (0, 0) := by
  ext
  · simp only [reducedOp_fst]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hjk : 2 * j ≤ k
    · rcases eq_or_ne j 0 with rfl | hj0
      · simp [zero_pow (by omega : k ≠ 0)]
      · simp [zero_pow (by omega : 2 * j ≠ 0)]
    · simp [Nat.choose_eq_zero_of_lt (by omega : k < 2 * j)]
  · simp only [reducedOp_snd]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [zero_pow (by omega : 2 * j + 1 ≠ 0)]

/-- $(1, 0)$ is a fixed point of $V_{k,n}$ for all $k, n, \theta$. -/
theorem reducedOp_one_zero (k n : ℕ) (θ : ℝ) :
    reducedOp k n θ (1, 0) = (1, 0) := by
  rw [reducedOp_eq_eval_of_ne_zero k n θ one_ne_zero, mul_zero, zero_div,
    reducedEvenPoly_eval, reducedOddPoly_eval, Finset.sum_range_succ', Finset.sum_range_succ']
  have hm : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  simp [div_self hm]

/-- $(-1, 0)$ is a fixed point of $V_{k,n}$ whenever $k$ is odd. -/
theorem reducedOp_neg_one_zero {k : ℕ} (hk_odd : Odd k) (n : ℕ) (θ : ℝ) :
    reducedOp k n θ (-1, 0) = (-1, 0) := by
  have h := reducedOp_neg_of_odd hk_odd n θ 1 0
  simp only [neg_zero] at h
  rw [h, reducedOp_one_zero]
  ext <;> simp

end BranchFixedPoints

/-! ### 3. The $x = 0$ Axis and Complete Fixed-Point Classification of $V_{k,n}$ -/

section FixedPointClassification

/-- Positive ordinate $y_* = \left(\frac{2n+1}{2n+2+k} 2^{(k-1)/(2n+1)} \theta^k\right)^{1/(1-k)}$
of the $x = 0$ fixed-point branch $(0, \pm y_*)$ of $V_{k,n}$ for odd $k \ge 3$ and $\theta > 0$. -/
@[expose] noncomputable def oddAxisY (k n : ℕ) (θ : ℝ) : ℝ :=
  (((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2 + (k : ℝ))) *
    (2 : ℝ) ^ (((k : ℝ) - 1) / (2 * (n : ℝ) + 1)) * θ ^ k) ^ ((1 - (k : ℝ))⁻¹)

/-- Definitional unfolding of `oddAxisY`. -/
theorem oddAxisY_def (k n : ℕ) (θ : ℝ) :
    oddAxisY k n θ =
      (((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2 + (k : ℝ))) *
        (2 : ℝ) ^ (((k : ℝ) - 1) / (2 * (n : ℝ) + 1)) * θ ^ k) ^ ((1 - (k : ℝ))⁻¹) := rfl

/-- Strict positivity $y_* > 0$ for $\theta > 0$. -/
theorem oddAxisY_pos (k n : ℕ) {θ : ℝ} (hθ0 : 0 < θ) : 0 < oddAxisY k n θ := by
  rw [oddAxisY_def]
  exact Real.rpow_pos_of_pos (by positivity) _

private lemma reducedOp_zero_snd_of_even {k : ℕ} (hk_even : Even k) (n : ℕ) (θ y : ℝ) :
    (reducedOp k n θ (0, y)).2 = 0 := by
  simp only [reducedOp_snd]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hjk : 2 * j + 1 ≤ k
  · have hne : k - (2 * j + 1) ≠ 0 := by
      rcases hk_even with ⟨s, rfl⟩
      omega
    simp [zero_pow hne]
  · simp [Nat.choose_eq_zero_of_lt (by omega : k < 2 * j + 1)]

private lemma reducedOp_zero_fst_of_odd {k : ℕ} (hk_odd : Odd k) (n : ℕ) (θ y : ℝ) :
    (reducedOp k n θ (0, y)).1 = 0 := by
  simp only [reducedOp_fst]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hjk : 2 * j ≤ k
  · have hne : k - 2 * j ≠ 0 := by
      rcases hk_odd with ⟨s, rfl⟩
      omega
    simp [zero_pow hne]
  · simp [Nat.choose_eq_zero_of_lt (by omega : k < 2 * j)]

private lemma reducedOp_zero_snd_of_odd {k : ℕ} (hk_odd : Odd k) (n : ℕ) (θ y : ℝ) :
    (reducedOp k n θ (0, y)).2 =
      (((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2 + (k : ℝ))) *
        (2 : ℝ) ^ (((k : ℝ) - 1) / (2 * (n : ℝ) + 1)) * θ ^ k) * y ^ k := by
  have hk_eq : 2 * (k / 2) + 1 = k := by
    rcases hk_odd with ⟨s, rfl⟩
    omega
  simp only [reducedOp_snd]
  rw [Finset.sum_eq_single (k / 2)]
  · have hcast_j : 2 * ((k / 2 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      have : ((2 * (k / 2) + 1 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hk_eq
      push_cast at this
      linarith
    have hden : 2 * (n : ℝ) + 2 + 2 * ((k / 2 : ℕ) : ℝ) + 1 = 2 * (n : ℝ) + 2 + (k : ℝ) := by
      linarith
    rw [hk_eq, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul, mul_one,
      hden, hcast_j, mul_pow]
    ring
  · intro j hj hne
    have hj_le : j ≤ k / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : k - (2 * j + 1) ≠ 0 := by omega
    simp [zero_pow hsub]
  · intro hmem
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hmem

/-- On the $x = 0$ axis, when $k \ge 2$ is even, $(0, 0)$ is the unique fixed point of $V_{k,n}$.
-/
theorem reducedOp_zero_fst_iff_of_even {k : ℕ} (hk : 2 ≤ k) (hk_even : Even k)
    (n : ℕ) (θ y : ℝ) :
    reducedOp k n θ (0, y) = (0, y) ↔ y = 0 := by
  constructor
  · intro hfix
    have hy := congrArg Prod.snd hfix
    rw [reducedOp_zero_snd_of_even hk_even] at hy
    exact hy.symm
  · rintro rfl
    exact reducedOp_zero_zero hk n θ

/-- On the $x = 0$ axis, when $k \ge 2$ is odd and $\theta = 0$, $(0, 0)$ is the unique fixed
point of $V_{k,n}$. -/
theorem reducedOp_zero_fst_iff_of_odd_zero {k : ℕ} (hk : 2 ≤ k) (hk_odd : Odd k)
    (n : ℕ) (y : ℝ) :
    reducedOp k n 0 (0, y) = (0, y) ↔ y = 0 := by
  constructor
  · intro hfix
    have hy := congrArg Prod.snd hfix
    rw [reducedOp_zero_snd_of_odd hk_odd, zero_pow (by omega : k ≠ 0)] at hy
    simp only [mul_zero, zero_mul] at hy
    exact hy.symm
  · rintro rfl
    exact reducedOp_zero_zero hk n 0

/-- On the $x = 0$ axis, when $k \ge 2$ is odd and $\theta > 0$, the fixed points of $V_{k,n}$
are $(0, 0)$ and $(0, \pm y_*)$. -/
theorem reducedOp_zero_fst_iff_of_odd_pos {k : ℕ} (hk : 2 ≤ k) (hk_odd : Odd k)
    (n : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (y : ℝ) :
    reducedOp k n θ (0, y) = (0, y) ↔
      y = 0 ∨ y = oddAxisY k n θ ∨ y = -oddAxisY k n θ := by
  set C : ℝ := ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2 + (k : ℝ))) *
    (2 : ℝ) ^ (((k : ℝ) - 1) / (2 * (n : ℝ) + 1)) * θ ^ k
  have hC_pos : 0 < C := by
    dsimp [C]
    positivity
  rw [Prod.ext_iff, reducedOp_zero_fst_of_odd hk_odd, reducedOp_zero_snd_of_odd hk_odd]
  simp only [true_and]
  change C * y ^ k = y ↔ y = 0 ∨ y = C ^ ((1 - (k : ℝ))⁻¹) ∨ y = -(C ^ ((1 - (k : ℝ))⁻¹))
  rcases eq_or_ne y 0 with rfl | hy0
  · simp [zero_pow (by omega : k ≠ 0)]
  · simp only [hy0, false_or]
    have hpow_split : y ^ k = y ^ (k - 1) * y := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ]
    rw [hpow_split, ← mul_assoc, mul_eq_right₀ hy0]
    have hiff : C * y ^ (k - 1) = 1 ↔ y ^ (k - 1) = C⁻¹ :=
      ⟨eq_inv_of_mul_eq_one_right, fun h ↦ by rw [h, mul_inv_cancel₀ hC_pos.ne']⟩
    rw [hiff]
    exact pow_sub_one_eq_inv_iff_of_odd hk hk_odd hC_pos y

private lemma reducedOp_ne_zero_fixed_iff {k : ℕ} (hk : 2 ≤ k) (n : ℕ) {θ : ℝ} (hθ_ne : θ ≠ 0)
    {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    reducedOp k n θ (x, y) = (x, y) ↔
      x ^ (k - 1) = ((reducedEvenPoly k n).eval (θ * y / x))⁻¹ ∧
      (reducedPolyP k n θ).eval (θ * y / x) = 0 := by
  rw [reducedOp_eq_eval_of_ne_zero k n θ hx, Prod.ext_iff]
  dsimp only
  set z := θ * y / x
  set E := (reducedEvenPoly k n).eval z
  set O := (reducedOddPoly k n).eval z
  have hE_pos : 0 < E := reducedEvenPoly_eval_pos k n z
  have hpow_split : x ^ k = x ^ (k - 1) * x := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ]
  have hfst_iff : x ^ k * E = x ↔ x ^ (k - 1) = E⁻¹ := by
    rw [hpow_split, mul_assoc, mul_comm x E, ← mul_assoc, mul_eq_right₀ hx]
    exact ⟨fun h ↦ eq_inv_of_mul_eq_one_left h, fun h ↦ by rw [h, inv_mul_cancel₀ hE_pos.ne']⟩
  rw [hfst_iff]
  constructor
  · rintro ⟨hxpow, hy⟩
    refine ⟨hxpow, ?_⟩
    have hfst : x ^ k * E = x := by
      rw [hpow_split, hxpow, mul_assoc, mul_comm x E, ← mul_assoc,
        inv_mul_cancel₀ hE_pos.ne', one_mul]
    have hzx : z * x = θ * y := div_mul_cancel₀ _ hx
    have hmul : x ^ k * (z * E - θ * O) = 0 := by
      calc x ^ k * (z * E - θ * O)
        _ = z * (x ^ k * E) - θ * (x ^ k * O) := by ring
        _ = z * x - θ * y := by rw [hfst, hy]
        _ = 0 := sub_eq_zero.mpr hzx
    have hsub : z * E - θ * O = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero k hx)
    rw [reducedPolyP_eval]
    exact hsub
  · rintro ⟨hxpow, hP⟩
    refine ⟨hxpow, ?_⟩
    have hfst : x ^ k * E = x := by
      rw [hpow_split, hxpow, mul_assoc, mul_comm x E, ← mul_assoc,
        inv_mul_cancel₀ hE_pos.ne', one_mul]
    have hsub : z * E = θ * O := by
      rw [reducedPolyP_eval] at hP
      linarith
    apply mul_left_cancel₀ hθ_ne
    calc θ * (x ^ k * O)
      _ = x ^ k * (θ * O) := by ring
      _ = z * (x ^ k * E) := by rw [← hsub]; ring
      _ = z * x := by rw [hfst]
      _ = θ * y := div_mul_cancel₀ _ hx

private lemma reducedOp_ne_zero_zero_theta_fixed_iff {k : ℕ} (hk : 2 ≤ k) (n : ℕ)
    {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    reducedOp k n 0 (x, y) = (x, y) ↔
      x ^ (k - 1) = ((reducedEvenPoly k n).eval 0)⁻¹ ∧ y = 0 := by
  rw [reducedOp_eq_eval_of_ne_zero k n 0 hx, Prod.ext_iff, zero_mul, zero_div]
  dsimp only
  set E := (reducedEvenPoly k n).eval 0
  have hE_pos : 0 < E := reducedEvenPoly_eval_pos k n 0
  have hpow_split : x ^ k = x ^ (k - 1) * x := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ]
  have hfst_iff : x ^ k * E = x ↔ x ^ (k - 1) = E⁻¹ := by
    rw [hpow_split, mul_assoc, mul_comm x E, ← mul_assoc, mul_eq_right₀ hx]
    exact ⟨fun h ↦ eq_inv_of_mul_eq_one_left h, fun h ↦ by rw [h, inv_mul_cancel₀ hE_pos.ne']⟩
  have hO0 : (reducedOddPoly k n).eval 0 = 0 := by
    rw [reducedOddPoly_eval, Finset.sum_range_succ']
    simp
  rw [hfst_iff, hO0, mul_zero, eq_comm (a := (0 : ℝ)) (b := y)]

private lemma fixed_of_z_eq_zero_even {k : ℕ} (hk : 2 ≤ k) (hk_even : Even k) (n : ℕ)
    (x y : ℝ) (hz : y = 0) :
    x ^ (k - 1) = ((reducedEvenPoly k n).eval 0)⁻¹ ↔ (x, y) = (1, 0) := by
  have hE0 : (reducedEvenPoly k n).eval 0 = 1 := by
    rw [reducedEvenPoly_eval, Finset.sum_range_succ']
    have hm : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    simp [div_self hm]
  rw [hE0, inv_one, ← inv_one (G := ℝ),
    pow_sub_one_eq_inv_iff_of_even hk hk_even zero_lt_one, Real.one_rpow, Prod.mk.injEq, hz]
  simp

private lemma fixed_of_z_eq_zero_odd {k : ℕ} (hk : 2 ≤ k) (hk_odd : Odd k) (n : ℕ)
    (x y : ℝ) (hz : y = 0) :
    x ^ (k - 1) = ((reducedEvenPoly k n).eval 0)⁻¹ ↔ (x, y) = (1, 0) ∨ (x, y) = (-1, 0) := by
  have hE0 : (reducedEvenPoly k n).eval 0 = 1 := by
    rw [reducedEvenPoly_eval, Finset.sum_range_succ']
    have hm : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    simp [div_self hm]
  rw [hE0, inv_one, ← inv_one (G := ℝ),
    pow_sub_one_eq_inv_iff_of_odd hk hk_odd zero_lt_one, Real.one_rpow, Prod.mk.injEq,
    Prod.mk.injEq, hz]
  simp

private lemma fixed_of_z_eq_sign_even {k : ℕ} (hk : 2 ≤ k) (hk_even : Even k) (n : ℕ)
    {θ z₀ ε : ℝ} (hθ0 : 0 < θ) (hz₀_eval : (reducedPolyP k n θ).eval z₀ = 0)
    (hε : ε = 1 ∨ ε = -1) (x y : ℝ) (hz : θ * y / x = ε * z₀) :
    x ^ (k - 1) = ((reducedEvenPoly k n).eval (ε * z₀))⁻¹ ↔
      (x, y) = (branchX0 k n z₀, ε * branchY0 k n z₀) := by
  have hE_sign : (reducedEvenPoly k n).eval (ε * z₀) = (reducedEvenPoly k n).eval z₀ := by
    rcases hε with rfl | rfl
    · simp
    · simpa using reducedEvenPoly_eval_neg k n z₀
  rw [hE_sign, pow_sub_one_eq_inv_iff_of_even hk hk_even (reducedEvenPoly_eval_pos k n z₀),
    ← branchX0_def]
  constructor
  · intro hx_eq
    have hy_eq : y = ε * branchY0 k n z₀ := by
      have h1 : θ * (ε * branchY0 k n z₀) / branchX0 k n z₀ = ε * z₀ := by
        calc θ * (ε * branchY0 k n z₀) / branchX0 k n z₀
          _ = ε * (θ * branchY0 k n z₀ / branchX0 k n z₀) := by ring
          _ = ε * z₀ := by rw [theta_mul_branchY0_div_branchX0 hk n hz₀_eval]
      rw [hx_eq] at hz
      have hdiv : θ * y / branchX0 k n z₀ = θ * (ε * branchY0 k n z₀) / branchX0 k n z₀ :=
        hz.trans h1.symm
      have hmul : θ * y = θ * (ε * branchY0 k n z₀) :=
        (div_left_inj₀ (branchX0_pos k n z₀).ne').mp hdiv
      exact mul_left_cancel₀ hθ0.ne' hmul
    exact Prod.ext hx_eq hy_eq
  · intro hp
    exact congrArg Prod.fst hp

private lemma fixed_of_z_eq_sign_odd {k : ℕ} (hk : 2 ≤ k) (hk_odd : Odd k) (n : ℕ)
    {θ z₀ ε : ℝ} (hθ0 : 0 < θ) (hz₀_eval : (reducedPolyP k n θ).eval z₀ = 0)
    (hε : ε = 1 ∨ ε = -1) (x y : ℝ) (hz : θ * y / x = ε * z₀) :
    x ^ (k - 1) = ((reducedEvenPoly k n).eval (ε * z₀))⁻¹ ↔
      (x, y) = (branchX0 k n z₀, ε * branchY0 k n z₀) ∨
      (x, y) = (-branchX0 k n z₀, -(ε * branchY0 k n z₀)) := by
  have hE_sign : (reducedEvenPoly k n).eval (ε * z₀) = (reducedEvenPoly k n).eval z₀ := by
    rcases hε with rfl | rfl
    · simp
    · simpa using reducedEvenPoly_eval_neg k n z₀
  have h1 : θ * (ε * branchY0 k n z₀) / branchX0 k n z₀ = ε * z₀ := by
    calc θ * (ε * branchY0 k n z₀) / branchX0 k n z₀
      _ = ε * (θ * branchY0 k n z₀ / branchX0 k n z₀) := by ring
      _ = ε * z₀ := by rw [theta_mul_branchY0_div_branchX0 hk n hz₀_eval]
  rw [hE_sign, pow_sub_one_eq_inv_iff_of_odd hk hk_odd (reducedEvenPoly_eval_pos k n z₀),
    ← branchX0_def]
  constructor
  · rintro (hx_eq | hx_eq)
    · left
      rw [hx_eq] at hz
      have hmul : θ * y = θ * (ε * branchY0 k n z₀) :=
        (div_left_inj₀ (branchX0_pos k n z₀).ne').mp (hz.trans h1.symm)
      exact Prod.ext hx_eq (mul_left_cancel₀ hθ0.ne' hmul)
    · right
      rw [hx_eq] at hz
      have hz' : θ * (-y) / branchX0 k n z₀ = θ * (ε * branchY0 k n z₀) / branchX0 k n z₀ := by
        calc θ * (-y) / branchX0 k n z₀ = θ * y / (-branchX0 k n z₀) := by ring
          _ = ε * z₀ := hz
          _ = θ * (ε * branchY0 k n z₀) / branchX0 k n z₀ := h1.symm
      have hmul : θ * (-y) = θ * (ε * branchY0 k n z₀) :=
        (div_left_inj₀ (branchX0_pos k n z₀).ne').mp hz'
      have hny := mul_left_cancel₀ hθ0.ne' hmul
      exact Prod.ext hx_eq (by linarith)
  · rintro (hp | hp)
    · exact Or.inl (congrArg Prod.fst hp)
    · exact Or.inr (congrArg Prod.fst hp)

private lemma reducedOp_ne_zero_le_crit_fixed_iff {k : ℕ} (hk : 2 ≤ k) (n : ℕ)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθc : θ ≤ criticalTheta k n) {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    reducedOp k n θ (x, y) = (x, y) ↔
      x ^ (k - 1) = ((reducedEvenPoly k n).eval 0)⁻¹ ∧ y = 0 := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
  · exact reducedOp_ne_zero_zero_theta_fixed_iff hk n hx y
  · rw [reducedOp_ne_zero_fixed_iff hk n hθ_pos.ne' hx]
    constructor
    · rintro ⟨hxpow, hP⟩
      have hz0 : θ * y / x = 0 := by
        by_contra hne
        exact no_ne_zero_root_reducedPolyP_of_le hk n hθc hne hP
      have hy : y = 0 :=
        (mul_eq_zero.mp ((div_eq_zero_iff.mp hz0).resolve_right hx)).resolve_left hθ_pos.ne'
      rw [hy, mul_zero, zero_div] at hxpow
      exact ⟨hxpow, hy⟩
    · rintro ⟨hxpow, rfl⟩
      simp [hxpow, reducedPolyP_eval_zero]

private lemma reducedOp_ne_zero_gt_crit_fixed_iff {k : ℕ} (hk : 2 ≤ k) (n : ℕ)
    {θ : ℝ} (hθc : criticalTheta k n < θ) (hθ1 : θ < 1)
    {z₀ : ℝ} (hz₀_pos : 0 < z₀) (hz₀_eval : (reducedPolyP k n θ).eval z₀ = 0)
    {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    reducedOp k n θ (x, y) = (x, y) ↔
      (x ^ (k - 1) = ((reducedEvenPoly k n).eval 0)⁻¹ ∧ y = 0) ∨
      (x ^ (k - 1) = ((reducedEvenPoly k n).eval (1 * z₀))⁻¹ ∧ θ * y / x = 1 * z₀) ∨
      (x ^ (k - 1) = ((reducedEvenPoly k n).eval (-1 * z₀))⁻¹ ∧ θ * y / x = -1 * z₀) := by
  have hθ_pos : 0 < θ := lt_trans (criticalTheta_pos (by omega) n) hθc
  rw [reducedOp_ne_zero_fixed_iff hk n hθ_pos.ne' hx,
    reducedPolyP_eval_eq_zero_iff hk n hθc hθ1 hz₀_pos hz₀_eval]
  constructor
  · rintro ⟨hxpow, hz0 | hzp | hzn⟩
    · have hy : y = 0 :=
        (mul_eq_zero.mp ((div_eq_zero_iff.mp hz0).resolve_right hx)).resolve_left hθ_pos.ne'
      rw [hz0] at hxpow
      exact Or.inl ⟨hxpow, hy⟩
    · rw [hzp] at hxpow
      exact Or.inr (Or.inl ⟨by simpa using hxpow, by simpa using hzp⟩)
    · rw [hzn] at hxpow
      exact Or.inr (Or.inr ⟨by simpa using hxpow, by simpa using hzn⟩)
  · rintro (⟨hxpow, rfl⟩ | ⟨hxpow, hzp⟩ | ⟨hxpow, hzn⟩)
    · simp [hxpow]
    · have hzp' : θ * y / x = z₀ := by simpa using hzp
      rw [hzp']
      exact ⟨by simpa using hxpow, Or.inr (Or.inl rfl)⟩
    · have hzn' : θ * y / x = -z₀ := by simpa using hzn
      rw [hzn']
      exact ⟨by simpa using hxpow, Or.inr (Or.inr rfl)⟩

/-- **Fixed-point classification of $V_{k,n}$ (even $k$)**: Complete classification of all
fixed points of $V_{k,n}$ on $\mathbb{R}^2$ for even $k \ge 2$ and $0 \le \theta < 1$. -/
theorem proposition2_fixedPoints_even {k : ℕ} (hk : 2 ≤ k) (hk_even : Even k)
    (n : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    (θ ≤ criticalTheta k n →
      ∀ p : ℝ × ℝ, reducedOp k n θ p = p ↔ p = (0, 0) ∨ p = (1, 0)) ∧
    (criticalTheta k n < θ →
      ∃ z₀ : ℝ, 0 < z₀ ∧ (reducedPolyP k n θ).eval z₀ = 0 ∧
        ∀ p : ℝ × ℝ, reducedOp k n θ p = p ↔
          p = (0, 0) ∨ p = (1, 0) ∨
          p = (branchX0 k n z₀, branchY0 k n z₀) ∨
          p = (branchX0 k n z₀, -branchY0 k n z₀)) := by
  refine ⟨?_, ?_⟩
  · intro hθc ⟨x, y⟩
    rcases eq_or_ne x 0 with rfl | hx
    · rw [reducedOp_zero_fst_iff_of_even hk hk_even]; simp
    · rw [reducedOp_ne_zero_le_crit_fixed_iff hk n hθ0 hθc hx]
      constructor
      · rintro ⟨hxpow, hy⟩; exact Or.inr ((fixed_of_z_eq_zero_even hk hk_even n x y hy).mp hxpow)
      · rintro (hp0 | hp1)
        · exact absurd (congrArg Prod.fst hp0) hx
        · have hy : y = 0 := congrArg Prod.snd hp1
          exact ⟨(fixed_of_z_eq_zero_even hk hk_even n x y hy).mpr hp1, hy⟩
  · intro hθc
    obtain ⟨z₀, ⟨hz₀_pos, hz₀_eval, _⟩, _⟩ := existsUnique_pos_root_reducedPolyP hk n hθc hθ1
    have hθ_pos : 0 < θ := lt_trans (criticalTheta_pos (by omega) n) hθc
    refine ⟨z₀, hz₀_pos, hz₀_eval, fun ⟨x, y⟩ ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · rw [reducedOp_zero_fst_iff_of_even hk hk_even]
      simp [(branchX0_pos k n z₀).ne'.symm]
    · rw [reducedOp_ne_zero_gt_crit_fixed_iff hk n hθc hθ1 hz₀_pos hz₀_eval hx]
      constructor
      · rintro (⟨hxpow, hy⟩ | ⟨hxpow, hz⟩ | ⟨hxpow, hz⟩)
        · exact Or.inr (Or.inl ((fixed_of_z_eq_zero_even hk hk_even n x y hy).mp hxpow))
        · have h1 := (fixed_of_z_eq_sign_even hk hk_even n hθ_pos hz₀_eval (Or.inl rfl) x y hz).mp
            hxpow
          simpa using Or.inr (Or.inr (Or.inl h1))
        · have h1 := (fixed_of_z_eq_sign_even hk hk_even n hθ_pos hz₀_eval (Or.inr rfl) x y hz).mp
            hxpow
          simpa using Or.inr (Or.inr (Or.inr h1))
      · rintro (hp0 | hp1 | hp_pos | hp_neg)
        · exact absurd (congrArg Prod.fst hp0) hx
        · have hy : y = 0 := congrArg Prod.snd hp1
          exact Or.inl ⟨(fixed_of_z_eq_zero_even hk hk_even n x y hy).mpr hp1, hy⟩
        · have hx_eq : x = branchX0 k n z₀ := congrArg Prod.fst hp_pos
          have hy_eq : y = branchY0 k n z₀ := congrArg Prod.snd hp_pos
          have hz : θ * y / x = 1 * z₀ := by
            rw [hx_eq, hy_eq, one_mul]; exact theta_mul_branchY0_div_branchX0 hk n hz₀_eval
          exact Or.inr (Or.inl ⟨(fixed_of_z_eq_sign_even hk hk_even n hθ_pos hz₀_eval (Or.inl rfl)
            x y hz).mpr (by simpa using hp_pos), hz⟩)
        · have hx_eq : x = branchX0 k n z₀ := congrArg Prod.fst hp_neg
          have hy_eq : y = -branchY0 k n z₀ := congrArg Prod.snd hp_neg
          have hz : θ * y / x = -1 * z₀ := by
            rw [hx_eq, hy_eq]
            calc θ * (-branchY0 k n z₀) / branchX0 k n z₀
              _ = -(θ * branchY0 k n z₀ / branchX0 k n z₀) := by ring
              _ = -1 * z₀ := by rw [theta_mul_branchY0_div_branchX0 hk n hz₀_eval]; ring
          exact Or.inr (Or.inr ⟨(fixed_of_z_eq_sign_even hk hk_even n hθ_pos hz₀_eval (Or.inr rfl)
            x y hz).mpr (by simpa using hp_neg), hz⟩)

/-- **Fixed-point classification of $V_{k,n}$ (odd $k$)**: Complete classification of all fixed
points of $V_{k,n}$ on $\mathbb{R}^2$ for odd $k \ge 2$ and $0 \le \theta < 1$, including the
$x = 0$ axis branch $(0, \pm y_*)$ for $0 < \theta < 1$. -/
theorem proposition2_fixedPoints_odd {k : ℕ} (hk : 2 ≤ k) (hk_odd : Odd k)
    (n : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    (θ = 0 →
      ∀ p : ℝ × ℝ, reducedOp k n 0 p = p ↔ p = (0, 0) ∨ p = (1, 0) ∨ p = (-1, 0)) ∧
    (0 < θ → θ ≤ criticalTheta k n →
      ∀ p : ℝ × ℝ, reducedOp k n θ p = p ↔
        p = (0, 0) ∨ p = (1, 0) ∨ p = (-1, 0) ∨
        p = (0, oddAxisY k n θ) ∨ p = (0, -oddAxisY k n θ)) ∧
    (criticalTheta k n < θ →
      ∃ z₀ : ℝ, 0 < z₀ ∧ (reducedPolyP k n θ).eval z₀ = 0 ∧
        ∀ p : ℝ × ℝ, reducedOp k n θ p = p ↔
          p = (0, 0) ∨ p = (1, 0) ∨ p = (-1, 0) ∨
          p = (0, oddAxisY k n θ) ∨ p = (0, -oddAxisY k n θ) ∨
          p = (branchX0 k n z₀, branchY0 k n z₀) ∨
          p = (-branchX0 k n z₀, -branchY0 k n z₀) ∨
          p = (branchX0 k n z₀, -branchY0 k n z₀) ∨
          p = (-branchX0 k n z₀, branchY0 k n z₀)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl ⟨x, y⟩
    rcases eq_or_ne x 0 with rfl | hx
    · rw [reducedOp_zero_fst_iff_of_odd_zero hk hk_odd]; simp
    · rw [reducedOp_ne_zero_zero_theta_fixed_iff hk n hx]
      constructor
      · rintro ⟨hxpow, hy⟩; exact Or.inr ((fixed_of_z_eq_zero_odd hk hk_odd n x y hy).mp hxpow)
      · rintro (hp0 | hp1 | hp_neg1)
        · exact absurd (congrArg Prod.fst hp0) hx
        · have hy : y = 0 := congrArg Prod.snd hp1
          exact ⟨(fixed_of_z_eq_zero_odd hk hk_odd n x y hy).mpr (Or.inl hp1), hy⟩
        · have hy : y = 0 := congrArg Prod.snd hp_neg1
          exact ⟨(fixed_of_z_eq_zero_odd hk hk_odd n x y hy).mpr (Or.inr hp_neg1), hy⟩
  · intro hθ_pos hθc ⟨x, y⟩
    rcases eq_or_ne x 0 with rfl | hx
    · rw [reducedOp_zero_fst_iff_of_odd_pos hk hk_odd n hθ_pos]; simp
    · rw [reducedOp_ne_zero_le_crit_fixed_iff hk n hθ0 hθc hx]
      constructor
      · rintro ⟨hxpow, hy⟩
        rcases (fixed_of_z_eq_zero_odd hk hk_odd n x y hy).mp hxpow with hp1 | hp_neg1
        · exact Or.inr (Or.inl hp1)
        · exact Or.inr (Or.inr (Or.inl hp_neg1))
      · rintro (hp0 | hp1 | hp_neg1 | hp_ax1 | hp_ax2)
        · exact absurd (congrArg Prod.fst hp0) hx
        · have hy : y = 0 := congrArg Prod.snd hp1
          exact ⟨(fixed_of_z_eq_zero_odd hk hk_odd n x y hy).mpr (Or.inl hp1), hy⟩
        · have hy : y = 0 := congrArg Prod.snd hp_neg1
          exact ⟨(fixed_of_z_eq_zero_odd hk hk_odd n x y hy).mpr (Or.inr hp_neg1), hy⟩
        · exact absurd (congrArg Prod.fst hp_ax1) hx
        · exact absurd (congrArg Prod.fst hp_ax2) hx
  · intro hθc
    obtain ⟨z₀, ⟨hz₀_pos, hz₀_eval, _⟩, _⟩ := existsUnique_pos_root_reducedPolyP hk n hθc hθ1
    have hθ_pos : 0 < θ := lt_trans (criticalTheta_pos (by omega) n) hθc
    have hx0_ne : branchX0 k n z₀ ≠ 0 := (branchX0_pos k n z₀).ne'
    refine ⟨z₀, hz₀_pos, hz₀_eval, fun ⟨x, y⟩ ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · rw [reducedOp_zero_fst_iff_of_odd_pos hk hk_odd n hθ_pos]
      simp [hx0_ne.symm, (neg_ne_zero.mpr hx0_ne).symm]
    · rw [reducedOp_ne_zero_gt_crit_fixed_iff hk n hθc hθ1 hz₀_pos hz₀_eval hx]
      constructor
      · rintro (⟨hxpow, hy⟩ | ⟨hxpow, hz⟩ | ⟨hxpow, hz⟩)
        · rcases (fixed_of_z_eq_zero_odd hk hk_odd n x y hy).mp hxpow with hp1 | hp_neg1
          · exact Or.inr (Or.inl hp1)
          · exact Or.inr (Or.inr (Or.inl hp_neg1))
        · have h1 := (fixed_of_z_eq_sign_odd hk hk_odd n hθ_pos hz₀_eval (Or.inl rfl) x y hz).mp
            hxpow
          simp only [one_mul] at h1
          rcases h1 with hp_pp | hp_nn
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp_pp)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp_nn))))))
        · have h1 := (fixed_of_z_eq_sign_odd hk hk_odd n hθ_pos hz₀_eval (Or.inr rfl) x y hz).mp
            hxpow
          simp only [neg_one_mul, neg_neg] at h1
          rcases h1 with hp_pn | hp_np
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp_pn)))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp_np)))))))
      · rintro (hp0 | hp1 | hp_neg1 | hp_ax1 | hp_ax2 | hp_pp | hp_nn | hp_pn | hp_np)
        · exact absurd (congrArg Prod.fst hp0) hx
        · have hy : y = 0 := congrArg Prod.snd hp1
          exact Or.inl ⟨(fixed_of_z_eq_zero_odd hk hk_odd n x y hy).mpr (Or.inl hp1), hy⟩
        · have hy : y = 0 := congrArg Prod.snd hp_neg1
          exact Or.inl ⟨(fixed_of_z_eq_zero_odd hk hk_odd n x y hy).mpr (Or.inr hp_neg1), hy⟩
        · exact absurd (congrArg Prod.fst hp_ax1) hx
        · exact absurd (congrArg Prod.fst hp_ax2) hx
        · have hx_eq : x = branchX0 k n z₀ := congrArg Prod.fst hp_pp
          have hy_eq : y = branchY0 k n z₀ := congrArg Prod.snd hp_pp
          have hz : θ * y / x = 1 * z₀ := by
            rw [hx_eq, hy_eq, one_mul]; exact theta_mul_branchY0_div_branchX0 hk n hz₀_eval
          exact Or.inr (Or.inl ⟨(fixed_of_z_eq_sign_odd hk hk_odd n hθ_pos hz₀_eval (Or.inl rfl)
            x y hz).mpr (Or.inl (by simpa using hp_pp)), hz⟩)
        · have hx_eq : x = -branchX0 k n z₀ := congrArg Prod.fst hp_nn
          have hy_eq : y = -branchY0 k n z₀ := congrArg Prod.snd hp_nn
          have hz : θ * y / x = 1 * z₀ := by
            rw [hx_eq, hy_eq, one_mul]
            calc θ * (-branchY0 k n z₀) / (-branchX0 k n z₀)
              _ = θ * branchY0 k n z₀ / branchX0 k n z₀ := by ring
              _ = z₀ := theta_mul_branchY0_div_branchX0 hk n hz₀_eval
          exact Or.inr (Or.inl ⟨(fixed_of_z_eq_sign_odd hk hk_odd n hθ_pos hz₀_eval (Or.inl rfl)
            x y hz).mpr (Or.inr (by simpa using hp_nn)), hz⟩)
        · have hx_eq : x = branchX0 k n z₀ := congrArg Prod.fst hp_pn
          have hy_eq : y = -branchY0 k n z₀ := congrArg Prod.snd hp_pn
          have hz : θ * y / x = -1 * z₀ := by
            rw [hx_eq, hy_eq]
            calc θ * (-branchY0 k n z₀) / branchX0 k n z₀
              _ = -(θ * branchY0 k n z₀ / branchX0 k n z₀) := by ring
              _ = -1 * z₀ := by rw [theta_mul_branchY0_div_branchX0 hk n hz₀_eval]; ring
          exact Or.inr (Or.inr ⟨(fixed_of_z_eq_sign_odd hk hk_odd n hθ_pos hz₀_eval (Or.inr rfl)
            x y hz).mpr (Or.inl (by simpa using hp_pn)), hz⟩)
        · have hx_eq : x = -branchX0 k n z₀ := congrArg Prod.fst hp_np
          have hy_eq : y = branchY0 k n z₀ := congrArg Prod.snd hp_np
          have hz : θ * y / x = -1 * z₀ := by
            rw [hx_eq, hy_eq]
            calc θ * branchY0 k n z₀ / (-branchX0 k n z₀)
              _ = -(θ * branchY0 k n z₀ / branchX0 k n z₀) := by ring
              _ = -1 * z₀ := by rw [theta_mul_branchY0_div_branchX0 hk n hz₀_eval]; ring
          exact Or.inr (Or.inr ⟨(fixed_of_z_eq_sign_odd hk hk_odd n hθ_pos hz₀_eval (Or.inr rfl)
            x y hz).mpr (Or.inr (by simpa using hp_np)), hz⟩)

end FixedPointClassification

/-! ### 4. Strictly Positive Fixed Points of $H_k$ (Proposition 3.3) and Erratum Witness -/

section PositiveFixedPoints

private lemma ansatzFun_pos_iff (n : ℕ) (θ C₁ C₂ : ℝ) :
    (∀ t : Spin, 0 < ansatzFun n θ C₁ C₂ t) ↔
      0 < C₁ ∧ |θ * C₂| < C₁ * (2 : ℝ) ^ (-(1 : ℝ) / (2 * (n : ℝ) + 1)) := by
  have hm_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hr2 : oddRoot n 2 = (2 : ℝ) ^ ((2 * (n : ℝ) + 1)⁻¹) :=
    oddRoot_of_nonneg n (by norm_num : (0 : ℝ) ≤ 2)
  have hr2_pos : 0 < oddRoot n 2 := (oddRoot_pos_iff n 2).mpr (by norm_num)
  have hrpow_prod :
      (2 : ℝ) ^ (-(1 : ℝ) / (2 * (n : ℝ) + 1)) * (2 : ℝ) ^ ((2 * (n : ℝ) + 1)⁻¹) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hexp : -(1 : ℝ) / (2 * (n : ℝ) + 1) + (2 * (n : ℝ) + 1)⁻¹ = 0 := by ring
    rw [hexp, Real.rpow_zero]
  constructor
  · intro hpos
    have hhalf := hpos ⟨1 / 2, by norm_num⟩
    simp only [ansatzFun_apply] at hhalf
    norm_num at hhalf
    refine ⟨hhalf, ?_⟩
    have h1 := hpos ⟨1, by norm_num⟩
    have h0 := hpos ⟨0, by norm_num⟩
    simp only [ansatzFun_apply] at h1 h0
    have h4_1 : (4 : ℝ) * ((1 : ℝ) - 1 / 2) = 2 := by norm_num
    have h4_0 : (4 : ℝ) * ((0 : ℝ) - 1 / 2) = -2 := by norm_num
    rw [h4_1] at h1
    rw [h4_0, oddRoot_neg] at h0
    have habs_mul : |θ * C₂| * oddRoot n 2 < C₁ := by
      have habs_lt : |C₂ * θ * oddRoot n 2| < C₁ := abs_lt.mpr ⟨by linarith, by linarith⟩
      rwa [abs_mul, abs_of_pos hr2_pos, mul_comm C₂ θ] at habs_lt
    calc |θ * C₂|
      _ = |θ * C₂| * 1 := (mul_one _).symm
      _ = (|θ * C₂| * (2 : ℝ) ^ ((2 * (n : ℝ) + 1)⁻¹)) *
            (2 : ℝ) ^ (-(1 : ℝ) / (2 * (n : ℝ) + 1)) := by
          rw [mul_assoc, mul_comm ((2 : ℝ) ^ ((2 * (n : ℝ) + 1)⁻¹)), hrpow_prod]
      _ < C₁ * (2 : ℝ) ^ (-(1 : ℝ) / (2 * (n : ℝ) + 1)) := by
          rw [← hr2]
          exact mul_lt_mul_of_pos_right habs_mul (Real.rpow_pos_of_pos (by norm_num) _)
  · rintro ⟨hC1, hbound⟩ t
    rw [ansatzFun_apply]
    have ht_abs : |4 * ((t : ℝ) - 1 / 2)| ≤ 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have ht' : |(t : ℝ) - 1 / 2| ≤ 1 / 2 :=
        abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
      linarith
    have hroot_le : |oddRoot n (4 * ((t : ℝ) - 1 / 2))| ≤ (2 : ℝ) ^ ((2 * (n : ℝ) + 1)⁻¹) :=
      abs_oddRoot_le n ht_abs
    have hterm_lt : |C₂ * θ * oddRoot n (4 * ((t : ℝ) - 1 / 2))| < C₁ := by
      calc |C₂ * θ * oddRoot n (4 * ((t : ℝ) - 1 / 2))|
        _ = |θ * C₂| * |oddRoot n (4 * ((t : ℝ) - 1 / 2))| := by
            rw [abs_mul, mul_comm C₂ θ]
        _ ≤ |θ * C₂| * (2 : ℝ) ^ ((2 * (n : ℝ) + 1)⁻¹) :=
            mul_le_mul_of_nonneg_left hroot_le (abs_nonneg _)
        _ < (C₁ * (2 : ℝ) ^ (-(1 : ℝ) / (2 * (n : ℝ) + 1))) *
              (2 : ℝ) ^ ((2 * (n : ℝ) + 1)⁻¹) :=
            mul_lt_mul_of_pos_right hbound (Real.rpow_pos_of_pos (by norm_num) _)
        _ = C₁ := by rw [mul_assoc, hrpow_prod, mul_one]
    linarith [(abs_lt.mp hterm_lt).1]

private lemma isPositiveHammersteinFixedPoint_ansatzFun_of_fixed (k n : ℕ) (θ C₁ C₂ : ℝ)
    (hfix : reducedOp k n θ (C₁, C₂) = (C₁, C₂))
    (hC1 : 0 < C₁) (hbound : |θ * C₂| < C₁ * (2 : ℝ) ^ (-(1 : ℝ) / (2 * (n : ℝ) + 1))) :
    IsPositiveHammersteinFixedPoint k n θ (ansatzFun n θ C₁ C₂) := by
  rw [isPositiveHammersteinFixedPoint_iff]
  refine ⟨(ansatzFun_pos_iff n θ C₁ C₂).mpr ⟨hC1, hbound⟩, ?_⟩
  rw [hammersteinOp_ansatzFun, hfix]

private lemma isPositiveHammersteinFixedPoint_one_zero (k n : ℕ) (θ : ℝ) :
    IsPositiveHammersteinFixedPoint k n θ (ansatzFun n θ 1 0) := by
  refine isPositiveHammersteinFixedPoint_ansatzFun_of_fixed k n θ 1 0
    (reducedOp_one_zero k n θ) zero_lt_one ?_
  simp [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma isPositiveHammersteinFixedPoint_branch_pos {k : ℕ} (hk : 2 ≤ k) (n : ℕ)
    {θ : ℝ} (hθc : criticalTheta k n < θ)
    {z₀ : ℝ} (hz₀_pos : 0 < z₀) (hz₀_eval : (reducedPolyP k n θ).eval z₀ = 0)
    (hz₀_lt : z₀ < (2 : ℝ) ^ (-(1 : ℝ) / (2 * (n : ℝ) + 1))) :
    IsPositiveHammersteinFixedPoint k n θ (ansatzFun n θ (branchX0 k n z₀) (branchY0 k n z₀)) ∧
    IsPositiveHammersteinFixedPoint k n θ
      (ansatzFun n θ (branchX0 k n z₀) (-branchY0 k n z₀)) := by
  have hθ_pos : 0 < θ := lt_trans (criticalTheta_pos (by omega) n) hθc
  have hx0_pos : 0 < branchX0 k n z₀ := branchX0_pos k n z₀
  have hy0_pos : 0 < branchY0 k n z₀ := branchY0_pos k n hθ_pos hz₀_pos hz₀_eval
  have hz_eq : θ * branchY0 k n z₀ = z₀ * branchX0 k n z₀ :=
    (div_eq_iff hx0_pos.ne').mp (theta_mul_branchY0_div_branchX0 hk n hz₀_eval)
  have habs_bound :
      |θ * branchY0 k n z₀| < branchX0 k n z₀ * (2 : ℝ) ^ (-(1 : ℝ) / (2 * (n : ℝ) + 1)) := by
    rw [abs_of_pos (mul_pos hθ_pos hy0_pos), hz_eq, mul_comm z₀]
    exact mul_lt_mul_of_pos_left hz₀_lt hx0_pos
  refine ⟨isPositiveHammersteinFixedPoint_ansatzFun_of_fixed k n θ _ _
      (reducedOp_branchX0_branchY0 hk n hz₀_eval) hx0_pos habs_bound,
    isPositiveHammersteinFixedPoint_ansatzFun_of_fixed k n θ _ _
      (reducedOp_branchX0_neg_branchY0 hk n hz₀_eval) hx0_pos ?_⟩
  rwa [mul_neg, abs_neg]

private lemma pos_root_reducedPolyP_eq {k : ℕ} (hk : 2 ≤ k) (n : ℕ)
    {θ : ℝ} (hθc : criticalTheta k n < θ) (hθ1 : θ < 1)
    {z₀ z₁ : ℝ} (hz₀_pos : 0 < z₀) (hz₀_eval : (reducedPolyP k n θ).eval z₀ = 0)
    (hz₁_pos : 0 < z₁) (hz₁_eval : (reducedPolyP k n θ).eval z₁ = 0) :
    z₁ = z₀ := by
  rw [reducedPolyP_eval_eq_mul_Q] at hz₀_eval hz₁_eval
  have hQ0 : (reducedPolyQ k n θ).eval (z₀ ^ 2) = 0 :=
    (mul_eq_zero.mp hz₀_eval).resolve_left hz₀_pos.ne'
  have hQ1 : (reducedPolyQ k n θ).eval (z₁ ^ 2) = 0 :=
    (mul_eq_zero.mp hz₁_eval).resolve_left hz₁_pos.ne'
  have hsq : z₁ ^ 2 = z₀ ^ 2 :=
    (existsUnique_pos_root_reducedPolyQ hk n hθc hθ1).unique
      ⟨sq_pos_of_ne_zero hz₁_pos.ne', hQ1⟩ ⟨sq_pos_of_ne_zero hz₀_pos.ne', hQ0⟩
  nlinarith

/-- **Strictly positive fixed points of $H_k$**: Exact count and explicit form of all strictly
positive fixed points $\varphi \in C([0,1], \mathbb{R})$ of the Hammerstein operator $H_k$ for
$k \ge 2$, $n \in \mathbb{N}$, and $0 \le \theta < 1$:
1. If $0 \le \theta \le \theta_{\rm c}$, there is a unique positive fixed point
   $\varphi_1(t) \equiv 1$.
2. If $\theta_{\rm c} < \theta < 1$, there are three distinct positive fixed points
   $\varphi_1(t) \equiv 1$, $\varphi_2(t) = x_0 + y_0\theta\sqrt[2n+1]{4(t - \tfrac{1}{2})}$, and
   $\varphi_3(t) = x_0 - y_0\theta\sqrt[2n+1]{4(t - \tfrac{1}{2})}$. -/
theorem proposition2_positive_fixedPoints {k : ℕ} (hk : 2 ≤ k) (n : ℕ)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    (θ ≤ criticalTheta k n →
      (∃! φ : C(Spin, ℝ), IsPositiveHammersteinFixedPoint k n θ φ) ∧
      IsPositiveHammersteinFixedPoint k n θ (ansatzFun n θ 1 0)) ∧
    (criticalTheta k n < θ →
      ∃ φ₁ φ₂ φ₃ : C(Spin, ℝ),
        φ₁ ≠ φ₂ ∧ φ₁ ≠ φ₃ ∧ φ₂ ≠ φ₃ ∧
        φ₁ = ansatzFun n θ 1 0 ∧
        ∀ φ : C(Spin, ℝ), IsPositiveHammersteinFixedPoint k n θ φ ↔
          φ = φ₁ ∨ φ = φ₂ ∨ φ = φ₃) := by
  refine ⟨?_, ?_⟩
  · intro hθc
    refine ⟨⟨ansatzFun n θ 1 0, isPositiveHammersteinFixedPoint_one_zero k n θ, ?_⟩,
      isPositiveHammersteinFixedPoint_one_zero k n θ⟩
    intro φ hφ
    obtain ⟨hφ_pos, hφ_fix⟩ := (isPositiveHammersteinFixedPoint_iff k n θ φ).mp hφ
    obtain ⟨⟨C₁, C₂⟩, hfix, rfl⟩ := (proposition1_hammerstein_iff k n θ φ).mp hφ_fix
    have hpos := (ansatzFun_pos_iff n θ C₁ C₂).mp hφ_pos
    rcases Nat.even_or_odd k with hk_even | hk_odd
    · have hfp := (proposition2_fixedPoints_even hk hk_even n hθ0 hθ1).1 hθc (C₁, C₂) |>.mp hfix
      rcases hfp with h0 | h1
      · linarith [hpos.1, congrArg Prod.fst h0]
      · rw [congrArg Prod.fst h1, congrArg Prod.snd h1]
    · rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
      · have hfp := (proposition2_fixedPoints_odd hk hk_odd n le_rfl hθ1).1 rfl (C₁, C₂) |>.mp hfix
        rcases hfp with h0 | h1 | hneg1
        · linarith [hpos.1, congrArg Prod.fst h0]
        · rw [congrArg Prod.fst h1, congrArg Prod.snd h1]
        · linarith [hpos.1, congrArg Prod.fst hneg1]
      · have hfp :=
          (proposition2_fixedPoints_odd hk hk_odd n hθ0 hθ1).2.1 hθ_pos hθc (C₁, C₂) |>.mp hfix
        rcases hfp with h0 | h1 | hneg1 | hax1 | hax2
        · linarith [hpos.1, congrArg Prod.fst h0]
        · rw [congrArg Prod.fst h1, congrArg Prod.snd h1]
        · linarith [hpos.1, congrArg Prod.fst hneg1]
        · linarith [hpos.1, congrArg Prod.fst hax1]
        · linarith [hpos.1, congrArg Prod.fst hax2]
  · intro hθc
    obtain ⟨z₀, ⟨hz₀_pos, hz₀_eval, hz₀_lt⟩, _⟩ :=
      existsUnique_pos_root_reducedPolyP hk n hθc hθ1
    have hθ_pos : 0 < θ := lt_trans (criticalTheta_pos (by omega) n) hθc
    have hx0_pos : 0 < branchX0 k n z₀ := branchX0_pos k n z₀
    have hy0_pos : 0 < branchY0 k n z₀ := branchY0_pos k n hθ_pos hz₀_pos hz₀_eval
    obtain ⟨hφ2, hφ3⟩ :=
      isPositiveHammersteinFixedPoint_branch_pos hk n hθc hz₀_pos hz₀_eval hz₀_lt
    refine ⟨ansatzFun n θ 1 0,
      ansatzFun n θ (branchX0 k n z₀) (branchY0 k n z₀),
      ansatzFun n θ (branchX0 k n z₀) (-branchY0 k n z₀),
      ?_, ?_, ?_, rfl, ?_⟩
    · intro h12
      have h := (ansatzFun_injective_of_ne_zero n hθ_pos.ne' h12).2
      linarith
    · intro h13
      have h := (ansatzFun_injective_of_ne_zero n hθ_pos.ne' h13).2
      linarith
    · intro h23
      have h := (ansatzFun_injective_of_ne_zero n hθ_pos.ne' h23).2
      linarith
    · intro φ
      constructor
      · intro hφ
        obtain ⟨hφ_pos, hφ_fix⟩ := (isPositiveHammersteinFixedPoint_iff k n θ φ).mp hφ
        obtain ⟨⟨C₁, C₂⟩, hfix, rfl⟩ := (proposition1_hammerstein_iff k n θ φ).mp hφ_fix
        have hpos := (ansatzFun_pos_iff n θ C₁ C₂).mp hφ_pos
        rcases Nat.even_or_odd k with hk_even | hk_odd
        · obtain ⟨z₁, hz₁_pos, hz₁_eval, hfp_iff⟩ :=
            (proposition2_fixedPoints_even hk hk_even n hθ0 hθ1).2 hθc
          have hz_eq := pos_root_reducedPolyP_eq hk n hθc hθ1 hz₀_pos hz₀_eval hz₁_pos hz₁_eval
          subst hz_eq
          rcases (hfp_iff (C₁, C₂)).mp hfix with h0 | h1 | hpp | hpn
          · linarith [hpos.1, congrArg Prod.fst h0]
          · left; rw [congrArg Prod.fst h1, congrArg Prod.snd h1]
          · right; left; rw [congrArg Prod.fst hpp, congrArg Prod.snd hpp]
          · right; right; rw [congrArg Prod.fst hpn, congrArg Prod.snd hpn]
        · obtain ⟨z₁, hz₁_pos, hz₁_eval, hfp_iff⟩ :=
            (proposition2_fixedPoints_odd hk hk_odd n hθ0 hθ1).2.2 hθc
          have hz_eq := pos_root_reducedPolyP_eq hk n hθc hθ1 hz₀_pos hz₀_eval hz₁_pos hz₁_eval
          subst hz_eq
          rcases (hfp_iff (C₁, C₂)).mp hfix with
            h0 | h1 | hneg1 | hax1 | hax2 | hpp | hnn | hpn | hnp
          · linarith [hpos.1, congrArg Prod.fst h0]
          · left; rw [congrArg Prod.fst h1, congrArg Prod.snd h1]
          · linarith [hpos.1, congrArg Prod.fst hneg1]
          · linarith [hpos.1, congrArg Prod.fst hax1]
          · linarith [hpos.1, congrArg Prod.fst hax2]
          · right; left; rw [congrArg Prod.fst hpp, congrArg Prod.snd hpp]
          · linarith [hpos.1, congrArg Prod.fst hnn, hx0_pos]
          · right; right; rw [congrArg Prod.fst hpn, congrArg Prod.snd hpn]
          · linarith [hpos.1, congrArg Prod.fst hnp, hx0_pos]
      · rintro (rfl | rfl | rfl)
        · exact isPositiveHammersteinFixedPoint_one_zero k n θ
        · exact hφ2
        · exact hφ3

/-- Explicit counterexample for the omitted $x = 0$ fixed-point branch of $V_{k,n}$ for odd $k$:
when $(k, n, \theta) = (3, 0, \tfrac{1}{2})$, the point $(0, \sqrt{10})$ is a fixed point of
$V_{3,0}$, whereas the corresponding affine odd-root function $\varphi_{0,\sqrt{10}}$ vanishes at
$t = \tfrac{1}{2}$ and is therefore not a positive Hammerstein fixed point. -/
theorem erratum_odd_k_zero_x_counterexample :
    reducedOp 3 0 (1 / 2) (0, Real.sqrt 10) = (0, Real.sqrt 10) ∧
      ¬ IsPositiveHammersteinFixedPoint 3 0 (1 / 2) (ansatzFun 0 (1 / 2) 0 (Real.sqrt 10)) := by
  refine ⟨?_, ?_⟩
  · have hodd3 : Odd 3 := ⟨1, rfl⟩
    have hax : oddAxisY 3 0 (1 / 2) = Real.sqrt 10 := by
      rw [oddAxisY_def]
      norm_num
      have h10 : ((1 / 10 : ℝ)) ^ (-(1 / 2 : ℝ)) = (10 : ℝ) ^ (1 / 2 : ℝ) := by
        have hinv : (1 / 10 : ℝ) = (10 : ℝ)⁻¹ := by norm_num
        rw [hinv, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 10),
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 10)]
        congr 1
        norm_num
      rw [h10, Real.sqrt_eq_rpow]
    rw [← hax]
    exact (reducedOp_zero_fst_iff_of_odd_pos (by omega) hodd3 0 (by norm_num) _).mpr
      (Or.inr (Or.inl rfl))
  · intro hpos
    have hhalf := (isPositiveHammersteinFixedPoint_iff 3 0 (1 / 2) _).mp hpos |>.1
      ⟨1 / 2, by norm_num⟩
    simp only [ansatzFun_apply] at hhalf
    norm_num at hhalf

end PositiveFixedPoints

end Papers.arxiv_1803_02867
