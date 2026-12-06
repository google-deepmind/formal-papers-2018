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

public import Papers.arxiv_1810_01053.SmoothInitialLyapunov

/-!
# Smooth Non-Strongly Convex $O(1 / K^2)$ Outer-Loop Convergence

Formalizes the non-strongly convex outer-loop constants `C_7`–`C_11` (including the exact constant
`5` in `C_11`), the weighted Peter–Paul inductive tail bound on `nsLyapunov`, and the
$O(1 / (K + 2)^2)$ outer-loop convergence guarantees for smooth consensus optimization (`μ = 0`)
from `APM.tex` (Huan Li, Cong Fang, Wotao Yin, and Zhouchen Lin, *Decentralized Accelerated
Gradient Methods With Increasing Penalty Parameters*, arXiv:1810.01053).

## Main declarations

- **Non-strongly convex outer-loop constants**:
  `apmcNSConst11`, `apmcNSConst8`, `apmcNSConst7`, `apmcNSConst9`, `apmcNSConst10`.
- **Non-strongly convex outer-loop $O(1 / (K + 2)^2)$ convergence**:
  `apmc_nonStronglyConvex_lyapunov_le`, `apmc_nonStronglyConvex_outer_bounds`.

## Source correspondence

Read against `APM.tex`:
- Theorem 5 (lines 1180–1226):
  `apmcNSConst7`–`apmcNSConst11`, `apmc_nonStronglyConvex_lyapunov_le`,
  `apmc_nonStronglyConvex_outer_bounds`.
-/

public section

noncomputable section

open Optimization Set
open scoped Matrix MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_1810_01053

/-! ### 1. Non-Strongly Convex Outer-Loop Constants -/

section NonStronglyConvexConstants

/-- Outer-loop Lyapunov energy bound constant `C_11 = 5 + ‖∇f(x^*)‖² / β₀ + L * ‖x₀ - x^*‖²` for
non-strongly convex smooth consensus optimization. -/
def apmcNSConst11 {m n : ℕ} (L β₀ : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar x₀ : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  5 + ‖aggSmoothGrad g xStar‖ ^ 2 / β₀ + L * ‖x₀ - xStar‖ ^ 2

/-- Defining equation for `apmcNSConst11`. -/
theorem apmcNSConst11_def {m n : ℕ} (L β₀ : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar x₀ : Matrix (Fin m) (Fin n) ℝ) :
    apmcNSConst11 L β₀ g xStar x₀ =
      5 + ‖aggSmoothGrad g xStar‖ ^ 2 / β₀ + L * ‖x₀ - xStar‖ ^ 2 := by rfl

/-- Consensus residual constant `C_8 = (4 * √(2 * β₀ * C_11) + 4 * ‖∇f(x^*)‖) / β₀` for
non-strongly convex smooth consensus optimization. -/
def apmcNSConst8 {m n : ℕ} (L β₀ : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar x₀ : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (4 * Real.sqrt (2 * β₀ * apmcNSConst11 L β₀ g xStar x₀) + 4 * ‖aggSmoothGrad g xStar‖) / β₀

/-- Defining equation for `apmcNSConst8`. -/
theorem apmcNSConst8_def {m n : ℕ} (L β₀ : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar x₀ : Matrix (Fin m) (Fin n) ℝ) :
    apmcNSConst8 L β₀ g xStar x₀ =
      (4 * Real.sqrt (2 * β₀ * apmcNSConst11 L β₀ g xStar x₀) +
        4 * ‖aggSmoothGrad g xStar‖) / β₀ := by rfl

/-- Aggregate objective suboptimality constant `C_7 = 4 * C_11 + ‖∇f(x^*)‖ * C_8` for
non-strongly convex smooth consensus optimization. -/
def apmcNSConst7 {m n : ℕ} (L β₀ : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar x₀ : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  4 * apmcNSConst11 L β₀ g xStar x₀ + ‖aggSmoothGrad g xStar‖ * apmcNSConst8 L β₀ g xStar x₀

/-- Defining equation for `apmcNSConst7`. -/
theorem apmcNSConst7_def {m n : ℕ} (L β₀ : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar x₀ : Matrix (Fin m) (Fin n) ℝ) :
    apmcNSConst7 L β₀ g xStar x₀ =
      4 * apmcNSConst11 L β₀ g xStar x₀ +
        ‖aggSmoothGrad g xStar‖ * apmcNSConst8 L β₀ g xStar x₀ := by rfl

/-- Uniform squared iterate-distance constant `C_9 = 2 * C_11 / L` for non-strongly convex smooth
consensus optimization. -/
def apmcNSConst9 {m n : ℕ} (L β₀ : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar x₀ : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  2 * apmcNSConst11 L β₀ g xStar x₀ / L

/-- Defining equation for `apmcNSConst9`. -/
theorem apmcNSConst9_def {m n : ℕ} (L β₀ : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar x₀ : Matrix (Fin m) (Fin n) ℝ) :
    apmcNSConst9 L β₀ g xStar x₀ = 2 * apmcNSConst11 L β₀ g xStar x₀ / L := by rfl

/-- Row-average objective suboptimality constant `C_10 = (‖∇f(x^*)‖ + L * √C_9) * C_8 + C_7` for
non-strongly convex smooth consensus optimization. -/
def apmcNSConst10 {m n : ℕ} (L β₀ : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar x₀ : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (‖aggSmoothGrad g xStar‖ + L * Real.sqrt (apmcNSConst9 L β₀ g xStar x₀)) *
      apmcNSConst8 L β₀ g xStar x₀ +
    apmcNSConst7 L β₀ g xStar x₀

/-- Defining equation for `apmcNSConst10`. -/
theorem apmcNSConst10_def {m n : ℕ} (L β₀ : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar x₀ : Matrix (Fin m) (Fin n) ℝ) :
    apmcNSConst10 L β₀ g xStar x₀ =
      (‖aggSmoothGrad g xStar‖ + L * Real.sqrt (apmcNSConst9 L β₀ g xStar x₀)) *
          apmcNSConst8 L β₀ g xStar x₀ +
        apmcNSConst7 L β₀ g xStar x₀ := by rfl

end NonStronglyConvexConstants

/-! ### 2. Inductive Tail Bound and $O(1 / (K + 2)^2)$ Outer-Loop Convergence -/

section NonStronglyConvexConvergence

private def nsWeightM (k : ℕ) : ℝ := 1 + (2 / 9 : ℝ) / (k : ℝ)

private lemma nsWeightM_gt_one {k : ℕ} (hk : 1 ≤ k) : 1 < nsWeightM k := by
  dsimp [nsWeightM]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hdiv : (0 : ℝ) < (2 / 9 : ℝ) / k := by positivity
  linarith

private lemma nsWeightM_sub_succ {k : ℕ} (hk : 1 ≤ k) :
    nsWeightM k - nsWeightM (k + 1) = (2 / 9 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) := by
  dsimp [nsWeightM]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  push_cast
  field_simp [hk_pos.ne']
  ring

private lemma nsWeightM_factor_eq {k : ℕ} (hk : 1 ≤ k) :
    nsWeightM k ^ 2 / (nsWeightM k - nsWeightM (k + 1)) =
      (9 * (k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1) / (18 * (k : ℝ)) := by
  rw [nsWeightM_sub_succ hk]
  dsimp [nsWeightM]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  field_simp [hk_pos.ne']
  ring

private lemma ns_tail_term_le_telescope {k : ℕ} (hk : 7 ≤ k) :
    let t := TauCeti.nesterovWeight k
    (nsWeightM k ^ 2 / (nsWeightM k - nsWeightM (k + 1))) * (t ^ 2 / ((k : ℝ) + 1) ^ 6) ≤
      (17 / 10 : ℝ) * (1 / ((k : ℝ) + 1 / 2) - 1 / ((k : ℝ) + 3 / 2)) := by
  dsimp only
  rw [nsWeightM_factor_eq (by omega)]
  have ht_le := apmc_nesterovWeight_le_affine k
  have ht_pos := (TauCeti.nesterovWeight_pos k).le
  have hsq : TauCeti.nesterovWeight k ^ 2 ≤ ((11 * (k : ℝ) + 24) / 20) ^ 2 := by
    have h1 : (11 / 20 : ℝ) * (k : ℝ) + 6 / 5 = (11 * (k : ℝ) + 24) / 20 := by ring
    rw [← h1]
    exact pow_le_pow_left₀ ht_pos ht_le 2
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hstep1 : ((9 * (k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1) / (18 * (k : ℝ))) *
      (TauCeti.nesterovWeight k ^ 2 / ((k : ℝ) + 1) ^ 6) ≤
      (9 * (k : ℝ) + 2) ^ 2 * (11 * (k : ℝ) + 24) ^ 2 /
        (7200 * (k : ℝ) * ((k : ℝ) + 1) ^ 5) := by
    calc ((9 * (k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1) / (18 * (k : ℝ))) *
          (TauCeti.nesterovWeight k ^ 2 / ((k : ℝ) + 1) ^ 6)
        ≤ ((9 * (k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1) / (18 * (k : ℝ))) *
            (((11 * (k : ℝ) + 24) / 20) ^ 2 / ((k : ℝ) + 1) ^ 6) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hsq (by positivity)) (by positivity)
      _ = (9 * (k : ℝ) + 2) ^ 2 * (11 * (k : ℝ) + 24) ^ 2 /
            (7200 * (k : ℝ) * ((k : ℝ) + 1) ^ 5) := by
          field_simp [hk_pos.ne']; ring
  have hrhs_eq : (17 / 10 : ℝ) * (1 / ((k : ℝ) + 1 / 2) - 1 / ((k : ℝ) + 3 / 2)) =
      34 / (5 * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3)) := by
    field_simp; ring
  rw [hrhs_eq]
  refine hstep1.trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_)
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hu : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
  push_cast
  have hpoly : 5 * ((9 * (7 + (u : ℝ)) + 2) ^ 2 * (11 * (7 + (u : ℝ)) + 24) ^ 2) *
      (2 * (7 + (u : ℝ)) + 1) * (2 * (7 + (u : ℝ)) + 3) ≤
      34 * (7200 * (7 + (u : ℝ)) * (7 + (u : ℝ) + 1) ^ 5) := by
    have hdiff : 34 * (7200 * (7 + (u : ℝ)) * (7 + (u : ℝ) + 1) ^ 5) -
        5 * ((9 * (7 + (u : ℝ)) + 2) ^ 2 * (11 * (7 + (u : ℝ)) + 24) ^ 2) *
          (2 * (7 + (u : ℝ)) + 1) * (2 * (7 + (u : ℝ)) + 3) =
        5 * (9756 * (u : ℝ) ^ 6 + 387648 * (u : ℝ) ^ 5 + 6215633 * (u : ℝ) ^ 4 +
          50744016 * (u : ℝ) ^ 3 + 216352890 * (u : ℝ) ^ 2 +
          427480880 * (u : ℝ) + 239946585) := by ring
    linarith [(by positivity : (0 : ℝ) ≤ 5 * (9756 * (u : ℝ) ^ 6 + 387648 * (u : ℝ) ^ 5 +
      6215633 * (u : ℝ) ^ 4 + 50744016 * (u : ℝ) ^ 3 + 216352890 * (u : ℝ) ^ 2 +
      427480880 * (u : ℝ) + 239946585))]
  linarith

private lemma ns_tail_sum_from_two_le (N : ℕ) :
    (10 / 9 : ℝ) * (77 / 20 : ℝ) +
      ∑ k ∈ Finset.Ico 2 N,
        (nsWeightM k ^ 2 / (nsWeightM k - nsWeightM (k + 1))) *
          (TauCeti.nesterovWeight k ^ 2 / ((k : ℝ) + 1) ^ 6) ≤ 5 := by
  set term : ℕ → ℝ := fun k ↦
    (nsWeightM k ^ 2 / (nsWeightM k - nsWeightM (k + 1))) *
      (TauCeti.nesterovWeight k ^ 2 / ((k : ℝ) + 1) ^ 6)
  have hterm_nn : ∀ k ∈ Finset.Ico 2 (max 7 N), k ∉ Finset.Ico 2 N → 0 ≤ term k := by
    intro k hk _
    have hk2 : 1 ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
    dsimp [term]
    rw [nsWeightM_factor_eq hk2]
    positivity
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Ico_subset_Ico_right (le_max_right 7 N)) hterm_nn
  set M := max 7 N
  have hM7 : 7 ≤ M := le_max_left 7 N
  have hsplit : ∑ k ∈ Finset.Ico 2 M, term k =
      ∑ k ∈ Finset.Ico 2 7, term k + ∑ k ∈ Finset.Ico 7 M, term k :=
    (Finset.sum_Ico_consecutive term (by omega) hM7).symm
  obtain ⟨hnw2, hnw3, hnw4, hnw5, hnw6⟩ := apmc_nesterovWeight_small_bounds
  have hfin : ∑ k ∈ Finset.Ico 2 7, term k ≤
      ((9 * 2 + 2 : ℝ) ^ 2 * 3 / (18 * 2)) * ((1371 / 625 : ℝ) ^ 2 / 3 ^ 6) +
        ((9 * 3 + 2 : ℝ) ^ 2 * 4 / (18 * 3)) * ((11 / 4 : ℝ) ^ 2 / 4 ^ 6) +
        ((9 * 4 + 2 : ℝ) ^ 2 * 5 / (18 * 4)) * ((33 / 10 : ℝ) ^ 2 / 5 ^ 6) +
        ((9 * 5 + 2 : ℝ) ^ 2 * 6 / (18 * 5)) * ((77 / 20 : ℝ) ^ 2 / 6 ^ 6) +
        ((9 * 6 + 2 : ℝ) ^ 2 * 7 / (18 * 6)) * ((22 / 5 : ℝ) ^ 2 / 7 ^ 6) := by
    have hIco : ∑ k ∈ Finset.Ico 2 7, term k =
        term 2 + term 3 + term 4 + term 5 + term 6 := by
      rw [show (7 : ℕ) = 6 + 1 from rfl, Finset.sum_Ico_succ_top (by omega),
        show (6 : ℕ) = 5 + 1 from rfl, Finset.sum_Ico_succ_top (by omega),
        show (5 : ℕ) = 4 + 1 from rfl, Finset.sum_Ico_succ_top (by omega),
        show (4 : ℕ) = 3 + 1 from rfl, Finset.sum_Ico_succ_top (by omega),
        show (3 : ℕ) = 2 + 1 from rfl, Finset.sum_Ico_succ_top (by omega),
        Finset.Ico_self, Finset.sum_empty, zero_add]
    rw [hIco]
    have ht_single : ∀ {k : ℕ} {b : ℝ}, 1 ≤ k → TauCeti.nesterovWeight k ≤ b →
        term k ≤ ((9 * (k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1) / (18 * (k : ℝ))) *
          (b ^ 2 / ((k : ℝ) + 1) ^ 6) := fun {k b} hk hb ↦ by
      dsimp [term]; rw [nsWeightM_factor_eq hk]
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (TauCeti.nesterovWeight_pos _).le hb 2) (by positivity))
        (by positivity)
    have ht2 : term 2 ≤ ((9 * 2 + 2 : ℝ) ^ 2 * 3 / (18 * 2)) * ((1371 / 625 : ℝ) ^ 2 / 3 ^ 6) :=
      (ht_single (by omega) hnw2).trans (by norm_num)
    have ht3 : term 3 ≤ ((9 * 3 + 2 : ℝ) ^ 2 * 4 / (18 * 3)) * ((11 / 4 : ℝ) ^ 2 / 4 ^ 6) :=
      (ht_single (by omega) hnw3).trans (by norm_num)
    have ht4 : term 4 ≤ ((9 * 4 + 2 : ℝ) ^ 2 * 5 / (18 * 4)) * ((33 / 10 : ℝ) ^ 2 / 5 ^ 6) :=
      (ht_single (by omega) hnw4).trans (by norm_num)
    have ht5 : term 5 ≤ ((9 * 5 + 2 : ℝ) ^ 2 * 6 / (18 * 5)) * ((77 / 20 : ℝ) ^ 2 / 6 ^ 6) :=
      (ht_single (by omega) hnw5).trans (by norm_num)
    have ht6 : term 6 ≤ ((9 * 6 + 2 : ℝ) ^ 2 * 7 / (18 * 6)) * ((22 / 5 : ℝ) ^ 2 / 7 ^ 6) :=
      (ht_single (by omega) hnw6).trans (by norm_num)
    linarith
  have htail : ∑ k ∈ Finset.Ico 7 M, term k ≤ 17 / 75 := by
    have hle1 : ∑ k ∈ Finset.Ico 7 M, term k ≤
        ∑ k ∈ Finset.Ico 7 M, (17 / 10 : ℝ) * (1 / ((k : ℝ) + 1 / 2) - 1 / ((k : ℝ) + 3 / 2)) :=
      Finset.sum_le_sum fun k hk ↦ ns_tail_term_le_telescope (Finset.mem_Ico.mp hk).1
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hM7
    have htel : ∀ u : ℕ, ∑ k ∈ Finset.Ico 7 (7 + u),
        (17 / 10 : ℝ) * (1 / ((k : ℝ) + 1 / 2) - 1 / ((k : ℝ) + 3 / 2)) =
        (17 / 10 : ℝ) * (1 / ((7 : ℝ) + 1 / 2) - 1 / (((7 + u : ℕ) : ℝ) + 1 / 2)) := by
      intro u
      induction u with
      | zero => simp
      | succ u ih =>
        rw [Nat.add_succ, Finset.sum_Ico_succ_top (by omega), ih]
        push_cast; ring
    have hrhs_M : ∑ k ∈ Finset.Ico 7 M,
        (17 / 10 : ℝ) * (1 / ((k : ℝ) + 1 / 2) - 1 / ((k : ℝ) + 3 / 2)) =
        (17 / 10 : ℝ) * (1 / ((7 : ℝ) + 1 / 2) - 1 / (((7 + d : ℕ) : ℝ) + 1 / 2)) := by
      rw [hd, htel d]
    rw [hrhs_M] at hle1
    have hpos_inv : (0 : ℝ) ≤ 1 / (((7 + d : ℕ) : ℝ) + 1 / 2) := by positivity
    linarith [show (17 / 10 : ℝ) * (1 / ((7 : ℝ) + 1 / 2)) = 17 / 75 by norm_num]
  linarith [(by norm_num : (10 / 9 : ℝ) * (77 / 20 : ℝ) +
    (((9 * 2 + 2 : ℝ) ^ 2 * 3 / (18 * 2)) * ((1371 / 625 : ℝ) ^ 2 / 3 ^ 6) +
      ((9 * 3 + 2 : ℝ) ^ 2 * 4 / (18 * 3)) * ((11 / 4 : ℝ) ^ 2 / 4 ^ 6) +
      ((9 * 4 + 2 : ℝ) ^ 2 * 5 / (18 * 4)) * ((33 / 10 : ℝ) ^ 2 / 5 ^ 6) +
      ((9 * 5 + 2 : ℝ) ^ 2 * 6 / (18 * 5)) * ((77 / 20 : ℝ) ^ 2 / 6 ^ 6) +
      ((9 * 6 + 2 : ℝ) ^ 2 * 7 / (18 * 6)) * ((22 / 5 : ℝ) ^ 2 / 7 ^ 6)) + 17 / 75 ≤ 5)]

/-- Uniform outer-loop Lyapunov bound in the non-strongly convex regime (`μ = 0`): under Nesterov
weights `(1 - θ_{k + 1}) / θ_{k + 1}^2 = 1 / θ_k^2`, `θ_0 = 1`, `ϑ_k = θ_k^2`, and subproblem
tolerance `ε_k ≤ 1 / (k + 1)^6`, the rescaled Lyapunov energy at `K + 1` never exceeds the exact
constant `C_11 = 5 + ‖∇f(x^*)‖² / β₀ + L * ‖x_0 - x^*‖²`. -/
theorem apmc_nonStronglyConvex_lyapunov_le {m n : ℕ} {L β₀ : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfam : IsSmoothStronglyConvexFamily 0 L f g)
    (hm : 0 < m) (hL : 0 < L) (hβ₀ : 0 < β₀)
    {xStar₀ : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (fun u ↦ ∑ i, f i u) Set.univ xStar₀)
    {θ ϑ ε : ℕ → ℝ} {x : ℕ → Matrix (Fin m) (Fin n) ℝ} {K : ℕ}
    (hθ0 : θ 0 = 1) (hθ_pos : ∀ k, 0 < θ k)
    (hrec : ∀ k, (1 - θ (k + 1)) / θ (k + 1) ^ 2 = 1 / θ k ^ 2)
    (hϑ_eq : ∀ k, ϑ k = θ k ^ 2)
    (hinex : IsInexactAPMCSeq 0 L β₀ g θ ϑ ε x K)
    (hε_le : ∀ k ≤ K, ε k ≤ 1 / ((k : ℝ) + 1) ^ 6) :
    let xStar := consensusMat m xStar₀
    let lamStar := -aggSmoothGrad g xStar
    let P := Matrix.consensusProjMatrix (Fin m)
    smoothLagGap f xStar lamStar (x (K + 1)) / θ K ^ 2 +
        (1 / (2 * β₀)) * ‖(β₀ / ϑ K) • (P * x (K + 1)) - lamStar‖ ^ 2 +
        (L / 2) * ‖apmcAnchor θ x (K + 1) - xStar‖ ^ 2 ≤
      apmcNSConst11 L β₀ g xStar (x 0) := by
  dsimp only
  have hinex' := isInexactAPMCSeq_iff.mp hinex
  set xStar := consensusMat m xStar₀
  set lamStar := -aggSmoothGrad g xStar
  set P := Matrix.consensusProjMatrix (Fin m)
  rw [apmcNSConst11_def, ← nsLyapunov_succ L β₀ f xStar lamStar θ ϑ x K]
  set B₀ := ‖aggSmoothGrad g xStar‖ ^ 2 / β₀ + L * ‖x 0 - xStar‖ ^ 2
  have hB₀_nn : 0 ≤ B₀ := by positivity
  cases K with
  | zero =>
    have hϑ0 : ϑ 0 = 1 := by rw [hϑ_eq 0, hθ0, one_pow]
    have h1 := nsLyapunov_one_le hfam hm hL hβ₀ hmin hθ0 hϑ0
      (by simpa using hε_le 0 le_rfl)
      (hinex' 0 le_rfl)
    dsimp only at h1
    linarith
  | succ K' =>
    have hE2 := nsLyapunov_two_le hfam hm hL hβ₀ hmin hθ0 hθ_pos hrec hϑ_eq
      (hinex.mono (by omega : 1 ≤ K' + 1))
      (by simpa using hε_le 0 (by omega))
      (by simpa [(by norm_num : ((1 : ℝ) + 1) ^ 6 = 64)] using hε_le 1 (by omega))
    dsimp only at hE2
    have hkkt := isMatrixKKTPair_neg_aggSmoothGrad_consensusProj hfam hmin
    have hstep_M : ∀ k : ℕ, 2 ≤ k → k ≤ K' + 1 →
        nsWeightM (k + 1) * nsLyapunov L β₀ f xStar lamStar θ ϑ x (k + 1) ≤
          nsWeightM k * nsLyapunov L β₀ f xStar lamStar θ ϑ x k +
            (nsWeightM k ^ 2 / (nsWeightM k - nsWeightM (k + 1))) *
              (TauCeti.nesterovWeight k ^ 2 * (1 / ((k : ℝ) + 1) ^ 6)) := by
      intro k hk2 hkK
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ k)
      rw [Nat.add_comm 1 k'] at hk2 hkK ⊢
      have hθ_le1 := apmc_theta_le_one hθ0 hθ_pos hrec (k' + 1)
      have hϑ_pos : 0 < ϑ (k' + 1) := by rw [hϑ_eq]; exact pow_pos (hθ_pos _) 2
      obtain ⟨hδ_en, hsplit⟩ := apmc_lyapunov_step_split hfam hm hL hL hβ₀ hkkt
        (hθ_pos (k' + 1)) hθ_le1 (by rw [zero_div]; exact (hθ_pos _).le) hϑ_pos
        (fun j _ ↦ (hθ_pos j).ne') (hinex' (k' + 1) hkK)
      set δ := consensusProxExact L β₀ (ϑ (k' + 1))
        (apmcGradStep L g (apmcExtrap 0 L θ x (k' + 1))) - x (k' + 2)
      set tk := TauCeti.nesterovWeight (k' + 1)
      have htk_pos : 0 < tk := TauCeti.nesterovWeight_pos (k' + 1)
      have hθ_inv : θ (k' + 1) = tk⁻¹ := by
        rw [apmc_theta_eq_inv_nesterovWeight hθ0 hθ_pos hrec (k' + 1)]
      have hϑ_inv : ϑ (k' + 1) = (tk ^ 2)⁻¹ := by rw [hϑ_eq, hθ_inv, inv_pow]
      have hc_prev : β₀ * (1 - θ (k' + 1)) / ϑ (k' + 1) = β₀ / ϑ k' := by
        rw [hϑ_eq (k' + 1), hϑ_eq k']
        calc β₀ * (1 - θ (k' + 1)) / θ (k' + 1) ^ 2
            = β₀ * ((1 - θ (k' + 1)) / θ (k' + 1) ^ 2) := by ring
          _ = β₀ * (1 / θ k' ^ 2) := by rw [hrec k']
          _ = β₀ / θ k' ^ 2 := by ring
      rw [hc_prev, sub_zero] at hsplit
      have hmul_tk := mul_le_mul_of_nonneg_left hsplit (sq_nonneg tk)
      set P_part := smoothLagGap f xStar lamStar (x (k' + 2)) * tk ^ 2 +
        (1 / (2 * β₀)) * ‖(β₀ / ϑ (k' + 1)) • (P * x (k' + 2)) - lamStar‖ ^ 2
      have hP_nn : 0 ≤ P_part := by
        have := smoothLagGap_nonneg hkkt (x (k' + 2))
        positivity
      set W_next := ‖apmcAnchor θ x (k' + 2) - xStar‖
      have hlhs_tk : tk ^ 2 * (smoothLagGap f xStar lamStar (x (k' + 2)) +
          (ϑ (k' + 1) / (2 * β₀)) * ‖(β₀ / ϑ (k' + 1)) • (P * x (k' + 2)) - lamStar‖ ^ 2 +
          (L * θ (k' + 1) ^ 2 / 2) * W_next ^ 2) =
          nsLyapunov L β₀ f xStar lamStar θ ϑ x (k' + 2) := by
        rw [nsLyapunov_succ L β₀ f xStar lamStar θ ϑ x (k' + 1)]
        change tk ^ 2 * (smoothLagGap f xStar lamStar (x (k' + 2)) +
          (ϑ (k' + 1) / (2 * β₀)) * ‖(β₀ / ϑ (k' + 1)) • (P * x (k' + 2)) - lamStar‖ ^ 2 +
          (L * θ (k' + 1) ^ 2 / 2) * W_next ^ 2) =
          smoothLagGap f xStar lamStar (x (k' + 2)) / θ (k' + 1) ^ 2 +
            (1 / (2 * β₀)) * ‖(β₀ / ϑ (k' + 1)) • (P * x (k' + 2)) - lamStar‖ ^ 2 +
            (L / 2) * W_next ^ 2
        rw [hθ_inv, hϑ_inv]
        field_simp [htk_pos.ne', hβ₀.ne']
      have hrhs_tk : tk ^ 2 * ((1 - θ (k' + 1)) * smoothLagGap f xStar lamStar (x (k' + 1)) +
          (ϑ (k' + 1) / (2 * β₀)) * ‖(β₀ / ϑ k') • (P * x (k' + 1)) - lamStar‖ ^ 2 +
          (β₀ / (2 * ϑ (k' + 1))) * ‖P * δ‖ ^ 2 +
          (L * θ (k' + 1) * θ (k' + 1) / 2) * ‖apmcAnchor θ x (k' + 1) - xStar‖ ^ 2 +
          L * θ (k' + 1) * ‖δ‖ * W_next) =
          nsLyapunov L β₀ f xStar lamStar θ ϑ x (k' + 1) +
            tk ^ 2 * ((β₀ / (2 * ϑ (k' + 1))) * ‖P * δ‖ ^ 2) +
            L * tk * ‖δ‖ * W_next := by
        rw [nsLyapunov_succ L β₀ f xStar lamStar θ ϑ x k']
        have h1θ_tk : tk ^ 2 * (1 - θ (k' + 1)) = 1 / θ k' ^ 2 := by
          have h1 := hrec k'
          rw [hθ_inv] at h1
          have h2 : (1 - tk⁻¹) / (tk⁻¹) ^ 2 = tk ^ 2 * (1 - tk⁻¹) := by
            field_simp [htk_pos.ne']
          rw [hθ_inv, ← h2, h1]
        have htk_ϑ : tk ^ 2 * ϑ (k' + 1) = 1 := by rw [hϑ_inv]; field_simp [htk_pos.ne']
        have htk_θ : tk * θ (k' + 1) = 1 := by rw [hθ_inv]; field_simp [htk_pos.ne']
        calc tk ^ 2 * ((1 - θ (k' + 1)) * smoothLagGap f xStar lamStar (x (k' + 1)) +
              (ϑ (k' + 1) / (2 * β₀)) * ‖(β₀ / ϑ k') • (P * x (k' + 1)) - lamStar‖ ^ 2 +
              (β₀ / (2 * ϑ (k' + 1))) * ‖P * δ‖ ^ 2 +
              (L * θ (k' + 1) * θ (k' + 1) / 2) * ‖apmcAnchor θ x (k' + 1) - xStar‖ ^ 2 +
              L * θ (k' + 1) * ‖δ‖ * W_next)
            = (tk ^ 2 * (1 - θ (k' + 1))) * smoothLagGap f xStar lamStar (x (k' + 1)) +
                ((tk ^ 2 * ϑ (k' + 1)) / (2 * β₀)) *
                  ‖(β₀ / ϑ k') • (P * x (k' + 1)) - lamStar‖ ^ 2 +
                (L * (tk * θ (k' + 1)) ^ 2 / 2) * ‖apmcAnchor θ x (k' + 1) - xStar‖ ^ 2 +
                tk ^ 2 * ((β₀ / (2 * ϑ (k' + 1))) * ‖P * δ‖ ^ 2) +
                L * (tk * θ (k' + 1)) * tk * ‖δ‖ * W_next := by ring
          _ = smoothLagGap f xStar lamStar (x (k' + 1)) / θ k' ^ 2 +
                (1 / (2 * β₀)) * ‖(β₀ / ϑ k') • (P * x (k' + 1)) - lamStar‖ ^ 2 +
                (L / 2) * ‖apmcAnchor θ x (k' + 1) - xStar‖ ^ 2 +
                tk ^ 2 * ((β₀ / (2 * ϑ (k' + 1))) * ‖P * δ‖ ^ 2) +
                L * tk * ‖δ‖ * W_next := by
              rw [h1θ_tk, htk_ϑ, htk_θ]; ring
      rw [hlhs_tk, hrhs_tk] at hmul_tk
      set Mk := nsWeightM (k' + 1)
      set Mnext := nsWeightM (k' + 2)
      set dm := Mk - Mnext
      have hMk_gt1 : 1 < Mk := nsWeightM_gt_one (by omega)
      have hdm_eq : dm = (2 / 9 : ℝ) / (((k' + 1 : ℕ) : ℝ) * (((k' + 1 : ℕ) : ℝ) + 1)) :=
        nsWeightM_sub_succ (by omega)
      have hdm_pos : 0 < dm := by rw [hdm_eq]; positivity
      have hdm_lt1 : dm < 1 := by
        rw [hdm_eq]
        have h1 : (1 : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
        have hden : (1 : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) * (((k' + 1 : ℕ) : ℝ) + 1) :=
          one_le_mul_of_one_le_of_one_le h1 (by linarith)
        exact (div_lt_one (by positivity)).mpr (by linarith)
      have hEnext_split : nsLyapunov L β₀ f xStar lamStar θ ϑ x (k' + 2) =
          P_part + (L / 2) * W_next ^ 2 := by
        rw [nsLyapunov_succ L β₀ f xStar lamStar θ ϑ x (k' + 1)]
        change smoothLagGap f xStar lamStar (x (k' + 2)) / θ (k' + 1) ^ 2 +
          (1 / (2 * β₀)) * ‖(β₀ / ϑ (k' + 1)) • (P * x (k' + 2)) - lamStar‖ ^ 2 +
          (L / 2) * W_next ^ 2 = P_part + (L / 2) * W_next ^ 2
        dsimp only [P_part]; rw [hθ_inv]; field_simp [htk_pos.ne']
      have hquad_pp : Mk * (L * tk * ‖δ‖ * W_next) - dm * ((L / 2) * W_next ^ 2) ≤
          (Mk ^ 2 / dm) * (tk ^ 2 * ((L / 2) * ‖δ‖ ^ 2)) := by
        have hsq : 0 ≤ (L / (2 * dm)) * (dm * W_next - Mk * tk * ‖δ‖) ^ 2 := by positivity
        have hid : (L / (2 * dm)) * (dm * W_next - Mk * tk * ‖δ‖) ^ 2 =
            (Mk ^ 2 / dm) * (tk ^ 2 * ((L / 2) * ‖δ‖ ^ 2)) -
              (Mk * (L * tk * ‖δ‖ * W_next) - dm * ((L / 2) * W_next ^ 2)) := by
          field_simp [hdm_pos.ne']; ring
        linarith
      have hMk_pos : 0 < Mk := lt_trans zero_lt_one hMk_gt1
      have hMk_le_fac : Mk ≤ Mk ^ 2 / dm := by
        rw [le_div_iff₀ hdm_pos, sq]
        exact mul_le_mul_of_nonneg_left (hdm_lt1.le.trans hMk_gt1.le) hMk_pos.le
      have hmul_Mk := mul_le_mul_of_nonneg_left hmul_tk hMk_pos.le
      have hstep_comb : Mnext * (P_part + (L / 2) * W_next ^ 2) ≤
          Mk * nsLyapunov L β₀ f xStar lamStar θ ϑ x (k' + 1) +
            (Mk ^ 2 / dm) * (tk ^ 2 * ((L / 2) * ‖δ‖ ^ 2 +
              (β₀ / (2 * ϑ (k' + 1))) * ‖P * δ‖ ^ 2)) := by
        have h1 : Mk * (tk ^ 2 * ((β₀ / (2 * ϑ (k' + 1))) * ‖P * δ‖ ^ 2)) ≤
            (Mk ^ 2 / dm) * (tk ^ 2 * ((β₀ / (2 * ϑ (k' + 1))) * ‖P * δ‖ ^ 2)) :=
          mul_le_mul_of_nonneg_right hMk_le_fac (by positivity)
        have h2 : 0 ≤ dm * P_part := mul_nonneg hdm_pos.le hP_nn
        have hMnext_eq : Mnext = Mk - dm := by dsimp [dm]; ring
        rw [hEnext_split] at hmul_Mk
        rw [hMnext_eq]
        linarith
      rw [← hEnext_split] at hstep_comb
      have herr_le : (L / 2) * ‖δ‖ ^ 2 + (β₀ / (2 * ϑ (k' + 1))) * ‖P * δ‖ ^ 2 ≤
          1 / (((k' + 1 : ℕ) : ℝ) + 1) ^ 6 :=
        hδ_en.trans (hε_le (k' + 1) hkK)
      refine hstep_comb.trans (add_le_add le_rfl ?_)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left herr_le (sq_nonneg tk)) (by positivity)
    have htel_M : ∀ j : ℕ, j ≤ K' →
        nsWeightM (j + 2) * nsLyapunov L β₀ f xStar lamStar θ ϑ x (j + 2) ≤
          nsWeightM 2 * nsLyapunov L β₀ f xStar lamStar θ ϑ x 2 +
            ∑ k ∈ Finset.Ico 2 (j + 2),
              (nsWeightM k ^ 2 / (nsWeightM k - nsWeightM (k + 1))) *
                (TauCeti.nesterovWeight k ^ 2 / ((k : ℝ) + 1) ^ 6) := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hih := ih (Nat.le_of_succ_le hj)
        have hst := hstep_M (j + 2) (by omega) (by omega)
        rw [← div_eq_mul_one_div] at hst
        rw [show j + 1 + 2 = j + 2 + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
        linarith
    have hfin_M := htel_M K' le_rfl
    have hM2 : nsWeightM 2 = 10 / 9 := by dsimp [nsWeightM]; norm_num
    rw [hM2] at hfin_M
    have hsum5 := ns_tail_sum_from_two_le (K' + 2)
    have hMK_gt1 : 1 < nsWeightM (K' + 2) := nsWeightM_gt_one (by omega)
    have hE_nn : 0 ≤ nsLyapunov L β₀ f xStar lamStar θ ϑ x (K' + 2) := by
      rw [nsLyapunov_succ L β₀ f xStar lamStar θ ϑ x (K' + 1)]
      have hgap := smoothLagGap_nonneg hkkt (x (K' + 2))
      have h1 : 0 ≤ smoothLagGap f xStar lamStar (x (K' + 2)) / θ (K' + 1) ^ 2 :=
        div_nonneg hgap (sq_nonneg _)
      positivity
    have h1_le_M : nsLyapunov L β₀ f xStar lamStar θ ϑ x (K' + 2) ≤
        nsWeightM (K' + 2) * nsLyapunov L β₀ f xStar lamStar θ ϑ x (K' + 2) :=
      le_mul_of_one_le_left hE_nn hMK_gt1.le
    linarith [mul_le_mul_of_nonneg_left hE2 (by norm_num : (0 : ℝ) ≤ 10 / 9)]

/-- Theorem 5 (`APM.tex:1180–1191`): non-strongly convex
$O(1 / (K + 2)^2)$ outer-loop convergence bounds (`μ = 0`) with exact constants `C_7..C_11`
(including the exact constant `5` in `C_11`). -/
theorem apmc_nonStronglyConvex_outer_bounds {m n : ℕ} {L β₀ : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfam : IsSmoothStronglyConvexFamily 0 L f g)
    (hm : 0 < m) (hL : 0 < L) (hβ₀ : 0 < β₀)
    {xStar₀ : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (fun u ↦ ∑ i, f i u) Set.univ xStar₀)
    {θ ϑ ε : ℕ → ℝ} {x : ℕ → Matrix (Fin m) (Fin n) ℝ} {K : ℕ}
    (hθ0 : θ 0 = 1) (hθ_pos : ∀ k, 0 < θ k)
    (hrec : ∀ k, (1 - θ (k + 1)) / θ (k + 1) ^ 2 = 1 / θ k ^ 2)
    (hϑ_eq : ∀ k, ϑ k = θ k ^ 2)
    (hinex : IsInexactAPMCSeq 0 L β₀ g θ ϑ ε x K)
    (hε_le : ∀ k ≤ K, ε k ≤ 1 / ((k : ℝ) + 1) ^ 6) :
    let xStar := consensusMat m xStar₀
    let C₇ := apmcNSConst7 L β₀ g xStar (x 0)
    let C₈ := apmcNSConst8 L β₀ g xStar (x 0)
    let C₉ := apmcNSConst9 L β₀ g xStar (x 0)
    let C₁₀ := apmcNSConst10 L β₀ g xStar (x 0)
    let P := Matrix.consensusProjMatrix (Fin m)
    aggSmoothObj f (x (K + 1)) - aggSmoothObj f xStar ≤ C₇ / ((K : ℝ) + 2) ^ 2 ∧
      ‖P * x (K + 1)‖ ≤ C₈ / ((K : ℝ) + 2) ^ 2 ∧
      ‖x (K + 1) - xStar‖ ^ 2 ≤ C₉ ∧
      aggSmoothObj f (consensusMat m (rowAvg (x (K + 1)))) - aggSmoothObj f xStar ≤
        C₁₀ / ((K : ℝ) + 2) ^ 2 + L * C₈ ^ 2 / (2 * ((K : ℝ) + 2) ^ 4) := by
  dsimp only
  set xStar := consensusMat m xStar₀
  set lamStar := -aggSmoothGrad g xStar
  set P := Matrix.consensusProjMatrix (Fin m)
  set C₁₁ := apmcNSConst11 L β₀ g xStar (x 0)
  set C₈ := apmcNSConst8 L β₀ g xStar (x 0)
  set C₇ := apmcNSConst7 L β₀ g xStar (x 0)
  set C₉ := apmcNSConst9 L β₀ g xStar (x 0)
  set C₁₀ := apmcNSConst10 L β₀ g xStar (x 0)
  have hkkt := isMatrixKKTPair_neg_aggSmoothGrad_consensusProj hfam hmin
  have hC11_pos : 0 < C₁₁ := by dsimp [C₁₁]; rw [apmcNSConst11_def]; positivity
  have hC9_pos : 0 < C₉ := by dsimp [C₉]; rw [apmcNSConst9_def]; positivity
  have hlyap_prefix : ∀ j ≤ K,
      smoothLagGap f xStar lamStar (x (j + 1)) / θ j ^ 2 +
        (1 / (2 * β₀)) * ‖(β₀ / ϑ j) • (P * x (j + 1)) - lamStar‖ ^ 2 +
        (L / 2) * ‖apmcAnchor θ x (j + 1) - xStar‖ ^ 2 ≤ C₁₁ := fun j hj ↦
    apmc_nonStronglyConvex_lyapunov_le hfam hm hL hβ₀ hmin hθ0 hθ_pos hrec hϑ_eq
      (hinex.mono hj) (fun k hk ↦ hε_le k (hk.trans hj))
  have hlyapK := hlyap_prefix K le_rfl
  have hgap_nn := smoothLagGap_nonneg hkkt (x (K + 1))
  have hθK_pos : 0 < θ K := hθ_pos K
  have hθK_le : θ K ≤ 2 / ((K : ℝ) + 2) := apmc_theta_le_two_div_add_two hθ0 hθ_pos hrec K
  have hθK_sq_le : θ K ^ 2 ≤ 4 / ((K : ℝ) + 2) ^ 2 := by
    calc θ K ^ 2 ≤ (2 / ((K : ℝ) + 2)) ^ 2 := pow_le_pow_left₀ hθK_pos.le hθK_le 2
      _ = 4 / ((K : ℝ) + 2) ^ 2 := by rw [div_pow]; norm_num
  have hϑK_pos : 0 < ϑ K := by rw [hϑ_eq]; positivity
  have hlam_norm : ‖lamStar‖ = ‖aggSmoothGrad g xStar‖ := norm_neg _
  have hbd2 : ‖P * x (K + 1)‖ ≤ C₈ / ((K : ℝ) + 2) ^ 2 := by
    have h1 : (1 / (2 * β₀)) * ‖(β₀ / ϑ K) • (P * x (K + 1)) - lamStar‖ ^ 2 ≤ C₁₁ := by
      linarith [div_nonneg hgap_nn (sq_nonneg (θ K)),
        (by positivity : 0 ≤ (L / 2) * ‖apmcAnchor θ x (K + 1) - xStar‖ ^ 2)]
    have h2 : ‖(β₀ / ϑ K) • (P * x (K + 1)) - lamStar‖ ^ 2 ≤ 2 * β₀ * C₁₁ := by
      have hm1 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * β₀)
      have hid : (2 * β₀) *
          ((1 / (2 * β₀)) * ‖(β₀ / ϑ K) • (P * x (K + 1)) - lamStar‖ ^ 2) =
          ‖(β₀ / ϑ K) • (P * x (K + 1)) - lamStar‖ ^ 2 := by field_simp [hβ₀.ne']
      linarith
    have hrt := Real.le_sqrt_of_sq_le h2
    have htri : (β₀ / ϑ K) * ‖P * x (K + 1)‖ ≤
        Real.sqrt (2 * β₀ * C₁₁) + ‖aggSmoothGrad g xStar‖ := by
      have hns : (β₀ / ϑ K) * ‖P * x (K + 1)‖ = ‖(β₀ / ϑ K) • (P * x (K + 1))‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hadd := norm_add_le ((β₀ / ϑ K) • (P * x (K + 1)) - lamStar) lamStar
      rw [sub_add_cancel, hlam_norm] at hadd; linarith
    have hmul := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ ϑ K / β₀)
    have hid1 : (ϑ K / β₀) * ((β₀ / ϑ K) * ‖P * x (K + 1)‖) = ‖P * x (K + 1)‖ := by
      field_simp [hβ₀.ne', hϑK_pos.ne']
    rw [hid1, hϑ_eq K] at hmul
    refine hmul.trans ?_
    have hstep : (θ K ^ 2 / β₀) * (Real.sqrt (2 * β₀ * C₁₁) + ‖aggSmoothGrad g xStar‖) ≤
        ((4 / ((K : ℝ) + 2) ^ 2) / β₀) *
          (Real.sqrt (2 * β₀ * C₁₁) + ‖aggSmoothGrad g xStar‖) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hθK_sq_le hβ₀.le) (by positivity)
    refine hstep.trans (le_of_eq ?_)
    dsimp [C₈, C₁₁]; rw [apmcNSConst8_def]; field_simp [hβ₀.ne']
  have hbd1 : aggSmoothObj f (x (K + 1)) - aggSmoothObj f xStar ≤ C₇ / ((K : ℝ) + 2) ^ 2 := by
    have h1 : smoothLagGap f xStar lamStar (x (K + 1)) / θ K ^ 2 ≤ C₁₁ := by
      linarith [(by positivity : 0 ≤ (1 / (2 * β₀)) *
          ‖(β₀ / ϑ K) • (P * x (K + 1)) - lamStar‖ ^ 2),
        (by positivity : 0 ≤ (L / 2) * ‖apmcAnchor θ x (K + 1) - xStar‖ ^ 2)]
    have h2 : smoothLagGap f xStar lamStar (x (K + 1)) ≤ 4 * C₁₁ / ((K : ℝ) + 2) ^ 2 := by
      have hm1 := (div_le_iff₀ (pow_pos hθK_pos 2)).mp h1
      calc smoothLagGap f xStar lamStar (x (K + 1))
          ≤ C₁₁ * θ K ^ 2 := hm1
        _ ≤ C₁₁ * (4 / ((K : ℝ) + 2) ^ 2) := mul_le_mul_of_nonneg_left hθK_sq_le hC11_pos.le
        _ = 4 * C₁₁ / ((K : ℝ) + 2) ^ 2 := by ring
    rw [smoothLagGap_def] at h2
    have hcs : -⟪lamStar, P * x (K + 1)⟫_ℝ ≤
        ‖aggSmoothGrad g xStar‖ * (C₈ / ((K : ℝ) + 2) ^ 2) := by
      have hc1 := neg_le_of_abs_le (abs_real_inner_le_norm lamStar (P * x (K + 1)))
      rw [hlam_norm] at hc1
      linarith [mul_le_mul_of_nonneg_left hbd2 (norm_nonneg (aggSmoothGrad g xStar))]
    have hC7_eq : 4 * C₁₁ / ((K : ℝ) + 2) ^ 2 +
        ‖aggSmoothGrad g xStar‖ * (C₈ / ((K : ℝ) + 2) ^ 2) = C₇ / ((K : ℝ) + 2) ^ 2 := by
      dsimp [C₇, C₁₁, C₈]; rw [apmcNSConst7_def]; ring
    linarith
  have hx_norm_prefix : ∀ j ≤ K + 1, ‖x j - xStar‖ ≤ Real.sqrt C₉ := by
    intro j hj
    induction j with
    | zero =>
      refine Real.le_sqrt_of_sq_le ?_
      dsimp [C₉, C₁₁]; rw [apmcNSConst9_def, apmcNSConst11_def]
      rw [le_div_iff₀ hL]
      have : 0 ≤ ‖aggSmoothGrad g xStar‖ ^ 2 / β₀ := by positivity
      have : 0 ≤ L * ‖x 0 - xStar‖ ^ 2 := by positivity
      linarith
    | succ j ih =>
      have hjK : j ≤ K := Nat.le_of_succ_le_succ hj
      have hih := ih (Nat.le_of_succ_le hj)
      have hlj := hlyap_prefix j hjK
      have hw_sq : ‖apmcAnchor θ x (j + 1) - xStar‖ ^ 2 ≤ C₉ := by
        have hgap_j := smoothLagGap_nonneg hkkt (x (j + 1))
        have h1 : (L / 2) * ‖apmcAnchor θ x (j + 1) - xStar‖ ^ 2 ≤ C₁₁ := by
          linarith [div_nonneg hgap_j (sq_nonneg (θ j)),
            (by positivity : 0 ≤ (1 / (2 * β₀)) *
              ‖(β₀ / ϑ j) • (P * x (j + 1)) - lamStar‖ ^ 2)]
        dsimp [C₉]; rw [apmcNSConst9_def, le_div_iff₀ hL]
        linarith
      have hw_le : ‖apmcAnchor θ x (j + 1) - xStar‖ ≤ Real.sqrt C₉ :=
        Real.le_sqrt_of_sq_le hw_sq
      have hconv_id : x (j + 1) - xStar =
          θ j • (apmcAnchor θ x (j + 1) - xStar) + (1 - θ j) • (x j - xStar) := by
        have hstep := apmcAnchor_step_eq x xStar j (hθ_pos j).ne'
        ext a b
        have hab := congrArg (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M a b) hstep
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hab ⊢
        linarith
      have hθj_le1 : θ j ≤ 1 := apmc_theta_le_one hθ0 hθ_pos hrec j
      calc ‖x (j + 1) - xStar‖
          = ‖θ j • (apmcAnchor θ x (j + 1) - xStar) + (1 - θ j) • (x j - xStar)‖ := by
            rw [hconv_id]
        _ ≤ ‖θ j • (apmcAnchor θ x (j + 1) - xStar)‖ + ‖(1 - θ j) • (x j - xStar)‖ :=
            norm_add_le _ _
        _ = θ j * ‖apmcAnchor θ x (j + 1) - xStar‖ + (1 - θ j) * ‖x j - xStar‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (hθ_pos j).le,
              Real.norm_of_nonneg (sub_nonneg.mpr hθj_le1)]
        _ ≤ θ j * Real.sqrt C₉ + (1 - θ j) * Real.sqrt C₉ :=
            add_le_add (mul_le_mul_of_nonneg_left hw_le (hθ_pos j).le)
              (mul_le_mul_of_nonneg_left hih (sub_nonneg.mpr hθj_le1))
        _ = Real.sqrt C₉ := by ring
  have hxK1_le : ‖x (K + 1) - xStar‖ ≤ Real.sqrt C₉ := hx_norm_prefix (K + 1) le_rfl
  have hbd3 : ‖x (K + 1) - xStar‖ ^ 2 ≤ C₉ := by
    calc ‖x (K + 1) - xStar‖ ^ 2 ≤ Real.sqrt C₉ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hxK1_le 2
      _ = C₉ := Real.sq_sqrt hC9_pos.le
  have hbd4 : aggSmoothObj f (consensusMat m (rowAvg (x (K + 1)))) - aggSmoothObj f xStar ≤
      C₁₀ / ((K : ℝ) + 2) ^ 2 + L * C₈ ^ 2 / (2 * ((K : ℝ) + 2) ^ 4) := by
    have htrans := aggSmoothObj_consensusMat_rowAvg_sub_le hfam hm xStar (x (K + 1))
    change aggSmoothObj f (consensusMat m (rowAvg (x (K + 1)))) - aggSmoothObj f xStar ≤
      (‖aggSmoothGrad g xStar‖ + L * ‖x (K + 1) - xStar‖) * ‖P * x (K + 1)‖ +
        (L / 2) * ‖P * x (K + 1)‖ ^ 2 +
        (aggSmoothObj f (x (K + 1)) - aggSmoothObj f xStar) at htrans
    have hlin : (‖aggSmoothGrad g xStar‖ + L * ‖x (K + 1) - xStar‖) * ‖P * x (K + 1)‖ ≤
        (‖aggSmoothGrad g xStar‖ + L * Real.sqrt C₉) * (C₈ / ((K : ℝ) + 2) ^ 2) :=
      mul_le_mul (by linarith [mul_le_mul_of_nonneg_left hxK1_le hL.le]) hbd2
        (norm_nonneg _) (by positivity)
    have hquad : (L / 2) * ‖P * x (K + 1)‖ ^ 2 ≤ L * C₈ ^ 2 / (2 * ((K : ℝ) + 2) ^ 4) := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hbd2 2
      have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ L / 2)
      have hK2 : (0 : ℝ) < (K : ℝ) + 2 := by positivity
      refine hmul.trans (le_of_eq ?_)
      field_simp [hK2.ne']
    have hC10_eq : (‖aggSmoothGrad g xStar‖ + L * Real.sqrt C₉) * (C₈ / ((K : ℝ) + 2) ^ 2) +
        C₇ / ((K : ℝ) + 2) ^ 2 = C₁₀ / ((K : ℝ) + 2) ^ 2 := by
      dsimp [C₁₀, C₉, C₈, C₇]; rw [apmcNSConst10_def]; ring
    linarith
  exact ⟨hbd1, hbd2, hbd3, hbd4⟩

end NonStronglyConvexConvergence

end Papers.arxiv_1810_01053
