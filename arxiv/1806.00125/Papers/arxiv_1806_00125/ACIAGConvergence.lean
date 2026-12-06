module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoi-To Wai, Wei Shi, Cesar A. Uribe,
   Angelia Nedich, Anna Scaglione, "Accelerating Incremental Gradient Optimization with
   Curvature Information", arXiv:1806.00125v2, https://arxiv.org/abs/1806.00125. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1806_00125.Defs
public import Papers.arxiv_1806_00125.NonlinearRecurrences

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_1806_00125.ACIAGRegimes
import Papers.arxiv_1806_00125.ErrorBounds

/-!
# Global and Asymptotic Accelerated Linear Convergence of A-CIAG

Global two-phase linear convergence theorems for the Accelerated Curvature-Aided Incremental
Aggregated Gradient (`A-CIAG`) method on arbitrary real Hilbert spaces `H`.

All iteration counters use 0-based `ℕ` indexing (`n : ℕ` corresponds to `n + 1` in the 1-based
indexing of `arXiv:1806.00125`, so `h 0` is the initial optimality gap `h^{(1)}`). All proofs run
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Step-size thresholds and condition-number identity:
  `aciagStepBound1`, `aciagStepBound1_def`, `aciagStepBound1_pos`,
  `aciagStepBound2`, `aciagStepBound2_def`, `aciagStepBound2_pos`,
  `aciagStepBound3`, `aciagStepBound3_def`, `aciagStepBound3_pos`,
  `sqrt_mul_step_eq_div_cond`.
* Block-exponent bridge lemma:
  `block_decay_2K_plus_1_of_2K_plus_2`.
* Main `A-CIAG` convergence theorems and quadratic specialization:
  `aciag_convergence_of_step_ineq`,
  `aciag_convergence`,
  `aciag_convergence_quadratic`.
* Concrete non-vacuity witness on a non-quadratic strongly convex objective:
  `aciag_convergence_nonvacuous_example`.

## Source correspondence

Read against `ciag_journal_Final.tex` (`arXiv:1806.00125v2`), with 0-based `n : ℕ` corresponding
to 1-based `n + 1`:

* Eq. (33): `aciagStepBound1`, `aciagStepBound2`, `aciagStepBound3`.
* Theorem 2, Eqs. (31)–(35), and Appendix F:
  `aciag_convergence_of_step_ineq`, `aciag_convergence`, `sqrt_mul_step_eq_div_cond`.
* Quadratic-component specialization (`L_H = 0`) in Section 4:
  `aciag_convergence_quadratic`.
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_1806_00125

/-! ### 1. Named step-size thresholds and block-exponent bridge -/

/-- First step-size threshold `c̄₁` for `A-CIAG`, governing the linear tracking-error term. -/
def aciagStepBound1 (K : ℕ) (μ L L_H h₀ : ℝ) : ℝ :=
  ((Real.sqrt μ / (Real.sqrt 18 * (K : ℝ) ^ 2 * L_H)) *
    (L ^ 2 / ((20 * L ^ 2 / μ) * (2 * h₀) ^ (1 / 2 : ℝ) +
      (40 * L_H / μ) ^ 2 * (2 * h₀) ^ (3 / 2 : ℝ)))) ^ (1 / 2 : ℝ)

/-- Defining formula for `aciagStepBound1`. -/
theorem aciagStepBound1_def (K : ℕ) (μ L L_H h₀ : ℝ) :
    aciagStepBound1 K μ L L_H h₀ =
      ((Real.sqrt μ / (Real.sqrt 18 * (K : ℝ) ^ 2 * L_H)) *
        (L ^ 2 / ((20 * L ^ 2 / μ) * (2 * h₀) ^ (1 / 2 : ℝ) +
          (40 * L_H / μ) ^ 2 * (2 * h₀) ^ (3 / 2 : ℝ)))) ^ (1 / 2 : ℝ) := by
  rfl

/-- Positivity of `aciagStepBound1` when `0 < K`, `0 < μ`, `0 < L`, `0 < L_H`, and `0 < h₀`. -/
theorem aciagStepBound1_pos {K : ℕ} {μ L L_H h₀ : ℝ} (hK : 0 < K) (hμ : 0 < μ) (hL : 0 < L)
    (hLH : 0 < L_H) (hh₀ : 0 < h₀) : 0 < aciagStepBound1 K μ L L_H h₀ := by
  rw [aciagStepBound1_def]
  have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK
  have h1 : 0 < (2 * h₀) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have h3 : 0 < (2 * h₀) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  positivity

/-- Second step-size threshold `c̄₂` for `A-CIAG`, governing the quadratic tracking-error term. -/
def aciagStepBound2 (K : ℕ) (μ L L_H h₀ : ℝ) : ℝ :=
  ((2 * μ / (81 * (K : ℝ) ^ 4 * L_H ^ 2)) *
    (L ^ 4 / ((20 * L ^ 2 / μ) ^ 2 * (2 * h₀) +
      (40 * L_H / μ) ^ 4 * (2 * h₀) ^ 3))) ^ (1 / 4 : ℝ)

/-- Defining formula for `aciagStepBound2`. -/
theorem aciagStepBound2_def (K : ℕ) (μ L L_H h₀ : ℝ) :
    aciagStepBound2 K μ L L_H h₀ =
      ((2 * μ / (81 * (K : ℝ) ^ 4 * L_H ^ 2)) *
        (L ^ 4 / ((20 * L ^ 2 / μ) ^ 2 * (2 * h₀) +
          (40 * L_H / μ) ^ 4 * (2 * h₀) ^ 3))) ^ (1 / 4 : ℝ) := by
  rfl

/-- Positivity of `aciagStepBound2` when `0 < K`, `0 < μ`, `0 < L`, `0 < L_H`, and `0 < h₀`. -/
theorem aciagStepBound2_pos {K : ℕ} {μ L L_H h₀ : ℝ} (hK : 0 < K) (hμ : 0 < μ) (hL : 0 < L)
    (hLH : 0 < L_H) (hh₀ : 0 < h₀) : 0 < aciagStepBound2 K μ L L_H h₀ := by
  rw [aciagStepBound2_def]
  have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK
  positivity

/-- Third step-size threshold `c̄₃` for `A-CIAG`, ensuring nonpositive extrapolation damping. -/
def aciagStepBound3 (K : ℕ) (μ L L_H h₀ : ℝ) : ℝ :=
  L / (Real.sqrt 324 * (K : ℝ) ^ 2 * L_H * (h₀ ^ (1 / 2 : ℝ) / Real.sqrt μ) +
    1296 * (K : ℝ) ^ 4 * L_H ^ 2 * (h₀ / μ ^ 2) + μ)

/-- Defining formula for `aciagStepBound3`. -/
theorem aciagStepBound3_def (K : ℕ) (μ L L_H h₀ : ℝ) :
    aciagStepBound3 K μ L L_H h₀ =
      L / (Real.sqrt 324 * (K : ℝ) ^ 2 * L_H * (h₀ ^ (1 / 2 : ℝ) / Real.sqrt μ) +
        1296 * (K : ℝ) ^ 4 * L_H ^ 2 * (h₀ / μ ^ 2) + μ) := by
  rfl

/-- Positivity of `aciagStepBound3` when `0 < μ`, `0 < L`, `0 ≤ L_H`, and `0 ≤ h₀`. -/
theorem aciagStepBound3_pos {K : ℕ} {μ L L_H h₀ : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hLH : 0 ≤ L_H) (hh₀ : 0 ≤ h₀) : 0 < aciagStepBound3 K μ L L_H h₀ := by
  rw [aciagStepBound3_def]
  have hr : 0 ≤ h₀ ^ (1 / 2 : ℝ) := Real.rpow_nonneg hh₀ _
  positivity

/-- Condition-number reformulation `√(μ * (c / L)) = √(c / (L / μ))` of the asymptotic rate. -/
theorem sqrt_mul_step_eq_div_cond (μ L c : ℝ) :
    Real.sqrt (μ * (c / L)) = Real.sqrt (c / (L / μ)) := by
  congr 1
  rw [div_div_eq_mul_div, mul_comm c μ, mul_div_assoc]

/-- Bridge converting a `2 * K + 2`-block geometric decay bound with exponent
`natCeilDiv n (2 * K + 2)` into a `2 * K + 1`-block decay bound with shifted exponent
`natCeilDiv (n + 1) (2 * K + 1)`. -/
theorem block_decay_2K_plus_1_of_2K_plus_2 {K : ℕ} {δ₀ h₀ : ℝ} {h : ℕ → ℝ}
    (hδ₀_nn : 0 ≤ δ₀) (hδ₀_lt : δ₀ < 1) (hh₀ : 0 ≤ h₀) (h0_eq : h 0 = h₀)
    (hbnd : ∀ n : ℕ, h n ≤ δ₀ ^ natCeilDiv n (2 * K + 2) * (2 * h₀)) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧
      ∀ n : ℕ, h n ≤ δ ^ natCeilDiv (n + 1) (2 * K + 1) * (2 * h₀) := by
  let δ : ℝ := max (δ₀ ^ (1 / 3 : ℝ)) (1 / 2)
  have hδ_nn : 0 ≤ δ := le_max_of_le_right (by norm_num)
  have hδ_lt : δ < 1 := by
    refine max_lt ?_ (by norm_num)
    exact Real.rpow_lt_one hδ₀_nn hδ₀_lt (by norm_num)
  refine ⟨δ, hδ_nn, hδ_lt, fun n ↦ ?_⟩
  cases n with
  | zero =>
    have hceil1 : natCeilDiv 1 (2 * K + 1) = 1 := by
      rw [natCeilDiv_def]
      have hpos : 0 < 2 * K + 1 := by omega
      have hnum : 1 + (2 * K + 1) - 1 = 2 * K + 1 := by omega
      rw [hnum, Nat.div_self hpos]
    rw [hceil1, pow_one, h0_eq]
    have hhalf : (1 / 2 : ℝ) ≤ δ := le_max_right _ _
    nlinarith
  | succ m =>
    set z : ℕ := natCeilDiv (m + 1) (2 * K + 2)
    have hM2_pos : 0 < 2 * K + 2 := by omega
    have hM1_pos : 0 < 2 * K + 1 := by omega
    have hz_pos : 0 < z := (lt_natCeilDiv_iff hM2_pos).2 (by omega)
    have hm_le : m + 1 ≤ z * (2 * K + 2) := (natCeilDiv_le_iff hM2_pos).1 le_rfl
    have hceil_le : natCeilDiv (m + 2) (2 * K + 1) ≤ 3 * z := by
      rw [natCeilDiv_le_iff hM1_pos]
      have hgap : z * (2 * K + 2) + 1 ≤ 3 * z * (2 * K + 1) := by
        have hmul : z * (4 * K + 1) ≥ 1 := by
          calc 1 = 1 * 1 := rfl
            _ ≤ z * (4 * K + 1) := Nat.mul_le_mul hz_pos (by omega)
        linarith
      omega
    have hrpow_eq : δ₀ ^ z = (δ₀ ^ (1 / 3 : ℝ)) ^ (3 * z) := by
      rw [← Real.rpow_natCast (δ₀ ^ (1 / 3 : ℝ)) (3 * z), ← Real.rpow_mul hδ₀_nn,
        ← Real.rpow_natCast δ₀ z]
      congr 1
      push_cast
      ring
    have hpow_le : δ₀ ^ z ≤ δ ^ natCeilDiv (m + 2) (2 * K + 1) := by
      calc δ₀ ^ z
          = (δ₀ ^ (1 / 3 : ℝ)) ^ (3 * z) := hrpow_eq
        _ ≤ δ ^ (3 * z) :=
            pow_le_pow_left₀ (Real.rpow_nonneg hδ₀_nn _) (le_max_left _ _) (3 * z)
        _ ≤ δ ^ natCeilDiv (m + 2) (2 * K + 1) :=
            pow_le_pow_of_le_one hδ_nn hδ_lt.le hceil_le
    exact (hbnd (m + 1)).trans (mul_le_mul_of_nonneg_right hpow_le (by linarith))

/-! ### 2. Main A-CIAG convergence theorems -/

section MainTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma aciag_step_le_half_div_L {L c γ : ℝ} (hL : 0 < L) (hc_half : c ≤ 1 / 2)
    (hγ : γ = c / L) : γ ≤ 1 / (2 * L) := by
  rw [hγ, div_le_div_iff₀ hL (by positivity)]
  have hm := mul_le_mul_of_nonneg_right hc_half (show (0 : ℝ) ≤ 2 * L by positivity)
  linarith

/-- Division-free global and asymptotic accelerated linear convergence theorem for `A-CIAG`,
requiring no strict positivity on `K`, `∑ i, L_Hi i`, or the initial gap `h 0`, valid for any step
parameter `0 < c ≤ 1 / 2` satisfying the three algebraic step-size inequalities. -/
theorem aciag_convergence_of_step_ineq {m K : ℕ} {μ L γ α c : ℝ} {L_Hi : Fin m → ℝ}
    {f : Fin m → H → ℝ} {τ : ℕ → Fin m → ℕ}
    (hτ : IsBoundedDelay K τ) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (hH : ∀ i : Fin m, TauCeti.HasLipschitzHessian (L_Hi i) (f i))
    (hc0 : 0 < c) (hc_half : c ≤ 1 / 2)
    (hγ : γ = c / L) (hα : α = (1 - Real.sqrt (μ * γ)) / (1 + Real.sqrt (μ * γ)))
    (θ₀ : H)
    (hstep1 :
      let L_H := ∑ i : Fin m, L_Hi i
      let h₀ := aciagFuncGap f τ γ α θ₀ (optMinimizer (finiteSumObj f)) 0
      γ ^ 2 * (Real.sqrt 18 * (K : ℝ) ^ 2 * L_H) *
        ((20 * L ^ 2 / μ) * (2 * h₀) ^ (1 / 2 : ℝ) +
          (40 * L_H / μ) ^ 2 * (2 * h₀) ^ (3 / 2 : ℝ)) < Real.sqrt μ)
    (hstep2 :
      let L_H := ∑ i : Fin m, L_Hi i
      let h₀ := aciagFuncGap f τ γ α θ₀ (optMinimizer (finiteSumObj f)) 0
      γ ^ 4 * (81 * (K : ℝ) ^ 4 * L_H ^ 2) *
        ((20 * L ^ 2 / μ) ^ 2 * (2 * h₀) +
          (40 * L_H / μ) ^ 4 * (2 * h₀) ^ 3) < 2 * μ)
    (hstep3 :
      let L_H := ∑ i : Fin m, L_Hi i
      let h₀ := aciagFuncGap f τ γ α θ₀ (optMinimizer (finiteSumObj f)) 0
      γ * (Real.sqrt 324 * (K : ℝ) ^ 2 * L_H * (h₀ ^ (1 / 2 : ℝ) / Real.sqrt μ) +
        1296 * (K : ℝ) ^ 4 * L_H ^ 2 * (h₀ / μ ^ 2) + μ) < 1) :
    let h := aciagFuncGap f τ γ α θ₀ (optMinimizer (finiteSumObj f))
    (∃ δ, 0 ≤ δ ∧ δ < 1 ∧ ∀ n : ℕ, h n ≤ δ ^ natCeilDiv (n + 1) (2 * K + 1) * (2 * h 0)) ∧
      ∃ hbar : ℕ → ℝ, hbar 0 = h 0 ∧ (∀ n : ℕ, h n ≤ hbar n) ∧ (∀ n ≥ 1, 0 < hbar n) ∧
        Filter.Tendsto (fun n ↦ hbar (n + 1) / hbar n) Filter.atTop
          (nhds (1 - Real.sqrt (μ * γ))) := by
  intro h
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hγ0 : 0 < γ := by rw [hγ]; exact div_pos hc0 hL
  have hγ_le : γ ≤ 1 / (2 * L) := aciag_step_le_half_div_L hL hc_half hγ
  have hh0_nn : 0 ≤ h 0 := by
    dsimp only [h]
    rw [aciagFuncGap_def]
    exact sub_nonneg.2 (apply_optMinimizer_le hμ hL hconv hsmooth _)
  have hreg :
      (∃ δ₀, 0 ≤ δ₀ ∧ δ₀ < 1 ∧ ∀ n : ℕ, h n ≤ δ₀ ^ natCeilDiv n (2 * K + 2) * (2 * h 0)) ∧
        ∃ hbar : ℕ → ℝ, hbar 0 = h 0 ∧ (∀ n : ℕ, h n ≤ hbar n) ∧ (∀ n ≥ 1, 0 < hbar n) ∧
          Filter.Tendsto (fun n ↦ hbar (n + 1) / hbar n) Filter.atTop
            (nhds (1 - Real.sqrt (μ * γ))) := by
    rcases Nat.eq_zero_or_pos K with rfl | hK_pos
    · have h0 := aciag_convergence_of_zero_err (K := 0) hμ hμL hconv hsmooth hγ0 hγ_le hα θ₀
        fun ℓ ↦ aciagGradError_of_zero_delay hτ fun i ↦ (hH i).differentiable _
      exact ⟨⟨1 - Real.sqrt (μ * γ), h0.1.le, h0.2.1, h0.2.2.2.1⟩, h0.2.2.2.2⟩
    · by_cases hr :
          (∑ i : Fin m, L_Hi i) *
            Real.sqrt (aciagFuncGap f τ γ α θ₀ (optMinimizer (finiteSumObj f)) 0) /
              (μ * Real.sqrt μ) ≤ 1 / 120
      · exact aciag_convergence_small_init hτ hμ hμL hconv hsmooth hH hγ0 hγ_le hα θ₀ hr
      · exact aciag_convergence_large_init hK_pos hτ hμ hμL hconv hsmooth hH hγ0 hγ_le hα θ₀
          (lt_of_not_ge hr) hstep1 hstep2 hstep3
  obtain ⟨⟨δ₀, hδ₀_nn, hδ₀_lt, hbnd⟩, hbar_ex⟩ := hreg
  exact ⟨block_decay_2K_plus_1_of_2K_plus_2 hδ₀_nn hδ₀_lt hh0_nn rfl hbnd, hbar_ex⟩

/-- Global and asymptotic accelerated linear convergence of `A-CIAG` on a real Hilbert space under
bounded delay, strong convexity, Lipschitz gradient, Lipschitz component Hessians, and step size
below `min {aciagStepBound1, aciagStepBound2, aciagStepBound3, 1 / 2}`. -/
theorem aciag_convergence {m K : ℕ} {μ L γ α c : ℝ} {L_Hi : Fin m → ℝ}
    {f : Fin m → H → ℝ} {τ : ℕ → Fin m → ℕ}
    (hK : 0 < K) (hτ : IsBoundedDelay K τ) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (hH : ∀ i : Fin m, TauCeti.HasLipschitzHessian (L_Hi i) (f i))
    (hLH : 0 < ∑ i : Fin m, L_Hi i) (θ₀ : H)
    (hh₀ : 0 < aciagFuncGap f τ γ α θ₀ (optMinimizer (finiteSumObj f)) 0)
    (hc0 : 0 < c) (hγ : γ = c / L)
    (hα : α = (1 - Real.sqrt (μ * γ)) / (1 + Real.sqrt (μ * γ)))
    (hc :
      let L_H := ∑ i : Fin m, L_Hi i
      let h₀ := aciagFuncGap f τ γ α θ₀ (optMinimizer (finiteSumObj f)) 0
      c < min (aciagStepBound1 K μ L L_H h₀)
        (min (aciagStepBound2 K μ L L_H h₀) (min (aciagStepBound3 K μ L L_H h₀) (1 / 2)))) :
    let h := aciagFuncGap f τ γ α θ₀ (optMinimizer (finiteSumObj f))
    (∃ δ, 0 ≤ δ ∧ δ < 1 ∧ ∀ n : ℕ, h n ≤ δ ^ natCeilDiv (n + 1) (2 * K + 1) * (2 * h 0)) ∧
      ∃ hbar : ℕ → ℝ, hbar 0 = h 0 ∧ (∀ n : ℕ, h n ≤ hbar n) ∧ (∀ n ≥ 1, 0 < hbar n) ∧
        Filter.Tendsto (fun n ↦ hbar (n + 1) / hbar n) Filter.atTop
          (nhds (1 - Real.sqrt (μ * γ))) := by
  set L_H : ℝ := ∑ i : Fin m, L_Hi i
  set h₀ : ℝ := aciagFuncGap f τ γ α θ₀ (optMinimizer (finiteSumObj f)) 0
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK
  have hc1 : c < aciagStepBound1 K μ L L_H h₀ := (lt_min_iff.1 hc).1
  have hc234 : c < min (aciagStepBound2 K μ L L_H h₀)
      (min (aciagStepBound3 K μ L L_H h₀) (1 / 2)) := (lt_min_iff.1 hc).2
  have hc2 : c < aciagStepBound2 K μ L L_H h₀ := (lt_min_iff.1 hc234).1
  have hc34 : c < min (aciagStepBound3 K μ L L_H h₀) (1 / 2) := (lt_min_iff.1 hc234).2
  have hc3 : c < aciagStepBound3 K μ L L_H h₀ := (lt_min_iff.1 hc34).1
  have hc_half : c ≤ 1 / 2 := (lt_min_iff.1 hc34).2.le
  have hstep1 :
      γ ^ 2 * (Real.sqrt 18 * (K : ℝ) ^ 2 * L_H) *
        ((20 * L ^ 2 / μ) * (2 * h₀) ^ (1 / 2 : ℝ) +
          (40 * L_H / μ) ^ 2 * (2 * h₀) ^ (3 / 2 : ℝ)) < Real.sqrt μ := by
    rw [aciagStepBound1_def, ← Real.sqrt_eq_rpow] at hc1
    set D₁ : ℝ :=
      (20 * L ^ 2 / μ) * (2 * h₀) ^ (1 / 2 : ℝ) + (40 * L_H / μ) ^ 2 * (2 * h₀) ^ (3 / 2 : ℝ)
    set B₁ : ℝ := (Real.sqrt μ / (Real.sqrt 18 * (K : ℝ) ^ 2 * L_H)) * (L ^ 2 / D₁)
    have h1 : 0 < (2 * h₀) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    have h3 : 0 < (2 * h₀) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    have hD₁_pos : 0 < D₁ := by positivity
    have hB₁_pos : 0 < B₁ := by positivity
    have hc_sq : c ^ 2 < B₁ := by
      have hp := pow_lt_pow_left₀ hc1 hc0.le (by decide : 2 ≠ 0)
      rwa [Real.sq_sqrt hB₁_pos.le] at hp
    have hden_pos : 0 < Real.sqrt 18 * (K : ℝ) ^ 2 * L_H * D₁ := by positivity
    have hL2_pos : 0 < L ^ 2 := by positivity
    have hc_eq : c = γ * L := by rw [hγ, div_mul_cancel₀ c hL.ne']
    rw [hc_eq, mul_pow] at hc_sq
    have hmul := mul_lt_mul_of_pos_right hc_sq hden_pos
    have hrhs : B₁ * (Real.sqrt 18 * (K : ℝ) ^ 2 * L_H * D₁) = Real.sqrt μ * L ^ 2 := by
      dsimp only [B₁]
      field_simp [(Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 18)).ne', hK_pos.ne', hLH.ne',
        hD₁_pos.ne']
    rw [hrhs] at hmul
    have hlhs :
        γ ^ 2 * L ^ 2 * (Real.sqrt 18 * (K : ℝ) ^ 2 * L_H * D₁) =
          γ ^ 2 * (Real.sqrt 18 * (K : ℝ) ^ 2 * L_H) * D₁ * L ^ 2 := by ring
    rw [hlhs] at hmul
    exact lt_of_mul_lt_mul_right hmul hL2_pos.le
  have hstep2 :
      γ ^ 4 * (81 * (K : ℝ) ^ 4 * L_H ^ 2) *
        ((20 * L ^ 2 / μ) ^ 2 * (2 * h₀) +
          (40 * L_H / μ) ^ 4 * (2 * h₀) ^ 3) < 2 * μ := by
    rw [aciagStepBound2_def] at hc2
    set D₂ : ℝ := (20 * L ^ 2 / μ) ^ 2 * (2 * h₀) + (40 * L_H / μ) ^ 4 * (2 * h₀) ^ 3
    set B₂ : ℝ := (2 * μ / (81 * (K : ℝ) ^ 4 * L_H ^ 2)) * (L ^ 4 / D₂)
    have hD₂_pos : 0 < D₂ := by positivity
    have hB₂_pos : 0 < B₂ := by positivity
    have hc4 : c ^ 4 < B₂ := by
      have hp := pow_lt_pow_left₀ hc2 hc0.le (by decide : 4 ≠ 0)
      have hpow4 : (B₂ ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = B₂ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hB₂_pos.le]
        norm_num
      rwa [hpow4] at hp
    have hden_pos : 0 < 81 * (K : ℝ) ^ 4 * L_H ^ 2 * D₂ := by positivity
    have hL4_pos : 0 < L ^ 4 := by positivity
    have hc_eq : c = γ * L := by rw [hγ, div_mul_cancel₀ c hL.ne']
    rw [hc_eq, mul_pow] at hc4
    have hmul := mul_lt_mul_of_pos_right hc4 hden_pos
    have hrhs : B₂ * (81 * (K : ℝ) ^ 4 * L_H ^ 2 * D₂) = (2 * μ) * L ^ 4 := by
      dsimp only [B₂]
      field_simp [hK_pos.ne', hLH.ne', hD₂_pos.ne']
    rw [hrhs] at hmul
    have hlhs :
        γ ^ 4 * L ^ 4 * (81 * (K : ℝ) ^ 4 * L_H ^ 2 * D₂) =
          γ ^ 4 * (81 * (K : ℝ) ^ 4 * L_H ^ 2) * D₂ * L ^ 4 := by ring
    rw [hlhs] at hmul
    exact lt_of_mul_lt_mul_right hmul hL4_pos.le
  have hstep3 :
      γ * (Real.sqrt 324 * (K : ℝ) ^ 2 * L_H * (h₀ ^ (1 / 2 : ℝ) / Real.sqrt μ) +
        1296 * (K : ℝ) ^ 4 * L_H ^ 2 * (h₀ / μ ^ 2) + μ) < 1 := by
    rw [aciagStepBound3_def] at hc3
    set D₃ : ℝ :=
      Real.sqrt 324 * (K : ℝ) ^ 2 * L_H * (h₀ ^ (1 / 2 : ℝ) / Real.sqrt μ) +
        1296 * (K : ℝ) ^ 4 * L_H ^ 2 * (h₀ / μ ^ 2) + μ
    have hr : 0 ≤ h₀ ^ (1 / 2 : ℝ) := Real.rpow_nonneg hh₀.le _
    have hD₃_pos : 0 < D₃ := by positivity
    have hmul : c * D₃ < L := (lt_div_iff₀ hD₃_pos).1 hc3
    rw [hγ, div_mul_eq_mul_div]
    exact (div_lt_one hL).2 hmul
  exact aciag_convergence_of_step_ineq hτ hμ hμL hconv hsmooth hH hc0 hc_half hγ hα θ₀
    hstep1 hstep2 hstep3

/-- Quadratic-objective specialization of `A-CIAG` convergence (`∑ i, L_Hi i = 0`), valid for every
delay bound `K : ℕ` and every step-size parameter `0 < c ≤ 1 / 2` (recovering the exact accelerated
rate `1 - √(1 / (2 * κ))` at `c = 1 / 2`). -/
theorem aciag_convergence_quadratic {m K : ℕ} {μ L γ α c : ℝ} {L_Hi : Fin m → ℝ}
    {f : Fin m → H → ℝ} {τ : ℕ → Fin m → ℕ}
    (hτ : IsBoundedDelay K τ) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (hH : ∀ i : Fin m, TauCeti.HasLipschitzHessian (L_Hi i) (f i))
    (hLH : ∑ i : Fin m, L_Hi i = 0)
    (hc0 : 0 < c) (hc_half : c ≤ 1 / 2)
    (hγ : γ = c / L) (hα : α = (1 - Real.sqrt (μ * γ)) / (1 + Real.sqrt (μ * γ)))
    (θ₀ : H) :
    let h := aciagFuncGap f τ γ α θ₀ (optMinimizer (finiteSumObj f))
    let ρ := 1 - Real.sqrt (μ * γ)
    0 < ρ ∧ ρ < 1 ∧
      (∀ n : ℕ, h n ≤ ρ ^ n * (2 * h 0)) ∧
      (∃ δ, 0 ≤ δ ∧ δ < 1 ∧ ∀ n : ℕ, h n ≤ δ ^ natCeilDiv (n + 1) (2 * K + 1) * (2 * h 0)) ∧
      ∃ hbar : ℕ → ℝ, hbar 0 = h 0 ∧ (∀ n : ℕ, h n ≤ hbar n) ∧ (∀ n ≥ 1, 0 < hbar n) ∧
        Filter.Tendsto (fun n ↦ hbar (n + 1) / hbar n) Filter.atTop (nhds ρ) := by
  intro h ρ
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hγ0 : 0 < γ := by rw [hγ]; exact div_pos hc0 hL
  have hγ_le : γ ≤ 1 / (2 * L) := aciag_step_le_half_div_L hL hc_half hγ
  have hh0_nn : 0 ≤ h 0 := by
    dsimp only [h]
    rw [aciagFuncGap_def]
    exact sub_nonneg.2 (apply_optMinimizer_le hμ hL hconv hsmooth _)
  have h0 := aciag_convergence_of_zero_err (K := K) hμ hμL hconv hsmooth hγ0 hγ_le hα θ₀
    fun ℓ ↦ aciagGradError_eq_zero_of_sum_eq_zero hH hτ hLH γ α θ₀ ℓ
  exact ⟨h0.1, h0.2.1, h0.2.2.1,
    block_decay_2K_plus_1_of_2K_plus_2 h0.1.le h0.2.1 hh0_nn rfl h0.2.2.2.1, h0.2.2.2.2⟩

end MainTheorems

/-! ### 3. Concrete intended-domain non-vacuity witness -/

section NonVacuity

private def demoCompACIAG (x : ℝ) : ℝ :=
  x ^ 2 + (1 / 4) * Real.cos x

private lemma hasDerivAt_demoCompACIAG (x : ℝ) :
    HasDerivAt demoCompACIAG (2 * x - (1 / 4) * Real.sin x) x := by
  have hsq : (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ t * t := funext fun t ↦ sq t
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    rw [hsq]
    convert (hasDerivAt_id' x).mul (hasDerivAt_id' x) using 1
    ring
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 4 : ℝ) * Real.cos t) ((1 / 4 : ℝ) * (-Real.sin x)) x :=
    (Real.hasDerivAt_cos x).const_mul (1 / 4 : ℝ)
  have hadd : HasDerivAt demoCompACIAG (2 * x + (1 / 4 : ℝ) * (-Real.sin x)) x :=
    h1.fun_add h2
  convert hadd using 1
  ring

private lemma gradient_demoCompACIAG (x : ℝ) :
    gradient demoCompACIAG x = 2 * x - (1 / 4) * Real.sin x := by
  have hd := hasDerivAt_demoCompACIAG x
  exact (hasGradientAt_iff_hasFDerivAt.2 (hd.hasFDerivAt.congr_fderiv (by ext; simp))).gradient

private lemma hasDerivAt_gradient_demoCompACIAG (x : ℝ) :
    HasDerivAt (gradient demoCompACIAG) (2 - (1 / 4) * Real.cos x) x := by
  have hgrad : gradient demoCompACIAG = fun t : ℝ ↦ 2 * t - (1 / 4) * Real.sin t :=
    funext gradient_demoCompACIAG
  rw [hgrad]
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
    simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 4 : ℝ) * Real.sin t) ((1 / 4 : ℝ) * Real.cos x) x :=
    (Real.hasDerivAt_sin x).const_mul (1 / 4 : ℝ)
  exact h1.fun_sub h2

private lemma hessianOperator_demoCompACIAG (x : ℝ) :
    TauCeti.hessianOperator demoCompACIAG x =
      (2 - (1 / 4) * Real.cos x) • ContinuousLinearMap.id ℝ ℝ := by
  rw [← TauCeti.fderiv_gradient]
  exact ((hasDerivAt_gradient_demoCompACIAG x).hasFDerivAt.congr_fderiv (by ext; simp)).fderiv

private lemma hasLipschitzHessian_demoCompACIAG :
    TauCeti.HasLipschitzHessian (1 / 4 : ℝ) demoCompACIAG := by
  rw [TauCeti.hasLipschitzHessian_iff]
  refine ⟨by norm_num, fun x ↦ (hasDerivAt_demoCompACIAG x).differentiableAt,
    fun x ↦ (hasDerivAt_gradient_demoCompACIAG x).differentiableAt, fun x y ↦ ?_⟩
  rw [hessianOperator_demoCompACIAG, hessianOperator_demoCompACIAG, ← sub_smul, norm_smul,
    ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
  have hsub :
      (2 - (1 / 4 : ℝ) * Real.cos x) - (2 - (1 / 4 : ℝ) * Real.cos y) =
        -((1 / 4 : ℝ) * (Real.cos x - Real.cos y)) := by
    ring
  have hcos_lip : |Real.cos x - Real.cos y| ≤ |x - y| := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Real.cos) (f' := fun t ↦ -Real.sin t) (s := univ) (C := 1)
      (fun t _ ↦ (Real.hasDerivAt_cos t).hasDerivWithinAt)
      (fun t _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one t)
      convex_univ (mem_univ y) (mem_univ x)
    simpa [Real.norm_eq_abs] using h
  rw [hsub, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  exact mul_le_mul_of_nonneg_left hcos_lip (by norm_num)

private lemma hasDerivAt_demoObjACIAG (x : ℝ) :
    HasDerivAt (finiteSumObj (fun _ : Fin 2 ↦ demoCompACIAG))
      (4 * x - (1 / 2) * Real.sin x) x := by
  have heq : finiteSumObj (fun _ : Fin 2 ↦ demoCompACIAG) = fun t : ℝ ↦ 2 * demoCompACIAG t := by
    ext t
    simp only [finiteSumObj_apply, Fin.sum_univ_two]
    ring
  rw [heq]
  convert (hasDerivAt_demoCompACIAG x).const_mul (2 : ℝ) using 1
  ring

private lemma gradient_demoObjACIAG (x : ℝ) :
    gradient (finiteSumObj (fun _ : Fin 2 ↦ demoCompACIAG)) x = 4 * x - (1 / 2) * Real.sin x := by
  have hd := hasDerivAt_demoObjACIAG x
  exact (hasGradientAt_iff_hasFDerivAt.2 (hd.hasFDerivAt.congr_fderiv (by ext; simp))).gradient

private lemma hasDerivAt_gradient_demoObjACIAG (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 4 * t - (1 / 2) * Real.sin t) (4 - (1 / 2) * Real.cos x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 x := by
    simpa using (hasDerivAt_id' x).const_mul (4 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.sin t) ((1 / 2 : ℝ) * Real.cos x) x :=
    (Real.hasDerivAt_sin x).const_mul (1 / 2 : ℝ)
  exact h1.fun_sub h2

private lemma strongConvexOn_demoObjACIAG :
    StrongConvexOn univ (7 / 2 : ℝ) (finiteSumObj (fun _ : Fin 2 ↦ demoCompACIAG)) := by
  rw [strongConvexOn_iff_convex]
  have hφ : ∀ x : ℝ, HasDerivAt
      (fun t : ℝ ↦ finiteSumObj (fun _ : Fin 2 ↦ demoCompACIAG) t - (7 / 2 : ℝ) / 2 * ‖t‖ ^ 2)
      ((1 / 2 : ℝ) * x - (1 / 2 : ℝ) * Real.sin x) x := fun x ↦ by
    have hq : HasDerivAt (fun t : ℝ ↦ (7 / 2 : ℝ) / 2 * ‖t‖ ^ 2) ((7 / 2 : ℝ) * x) x := by
      have hsq : (fun t : ℝ ↦ (7 / 2 : ℝ) / 2 * ‖t‖ ^ 2) =
          fun t : ℝ ↦ (7 / 4 : ℝ) * (t * t) := by
        ext t; rw [Real.norm_eq_abs, sq_abs]; ring
      rw [hsq]
      convert ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).const_mul (7 / 4 : ℝ) using 1
      ring
    convert (hasDerivAt_demoObjACIAG x).sub hq using 1
    ring
  have hderiv : deriv
      (fun t : ℝ ↦ finiteSumObj (fun _ : Fin 2 ↦ demoCompACIAG) t - (7 / 2 : ℝ) / 2 * ‖t‖ ^ 2) =
      fun t : ℝ ↦ (1 / 2 : ℝ) * t - (1 / 2 : ℝ) * Real.sin t := funext fun x ↦ (hφ x).deriv
  have hφ2 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t - (1 / 2 : ℝ) * Real.sin t)
      ((1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t) (1 / 2 : ℝ) x := by
      simpa using (hasDerivAt_id' x).const_mul (1 / 2 : ℝ)
    exact h1.fun_sub ((Real.hasDerivAt_sin x).const_mul (1 / 2 : ℝ))
  refine convexOn_of_deriv2_nonneg' convex_univ
    (fun x _ ↦ (hφ x).differentiableAt.differentiableWithinAt)
    (by rw [hderiv]; exact fun x _ ↦ (hφ2 x).differentiableAt.differentiableWithinAt)
    (fun x _ ↦ ?_)
  change 0 ≤ deriv (deriv _) x
  rw [hderiv, (hφ2 x).deriv]
  linarith [Real.cos_le_one x]

private lemma hasLipschitzGrad_demoObjACIAG :
    TauCeti.HasLipschitzGrad (9 / 2 : ℝ)
      (finiteSumObj (fun _ : Fin 2 ↦ demoCompACIAG))
      (gradient (finiteSumObj (fun _ : Fin 2 ↦ demoCompACIAG))) := by
  rw [TauCeti.hasLipschitzGrad_gradient_iff]
  refine ⟨by norm_num, fun x ↦ (hasDerivAt_demoObjACIAG x).differentiableAt, fun x y ↦ ?_⟩
  rw [gradient_demoObjACIAG, gradient_demoObjACIAG]
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ ↦ 4 * t - (1 / 2) * Real.sin t)
    (f' := fun t : ℝ ↦ 4 - (1 / 2) * Real.cos t) (s := univ) (C := 9 / 2)
    (fun t _ ↦ (hasDerivAt_gradient_demoObjACIAG t).hasDerivWithinAt)
    (fun t _ ↦ ?_) convex_univ (mem_univ y) (mem_univ x)
  rw [Real.norm_eq_abs, abs_le]
  have hlo : -1 ≤ Real.cos t := Real.neg_one_le_cos t
  have hhi : Real.cos t ≤ 1 := Real.cos_le_one t
  constructor <;> linarith

private lemma optMinimizer_demoObjACIAG :
    optMinimizer (finiteSumObj (fun _ : Fin 2 ↦ demoCompACIAG)) = 0 := by
  have hmin : IsMinOn (finiteSumObj (fun _ : Fin 2 ↦ demoCompACIAG)) univ (0 : ℝ) := by
    intro x _
    change finiteSumObj (fun _ : Fin 2 ↦ demoCompACIAG) 0 ≤
      finiteSumObj (fun _ : Fin 2 ↦ demoCompACIAG) x
    have hlow :=
      strongConvexOn_demoObjACIAG.add_inner_add_half_le_of_hasFDerivAt
        (hasLipschitzGrad_demoObjACIAG.hasFDerivAt (0 : ℝ)) x
    have hg0 : gradient (finiteSumObj (fun _ : Fin 2 ↦ demoCompACIAG)) 0 = 0 := by
      simp [gradient_demoObjACIAG]
    rw [hg0, inner_zero_left, add_zero] at hlow
    have hnn : 0 ≤ (7 / 2 : ℝ) / 2 * ‖x - (0 : ℝ)‖ ^ 2 := by positivity
    linarith
  exact optMinimizer_eq_of_isMinOn (by norm_num) strongConvexOn_demoObjACIAG hmin

/-- Joint non-vacuity witness for `aciag_convergence` on a genuinely non-quadratic two-component
strongly convex finite-sum objective over `ℝ` with cyclic bounded delay (`m = 2`, `K = 2`) and
strictly positive initial optimality gap and Hessian-Lipschitz constant. -/
theorem aciag_convergence_nonvacuous_example :
    ∃ (m K : ℕ) (f : Fin m → ℝ → ℝ) (τ : ℕ → Fin m → ℕ) (L_Hi : Fin m → ℝ)
      (μ L c γ α θ₀ : ℝ),
      0 < K ∧
      IsBoundedDelay K τ ∧
      0 < μ ∧
      μ ≤ L ∧
      StrongConvexOn univ μ (finiteSumObj f) ∧
      TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)) ∧
      (∀ i : Fin m, TauCeti.HasLipschitzHessian (L_Hi i) (f i)) ∧
      (∃ i : Fin m, ∃ x y : ℝ,
        TauCeti.hessianOperator (f i) x ≠ TauCeti.hessianOperator (f i) y) ∧
      0 < ∑ i : Fin m, L_Hi i ∧
      0 < aciagFuncGap f τ γ α θ₀ (optMinimizer (finiteSumObj f)) 0 ∧
      0 < c ∧
      γ = c / L ∧
      α = (1 - Real.sqrt (μ * γ)) / (1 + Real.sqrt (μ * γ)) ∧
      c < min (aciagStepBound1 K μ L (∑ i : Fin m, L_Hi i)
            (aciagFuncGap f τ γ α θ₀ (optMinimizer (finiteSumObj f)) 0))
        (min (aciagStepBound2 K μ L (∑ i : Fin m, L_Hi i)
            (aciagFuncGap f τ γ α θ₀ (optMinimizer (finiteSumObj f)) 0))
          (min (aciagStepBound3 K μ L (∑ i : Fin m, L_Hi i)
            (aciagFuncGap f τ γ α θ₀ (optMinimizer (finiteSumObj f)) 0)) (1 / 2))) := by
  let f : Fin 2 → ℝ → ℝ := fun _ ↦ demoCompACIAG
  let τ : ℕ → Fin 2 → ℕ := delayIndex (cyclicSel (by norm_num : 0 < 2))
  let L_Hi : Fin 2 → ℝ := fun _ ↦ (1 / 4 : ℝ)
  let μ : ℝ := 7 / 2
  let L : ℝ := 9 / 2
  let θ₀ : ℝ := 1
  have hsum_LH : ∑ i : Fin 2, L_Hi i = 1 / 2 := by
    simp only [L_Hi, Fin.sum_univ_two]
    norm_num
  set h₀ : ℝ := finiteSumObj f θ₀ - finiteSumObj f (optMinimizer (finiteSumObj f))
  have hh₀_pos : 0 < h₀ := by
    have hquad :=
      half_mul_norm_sub_optMinimizer_sq_le (by norm_num : (0 : ℝ) < μ) (by norm_num : (0 : ℝ) < L)
        strongConvexOn_demoObjACIAG hasLipschitzGrad_demoObjACIAG θ₀
    have hnorm : ‖θ₀ - optMinimizer (finiteSumObj f)‖ = 1 := by
      rw [optMinimizer_demoObjACIAG]
      norm_num [θ₀]
    rw [hnorm] at hquad
    dsimp only [h₀, μ] at hquad ⊢
    linarith
  let cStar : ℝ :=
    min (aciagStepBound1 2 μ L (1 / 2) h₀)
      (min (aciagStepBound2 2 μ L (1 / 2) h₀)
        (min (aciagStepBound3 2 μ L (1 / 2) h₀) (1 / 2)))
  have hcStar_pos : 0 < cStar :=
    lt_min (aciagStepBound1_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) hh₀_pos)
      (lt_min (aciagStepBound2_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) hh₀_pos)
        (lt_min (aciagStepBound3_pos (by norm_num) (by norm_num) (by norm_num) hh₀_pos.le)
          (by norm_num)))
  let c : ℝ := cStar / 2
  let γ : ℝ := c / L
  let α : ℝ := (1 - Real.sqrt (μ * γ)) / (1 + Real.sqrt (μ * γ))
  have hgap0_eq : aciagFuncGap f τ γ α θ₀ (optMinimizer (finiteSumObj f)) 0 = h₀ :=
    aciagFuncGap_zero f τ γ α θ₀ _
  have hnonquad :
      ∃ i : Fin 2, ∃ x y : ℝ,
        TauCeti.hessianOperator (f i) x ≠ TauCeti.hessianOperator (f i) y := by
    refine ⟨0, 0, Real.pi, fun heq ↦ ?_⟩
    have happ := congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T 1) heq
    simp only [f, hessianOperator_demoCompACIAG, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, mul_one, Real.cos_zero, Real.cos_pi] at happ
    norm_num at happ
  refine ⟨2, 2, f, τ, L_Hi, μ, L, c, γ, α, θ₀, by norm_num,
    isBoundedDelay_self_cyclicSel (by norm_num : 0 < 2), by norm_num, by norm_num,
    strongConvexOn_demoObjACIAG, hasLipschitzGrad_demoObjACIAG,
    fun _ ↦ hasLipschitzHessian_demoCompACIAG, hnonquad, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · rw [hsum_LH]
    norm_num
  · rw [hgap0_eq]
    exact hh₀_pos
  · dsimp only [c]
    linarith
  · rw [hsum_LH, hgap0_eq]
    dsimp only [c, cStar]
    linarith

end NonVacuity

end Papers.arxiv_1806_00125

end
