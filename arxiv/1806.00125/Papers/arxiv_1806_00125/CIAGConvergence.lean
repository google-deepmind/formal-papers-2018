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
import Papers.arxiv_1806_00125.ErrorBounds
import Papers.arxiv_1806_00125.Perturbation

/-!
# Global Two-Phase Linear Convergence of CIAG

Global two-phase linear convergence analysis for Curvature-Aided Incremental Aggregated Gradient
(`CIAG`) optimization on arbitrary real Hilbert spaces `H`. Combining the one-step perturbed
gradient contraction with the delayed quadratic gradient tracking error bounds yields a four-term
delayed superlinear recurrence for the squared-distance optimality gap `V k = ‖θ^k - θ^⋆‖ ^ 2`.
Applying the delayed superlinear recurrence theorem establishes both a global block-geometric
decay bound and an asymptotic linear rate matching full gradient descent
(`1 - 2 * γ * μ * L / (μ + L)`), all proved under standard Lean axioms.

All iteration indices are 0-based (`k : ℕ` corresponds to `k + 1` in the 1-based indexing of the
source paper, so index `0` corresponds to initial step `1`).

## Main declarations

* Combined delayed superlinear recurrence: `ciagIterGap_succ_le_windowMax`.
* Division-free convergence theorem from step-size inequalities:
  `ciag_convergence_of_step_ineq`.
* Explicit step-size thresholds and convergence theorem:
  `ciagStepBound1`, `ciagStepBound1_def`, `ciagStepBound1_pos`,
  `ciagStepBound2`, `ciagStepBound2_def`, `ciagStepBound2_pos`,
  `ciag_convergence`.
* Quadratic-component specialization (`∀ i, L_Hi i = 0`):
  `ciag_convergence_quadratic`.
* Non-vacuity witness on a non-quadratic strongly convex finite-sum objective:
  `ciag_convergence_nonvacuous_example`.

## Source correspondence

Read against `ciag_journal_Final.tex` (`arXiv:1806.00125v2`), using 0-based iteration indices
`k : ℕ` for the paper's 1-based `k + 1`:

* Appendix B, Eq. (63): `ciagIterGap_succ_le_windowMax`.
* Appendix B step-size inequalities (Eqs. (64)–(65), lines 1644–1661):
  `ciag_convergence_of_step_ineq`.
* Theorem 1, Eqs. (28)–(30):
  `ciagStepBound1`, `ciagStepBound2`, `ciag_convergence`.
* Section 4 quadratic-component remark (`L_H = 0`):
  `ciag_convergence_quadratic`.
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_1806_00125

/-! ### 1. Private window, real-power, and contraction-rate helpers -/

private lemma windowMax_subset {R : ℕ → ℝ} {lo₁ hi₁ lo₂ hi₂ : ℕ}
    (h₁ : lo₁ ≤ hi₁) (h₂ : lo₂ ≤ hi₂) (hlo : lo₂ ≤ lo₁) (hhi : hi₁ ≤ hi₂) :
    windowMax R lo₁ hi₁ h₁ ≤ windowMax R lo₂ hi₂ h₂ := by
  rw [windowMax_le_iff h₁]
  intro q hq₁ hq₂
  exact le_windowMax h₂ ⟨hlo.trans hq₁, hq₂.trans hhi⟩

private lemma sqrt_mul_windowMax_le {R : ℕ → ℝ} {lo hi : ℕ} (h : lo ≤ hi)
    (hR : ∀ q, 0 ≤ R q) :
    Real.sqrt (R hi) * windowMax R lo hi h ≤ windowMax (fun q ↦ R q ^ (3 / 2 : ℝ)) lo hi h := by
  set W := windowMax R lo hi h
  have hW : 0 ≤ W := windowMax_nonneg h (hR hi)
  have hle : R hi ≤ W := le_windowMax h ⟨h, le_rfl⟩
  have hsqrt : Real.sqrt (R hi) ≤ W ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hle
  calc
    Real.sqrt (R hi) * W ≤ W ^ (1 / 2 : ℝ) * W := mul_le_mul_of_nonneg_right hsqrt hW
    _ = W ^ (1 / 2 : ℝ) * W ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = W ^ ((1 / 2 : ℝ) + 1) :=
      (Real.rpow_add_of_nonneg hW (by norm_num) (by norm_num)).symm
    _ = W ^ (3 / 2 : ℝ) := by norm_num
    _ = windowMax (fun q ↦ R q ^ (3 / 2 : ℝ)) lo hi h :=
      rpow_windowMax_eq h (fun q _ _ ↦ hR q) (by norm_num)

private lemma sqrt_mul_windowMax_sq_le {R : ℕ → ℝ} {lo hi : ℕ} (h : lo ≤ hi)
    (hR : ∀ q, 0 ≤ R q) :
    Real.sqrt (R hi) * windowMax (fun q ↦ R q ^ 2) lo hi h ≤
      windowMax (fun q ↦ R q ^ (5 / 2 : ℝ)) lo hi h := by
  set W := windowMax R lo hi h
  have hW : 0 ≤ W := windowMax_nonneg h (hR hi)
  have hle : R hi ≤ W := le_windowMax h ⟨h, le_rfl⟩
  have hsqrt : Real.sqrt (R hi) ≤ W ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt hle
  have hsq : windowMax (fun q ↦ R q ^ 2) lo hi h = W ^ (2 : ℝ) := by
    rw [rpow_windowMax_eq h (fun q _ _ ↦ hR q) (by norm_num)]
    exact windowMax_congr h h rfl rfl fun q _ _ ↦ (Real.rpow_two (R q)).symm
  calc
    Real.sqrt (R hi) * windowMax (fun q ↦ R q ^ 2) lo hi h
      = Real.sqrt (R hi) * W ^ (2 : ℝ) := by rw [hsq]
    _ ≤ W ^ (1 / 2 : ℝ) * W ^ (2 : ℝ) :=
      mul_le_mul_of_nonneg_right hsqrt (Real.rpow_nonneg hW _)
    _ = W ^ ((1 / 2 : ℝ) + 2) :=
      (Real.rpow_add_of_nonneg hW (by norm_num) (by norm_num)).symm
    _ = W ^ (5 / 2 : ℝ) := by norm_num
    _ = windowMax (fun q ↦ R q ^ (5 / 2 : ℝ)) lo hi h :=
      rpow_windowMax_eq h (fun q _ _ ↦ hR q) (by norm_num)

private lemma ciag_step_rate_bounds {μ L c γ : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hc0 : 0 < c) (hc2 : c ≤ 2) (hγ : γ = c / (μ + L)) :
    0 < γ ∧ γ ≤ 2 / (μ + L) ∧
      0 ≤ 1 - 2 * γ * (μ * L / (μ + L)) ∧ 1 - 2 * γ * (μ * L / (μ + L)) < 1 := by
  have hsum : 0 < μ + L := add_pos hμ hL
  have hγ_pos : 0 < γ := by
    rw [hγ]
    exact div_pos hc0 hsum
  have hγ_le : γ ≤ 2 / (μ + L) := by
    rw [hγ]
    exact div_le_div_of_nonneg_right hc2 hsum.le
  have hp_nonneg : 0 ≤ 1 - 2 * γ * (μ * L / (μ + L)) := by
    have hprod_le : 4 * (μ * L) ≤ (μ + L) ^ 2 := by nlinarith [sq_nonneg (μ - L)]
    have hstep_le : 2 * γ * (μ * L / (μ + L)) ≤ 1 := by
      have h1 : 2 * γ * (μ * L / (μ + L)) ≤ 2 * (2 / (μ + L)) * (μ * L / (μ + L)) := by
        have hfac : 0 ≤ μ * L / (μ + L) := by positivity
        nlinarith
      have h2 : 2 * (2 / (μ + L)) * (μ * L / (μ + L)) = 4 * (μ * L) / (μ + L) ^ 2 := by
        field_simp [hsum.ne']
        ring
      have h3 : 4 * (μ * L) / (μ + L) ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hsum)).2 hprod_le
      linarith
    linarith
  have hp_lt_one : 1 - 2 * γ * (μ * L / (μ + L)) < 1 := by
    have hpos : 0 < 2 * γ * (μ * L / (μ + L)) := by positivity
    linarith
  exact ⟨hγ_pos, hγ_le, hp_nonneg, hp_lt_one⟩

/-! ### 2. Combined delayed superlinear recurrence for CIAG -/

section CIAGConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Combined one-step delayed superlinear recurrence inequality for the `CIAG` squared-distance
optimality gap `ciagIterGap` under bounded staleness, `μ`-strong convexity, `L`-smoothness,
`L_Hi i`-Lipschitz component Hessians, and step size `0 ≤ γ ≤ 2 / (μ + L)`. -/
theorem ciagIterGap_succ_le_windowMax {m K : ℕ} {μ L γ : ℝ} {L_Hi : Fin m → ℝ}
    {f : Fin m → H → ℝ} {τ : ℕ → Fin m → ℕ}
    (hτ : IsBoundedDelay K τ) (hμ : 0 < μ) (hL : 0 < L)
    (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (hH : ∀ i : Fin m, TauCeti.HasLipschitzHessian (L_Hi i) (f i))
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ 2 / (μ + L)) (θ₀ : H) (k : ℕ) :
    let L_H := ∑ i : Fin m, L_Hi i
    let θStar := optMinimizer (finiteSumObj f)
    let V := ciagIterGap f τ γ θ₀ θStar
    V (k + 1) ≤
      (1 - 2 * γ * (μ * L / (μ + L))) * V k +
        2 * γ ^ 3 * (K : ℝ) ^ 2 * L_H *
          (L ^ 2 * windowMax (fun q ↦ V q ^ (3 / 2 : ℝ)) (k - K) k +
            4 * L_H ^ 2 * windowMax (fun q ↦ V q ^ (5 / 2 : ℝ)) (k - 2 * K) k) +
        2 * γ ^ 6 * (K : ℝ) ^ 4 * L_H ^ 2 *
          (L ^ 4 * windowMax (fun q ↦ V q ^ (2 : ℝ)) (k - K) k +
            16 * L_H ^ 4 * windowMax (fun q ↦ V q ^ (4 : ℝ)) (k - 2 * K) k) := by
  intro L_H θStar V
  have hLH0 : 0 ≤ L_H := Finset.sum_nonneg fun i _ ↦ (hH i).nonneg
  have hV0 : ∀ q, 0 ≤ V q := ciagIterGap_nonneg f τ γ θ₀ θStar
  have hstep :
      V (k + 1) ≤
        (1 - 2 * γ * (μ * L / (μ + L))) * V k +
          γ ^ 2 * ‖ciagGradError f τ γ θ₀ k‖ ^ 2 +
          2 * γ * Real.sqrt (V k) * ‖ciagGradError f τ γ θ₀ k‖ :=
    ciagIterGap_succ_le hμ hL hconv hsmooth hγ0 hγ τ θ₀ k
  have herr1 :
      ‖ciagGradError f τ γ θ₀ k‖ ≤
        γ ^ 2 * (K : ℝ) ^ 2 * L_H *
          (L ^ 2 * windowMax V (k - K) k +
            4 * L_H ^ 2 * windowMax (fun q ↦ V q ^ 2) (k - 2 * K) k) :=
    norm_ciagGradError_le_iterGap_widened hτ hμ hL hconv hsmooth hH γ θ₀ k
  have herr2 :
      ‖ciagGradError f τ γ θ₀ k‖ ^ 2 ≤
        2 * γ ^ 4 * (K : ℝ) ^ 4 * L_H ^ 2 *
          (L ^ 4 * windowMax (fun q ↦ V q ^ 2) (k - K) k +
            16 * L_H ^ 4 * windowMax (fun q ↦ V q ^ 4) (k - 2 * K) k) :=
    norm_ciagGradError_sq_le_iterGap_widened hτ hμ hL hconv hsmooth hH γ θ₀ k
  have hlin_term :
      2 * γ * Real.sqrt (V k) * ‖ciagGradError f τ γ θ₀ k‖ ≤
        2 * γ ^ 3 * (K : ℝ) ^ 2 * L_H *
          (L ^ 2 * windowMax (fun q ↦ V q ^ (3 / 2 : ℝ)) (k - K) k +
            4 * L_H ^ 2 * windowMax (fun q ↦ V q ^ (5 / 2 : ℝ)) (k - 2 * K) k) := by
    have hmul :
        2 * γ * Real.sqrt (V k) * ‖ciagGradError f τ γ θ₀ k‖ ≤
          2 * γ * Real.sqrt (V k) *
            (γ ^ 2 * (K : ℝ) ^ 2 * L_H *
              (L ^ 2 * windowMax V (k - K) k +
                4 * L_H ^ 2 * windowMax (fun q ↦ V q ^ 2) (k - 2 * K) k)) :=
      mul_le_mul_of_nonneg_left herr1 (by positivity)
    have hrew :
        2 * γ * Real.sqrt (V k) *
            (γ ^ 2 * (K : ℝ) ^ 2 * L_H *
              (L ^ 2 * windowMax V (k - K) k +
                4 * L_H ^ 2 * windowMax (fun q ↦ V q ^ 2) (k - 2 * K) k)) =
          2 * γ ^ 3 * (K : ℝ) ^ 2 * L_H *
            (L ^ 2 * (Real.sqrt (V k) * windowMax V (k - K) k) +
              4 * L_H ^ 2 * (Real.sqrt (V k) * windowMax (fun q ↦ V q ^ 2) (k - 2 * K) k)) := by
      ring
    have h1 := sqrt_mul_windowMax_le (Nat.sub_le k K) hV0
    have h2 := sqrt_mul_windowMax_sq_le (Nat.sub_le k (2 * K)) hV0
    have hinner :
        L ^ 2 * (Real.sqrt (V k) * windowMax V (k - K) k) +
            4 * L_H ^ 2 * (Real.sqrt (V k) * windowMax (fun q ↦ V q ^ 2) (k - 2 * K) k) ≤
          L ^ 2 * windowMax (fun q ↦ V q ^ (3 / 2 : ℝ)) (k - K) k +
            4 * L_H ^ 2 * windowMax (fun q ↦ V q ^ (5 / 2 : ℝ)) (k - 2 * K) k :=
      add_le_add (mul_le_mul_of_nonneg_left h1 (sq_nonneg L))
        (mul_le_mul_of_nonneg_left h2 (by positivity))
    calc
      2 * γ * Real.sqrt (V k) * ‖ciagGradError f τ γ θ₀ k‖
        ≤ 2 * γ ^ 3 * (K : ℝ) ^ 2 * L_H *
            (L ^ 2 * (Real.sqrt (V k) * windowMax V (k - K) k) +
              4 * L_H ^ 2 * (Real.sqrt (V k) * windowMax (fun q ↦ V q ^ 2) (k - 2 * K) k)) := by
          linarith [hmul, hrew]
      _ ≤ 2 * γ ^ 3 * (K : ℝ) ^ 2 * L_H *
            (L ^ 2 * windowMax (fun q ↦ V q ^ (3 / 2 : ℝ)) (k - K) k +
              4 * L_H ^ 2 * windowMax (fun q ↦ V q ^ (5 / 2 : ℝ)) (k - 2 * K) k) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
  have hsq_term :
      γ ^ 2 * ‖ciagGradError f τ γ θ₀ k‖ ^ 2 ≤
        2 * γ ^ 6 * (K : ℝ) ^ 4 * L_H ^ 2 *
          (L ^ 4 * windowMax (fun q ↦ V q ^ (2 : ℝ)) (k - K) k +
            16 * L_H ^ 4 * windowMax (fun q ↦ V q ^ (4 : ℝ)) (k - 2 * K) k) := by
    have hmul :
        γ ^ 2 * ‖ciagGradError f τ γ θ₀ k‖ ^ 2 ≤
          γ ^ 2 *
            (2 * γ ^ 4 * (K : ℝ) ^ 4 * L_H ^ 2 *
              (L ^ 4 * windowMax (fun q ↦ V q ^ 2) (k - K) k +
                16 * L_H ^ 4 * windowMax (fun q ↦ V q ^ 4) (k - 2 * K) k)) :=
      mul_le_mul_of_nonneg_left herr2 (sq_nonneg γ)
    have hw2 :
        windowMax (fun q ↦ V q ^ 2) (k - K) k =
          windowMax (fun q ↦ V q ^ (2 : ℝ)) (k - K) k :=
      windowMax_congr (Nat.sub_le k K) (Nat.sub_le k K) rfl rfl fun q _ _ ↦
        (Real.rpow_two (V q)).symm
    have hw4 :
        windowMax (fun q ↦ V q ^ 4) (k - 2 * K) k =
          windowMax (fun q ↦ V q ^ (4 : ℝ)) (k - 2 * K) k :=
      windowMax_congr (Nat.sub_le k (2 * K)) (Nat.sub_le k (2 * K)) rfl rfl fun q _ _ ↦ by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hw2, hw4] at hmul
    linarith [hmul]
  linarith

/-! ### 3. Division-free convergence theorem from step-size inequalities -/

/-- Two-phase linear convergence of `CIAG` under the division-free step-size inequalities,
yielding both a global block-geometric decay rate `δ ∈ [p, 1)` over blocks of length `2 * K + 1`
and a strictly positive majorant sequence whose consecutive ratios converge to
`p = 1 - 2 * γ * (μ * L / (μ + L))`. -/
theorem ciag_convergence_of_step_ineq {m K : ℕ} {μ L c γ : ℝ} {L_Hi : Fin m → ℝ}
    {f : Fin m → H → ℝ} {τ : ℕ → Fin m → ℕ} {θ₀ : H}
    (hτ : IsBoundedDelay K τ) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (hH : ∀ i : Fin m, TauCeti.HasLipschitzHessian (L_Hi i) (f i))
    (hc0 : 0 < c) (hc2 : c ≤ 2) (hγ : γ = c / (μ + L))
    (hstep1 :
      let L_H := ∑ i : Fin m, L_Hi i
      let V₀ := ciagIterGap f τ γ θ₀ (optMinimizer (finiteSumObj f)) 0
      γ ^ 2 * (2 * (K : ℝ) ^ 2 * L_H *
        (L ^ 2 * V₀ ^ (1 / 2 : ℝ) + 4 * L_H ^ 2 * V₀ ^ (3 / 2 : ℝ))) < μ * L / (μ + L))
    (hstep2 :
      let L_H := ∑ i : Fin m, L_Hi i
      let V₀ := ciagIterGap f τ γ θ₀ (optMinimizer (finiteSumObj f)) 0
      γ ^ 5 * (2 * (K : ℝ) ^ 4 * L_H ^ 2 *
        (L ^ 4 * V₀ + 16 * L_H ^ 4 * V₀ ^ 3)) < μ * L / (μ + L)) :
    let p := 1 - 2 * γ * (μ * L / (μ + L))
    let V := ciagIterGap f τ γ θ₀ (optMinimizer (finiteSumObj f))
    ∃ δ, p ≤ δ ∧ δ < 1 ∧
      (∀ n : ℕ, V n ≤ δ ^ natCeilDiv n (2 * K + 1) * V 0) ∧
      ∃ Vbar : ℕ → ℝ,
        Vbar 0 = V 0 ∧ (∀ n : ℕ, V n ≤ Vbar n) ∧ (∀ n ≥ 1, 0 < Vbar n) ∧
          Filter.Tendsto (fun n ↦ Vbar (n + 1) / Vbar n) Filter.atTop (nhds p) := by
  intro p V
  set L_H := ∑ i : Fin m, L_Hi i
  have hL : 0 < L := hμ.trans_le hμL
  have hLH0 : 0 ≤ L_H := Finset.sum_nonneg fun i _ ↦ (hH i).nonneg
  have hV0 : ∀ n, 0 ≤ V n := ciagIterGap_nonneg f τ γ θ₀ (optMinimizer (finiteSumObj f))
  obtain ⟨hγ_pos, hγ_le, hp0, hp_lt1⟩ := ciag_step_rate_bounds hμ hL hc0 hc2 hγ
  let M : ℕ := 2 * K + 1
  have hM : 0 < M := Nat.succ_pos (2 * K)
  let η : Fin 4 → ℝ := fun j ↦
    match j with
    | 0 => 3 / 2
    | 1 => 5 / 2
    | 2 => 2
    | 3 => 4
  let q : Fin 4 → ℝ := fun j ↦
    match j with
    | 0 => 2 * γ ^ 3 * (K : ℝ) ^ 2 * L ^ 2 * L_H
    | 1 => 8 * γ ^ 3 * (K : ℝ) ^ 2 * L_H ^ 3
    | 2 => 2 * γ ^ 6 * (K : ℝ) ^ 4 * L_H ^ 2 * L ^ 4
    | 3 => 32 * γ ^ 6 * (K : ℝ) ^ 4 * L_H ^ 6
  have hq : ∀ j : Fin 4, 0 ≤ q j := fun j ↦ by
    fin_cases j <;> dsimp only [q] <;> positivity
  have hη : ∀ j : Fin 4, 1 < η j := fun j ↦ by
    fin_cases j <;> dsimp only [η] <;> norm_num
  have hrec : ∀ n : ℕ,
      V (n + 1) ≤
        p * V n + ∑ j : Fin 4, q j * windowMax (fun k' ↦ V k' ^ η j) (n + 1 - M) n := by
    intro n
    have hbase :=
      ciagIterGap_succ_le_windowMax hτ hμ hL hconv hsmooth hH hγ_pos.le hγ_le θ₀ n
    have hlo_eq : n + 1 - M = n - 2 * K := by
      dsimp only [M]
      omega
    have hw32 :
        windowMax (fun k' ↦ V k' ^ (3 / 2 : ℝ)) (n - K) n ≤
          windowMax (fun k' ↦ V k' ^ (3 / 2 : ℝ)) (n + 1 - M) n :=
      windowMax_subset (Nat.sub_le n K) (by omega) (by omega) le_rfl
    have hw52 :
        windowMax (fun k' ↦ V k' ^ (5 / 2 : ℝ)) (n - 2 * K) n =
          windowMax (fun k' ↦ V k' ^ (5 / 2 : ℝ)) (n + 1 - M) n :=
      windowMax_congr (Nat.sub_le n (2 * K)) (by omega) hlo_eq.symm rfl fun _ _ _ ↦ rfl
    have hw2 :
        windowMax (fun k' ↦ V k' ^ (2 : ℝ)) (n - K) n ≤
          windowMax (fun k' ↦ V k' ^ (2 : ℝ)) (n + 1 - M) n :=
      windowMax_subset (Nat.sub_le n K) (by omega) (by omega) le_rfl
    have hw4 :
        windowMax (fun k' ↦ V k' ^ (4 : ℝ)) (n - 2 * K) n =
          windowMax (fun k' ↦ V k' ^ (4 : ℝ)) (n + 1 - M) n :=
      windowMax_congr (Nat.sub_le n (2 * K)) (by omega) hlo_eq.symm rfl fun _ _ _ ↦ rfl
    have hsum_eq :
        ∑ j : Fin 4, q j * windowMax (fun k' ↦ V k' ^ η j) (n + 1 - M) n =
          2 * γ ^ 3 * (K : ℝ) ^ 2 * L_H *
              (L ^ 2 * windowMax (fun k' ↦ V k' ^ (3 / 2 : ℝ)) (n + 1 - M) n +
                4 * L_H ^ 2 * windowMax (fun k' ↦ V k' ^ (5 / 2 : ℝ)) (n + 1 - M) n) +
            2 * γ ^ 6 * (K : ℝ) ^ 4 * L_H ^ 2 *
              (L ^ 4 * windowMax (fun k' ↦ V k' ^ (2 : ℝ)) (n + 1 - M) n +
                16 * L_H ^ 4 * windowMax (fun k' ↦ V k' ^ (4 : ℝ)) (n + 1 - M) n) := by
      simp only [Fin.sum_univ_four, q, η]
      ring
    rw [hsum_eq]
    have hterm1 :
        2 * γ ^ 3 * (K : ℝ) ^ 2 * L_H *
            (L ^ 2 * windowMax (fun k' ↦ V k' ^ (3 / 2 : ℝ)) (n - K) n +
              4 * L_H ^ 2 * windowMax (fun k' ↦ V k' ^ (5 / 2 : ℝ)) (n - 2 * K) n) ≤
          2 * γ ^ 3 * (K : ℝ) ^ 2 * L_H *
            (L ^ 2 * windowMax (fun k' ↦ V k' ^ (3 / 2 : ℝ)) (n + 1 - M) n +
              4 * L_H ^ 2 * windowMax (fun k' ↦ V k' ^ (5 / 2 : ℝ)) (n + 1 - M) n) := by
      rw [hw52]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hw32 (sq_nonneg L)) le_rfl) (by positivity)
    have hterm2 :
        2 * γ ^ 6 * (K : ℝ) ^ 4 * L_H ^ 2 *
            (L ^ 4 * windowMax (fun k' ↦ V k' ^ (2 : ℝ)) (n - K) n +
              16 * L_H ^ 4 * windowMax (fun k' ↦ V k' ^ (4 : ℝ)) (n - 2 * K) n) ≤
          2 * γ ^ 6 * (K : ℝ) ^ 4 * L_H ^ 2 *
            (L ^ 4 * windowMax (fun k' ↦ V k' ^ (2 : ℝ)) (n + 1 - M) n +
              16 * L_H ^ 4 * windowMax (fun k' ↦ V k' ^ (4 : ℝ)) (n + 1 - M) n) := by
      rw [hw4]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hw2 (by positivity)) le_rfl) (by positivity)
    dsimp only [p, V, L_H] at hbase ⊢
    linarith
  set S := ∑ j : Fin 4, q j * V 0 ^ (η j - 1)
  have hS_nonneg : 0 ≤ S :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hq j) (Real.rpow_nonneg (hV0 0) _)
  have hS_eq :
      S =
        γ * (γ ^ 2 * (2 * (K : ℝ) ^ 2 * L_H *
          (L ^ 2 * V 0 ^ (1 / 2 : ℝ) + 4 * L_H ^ 2 * V 0 ^ (3 / 2 : ℝ)))) +
        γ * (γ ^ 5 * (2 * (K : ℝ) ^ 4 * L_H ^ 2 *
          (L ^ 4 * V 0 + 16 * L_H ^ 4 * V 0 ^ 3))) := by
    have hpow2 : V 0 ^ ((2 : ℝ) - 1) = V 0 := by
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    have hpow4 : V 0 ^ ((4 : ℝ) - 1) = V 0 ^ 3 := by
      rw [show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h32 : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
    have h52 : (5 / 2 : ℝ) - 1 = 3 / 2 := by norm_num
    simp only [S, Fin.sum_univ_four, q, η, h32, h52, hpow2, hpow4]
    ring
  have hS_lt : S < 2 * γ * (μ * L / (μ + L)) := by
    have h1 :
        γ * (γ ^ 2 * (2 * (K : ℝ) ^ 2 * L_H *
          (L ^ 2 * V 0 ^ (1 / 2 : ℝ) + 4 * L_H ^ 2 * V 0 ^ (3 / 2 : ℝ)))) <
          γ * (μ * L / (μ + L)) :=
      mul_lt_mul_of_pos_left hstep1 hγ_pos
    have h2 :
        γ * (γ ^ 5 * (2 * (K : ℝ) ^ 4 * L_H ^ 2 *
          (L ^ 4 * V 0 + 16 * L_H ^ 4 * V 0 ^ 3))) <
          γ * (μ * L / (μ + L)) :=
      mul_lt_mul_of_pos_left hstep2 hγ_pos
    linarith
  let δ : ℝ := p + S
  have hpδ : p ≤ δ := le_add_of_nonneg_right hS_nonneg
  have hδ1 : δ < 1 := by
    dsimp only [δ, p]
    linarith
  obtain ⟨hbound, hVbar⟩ :=
    ciag_nonlinear_recurrence hM hp0 hpδ hδ1 hq hη hV0 hrec (le_refl δ)
  exact ⟨δ, hpδ, hδ1, hbound, hVbar⟩

/-! ### 4. Step-size thresholds and main CIAG convergence theorem -/

/-- First explicit step-size threshold for `CIAG` convergence, controlling the linear-in-error
perturbation terms in the delayed recurrence. -/
def ciagStepBound1 (K : ℕ) (μ L L_H V₀ : ℝ) : ℝ :=
  (1 / (K : ℝ)) *
    Real.sqrt
      (μ * L * (μ + L) /
        (2 * L_H * (L ^ 2 * V₀ ^ (1 / 2 : ℝ) + 4 * L_H ^ 2 * V₀ ^ (3 / 2 : ℝ))))

/-- Defining formula for `ciagStepBound1`. -/
theorem ciagStepBound1_def (K : ℕ) (μ L L_H V₀ : ℝ) :
    ciagStepBound1 K μ L L_H V₀ =
      (1 / (K : ℝ)) *
        Real.sqrt
          (μ * L * (μ + L) /
            (2 * L_H * (L ^ 2 * V₀ ^ (1 / 2 : ℝ) + 4 * L_H ^ 2 * V₀ ^ (3 / 2 : ℝ)))) := by
  rfl

/-- Positivity of `ciagStepBound1` when `0 < K`, `0 < μ`, `0 < L`, `0 < L_H`, and `0 < V₀`. -/
theorem ciagStepBound1_pos {K : ℕ} {μ L L_H V₀ : ℝ} (hK : 0 < K) (hμ : 0 < μ) (hL : 0 < L)
    (hLH : 0 < L_H) (hV₀ : 0 < V₀) :
    0 < ciagStepBound1 K μ L L_H V₀ := by
  rw [ciagStepBound1_def]
  have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hV1 : 0 < V₀ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hV₀ _
  have hV3 : 0 < V₀ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hV₀ _
  have hD : 0 < 2 * L_H * (L ^ 2 * V₀ ^ (1 / 2 : ℝ) + 4 * L_H ^ 2 * V₀ ^ (3 / 2 : ℝ)) := by
    positivity
  have hrad :
      0 < μ * L * (μ + L) /
        (2 * L_H * (L ^ 2 * V₀ ^ (1 / 2 : ℝ) + 4 * L_H ^ 2 * V₀ ^ (3 / 2 : ℝ))) := by
    positivity
  exact mul_pos (one_div_pos.mpr hKR) (Real.sqrt_pos.mpr hrad)

/-- Second explicit step-size threshold for `CIAG` convergence, controlling the quadratic-in-error
perturbation terms in the delayed recurrence. -/
def ciagStepBound2 (K : ℕ) (μ L L_H V₀ : ℝ) : ℝ :=
  ((1 / (K : ℝ) ^ 4) *
    (μ * L * (μ + L) ^ 4 /
      (2 * L_H ^ 2 * (L ^ 4 * V₀ + 16 * L_H ^ 4 * V₀ ^ 3)))) ^ (1 / 5 : ℝ)

/-- Defining formula for `ciagStepBound2`. -/
theorem ciagStepBound2_def (K : ℕ) (μ L L_H V₀ : ℝ) :
    ciagStepBound2 K μ L L_H V₀ =
      ((1 / (K : ℝ) ^ 4) *
        (μ * L * (μ + L) ^ 4 /
          (2 * L_H ^ 2 * (L ^ 4 * V₀ + 16 * L_H ^ 4 * V₀ ^ 3)))) ^ (1 / 5 : ℝ) := by
  rfl

/-- Positivity of `ciagStepBound2` when `0 < K`, `0 < μ`, `0 < L`, `0 < L_H`, and `0 < V₀`. -/
theorem ciagStepBound2_pos {K : ℕ} {μ L L_H V₀ : ℝ} (hK : 0 < K) (hμ : 0 < μ) (hL : 0 < L)
    (hLH : 0 < L_H) (hV₀ : 0 < V₀) :
    0 < ciagStepBound2 K μ L L_H V₀ := by
  rw [ciagStepBound2_def]
  have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hbase :
      0 < (1 / (K : ℝ) ^ 4) *
        (μ * L * (μ + L) ^ 4 / (2 * L_H ^ 2 * (L ^ 4 * V₀ + 16 * L_H ^ 4 * V₀ ^ 3))) := by
    positivity
  exact Real.rpow_pos_of_pos hbase _

/-- Global two-phase linear convergence of `CIAG` under the explicit step-size condition
`c < min 2 (min (ciagStepBound1 ...) (ciagStepBound2 ...))` with `γ = c / (μ + L)`:
there exists `δ ∈ [1 - 2 * γ * (μ * L / (μ + L)), 1)` giving block-geometric decay over blocks of
length `2 * K + 1`, together with an upper-bound sequence `Vbar` matching the full-gradient linear
convergence rate `1 - 2 * γ * (μ * L / (μ + L))` asymptotically. -/
theorem ciag_convergence {m K : ℕ} {μ L c γ : ℝ} {L_Hi : Fin m → ℝ}
    {f : Fin m → H → ℝ} {τ : ℕ → Fin m → ℕ} {θ₀ : H}
    (hK : 0 < K) (hτ : IsBoundedDelay K τ) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (hH : ∀ i : Fin m, TauCeti.HasLipschitzHessian (L_Hi i) (f i))
    (hLH : 0 < ∑ i : Fin m, L_Hi i)
    (hV₀ : 0 < ciagIterGap f τ γ θ₀ (optMinimizer (finiteSumObj f)) 0)
    (hc0 : 0 < c) (hγ : γ = c / (μ + L))
    (hc :
      c < min 2
        (min (ciagStepBound1 K μ L (∑ i : Fin m, L_Hi i)
            (ciagIterGap f τ γ θ₀ (optMinimizer (finiteSumObj f)) 0))
          (ciagStepBound2 K μ L (∑ i : Fin m, L_Hi i)
            (ciagIterGap f τ γ θ₀ (optMinimizer (finiteSumObj f)) 0)))) :
    let p := 1 - 2 * γ * (μ * L / (μ + L))
    let V := ciagIterGap f τ γ θ₀ (optMinimizer (finiteSumObj f))
    ∃ δ, p ≤ δ ∧ δ < 1 ∧
      (∀ n : ℕ, V n ≤ δ ^ natCeilDiv n (2 * K + 1) * V 0) ∧
      ∃ Vbar : ℕ → ℝ,
        Vbar 0 = V 0 ∧ (∀ n : ℕ, V n ≤ Vbar n) ∧ (∀ n ≥ 1, 0 < Vbar n) ∧
          Filter.Tendsto (fun n ↦ Vbar (n + 1) / Vbar n) Filter.atTop (nhds p) := by
  set L_H := ∑ i : Fin m, L_Hi i
  set V₀ := ciagIterGap f τ γ θ₀ (optMinimizer (finiteSumObj f)) 0
  have hL : 0 < L := hμ.trans_le hμL
  have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hsum : 0 < μ + L := add_pos hμ hL
  have hc2 : c ≤ 2 := (lt_min_iff.1 hc).1.le
  have hc_min : c < min (ciagStepBound1 K μ L L_H V₀) (ciagStepBound2 K μ L L_H V₀) :=
    (lt_min_iff.1 hc).2
  have hc_b1 : c < ciagStepBound1 K μ L L_H V₀ := (lt_min_iff.1 hc_min).1
  have hc_b2 : c < ciagStepBound2 K μ L L_H V₀ := (lt_min_iff.1 hc_min).2
  have hstep1 :
      γ ^ 2 * (2 * (K : ℝ) ^ 2 * L_H *
        (L ^ 2 * V₀ ^ (1 / 2 : ℝ) + 4 * L_H ^ 2 * V₀ ^ (3 / 2 : ℝ))) < μ * L / (μ + L) := by
    set D₁ := 2 * L_H * (L ^ 2 * V₀ ^ (1 / 2 : ℝ) + 4 * L_H ^ 2 * V₀ ^ (3 / 2 : ℝ))
    have hV1 : 0 < V₀ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hV₀ _
    have hV3 : 0 < V₀ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hV₀ _
    have hD₁ : 0 < D₁ := by positivity
    rw [ciagStepBound1_def] at hc_b1
    have hcK : c * (K : ℝ) < Real.sqrt (μ * L * (μ + L) / D₁) := by
      have hmul := mul_lt_mul_of_pos_right hc_b1 hKR
      have hrhs :
          (1 / (K : ℝ)) * Real.sqrt (μ * L * (μ + L) / D₁) * (K : ℝ) =
            Real.sqrt (μ * L * (μ + L) / D₁) := by
        field_simp [hKR.ne']
      linarith
    have hsq : (c * (K : ℝ)) ^ 2 < μ * L * (μ + L) / D₁ := by
      have h1 : (c * (K : ℝ)) ^ 2 < Real.sqrt (μ * L * (μ + L) / D₁) ^ 2 :=
        pow_lt_pow_left₀ hcK (by positivity) (by norm_num)
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hprod : (c * (K : ℝ)) ^ 2 * D₁ < μ * L * (μ + L) := (lt_div_iff₀ hD₁).1 hsq
    have hdiv : (c * (K : ℝ)) ^ 2 * D₁ / (μ + L) ^ 2 < μ * L * (μ + L) / (μ + L) ^ 2 :=
      div_lt_div_of_pos_right hprod (sq_pos_of_pos hsum)
    have hlhs :
        (c * (K : ℝ)) ^ 2 * D₁ / (μ + L) ^ 2 = γ ^ 2 * ((K : ℝ) ^ 2 * D₁) := by
      rw [hγ]
      field_simp [hsum.ne']
    have hrhs : μ * L * (μ + L) / (μ + L) ^ 2 = μ * L / (μ + L) := by
      field_simp [hsum.ne']
    have hrew :
        γ ^ 2 * (2 * (K : ℝ) ^ 2 * L_H *
          (L ^ 2 * V₀ ^ (1 / 2 : ℝ) + 4 * L_H ^ 2 * V₀ ^ (3 / 2 : ℝ))) =
          γ ^ 2 * ((K : ℝ) ^ 2 * D₁) := by
      dsimp only [D₁]
      ring
    linarith
  have hstep2 :
      γ ^ 5 * (2 * (K : ℝ) ^ 4 * L_H ^ 2 *
        (L ^ 4 * V₀ + 16 * L_H ^ 4 * V₀ ^ 3)) < μ * L / (μ + L) := by
    set D₂ := 2 * L_H ^ 2 * (L ^ 4 * V₀ + 16 * L_H ^ 4 * V₀ ^ 3)
    have hD₂ : 0 < D₂ := by positivity
    set R₂ := (1 / (K : ℝ) ^ 4) * (μ * L * (μ + L) ^ 4 / D₂)
    have hR₂ : 0 < R₂ := by positivity
    rw [ciagStepBound2_def] at hc_b2
    have hpow5 : c ^ 5 < R₂ := by
      have h1 : c ^ 5 < (R₂ ^ (1 / 5 : ℝ)) ^ 5 :=
        pow_lt_pow_left₀ hc_b2 hc0.le (by norm_num)
      have h2 : (R₂ ^ (1 / 5 : ℝ)) ^ 5 = R₂ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hR₂.le]
        norm_num
      linarith
    have hK4D₂ : 0 < (K : ℝ) ^ 4 * D₂ := by positivity
    have hprod : c ^ 5 * ((K : ℝ) ^ 4 * D₂) < μ * L * (μ + L) ^ 4 := by
      have h1 := mul_lt_mul_of_pos_right hpow5 hK4D₂
      have hrhs : R₂ * ((K : ℝ) ^ 4 * D₂) = μ * L * (μ + L) ^ 4 := by
        dsimp only [R₂]
        field_simp [hKR.ne', hD₂.ne']
      linarith
    have hdiv :
        c ^ 5 * ((K : ℝ) ^ 4 * D₂) / (μ + L) ^ 5 < μ * L * (μ + L) ^ 4 / (μ + L) ^ 5 :=
      div_lt_div_of_pos_right hprod (pow_pos hsum 5)
    have hlhs :
        c ^ 5 * ((K : ℝ) ^ 4 * D₂) / (μ + L) ^ 5 = γ ^ 5 * ((K : ℝ) ^ 4 * D₂) := by
      rw [hγ]
      field_simp [hsum.ne']
    have hrhs : μ * L * (μ + L) ^ 4 / (μ + L) ^ 5 = μ * L / (μ + L) := by
      field_simp [hsum.ne']
    have hrew :
        γ ^ 5 * (2 * (K : ℝ) ^ 4 * L_H ^ 2 * (L ^ 4 * V₀ + 16 * L_H ^ 4 * V₀ ^ 3)) =
          γ ^ 5 * ((K : ℝ) ^ 4 * D₂) := by
      dsimp only [D₂]
      ring
    linarith
  exact ciag_convergence_of_step_ineq hτ hμ hμL hconv hsmooth hH hc0 hc2 hγ hstep1 hstep2

/-! ### 5. Quadratic-component specialization -/

/-- Exact full-gradient linear convergence of `CIAG` for quadratic component objectives
(`∀ i, L_Hi i = 0`), valid for every `0 < c ≤ 2` and every bounded delay `K : ℕ` without
initial-gap or delay restrictions. -/
theorem ciag_convergence_quadratic {m K : ℕ} {μ L c γ : ℝ} {L_Hi : Fin m → ℝ}
    {f : Fin m → H → ℝ} {τ : ℕ → Fin m → ℕ} {θ₀ : H}
    (hτ : IsBoundedDelay K τ) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hconv : StrongConvexOn univ μ (finiteSumObj f))
    (hsmooth : TauCeti.HasLipschitzGrad L (finiteSumObj f) (gradient (finiteSumObj f)))
    (hH : ∀ i : Fin m, TauCeti.HasLipschitzHessian (L_Hi i) (f i))
    (hquad : ∀ i : Fin m, L_Hi i = 0)
    (hc0 : 0 < c) (hc2 : c ≤ 2) (hγ : γ = c / (μ + L)) :
    let p := 1 - 2 * γ * (μ * L / (μ + L))
    let V := ciagIterGap f τ γ θ₀ (optMinimizer (finiteSumObj f))
    0 ≤ p ∧ p < 1 ∧
      (∀ n : ℕ, V n ≤ p ^ n * V 0) ∧
      (∀ n : ℕ, V n ≤ p ^ natCeilDiv n (2 * K + 1) * V 0) ∧
      ∃ Vbar : ℕ → ℝ,
        Vbar 0 = V 0 ∧ (∀ n : ℕ, V n ≤ Vbar n) ∧ (∀ n ≥ 1, 0 < Vbar n) ∧
          Filter.Tendsto (fun n ↦ Vbar (n + 1) / Vbar n) Filter.atTop (nhds p) := by
  intro p V
  have hL : 0 < L := hμ.trans_le hμL
  have hsum0 : ∑ i : Fin m, L_Hi i = 0 := Finset.sum_eq_zero fun i _ ↦ hquad i
  obtain ⟨hγ_pos, hγ_le, hp0, hp1⟩ := ciag_step_rate_bounds hμ hL hc0 hc2 hγ
  have hstep : ∀ k : ℕ, V (k + 1) ≤ p * V k := by
    intro k
    have hbase := ciagIterGap_succ_le hμ hL hconv hsmooth hγ_pos.le hγ_le τ θ₀ k
    have herr := norm_ciagGradError_eq_zero_of_sum_eq_zero hH hτ hsum0 γ θ₀ k
    dsimp only [p, V]
    simpa only [herr, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero] using hbase
  have hrec0 :
      ∀ n : ℕ,
        V (n + 1) ≤
          p * V n +
            ∑ j : Fin 0,
              (Fin.elim0 j : ℝ) *
                windowMax (fun k' ↦ V k' ^ (Fin.elim0 j : ℝ)) (n + 1 - 1) n := by
    intro n
    simpa only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] using hstep n
  have hcond0 :
      p + ∑ j : Fin 0, (Fin.elim0 j : ℝ) * V 0 ^ ((Fin.elim0 j : ℝ) - 1) ≤ p := by
    simp
  obtain ⟨hgeom1, hVbar⟩ :=
    ciag_nonlinear_recurrence (J := 0) (M := 1) (p := p) (δ := p)
      (q := Fin.elim0) (η := Fin.elim0) (R := V)
      Nat.one_pos hp0 le_rfl hp1 (fun j ↦ Fin.elim0 j) (fun j ↦ Fin.elim0 j)
      (ciagIterGap_nonneg f τ γ θ₀ (optMinimizer (finiteSumObj f))) hrec0 hcond0
  have hgeom : ∀ n : ℕ, V n ≤ p ^ n * V 0 := fun n ↦ by
    simpa only [natCeilDiv_one] using hgeom1 n
  have hblock : ∀ n : ℕ, V n ≤ p ^ natCeilDiv n (2 * K + 1) * V 0 := fun n ↦ by
    have hceil_le : natCeilDiv n (2 * K + 1) ≤ n := by
      rw [natCeilDiv_le_iff (Nat.succ_pos (2 * K))]
      exact Nat.le_mul_of_pos_right n (Nat.succ_pos (2 * K))
    have hpow_le : p ^ n ≤ p ^ natCeilDiv n (2 * K + 1) :=
      pow_le_pow_of_le_one hp0 hp1.le hceil_le
    exact (hgeom n).trans
      (mul_le_mul_of_nonneg_right hpow_le (ciagIterGap_nonneg f τ γ θ₀ _ 0))
  exact ⟨hp0, hp1, hgeom, hblock, hVbar⟩

end CIAGConvergence

/-! ### 6. Intended-domain non-vacuity witness on a non-quadratic objective -/

section NonVacuity

private def demoComp (x : ℝ) : ℝ :=
  x ^ 2 + (1 / 4) * Real.cos x

private lemma hasDerivAt_demoComp (x : ℝ) :
    HasDerivAt demoComp (2 * x - (1 / 4) * Real.sin x) x := by
  have hsq : (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ t * t := funext fun t ↦ sq t
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    rw [hsq]
    convert (hasDerivAt_id' x).mul (hasDerivAt_id' x) using 1
    ring
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 4 : ℝ) * Real.cos t) ((1 / 4 : ℝ) * (-Real.sin x)) x :=
    (Real.hasDerivAt_cos x).const_mul (1 / 4 : ℝ)
  have hadd : HasDerivAt demoComp (2 * x + (1 / 4 : ℝ) * (-Real.sin x)) x :=
    h1.fun_add h2
  convert hadd using 1
  ring

private lemma gradient_demoComp (x : ℝ) :
    gradient demoComp x = 2 * x - (1 / 4) * Real.sin x := by
  have hd := hasDerivAt_demoComp x
  exact (hasGradientAt_iff_hasFDerivAt.2 (hd.hasFDerivAt.congr_fderiv (by ext; simp))).gradient

private lemma hasDerivAt_gradient_demoComp (x : ℝ) :
    HasDerivAt (gradient demoComp) (2 - (1 / 4) * Real.cos x) x := by
  have hgrad : gradient demoComp = fun t : ℝ ↦ 2 * t - (1 / 4) * Real.sin t :=
    funext gradient_demoComp
  rw [hgrad]
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
    simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 4 : ℝ) * Real.sin t) ((1 / 4 : ℝ) * Real.cos x) x :=
    (Real.hasDerivAt_sin x).const_mul (1 / 4 : ℝ)
  exact h1.fun_sub h2

private lemma hessianOperator_demoComp (x : ℝ) :
    TauCeti.hessianOperator demoComp x =
      (2 - (1 / 4) * Real.cos x) • ContinuousLinearMap.id ℝ ℝ := by
  rw [← TauCeti.fderiv_gradient]
  exact ((hasDerivAt_gradient_demoComp x).hasFDerivAt.congr_fderiv (by ext; simp)).fderiv

private lemma hasLipschitzHessian_demoComp :
    TauCeti.HasLipschitzHessian (1 / 4 : ℝ) demoComp := by
  rw [TauCeti.hasLipschitzHessian_iff]
  refine ⟨by norm_num, fun x ↦ (hasDerivAt_demoComp x).differentiableAt,
    fun x ↦ (hasDerivAt_gradient_demoComp x).differentiableAt, fun x y ↦ ?_⟩
  rw [hessianOperator_demoComp, hessianOperator_demoComp, ← sub_smul, norm_smul,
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

private lemma hasDerivAt_demoObj (x : ℝ) :
    HasDerivAt (finiteSumObj (fun _ : Fin 2 ↦ demoComp)) (4 * x - (1 / 2) * Real.sin x) x := by
  have heq : finiteSumObj (fun _ : Fin 2 ↦ demoComp) = fun t : ℝ ↦ 2 * demoComp t := by
    ext t
    simp only [finiteSumObj_apply, Fin.sum_univ_two]
    ring
  rw [heq]
  convert (hasDerivAt_demoComp x).const_mul (2 : ℝ) using 1
  ring

private lemma gradient_demoObj (x : ℝ) :
    gradient (finiteSumObj (fun _ : Fin 2 ↦ demoComp)) x = 4 * x - (1 / 2) * Real.sin x := by
  have hd := hasDerivAt_demoObj x
  exact (hasGradientAt_iff_hasFDerivAt.2 (hd.hasFDerivAt.congr_fderiv (by ext; simp))).gradient

private lemma hasDerivAt_gradient_demoObj (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 4 * t - (1 / 2) * Real.sin t) (4 - (1 / 2) * Real.cos x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 x := by
    simpa using (hasDerivAt_id' x).const_mul (4 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.sin t) ((1 / 2 : ℝ) * Real.cos x) x :=
    (Real.hasDerivAt_sin x).const_mul (1 / 2 : ℝ)
  exact h1.fun_sub h2

private lemma strongConvexOn_demoObj :
    StrongConvexOn univ (7 / 2 : ℝ) (finiteSumObj (fun _ : Fin 2 ↦ demoComp)) := by
  rw [strongConvexOn_iff_convex]
  have hφ : ∀ x : ℝ, HasDerivAt
      (fun t : ℝ ↦ finiteSumObj (fun _ : Fin 2 ↦ demoComp) t - (7 / 2 : ℝ) / 2 * ‖t‖ ^ 2)
      ((1 / 2 : ℝ) * x - (1 / 2 : ℝ) * Real.sin x) x := fun x ↦ by
    have hq : HasDerivAt (fun t : ℝ ↦ (7 / 2 : ℝ) / 2 * ‖t‖ ^ 2) ((7 / 2 : ℝ) * x) x := by
      have hsq : (fun t : ℝ ↦ (7 / 2 : ℝ) / 2 * ‖t‖ ^ 2) =
          fun t : ℝ ↦ (7 / 4 : ℝ) * (t * t) := by
        ext t; rw [Real.norm_eq_abs, sq_abs]; ring
      rw [hsq]
      convert ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).const_mul (7 / 4 : ℝ) using 1
      ring
    convert (hasDerivAt_demoObj x).sub hq using 1
    ring
  have hderiv : deriv
      (fun t : ℝ ↦ finiteSumObj (fun _ : Fin 2 ↦ demoComp) t - (7 / 2 : ℝ) / 2 * ‖t‖ ^ 2) =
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

private lemma hasLipschitzGrad_demoObj :
    TauCeti.HasLipschitzGrad (9 / 2 : ℝ)
      (finiteSumObj (fun _ : Fin 2 ↦ demoComp))
      (gradient (finiteSumObj (fun _ : Fin 2 ↦ demoComp))) := by
  rw [TauCeti.hasLipschitzGrad_gradient_iff]
  refine ⟨by norm_num, fun x ↦ (hasDerivAt_demoObj x).differentiableAt, fun x y ↦ ?_⟩
  rw [gradient_demoObj, gradient_demoObj]
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ ↦ 4 * t - (1 / 2) * Real.sin t)
    (f' := fun t : ℝ ↦ 4 - (1 / 2) * Real.cos t) (s := univ) (C := 9 / 2)
    (fun t _ ↦ (hasDerivAt_gradient_demoObj t).hasDerivWithinAt)
    (fun t _ ↦ ?_) convex_univ (mem_univ y) (mem_univ x)
  rw [Real.norm_eq_abs, abs_le]
  have hlo : -1 ≤ Real.cos t := Real.neg_one_le_cos t
  have hhi : Real.cos t ≤ 1 := Real.cos_le_one t
  constructor <;> linarith

private lemma optMinimizer_demoObj :
    optMinimizer (finiteSumObj (fun _ : Fin 2 ↦ demoComp)) = 0 := by
  have hmin : IsMinOn (finiteSumObj (fun _ : Fin 2 ↦ demoComp)) univ (0 : ℝ) := by
    intro x _
    change finiteSumObj (fun _ : Fin 2 ↦ demoComp) 0 ≤ finiteSumObj (fun _ : Fin 2 ↦ demoComp) x
    have hlow :=
      strongConvexOn_demoObj.add_inner_add_half_le_of_hasFDerivAt
        (hasLipschitzGrad_demoObj.hasFDerivAt (0 : ℝ)) x
    have hg0 : gradient (finiteSumObj (fun _ : Fin 2 ↦ demoComp)) 0 = 0 := by
      simp [gradient_demoObj]
    rw [hg0, inner_zero_left, add_zero] at hlow
    have hnn : 0 ≤ (7 / 2 : ℝ) / 2 * ‖x - (0 : ℝ)‖ ^ 2 := by positivity
    linarith
  exact optMinimizer_eq_of_isMinOn (by norm_num) strongConvexOn_demoObj hmin

/-- Joint non-vacuity witness for `ciag_convergence` on a genuinely non-quadratic two-component
strongly convex finite-sum objective over `ℝ` with cyclic bounded delay (`m = 2`, `K = 2`) and
strictly positive initial optimality gap and Hessian-Lipschitz constant. -/
theorem ciag_convergence_nonvacuous_example :
    ∃ (m K : ℕ) (f : Fin m → ℝ → ℝ) (τ : ℕ → Fin m → ℕ) (L_Hi : Fin m → ℝ)
      (μ L c γ θ₀ : ℝ),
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
      0 < ciagIterGap f τ γ θ₀ (optMinimizer (finiteSumObj f)) 0 ∧
      0 < c ∧
      γ = c / (μ + L) ∧
      c < min 2
        (min (ciagStepBound1 K μ L (∑ i : Fin m, L_Hi i)
            (ciagIterGap f τ γ θ₀ (optMinimizer (finiteSumObj f)) 0))
          (ciagStepBound2 K μ L (∑ i : Fin m, L_Hi i)
            (ciagIterGap f τ γ θ₀ (optMinimizer (finiteSumObj f)) 0))) := by
  let f : Fin 2 → ℝ → ℝ := fun _ ↦ demoComp
  let τ : ℕ → Fin 2 → ℕ := delayIndex (cyclicSel (by norm_num : 0 < 2))
  let L_Hi : Fin 2 → ℝ := fun _ ↦ (1 / 4 : ℝ)
  let μ : ℝ := 7 / 2
  let L : ℝ := 9 / 2
  let b : ℝ :=
    min 2 (min (ciagStepBound1 2 μ L (1 / 2) 1) (ciagStepBound2 2 μ L (1 / 2) 1))
  let c : ℝ := b / 2
  let γ : ℝ := c / (μ + L)
  have hsum_LH : ∑ i : Fin 2, L_Hi i = 1 / 2 := by
    simp only [L_Hi, Fin.sum_univ_two]
    norm_num
  have hV₀_eq : ciagIterGap f τ γ 1 (optMinimizer (finiteSumObj f)) 0 = 1 := by
    rw [ciagIterGap_zero, optMinimizer_demoObj]
    norm_num
  have hb_pos : 0 < b := by
    have hb1 : 0 < ciagStepBound1 2 μ L (1 / 2) 1 :=
      ciagStepBound1_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hb2 : 0 < ciagStepBound2 2 μ L (1 / 2) 1 :=
      ciagStepBound2_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact lt_min (by norm_num) (lt_min hb1 hb2)
  have hnonquad :
      ∃ i : Fin 2, ∃ x y : ℝ,
        TauCeti.hessianOperator (f i) x ≠ TauCeti.hessianOperator (f i) y := by
    refine ⟨0, 0, Real.pi, fun heq ↦ ?_⟩
    have happ := congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T 1) heq
    simp only [f, hessianOperator_demoComp, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, mul_one, Real.cos_zero, Real.cos_pi] at happ
    norm_num at happ
  refine ⟨2, 2, f, τ, L_Hi, μ, L, c, γ, 1, by norm_num,
    isBoundedDelay_self_cyclicSel (by norm_num : 0 < 2), by norm_num, by norm_num,
    strongConvexOn_demoObj, hasLipschitzGrad_demoObj, fun _ ↦ hasLipschitzHessian_demoComp,
    hnonquad, ?_, ?_, ?_, rfl, ?_⟩
  · rw [hsum_LH]
    norm_num
  · rw [hV₀_eq]
    norm_num
  · dsimp only [c]
    linarith
  · rw [hsum_LH, hV₀_eq]
    dsimp only [c, b]
    linarith

end NonVacuity

end Papers.arxiv_1806_00125
