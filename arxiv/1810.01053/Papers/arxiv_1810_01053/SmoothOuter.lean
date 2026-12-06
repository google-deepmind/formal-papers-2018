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

public import Papers.arxiv_1810_01053.ConsensusInner

/-!
# Smooth Outer-Loop Dynamics, One-Step Lyapunov Progress, and Strongly Convex Rate

Formalizes the inexact accelerated proximal gradient outer-loop recurrence for smooth consensus
optimization, the anchor/extrapolation algebraic identities, the one-step penalized Lagrangian
Lyapunov inequality, and the linear outer-loop convergence rate under strong convexity from
`APM.tex` (Huan Li, Cong Fang, Wotao Yin, and Zhouchen Lin, *Decentralized Accelerated Gradient
Methods With Increasing Penalty Parameters*, arXiv:1810.01053).

## Main declarations

- **Outer-loop recurrences & Lagrangian gap**:
  `apmcExtrap`, `apmcGradStep`, `apmcAnchor`, `smoothLagGap`, `IsInexactAPMCSeq`.
- **Anchor & extrapolation identities**:
  `apmcExtrap_anchor_mul_eq`, `apmcExtrap_anchor_eq`, `apmcAnchor_step_eq`.
- **One-step outer-loop Lyapunov inequalities**:
  `apmc_lyapunov_step_split`, `apmc_lyapunov_step_le`, `apmc_lyapunov_succ_le`.
- **Strongly convex outer-loop constants & convergence**:
  `aggSmoothObj_consensusMat_rowAvg_sub_le`, `half_mul_norm_sub_sq_le_smoothLagGap`,
  `apmcSCConst6`, `apmcSCConst3`, `apmcSCConst2`, `apmcSCConst4`, `apmcSCConst5`,
  `apmc_stronglyConvex_outer_bounds`, `apmc_stronglyConvex_outer_bounds_of_isMinOn`.

## Source correspondence

Read against `APM.tex`:
- Procedure `(7a)`–`(7c)` and inexactness condition `(14)`:
  `apmcExtrap`, `apmcGradStep`, `IsInexactAPMCSeq`.
- Anchor sequence and Lemma 8:
  `apmcAnchor`, `apmcExtrap_anchor_mul_eq`, `apmcExtrap_anchor_eq`, `apmcAnchor_step_eq`.
- Smooth Lagrangian gap `(20)` and Lemma 9 (Eq. `(21)`):
  `smoothLagGap`, `apmc_lyapunov_step_split`, `apmc_lyapunov_step_le`, `apmc_lyapunov_succ_le`.
- Theorem 4:
  `apmcSCConst2`–`apmcSCConst6`, `apmc_stronglyConvex_outer_bounds`,
  `apmc_stronglyConvex_outer_bounds_of_isMinOn`.
-/

public section

noncomputable section

open Optimization Set
open scoped Matrix MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_1810_01053

/-! ### 1. Outer-Loop Extrapolation, Gradient Step, Anchor Sequence, and Inexactness -/

section OuterDefs

/-- Extrapolated outer-loop point sequence `y^k` with convention `x^{-1} = x^0`, so `y^0 = x^0`
and `y^{k + 1} = x^{k + 1} + ((L * θ_{k + 1} - μ) / (L - μ)) * ((1 - θ_k) / θ_k) •
(x^{k + 1} - x^k)`. -/
def apmcExtrap {m n : ℕ} (μ L : ℝ) (θ : ℕ → ℝ)
    (x : ℕ → Matrix (Fin m) (Fin n) ℝ) : ℕ → Matrix (Fin m) (Fin n) ℝ
  | 0 => x 0
  | k + 1 =>
    x (k + 1) + (((L * θ (k + 1) - μ) / (L - μ)) * ((1 - θ k) / θ k)) • (x (k + 1) - x k)

/-- Recursive characterization of `apmcExtrap`. -/
theorem apmcExtrap_def {m n : ℕ} (μ L : ℝ) (θ : ℕ → ℝ)
    (x : ℕ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    apmcExtrap μ L θ x k = Nat.casesOn k (x 0) (fun j ↦
      x (j + 1) + (((L * θ (j + 1) - μ) / (L - μ)) * ((1 - θ j) / θ j)) • (x (j + 1) - x j)) := by
  cases k <;> rfl

@[simp, grind =]
theorem apmcExtrap_zero {m n : ℕ} (μ L : ℝ) (θ : ℕ → ℝ) (x : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    apmcExtrap μ L θ x 0 = x 0 := by rfl

@[simp, grind =]
theorem apmcExtrap_succ {m n : ℕ} (μ L : ℝ) (θ : ℕ → ℝ)
    (x : ℕ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    apmcExtrap μ L θ x (k + 1) =
      x (k + 1) + (((L * θ (k + 1) - μ) / (L - μ)) * ((1 - θ k) / θ k)) • (x (k + 1) - x k) := by
  rfl

/-- Outer-loop forward gradient step `z = y - L⁻¹ • ∇f(y)`. -/
def apmcGradStep {m n : ℕ} (L : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  y - L⁻¹ • aggSmoothGrad g y

/-- Defining equation for `apmcGradStep`. -/
theorem apmcGradStep_def {m n : ℕ} (L : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : Matrix (Fin m) (Fin n) ℝ) :
    apmcGradStep L g y = y - L⁻¹ • aggSmoothGrad g y := by rfl

@[simp, grind =]
theorem agentRow_apmcGradStep {m n : ℕ} (L : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    agentRow (apmcGradStep L g y) i = agentRow y i - L⁻¹ • g i (agentRow y i) := by
  rw [apmcGradStep_def, agentRow_sub, agentRow_smul, aggSmoothGrad_apply]

@[simp, grind =]
theorem apmcGradStep_apply {m n : ℕ} (L : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    apmcGradStep L g y i j = y i j - L⁻¹ * g i (agentRow y i) j := by
  simp [apmcGradStep_def, aggSmoothGrad_def]

/-- Outer-loop Nesterov anchor sequence `w^0 = x^0` and
`w^{k + 1} = θ_k⁻¹ • x^{k + 1} - ((1 - θ_k) / θ_k) • x^k`. -/
def apmcAnchor {m n : ℕ} (θ : ℕ → ℝ)
    (x : ℕ → Matrix (Fin m) (Fin n) ℝ) : ℕ → Matrix (Fin m) (Fin n) ℝ
  | 0 => x 0
  | k + 1 => (θ k)⁻¹ • x (k + 1) - ((1 - θ k) / θ k) • x k

/-- Recursive characterization of `apmcAnchor`. -/
theorem apmcAnchor_def {m n : ℕ} (θ : ℕ → ℝ) (x : ℕ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    apmcAnchor θ x k =
      Nat.casesOn k (x 0) (fun j ↦ (θ j)⁻¹ • x (j + 1) - ((1 - θ j) / θ j) • x j) := by
  cases k <;> rfl

@[simp, grind =]
theorem apmcAnchor_zero {m n : ℕ} (θ : ℕ → ℝ) (x : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    apmcAnchor θ x 0 = x 0 := by rfl

@[simp, grind =]
theorem apmcAnchor_succ {m n : ℕ} (θ : ℕ → ℝ) (x : ℕ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    apmcAnchor θ x (k + 1) = (θ k)⁻¹ • x (k + 1) - ((1 - θ k) / θ k) • x k := by rfl

/-- Smooth consensus Lagrangian gap `ρ(x) = f(x) - f(x^*) + ⟪λ^*, Π * x⟫_ℝ`. -/
def smoothLagGap {m n : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar lamStar x : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  aggSmoothObj f x - aggSmoothObj f xStar + ⟪lamStar, Matrix.consensusProjMatrix (Fin m) * x⟫_ℝ

/-- Defining equation for `smoothLagGap`. -/
theorem smoothLagGap_def {m n : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar lamStar x : Matrix (Fin m) (Fin n) ℝ) :
    smoothLagGap f xStar lamStar x =
      aggSmoothObj f x - aggSmoothObj f xStar +
        ⟪lamStar, Matrix.consensusProjMatrix (Fin m) * x⟫_ℝ := by rfl

@[simp, grind =]
theorem smoothLagGap_apply {m n : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar lamStar x : Matrix (Fin m) (Fin n) ℝ) :
    smoothLagGap f xStar lamStar x =
      aggSmoothObj f x - aggSmoothObj f xStar +
        ⟪lamStar, Matrix.consensusProjMatrix (Fin m) * x⟫_ℝ := by rfl

/-- Nonnegativity of `smoothLagGap` for any consensus KKT pair `(xStar, lamStar)`. -/
theorem smoothLagGap_nonneg {m n : ℕ} {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar lamStar : Matrix (Fin m) (Fin n) ℝ}
    (hkkt : IsMatrixKKTPair (aggSmoothObj f) (Matrix.consensusProjMatrix (Fin m)) xStar lamStar)
    (x : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ smoothLagGap f xStar lamStar x := by
  rw [smoothLagGap_def]
  exact lagrangian_gap_nonneg_of_isMatrixKKTPair hkkt x

/-- Horizon-`K` inexact accelerated penalty outer-loop predicate: for every `k ≤ K`, `x (k + 1)`
solves the consensus proximal subproblem at `apmcGradStep L g (apmcExtrap μ L θ x k)` within
additive objective tolerance `ε k`. -/
def IsInexactAPMCSeq {m n : ℕ} (μ L β₀ : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (θ ϑ ε : ℕ → ℝ) (x : ℕ → Matrix (Fin m) (Fin n) ℝ) (K : ℕ) : Prop :=
  ∀ k ≤ K, ∀ x',
    consensusProxObj L β₀ (ϑ k) (apmcGradStep L g (apmcExtrap μ L θ x k)) (x (k + 1)) ≤
      consensusProxObj L β₀ (ϑ k) (apmcGradStep L g (apmcExtrap μ L θ x k)) x' + ε k

/-- Defining equivalence for `IsInexactAPMCSeq`. -/
theorem isInexactAPMCSeq_def {m n : ℕ} (μ L β₀ : ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (θ ϑ ε : ℕ → ℝ) (x : ℕ → Matrix (Fin m) (Fin n) ℝ) (K : ℕ) :
    IsInexactAPMCSeq μ L β₀ g θ ϑ ε x K ↔ ∀ k ≤ K, ∀ x',
      consensusProxObj L β₀ (ϑ k) (apmcGradStep L g (apmcExtrap μ L θ x k)) (x (k + 1)) ≤
        consensusProxObj L β₀ (ϑ k) (apmcGradStep L g (apmcExtrap μ L θ x k)) x' + ε k := by rfl

@[simp, grind =]
theorem isInexactAPMCSeq_iff {m n : ℕ} {μ L β₀ : ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {θ ϑ ε : ℕ → ℝ} {x : ℕ → Matrix (Fin m) (Fin n) ℝ} {K : ℕ} :
    IsInexactAPMCSeq μ L β₀ g θ ϑ ε x K ↔ ∀ k ≤ K, ∀ x',
      consensusProxObj L β₀ (ϑ k) (apmcGradStep L g (apmcExtrap μ L θ x k)) (x (k + 1)) ≤
        consensusProxObj L β₀ (ϑ k) (apmcGradStep L g (apmcExtrap μ L θ x k)) x' + ε k := by rfl

/-- Prefix monotonicity of `IsInexactAPMCSeq` with respect to the horizon `K`. -/
theorem IsInexactAPMCSeq.mono {m n : ℕ} {μ L β₀ : ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {θ ϑ ε : ℕ → ℝ} {x : ℕ → Matrix (Fin m) (Fin n) ℝ} {K₁ K₂ : ℕ}
    (hK : K₁ ≤ K₂) (h : IsInexactAPMCSeq μ L β₀ g θ ϑ ε x K₂) :
    IsInexactAPMCSeq μ L β₀ g θ ϑ ε x K₁ :=
  fun k hk ↦ h k (hk.trans hK)

end OuterDefs

/-! ### 2. Anchor and Extrapolation Algebraic Identities -/

section AnchorIdentities

/-- Cleared-denominator identity relating `apmcExtrap` and `apmcAnchor` at any outer iteration
`k : ℕ`: `(L * θ_k - μ) • x^* + ((1 - θ_k) * L) • x^k - (L - μ) • y^k =
(L * θ_k - μ) • (x^* - w^k)`. -/
theorem apmcExtrap_anchor_mul_eq {m n : ℕ} {μ L : ℝ} {θ : ℕ → ℝ}
    (hLμ : L ≠ μ) (x : ℕ → Matrix (Fin m) (Fin n) ℝ) (xStar : Matrix (Fin m) (Fin n) ℝ) :
    ∀ k : ℕ, (∀ j, k = j + 1 → θ j ≠ 0) →
      (L * θ k - μ) • xStar + ((1 - θ k) * L) • x k - (L - μ) • apmcExtrap μ L θ x k =
        (L * θ k - μ) • (xStar - apmcAnchor θ x k)
  | 0, _ => by
    simp only [apmcExtrap_zero, apmcAnchor_zero]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  | k + 1, hθ => by
    have hθk : θ k ≠ 0 := hθ k rfl
    have hsub_ne : L - μ ≠ 0 := sub_ne_zero.mpr hLμ
    simp only [apmcExtrap_succ, apmcAnchor_succ]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hsub_ne, hθk]; ring

/-- Lemma 8 (`APM.tex:1031–1039`), part 1: divided form of the
extrapolation-anchor identity when `L * θ k ≠ μ`:
`x^* + (((1 - θ_k) * L) / (L * θ_k - μ)) • x^k - ((L - μ) / (L * θ_k - μ)) • y^k = x^* - w^k`. -/
theorem apmcExtrap_anchor_eq {m n : ℕ} {μ L : ℝ} {θ : ℕ → ℝ}
    (hLμ : L ≠ μ) (x : ℕ → Matrix (Fin m) (Fin n) ℝ) (xStar : Matrix (Fin m) (Fin n) ℝ)
    (k : ℕ) (hθμ : L * θ k ≠ μ) (hθ : ∀ j, k = j + 1 → θ j ≠ 0) :
    xStar + (((1 - θ k) * L) / (L * θ k - μ)) • x k -
        ((L - μ) / (L * θ k - μ)) • apmcExtrap μ L θ x k =
      xStar - apmcAnchor θ x k := by
  have hden : L * θ k - μ ≠ 0 := sub_ne_zero.mpr hθμ
  have hmul := congrArg ((L * θ k - μ)⁻¹ • ·) (apmcExtrap_anchor_mul_eq hLμ x xStar k hθ)
  ext i j
  have hij := congrArg (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M i j) hmul
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
  field_simp [hden] at hij ⊢; linarith

/-- Lemma 8 (`APM.tex:1031–1039`), part 2: anchor step identity
`θ_k • x^* + (1 - θ_k) • x^k - x^{k + 1} = θ_k • (x^* - w^{k + 1})` whenever `θ_k ≠ 0`. -/
theorem apmcAnchor_step_eq {m n : ℕ} {θ : ℕ → ℝ}
    (x : ℕ → Matrix (Fin m) (Fin n) ℝ) (xStar : Matrix (Fin m) (Fin n) ℝ)
    (k : ℕ) (hθk : θ k ≠ 0) :
    θ k • xStar + (1 - θ k) • x k - x (k + 1) = θ k • (xStar - apmcAnchor θ x (k + 1)) := by
  rw [apmcAnchor_succ]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hθk]; ring

end AnchorIdentities

/-! ### 3. One-Step Penalized Lagrangian Lyapunov Inequalities -/

section OneStepLyapunov

private lemma frobenius_inner_smul_left {m n : ℕ} (c : ℝ) (x y : Matrix (Fin m) (Fin n) ℝ) :
    ⟪c • x, y⟫_ℝ = c * ⟪x, y⟫_ℝ := by
  rw [← matrixPiLpEquiv_inner, map_smul, real_inner_smul_left, matrixPiLpEquiv_inner]

private lemma frobenius_inner_smul_right {m n : ℕ} (c : ℝ) (x y : Matrix (Fin m) (Fin n) ℝ) :
    ⟪x, c • y⟫_ℝ = c * ⟪x, y⟫_ℝ := by
  rw [← matrixPiLpEquiv_inner, map_smul, real_inner_smul_right, matrixPiLpEquiv_inner]

private lemma norm_convex_comb_sq_le {m n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (u v : Matrix (Fin m) (Fin n) ℝ) :
    ‖a • u + b • v‖ ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 := by
  have hdiff : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖a • u + b • v‖ ^ 2 = a * b * ‖u - v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, frobenius_inner_smul_left, frobenius_inner_smul_right]
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq; ring
  linarith [ (by positivity : 0 ≤ a * b * ‖u - v‖ ^ 2) ]

/-- Split-error one-step Lyapunov progress inequality for procedure `(7a)`–`(7c)`: expresses the
inexactness perturbation via `δ = consensusProxExact L β₀ (ϑ k) z_k - x (k + 1)`, retaining
`(β₀ / (2 * ϑ k)) * ‖Π * δ‖²` and `L * θ k * ‖δ‖ * ‖w^{k + 1} - x^*‖` separately alongside the
exact energy bound `(L / 2) * ‖δ‖² + (β₀ / (2 * ϑ k)) * ‖Π * δ‖² ≤ ε_k`. -/
theorem apmc_lyapunov_step_split {m n : ℕ} {μ L β₀ : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfam : IsSmoothStronglyConvexFamily μ L f g)
    (hm : 0 < m) (hL : 0 < L) (hμL : μ < L) (hβ₀ : 0 < β₀)
    {xStar lamStar : Matrix (Fin m) (Fin n) ℝ}
    (hkkt : IsMatrixKKTPair (aggSmoothObj f) (Matrix.consensusProjMatrix (Fin m)) xStar lamStar)
    {θ ϑ : ℕ → ℝ} {x : ℕ → Matrix (Fin m) (Fin n) ℝ} {k : ℕ} {ε_k : ℝ}
    (hθ_pos : 0 < θ k) (hθ_le : θ k ≤ 1) (hμ_le : μ / L ≤ θ k) (hϑ_pos : 0 < ϑ k)
    (hθ_prev : ∀ j, k = j + 1 → θ j ≠ 0)
    (hinex : ∀ x',
      consensusProxObj L β₀ (ϑ k) (apmcGradStep L g (apmcExtrap μ L θ x k)) (x (k + 1)) ≤
        consensusProxObj L β₀ (ϑ k) (apmcGradStep L g (apmcExtrap μ L θ x k)) x' + ε_k) :
    let z_k := apmcGradStep L g (apmcExtrap μ L θ x k)
    let δ := consensusProxExact L β₀ (ϑ k) z_k - x (k + 1)
    let P := Matrix.consensusProjMatrix (Fin m)
    (L / 2) * ‖δ‖ ^ 2 + (β₀ / (2 * ϑ k)) * ‖P * δ‖ ^ 2 ≤ ε_k ∧
      smoothLagGap f xStar lamStar (x (k + 1)) +
          (ϑ k / (2 * β₀)) * ‖(β₀ / ϑ k) • (P * x (k + 1)) - lamStar‖ ^ 2 +
          (L * θ k ^ 2 / 2) * ‖apmcAnchor θ x (k + 1) - xStar‖ ^ 2 ≤
        (1 - θ k) * smoothLagGap f xStar lamStar (x k) +
          (ϑ k / (2 * β₀)) * ‖(β₀ * (1 - θ k) / ϑ k) • (P * x k) - lamStar‖ ^ 2 +
          (β₀ / (2 * ϑ k)) * ‖P * δ‖ ^ 2 +
          ((L * θ k - μ) * θ k / 2) * ‖apmcAnchor θ x k - xStar‖ ^ 2 +
          L * θ k * ‖δ‖ * ‖apmcAnchor θ x (k + 1) - xStar‖ := by
  dsimp only
  set y_k := apmcExtrap μ L θ x k
  set z_k := apmcGradStep L g y_k
  set xProx := consensusProxExact L β₀ (ϑ k) z_k
  set δ := xProx - x (k + 1)
  set P := Matrix.consensusProjMatrix (Fin m)
  have hμ_nn : 0 ≤ μ := hfam.1
  have h1θ_nn : 0 ≤ 1 - θ k := sub_nonneg.mpr hθ_le
  have hLθ_ge : μ ≤ L * θ k := by linarith [(div_le_iff₀ hL).mp hμ_le]
  have hδ_energy : (L / 2) * ‖δ‖ ^ 2 + (β₀ / (2 * ϑ k)) * ‖P * δ‖ ^ 2 ≤ ε_k := by
    have hquad := consensusProxObj_sub_consensusProxExact hm hL hβ₀ hϑ_pos z_k (x (k + 1))
    have hn1 : ‖x (k + 1) - xProx‖ = ‖δ‖ := norm_sub_rev (x (k + 1)) xProx
    have hn2 : ‖P * (x (k + 1) - xProx)‖ = ‖P * δ‖ := by
      rw [show x (k + 1) - xProx = -δ by dsimp [δ]; abel, Matrix.mul_neg, norm_neg]
    rw [hn1, hn2] at hquad
    linarith [hinex xProx]
  refine ⟨hδ_energy, ?_⟩
  have hopt_mat : aggSmoothGrad g y_k =
      -(L • (x (k + 1) - y_k + δ) + (β₀ / ϑ k) • (P * (x (k + 1) + δ))) := by
    have hopt := consensusProxExact_opt_eq hm hL hβ₀ hϑ_pos z_k
    have hPP : P * (P * xProx) = P * (x (k + 1) + δ) := by
      rw [← Matrix.mul_assoc, Matrix.consensusProjMatrix_mul_self,
        show xProx = x (k + 1) + δ by dsimp [δ]; abel]
    have hxz : L • (xProx - z_k) = L • (x (k + 1) - y_k + δ) + aggSmoothGrad g y_k := by
      have hz : z_k = y_k - L⁻¹ • aggSmoothGrad g y_k := apmcGradStep_def L g y_k
      rw [hz, show xProx - (y_k - L⁻¹ • aggSmoothGrad g y_k) =
        (x (k + 1) - y_k + δ) + L⁻¹ • aggSmoothGrad g y_k by dsimp [δ]; abel,
        smul_add, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
    change L • (xProx - z_k) + (β₀ / ϑ k) • (P * (P * xProx)) = 0 at hopt
    rw [hxz, hPP] at hopt
    ext i j
    have hij := congrArg (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M i j) hopt
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply] at hij ⊢; linarith
  have hpoint : ∀ u : Matrix (Fin m) (Fin n) ℝ,
      aggSmoothObj f (x (k + 1)) - aggSmoothObj f u ≤
        (β₀ / ϑ k) * ⟪P * x (k + 1) + P * δ, P * u - P * x (k + 1)⟫_ℝ +
          L * ⟪x (k + 1) - y_k, u - y_k⟫_ℝ + L * ⟪δ, u - x (k + 1)⟫_ℝ -
          (μ / 2) * ‖u - y_k‖ ^ 2 - (L / 2) * ‖x (k + 1) - y_k‖ ^ 2 := fun u ↦ by
    have hup := aggSmoothObj_tangent_upper_bound hfam y_k (x (k + 1))
    have hlow := aggSmoothObj_tangent_lower_bound hfam y_k u
    have hgrad_split : ⟪aggSmoothGrad g y_k, x (k + 1) - y_k⟫_ℝ =
        ⟪aggSmoothGrad g y_k, u - y_k⟫_ℝ + ⟪aggSmoothGrad g y_k, x (k + 1) - u⟫_ℝ := by
      rw [← inner_add_right]; congr 1; abel
    have hgrad_u : ⟪aggSmoothGrad g y_k, x (k + 1) - u⟫_ℝ =
        (β₀ / ϑ k) * ⟪P * x (k + 1) + P * δ, P * u - P * x (k + 1)⟫_ℝ +
          L * (⟪x (k + 1) - y_k, u - y_k⟫_ℝ - ‖x (k + 1) - y_k‖ ^ 2) +
          L * ⟪δ, u - x (k + 1)⟫_ℝ := by
      have hP2 : P * (x (k + 1) + δ) = P * (P * x (k + 1) + P * δ) := by
        rw [← Matrix.mul_add, ← Matrix.mul_assoc, Matrix.consensusProjMatrix_mul_self]
      rw [hopt_mat, hP2, inner_neg_left, ← inner_neg_right,
        show -(x (k + 1) - u) = u - x (k + 1) by abel,
        inner_add_left, frobenius_inner_smul_left, frobenius_inner_smul_left, inner_add_left,
        frobenius_inner_mul_matrix_left P, Matrix.transpose_consensusProjMatrix,
        show Matrix.consensusProjMatrix (Fin m) = P from rfl, Matrix.mul_sub P u (x (k + 1)),
        show ⟪x (k + 1) - y_k, u - x (k + 1)⟫_ℝ =
          ⟪x (k + 1) - y_k, u - y_k⟫_ℝ - ‖x (k + 1) - y_k‖ ^ 2 by
            rw [show u - x (k + 1) = (u - y_k) - (x (k + 1) - y_k) by abel, inner_sub_right,
              real_inner_self_eq_norm_sq]]
      ring
    linarith
  have hfeas : P * xStar = 0 := hkkt.1
  set u_comb := (1 - θ k) • x k + θ k • xStar
  have hcomb_lag : smoothLagGap f xStar lamStar (x (k + 1)) -
      (1 - θ k) * smoothLagGap f xStar lamStar (x k) ≤
      ⟪(β₀ / ϑ k) • (P * x (k + 1) + P * δ) - lamStar,
        (1 - θ k) • (P * x k) - P * x (k + 1)⟫_ℝ +
        L * ⟪x (k + 1) - y_k, u_comb - y_k⟫_ℝ + L * ⟪δ, u_comb - x (k + 1)⟫_ℝ -
        (μ * θ k / 2) * ‖xStar - y_k‖ ^ 2 - (L / 2) * ‖x (k + 1) - y_k‖ ^ 2 := by
    have hlin_u1 : (1 - θ k) * ⟪x (k + 1) - y_k, x k - y_k⟫_ℝ +
        θ k * ⟪x (k + 1) - y_k, xStar - y_k⟫_ℝ = ⟪x (k + 1) - y_k, u_comb - y_k⟫_ℝ := by
      have hu : u_comb - y_k = (1 - θ k) • (x k - y_k) + θ k • (xStar - y_k) := by
        dsimp [u_comb]; ext i j; simp [Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]; ring
      rw [hu, inner_add_right, frobenius_inner_smul_right, frobenius_inner_smul_right]
    have hlin_u2 : (1 - θ k) * ⟪δ, x k - x (k + 1)⟫_ℝ +
        θ k * ⟪δ, xStar - x (k + 1)⟫_ℝ = ⟪δ, u_comb - x (k + 1)⟫_ℝ := by
      have hu : u_comb - x (k + 1) =
          (1 - θ k) • (x k - x (k + 1)) + θ k • (xStar - x (k + 1)) := by
        dsimp [u_comb]; ext i j; simp [Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]; ring
      rw [hu, inner_add_right, frobenius_inner_smul_right, frobenius_inner_smul_right]
    have hlin_P : (1 - θ k) * ((β₀ / ϑ k) * ⟪P * x (k + 1) + P * δ, P * x k - P * x (k + 1)⟫_ℝ) +
        θ k * ((β₀ / ϑ k) * ⟪P * x (k + 1) + P * δ, P * xStar - P * x (k + 1)⟫_ℝ) +
        ⟪lamStar, P * x (k + 1)⟫_ℝ - (1 - θ k) * ⟪lamStar, P * x k⟫_ℝ =
        ⟪(β₀ / ϑ k) • (P * x (k + 1) + P * δ) - lamStar,
          (1 - θ k) • (P * x k) - P * x (k + 1)⟫_ℝ := by
      simp only [hfeas, zero_sub, inner_sub_left, inner_sub_right, inner_neg_right,
        frobenius_inner_smul_left, frobenius_inner_smul_right]
      ring
    rw [smoothLagGap_def f xStar lamStar (x (k + 1)), smoothLagGap_def f xStar lamStar (x k)]
    have hmul_xk := mul_le_mul_of_nonneg_left (hpoint (x k)) h1θ_nn
    have hmul_xs := mul_le_mul_of_nonneg_left (hpoint xStar) hθ_pos.le
    have hdrop : 0 ≤ (1 - θ k) * ((μ / 2) * ‖x k - y_k‖ ^ 2) := by positivity
    have hlhs_id : (1 - θ k) * (aggSmoothObj f (x (k + 1)) - aggSmoothObj f (x k)) +
        θ k * (aggSmoothObj f (x (k + 1)) - aggSmoothObj f xStar) +
        ⟪lamStar, P * x (k + 1)⟫_ℝ - (1 - θ k) * ⟪lamStar, P * x k⟫_ℝ =
        aggSmoothObj f (x (k + 1)) - aggSmoothObj f xStar + ⟪lamStar, P * x (k + 1)⟫_ℝ -
          (1 - θ k) * (aggSmoothObj f (x k) - aggSmoothObj f xStar + ⟪lamStar, P * x k⟫_ℝ) := by
      ring
    have hrhs_id : (1 - θ k) *
          ((β₀ / ϑ k) * ⟪P * x (k + 1) + P * δ, P * x k - P * x (k + 1)⟫_ℝ +
            L * ⟪x (k + 1) - y_k, x k - y_k⟫_ℝ + L * ⟪δ, x k - x (k + 1)⟫_ℝ -
            (μ / 2) * ‖x k - y_k‖ ^ 2 - (L / 2) * ‖x (k + 1) - y_k‖ ^ 2) +
        θ k *
          ((β₀ / ϑ k) * ⟪P * x (k + 1) + P * δ, P * xStar - P * x (k + 1)⟫_ℝ +
            L * ⟪x (k + 1) - y_k, xStar - y_k⟫_ℝ + L * ⟪δ, xStar - x (k + 1)⟫_ℝ -
            (μ / 2) * ‖xStar - y_k‖ ^ 2 - (L / 2) * ‖x (k + 1) - y_k‖ ^ 2) +
        ⟪lamStar, P * x (k + 1)⟫_ℝ - (1 - θ k) * ⟪lamStar, P * x k⟫_ℝ +
        (1 - θ k) * ((μ / 2) * ‖x k - y_k‖ ^ 2) =
        ⟪(β₀ / ϑ k) • (P * x (k + 1) + P * δ) - lamStar,
          (1 - θ k) • (P * x k) - P * x (k + 1)⟫_ℝ +
          L * ⟪x (k + 1) - y_k, u_comb - y_k⟫_ℝ + L * ⟪δ, u_comb - x (k + 1)⟫_ℝ -
          (μ * θ k / 2) * ‖xStar - y_k‖ ^ 2 - (L / 2) * ‖x (k + 1) - y_k‖ ^ 2 := by
      rw [← hlin_P, ← hlin_u1, ← hlin_u2]; ring
    linarith
  have hdual_quad : ⟪(β₀ / ϑ k) • (P * x (k + 1) + P * δ) - lamStar,
      (1 - θ k) • (P * x k) - P * x (k + 1)⟫_ℝ ≤
      (ϑ k / (2 * β₀)) * ‖(β₀ * (1 - θ k) / ϑ k) • (P * x k) - lamStar‖ ^ 2 -
        (ϑ k / (2 * β₀)) * ‖(β₀ / ϑ k) • (P * x (k + 1)) - lamStar‖ ^ 2 +
        (β₀ / (2 * ϑ k)) * ‖P * δ‖ ^ 2 := by
    set X := (β₀ / ϑ k) • (P * x (k + 1) + P * δ)
    set Y := (β₀ * (1 - θ k) / ϑ k) • (P * x k)
    set W := (β₀ / ϑ k) • (P * x (k + 1))
    have hscale : (1 - θ k) • (P * x k) - P * x (k + 1) = (ϑ k / β₀) • (Y - W) := by
      dsimp [Y, W]; rw [smul_sub, smul_smul, smul_smul]
      have hc1 : (ϑ k / β₀) * (β₀ * (1 - θ k) / ϑ k) = 1 - θ k := by
        field_simp [hβ₀.ne', hϑ_pos.ne']
      have hc2 : (ϑ k / β₀) * (β₀ / ϑ k) = 1 := by field_simp [hβ₀.ne', hϑ_pos.ne']
      rw [hc1, hc2, one_smul]
    have hfour := two_mul_frobenius_inner_sub_four X Y lamStar W
    have hXW : ‖X - W‖ ^ 2 = (β₀ / ϑ k) ^ 2 * ‖P * δ‖ ^ 2 := by
      rw [show X - W = (β₀ / ϑ k) • (P * δ) by dsimp [X, W]; rw [smul_add, add_sub_cancel_left],
        norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    have hle_four : 2 * ⟪X - lamStar, Y - W⟫_ℝ ≤
        ‖Y - lamStar‖ ^ 2 - ‖W - lamStar‖ ^ 2 + (β₀ / ϑ k) ^ 2 * ‖P * δ‖ ^ 2 := by
      linarith [sq_nonneg ‖X - Y‖]
    rw [hscale, frobenius_inner_smul_right]
    have hmul := mul_le_mul_of_nonneg_left hle_four (show 0 ≤ ϑ k / (2 * β₀) by positivity)
    have h2 : (ϑ k / (2 * β₀)) * ((β₀ / ϑ k) ^ 2 * ‖P * δ‖ ^ 2) =
        (β₀ / (2 * ϑ k)) * ‖P * δ‖ ^ 2 := by field_simp [hβ₀.ne', hϑ_pos.ne']
    linarith [show (ϑ k / (2 * β₀)) * (2 * ⟪X - lamStar, Y - W⟫_ℝ) =
      (ϑ k / β₀) * ⟪X - lamStar, Y - W⟫_ℝ by ring]
  have hu_step : u_comb - x (k + 1) = -θ k • (apmcAnchor θ x (k + 1) - xStar) := by
    rw [show u_comb - x (k + 1) = θ k • xStar + (1 - θ k) • x k - x (k + 1) by dsimp [u_comb]; abel,
      apmcAnchor_step_eq x xStar k hθ_pos.ne']
    ext i j; simp [Matrix.sub_apply, smul_eq_mul]; ring
  have hprimal_quad : L * ⟪x (k + 1) - y_k, u_comb - y_k⟫_ℝ - (L / 2) * ‖x (k + 1) - y_k‖ ^ 2 =
      (L / 2) * ‖u_comb - y_k‖ ^ 2 -
        (L * θ k ^ 2 / 2) * ‖apmcAnchor θ x (k + 1) - xStar‖ ^ 2 := by
    have h3 := two_mul_frobenius_inner_sub_same (x (k + 1)) u_comb y_k
    have hnorm_u : ‖x (k + 1) - u_comb‖ ^ 2 = θ k ^ 2 * ‖apmcAnchor θ x (k + 1) - xStar‖ ^ 2 := by
      rw [norm_sub_rev, hu_step, neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg hθ_pos.le,
        mul_pow]
    linear_combination (L / 2) * h3 - (L / 2) * hnorm_u
  have hjensen : (L / 2) * ‖u_comb - y_k‖ ^ 2 ≤
      (μ * θ k / 2) * ‖xStar - y_k‖ ^ 2 +
        ((L * θ k - μ) * θ k / 2) * ‖apmcAnchor θ x k - xStar‖ ^ 2 := by
    have hid_div : (θ k)⁻¹ • (u_comb - y_k) =
        (μ / (L * θ k)) • (xStar - y_k) +
          ((L * θ k - μ) / (L * θ k)) • (xStar - apmcAnchor θ x k) := by
      have hmul8 := apmcExtrap_anchor_mul_eq hμL.ne' x xStar k hθ_prev
      rw [show apmcExtrap μ L θ x k = y_k from rfl] at hmul8
      ext i j
      have hij := congrArg (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M i j) hmul8
      have hu_def : u_comb = (1 - θ k) • x k + θ k • xStar := rfl
      rw [hu_def]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
      field_simp [hL.ne', hθ_pos.ne']; linarith
    have ha : 0 ≤ μ / (L * θ k) := div_nonneg hμ_nn (mul_pos hL hθ_pos).le
    have hb : 0 ≤ (L * θ k - μ) / (L * θ k) :=
      div_nonneg (sub_nonneg.mpr hLθ_ge) (mul_pos hL hθ_pos).le
    have hab : μ / (L * θ k) + (L * θ k - μ) / (L * θ k) = 1 := by
      field_simp [(mul_pos hL hθ_pos).ne']; ring
    have hconv := norm_convex_comb_sq_le ha hb hab (xStar - y_k) (xStar - apmcAnchor θ x k)
    rw [← hid_div, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hθ_pos.le), mul_pow,
      norm_sub_rev xStar (apmcAnchor θ x k)] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv (show 0 ≤ L * θ k ^ 2 / 2 by positivity)
    have hlhs : (L * θ k ^ 2 / 2) * ((θ k)⁻¹ ^ 2 * ‖u_comb - y_k‖ ^ 2) =
        (L / 2) * ‖u_comb - y_k‖ ^ 2 := by field_simp [hθ_pos.ne']
    have hrhs : (L * θ k ^ 2 / 2) *
        (μ / (L * θ k) * ‖xStar - y_k‖ ^ 2 +
          (L * θ k - μ) / (L * θ k) * ‖apmcAnchor θ x k - xStar‖ ^ 2) =
        (μ * θ k / 2) * ‖xStar - y_k‖ ^ 2 +
          ((L * θ k - μ) * θ k / 2) * ‖apmcAnchor θ x k - xStar‖ ^ 2 := by
      field_simp [hL.ne', hθ_pos.ne']
    rwa [hlhs, hrhs] at hmul
  have hpert_cs : L * ⟪δ, u_comb - x (k + 1)⟫_ℝ ≤
      L * θ k * ‖δ‖ * ‖apmcAnchor θ x (k + 1) - xStar‖ := by
    rw [hu_step, neg_smul, inner_neg_right, frobenius_inner_smul_right]
    have hcs := neg_le_of_abs_le (abs_real_inner_le_norm δ (apmcAnchor θ x (k + 1) - xStar))
    linarith [mul_le_mul_of_nonneg_left hcs (mul_nonneg hL.le hθ_pos.le)]
  linarith

/-- Lemma 9 (`APM.tex:1048–1057`): one-step outer-loop Lyapunov progress
inequality in terms of the subproblem tolerance `ε_k`, valid at every outer step `k ≥ 0`. -/
theorem apmc_lyapunov_step_le {m n : ℕ} {μ L β₀ : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfam : IsSmoothStronglyConvexFamily μ L f g)
    (hm : 0 < m) (hL : 0 < L) (hμL : μ < L) (hβ₀ : 0 < β₀)
    {xStar lamStar : Matrix (Fin m) (Fin n) ℝ}
    (hkkt : IsMatrixKKTPair (aggSmoothObj f) (Matrix.consensusProjMatrix (Fin m)) xStar lamStar)
    {θ ϑ : ℕ → ℝ} {x : ℕ → Matrix (Fin m) (Fin n) ℝ} {k : ℕ} {ε_k : ℝ}
    (hθ_pos : 0 < θ k) (hθ_le : θ k ≤ 1) (hμ_le : μ / L ≤ θ k) (hϑ_pos : 0 < ϑ k)
    (hθ_prev : ∀ j, k = j + 1 → θ j ≠ 0)
    (hinex : ∀ x',
      consensusProxObj L β₀ (ϑ k) (apmcGradStep L g (apmcExtrap μ L θ x k)) (x (k + 1)) ≤
        consensusProxObj L β₀ (ϑ k) (apmcGradStep L g (apmcExtrap μ L θ x k)) x' + ε_k) :
    let P := Matrix.consensusProjMatrix (Fin m)
    smoothLagGap f xStar lamStar (x (k + 1)) +
        (ϑ k / (2 * β₀)) * ‖(β₀ / ϑ k) • (P * x (k + 1)) - lamStar‖ ^ 2 +
        (L * θ k ^ 2 / 2) * ‖apmcAnchor θ x (k + 1) - xStar‖ ^ 2 ≤
      (1 - θ k) * smoothLagGap f xStar lamStar (x k) +
        (ϑ k / (2 * β₀)) * ‖(β₀ * (1 - θ k) / ϑ k) • (P * x k) - lamStar‖ ^ 2 + ε_k +
        ((L * θ k - μ) * θ k / 2) * ‖apmcAnchor θ x k - xStar‖ ^ 2 +
        L * θ k * Real.sqrt (2 * ε_k / L) * ‖apmcAnchor θ x (k + 1) - xStar‖ := by
  dsimp only
  obtain ⟨hδ_en, hstep⟩ := apmc_lyapunov_step_split hfam hm hL hμL hβ₀ hkkt
    hθ_pos hθ_le hμ_le hϑ_pos hθ_prev hinex
  set δ := consensusProxExact L β₀ (ϑ k) (apmcGradStep L g (apmcExtrap μ L θ x k)) - x (k + 1)
  set P := Matrix.consensusProjMatrix (Fin m)
  have hPδ_le : (β₀ / (2 * ϑ k)) * ‖P * δ‖ ^ 2 ≤ ε_k := by
    linarith [ (by positivity : 0 ≤ (L / 2) * ‖δ‖ ^ 2) ]
  have hδ_norm : ‖δ‖ ≤ Real.sqrt (2 * ε_k / L) := by
    refine Real.le_sqrt_of_sq_le ((le_div_iff₀ hL).mpr ?_)
    linarith [ (by positivity : 0 ≤ (β₀ / (2 * ϑ k)) * ‖P * δ‖ ^ 2) ]
  have hlin_le : L * θ k * ‖δ‖ * ‖apmcAnchor θ x (k + 1) - xStar‖ ≤
      L * θ k * Real.sqrt (2 * ε_k / L) * ‖apmcAnchor θ x (k + 1) - xStar‖ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hδ_norm (by positivity)) (norm_nonneg _)
  linarith

/-- Shifted-index corollary of Lemma 9 (`APM.tex:1048–1057`) at step `k + 1`
under the penalty scaling law `(1 - θ (k + 1)) / ϑ (k + 1) = 1 / ϑ k`. -/
theorem apmc_lyapunov_succ_le {m n : ℕ} {μ L β₀ : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfam : IsSmoothStronglyConvexFamily μ L f g)
    (hm : 0 < m) (hL : 0 < L) (hμL : μ < L) (hβ₀ : 0 < β₀)
    {xStar lamStar : Matrix (Fin m) (Fin n) ℝ}
    (hkkt : IsMatrixKKTPair (aggSmoothObj f) (Matrix.consensusProjMatrix (Fin m)) xStar lamStar)
    {θ ϑ : ℕ → ℝ} {x : ℕ → Matrix (Fin m) (Fin n) ℝ} {k : ℕ} {ε_next : ℝ}
    (hθk_ne : θ k ≠ 0) (hθ_pos : 0 < θ (k + 1)) (hθ_le : θ (k + 1) ≤ 1)
    (hμ_le : μ / L ≤ θ (k + 1)) (hϑ_pos : 0 < ϑ (k + 1))
    (hscale : (1 - θ (k + 1)) / ϑ (k + 1) = 1 / ϑ k)
    (hinex : ∀ x',
      consensusProxObj L β₀ (ϑ (k + 1))
        (apmcGradStep L g (apmcExtrap μ L θ x (k + 1))) (x (k + 2)) ≤
          consensusProxObj L β₀ (ϑ (k + 1))
            (apmcGradStep L g (apmcExtrap μ L θ x (k + 1))) x' + ε_next) :
    let P := Matrix.consensusProjMatrix (Fin m)
    smoothLagGap f xStar lamStar (x (k + 2)) +
        (ϑ (k + 1) / (2 * β₀)) * ‖(β₀ / ϑ (k + 1)) • (P * x (k + 2)) - lamStar‖ ^ 2 +
        (L * θ (k + 1) ^ 2 / 2) * ‖apmcAnchor θ x (k + 2) - xStar‖ ^ 2 ≤
      (1 - θ (k + 1)) * smoothLagGap f xStar lamStar (x (k + 1)) +
        (ϑ (k + 1) / (2 * β₀)) * ‖(β₀ / ϑ k) • (P * x (k + 1)) - lamStar‖ ^ 2 + ε_next +
        ((L * θ (k + 1) - μ) * θ (k + 1) / 2) * ‖apmcAnchor θ x (k + 1) - xStar‖ ^ 2 +
        L * θ (k + 1) * Real.sqrt (2 * ε_next / L) * ‖apmcAnchor θ x (k + 2) - xStar‖ := by
  dsimp only
  have hstep := apmc_lyapunov_step_le hfam hm hL hμL hβ₀ hkkt hθ_pos hθ_le hμ_le hϑ_pos
    (fun j hj ↦ by cases hj; exact hθk_ne) hinex
  have hcoeff : β₀ * (1 - θ (k + 1)) / ϑ (k + 1) = β₀ / ϑ k := by
    calc β₀ * (1 - θ (k + 1)) / ϑ (k + 1) = β₀ * ((1 - θ (k + 1)) / ϑ (k + 1)) := by ring
      _ = β₀ * (1 / ϑ k) := by rw [hscale]
      _ = β₀ / ϑ k := by ring
  rwa [hcoeff] at hstep

end OneStepLyapunov

/-! ### 4. Strongly Convex Outer-Loop Constants and Linear Convergence -/

section StronglyConvexOuter

/-- Smoothness transfer from aggregate iterate suboptimality, consensus residual, and iterate
distance to objective suboptimality at the consensus row-average matrix
`consensusMat m (rowAvg x)`. -/
theorem aggSmoothObj_consensusMat_rowAvg_sub_le {m n : ℕ} {μ L : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfam : IsSmoothStronglyConvexFamily μ L f g) (hm : 0 < m)
    (xStar x : Matrix (Fin m) (Fin n) ℝ) :
    let P := Matrix.consensusProjMatrix (Fin m)
    aggSmoothObj f (consensusMat m (rowAvg x)) - aggSmoothObj f xStar ≤
      (‖aggSmoothGrad g xStar‖ + L * ‖x - xStar‖) * ‖P * x‖ + (L / 2) * ‖P * x‖ ^ 2 +
        (aggSmoothObj f x - aggSmoothObj f xStar) := by
  dsimp only
  set P := Matrix.consensusProjMatrix (Fin m)
  set xBar := consensusMat m (rowAvg x)
  have hdiff_bar : xBar - x = -(P * x) := by rw [consensusProjMatrix_mul_eq hm x]; abel
  have hup := aggSmoothObj_tangent_upper_bound hfam x xBar
  rw [hdiff_bar, norm_neg] at hup
  have hcs : ⟪aggSmoothGrad g x, -(P * x)⟫_ℝ ≤ ‖aggSmoothGrad g x‖ * ‖P * x‖ := by
    simpa only [norm_neg] using real_inner_le_norm (aggSmoothGrad g x) (-(P * x))
  have hgrad_bd : ‖aggSmoothGrad g x‖ ≤ ‖aggSmoothGrad g xStar‖ + L * ‖x - xStar‖ := by
    have htri := norm_add_le (aggSmoothGrad g xStar) (aggSmoothGrad g x - aggSmoothGrad g xStar)
    rw [add_sub_cancel] at htri
    linarith [aggSmoothGrad_lipschitz hfam x xStar]
  linarith [mul_le_mul_of_nonneg_right hgrad_bd (norm_nonneg (P * x))]

/-- Strong convexity lower bound on `smoothLagGap`: for any KKT pair `(xStar, lamStar)` of
`aggSmoothObj f` under `Π * x = 0`, `(μ / 2) * ‖x - xStar‖² ≤ smoothLagGap f xStar lamStar x`. -/
theorem half_mul_norm_sub_sq_le_smoothLagGap {m n : ℕ} {μ L : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfam : IsSmoothStronglyConvexFamily μ L f g)
    {xStar lamStar : Matrix (Fin m) (Fin n) ℝ}
    (hkkt : IsMatrixKKTPair (aggSmoothObj f) (Matrix.consensusProjMatrix (Fin m)) xStar lamStar)
    (x : Matrix (Fin m) (Fin n) ℝ) :
    (μ / 2) * ‖x - xStar‖ ^ 2 ≤ smoothLagGap f xStar lamStar x := by
  set P := Matrix.consensusProjMatrix (Fin m)
  set v := aggSmoothGrad g xStar + Pᵀ * lamStar
  have hv0 : v = 0 := by
    have hL_nn : 0 ≤ L := hfam.2.1
    set t : ℝ := (L + 1)⁻¹
    have ht_pos : 0 < t := inv_pos.mpr (by linarith)
    have hmin := hkkt.2 (xStar - t • v)
    have hup := aggSmoothObj_tangent_upper_bound hfam xStar (xStar - t • v)
    rw [show (xStar - t • v) - xStar = -(t • v) by abel, norm_neg, norm_smul,
      Real.norm_of_nonneg ht_pos.le] at hup
    have hP_sub : ⟪lamStar, P * (xStar - t • v)⟫_ℝ = ⟪Pᵀ * lamStar, -(t • v)⟫_ℝ := by
      rw [Matrix.mul_sub, hkkt.1, zero_sub, ← Matrix.mul_neg, real_inner_comm,
        frobenius_inner_mul_matrix_left, real_inner_comm]
    have hsum_inner : ⟪aggSmoothGrad g xStar, -(t • v)⟫_ℝ + ⟪Pᵀ * lamStar, -(t • v)⟫_ℝ =
        -t * ‖v‖ ^ 2 := by
      rw [← inner_add_left, inner_neg_right, frobenius_inner_smul_right,
        show aggSmoothGrad g xStar + Pᵀ * lamStar = v from rfl, real_inner_self_eq_norm_sq]
      ring
    have hineq : t * (1 - (L / 2) * t) * ‖v‖ ^ 2 ≤ 0 := by
      have h1 : 0 ≤ -t * ‖v‖ ^ 2 + (L / 2) * (t * ‖v‖) ^ 2 := by linarith
      linarith [show t * (1 - (L / 2) * t) * ‖v‖ ^ 2 =
        -(-t * ‖v‖ ^ 2 + (L / 2) * (t * ‖v‖) ^ 2) by ring]
    have hcoef_pos : 0 < t * (1 - (L / 2) * t) := by
      have hlt : (L / 2) * t < 1 := (mul_inv_lt_iff₀ (by linarith)).mpr (by linarith)
      exact mul_pos ht_pos (by linarith)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hineq hcoef_pos) (sq_nonneg _)))
  have hlow := aggSmoothObj_tangent_lower_bound hfam xStar x
  have hinner_eq : ⟪aggSmoothGrad g xStar, x - xStar⟫_ℝ = -⟪lamStar, P * x⟫_ℝ := by
    rw [eq_neg_of_add_eq_zero_left hv0, inner_neg_left,
      frobenius_inner_mul_matrix_left Pᵀ lamStar (x - xStar), Matrix.transpose_transpose,
      Matrix.mul_sub, hkkt.1, sub_zero]
  rw [smoothLagGap_def]; change _ ≤ _ + ⟪lamStar, P * x⟫_ℝ; linarith

/-- Outer-loop Lyapunov energy bound constant `C_6` under strong convexity:
`18 / (τ² * (μ / L)) + 2 * smoothLagGap f xStar lamStar x₀ +
β₀⁻¹ * ‖β₀ • (Π * x₀) - lamStar‖² + μ * ‖x₀ - xStar‖²`. -/
def apmcSCConst6 {m n : ℕ} (μ L β₀ τ : ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar lamStar x₀ : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  18 / (τ ^ 2 * Real.sqrt (μ / L) ^ 2) + 2 * smoothLagGap f xStar lamStar x₀ +
    β₀⁻¹ * ‖β₀ • (Matrix.consensusProjMatrix (Fin m) * x₀) - lamStar‖ ^ 2 + μ * ‖x₀ - xStar‖ ^ 2

theorem apmcSCConst6_def {m n : ℕ} (μ L β₀ τ : ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar lamStar x₀ : Matrix (Fin m) (Fin n) ℝ) :
    apmcSCConst6 μ L β₀ τ f xStar lamStar x₀ =
      18 / (τ ^ 2 * Real.sqrt (μ / L) ^ 2) + 2 * smoothLagGap f xStar lamStar x₀ +
        β₀⁻¹ * ‖β₀ • (Matrix.consensusProjMatrix (Fin m) * x₀) - lamStar‖ ^ 2 +
        μ * ‖x₀ - xStar‖ ^ 2 := by rfl

/-- Consensus residual constant `C_3 = (√(2 * β₀ * C_6) + ‖lamStar‖) / β₀` under strong
convexity. -/
def apmcSCConst3 {m n : ℕ} (μ L β₀ τ : ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar lamStar x₀ : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (Real.sqrt (2 * β₀ * apmcSCConst6 μ L β₀ τ f xStar lamStar x₀) + ‖lamStar‖) / β₀

theorem apmcSCConst3_def {m n : ℕ} (μ L β₀ τ : ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar lamStar x₀ : Matrix (Fin m) (Fin n) ℝ) :
    apmcSCConst3 μ L β₀ τ f xStar lamStar x₀ =
      (Real.sqrt (2 * β₀ * apmcSCConst6 μ L β₀ τ f xStar lamStar x₀) + ‖lamStar‖) / β₀ := by rfl

/-- Aggregate objective gap constant `C_2 = C_6 + ‖lamStar‖ * C_3` under strong convexity. -/
def apmcSCConst2 {m n : ℕ} (μ L β₀ τ : ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar lamStar x₀ : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  apmcSCConst6 μ L β₀ τ f xStar lamStar x₀ +
    ‖lamStar‖ * apmcSCConst3 μ L β₀ τ f xStar lamStar x₀

theorem apmcSCConst2_def {m n : ℕ} (μ L β₀ τ : ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar lamStar x₀ : Matrix (Fin m) (Fin n) ℝ) :
    apmcSCConst2 μ L β₀ τ f xStar lamStar x₀ =
      apmcSCConst6 μ L β₀ τ f xStar lamStar x₀ +
        ‖lamStar‖ * apmcSCConst3 μ L β₀ τ f xStar lamStar x₀ := by rfl

/-- Squared iterate-distance constant `C_4 = 2 * C_6 / μ` under strong convexity. -/
def apmcSCConst4 {m n : ℕ} (μ L β₀ τ : ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar lamStar x₀ : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  2 * apmcSCConst6 μ L β₀ τ f xStar lamStar x₀ / μ

theorem apmcSCConst4_def {m n : ℕ} (μ L β₀ τ : ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar lamStar x₀ : Matrix (Fin m) (Fin n) ℝ) :
    apmcSCConst4 μ L β₀ τ f xStar lamStar x₀ =
      2 * apmcSCConst6 μ L β₀ τ f xStar lamStar x₀ / μ := by rfl

/-- Row-average objective suboptimality constant `C_5 = (‖∇f(x^*)‖ + L * √C_4) * C_3 + C_2` under
strong convexity. -/
def apmcSCConst5 {m n : ℕ} (μ L β₀ τ : ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar lamStar x₀ : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (‖aggSmoothGrad g xStar‖ + L * Real.sqrt (apmcSCConst4 μ L β₀ τ f xStar lamStar x₀)) *
      apmcSCConst3 μ L β₀ τ f xStar lamStar x₀ +
    apmcSCConst2 μ L β₀ τ f xStar lamStar x₀

theorem apmcSCConst5_def {m n : ℕ} (μ L β₀ τ : ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (xStar lamStar x₀ : Matrix (Fin m) (Fin n) ℝ) :
    apmcSCConst5 μ L β₀ τ f g xStar lamStar x₀ =
      (‖aggSmoothGrad g xStar‖ + L * Real.sqrt (apmcSCConst4 μ L β₀ τ f xStar lamStar x₀)) *
          apmcSCConst3 μ L β₀ τ f xStar lamStar x₀ +
        apmcSCConst2 μ L β₀ τ f xStar lamStar x₀ := by rfl

private lemma geom_sum_succ_le_div {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, r ^ (k + 1) ≤ r / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have htel : (1 - r) * ∑ k ∈ Finset.range N, r ^ k = 1 - r ^ N := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have hsum_le : ∑ k ∈ Finset.range N, r ^ k ≤ 1 / (1 - r) := by
    rw [le_div_iff₀ h1r, mul_comm, htel]; linarith [pow_nonneg hr0 N]
  calc ∑ k ∈ Finset.range N, r ^ (k + 1)
      = r * ∑ k ∈ Finset.range N, r ^ k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ pow_succ' r k
    _ ≤ r * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hsum_le hr0
    _ = r / (1 - r) := by ring

private lemma sum_Icc_one_eq_sum_range (α : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.Icc 1 N, α i = ∑ k ∈ Finset.range N, α (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), Finset.sum_range_succ, ih]

private lemma sc_error_geom_sums_le {τ θ₀ : ℝ} {ε : ℕ → ℝ} {K : ℕ}
    (hθ₀_pos : 0 < θ₀) (hθ₀_lt1 : θ₀ < 1) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hτθ : (1 + τ) * θ₀ ≤ 1)
    (hε_le : ∀ k ≤ K, ε k ≤ (1 - (1 + τ) * θ₀) ^ (k + 1)) :
    (∑ k ∈ Finset.range (K + 1), 2 * Real.sqrt (ε k / (1 - θ₀) ^ (k + 1))) ^ 2 +
      2 * ∑ k ∈ Finset.range (K + 1), ε k / (1 - θ₀) ^ (k + 1) ≤ 18 / (τ ^ 2 * θ₀ ^ 2) := by
  have h1θ₀_pos : 0 < 1 - θ₀ := sub_pos.mpr hθ₀_lt1
  have hτθ_pos : 0 < τ * θ₀ := mul_pos hτ0 hθ₀_pos
  have hτθ_lt1 : τ * θ₀ < 1 := by
    have hlt := mul_lt_mul_of_pos_right hτ1 hθ₀_pos
    linarith
  set q := (1 - (1 + τ) * θ₀) / (1 - θ₀)
  have hq_nn : 0 ≤ q := div_nonneg (by linarith) h1θ₀_pos.le
  have h1q_ge : τ * θ₀ ≤ 1 - q := by
    have hid : 1 - q = τ * θ₀ / (1 - θ₀) := by dsimp [q]; field_simp [h1θ₀_pos.ne']; ring
    rw [hid, le_div_iff₀ h1θ₀_pos]
    exact mul_le_of_le_one_right hτθ_pos.le (by linarith)
  have hq_lt1 : q < 1 := by linarith
  have hsum_q : 2 * ∑ k ∈ Finset.range (K + 1), ε k / (1 - θ₀) ^ (k + 1) ≤
      2 / (τ ^ 2 * θ₀ ^ 2) := by
    have hle1 : ∑ k ∈ Finset.range (K + 1), ε k / (1 - θ₀) ^ (k + 1) ≤
        ∑ k ∈ Finset.range (K + 1), q ^ (k + 1) :=
      Finset.sum_le_sum fun k hk ↦ by
        have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [div_pow]; exact div_le_div_of_nonneg_right (hε_le k hkK) (pow_pos h1θ₀_pos _).le
    have hgeom := geom_sum_succ_le_div hq_nn hq_lt1 (K + 1)
    have hq_div : q / (1 - q) ≤ 1 / (τ * θ₀) :=
      (div_le_div_of_nonneg_right hq_lt1.le (sub_pos.mpr hq_lt1).le).trans
        (one_div_le_one_div_of_le hτθ_pos h1q_ge)
    have hinv_sq : 1 / (τ * θ₀) ≤ 1 / (τ ^ 2 * θ₀ ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have htwo_div : 2 * (1 / (τ ^ 2 * θ₀ ^ 2)) = 2 / (τ ^ 2 * θ₀ ^ 2) := by ring
    linarith
  set r := Real.sqrt q
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg q
  have hr_le : r ≤ 1 - τ * θ₀ / 2 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [h1q_ge, sq_nonneg (τ * θ₀)]⟩
  have h1r_ge : τ * θ₀ / 2 ≤ 1 - r := by linarith
  have hr_lt1 : r < 1 := by linarith
  have hSα_nn : 0 ≤ ∑ k ∈ Finset.range (K + 1), 2 * Real.sqrt (ε k / (1 - θ₀) ^ (k + 1)) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hSα_le : ∑ k ∈ Finset.range (K + 1), 2 * Real.sqrt (ε k / (1 - θ₀) ^ (k + 1)) ≤
      4 / (τ * θ₀) := by
    have hterm : ∑ k ∈ Finset.range (K + 1), 2 * Real.sqrt (ε k / (1 - θ₀) ^ (k + 1)) ≤
        2 * ∑ k ∈ Finset.range (K + 1), r ^ (k + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ zero_le_two
      have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsq_r : Real.sqrt (q ^ (k + 1)) = r ^ (k + 1) := by
        refine (Real.sqrt_eq_iff_eq_sq (pow_nonneg hq_nn _) (pow_nonneg hr_nn _)).mpr ?_
        rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hq_nn]
      rw [← hsq_r]
      refine Real.sqrt_le_sqrt ?_
      rw [div_pow]
      exact div_le_div_of_nonneg_right (hε_le k hkK) (pow_pos h1θ₀_pos _).le
    have hgeom := geom_sum_succ_le_div hr_nn hr_lt1 (K + 1)
    have hr_div : r / (1 - r) ≤ 2 / (τ * θ₀) := by
      calc r / (1 - r) ≤ 1 / (1 - r) :=
            div_le_div_of_nonneg_right hr_lt1.le (sub_pos.mpr hr_lt1).le
        _ ≤ 1 / (τ * θ₀ / 2) := one_div_le_one_div_of_le (by positivity) h1r_ge
        _ = 2 / (τ * θ₀) := by ring
    have hfour_div : 2 * (2 / (τ * θ₀)) = 4 / (τ * θ₀) := by ring
    linarith
  have hsq16 : (∑ k ∈ Finset.range (K + 1), 2 * Real.sqrt (ε k / (1 - θ₀) ^ (k + 1))) ^ 2 ≤
      16 / (τ ^ 2 * θ₀ ^ 2) := by
    calc (∑ k ∈ Finset.range (K + 1), 2 * Real.sqrt (ε k / (1 - θ₀) ^ (k + 1))) ^ 2
        ≤ (4 / (τ * θ₀)) ^ 2 := pow_le_pow_left₀ hSα_nn hSα_le 2
      _ = 16 / (τ ^ 2 * θ₀ ^ 2) := by ring
  have h18_div : 16 / (τ ^ 2 * θ₀ ^ 2) + 2 / (τ ^ 2 * θ₀ ^ 2) = 18 / (τ ^ 2 * θ₀ ^ 2) := by ring
  linarith

/-- Theorem 4 (`APM.tex:1121–1132`): linear convergence of the inexact
outer-loop procedure under `0 < μ < L`: with constant momentum parameter `θ_k = θ = √(μ / L)`,
geometric penalty decay `ϑ_k = (1 - θ)^{k + 1}`, and subproblem accuracy
`ε_k ≤ (1 - (1 + τ) * θ)^{k + 1}`, all four primal, consensus, iterate, and averaged objective
residuals contract at rate `(1 - θ)^{K + 1}` with exact constants `C_2..C_6`. -/
theorem apmc_stronglyConvex_outer_bounds {m n : ℕ} {μ L β₀ τ : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfam : IsSmoothStronglyConvexFamily μ L f g)
    (hm : 0 < m) (hμ : 0 < μ) (hμL : μ < L) (hβ₀ : 0 < β₀)
    (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {xStar lamStar : Matrix (Fin m) (Fin n) ℝ}
    (hkkt : IsMatrixKKTPair (aggSmoothObj f) (Matrix.consensusProjMatrix (Fin m)) xStar lamStar)
    {θ ϑ ε : ℕ → ℝ} {x : ℕ → Matrix (Fin m) (Fin n) ℝ} {K : ℕ}
    (hθ_eq : ∀ k, θ k = Real.sqrt (μ / L))
    (hϑ_eq : ∀ k, ϑ k = (1 - Real.sqrt (μ / L)) ^ (k + 1))
    (hinex : IsInexactAPMCSeq μ L β₀ g θ ϑ ε x K)
    (hε_le : ∀ k ≤ K, ε k ≤ (1 - (1 + τ) * Real.sqrt (μ / L)) ^ (k + 1)) :
    let θ₀ := Real.sqrt (μ / L)
    let C₂ := apmcSCConst2 μ L β₀ τ f xStar lamStar (x 0)
    let C₃ := apmcSCConst3 μ L β₀ τ f xStar lamStar (x 0)
    let C₄ := apmcSCConst4 μ L β₀ τ f xStar lamStar (x 0)
    let C₅ := apmcSCConst5 μ L β₀ τ f g xStar lamStar (x 0)
    let P := Matrix.consensusProjMatrix (Fin m)
    aggSmoothObj f (x (K + 1)) - aggSmoothObj f xStar ≤ C₂ * (1 - θ₀) ^ (K + 1) ∧
      ‖P * x (K + 1)‖ ≤ C₃ * (1 - θ₀) ^ (K + 1) ∧
      ‖x (K + 1) - xStar‖ ^ 2 ≤ C₄ * (1 - θ₀) ^ (K + 1) ∧
      aggSmoothObj f (consensusMat m (rowAvg (x (K + 1)))) - aggSmoothObj f xStar ≤
        C₅ * (1 - θ₀) ^ (K + 1) + (L * C₃ ^ 2 / 2) * (1 - θ₀) ^ (2 * K + 2) := by
  dsimp only
  have hL : 0 < L := hμ.trans hμL
  set θ₀ := Real.sqrt (μ / L)
  set P := Matrix.consensusProjMatrix (Fin m)
  have hθ₀_pos : 0 < θ₀ := Real.sqrt_pos.mpr (div_pos hμ hL)
  have hθ₀_sq : θ₀ ^ 2 = μ / L := Real.sq_sqrt (div_pos hμ hL).le
  have hLθ_sq : L * θ₀ ^ 2 = μ := by rw [hθ₀_sq, mul_div_cancel₀ μ hL.ne']
  have hθ₀_lt1 : θ₀ < 1 := by
    calc θ₀ < Real.sqrt 1 := Real.sqrt_lt_sqrt (div_pos hμ hL).le ((div_lt_one hL).mpr hμL)
      _ = 1 := Real.sqrt_one
  have h1θ₀_pos : 0 < 1 - θ₀ := sub_pos.mpr hθ₀_lt1
  have hμ_div_le : μ / L ≤ θ₀ := by rw [← hθ₀_sq]; nlinarith
  have hε_nn : ∀ k ≤ K, 0 ≤ ε k := fun k hk ↦ by
    obtain ⟨hδ_en, _⟩ := apmc_lyapunov_step_split hfam hm hL hμL hβ₀ hkkt
      (by rw [hθ_eq]; exact hθ₀_pos) (by rw [hθ_eq]; exact hθ₀_lt1.le)
      (by rw [hθ_eq]; exact hμ_div_le) (by rw [hϑ_eq]; exact pow_pos h1θ₀_pos _)
      (fun j _ ↦ by rw [hθ_eq]; exact hθ₀_pos.ne') (hinex k hk)
    have hϑk : 0 < ϑ k := by rw [hϑ_eq]; exact pow_pos h1θ₀_pos _
    refine le_trans ?_ hδ_en
    positivity
  have hτθ : (1 + τ) * θ₀ ≤ 1 := by
    have h0_nn : 0 ≤ ε 0 := hε_nn 0 (Nat.zero_le K)
    have h0_le : ε 0 ≤ 1 - (1 + τ) * θ₀ := by simpa using hε_le 0 (Nat.zero_le K)
    linarith
  let E : ℕ → ℝ := fun j ↦
    match j with
    | 0 => smoothLagGap f xStar lamStar (x 0) +
        (1 / (2 * β₀)) * ‖β₀ • (P * x 0) - lamStar‖ ^ 2 + (μ / 2) * ‖x 0 - xStar‖ ^ 2
    | k + 1 => (smoothLagGap f xStar lamStar (x (k + 1)) +
        (ϑ k / (2 * β₀)) * ‖(β₀ / ϑ k) • (P * x (k + 1)) - lamStar‖ ^ 2 +
        (μ / 2) * ‖apmcAnchor θ x (k + 1) - xStar‖ ^ 2) / (1 - θ₀) ^ (k + 1)
  have hE_nn : ∀ j, 0 ≤ E j := fun j ↦ by
    cases j with
    | zero => dsimp [E]; have := smoothLagGap_nonneg hkkt (x 0); positivity
    | succ k =>
      dsimp [E]
      have := smoothLagGap_nonneg hkkt (x (k + 1))
      have : 0 < ϑ k := by rw [hϑ_eq]; exact pow_pos h1θ₀_pos _
      positivity
  let v : ℕ → ℝ := fun j ↦ Real.sqrt (E j)
  let α : ℕ → ℝ := fun j ↦
    match j with
    | 0 => 0
    | k + 1 => if k ≤ K then 2 * Real.sqrt (ε k / (1 - θ₀) ^ (k + 1)) else 0
  let s : ℕ → ℝ := fun j ↦
    E 0 + ∑ k ∈ Finset.range j, (if k ≤ K then ε k / (1 - θ₀) ^ (k + 1) else 0)
  have hs_mono : Monotone s := fun a b hab ↦ by
    have hle : (∑ k ∈ Finset.range a, if k ≤ K then ε k / (1 - θ₀) ^ (k + 1) else 0) ≤
        ∑ k ∈ Finset.range b, if k ≤ K then ε k / (1 - θ₀) ^ (k + 1) else 0 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun k _ _ ↦ ?_
      split_ifs with hk
      · exact div_nonneg (hε_nn k hk) (pow_pos h1θ₀_pos _).le
      · exact le_rfl
    dsimp only [s]; linarith
  have hα_nn : ∀ i, 0 ≤ α i := fun i ↦ by
    cases i with
    | zero => exact le_rfl
    | succ k => dsimp [α]; split_ifs <;> positivity
  have hv0_sq : v 0 ^ 2 ≤ s 0 := by
    dsimp [v, s]; rw [Real.sq_sqrt (hE_nn 0)]; linarith
  have hstep_E : ∀ k ≤ K, E (k + 1) - E k ≤ ε k / (1 - θ₀) ^ (k + 1) + α (k + 1) * v (k + 1) := by
    intro k hk
    set p := (1 - θ₀) ^ (k + 1)
    have hp_pos : 0 < p := pow_pos h1θ₀_pos (k + 1)
    have hϑk_pos : 0 < ϑ k := by rw [hϑ_eq]; exact hp_pos
    have hraw := apmc_lyapunov_step_le hfam hm hL hμL hβ₀ hkkt
      (by rw [hθ_eq]; exact hθ₀_pos) (by rw [hθ_eq]; exact hθ₀_lt1.le)
      (by rw [hθ_eq]; exact hμ_div_le) hϑk_pos
      (fun j _ ↦ by rw [hθ_eq]; exact hθ₀_pos.ne') (hinex k hk)
    dsimp only at hraw
    change smoothLagGap f xStar lamStar (x (k + 1)) +
        (ϑ k / (2 * β₀)) * ‖(β₀ / ϑ k) • (P * x (k + 1)) - lamStar‖ ^ 2 +
        (L * θ k ^ 2 / 2) * ‖apmcAnchor θ x (k + 1) - xStar‖ ^ 2 ≤
      (1 - θ k) * smoothLagGap f xStar lamStar (x k) +
        (ϑ k / (2 * β₀)) * ‖(β₀ * (1 - θ k) / ϑ k) • (P * x k) - lamStar‖ ^ 2 + ε k +
        ((L * θ k - μ) * θ k / 2) * ‖apmcAnchor θ x k - xStar‖ ^ 2 +
        L * θ k * Real.sqrt (2 * ε k / L) * ‖apmcAnchor θ x (k + 1) - xStar‖ at hraw
    rw [hθ_eq k, show (L * θ₀ - μ) * θ₀ / 2 = (1 - θ₀) * (μ / 2) by
        calc (L * θ₀ - μ) * θ₀ / 2 = (L * θ₀ ^ 2 - μ * θ₀) / 2 := by ring
          _ = (1 - θ₀) * (μ / 2) := by rw [hLθ_sq]; ring,
      show L * θ₀ ^ 2 / 2 = μ / 2 by rw [hLθ_sq]] at hraw
    have hrhs_k : ((1 - θ₀) * smoothLagGap f xStar lamStar (x k) +
        (ϑ k / (2 * β₀)) * ‖(β₀ * (1 - θ₀) / ϑ k) • (P * x k) - lamStar‖ ^ 2 +
        (1 - θ₀) * (μ / 2) * ‖apmcAnchor θ x k - xStar‖ ^ 2) / p = E k := by
      cases k with
      | zero =>
        dsimp [E, p]
        rw [hϑ_eq 0, pow_one, apmcAnchor_zero, mul_div_cancel_right₀ β₀ h1θ₀_pos.ne']
        field_simp [h1θ₀_pos.ne']
      | succ k' =>
        dsimp [E, p]
        have hϑ_succ : ϑ (k' + 1) = (1 - θ₀) * ϑ k' := by rw [hϑ_eq (k' + 1), hϑ_eq k', pow_succ']
        have hϑk'_ne : ϑ k' ≠ 0 := by rw [hϑ_eq]; exact (pow_pos h1θ₀_pos _).ne'
        have hc_succ : β₀ * (1 - θ₀) / ϑ (k' + 1) = β₀ / ϑ k' := by
          rw [hϑ_succ]; field_simp [h1θ₀_pos.ne', hϑk'_ne]
        rw [hc_succ, hϑ_succ, pow_succ' (1 - θ₀) (k' + 1)]
        field_simp [h1θ₀_pos.ne']
    have hdiv := div_le_div_of_nonneg_right hraw hp_pos.le
    have hcross_le : L * θ₀ * Real.sqrt (2 * ε k / L) * ‖apmcAnchor θ x (k + 1) - xStar‖ / p ≤
        α (k + 1) * v (k + 1) := by
      dsimp [α, v]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
      change _ ≤ 2 * Real.sqrt (ε k / p) * Real.sqrt (E (k + 1))
      have h1 : Real.sqrt (2 * ε k / L) ^ 2 = 2 * ε k / L :=
        Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two (hε_nn k hk)) hL.le)
      have h2 : Real.sqrt (ε k / p) ^ 2 = ε k / p :=
        Real.sq_sqrt (div_nonneg (hε_nn k hk) hp_pos.le)
      have h3 : Real.sqrt (E (k + 1)) ^ 2 = E (k + 1) := Real.sq_sqrt (hE_nn (k + 1))
      have hw_le_E : (μ / 2) * ‖apmcAnchor θ x (k + 1) - xStar‖ ^ 2 / p ≤ E (k + 1) := by
        dsimp only [E]
        refine div_le_div_of_nonneg_right ?_ hp_pos.le
        have hgap := smoothLagGap_nonneg hkkt (x (k + 1))
        have hdual : 0 ≤ (ϑ k / (2 * β₀)) * ‖(β₀ / ϑ k) • (P * x (k + 1)) - lamStar‖ ^ 2 := by
          positivity
        linarith
      refine le_of_sq_le_sq ?_ (by positivity)
      have hlhs_sq : (L * θ₀ * Real.sqrt (2 * ε k / L) * ‖apmcAnchor θ x (k + 1) - xStar‖ / p) ^ 2 =
          4 * (ε k / p) * ((μ / 2) * ‖apmcAnchor θ x (k + 1) - xStar‖ ^ 2 / p) := by
        have hL2 : L ^ 2 * θ₀ ^ 2 = L * μ := by rw [← hLθ_sq]; ring
        calc (L * θ₀ * Real.sqrt (2 * ε k / L) * ‖apmcAnchor θ x (k + 1) - xStar‖ / p) ^ 2
            = L ^ 2 * θ₀ ^ 2 * (Real.sqrt (2 * ε k / L) ^ 2) *
                ‖apmcAnchor θ x (k + 1) - xStar‖ ^ 2 / p ^ 2 := by ring
          _ = L * μ * (2 * ε k / L) * ‖apmcAnchor θ x (k + 1) - xStar‖ ^ 2 / p ^ 2 := by
                rw [hL2, h1]
          _ = 4 * (ε k / p) * ((μ / 2) * ‖apmcAnchor θ x (k + 1) - xStar‖ ^ 2 / p) := by
                field_simp [hL.ne', hp_pos.ne']; ring
      have hrhs_sq : (2 * Real.sqrt (ε k / p) * Real.sqrt (E (k + 1))) ^ 2 =
          4 * (ε k / p) * E (k + 1) := by
        calc (2 * Real.sqrt (ε k / p) * Real.sqrt (E (k + 1))) ^ 2
            = 4 * (Real.sqrt (ε k / p) ^ 2) * (Real.sqrt (E (k + 1)) ^ 2) := by ring
          _ = 4 * (ε k / p) * E (k + 1) := by rw [h2, h3]
      rw [hlhs_sq, hrhs_sq]
      exact mul_le_mul_of_nonneg_left hw_le_E
        (mul_nonneg (by norm_num) (div_nonneg (hε_nn k hk) hp_pos.le))
    have hrhs_split : ((1 - θ₀) * smoothLagGap f xStar lamStar (x k) +
        (ϑ k / (2 * β₀)) * ‖(β₀ * (1 - θ₀) / ϑ k) • (P * x k) - lamStar‖ ^ 2 + ε k +
        (1 - θ₀) * (μ / 2) * ‖apmcAnchor θ x k - xStar‖ ^ 2 +
        L * θ₀ * Real.sqrt (2 * ε k / L) * ‖apmcAnchor θ x (k + 1) - xStar‖) / p =
        E k + ε k / p +
          L * θ₀ * Real.sqrt (2 * ε k / L) * ‖apmcAnchor θ x (k + 1) - xStar‖ / p := by
      rw [← hrhs_k]; ring
    change E (k + 1) ≤ _ at hdiv
    linarith
  have hrec : ∀ j ≤ K + 1, v j ^ 2 ≤ s j + ∑ i ∈ Finset.Icc 1 j, α i * v i := by
    intro j hj
    dsimp [v]; rw [Real.sq_sqrt (hE_nn j)]
    induction j with
    | zero => simp [s]
    | succ j ih =>
      have hjK : j ≤ K := Nat.le_of_succ_le_succ hj
      have hih := ih (Nat.le_of_succ_le hj)
      have hst := hstep_E j hjK
      have hs_succ : s (j + 1) = s j + ε j / (1 - θ₀) ^ (j + 1) := by
        dsimp only [s, E]
        rw [Finset.sum_range_succ, ite_eq_left_iff.mpr fun h ↦ absurd hjK h]
        ring
      rw [hs_succ, Finset.sum_Icc_succ_top (by omega : 1 ≤ j + 1)]; linarith
  have hslrb := schmidt_le_roux_bach_bound hs_mono hα_nn hv0_sq (K + 1) hrec
  set Sα := ∑ i ∈ Finset.Icc 1 (K + 1), α i
  have hE_le_sums : E (K + 1) ≤ Sα ^ 2 + 2 * s (K + 1) := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hslrb 2
    change Real.sqrt (E (K + 1)) ^ 2 ≤ _ at hsq
    rw [Real.sq_sqrt (hE_nn (K + 1))] at hsq
    set A := (1 / 2 : ℝ) * Sα
    have hs_nn : 0 ≤ s (K + 1) := by
      have h1 := hs_mono (Nat.zero_le (K + 1))
      linarith [sq_nonneg (v 0), hv0_sq]
    have htwo_sq : (A + Real.sqrt (A ^ 2 + s (K + 1))) ^ 2 ≤
        2 * A ^ 2 + 2 * (A ^ 2 + s (K + 1)) := by
      have hsq_rt : Real.sqrt (A ^ 2 + s (K + 1)) ^ 2 = A ^ 2 + s (K + 1) :=
        Real.sq_sqrt (by positivity)
      nlinarith [sq_nonneg (A - Real.sqrt (A ^ 2 + s (K + 1)))]
    linarith [show 4 * A ^ 2 = Sα ^ 2 by dsimp [A]; ring]
  set C₆ := apmcSCConst6 μ L β₀ τ f xStar lamStar (x 0)
  have hE_le_C6 : E (K + 1) ≤ C₆ := by
    have hSα_eq : Sα = ∑ k ∈ Finset.range (K + 1), 2 * Real.sqrt (ε k / (1 - θ₀) ^ (k + 1)) := by
      dsimp [Sα]; rw [sum_Icc_one_eq_sum_range]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp [α]; exact ite_eq_left_iff.mpr fun h ↦ absurd hkK h
    have hs_eq : s (K + 1) = E 0 + ∑ k ∈ Finset.range (K + 1), ε k / (1 - θ₀) ^ (k + 1) := by
      dsimp [s]; congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact ite_eq_left_iff.mpr fun h ↦ absurd hkK h
    have hgeom18 := sc_error_geom_sums_le hθ₀_pos hθ₀_lt1 hτ0 hτ1 hτθ hε_le
    have hC6_eq : C₆ = 18 / (τ ^ 2 * θ₀ ^ 2) + 2 * E 0 := by
      dsimp [C₆, E, θ₀]; rw [apmcSCConst6_def]; ring
    rw [hSα_eq, hs_eq] at hE_le_sums
    linarith [hE_le_sums, hgeom18, hC6_eq]
  set ϑK := (1 - θ₀) ^ (K + 1)
  have hϑK_pos : 0 < ϑK := pow_pos h1θ₀_pos (K + 1)
  have hnum_le : smoothLagGap f xStar lamStar (x (K + 1)) +
      (ϑK / (2 * β₀)) * ‖(β₀ / ϑK) • (P * x (K + 1)) - lamStar‖ ^ 2 +
      (μ / 2) * ‖apmcAnchor θ x (K + 1) - xStar‖ ^ 2 ≤ C₆ * ϑK := by
    have h1 := mul_le_mul_of_nonneg_right hE_le_C6 hϑK_pos.le
    dsimp [E] at h1; rwa [div_mul_cancel₀ _ hϑK_pos.ne', hϑ_eq K] at h1
  have hgap_nn := smoothLagGap_nonneg hkkt (x (K + 1))
  have hw_nn : 0 ≤ (μ / 2) * ‖apmcAnchor θ x (K + 1) - xStar‖ ^ 2 := by positivity
  have hdual_nn : 0 ≤ (ϑK / (2 * β₀)) * ‖(β₀ / ϑK) • (P * x (K + 1)) - lamStar‖ ^ 2 := by
    positivity
  set C₃ := apmcSCConst3 μ L β₀ τ f xStar lamStar (x 0)
  have hbd2 : ‖P * x (K + 1)‖ ≤ C₃ * ϑK := by
    have h1 : (ϑK / (2 * β₀)) * ‖(β₀ / ϑK) • (P * x (K + 1)) - lamStar‖ ^ 2 ≤ C₆ * ϑK := by
      linarith
    have h2 : ‖(β₀ / ϑK) • (P * x (K + 1)) - lamStar‖ ^ 2 ≤ 2 * β₀ * C₆ := by
      have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * β₀ / ϑK by positivity)
      have hid1 : (2 * β₀ / ϑK) *
          ((ϑK / (2 * β₀)) * ‖(β₀ / ϑK) • (P * x (K + 1)) - lamStar‖ ^ 2) =
          ‖(β₀ / ϑK) • (P * x (K + 1)) - lamStar‖ ^ 2 := by field_simp [hβ₀.ne', hϑK_pos.ne']
      have hid2 : (2 * β₀ / ϑK) * (C₆ * ϑK) = 2 * β₀ * C₆ := by field_simp [hϑK_pos.ne']
      rwa [hid1, hid2] at hmul
    have hrt := Real.le_sqrt_of_sq_le h2
    have htri : (β₀ / ϑK) * ‖P * x (K + 1)‖ ≤ Real.sqrt (2 * β₀ * C₆) + ‖lamStar‖ := by
      have hns : (β₀ / ϑK) * ‖P * x (K + 1)‖ = ‖(β₀ / ϑK) • (P * x (K + 1))‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hadd := norm_add_le ((β₀ / ϑK) • (P * x (K + 1)) - lamStar) lamStar
      rw [sub_add_cancel] at hadd; linarith
    have hmul := mul_le_mul_of_nonneg_left htri (show 0 ≤ ϑK / β₀ by positivity)
    have hid1 : (ϑK / β₀) * ((β₀ / ϑK) * ‖P * x (K + 1)‖) = ‖P * x (K + 1)‖ := by
      field_simp [hβ₀.ne', hϑK_pos.ne']
    have hid2 : (ϑK / β₀) * (Real.sqrt (2 * β₀ * C₆) + ‖lamStar‖) = C₃ * ϑK := by
      dsimp only [C₃, C₆]; rw [apmcSCConst3_def]; ring
    rwa [hid1, hid2] at hmul
  set C₂ := apmcSCConst2 μ L β₀ τ f xStar lamStar (x 0)
  have hbd1 : aggSmoothObj f (x (K + 1)) - aggSmoothObj f xStar ≤ C₂ * ϑK := by
    have hgap_le : aggSmoothObj f (x (K + 1)) - aggSmoothObj f xStar +
        ⟪lamStar, P * x (K + 1)⟫_ℝ ≤ C₆ * ϑK := by
      have h1 : smoothLagGap f xStar lamStar (x (K + 1)) ≤ C₆ * ϑK := by linarith
      rwa [smoothLagGap_def] at h1
    have hcs : -⟪lamStar, P * x (K + 1)⟫_ℝ ≤ ‖lamStar‖ * (C₃ * ϑK) := by
      have h1 := neg_le_of_abs_le (abs_real_inner_le_norm lamStar (P * x (K + 1)))
      have h2 := mul_le_mul_of_nonneg_left hbd2 (norm_nonneg lamStar)
      linarith
    have hC2_mul : C₂ * ϑK = C₆ * ϑK + ‖lamStar‖ * (C₃ * ϑK) := by
      dsimp only [C₂, C₆, C₃]; rw [apmcSCConst2_def]; ring
    linarith
  set C₄ := apmcSCConst4 μ L β₀ τ f xStar lamStar (x 0)
  have hbd3 : ‖x (K + 1) - xStar‖ ^ 2 ≤ C₄ * ϑK := by
    have h1 : (μ / 2) * ‖x (K + 1) - xStar‖ ^ 2 ≤ C₆ * ϑK :=
      (half_mul_norm_sub_sq_le_smoothLagGap hfam hkkt (x (K + 1))).trans (by linarith)
    have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 / μ by positivity)
    have hid1 : (2 / μ) * ((μ / 2) * ‖x (K + 1) - xStar‖ ^ 2) = ‖x (K + 1) - xStar‖ ^ 2 := by
      field_simp [hμ.ne']
    have hid2 : (2 / μ) * (C₆ * ϑK) = C₄ * ϑK := by
      dsimp only [C₄, C₆]; rw [apmcSCConst4_def]; ring
    rwa [hid1, hid2] at hmul
  set C₅ := apmcSCConst5 μ L β₀ τ f g xStar lamStar (x 0)
  have hbd4 : aggSmoothObj f (consensusMat m (rowAvg (x (K + 1)))) - aggSmoothObj f xStar ≤
      C₅ * ϑK + (L * C₃ ^ 2 / 2) * (1 - θ₀) ^ (2 * K + 2) := by
    have htrans := aggSmoothObj_consensusMat_rowAvg_sub_le hfam hm xStar (x (K + 1))
    change aggSmoothObj f (consensusMat m (rowAvg (x (K + 1)))) - aggSmoothObj f xStar ≤
      (‖aggSmoothGrad g xStar‖ + L * ‖x (K + 1) - xStar‖) * ‖P * x (K + 1)‖ +
        (L / 2) * ‖P * x (K + 1)‖ ^ 2 +
        (aggSmoothObj f (x (K + 1)) - aggSmoothObj f xStar) at htrans
    have hϑK_le1 : ϑK ≤ 1 := pow_le_one₀ h1θ₀_pos.le (by linarith)
    have hC6_nn : 0 ≤ C₆ := (hE_nn (K + 1)).trans hE_le_C6
    have hC4_nn : 0 ≤ C₄ := by
      have : C₄ = 2 * C₆ / μ := apmcSCConst4_def μ L β₀ τ f xStar lamStar (x 0)
      rw [this]; positivity
    have hx_dist : ‖x (K + 1) - xStar‖ ≤ Real.sqrt C₄ :=
      Real.le_sqrt_of_sq_le (hbd3.trans (mul_le_of_le_one_right hC4_nn hϑK_le1))
    have hlin_term : (‖aggSmoothGrad g xStar‖ + L * ‖x (K + 1) - xStar‖) * ‖P * x (K + 1)‖ ≤
        (‖aggSmoothGrad g xStar‖ + L * Real.sqrt C₄) * (C₃ * ϑK) :=
      mul_le_mul (by linarith [mul_le_mul_of_nonneg_left hx_dist hL.le]) hbd2
        (norm_nonneg _) (by positivity)
    have hquad_term : (L / 2) * ‖P * x (K + 1)‖ ^ 2 ≤
        (L * C₃ ^ 2 / 2) * (1 - θ₀) ^ (2 * K + 2) := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hbd2 2
      have hpow2 : (C₃ * ϑK) ^ 2 = C₃ ^ 2 * (1 - θ₀) ^ (2 * K + 2) := by
        dsimp [ϑK]; rw [mul_pow, ← pow_mul]; congr 2; omega
      rw [hpow2] at hsq
      linarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ L / 2 by positivity)]
    have hC5_mul : C₅ * ϑK =
        (‖aggSmoothGrad g xStar‖ + L * Real.sqrt C₄) * (C₃ * ϑK) + C₂ * ϑK := by
      dsimp only [C₅, C₄, C₃, C₂]; rw [apmcSCConst5_def]; ring
    linarith
  exact ⟨hbd1, hbd2, hbd3, hbd4⟩

/-- Theorem 4 (`APM.tex:1121–1132`), global-minimizer specialization:
specializes `apmc_stronglyConvex_outer_bounds` to a global minimizer `xStar₀` of
`u ↦ ∑ i, f i u`, using the canonical consensus KKT multiplier
`lamStar = -aggSmoothGrad g (consensusMat m xStar₀)`. -/
theorem apmc_stronglyConvex_outer_bounds_of_isMinOn {m n : ℕ} {μ L β₀ τ : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfam : IsSmoothStronglyConvexFamily μ L f g)
    (hm : 0 < m) (hμ : 0 < μ) (hμL : μ < L) (hβ₀ : 0 < β₀)
    (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {xStar₀ : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (fun u ↦ ∑ i, f i u) Set.univ xStar₀)
    {θ ϑ ε : ℕ → ℝ} {x : ℕ → Matrix (Fin m) (Fin n) ℝ} {K : ℕ}
    (hθ_eq : ∀ k, θ k = Real.sqrt (μ / L))
    (hϑ_eq : ∀ k, ϑ k = (1 - Real.sqrt (μ / L)) ^ (k + 1))
    (hinex : IsInexactAPMCSeq μ L β₀ g θ ϑ ε x K)
    (hε_le : ∀ k ≤ K, ε k ≤ (1 - (1 + τ) * Real.sqrt (μ / L)) ^ (k + 1)) :
    let xStar := consensusMat m xStar₀
    let lamStar := -aggSmoothGrad g xStar
    let θ₀ := Real.sqrt (μ / L)
    let C₂ := apmcSCConst2 μ L β₀ τ f xStar lamStar (x 0)
    let C₃ := apmcSCConst3 μ L β₀ τ f xStar lamStar (x 0)
    let C₄ := apmcSCConst4 μ L β₀ τ f xStar lamStar (x 0)
    let C₅ := apmcSCConst5 μ L β₀ τ f g xStar lamStar (x 0)
    let P := Matrix.consensusProjMatrix (Fin m)
    aggSmoothObj f (x (K + 1)) - aggSmoothObj f xStar ≤ C₂ * (1 - θ₀) ^ (K + 1) ∧
      ‖P * x (K + 1)‖ ≤ C₃ * (1 - θ₀) ^ (K + 1) ∧
      ‖x (K + 1) - xStar‖ ^ 2 ≤ C₄ * (1 - θ₀) ^ (K + 1) ∧
      aggSmoothObj f (consensusMat m (rowAvg (x (K + 1)))) - aggSmoothObj f xStar ≤
        C₅ * (1 - θ₀) ^ (K + 1) + (L * C₃ ^ 2 / 2) * (1 - θ₀) ^ (2 * K + 2) :=
  apmc_stronglyConvex_outer_bounds hfam hm hμ hμL hβ₀ hτ0 hτ1
    (isMatrixKKTPair_neg_aggSmoothGrad_consensusProj hfam hmin) hθ_eq hϑ_eq hinex hε_le

end StronglyConvexOuter

end Papers.arxiv_1810_01053
