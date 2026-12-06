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

public import Papers.arxiv_1810_01053.SmoothScalarSOS

/-!
# Smooth-Convex Cocoercivity and Initial-Step Non-Strongly Convex Lyapunov Bounds

Establishes the Baillon–Haddad function-value cocoercivity inequality for smooth convex aggregate
objectives, defines the rescaled outer-loop Lyapunov energy `nsLyapunov` for smooth non-strongly
convex consensus optimization (`μ = 0`), and proves sharp initial bounds at steps `k = 1` and
`k = 2` via orthogonal consensus-subspace decomposition and the scalar sum-of-squares certificates
from `SmoothScalarSOS`, supporting the outer-loop analysis of `APM.tex` (Huan Li, Cong Fang,
Wotao Yin, and Zhouchen Lin, *Decentralized Accelerated Gradient Methods With Increasing Penalty
Parameters*, arXiv:1810.01053).

## Main declarations

- **Smooth-convex cocoercivity**: `aggSmoothObj_cocoercive_le`.
- **Non-strongly convex rescaled Lyapunov energy**:
  `nsLyapunov`, `nsLyapunov_def`, `nsLyapunov_zero`, `nsLyapunov_succ`.
- **Exact initial-step Lyapunov bounds (`k = 1, 2`)**:
  `nsLyapunov_one_le`, `nsLyapunov_two_le`.

## Source correspondence

Read against `APM.tex`:
- Rescaled outer-loop Lyapunov sequence and initial-step energy bounds in the proof of Theorem 5
  (lines 1180–1226):
  `aggSmoothObj_cocoercive_le`, `nsLyapunov`, `nsLyapunov_one_le`, `nsLyapunov_two_le`.
-/

public section

noncomputable section

open Optimization Set
open scoped Matrix MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_1810_01053

/-! ### 1. Smooth-Convex Cocoercivity and Consensus-Orthogonal Matrix Decomposition -/

section CocoercivityAndDecomp

private lemma frobenius_inner_smul_left' {m n : ℕ} (c : ℝ) (x y : Matrix (Fin m) (Fin n) ℝ) :
    ⟪c • x, y⟫_ℝ = c * ⟪x, y⟫_ℝ := by
  rw [← matrixPiLpEquiv_inner, map_smul, real_inner_smul_left, matrixPiLpEquiv_inner]

private lemma frobenius_inner_smul_right' {m n : ℕ} (c : ℝ) (x y : Matrix (Fin m) (Fin n) ℝ) :
    ⟪x, c • y⟫_ℝ = c * ⟪x, y⟫_ℝ := by
  rw [← matrixPiLpEquiv_inner, map_smul, real_inner_smul_right, matrixPiLpEquiv_inner]

/-- Smooth-convex Baillon–Haddad function-value cocoercivity inequality: for `0 < L` and
`IsSmoothStronglyConvexFamily 0 L f g`,
`f(v) - f(u) ≤ ⟪∇f(v), v - u⟫_ℝ - (1 / (2 * L)) * ‖∇f(u) - ∇f(v)‖²`. -/
theorem aggSmoothObj_cocoercive_le {m n : ℕ} {L : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfam : IsSmoothStronglyConvexFamily 0 L f g) (hL : 0 < L)
    (u v : Matrix (Fin m) (Fin n) ℝ) :
    aggSmoothObj f v - aggSmoothObj f u ≤
      ⟪aggSmoothGrad g v, v - u⟫_ℝ -
        (1 / (2 * L)) * ‖aggSmoothGrad g u - aggSmoothGrad g v‖ ^ 2 := by
  set dg := aggSmoothGrad g u - aggSmoothGrad g v
  set w := u - L⁻¹ • dg
  have hup := aggSmoothObj_tangent_upper_bound hfam u w
  have hlow := aggSmoothObj_tangent_lower_bound hfam v w
  have hwu : w - u = -(L⁻¹ • dg) := by dsimp [w]; abel
  have hwv : w - v = -(v - u) - L⁻¹ • dg := by dsimp [w]; abel
  rw [hwu, inner_neg_right, frobenius_inner_smul_right', norm_neg, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hL.le), mul_pow] at hup
  rw [hwv, inner_sub_right, inner_neg_right, frobenius_inner_smul_right'] at hlow
  have hdg : -L⁻¹ * ⟪aggSmoothGrad g u, dg⟫_ℝ + L⁻¹ * ⟪aggSmoothGrad g v, dg⟫_ℝ =
      -L⁻¹ * ‖dg‖ ^ 2 := by
    have h1 : ⟪aggSmoothGrad g u, dg⟫_ℝ - ⟪aggSmoothGrad g v, dg⟫_ℝ = ‖dg‖ ^ 2 := by
      rw [← inner_sub_left, show aggSmoothGrad g u - aggSmoothGrad g v = dg from rfl,
        real_inner_self_eq_norm_sq]
    linarith [congrArg (L⁻¹ * ·) h1]
  have hquad : -L⁻¹ * ‖dg‖ ^ 2 + (L / 2) * ((L⁻¹) ^ 2 * ‖dg‖ ^ 2) =
      -(1 / (2 * L)) * ‖dg‖ ^ 2 := by
    field_simp [hL.ne']; ring
  linarith

private def cPart {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  M - Matrix.consensusProjMatrix (Fin m) * M

private def pPart {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.consensusProjMatrix (Fin m) * M

private lemma frobenius_inner_eq_sum_cp {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    ⟪A, B⟫_ℝ = ∑ i : Fin m, ∑ j : Fin n,
      (cPart A i j * cPart B i j + pPart A i j * pPart B i j) := by
  have horth1 : ⟪cPart A, pPart B⟫_ℝ = 0 := by
    dsimp [cPart, pPart]
    rw [real_inner_comm, frobenius_inner_mul_matrix_left, Matrix.transpose_consensusProjMatrix,
      Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.consensusProjMatrix_mul_self, sub_self,
      inner_zero_right]
  have horth2 : ⟪pPart A, cPart B⟫_ℝ = 0 := by
    dsimp [cPart, pPart]
    rw [frobenius_inner_mul_matrix_left, Matrix.transpose_consensusProjMatrix,
      Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.consensusProjMatrix_mul_self, sub_self,
      inner_zero_right]
  have hA : A = cPart A + pPart A := by dsimp [cPart, pPart]; abel
  have hB : B = cPart B + pPart B := by dsimp [cPart, pPart]; abel
  calc ⟪A, B⟫_ℝ
      = ⟪cPart A + pPart A, cPart B + pPart B⟫_ℝ := by rw [← hA, ← hB]
    _ = ⟪cPart A, cPart B⟫_ℝ + ⟪pPart A, pPart B⟫_ℝ := by
        rw [inner_add_left, inner_add_right, inner_add_right, horth1, horth2]; ring
    _ = ∑ i : Fin m, ∑ j : Fin n,
          (cPart A i j * cPart B i j + pPart A i j * pPart B i j) := by
        rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
        simp_rw [← Finset.sum_add_distrib]

private lemma frobenius_norm_sq_eq_sum_cp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, (cPart A i j ^ 2 + pPart A i j ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_sum_cp]
  simp_rw [sq]

private lemma cPart_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    cPart (A + B) = cPart A + cPart B := by
  dsimp [cPart]; rw [Matrix.mul_add]; abel

private lemma cPart_sub {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    cPart (A - B) = cPart A - cPart B := by
  dsimp [cPart]; rw [Matrix.mul_sub]; abel

private lemma cPart_smul {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    cPart (c • A) = c • cPart A := by
  dsimp [cPart]; rw [Matrix.mul_smul, smul_sub]

private lemma cPart_mul_P {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    cPart (Matrix.consensusProjMatrix (Fin m) * A) = 0 := by
  dsimp [cPart]; rw [← Matrix.mul_assoc, Matrix.consensusProjMatrix_mul_self, sub_self]

private lemma pPart_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    pPart (A + B) = pPart A + pPart B := by
  dsimp [pPart]; rw [Matrix.mul_add]

private lemma pPart_sub {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    pPart (A - B) = pPart A - pPart B := by
  dsimp [pPart]; rw [Matrix.mul_sub]

private lemma pPart_smul {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    pPart (c • A) = c • pPart A := by
  dsimp [pPart]; rw [Matrix.mul_smul]

private lemma pPart_mul_P {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    pPart (Matrix.consensusProjMatrix (Fin m) * A) = pPart A := by
  dsimp [pPart]; rw [← Matrix.mul_assoc, Matrix.consensusProjMatrix_mul_self]

private lemma pPart_consensusMat {m n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    pPart (consensusMat m u) = 0 :=
  consensusProjMatrix_mul_consensusMat u

private lemma cPart_aggSmoothGrad_eq_zero_of_isMinOn {m n : ℕ} {L : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfam : IsSmoothStronglyConvexFamily 0 L f g)
    {xStar₀ : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (fun u ↦ ∑ i, f i u) Set.univ xStar₀) :
    cPart (aggSmoothGrad g (consensusMat m xStar₀)) = 0 := by
  set xStar := consensusMat m xStar₀
  set P := Matrix.consensusProjMatrix (Fin m)
  have hkkt := isMatrixKKTPair_neg_aggSmoothGrad_consensusProj hfam hmin
  set v := cPart (aggSmoothGrad g xStar)
  have hL_nn : 0 ≤ L := hfam.2.1
  set t : ℝ := (L + 1)⁻¹
  have ht_pos : 0 < t := inv_pos.mpr (by linarith)
  have hmin_kkt := hkkt.2 (xStar - t • v)
  have hup := aggSmoothObj_tangent_upper_bound hfam xStar (xStar - t • v)
  rw [show (xStar - t • v) - xStar = -(t • v) by abel, norm_neg, norm_smul,
    Real.norm_of_nonneg ht_pos.le] at hup
  have hP_sub : ⟪-aggSmoothGrad g xStar, P * (xStar - t • v)⟫_ℝ =
      ⟪-P * aggSmoothGrad g xStar, -(t • v)⟫_ℝ := by
    rw [Matrix.mul_sub, hkkt.1, zero_sub, ← Matrix.mul_neg, Matrix.neg_mul, inner_neg_left,
      inner_neg_left, real_inner_comm, frobenius_inner_mul_matrix_left,
      Matrix.transpose_consensusProjMatrix, real_inner_comm]
  have hsum_inner : ⟪aggSmoothGrad g xStar, -(t • v)⟫_ℝ +
      ⟪-P * aggSmoothGrad g xStar, -(t • v)⟫_ℝ = -t * ‖v‖ ^ 2 := by
    rw [← inner_add_left, show aggSmoothGrad g xStar + -P * aggSmoothGrad g xStar = v by
        dsimp [v, cPart]; ext i j; simp [Matrix.sub_apply, Matrix.add_apply]; ring,
      inner_neg_right, frobenius_inner_smul_right', real_inner_self_eq_norm_sq]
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

end CocoercivityAndDecomp

/-! ### 2. Non-Strongly Convex Rescaled Lyapunov Energy and Initial-Step Bounds -/

section InitialLyapunov

/-- Rescaled outer-loop Lyapunov energy sequence for non-strongly convex smooth consensus
optimization (`μ = 0`). -/
def nsLyapunov {m n : ℕ} (L β₀ : ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar lamStar : Matrix (Fin m) (Fin n) ℝ)
    (θ ϑ : ℕ → ℝ) (x : ℕ → Matrix (Fin m) (Fin n) ℝ) : ℕ → ℝ
  | 0 => (1 / (2 * β₀)) * ‖lamStar‖ ^ 2 + (L / 2) * ‖x 0 - xStar‖ ^ 2
  | k + 1 =>
    smoothLagGap f xStar lamStar (x (k + 1)) / θ k ^ 2 +
      (1 / (2 * β₀)) * ‖(β₀ / ϑ k) • (Matrix.consensusProjMatrix (Fin m) * x (k + 1)) -
        lamStar‖ ^ 2 +
      (L / 2) * ‖apmcAnchor θ x (k + 1) - xStar‖ ^ 2

/-- Recursive characterization of `nsLyapunov`. -/
theorem nsLyapunov_def {m n : ℕ} (L β₀ : ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar lamStar : Matrix (Fin m) (Fin n) ℝ)
    (θ ϑ : ℕ → ℝ) (x : ℕ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    nsLyapunov L β₀ f xStar lamStar θ ϑ x k =
      Nat.casesOn k
        ((1 / (2 * β₀)) * ‖lamStar‖ ^ 2 + (L / 2) * ‖x 0 - xStar‖ ^ 2)
        (fun j ↦ smoothLagGap f xStar lamStar (x (j + 1)) / θ j ^ 2 +
          (1 / (2 * β₀)) * ‖(β₀ / ϑ j) • (Matrix.consensusProjMatrix (Fin m) * x (j + 1)) -
            lamStar‖ ^ 2 +
          (L / 2) * ‖apmcAnchor θ x (j + 1) - xStar‖ ^ 2) := by
  cases k <;> rfl

@[simp, grind =]
theorem nsLyapunov_zero {m n : ℕ} (L β₀ : ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar lamStar : Matrix (Fin m) (Fin n) ℝ)
    (θ ϑ : ℕ → ℝ) (x : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    nsLyapunov L β₀ f xStar lamStar θ ϑ x 0 =
      (1 / (2 * β₀)) * ‖lamStar‖ ^ 2 + (L / 2) * ‖x 0 - xStar‖ ^ 2 := by rfl

@[simp, grind =]
theorem nsLyapunov_succ {m n : ℕ} (L β₀ : ℝ)
    (f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar lamStar : Matrix (Fin m) (Fin n) ℝ)
    (θ ϑ : ℕ → ℝ) (x : ℕ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    nsLyapunov L β₀ f xStar lamStar θ ϑ x (k + 1) =
      smoothLagGap f xStar lamStar (x (k + 1)) / θ k ^ 2 +
        (1 / (2 * β₀)) * ‖(β₀ / ϑ k) • (Matrix.consensusProjMatrix (Fin m) * x (k + 1)) -
          lamStar‖ ^ 2 +
        (L / 2) * ‖apmcAnchor θ x (k + 1) - xStar‖ ^ 2 := by rfl

/-- Step-one Lyapunov energy bound (`k = 1`): when `θ 0 = 1`, `ϑ 0 = 1`, and `ε₀ ≤ 1`,
`nsLyapunov L β₀ f xStar lamStar θ ϑ x 1 ≤ 4 + ‖∇f(x^*)‖² / β₀ + L * ‖x 0 - x^*‖²`. -/
theorem nsLyapunov_one_le {m n : ℕ} {L β₀ : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfam : IsSmoothStronglyConvexFamily 0 L f g)
    (hm : 0 < m) (hL : 0 < L) (hβ₀ : 0 < β₀)
    {xStar₀ : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (fun u ↦ ∑ i, f i u) Set.univ xStar₀)
    {θ ϑ : ℕ → ℝ} {x : ℕ → Matrix (Fin m) (Fin n) ℝ} {ε₀ : ℝ}
    (hθ0 : θ 0 = 1) (hϑ0 : ϑ 0 = 1) (hε0 : ε₀ ≤ 1)
    (hinex0 : ∀ x',
      consensusProxObj L β₀ (ϑ 0) (apmcGradStep L g (apmcExtrap 0 L θ x 0)) (x 1) ≤
        consensusProxObj L β₀ (ϑ 0) (apmcGradStep L g (apmcExtrap 0 L θ x 0)) x' + ε₀) :
    let xStar := consensusMat m xStar₀
    let lamStar := -aggSmoothGrad g xStar
    nsLyapunov L β₀ f xStar lamStar θ ϑ x 1 ≤
      4 + ‖aggSmoothGrad g xStar‖ ^ 2 / β₀ + L * ‖x 0 - xStar‖ ^ 2 := by
  dsimp only
  set xStar := consensusMat m xStar₀
  set lamStar := -aggSmoothGrad g xStar
  set P := Matrix.consensusProjMatrix (Fin m)
  have hkkt := isMatrixKKTPair_neg_aggSmoothGrad_consensusProj hfam hmin
  obtain ⟨hδ_en, hstep⟩ := apmc_lyapunov_step_split hfam hm hL hL hβ₀ hkkt
    (k := 0) (by rw [hθ0]; exact zero_lt_one) (by rw [hθ0])
    (by rw [hθ0, zero_div]; exact zero_le_one) (by rw [hϑ0]; exact zero_lt_one)
    (fun j hj ↦ by cases hj) hinex0
  rw [nsLyapunov_succ]
  rw [hϑ0, mul_one] at hδ_en
  rw [hθ0, hϑ0] at hstep ⊢
  set δ := consensusProxExact L β₀ 1 (apmcGradStep L g (apmcExtrap 0 L θ x 0)) - x 1
  simp only [one_pow, div_one, sub_self, mul_zero, zero_mul, zero_add, zero_smul, zero_sub,
    norm_neg, mul_one, sub_zero, apmcAnchor_zero] at hstep ⊢
  set A := smoothLagGap f xStar lamStar (x 1) + (1 / (2 * β₀)) * ‖β₀ • (P * x 1) - lamStar‖ ^ 2
  have hA_nn : 0 ≤ A := by
    have := smoothLagGap_nonneg hkkt (x 1)
    positivity
  set W1 := ‖apmcAnchor θ x 1 - xStar‖
  have hpp : L * ‖δ‖ * W1 - (L / 4) * W1 ^ 2 ≤ L * ‖δ‖ ^ 2 := by
    have hsq : 0 ≤ L * (‖δ‖ - W1 / 2) ^ 2 := by positivity
    linarith [show L * (‖δ‖ - W1 / 2) ^ 2 =
      L * ‖δ‖ ^ 2 - (L * ‖δ‖ * W1 - (L / 4) * W1 ^ 2) by ring]
  have hhalf : (1 / 2) * (A + (L / 2) * W1 ^ 2) ≤
      (1 / (2 * β₀)) * ‖aggSmoothGrad g xStar‖ ^ 2 + (L / 2) * ‖x 0 - xStar‖ ^ 2 +
        (β₀ / 2) * ‖P * δ‖ ^ 2 + L * ‖δ‖ ^ 2 := by
    change A + (L / 2) * W1 ^ 2 ≤ _ at hstep
    linarith
  have herr : (β₀ / 2) * ‖P * δ‖ ^ 2 + L * ‖δ‖ ^ 2 ≤ 2 := by
    have : 0 ≤ (β₀ / 2) * ‖P * δ‖ ^ 2 := by positivity
    linarith
  linarith [show 2 * ((1 / (2 * β₀)) * ‖aggSmoothGrad g xStar‖ ^ 2) =
    ‖aggSmoothGrad g xStar‖ ^ 2 / β₀ by ring]

/-- Step-two Lyapunov energy bound (`k = 2`): under Nesterov weights with `ε 0 ≤ 1` and
`ε 1 ≤ 1 / 64`,
`nsLyapunov L β₀ f xStar lamStar θ ϑ x 2 ≤ (9 / 10) * (‖∇f(x^*)‖² / β₀ + L * ‖x 0 - x^*‖²) +
77 / 20`. -/
theorem nsLyapunov_two_le {m n : ℕ} {L β₀ : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hfam : IsSmoothStronglyConvexFamily 0 L f g)
    (hm : 0 < m) (hL : 0 < L) (hβ₀ : 0 < β₀)
    {xStar₀ : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (fun u ↦ ∑ i, f i u) Set.univ xStar₀)
    {θ ϑ ε : ℕ → ℝ} {x : ℕ → Matrix (Fin m) (Fin n) ℝ}
    (hθ0 : θ 0 = 1) (hθ_pos : ∀ k, 0 < θ k)
    (hrec : ∀ k, (1 - θ (k + 1)) / θ (k + 1) ^ 2 = 1 / θ k ^ 2)
    (hϑ_eq : ∀ k, ϑ k = θ k ^ 2)
    (hinex : IsInexactAPMCSeq 0 L β₀ g θ ϑ ε x 1)
    (hε0 : ε 0 ≤ 1) (hε1 : ε 1 ≤ 1 / 64) :
    let xStar := consensusMat m xStar₀
    let lamStar := -aggSmoothGrad g xStar
    nsLyapunov L β₀ f xStar lamStar θ ϑ x 2 ≤
      (9 / 10 : ℝ) * (‖aggSmoothGrad g xStar‖ ^ 2 / β₀ + L * ‖x 0 - xStar‖ ^ 2) + 77 / 20 := by
  dsimp only
  have hinex' := isInexactAPMCSeq_iff.mp hinex
  set xStar := consensusMat m xStar₀
  set gStar := aggSmoothGrad g xStar
  set lamStar := -gStar
  set P := Matrix.consensusProjMatrix (Fin m)
  set s5 := Real.sqrt 5
  set t1 := (1 + s5) / 2
  have hs5 : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have ht1_pos : 0 < t1 := by dsimp [t1, s5]; positivity
  have ht1_sq : t1 ^ 2 = t1 + 1 := by dsimp [t1]; linear_combination (1 / 4 : ℝ) * hs5
  have hnes1 : TauCeti.nesterovWeight 1 = t1 := by
    rw [TauCeti.nesterovWeight_succ, TauCeti.nesterovWeight_zero]; norm_num [t1, s5]
  have hθ1 : θ 1 = t1⁻¹ := by
    rw [apmc_theta_eq_inv_nesterovWeight hθ0 hθ_pos hrec 1, hnes1]
  have hϑ0 : ϑ 0 = 1 := by rw [hϑ_eq 0, hθ0, one_pow]
  have hϑ0_pos : 0 < ϑ 0 := by rw [hϑ0]; exact zero_lt_one
  have hϑ1 : ϑ 1 = (t1 ^ 2)⁻¹ := by rw [hϑ_eq 1, hθ1, inv_pow]
  have hϑ1_pos : 0 < ϑ 1 := by rw [hϑ1]; positivity
  have hy0 : apmcExtrap 0 L θ x 0 = x 0 := apmcExtrap_zero 0 L θ x
  have hy1 : apmcExtrap 0 L θ x 1 = x 1 := by
    rw [apmcExtrap_succ, hθ0, sub_self, zero_div, mul_zero, zero_smul, add_zero]
  set xProx₀ := consensusProxExact L β₀ (ϑ 0) (apmcGradStep L g (apmcExtrap 0 L θ x 0))
  set xProx₁ := consensusProxExact L β₀ (ϑ 1) (apmcGradStep L g (apmcExtrap 0 L θ x 1))
  set d₀ := x 1 - xProx₀
  set d₁ := x 2 - xProx₁
  have hd0_en : (L / 2) * ‖d₀‖ ^ 2 + (β₀ / 2) * ‖P * d₀‖ ^ 2 ≤ ε 0 := by
    have hq := consensusProxObj_sub_consensusProxExact hm hL hβ₀ hϑ0_pos
      (apmcGradStep L g (apmcExtrap 0 L θ x 0)) (x 1)
    have hcoef0 : β₀ / (2 * ϑ 0) = β₀ / 2 := by rw [hϑ0, mul_one]
    rw [hcoef0] at hq
    linarith [hinex' 0 (by omega) xProx₀]
  have hd1_en : (L / 2) * ‖d₁‖ ^ 2 + (β₀ * t1 ^ 2 / 2) * ‖P * d₁‖ ^ 2 ≤ ε 1 := by
    have hq := consensusProxObj_sub_consensusProxExact hm hL hβ₀ hϑ1_pos
      (apmcGradStep L g (apmcExtrap 0 L θ x 1)) (x 2)
    have hcoef : β₀ / (2 * ϑ 1) = β₀ * t1 ^ 2 / 2 := by rw [hϑ1]; field_simp [ht1_pos.ne']
    rw [hcoef] at hq
    linarith [hinex' 1 le_rfl xProx₁]
  have hg0_mat : aggSmoothGrad g (x 0) = L • (x 0 - xProx₀) - β₀ • (P * xProx₀) := by
    have hopt := consensusProxExact_opt_eq hm hL hβ₀ hϑ0_pos
      (apmcGradStep L g (apmcExtrap 0 L θ x 0))
    change L • (xProx₀ - apmcGradStep L g (apmcExtrap 0 L θ x 0)) +
      (β₀ / ϑ 0) • (P * (P * xProx₀)) = 0 at hopt
    rw [hy0, apmcGradStep_def, hϑ0, div_one, ← Matrix.mul_assoc,
      Matrix.consensusProjMatrix_mul_self,
      show xProx₀ - (x 0 - L⁻¹ • aggSmoothGrad g (x 0)) =
        -(x 0 - xProx₀) + L⁻¹ • aggSmoothGrad g (x 0) by abel,
      smul_add, smul_neg, smul_smul, mul_inv_cancel₀ hL.ne', one_smul] at hopt
    ext i j
    have hij := congrArg (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M i j) hopt
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply] at hij ⊢
    linarith
  have hg1_mat : aggSmoothGrad g (x 1) = L • (x 1 - xProx₁) - (β₀ * t1 ^ 2) • (P * xProx₁) := by
    have hopt := consensusProxExact_opt_eq hm hL hβ₀ hϑ1_pos
      (apmcGradStep L g (apmcExtrap 0 L θ x 1))
    change L • (xProx₁ - apmcGradStep L g (apmcExtrap 0 L θ x 1)) +
      (β₀ / ϑ 1) • (P * (P * xProx₁)) = 0 at hopt
    have hcoef : β₀ / ϑ 1 = β₀ * t1 ^ 2 := by rw [hϑ1]; field_simp [ht1_pos.ne']
    rw [hy1, apmcGradStep_def, hcoef, ← Matrix.mul_assoc,
      Matrix.consensusProjMatrix_mul_self,
      show xProx₁ - (x 1 - L⁻¹ • aggSmoothGrad g (x 1)) =
        -(x 1 - xProx₁) + L⁻¹ • aggSmoothGrad g (x 1) by abel,
      smul_add, smul_neg, smul_smul, mul_inv_cancel₀ hL.ne', one_smul] at hopt
    ext i j
    have hij := congrArg (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M i j) hopt
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply] at hij ⊢
    linarith
  have hI1 := aggSmoothObj_cocoercive_le hfam hL xStar (x 0)
  have hI2 := aggSmoothObj_cocoercive_le hfam hL (x 0) (x 1)
  have hI3 := aggSmoothObj_cocoercive_le hfam hL xStar (x 1)
  have hI4 := aggSmoothObj_cocoercive_le hfam hL (x 1) xStar
  have hI5 := aggSmoothObj_tangent_upper_bound hfam (x 1) (x 2)
  have hF2_le : t1 ^ 2 * (aggSmoothObj f (x 2) - aggSmoothObj f xStar) ≤
      (9 / 5 : ℝ) * (⟪aggSmoothGrad g (x 0), x 0 - xStar⟫_ℝ -
          (1 / (2 * L)) * ‖gStar - aggSmoothGrad g (x 0)‖ ^ 2) +
        (9 / 5 : ℝ) * (⟪aggSmoothGrad g (x 1), x 1 - x 0⟫_ℝ -
          (1 / (2 * L)) * ‖aggSmoothGrad g (x 0) - aggSmoothGrad g (x 1)‖ ^ 2) +
        t1 * (⟪aggSmoothGrad g (x 1), x 1 - xStar⟫_ℝ -
          (1 / (2 * L)) * ‖gStar - aggSmoothGrad g (x 1)‖ ^ 2) +
        (4 / 5 : ℝ) * (⟪gStar, xStar - x 1⟫_ℝ -
          (1 / (2 * L)) * ‖aggSmoothGrad g (x 1) - gStar‖ ^ 2) +
        t1 ^ 2 * (⟪aggSmoothGrad g (x 1), x 2 - x 1⟫_ℝ + (L / 2) * ‖x 2 - x 1‖ ^ 2) := by
    have hm3 := mul_le_mul_of_nonneg_left hI3 ht1_pos.le
    have hm5 := mul_le_mul_of_nonneg_left
      (show aggSmoothObj f (x 2) - aggSmoothObj f (x 1) ≤
        ⟪aggSmoothGrad g (x 1), x 2 - x 1⟫_ℝ + (L / 2) * ‖x 2 - x 1‖ ^ 2 by linarith)
      (sq_nonneg t1)
    have hcancel : (9 / 5 : ℝ) * (aggSmoothObj f (x 0) - aggSmoothObj f xStar) +
        (9 / 5 : ℝ) * (aggSmoothObj f (x 1) - aggSmoothObj f (x 0)) +
        t1 * (aggSmoothObj f (x 1) - aggSmoothObj f xStar) +
        (4 / 5 : ℝ) * (aggSmoothObj f xStar - aggSmoothObj f (x 1)) +
        t1 ^ 2 * (aggSmoothObj f (x 2) - aggSmoothObj f (x 1)) =
        t1 ^ 2 * (aggSmoothObj f (x 2) - aggSmoothObj f xStar) := by
      linear_combination -(aggSmoothObj f (x 1) - aggSmoothObj f xStar) * ht1_sq
    linarith
  have hw2_mat : apmcAnchor θ x 2 - xStar =
      t1 • (x 2 - xStar) - (t1 - 1) • (x 1 - xStar) := by
    rw [apmcAnchor_succ, hθ1, inv_inv,
      show (1 - t1⁻¹) / t1⁻¹ = t1 - 1 by field_simp [ht1_pos.ne']]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hc_gStar : cPart gStar = 0 := cPart_aggSmoothGrad_eq_zero_of_isMinOn hfam hmin
  have hp_xStar : pPart xStar = 0 := pPart_consensusMat xStar₀
  have hp_gStar : pPart gStar = gStar := by
    have h : gStar = cPart gStar + pPart gStar := by dsimp [cPart, pPart]; abel
    rw [hc_gStar, zero_add] at h; exact h.symm
  set r := β₀ / L
  have hr_pos : 0 < r := div_pos hβ₀ hL
  have hpointwise : ∀ i : Fin m, ∀ j : Fin n,
      let x0c := cPart (x 0 - xStar) i j
      let xs0c := cPart (xProx₀ - xStar) i j
      let xs1c := cPart (xProx₁ - xStar) i j
      let d0c := cPart d₀ i j
      let d1c := cPart d₁ i j
      let x0p := pPart (x 0 - xStar) i j
      let xs0p := pPart (xProx₀ - xStar) i j
      let xs1p := pPart (xProx₁ - xStar) i j
      let d0p := pPart d₀ i j
      let d1p := pPart d₁ i j
      (9 / 5 : ℝ) * ((cPart (aggSmoothGrad g (x 0)) i j * x0c +
            pPart (aggSmoothGrad g (x 0)) i j * x0p) -
          (1 / (2 * L)) * ((cPart (gStar - aggSmoothGrad g (x 0)) i j) ^ 2 +
            (pPart (gStar - aggSmoothGrad g (x 0)) i j) ^ 2)) +
        (9 / 5 : ℝ) * ((cPart (aggSmoothGrad g (x 1)) i j * cPart (x 1 - x 0) i j +
            pPart (aggSmoothGrad g (x 1)) i j * pPart (x 1 - x 0) i j) -
          (1 / (2 * L)) * ((cPart (aggSmoothGrad g (x 0) - aggSmoothGrad g (x 1)) i j) ^ 2 +
            (pPart (aggSmoothGrad g (x 0) - aggSmoothGrad g (x 1)) i j) ^ 2)) +
        t1 * ((cPart (aggSmoothGrad g (x 1)) i j * cPart (x 1 - xStar) i j +
            pPart (aggSmoothGrad g (x 1)) i j * pPart (x 1 - xStar) i j) -
          (1 / (2 * L)) * ((cPart (gStar - aggSmoothGrad g (x 1)) i j) ^ 2 +
            (pPart (gStar - aggSmoothGrad g (x 1)) i j) ^ 2)) +
        (4 / 5 : ℝ) * ((cPart gStar i j * cPart (xStar - x 1) i j +
            pPart gStar i j * pPart (xStar - x 1) i j) -
          (1 / (2 * L)) * ((cPart (aggSmoothGrad g (x 1) - gStar) i j) ^ 2 +
            (pPart (aggSmoothGrad g (x 1) - gStar) i j) ^ 2)) +
        t1 ^ 2 * ((cPart (aggSmoothGrad g (x 1)) i j * cPart (x 2 - x 1) i j +
            pPart (aggSmoothGrad g (x 1)) i j * pPart (x 2 - x 1) i j) +
          (L / 2) * ((cPart (x 2 - x 1) i j) ^ 2 + (pPart (x 2 - x 1) i j) ^ 2)) +
        t1 ^ 2 * (cPart lamStar i j * cPart (P * x 2) i j +
          pPart lamStar i j * pPart (P * x 2) i j) +
        (1 / (2 * β₀)) * ((cPart ((β₀ * t1 ^ 2) • (P * x 2) - lamStar) i j) ^ 2 +
          (pPart ((β₀ * t1 ^ 2) • (P * x 2) - lamStar) i j) ^ 2) +
        (L / 2) * ((cPart (apmcAnchor θ x 2 - xStar) i j) ^ 2 +
          (pPart (apmcAnchor θ x 2 - xStar) i j) ^ 2) ≤
      (9 / 10 : ℝ) * (((cPart gStar i j) ^ 2 + (pPart gStar i j) ^ 2) / β₀ +
          L * (x0c ^ 2 + x0p ^ 2)) +
        (67 / 20 : ℝ) * ((L / 2) * (d0c ^ 2 + d0p ^ 2) +
          (β₀ / 2) * ((cPart (P * d₀) i j) ^ 2 + (pPart (P * d₀) i j) ^ 2)) +
        32 * ((L / 2) * (d1c ^ 2 + d1p ^ 2) +
          (β₀ * t1 ^ 2 / 2) * ((cPart (P * d₁) i j) ^ 2 + (pPart (P * d₁) i j) ^ 2)) := by
    intro i j
    dsimp only
    set x0c := cPart (x 0 - xStar) i j
    set xs0c := cPart (xProx₀ - xStar) i j
    set xs1c := cPart (xProx₁ - xStar) i j
    set d0c := cPart d₀ i j
    set d1c := cPart d₁ i j
    set x0p := pPart (x 0 - xStar) i j
    set xs0p := pPart (xProx₀ - xStar) i j
    set xs1p := pPart (xProx₁ - xStar) i j
    set d0p := pPart d₀ i j
    set d1p := pPart d₁ i j
    set gp := gStar i j / L
    have hsc_c := mul_le_mul_of_nonneg_left
      (ns_step_two_consensus_scalar_le x0c xs0c xs1c d0c d1c) hL.le
    have hsc_p := mul_le_mul_of_nonneg_left
      (ns_step_two_perp_scalar_le x0p xs0p xs1p d0p d1p gp r hr_pos) hL.le
    have hx1_split : x 1 - xStar = (xProx₀ - xStar) + d₀ := by dsimp [d₀]; abel
    have hx2_split : x 2 - xStar = (xProx₁ - xStar) + d₁ := by dsimp [d₁]; abel
    have hx10_split : x 1 - x 0 = (x 1 - xStar) - (x 0 - xStar) := by abel
    have hx21_split : x 2 - x 1 = (x 2 - xStar) - (x 1 - xStar) := by abel
    have hxs1_split : xStar - x 1 = -(x 1 - xStar) := by abel
    have hx0_sub : x 0 - xProx₀ = (x 0 - xStar) - (xProx₀ - xStar) := by abel
    have hx1_sub : x 1 - xProx₁ = (x 1 - xStar) - (xProx₁ - xStar) := by abel
    have hPx2p : pPart (P * x 2) i j = xs1p + d1p := by
      have hp2 : pPart (x 2) = pPart (x 2 - xStar) := by rw [pPart_sub, hp_xStar, sub_zero]
      have : pPart (P * x 2) = pPart (xProx₁ - xStar) + pPart d₁ := by
        rw [pPart_mul_P, hp2, hx2_split, pPart_add]
      simpa only [Matrix.add_apply] using congrArg (fun M ↦ M i j) this
    have hc_g0 : cPart (aggSmoothGrad g (x 0)) i j = L * (x0c - xs0c) := by
      have h : cPart (aggSmoothGrad g (x 0)) =
          L • (cPart (x 0 - xStar) - cPart (xProx₀ - xStar)) := by
        rw [hg0_mat, hx0_sub, cPart_sub, cPart_smul, cPart_sub, cPart_smul, cPart_mul_P,
          smul_zero, sub_zero]
      simpa only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] using
        congrArg (fun M ↦ M i j) h
    have hp_g0 : pPart (aggSmoothGrad g (x 0)) i j = L * (x0p - (1 + r) * xs0p) := by
      have h : pPart (aggSmoothGrad g (x 0)) =
          L • pPart (x 0 - xStar) - (L + β₀) • pPart (xProx₀ - xStar) := by
        rw [hg0_mat, hx0_sub, pPart_sub, pPart_smul, pPart_sub, pPart_smul, pPart_mul_P]
        have : pPart xProx₀ = pPart (xProx₀ - xStar) := by rw [pPart_sub, hp_xStar, sub_zero]
        rw [this]; ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      have hij := congrArg (fun M ↦ M i j) h
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij
      rw [hij]; dsimp [x0p, xs0p, r]; field_simp [hL.ne']
    have hc_g1 : cPart (aggSmoothGrad g (x 1)) i j = L * ((xs0c + d0c) - xs1c) := by
      have h : cPart (aggSmoothGrad g (x 1)) =
          L • ((cPart (xProx₀ - xStar) + cPart d₀) - cPart (xProx₁ - xStar)) := by
        rw [hg1_mat, hx1_sub, hx1_split, cPart_sub, cPart_smul, cPart_sub, cPart_add,
          cPart_smul, cPart_mul_P, smul_zero, sub_zero]
      simpa only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul] using
        congrArg (fun M ↦ M i j) h
    have hp_g1 : pPart (aggSmoothGrad g (x 1)) i j =
        L * ((xs0p + d0p) - (1 + r * t1 ^ 2) * xs1p) := by
      have h : pPart (aggSmoothGrad g (x 1)) =
          L • (pPart (xProx₀ - xStar) + pPart d₀) -
            (L + β₀ * t1 ^ 2) • pPart (xProx₁ - xStar) := by
        rw [hg1_mat, hx1_sub, hx1_split, pPart_sub, pPart_smul, pPart_sub, pPart_add,
          pPart_smul, pPart_mul_P]
        have : pPart xProx₁ = pPart (xProx₁ - xStar) := by rw [pPart_sub, hp_xStar, sub_zero]
        rw [this]; ext a b
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      have hij := congrArg (fun M ↦ M i j) h
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij
      rw [hij]; dsimp [xs0p, d0p, xs1p, r]; field_simp [hL.ne']
    have hc_gs_ij : cPart gStar i j = 0 := by rw [hc_gStar]; rfl
    have hp_gs_ij : pPart gStar i j = L * gp := by
      rw [hp_gStar]; dsimp [gp]; exact (mul_div_cancel₀ _ hL.ne').symm
    have hc_lam_ij : cPart lamStar i j = 0 := by
      have : cPart lamStar = -cPart gStar := by
        dsimp [lamStar]; rw [show -gStar = (-1 : ℝ) • gStar by simp, cPart_smul, neg_one_smul]
      rw [this, hc_gStar, neg_zero]; rfl
    have hp_lam_ij : pPart lamStar i j = -(L * gp) := by
      have : pPart lamStar = -pPart gStar := by
        dsimp [lamStar]; rw [show -gStar = (-1 : ℝ) • gStar by simp, pPart_smul, neg_one_smul]
      rw [this]; simp only [Matrix.neg_apply, hp_gs_ij]
    have hc_x1 : cPart (x 1 - xStar) i j = xs0c + d0c := by
      rw [hx1_split, cPart_add]; rfl
    have hp_x1 : pPart (x 1 - xStar) i j = xs0p + d0p := by
      rw [hx1_split, pPart_add]; rfl
    have hc_x10 : cPart (x 1 - x 0) i j = (xs0c + d0c) - x0c := by
      rw [hx10_split, cPart_sub]; simp only [Matrix.sub_apply, hc_x1]; rfl
    have hp_x10 : pPart (x 1 - x 0) i j = (xs0p + d0p) - x0p := by
      rw [hx10_split, pPart_sub]; simp only [Matrix.sub_apply, hp_x1]; rfl
    have hc_xs1_neg : cPart (xStar - x 1) i j = -(xs0c + d0c) := by
      rw [hxs1_split, show -(x 1 - xStar) = (-1 : ℝ) • (x 1 - xStar) by simp, cPart_smul]
      simp only [Matrix.smul_apply, hc_x1, smul_eq_mul]; ring
    have hp_xs1_neg : pPart (xStar - x 1) i j = -(xs0p + d0p) := by
      rw [hxs1_split, show -(x 1 - xStar) = (-1 : ℝ) • (x 1 - xStar) by simp, pPart_smul]
      simp only [Matrix.smul_apply, hp_x1, smul_eq_mul]; ring
    have hc_x21 : cPart (x 2 - x 1) i j = (xs1c + d1c) - (xs0c + d0c) := by
      rw [hx21_split, cPart_sub, hx2_split, cPart_add]
      simp only [Matrix.sub_apply, Matrix.add_apply, hc_x1]; rfl
    have hp_x21 : pPart (x 2 - x 1) i j = (xs1p + d1p) - (xs0p + d0p) := by
      rw [hx21_split, pPart_sub, hx2_split, pPart_add]
      simp only [Matrix.sub_apply, Matrix.add_apply, hp_x1]; rfl
    have hc_w2 : cPart (apmcAnchor θ x 2 - xStar) i j =
        t1 * (xs1c + d1c) - (t1 - 1) * (xs0c + d0c) := by
      rw [hw2_mat, cPart_sub, cPart_smul, cPart_smul, hx2_split, cPart_add]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, hc_x1, smul_eq_mul]; rfl
    have hp_w2 : pPart (apmcAnchor θ x 2 - xStar) i j =
        t1 * (xs1p + d1p) - (t1 - 1) * (xs0p + d0p) := by
      rw [hw2_mat, pPart_sub, pPart_smul, pPart_smul, hx2_split, pPart_add]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, hp_x1, smul_eq_mul]; rfl
    have hc_dual : cPart ((β₀ * t1 ^ 2) • (P * x 2) - lamStar) i j = 0 := by
      rw [cPart_sub, cPart_smul, cPart_mul_P, smul_zero]; simp [hc_lam_ij]
    have hp_dual : pPart ((β₀ * t1 ^ 2) • (P * x 2) - lamStar) i j =
        (β₀ * t1 ^ 2) * (xs1p + d1p) + L * gp := by
      rw [pPart_sub, pPart_smul]; simp only [Matrix.sub_apply, Matrix.smul_apply, hPx2p,
        hp_lam_ij, smul_eq_mul]; ring
    have hc_P : ∀ A, cPart (P * A) i j = 0 := fun A ↦ by rw [cPart_mul_P]; rfl
    have hp_Pd0 : pPart (P * d₀) i j = d0p := by rw [pPart_mul_P]
    have hp_Pd1 : pPart (P * d₁) i j = d1p := by rw [pPart_mul_P]
    simp only [cPart_sub, pPart_sub, Matrix.sub_apply, hc_g0, hp_g0, hc_g1, hp_g1, hc_gs_ij,
      hp_gs_ij, hc_lam_ij, hp_lam_ij, hc_x1, hp_x1, hc_x10, hp_x10, hc_xs1_neg, hp_xs1_neg,
      hc_x21, hp_x21, hc_w2, hp_w2, hc_dual, hp_dual, hPx2p, hc_P, hp_Pd0, hp_Pd1]
    have hlhs_match : (9 / 5 : ℝ) * ((L * (x0c - xs0c) * x0c +
            L * (x0p - (1 + r) * xs0p) * x0p) -
          (1 / (2 * L)) * ((0 - L * (x0c - xs0c)) ^ 2 +
            (L * gp - L * (x0p - (1 + r) * xs0p)) ^ 2)) +
        (9 / 5 : ℝ) * ((L * ((xs0c + d0c) - xs1c) * ((xs0c + d0c) - x0c) +
            L * ((xs0p + d0p) - (1 + r * t1 ^ 2) * xs1p) * ((xs0p + d0p) - x0p)) -
          (1 / (2 * L)) * ((L * (x0c - xs0c) - L * ((xs0c + d0c) - xs1c)) ^ 2 +
            (L * (x0p - (1 + r) * xs0p) -
              L * ((xs0p + d0p) - (1 + r * t1 ^ 2) * xs1p)) ^ 2)) +
        t1 * ((L * ((xs0c + d0c) - xs1c) * (xs0c + d0c) +
            L * ((xs0p + d0p) - (1 + r * t1 ^ 2) * xs1p) * (xs0p + d0p)) -
          (1 / (2 * L)) * ((0 - L * ((xs0c + d0c) - xs1c)) ^ 2 +
            (L * gp - L * ((xs0p + d0p) - (1 + r * t1 ^ 2) * xs1p)) ^ 2)) +
        (4 / 5 : ℝ) * ((0 * -(xs0c + d0c) + (L * gp) * -(xs0p + d0p)) -
          (1 / (2 * L)) * ((L * ((xs0c + d0c) - xs1c) - 0) ^ 2 +
            (L * ((xs0p + d0p) - (1 + r * t1 ^ 2) * xs1p) - L * gp) ^ 2)) +
        t1 ^ 2 * ((L * ((xs0c + d0c) - xs1c) * ((xs1c + d1c) - (xs0c + d0c)) +
            L * ((xs0p + d0p) - (1 + r * t1 ^ 2) * xs1p) * ((xs1p + d1p) - (xs0p + d0p))) +
          (L / 2) * (((xs1c + d1c) - (xs0c + d0c)) ^ 2 +
            ((xs1p + d1p) - (xs0p + d0p)) ^ 2)) +
        t1 ^ 2 * (0 * 0 + -(L * gp) * (xs1p + d1p)) +
        (1 / (2 * β₀)) * (0 ^ 2 + ((β₀ * t1 ^ 2) * (xs1p + d1p) + L * gp) ^ 2) +
        (L / 2) * ((t1 * (xs1c + d1c) - (t1 - 1) * (xs0c + d0c)) ^ 2 +
          (t1 * (xs1p + d1p) - (t1 - 1) * (xs0p + d0p)) ^ 2) =
        L * ((9 / 5 : ℝ) * ((x0c - xs0c) * x0c - (1 / 2) * (-(x0c - xs0c)) ^ 2) +
            (9 / 5 : ℝ) * (((xs0c + d0c) - xs1c) * ((xs0c + d0c) - x0c) -
              (1 / 2) * ((x0c - xs0c) - ((xs0c + d0c) - xs1c)) ^ 2) +
            t1 * (((xs0c + d0c) - xs1c) * (xs0c + d0c) -
              (1 / 2) * (-((xs0c + d0c) - xs1c)) ^ 2) +
            (4 / 5 : ℝ) * (-(1 / 2) * ((xs0c + d0c) - xs1c) ^ 2) +
            t1 ^ 2 * (((xs0c + d0c) - xs1c) * ((xs1c + d1c) - (xs0c + d0c)) +
              (1 / 2) * ((xs1c + d1c) - (xs0c + d0c)) ^ 2) +
            (1 / 2) * (t1 * (xs1c + d1c) - (t1 - 1) * (xs0c + d0c)) ^ 2) +
          L * (((9 / 5 : ℝ) * ((x0p - (1 + r) * xs0p) * x0p -
                (1 / 2) * (gp - (x0p - (1 + r) * xs0p)) ^ 2) +
              (9 / 5 : ℝ) * (((xs0p + d0p) - (1 + r * t1 ^ 2) * xs1p) * ((xs0p + d0p) - x0p) -
                (1 / 2) * ((x0p - (1 + r) * xs0p) -
                  ((xs0p + d0p) - (1 + r * t1 ^ 2) * xs1p)) ^ 2) +
              t1 * (((xs0p + d0p) - (1 + r * t1 ^ 2) * xs1p) * (xs0p + d0p) -
                (1 / 2) * (gp - ((xs0p + d0p) - (1 + r * t1 ^ 2) * xs1p)) ^ 2) +
              (4 / 5 : ℝ) * (gp * -(xs0p + d0p) -
                (1 / 2) * (((xs0p + d0p) - (1 + r * t1 ^ 2) * xs1p) - gp) ^ 2) +
              t1 ^ 2 * (((xs0p + d0p) - (1 + r * t1 ^ 2) * xs1p) *
                ((xs1p + d1p) - (xs0p + d0p)) +
                (1 / 2) * ((xs1p + d1p) - (xs0p + d0p)) ^ 2)) -
            t1 ^ 2 * gp * (xs1p + d1p) +
            (r * t1 ^ 2 * (xs1p + d1p) + gp) ^ 2 / (2 * r) +
            (1 / 2) * (t1 * (xs1p + d1p) - (t1 - 1) * (xs0p + d0p)) ^ 2) := by
      dsimp [r]; field_simp [hL.ne', hβ₀.ne']; ring
    have hrhs_match : (9 / 10 : ℝ) * ((0 ^ 2 + (L * gp) ^ 2) / β₀ + L * (x0c ^ 2 + x0p ^ 2)) +
        (67 / 20 : ℝ) * ((L / 2) * (d0c ^ 2 + d0p ^ 2) + (β₀ / 2) * (0 ^ 2 + d0p ^ 2)) +
        32 * ((L / 2) * (d1c ^ 2 + d1p ^ 2) + (β₀ * t1 ^ 2 / 2) * (0 ^ 2 + d1p ^ 2)) =
        L * ((9 / 10 : ℝ) * x0c ^ 2 + (67 / 20 : ℝ) * ((1 / 2) * d0c ^ 2) +
            32 * ((1 / 2) * d1c ^ 2)) +
          L * ((9 / 10 : ℝ) * (gp ^ 2 / r + x0p ^ 2) +
            (67 / 20 : ℝ) * ((1 + r) / 2 * d0p ^ 2) +
            32 * ((1 + r * t1 ^ 2) / 2 * d1p ^ 2)) := by
      dsimp [r]; field_simp [hL.ne', hβ₀.ne']; ring
    rw [hlhs_match, hrhs_match]
    exact add_le_add hsc_c hsc_p
  have hsum_ij := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hpointwise i j
  rw [nsLyapunov_succ]
  have hθ1_div : smoothLagGap f xStar lamStar (x 2) / θ 1 ^ 2 =
      t1 ^ 2 * (aggSmoothObj f (x 2) - aggSmoothObj f xStar) +
        t1 ^ 2 * ⟪lamStar, P * x 2⟫_ℝ := by
    rw [hθ1, inv_pow, div_inv_eq_mul, mul_comm, smoothLagGap_def, mul_add]
  have hϑ1_div : β₀ / ϑ 1 = β₀ * t1 ^ 2 := by rw [hϑ1]; field_simp [ht1_pos.ne']
  rw [hθ1_div, hϑ1_div]
  have hlhs_sum : (9 / 5 : ℝ) * (⟪aggSmoothGrad g (x 0), x 0 - xStar⟫_ℝ -
          (1 / (2 * L)) * ‖gStar - aggSmoothGrad g (x 0)‖ ^ 2) +
        (9 / 5 : ℝ) * (⟪aggSmoothGrad g (x 1), x 1 - x 0⟫_ℝ -
          (1 / (2 * L)) * ‖aggSmoothGrad g (x 0) - aggSmoothGrad g (x 1)‖ ^ 2) +
        t1 * (⟪aggSmoothGrad g (x 1), x 1 - xStar⟫_ℝ -
          (1 / (2 * L)) * ‖gStar - aggSmoothGrad g (x 1)‖ ^ 2) +
        (4 / 5 : ℝ) * (⟪gStar, xStar - x 1⟫_ℝ -
          (1 / (2 * L)) * ‖aggSmoothGrad g (x 1) - gStar‖ ^ 2) +
        t1 ^ 2 * (⟪aggSmoothGrad g (x 1), x 2 - x 1⟫_ℝ + (L / 2) * ‖x 2 - x 1‖ ^ 2) +
        t1 ^ 2 * ⟪lamStar, P * x 2⟫_ℝ +
        (1 / (2 * β₀)) * ‖(β₀ * t1 ^ 2) • (P * x 2) - lamStar‖ ^ 2 +
        (L / 2) * ‖apmcAnchor θ x 2 - xStar‖ ^ 2 =
      ∑ i : Fin m, ∑ j : Fin n,
        ((9 / 5 : ℝ) * ((cPart (aggSmoothGrad g (x 0)) i j * cPart (x 0 - xStar) i j +
              pPart (aggSmoothGrad g (x 0)) i j * pPart (x 0 - xStar) i j) -
            (1 / (2 * L)) * ((cPart (gStar - aggSmoothGrad g (x 0)) i j) ^ 2 +
              (pPart (gStar - aggSmoothGrad g (x 0)) i j) ^ 2)) +
          (9 / 5 : ℝ) * ((cPart (aggSmoothGrad g (x 1)) i j * cPart (x 1 - x 0) i j +
              pPart (aggSmoothGrad g (x 1)) i j * pPart (x 1 - x 0) i j) -
            (1 / (2 * L)) * ((cPart (aggSmoothGrad g (x 0) - aggSmoothGrad g (x 1)) i j) ^ 2 +
              (pPart (aggSmoothGrad g (x 0) - aggSmoothGrad g (x 1)) i j) ^ 2)) +
          t1 * ((cPart (aggSmoothGrad g (x 1)) i j * cPart (x 1 - xStar) i j +
              pPart (aggSmoothGrad g (x 1)) i j * pPart (x 1 - xStar) i j) -
            (1 / (2 * L)) * ((cPart (gStar - aggSmoothGrad g (x 1)) i j) ^ 2 +
              (pPart (gStar - aggSmoothGrad g (x 1)) i j) ^ 2)) +
          (4 / 5 : ℝ) * ((cPart gStar i j * cPart (xStar - x 1) i j +
              pPart gStar i j * pPart (xStar - x 1) i j) -
            (1 / (2 * L)) * ((cPart (aggSmoothGrad g (x 1) - gStar) i j) ^ 2 +
              (pPart (aggSmoothGrad g (x 1) - gStar) i j) ^ 2)) +
          t1 ^ 2 * ((cPart (aggSmoothGrad g (x 1)) i j * cPart (x 2 - x 1) i j +
              pPart (aggSmoothGrad g (x 1)) i j * pPart (x 2 - x 1) i j) +
            (L / 2) * ((cPart (x 2 - x 1) i j) ^ 2 + (pPart (x 2 - x 1) i j) ^ 2)) +
          t1 ^ 2 * (cPart lamStar i j * cPart (P * x 2) i j +
            pPart lamStar i j * pPart (P * x 2) i j) +
          (1 / (2 * β₀)) * ((cPart ((β₀ * t1 ^ 2) • (P * x 2) - lamStar) i j) ^ 2 +
            (pPart ((β₀ * t1 ^ 2) • (P * x 2) - lamStar) i j) ^ 2) +
          (L / 2) * ((cPart (apmcAnchor θ x 2 - xStar) i j) ^ 2 +
            (pPart (apmcAnchor θ x 2 - xStar) i j) ^ 2)) := by
    simp only [frobenius_inner_eq_sum_cp, frobenius_norm_sq_eq_sum_cp,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hrhs_sum : ∑ i : Fin m, ∑ j : Fin n,
        ((9 / 10 : ℝ) * (((cPart gStar i j) ^ 2 + (pPart gStar i j) ^ 2) / β₀ +
            L * ((cPart (x 0 - xStar) i j) ^ 2 + (pPart (x 0 - xStar) i j) ^ 2)) +
          (67 / 20 : ℝ) * ((L / 2) * ((cPart d₀ i j) ^ 2 + (pPart d₀ i j) ^ 2) +
            (β₀ / 2) * ((cPart (P * d₀) i j) ^ 2 + (pPart (P * d₀) i j) ^ 2)) +
          32 * ((L / 2) * ((cPart d₁ i j) ^ 2 + (pPart d₁ i j) ^ 2) +
            (β₀ * t1 ^ 2 / 2) * ((cPart (P * d₁) i j) ^ 2 + (pPart (P * d₁) i j) ^ 2))) =
      (9 / 10 : ℝ) * (‖gStar‖ ^ 2 / β₀ + L * ‖x 0 - xStar‖ ^ 2) +
        (67 / 20 : ℝ) * ((L / 2) * ‖d₀‖ ^ 2 + (β₀ / 2) * ‖P * d₀‖ ^ 2) +
        32 * ((L / 2) * ‖d₁‖ ^ 2 + (β₀ * t1 ^ 2 / 2) * ‖P * d₁‖ ^ 2) := by
    simp only [frobenius_norm_sq_eq_sum_cp, div_eq_mul_inv (b := β₀),
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  linarith

end InitialLyapunov

end Papers.arxiv_1810_01053
