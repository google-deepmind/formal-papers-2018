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

public import Papers.arxiv_1810_01053.SupportingLemmas

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Accelerated Average Consensus and Inexact Proximal Inner Loop

Formalizes the accelerated average consensus recursion, its spectral modal analysis, a
counterexample to the un-prefactored single-step contraction inequality, the sharp repaired
contraction bounds, and the exact and inexact consensus-penalty proximal subproblem analysis from
`APM.tex` (Huan Li, Cong Fang, Wotao Yin, and Zhouchen Lin, *Decentralized Accelerated Gradient
Methods With Increasing Penalty Parameters*, arXiv:1810.01053).

## Main declarations

- **Accelerated average consensus parameters & dynamics**:
  `aacMomentum`, `aacRoot`, `aacRoot_sq`, `aacRoot_le_one_sub_sqrt`, `aacIter`, `aacIter_smul_add`,
  `aacIter_consensusMat`, `rowAvg_aacIter`, `aacIter_sub_consensusMat_rowAvg`.
- **Modal analysis, counterexample & sharp repaired contraction**:
  `aacModalSeq`, `abs_aacModalSeq_le`, `aacIter_eq17_counterexample`,
  `norm_aacIter_sub_consensusMat_le`, `norm_aacIter_sub_consensusMat_le_one_sub_sqrt`,
  `norm_aacIter_sub_consensusMat_le_exp`.
- **Consensus proximal subproblem & inner-loop iteration complexity**:
  `consensusProxObj`, `consensusProxExact`, `consensusProxExact_opt_eq`,
  `consensusProxObj_sub_consensusProxExact`, `consensusProxExact_le`,
  `consensusProx_suboptimality_of_approx`, `consensusProx_exists_inexact_perturbation`,
  `aacInnerSteps`, `consensusProx_suboptimality_aacIter`.

## Source correspondence

Read against `APM.tex`:
- Proximal subproblem `(6)` and `(7c)`: `consensusProxObj`, `consensusProxExact`.
- Accelerated average consensus `(8)` and Algorithm 1:
  `aacMomentum`, `aacRoot`, `aacIter`, `aacIter_consensusMat`, `rowAvg_aacIter`.
- Lemma 6 (Eqs. `(14)`, `(15)`, `(16)`):
  `consensusProxExact_opt_eq`, `consensusProxObj_sub_consensusProxExact`,
  `consensusProxObj_sub_consensusProxExact_le`, `consensusProx_suboptimality_of_approx`.
- Inner-loop contraction `(17)`:
  `aacIter_eq17_counterexample`, `norm_aacIter_sub_consensusMat_le`,
  `norm_aacIter_sub_consensusMat_le_one_sub_sqrt`, `norm_aacIter_sub_consensusMat_le_exp`.
- Inner-loop step count `(18)`:
  `aacInnerSteps`, `consensusProx_suboptimality_aacIter`.
- Lemma 7 (Eq. `(19)`):
  `consensusProx_exists_inexact_perturbation`.

## Formalization notes

1. In `APM.tex` Eq. `(17)` (lines 1001–1004), the multi-step contraction bound
   for accelerated average consensus initialized at `z^{k,0} = z^{k,-1} = z^k` with momentum
   `η = (1 - √(1 - σ₂(W)²)) / (1 + √(1 - σ₂(W)²))` is stated without a leading constant factor and
   with exponent `T_k` rather than `T_k / 2`:
   `‖z^{k,T_k} - 1 α(z^k)^T‖_F ≤ (σ₂(W) / (1 + √(1 - σ₂(W)²)))^{T_k} ‖Π z^k‖_F`
   `≤ (1 - √(1 - σ₂(W)))^{T_k} ‖Π z^k‖_F`.
   Because `η = r²` where `r = σ₂(W) / (1 + √(1 - σ₂(W)²))`, the characteristic polynomial at the
   critical eigenvalue `μ = σ₂(W)` has a repeated root `r` and modal value `r^T (1 + (1 - r) T)`.
   On the 3-agent complete graph with `W = (3/5) I + (2/15) 1 1^T` (`σ₂(W) = 3/5`) and `T_k = 1`,
   both stated inequalities fail (`aacIter_eq17_counterexample`). Bounding the repeated
   root factor via `(2 + (1 - r) T) r^T ≤ 2 r^{T/2}` yields the repaired contraction bounds with
   prefactor `2` and exponent `T_k / 2` (`norm_aacIter_sub_consensusMat_le`,
   `norm_aacIter_sub_consensusMat_le_one_sub_sqrt`, `norm_aacIter_sub_consensusMat_le_exp`) and the
   corresponding inner-loop iteration bound `aacInnerSteps` (`consensusProx_suboptimality_aacIter`),
   which preserves the `1 / √(1 - σ₂(W))` scaling up to a constant factor inside the logarithm.
-/

public section

noncomputable section

open Optimization
open scoped Matrix MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_1810_01053

/-! ### 1. Accelerated Average Consensus Parameters and Recursion -/

section Dynamics

private lemma nat_two_step_induction (P : ℕ → Prop) (h0 : P 0) (h1 : P 1)
    (hstep : ∀ t, P t → P (t + 1) → P (t + 2)) (t : ℕ) : P t := by
  suffices h : P t ∧ P (t + 1) from h.1
  induction t with
  | zero => exact ⟨h0, h1⟩
  | succ t ih => exact ⟨ih.2, hstep t ih.1 ih.2⟩

/-- Heavy-ball momentum parameter `η = (1 - √(1 - σ₂²)) / (1 + √(1 - σ₂²))` for accelerated
average consensus on a network with second singular value `σ₂`. -/
@[expose]
def aacMomentum (σ₂ : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - σ₂ ^ 2)) / (1 + Real.sqrt (1 - σ₂ ^ 2))

theorem aacMomentum_def (σ₂ : ℝ) :
    aacMomentum σ₂ = (1 - Real.sqrt (1 - σ₂ ^ 2)) / (1 + Real.sqrt (1 - σ₂ ^ 2)) := by rfl

@[simp, grind =]
theorem aacMomentum_zero : aacMomentum 0 = 0 := by
  simp [aacMomentum]

/-- `aacMomentum σ₂` is nonnegative for every real `σ₂`. -/
theorem aacMomentum_nonneg (σ₂ : ℝ) : 0 ≤ aacMomentum σ₂ := by
  rw [aacMomentum_def]
  have hsq : 1 - σ₂ ^ 2 ≤ 1 := sub_le_self 1 (sq_nonneg σ₂)
  have hsqrt : Real.sqrt (1 - σ₂ ^ 2) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hsq
  have hden : 0 < 1 + Real.sqrt (1 - σ₂ ^ 2) := by positivity
  exact div_nonneg (sub_nonneg.mpr hsqrt) hden.le

/-- `aacMomentum σ₂ < 1` whenever `0 ≤ σ₂` and `σ₂ < 1`. -/
theorem aacMomentum_lt_one {σ₂ : ℝ} (h₀ : 0 ≤ σ₂) (h₁ : σ₂ < 1) :
    aacMomentum σ₂ < 1 := by
  rw [aacMomentum_def]
  have hsq : σ₂ ^ 2 < 1 := by
    have := mul_self_lt_mul_self h₀ h₁
    simpa [sq] using this
  have hpos : 0 < Real.sqrt (1 - σ₂ ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hsq)
  have hden : 0 < 1 + Real.sqrt (1 - σ₂ ^ 2) := by positivity
  exact (div_lt_one hden).mpr (by linarith)

/-- Characteristic root `r = σ₂ / (1 + √(1 - σ₂²))` of the accelerated average consensus
recurrence at the critical eigenvalue `σ₂`. -/
@[expose]
def aacRoot (σ₂ : ℝ) : ℝ :=
  σ₂ / (1 + Real.sqrt (1 - σ₂ ^ 2))

theorem aacRoot_def (σ₂ : ℝ) :
    aacRoot σ₂ = σ₂ / (1 + Real.sqrt (1 - σ₂ ^ 2)) := by rfl

@[simp, grind =]
theorem aacRoot_zero : aacRoot 0 = 0 := by
  simp [aacRoot]

/-- `aacRoot σ₂` is nonnegative when `0 ≤ σ₂`. -/
theorem aacRoot_nonneg {σ₂ : ℝ} (h₀ : 0 ≤ σ₂) : 0 ≤ aacRoot σ₂ := by
  rw [aacRoot_def]
  have hden : 0 < 1 + Real.sqrt (1 - σ₂ ^ 2) := by positivity
  exact div_nonneg h₀ hden.le

/-- `aacRoot σ₂` is strictly positive when `0 < σ₂`. -/
theorem aacRoot_pos {σ₂ : ℝ} (h₀ : 0 < σ₂) : 0 < aacRoot σ₂ := by
  rw [aacRoot_def]
  have hden : 0 < 1 + Real.sqrt (1 - σ₂ ^ 2) := by positivity
  exact div_pos h₀ hden

/-- `aacRoot σ₂ ≤ 1` when `σ₂ ≤ 1`. -/
theorem aacRoot_le_one {σ₂ : ℝ} (h₁ : σ₂ ≤ 1) : aacRoot σ₂ ≤ 1 := by
  rw [aacRoot_def]
  have hden : 0 < 1 + Real.sqrt (1 - σ₂ ^ 2) := by positivity
  have hsqrt : 0 ≤ Real.sqrt (1 - σ₂ ^ 2) := Real.sqrt_nonneg _
  exact (div_le_one hden).mpr (by linarith)

/-- `aacRoot σ₂ < 1` when `σ₂ < 1`. -/
theorem aacRoot_lt_one {σ₂ : ℝ} (h₁ : σ₂ < 1) : aacRoot σ₂ < 1 := by
  rw [aacRoot_def]
  have hden : 0 < 1 + Real.sqrt (1 - σ₂ ^ 2) := by positivity
  have hsqrt : 0 ≤ Real.sqrt (1 - σ₂ ^ 2) := Real.sqrt_nonneg _
  exact (div_lt_one hden).mpr (by linarith)

/-- For `0 ≤ σ₂ ≤ 1`, the square of `aacRoot σ₂` equals `aacMomentum σ₂`. -/
theorem aacRoot_sq {σ₂ : ℝ} (h₀ : 0 ≤ σ₂) (h₁ : σ₂ ≤ 1) :
    aacRoot σ₂ ^ 2 = aacMomentum σ₂ := by
  rw [aacRoot_def, aacMomentum_def]
  set s := Real.sqrt (1 - σ₂ ^ 2)
  have hsq_le : σ₂ ^ 2 ≤ 1 := by
    have := mul_self_le_mul_self h₀ h₁
    simpa [sq] using this
  have hs_sq : s ^ 2 = 1 - σ₂ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hsq_le)
  have hs_pos : 0 < 1 + s := by positivity
  field_simp [hs_pos.ne']
  nlinarith [hs_sq]

/-- Algebraic identity `(1 + aacMomentum σ₂) * σ₂ = 2 * aacRoot σ₂`. -/
theorem one_add_aacMomentum_mul (σ₂ : ℝ) :
    (1 + aacMomentum σ₂) * σ₂ = 2 * aacRoot σ₂ := by
  rw [aacMomentum_def, aacRoot_def]
  set s := Real.sqrt (1 - σ₂ ^ 2)
  have hs_pos : 0 < 1 + s := by positivity
  field_simp [hs_pos.ne']
  ring

/-- For `0 ≤ σ₂ ≤ 1`, the characteristic root satisfies `aacRoot σ₂ ≤ 1 - √(1 - σ₂)`. -/
theorem aacRoot_le_one_sub_sqrt {σ₂ : ℝ} (h₀ : 0 ≤ σ₂) (h₁ : σ₂ ≤ 1) :
    aacRoot σ₂ ≤ 1 - Real.sqrt (1 - σ₂) := by
  rw [aacRoot_def]
  set u := Real.sqrt (1 - σ₂)
  set s := Real.sqrt (1 - σ₂ ^ 2)
  have hu_sq : u ^ 2 = 1 - σ₂ := Real.sq_sqrt (sub_nonneg.mpr h₁)
  have hσ_sq_le : σ₂ ^ 2 ≤ σ₂ := by nlinarith
  have hu_le_s : u ≤ s := Real.sqrt_le_sqrt (by linarith)
  have hu_pos : 0 < 1 + u := by positivity
  have hs_pos : 0 < 1 + s := by positivity
  have hdiv_le : σ₂ / (1 + s) ≤ σ₂ / (1 + u) :=
    div_le_div_of_nonneg_left h₀ hu_pos (by linarith)
  have hdiv_eq : σ₂ / (1 + u) = 1 - u := by
    rw [div_eq_iff hu_pos.ne']
    nlinarith [hu_sq]
  linarith

/-- Accelerated average consensus iterate sequence initialized at `z^{0} = z^{-1} = z`, so
`z^{1} = (1 + η) W z - η z` and `z^{t + 2} = (1 + η) W z^{t + 1} - η z^{t}`. -/
@[expose]
def aacIter {m n : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ)
    (z : Matrix (Fin m) (Fin n) ℝ) : ℕ → Matrix (Fin m) (Fin n) ℝ
  | 0 => z
  | 1 => (1 + η) • (W * z) - η • z
  | t + 2 => (1 + η) • (W * aacIter W η z (t + 1)) - η • aacIter W η z t

@[simp, grind =]
theorem aacIter_zero {m n : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ)
    (z : Matrix (Fin m) (Fin n) ℝ) :
    aacIter W η z 0 = z := by rfl

@[simp, grind =]
theorem aacIter_one {m n : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ)
    (z : Matrix (Fin m) (Fin n) ℝ) :
    aacIter W η z 1 = (1 + η) • (W * z) - η • z := by rfl

@[simp, grind =]
theorem aacIter_add_two {m n : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ)
    (z : Matrix (Fin m) (Fin n) ℝ) (t : ℕ) :
    aacIter W η z (t + 2) =
      (1 + η) • (W * aacIter W η z (t + 1)) - η • aacIter W η z t := by rfl

/-- Linearity of `aacIter` in the initial aggregate matrix `z`. -/
theorem aacIter_smul_add {m n : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (η a b : ℝ)
    (x y : Matrix (Fin m) (Fin n) ℝ) (t : ℕ) :
    aacIter W η (a • x + b • y) t = a • aacIter W η x t + b • aacIter W η y t := by
  refine nat_two_step_induction
    (fun s ↦ aacIter W η (a • x + b • y) s = a • aacIter W η x s + b • aacIter W η y s)
    ?_ ?_ ?_ t
  · simp
  · simp only [aacIter_one, Matrix.mul_add, Matrix.mul_smul, smul_add]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · intro k ih0 ih1
    simp only [aacIter_add_two, ih0, ih1, Matrix.mul_add, Matrix.mul_smul, smul_add]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring

@[simp, grind =]
theorem aacIter_zero_mat {m n : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ) (t : ℕ) :
    aacIter W η (0 : Matrix (Fin m) (Fin n) ℝ) t = 0 := by
  have h := aacIter_smul_add W η 0 0 (0 : Matrix (Fin m) (Fin n) ℝ) 0 t
  simpa using h

theorem aacIter_smul {m n : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (η a : ℝ)
    (x : Matrix (Fin m) (Fin n) ℝ) (t : ℕ) :
    aacIter W η (a • x) t = a • aacIter W η x t := by
  have h := aacIter_smul_add W η a 0 x 0 t
  simpa using h

theorem aacIter_add {m n : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ)
    (x y : Matrix (Fin m) (Fin n) ℝ) (t : ℕ) :
    aacIter W η (x + y) t = aacIter W η x t + aacIter W η y t := by
  have h := aacIter_smul_add W η 1 1 x y t
  simpa using h

theorem aacIter_sub {m n : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (η : ℝ)
    (x y : Matrix (Fin m) (Fin n) ℝ) (t : ℕ) :
    aacIter W η (x - y) t = aacIter W η x t - aacIter W η y t := by
  have h := aacIter_smul_add W η 1 (-1) x y t
  simpa [sub_eq_add_neg] using h

private lemma mul_consensusMat_of_mulVec_const {m n : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) (u : EuclideanSpace ℝ (Fin n)) :
    W * consensusMat m u = consensusMat m u := by
  ext i j
  rw [Matrix.mul_apply, consensusMat_apply]
  have hrow : ∑ k : Fin m, W i k = 1 := by
    have hi := congrFun hW1 i
    simpa [Matrix.mulVec, dotProduct] using hi
  simp_rw [consensusMat_apply, ← Finset.sum_mul, hrow, one_mul]

/-- Any consensus matrix `consensusMat m u` is a fixed point of `aacIter W η` whenever `W 1 = 1`. -/
theorem aacIter_consensusMat {m n : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hW1 : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) (η : ℝ) (u : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    aacIter W η (consensusMat m u) t = consensusMat m u := by
  have hmul : W * consensusMat m u = consensusMat m u :=
    mul_consensusMat_of_mulVec_const hW1 u
  have hcomb : (1 + η) • consensusMat m u - η • consensusMat m u = consensusMat m u := by
    rw [← sub_smul, add_sub_cancel_right, one_smul]
  refine nat_two_step_induction (fun s ↦ aacIter W η (consensusMat m u) s = consensusMat m u)
    rfl ?_ ?_ t
  · rw [aacIter_one, hmul, hcomb]
  · intro _ ih0 ih1
    rw [aacIter_add_two, ih0, ih1, hmul, hcomb]

private lemma rowAvg_mul_of_isNetworkWeightMatrix {m n : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hnet : IsNetworkWeightMatrix G W)
    (x : Matrix (Fin m) (Fin n) ℝ) :
    rowAvg (W * x) = rowAvg x := by
  have ⟨hsym, _, _, _, hW1⟩ := isNetworkWeightMatrix_iff.mp hnet
  have hcol : ∀ k : Fin m, ∑ i : Fin m, W i k = 1 := fun k ↦ by
    have hk := congrFun hW1 k
    have hsum : ∑ i : Fin m, W i k = ∑ i : Fin m, W k i :=
      Finset.sum_congr rfl fun i _ ↦ hsym.apply k i
    rw [hsum]
    simpa [Matrix.mulVec, dotProduct] using hk
  ext j
  rw [rowAvg_apply, rowAvg_apply]
  congr 1
  simp_rw [Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_mul, hcol k, one_mul]

/-- Accelerated average consensus preserves the row average `rowAvg` at every step `t` under
`IsNetworkWeightMatrix G W`. -/
theorem rowAvg_aacIter {m n : ℕ} {G : SimpleGraph (Fin m)} {W : Matrix (Fin m) (Fin m) ℝ}
    (hnet : IsNetworkWeightMatrix G W) (η : ℝ) (z : Matrix (Fin m) (Fin n) ℝ) (t : ℕ) :
    rowAvg (aacIter W η z t) = rowAvg z := by
  have hstep : ∀ x y : Matrix (Fin m) (Fin n) ℝ,
      rowAvg x = rowAvg z → rowAvg y = rowAvg z →
        rowAvg ((1 + η) • (W * y) - η • x) = rowAvg z := by
    intro x y hx hy
    have hWy : rowAvg (W * y) = rowAvg z := (rowAvg_mul_of_isNetworkWeightMatrix hnet y).trans hy
    ext j
    simp only [rowAvg_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hxj := congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u j) hx
    have hWyj := congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u j) hWy
    simp only [rowAvg_apply] at hxj hWyj
    calc (m : ℝ)⁻¹ * ((1 + η) * ∑ i, (W * y) i j - η * ∑ i, x i j)
        = (1 + η) * ((m : ℝ)⁻¹ * ∑ i, (W * y) i j) - η * ((m : ℝ)⁻¹ * ∑ i, x i j) := by ring
      _ = (1 + η) * ((m : ℝ)⁻¹ * ∑ i, z i j) - η * ((m : ℝ)⁻¹ * ∑ i, z i j) := by rw [hWyj, hxj]
      _ = (m : ℝ)⁻¹ * ∑ i, z i j := by ring
  refine nat_two_step_induction (fun s ↦ rowAvg (aacIter W η z s) = rowAvg z) rfl ?_ ?_ t
  · exact hstep z z rfl rfl
  · intro _ ih0 ih1
    exact hstep _ _ ih0 ih1

/-- Centering identity: subtracting `consensusMat m (rowAvg z)` from `aacIter W η z t` equals
running `aacIter W η` on the centered disagreement matrix `Π * z`. -/
theorem aacIter_sub_consensusMat_rowAvg {m n : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} (hnet : IsNetworkWeightMatrix G W) (hm : 0 < m)
    (η : ℝ) (z : Matrix (Fin m) (Fin n) ℝ) (t : ℕ) :
    aacIter W η z t - consensusMat m (rowAvg z) =
      aacIter W η (Matrix.consensusProjMatrix (Fin m) * z) t := by
  rw [consensusProjMatrix_mul_eq hm z, aacIter_sub,
    aacIter_consensusMat (isNetworkWeightMatrix_iff.mp hnet).2.2.2.2]

end Dynamics

/-! ### 2. Modal Sequence, Single-Step Counterexample, and Sharp Contraction Bounds -/

section Contraction

/-- Scalar second-order modal polynomial sequence for accelerated average consensus with
momentum `η` at eigenvalue `μ`. -/
@[expose]
def aacModalSeq (η μ : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => (1 + η) * μ - η
  | t + 2 => (1 + η) * μ * aacModalSeq η μ (t + 1) - η * aacModalSeq η μ t

@[simp, grind =]
theorem aacModalSeq_zero (η μ : ℝ) : aacModalSeq η μ 0 = 1 := by rfl

@[simp, grind =]
theorem aacModalSeq_one (η μ : ℝ) : aacModalSeq η μ 1 = (1 + η) * μ - η := by rfl

@[simp, grind =]
theorem aacModalSeq_add_two (η μ : ℝ) (t : ℕ) :
    aacModalSeq η μ (t + 2) =
      (1 + η) * μ * aacModalSeq η μ (t + 1) - η * aacModalSeq η μ t := by rfl

private lemma aacModalSeq_critical_eq {r μ : ℝ} (hμ : (1 + r ^ 2) * μ = 2 * r) (t : ℕ) :
    aacModalSeq (r ^ 2) μ t = r ^ t * (1 + (1 - r) * (t : ℝ)) := by
  refine nat_two_step_induction
    (fun s ↦ aacModalSeq (r ^ 2) μ s = r ^ s * (1 + (1 - r) * (s : ℝ)))
    ?_ ?_ ?_ t
  · simp
  · simp only [aacModalSeq_one, hμ, pow_one, Nat.cast_one]
    ring
  · intro k ih0 ih1
    rw [aacModalSeq_add_two, hμ, ih0, ih1]
    push_cast
    ring

private lemma aacModalSeq_oscillatory_eq {r μ c φ : ℝ}
    (hμ : (1 + r ^ 2) * μ = 2 * r * c)
    (hcos : Real.cos φ = c) (hsin : Real.sin φ ≠ 0) (t : ℕ) :
    aacModalSeq (r ^ 2) μ t =
      r ^ t * (Real.cos ((t : ℝ) * φ) + (c - r) * Real.sin ((t : ℝ) * φ) / Real.sin φ) := by
  refine nat_two_step_induction
    (fun s ↦ aacModalSeq (r ^ 2) μ s =
      r ^ s * (Real.cos ((s : ℝ) * φ) + (c - r) * Real.sin ((s : ℝ) * φ) / Real.sin φ))
    ?_ ?_ ?_ t
  · simp
  · simp only [aacModalSeq_one, hμ, pow_one, Nat.cast_one, one_mul, hcos,
      mul_div_cancel_right₀ _ hsin]
    ring
  · intro k ih0 ih1
    rw [aacModalSeq_add_two, hμ, ih0, ih1]
    set α : ℝ := (k : ℝ) * φ
    have hk1 : ((k + 1 : ℕ) : ℝ) * φ = α + φ := by
      dsimp [α]; push_cast; ring
    have hk2 : ((k + 2 : ℕ) : ℝ) * φ = α + 2 * φ := by
      dsimp [α]; push_cast; ring
    have hcheb_cos : 2 * c * Real.cos (α + φ) - Real.cos α = Real.cos (α + 2 * φ) := by
      have hadd := Real.cos_add (α + φ) φ
      have hsub := Real.cos_sub (α + φ) φ
      rw [show α + φ + φ = α + 2 * φ by ring, hcos] at hadd
      rw [show α + φ - φ = α by ring, hcos] at hsub
      linarith
    have hcheb_sin : 2 * c * Real.sin (α + φ) - Real.sin α = Real.sin (α + 2 * φ) := by
      have hadd := Real.sin_add (α + φ) φ
      have hsub := Real.sin_sub (α + φ) φ
      rw [show α + φ + φ = α + 2 * φ by ring, hcos] at hadd
      rw [show α + φ - φ = α by ring, hcos] at hsub
      linarith
    rw [hk1, hk2]
    field_simp [hsin]
    linear_combination
      r ^ (k + 2) * Real.sin φ * hcheb_cos + r ^ (k + 2) * (c - r) * hcheb_sin

private lemma abs_sin_nat_mul_le {φ : ℝ} (hsin : 0 ≤ Real.sin φ) (t : ℕ) :
    |Real.sin ((t : ℝ) * φ)| ≤ (t : ℝ) * Real.sin φ := by
  induction t with
  | zero => simp
  | succ k ih =>
    have hsplit : ((k + 1 : ℕ) : ℝ) * φ = (k : ℝ) * φ + φ := by push_cast; ring
    rw [hsplit, Real.sin_add]
    have htri := abs_add_le (Real.sin ((k : ℝ) * φ) * Real.cos φ)
      (Real.cos ((k : ℝ) * φ) * Real.sin φ)
    rw [abs_mul, abs_mul, abs_of_nonneg hsin] at htri
    have h1 : |Real.sin ((k : ℝ) * φ)| * |Real.cos φ| ≤ (k : ℝ) * Real.sin φ := by
      calc |Real.sin ((k : ℝ) * φ)| * |Real.cos φ|
          ≤ |Real.sin ((k : ℝ) * φ)| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one φ) (abs_nonneg _)
        _ = |Real.sin ((k : ℝ) * φ)| := mul_one _
        _ ≤ (k : ℝ) * Real.sin φ := ih
    have h2 : |Real.cos ((k : ℝ) * φ)| * Real.sin φ ≤ 1 * Real.sin φ :=
      mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) hsin
    push_cast
    linarith

private lemma linear_mul_pow_le_two_mul_rpow_half {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (t : ℕ) :
    (2 + (1 - r) * (t : ℝ)) * r ^ t ≤ 2 * r ^ ((t : ℝ) / 2) := by
  have hr_exp : r ≤ Real.exp (-(1 - r)) := by
    have h := Real.add_one_le_exp (-(1 - r))
    linarith
  have ht_half_nonneg : 0 ≤ (t : ℝ) / 2 := by positivity
  have hrpow_le : r ^ ((t : ℝ) / 2) ≤ Real.exp (-((1 - r) * (t : ℝ) / 2)) := by
    calc r ^ ((t : ℝ) / 2)
        ≤ (Real.exp (-(1 - r))) ^ ((t : ℝ) / 2) :=
          Real.rpow_le_rpow hr0.le hr_exp ht_half_nonneg
      _ = Real.exp (-(1 - r) * ((t : ℝ) / 2)) := (Real.exp_mul (-(1 - r)) ((t : ℝ) / 2)).symm
      _ = Real.exp (-((1 - r) * (t : ℝ) / 2)) := by ring_nf
  have hlin_le : 2 + (1 - r) * (t : ℝ) ≤ 2 * Real.exp ((1 - r) * (t : ℝ) / 2) := by
    have h := Real.add_one_le_exp ((1 - r) * (t : ℝ) / 2)
    linarith
  have hlin_nonneg : 0 ≤ 2 + (1 - r) * (t : ℝ) := by
    have : 0 ≤ 1 - r := sub_nonneg.mpr hr1
    positivity
  have hprod_le : (2 + (1 - r) * (t : ℝ)) * r ^ ((t : ℝ) / 2) ≤ 2 := by
    calc (2 + (1 - r) * (t : ℝ)) * r ^ ((t : ℝ) / 2)
        ≤ (2 * Real.exp ((1 - r) * (t : ℝ) / 2)) * Real.exp (-((1 - r) * (t : ℝ) / 2)) :=
          mul_le_mul hlin_le hrpow_le (Real.rpow_nonneg hr0.le _) (by positivity)
      _ = 2 * (Real.exp ((1 - r) * (t : ℝ) / 2) * Real.exp (-((1 - r) * (t : ℝ) / 2))) := by ring
      _ = 2 * Real.exp (((1 - r) * (t : ℝ) / 2) + -((1 - r) * (t : ℝ) / 2)) := by
          rw [← Real.exp_add]
      _ = 2 := by simp
  have hpow_split : r ^ t = r ^ ((t : ℝ) / 2) * r ^ ((t : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr0]
    congr 1
    ring
  rw [hpow_split, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hprod_le (Real.rpow_nonneg hr0.le _)

/-- Uniform modal polynomial bound: for `0 ≤ σ₂ < 1` and every `μ ∈ [0, σ₂]`,
`|aacModalSeq (aacMomentum σ₂) μ t| ≤ 2 * aacRoot σ₂ ^ (t / 2)`. -/
theorem abs_aacModalSeq_le {σ₂ μ : ℝ} (hσ₀ : 0 ≤ σ₂) (hσ₁ : σ₂ < 1)
    (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ σ₂) (t : ℕ) :
    |aacModalSeq (aacMomentum σ₂) μ t| ≤ 2 * aacRoot σ₂ ^ ((t : ℝ) / 2) := by
  rcases eq_or_lt_of_le hσ₀ with rfl | hσ_pos
  · have hμ_zero : μ = 0 := le_antisymm hμ₁ hμ₀
    subst hμ_zero
    rw [aacMomentum_zero, aacRoot_zero]
    cases t with
    | zero => norm_num
    | succ k =>
      have hseq0 : aacModalSeq 0 0 (k + 1) = 0 := by
        cases k with
        | zero => simp
        | succ k' => simp
      have hexp_ne : ((k + 1 : ℕ) : ℝ) / 2 ≠ 0 := by positivity
      rw [hseq0, abs_zero, Real.zero_rpow hexp_ne, mul_zero]
  · set r := aacRoot σ₂
    have hr_pos : 0 < r := aacRoot_pos hσ_pos
    have hr_lt : r < 1 := aacRoot_lt_one hσ₁
    have hη : aacMomentum σ₂ = r ^ 2 := (aacRoot_sq hσ₀ hσ₁.le).symm
    have h2r : (1 + r ^ 2) * σ₂ = 2 * r := by
      rw [← hη]
      exact one_add_aacMomentum_mul σ₂
    suffices hlin : |aacModalSeq (r ^ 2) μ t| ≤ (2 + (1 - r) * (t : ℝ)) * r ^ t by
      rw [hη]
      exact hlin.trans (linear_mul_pow_le_two_mul_rpow_half hr_pos hr_lt.le t)
    rcases eq_or_lt_of_le hμ₁ with rfl | hμ_lt
    · rw [aacModalSeq_critical_eq h2r t, abs_mul, abs_of_nonneg (pow_nonneg hr_pos.le t)]
      have hpos_fac : 0 ≤ 1 + (1 - r) * (t : ℝ) := by
        have : 0 ≤ 1 - r := sub_nonneg.mpr hr_lt.le
        positivity
      rw [abs_of_nonneg hpos_fac, mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr_pos.le t)
    · set c := μ / σ₂
      have hc0 : 0 ≤ c := div_nonneg hμ₀ hσ_pos.le
      have hc1 : c < 1 := (div_lt_one hσ_pos).mpr hμ_lt
      have hμ_eq : (1 + r ^ 2) * μ = 2 * r * c := by
        have hμc : μ = σ₂ * c := (mul_div_cancel₀ μ hσ_pos.ne').symm
        calc (1 + r ^ 2) * μ = ((1 + r ^ 2) * σ₂) * c := by rw [hμc]; ring
          _ = 2 * r * c := by rw [h2r]
      set φ := Real.arccos c
      have hcos : Real.cos φ = c := Real.cos_arccos (by linarith) hc1.le
      have hsin_eq : Real.sin φ = Real.sqrt (1 - c ^ 2) := Real.sin_arccos c
      have hc_sq : c ^ 2 < 1 := by
        have := mul_self_lt_mul_self hc0 hc1
        simpa [sq] using this
      have hsin_pos : 0 < Real.sin φ := by
        rw [hsin_eq]
        exact Real.sqrt_pos.mpr (sub_pos.mpr hc_sq)
      rw [aacModalSeq_oscillatory_eq hμ_eq hcos hsin_pos.ne' t, abs_mul,
        abs_of_nonneg (pow_nonneg hr_pos.le t), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr_pos.le t)
      have hrew : Real.cos ((t : ℝ) * φ) + (c - r) * Real.sin ((t : ℝ) * φ) / Real.sin φ =
          (Real.cos ((t : ℝ) * φ) -
            ((1 - Real.cos φ) / Real.sin φ) * Real.sin ((t : ℝ) * φ)) +
            (1 - r) * (Real.sin ((t : ℝ) * φ) / Real.sin φ) := by
        rw [hcos]
        field_simp [hsin_pos.ne']
        ring
      rw [hrew]
      have h1_sub_cos_le_sin : 1 - Real.cos φ ≤ Real.sin φ := by
        have hsq : (1 - Real.cos φ) ^ 2 ≤ Real.sin φ ^ 2 := by
          have hpyth := Real.cos_sq_add_sin_sq φ
          have hcos_le1 : Real.cos φ ≤ 1 := Real.cos_le_one φ
          have hcos_nn : 0 ≤ Real.cos φ := by linarith
          nlinarith
        exact le_of_sq_le_sq hsq hsin_pos.le
      have htan_half_abs : |(1 - Real.cos φ) / Real.sin φ| ≤ 1 := by
        have hnn : 0 ≤ (1 - Real.cos φ) / Real.sin φ :=
          div_nonneg (sub_nonneg.mpr (Real.cos_le_one φ)) hsin_pos.le
        rw [abs_of_nonneg hnn]
        exact (div_le_one hsin_pos).mpr h1_sub_cos_le_sin
      have hterm1 : |Real.cos ((t : ℝ) * φ) -
          ((1 - Real.cos φ) / Real.sin φ) * Real.sin ((t : ℝ) * φ)| ≤ 2 := by
        have hsub := abs_sub (Real.cos ((t : ℝ) * φ))
          (((1 - Real.cos φ) / Real.sin φ) * Real.sin ((t : ℝ) * φ))
        rw [abs_mul] at hsub
        have hmul_le : |(1 - Real.cos φ) / Real.sin φ| * |Real.sin ((t : ℝ) * φ)| ≤ 1 * 1 :=
          mul_le_mul htan_half_abs (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
        linarith [Real.abs_cos_le_one ((t : ℝ) * φ)]
      have hterm2 : |(1 - r) * (Real.sin ((t : ℝ) * φ) / Real.sin φ)| ≤ (1 - r) * (t : ℝ) := by
        have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr_lt.le
        rw [abs_mul, abs_div, abs_of_nonneg h1r, abs_of_pos hsin_pos]
        refine mul_le_mul_of_nonneg_left ?_ h1r
        exact (div_le_iff₀ hsin_pos).mpr (abs_sin_nat_mul_le hsin_pos.le t)
      exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)

/-- Counterexample on the 3-agent complete graph `G = ⊤` with weight matrix
`W = (3 / 5) • 1 + (2 / 15) • 1 1ᵀ` (`σ₂(W) = 3 / 5`) demonstrating that after one step of
accelerated average consensus (`T = 1`), the consensus residual strictly exceeds both single-step
contraction factors `aacRoot (3 / 5) * ‖Π * z‖` and `(1 - √(1 - 3 / 5)) * ‖Π * z‖`. -/
theorem aacIter_eq17_counterexample :
    let G : SimpleGraph (Fin 3) := ⊤
    let W : Matrix (Fin 3) (Fin 3) ℝ :=
      (3 / 5 : ℝ) • 1 + (2 / 15 : ℝ) • Matrix.of (fun _ _ ↦ 1)
    let hm : 2 ≤ 3 := by decide
    let z : Matrix (Fin 3) (Fin 1) ℝ :=
      ofAgentRows ![EuclideanSpace.single 0 1, -EuclideanSpace.single 0 1, 0]
    ∃ hgossip : IsGossipWeightMatrix G W hm,
      secondSingularValue hgossip.isNetworkWeightMatrix.1 hm = 3 / 5 ∧
        aacRoot (3 / 5) * ‖Matrix.consensusProjMatrix (Fin 3) * z‖ <
          ‖aacIter W (aacMomentum (3 / 5)) z 1 - consensusMat 3 (rowAvg z)‖ ∧
        (1 - Real.sqrt (1 - 3 / 5)) * ‖Matrix.consensusProjMatrix (Fin 3) * z‖ <
          ‖aacIter W (aacMomentum (3 / 5)) z 1 - consensusMat 3 (rowAvg z)‖ := by
  dsimp only
  let G : SimpleGraph (Fin 3) := ⊤
  let W : Matrix (Fin 3) (Fin 3) ℝ :=
    (3 / 5 : ℝ) • 1 + (2 / 15 : ℝ) • Matrix.of (fun _ _ ↦ 1)
  have hm : 2 ≤ 3 := by decide
  let z : Matrix (Fin 3) (Fin 1) ℝ :=
    ofAgentRows ![EuclideanSpace.single 0 1, -EuclideanSpace.single 0 1, 0]
  have hW_symm : W.IsSymm := by
    ext i j
    simp [W, Matrix.one_apply, eq_comm]
  have hWh : W.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hW_symm
  have hW_nonneg_entry : ∀ i j : Fin 3, 0 ≤ W i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [W]
  have hW_supp : ∀ i j : Fin 3, W i j ≠ 0 ↔ (G.Adj i j ∨ i = j) := by
    intro i j
    have hG_all : G.Adj i j ∨ i = j := by
      by_cases hij : i = j
      · exact Or.inr hij
      · exact Or.inl hij
    rw [iff_true_intro hG_all, iff_true]
    fin_cases i <;> fin_cases j <;> norm_num [W]
  have hW_psd : (0 : Matrix (Fin 3) (Fin 3) ℝ) ≤ W := by
    rw [Matrix.nonneg_iff_posSemidef]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hWh fun v ↦ ?_
    rw [star_trivial]
    have hquad : v ⬝ᵥ (W *ᵥ v) =
        (3 / 5 : ℝ) * (v ⬝ᵥ v) + (2 / 15 : ℝ) * (∑ i : Fin 3, v i) ^ 2 := by
      change v ⬝ᵥ (((3 / 5 : ℝ) • 1 + (2 / 15 : ℝ) • Matrix.of (fun _ _ : Fin 3 ↦ 1)) *ᵥ v) = _
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      congr 1
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_three]
      ring
    rw [hquad]
    have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
    positivity
  have hW_le_one : W ≤ 1 := by
    rw [Matrix.le_iff]
    have h1W_eq : (1 : Matrix (Fin 3) (Fin 3) ℝ) - W =
        (2 / 5 : ℝ) • Matrix.consensusProjMatrix (Fin 3) := by
      ext i j
      simp only [W, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.consensusProjMatrix_apply, Matrix.of_apply, smul_eq_mul, Fintype.card_fin]
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
    rw [h1W_eq]
    exact Matrix.posSemidef_consensusProjMatrix.smul (by norm_num)
  have hW_one : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
    ext i
    fin_cases i <;> norm_num [W, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hnet : IsNetworkWeightMatrix G W :=
    isNetworkWeightMatrix_iff.mpr ⟨hW_symm, hW_supp, hW_psd, hW_le_one, hW_one⟩
  have hgossip : IsGossipWeightMatrix G W hm :=
    isGossipWeightMatrix_of_nonneg hm SimpleGraph.connected_top hnet hW_nonneg_entry
  have hσ : secondSingularValue hgossip.isNetworkWeightMatrix.1 hm = 3 / 5 := by
    have hmin_poly : (W - 1) * (W - (3 / 5 : ℝ) • 1) = 0 := by
      ext i k
      fin_cases i <;> fin_cases k <;>
        norm_num [W, Matrix.mul_apply, Fin.sum_univ_three]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3)))
    set hWh' := Matrix.isHermitian_iff_isSymm.mpr hgossip.isNetworkWeightMatrix.1
    set idx1 : Fin (Fintype.card (Fin 3)) := ⟨1, by simp⟩
    set u : Fin 3 → ℝ := ⇑(hWh'.eigenvectorBasis (e idx1))
    set lam : ℝ := secondSingularValue hgossip.isNetworkWeightMatrix.1 hm
    have hWu : W *ᵥ u = lam • u := by
      have h1 := hWh'.mulVec_eigenvectorBasis (e idx1)
      rw [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hWh'] at h1
      exact h1
    have hu_norm : u ⬝ᵥ u = 1 := by
      have h1 := hWh'.eigenvectorBasis.inner_eq_one (e idx1)
      rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
    have hpoly_u : ((lam - 1) * (lam - 3 / 5)) • u = 0 := by
      have h0 : ((W - 1) * (W - (3 / 5 : ℝ) • 1)) *ᵥ u = 0 := by rw [hmin_poly, Matrix.zero_mulVec]
      rw [← Matrix.mulVec_mulVec] at h0
      have hstep1 : (W - (3 / 5 : ℝ) • 1) *ᵥ u = (lam - 3 / 5) • u := by
        ext k
        simp [Matrix.sub_mulVec, Matrix.smul_mulVec, hWu]
        ring
      have hstep2 : (W - 1) *ᵥ ((lam - 3 / 5) • u) = ((lam - 1) * (lam - 3 / 5)) • u := by
        ext k
        simp [Matrix.mulVec_smul, Matrix.sub_mulVec, hWu]
        ring
      rwa [hstep1, hstep2] at h0
    have hprod0 : (lam - 1) * (lam - 3 / 5) = 0 := by
      have hdot := congrArg (u ⬝ᵥ ·) hpoly_u
      rw [dotProduct_smul, dotProduct_zero, smul_eq_mul, hu_norm, mul_one] at hdot
      exact hdot
    have hlt1 : lam < 1 := hgossip.secondSingularValue_lt_one
    rcases mul_eq_zero.mp hprod0 with h1 | h35
    · linarith
    · linarith
  have hsqrt_45 : Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    have h1 : (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 := by norm_num
    rw [h1, Real.sqrt_sq (by norm_num)]
  have hη : aacMomentum (3 / 5) = 1 / 9 := by
    rw [aacMomentum_def, hsqrt_45]
    norm_num
  have hroot : aacRoot (3 / 5) = 1 / 3 := by
    rw [aacRoot_def, hsqrt_45]
    norm_num
  have havg_z : rowAvg z = 0 := by
    ext j
    fin_cases j
    rw [rowAvg_apply, Fin.sum_univ_three]
    simp [z, ofAgentRows_apply, EuclideanSpace.single]
  have hcons_z : consensusMat 3 (rowAvg z) = 0 := by
    rw [havg_z]
    ext i j
    simp [consensusMat_apply]
  have hproj_z : Matrix.consensusProjMatrix (Fin 3) * z = z := by
    rw [consensusProjMatrix_mul_eq (by decide : 0 < 3) z, hcons_z, sub_zero]
  have hWz : W * z = (3 / 5 : ℝ) • z := by
    ext i j
    fin_cases j
    fin_cases i <;>
      simp [W, z, Matrix.mul_apply, Fin.sum_univ_three, ofAgentRows_apply,
        EuclideanSpace.single]
  have hiter1 : aacIter W (aacMomentum (3 / 5)) z 1 - consensusMat 3 (rowAvg z) =
      (5 / 9 : ℝ) • z := by
    rw [hcons_z, sub_zero, aacIter_one, hη, hWz, smul_smul, ← sub_smul]
    norm_num
  have hnorm_z : ‖z‖ = Real.sqrt 2 := by
    have hsq : ‖z‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Fin.sum_univ_three]
      simp [z, ofAgentRows_apply, EuclideanSpace.single]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg z), hsq]
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlhs_norm : ‖aacIter W (aacMomentum (3 / 5)) z 1 - consensusMat 3 (rowAvg z)‖ =
      (5 / 9 : ℝ) * Real.sqrt 2 := by
    rw [hiter1, norm_smul, Real.norm_of_nonneg (by norm_num), hnorm_z]
  refine ⟨hgossip, hσ, ?_, ?_⟩
  · rw [hroot, hproj_z, hnorm_z, hlhs_norm]
    exact mul_lt_mul_of_pos_right (by norm_num) hsqrt2_pos
  · rw [hproj_z, hnorm_z, hlhs_norm]
    refine mul_lt_mul_of_pos_right ?_ hsqrt2_pos
    have hlt_sqrt : (5 / 9 : ℝ) < Real.sqrt (1 - 3 / 5) := by
      have hsq : (5 / 9 : ℝ) ^ 2 < 1 - 3 / 5 := by norm_num
      have h1 : Real.sqrt ((5 / 9 : ℝ) ^ 2) < Real.sqrt (1 - 3 / 5) :=
        Real.sqrt_lt_sqrt (by norm_num) hsq
      rwa [Real.sqrt_sq (by norm_num)] at h1
    linarith

private def colVec {m n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ x i j)

private lemma frobenius_norm_sq_eq_sum_colVec {m n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ) :
    ‖x‖ ^ 2 = ∑ j : Fin n, ‖colVec x j‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [colVec, sq]

private lemma inner_eigenvector_colVec_aacIter {m n : ℕ} {W : Matrix (Fin m) (Fin m) ℝ}
    (hWh : W.IsHermitian) (η : ℝ) (y : Matrix (Fin m) (Fin n) ℝ)
    (k : Fin m) (j : Fin n) (t : ℕ) :
    ⟪hWh.eigenvectorBasis k, colVec (aacIter W η y t) j⟫_ℝ =
      aacModalSeq η (hWh.eigenvalues k) t * ⟪hWh.eigenvectorBasis k, colVec y j⟫_ℝ := by
  have hmul : ∀ x : Matrix (Fin m) (Fin n) ℝ,
      ⟪hWh.eigenvectorBasis k, colVec (W * x) j⟫_ℝ =
        hWh.eigenvalues k * ⟪hWh.eigenvectorBasis k, colVec x j⟫_ℝ := fun x ↦ by
    have hcol : colVec (W * x) j = W.toEuclideanLin (colVec x j) := by
      ext i
      simp [colVec, Matrix.toLpLin_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hcol, ← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hWh) (hWh.eigenvectorBasis k) _,
      hWh.toEuclideanLin_eigenvectorBasis, inner_smul_left, conj_trivial,
      RCLike.ofReal_real_eq_id, id_eq]
  have hlin : ∀ a b : ℝ, ∀ u v : Matrix (Fin m) (Fin n) ℝ,
      colVec (a • u - b • v) j = a • colVec u j - b • colVec v j := fun a b u v ↦ by
    ext i
    simp [colVec]
  refine nat_two_step_induction
    (fun s ↦ ⟪hWh.eigenvectorBasis k, colVec (aacIter W η y s) j⟫_ℝ =
      aacModalSeq η (hWh.eigenvalues k) s * ⟪hWh.eigenvectorBasis k, colVec y j⟫_ℝ)
    ?_ ?_ ?_ t
  · simp
  · rw [aacIter_one, hlin, inner_sub_right, inner_smul_right, inner_smul_right, hmul,
      aacModalSeq_one]
    ring
  · intro s ih0 ih1
    rw [aacIter_add_two, hlin, inner_sub_right, inner_smul_right, inner_smul_right, hmul,
      ih0, ih1, aacModalSeq_add_two]
    ring

/-- Sharp repaired contraction bound in terms of `aacRoot σ₂`: for any gossip weight matrix `W`
with `σ₂ = secondSingularValue`, accelerated average consensus satisfies
`‖aacIter W (aacMomentum σ₂) z t - consensusMat m (rowAvg z)‖`
`≤ 2 * aacRoot σ₂ ^ (t / 2) * ‖Π * z‖`. -/
theorem norm_aacIter_sub_consensusMat_le {m n : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} {hm : 2 ≤ m} (hg : IsGossipWeightMatrix G W hm)
    (z : Matrix (Fin m) (Fin n) ℝ) (t : ℕ) :
    let σ₂ := secondSingularValue hg.isNetworkWeightMatrix.1 hm
    ‖aacIter W (aacMomentum σ₂) z t - consensusMat m (rowAvg z)‖ ≤
      2 * aacRoot σ₂ ^ ((t : ℝ) / 2) * ‖Matrix.consensusProjMatrix (Fin m) * z‖ := by
  dsimp only
  set hnet := hg.isNetworkWeightMatrix
  set σ₂ := secondSingularValue hnet.1 hm
  set η := aacMomentum σ₂
  set B : ℝ := 2 * aacRoot σ₂ ^ ((t : ℝ) / 2)
  have hm0 : 0 < m := by omega
  have hσ₀ : 0 ≤ σ₂ := secondSingularValue_nonneg hnet hm
  have hσ₁ : σ₂ < 1 := hg.secondSingularValue_lt_one
  have hB_nn : 0 ≤ B := mul_nonneg zero_le_two (Real.rpow_nonneg (aacRoot_nonneg hσ₀) _)
  rw [aacIter_sub_consensusMat_rowAvg hnet hm0 η z t]
  set y := Matrix.consensusProjMatrix (Fin m) * z
  have hWh : W.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hnet.1
  have hW_psd : W.PosSemidef := Matrix.LE.le.posSemidef (isNetworkWeightMatrix_iff.mp hnet).2.2.1
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  let R : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Matrix.consensusUnitVec (Fin m))
  have hWR : W.toEuclideanLin R = R := by
    ext i
    have h1 : W *ᵥ (fun _ : Fin m ↦ (1 : ℝ)) = fun _ ↦ 1 :=
      (isNetworkWeightMatrix_iff.mp hnet).2.2.2.2
    have hcu : ∀ k : Fin m, Matrix.consensusUnitVec (Fin m) k =
        (Real.sqrt (Fintype.card (Fin m)))⁻¹ := fun k ↦ Matrix.consensusUnitVec_apply k
    have hWr : (W *ᵥ Matrix.consensusUnitVec (Fin m)) i = Matrix.consensusUnitVec (Fin m) i := by
      have hmul := congrFun (congrArg ((Real.sqrt (Fintype.card (Fin m)))⁻¹ • ·) h1) i
      simp only [Pi.smul_apply, smul_eq_mul, mul_one, Matrix.mulVec, dotProduct] at hmul ⊢
      simp_rw [hcu, ← Finset.sum_mul]
      simpa [mul_comm] using hmul
    simpa [R, Matrix.toLpLin_apply] using hWr
  have hR_coord : ∀ idx : Fin (Fintype.card (Fin m)), 1 ≤ idx.val →
      ⟪hWh.eigenvectorBasis (e idx), R⟫_ℝ = 0 := fun idx hidx ↦ by
    have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hWh) (hWh.eigenvectorBasis (e idx)) R
    rw [hWh.toEuclideanLin_eigenvectorBasis, hWR, inner_smul_left, conj_trivial,
      Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hWh] at hsym
    have hidx_lt : hWh.eigenvalues₀ idx < 1 :=
      (hWh.eigenvalues₀_antitone (Fin.le_def.mpr hidx)).trans_lt hσ₁
    have hcoeff : (hWh.eigenvalues₀ idx - 1) * ⟪hWh.eigenvectorBasis (e idx), R⟫_ℝ = 0 := by
      change hWh.eigenvalues₀ idx * ⟪hWh.eigenvectorBasis (e idx), R⟫_ℝ =
        ⟪hWh.eigenvectorBasis (e idx), R⟫_ℝ at hsym
      linarith
    exact (mul_eq_zero.mp hcoeff).resolve_left (sub_ne_zero.mpr hidx_lt.ne)
  let j0 : Fin (Fintype.card (Fin m)) := ⟨0, by simp; omega⟩
  have hR_repr : R = ⟪hWh.eigenvectorBasis (e j0), R⟫_ℝ • hWh.eigenvectorBasis (e j0) := by
    have hfull := (hWh.eigenvectorBasis.sum_repr' R).symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (e j0))] at hfull
    have hrest : ∑ k ∈ Finset.univ.erase (e j0),
        ⟪hWh.eigenvectorBasis k, R⟫_ℝ • hWh.eigenvectorBasis k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      obtain ⟨idx, rfl⟩ := e.surjective k
      have hne : idx ≠ j0 := fun h ↦ by simp [h] at hk
      have hpos : 1 ≤ idx.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne)
      rw [hR_coord idx hpos, zero_smul]
    rw [hrest, add_zero] at hfull
    exact hfull
  have hR_coeff_ne : ⟪hWh.eigenvectorBasis (e j0), R⟫_ℝ ≠ 0 := by
    intro h0
    have hR0 : R = 0 := by rw [hR_repr, h0, zero_smul]
    have hdot : Matrix.consensusUnitVec (Fin m) ⬝ᵥ Matrix.consensusUnitVec (Fin m) = 1 :=
      Matrix.consensusUnitVec_dotProduct_self
    have hdot0 : Matrix.consensusUnitVec (Fin m) ⬝ᵥ Matrix.consensusUnitVec (Fin m) = 0 := by
      have hfun : Matrix.consensusUnitVec (Fin m) = 0 := congrArg WithLp.ofLp hR0
      simp [hfun]
    linarith
  have hy_j0 : ∀ j : Fin n, ⟪hWh.eigenvectorBasis (e j0), colVec y j⟫_ℝ = 0 := fun j ↦ by
    have hsum_y : ∑ i : Fin m, y i j = 0 := by
      have h1 : (fun _ : Fin m ↦ (1 : ℝ)) ⬝ᵥ
          (Matrix.consensusProjMatrix (Fin m) *ᵥ fun i ↦ z i j) = 0 :=
        Matrix.const_dotProduct_consensusProjMatrix 1 _
      simpa [dotProduct, y, Matrix.mul_apply, Matrix.mulVec] using h1
    have hRy : ⟪R, colVec y j⟫_ℝ = 0 := by
      simp only [R, colVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Matrix.consensusUnitVec_apply]
      rw [← Finset.sum_mul, hsum_y, zero_mul]
    rw [hR_repr, inner_smul_left, conj_trivial] at hRy
    exact (mul_eq_zero.mp hRy).resolve_left hR_coeff_ne
  have hsq : ‖aacIter W η y t‖ ^ 2 ≤ (B * ‖y‖) ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_colVec, mul_pow, frobenius_norm_sq_eq_sum_colVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← hWh.eigenvectorBasis.sum_sq_norm_inner_right (colVec (aacIter W η y t) j),
      ← hWh.eigenvectorBasis.sum_sq_norm_inner_right (colVec y j),
      ← e.sum_comp, ← e.sum_comp, Finset.mul_sum]
    refine Finset.sum_le_sum fun idx _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs]
    rw [inner_eigenvector_colVec_aacIter hWh η y (e idx) j t, mul_pow]
    rcases Nat.eq_zero_or_pos idx.val with h0 | hpos
    · have hidx0 : idx = j0 := Fin.ext h0
      rw [hidx0, hy_j0 j]
      simp
    · have heig_eq : hWh.eigenvalues (e idx) = hWh.eigenvalues₀ idx :=
        Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hWh idx
      have hμ₀ : 0 ≤ hWh.eigenvalues₀ idx := by
        have hnn : 0 ≤ hW_psd.isHermitian.eigenvalues (e idx) := hW_psd.eigenvalues_nonneg (e idx)
        simpa [heig_eq] using hnn
      have hμ₁ : hWh.eigenvalues₀ idx ≤ σ₂ := by
        change hWh.eigenvalues₀ idx ≤ secondSingularValue hnet.1 hm
        rw [secondSingularValue_def]
        exact hWh.eigenvalues₀_antitone (Fin.le_def.mpr hpos)
      have hmod := abs_aacModalSeq_le hσ₀ hσ₁ hμ₀ hμ₁ t
      have hmod_sq : aacModalSeq η (hWh.eigenvalues (e idx)) t ^ 2 ≤ B ^ 2 := by
        rw [heig_eq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hmod 2
      exact mul_le_mul_of_nonneg_right hmod_sq (sq_nonneg _)
  exact le_of_sq_le_sq hsq (mul_nonneg hB_nn (norm_nonneg y))

/-- Repaired contraction bound in terms of `1 - √(1 - σ₂)`:
`‖aacIter W (aacMomentum σ₂) z t - consensusMat m (rowAvg z)‖`
`≤ 2 * (1 - √(1 - σ₂))^(t / 2) * ‖Π * z‖`. -/
theorem norm_aacIter_sub_consensusMat_le_one_sub_sqrt {m n : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} {hm : 2 ≤ m} (hg : IsGossipWeightMatrix G W hm)
    (z : Matrix (Fin m) (Fin n) ℝ) (t : ℕ) :
    let σ₂ := secondSingularValue hg.isNetworkWeightMatrix.1 hm
    ‖aacIter W (aacMomentum σ₂) z t - consensusMat m (rowAvg z)‖ ≤
      2 * (1 - Real.sqrt (1 - σ₂)) ^ ((t : ℝ) / 2) *
        ‖Matrix.consensusProjMatrix (Fin m) * z‖ := by
  dsimp only
  set hnet := hg.isNetworkWeightMatrix
  set σ₂ := secondSingularValue hnet.1 hm
  have hσ₀ : 0 ≤ σ₂ := secondSingularValue_nonneg hnet hm
  have hσ₁ : σ₂ ≤ 1 := secondSingularValue_le_one hnet hm
  have hr_le : aacRoot σ₂ ≤ 1 - Real.sqrt (1 - σ₂) := aacRoot_le_one_sub_sqrt hσ₀ hσ₁
  have hrpow_le : aacRoot σ₂ ^ ((t : ℝ) / 2) ≤ (1 - Real.sqrt (1 - σ₂)) ^ ((t : ℝ) / 2) :=
    Real.rpow_le_rpow (aacRoot_nonneg hσ₀) hr_le (by positivity)
  refine (norm_aacIter_sub_consensusMat_le hg z t).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hrpow_le zero_le_two) (norm_nonneg _)

/-- Exponential repaired contraction bound:
`‖aacIter W (aacMomentum σ₂) z t - consensusMat m (rowAvg z)‖`
`≤ 2 * exp(-(√(1 - σ₂) * t / 2)) * ‖Π * z‖`. -/
theorem norm_aacIter_sub_consensusMat_le_exp {m n : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} {hm : 2 ≤ m} (hg : IsGossipWeightMatrix G W hm)
    (z : Matrix (Fin m) (Fin n) ℝ) (t : ℕ) :
    let σ₂ := secondSingularValue hg.isNetworkWeightMatrix.1 hm
    ‖aacIter W (aacMomentum σ₂) z t - consensusMat m (rowAvg z)‖ ≤
      2 * Real.exp (-(Real.sqrt (1 - σ₂) * (t : ℝ) / 2)) *
        ‖Matrix.consensusProjMatrix (Fin m) * z‖ := by
  dsimp only
  set hnet := hg.isNetworkWeightMatrix
  set σ₂ := secondSingularValue hnet.1 hm
  have hσ₀ : 0 ≤ σ₂ := secondSingularValue_nonneg hnet hm
  have h1_sub_nn : 0 ≤ 1 - Real.sqrt (1 - σ₂) := by
    have hsqrt_le : Real.sqrt (1 - σ₂) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt (sub_le_self 1 hσ₀)
    linarith
  have hexp1 : 1 - Real.sqrt (1 - σ₂) ≤ Real.exp (-Real.sqrt (1 - σ₂)) := by
    have h := Real.add_one_le_exp (-Real.sqrt (1 - σ₂))
    linarith
  have hrpow_le : (1 - Real.sqrt (1 - σ₂)) ^ ((t : ℝ) / 2) ≤
      Real.exp (-(Real.sqrt (1 - σ₂) * (t : ℝ) / 2)) := by
    calc (1 - Real.sqrt (1 - σ₂)) ^ ((t : ℝ) / 2)
        ≤ (Real.exp (-Real.sqrt (1 - σ₂))) ^ ((t : ℝ) / 2) :=
          Real.rpow_le_rpow h1_sub_nn hexp1 (by positivity)
      _ = Real.exp (-Real.sqrt (1 - σ₂) * ((t : ℝ) / 2)) :=
          (Real.exp_mul (-Real.sqrt (1 - σ₂)) ((t : ℝ) / 2)).symm
      _ = Real.exp (-(Real.sqrt (1 - σ₂) * (t : ℝ) / 2)) := by ring_nf
  refine (norm_aacIter_sub_consensusMat_le_one_sub_sqrt hg z t).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hrpow_le zero_le_two) (norm_nonneg _)

end Contraction

/-! ### 3. Consensus Proximal Subproblem and Inner-Loop Complexity -/

section ProximalSubproblem

/-- Consensus-penalty proximal subproblem objective
`(L / 2) * ‖x - z‖² + (β₀ / (2 * ϑ)) * ‖Π * x‖²`. -/
@[expose]
def consensusProxObj {m n : ℕ} (L β₀ ϑ : ℝ) (z x : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (L / 2) * ‖x - z‖ ^ 2 + (β₀ / (2 * ϑ)) * ‖Matrix.consensusProjMatrix (Fin m) * x‖ ^ 2

theorem consensusProxObj_def {m n : ℕ} (L β₀ ϑ : ℝ) (z x : Matrix (Fin m) (Fin n) ℝ) :
    consensusProxObj L β₀ ϑ z x =
      (L / 2) * ‖x - z‖ ^ 2 + (β₀ / (2 * ϑ)) * ‖Matrix.consensusProjMatrix (Fin m) * x‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem consensusProxObj_apply {m n : ℕ} (L β₀ ϑ : ℝ) (z x : Matrix (Fin m) (Fin n) ℝ) :
    consensusProxObj L β₀ ϑ z x =
      (L / 2) * ‖x - z‖ ^ 2 + (β₀ / (2 * ϑ)) * ‖Matrix.consensusProjMatrix (Fin m) * x‖ ^ 2 := by
  rfl

/-- Closed-form exact minimizer `(L * ϑ + β₀)⁻¹ • ((L * ϑ) • z + β₀ • consensusMat m (rowAvg z))`
of `consensusProxObj L β₀ ϑ z`. -/
@[expose]
def consensusProxExact {m n : ℕ} (L β₀ ϑ : ℝ)
    (z : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  (L * ϑ + β₀)⁻¹ • ((L * ϑ) • z + β₀ • consensusMat m (rowAvg z))

theorem consensusProxExact_def {m n : ℕ} (L β₀ ϑ : ℝ) (z : Matrix (Fin m) (Fin n) ℝ) :
    consensusProxExact L β₀ ϑ z =
      (L * ϑ + β₀)⁻¹ • ((L * ϑ) • z + β₀ • consensusMat m (rowAvg z)) := by rfl

@[simp, grind =]
theorem consensusProxExact_apply {m n : ℕ} (L β₀ ϑ : ℝ) (z : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    consensusProxExact L β₀ ϑ z i j =
      (L * ϑ + β₀)⁻¹ * (L * ϑ * z i j + β₀ * rowAvg z j) := by
  simp [consensusProxExact]

/-- First-order optimality identity for `consensusProxExact`:
`L • (x* - z) + (β₀ / ϑ) • (Π * (Π * x*)) = 0` when `0 < m`, `0 < L`, `0 < β₀`, `0 < ϑ`. -/
theorem consensusProxExact_opt_eq {m n : ℕ} {L β₀ ϑ : ℝ}
    (hm : 0 < m) (hL : 0 < L) (hβ₀ : 0 < β₀) (hϑ : 0 < ϑ)
    (z : Matrix (Fin m) (Fin n) ℝ) :
    L • (consensusProxExact L β₀ ϑ z - z) +
      (β₀ / ϑ) • (Matrix.consensusProjMatrix (Fin m) *
        (Matrix.consensusProjMatrix (Fin m) * consensusProxExact L β₀ ϑ z)) = 0 := by
  have hden : 0 < L * ϑ + β₀ := add_pos (mul_pos hL hϑ) hβ₀
  have hsub : consensusProxExact L β₀ ϑ z - z =
      -((L * ϑ + β₀)⁻¹ * β₀) • (Matrix.consensusProjMatrix (Fin m) * z) := by
    have hz_id : z = (L * ϑ + β₀)⁻¹ • ((L * ϑ) • z + β₀ • z) := by
      rw [← add_smul, smul_smul, inv_mul_cancel₀ hden.ne', one_smul]
    calc consensusProxExact L β₀ ϑ z - z
        = (L * ϑ + β₀)⁻¹ • ((L * ϑ) • z + β₀ • consensusMat m (rowAvg z)) -
            (L * ϑ + β₀)⁻¹ • ((L * ϑ) • z + β₀ • z) := by
            rw [consensusProxExact_def, ← hz_id]
      _ = -((L * ϑ + β₀)⁻¹ * β₀) • (Matrix.consensusProjMatrix (Fin m) * z) := by
            rw [← smul_sub, add_sub_add_left_eq_sub, ← smul_sub, smul_smul,
              consensusProjMatrix_mul_eq hm z, ← neg_sub z (consensusMat m (rowAvg z)),
              smul_neg, neg_smul]
  have hproj : Matrix.consensusProjMatrix (Fin m) *
      (Matrix.consensusProjMatrix (Fin m) * consensusProxExact L β₀ ϑ z) =
        ((L * ϑ + β₀)⁻¹ * (L * ϑ)) • (Matrix.consensusProjMatrix (Fin m) * z) := by
    rw [← Matrix.mul_assoc, Matrix.consensusProjMatrix_mul_self, consensusProxExact_def,
      Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      consensusProjMatrix_mul_consensusMat, smul_zero, add_zero, smul_smul]
  rw [hsub, hproj, smul_smul, smul_smul, ← add_smul]
  have hcoeff : L * -((L * ϑ + β₀)⁻¹ * β₀) + β₀ / ϑ * ((L * ϑ + β₀)⁻¹ * (L * ϑ)) = 0 := by
    field_simp [hϑ.ne', hden.ne']
    ring
  rw [hcoeff, zero_smul]

/-- Exact quadratic expansion of `consensusProxObj L β₀ ϑ z` around
`consensusProxExact L β₀ ϑ z`. -/
theorem consensusProxObj_sub_consensusProxExact {m n : ℕ} {L β₀ ϑ : ℝ}
    (hm : 0 < m) (hL : 0 < L) (hβ₀ : 0 < β₀) (hϑ : 0 < ϑ)
    (z x : Matrix (Fin m) (Fin n) ℝ) :
    consensusProxObj L β₀ ϑ z x -
        consensusProxObj L β₀ ϑ z (consensusProxExact L β₀ ϑ z) =
      (L / 2) * ‖x - consensusProxExact L β₀ ϑ z‖ ^ 2 +
        (β₀ / (2 * ϑ)) *
          ‖Matrix.consensusProjMatrix (Fin m) * (x - consensusProxExact L β₀ ϑ z)‖ ^ 2 := by
  set xStar := consensusProxExact L β₀ ϑ z
  set P := Matrix.consensusProjMatrix (Fin m)
  have hopt : L • (xStar - z) + (β₀ / ϑ) • (P * (P * xStar)) = 0 :=
    consensusProxExact_opt_eq hm hL hβ₀ hϑ z
  have hquad1 : ‖x - z‖ ^ 2 - ‖xStar - z‖ ^ 2 =
      2 * ⟪xStar - z, x - xStar⟫_ℝ + ‖x - xStar‖ ^ 2 := by
    have h1 := norm_add_sq_real (xStar - z) (x - xStar)
    rw [show (xStar - z) + (x - xStar) = x - z by abel] at h1
    linarith
  have hquad2 : ‖P * x‖ ^ 2 - ‖P * xStar‖ ^ 2 =
      2 * ⟪P * (P * xStar), x - xStar⟫_ℝ + ‖P * (x - xStar)‖ ^ 2 := by
    have h1 := norm_add_sq_real (P * xStar) (P * (x - xStar))
    have hsum_P : P * xStar + P * (x - xStar) = P * x := by
      rw [← Matrix.mul_add, add_sub_cancel]
    have hinner_eq : ⟪P * xStar, P * (x - xStar)⟫_ℝ = ⟪P * (P * xStar), x - xStar⟫_ℝ := by
      rw [real_inner_comm, frobenius_inner_mul_matrix_left,
        Matrix.transpose_consensusProjMatrix, real_inner_comm]
    rw [hsum_P, hinner_eq] at h1
    linarith
  have hlin0 : L * ⟪xStar - z, x - xStar⟫_ℝ + (β₀ / ϑ) * ⟪P * (P * xStar), x - xStar⟫_ℝ = 0 := by
    have h := congrArg (fun M ↦ ⟪matrixPiLpEquiv m n M, matrixPiLpEquiv m n (x - xStar)⟫_ℝ) hopt
    simpa only [map_add, map_smul, map_zero, inner_add_left, real_inner_smul_left,
      inner_zero_left, matrixPiLpEquiv_inner] using h
  rw [consensusProxObj_def, consensusProxObj_def]
  have hcalc : (L / 2) * ‖x - z‖ ^ 2 + (β₀ / (2 * ϑ)) * ‖P * x‖ ^ 2 -
      ((L / 2) * ‖xStar - z‖ ^ 2 + (β₀ / (2 * ϑ)) * ‖P * xStar‖ ^ 2) =
      (L / 2) * (‖x - z‖ ^ 2 - ‖xStar - z‖ ^ 2) +
        (β₀ / (2 * ϑ)) * (‖P * x‖ ^ 2 - ‖P * xStar‖ ^ 2) := by ring
  rw [hcalc, hquad1, hquad2]
  linear_combination hlin0

/-- `consensusProxExact L β₀ ϑ z` globally minimizes `consensusProxObj L β₀ ϑ z`. -/
theorem consensusProxExact_le {m n : ℕ} {L β₀ ϑ : ℝ}
    (hm : 0 < m) (hL : 0 < L) (hβ₀ : 0 < β₀) (hϑ : 0 < ϑ)
    (z x : Matrix (Fin m) (Fin n) ℝ) :
    consensusProxObj L β₀ ϑ z (consensusProxExact L β₀ ϑ z) ≤ consensusProxObj L β₀ ϑ z x := by
  have hdiff := consensusProxObj_sub_consensusProxExact hm hL hβ₀ hϑ z x
  have hnn : 0 ≤ (L / 2) * ‖x - consensusProxExact L β₀ ϑ z‖ ^ 2 +
      (β₀ / (2 * ϑ)) *
        ‖Matrix.consensusProjMatrix (Fin m) * (x - consensusProxExact L β₀ ϑ z)‖ ^ 2 := by
    positivity
  linarith

/-- `consensusProxExact L β₀ ϑ z` is the unique global minimizer of `consensusProxObj L β₀ ϑ z`. -/
theorem consensusProxObj_eq_consensusProxExact_iff {m n : ℕ} {L β₀ ϑ : ℝ}
    (hm : 0 < m) (hL : 0 < L) (hβ₀ : 0 < β₀) (hϑ : 0 < ϑ)
    (z x : Matrix (Fin m) (Fin n) ℝ) :
    consensusProxObj L β₀ ϑ z x =
      consensusProxObj L β₀ ϑ z (consensusProxExact L β₀ ϑ z) ↔
        x = consensusProxExact L β₀ ϑ z := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hdiff := consensusProxObj_sub_consensusProxExact hm hL hβ₀ hϑ z x
  rw [heq, sub_self] at hdiff
  have hnn2 : 0 ≤ (β₀ / (2 * ϑ)) *
      ‖Matrix.consensusProjMatrix (Fin m) * (x - consensusProxExact L β₀ ϑ z)‖ ^ 2 := by
    positivity
  have hle0 : (L / 2) * ‖x - consensusProxExact L β₀ ϑ z‖ ^ 2 ≤ 0 := by linarith
  have hsq0 : ‖x - consensusProxExact L β₀ ϑ z‖ ^ 2 = 0 := by
    have hL2 : 0 < L / 2 := by positivity
    nlinarith [sq_nonneg ‖x - consensusProxExact L β₀ ϑ z‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

/-- Suboptimality bound for an approximate average `zApprox`: setting
`xNext = (L * ϑ + β₀)⁻¹ • ((L * ϑ) • z + β₀ • zApprox)` achieves objective gap at most
`(β₀ / (2 * ϑ)) * ‖zApprox - consensusMat m (rowAvg z)‖²` above `consensusProxExact`. -/
theorem consensusProxObj_sub_consensusProxExact_le {m n : ℕ} {L β₀ ϑ : ℝ}
    (hm : 0 < m) (hL : 0 < L) (hβ₀ : 0 < β₀) (hϑ : 0 < ϑ)
    (z zApprox : Matrix (Fin m) (Fin n) ℝ) :
    let xNext := (L * ϑ + β₀)⁻¹ • ((L * ϑ) • z + β₀ • zApprox)
    consensusProxObj L β₀ ϑ z xNext -
      consensusProxObj L β₀ ϑ z (consensusProxExact L β₀ ϑ z) ≤
        (β₀ / (2 * ϑ)) * ‖zApprox - consensusMat m (rowAvg z)‖ ^ 2 := by
  dsimp only
  set xNext := (L * ϑ + β₀)⁻¹ • ((L * ϑ) • z + β₀ • zApprox)
  set δz := zApprox - consensusMat m (rowAvg z)
  have hden : 0 < L * ϑ + β₀ := add_pos (mul_pos hL hϑ) hβ₀
  have hdiff_x : xNext - consensusProxExact L β₀ ϑ z = ((L * ϑ + β₀)⁻¹ * β₀) • δz := by
    rw [consensusProxExact_def, ← smul_sub, add_sub_add_left_eq_sub, ← smul_sub, smul_smul]
  rw [consensusProxObj_sub_consensusProxExact hm hL hβ₀ hϑ z xNext, hdiff_x,
    Matrix.mul_smul, norm_smul, norm_smul,
    Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hden.le) hβ₀.le)]
  have hproj_sq : ‖Matrix.consensusProjMatrix (Fin m) * δz‖ ^ 2 ≤ ‖δz‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (frobenius_norm_consensusProjMatrix_mul_le δz) 2
  have hstep1 : (L / 2) * (((L * ϑ + β₀)⁻¹ * β₀) * ‖δz‖) ^ 2 +
      (β₀ / (2 * ϑ)) * (((L * ϑ + β₀)⁻¹ * β₀) *
        ‖Matrix.consensusProjMatrix (Fin m) * δz‖) ^ 2 ≤
      ((L / 2) + (β₀ / (2 * ϑ))) * ((L * ϑ + β₀)⁻¹ * β₀) ^ 2 * ‖δz‖ ^ 2 := by
    have hnn : 0 ≤ (β₀ / (2 * ϑ)) * ((L * ϑ + β₀)⁻¹ * β₀) ^ 2 := by positivity
    nlinarith
  have hcoeff_le : ((L / 2) + (β₀ / (2 * ϑ))) * ((L * ϑ + β₀)⁻¹ * β₀) ^ 2 ≤ β₀ / (2 * ϑ) := by
    have hident : ((L / 2) + (β₀ / (2 * ϑ))) * ((L * ϑ + β₀)⁻¹ * β₀) ^ 2 =
        (β₀ / (2 * ϑ)) * (β₀ / (L * ϑ + β₀)) := by
      field_simp [hϑ.ne', hden.ne']
    rw [hident]
    have hfrac_le : β₀ / (L * ϑ + β₀) ≤ 1 := (div_le_one hden).mpr (by linarith [mul_pos hL hϑ])
    exact mul_le_of_le_one_right (by positivity) hfrac_le
  exact hstep1.trans (mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg ‖δz‖))

/-- Lemma 6 (`APM.tex:971–979`): if an approximate consensus iterate `zApprox`
satisfies `‖zApprox - consensusMat m (rowAvg z)‖² ≤ 2 * ϑ * ε / β₀`, then
`xNext = (L * ϑ + β₀)⁻¹ • ((L * ϑ) • z + β₀ • zApprox)` is an `ε`-minimizer of
`consensusProxObj L β₀ ϑ z`. -/
theorem consensusProx_suboptimality_of_approx {m n : ℕ} {L β₀ ϑ ε : ℝ}
    (hm : 0 < m) (hL : 0 < L) (hβ₀ : 0 < β₀) (hϑ : 0 < ϑ)
    {z zApprox : Matrix (Fin m) (Fin n) ℝ}
    (happrox : ‖zApprox - consensusMat m (rowAvg z)‖ ^ 2 ≤ 2 * ϑ * ε / β₀) :
    let xNext := (L * ϑ + β₀)⁻¹ • ((L * ϑ) • z + β₀ • zApprox)
    consensusProxObj L β₀ ϑ z xNext -
        consensusProxObj L β₀ ϑ z (consensusProxExact L β₀ ϑ z) ≤
      (β₀ / (2 * ϑ)) * ‖zApprox - consensusMat m (rowAvg z)‖ ^ 2 ∧
      ∀ x, consensusProxObj L β₀ ϑ z xNext ≤ consensusProxObj L β₀ ϑ z x + ε := by
  dsimp only
  have hgap := consensusProxObj_sub_consensusProxExact_le hm hL hβ₀ hϑ z zApprox
  refine ⟨hgap, fun x ↦ ?_⟩
  have hε_le : (β₀ / (2 * ϑ)) * ‖zApprox - consensusMat m (rowAvg z)‖ ^ 2 ≤ ε := by
    calc (β₀ / (2 * ϑ)) * ‖zApprox - consensusMat m (rowAvg z)‖ ^ 2
        ≤ (β₀ / (2 * ϑ)) * (2 * ϑ * ε / β₀) :=
          mul_le_mul_of_nonneg_left happrox (by positivity)
      _ = ε := by field_simp [hϑ.ne', hβ₀.ne']
  have hmin := consensusProxExact_le hm hL hβ₀ hϑ z x
  linarith

/-- Lemma 7 (`APM.tex:1013–1020`): perturbed optimality
characterization of an `ε`-minimizer `xNext` of `consensusProxObj`: there exists `δ` with
`‖δ‖ ≤ √(2 * ε / L)` and `(β₀ / ϑ) * ‖Π * δ‖² ≤ 2 * ε` such that
`L • (xNext - z + δ) + (β₀ / ϑ) • (Π * (Π * (xNext + δ))) = 0`. -/
theorem consensusProx_exists_inexact_perturbation {m n : ℕ} {L β₀ ϑ ε : ℝ}
    (hm : 0 < m) (hL : 0 < L) (hβ₀ : 0 < β₀) (hϑ : 0 < ϑ)
    {z xNext : Matrix (Fin m) (Fin n) ℝ}
    (hsub : ∀ x, consensusProxObj L β₀ ϑ z xNext ≤ consensusProxObj L β₀ ϑ z x + ε) :
    ∃ δ : Matrix (Fin m) (Fin n) ℝ,
      ‖δ‖ ≤ Real.sqrt (2 * ε / L) ∧
      (β₀ / ϑ) * ‖Matrix.consensusProjMatrix (Fin m) * δ‖ ^ 2 ≤ 2 * ε ∧
      L • (xNext - z + δ) +
        (β₀ / ϑ) • (Matrix.consensusProjMatrix (Fin m) *
          (Matrix.consensusProjMatrix (Fin m) * (xNext + δ))) = 0 := by
  set xStar := consensusProxExact L β₀ ϑ z
  set δ := xStar - xNext
  have hquad := consensusProxObj_sub_consensusProxExact hm hL hβ₀ hϑ z xNext
  have hle_eps : (L / 2) * ‖xNext - xStar‖ ^ 2 +
      (β₀ / (2 * ϑ)) * ‖Matrix.consensusProjMatrix (Fin m) * (xNext - xStar)‖ ^ 2 ≤ ε := by
    linarith [hsub xStar]
  have hnorm_symm : ‖xNext - xStar‖ = ‖δ‖ := norm_sub_rev xNext xStar
  have hproj_symm : ‖Matrix.consensusProjMatrix (Fin m) * (xNext - xStar)‖ =
      ‖Matrix.consensusProjMatrix (Fin m) * δ‖ := by
    have hneg : xNext - xStar = -δ := by dsimp [δ]; abel
    rw [hneg, Matrix.mul_neg, norm_neg]
  rw [hnorm_symm, hproj_symm] at hle_eps
  refine ⟨δ, ?_, ?_, ?_⟩
  · refine Real.le_sqrt_of_sq_le ?_
    have hnn : 0 ≤ (β₀ / (2 * ϑ)) * ‖Matrix.consensusProjMatrix (Fin m) * δ‖ ^ 2 := by positivity
    have h1 : (L / 2) * ‖δ‖ ^ 2 ≤ ε := by linarith
    exact (le_div_iff₀ hL).mpr (by linarith)
  · have hnn : 0 ≤ (L / 2) * ‖δ‖ ^ 2 := by positivity
    have h1 : (β₀ / (2 * ϑ)) * ‖Matrix.consensusProjMatrix (Fin m) * δ‖ ^ 2 ≤ ε := by linarith
    have h2 : (β₀ / ϑ) * ‖Matrix.consensusProjMatrix (Fin m) * δ‖ ^ 2 =
        2 * ((β₀ / (2 * ϑ)) * ‖Matrix.consensusProjMatrix (Fin m) * δ‖ ^ 2) := by ring
    linarith
  · have hsum1 : xNext - z + δ = xStar - z := by dsimp [δ]; abel
    have hsum2 : xNext + δ = xStar := by dsimp [δ]; abel
    rw [hsum1, hsum2]
    exact consensusProxExact_opt_eq hm hL hβ₀ hϑ z

/-- Sufficient number of accelerated average consensus inner steps
`⌈max(0, log(2 * β₀ * B² / (ϑ * ε))) / √(1 - σ₂)⌉` to achieve subproblem accuracy `ε` when
`‖Π * z‖ ≤ B`. -/
@[expose]
def aacInnerSteps (σ₂ β₀ B ϑ ε : ℝ) : ℕ :=
  Nat.ceil (max 0 (Real.log (2 * β₀ * B ^ 2 / (ϑ * ε))) / Real.sqrt (1 - σ₂))

theorem aacInnerSteps_def (σ₂ β₀ B ϑ ε : ℝ) :
    aacInnerSteps σ₂ β₀ B ϑ ε =
      Nat.ceil (max 0 (Real.log (2 * β₀ * B ^ 2 / (ϑ * ε))) / Real.sqrt (1 - σ₂)) := by rfl

/-- Closed-loop inner-loop Lemma 6 (`APM.tex:971–979`) guarantee: running
accelerated average consensus for `T ≥ aacInnerSteps σ₂ β₀ B ϑ ε` steps guarantees
`‖aacIter W (aacMomentum σ₂) z T - consensusMat m (rowAvg z)‖² ≤ 2 * ϑ * ε / β₀` and produces
an `ε`-accurate solution to `consensusProxObj L β₀ ϑ z`. -/
theorem consensusProx_suboptimality_aacIter {m n : ℕ} {G : SimpleGraph (Fin m)}
    {W : Matrix (Fin m) (Fin m) ℝ} {hm : 2 ≤ m} (hg : IsGossipWeightMatrix G W hm)
    {L β₀ ϑ ε B : ℝ} (hL : 0 < L) (hβ₀ : 0 < β₀) (hϑ : 0 < ϑ) (hε : 0 < ε)
    {z : Matrix (Fin m) (Fin n) ℝ} (hz : ‖Matrix.consensusProjMatrix (Fin m) * z‖ ≤ B)
    {T : ℕ}
    (hT : aacInnerSteps (secondSingularValue hg.isNetworkWeightMatrix.1 hm) β₀ B ϑ ε ≤ T) :
    let σ₂ := secondSingularValue hg.isNetworkWeightMatrix.1 hm
    ‖aacIter W (aacMomentum σ₂) z T - consensusMat m (rowAvg z)‖ ^ 2 ≤ 2 * ϑ * ε / β₀ ∧
      ∀ x, consensusProxObj L β₀ ϑ z
        ((L * ϑ + β₀)⁻¹ • ((L * ϑ) • z + β₀ • aacIter W (aacMomentum σ₂) z T)) ≤
          consensusProxObj L β₀ ϑ z x + ε := by
  dsimp only
  set σ₂ := secondSingularValue hg.isNetworkWeightMatrix.1 hm
  have hm0 : 0 < m := by omega
  have hB : 0 ≤ B := (norm_nonneg _).trans hz
  have hres_sq : ‖aacIter W (aacMomentum σ₂) z T - consensusMat m (rowAvg z)‖ ^ 2 ≤
      2 * ϑ * ε / β₀ := by
    have hexp_bd : ‖aacIter W (aacMomentum σ₂) z T - consensusMat m (rowAvg z)‖ ≤
        2 * Real.exp (-(Real.sqrt (1 - σ₂) * (T : ℝ) / 2)) *
          ‖Matrix.consensusProjMatrix (Fin m) * z‖ :=
      norm_aacIter_sub_consensusMat_le_exp hg z T
    rcases eq_or_lt_of_le hB with rfl | hB_pos
    · have hz0 : ‖Matrix.consensusProjMatrix (Fin m) * z‖ = 0 :=
        le_antisymm hz (norm_nonneg _)
      rw [hz0, mul_zero] at hexp_bd
      have hiter0 : ‖aacIter W (aacMomentum σ₂) z T - consensusMat m (rowAvg z)‖ = 0 :=
        le_antisymm hexp_bd (norm_nonneg _)
      rw [hiter0, zero_pow (by decide : 2 ≠ 0)]
      positivity
    · set s := Real.sqrt (1 - σ₂)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hg.secondSingularValue_lt_one)
      set q := 2 * β₀ * B ^ 2 / (ϑ * ε)
      have hq_pos : 0 < q := by positivity
      have hT_real : max 0 (Real.log q) / s ≤ (T : ℝ) := by
        have h1 : max 0 (Real.log q) / s ≤ (aacInnerSteps σ₂ β₀ B ϑ ε : ℝ) := by
          rw [aacInnerSteps_def]
          exact Nat.le_ceil _
        exact h1.trans (Nat.cast_le.mpr hT)
      have hlog_le : Real.log q ≤ s * (T : ℝ) := by
        have h1 : Real.log q / s ≤ (T : ℝ) :=
          (div_le_div_of_nonneg_right (le_max_right 0 _) hs_pos.le).trans hT_real
        linarith [(div_le_iff₀ hs_pos).mp h1]
      have hexp_le : Real.exp (-(s * (T : ℝ))) ≤ q⁻¹ := by
        calc Real.exp (-(s * (T : ℝ)))
            ≤ Real.exp (-Real.log q) := Real.exp_le_exp.mpr (neg_le_neg hlog_le)
          _ = (Real.exp (Real.log q))⁻¹ := Real.exp_neg (Real.log q)
          _ = q⁻¹ := by rw [Real.exp_log hq_pos]
      have hnorm_le_B : ‖aacIter W (aacMomentum σ₂) z T - consensusMat m (rowAvg z)‖ ≤
          2 * Real.exp (-(s * (T : ℝ) / 2)) * B :=
        hexp_bd.trans (mul_le_mul_of_nonneg_left hz (by positivity))
      have hsq_exp : (2 * Real.exp (-(s * (T : ℝ) / 2)) * B) ^ 2 =
          4 * B ^ 2 * Real.exp (-(s * (T : ℝ))) := by
        have hexp2 : Real.exp (-(s * (T : ℝ) / 2)) ^ 2 = Real.exp (-(s * (T : ℝ))) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
        calc (2 * Real.exp (-(s * (T : ℝ) / 2)) * B) ^ 2
            = 4 * B ^ 2 * Real.exp (-(s * (T : ℝ) / 2)) ^ 2 := by ring
          _ = 4 * B ^ 2 * Real.exp (-(s * (T : ℝ))) := by rw [hexp2]
      calc ‖aacIter W (aacMomentum σ₂) z T - consensusMat m (rowAvg z)‖ ^ 2
          ≤ (2 * Real.exp (-(s * (T : ℝ) / 2)) * B) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_le_B 2
        _ = 4 * B ^ 2 * Real.exp (-(s * (T : ℝ))) := hsq_exp
        _ ≤ 4 * B ^ 2 * q⁻¹ := mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = 2 * ϑ * ε / β₀ := by
            dsimp [q]
            field_simp [hβ₀.ne', hB_pos.ne', hϑ.ne', hε.ne']
            ring
  exact ⟨hres_sq, (consensusProx_suboptimality_of_approx hm0 hL hβ₀ hϑ hres_sq).2⟩

end ProximalSubproblem

end Papers.arxiv_1810_01053
