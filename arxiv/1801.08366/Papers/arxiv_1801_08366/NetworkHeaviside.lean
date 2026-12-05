/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S Coombes, Y-M Lai, M Sayli, R Thul,
   "Networks of piecewise linear neural mass models", arXiv:1801.08366 (v1),
   https://arxiv.org/abs/1801.08366v1. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_1801_08366.Defs

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Network of Heaviside Wilson-Cowan Nodes

Formalization of Section 5 of Coombes, Lai, Sayli, and Thul (`arXiv:1801.08366v1`): network
Heaviside ODEs and synchronous trajectory reduction, inter-crossing matrix-exponential solutions
and linearized perturbation updates, first-crossing minimality, rank-1 sequential saltation
factors `Γ_{i,k}` and switch products `L_i`, inter-quadrant propagators `G_i` and `Γ_i`,
non-commutativity of sequential saltations, and multi-period propagators `Ψ^{(m-1)} ⋯ Ψ^{(0)}`.

## Source correspondence

* `EJAM_2018_preprint.tex` (`arXiv:1801.08366v1`, Section 5):
  - Eq. (5.1): `wcHeavNetWeightMatrix`, `wcHeavNetScaleMatrix`,
    `wcHeavNetTransformedMatrix`, `wcHeavNetInputVec`, `wcHeavNetEquilibrium`,
    `IsWCHeavisideNetworkSol`, `wcHeavNetEquilibrium_mulVec_eq`,
    `isWCHeavisideNetworkSol_syncNetVec_of_isWCTransformedSol`.
  - Eqs. (5.2)–(5.4):
    `heavNetCrossingSol`, `heavNetCrossingSol_eq_affineExpSol`,
    `eq_heavNetCrossingSol_of_isWCHeavisideNetworkSol`, `heavNetCrossingDrift`,
    `heavNetPerturbStep`, `heavNetCrossingTimePerturb`, `heavNetPerturbStep_apply_eq_zero_iff`,
    `heavNetCrossingTimePerturb_min_noncrossing`.
  - Eqs. (5.5)–(5.6): `heavNetStepSaltation`,
    `heavNetStepSaltation_mulVec`, `heavNetStepSaltation_mulVec_apply_self`,
    `heavNetStepSaltation_mulVec_self`, `single_vecMul_heavNetStepSaltation`,
    `det_heavNetStepSaltation`, `heavNetSwitchSaltation`.
  - Eqs. (5.8)–(5.14):
    `heavNetPreCrossVec`, `heavNetInterQuadrantPerturb`, `heavNetAuxProp`, `heavNetQuadrantProp`,
    `heavNetAuxProp_mulVec`, `heavNetQuadrantProp_mulVec`, `heavNetPeriodProp`,
    `heavNetMultiPeriodProp`, `heavNetStepSaltation_comm_iff`,
    `heavNetStepSaltation_mul_ne_of_coupled`, `networkHeaviside_twoNode_witness`.

## Formalization Notes

None in Section 5.
-/

public section
noncomputable section

namespace Papers.arxiv_1801_08366

open Filter Set Topology
open scoped Kronecker Matrix

/-! ### 1. Heaviside Network Dynamics and Synchronous Reduction (Eq. (5.1)) -/
section NetworkDynamics

/-- Block coupling matrix `𝒲` on `Fin N × Fin 2` (Eq. (3.3)). -/
def wcHeavNetWeightMatrix {N : ℕ}
    (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ :=
  (Wuu ⊗ₖ Matrix.single 0 0 1 - Wvu ⊗ₖ Matrix.single 0 1 1) +
    (Wuv ⊗ₖ Matrix.single 1 0 1 - Wvv ⊗ₖ Matrix.single 1 1 1)
theorem wcHeavNetWeightMatrix_def {N : ℕ} (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ) :
    wcHeavNetWeightMatrix Wuu Wvu Wuv Wvv =
      (Wuu ⊗ₖ Matrix.single 0 0 1 - Wvu ⊗ₖ Matrix.single 0 1 1) +
        (Wuv ⊗ₖ Matrix.single 1 0 1 - Wvv ⊗ₖ Matrix.single 1 1 1) := by rfl

/-- Network timescale matrix `𝒥 = I_N ⊗ J` with `J = diag(1, τ⁻¹)` (Eq. (3.5)). -/
def wcHeavNetScaleMatrix (N : ℕ) (τ : ℝ) : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ :=
  (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ wcScaleMatrix τ
theorem wcHeavNetScaleMatrix_def (N : ℕ) (τ : ℝ) :
    wcHeavNetScaleMatrix N τ = (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ wcScaleMatrix τ := by rfl

/-- Network linear drift matrix `𝒜 = -𝒲 𝒥 𝒲⁻¹` (Eq. (3.5)). -/
def wcHeavNetTransformedMatrix {N : ℕ}
    (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ) (τ : ℝ) :
    Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ :=
  let W := wcHeavNetWeightMatrix Wuu Wvu Wuv Wvv;
  -(W * wcHeavNetScaleMatrix N τ * W⁻¹)
theorem wcHeavNetTransformedMatrix_def {N : ℕ}
    (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ) (τ : ℝ) :
    wcHeavNetTransformedMatrix Wuu Wvu Wuv Wvv τ =
      let W := wcHeavNetWeightMatrix Wuu Wvu Wuv Wvv;
      -(W * wcHeavNetScaleMatrix N τ * W⁻¹) := by rfl

/-- Constant network external input vector `C = 1_N ⊗ (I_u, I_v)`. -/
def wcHeavNetInputVec (N : ℕ) (Iu Iv : ℝ) : Fin N × Fin 2 → ℝ := fun p ↦ ![Iu, Iv] p.2
@[simp]
theorem wcHeavNetInputVec_apply (N : ℕ) (Iu Iv : ℝ) (i : Fin N) (α : Fin 2) :
    wcHeavNetInputVec N Iu Iv (i, α) = ![Iu, Iv] α := by rfl

/-- Piecewise-constant switching equilibrium `ℱ(Y) = C - 𝒜⁻¹ 𝒲 𝒥 H(Y)` (Eq. 5.1). -/
def wcHeavNetEquilibrium {N : ℕ}
    (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ) (Iu Iv τ : ℝ)
    (Y : Fin N × Fin 2 → ℝ) : Fin N × Fin 2 → ℝ :=
  let W := wcHeavNetWeightMatrix Wuu Wvu Wuv Wvv;
  let J := wcHeavNetScaleMatrix N τ;
  let A := wcHeavNetTransformedMatrix Wuu Wvu Wuv Wvv τ;
  wcHeavNetInputVec N Iu Iv - A⁻¹ *ᵥ ((W * J) *ᵥ (heavisideH ∘ Y))
theorem wcHeavNetEquilibrium_def {N : ℕ}
    (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ) (Iu Iv τ : ℝ) (Y : Fin N × Fin 2 → ℝ) :
    wcHeavNetEquilibrium Wuu Wvu Wuv Wvv Iu Iv τ Y =
      let W := wcHeavNetWeightMatrix Wuu Wvu Wuv Wvv;
      let J := wcHeavNetScaleMatrix N τ;
      let A := wcHeavNetTransformedMatrix Wuu Wvu Wuv Wvv τ;
      wcHeavNetInputVec N Iu Iv - A⁻¹ *ᵥ ((W * J) *ᵥ (heavisideH ∘ Y)) := by rfl

/-- Heaviside network ODE `dY/dt = 𝒜 (Y - ℱ(Y))` at time `t` (Eq. 5.1). -/
def IsWCHeavisideNetworkSol {N : ℕ}
    (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ) (Iu Iv τ : ℝ)
    (Y : ℝ → Fin N × Fin 2 → ℝ) (t : ℝ) : Prop :=
  HasDerivAt Y
    (wcHeavNetTransformedMatrix Wuu Wvu Wuv Wvv τ *ᵥ
      (Y t - wcHeavNetEquilibrium Wuu Wvu Wuv Wvv Iu Iv τ (Y t))) t
theorem isWCHeavisideNetworkSol_def {N : ℕ}
    (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ) (Iu Iv τ : ℝ)
    (Y : ℝ → Fin N × Fin 2 → ℝ) (t : ℝ) :
    IsWCHeavisideNetworkSol Wuu Wvu Wuv Wvv Iu Iv τ Y t =
      HasDerivAt Y
        (wcHeavNetTransformedMatrix Wuu Wvu Wuv Wvv τ *ᵥ
          (Y t - wcHeavNetEquilibrium Wuu Wvu Wuv Wvv Iu Iv τ (Y t))) t := by rfl

/-- Algebraic equivalence `𝒜 (Y - ℱ(Y)) = 𝒜 (Y - C) + 𝒲 𝒥 H(Y)` when `𝒜` is invertible. -/
theorem wcHeavNetEquilibrium_mulVec_eq {N : ℕ}
    {Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ} {Iu Iv τ : ℝ}
    (hA : IsUnit (wcHeavNetTransformedMatrix Wuu Wvu Wuv Wvv τ))
    (Y : Fin N × Fin 2 → ℝ) :
    wcHeavNetTransformedMatrix Wuu Wvu Wuv Wvv τ *ᵥ
        (Y - wcHeavNetEquilibrium Wuu Wvu Wuv Wvv Iu Iv τ Y) =
      wcHeavNetTransformedMatrix Wuu Wvu Wuv Wvv τ *ᵥ (Y - wcHeavNetInputVec N Iu Iv) +
        (wcHeavNetWeightMatrix Wuu Wvu Wuv Wvv * wcHeavNetScaleMatrix N τ) *ᵥ
          (heavisideH ∘ Y) := by
  have huA := (Matrix.isUnit_iff_isUnit_det _).mp hA
  rw [wcHeavNetEquilibrium_def]; dsimp only
  rw [sub_sub_eq_add_sub, add_sub_right_comm, Matrix.mulVec_add]
  congr 1
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ huA, Matrix.one_mulVec]

/-- Synchronous lifting `y ↦ 1_N ⊗ y` embedding a single-node state into `Fin N × Fin 2`. -/
def syncNetVec {N : ℕ} (y : Fin 2 → ℝ) : Fin N × Fin 2 → ℝ := fun p ↦ y p.2
@[simp]
theorem syncNetVec_apply {N : ℕ} (y : Fin 2 → ℝ) (i : Fin N) (α : Fin 2) :
    syncNetVec y (i, α) = y α := by rfl

private lemma wcHeavNetWeightMatrix_mulVec_syncNetVec {N : ℕ}
    {Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ} {wuu wvu wuv wvv : ℝ}
    (huu : ∀ i, ∑ j, Wuu i j = wuu) (hvu : ∀ i, ∑ j, Wvu i j = wvu)
    (huv : ∀ i, ∑ j, Wuv i j = wuv) (hvv : ∀ i, ∑ j, Wvv i j = wvv)
    (x : Fin 2 → ℝ) :
    wcHeavNetWeightMatrix Wuu Wvu Wuv Wvv *ᵥ syncNetVec x =
      syncNetVec (wcWeightMatrix wuu wvu wuv wvv *ᵥ x) := by
  ext ⟨i, α⟩
  fin_cases α <;>
    simp only [wcHeavNetWeightMatrix_def, syncNetVec_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.sub_apply, Matrix.add_apply,
      Matrix.kronecker_apply, Matrix.single_apply, wcWeightMatrix_apply,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, and_self,
      and_false, false_and, mul_one, mul_zero, sub_zero, zero_sub, add_zero, zero_add,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_neg_distrib,
      huu i, hvu i]
  · rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_neg_distrib,
      huv i, hvv i]

private lemma wcHeavNetScaleMatrix_mulVec_syncNetVec (N : ℕ) (τ : ℝ) (x : Fin 2 → ℝ) :
    wcHeavNetScaleMatrix N τ *ᵥ syncNetVec x = syncNetVec (wcScaleMatrix τ *ᵥ x) := by
  ext ⟨i, α⟩
  simp only [wcHeavNetScaleMatrix_def, syncNetVec_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kronecker_apply, Matrix.one_apply,
    wcScaleMatrix_apply]
  fin_cases α <;> simp

private lemma wcHeavNetTransformedMatrix_mulVec_syncNetVec {N : ℕ}
    {Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ} {wuu wvu wuv wvv τ : ℝ}
    (huu : ∀ i, ∑ j, Wuu i j = wuu) (hvu : ∀ i, ∑ j, Wvu i j = wvu)
    (huv : ∀ i, ∑ j, Wuv i j = wuv) (hvv : ∀ i, ∑ j, Wvv i j = wvv)
    (hW : wcDet wuu wvu wuv wvv ≠ 0)
    (hNetW : IsUnit (wcHeavNetWeightMatrix Wuu Wvu Wuv Wvv)) (y : Fin 2 → ℝ) :
    wcHeavNetTransformedMatrix Wuu Wvu Wuv Wvv τ *ᵥ syncNetVec y =
      syncNetVec (wcTransformedMatrix wuu wvu wuv wvv τ *ᵥ y) := by
  have huW : IsUnit (wcWeightMatrix wuu wvu wuv wvv).det := by
    rw [det_wcWeightMatrix, isUnit_iff_ne_zero]; exact hW
  have huNetW := (Matrix.isUnit_iff_isUnit_det _).mp hNetW
  have hWinv : (wcHeavNetWeightMatrix Wuu Wvu Wuv Wvv)⁻¹ *ᵥ syncNetVec y =
      syncNetVec ((wcWeightMatrix wuu wvu wuv wvv)⁻¹ *ᵥ y) := by
    have h1 : wcHeavNetWeightMatrix Wuu Wvu Wuv Wvv *ᵥ
        syncNetVec ((wcWeightMatrix wuu wvu wuv wvv)⁻¹ *ᵥ y) = syncNetVec y := by
      rw [wcHeavNetWeightMatrix_mulVec_syncNetVec huu hvu huv hvv,
        Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ huW, Matrix.one_mulVec]
    rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ huNetW, Matrix.one_mulVec]
  rw [wcHeavNetTransformedMatrix_def, wcTransformedMatrix_def]; dsimp only
  rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hWinv,
    wcHeavNetScaleMatrix_mulVec_syncNetVec,
    wcHeavNetWeightMatrix_mulVec_syncNetVec huu hvu huv hvv, Matrix.neg_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rfl

/-- Synchronous trajectory reduction: under row-sum constraints, any single-node Heaviside
solution `y(t)` lifts to `1_N ⊗ y(t)` solving the `2N`-dimensional Heaviside network ODE. -/
theorem isWCHeavisideNetworkSol_syncNetVec_of_isWCTransformedSol {N : ℕ}
    {Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ} {wuu wvu wuv wvv Iu Iv τ : ℝ}
    (huu : ∀ i, ∑ j, Wuu i j = wuu) (hvu : ∀ i, ∑ j, Wvu i j = wvu)
    (huv : ∀ i, ∑ j, Wuv i j = wuv) (hvv : ∀ i, ∑ j, Wvv i j = wvv)
    (hW : wcDet wuu wvu wuv wvv ≠ 0)
    (hNetW : IsUnit (wcHeavNetWeightMatrix Wuu Wvu Wuv Wvv))
    (hNetA : IsUnit (wcHeavNetTransformedMatrix Wuu Wvu Wuv Wvv τ))
    {y : ℝ → Fin 2 → ℝ} {t : ℝ}
    (hy : IsWCTransformedSol heavisideH wuu wvu wuv wvv Iu Iv τ y t) :
    IsWCHeavisideNetworkSol Wuu Wvu Wuv Wvv Iu Iv τ (fun s ↦ syncNetVec (y s)) t := by
  rw [isWCHeavisideNetworkSol_def, wcHeavNetEquilibrium_mulVec_eq hNetA]
  rw [isWCTransformedSol_def] at hy
  have hpi : HasDerivAt (fun s ↦ syncNetVec (N := N) (y s))
      (syncNetVec (wcTransformedMatrix wuu wvu wuv wvv τ *ᵥ (y t - ![Iu, Iv]) +
        (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ) *ᵥ
          ![heavisideH (y t 0), heavisideH (y t 1)])) t :=
    hasDerivAt_pi.mpr fun p ↦ hasDerivAt_pi.mp hy p.2
  have hH : (heavisideH ∘ syncNetVec (N := N) (y t)) =
      syncNetVec ![heavisideH (y t 0), heavisideH (y t 1)] := by
    ext ⟨i, α⟩; fin_cases α <;> rfl
  have hsub : syncNetVec (N := N) (y t) - wcHeavNetInputVec N Iu Iv =
      syncNetVec (y t - ![Iu, Iv]) := by ext ⟨i, α⟩; rfl
  have hrhs :
      syncNetVec (N := N) (wcTransformedMatrix wuu wvu wuv wvv τ *ᵥ (y t - ![Iu, Iv]) +
        (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ) *ᵥ
          ![heavisideH (y t 0), heavisideH (y t 1)]) =
      wcHeavNetTransformedMatrix Wuu Wvu Wuv Wvv τ *ᵥ
          (syncNetVec (y t) - wcHeavNetInputVec N Iu Iv) +
        (wcHeavNetWeightMatrix Wuu Wvu Wuv Wvv * wcHeavNetScaleMatrix N τ) *ᵥ
          (heavisideH ∘ syncNetVec (y t)) := by
    change syncNetVec (N := N) (wcTransformedMatrix wuu wvu wuv wvv τ *ᵥ (y t - ![Iu, Iv])) +
      syncNetVec ((wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ) *ᵥ
        ![heavisideH (y t 0), heavisideH (y t 1)]) = _
    rw [hH, hsub, wcHeavNetTransformedMatrix_mulVec_syncNetVec huu hvu huv hvv hW hNetW,
      ← Matrix.mulVec_mulVec, ← wcHeavNetWeightMatrix_mulVec_syncNetVec huu hvu huv hvv,
      ← wcHeavNetScaleMatrix_mulVec_syncNetVec, Matrix.mulVec_mulVec]
  rwa [hrhs] at hpi

end NetworkDynamics

/-! ### 2. Inter-Crossing Matrix-Exponential Solution & Linearization (Eqs. 5.2–5.4) -/
section InterCrossing

/-- Inter-crossing matrix-exponential trajectory (Eq. 5.2):
`Y(t) = exp(𝒜 (t - T₀)) Y₀ + (I - exp(𝒜 (t - T₀))) F₀`. -/
def heavNetCrossingSol {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (Y₀ F₀ : ι → ℝ) (T₀ t : ℝ) : ι → ℝ :=
  NormedSpace.exp ((t - T₀) • A) *ᵥ Y₀ + (1 - NormedSpace.exp ((t - T₀) • A)) *ᵥ F₀
theorem heavNetCrossingSol_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (Y₀ F₀ : ι → ℝ) (T₀ t : ℝ) :
    heavNetCrossingSol A Y₀ F₀ T₀ t =
      NormedSpace.exp ((t - T₀) • A) *ᵥ Y₀ + (1 - NormedSpace.exp ((t - T₀) • A)) *ᵥ F₀ := by rfl

@[simp]
theorem heavNetCrossingSol_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (Y₀ F₀ : ι → ℝ) (T₀ : ℝ) :
    heavNetCrossingSol A Y₀ F₀ T₀ T₀ = Y₀ := by
  simp [heavNetCrossingSol_def, NormedSpace.exp_zero]

/-- Equivalence between `heavNetCrossingSol` and `affineExpSol` when `A` is invertible. -/
theorem heavNetCrossingSol_eq_affineExpSol {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsUnit A) (Y₀ F₀ : ι → ℝ) (T₀ t : ℝ) :
    heavNetCrossingSol A Y₀ F₀ T₀ t = affineExpSol A (-(A *ᵥ F₀)) Y₀ (t - T₀) := by
  have huA := (Matrix.isUnit_iff_isUnit_det A).mp hA
  set E := NormedSpace.exp ((t - T₀) • A)
  have hcomm : A * E = E * A := ((Commute.refl A).smul_right (t - T₀)).exp_right.eq
  have hcomm_inv : A⁻¹ * (E - 1) = (E - 1) * A⁻¹ := by
    calc A⁻¹ * (E - 1)
          = A⁻¹ * ((E - 1) * (A * A⁻¹)) := by rw [Matrix.mul_nonsing_inv _ huA, Matrix.mul_one]
      _ = A⁻¹ * ((E - 1) * A) * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * (A * (E - 1)) * A⁻¹ := by
            rw [Matrix.sub_mul, Matrix.one_mul, ← hcomm, Matrix.mul_sub A E 1, Matrix.mul_one]
      _ = (E - 1) * A⁻¹ := by
            rw [← Matrix.mul_assoc A⁻¹ A, Matrix.nonsing_inv_mul _ huA, Matrix.one_mul]
  rw [heavNetCrossingSol_def, affineExpSol_def]
  change NormedSpace.exp ((t - T₀) • A) *ᵥ Y₀ + (1 - E) *ᵥ F₀ =
    NormedSpace.exp ((t - T₀) • A) *ᵥ Y₀ + A⁻¹ *ᵥ ((E - 1) *ᵥ (-(A *ᵥ F₀)))
  congr 1
  rw [Matrix.mulVec_mulVec _ A⁻¹ (E - 1), hcomm_inv, ← Matrix.mulVec_mulVec, Matrix.mulVec_neg,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ huA, Matrix.one_mulVec,
    ← neg_sub E 1, Matrix.neg_mulVec, ← Matrix.mulVec_neg]

/-- Uniqueness of `heavNetCrossingSol` on any order-connected interval `J` containing `T₀`
on which the switching equilibrium `ℱ(Y(s)) = F₀` remains constant. -/
theorem eq_heavNetCrossingSol_of_isWCHeavisideNetworkSol {N : ℕ}
    {Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ} {Iu Iv τ T₀ : ℝ}
    (hA : IsUnit (wcHeavNetTransformedMatrix Wuu Wvu Wuv Wvv τ))
    {J : Set ℝ} (hJ : J.OrdConnected) (hT₀ : T₀ ∈ J)
    {Y : ℝ → Fin N × Fin 2 → ℝ} (Y₀ F₀ : Fin N × Fin 2 → ℝ) (hY₀ : Y T₀ = Y₀)
    (hF : ∀ s ∈ J, wcHeavNetEquilibrium Wuu Wvu Wuv Wvv Iu Iv τ (Y s) = F₀)
    (hY : ∀ s ∈ J, IsWCHeavisideNetworkSol Wuu Wvu Wuv Wvv Iu Iv τ Y s)
    {t : ℝ} (ht : t ∈ J) :
    Y t = heavNetCrossingSol (wcHeavNetTransformedMatrix Wuu Wvu Wuv Wvv τ) Y₀ F₀ T₀ t := by
  let A := wcHeavNetTransformedMatrix Wuu Wvu Wuv Wvv τ
  let J' : Set ℝ := {r | T₀ + r ∈ J}
  have hJ' : J'.OrdConnected :=
    ⟨fun r₁ hr₁ r₂ hr₂ r hr ↦ hJ.out hr₁ hr₂ ⟨add_le_add_right hr.1 T₀, add_le_add_right hr.2 T₀⟩⟩
  have h0 : (0 : ℝ) ∈ J' := by simpa [J'] using hT₀
  have ht' : t - T₀ ∈ J' := by simpa [J', add_sub_cancel] using ht
  have heq := eq_affineExpSol_of_hasDerivWithinAt hA (-(A *ᵥ F₀)) Y₀ hJ' h0
    (y := fun r ↦ Y (T₀ + r)) (by simpa using hY₀)
    (fun r hr ↦ by
      have hsol := hY (T₀ + r) hr
      rw [isWCHeavisideNetworkSol_def, hF (T₀ + r) hr, Matrix.mulVec_sub] at hsol
      have hcomp := hsol.scomp r ((hasDerivAt_id r).const_add T₀)
      exact (hcomp.congr_deriv (by simp [A, sub_eq_add_neg])).hasDerivWithinAt)
    ht'
  rw [heavNetCrossingSol_eq_affineExpSol hA, ← heq]; simp

/-- Inter-crossing reference velocity `Y^{i,k} = 𝒜 (Ȳ(T̄_i) - ℱ(Y(T_{i,k}^+)))` (Eq. 5.3). -/
def heavNetCrossingDrift {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (Ybar F0 : ι → ℝ) : ι → ℝ :=
  A *ᵥ (Ybar - F0)

/-- Linearized perturbation update `δY_{k+1} = δY_k + δT_k • Y^{i,k}` (Eq. 5.3). -/
def heavNetPerturbStep {ι : Type*} (Yik δY : ι → ℝ) (δT : ℝ) : ι → ℝ := δY + δT • Yik
theorem heavNetPerturbStep_def {ι : Type*} (Yik δY : ι → ℝ) (δT : ℝ) :
    heavNetPerturbStep Yik δY δT = δY + δT • Yik := by rfl

/-- Crossing-time perturbation `δT_{i,k} = -δY_m / Y^{i,k}_m` for coordinate `m` (Eq. 5.4). -/
def heavNetCrossingTimePerturb {ι : Type*} (Yik δY : ι → ℝ) (m : ι) : ℝ := -δY m / Yik m
theorem heavNetCrossingTimePerturb_def {ι : Type*} (Yik δY : ι → ℝ) (m : ι) :
    heavNetCrossingTimePerturb Yik δY m = -δY m / Yik m := by rfl

/-- When `Y^{i,k}_{m_k} ≠ 0`, vanishing of the `m_k`-th perturbation component uniquely determines
`δT_{i,k} = -δY_{m_k} / Y^{i,k}_{m_k}` (Eq. 5.4). -/
theorem heavNetPerturbStep_apply_eq_zero_iff {ι : Type*}
    {Yik : ι → ℝ} {mk : ι} (hY : Yik mk ≠ 0) (δY : ι → ℝ) (δT : ℝ) :
    heavNetPerturbStep Yik δY δT mk = 0 ↔ δT = heavNetCrossingTimePerturb Yik δY mk := by
  rw [heavNetPerturbStep_def, heavNetCrossingTimePerturb_def, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  constructor
  · intro h; rw [eq_div_iff hY]; linarith
  · intro h; rw [h, div_mul_cancel₀ _ hY, add_neg_cancel]

/-- First-crossing minimality: if `m_k` minimizes `m ↦ -δY_m / Y^{i,k}_m` over `S`, then
`δT_{i,k} ≤ -δY_m / Y^{i,k}_m` for every `m ∈ S`, so remaining nodes have not yet crossed. -/
theorem heavNetCrossingTimePerturb_min_noncrossing {ι : Type*}
    (Yik δY : ι → ℝ) (S : Set ι) (mk : ι)
    (hmin : ∀ m ∈ S, heavNetCrossingTimePerturb Yik δY mk ≤ heavNetCrossingTimePerturb Yik δY m) :
    (∀ m ∈ S, heavNetCrossingTimePerturb Yik δY mk ≤ -δY m / Yik m) ∧
      (∀ m ∈ S, Yik m < 0 →
        0 ≤ heavNetPerturbStep Yik δY (heavNetCrossingTimePerturb Yik δY mk) m) ∧
      (∀ m ∈ S, 0 < Yik m →
        heavNetPerturbStep Yik δY (heavNetCrossingTimePerturb Yik δY mk) m ≤ 0) := by
  refine ⟨fun m hm ↦ hmin m hm, ?_, ?_⟩
  · intro m hm hYm
    have hmul := mul_le_mul_of_nonpos_right (hmin m hm) hYm.le
    simp only [heavNetCrossingTimePerturb_def, div_mul_cancel₀ _ hYm.ne] at hmul
    rw [heavNetPerturbStep_def, heavNetCrossingTimePerturb_def, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]; linarith
  · intro m hm hYm
    have hmul := mul_le_mul_of_nonneg_right (hmin m hm) hYm.le
    simp only [heavNetCrossingTimePerturb_def, div_mul_cancel₀ _ hYm.ne'] at hmul
    rw [heavNetPerturbStep_def, heavNetCrossingTimePerturb_def, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]; linarith

end InterCrossing

/-! ### 3. Rank-1 Saltation Factors & Sequential Switch Products (Eqs. (5.5)–(5.6)) -/
section SequentialSaltation

private lemma single_one_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι) (v : ι → ℝ) : Pi.single k (1 : ℝ) ⬝ᵥ v = v k := by
  rw [dotProduct, Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj])
    (fun h ↦ absurd (Finset.mem_univ k) h), Pi.single_eq_same, one_mul]

/-- Rank-1 saltation matrix `Γ_{i,k} = I - (Y^{i,k}_{m_k})⁻¹ Y^{i,k} e_{m_k}ᵀ` (Eq. 5.5). -/
def heavNetStepSaltation {ι : Type*} [DecidableEq ι]
    (Yik : ι → ℝ) (mk : ι) : Matrix ι ι ℝ :=
  1 - (Yik mk)⁻¹ • Matrix.vecMulVec Yik (Pi.single mk 1)
theorem heavNetStepSaltation_def {ι : Type*} [DecidableEq ι]
    (Yik : ι → ℝ) (mk : ι) :
    heavNetStepSaltation Yik mk =
      1 - (Yik mk)⁻¹ • Matrix.vecMulVec Yik (Pi.single mk 1) := by rfl

/-- Action of `Γ_{i,k}` on a perturbation vector: `Γ_{i,k} δY = δY + δT_{i,k} Y^{i,k}`. -/
theorem heavNetStepSaltation_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Yik δY : ι → ℝ) (mk : ι) :
    heavNetStepSaltation Yik mk *ᵥ δY =
      δY + (heavNetCrossingTimePerturb Yik δY mk) • Yik := by
  rw [heavNetStepSaltation_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, single_one_dotProduct, op_smul_eq_smul, smul_smul,
    heavNetCrossingTimePerturb_def, sub_eq_add_neg, ← neg_smul, neg_div, inv_mul_eq_div]

/-- Annihilation of the `m_k`-th component: `(Γ_{i,k} δY)_{m_k} = 0` when `Y^{i,k}_{m_k} ≠ 0`. -/
theorem heavNetStepSaltation_mulVec_apply_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Yik : ι → ℝ} {mk : ι} (hY : Yik mk ≠ 0) (δY : ι → ℝ) :
    (heavNetStepSaltation Yik mk *ᵥ δY) mk = 0 := by
  rw [heavNetStepSaltation_mulVec]
  exact (heavNetPerturbStep_apply_eq_zero_iff hY δY _).mpr rfl

/-- Kernel direction `Γ_{i,k} Y^{i,k} = 0` when `Y^{i,k}_{m_k} ≠ 0`. -/
theorem heavNetStepSaltation_mulVec_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Yik : ι → ℝ} {mk : ι} (hY : Yik mk ≠ 0) :
    heavNetStepSaltation Yik mk *ᵥ Yik = 0 := by
  rw [heavNetStepSaltation_mulVec, heavNetCrossingTimePerturb_def,
    neg_div_self hY, neg_one_smul, add_neg_cancel]

/-- Row annihilation `e_{m_k}ᵀ Γ_{i,k} = 0` when `Y^{i,k}_{m_k} ≠ 0`. -/
theorem single_vecMul_heavNetStepSaltation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Yik : ι → ℝ} {mk : ι} (hY : Yik mk ≠ 0) :
    Pi.single mk (1 : ℝ) ᵥ* heavNetStepSaltation Yik mk = 0 := by
  ext j
  simp only [heavNetStepSaltation_def, Matrix.vecMul, dotProduct, Matrix.sub_apply,
    Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.single_apply,
    Pi.zero_apply]
  rw [Finset.sum_eq_single mk (fun i _ hi ↦ by simp [hi]) (fun h ↦ absurd (Finset.mem_univ mk) h)]
  by_cases hj : j = mk
  · subst hj; simp [inv_mul_cancel₀ hY]
  · simp [hj, Ne.symm hj]

/-- Singularity `det Γ_{i,k} = 0` when `Y^{i,k}_{m_k} ≠ 0` (via `Matrix.det_add_vecMulVec`). -/
theorem det_heavNetStepSaltation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Yik : ι → ℝ} {mk : ι} (hY : Yik mk ≠ 0) :
    (heavNetStepSaltation Yik mk).det = 0 := by
  rw [heavNetStepSaltation_def, sub_eq_add_neg, ← neg_smul,
    ← Matrix.smul_vecMulVec, Matrix.det_add_vecMulVec isUnit_one]
  simp only [Matrix.det_one, one_mul, inv_one, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    single_one_dotProduct, neg_mul, inv_mul_cancel₀ hY, add_neg_cancel]

/-- Sequential switch saltation product `L_i = Γ_{i, K-1} ⋯ Γ_{i, 1} Γ_{i, 0}` (Eq. 5.6). -/
def heavNetSwitchSaltation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : ℕ} (Yseq : Fin K → ι → ℝ) (mseq : Fin K → ι) : Matrix ι ι ℝ :=
  (List.ofFn fun k : Fin K ↦ heavNetStepSaltation (Yseq k) (mseq k)).foldl (fun acc M ↦ M * acc) 1
theorem heavNetSwitchSaltation_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : ℕ} (Yseq : Fin K → ι → ℝ) (mseq : Fin K → ι) :
    heavNetSwitchSaltation Yseq mseq =
      (List.ofFn fun k : Fin K ↦ heavNetStepSaltation (Yseq k) (mseq k)).foldl
        (fun acc M ↦ M * acc) 1 := by rfl

@[simp]
theorem heavNetSwitchSaltation_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Yseq : Fin 0 → ι → ℝ) (mseq : Fin 0 → ι) :
    heavNetSwitchSaltation Yseq mseq = 1 := by simp [heavNetSwitchSaltation_def]

theorem heavNetSwitchSaltation_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : ℕ} (Yseq : Fin (K + 1) → ι → ℝ) (mseq : Fin (K + 1) → ι) :
    heavNetSwitchSaltation Yseq mseq =
      heavNetStepSaltation (Yseq (Fin.last K)) (mseq (Fin.last K)) *
        heavNetSwitchSaltation (fun k : Fin K ↦ Yseq k.castSucc)
          (fun k : Fin K ↦ mseq k.castSucc) := by
  rw [heavNetSwitchSaltation_def, heavNetSwitchSaltation_def, List.ofFn_succ_last,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

end SequentialSaltation

/-! ### 4. Inter-Quadrant Perturbation Propagation & Auxiliary Operator `G_i` (Eqs. (5.8)–(5.11)) -/
section InterQuadrant

/-- Pre-crossing propagated perturbation `f^i = exp(𝒜 Δ_i) (δY(T_i^+) - Ȳ'(T̄_i^+) δT_i^+)`. -/
def heavNetPreCrossVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (Δi : ℝ) (Ybar_plus δY_plus : ι → ℝ) (δT_plus : ℝ) : ι → ℝ :=
  NormedSpace.exp (Δi • A) *ᵥ (δY_plus - δT_plus • Ybar_plus)
theorem heavNetPreCrossVec_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (Δi : ℝ) (Ybar_plus δY_plus : ι → ℝ) (δT_plus : ℝ) :
    heavNetPreCrossVec A Δi Ybar_plus δY_plus δT_plus =
      NormedSpace.exp (Δi • A) *ᵥ (δY_plus - δT_plus • Ybar_plus) := by rfl

/-- Linearized inter-quadrant update `δY(T_{i+1}^-) = f^i + Ȳ'(T̄_{i+1}^-) δT_{i+1}^-`
(Eq. (5.8)). -/
def heavNetInterQuadrantPerturb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (Δi : ℝ) (Ybar_plus Ybar_minus δY_plus : ι → ℝ)
    (δT_plus δT1_minus : ℝ) : ι → ℝ :=
  heavNetPreCrossVec A Δi Ybar_plus δY_plus δT_plus + δT1_minus • Ybar_minus
theorem heavNetInterQuadrantPerturb_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (Δi : ℝ) (Ybar_plus Ybar_minus δY_plus : ι → ℝ)
    (δT_plus δT1_minus : ℝ) :
    heavNetInterQuadrantPerturb A Δi Ybar_plus Ybar_minus δY_plus δT_plus δT1_minus =
      heavNetPreCrossVec A Δi Ybar_plus δY_plus δT_plus + δT1_minus • Ybar_minus := by rfl

/-- Vanishing of the `m_i`-th component uniquely determines `δT_{i+1}^-` (Eq. (5.9)). -/
theorem heavNetInterQuadrantPerturb_apply_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (Δi : ℝ) (Ybar_plus : ι → ℝ) {Ybar_minus : ι → ℝ} {mi : ι}
    (hY : Ybar_minus mi ≠ 0) (δY_plus : ι → ℝ) (δT_plus δT1_minus : ℝ) :
    heavNetInterQuadrantPerturb A Δi Ybar_plus Ybar_minus δY_plus δT_plus δT1_minus mi = 0 ↔
      δT1_minus = -heavNetPreCrossVec A Δi Ybar_plus δY_plus δT_plus mi / Ybar_minus mi :=
  heavNetPerturbStep_apply_eq_zero_iff hY _ δT1_minus

/-- Auxiliary inter-quadrant operator
`G_i = exp(𝒜 Δ_i) (I - (δT_i^+ / δY_0(T_i^+)) Ȳ'(T̄_i^+) e_0ᵀ)` (Eq. (5.11)). -/
def heavNetAuxProp {ι : Type*} [Fintype ι] [DecidableEq ι] [Zero ι]
    (A : Matrix ι ι ℝ) (Δi : ℝ) (Ybar_plus δY_plus : ι → ℝ) (δT_plus : ℝ) : Matrix ι ι ℝ :=
  NormedSpace.exp (Δi • A) *
    (1 - (δT_plus / δY_plus 0) • Matrix.vecMulVec Ybar_plus (Pi.single 0 1))
theorem heavNetAuxProp_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Zero ι]
    (A : Matrix ι ι ℝ) (Δi : ℝ) (Ybar_plus δY_plus : ι → ℝ) (δT_plus : ℝ) :
    heavNetAuxProp A Δi Ybar_plus δY_plus δT_plus =
      NormedSpace.exp (Δi • A) *
        (1 - (δT_plus / δY_plus 0) • Matrix.vecMulVec Ybar_plus (Pi.single 0 1)) := by rfl

/-- Quadrant propagator `Γ_i = G_i - (Ȳ'_{m_i}(T̄_{i+1}^-))⁻¹ Ȳ'(T̄_{i+1}^-) e_{m_i}ᵀ G_i`
(Eq. (5.10)). -/
def heavNetQuadrantProp {ι : Type*} [Fintype ι] [DecidableEq ι] [Zero ι]
    (A : Matrix ι ι ℝ) (Δi : ℝ) (Ybar_plus Ybar_minus δY_plus : ι → ℝ)
    (δT_plus : ℝ) (mi : ι) : Matrix ι ι ℝ :=
  let Gi := heavNetAuxProp A Δi Ybar_plus δY_plus δT_plus;
  Gi - (Ybar_minus mi)⁻¹ • Matrix.vecMulVec Ybar_minus (Pi.single mi 1 ᵥ* Gi)
theorem heavNetQuadrantProp_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Zero ι]
    (A : Matrix ι ι ℝ) (Δi : ℝ) (Ybar_plus Ybar_minus δY_plus : ι → ℝ)
    (δT_plus : ℝ) (mi : ι) :
    heavNetQuadrantProp A Δi Ybar_plus Ybar_minus δY_plus δT_plus mi =
      let Gi := heavNetAuxProp A Δi Ybar_plus δY_plus δT_plus;
      Gi - (Ybar_minus mi)⁻¹ • Matrix.vecMulVec Ybar_minus (Pi.single mi 1 ᵥ* Gi) := by rfl

/-- Action of `G_i` on `δY(T_i^+)` recovers `f^i` whenever `δY_0(T_i^+) ≠ 0`. -/
theorem heavNetAuxProp_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] [Zero ι]
    (A : Matrix ι ι ℝ) (Δi : ℝ) (Ybar_plus : ι → ℝ) {δY_plus : ι → ℝ}
    (hδY : δY_plus 0 ≠ 0) (δT_plus : ℝ) :
    heavNetAuxProp A Δi Ybar_plus δY_plus δT_plus *ᵥ δY_plus =
      heavNetPreCrossVec A Δi Ybar_plus δY_plus δT_plus := by
  rw [heavNetAuxProp_def, heavNetPreCrossVec_def, ← Matrix.mulVec_mulVec,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
    single_one_dotProduct, op_smul_eq_smul, smul_smul, div_mul_cancel₀ _ hδY]

/-- Exact quadrant matrix transport `Γ_i δY(T_i^+) = f^i - (f^i_{m_i} / Ȳ'_{m_i}(T̄_{i+1}^-)) Ȳ'`
(Eqs. (5.8)–(5.11)) whenever `δY_0(T_i^+) ≠ 0`. -/
theorem heavNetQuadrantProp_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] [Zero ι]
    (A : Matrix ι ι ℝ) (Δi : ℝ) (Ybar_plus Ybar_minus : ι → ℝ) {δY_plus : ι → ℝ}
    (hδY : δY_plus 0 ≠ 0) (δT_plus : ℝ) (mi : ι) :
    heavNetQuadrantProp A Δi Ybar_plus Ybar_minus δY_plus δT_plus mi *ᵥ δY_plus =
      heavNetInterQuadrantPerturb A Δi Ybar_plus Ybar_minus δY_plus δT_plus
        (-heavNetPreCrossVec A Δi Ybar_plus δY_plus δT_plus mi / Ybar_minus mi) := by
  set Gi := heavNetAuxProp A Δi Ybar_plus δY_plus δT_plus
  have hGi := heavNetAuxProp_mulVec A Δi Ybar_plus hδY δT_plus
  have hdot : (Pi.single mi (1 : ℝ) ᵥ* Gi) ⬝ᵥ δY_plus = (Gi *ᵥ δY_plus) mi := by
    rw [← Matrix.dotProduct_mulVec, single_one_dotProduct]
  rw [heavNetQuadrantProp_def]; dsimp only
  change (Gi - (Ybar_minus mi)⁻¹ •
      Matrix.vecMulVec Ybar_minus (Pi.single mi 1 ᵥ* Gi)) *ᵥ δY_plus = _
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hdot, hGi,
    op_smul_eq_smul, smul_smul, inv_mul_eq_div, heavNetInterQuadrantPerturb_def,
    sub_eq_add_neg, ← neg_smul, neg_div]

end InterQuadrant

/-! ### 5. Full-Period Propagator `Ψ`, Non-Commutativity & Multi-Period Maps (Eqs. (5.12)–(5.14)) -/
section PeriodAndOrderDependence

/-- Full-period perturbation propagator `Ψ = L_4 Γ_4 L_3 Γ_3 L_2 Γ_2 L_1 Γ_1` (Eq. (5.12)). -/
def heavNetPeriodProp {ι : Type*} [Fintype ι]
    (L1 Γ1 L2 Γ2 L3 Γ3 L4 Γ4 : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  L4 * Γ4 * L3 * Γ3 * L2 * Γ2 * L1 * Γ1
theorem heavNetPeriodProp_def {ι : Type*} [Fintype ι]
    (L1 Γ1 L2 Γ2 L3 Γ3 L4 Γ4 : Matrix ι ι ℝ) :
    heavNetPeriodProp L1 Γ1 L2 Γ2 L3 Γ3 L4 Γ4 = L4 * Γ4 * L3 * Γ3 * L2 * Γ2 * L1 * Γ1 := by rfl

/-- Single-period composition `δY(T_4^+) = Ψ δY(0)` (Eq. (5.12)). -/
theorem heavNetPeriodProp_mulVec {ι : Type*} [Fintype ι]
    (L1 Γ1 L2 Γ2 L3 Γ3 L4 Γ4 : Matrix ι ι ℝ)
    {δY0 δY1m δY1p δY2m δY2p δY3m δY3p δY4m δY4p : ι → ℝ}
    (h1m : Γ1 *ᵥ δY0 = δY1m) (h1p : L1 *ᵥ δY1m = δY1p)
    (h2m : Γ2 *ᵥ δY1p = δY2m) (h2p : L2 *ᵥ δY2m = δY2p)
    (h3m : Γ3 *ᵥ δY2p = δY3m) (h3p : L3 *ᵥ δY3m = δY3p)
    (h4m : Γ4 *ᵥ δY3p = δY4m) (h4p : L4 *ᵥ δY4m = δY4p) :
    heavNetPeriodProp L1 Γ1 L2 Γ2 L3 Γ3 L4 Γ4 *ᵥ δY0 = δY4p := by
  rw [heavNetPeriodProp_def]
  simp only [← Matrix.mulVec_mulVec, h1m, h1p, h2m, h2p, h3m, h3p, h4m, h4p]

/-- Multi-period propagator product `Ψ^{(m-1)} Ψ^{(m-2)} ⋯ Ψ^{(0)}` (Eq. (5.14)). -/
def heavNetMultiPeriodProp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ψseq : ℕ → Matrix ι ι ℝ) (m : ℕ) : Matrix ι ι ℝ :=
  (List.range m).foldl (fun acc k ↦ Ψseq k * acc) 1
theorem heavNetMultiPeriodProp_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ψseq : ℕ → Matrix ι ι ℝ) (m : ℕ) :
    heavNetMultiPeriodProp Ψseq m = (List.range m).foldl (fun acc k ↦ Ψseq k * acc) 1 := by rfl

@[simp]
theorem heavNetMultiPeriodProp_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ψseq : ℕ → Matrix ι ι ℝ) :
    heavNetMultiPeriodProp Ψseq 0 = 1 := by simp [heavNetMultiPeriodProp_def]

theorem heavNetMultiPeriodProp_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ψseq : ℕ → Matrix ι ι ℝ) (m : ℕ) :
    heavNetMultiPeriodProp Ψseq (m + 1) = Ψseq m * heavNetMultiPeriodProp Ψseq m := by
  rw [heavNetMultiPeriodProp_def, heavNetMultiPeriodProp_def, List.range_succ,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Recursive multi-period perturbation evolution `δY^{(m+1)} = Ψ^{(m)} δY^{(m)}`
(Eqs. (5.13)–(5.14)). -/
theorem heavNetMultiPeriodProp_mulVec_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ψseq : ℕ → Matrix ι ι ℝ) (m : ℕ) (δY0 : ι → ℝ) :
    heavNetMultiPeriodProp Ψseq (m + 1) *ᵥ δY0 =
      Ψseq m *ᵥ (heavNetMultiPeriodProp Ψseq m *ᵥ δY0) := by
  rw [heavNetMultiPeriodProp_succ, ← Matrix.mulVec_mulVec]

/-- Exact commutativity criterion for two sequential saltation factors `Γ_{i,a}` and `Γ_{i,b}`
at distinct indices `a ≠ b`: they commute iff `Y^{i,b}_a = 0` and `Y^{i,a}_b = 0`. -/
theorem heavNetStepSaltation_comm_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Yia Yib : ι → ℝ} {a b : ι} (hab : a ≠ b) (ha : Yia a ≠ 0) (hb : Yib b ≠ 0) :
    heavNetStepSaltation Yia a * heavNetStepSaltation Yib b =
        heavNetStepSaltation Yib b * heavNetStepSaltation Yia a ↔
      Yib a = 0 ∧ Yia b = 0 := by
  have hrank1 : ∀ (u v : ι → ℝ) (i j r c : ι),
      ((u i)⁻¹ • Matrix.vecMulVec u (Pi.single i 1) *
        ((v j)⁻¹ • Matrix.vecMulVec v (Pi.single j 1))) r c =
      (u i)⁻¹ * (v j)⁻¹ * (v i * u r * (if c = j then 1 else 0)) := by
    intro u v i j r c
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
      Pi.single_apply]
    rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp only [↓reduceIte, mul_one]; ring
  have hcomm_entry : ∀ r c : ι,
      (heavNetStepSaltation Yia a * heavNetStepSaltation Yib b) r c -
        (heavNetStepSaltation Yib b * heavNetStepSaltation Yia a) r c =
      (Yia a)⁻¹ * (Yib b)⁻¹ *
        (Yib a * Yia r * (if c = b then 1 else 0) -
          Yia b * Yib r * (if c = a then 1 else 0)) := by
    intro r c
    simp only [heavNetStepSaltation_def, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, Matrix.sub_apply, hrank1]
    ring
  constructor
  · intro h
    have hinv : ¬((Yia a)⁻¹ = 0 ∨ (Yib b)⁻¹ = 0) := by simp [ha, hb]
    have hsub1 := sub_eq_zero.mpr (congrFun (congrFun h a) b)
    have hsub2 := sub_eq_zero.mpr (congrFun (congrFun h b) a)
    rw [hcomm_entry a b] at hsub1; rw [hcomm_entry b a] at hsub2
    simp only [↓reduceIte, mul_one, hab, hab.symm, mul_zero, sub_zero, zero_sub,
      mul_eq_zero, neg_eq_zero] at hsub1 hsub2
    exact ⟨(hsub1.resolve_left hinv).resolve_right ha, (hsub2.resolve_left hinv).resolve_right hb⟩
  · rintro ⟨hba, hab'⟩; ext r c; rw [← sub_eq_zero, hcomm_entry r c, hba, hab']; ring

/-- Order dependence of sequential saltations: nonzero cross-coupling (`Y^{i,b}_a ≠ 0` or
`Y^{i,a}_b ≠ 0`) at distinct coordinates `a ≠ b` implies `Γ_{i,a} Γ_{i,b} ≠ Γ_{i,b} Γ_{i,a}`. -/
theorem heavNetStepSaltation_mul_ne_of_coupled {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Yia Yib : ι → ℝ} {a b : ι} (hab : a ≠ b) (ha : Yia a ≠ 0) (hb : Yib b ≠ 0)
    (hcoup : Yib a ≠ 0 ∨ Yia b ≠ 0) :
    heavNetStepSaltation Yia a * heavNetStepSaltation Yib b ≠
      heavNetStepSaltation Yib b * heavNetStepSaltation Yia a := by
  intro hcomm
  obtain ⟨h1, h2⟩ := (heavNetStepSaltation_comm_iff hab ha hb).mp hcomm
  rcases hcoup with h | h
  · exact h h1
  · exact h h2

/-- Concrete `N = 2` (`Fin 2 × Fin 2`) non-vacuity witness demonstrating row-sum-constrained
couplings (`w^{uu} = 1`, `w^{vu} = 2`, `w^{uv} = 1`, `w^{vv} = 1/4`), order-dependent sequential
saltation products `L_i`, and multi-period propagation `Ψ^{(1)} Ψ^{(0)} δY(0)` differing from
`(Ψ^{(0)})^2 δY(0)`. -/
theorem networkHeaviside_twoNode_witness :
    let Wuu : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 4, 1 / 4], ![1 / 4, 3 / 4]]
    let Wvu : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 2, 1 / 2], ![1 / 2, 3 / 2]]
    let Wuv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 4, 1 / 4], ![1 / 4, 3 / 4]]
    let Wvv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 16, 1 / 16], ![1 / 16, 3 / 16]]
    let Y0 : Fin 2 × Fin 2 → ℝ :=
      fun p ↦ if p = (0, 0) then -2 else if p = (1, 0) then -1 else 0
    let Y1 : Fin 2 × Fin 2 → ℝ :=
      fun p ↦ if p = (0, 0) then -1 else if p = (1, 0) then -3 else 0
    let L_01 := heavNetSwitchSaltation ![Y0, Y1] ![(0, 0), (1, 0)]
    let L_10 := heavNetSwitchSaltation ![Y1, Y0] ![(1, 0), (0, 0)]
    let δY : Fin 2 × Fin 2 → ℝ :=
      fun p ↦ if p = (0, 0) then 1 else if p = (1, 0) then 2 else 0
    let Ψseq : ℕ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      fun m ↦ if m = 0 then heavNetPeriodProp L_01 1 1 1 1 1 1 1
              else heavNetPeriodProp L_10 1 1 1 1 1 1 1
    (∀ i : Fin 2, ∑ j : Fin 2, Wuu i j = 1) ∧
      (∀ i : Fin 2, ∑ j : Fin 2, Wvu i j = 2) ∧
      (∀ i : Fin 2, ∑ j : Fin 2, Wuv i j = 1) ∧
      (∀ i : Fin 2, ∑ j : Fin 2, Wvv i j = 1 / 4) ∧
      L_01 ≠ L_10 ∧
      L_01 *ᵥ δY ≠ L_10 *ᵥ δY ∧
      heavNetMultiPeriodProp Ψseq 2 *ᵥ δY ≠ (Ψseq 0 * Ψseq 0) *ᵥ δY := by
  intro Wuu Wvu Wuv Wvv Y0 Y1 L_01 L_10 δY Ψseq
  have hL2 : ∀ (Ya Yb : Fin 2 × Fin 2 → ℝ) (ma mb : Fin 2 × Fin 2) (v : Fin 2 × Fin 2 → ℝ),
      heavNetSwitchSaltation ![Ya, Yb] ![ma, mb] *ᵥ v =
        heavNetStepSaltation Yb mb *ᵥ (heavNetStepSaltation Ya ma *ᵥ v) := by
    intro Ya Yb ma mb v
    rw [heavNetSwitchSaltation_succ, heavNetSwitchSaltation_succ, heavNetSwitchSaltation_zero,
      Matrix.mul_one, Matrix.mulVec_mulVec]; rfl
  have hL01_vec : (L_01 *ᵥ δY) (0, 0) = -(1 / 2) := by
    dsimp only [L_01]; rw [hL2]
    simp [heavNetStepSaltation_mulVec, heavNetCrossingTimePerturb_def, Y0, Y1, δY]; norm_num
  have hL10_vec : (L_10 *ᵥ δY) (0, 0) = 0 := by
    dsimp only [L_10]; rw [hL2]
    simp [heavNetStepSaltation_mulVec, heavNetCrossingTimePerturb_def, Y0, Y1, δY]; norm_num
  have hvec_ne : L_01 *ᵥ δY ≠ L_10 *ᵥ δY := by
    intro h; have h0 := congrFun h (0, 0); linarith
  have hL_ne : L_01 ≠ L_10 := fun h ↦ hvec_ne (congrArg (fun M ↦ M *ᵥ δY) h)
  have hΨ0 : Ψseq 0 = L_01 := by simp [Ψseq, heavNetPeriodProp_def]
  have hΨ1 : Ψseq 1 = L_10 := by simp [Ψseq, heavNetPeriodProp_def]
  have hmulti_ne : heavNetMultiPeriodProp Ψseq 2 *ᵥ δY ≠ (Ψseq 0 * Ψseq 0) *ᵥ δY := by
    rw [heavNetMultiPeriodProp_succ, heavNetMultiPeriodProp_succ, heavNetMultiPeriodProp_zero,
      Matrix.mul_one, hΨ1, hΨ0, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h1 : ((L_10 *ᵥ (L_01 *ᵥ δY)) (0, 0)) = 0 := by
      dsimp only [L_10, L_01]; rw [hL2, hL2]
      simp [heavNetStepSaltation_mulVec, heavNetCrossingTimePerturb_def, Y0, Y1, δY]; norm_num
    have h2 : ((L_01 *ᵥ (L_01 *ᵥ δY)) (0, 0)) = -(1 / 12) := by
      dsimp only [L_01]; rw [hL2, hL2]
      simp [heavNetStepSaltation_mulVec, heavNetCrossingTimePerturb_def, Y0, Y1, δY]; norm_num
    intro h; have h0 := congrFun h (0, 0); linarith
  refine ⟨?_, ?_, ?_, ?_, hL_ne, hvec_ne, hmulti_ne⟩ <;>
    intro i <;> fin_cases i <;> simp [Wuu, Wvu, Wuv, Wvv, Fin.sum_univ_two] <;> norm_num

end PeriodAndOrderDependence
end Papers.arxiv_1801_08366
