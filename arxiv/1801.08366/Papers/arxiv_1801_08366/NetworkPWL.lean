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

public import PaperLib.LinearAlgebra.Matrix.BlockCirculantSpectral
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_1801_08366.SingleNodePWLFloquet

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo

/-!
# Piecewise Linear Wilson-Cowan Networks and Master Stability Function Analysis

Network Wilson-Cowan ODEs, row-sum synchronous states, Kronecker coordinate change,
block-circulant DFT diagonalization into `2 × 2` mode variational problems, `p = 0` reduction,
network monodromy characteristic polynomial factorization, bifurcation conditions, and the
exponential ring network example (Section 3 and Section 3.1, Eqs. (3.1)–(3.14)), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_1801_08366.IsWCNetworkSol`, `Papers.arxiv_1801_08366.HasWCNetworkRowSums`,
  `Papers.arxiv_1801_08366.isWCNetworkSol_sync_of_isWCSol`: network ODE (Eqs. (3.1)–(3.2)) and
  synchronous orbit under row-sum constraints.
* `Papers.arxiv_1801_08366.wcNetWeightMatrix`, `Papers.arxiv_1801_08366.wcNetTransformedMatrix`,
  `Papers.arxiv_1801_08366.isWCNetworkSol_iff_isWCNetworkTransformedSol`: Kronecker change of
  variables `Y = 𝒲 X + C` and transformed network ODE (Eqs. (3.3)–(3.5)).
* `Papers.arxiv_1801_08366.wcModeWeightMatrix`,
  `Papers.arxiv_1801_08366.wcModeTransformedMatrix`,
  `Papers.arxiv_1801_08366.inv_blockCirculantDFT_mul_wcNetWeightMatrix_mul`,
  `Papers.arxiv_1801_08366.isWCNetworkVariationalSol_iff_mode`: DFT block-diagonalization and
  mode decoupling (Eqs. (3.6)–(3.11)).
* `Papers.arxiv_1801_08366.pwlModeMonodromy`, `Papers.arxiv_1801_08366.pwlNetworkMonodromy`,
  `Papers.arxiv_1801_08366.charpoly_pwlNetworkMonodromy_map`,
  `Papers.arxiv_1801_08366.det_pwlModeMonodromy`: network monodromy factorization, determinant
  formula, `p = 0` reduction, and tangent / period-doubling / Neimark-Sacker criteria
  (Eqs. (3.12)–(3.13)).
* `Papers.arxiv_1801_08366.ringDist`, `Papers.arxiv_1801_08366.ringKernelWeights`,
  `Papers.arxiv_1801_08366.ringCirculantMatrix`: exponential ring network (Section 3.1,
  Eq. (3.14)).

## Source correspondence

* `EJAM_2018_preprint.tex` (`arXiv:1801.08366v1`, Section 3):
  - Eqs. (3.1)–(3.2): `IsWCNetworkSol`, `HasWCNetworkRowSums`,
    `isWCNetworkSol_sync_of_isWCSol`.
  - Eqs. (3.3)–(3.5): `wcNetWeightMatrix`, `wcNetScaleMatrix`,
    `wcNetTransformedMatrix`, `wcNetInputVec`, `wcNetToUV`, `wcNetFromUV`,
    `isWCNetworkSol_iff_isWCNetworkTransformedSol`.
  - Eqs. (3.6)–(3.11):
    `wcNetVariationalMatrix`, `wcModeWeightMatrix`, `wcModeTransformedMatrix`,
    `inv_blockCirculantDFT_mul_wcNetVariationalMatrix_mul`, `isWCNetworkVariationalSol_iff_mode`.
  - Eqs. (3.12)–(3.13): `pwlModeMonodromy`, `pwlNetworkMonodromy`,
    `pwlModeMonodromy_zero`, `charpoly_pwlNetworkMonodromy_map`, `det_pwlModeMonodromy`,
    `det_sub_one_eq_zero_iff_isRoot_one`, `det_add_one_eq_zero_iff_isRoot_neg_one`.
  - Section 3.1, Eq. (3.14): `ringDist`, `ringKernelWeights`, `ringCirculantMatrix`,
    `sum_ringCirculantMatrix_row`, `ringNetwork_fin3_and_fin31_witness`.

## Formalization Notes

None in Section 3.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators Kronecker Matrix Polynomial

namespace Papers.arxiv_1801_08366

/-! ### 1. Network ODE and Synchronous Orbit under Row-Sum Constraints (Eqs. 3.1–3.2) -/

section NetworkODE

/-- Network Wilson-Cowan ODE system (Eqs. 3.1–3.2) on `N` nodes with coupling matrices
`Wuu`, `Wvu`, `Wuv`, `Wvv`, external inputs `Iu`, `Iv`, timescale `τ`, and firing rate `f`. -/
def IsWCNetworkSol {N : ℕ} (f : ℝ → ℝ) (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ)
    (Iu Iv τ : ℝ) (x : ℝ → Fin N → Fin 2 → ℝ) (t : ℝ) : Prop :=
  ∃ dx : Fin N → Fin 2 → ℝ, HasDerivAt x dx t ∧ ∀ i : Fin N,
    dx i 0 = -(x t i 0) +
      f (Iu + ∑ j : Fin N, Wuu i j * x t j 0 - ∑ j : Fin N, Wvu i j * x t j 1) ∧
    τ * dx i 1 = -(x t i 1) +
      f (Iv + ∑ j : Fin N, Wuv i j * x t j 0 - ∑ j : Fin N, Wvv i j * x t j 1)

theorem isWCNetworkSol_def {N : ℕ} (f : ℝ → ℝ) (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ)
    (Iu Iv τ : ℝ) (x : ℝ → Fin N → Fin 2 → ℝ) (t : ℝ) :
    IsWCNetworkSol f Wuu Wvu Wuv Wvv Iu Iv τ x t =
      (∃ dx : Fin N → Fin 2 → ℝ, HasDerivAt x dx t ∧ ∀ i : Fin N,
        dx i 0 = -(x t i 0) +
          f (Iu + ∑ j : Fin N, Wuu i j * x t j 0 - ∑ j : Fin N, Wvu i j * x t j 1) ∧
        τ * dx i 1 = -(x t i 1) +
          f (Iv + ∑ j : Fin N, Wuv i j * x t j 0 - ∑ j : Fin N, Wvv i j * x t j 1)) := by rfl

/-- Constant row-sum constraints `∑_j W^{αβ}_{ij} = w^{αβ}` for all `i : Fin N`. -/
def HasWCNetworkRowSums {N : ℕ} (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ)
    (wuu wvu wuv wvv : ℝ) : Prop :=
  (∀ i : Fin N, ∑ j : Fin N, Wuu i j = wuu) ∧ (∀ i : Fin N, ∑ j : Fin N, Wvu i j = wvu) ∧
  (∀ i : Fin N, ∑ j : Fin N, Wuv i j = wuv) ∧ (∀ i : Fin N, ∑ j : Fin N, Wvv i j = wvv)

theorem hasWCNetworkRowSums_def {N : ℕ} (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ)
    (wuu wvu wuv wvv : ℝ) :
    HasWCNetworkRowSums Wuu Wvu Wuv Wvv wuu wvu wuv wvv =
      ((∀ i : Fin N, ∑ j : Fin N, Wuu i j = wuu) ∧
       (∀ i : Fin N, ∑ j : Fin N, Wvu i j = wvu) ∧
       (∀ i : Fin N, ∑ j : Fin N, Wuv i j = wuv) ∧
       (∀ i : Fin N, ∑ j : Fin N, Wvv i j = wvv)) := by rfl

/-- Under `HasWCNetworkRowSums`, any single-node solution `u(t)` yields the synchronous
network solution `X_i(t) = u(t)` for all `i : Fin N`. -/
theorem isWCNetworkSol_sync_of_isWCSol {N : ℕ} (f : ℝ → ℝ)
    {Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ} {wuu wvu wuv wvv Iu Iv τ : ℝ}
    (hrow : HasWCNetworkRowSums Wuu Wvu Wuv Wvv wuu wvu wuv wvv)
    {u : ℝ → Fin 2 → ℝ} {t : ℝ} (hu : IsWCSol f wuu wvu wuv wvv Iu Iv τ u t) :
    IsWCNetworkSol f Wuu Wvu Wuv Wvv Iu Iv τ (fun s _ ↦ u s) t := by
  rw [isWCSol_def] at hu
  obtain ⟨huu, hvu, huv, hvv⟩ := hrow
  obtain ⟨du, hdu, h0, h1⟩ := hu
  refine ⟨fun _ ↦ du, hasDerivAt_pi.mpr fun _ ↦ hdu, fun i ↦ ⟨?_, ?_⟩⟩
  · rw [← Finset.sum_mul, huu i, ← Finset.sum_mul, hvu i]; exact h0
  · rw [← Finset.sum_mul, huv i, ← Finset.sum_mul, hvv i]; exact h1

end NetworkODE

/-! ### 2. Kronecker Change of Variables and Transformed Network ODE (Eqs. 3.3–3.6) -/

section KroneckerTransform

/-- Block-Kronecker network coupling matrix `𝒲` on `Fin N × Fin 2` (Eq. 3.3). -/
def wcNetWeightMatrix {N : ℕ} (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ :=
  Wuu ⊗ₖ Matrix.single 0 0 1 - Wvu ⊗ₖ Matrix.single 0 1 1 +
    Wuv ⊗ₖ Matrix.single 1 0 1 - Wvv ⊗ₖ Matrix.single 1 1 1

theorem wcNetWeightMatrix_def {N : ℕ} (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ) :
    wcNetWeightMatrix Wuu Wvu Wuv Wvv =
      Wuu ⊗ₖ Matrix.single 0 0 1 - Wvu ⊗ₖ Matrix.single 0 1 1 +
        Wuv ⊗ₖ Matrix.single 1 0 1 - Wvv ⊗ₖ Matrix.single 1 1 1 := by rfl

@[simp]
theorem wcNetWeightMatrix_apply {N : ℕ} (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ)
    (p q : Fin N × Fin 2) :
    wcNetWeightMatrix Wuu Wvu Wuv Wvv p q =
      wcWeightMatrix (Wuu p.1 q.1) (Wvu p.1 q.1) (Wuv p.1 q.1) (Wvv p.1 q.1) p.2 q.2 := by
  rcases p with ⟨i, a⟩; rcases q with ⟨j, b⟩
  fin_cases a <;> fin_cases b <;> simp [wcNetWeightMatrix_def, Matrix.single]

/-- Network timescale matrix `𝒥 = I_N ⊗ₖ J` on `Fin N × Fin 2` (Eq. 3.5). -/
def wcNetScaleMatrix (N : ℕ) (τ : ℝ) : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ :=
  (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ wcScaleMatrix τ

theorem wcNetScaleMatrix_def (N : ℕ) (τ : ℝ) :
    wcNetScaleMatrix N τ = (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ wcScaleMatrix τ := by rfl

@[simp]
theorem wcNetScaleMatrix_apply (N : ℕ) (τ : ℝ) (p q : Fin N × Fin 2) :
    wcNetScaleMatrix N τ p q = if p.1 = q.1 then wcScaleMatrix τ p.2 q.2 else 0 := by
  simp [wcNetScaleMatrix_def, Matrix.one_apply]

/-- Transformed network drift matrix `𝒜 = -𝒲 𝒥 𝒲⁻¹` on `Fin N × Fin 2` (Eq. 3.5). -/
def wcNetTransformedMatrix {N : ℕ} (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ) (τ : ℝ) :
    Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ :=
  -(wcNetWeightMatrix Wuu Wvu Wuv Wvv * wcNetScaleMatrix N τ *
    (wcNetWeightMatrix Wuu Wvu Wuv Wvv)⁻¹)

theorem wcNetTransformedMatrix_def {N : ℕ} (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ) (τ : ℝ) :
    wcNetTransformedMatrix Wuu Wvu Wuv Wvv τ =
      -(wcNetWeightMatrix Wuu Wvu Wuv Wvv * wcNetScaleMatrix N τ *
        (wcNetWeightMatrix Wuu Wvu Wuv Wvv)⁻¹) := by rfl

/-- Constant network external drive vector `C = 1_N ⊗ (Iu, Iv)` on `Fin N × Fin 2`. -/
def wcNetInputVec (N : ℕ) (Iu Iv : ℝ) : Fin N × Fin 2 → ℝ := fun p ↦ ![Iu, Iv] p.2

theorem wcNetInputVec_def (N : ℕ) (Iu Iv : ℝ) :
    wcNetInputVec N Iu Iv = fun p ↦ ![Iu, Iv] p.2 := by rfl

@[simp]
theorem wcNetInputVec_apply (N : ℕ) (Iu Iv : ℝ) (p : Fin N × Fin 2) :
    wcNetInputVec N Iu Iv p = ![Iu, Iv] p.2 := by rfl

/-- Forward network coordinate change `X ↦ Y = 𝒲 X + C` (Eq. 3.3). -/
def wcNetToUV {N : ℕ} (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ) (Iu Iv : ℝ)
    (x : Fin N → Fin 2 → ℝ) : Fin N × Fin 2 → ℝ :=
  wcNetWeightMatrix Wuu Wvu Wuv Wvv *ᵥ Function.uncurry x + wcNetInputVec N Iu Iv

theorem wcNetToUV_def {N : ℕ} (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ) (Iu Iv : ℝ)
    (x : Fin N → Fin 2 → ℝ) :
    wcNetToUV Wuu Wvu Wuv Wvv Iu Iv x =
      wcNetWeightMatrix Wuu Wvu Wuv Wvv *ᵥ Function.uncurry x + wcNetInputVec N Iu Iv := by rfl

/-- Inverse network coordinate change `Y ↦ X = 𝒲⁻¹ (Y - C)`. -/
def wcNetFromUV {N : ℕ} (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ) (Iu Iv : ℝ)
    (y : Fin N × Fin 2 → ℝ) : Fin N → Fin 2 → ℝ :=
  Function.curry ((wcNetWeightMatrix Wuu Wvu Wuv Wvv)⁻¹ *ᵥ (y - wcNetInputVec N Iu Iv))

theorem wcNetFromUV_def {N : ℕ} (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ) (Iu Iv : ℝ)
    (y : Fin N × Fin 2 → ℝ) :
    wcNetFromUV Wuu Wvu Wuv Wvv Iu Iv y =
      Function.curry
        ((wcNetWeightMatrix Wuu Wvu Wuv Wvv)⁻¹ *ᵥ (y - wcNetInputVec N Iu Iv)) := by rfl

@[simp]
theorem wcNetFromUV_wcNetToUV {N : ℕ} {Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsUnit (wcNetWeightMatrix Wuu Wvu Wuv Wvv)) (Iu Iv : ℝ) (x : Fin N → Fin 2 → ℝ) :
    wcNetFromUV Wuu Wvu Wuv Wvv Iu Iv (wcNetToUV Wuu Wvu Wuv Wvv Iu Iv x) = x := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hW
  rw [wcNetFromUV_def, wcNetToUV_def, add_sub_cancel_right, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  exact Function.curry_uncurry x

@[simp]
theorem wcNetToUV_wcNetFromUV {N : ℕ} {Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ}
    (hW : IsUnit (wcNetWeightMatrix Wuu Wvu Wuv Wvv)) (Iu Iv : ℝ) (y : Fin N × Fin 2 → ℝ) :
    wcNetToUV Wuu Wvu Wuv Wvv Iu Iv (wcNetFromUV Wuu Wvu Wuv Wvv Iu Iv y) = y := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hW
  rw [wcNetToUV_def, wcNetFromUV_def, Function.uncurry_curry, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec, sub_add_cancel]

/-- Transformed network ODE (Eq. 3.4): `dY/dt = 𝒜 (Y - C) + 𝒲 𝒥 F(Y)`. -/
def IsWCNetworkTransformedSol {N : ℕ} (f : ℝ → ℝ) (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ)
    (Iu Iv τ : ℝ) (y : ℝ → Fin N × Fin 2 → ℝ) (t : ℝ) : Prop :=
  HasDerivAt y
    (wcNetTransformedMatrix Wuu Wvu Wuv Wvv τ *ᵥ (y t - wcNetInputVec N Iu Iv) +
      (wcNetWeightMatrix Wuu Wvu Wuv Wvv * wcNetScaleMatrix N τ) *ᵥ fun p ↦ f (y t p)) t

theorem isWCNetworkTransformedSol_def {N : ℕ} (f : ℝ → ℝ)
    (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ) (Iu Iv τ : ℝ)
    (y : ℝ → Fin N × Fin 2 → ℝ) (t : ℝ) :
    IsWCNetworkTransformedSol f Wuu Wvu Wuv Wvv Iu Iv τ y t =
      HasDerivAt y
        (wcNetTransformedMatrix Wuu Wvu Wuv Wvv τ *ᵥ (y t - wcNetInputVec N Iu Iv) +
          (wcNetWeightMatrix Wuu Wvu Wuv Wvv * wcNetScaleMatrix N τ) *ᵥ
            fun p ↦ f (y t p)) t := by rfl

private lemma hasDerivAt_mulVec_const_net {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    {x : ℝ → ι → ℝ} {dx : ι → ℝ} {t : ℝ} (hx : HasDerivAt x dx t) :
    HasDerivAt (fun s ↦ M *ᵥ x s) (M *ᵥ dx) t := by
  rw [hasDerivAt_pi] at hx ⊢
  intro i; simp only [Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ (hx j).const_mul (M i j)

private lemma hasDerivAt_uncurry_iff {N : ℕ} {x : ℝ → Fin N → Fin 2 → ℝ}
    {dx : Fin N → Fin 2 → ℝ} {t : ℝ} :
    HasDerivAt (fun s ↦ Function.uncurry (x s)) (Function.uncurry dx) t ↔ HasDerivAt x dx t := by
  rw [hasDerivAt_pi, hasDerivAt_pi]; simp_rw [hasDerivAt_pi]
  exact ⟨fun h i a ↦ h (i, a), fun h ⟨i, a⟩ ↦ h i a⟩

/-- Exact equivalence between the network Wilson-Cowan ODE (Eqs. 3.1–3.2) and the transformed
network ODE (Eq. 3.4) under `IsUnit 𝒲` and `τ ≠ 0`. -/
theorem isWCNetworkSol_iff_isWCNetworkTransformedSol {N : ℕ} (f : ℝ → ℝ)
    {Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ} {Iu Iv τ : ℝ}
    (hW : IsUnit (wcNetWeightMatrix Wuu Wvu Wuv Wvv)) (hτ : τ ≠ 0)
    (x : ℝ → Fin N → Fin 2 → ℝ) (t : ℝ) :
    IsWCNetworkSol f Wuu Wvu Wuv Wvv Iu Iv τ x t ↔
      IsWCNetworkTransformedSol f Wuu Wvu Wuv Wvv Iu Iv τ
        (fun s ↦ wcNetToUV Wuu Wvu Wuv Wvv Iu Iv (x s)) t := by
  have huW := (Matrix.isUnit_iff_isUnit_det _).mp hW
  let W := wcNetWeightMatrix Wuu Wvu Wuv Wvv; let J := wcNetScaleMatrix N τ
  let A := wcNetTransformedMatrix Wuu Wvu Wuv Wvv τ; let C := wcNetInputVec N Iu Iv
  have hY0 : ∀ (s : ℝ) (i : Fin N), wcNetToUV Wuu Wvu Wuv Wvv Iu Iv (x s) (i, 0) =
      Iu + ∑ j : Fin N, Wuu i j * x s j 0 - ∑ j : Fin N, Wvu i j * x s j 1 := fun s i ↦ by
    simp only [wcNetToUV_def, wcNetInputVec_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two, wcNetWeightMatrix_apply, wcWeightMatrix_apply,
      Function.uncurry_apply_pair, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_mul, Finset.sum_add_distrib,
      Finset.sum_neg_distrib]
    ring
  have hY1 : ∀ (s : ℝ) (i : Fin N), wcNetToUV Wuu Wvu Wuv Wvv Iu Iv (x s) (i, 1) =
      Iv + ∑ j : Fin N, Wuv i j * x s j 0 - ∑ j : Fin N, Wvv i j * x s j 1 := fun s i ↦ by
    simp only [wcNetToUV_def, wcNetInputVec_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two, wcNetWeightMatrix_apply, wcWeightMatrix_apply,
      Function.uncurry_apply_pair, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_mul, Finset.sum_add_distrib,
      Finset.sum_neg_distrib]
    ring
  constructor
  · rintro ⟨dx, hdx, heq⟩
    have hYderiv := (hasDerivAt_mulVec_const_net W (hasDerivAt_uncurry_iff.mpr hdx)).add_const C
    have hdx_eq : Function.uncurry dx = -(J *ᵥ Function.uncurry (x t)) +
        J *ᵥ fun p ↦ f (wcNetToUV Wuu Wvu Wuv Wvv Iu Iv (x t) p) := by
      ext ⟨i, a⟩; dsimp only [J]; fin_cases a
      · have h0 := (heq i).1
        simp [wcNetScaleMatrix_apply, wcScaleMatrix_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_prod_type, Fin.sum_univ_two, hY0]
        linarith
      · have h1' : dx i 1 = τ⁻¹ * (-(x t i 1) +
            f (Iv + ∑ j : Fin N, Wuv i j * x t j 0 - ∑ j : Fin N, Wvv i j * x t j 1)) := by
          rw [← (heq i).2]; field_simp [hτ]
        simp [wcNetScaleMatrix_apply, wcScaleMatrix_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_prod_type, Fin.sum_univ_two, hY1, h1']
        ring
    have hAW : A * W = -(W * J) := by
      dsimp only [A]; rw [wcNetTransformedMatrix_def, Matrix.neg_mul, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ huW, Matrix.mul_one]
    have hWdx : W *ᵥ Function.uncurry dx = A *ᵥ (wcNetToUV Wuu Wvu Wuv Wvv Iu Iv (x t) - C) +
        (W * J) *ᵥ fun p ↦ f (wcNetToUV Wuu Wvu Wuv Wvv Iu Iv (x t) p) := by
      rw [hdx_eq, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, wcNetToUV_def, add_sub_cancel_right, Matrix.mulVec_mulVec,
        hAW, Matrix.neg_mulVec]
    rw [isWCNetworkTransformedSol_def]; dsimp only [A, W, J, C] at hWdx; rwa [← hWdx]
  · intro hy
    have hinv := hasDerivAt_mulVec_const_net W⁻¹ (hy.sub_const C)
    have hx_eq : (fun s ↦ W⁻¹ *ᵥ (wcNetToUV Wuu Wvu Wuv Wvv Iu Iv (x s) - C)) =
        fun s ↦ Function.uncurry (x s) := by
      funext s; rw [wcNetToUV_def, add_sub_cancel_right, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ huW, Matrix.one_mulVec]
    rw [hx_eq] at hinv
    have hWAW : W⁻¹ * A * W = -J := by
      dsimp only [A]; rw [wcNetTransformedMatrix_def, Matrix.mul_neg, Matrix.neg_mul]; congr 1
      calc W⁻¹ * (W * J * W⁻¹) * W = (W⁻¹ * W) * J * (W⁻¹ * W) := by simp only [Matrix.mul_assoc]
        _ = J := by rw [Matrix.nonsing_inv_mul _ huW, Matrix.one_mul, Matrix.mul_one]
    have hmul : W⁻¹ *ᵥ (A *ᵥ (wcNetToUV Wuu Wvu Wuv Wvv Iu Iv (x t) - C) +
        (W * J) *ᵥ fun p ↦ f (wcNetToUV Wuu Wvu Wuv Wvv Iu Iv (x t) p)) =
        -(J *ᵥ Function.uncurry (x t)) +
          J *ᵥ fun p ↦ f (wcNetToUV Wuu Wvu Wuv Wvv Iu Iv (x t) p) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        ← Matrix.mul_assoc W⁻¹ W J, Matrix.nonsing_inv_mul _ huW, Matrix.one_mul,
        wcNetToUV_def, add_sub_cancel_right, Matrix.mulVec_mulVec, hWAW, Matrix.neg_mulVec]
    refine ⟨Function.curry (W⁻¹ *ᵥ (A *ᵥ (wcNetToUV Wuu Wvu Wuv Wvv Iu Iv (x t) - C) +
        (W * J) *ᵥ fun p ↦ f (wcNetToUV Wuu Wvu Wuv Wvv Iu Iv (x t) p))),
      hasDerivAt_uncurry_iff.mp hinv, fun i ↦ ⟨?_, ?_⟩⟩
    · simpa [Function.curry_apply, J, wcNetScaleMatrix_apply, wcScaleMatrix_apply, Matrix.mulVec,
        dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, hY0] using congrFun hmul (i, 0)
    · have h1 := congrFun hmul (i, 1)
      have h1' : (W⁻¹ *ᵥ (A *ᵥ (wcNetToUV Wuu Wvu Wuv Wvv Iu Iv (x t) - C) +
          (W * J) *ᵥ fun p ↦ f (wcNetToUV Wuu Wvu Wuv Wvv Iu Iv (x t) p))) (i, 1) =
          -(τ⁻¹ * x t i 1) +
            τ⁻¹ * f (Iv + ∑ j : Fin N, Wuv i j * x t j 0 - ∑ j : Fin N, Wvv i j * x t j 1) := by
        rw [h1]; simp [J, wcNetScaleMatrix_apply, wcScaleMatrix_apply, Matrix.mulVec, dotProduct,
          Fintype.sum_prod_type, Fin.sum_univ_two, hY1]
      rw [Function.curry_apply, h1']; field_simp [hτ]

/-- Linearized network variational matrix `𝒜 + 𝒲 𝒥 (I_N ⊗ₖ D)` along a synchronous state
with local `2 × 2` Jacobian `D` (Eq. 3.6). -/
def wcNetVariationalMatrix {N : ℕ} (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ) (τ : ℝ)
    (D : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ :=
  wcNetTransformedMatrix Wuu Wvu Wuv Wvv τ +
    wcNetWeightMatrix Wuu Wvu Wuv Wvv * wcNetScaleMatrix N τ *
      ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ D)

theorem wcNetVariationalMatrix_def {N : ℕ} (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ) (τ : ℝ)
    (D : Matrix (Fin 2) (Fin 2) ℝ) :
    wcNetVariationalMatrix Wuu Wvu Wuv Wvv τ D =
      wcNetTransformedMatrix Wuu Wvu Wuv Wvv τ +
        wcNetWeightMatrix Wuu Wvu Wuv Wvv * wcNetScaleMatrix N τ *
          ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ D) := by rfl

/-- Network switching-strip Jacobian `𝒜_+(ε)` for `0 < U < ε` (Eq. 3.13). -/
def wcNetGainMatrixPlus {N : ℕ} (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ) (τ ε : ℝ) :
    Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ :=
  wcNetVariationalMatrix Wuu Wvu Wuv Wvv τ (ε⁻¹ • Matrix.single 0 0 1)

theorem wcNetGainMatrixPlus_def {N : ℕ} (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ) (τ ε : ℝ) :
    wcNetGainMatrixPlus Wuu Wvu Wuv Wvv τ ε =
      wcNetVariationalMatrix Wuu Wvu Wuv Wvv τ (ε⁻¹ • Matrix.single 0 0 1) := by rfl

/-- Network switching-strip Jacobian `𝒜_-(ε)` for `0 < V < ε` (Eq. 3.13). -/
def wcNetGainMatrixMinus {N : ℕ} (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ) (τ ε : ℝ) :
    Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ :=
  wcNetVariationalMatrix Wuu Wvu Wuv Wvv τ (ε⁻¹ • Matrix.single 1 1 1)

theorem wcNetGainMatrixMinus_def {N : ℕ} (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ) (τ ε : ℝ) :
    wcNetGainMatrixMinus Wuu Wvu Wuv Wvv τ ε =
      wcNetVariationalMatrix Wuu Wvu Wuv Wvv τ (ε⁻¹ • Matrix.single 1 1 1) := by rfl

/-- Linearized network perturbation ODE `d/dt δY = (𝒜 + 𝒲 𝒥 (I_N ⊗ₖ D(t))) δY` (Eq. 3.6). -/
def IsWCNetworkVariationalSol {N : ℕ} (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ) (τ : ℝ)
    (D : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (δY : ℝ → Fin N × Fin 2 → ℝ) (t : ℝ) : Prop :=
  HasDerivAt δY (wcNetVariationalMatrix Wuu Wvu Wuv Wvv τ (D t) *ᵥ δY t) t

theorem isWCNetworkVariationalSol_def {N : ℕ} (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ) (τ : ℝ)
    (D : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (δY : ℝ → Fin N × Fin 2 → ℝ) (t : ℝ) :
    IsWCNetworkVariationalSol Wuu Wvu Wuv Wvv τ D δY t =
      HasDerivAt δY (wcNetVariationalMatrix Wuu Wvu Wuv Wvv τ (D t) *ᵥ δY t) t := by rfl

end KroneckerTransform

/-! ### 3. Circulant Coupling, DFT Block-Diagonalization, and Mode Monodromy (Eqs. (3.7)–(3.13)) -/

section CirculantModeReduction

/-- When `W^{αβ} = rowCirculant c^{αβ}`, `𝒲` is the block row-circulant matrix generated by
`μ ↦ wcWeightMatrix (c^{uu} μ) (c^{vu} μ) (c^{uv} μ) (c^{vv} μ)`. -/
theorem wcNetWeightMatrix_rowCirculant {N : ℕ} (cuu cvu cuv cvv : Fin N → ℝ) :
    wcNetWeightMatrix (Matrix.rowCirculant cuu) (Matrix.rowCirculant cvu)
      (Matrix.rowCirculant cuv) (Matrix.rowCirculant cvv) =
    Matrix.blockRowCirculant (fun μ ↦ wcWeightMatrix (cuu μ) (cvu μ) (cuv μ) (cvv μ)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [wcNetWeightMatrix_apply, Matrix.blockRowCirculant_apply, Matrix.rowCirculant_apply]

/-- Fourier mode coupling matrix `Λ(p) = [[ν^{uu}(p), -ν^{vu}(p)], [ν^{uv}(p), -ν^{vv}(p)]]`
for `p : Fin N` (Eqs. (3.7)–(3.9)). -/
def wcModeWeightMatrix {N : ℕ} (cuu cvu cuv cvv : Fin N → ℝ) (p : Fin N) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![Matrix.circulantEigenval (Complex.ofReal ∘ cuu) p,
      -Matrix.circulantEigenval (Complex.ofReal ∘ cvu) p],
    ![Matrix.circulantEigenval (Complex.ofReal ∘ cuv) p,
      -Matrix.circulantEigenval (Complex.ofReal ∘ cvv) p]]

theorem wcModeWeightMatrix_def {N : ℕ} (cuu cvu cuv cvv : Fin N → ℝ) (p : Fin N) :
    wcModeWeightMatrix cuu cvu cuv cvv p =
      Matrix.of ![![Matrix.circulantEigenval (Complex.ofReal ∘ cuu) p,
          -Matrix.circulantEigenval (Complex.ofReal ∘ cvu) p],
        ![Matrix.circulantEigenval (Complex.ofReal ∘ cuv) p,
          -Matrix.circulantEigenval (Complex.ofReal ∘ cvv) p]] := by rfl

@[simp]
theorem wcModeWeightMatrix_apply {N : ℕ} (cuu cvu cuv cvv : Fin N → ℝ)
    (p : Fin N) (a b : Fin 2) :
    wcModeWeightMatrix cuu cvu cuv cvv p a b =
      ![![Matrix.circulantEigenval (Complex.ofReal ∘ cuu) p,
          -Matrix.circulantEigenval (Complex.ofReal ∘ cvu) p],
        ![Matrix.circulantEigenval (Complex.ofReal ∘ cuv) p,
          -Matrix.circulantEigenval (Complex.ofReal ∘ cvv) p]] a b := by rfl

/-- The `p`-th reduced Fourier block of `𝒲_ℂ` equals `Λ(p)`. -/
theorem blockCirculantBlock_wcWeightMatrix_eq {N : ℕ} (cuu cvu cuv cvv : Fin N → ℝ) (p : Fin N) :
    Matrix.blockCirculantBlock
        (fun μ ↦ (wcWeightMatrix (cuu μ) (cvu μ) (cuv μ) (cvv μ)).map Complex.ofReal) p =
      wcModeWeightMatrix cuu cvu cuv cvv p := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [Matrix.blockCirculantBlock_apply, Matrix.circulantEigenval_def,
      wcWeightMatrix_def, mul_comm]

/-- Mode drift matrix `A(p) = -Λ(p) J Λ(p)⁻¹` (Eq. 3.11). -/
def wcModeTransformedMatrix {N : ℕ} (cuu cvu cuv cvv : Fin N → ℝ) (τ : ℝ) (p : Fin N) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  -(wcModeWeightMatrix cuu cvu cuv cvv p *
    (wcScaleMatrix τ).map Complex.ofReal * (wcModeWeightMatrix cuu cvu cuv cvv p)⁻¹)

theorem wcModeTransformedMatrix_def {N : ℕ} (cuu cvu cuv cvv : Fin N → ℝ) (τ : ℝ) (p : Fin N) :
    wcModeTransformedMatrix cuu cvu cuv cvv τ p =
      -(wcModeWeightMatrix cuu cvu cuv cvv p *
        (wcScaleMatrix τ).map Complex.ofReal * (wcModeWeightMatrix cuu cvu cuv cvv p)⁻¹) := by rfl

/-- Mode switching-strip matrix `A_+(p; ε)` (Eq. (3.13)). -/
def wcModeGainMatrixPlus {N : ℕ} (cuu cvu cuv cvv : Fin N → ℝ) (τ ε : ℝ) (p : Fin N) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  wcModeTransformedMatrix cuu cvu cuv cvv τ p +
    (ε⁻¹ : ℂ) • (wcModeWeightMatrix cuu cvu cuv cvv p *
      (wcScaleMatrix τ).map Complex.ofReal * (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℂ))

theorem wcModeGainMatrixPlus_def {N : ℕ} (cuu cvu cuv cvv : Fin N → ℝ) (τ ε : ℝ) (p : Fin N) :
    wcModeGainMatrixPlus cuu cvu cuv cvv τ ε p =
      wcModeTransformedMatrix cuu cvu cuv cvv τ p +
        (ε⁻¹ : ℂ) • (wcModeWeightMatrix cuu cvu cuv cvv p *
          (wcScaleMatrix τ).map Complex.ofReal *
          (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℂ)) := by rfl

/-- Mode switching-strip matrix `A_-(p; ε)` (Eq. (3.13)). -/
def wcModeGainMatrixMinus {N : ℕ} (cuu cvu cuv cvv : Fin N → ℝ) (τ ε : ℝ) (p : Fin N) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  wcModeTransformedMatrix cuu cvu cuv cvv τ p +
    (ε⁻¹ : ℂ) • (wcModeWeightMatrix cuu cvu cuv cvv p *
      (wcScaleMatrix τ).map Complex.ofReal * (Matrix.single 1 1 1 : Matrix (Fin 2) (Fin 2) ℂ))

theorem wcModeGainMatrixMinus_def {N : ℕ} (cuu cvu cuv cvv : Fin N → ℝ) (τ ε : ℝ) (p : Fin N) :
    wcModeGainMatrixMinus cuu cvu cuv cvv τ ε p =
      wcModeTransformedMatrix cuu cvu cuv cvv τ p +
        (ε⁻¹ : ℂ) • (wcModeWeightMatrix cuu cvu cuv cvv p *
          (wcScaleMatrix τ).map Complex.ofReal *
          (Matrix.single 1 1 1 : Matrix (Fin 2) (Fin 2) ℂ)) := by rfl

/-- Mode variational matrix `A(p) + Λ(p) J D` for mode `p : Fin N` (Eq. (3.11)). -/
def wcModeVariationalMatrix {N : ℕ} (cuu cvu cuv cvv : Fin N → ℝ) (τ : ℝ)
    (D : Matrix (Fin 2) (Fin 2) ℝ) (p : Fin N) : Matrix (Fin 2) (Fin 2) ℂ :=
  wcModeTransformedMatrix cuu cvu cuv cvv τ p +
    wcModeWeightMatrix cuu cvu cuv cvv p *
      (wcScaleMatrix τ).map Complex.ofReal * D.map Complex.ofReal

theorem wcModeVariationalMatrix_def {N : ℕ} (cuu cvu cuv cvv : Fin N → ℝ) (τ : ℝ)
    (D : Matrix (Fin 2) (Fin 2) ℝ) (p : Fin N) :
    wcModeVariationalMatrix cuu cvu cuv cvv τ D p =
      wcModeTransformedMatrix cuu cvu cuv cvv τ p +
        wcModeWeightMatrix cuu cvu cuv cvv p *
          (wcScaleMatrix τ).map Complex.ofReal * D.map Complex.ofReal := by rfl

private noncomputable def netBlockDiag {N : ℕ} (B : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ :=
  (Matrix.blockDiagonal B).reindex (Equiv.prodComm (Fin 2) (Fin N))
    (Equiv.prodComm (Fin 2) (Fin N))

private lemma netBlockDiag_apply {N : ℕ} (B : Fin N → Matrix (Fin 2) (Fin 2) ℂ)
    (p q : Fin N × Fin 2) : netBlockDiag B p q = if p.1 = q.1 then B p.1 p.2 q.2 else 0 := by
  simp [netBlockDiag, Matrix.reindex_apply, Matrix.blockDiagonal_apply]

private lemma netBlockDiag_add {N : ℕ} (A B : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    netBlockDiag A + netBlockDiag B = netBlockDiag (fun p ↦ A p + B p) := by
  ext p q; simp only [Matrix.add_apply, netBlockDiag_apply]; split_ifs <;> simp

private lemma netBlockDiag_neg {N : ℕ} (A : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    -netBlockDiag A = netBlockDiag (fun p ↦ -A p) := by
  ext p q; simp only [Matrix.neg_apply, netBlockDiag_apply]; split_ifs <;> simp

private lemma netBlockDiag_mul {N : ℕ} (A B : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    netBlockDiag A * netBlockDiag B = netBlockDiag (fun p ↦ A p * B p) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, netBlockDiag_apply, ite_mul, mul_ite,
    zero_mul, mul_zero]
  split_ifs with hij
  · subst hij; simp [Finset.sum_ite_eq']
  · simp [hij]

private lemma netBlockDiag_one {N : ℕ} :
    netBlockDiag (fun _ : Fin N ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j <;> by_cases hab : a = b <;>
    simp [netBlockDiag_apply, Matrix.one_apply, hij, hab]

private lemma netBlockDiag_pow {N : ℕ} (B : Fin N → Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) :
    netBlockDiag B ^ k = netBlockDiag (fun p ↦ B p ^ k) := by
  induction k with
  | zero => exact netBlockDiag_one.symm
  | succ k ih => simp only [pow_succ, ih, netBlockDiag_mul]

private lemma netBlockDiag_inv {N : ℕ} {B : Fin N → Matrix (Fin 2) (Fin 2) ℂ}
    (hB : ∀ p : Fin N, IsUnit (B p)) : (netBlockDiag B)⁻¹ = netBlockDiag (fun p ↦ (B p)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [netBlockDiag_mul, ← netBlockDiag_one]; congr 1; funext p
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hB p))

private lemma dft_conj_mul {N : ℕ} [NeZero N] (X Y : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ) :
    ((Matrix.blockCirculantDFT N (Fin 2))⁻¹ * X * Matrix.blockCirculantDFT N (Fin 2)) *
      ((Matrix.blockCirculantDFT N (Fin 2))⁻¹ * Y * Matrix.blockCirculantDFT N (Fin 2)) =
    (Matrix.blockCirculantDFT N (Fin 2))⁻¹ * (X * Y) * Matrix.blockCirculantDFT N (Fin 2) := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_blockCirculantDFT N (Fin 2))
  calc ((Matrix.blockCirculantDFT N (Fin 2))⁻¹ * X * Matrix.blockCirculantDFT N (Fin 2)) *
        ((Matrix.blockCirculantDFT N (Fin 2))⁻¹ * Y * Matrix.blockCirculantDFT N (Fin 2))
      = (Matrix.blockCirculantDFT N (Fin 2))⁻¹ * X *
          (Matrix.blockCirculantDFT N (Fin 2) * (Matrix.blockCirculantDFT N (Fin 2))⁻¹) *
          Y * Matrix.blockCirculantDFT N (Fin 2) := by simp only [Matrix.mul_assoc]
    _ = (Matrix.blockCirculantDFT N (Fin 2))⁻¹ * (X * Y) *
          Matrix.blockCirculantDFT N (Fin 2) := by
        rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private lemma dft_conj_kron_one {N : ℕ} [NeZero N] (K : Matrix (Fin 2) (Fin 2) ℂ) :
    (Matrix.blockCirculantDFT N (Fin 2))⁻¹ * ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ K) *
        Matrix.blockCirculantDFT N (Fin 2) = netBlockDiag (fun _ ↦ K) := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_blockCirculantDFT N (Fin 2))
  have hcomm : ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ K) * Matrix.blockCirculantDFT N (Fin 2) =
      Matrix.blockCirculantDFT N (Fin 2) * ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ K) := by
    rw [Matrix.blockCirculantDFT_def, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  ext ⟨i, a⟩ ⟨j, b⟩; simp [netBlockDiag_apply, Matrix.one_apply]

private lemma matrix_map_ofReal_mul {m n k : Type*} [Fintype n] (A : Matrix m n ℝ)
    (B : Matrix n k ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private lemma matrix_map_ofReal_inv {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    (A⁻¹).map Complex.ofReal = (A.map Complex.ofReal)⁻¹ := by
  by_cases hu : IsUnit A.det
  · have hm : A.map Complex.ofReal * (A⁻¹).map Complex.ofReal = 1 := by
      rw [← matrix_map_ofReal_mul, Matrix.mul_nonsing_inv _ hu]
      ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
    exact (Matrix.inv_eq_right_inv hm).symm
  · have hu' : ¬ IsUnit (A.map Complex.ofReal).det := by
      have hdet : (A.map Complex.ofReal).det = (A.det : ℂ) :=
        ((Complex.ofRealHom : ℝ →+* ℂ).map_det A).symm
      simpa [hdet, isUnit_iff_ne_zero] using hu
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hu, Matrix.nonsing_inv_apply_not_isUnit _ hu']
    ext i j; simp

private lemma matrix_map_ofReal_pow {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (k : ℕ) :
    (A.map Complex.ofReal) ^ k = (A ^ k).map Complex.ofReal := by
  induction k with
  | zero => ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
  | succ k ih => rw [pow_succ, pow_succ, ih, ← matrix_map_ofReal_mul]

private lemma exp_map_ofReal {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    (NormedSpace.exp A).map Complex.ofReal = NormedSpace.exp (A.map Complex.ofReal) := by
  ext i j; simp only [Matrix.map_apply]
  have h1 : HasSum (fun k : ℕ ↦ (((k.factorial⁻¹ : ℚ) • (A ^ k) i j : ℝ) : ℂ))
      ((NormedSpace.exp A i j : ℝ) : ℂ) :=
    Complex.ofRealCLM.hasSum (Matrix.exp_series_hasSum_exp_apply A i j)
  have h2 := Matrix.exp_series_hasSum_exp_apply (A.map Complex.ofReal) i j
  have hterm : (fun k : ℕ ↦ (((k.factorial⁻¹ : ℚ) • (A ^ k) i j : ℝ) : ℂ)) =
      fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((A.map Complex.ofReal) ^ k) i j := by
    funext k; simp [matrix_map_ofReal_pow, Rat.smul_def]
  rw [hterm] at h1; exact h1.unique h2

private lemma exp_netBlockDiag {N : ℕ} (B : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    NormedSpace.exp (netBlockDiag B) = netBlockDiag (fun p ↦ NormedSpace.exp (B p)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  have h1 := Matrix.exp_series_hasSum_exp_apply (netBlockDiag B) (i, a) (j, b)
  by_cases hij : i = j
  · subst hij
    have h2 := Matrix.exp_series_hasSum_exp_apply (B i) a b
    have hterm : (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (netBlockDiag B ^ k) (i, a) (i, b)) =
        fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (B i ^ k) a b := by
      funext k; simp [netBlockDiag_pow, netBlockDiag_apply]
    rw [hterm] at h1; simpa [netBlockDiag_apply] using h1.unique h2
  · have hzero : (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • (netBlockDiag B ^ k) (i, a) (j, b)) =
        fun _ ↦ 0 := by funext k; simp [netBlockDiag_pow, netBlockDiag_apply, hij]
    rw [hzero] at h1; simpa [netBlockDiag_apply, hij] using h1.unique hasSum_zero

/-- **Block-DFT diagonalization of `𝒲_ℂ` (Eq. (3.8))**: conjugating the complexified circulant
network coupling matrix by `blockCirculantDFT N (Fin 2)` yields the block-diagonal matrix
with `p`-th block `Λ(p) = wcModeWeightMatrix cuu cvu cuv cvv p`. -/
theorem inv_blockCirculantDFT_mul_wcNetWeightMatrix_mul {N : ℕ} [NeZero N]
    (cuu cvu cuv cvv : Fin N → ℝ) :
    (Matrix.blockCirculantDFT N (Fin 2))⁻¹ *
        (wcNetWeightMatrix (Matrix.rowCirculant cuu) (Matrix.rowCirculant cvu)
          (Matrix.rowCirculant cuv) (Matrix.rowCirculant cvv)).map Complex.ofReal *
        Matrix.blockCirculantDFT N (Fin 2) =
      Matrix.of fun p q ↦
        if p.1 = q.1 then wcModeWeightMatrix cuu cvu cuv cvv p.1 p.2 q.2 else 0 := by
  rw [wcNetWeightMatrix_rowCirculant, Matrix.blockRowCirculant_map,
    Matrix.inv_blockCirculantDFT_mul_blockRowCirculant_mul_eq_of]
  ext p q; simp only [Matrix.of_apply]; split_ifs with hpq
  · rw [blockCirculantBlock_wcWeightMatrix_eq]
  · rfl

/-- **Block-DFT diagonalization of `𝒜_{var,ℂ}(D)` (Eqs. (3.10)–(3.11))**: conjugating the
complexified variational matrix `𝒜 + 𝒲 𝒥 (I_N ⊗ₖ D)` by `blockCirculantDFT N (Fin 2)` yields
the block-diagonal matrix with `p`-th block `wcModeVariationalMatrix cuu cvu cuv cvv τ D p`. -/
theorem inv_blockCirculantDFT_mul_wcNetVariationalMatrix_mul {N : ℕ} [NeZero N]
    {cuu cvu cuv cvv : Fin N → ℝ}
    (hΛ : ∀ p : Fin N, IsUnit (wcModeWeightMatrix cuu cvu cuv cvv p))
    (τ : ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ) :
    (Matrix.blockCirculantDFT N (Fin 2))⁻¹ *
        (wcNetVariationalMatrix (Matrix.rowCirculant cuu) (Matrix.rowCirculant cvu)
          (Matrix.rowCirculant cuv) (Matrix.rowCirculant cvv) τ D).map Complex.ofReal *
        Matrix.blockCirculantDFT N (Fin 2) =
      Matrix.of fun p q ↦
        if p.1 = q.1 then wcModeVariationalMatrix cuu cvu cuv cvv τ D p.1 p.2 q.2 else 0 := by
  let U := Matrix.blockCirculantDFT N (Fin 2)
  have huU := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_blockCirculantDFT N (Fin 2))
  let W0 := wcNetWeightMatrix (Matrix.rowCirculant cuu) (Matrix.rowCirculant cvu)
    (Matrix.rowCirculant cuv) (Matrix.rowCirculant cvv)
  let Wc := W0.map Complex.ofReal
  let Dblk := netBlockDiag (wcModeWeightMatrix cuu cvu cuv cvv)
  have hWdiag : U⁻¹ * Wc * U = Dblk := by
    ext p q; simpa [U, Wc, W0, Dblk, netBlockDiag_apply] using
      congrFun (congrFun (inv_blockCirculantDFT_mul_wcNetWeightMatrix_mul cuu cvu cuv cvv) p) q
  have hW_eq : Wc = U * Dblk * U⁻¹ := by
    calc Wc = (U * U⁻¹) * Wc * (U * U⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ huU, Matrix.one_mul, Matrix.mul_one]
      _ = U * (U⁻¹ * Wc * U) * U⁻¹ := by simp only [Matrix.mul_assoc]
      _ = U * Dblk * U⁻¹ := by rw [hWdiag]
  have hDinv : Dblk * netBlockDiag (fun p ↦ (wcModeWeightMatrix cuu cvu cuv cvv p)⁻¹) = 1 := by
    rw [netBlockDiag_mul, ← netBlockDiag_one]; congr 1; funext p
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hΛ p))
  have hWcinv :
      Wc⁻¹ = U * netBlockDiag (fun p ↦ (wcModeWeightMatrix cuu cvu cuv cvv p)⁻¹) * U⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc Wc * (U * netBlockDiag (fun p ↦ (wcModeWeightMatrix cuu cvu cuv cvv p)⁻¹) * U⁻¹)
          = U * Dblk * (U⁻¹ * U) *
              netBlockDiag (fun p ↦ (wcModeWeightMatrix cuu cvu cuv cvv p)⁻¹) * U⁻¹ := by
              rw [hW_eq]; simp only [Matrix.mul_assoc]
      _ = U * (Dblk * netBlockDiag (fun p ↦ (wcModeWeightMatrix cuu cvu cuv cvv p)⁻¹)) * U⁻¹ := by
              rw [Matrix.nonsing_inv_mul _ huU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDinv, Matrix.mul_one, Matrix.mul_nonsing_inv _ huU]
  have hWinv_diag :
      U⁻¹ * Wc⁻¹ * U = netBlockDiag (fun p ↦ (wcModeWeightMatrix cuu cvu cuv cvv p)⁻¹) := by
    calc U⁻¹ * Wc⁻¹ * U
          = (U⁻¹ * U) * netBlockDiag (fun p ↦ (wcModeWeightMatrix cuu cvu cuv cvv p)⁻¹) *
              (U⁻¹ * U) := by
              rw [hWcinv]; simp only [Matrix.mul_assoc]
      _ = netBlockDiag (fun p ↦ (wcModeWeightMatrix cuu cvu cuv cvv p)⁻¹) := by
              rw [Matrix.nonsing_inv_mul _ huU, Matrix.one_mul, Matrix.mul_one]
  have hJmap : (wcNetScaleMatrix N τ).map Complex.ofReal =
      (1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ (wcScaleMatrix τ).map Complex.ofReal := by
    ext ⟨i, a⟩ ⟨j, b⟩; by_cases hij : i = j <;> simp [wcNetScaleMatrix_apply, hij]
  have hDmap : ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ D).map Complex.ofReal =
      (1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ D.map Complex.ofReal := by
    ext ⟨i, a⟩ ⟨j, b⟩; by_cases hij : i = j <;> simp [hij]
  have hVmap : (wcNetVariationalMatrix (Matrix.rowCirculant cuu) (Matrix.rowCirculant cvu)
      (Matrix.rowCirculant cuv) (Matrix.rowCirculant cvv) τ D).map Complex.ofReal =
      -(Wc * ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ (wcScaleMatrix τ).map Complex.ofReal) * Wc⁻¹) +
      Wc * ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ (wcScaleMatrix τ).map Complex.ofReal) *
        ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ D.map Complex.ofReal) := by
    rw [wcNetVariationalMatrix_def, wcNetTransformedMatrix_def]
    change (-(W0 * wcNetScaleMatrix N τ * W0⁻¹) +
      W0 * wcNetScaleMatrix N τ * ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ D)).map Complex.ofReal = _
    have h1 : (W0 * wcNetScaleMatrix N τ * W0⁻¹).map Complex.ofReal =
        Wc * ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ (wcScaleMatrix τ).map Complex.ofReal) * Wc⁻¹ := by
      rw [matrix_map_ofReal_mul, matrix_map_ofReal_mul, matrix_map_ofReal_inv, hJmap]
    have h2 :
        (W0 * wcNetScaleMatrix N τ * ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ D)).map Complex.ofReal =
          Wc * ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ (wcScaleMatrix τ).map Complex.ofReal) *
            ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ D.map Complex.ofReal) := by
      rw [matrix_map_ofReal_mul, matrix_map_ofReal_mul, hJmap, hDmap]
    rw [Matrix.map_add Complex.ofReal (fun _ _ ↦ Complex.ofReal_add _ _),
      Matrix.map_neg Complex.ofReal (fun _ ↦ Complex.ofReal_neg _), h1, h2]
  rw [hVmap, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul,
    ← dft_conj_mul, ← dft_conj_mul, ← dft_conj_mul, ← dft_conj_mul,
    hWdiag, dft_conj_kron_one, dft_conj_kron_one, hWinv_diag]
  simp only [Dblk, netBlockDiag_mul, netBlockDiag_neg, netBlockDiag_add]
  ext p q; simp [netBlockDiag_apply, wcModeVariationalMatrix_def, wcModeTransformedMatrix_def]

/-- **Block-DFT diagonalization of `𝒜_ℂ` (Section 3, following Eq. (3.9))**. -/
theorem inv_blockCirculantDFT_mul_wcNetTransformedMatrix_mul {N : ℕ} [NeZero N]
    {cuu cvu cuv cvv : Fin N → ℝ}
    (hΛ : ∀ p : Fin N, IsUnit (wcModeWeightMatrix cuu cvu cuv cvv p)) (τ : ℝ) :
    (Matrix.blockCirculantDFT N (Fin 2))⁻¹ *
        (wcNetTransformedMatrix (Matrix.rowCirculant cuu) (Matrix.rowCirculant cvu)
          (Matrix.rowCirculant cuv) (Matrix.rowCirculant cvv) τ).map Complex.ofReal *
        Matrix.blockCirculantDFT N (Fin 2) =
      Matrix.of fun p q ↦
        if p.1 = q.1 then wcModeTransformedMatrix cuu cvu cuv cvv τ p.1 p.2 q.2 else 0 := by
  simpa [wcNetVariationalMatrix_def, wcModeVariationalMatrix_def] using
    inv_blockCirculantDFT_mul_wcNetVariationalMatrix_mul hΛ τ 0

/-- **Block-DFT diagonalization of `𝒜_{+,ℂ}` (Eq. (3.13))**. -/
theorem inv_blockCirculantDFT_mul_wcNetGainMatrixPlus_mul {N : ℕ} [NeZero N]
    {cuu cvu cuv cvv : Fin N → ℝ}
    (hΛ : ∀ p : Fin N, IsUnit (wcModeWeightMatrix cuu cvu cuv cvv p)) (τ ε : ℝ) :
    (Matrix.blockCirculantDFT N (Fin 2))⁻¹ *
        (wcNetGainMatrixPlus (Matrix.rowCirculant cuu) (Matrix.rowCirculant cvu)
          (Matrix.rowCirculant cuv) (Matrix.rowCirculant cvv) τ ε).map Complex.ofReal *
        Matrix.blockCirculantDFT N (Fin 2) =
      Matrix.of fun p q ↦
        if p.1 = q.1 then wcModeGainMatrixPlus cuu cvu cuv cvv τ ε p.1 p.2 q.2 else 0 := by
  refine (inv_blockCirculantDFT_mul_wcNetVariationalMatrix_mul hΛ τ
    (ε⁻¹ • Matrix.single 0 0 1)).trans ?_
  ext p q; simp only [Matrix.of_apply]; split_ifs with hpq
  · have hsm : ((ε⁻¹ • Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℝ)).map Complex.ofReal =
        (ε⁻¹ : ℂ) • (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.single]
    rw [wcModeVariationalMatrix_def, wcModeGainMatrixPlus_def, hsm, Matrix.mul_smul]
  · rfl

/-- **Block-DFT diagonalization of `𝒜_{-,ℂ}` (Eq. (3.13))**. -/
theorem inv_blockCirculantDFT_mul_wcNetGainMatrixMinus_mul {N : ℕ} [NeZero N]
    {cuu cvu cuv cvv : Fin N → ℝ}
    (hΛ : ∀ p : Fin N, IsUnit (wcModeWeightMatrix cuu cvu cuv cvv p)) (τ ε : ℝ) :
    (Matrix.blockCirculantDFT N (Fin 2))⁻¹ *
        (wcNetGainMatrixMinus (Matrix.rowCirculant cuu) (Matrix.rowCirculant cvu)
          (Matrix.rowCirculant cuv) (Matrix.rowCirculant cvv) τ ε).map Complex.ofReal *
        Matrix.blockCirculantDFT N (Fin 2) =
      Matrix.of fun p q ↦
        if p.1 = q.1 then wcModeGainMatrixMinus cuu cvu cuv cvv τ ε p.1 p.2 q.2 else 0 := by
  refine (inv_blockCirculantDFT_mul_wcNetVariationalMatrix_mul hΛ τ
    (ε⁻¹ • Matrix.single 1 1 1)).trans ?_
  ext p q; simp only [Matrix.of_apply]; split_ifs with hpq
  · have hsm : ((ε⁻¹ • Matrix.single 1 1 1 : Matrix (Fin 2) (Fin 2) ℝ)).map Complex.ofReal =
        (ε⁻¹ : ℂ) • (Matrix.single 1 1 1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.single]
    rw [wcModeVariationalMatrix_def, wcModeGainMatrixMinus_def, hsm, Matrix.mul_smul]
  · rfl

/-- **Block-DFT diagonalization of matrix exponentials** `exp(t 𝒜_{var,ℂ}(D))` (Eq. (3.11)). -/
theorem inv_blockCirculantDFT_mul_exp_wcNetVariationalMatrix_mul {N : ℕ} [NeZero N]
    {cuu cvu cuv cvv : Fin N → ℝ}
    (hΛ : ∀ p : Fin N, IsUnit (wcModeWeightMatrix cuu cvu cuv cvv p))
    (τ : ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    (Matrix.blockCirculantDFT N (Fin 2))⁻¹ *
        (NormedSpace.exp (t • wcNetVariationalMatrix (Matrix.rowCirculant cuu)
          (Matrix.rowCirculant cvu) (Matrix.rowCirculant cuv)
          (Matrix.rowCirculant cvv) τ D)).map Complex.ofReal *
        Matrix.blockCirculantDFT N (Fin 2) =
      Matrix.of fun p q ↦
        if p.1 = q.1 then
          (NormedSpace.exp ((t : ℂ) • wcModeVariationalMatrix cuu cvu cuv cvv τ D p.1)) p.2 q.2
        else 0 := by
  let U := Matrix.blockCirculantDFT N (Fin 2)
  let Uunit : (Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ)ˣ :=
    (Matrix.isUnit_blockCirculantDFT N (Fin 2)).unit
  have hU : (Uunit : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ) = U := IsUnit.unit_spec _
  have hUinv : ((Uunit⁻¹ : (Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ)ˣ) :
      Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ) = U⁻¹ := by
    have hm : U * ((Uunit⁻¹ : (Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ)ˣ) :
        Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ) = 1 := by
      have hm0 : ((Uunit * Uunit⁻¹ : (Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ)ˣ) :
          Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ) = 1 := by simp
      rwa [Units.val_mul, hU] at hm0
    exact (Matrix.inv_eq_right_inv hm).symm
  let V := wcNetVariationalMatrix (Matrix.rowCirculant cuu) (Matrix.rowCirculant cvu)
    (Matrix.rowCirculant cuv) (Matrix.rowCirculant cvv) τ D
  have hsmul : (t • V).map Complex.ofReal = (t : ℂ) • V.map Complex.ofReal := by ext p q; simp
  have hconj : U⁻¹ * ((t : ℂ) • V.map Complex.ofReal) * U =
      netBlockDiag (fun p ↦ (t : ℂ) • wcModeVariationalMatrix cuu cvu cuv cvv τ D p) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    have h1 := inv_blockCirculantDFT_mul_wcNetVariationalMatrix_mul hΛ τ D
    ext p q; have hpq := congrFun (congrFun h1 p) q
    simp only [U, V, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, netBlockDiag_apply] at hpq ⊢
    rw [hpq]; split_ifs <;> simp
  rw [exp_map_ofReal, hsmul]
  have hexp := Matrix.exp_units_conj' Uunit ((t : ℂ) • V.map Complex.ofReal)
  rw [hU, hUinv, hconj, exp_netBlockDiag] at hexp
  ext p q; simpa [U, V, netBlockDiag_apply] using congrFun (congrFun hexp.symm p) q

/-- **Variational mode decoupling (Eqs. (3.10)–(3.11))**: under `δZ(t) = (P ⊗ I_2)⁻¹ δY(t)`, the
linearized network ODE (Eq. (3.6)) decouples into `N` independent `2 × 2` mode variational
equations `d/dt ξ_p = (A(p) + Λ(p) J D(t)) ξ_p` for `p : Fin N`. -/
theorem isWCNetworkVariationalSol_iff_mode {N : ℕ} [NeZero N]
    {cuu cvu cuv cvv : Fin N → ℝ}
    (hΛ : ∀ p : Fin N, IsUnit (wcModeWeightMatrix cuu cvu cuv cvv p))
    (τ : ℝ) (D : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (δY : ℝ → Fin N × Fin 2 → ℝ) (t : ℝ) :
    IsWCNetworkVariationalSol (Matrix.rowCirculant cuu) (Matrix.rowCirculant cvu)
        (Matrix.rowCirculant cuv) (Matrix.rowCirculant cvv) τ D δY t ↔
      ∀ p : Fin N,
        HasDerivAt
          (fun s (a : Fin 2) ↦
            ((Matrix.blockCirculantDFT N (Fin 2))⁻¹ *ᵥ fun q ↦ (δY s q : ℂ)) (p, a))
          (wcModeVariationalMatrix cuu cvu cuv cvv τ (D t) p *ᵥ
            fun a : Fin 2 ↦
              ((Matrix.blockCirculantDFT N (Fin 2))⁻¹ *ᵥ fun q ↦ (δY t q : ℂ)) (p, a)) t := by
  let U := Matrix.blockCirculantDFT N (Fin 2)
  have huU := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_blockCirculantDFT N (Fin 2))
  let V := wcNetVariationalMatrix (Matrix.rowCirculant cuu) (Matrix.rowCirculant cvu)
    (Matrix.rowCirculant cuv) (Matrix.rowCirculant cvv) τ (D t)
  let δYc : ℝ → Fin N × Fin 2 → ℂ := fun s q ↦ (δY s q : ℂ)
  let δZ : ℝ → Fin N × Fin 2 → ℂ := fun s ↦ U⁻¹ *ᵥ δYc s
  have hY_iff_Yc : ∀ dY : Fin N × Fin 2 → ℝ,
      HasDerivAt δY dY t ↔ HasDerivAt δYc (fun q ↦ (dY q : ℂ)) t := fun dY ↦ by
    rw [hasDerivAt_pi, hasDerivAt_pi]
    exact ⟨fun h q ↦ Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (h q),
      fun h q ↦ Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (h q)⟩
  have hYc_iff_Z : ∀ dYc : Fin N × Fin 2 → ℂ,
      HasDerivAt δYc dYc t ↔ HasDerivAt δZ (U⁻¹ *ᵥ dYc) t := fun dYc ↦ by
    constructor
    · intro h; rw [hasDerivAt_pi] at h ⊢; intro p; simp only [δZ, Matrix.mulVec, dotProduct]
      exact HasDerivAt.fun_sum (u := Finset.univ) fun q _ ↦ (h q).const_mul (U⁻¹ p q)
    · intro h
      have hmul : HasDerivAt (fun s ↦ U *ᵥ δZ s) (U *ᵥ (U⁻¹ *ᵥ dYc)) t := by
        rw [hasDerivAt_pi] at h ⊢; intro p; simp only [Matrix.mulVec, dotProduct]
        exact HasDerivAt.fun_sum (u := Finset.univ) fun q _ ↦ (h q).const_mul (U p q)
      have h1 : (fun s ↦ U *ᵥ δZ s) = δYc := by
        funext s; simp only [δZ, Matrix.mulVec_mulVec]
        rw [Matrix.mul_nonsing_inv _ huU, Matrix.one_mulVec]
      have h2 : U *ᵥ (U⁻¹ *ᵥ dYc) = dYc := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ huU, Matrix.one_mulVec]
      rwa [h1, h2] at hmul
  have hrhs : U⁻¹ *ᵥ (V.map Complex.ofReal *ᵥ δYc t) =
      fun ⟨p, a⟩ ↦ (wcModeVariationalMatrix cuu cvu cuv cvv τ (D t) p *ᵥ
        fun b : Fin 2 ↦ δZ t (p, b)) a := by
    have hstep : U⁻¹ *ᵥ (V.map Complex.ofReal *ᵥ δYc t) =
        (U⁻¹ * V.map Complex.ofReal * U) *ᵥ δZ t := by
      simp only [δZ, Matrix.mulVec_mulVec]
      have hmat : U⁻¹ * V.map Complex.ofReal = U⁻¹ * V.map Complex.ofReal * U * U⁻¹ := by
        rw [Matrix.mul_assoc _ U, Matrix.mul_nonsing_inv _ huU, Matrix.mul_one]
      rw [← hmat]
    rw [hstep, inv_blockCirculantDFT_mul_wcNetVariationalMatrix_mul hΛ τ (D t)]
    ext ⟨p, a⟩; simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hmap_vec : (fun q ↦ ((V *ᵥ δY t) q : ℂ)) = V.map Complex.ofReal *ᵥ δYc t := by
    ext q; simp [δYc, Matrix.mulVec, dotProduct]
  rw [isWCNetworkVariationalSol_def, hY_iff_Yc, hmap_vec, hYc_iff_Z, hrhs, hasDerivAt_pi]
  simp_rw [hasDerivAt_pi]; exact ⟨fun h p a ↦ h (p, a), fun h ⟨p, a⟩ ↦ h p a⟩

/-- Regional mode drift matrix `A_k(p)` for `k : Fin 8` and Fourier mode `p : Fin N`. -/
def pwlModePieceMatrix {N : ℕ} (cuu cvu cuv cvv : Fin N → ℝ)
    (τ ε : ℝ) (p : Fin N) (k : Fin 8) : Matrix (Fin 2) (Fin 2) ℂ :=
  if k = 0 ∨ k = 4 then wcModeGainMatrixMinus cuu cvu cuv cvv τ ε p
  else if k = 2 ∨ k = 6 then wcModeGainMatrixPlus cuu cvu cuv cvv τ ε p
  else wcModeTransformedMatrix cuu cvu cuv cvv τ p

theorem pwlModePieceMatrix_def {N : ℕ} (cuu cvu cuv cvv : Fin N → ℝ)
    (τ ε : ℝ) (p : Fin N) (k : Fin 8) :
    pwlModePieceMatrix cuu cvu cuv cvv τ ε p k =
      if k = 0 ∨ k = 4 then wcModeGainMatrixMinus cuu cvu cuv cvv τ ε p
      else if k = 2 ∨ k = 6 then wcModeGainMatrixPlus cuu cvu cuv cvv τ ε p
      else wcModeTransformedMatrix cuu cvu cuv cvv τ p := by rfl

/-- Mode monodromy matrix `Γ(p)` over one period `Δ = ∑_{i=1}^8 Δ_i` (Eq. (3.12)). -/
def pwlModeMonodromy {N : ℕ} (cuu cvu cuv cvv : Fin N → ℝ)
    (τ ε : ℝ) (Δ : Fin 8 → ℝ) (p : Fin N) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp ((Δ 7 : ℂ) • pwlModePieceMatrix cuu cvu cuv cvv τ ε p 7) *
    NormedSpace.exp ((Δ 6 : ℂ) • pwlModePieceMatrix cuu cvu cuv cvv τ ε p 6) *
    NormedSpace.exp ((Δ 5 : ℂ) • pwlModePieceMatrix cuu cvu cuv cvv τ ε p 5) *
    NormedSpace.exp ((Δ 4 : ℂ) • pwlModePieceMatrix cuu cvu cuv cvv τ ε p 4) *
    NormedSpace.exp ((Δ 3 : ℂ) • pwlModePieceMatrix cuu cvu cuv cvv τ ε p 3) *
    NormedSpace.exp ((Δ 2 : ℂ) • pwlModePieceMatrix cuu cvu cuv cvv τ ε p 2) *
    NormedSpace.exp ((Δ 1 : ℂ) • pwlModePieceMatrix cuu cvu cuv cvv τ ε p 1) *
    NormedSpace.exp ((Δ 0 : ℂ) • pwlModePieceMatrix cuu cvu cuv cvv τ ε p 0)

theorem pwlModeMonodromy_def {N : ℕ} (cuu cvu cuv cvv : Fin N → ℝ)
    (τ ε : ℝ) (Δ : Fin 8 → ℝ) (p : Fin N) :
    pwlModeMonodromy cuu cvu cuv cvv τ ε Δ p =
      NormedSpace.exp ((Δ 7 : ℂ) • pwlModePieceMatrix cuu cvu cuv cvv τ ε p 7) *
        NormedSpace.exp ((Δ 6 : ℂ) • pwlModePieceMatrix cuu cvu cuv cvv τ ε p 6) *
        NormedSpace.exp ((Δ 5 : ℂ) • pwlModePieceMatrix cuu cvu cuv cvv τ ε p 5) *
        NormedSpace.exp ((Δ 4 : ℂ) • pwlModePieceMatrix cuu cvu cuv cvv τ ε p 4) *
        NormedSpace.exp ((Δ 3 : ℂ) • pwlModePieceMatrix cuu cvu cuv cvv τ ε p 3) *
        NormedSpace.exp ((Δ 2 : ℂ) • pwlModePieceMatrix cuu cvu cuv cvv τ ε p 2) *
        NormedSpace.exp ((Δ 1 : ℂ) • pwlModePieceMatrix cuu cvu cuv cvv τ ε p 1) *
        NormedSpace.exp ((Δ 0 : ℂ) • pwlModePieceMatrix cuu cvu cuv cvv τ ε p 0) := by rfl

/-- Regional network variational drift matrix `𝒜_k` on `Fin N × Fin 2` for `k : Fin 8`. -/
def pwlNetPieceMatrix {N : ℕ} (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ)
    (τ ε : ℝ) (k : Fin 8) : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ :=
  if k = 0 ∨ k = 4 then wcNetGainMatrixMinus Wuu Wvu Wuv Wvv τ ε
  else if k = 2 ∨ k = 6 then wcNetGainMatrixPlus Wuu Wvu Wuv Wvv τ ε
  else wcNetTransformedMatrix Wuu Wvu Wuv Wvv τ

theorem pwlNetPieceMatrix_def {N : ℕ} (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ)
    (τ ε : ℝ) (k : Fin 8) :
    pwlNetPieceMatrix Wuu Wvu Wuv Wvv τ ε k =
      if k = 0 ∨ k = 4 then wcNetGainMatrixMinus Wuu Wvu Wuv Wvv τ ε
      else if k = 2 ∨ k = 6 then wcNetGainMatrixPlus Wuu Wvu Wuv Wvv τ ε
      else wcNetTransformedMatrix Wuu Wvu Wuv Wvv τ := by rfl

/-- Full `2N × 2N` piecewise-linear network monodromy matrix along the synchronous orbit. -/
def pwlNetworkMonodromy {N : ℕ} (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ)
    (τ ε : ℝ) (Δ : Fin 8 → ℝ) : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ :=
  NormedSpace.exp (Δ 7 • pwlNetPieceMatrix Wuu Wvu Wuv Wvv τ ε 7) *
    NormedSpace.exp (Δ 6 • pwlNetPieceMatrix Wuu Wvu Wuv Wvv τ ε 6) *
    NormedSpace.exp (Δ 5 • pwlNetPieceMatrix Wuu Wvu Wuv Wvv τ ε 5) *
    NormedSpace.exp (Δ 4 • pwlNetPieceMatrix Wuu Wvu Wuv Wvv τ ε 4) *
    NormedSpace.exp (Δ 3 • pwlNetPieceMatrix Wuu Wvu Wuv Wvv τ ε 3) *
    NormedSpace.exp (Δ 2 • pwlNetPieceMatrix Wuu Wvu Wuv Wvv τ ε 2) *
    NormedSpace.exp (Δ 1 • pwlNetPieceMatrix Wuu Wvu Wuv Wvv τ ε 1) *
    NormedSpace.exp (Δ 0 • pwlNetPieceMatrix Wuu Wvu Wuv Wvv τ ε 0)

theorem pwlNetworkMonodromy_def {N : ℕ} (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ)
    (τ ε : ℝ) (Δ : Fin 8 → ℝ) :
    pwlNetworkMonodromy Wuu Wvu Wuv Wvv τ ε Δ =
      NormedSpace.exp (Δ 7 • pwlNetPieceMatrix Wuu Wvu Wuv Wvv τ ε 7) *
        NormedSpace.exp (Δ 6 • pwlNetPieceMatrix Wuu Wvu Wuv Wvv τ ε 6) *
        NormedSpace.exp (Δ 5 • pwlNetPieceMatrix Wuu Wvu Wuv Wvv τ ε 5) *
        NormedSpace.exp (Δ 4 • pwlNetPieceMatrix Wuu Wvu Wuv Wvv τ ε 4) *
        NormedSpace.exp (Δ 3 • pwlNetPieceMatrix Wuu Wvu Wuv Wvv τ ε 3) *
        NormedSpace.exp (Δ 2 • pwlNetPieceMatrix Wuu Wvu Wuv Wvv τ ε 2) *
        NormedSpace.exp (Δ 1 • pwlNetPieceMatrix Wuu Wvu Wuv Wvv τ ε 1) *
        NormedSpace.exp (Δ 0 • pwlNetPieceMatrix Wuu Wvu Wuv Wvv τ ε 0) := by rfl

/-- Zero-mode (`p = 0`) eigenvalue identity: `ν^{αβ}(0) = w^{αβ}` under row-sum `w^{αβ}`. -/
@[simp]
theorem circulantEigenval_ofReal_zero {N : ℕ} [NeZero N] (c : Fin N → ℝ) :
    Matrix.circulantEigenval (Complex.ofReal ∘ c) 0 = ((∑ μ : Fin N, c μ : ℝ) : ℂ) := by
  simp [Matrix.circulantEigenval_def]

/-- Zero-mode (`p = 0`) coupling matrix identity: `Λ(0) = W` (complexified). -/
theorem wcModeWeightMatrix_zero {N : ℕ} [NeZero N] {cuu cvu cuv cvv : Fin N → ℝ}
    {wuu wvu wuv wvv : ℝ} (huu : ∑ μ : Fin N, cuu μ = wuu) (hvu : ∑ μ : Fin N, cvu μ = wvu)
    (huv : ∑ μ : Fin N, cuv μ = wuv) (hvv : ∑ μ : Fin N, cvv μ = wvv) :
    wcModeWeightMatrix cuu cvu cuv cvv 0 = (wcWeightMatrix wuu wvu wuv wvv).map Complex.ofReal := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [wcWeightMatrix_def, huu, hvu, huv, hvv]

/-- Zero-mode (`p = 0`) drift matrix identity: `A(0) = A` (complexified). -/
theorem wcModeTransformedMatrix_zero {N : ℕ} [NeZero N] {cuu cvu cuv cvv : Fin N → ℝ}
    {wuu wvu wuv wvv : ℝ} (huu : ∑ μ : Fin N, cuu μ = wuu) (hvu : ∑ μ : Fin N, cvu μ = wvu)
    (huv : ∑ μ : Fin N, cuv μ = wuv) (hvv : ∑ μ : Fin N, cvv μ = wvv) (τ : ℝ) :
    wcModeTransformedMatrix cuu cvu cuv cvv τ 0 =
      (wcTransformedMatrix wuu wvu wuv wvv τ).map Complex.ofReal := by
  rw [wcModeTransformedMatrix_def, wcTransformedMatrix_def,
    wcModeWeightMatrix_zero huu hvu huv hvv, ← matrix_map_ofReal_inv,
    ← matrix_map_ofReal_mul, ← matrix_map_ofReal_mul]
  ext a b; simp

/-- Zero-mode (`p = 0`) monodromy identity: `Γ(0) = Γ` (complexified). -/
theorem pwlModeMonodromy_zero {N : ℕ} [NeZero N] {cuu cvu cuv cvv : Fin N → ℝ}
    {wuu wvu wuv wvv : ℝ} (huu : ∑ μ : Fin N, cuu μ = wuu) (hvu : ∑ μ : Fin N, cvu μ = wvu)
    (huv : ∑ μ : Fin N, cuv μ = wuv) (hvv : ∑ μ : Fin N, cvv μ = wvv)
    (τ ε : ℝ) (Δ : Fin 8 → ℝ) :
    pwlModeMonodromy cuu cvu cuv cvv τ ε Δ 0 =
      (pwlMonodromy wuu wvu wuv wvv τ ε Δ).map Complex.ofReal := by
  have hW0 := wcModeWeightMatrix_zero huu hvu huv hvv
  have hA0 := wcModeTransformedMatrix_zero huu hvu huv hvv τ
  have hplus : wcModeGainMatrixPlus cuu cvu cuv cvv τ ε 0 =
      (wcGainMatrixPlus wuu wvu wuv wvv τ ε).map Complex.ofReal := by
    rw [wcModeGainMatrixPlus_def, wcGainMatrixPlus_def, hW0, hA0]
    ext a b; simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]; split_ifs <;> simp
  have hminus : wcModeGainMatrixMinus cuu cvu cuv cvv τ ε 0 =
      (wcGainMatrixMinus wuu wvu wuv wvv τ ε).map Complex.ofReal := by
    rw [wcModeGainMatrixMinus_def, wcGainMatrixMinus_def, hW0, hA0]
    ext a b; simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]; split_ifs <;> simp
  have hpiece : ∀ k : Fin 8, pwlModePieceMatrix cuu cvu cuv cvv τ ε 0 k =
      (pwlPieceMatrix wuu wvu wuv wvv τ ε k).map Complex.ofReal := by
    intro k; fin_cases k <;> simp [pwlModePieceMatrix_def, pwlPieceMatrix_def, hplus, hminus, hA0]
  rw [pwlModeMonodromy_def, pwlMonodromy_def]; simp_rw [hpiece]
  have hexp_piece : ∀ k : Fin 8,
      NormedSpace.exp ((Δ k : ℂ) • (pwlPieceMatrix wuu wvu wuv wvv τ ε k).map Complex.ofReal) =
        (NormedSpace.exp (Δ k • pwlPieceMatrix wuu wvu wuv wvv τ ε k)).map Complex.ofReal := by
    intro k; rw [exp_map_ofReal]; congr 1; ext a b; simp
  simp_rw [hexp_piece, ← matrix_map_ofReal_mul]

private lemma dft_conj_exp_netPiece {N : ℕ} [NeZero N] {cuu cvu cuv cvv : Fin N → ℝ}
    (hΛ : ∀ p : Fin N, IsUnit (wcModeWeightMatrix cuu cvu cuv cvv p))
    (τ ε : ℝ) (Δ : Fin 8 → ℝ) (k : Fin 8) :
    (Matrix.blockCirculantDFT N (Fin 2))⁻¹ *
        (NormedSpace.exp (Δ k • pwlNetPieceMatrix (Matrix.rowCirculant cuu)
          (Matrix.rowCirculant cvu) (Matrix.rowCirculant cuv)
          (Matrix.rowCirculant cvv) τ ε k)).map Complex.ofReal *
        Matrix.blockCirculantDFT N (Fin 2) =
      netBlockDiag (fun p ↦
        NormedSpace.exp ((Δ k : ℂ) • pwlModePieceMatrix cuu cvu cuv cvv τ ε p k)) := by
  let Dk : Matrix (Fin 2) (Fin 2) ℝ :=
    if k = 0 ∨ k = 4 then ε⁻¹ • Matrix.single 1 1 1
    else if k = 2 ∨ k = 6 then ε⁻¹ • Matrix.single 0 0 1 else 0
  have hnet : pwlNetPieceMatrix (Matrix.rowCirculant cuu) (Matrix.rowCirculant cvu)
      (Matrix.rowCirculant cuv) (Matrix.rowCirculant cvv) τ ε k =
      wcNetVariationalMatrix (Matrix.rowCirculant cuu) (Matrix.rowCirculant cvu)
        (Matrix.rowCirculant cuv) (Matrix.rowCirculant cvv) τ Dk := by
    fin_cases k <;> simp [pwlNetPieceMatrix_def, Dk, wcNetGainMatrixMinus_def,
      wcNetGainMatrixPlus_def, wcNetVariationalMatrix_def]
  have hmode : ∀ p : Fin N, pwlModePieceMatrix cuu cvu cuv cvv τ ε p k =
      wcModeVariationalMatrix cuu cvu cuv cvv τ Dk p := fun p ↦ by
    fin_cases k <;>
      (ext a b; fin_cases a <;> fin_cases b <;>
        simp [Dk, pwlModePieceMatrix_def, wcModeVariationalMatrix_def,
          wcModeGainMatrixMinus_def, wcModeGainMatrixPlus_def, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.single_apply, mul_comm])
  have h0 := inv_blockCirculantDFT_mul_exp_wcNetVariationalMatrix_mul hΛ τ Dk (Δ k)
  rw [hnet, h0]; ext p q; simp only [Matrix.of_apply, netBlockDiag_apply, hmode]

/-- **Characteristic polynomial factorization of the circulant network monodromy matrix**:
`(pwlNetworkMonodromy ...).charpoly` (mapped to `ℂ[X]`) factors as `∏ p : Fin N, (Γ(p)).charpoly`.
-/
theorem charpoly_pwlNetworkMonodromy_map {N : ℕ} [NeZero N] {cuu cvu cuv cvv : Fin N → ℝ}
    (hΛ : ∀ p : Fin N, IsUnit (wcModeWeightMatrix cuu cvu cuv cvv p))
    (τ ε : ℝ) (Δ : Fin 8 → ℝ) :
    (pwlNetworkMonodromy (Matrix.rowCirculant cuu) (Matrix.rowCirculant cvu)
        (Matrix.rowCirculant cuv) (Matrix.rowCirculant cvv) τ ε Δ).charpoly.map
      (Complex.ofRealHom : ℝ →+* ℂ) =
      ∏ p : Fin N, (pwlModeMonodromy cuu cvu cuv cvv τ ε Δ p).charpoly := by
  let U := Matrix.blockCirculantDFT N (Fin 2)
  have huU' := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_blockCirculantDFT N (Fin 2))
  let M := (pwlNetworkMonodromy (Matrix.rowCirculant cuu) (Matrix.rowCirculant cvu)
    (Matrix.rowCirculant cuv) (Matrix.rowCirculant cvv) τ ε Δ).map Complex.ofReal
  have hconj_mon : U⁻¹ * M * U = netBlockDiag (pwlModeMonodromy cuu cvu cuv cvv τ ε Δ) := by
    dsimp only [M]; rw [pwlNetworkMonodromy_def]; simp only [matrix_map_ofReal_mul]
    rw [← dft_conj_mul, ← dft_conj_mul, ← dft_conj_mul, ← dft_conj_mul,
      ← dft_conj_mul, ← dft_conj_mul, ← dft_conj_mul,
      dft_conj_exp_netPiece hΛ τ ε Δ 7, dft_conj_exp_netPiece hΛ τ ε Δ 6,
      dft_conj_exp_netPiece hΛ τ ε Δ 5, dft_conj_exp_netPiece hΛ τ ε Δ 4,
      dft_conj_exp_netPiece hΛ τ ε Δ 3, dft_conj_exp_netPiece hΛ τ ε Δ 2,
      dft_conj_exp_netPiece hΛ τ ε Δ 1, dft_conj_exp_netPiece hΛ τ ε Δ 0]
    simp only [netBlockDiag_mul]; rfl
  have hintertwine : M * U = U * netBlockDiag (pwlModeMonodromy cuu cvu cuv cvv τ ε Δ) := by
    calc M * U = (U * U⁻¹) * (M * U) := by rw [Matrix.mul_nonsing_inv _ huU', Matrix.one_mul]
      _ = U * (U⁻¹ * M * U) := by simp only [Matrix.mul_assoc]
      _ = U * netBlockDiag (pwlModeMonodromy cuu cvu cuv cvv τ ε Δ) := by rw [hconj_mon]
  have hcm : (Matrix.blockDiagonal (pwlModeMonodromy cuu cvu cuv cvv τ ε Δ)).charmatrix =
      Matrix.blockDiagonal fun p ↦ (pwlModeMonodromy cuu cvu cuv cvv τ ε Δ p).charmatrix := by
    ext ⟨a, i⟩ ⟨c, j⟩
    by_cases hi : i = j <;> by_cases ha : a = c <;>
      simp [Matrix.charmatrix, Matrix.blockDiagonal_apply, hi, ha]
  rw [← Matrix.charpoly_map]; change M.charpoly = _
  rw [Matrix.charpoly_eq_of_mul_eq_mul huU'.ne_zero hintertwine]
  dsimp only [netBlockDiag]
  rw [Matrix.charpoly_reindex, Matrix.charpoly, hcm, Matrix.det_blockDiagonal]; rfl

/-- Determinant of the `p`-th mode monodromy matrix:
`det Γ(p) = exp(∑_{i=1}^8 Δ_i Tr A_i(p))` (Eq. (3.12)). -/
theorem det_pwlModeMonodromy {N : ℕ} (cuu cvu cuv cvv : Fin N → ℝ)
    (τ ε : ℝ) (Δ : Fin 8 → ℝ) (p : Fin N) :
    (pwlModeMonodromy cuu cvu cuv cvv τ ε Δ p).det =
      Complex.exp
        (∑ i : Fin 8, (Δ i : ℂ) * (pwlModePieceMatrix cuu cvu cuv cvv τ ε p i).trace) := by
  rw [pwlModeMonodromy_def]
  simp only [Matrix.det_mul, Matrix.det_exp, Matrix.trace_smul, smul_eq_mul,
    ← Complex.exp_eq_exp_ℂ, ← Complex.exp_add, Fin.sum_univ_eight]
  congr 1; ring

/-- Tangent instability criterion (Section 3, following Eq. (3.13)):
`det(Γ - I_2) = 0 ↔ Γ.charpoly.IsRoot 1`. -/
theorem det_sub_one_eq_zero_iff_isRoot_one (Γ : Matrix (Fin 2) (Fin 2) ℂ) :
    (Γ - 1).det = 0 ↔ Γ.charpoly.IsRoot 1 := by
  rw [Polynomial.IsRoot.def, Matrix.charpoly_fin_two]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C, one_pow, mul_one]
  have hdet : (Γ - 1).det = 1 - Γ.trace + Γ.det := by
    simp [Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two]; ring
  rw [hdet]

/-- Period-doubling instability criterion (Section 3, following Eq. (3.13)):
`det(Γ + I_2) = 0 ↔ Γ.charpoly.IsRoot (-1)`. -/
theorem det_add_one_eq_zero_iff_isRoot_neg_one (Γ : Matrix (Fin 2) (Fin 2) ℂ) :
    (Γ + 1).det = 0 ↔ Γ.charpoly.IsRoot (-1) := by
  rw [Polynomial.IsRoot.def, Matrix.charpoly_fin_two]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C]
  have hdet : (Γ + 1).det = 1 + Γ.trace + Γ.det := by
    simp [Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two]; ring
  rw [hdet]; constructor <;> intro h <;> linear_combination h

/-- Neimark-Sacker bifurcation criterion (Section 3, following Eq. (3.13)):
`det Γ(p) = 1` iff the trace sum lies in `2 π i ℤ`. -/
theorem det_pwlModeMonodromy_eq_one_iff {N : ℕ} (cuu cvu cuv cvv : Fin N → ℝ)
    (τ ε : ℝ) (Δ : Fin 8 → ℝ) (p : Fin N) :
    (pwlModeMonodromy cuu cvu cuv cvv τ ε Δ p).det = 1 ↔
      ∃ k : ℤ, ∑ i : Fin 8, (Δ i : ℂ) * (pwlModePieceMatrix cuu cvu cuv cvv τ ε p i).trace =
        k * (2 * Real.pi * Complex.I) := by
  rw [det_pwlModeMonodromy, Complex.exp_eq_one_iff]

end CirculantModeReduction

/-! ### 4. Exponential Ring Network Example (Section 3.1, Eq. (3.14)) and Witnesses -/

section RingNetwork

/-- Geodesic ring distance `dist(i, j) = min(|i - j|, N - |i - j|)` on `Fin N` (Section 3.1). -/
def ringDist (N : ℕ) (i j : Fin N) : ℕ :=
  min (Int.natAbs ((i : ℤ) - j)) (N - Int.natAbs ((i : ℤ) - j))

theorem ringDist_def (N : ℕ) (i j : Fin N) :
    ringDist N i j = min (Int.natAbs ((i : ℤ) - j)) (N - Int.natAbs ((i : ℤ) - j)) := by rfl

theorem ringDist_comm (N : ℕ) (i j : Fin N) : ringDist N i j = ringDist N j i := by
  simp only [ringDist_def]; congr 1 <;> omega

theorem ringDist_zero_sub (N : ℕ) [NeZero N] (i j : Fin N) :
    ringDist N 0 (j - i) = ringDist N i j := by
  have hi : (i : ℕ) < N := i.isLt
  have hj : (j : ℕ) < N := j.isLt
  have hsub : ((j - i : Fin N) : ℕ) = (N - (i : ℕ) + (j : ℕ)) % N := Fin.val_sub j i
  simp only [ringDist_def, hsub]
  by_cases hij : (i : ℕ) ≤ (j : ℕ)
  · have hmod : (N - (i : ℕ) + (j : ℕ)) % N = (j : ℕ) - (i : ℕ) := by
      have heq : N - (i : ℕ) + (j : ℕ) = N + ((j : ℕ) - (i : ℕ)) := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have habs : Int.natAbs ((i : ℤ) - j) = (j : ℕ) - (i : ℕ) := by omega
    rw [hmod, habs]; simp
  · have hmod : (N - (i : ℕ) + (j : ℕ)) % N = N - ((i : ℕ) - (j : ℕ)) := by
      have heq : N - (i : ℕ) + (j : ℕ) = N - ((i : ℕ) - (j : ℕ)) := by omega
      rw [heq, Nat.mod_eq_of_lt (by omega)]
    have habs : Int.natAbs ((i : ℤ) - j) = (i : ℕ) - (j : ℕ) := by omega
    rw [hmod, habs]; simp; omega

/-- Normalized exponential kernel weights `w * exp(-dist(0, k)/σ) / ∑_j exp(-dist(0, j)/σ)`
on `Fin N` (Eq. (3.14)). -/
def ringKernelWeights (N : ℕ) [NeZero N] (w σ : ℝ) : Fin N → ℝ :=
  fun k ↦ w * (Real.exp (-(ringDist N 0 k : ℝ) / σ) /
    ∑ j : Fin N, Real.exp (-(ringDist N 0 j : ℝ) / σ))

theorem ringKernelWeights_def (N : ℕ) [NeZero N] (w σ : ℝ) :
    ringKernelWeights N w σ = fun k ↦ w * (Real.exp (-(ringDist N 0 k : ℝ) / σ) /
      ∑ j : Fin N, Real.exp (-(ringDist N 0 j : ℝ) / σ)) := by rfl

/-- Exponentially decaying ring connectivity matrix `W^{αβ}` (Eq. (3.14)). -/
def ringCirculantMatrix (N : ℕ) [NeZero N] (w σ : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.rowCirculant (ringKernelWeights N w σ)

theorem ringCirculantMatrix_def (N : ℕ) [NeZero N] (w σ : ℝ) :
    ringCirculantMatrix N w σ = Matrix.rowCirculant (ringKernelWeights N w σ) := by rfl

/-- Entrywise Eq. (3.14): `W_{ij} = w * exp(-dist(i, j)/σ) / ∑_k exp(-dist(0, k)/σ)`. -/
theorem ringCirculantMatrix_apply_eq (N : ℕ) [NeZero N] (w σ : ℝ) (i j : Fin N) :
    ringCirculantMatrix N w σ i j = w * (Real.exp (-(ringDist N i j : ℝ) / σ) /
      ∑ k : Fin N, Real.exp (-(ringDist N 0 k : ℝ) / σ)) := by
  rw [ringCirculantMatrix_def, Matrix.rowCirculant_apply, ringKernelWeights_def]
  dsimp only; rw [ringDist_zero_sub]

/-- Row-sum conservation `∑_j W_{ij} = w` for the exponential ring connectivity matrix (`0 < N`).
-/
theorem sum_ringCirculantMatrix_row {N : ℕ} (hN : 0 < N) (w σ : ℝ) (i : Fin N) :
    have : NeZero N := ⟨hN.ne'⟩
    ∑ j : Fin N, ringCirculantMatrix N w σ i j = w := by
  have : NeZero N := ⟨hN.ne'⟩
  have hden : 0 < ∑ k : Fin N, Real.exp (-(ringDist N 0 k : ℝ) / σ) :=
    Finset.sum_pos (fun k _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hshift : ∑ j : Fin N, ringKernelWeights N w σ (j - i) =
      ∑ k : Fin N, ringKernelWeights N w σ k :=
    Fintype.sum_equiv (Equiv.subRight i) _ _ fun _ ↦ rfl
  simp only [ringCirculantMatrix_def, Matrix.rowCirculant_apply]; rw [hshift]
  simp only [ringKernelWeights_def, ← Finset.mul_sum, ← Finset.sum_div]
  rw [div_self hden.ne', mul_one]

/-- Four-population exponential ring network satisfies `HasWCNetworkRowSums` whenever `0 < N`. -/
theorem hasWCNetworkRowSums_ringCirculant {N : ℕ} (hN : 0 < N)
    (wuu wvu wuv wvv σuu σvu σuv σvv : ℝ) :
    have : NeZero N := ⟨hN.ne'⟩
    HasWCNetworkRowSums (ringCirculantMatrix N wuu σuu) (ringCirculantMatrix N wvu σvu)
      (ringCirculantMatrix N wuv σuv) (ringCirculantMatrix N wvv σvv) wuu wvu wuv wvv :=
  ⟨sum_ringCirculantMatrix_row hN wuu σuu, sum_ringCirculantMatrix_row hN wvu σvu,
   sum_ringCirculantMatrix_row hN wuv σuv, sum_ringCirculantMatrix_row hN wvv σvv⟩

/-- Non-vacuity witness for the Section 3.1 exponential ring network on `N = 3` and the
benchmark `N = 31` network of Figures 3 and 4 (`w^{uu}=1, w^{vu}=2, w^{uv}=1, w^{vv}=0.25`). -/
theorem ringNetwork_fin3_and_fin31_witness (σ : ℝ) :
    ringDist 3 0 0 = 0 ∧ ringDist 3 0 1 = 1 ∧ ringDist 3 0 2 = 1 ∧
      ringDist 31 0 16 = 15 ∧ ringDist 31 0 30 = 1 ∧
      HasWCNetworkRowSums (ringCirculantMatrix 3 1 σ) (ringCirculantMatrix 3 2 σ)
        (ringCirculantMatrix 3 1 σ) (ringCirculantMatrix 3 (1 / 4) σ) 1 2 1 (1 / 4) ∧
      HasWCNetworkRowSums (ringCirculantMatrix 31 1 (3 / 20))
        (ringCirculantMatrix 31 2 (3 / 20)) (ringCirculantMatrix 31 1 (3 / 20))
        (ringCirculantMatrix 31 (1 / 4) (3 / 20)) 1 2 1 (1 / 4) ∧
      wcModeWeightMatrix (ringKernelWeights 3 1 σ) (ringKernelWeights 3 2 σ)
        (ringKernelWeights 3 1 σ) (ringKernelWeights 3 (1 / 4) σ) 0 =
        (wcWeightMatrix 1 2 1 (1 / 4)).map Complex.ofReal := by
  refine ⟨rfl, rfl, rfl, rfl, rfl,
    hasWCNetworkRowSums_ringCirculant (by decide) 1 2 1 (1 / 4) σ σ σ σ,
    hasWCNetworkRowSums_ringCirculant (by decide) 1 2 1 (1 / 4)
      (3 / 20) (3 / 20) (3 / 20) (3 / 20), ?_⟩
  have hsum : ∀ (w : ℝ), ∑ μ : Fin 3, ringKernelWeights 3 w σ μ = w := fun w ↦ by
    simpa [ringCirculantMatrix_def] using sum_ringCirculantMatrix_row (N := 3) (by decide) w σ 0
  exact wcModeWeightMatrix_zero (hsum 1) (hsum 2) (hsum 1) (hsum (1 / 4))

end RingNetwork

end Papers.arxiv_1801_08366
