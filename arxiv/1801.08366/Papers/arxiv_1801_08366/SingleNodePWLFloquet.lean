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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_1801_08366.SingleNodePWL

import PaperLib.Analysis.ODE.SemisimpleFlow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo

/-!
# Single-Node Piecewise Linear Wilson-Cowan Model: Monodromy and Floquet Stability

Single-node piecewise linear monodromy matrix `Γ`, Floquet multiplier `1` from time-translation
invariance, Floquet exponent `σ` (Eqs. (2.7)–(2.9)), linear orbital stability criterion
`σ < 0 ↔ det Γ < 1`, and benchmark parameter witness for Figures 1–2, proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_1801_08366.pwlMonodromy`, `Papers.arxiv_1801_08366.pwlMonodromy_eq_explicit`:
  eight-piece monodromy matrix `Γ`.
* `Papers.arxiv_1801_08366.pwlMonodromy_mulVec_velocity_eq`,
  `Papers.arxiv_1801_08366.charpoly_eq_of_mulVec_eq_self`: Floquet multiplier `1` along
  periodic trajectories and characteristic polynomial factorization `(X - 1)(X - det Γ)`.
* `Papers.arxiv_1801_08366.det_pwlMonodromy`, `Papers.arxiv_1801_08366.pwlFloquetExponent`,
  `Papers.arxiv_1801_08366.pwlFloquetExponent_eq_sum_trace`,
  `Papers.arxiv_1801_08366.pwlFloquetExponent_eq_explicit`,
  `Papers.arxiv_1801_08366.pwlFloquetExponent_lt_zero_iff`: determinant, Floquet exponent `σ`
  (Eqs. (2.7)–(2.9)), and linear stability criterion.
* `Papers.arxiv_1801_08366.fig1PWLMonodromy_witness`: explicit evaluation on the benchmark
  parameter set of Figures 1 and 2.

## Source correspondence

* `EJAM_2018_preprint.tex` (`arXiv:1801.08366v1`, Section 2):
  - Eqs. (2.7)–(2.9): `pwlMonodromy`, `det_pwlMonodromy`, `pwlFloquetExponent`,
    `pwlFloquetExponent_eq_sum_trace`, `pwlFloquetExponent_eq_explicit`,
    `pwlFloquetExponent_lt_zero_iff`.
  - Fig. 1 & Fig. 2 benchmark parameters: `fig1PWLMonodromy_witness`.

## Formalization Notes

None in Section 2.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Matrix Polynomial

namespace Papers.arxiv_1801_08366

/-! ### 1. Single-Node PWL Monodromy, Multiplier `1`, and Floquet Exponent `σ` -/

section FloquetTheory

/-- Single-node piecewise linear monodromy matrix
`Γ = exp(Δ₈ A) exp(Δ₇ A_+(ε)) exp(Δ₆ A) exp(Δ₅ A_-(ε)) exp(Δ₄ A) exp(Δ₃ A_+(ε))`
`    * exp(Δ₂ A) exp(Δ₁ A_-(ε))`. -/
def pwlMonodromy (wuu wvu wuv wvv τ ε : ℝ) (Δ : Fin 8 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  NormedSpace.exp (Δ 7 • pwlPieceMatrix wuu wvu wuv wvv τ ε 7) *
    NormedSpace.exp (Δ 6 • pwlPieceMatrix wuu wvu wuv wvv τ ε 6) *
    NormedSpace.exp (Δ 5 • pwlPieceMatrix wuu wvu wuv wvv τ ε 5) *
    NormedSpace.exp (Δ 4 • pwlPieceMatrix wuu wvu wuv wvv τ ε 4) *
    NormedSpace.exp (Δ 3 • pwlPieceMatrix wuu wvu wuv wvv τ ε 3) *
    NormedSpace.exp (Δ 2 • pwlPieceMatrix wuu wvu wuv wvv τ ε 2) *
    NormedSpace.exp (Δ 1 • pwlPieceMatrix wuu wvu wuv wvv τ ε 1) *
    NormedSpace.exp (Δ 0 • pwlPieceMatrix wuu wvu wuv wvv τ ε 0)

theorem pwlMonodromy_def (wuu wvu wuv wvv τ ε : ℝ) (Δ : Fin 8 → ℝ) :
    pwlMonodromy wuu wvu wuv wvv τ ε Δ =
      NormedSpace.exp (Δ 7 • pwlPieceMatrix wuu wvu wuv wvv τ ε 7) *
        NormedSpace.exp (Δ 6 • pwlPieceMatrix wuu wvu wuv wvv τ ε 6) *
        NormedSpace.exp (Δ 5 • pwlPieceMatrix wuu wvu wuv wvv τ ε 5) *
        NormedSpace.exp (Δ 4 • pwlPieceMatrix wuu wvu wuv wvv τ ε 4) *
        NormedSpace.exp (Δ 3 • pwlPieceMatrix wuu wvu wuv wvv τ ε 3) *
        NormedSpace.exp (Δ 2 • pwlPieceMatrix wuu wvu wuv wvv τ ε 2) *
        NormedSpace.exp (Δ 1 • pwlPieceMatrix wuu wvu wuv wvv τ ε 1) *
        NormedSpace.exp (Δ 0 • pwlPieceMatrix wuu wvu wuv wvv τ ε 0) := by rfl

/-- Explicit expansion of `pwlMonodromy` in terms of `A`, `A_+(ε)`, and `A_-(ε)`. -/
theorem pwlMonodromy_eq_explicit (wuu wvu wuv wvv τ ε : ℝ) (Δ : Fin 8 → ℝ) :
    pwlMonodromy wuu wvu wuv wvv τ ε Δ =
      NormedSpace.exp (Δ 7 • wcTransformedMatrix wuu wvu wuv wvv τ) *
        NormedSpace.exp (Δ 6 • wcGainMatrixPlus wuu wvu wuv wvv τ ε) *
        NormedSpace.exp (Δ 5 • wcTransformedMatrix wuu wvu wuv wvv τ) *
        NormedSpace.exp (Δ 4 • wcGainMatrixMinus wuu wvu wuv wvv τ ε) *
        NormedSpace.exp (Δ 3 • wcTransformedMatrix wuu wvu wuv wvv τ) *
        NormedSpace.exp (Δ 2 • wcGainMatrixPlus wuu wvu wuv wvv τ ε) *
        NormedSpace.exp (Δ 1 • wcTransformedMatrix wuu wvu wuv wvv τ) *
        NormedSpace.exp (Δ 0 • wcGainMatrixMinus wuu wvu wuv wvv τ ε) := by
  rw [pwlMonodromy_def]
  simp only [pwlPieceMatrix_zero, pwlPieceMatrix_one, pwlPieceMatrix_two,
    pwlPieceMatrix_three, pwlPieceMatrix_four, pwlPieceMatrix_five,
    pwlPieceMatrix_six, pwlPieceMatrix_seven]

private lemma continuous_exp_smul_mulVec_local {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • M) *ᵥ v :=
  Differentiable.continuous fun t ↦ ⟨_, Matrix.hasDerivAt_exp_smul_mulVec M v t⟩

private lemma eq_of_hasDerivAt_Ioo_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f 0 x) :
    f b = f a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ (0 : ℝ)) hlt hcont
      (fun x hx ↦ hderiv x hx)
    have hsub : f b - f a = 0 :=
      (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
    exact sub_eq_zero.mp hsub

private lemma linear_ode_endpoint_of_continuousOn {M : Matrix (Fin 2) (Fin 2) ℝ}
    {w : ℝ → Fin 2 → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hcont : ContinuousOn w (Set.Icc 0 d))
    (hderiv : ∀ s ∈ Set.Ioo 0 d, HasDerivAt w (M *ᵥ w s) s) :
    w d = NormedSpace.exp (d • M) *ᵥ w 0 := by
  let u : ℝ → Fin 2 → ℝ := fun s ↦ NormedSpace.exp (s • (-M)) *ᵥ w s
  have hu_cont : ContinuousOn u (Set.Icc 0 d) := by
    rw [continuousOn_pi]
    intro i
    have hcoord : (fun s ↦ u s i) = fun s ↦
        (NormedSpace.exp (s • (-M)) *ᵥ Pi.single 0 1) i * w s 0 +
          (NormedSpace.exp (s • (-M)) *ᵥ Pi.single 1 1) i * w s 1 := by
      funext s
      simp only [u, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply, Fin.isValue,
        zero_ne_one, ↓reduceIte, one_ne_zero, mul_zero, mul_one, add_zero, zero_add]
    rw [hcoord]
    have hc0 : ContinuousOn (fun s ↦ (NormedSpace.exp (s • (-M)) *ᵥ Pi.single 0 1) i)
        (Set.Icc 0 d) :=
      ((continuous_pi_iff.mp
        (continuous_exp_smul_mulVec_local (-M) (Pi.single 0 1))) i).continuousOn
    have hc1 : ContinuousOn (fun s ↦ (NormedSpace.exp (s • (-M)) *ᵥ Pi.single 1 1) i)
        (Set.Icc 0 d) :=
      ((continuous_pi_iff.mp
        (continuous_exp_smul_mulVec_local (-M) (Pi.single 1 1))) i).continuousOn
    exact (hc0.mul ((continuousOn_pi.mp hcont) 0)).add (hc1.mul ((continuousOn_pi.mp hcont) 1))
  have hu_deriv : ∀ s ∈ Set.Ioo 0 d, HasDerivAt u 0 s := by
    intro s hs
    rw [hasDerivAt_pi]
    intro i
    let phi : ℝ → Fin 2 → ℝ := fun r ↦ NormedSpace.exp (r • -(Mᵀ)) *ᵥ Pi.single i 1
    have hphi : HasDerivAt phi ((-(Mᵀ)) *ᵥ phi s) s :=
      Matrix.hasDerivAt_exp_smul_mulVec (-(Mᵀ)) (Pi.single i 1) s
    have hEq : (fun r ↦ u r i) = fun r ↦ phi r ⬝ᵥ w r := by
      funext r
      have hexpT : (NormedSpace.exp (r • (-M)))ᵀ = NormedSpace.exp (r • -(Mᵀ)) := by
        rw [← Matrix.exp_transpose, Matrix.transpose_smul, Matrix.transpose_neg]
      calc
        u r i = Pi.single i (1 : ℝ) ⬝ᵥ (NormedSpace.exp (r • (-M)) *ᵥ w r) := by
              rw [dotProduct, Finset.sum_eq_single i
                (fun j _ hj ↦ by simp [hj])
                (fun h ↦ absurd (Finset.mem_univ i) h), Pi.single_eq_same, one_mul]
        _ = (Pi.single i (1 : ℝ) ᵥ* NormedSpace.exp (r • (-M))) ⬝ᵥ w r := by
              rw [Matrix.dotProduct_mulVec]
        _ = ((NormedSpace.exp (r • (-M)))ᵀ *ᵥ Pi.single i (1 : ℝ)) ⬝ᵥ w r := by
              rw [Matrix.mulVec_transpose]
        _ = phi r ⬝ᵥ w r := by rw [hexpT]
    rw [hEq]
    have hdot : HasDerivAt (fun r ↦ ∑ j : Fin 2, phi r j * w r j)
        (∑ j : Fin 2, (((-(Mᵀ)) *ᵥ phi s) j * w s j + phi s j * (M *ᵥ w s) j)) s :=
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
        (hasDerivAt_pi.mp hphi j).mul (hasDerivAt_pi.mp (hderiv s hs) j)
    have hzero : (∑ j : Fin 2, (((-(Mᵀ)) *ᵥ phi s) j * w s j + phi s j * (M *ᵥ w s) j)) = 0 := by
      rw [Finset.sum_add_distrib]
      have hneg : (-(Mᵀ)) *ᵥ phi s = -(Mᵀ *ᵥ phi s) := Matrix.neg_mulVec (phi s) Mᵀ
      change ((-(Mᵀ)) *ᵥ phi s) ⬝ᵥ w s + phi s ⬝ᵥ (M *ᵥ w s) = 0
      rw [hneg, neg_dotProduct, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, neg_add_cancel]
    simpa only [Pi.zero_apply] using hzero ▸ hdot
  have hu_eq : u d = u 0 := by
    ext i
    exact eq_of_hasDerivAt_Ioo_zero hd ((continuousOn_pi.mp hu_cont) i)
      (fun s hs ↦ hasDerivAt_pi.mp (hu_deriv s hs) i)
  simp only [u, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec] at hu_eq
  calc
    w d = (NormedSpace.exp (d • M) * NormedSpace.exp (d • (-M))) *ᵥ w d := by
          rw [smul_neg, Matrix.exp_mul_exp_neg, Matrix.one_mulVec]
    _ = NormedSpace.exp (d • M) *ᵥ (NormedSpace.exp (d • (-M)) *ᵥ w d) := by
          rw [Matrix.mulVec_mulVec]
    _ = NormedSpace.exp (d • M) *ᵥ w 0 := by rw [hu_eq]

/-- Time-translation invariance along any `Δ`-periodic `C¹` solution `y` of `IsWCTransformedSol`
visiting the eight regions in order implies `pwlMonodromy *ᵥ y'(0) = y'(0)` (multiplier `1`). -/
theorem pwlMonodromy_mulVec_velocity_eq {wuu wvu wuv wvv Iu Iv τ ε : ℝ} (hε : 0 < ε)
    {Δ : Fin 8 → ℝ} (hΔ : ∀ i : Fin 8, 0 < Δ i) {y : ℝ → Fin 2 → ℝ}
    (hsol : ∀ t : ℝ, IsWCTransformedSol (pwlF ε) wuu wvu wuv wvv Iu Iv τ y t)
    (hper : ∀ t : ℝ, y (t + pwlPeriod Δ) = y t)
    (hreg : ∀ k : Fin 8,
      ∀ t ∈ Set.Ioo (pwlSwitchTime Δ k.1) (pwlSwitchTime Δ (k.1 + 1)),
        InPWLOrbitRegion ε k (y t)) :
    pwlMonodromy wuu wvu wuv wvv τ ε Δ *ᵥ
      (wcTransformedMatrix wuu wvu wuv wvv τ *ᵥ (y 0 - ![Iu, Iv]) +
        (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ) *ᵥ
          ![pwlF ε (y 0 0), pwlF ε (y 0 1)]) =
      wcTransformedMatrix wuu wvu wuv wvv τ *ᵥ (y 0 - ![Iu, Iv]) +
        (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ) *ᵥ
          ![pwlF ε (y 0 0), pwlF ε (y 0 1)] := by
  let v : ℝ → Fin 2 → ℝ := fun t ↦
    wcTransformedMatrix wuu wvu wuv wvv τ *ᵥ (y t - ![Iu, Iv]) +
      (wcWeightMatrix wuu wvu wuv wvv * wcScaleMatrix τ) *ᵥ ![pwlF ε (y t 0), pwlF ε (y t 1)]
  have hy_cont : Continuous y :=
    Differentiable.continuous fun t ↦
      ((isWCTransformedSol_def _ _ _ _ _ _ _ _ _ _).mp (hsol t)).differentiableAt
  have hv_cont : Continuous v := by
    rw [continuous_pi_iff]
    intro i
    simp only [v, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hy0 : Continuous fun t ↦ y t 0 := (continuous_pi_iff.mp hy_cont) 0
    have hy1 : Continuous fun t ↦ y t 1 := (continuous_pi_iff.mp hy_cont) 1
    exact ((continuous_const.mul (hy0.sub continuous_const)).add
      (continuous_const.mul (hy1.sub continuous_const))).add
      ((continuous_const.mul ((continuous_pwlF hε).comp hy0)).add
        (continuous_const.mul ((continuous_pwlF hε).comp hy1)))
  have hv_period : v (pwlPeriod Δ) = v 0 := by
    have h0 := hper 0
    rw [zero_add] at h0
    simp only [v, h0]
  have hstep : ∀ k : Fin 8,
      v (pwlSwitchTime Δ (k.1 + 1)) =
        NormedSpace.exp (Δ k • pwlPieceMatrix wuu wvu wuv wvv τ ε k) *ᵥ
          v (pwlSwitchTime Δ k.1) := by
    intro k
    let tk := pwlSwitchTime Δ k.1
    let Mk := pwlPieceMatrix wuu wvu wuv wvv τ ε k
    let bk := pwlPieceShift wuu wvu wuv wvv Iu Iv τ k
    have hw_cont : ContinuousOn (fun s ↦ v (tk + s)) (Set.Icc 0 (Δ k)) :=
      (hv_cont.comp (continuous_const.add continuous_id)).continuousOn
    have hw_deriv : ∀ s ∈ Set.Ioo 0 (Δ k),
        HasDerivAt (fun r ↦ v (tk + r)) (Mk *ᵥ v (tk + s)) s := by
      intro s hs
      have hmem : tk + s ∈ Set.Ioo (pwlSwitchTime Δ k.1) (pwlSwitchTime Δ (k.1 + 1)) := by
        rw [pwlSwitchTime_succ_fin]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hev : v =ᶠ[𝓝 (tk + s)] fun r ↦ Mk *ᵥ y r + bk := by
        filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with r hr
        exact pwlRHS_eq_pieceAffine hε (hreg k r hr)
      have haff : HasDerivAt (fun r ↦ Mk *ᵥ y r + bk) (Mk *ᵥ v (tk + s)) (tk + s) := by
        have hy_d : HasDerivAt y (v (tk + s)) (tk + s) :=
          (isWCTransformedSol_def _ _ _ _ _ _ _ _ _ _).mp (hsol (tk + s))
        rw [hasDerivAt_pi] at hy_d ⊢
        intro i
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
        exact (HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
          (hy_d j).const_mul (Mk i j)).add_const (bk i)
      have haff' : HasDerivAt v (Mk *ᵥ v (tk + s)) (tk + s) :=
        haff.congr_of_eventuallyEq hev
      have hcomp := haff'.scomp s ((hasDerivAt_id' s).const_add tk)
      simpa only [Function.comp_def, one_smul] using hcomp
    have hend := linear_ode_endpoint_of_continuousOn (hΔ k).le hw_cont hw_deriv
    simpa [tk, Mk, pwlSwitchTime_succ_fin] using hend
  have hchain : v (pwlSwitchTime Δ 8) = pwlMonodromy wuu wvu wuv wvv τ ε Δ *ᵥ v 0 := by
    have h7 : v (pwlSwitchTime Δ 8) =
        NormedSpace.exp (Δ 7 • pwlPieceMatrix wuu wvu wuv wvv τ ε 7) *ᵥ v (pwlSwitchTime Δ 7) :=
      hstep 7
    have h6 : v (pwlSwitchTime Δ 7) =
        NormedSpace.exp (Δ 6 • pwlPieceMatrix wuu wvu wuv wvv τ ε 6) *ᵥ v (pwlSwitchTime Δ 6) :=
      hstep 6
    have h5 : v (pwlSwitchTime Δ 6) =
        NormedSpace.exp (Δ 5 • pwlPieceMatrix wuu wvu wuv wvv τ ε 5) *ᵥ v (pwlSwitchTime Δ 5) :=
      hstep 5
    have h4 : v (pwlSwitchTime Δ 5) =
        NormedSpace.exp (Δ 4 • pwlPieceMatrix wuu wvu wuv wvv τ ε 4) *ᵥ v (pwlSwitchTime Δ 4) :=
      hstep 4
    have h3 : v (pwlSwitchTime Δ 4) =
        NormedSpace.exp (Δ 3 • pwlPieceMatrix wuu wvu wuv wvv τ ε 3) *ᵥ v (pwlSwitchTime Δ 3) :=
      hstep 3
    have h2 : v (pwlSwitchTime Δ 3) =
        NormedSpace.exp (Δ 2 • pwlPieceMatrix wuu wvu wuv wvv τ ε 2) *ᵥ v (pwlSwitchTime Δ 2) :=
      hstep 2
    have h1 : v (pwlSwitchTime Δ 2) =
        NormedSpace.exp (Δ 1 • pwlPieceMatrix wuu wvu wuv wvv τ ε 1) *ᵥ v (pwlSwitchTime Δ 1) :=
      hstep 1
    have h0 : v (pwlSwitchTime Δ 1) =
        NormedSpace.exp (Δ 0 • pwlPieceMatrix wuu wvu wuv wvv τ ε 0) *ᵥ v (pwlSwitchTime Δ 0) :=
      hstep 0
    rw [pwlMonodromy_def,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec,
      h7, h6, h5, h4, h3, h2, h1, h0]
    simp only [pwlSwitchTime_zero]
  rw [pwlSwitchTime_eight, hv_period] at hchain
  exact hchain.symm

/-- Determinant of the piecewise linear monodromy matrix:
`det Γ = exp(∑_{i=1}^8 Δ_i Tr A_i)`. -/
theorem det_pwlMonodromy (wuu wvu wuv wvv τ ε : ℝ) (Δ : Fin 8 → ℝ) :
    (pwlMonodromy wuu wvu wuv wvv τ ε Δ).det =
      Real.exp (∑ i : Fin 8, Δ i * (pwlPieceMatrix wuu wvu wuv wvv τ ε i).trace) := by
  rw [pwlMonodromy_def]
  simp only [Matrix.det_mul, Matrix.det_exp, Matrix.trace_smul, smul_eq_mul,
    ← Real.exp_eq_exp_ℝ, ← Real.exp_add, Fin.sum_univ_eight]
  congr 1
  ring

theorem det_pwlMonodromy_pos (wuu wvu wuv wvv τ ε : ℝ) (Δ : Fin 8 → ℝ) :
    0 < (pwlMonodromy wuu wvu wuv wvv τ ε Δ).det := by
  rw [det_pwlMonodromy]
  exact Real.exp_pos _

/-- Non-trivial Floquet exponent `σ = Δ⁻¹ log det Γ` of the piecewise linear periodic orbit. -/
def pwlFloquetExponent (wuu wvu wuv wvv τ ε : ℝ) (Δ : Fin 8 → ℝ) : ℝ :=
  (pwlPeriod Δ)⁻¹ * Real.log (pwlMonodromy wuu wvu wuv wvv τ ε Δ).det

theorem pwlFloquetExponent_def (wuu wvu wuv wvv τ ε : ℝ) (Δ : Fin 8 → ℝ) :
    pwlFloquetExponent wuu wvu wuv wvv τ ε Δ =
      (pwlPeriod Δ)⁻¹ * Real.log (pwlMonodromy wuu wvu wuv wvv τ ε Δ).det := by rfl

/-- Piecewise-constant Floquet exponent formula `σ = Δ⁻¹ ∑_{i=1}^8 Δ_i Tr A_i`. -/
theorem pwlFloquetExponent_eq_sum_trace (wuu wvu wuv wvv τ ε : ℝ) {Δ : Fin 8 → ℝ}
    (hΔ : pwlPeriod Δ ≠ 0) :
    pwlFloquetExponent wuu wvu wuv wvv τ ε Δ =
      (pwlPeriod Δ)⁻¹ *
        ∑ i : Fin 8, Δ i * (pwlPieceMatrix wuu wvu wuv wvv τ ε i).trace := by
  have _ := hΔ
  rw [pwlFloquetExponent_def, det_pwlMonodromy, Real.log_exp]

/-- Closed-form Floquet exponent in terms of model parameters and switching-strip dwell times:
`σ = -(1 + τ⁻¹) + Δ⁻¹ (ε⁻¹ w^{uu} (Δ₃ + Δ₇) - ε⁻¹ τ⁻¹ w^{vv} (Δ₁ + Δ₅))`. -/
theorem pwlFloquetExponent_eq_explicit {wuu wvu wuv wvv τ ε : ℝ}
    (hW : wcDet wuu wvu wuv wvv ≠ 0) {Δ : Fin 8 → ℝ} (hΔ : pwlPeriod Δ ≠ 0) :
    pwlFloquetExponent wuu wvu wuv wvv τ ε Δ =
      -(1 + τ⁻¹) + (pwlPeriod Δ)⁻¹ *
        (ε⁻¹ * wuu * (Δ 2 + Δ 6) - ε⁻¹ * τ⁻¹ * wvv * (Δ 0 + Δ 4)) := by
  rw [pwlFloquetExponent_eq_sum_trace wuu wvu wuv wvv τ ε hΔ, Fin.sum_univ_eight]
  simp only [pwlPieceMatrix_zero, pwlPieceMatrix_one, pwlPieceMatrix_two,
    pwlPieceMatrix_three, pwlPieceMatrix_four, pwlPieceMatrix_five,
    pwlPieceMatrix_six, pwlPieceMatrix_seven,
    trace_wcGainMatrixMinus hW, trace_wcTransformedMatrix hW, trace_wcGainMatrixPlus hW]
  have hsum : ∑ i : Fin 8, Δ i = pwlPeriod Δ := (pwlPeriod_def Δ).symm
  have halg :
      Δ 0 * (-(1 + τ⁻¹) - ε⁻¹ * τ⁻¹ * wvv) + Δ 1 * -(1 + τ⁻¹) +
          Δ 2 * (-(1 + τ⁻¹) + ε⁻¹ * wuu) + Δ 3 * -(1 + τ⁻¹) +
          Δ 4 * (-(1 + τ⁻¹) - ε⁻¹ * τ⁻¹ * wvv) + Δ 5 * -(1 + τ⁻¹) +
          Δ 6 * (-(1 + τ⁻¹) + ε⁻¹ * wuu) + Δ 7 * -(1 + τ⁻¹) =
        (∑ i : Fin 8, Δ i) * -(1 + τ⁻¹) +
          (ε⁻¹ * wuu * (Δ 2 + Δ 6) - ε⁻¹ * τ⁻¹ * wvv * (Δ 0 + Δ 4)) := by
    rw [Fin.sum_univ_eight]
    ring
  rw [halg, hsum, mul_add, ← mul_assoc, inv_mul_cancel₀ hΔ, one_mul]

/-- Any `2 × 2` real matrix `Γ` fixing a nonzero vector `v₀ ≠ 0` has characteristic polynomial
`(X - 1) * (X - C (det Γ))`, so its eigenvalues are `1` and `det Γ`. -/
theorem charpoly_eq_of_mulVec_eq_self (Γ : Matrix (Fin 2) (Fin 2) ℝ) {v₀ : Fin 2 → ℝ}
    (hv₀ : v₀ ≠ 0) (hfix : Γ *ᵥ v₀ = v₀) :
    Γ.charpoly = (Polynomial.X - 1) * (Polynomial.X - Polynomial.C Γ.det) := by
  have hker : (1 - Γ) *ᵥ v₀ = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hfix, sub_self]
  have hdet0 : (1 - Γ).det = 0 := by
    by_contra hne
    exact hv₀ (Matrix.eq_zero_of_mulVec_eq_zero hne hker)
  rw [Matrix.det_one_sub_fin_two] at hdet0
  have htr : Γ.trace = 1 + Γ.det := by linarith
  rw [Matrix.charpoly_fin_two, htr]
  simp only [map_add, map_one]
  ring

/-- Linear orbital stability criterion: for positive period `Δ > 0`, `σ < 0 ↔ det Γ < 1`. -/
theorem pwlFloquetExponent_lt_zero_iff (wuu wvu wuv wvv τ ε : ℝ) {Δ : Fin 8 → ℝ}
    (hΔ : 0 < pwlPeriod Δ) :
    pwlFloquetExponent wuu wvu wuv wvv τ ε Δ < 0 ↔
      (pwlMonodromy wuu wvu wuv wvv τ ε Δ).det < 1 := by
  rw [pwlFloquetExponent_def, mul_neg_iff]
  have hinv : 0 < (pwlPeriod Δ)⁻¹ := inv_pos.mpr hΔ
  have hnot_neg : ¬ (pwlPeriod Δ)⁻¹ < 0 := not_lt.mpr hinv.le
  simp only [hinv, true_and, hnot_neg, false_and, or_false]
  exact Real.log_neg_iff (det_pwlMonodromy_pos wuu wvu wuv wvv τ ε Δ)

end FloquetTheory

/-! ### 2. Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete evaluation at the benchmark parameter set
(`ε = 0.04`, `τ = 0.6`, `w^{uu} = 1`, `w^{vu} = 2`, `w^{uv} = 1`, `w^{vv} = 0.25`)
with positive dwell times `Δ = ![1/100, 1/10, 1/100, 1/10, 1/100, 1/10, 1/100, 1/10]`,
verifying `det_pwlMonodromy = exp(-529/600)`, `pwlFloquetExponent = -529/264 < 0`,
`det Γ < 1`, and characteristic polynomial factorization `(X - 1)(X - 1/2)`. -/
theorem fig1PWLMonodromy_witness :
    let Δ : Fin 8 → ℝ := ![1 / 100, 1 / 10, 1 / 100, 1 / 10, 1 / 100, 1 / 10, 1 / 100, 1 / 10]
    (pwlMonodromy 1 2 1 (1 / 4) (3 / 5) (1 / 25) Δ).det = Real.exp (-(529 / 600)) ∧
      pwlFloquetExponent 1 2 1 (1 / 4) (3 / 5) (1 / 25) Δ = -(529 / 264) ∧
      pwlFloquetExponent 1 2 1 (1 / 4) (3 / 5) (1 / 25) Δ < 0 ∧
      (pwlMonodromy 1 2 1 (1 / 4) (3 / 5) (1 / 25) Δ).det < 1 ∧
      (Matrix.diagonal (![1, 1 / 2] : Fin 2 → ℝ)).charpoly =
        (Polynomial.X - 1) * (Polynomial.X - Polynomial.C (1 / 2)) := by
  intro Δ
  have hW : wcDet 1 2 1 (1 / 4) ≠ 0 := by norm_num [wcDet_def]
  have hΔ0 : Δ 0 = 1 / 100 := rfl
  have hΔ1 : Δ 1 = 1 / 10 := rfl
  have hΔ2 : Δ 2 = 1 / 100 := rfl
  have hΔ3 : Δ 3 = 1 / 10 := rfl
  have hΔ4 : Δ 4 = 1 / 100 := rfl
  have hΔ5 : Δ 5 = 1 / 10 := rfl
  have hΔ6 : Δ 6 = 1 / 100 := rfl
  have hΔ7 : Δ 7 = 1 / 10 := rfl
  have hperiod : pwlPeriod Δ = 11 / 25 := by
    rw [pwlPeriod_def, Fin.sum_univ_eight, hΔ0, hΔ1, hΔ2, hΔ3, hΔ4, hΔ5, hΔ6, hΔ7]
    norm_num
  have hperiod_ne : pwlPeriod Δ ≠ 0 := by rw [hperiod]; norm_num
  have hperiod_pos : 0 < pwlPeriod Δ := by rw [hperiod]; norm_num
  have hsigma : pwlFloquetExponent 1 2 1 (1 / 4) (3 / 5) (1 / 25) Δ = -(529 / 264) := by
    rw [pwlFloquetExponent_eq_explicit hW hperiod_ne, hperiod, hΔ0, hΔ2, hΔ4, hΔ6]
    norm_num
  have hdet : (pwlMonodromy 1 2 1 (1 / 4) (3 / 5) (1 / 25) Δ).det = Real.exp (-(529 / 600)) := by
    rw [det_pwlMonodromy, Fin.sum_univ_eight]
    simp only [pwlPieceMatrix_zero, pwlPieceMatrix_one, pwlPieceMatrix_two,
      pwlPieceMatrix_three, pwlPieceMatrix_four, pwlPieceMatrix_five,
      pwlPieceMatrix_six, pwlPieceMatrix_seven,
      trace_wcGainMatrixMinus hW, trace_wcTransformedMatrix hW, trace_wcGainMatrixPlus hW]
    congr 1
    rw [hΔ0, hΔ1, hΔ2, hΔ3, hΔ4, hΔ5, hΔ6, hΔ7]
    norm_num
  have hsigma_lt : pwlFloquetExponent 1 2 1 (1 / 4) (3 / 5) (1 / 25) Δ < 0 := by
    rw [hsigma]; norm_num
  have hdet_lt : (pwlMonodromy 1 2 1 (1 / 4) (3 / 5) (1 / 25) Δ).det < 1 :=
    (pwlFloquetExponent_lt_zero_iff 1 2 1 (1 / 4) (3 / 5) (1 / 25) hperiod_pos).mp hsigma_lt
  have hchar : (Matrix.diagonal (![1, 1 / 2] : Fin 2 → ℝ)).charpoly =
      (Polynomial.X - 1) * (Polynomial.X - Polynomial.C (1 / 2)) := by
    have hv : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    have hfix : Matrix.diagonal (![1, 1 / 2] : Fin 2 → ℝ) *ᵥ ![1, 0] = ![1, 0] := by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
    have hdetD : (Matrix.diagonal (![1, 1 / 2] : Fin 2 → ℝ)).det = 1 / 2 := by
      simp [Matrix.det_diagonal]
    rw [charpoly_eq_of_mulVec_eq_self _ hv hfix, hdetD]
  exact ⟨hdet, hsigma, hsigma_lt, hdet_lt, hchar⟩

end NonVacuityWitness

end Papers.arxiv_1801_08366
