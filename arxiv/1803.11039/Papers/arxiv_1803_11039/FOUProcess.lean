module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongmin Qian, Xingcheng Xu, "Lévy Area
   Analysis and Parameter Estimation for fOU Processes via Non-Geometric Rough Path Theory",
   arXiv:1803.11039, https://arxiv.org/abs/1803.11039, DOI:
   https://doi.org/10.1007/s10473-024-0501-8. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_1803_11039.TwoSidedFBM

import PaperLib.Probability.ParabolicSPDE.RatioEstimator
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# One-Sided and Stationary Fractional Ornstein–Uhlenbeck Processes

This module formalizes the 1D and `d`-dimensional one-sided and stationary fractional
Ornstein–Uhlenbeck (fOU) processes, pathwise integral SDEs, orthogonal diagonalization reductions,
and Gaussian process laws from Sections 1, 3.1.1, and 3.2 of Zhongmin Qian and Xingcheng Xu,
*"Lévy Area Analysis and Parameter Estimation for fOU Processes via Non-Geometric Rough Path
Theory"* (`arXiv:1803.11039v3`), proved under standard Lean axioms.

## Source correspondence

* `arXiv:1803.11039v3`, Section 1 (Eq. (1.1), `fOU_ActaMS.tex:146–147`):
  `fouOneSided1D`, `fouProcess`, `continuous_fouProcess`, `hasDerivAt_fouProcess_sub_mulVec`,
  `fouProcess_integral_sde`, `eq_fouProcess_of_integral_sde`, `fouOneSided1D_integral_sde`.
* `arXiv:1803.11039v3`, Section 3.1.1: `fouStationary1D`, `fouOneSided1D_zero_eq_stationary_sub`,
  `isGaussianProcess_fouStationary1D`, `integral_fouStationary1D`.
* `arXiv:1803.11039v3`, Section 3.2: `fouStationary`,
  `mulVec_fouProcess_orthogonal`, `mulVec_fouStationary_orthogonal`, `fouProcess_diagonal_apply`,
  `fouStationary_diagonal_apply`, `IsMultiDimTwoSidedFBM.ae_fouProcess_zero_eq_stationary_sub`.

-/

@[expose] public section

namespace Papers.arxiv_1803_11039

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix.Norms.Frobenius NNReal Real RealInnerProductSpace Topology

/-! ### 1. Pathwise One-Sided fOU Processes and Integral SDE -/

/-- Pathwise 1D one-sided fractional Ornstein–Uhlenbeck process starting at `x₀`. -/
noncomputable def fouOneSided1D {Ω : Type*} (σ lam x₀ : ℝ) (B : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  Real.exp (-lam * t) * x₀ + σ * B t ω -
    σ * lam * ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * B s ω

theorem fouOneSided1D_def {Ω : Type*} (σ lam x₀ : ℝ) (B : ℝ → Ω → ℝ) :
    fouOneSided1D σ lam x₀ B = fun t ω ↦ Real.exp (-lam * t) * x₀ + σ * B t ω -
      σ * lam * ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * B s ω := rfl

@[grind =]
theorem fouOneSided1D_apply {Ω : Type*} (σ lam x₀ : ℝ) (B : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    fouOneSided1D σ lam x₀ B t ω = Real.exp (-lam * t) * x₀ + σ * B t ω -
      σ * lam * ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * B s ω := rfl

@[simp]
theorem fouOneSided1D_zero_time {Ω : Type*} (σ lam x₀ : ℝ) {B : ℝ → Ω → ℝ} {ω : Ω}
    (hB0 : B 0 ω = 0) : fouOneSided1D σ lam x₀ B 0 ω = x₀ := by simp [fouOneSided1D_apply, hB0]

/-- Pathwise `d`-dimensional one-sided fractional Ornstein–Uhlenbeck process starting at `x₀`. -/
noncomputable def fouProcess {Ω : Type*} {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : Fin d → ℝ) (B : ℝ → Ω → (Fin d → ℝ)) (t : ℝ) (ω : Ω) : Fin d → ℝ :=
  (NormedSpace.exp (-t • Γ)).mulVec x₀ + S.mulVec (B t ω) -
    ∫ s in (0 : ℝ)..t, (Γ * NormedSpace.exp (-(t - s) • Γ) * S).mulVec (B s ω)

theorem fouProcess_def {Ω : Type*} {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : Fin d → ℝ) (B : ℝ → Ω → (Fin d → ℝ)) :
    fouProcess Γ S x₀ B = fun t ω ↦ (NormedSpace.exp (-t • Γ)).mulVec x₀ + S.mulVec (B t ω) -
      ∫ s in (0 : ℝ)..t, (Γ * NormedSpace.exp (-(t - s) • Γ) * S).mulVec (B s ω) := rfl

@[grind =]
theorem fouProcess_apply {Ω : Type*} {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : Fin d → ℝ) (B : ℝ → Ω → (Fin d → ℝ)) (t : ℝ) (ω : Ω) :
    fouProcess Γ S x₀ B t ω = (NormedSpace.exp (-t • Γ)).mulVec x₀ + S.mulVec (B t ω) -
      ∫ s in (0 : ℝ)..t, (Γ * NormedSpace.exp (-(t - s) • Γ) * S).mulVec (B s ω) := rfl

@[simp]
theorem fouProcess_zero_time {Ω : Type*} {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : Fin d → ℝ) {B : ℝ → Ω → (Fin d → ℝ)} {ω : Ω} (hB0 : B 0 ω = 0) :
    fouProcess Γ S x₀ B 0 ω = x₀ := by simp [fouProcess_apply, hB0]

private lemma exp_smul_comm_self {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    NormedSpace.exp (t • Γ) * Γ = Γ * NormedSpace.exp (t • Γ) :=
  (hasDerivAt_exp_smul_const Γ t).unique (hasDerivAt_exp_smul_const' Γ t)

private lemma exp_neg_sub_split {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ) (u s : ℝ) :
    Γ * NormedSpace.exp (-(u - s) • Γ) * S =
      NormedSpace.exp (-u • Γ) * (Γ * NormedSpace.exp (s • Γ) * S) := by
  have heq : NormedSpace.exp (-(u - s) • Γ) =
      NormedSpace.exp (-u • Γ) * NormedSpace.exp (s • Γ) := by
    rw [show -(u - s) • Γ = -u • Γ + s • Γ by rw [← add_smul]; congr 1; ring]
    exact NormedSpace.exp_add_of_commute ((Commute.refl Γ).smul_left (-u) |>.smul_right s)
  rw [heq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← exp_smul_comm_self Γ (-u)]
  simp only [Matrix.mul_assoc]

private lemma continuous_exp_smul_matrix {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (fun s : ℝ ↦ NormedSpace.exp (s • Γ)) :=
  NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

private lemma continuous_fou_integrand {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ)
    {b : ℝ → (Fin d → ℝ)} (hb : Continuous b) (a c : ℝ) :
    Continuous (fun s : ℝ ↦ (Γ * NormedSpace.exp ((a + c * s) • Γ) * S).mulVec (b s)) := by
  refine continuous_pi fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  refine continuous_finsetSum _ fun j _ ↦ Continuous.mul ?_ ((continuous_apply j).comp hb)
  refine continuous_finsetSum _ fun k _ ↦ Continuous.mul ?_ continuous_const
  refine continuous_finsetSum _ fun l _ ↦ continuous_const.mul
    ((continuous_apply k).comp ((continuous_apply l).comp
      ((continuous_exp_smul_matrix Γ).comp
        (continuous_const.add (continuous_const.mul continuous_id)))))

private lemma fouProcess_eq_exp_mulVec {Ω : Type*} {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : Fin d → ℝ) {B : ℝ → Ω → (Fin d → ℝ)} {ω : Ω} (hB_cont : Continuous (fun t ↦ B t ω))
    (u : ℝ) :
    fouProcess Γ S x₀ B u ω =
      (NormedSpace.exp (-u • Γ)).mulVec
        (x₀ - ∫ s in (0 : ℝ)..u, (Γ * NormedSpace.exp (s • Γ) * S).mulVec (B s ω)) +
      S.mulVec (B u ω) := by
  let f : ℝ → (Fin d → ℝ) := fun s ↦ (Γ * NormedSpace.exp (s • Γ) * S).mulVec (B s ω)
  have hf_cont : Continuous f := by simpa [f] using continuous_fou_integrand Γ S hB_cont 0 1
  let L := (Matrix.mulVecLin (NormedSpace.exp (-u • Γ))).toContinuousLinearMap
  have hint_eq : (∫ s in (0 : ℝ)..u, (Γ * NormedSpace.exp (-(u - s) • Γ) * S).mulVec (B s ω)) =
      (NormedSpace.exp (-u • Γ)).mulVec (∫ s in (0 : ℝ)..u, f s) := by
    rw [show (fun s ↦ (Γ * NormedSpace.exp (-(u - s) • Γ) * S).mulVec (B s ω)) = fun s ↦ L (f s)
      from funext fun s ↦ by
        change _ = (NormedSpace.exp (-u • Γ)).mulVec _
        rw [Matrix.mulVec_mulVec, exp_neg_sub_split Γ S u s],
      L.intervalIntegral_comp_comm (hf_cont.intervalIntegrable 0 u)]; rfl
  ext i
  simp only [fouProcess_apply, hint_eq, Matrix.mulVec_sub, Pi.add_apply, Pi.sub_apply]; ring

private lemma intervalIntegral_apply_fin {d : ℕ} {f : ℝ → (Fin d → ℝ)} (hf : Continuous f)
    (a b : ℝ) (i : Fin d) : (∫ s in a..b, f s) i = ∫ s in a..b, f s i :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).intervalIntegral_comp_comm
    (hf.intervalIntegrable (μ := volume) a b)).symm

/-- **Pathwise continuity of `fouProcess`**. -/
theorem continuous_fouProcess {Ω : Type*} {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : Fin d → ℝ) {B : ℝ → Ω → (Fin d → ℝ)} {ω : Ω}
    (hB_cont : Continuous (fun t ↦ B t ω)) :
    Continuous (fun t ↦ fouProcess Γ S x₀ B t ω) := by
  let f : ℝ → (Fin d → ℝ) := fun s ↦ (Γ * NormedSpace.exp (s • Γ) * S).mulVec (B s ω)
  have hf_cont : Continuous f := by simpa [f] using continuous_fou_integrand Γ S hB_cont 0 1
  have hF_cont : Continuous (fun u ↦ x₀ - ∫ s in (0 : ℝ)..u, f s) := continuous_pi fun j ↦ by
    rw [show (fun u ↦ (x₀ - ∫ s in (0 : ℝ)..u, f s) j) = fun u ↦ x₀ j - ∫ s in (0 : ℝ)..u, f s j
      from funext fun u ↦ congrArg (x₀ j - ·) (intervalIntegral_apply_fin hf_cont 0 u j)]
    exact continuous_const.sub (intervalIntegral.continuous_primitive
      (fun a b ↦ ((continuous_apply j).comp hf_cont).intervalIntegrable a b) 0)
  have hZ_cont : Continuous (fun u ↦ (NormedSpace.exp (-u • Γ)).mulVec
      (x₀ - ∫ s in (0 : ℝ)..u, f s)) := continuous_pi fun i ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun j _ ↦ Continuous.mul
      ((continuous_apply j).comp ((continuous_apply i).comp
        ((continuous_exp_smul_matrix Γ).comp continuous_neg)))
      ((continuous_apply j).comp hF_cont)
  rw [funext (fouProcess_eq_exp_mulVec Γ S x₀ hB_cont)]
  exact hZ_cont.add ((Matrix.mulVecLin S).toContinuousLinearMap.continuous.comp hB_cont)

private lemma hasDerivAt_exp_smul_entry {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ) (u : ℝ)
    (i j : Fin d) :
    HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • Γ) i j) ((NormedSpace.exp (u • Γ) * Γ) i j) u :=
  (LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    { toFun := fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }).hasFDerivAt.comp_hasDerivAt u
    (hasDerivAt_exp_smul_const Γ u)

/-- **Pathwise $C^1$ drift decomposition for `fouProcess`**: for every continuous driving path
`t ↦ B t ω`, each coordinate of `u ↦ fouProcess Γ S x₀ B u ω - S.mulVec (B u ω)` has derivative
`-(Γ.mulVec (fouProcess Γ S x₀ B t ω) i)` at every `t : ℝ`. -/
theorem hasDerivAt_fouProcess_sub_mulVec {Ω : Type*} {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : Fin d → ℝ) {B : ℝ → Ω → (Fin d → ℝ)} {ω : Ω}
    (hB_cont : Continuous (fun t ↦ B t ω)) (t : ℝ) (i : Fin d) :
    HasDerivAt (fun u ↦ (fouProcess Γ S x₀ B u ω - S.mulVec (B u ω)) i)
      (-(Γ.mulVec (fouProcess Γ S x₀ B t ω) i)) t := by
  let f : ℝ → (Fin d → ℝ) := fun s ↦ (Γ * NormedSpace.exp (s • Γ) * S).mulVec (B s ω)
  have hf_cont : Continuous f := by simpa [f] using continuous_fou_integrand Γ S hB_cont 0 1
  let F : ℝ → (Fin d → ℝ) := fun u ↦ x₀ - ∫ s in (0 : ℝ)..u, f s
  let Z : ℝ → (Fin d → ℝ) := fun u ↦ (NormedSpace.exp (-u • Γ)).mulVec (F u)
  have hZ_eq (u : ℝ) : fouProcess Γ S x₀ B u ω = Z u + S.mulVec (B u ω) :=
    fouProcess_eq_exp_mulVec Γ S x₀ hB_cont u
  have hF_d (j : Fin d) : HasDerivAt (fun r ↦ F r j) (-(f t j)) t := by
    rw [show (fun r ↦ F r j) = fun r ↦ x₀ j - ∫ s in (0 : ℝ)..r, f s j from funext fun r ↦
      congrArg (x₀ j - ·) (intervalIntegral_apply_fin hf_cont 0 r j)]
    have hfj := (continuous_apply j).comp hf_cont
    simpa using (intervalIntegral.integral_hasDerivAt_right (hfj.intervalIntegrable 0 t)
      (hfj.stronglyMeasurableAtFilter volume (𝓝 t)) hfj.continuousAt).const_sub (x₀ j)
  have hexp_d (j : Fin d) : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (-r • Γ) i j)
      (-(Γ * NormedSpace.exp (-t • Γ)) i j) t := by
    have h1 := hasDerivAt_exp_smul_entry (-Γ) t i j
    rw [exp_smul_comm_self (-Γ) t] at h1
    simpa only [smul_neg, neg_smul, neg_mul, Matrix.neg_apply] using h1
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ (hexp_d j).mul (hF_d j)
  have hcancel : NormedSpace.exp (-t • Γ) * (Γ * NormedSpace.exp (t • Γ) * S) = Γ * S := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, exp_smul_comm_self Γ (-t), Matrix.mul_assoc Γ,
      neg_smul, Matrix.exp_neg_mul_exp (t • Γ), Matrix.mul_one]
  have hrhs : (∑ j : Fin d, (-(Γ * NormedSpace.exp (-t • Γ)) i j * F t j +
      NormedSpace.exp (-t • Γ) i j * -(f t j))) = -(Γ.mulVec (fouProcess Γ S x₀ B t ω) i) := by
    have h1 : (∑ j : Fin d, -(Γ * NormedSpace.exp (-t • Γ)) i j * F t j) = -(Γ.mulVec (Z t) i) := by
      simpa [Z, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib] using congrArg Neg.neg
        (congrFun (Matrix.mulVec_mulVec (F t) Γ (NormedSpace.exp (-t • Γ))) i).symm
    have h2 : (∑ j : Fin d, NormedSpace.exp (-t • Γ) i j * -(f t j)) =
        -(Γ.mulVec (S.mulVec (B t ω)) i) := by
      rw [show (∑ j : Fin d, NormedSpace.exp (-t • Γ) i j * -(f t j)) =
          -((NormedSpace.exp (-t • Γ)).mulVec (f t) i) by
            simp [Matrix.mulVec, dotProduct, mul_neg, Finset.sum_neg_distrib],
        show (NormedSpace.exp (-t • Γ)).mulVec (f t) = Γ.mulVec (S.mulVec (B t ω)) by
          dsimp only [f]; rw [Matrix.mulVec_mulVec, hcancel, Matrix.mulVec_mulVec]]
    rw [Finset.sum_add_distrib, h1, h2, hZ_eq t, Matrix.mulVec_add, Pi.add_apply]; ring
  rw [show (fun u ↦ (fouProcess Γ S x₀ B u ω - S.mulVec (B u ω)) i) =
      fun u ↦ ∑ j : Fin d, NormedSpace.exp (-u • Γ) i j * F u j from funext fun u ↦ by
        simp [hZ_eq u, Z, Matrix.mulVec, dotProduct]]
  exact hrhs ▸ hsum

/-- **Pathwise integral SDE for `fouProcess`**: for every continuous path `t ↦ B t ω`,
`X_t = x₀ - ∫_0^t Γ X_s ds + S B_t` (with `X_0 = x₀` whenever `B 0 ω = 0`). -/
theorem fouProcess_integral_sde {Ω : Type*} {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : Fin d → ℝ) {B : ℝ → Ω → (Fin d → ℝ)} {ω : Ω}
    (hB_cont : Continuous (fun t ↦ B t ω)) (t : ℝ) :
    fouProcess Γ S x₀ B t ω =
      x₀ - (∫ s in (0 : ℝ)..t, Γ.mulVec (fouProcess Γ S x₀ B s ω)) + S.mulVec (B t ω) := by
  have hX_cont : Continuous (fun s ↦ Γ.mulVec (fouProcess Γ S x₀ B s ω)) :=
    (Matrix.mulVecLin Γ).toContinuousLinearMap.continuous.comp
      (continuous_fouProcess Γ S x₀ hB_cont)
  ext i
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_fouProcess_sub_mulVec Γ S x₀ hB_cont u i)
    (((continuous_apply i).comp hX_cont).neg.intervalIntegrable 0 t)
  have h0 : (fouProcess Γ S x₀ B 0 ω - S.mulVec (B 0 ω)) i = x₀ i := by simp [fouProcess_apply]
  rw [intervalIntegral.integral_neg, h0] at hftc
  simp only [Pi.sub_apply] at hftc
  rw [Pi.add_apply, Pi.sub_apply, intervalIntegral_apply_fin hX_cont 0 t i]
  linarith

/-- **Uniqueness of the `d`-dimensional fOU integral SDE**. -/
theorem eq_fouProcess_of_integral_sde {Ω : Type*} {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : Fin d → ℝ) {B : ℝ → Ω → (Fin d → ℝ)} {ω : Ω}
    (hB_cont : Continuous (fun t ↦ B t ω))
    {Y : ℝ → (Fin d → ℝ)} (hY_cont : Continuous Y)
    (hY_sde : ∀ t : ℝ, Y t = x₀ - (∫ s in (0 : ℝ)..t, Γ.mulVec (Y s)) + S.mulVec (B t ω))
    (t : ℝ) : Y t = fouProcess Γ S x₀ B t ω := by
  let D : ℝ → (Fin d → ℝ) := fun u ↦ Y u - fouProcess Γ S x₀ B u ω
  have hD_cont : Continuous D := hY_cont.sub (continuous_fouProcess Γ S x₀ hB_cont)
  have hΓ_cont {g : ℝ → (Fin d → ℝ)} (hg : Continuous g) : Continuous (fun u ↦ Γ.mulVec (g u)) :=
    (Matrix.mulVecLin Γ).toContinuousLinearMap.continuous.comp hg
  have hD_int (u : ℝ) (i : Fin d) : D u i = -(∫ s in (0 : ℝ)..u, Γ.mulVec (D s) i) := by
    have h1 := congrFun (hY_sde u) i
    have h2 := congrFun (fouProcess_integral_sde Γ S x₀ hB_cont u) i
    have hcY : IntervalIntegrable (fun s ↦ Γ.mulVec (Y s) i) volume 0 u :=
      ((continuous_apply i).comp (hΓ_cont hY_cont)).intervalIntegrable 0 u
    have hcX : IntervalIntegrable (fun s ↦ Γ.mulVec (fouProcess Γ S x₀ B s ω) i) volume 0 u :=
      ((continuous_apply i).comp
        (hΓ_cont (continuous_fouProcess Γ S x₀ hB_cont))).intervalIntegrable 0 u
    have hsub : (∫ s in (0 : ℝ)..u, Γ.mulVec (Y s) i) -
        (∫ s in (0 : ℝ)..u, Γ.mulVec (fouProcess Γ S x₀ B s ω) i) =
        ∫ s in (0 : ℝ)..u, Γ.mulVec (D s) i := by
      rw [← intervalIntegral.integral_sub hcY hcX]
      exact intervalIntegral.integral_congr fun s _ ↦ by simp [D, Matrix.mulVec_sub]
    simp only [D, Pi.sub_apply, Pi.add_apply] at h1 h2 ⊢
    rw [intervalIntegral_apply_fin (hΓ_cont hY_cont) 0 u i] at h1
    rw [intervalIntegral_apply_fin (hΓ_cont (continuous_fouProcess Γ S x₀ hB_cont)) 0 u i] at h2
    linarith
  have hD_deriv (u : ℝ) (i : Fin d) : HasDerivAt (fun r ↦ D r i) (-(Γ.mulVec (D u) i)) u := by
    rw [show (fun r ↦ D r i) = fun r ↦ -(∫ s in (0 : ℝ)..r, Γ.mulVec (D s) i) from
      funext (hD_int · i)]
    have hc := (continuous_apply i).comp (hΓ_cont hD_cont)
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
      (hc.stronglyMeasurableAtFilter volume (𝓝 u)) hc.continuousAt).neg
  have hE_deriv (u : ℝ) (i : Fin d) :
      HasDerivAt (fun r ↦ (NormedSpace.exp (r • Γ)).mulVec (D r) i) 0 u := by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      (hasDerivAt_exp_smul_entry Γ u i j).mul (hD_deriv u j)
    have hz : (∑ j : Fin d, ((NormedSpace.exp (u • Γ) * Γ) i j * D u j +
        NormedSpace.exp (u • Γ) i j * -(Γ.mulVec (D u) j))) = 0 := by
      have h1 : (∑ j : Fin d, (NormedSpace.exp (u • Γ) * Γ) i j * D u j) =
          ((NormedSpace.exp (u • Γ)).mulVec (Γ.mulVec (D u))) i := by
        simpa [Matrix.mulVec, dotProduct] using
          (congrFun (Matrix.mulVec_mulVec (D u) (NormedSpace.exp (u • Γ)) Γ) i).symm
      have h2 : (∑ j : Fin d, NormedSpace.exp (u • Γ) i j * -(Γ.mulVec (D u) j)) =
          -((NormedSpace.exp (u • Γ)).mulVec (Γ.mulVec (D u))) i := by
        simp [Matrix.mulVec, dotProduct, mul_neg, Finset.sum_neg_distrib]
      rw [Finset.sum_add_distrib, h1, h2, add_neg_cancel]
    exact hz ▸ hsum
  have hEt : (NormedSpace.exp (t • Γ)).mulVec (D t) = 0 := funext fun i ↦ by
    have hD0 : D 0 = 0 := funext fun j ↦ by simp [hD_int 0 j]
    simpa [hD0] using is_const_of_deriv_eq_zero (fun u ↦ (hE_deriv u i).differentiableAt)
      (fun u ↦ (hE_deriv u i).deriv) t 0
  refine sub_eq_zero.mp ?_
  change D t = 0
  rw [← Matrix.one_mulVec (D t), ← Matrix.exp_neg_mul_exp (t • Γ), ← Matrix.mulVec_mulVec, hEt,
    Matrix.mulVec_zero]

/-! ### 2. Stationary fOU Processes and Exponential Bridges -/

/-- Pathwise 1D stationary fractional Ornstein–Uhlenbeck process
`Xbar_t = σ B_t - σ λ ∫_{-∞}^t e^{-λ (t - s)} B_s ds`. -/
noncomputable def fouStationary1D {Ω : Type*} (σ lam : ℝ) (B : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  σ * B t ω - σ * lam * ∫ s in Iic t, Real.exp (-lam * (t - s)) * B s ω

theorem fouStationary1D_def {Ω : Type*} (σ lam : ℝ) (B : ℝ → Ω → ℝ) :
    fouStationary1D σ lam B = fun t ω ↦
      σ * B t ω - σ * lam * ∫ s in Iic t, Real.exp (-lam * (t - s)) * B s ω := rfl

@[grind =]
theorem fouStationary1D_apply {Ω : Type*} (σ lam : ℝ) (B : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    fouStationary1D σ lam B t ω =
      σ * B t ω - σ * lam * ∫ s in Iic t, Real.exp (-lam * (t - s)) * B s ω := rfl

/-- **Pathwise 1D bridge**: `fouOneSided1D σ lam 0 B t ω = Xbar_t - exp (-lam * t) * Xbar_0`. -/
theorem fouOneSided1D_zero_eq_stationary_sub {Ω : Type*} (σ lam : ℝ) {B : ℝ → Ω → ℝ} {ω : Ω}
    (hB_cont : Continuous (fun s ↦ B s ω)) (hB0 : B 0 ω = 0)
    (hint0 : IntegrableOn (fun s ↦ Real.exp (lam * s) * B s ω) (Iic 0)) {t : ℝ} (ht : 0 ≤ t) :
    fouOneSided1D σ lam 0 B t ω =
      fouStationary1D σ lam B t ω - Real.exp (-lam * t) * fouStationary1D σ lam B 0 ω := by
  have hint_neg : IntegrableOn (fun s ↦ Real.exp (-lam * (t - s)) * B s ω) (Iic 0) :=
    (hint0.const_mul (Real.exp (-lam * t))).congr
      (.of_forall fun s ↦ by dsimp only; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring)
  have hint_Ioc : IntegrableOn (fun s ↦ Real.exp (-lam * (t - s)) * B s ω) (Ioc 0 t) :=
    (((Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).mul hB_cont).continuousOn
      |>.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hsplit : (∫ s in Iic t, Real.exp (-lam * (t - s)) * B s ω) =
      (∫ s in Iic 0, Real.exp (-lam * (t - s)) * B s ω) +
        (∫ s in Ioc 0 t, Real.exp (-lam * (t - s)) * B s ω) := by
    rw [← Iic_union_Ioc_eq_Iic ht,
      setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hint_neg hint_Ioc]
  have hfactor : (∫ s in Iic 0, Real.exp (-lam * (t - s)) * B s ω) =
      Real.exp (-lam * t) * ∫ s in Iic 0, Real.exp (-lam * (0 - s)) * B s ω := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [fouOneSided1D_apply, fouStationary1D_apply, fouStationary1D_apply,
    intervalIntegral.integral_of_le ht, hsplit, hfactor, hB0]; ring

/-- Almost-sure simultaneous 1D bridge `X_t = Xbar_t - exp (-lam * t) * Xbar_0` for all `t ≥ 0`. -/
theorem IsTwoSidedFBM.ae_fouOneSided1D_zero_eq_stationary_sub {Ω : Type*} [MeasurableSpace Ω]
    {H : ℝ} {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t →
      fouOneSided1D σ lam 0 B t ω =
        fouStationary1D σ lam B t ω - Real.exp (-lam * t) * fouStationary1D σ lam B 0 ω := by
  filter_upwards [hB.ae_integrableOn_exp_mul_abs_Iic hlam] with ω hω t ht
  exact fouOneSided1D_zero_eq_stationary_sub σ lam (hB.continuous_paths ω) (hB.eval_zero ω)
    (hω.mono' (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hB.continuous_paths ω)).aestronglyMeasurable) (by
        filter_upwards [ae_restrict_mem measurableSet_Iic] with s _
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)])) ht

/-- Pathwise `d`-dimensional stationary fractional Ornstein–Uhlenbeck process. -/
noncomputable def fouStationary {Ω : Type*} {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ → Ω → (Fin d → ℝ)) (t : ℝ) (ω : Ω) : Fin d → ℝ :=
  S.mulVec (B t ω) -
    ∫ s in Iic t, (Γ * NormedSpace.exp (-(t - s) • Γ) * S).mulVec (B s ω)

theorem fouStationary_def {Ω : Type*} {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ → Ω → (Fin d → ℝ)) :
    fouStationary Γ S B = fun t ω ↦ S.mulVec (B t ω) -
      ∫ s in Iic t, (Γ * NormedSpace.exp (-(t - s) • Γ) * S).mulVec (B s ω) := rfl

@[grind =]
theorem fouStationary_apply {Ω : Type*} {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ → Ω → (Fin d → ℝ)) (t : ℝ) (ω : Ω) :
    fouStationary Γ S B t ω = S.mulVec (B t ω) -
      ∫ s in Iic t, (Γ * NormedSpace.exp (-(t - s) • Γ) * S).mulVec (B s ω) := rfl

/-- **Pathwise `d`-dimensional bridge**: `fouProcess Γ S 0 B t ω = Xbar_t - exp (-t • Γ) Xbar_0`. -/
theorem fouProcess_zero_eq_stationary_sub {Ω : Type*} {d : ℕ} (Γ S : Matrix (Fin d) (Fin d) ℝ)
    {B : ℝ → Ω → (Fin d → ℝ)} {ω : Ω} (hB_cont : Continuous (fun s ↦ B s ω)) (hB0 : B 0 ω = 0)
    (hint0 : IntegrableOn (fun s ↦ (Γ * NormedSpace.exp (s • Γ) * S).mulVec (B s ω)) (Iic 0))
    {t : ℝ} (ht : 0 ≤ t) :
    fouProcess Γ S 0 B t ω =
      fouStationary Γ S B t ω - (NormedSpace.exp (-t • Γ)).mulVec (fouStationary Γ S B 0 ω) := by
  let L := (Matrix.mulVecLin (NormedSpace.exp (-t • Γ))).toContinuousLinearMap
  have hpt (s : ℝ) : L ((Γ * NormedSpace.exp (s • Γ) * S).mulVec (B s ω)) =
      (Γ * NormedSpace.exp (-(t - s) • Γ) * S).mulVec (B s ω) := by
    change (NormedSpace.exp (-t • Γ)).mulVec _ = _
    rw [Matrix.mulVec_mulVec, ← exp_neg_sub_split Γ S t s]
  have hint_Ioc : IntegrableOn
      (fun s ↦ (Γ * NormedSpace.exp (-(t - s) • Γ) * S).mulVec (B s ω)) (Ioc 0 t) := by
    have hc : Continuous (fun s ↦ (Γ * NormedSpace.exp (-(t - s) • Γ) * S).mulVec (B s ω)) := by
      simpa [show ∀ s : ℝ, -(t - s) = -t + 1 * s by intro s; ring] using
        continuous_fou_integrand Γ S hB_cont (-t) 1
    exact (hc.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hunion : (∫ s in Iic t, (Γ * NormedSpace.exp (-(t - s) • Γ) * S).mulVec (B s ω)) =
      (∫ s in Iic 0, (Γ * NormedSpace.exp (-(t - s) • Γ) * S).mulVec (B s ω)) +
        (∫ s in Ioc 0 t, (Γ * NormedSpace.exp (-(t - s) • Γ) * S).mulVec (B s ω)) := by
    rw [← Iic_union_Ioc_eq_Iic ht, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      ((L.integrable_comp hint0).congr (.of_forall hpt)) hint_Ioc]
  have hfactor : (∫ s in Iic 0, (Γ * NormedSpace.exp (-(t - s) • Γ) * S).mulVec (B s ω)) =
      (NormedSpace.exp (-t • Γ)).mulVec
        (∫ s in Iic 0, (Γ * NormedSpace.exp (-(0 - s) • Γ) * S).mulVec (B s ω)) := by
    have h0 : (∫ s in Iic (0 : ℝ), (Γ * NormedSpace.exp (-(0 - s) • Γ) * S).mulVec (B s ω)) =
        ∫ s in Iic (0 : ℝ), (Γ * NormedSpace.exp (s • Γ) * S).mulVec (B s ω) :=
      setIntegral_congr_fun measurableSet_Iic fun _ _ ↦ by simp
    rw [setIntegral_congr_fun measurableSet_Iic fun s _ ↦ (hpt s).symm, L.integral_comp_comm hint0,
      h0]; rfl
  ext i
  simp only [fouProcess_apply, fouStationary_apply, intervalIntegral.integral_of_le ht,
    hunion, hfactor, hB0, Matrix.mulVec_zero, zero_add, zero_sub, Matrix.mulVec_neg,
    Pi.sub_apply, Pi.add_apply, Pi.neg_apply]; ring

/-! ### 3. Orthogonal Equivariance, Diagonal Decoupling, and `d`-Dimensional Bridge -/

private def orthogonalMulVecEquiv {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ} (hU : U * Uᵀ = 1) :
    (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ) where
  toLinearEquiv :=
    { toFun := U.mulVec, invFun := Uᵀ.mulVec
      map_add' := Matrix.mulVec_add U
      map_smul' := fun r v ↦ by simp [Matrix.mulVec_smul]
      left_inv := fun v ↦ by
        rw [Matrix.mulVec_mulVec, (Matrix.mul_eq_one_comm_of_equiv (.refl _)).mp hU,
          Matrix.one_mulVec]
      right_inv := fun v ↦ by rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec] }
  continuous_toFun := (Matrix.mulVecLin U).toContinuousLinearMap.continuous
  continuous_invFun := (Matrix.mulVecLin Uᵀ).toContinuousLinearMap.continuous

private lemma exp_smul_orthogonal_conj {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ)
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U * Uᵀ = 1) (r : ℝ) :
    NormedSpace.exp (r • (U * Γ * Uᵀ)) = U * NormedSpace.exp (r • Γ) * Uᵀ := by
  let u : (Matrix (Fin d) (Fin d) ℝ)ˣ :=
    ⟨U, Uᵀ, hU, (Matrix.mul_eq_one_comm_of_equiv (.refl _)).mp hU⟩
  have hc := Matrix.exp_units_conj u (r • Γ)
  change NormedSpace.exp (U * (r • Γ) * Uᵀ) = U * NormedSpace.exp (r • Γ) * Uᵀ at hc
  rwa [Matrix.mul_smul, Matrix.smul_mul] at hc

private lemma fou_kernel_orthogonal_mulVec {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ) (σ r : ℝ)
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U * Uᵀ = 1) (v : Fin d → ℝ) :
    ((U * Γ * Uᵀ) * NormedSpace.exp (r • (U * Γ * Uᵀ)) * (σ • 1)).mulVec (U.mulVec v) =
      U.mulVec ((Γ * NormedSpace.exp (r • Γ) * (σ • 1)).mulVec v) := by
  have hUt : Uᵀ * U = 1 := (Matrix.mul_eq_one_comm_of_equiv (.refl _)).mp hU
  rw [exp_smul_orthogonal_conj Γ hU r, Matrix.mulVec_mulVec]
  have hmat : (U * Γ * Uᵀ) * (U * NormedSpace.exp (r • Γ) * Uᵀ) *
      (σ • (1 : Matrix (Fin d) (Fin d) ℝ)) * U =
      U * (Γ * NormedSpace.exp (r • Γ) * (σ • 1)) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
    rw [hUt, Matrix.mul_one, ← Matrix.mul_assoc Uᵀ U, hUt, Matrix.one_mul]
  rw [hmat, ← Matrix.mulVec_mulVec]

/-- **Orthogonal equivariance of `fouProcess`** for scalar noise `S = σ • 1`. -/
theorem mulVec_fouProcess_orthogonal {Ω : Type*} {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (x₀ : Fin d → ℝ) (B : ℝ → Ω → (Fin d → ℝ)) {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U * Uᵀ = 1) (t : ℝ) (ω : Ω) :
    U.mulVec (fouProcess Γ (σ • 1) x₀ B t ω) =
      fouProcess (U * Γ * Uᵀ) (σ • 1) (U.mulVec x₀) (fun s ω' ↦ U.mulVec (B s ω')) t ω := by
  have hUt : Uᵀ * U = 1 := (Matrix.mul_eq_one_comm_of_equiv (.refl _)).mp hU
  let L := orthogonalMulVecEquiv hU
  change L (fouProcess Γ (σ • 1) x₀ B t ω) = _
  rw [fouProcess_apply, fouProcess_apply, map_sub, map_add, ← L.intervalIntegral_comp_comm]
  have h1 : L ((NormedSpace.exp (-t • Γ)).mulVec x₀) =
      (NormedSpace.exp (-t • (U * Γ * Uᵀ))).mulVec (U.mulVec x₀) := by
    change U.mulVec ((NormedSpace.exp (-t • Γ)).mulVec x₀) = _
    rw [exp_smul_orthogonal_conj Γ hU (-t), Matrix.mulVec_mulVec x₀ U,
      Matrix.mulVec_mulVec x₀ (U * NormedSpace.exp (-t • Γ) * Uᵀ) U,
      Matrix.mul_assoc, hUt, Matrix.mul_one]
  have h2 : L ((σ • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec (B t ω)) =
      (σ • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec (U.mulVec (B t ω)) := by
    change U.mulVec _ = _; simp [Matrix.smul_mulVec, Matrix.mulVec_smul]
  rw [h1, h2]
  congr 1
  exact intervalIntegral.integral_congr fun s _ ↦
    (fou_kernel_orthogonal_mulVec Γ σ (-(t - s)) hU (B s ω)).symm

/-- **Orthogonal equivariance of `fouStationary`** for scalar noise `S = σ • 1`. -/
theorem mulVec_fouStationary_orthogonal {Ω : Type*} {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (B : ℝ → Ω → (Fin d → ℝ)) {U : Matrix (Fin d) (Fin d) ℝ} (hU : U * Uᵀ = 1) (t : ℝ) (ω : Ω) :
    U.mulVec (fouStationary Γ (σ • 1) B t ω) =
      fouStationary (U * Γ * Uᵀ) (σ • 1) (fun s ω' ↦ U.mulVec (B s ω')) t ω := by
  let L := orthogonalMulVecEquiv hU
  change L (fouStationary Γ (σ • 1) B t ω) = _
  rw [fouStationary_apply, fouStationary_apply, map_sub, ← L.integral_comp_comm]
  have h1 : L ((σ • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec (B t ω)) =
      (σ • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec (U.mulVec (B t ω)) := by
    change U.mulVec _ = _; simp [Matrix.smul_mulVec, Matrix.mulVec_smul]
  rw [h1]
  congr 1
  exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦
    (fou_kernel_orthogonal_mulVec Γ σ (-(t - s)) hU (B s ω)).symm

private lemma exp_smul_diagonal {d : ℕ} (lam : Fin d → ℝ) (r : ℝ) :
    NormedSpace.exp (r • Matrix.diagonal lam) =
      Matrix.diagonal (fun i ↦ Real.exp (r * lam i)) := by
  have hd : r • Matrix.diagonal lam = Matrix.diagonal (fun i ↦ r * lam i) := by
    ext i j; simp [Matrix.diagonal_apply, mul_ite]
  rw [hd, Matrix.exp_diagonal]; simp [Pi.exp_def, Real.exp_eq_exp_ℝ]

private lemma fou_kernel_diagonal_mulVec_apply {d : ℕ} (lam : Fin d → ℝ) (σ t s : ℝ)
    (v : Fin d → ℝ) (i : Fin d) :
    (Matrix.diagonal lam * NormedSpace.exp (-(t - s) • Matrix.diagonal lam) *
      (σ • 1)).mulVec v i =
      (σ * lam i) * (Real.exp (-lam i * (t - s)) * v i) := by
  rw [exp_smul_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
    Matrix.smul_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [show -(t - s) * lam i = -lam i * (t - s) by ring]; ring

/-- **Diagonal decoupling of `fouProcess`**: when `Γ = Matrix.diagonal lam` and `S = σ • 1`, each
coordinate `i` of `fouProcess` reduces to `fouOneSided1D σ (lam i) (x₀ i)`. -/
theorem fouProcess_diagonal_apply {Ω : Type*} {d : ℕ} (lam : Fin d → ℝ) (σ : ℝ) (x₀ : Fin d → ℝ)
    {B : ℝ → Ω → (Fin d → ℝ)} {ω : Ω} (hB_cont : Continuous (fun s ↦ B s ω)) (t : ℝ) (i : Fin d) :
    fouProcess (Matrix.diagonal lam) (σ • 1) x₀ B t ω i =
      fouOneSided1D σ (lam i) (x₀ i) (fun s ω' ↦ B s ω' i) t ω := by
  have hfc : Continuous (fun s ↦ (Matrix.diagonal lam *
      NormedSpace.exp (-(t - s) • Matrix.diagonal lam) * (σ • 1)).mulVec (B s ω)) := by
    simpa [show ∀ s : ℝ, -(t - s) = -t + 1 * s by intro s; ring] using
      continuous_fou_integrand (Matrix.diagonal lam) (σ • 1) hB_cont (-t) 1
  rw [fouProcess_apply, fouOneSided1D_apply, Pi.sub_apply, Pi.add_apply,
    intervalIntegral_apply_fin hfc 0 t i, exp_smul_diagonal, Matrix.smul_mulVec,
    Matrix.one_mulVec, ← intervalIntegral.integral_const_mul]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    show -t * lam i = -lam i * t by ring]
  congr 1; exact intervalIntegral.integral_congr fun s _ ↦
    fou_kernel_diagonal_mulVec_apply lam σ t s (B s ω) i

/-- **Pathwise integral SDE for `fouOneSided1D`**: `X_t = x₀ - lam * ∫_0^t X_s ds + σ * B_t`. -/
theorem fouOneSided1D_integral_sde {Ω : Type*} (σ lam x₀ : ℝ) {B : ℝ → Ω → ℝ} {ω : Ω}
    (hB_cont : Continuous (fun t ↦ B t ω)) (t : ℝ) :
    fouOneSided1D σ lam x₀ B t ω =
      x₀ - lam * (∫ s in (0 : ℝ)..t, fouOneSided1D σ lam x₀ B s ω) + σ * B t ω := by
  let Γ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ lam
  let B' : ℝ → Ω → (Fin 1 → ℝ) := fun r ω' _ ↦ B r ω'
  have hB' : Continuous (fun s ↦ B' s ω) := continuous_pi fun _ ↦ hB_cont
  have hbr (u : ℝ) : fouProcess Γ (σ • 1) (fun _ ↦ x₀) B' u ω 0 = fouOneSided1D σ lam x₀ B u ω :=
    fouProcess_diagonal_apply (fun _ ↦ lam) σ (fun _ ↦ x₀) hB' u 0
  have hsde := congrFun (fouProcess_integral_sde Γ (σ • 1) (fun _ ↦ x₀) hB' t) 0
  rw [Pi.add_apply, Pi.sub_apply, intervalIntegral_apply_fin
    (f := fun s ↦ Γ.mulVec (fouProcess Γ (σ • 1) (fun _ ↦ x₀) B' s ω))
    ((Matrix.mulVecLin Γ).toContinuousLinearMap.continuous.comp
      (continuous_fouProcess Γ (σ • 1) _ hB')) 0 t 0, Matrix.smul_mulVec, Matrix.one_mulVec] at hsde
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    Matrix.diagonal_apply, ↓reduceIte, Γ, B', hbr] at hsde
  rwa [intervalIntegral.integral_const_mul] at hsde

/-- **Diagonal decoupling of `fouStationary`**: when `Γ = Matrix.diagonal lam` and `S = σ • 1`,
each coordinate `i` of `fouStationary` reduces to `fouStationary1D σ (lam i)` whenever every
coordinate kernel is integrable on `Set.Iic t`. -/
theorem fouStationary_diagonal_apply {Ω : Type*} {d : ℕ} (lam : Fin d → ℝ) (σ : ℝ)
    {B : ℝ → Ω → (Fin d → ℝ)} {t : ℝ} {ω : Ω}
    (hint : ∀ j : Fin d, IntegrableOn (fun s ↦ Real.exp (-lam j * (t - s)) * B s ω j) (Iic t))
    (i : Fin d) :
    fouStationary (Matrix.diagonal lam) (σ • 1) B t ω i =
      fouStationary1D σ (lam i) (fun s ω' ↦ B s ω' i) t ω := by
  have hcoord (j : Fin d) : Integrable (fun s ↦
      (Matrix.diagonal lam * NormedSpace.exp (-(t - s) • Matrix.diagonal lam) *
        (σ • 1)).mulVec (B s ω) j) (volume.restrict (Iic t)) :=
    ((hint j).const_mul (σ * lam j)).congr
      (.of_forall fun s ↦ (fou_kernel_diagonal_mulVec_apply lam σ t s (B s ω) j).symm)
  rw [fouStationary_apply, fouStationary1D_apply, Pi.sub_apply,
    MeasureTheory.eval_integral hcoord i]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1
  exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦
    fou_kernel_diagonal_mulVec_apply lam σ t s (B s ω) i

private lemma orthogonal_conj_eigenvalues {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℝ}
    (hH : Γ.IsHermitian) :
    let U : Matrix (Fin d) (Fin d) ℝ := ((hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ))ᵀ
    U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ U * Γ * Uᵀ = Matrix.diagonal hH.eigenvalues := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  · simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  · simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using
      hH.conjStarAlgAut_star_eigenvectorUnitary

/-- Orthogonal spectral diagonalization of a real symmetric `d × d` matrix. -/
theorem exists_orthogonal_conj_diagonal_of_isSymm {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℝ}
    (hΓ : Γ.IsSymm) :
    ∃ (U : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ),
      U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ U * Γ * Uᵀ = Matrix.diagonal lam :=
  let hH := Matrix.isHermitian_iff_isSymm.mpr hΓ
  ⟨_, hH.eigenvalues, orthogonal_conj_eigenvalues hH⟩

/-- Orthogonal spectral diagonalization of a symmetric positive-definite `d × d` real matrix with
strictly positive eigenvalues. -/
theorem exists_orthogonal_conj_diagonal_of_posDef {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℝ}
    (hΓ : Γ.PosDef) :
    ∃ (U : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ),
      U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ U * Γ * Uᵀ = Matrix.diagonal lam ∧ ∀ i : Fin d, 0 < lam i := by
  obtain ⟨h1, h2, h3⟩ := orthogonal_conj_eigenvalues hΓ.isHermitian
  exact ⟨_, hΓ.1.eigenvalues, h1, h2, h3, hΓ.eigenvalues_pos⟩

/-- Simultaneous almost-sure integrability of the `d`-dimensional stationary fOU integrand on
`Set.Iic t` for symmetric positive-definite drift `Γ` and scalar volatility `σ • 1`. -/
theorem IsMultiDimTwoSidedFBM.ae_integrableOn_fouStationary_Iic {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {H : ℝ} {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P) {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef) (σ : ℝ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ,
      IntegrableOn (fun s ↦ (Γ * NormedSpace.exp (-(t - s) • Γ) * (σ • 1)).mulVec (B s ω))
        (Iic t) := by
  obtain ⟨U, lam, hU, _, hdiag, hlam⟩ := exists_orthogonal_conj_diagonal_of_posDef hΓ
  let B' : ℝ → Ω → (Fin d → ℝ) := fun s ω ↦ U.mulVec (B s ω)
  have hB' : IsMultiDimTwoSidedFBM d H B' P := hB.mulVec_orthogonal hU
  let L := orthogonalMulVecEquiv hU
  filter_upwards [ae_all_iff.mpr fun j : Fin d ↦
    (hB'.coord j).ae_integrableOn_exp_mul_Iic (hlam j)] with ω hω t
  have hrot : IntegrableOn
      (fun s ↦ (Matrix.diagonal lam * NormedSpace.exp (-(t - s) • Matrix.diagonal lam) *
        (σ • 1)).mulVec (B' s ω)) (Iic t) :=
    MeasureTheory.integrable_pi_iff.mpr fun j ↦
      (((hω j t).const_mul (σ * lam j)).congr
        (.of_forall fun s ↦ (fou_kernel_diagonal_mulVec_apply lam σ t s (B' s ω) j).symm))
  refine (L.symm.toContinuousLinearMap.integrable_comp hrot).congr (.of_forall fun s ↦ ?_)
  have hpt := fou_kernel_orthogonal_mulVec Γ σ (-(t - s)) hU (B s ω)
  rw [hdiag] at hpt
  change L.symm ((Matrix.diagonal lam * NormedSpace.exp (-(t - s) • Matrix.diagonal lam) *
    (σ • 1)).mulVec (U.mulVec (B s ω))) = _
  rw [hpt]; exact L.symm_apply_apply _

/-- **Almost-sure `d`-dimensional bridge**: for symmetric positive-definite drift `Γ` and scalar
volatility `σ • 1`, `fouProcess Γ (σ • 1) 0 B t ω = Xbar_t - exp (-t • Γ) Xbar_0` holds `P`-almost
surely simultaneously for all `t ≥ 0`. -/
theorem IsMultiDimTwoSidedFBM.ae_fouProcess_zero_eq_stationary_sub {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {H : ℝ} {B : ℝ → Ω → (Fin d → ℝ)} {P : Measure Ω}
    (hB : IsMultiDimTwoSidedFBM d H B P) {Γ : Matrix (Fin d) (Fin d) ℝ} (hΓ : Γ.PosDef) (σ : ℝ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t →
      fouProcess Γ (σ • 1) 0 B t ω =
        fouStationary Γ (σ • 1) B t ω -
          (NormedSpace.exp (-t • Γ)).mulVec (fouStationary Γ (σ • 1) B 0 ω) := by
  filter_upwards [hB.ae_integrableOn_fouStationary_Iic hΓ σ] with ω hω t ht
  exact fouProcess_zero_eq_stationary_sub Γ (σ • 1) (hB.continuous_paths ω) (hB.eval_zero ω)
    ((hω 0).congr (.of_forall fun s ↦ by simp)) ht

/-! ### 4. Gaussian Process Laws and Expectation of 1D fOU Processes -/

private lemma hasGaussianLaw_centered_of_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hXg : ∀ n, HasGaussianLaw (X n) P) (hXm : ∀ n, P[X n] = 0) (hY : AEMeasurable Y P)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Y ω))) : HasGaussianLaw Y P := by
  have hchar (t : ℝ) : Tendsto (fun n ↦ charFun (P.map (X n)) t) atTop
      (𝓝 (charFun (P.map Y) t)) := by
    simp_rw [charFun_apply_real]
    have hr {Z : Ω → ℝ} (hZ : AEMeasurable Z P) :
        ∫ x, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂(P.map Z) =
          ∫ ω, Complex.exp ((t * Z ω : ℝ) * Complex.I) ∂P := by
      rw [integral_map hZ (by fun_prop)]
      exact integral_congr_ae (.of_forall fun _ ↦ by push_cast; rfl)
    rw [hr hY]; simp_rw [fun n ↦ hr (hXg n).aemeasurable]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable
        |>.comp_aemeasurable (hXg n).aemeasurable)
      (integrable_const 1) (fun _ ↦ .of_forall fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I]) ?_
    filter_upwards [hae] with ω hω
    exact (Complex.continuous_exp.tendsto _).comp
      (((Complex.continuous_ofReal.tendsto _).comp (hω.const_mul t)).mul_const Complex.I)
  have hcf_n (n : ℕ) (t : ℝ) :
      charFun (P.map (X n)) t = Complex.exp ((-(Var[X n; P] * t ^ 2 / 2) : ℝ) : ℂ) := by
    rw [(hXg n).charFun_map_eq t]
    have hfn : (fun ω ↦ ⟪t, X n ω⟫) = fun ω ↦ t * X n ω := funext fun _ ↦ by
      rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [show ∫ ω, ⟪t, X n ω⟫ ∂P = 0 by rw [hfn, integral_const_mul, hXm n, mul_zero],
      show Var[fun ω ↦ ⟪t, X n ω⟫; P] = t ^ 2 * Var[X n; P] by rw [hfn, variance_const_mul]]
    congr 1; push_cast; ring
  have hprobY : IsProbabilityMeasure (P.map Y) := ⟨by
    rw [Measure.map_apply_of_aemeasurable hY MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  obtain ⟨δ, hδ0, hδ_pos⟩ : ∃ δ > 0, 0 < ‖charFun (P.map Y) δ‖ := by
    have hmem : {t : ℝ | 0 < ‖charFun (P.map Y) t‖} ∈ 𝓝 (0 : ℝ) :=
      (continuous_norm.comp continuous_charFun).continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (by simp))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
    exact ⟨ε / 2, half_pos hε, hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)⟩
  set v : ℝ := -(2 / δ ^ 2) * Real.log ‖charFun (P.map Y) δ‖
  have hv_lim : Tendsto (fun n ↦ Var[X n; P]) atTop (𝓝 v) := by
    have hnorm : Tendsto (fun n ↦ Real.exp (-(Var[X n; P] * δ ^ 2 / 2))) atTop
        (𝓝 ‖charFun (P.map Y) δ‖) :=
      (hchar δ).norm.congr fun n ↦ by rw [hcf_n n δ, Complex.norm_exp, Complex.ofReal_re]
    refine (((Real.continuousAt_log hδ_pos.ne').tendsto.comp hnorm).const_mul
      (-(2 / δ ^ 2))).congr fun n ↦ ?_
    dsimp only [Function.comp_def]; rw [Real.log_exp]; field_simp [hδ0.ne']
  have hmap_eq : P.map Y = gaussianReal 0 v.toNNReal := by
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    rw [charFun_gaussianReal,
      Real.coe_toNNReal v (ge_of_tendsto' hv_lim fun _ ↦ variance_nonneg _ _)]
    have hlim : Tendsto (fun n ↦ Complex.exp ((-(Var[X n; P] * t ^ 2 / 2) : ℝ) : ℂ)) atTop
        (𝓝 (Complex.exp ((-(v * t ^ 2 / 2) : ℝ) : ℂ))) :=
      (Complex.continuous_exp.comp Complex.continuous_ofReal).tendsto _ |>.comp
        (((hv_lim.mul_const (t ^ 2)).div_const 2).neg)
    rw [tendsto_nhds_unique ((hchar t).congr fun n ↦ hcf_n n t) hlim]; congr 1; push_cast; ring
  exact (HasLaw.mk hY hmap_eq).hasGaussianLaw

private lemma isGaussianProcess_centered_of_tendsto_ae {Ω T : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → T → Ω → ℝ} {Y : T → Ω → ℝ}
    (hXg : ∀ n, IsGaussianProcess (X n) P) (hXm : ∀ n t, P[X n t] = 0)
    (hYm : ∀ t, Measurable (Y t))
    (hae : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n t ω) atTop (𝓝 (Y t ω))) :
    IsGaussianProcess Y P := by
  classical
  refine ⟨fun I ↦ ?_⟩
  have hY_m : Measurable (fun ω ↦ I.restrict (Y · ω)) := measurable_pi_iff.mpr fun i ↦ hYm i.1
  refine ⟨hY_m.aemeasurable, isGaussian_of_isGaussian_map fun L ↦ ?_⟩
  have hL_eval (f : I → ℝ) : L f = ∑ i : I, L (Pi.single i 1) * f i := by
    conv_lhs => rw [show f = ∑ i : I, f i • Pi.single (M := fun _ : I ↦ ℝ) i 1 by
      ext j; simp [Finset.sum_apply, Pi.single_apply], map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  let Zn (n : ℕ) (ω : Ω) : ℝ := ∑ i : I, L (Pi.single i 1) * X n i.1 ω
  let Z (ω : Ω) : ℝ := ∑ i : I, L (Pi.single i 1) * Y i.1 ω
  have hZn_g (n : ℕ) : HasGaussianLaw (Zn n) P := by
    rw [show Zn n = fun ω ↦ L (I.restrict (X n · ω)) from funext fun _ ↦ (hL_eval _).symm]
    exact ((hXg n).hasGaussianLaw I).map L
  have hZn_m (n : ℕ) : P[Zn n] = 0 := by
    rw [integral_finsetSum _ fun i _ ↦ ((hXg n).hasGaussianLaw_eval i.1).integrable.const_mul _]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hXm n i.1, mul_zero]
  have hZ_m : Measurable Z := by
    rw [show Z = L ∘ fun ω ↦ I.restrict (Y · ω) from funext fun _ ↦ (hL_eval _).symm]
    exact L.continuous.measurable.comp hY_m
  have hZg := hasGaussianLaw_centered_of_tendsto_ae hZn_g hZn_m hZ_m.aemeasurable (by
    filter_upwards [ae_all_iff.mpr fun i : I ↦ hae i.1] with ω hω
    exact tendsto_finsetSum _ fun i _ ↦ (hω i).const_mul _)
  rw [Measure.map_map L.continuous.measurable hY_m,
    show L ∘ (fun ω ↦ I.restrict (Y · ω)) = Z from funext fun _ ↦ hL_eval _]
  exact hZg.isGaussian_map

private lemma IsTwoSidedFBM.isGaussianProcess_exp_interval_fou {Ω : Type*} [MeasurableSpace Ω]
    {H : ℝ} {B : ℝ → Ω → ℝ} {P : Measure Ω} (hB : IsTwoSidedFBM H B P) (σ lam : ℝ)
    (a : ℝ → ℝ) :
    IsGaussianProcess (fun t ω ↦ σ * B t ω - σ * lam *
      ∫ s in (a t)..t, Real.exp (-lam * (t - s)) * B s ω) P := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let lo (t : ℝ) : ℝ := min (a t) t
  let hi (t : ℝ) : ℝ := max (a t) t
  let sgn (t : ℝ) : ℝ := if a t ≤ t then 1 else -1
  let X (n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
    σ * B t ω - σ * lam * (sgn t * (((hi t - lo t) / (n : ℝ)) *
      ∑ j ∈ Finset.range n,
        Real.exp (-lam * (t - (lo t + (j : ℝ) * ((hi t - lo t) / (n : ℝ))))) *
          B (lo t + (j : ℝ) * ((hi t - lo t) / (n : ℝ))) ω))
  have hXg (n : ℕ) : IsGaussianProcess (X n) P := by
    classical
    refine hB.isGaussianProcess.of_isGaussianProcess fun t ↦ ?_
    let hstep : ℝ := (hi t - lo t) / (n : ℝ)
    let pts : Finset ℝ := insert t ((Finset.range n).image fun j : ℕ ↦ lo t + (j : ℝ) * hstep)
    refine ⟨pts, LinearMap.toContinuousLinearMap
      { toFun := fun f ↦ σ * f ⟨t, Finset.mem_insert_self _ _⟩ - σ * lam * (sgn t * (hstep *
          ∑ j ∈ (Finset.range n).attach, Real.exp (-lam * (t - (lo t + (j.1 : ℝ) * hstep))) *
            f ⟨lo t + (j.1 : ℝ) * hstep, Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨j.1, j.2, rfl⟩)⟩))
        map_add' := fun f g ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
        map_smul' := fun r f ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm _ r,
            ← Finset.mul_sum]; ring },
      fun ω ↦ by
        have hsum_att := Finset.sum_attach (Finset.range n) fun j : ℕ ↦
          Real.exp (-lam * (t - (lo t + (j : ℝ) * hstep))) * B (lo t + (j : ℝ) * hstep) ω
        simp only [X, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          Finset.restrict_def, hsum_att, hstep]⟩
  have hXm (n : ℕ) (t : ℝ) : P[X n t] = 0 := by
    have hsi : Integrable (fun ω ↦ ∑ j ∈ Finset.range n,
        Real.exp (-lam * (t - (lo t + (j : ℝ) * ((hi t - lo t) / (n : ℝ))))) *
          B (lo t + (j : ℝ) * ((hi t - lo t) / (n : ℝ))) ω) P :=
      integrable_finsetSum _ fun _ _ ↦ (hB.integrable_eval _).const_mul _
    rw [integral_sub ((hB.integrable_eval t).const_mul σ)
        (((hsi.const_mul _).const_mul _).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      hB.integral_eval t,
      integral_finsetSum _ fun _ _ ↦ (hB.integrable_eval _).const_mul _,
      Finset.sum_eq_zero fun _ _ ↦ by rw [integral_const_mul, hB.integral_eval, mul_zero]]; ring
  have hlim (t : ℝ) (ω : Ω) : Tendsto (fun n ↦ X n t ω) atTop
      (𝓝 (σ * B t ω - σ * lam * ∫ s in (a t)..t, Real.exp (-lam * (t - s)) * B s ω)) := by
    have hc : Continuous (fun s ↦ Real.exp (-lam * (t - s)) * B s ω) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
        (hB.continuous_paths ω)
    have hr := (tendsto_riemannSum_left_Icc (min_le_max (a := a t) (b := t)) hc.continuousOn)
      |>.const_mul (sgn t)
    have heq : sgn t * ∫ s in lo t..hi t, Real.exp (-lam * (t - s)) * B s ω =
        ∫ s in (a t)..t, Real.exp (-lam * (t - s)) * B s ω := by
      rcases le_or_gt (a t) t with hle | hlt
      · simp [sgn, lo, hi, hle]
      · simp only [sgn, lo, hi, not_le.mpr hlt, ↓reduceIte, min_eq_right hlt.le,
          max_eq_left hlt.le, neg_one_mul]
        rw [intervalIntegral.integral_symm, neg_neg]
    rw [heq] at hr; exact tendsto_const_nhds.sub (hr.const_mul (σ * lam))
  have hYm (t : ℝ) : Measurable (fun ω ↦ σ * B t ω - σ * lam *
      ∫ s in (a t)..t, Real.exp (-lam * (t - s)) * B s ω) :=
    measurable_of_tendsto_metrizable (f := fun n ↦ X n t) (fun n ↦ ((hB.measurable_eval t)
      |>.const_mul σ).sub ((((Finset.measurable_sum _ fun _ _ ↦ (hB.measurable_eval _).const_mul _)
      |>.const_mul _).const_mul _).const_mul _)) (tendsto_pi_nhds.mpr (hlim t))
  exact isGaussianProcess_centered_of_tendsto_ae hXg hXm hYm fun t ↦ .of_forall (hlim t)

namespace IsTwoSidedFBM

variable {Ω : Type*} [MeasurableSpace Ω] {H : ℝ} {B : ℝ → Ω → ℝ} {P : Measure Ω}

/-- **Gaussian process law for 1D one-sided fOU**. -/
theorem isGaussianProcess_fouOneSided1D (hB : IsTwoSidedFBM H B P) (σ lam x₀ : ℝ) :
    IsGaussianProcess (fouOneSided1D σ lam x₀ B) P := by
  refine ⟨fun I ↦ ?_⟩
  let g : Ω → (I → ℝ) := fun ω ↦ I.restrict fun t ↦ σ * B t ω - σ * lam *
    ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * B s ω
  have hI : HasGaussianLaw g P :=
    (hB.isGaussianProcess_exp_interval_fou σ lam (fun _ ↦ 0)).hasGaussianLaw I
  have : IsGaussian (P.map g) := hI.isGaussian_map
  let c : I → ℝ := fun t ↦ Real.exp (-lam * t.1) * x₀
  have hm_add : Measurable (fun x : I → ℝ ↦ x + c) := measurable_id.add_const c
  have hadd : HasGaussianLaw (fun ω ↦ g ω + c) P := ⟨hI.aemeasurable.add_const c, by
    change IsGaussian (P.map ((fun x : I → ℝ ↦ x + c) ∘ g))
    rw [← AEMeasurable.map_map_of_aemeasurable hm_add.aemeasurable hI.aemeasurable]
    exact isGaussian_of_isGaussian_map fun L ↦ by
      rw [Measure.map_map L.continuous.measurable hm_add, show (L ∘ fun x : I → ℝ ↦ x + c) =
        (fun r : ℝ ↦ r + L c) ∘ L from funext fun _ ↦ by simp [map_add],
        ← Measure.map_map (by fun_prop : Measurable fun r : ℝ ↦ r + L c) L.continuous.measurable]
      have hLg : IsGaussian ((P.map g).map L) := inferInstance
      rw [hLg.eq_gaussianReal (.map _ _), gaussianReal_map_add_const]; infer_instance⟩
  exact hadd.congr (.of_forall fun ω ↦ funext fun t ↦ by
    simp only [Pi.add_apply, Finset.restrict_def, fouOneSided1D_apply, g, c]; ring)

/-- **Gaussian process law for 1D stationary fOU**. -/
theorem isGaussianProcess_fouStationary1D (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) : IsGaussianProcess (fouStationary1D σ lam B) P := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hstat_m (t : ℝ) : Measurable (fouStationary1D σ lam B t) := by
    have hg_m : Measurable (Function.uncurry fun s ω ↦ Real.exp (-lam * (t - s)) * B s ω) :=
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_const.sub measurable_fst))).mul hB.measurable_uncurry
    exact ((hB.measurable_eval t).const_mul σ).sub
      (hg_m.stronglyMeasurable.integral_prod_left.measurable.const_mul (σ * lam))
  have hYk_m (k : ℕ) (t : ℝ) : P[fun ω ↦ σ * B t ω - σ * lam *
      ∫ s in (t - ((k : ℝ) + 1))..t, Real.exp (-lam * (t - s)) * B s ω] = 0 := by
    let g : ℝ → Ω → ℝ := fun s ω ↦ Real.exp (-lam * (t - s)) * B s ω
    have hle : t - ((k : ℝ) + 1) ≤ t := by linarith
    have hg_int : Integrable (Function.uncurry g)
        ((volume.restrict (Ioc (t - ((k : ℝ) + 1)) t)).prod P) :=
      (hB.integrable_exp_mul_prod_Iic hlam t).mono_measure
        (Measure.prod_mono (Measure.restrict_mono Set.Ioc_subset_Iic_self le_rfl) le_rfl)
    have hint_g : Integrable (fun ω ↦ ∫ s in (t - ((k : ℝ) + 1))..t, g s ω) P :=
      hg_int.integral_prod_right.congr
        (.of_forall fun _ ↦ (intervalIntegral.integral_of_le hle).symm)
    rw [integral_sub ((hB.integrable_eval t).const_mul σ) (hint_g.const_mul (σ * lam)),
      integral_const_mul, integral_const_mul, hB.integral_eval t,
      show ∫ ω, (∫ s in (t - ((k : ℝ) + 1))..t, g s ω) ∂P = 0 by
        simp_rw [intervalIntegral.integral_of_le hle]; rw [← integral_integral_swap hg_int]
        exact setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦ by
          dsimp only [g]; rw [integral_const_mul, hB.integral_eval s, mul_zero]]; ring
  refine isGaussianProcess_centered_of_tendsto_ae
    (fun k ↦ hB.isGaussianProcess_exp_interval_fou σ lam (fun t ↦ t - ((k : ℝ) + 1)))
    hYk_m hstat_m fun t ↦ ?_
  filter_upwards [hB.ae_integrableOn_exp_mul_Iic hlam] with ω hω
  exact tendsto_const_nhds.sub
    ((intervalIntegral_tendsto_integral_Iic t (hω t) (tendsto_atTop_atBot.mpr fun b ↦
      ⟨⌈t - b⌉₊, fun k hk ↦ by linarith [Nat.le_ceil (t - b), (Nat.cast_le (α := ℝ)).mpr hk]⟩))
      |>.const_mul (σ * lam))

theorem isGaussianProcess_fouStationary1D_nnreal (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) : IsGaussianProcess (fun t : ℝ≥0 ↦ fouStationary1D σ lam B t) P :=
  (hB.isGaussianProcess_fouStationary1D σ hlam).comp_right (fun t : ℝ≥0 ↦ (t : ℝ))

theorem memLp_fouStationary1D (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (t : ℝ) : MemLp (fouStationary1D σ lam B t) 2 P :=
  ((hB.isGaussianProcess_fouStationary1D σ hlam).hasGaussianLaw_eval t).memLp_two

/-- **Zero expectation of `fouStationary1D`**. -/
theorem integral_fouStationary1D (hB : IsTwoSidedFBM H B P) (σ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (t : ℝ) : ∫ ω, fouStationary1D σ lam B t ω ∂P = 0 := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let f : ℝ → Ω → ℝ := fun s ω ↦ Real.exp (-lam * (t - s)) * B s ω
  have hf_int : Integrable (Function.uncurry f) ((volume.restrict (Iic t)).prod P) :=
    hB.integrable_exp_mul_prod_Iic hlam t
  have hint_prod : Integrable (fun ω ↦ ∫ s in Iic t, f s ω) P := hf_int.integral_prod_right
  change ∫ ω, (σ * B t ω - σ * lam * ∫ s in Iic t, f s ω) ∂P = 0
  rw [integral_sub ((hB.integrable_eval t).const_mul σ) (hint_prod.const_mul (σ * lam)),
    integral_const_mul, integral_const_mul, hB.integral_eval t,
    show ∫ ω, (∫ s in Iic t, f s ω) ∂P = 0 by
      rw [← integral_integral_swap hf_int]
      exact setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦ by
        dsimp only [f]; rw [integral_const_mul, hB.integral_eval s, mul_zero]]; ring

end IsTwoSidedFBM

end Papers.arxiv_1803_11039
