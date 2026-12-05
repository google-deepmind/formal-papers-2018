module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Defazio, "On the Curved Geometry of
   Accelerated Optimization", arXiv:1812.04634, https://arxiv.org/abs/1812.04634 (NeurIPS 2019).
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Basic
public import PaperLib.Optimization.Convex.NormedConvexDuality
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_1812_04634.LinearODEDecay
public import Papers.arxiv_1812_04634.PrimalDualAcceleration
public import TauCeti.Analysis.Convex.Conjugate

import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
import PaperLib.Optimization.FirstOrder.BregmanProximal
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Continuous-Time ODE Systems, Dual Geometry, and Spectral Decay Bounds

This module formalizes Section 7, Appendix B, and Appendix C of Aaron Defazio,
*On the Curved Geometry of Accelerated Optimization* (`arXiv:1812.04634`, NeurIPS 2019
camera-ready), under standard Lean axioms:

1. **Section 7 nonlinear ODEs & implicit Euler**: defines `IsProxODE` and `IsAGMODE`, proves
   the dual-coordinate Jacobian equivalence `isAGMODE_iff_inv_hessian` (`g' = (∇²f*(g))⁻¹ f_g`),
   and proves that implicit Euler discretization in `g` with `z` fixed recovers
   `IsInertialProxPointStep` (`IsProxODE` at `τ = 1 / η`) and `IsDualBregmanProxStep` /
   `bregmanAGMStep` (`IsAGMODE` at `α = 1`).
2. **Continuous-time ODE matrices (`proxODEMatrix`, `agmODEMatrix`, `heavyBallODEMatrix`)**:
   connects coupled ODEs to `u' = A *ᵥ (u - u*)`.
3. **Quadratic objective & Hessian eigenvalue bridge**: defines `quadObjCenter` and its conjugate
   `quadConjCenter`, relates `StrongConvexOn` and `TauCeti.IsSmoothWrt` directly to bounds on
   `hH.eigenvalues`, and proves equivalence between `IsProxODE` / `IsAGMODE` on `quadConjCenter`
   and the linear matrix ODEs.
4. **Theorems 1, 3, 4, and 5 (`0 < μ ≤ L`, `α ∈ [0, 1]`)**: proves spectral decay bounds for
   the proximal, AGM, and heavy-ball ODEs across all `0 < μ ≤ L` and `α ∈ [0, 1]` (including
   Jordan blocks via `LinearODEDecay`), plus the quadratic-objective Theorem 1 corollary
   `thm_continuous_time_rates_quad`.
-/

public section

namespace Papers.arxiv_1812_04634

open Set
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Section 7: Nonlinear Proximal & AGM ODEs and Implicit Euler -/

section NonlinearODEs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma isMinOn_univ_iff_grad_zero {φ : E → ℝ} {g x : E}
    (hφ : ConvexOn ℝ Set.univ φ) (hg : HasGradientAt φ g x) :
    IsMinOn φ Set.univ x ↔ g = 0 := by
  constructor
  · intro hmin
    have hloc : IsLocalMin φ x := Filter.Eventually.of_forall fun y ↦ hmin (mem_univ y)
    have hf0 := hloc.hasFDerivAt_eq_zero hg.hasFDerivAt
    exact (InnerProductSpace.toDual ℝ E).injective (hf0.trans (map_zero _).symm)
  · intro hg0 y _
    change φ x ≤ φ y
    have hbreg := Optimization.bregmanDivergence_ge_half_mul_norm_sq
      (strongConvexOn_zero.mpr hφ) (mem_univ y) (mem_univ x) hg.differentiableAt
    rw [hg.hasFDerivAt.bregmanDivergence_eq] at hbreg
    simp only [zero_div, zero_mul, hg0, map_zero, zero_apply, sub_zero] at hbreg
    linarith

omit [CompleteSpace E] in
private lemma convexOn_sub_inner {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (v : E) :
    ConvexOn ℝ Set.univ (fun z ↦ f z - ⟪z, v⟫_ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hconv := hf.2 (mem_univ x) (mem_univ y) ha hb hab
  have hlin : ⟪a • x + b • y, v⟫_ℝ = a * ⟪x, v⟫_ℝ + b * ⟪y, v⟫_ℝ := by
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real]
  simp only [smul_eq_mul] at hconv ⊢; linarith

private lemma hasGradientAt_inner_left (v x : E) :
    HasGradientAt (fun w : E ↦ ⟪w, v⟫_ℝ) v x := by
  have hv : (fun w : E ↦ ⟪w, v⟫_ℝ) = innerSL ℝ v := by ext w; exact (real_inner_comm w v).symm
  rw [hv, hasGradientAt_iff_hasFDerivAt]; exact (innerSL ℝ v).hasFDerivAt

omit [CompleteSpace E] in
private lemma convexOn_half_norm_sub {c : ℝ} (hc : 0 ≤ c) (a : E) :
    ConvexOn ℝ Set.univ (fun z : E ↦ c * ‖z - a‖ ^ 2) := by
  have hconv0 : ConvexOn ℝ Set.univ (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) :=
    (Optimization.strongConvexOn_half_norm_sq convex_univ).convexOn (fun _ ↦ by positivity)
  have hshift : ConvexOn ℝ Set.univ (fun z : E ↦ (1 / 2 : ℝ) * ‖z - a‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
    have hlin : (u • x + v • y) - a = u • (x - a) + v • (y - a) := by
      calc (u • x + v • y) - a = (u • x + v • y) - (u + v) • a := by rw [huv, one_smul]
        _ = u • (x - a) + v • (y - a) := by rw [add_smul, smul_sub, smul_sub]; abel
    dsimp only; rw [hlin]; exact hconv0.2 (mem_univ (x - a)) (mem_univ (y - a)) hu hv huv
  convert hshift.smul (by positivity : 0 ≤ 2 * c) using 2 with z; ring

/-- **Section 7 proximal point ODE**:
`g' = -(1 / τ) • (gradient fStar g - z)`, `z' = -(1 / η) • g - (α / η) • g'`. -/
def IsProxODE (fStar : E → ℝ) (η τ α : ℝ) (z g : ℝ → E) : Prop :=
  ∀ t : ℝ,
    HasDerivAt g (-(1 / τ) • (gradient fStar (g t) - z t)) t ∧
    HasDerivAt z (-(1 / η) • g t - (α / η) • deriv g t) t

/-- Definitional unfolding of `IsProxODE`. -/
theorem isProxODE_def (fStar : E → ℝ) (η τ α : ℝ) (z g : ℝ → E) :
    IsProxODE fStar η τ α z g =
      ∀ t : ℝ,
        HasDerivAt g (-(1 / τ) • (gradient fStar (g t) - z t)) t ∧
        HasDerivAt z (-(1 / η) • g t - (α / η) • deriv g t) t := by
  rw [IsProxODE]

/-- Characterization of `IsProxODE`. -/
@[simp]
theorem isProxODE_iff (fStar : E → ℝ) (η τ α : ℝ) (z g : ℝ → E) :
    IsProxODE fStar η τ α z g ↔
      ∀ t : ℝ,
        HasDerivAt g (-(1 / τ) • (gradient fStar (g t) - z t)) t ∧
        HasDerivAt z (-(1 / η) • g t - (α / η) • deriv g t) t :=
  Iff.rfl

/-- **Section 7 AGM ODE**:
`d/dt (gradient fStar (g t)) = -(1 / τ) • (gradient fStar (g t) - z t)`,
`z' = -(1 / η) • g - (α / η) • g'`. -/
def IsAGMODE (fStar : E → ℝ) (η τ α : ℝ) (z g : ℝ → E) : Prop :=
  ∀ t : ℝ,
    HasDerivAt (fun s ↦ gradient fStar (g s)) (-(1 / τ) • (gradient fStar (g t) - z t)) t ∧
    HasDerivAt z (-(1 / η) • g t - (α / η) • deriv g t) t

/-- Definitional unfolding of `IsAGMODE`. -/
theorem isAGMODE_def (fStar : E → ℝ) (η τ α : ℝ) (z g : ℝ → E) :
    IsAGMODE fStar η τ α z g =
      ∀ t : ℝ,
        HasDerivAt (fun s ↦ gradient fStar (g s)) (-(1 / τ) • (gradient fStar (g t) - z t)) t ∧
        HasDerivAt z (-(1 / η) • g t - (α / η) • deriv g t) t := by
  rw [IsAGMODE]

/-- Characterization of `IsAGMODE`. -/
@[simp]
theorem isAGMODE_iff (fStar : E → ℝ) (η τ α : ℝ) (z g : ℝ → E) :
    IsAGMODE fStar η τ α z g ↔
      ∀ t : ℝ,
        HasDerivAt (fun s ↦ gradient fStar (g s)) (-(1 / τ) • (gradient fStar (g t) - z t)) t ∧
        HasDerivAt z (-(1 / η) • g t - (α / η) • deriv g t) t :=
  Iff.rfl

/-- **Dual-coordinate Jacobian identity (Section 7)**: when `gradient fStar` has invertible
Fréchet derivative `Hdual : E ≃L[ℝ] E` at `g t` and `HasDerivAt g g' t`,
`d/dt (gradient fStar (g t)) = fg` holds if and only if `g' = Hdual.symm fg`. -/
theorem hasDerivAt_gradient_comp_iff_inv_hessian {fStar : E → ℝ} {g : ℝ → E} {g' fg : E}
    {t : ℝ} (Hdual : E ≃L[ℝ] E) (hg : HasDerivAt g g' t)
    (hH : HasFDerivAt (gradient fStar) (Hdual : E →L[ℝ] E) (g t)) :
    HasDerivAt (fun s ↦ gradient fStar (g s)) fg t ↔ g' = Hdual.symm fg := by
  have hcomp : HasDerivAt (fun s ↦ gradient fStar (g s)) (Hdual g') t :=
    hH.comp_hasDerivAt t hg
  exact ⟨fun hfg ↦ Hdual.eq_symm_apply.mpr (hcomp.unique hfg),
    fun hg' ↦ by rw [← Hdual.apply_symm_apply fg, ← hg']; exact hcomp⟩

/-- **Change-of-coordinates equivalence for the AGM ODE (Section 7)**: when `gradient fStar` has
invertible dual Hessian `Hdual t : E ≃L[ℝ] E` along `g`, `IsAGMODE fStar η τ α z g` is equivalent
to `g' = (Hdual t).symm (-(1 / τ) • (gradient fStar (g t) - z t))`. -/
theorem isAGMODE_iff_inv_hessian {fStar : E → ℝ} {η τ α : ℝ} {z g g' : ℝ → E}
    (Hdual : ℝ → (E ≃L[ℝ] E)) (hg : ∀ t : ℝ, HasDerivAt g (g' t) t)
    (hH : ∀ t : ℝ, HasFDerivAt (gradient fStar) (Hdual t : E →L[ℝ] E) (g t)) :
    IsAGMODE fStar η τ α z g ↔
      ∀ t : ℝ,
        g' t = (Hdual t).symm (-(1 / τ) • (gradient fStar (g t) - z t)) ∧
        HasDerivAt z (-(1 / η) • g t - (α / η) • deriv g t) t :=
  forall_congr' fun t ↦ and_congr_left fun _ ↦
    hasDerivAt_gradient_comp_iff_inv_hessian (Hdual t) (hg t) (hH t)

/-- **Implicit Euler discretization of `IsProxODE`** in `g` with `zPrev` fixed:
`g - gPrev = -(1 / τ) • (gradient fStar g - zPrev)` and
`z - zPrev = -(1 / η) • g - (α / η) • (g - gPrev)`. -/
def IsProxODEImplicitEulerStep (fStar : E → ℝ) (η τ α : ℝ) (zPrev gPrev g z : E) : Prop :=
  g - gPrev = -(1 / τ) • (gradient fStar g - zPrev) ∧
  z - zPrev = -(1 / η) • g - (α / η) • (g - gPrev)

/-- Definitional unfolding of `IsProxODEImplicitEulerStep`. -/
theorem isProxODEImplicitEulerStep_def (fStar : E → ℝ) (η τ α : ℝ) (zPrev gPrev g z : E) :
    IsProxODEImplicitEulerStep fStar η τ α zPrev gPrev g z =
      (g - gPrev = -(1 / τ) • (gradient fStar g - zPrev) ∧
      z - zPrev = -(1 / η) • g - (α / η) • (g - gPrev)) := by
  rw [IsProxODEImplicitEulerStep]

/-- **Implicit Euler of `IsProxODE` recovers `IsInertialProxPointStep` (Section 7)**: for convex
`fStar` differentiable at `g`, `0 < η`, and `τ = 1 / η`, `IsProxODEImplicitEulerStep` is
equivalent to `IsInertialProxPointStep fStar η α zPrev gPrev g z`. -/
theorem isProxODEImplicitEulerStep_iff_isInertialProxPointStep {fStar : E → ℝ} {η α : ℝ}
    {zPrev gPrev g z : E} (hfStar_conv : ConvexOn ℝ Set.univ fStar)
    (hfStar_diff : DifferentiableAt ℝ fStar g) (hη : 0 < η) :
    IsProxODEImplicitEulerStep fStar η (1 / η) α zPrev gPrev g z ↔
      IsInertialProxPointStep fStar η α zPrev gPrev g z := by
  have hconv : ConvexOn ℝ Set.univ
      (fun w ↦ fStar w - ⟪w, zPrev⟫_ℝ + (1 / (2 * η)) * ‖w - gPrev‖ ^ 2) :=
    (convexOn_sub_inner hfStar_conv zPrev).add (convexOn_half_norm_sub (by positivity) gPrev)
  have hnorm_fd : HasGradientAt (fun w ↦ (1 / (2 * η)) * ‖w - gPrev‖ ^ 2)
      ((1 / η) • (g - gPrev)) g := by
    have hsub : HasFDerivAt (fun w ↦ w - gPrev) (ContinuousLinearMap.id ℝ E) g :=
      (hasFDerivAt_id g).sub_const gPrev
    have hnorm : HasGradientAt (fun w ↦ ‖w - gPrev‖ ^ 2) ((2 : ℝ) • (g - gPrev)) g := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hsub.norm_sq using 1
      ext v; simp [two_smul]
    rw [hasGradientAt_iff_hasFDerivAt, show (1 / η : ℝ) = (1 / (2 * η)) * 2 by
      field_simp [hη.ne'], ← smul_smul, map_smul]
    exact hnorm.hasFDerivAt.const_mul (1 / (2 * η))
  have hgrad : HasGradientAt
      (fun w ↦ fStar w - ⟪w, zPrev⟫_ℝ + (1 / (2 * η)) * ‖w - gPrev‖ ^ 2)
      (gradient fStar g - zPrev + (1 / η) • (g - gPrev)) g := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add, map_sub]
    exact (hfStar_diff.hasGradientAt.hasFDerivAt.sub
      (hasGradientAt_inner_left zPrev g).hasFDerivAt).add hnorm_fd.hasFDerivAt
  rw [isProxODEImplicitEulerStep_def, isInertialProxPointStep_def,
    isMinOn_univ_iff_grad_zero hconv hgrad]
  refine and_congr ?_ ⟨fun h ↦ by rw [sub_eq_iff_eq_add.mp h]; simp only [neg_smul]; abel,
    fun h ↦ by rw [h]; simp only [neg_smul]; abel⟩
  simp only [one_div_one_div, neg_smul]
  constructor
  · intro h
    have h' : gradient fStar g - zPrev = -(1 / η) • (g - gPrev) := by
      calc gradient fStar g - zPrev
        _ = (1 / η) • (η • (gradient fStar g - zPrev)) := by
          rw [smul_smul, one_div_mul_cancel hη.ne', one_smul]
        _ = (1 / η) • (-(g - gPrev)) := by rw [← neg_neg (η • _), ← h]
        _ = -(1 / η) • (g - gPrev) := by rw [smul_neg, neg_smul]
    rw [h', neg_smul, neg_add_cancel]
  · intro h
    have h' := eq_neg_of_add_eq_zero_left h
    calc g - gPrev = η • ((1 / η) • (g - gPrev)) := by
          rw [smul_smul, mul_one_div_cancel hη.ne', one_smul]
      _ = -(η • (gradient fStar g - zPrev)) := by rw [h', smul_neg, neg_neg]

/-- **Implicit Euler discretization of `IsAGMODE`** in `g` with `zPrev` fixed:
`gradient fStar g - gradient fStar gPrev = -(1 / τ) • (gradient fStar g - zPrev)` and
`z - zPrev = -(1 / η) • g - (α / η) • (g - gPrev)`. -/
def IsAGMODEImplicitEulerStep (fStar : E → ℝ) (η τ α : ℝ) (zPrev gPrev g z : E) : Prop :=
  gradient fStar g - gradient fStar gPrev = -(1 / τ) • (gradient fStar g - zPrev) ∧
  z - zPrev = -(1 / η) • g - (α / η) • (g - gPrev)

/-- Definitional unfolding of `IsAGMODEImplicitEulerStep`. -/
theorem isAGMODEImplicitEulerStep_def (fStar : E → ℝ) (η τ α : ℝ) (zPrev gPrev g z : E) :
    IsAGMODEImplicitEulerStep fStar η τ α zPrev gPrev g z =
      (gradient fStar g - gradient fStar gPrev = -(1 / τ) • (gradient fStar g - zPrev) ∧
      z - zPrev = -(1 / η) • g - (α / η) • (g - gPrev)) := by
  rw [IsAGMODEImplicitEulerStep]

/-- **Implicit Euler of `IsAGMODE` equals `IsDualBregmanProxStep` (Section 7)**: for convex
differentiable `fStar`, `0 < τ`, `α = 1`, `zPrev = xPrev - (1 / η) • gPrev`, and
`z = x - (1 / η) • g`, `IsAGMODEImplicitEulerStep` holds if and only if
`IsDualBregmanProxStep fStar η τ xPrev gPrev g ∧ x = xPrev - (1 / η) • g`. -/
theorem isAGMODEImplicitEulerStep_iff_isDualBregmanProxStep {fStar : E → ℝ} {η τ : ℝ}
    {xPrev gPrev g x : E} (hfStar_conv : ConvexOn ℝ Set.univ fStar)
    (hfStar_diff : Differentiable ℝ fStar) (hτ : 0 < τ) :
    let zPrev := xPrev - (1 / η) • gPrev
    let z := x - (1 / η) • g
    IsAGMODEImplicitEulerStep fStar η τ 1 zPrev gPrev g z ↔
      IsDualBregmanProxStep fStar η τ xPrev gPrev g ∧ x = xPrev - (1 / η) • g := by
  intro zPrev z
  set yPrev := gradient fStar gPrev
  have hbreg_lin : (fun w ↦ bregmanDivergence fStar w gPrev) =
      fun w ↦ (fStar w - ⟪w, yPrev⟫_ℝ) + (⟪gPrev, yPrev⟫_ℝ - fStar gPrev) := by
    ext w
    rw [(hfStar_diff gPrev).hasGradientAt.hasFDerivAt.bregmanDivergence_eq]
    simp only [InnerProductSpace.toDual_apply_apply, yPrev]
    rw [real_inner_comm, inner_sub_left]; ring
  have hbreg_conv : ConvexOn ℝ Set.univ (fun w ↦ bregmanDivergence fStar w gPrev) := by
    rw [hbreg_lin]
    refine ⟨convex_univ, fun a _ b _ u v hu hv huv ↦ ?_⟩
    have h2 := (convexOn_sub_inner hfStar_conv yPrev).2 (mem_univ a) (mem_univ b) hu hv huv
    simp only [smul_eq_mul] at h2 ⊢
    nlinarith [show u * (⟪gPrev, yPrev⟫_ℝ - fStar gPrev) + v * (⟪gPrev, yPrev⟫_ℝ - fStar gPrev) =
      ⟪gPrev, yPrev⟫_ℝ - fStar gPrev by linear_combination (⟪gPrev, yPrev⟫_ℝ - fStar gPrev) * huv]
  have hobj_conv : ConvexOn ℝ Set.univ
      (fun w ↦ fStar w - ⟪w, zPrev⟫_ℝ + τ * bregmanDivergence fStar w gPrev) :=
    (convexOn_sub_inner hfStar_conv zPrev).add (hbreg_conv.smul hτ.le)
  have hobj_grad : HasGradientAt
      (fun w ↦ fStar w - ⟪w, zPrev⟫_ℝ + τ * bregmanDivergence fStar w gPrev)
      ((1 + τ) • gradient fStar g - (zPrev + τ • yPrev)) g := by
    have hb_grad : HasGradientAt (fun w ↦ bregmanDivergence fStar w gPrev)
        (gradient fStar g - yPrev) g := by
      rw [hbreg_lin, hasGradientAt_iff_hasFDerivAt]
      have hsub : HasFDerivAt (fun w ↦ fStar w - ⟪w, yPrev⟫_ℝ)
          (InnerProductSpace.toDual ℝ E (gradient fStar g - yPrev)) g := by
        convert (hfStar_diff g).hasGradientAt.hasFDerivAt.sub
          (hasGradientAt_inner_left yPrev g).hasFDerivAt using 1
        ext v; simp [InnerProductSpace.toDual_apply_apply]
      exact hsub.add_const (⟪gPrev, yPrev⟫_ℝ - fStar gPrev)
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := ((hfStar_diff g).hasGradientAt.hasFDerivAt.sub
      (hasGradientAt_inner_left zPrev g).hasFDerivAt).add (hb_grad.hasFDerivAt.const_mul τ)
    convert h1 using 1
    ext v; simp [add_smul, smul_sub]; abel
  rw [isAGMODEImplicitEulerStep_def, isDualBregmanProxStep_def]
  change (gradient fStar g - yPrev = -(1 / τ) • (gradient fStar g - zPrev) ∧
      z - zPrev = -(1 / η) • g - (1 / η) • (g - gPrev)) ↔
    IsMinOn (fun w ↦ fStar w - ⟪w, zPrev⟫_ℝ + τ * bregmanDivergence fStar w gPrev) Set.univ g ∧
      x = xPrev - (1 / η) • g
  rw [isMinOn_univ_iff_grad_zero hobj_conv hobj_grad, sub_eq_zero]
  refine and_congr ?_ ⟨fun h ↦ (inertial_z_update_iff η 1 xPrev gPrev g x).mpr (by
      dsimp only [z, zPrev] at h ⊢; rw [sub_eq_iff_eq_add.mp h]; simp only [neg_smul]; abel),
    fun h ↦ by
      have hz := (inertial_z_update_iff η 1 xPrev gPrev g x).mp h
      change z = zPrev - (1 / η) • g - (1 / η) • (g - gPrev) at hz
      rw [hz]; simp only [neg_smul]; abel⟩
  constructor
  · intro h
    have h1 : τ • (gradient fStar g - yPrev) = -(gradient fStar g - zPrev) := by
      rw [h, neg_smul, smul_neg, smul_smul, mul_one_div_cancel hτ.ne', one_smul]
    rw [← sub_eq_zero]
    calc (1 + τ) • gradient fStar g - (zPrev + τ • yPrev)
      _ = (gradient fStar g - zPrev) + τ • (gradient fStar g - yPrev) := by
          rw [add_smul, one_smul, smul_sub]; abel
      _ = 0 := by rw [h1, add_neg_cancel]
  · intro h
    have h1 : τ • (gradient fStar g - yPrev) = -(gradient fStar g - zPrev) := by
      rw [smul_sub]
      calc τ • gradient fStar g - τ • yPrev
        _ = ((1 + τ) • gradient fStar g - gradient fStar g) - τ • yPrev := by
            rw [add_smul, one_smul]; abel
        _ = (zPrev + τ • yPrev - gradient fStar g) - τ • yPrev := by rw [h]
        _ = -(gradient fStar g - zPrev) := by abel
    calc gradient fStar g - yPrev
      _ = (1 / τ) • (τ • (gradient fStar g - yPrev)) := by
        rw [smul_smul, one_div_mul_cancel hτ.ne', one_smul]
      _ = -(1 / τ) • (gradient fStar g - zPrev) := by rw [h1, smul_neg, neg_smul]

/-- **Implicit Euler of `IsAGMODE` produces `bregmanAGMStep` (Section 7)**: under Fenchel
conjugacy and `0 < τ`, `IsAGMODEImplicitEulerStep fStar η τ 1 zPrev gPrev g z` coincides with
`bregmanAGMStep (gradient f) η τ 1 (xPrev, yPrev)` where `yPrev = gradient fStar gPrev`. -/
theorem isAGMODEImplicitEulerStep_iff_bregmanAGMStep {f fStar : E → ℝ} {η τ : ℝ}
    {xPrev gPrev g x : E} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_lsc : LowerSemicontinuous f) (hfStar_conv : ConvexOn ℝ Set.univ fStar)
    (hfStar : ∀ θ, (fStar θ : EReal) =
      TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) θ)
    (hf_diff : Differentiable ℝ f) (hfStar_diff : Differentiable ℝ fStar) (hτ : 0 < τ) :
    let yPrev := gradient fStar gPrev
    let y := (1 / (1 + τ)) • (xPrev - (1 / η) • gPrev + τ • yPrev)
    let zPrev := xPrev - (1 / η) • gPrev
    let z := x - (1 / η) • g
    IsAGMODEImplicitEulerStep fStar η τ 1 zPrev gPrev g z ↔
      ((x, y) = bregmanAGMStep (gradient f) η τ 1 (xPrev, yPrev) ∧ g = gradient f y) :=
  (isAGMODEImplicitEulerStep_iff_isDualBregmanProxStep hfStar_conv hfStar_diff hτ).trans
    (isDualBregmanProxStep_eq_bregmanAGMStep hf_conv hf_lsc hfStar_conv hfStar hf_diff
      hfStar_diff hτ)

end NonlinearODEs

/-! ### 2. Continuous-Time ODE Matrices and Linearizations -/

section ODEMatrices

variable {n : ℕ}

/-- `2n × 2n` system matrix of the continuous-time proximal point ODE. -/
@[expose] noncomputable def proxODEMatrix (H : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (-1) (-(1 / η) • 1 + H⁻¹) (η • 1) (-η • H⁻¹)

theorem proxODEMatrix_def (H : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) :
    proxODEMatrix H η =
      Matrix.fromBlocks (-1) (-(1 / η) • 1 + H⁻¹) (η • 1) (-η • H⁻¹) :=
  rfl

@[simp, grind =]
theorem proxODEMatrix_apply_inl_inl (H : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (i j : Fin n) :
    proxODEMatrix H η (Sum.inl i) (Sum.inl j) = (-1 : Matrix (Fin n) (Fin n) ℝ) i j := rfl

@[simp, grind =]
theorem proxODEMatrix_apply_inl_inr (H : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (i j : Fin n) :
    proxODEMatrix H η (Sum.inl i) (Sum.inr j) = (-(1 / η) • 1 + H⁻¹) i j := rfl

@[simp, grind =]
theorem proxODEMatrix_apply_inr_inl (H : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (i j : Fin n) :
    proxODEMatrix H η (Sum.inr i) (Sum.inl j) = (η • (1 : Matrix (Fin n) (Fin n) ℝ)) i j := rfl

@[simp, grind =]
theorem proxODEMatrix_apply_inr_inr (H : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (i j : Fin n) :
    proxODEMatrix H η (Sum.inr i) (Sum.inr j) = (-η • H⁻¹) i j := rfl

/-- `2n × 2n` system matrix of the continuous-time accelerated gradient (AGM) ODE. -/
@[expose] noncomputable def agmODEMatrix (H : Matrix (Fin n) (Fin n) ℝ) (η τ α : ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (-(α / (η * τ)) • H) (-(1 / η) • 1 + (α / (η * τ)) • 1)
    ((1 / τ) • H) (-(1 / τ) • 1)

theorem agmODEMatrix_def (H : Matrix (Fin n) (Fin n) ℝ) (η τ α : ℝ) :
    agmODEMatrix H η τ α =
      Matrix.fromBlocks (-(α / (η * τ)) • H) (-(1 / η) • 1 + (α / (η * τ)) • 1)
        ((1 / τ) • H) (-(1 / τ) • 1) :=
  rfl

@[simp, grind =]
theorem agmODEMatrix_apply_inl_inl (H : Matrix (Fin n) (Fin n) ℝ) (η τ α : ℝ) (i j : Fin n) :
    agmODEMatrix H η τ α (Sum.inl i) (Sum.inl j) = (-(α / (η * τ)) • H) i j := rfl

@[simp, grind =]
theorem agmODEMatrix_apply_inl_inr (H : Matrix (Fin n) (Fin n) ℝ) (η τ α : ℝ) (i j : Fin n) :
    agmODEMatrix H η τ α (Sum.inl i) (Sum.inr j) =
      (-(1 / η) • (1 : Matrix (Fin n) (Fin n) ℝ) + (α / (η * τ)) • 1) i j := rfl

@[simp, grind =]
theorem agmODEMatrix_apply_inr_inl (H : Matrix (Fin n) (Fin n) ℝ) (η τ α : ℝ) (i j : Fin n) :
    agmODEMatrix H η τ α (Sum.inr i) (Sum.inl j) = ((1 / τ) • H) i j := rfl

@[simp, grind =]
theorem agmODEMatrix_apply_inr_inr (H : Matrix (Fin n) (Fin n) ℝ) (η τ α : ℝ) (i j : Fin n) :
    agmODEMatrix H η τ α (Sum.inr i) (Sum.inr j) =
      (-(1 / τ) • (1 : Matrix (Fin n) (Fin n) ℝ)) i j := rfl

/-- `2n × 2n` first-order system matrix of the continuous-time heavy-ball ODE. -/
@[expose] def heavyBallODEMatrix (H : Matrix (Fin n) (Fin n) ℝ) (β γ : ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 1 (-γ • H) (-(1 - β) • 1)

theorem heavyBallODEMatrix_def (H : Matrix (Fin n) (Fin n) ℝ) (β γ : ℝ) :
    heavyBallODEMatrix H β γ = Matrix.fromBlocks 0 1 (-γ • H) (-(1 - β) • 1) :=
  rfl

@[simp, grind =]
theorem heavyBallODEMatrix_apply_inl_inl (H : Matrix (Fin n) (Fin n) ℝ) (β γ : ℝ) (i j : Fin n) :
    heavyBallODEMatrix H β γ (Sum.inl i) (Sum.inl j) = 0 := rfl

@[simp, grind =]
theorem heavyBallODEMatrix_apply_inl_inr (H : Matrix (Fin n) (Fin n) ℝ) (β γ : ℝ) (i j : Fin n) :
    heavyBallODEMatrix H β γ (Sum.inl i) (Sum.inr j) = (1 : Matrix (Fin n) (Fin n) ℝ) i j := rfl

@[simp, grind =]
theorem heavyBallODEMatrix_apply_inr_inl (H : Matrix (Fin n) (Fin n) ℝ) (β γ : ℝ) (i j : Fin n) :
    heavyBallODEMatrix H β γ (Sum.inr i) (Sum.inl j) = (-γ • H) i j := rfl

@[simp, grind =]
theorem heavyBallODEMatrix_apply_inr_inr (H : Matrix (Fin n) (Fin n) ℝ) (β γ : ℝ) (i j : Fin n) :
    heavyBallODEMatrix H β γ (Sum.inr i) (Sum.inr j) =
      (-(1 - β) • (1 : Matrix (Fin n) (Fin n) ℝ)) i j := rfl

/-- Coupled quadratic proximal point ODE equals `proxODEMatrix H η *ᵥ (u - u*)`. -/
theorem proxODE_eq_mulVec (H : Matrix (Fin n) (Fin n) ℝ) {η : ℝ} (hη : η ≠ 0)
    (x g xStar x' g' : Fin n → ℝ)
    (hg : g' = -η • (H⁻¹ *ᵥ g) + η • (x - xStar))
    (hx : x' = -(1 / η) • g - (1 / η) • g') :
    Sum.elim x' g' = proxODEMatrix H η *ᵥ (Sum.elim x g - Sum.elim xStar 0) := by
  have hdiff : Sum.elim x g - Sum.elim xStar 0 = Sum.elim (x - xStar) g := by
    ext idx; rcases idx with i | i <;> simp
  have hcompL : (Sum.elim (x - xStar) g ∘ Sum.inl) = x - xStar := rfl
  have hcompR : (Sum.elim (x - xStar) g ∘ Sum.inr) = g := rfl
  rw [hdiff, proxODEMatrix_def, Matrix.fromBlocks_mulVec, hcompL, hcompR]
  ext idx
  rcases idx with i | i
  · simp only [Sum.elim_inl, Matrix.neg_mulVec, Matrix.one_mulVec,
      Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.neg_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    have hxi := congrFun hx i; have hgi := congrFun hg i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hxi hgi
    rw [hxi, hgi]; field_simp [hη]; ring
  · simp only [Sum.elim_inr, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hgi := congrFun hg i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hgi
    rw [hgi]; ring

/-- Coupled quadratic AGM ODE equals `agmODEMatrix H η τ α *ᵥ (u - u*)`. -/
theorem agmODE_eq_mulVec {H : Matrix (Fin n) (Fin n) ℝ} (hH : IsUnit H.det)
    (η τ α : ℝ) (x g xStar x' g' : Fin n → ℝ)
    (hg : H⁻¹ *ᵥ g' = -(1 / τ) • (H⁻¹ *ᵥ g) + (1 / τ) • (x - xStar))
    (hx : x' = -(1 / η) • g - (α / η) • g') :
    Sum.elim x' g' = agmODEMatrix H η τ α *ᵥ (Sum.elim x g - Sum.elim xStar 0) := by
  have hHHinv : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hH
  have hg_sol : g' = (1 / τ) • (H *ᵥ (x - xStar)) - (1 / τ) • g := by
    have h1 := congrArg (H *ᵥ ·) hg
    rw [Matrix.mulVec_mulVec, hHHinv, Matrix.one_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hHHinv, Matrix.one_mulVec] at h1
    ext i; have h1i := congrFun h1 i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1i ⊢; linarith
  have hdiff : Sum.elim x g - Sum.elim xStar 0 = Sum.elim (x - xStar) g := by
    ext idx; rcases idx with i | i <;> simp
  have hcompL : (Sum.elim (x - xStar) g ∘ Sum.inl) = x - xStar := rfl
  have hcompR : (Sum.elim (x - xStar) g ∘ Sum.inr) = g := rfl
  rw [hdiff, agmODEMatrix_def, Matrix.fromBlocks_mulVec, hcompL, hcompR]
  ext idx
  rcases idx with i | i
  · simp only [Sum.elim_inl, Matrix.smul_mulVec, Matrix.add_mulVec,
      Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hxi := congrFun hx i; have hgi := congrFun hg_sol i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hxi hgi; rw [hxi, hgi]; ring
  · simp only [Sum.elim_inr, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hgi := congrFun hg_sol i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hgi; rw [hgi]; ring

/-- First-order heavy-ball ODE equals `heavyBallODEMatrix H β γ *ᵥ (u - u*)`. -/
theorem heavyBallODE_eq_mulVec (H : Matrix (Fin n) (Fin n) ℝ) (β γ : ℝ)
    (x p xStar x' p' : Fin n → ℝ) (hx : x' = p)
    (hp : p' = -(1 - β) • p - γ • (H *ᵥ (x - xStar))) :
    Sum.elim x' p' = heavyBallODEMatrix H β γ *ᵥ (Sum.elim x p - Sum.elim xStar 0) := by
  have hdiff : Sum.elim x p - Sum.elim xStar 0 = Sum.elim (x - xStar) p := by
    ext idx; rcases idx with i | i <;> simp
  have hcompL : (Sum.elim (x - xStar) p ∘ Sum.inl) = x - xStar := rfl
  have hcompR : (Sum.elim (x - xStar) p ∘ Sum.inr) = p := rfl
  rw [hdiff, heavyBallODEMatrix_def, Matrix.fromBlocks_mulVec, hcompL, hcompR]
  ext idx
  rcases idx with i | i
  · simp [hx]
  · simp only [Sum.elim_inr, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hpi := congrFun hp i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hpi; rw [hpi]; ring

end ODEMatrices

/-! ### 3. Quadratic Objectives, Spectral Curvature Bridge, and ODE Reduction -/

section QuadraticBridge

variable {n : ℕ}

/-- Centered quadratic objective `f(x) = (1 / 2) * ⟪x - x*, H (x - x*)⟫` on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def quadObjCenter (H : Matrix (Fin n) (Fin n) ℝ)
    (xStar x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ⟪x - xStar, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H (x - xStar)⟫_ℝ

/-- Definitional unfolding of `quadObjCenter`. -/
theorem quadObjCenter_def (H : Matrix (Fin n) (Fin n) ℝ) (xStar x : EuclideanSpace ℝ (Fin n)) :
    quadObjCenter H xStar x =
      (1 / 2 : ℝ) * ⟪x - xStar, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H (x - xStar)⟫_ℝ := by
  rw [quadObjCenter]

/-- Centered Fenchel conjugate quadratic `f*(g) = ⟪x*, g⟫ + (1 / 2) * ⟪g, H⁻¹ g⟫`. -/
noncomputable def quadConjCenter (H : Matrix (Fin n) (Fin n) ℝ)
    (xStar g : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪xStar, g⟫_ℝ + (1 / 2 : ℝ) * ⟪g, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H⁻¹ g⟫_ℝ

/-- Definitional unfolding of `quadConjCenter`. -/
theorem quadConjCenter_def (H : Matrix (Fin n) (Fin n) ℝ) (xStar g : EuclideanSpace ℝ (Fin n)) :
    quadConjCenter H xStar g =
      ⟪xStar, g⟫_ℝ + (1 / 2 : ℝ) * ⟪g, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H⁻¹ g⟫_ℝ := by
  rw [quadConjCenter]

private lemma inner_toEuclideanCLM_symm {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H v⟫_ℝ =
      ⟪Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H u, v⟫_ℝ := by
  have hadj := ContinuousLinearMap.adjoint_inner_right
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H) u v
  have hstar : ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H) =
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H := by
    change star (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H) = _
    rw [← map_star, Matrix.star_eq_conjTranspose, hH.eq]
  rwa [hstar] at hadj

private lemma isUnit_det_of_eigenvalues_pos {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    (hpos : ∀ i, 0 < hH.eigenvalues i) : IsUnit H.det := by
  rw [hH.det_eq_prod_eigenvalues]
  exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hpos i).ne')

private lemma isHermitian_inv_of_eigenvalues_pos {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (hpos : ∀ i, 0 < hH.eigenvalues i) : H⁻¹.IsHermitian := by
  set U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hUU : U * Uᵀ = 1 := unitary_mul_transpose_self hH.eigenvectorUnitary.2
  have hinv_eq : H⁻¹ = U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹) * Uᵀ := by
    calc H⁻¹ = (U * Uᵀ) * H⁻¹ * (U * Uᵀ) := by rw [hUU, one_mul, mul_one]
      _ = U * (Uᵀ * H⁻¹ * U) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹) * Uᵀ := by
        rw [conj_eigenvectorUnitary_inv_eq_diagonal hH hpos]
  change (H⁻¹)ᵀ = H⁻¹
  calc (H⁻¹)ᵀ = (U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹) * Uᵀ)ᵀ := by rw [hinv_eq]
    _ = U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹) * Uᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        Matrix.mul_assoc]
    _ = H⁻¹ := hinv_eq.symm

private lemma hasGradientAt_half_inner_clm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (A : E →L[ℝ] E)
    (hA : ∀ u v : E, ⟪u, A v⟫_ℝ = ⟪A u, v⟫_ℝ) (xStar x : E) :
    HasGradientAt (fun z ↦ (1 / 2 : ℝ) * ⟪z - xStar, A (z - xStar)⟫_ℝ) (A (x - xStar)) x := by
  have h1 : HasFDerivAt (fun z : E ↦ z - xStar) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const xStar
  have h2 : HasFDerivAt (fun z ↦ A (z - xStar)) A x := A.hasFDerivAt.comp x h1
  have hfd := (h1.inner ℝ h2).const_mul (1 / 2 : ℝ)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hfd.congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    smul_eq_mul]
  rw [hA (x - xStar) v, real_inner_comm (A (x - xStar)) v]
  ring

/-- Gradient of `quadObjCenter H xStar` at `x` for symmetric `H`. -/
theorem hasGradientAt_quadObjCenter {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    (xStar x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (quadObjCenter H xStar)
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H (x - xStar)) x := by
  rw [show quadObjCenter H xStar =
      fun z ↦ (1 / 2 : ℝ) * ⟪z - xStar, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H
        (z - xStar)⟫_ℝ from funext (quadObjCenter_def H xStar)]
  exact hasGradientAt_half_inner_clm (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H)
    (inner_toEuclideanCLM_symm hH) xStar x

/-- `gradient (quadObjCenter H xStar) x = Matrix.toEuclideanCLM H (x - xStar)`. -/
theorem gradient_quadObjCenter {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    (xStar x : EuclideanSpace ℝ (Fin n)) :
    gradient (quadObjCenter H xStar) x =
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H (x - xStar) :=
  (hasGradientAt_quadObjCenter hH xStar x).gradient

/-- Bregman divergence of `quadObjCenter H xStar`:
`bregmanDivergence (quadObjCenter H xStar) x y = (1 / 2) * ⟪x - y, H (x - y)⟫`. -/
theorem bregmanDivergence_quadObjCenter {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    (xStar x y : EuclideanSpace ℝ (Fin n)) :
    bregmanDivergence (quadObjCenter H xStar) x y =
      (1 / 2 : ℝ) * ⟪x - y, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H (x - y)⟫_ℝ := by
  let A := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H
  rw [(hasGradientAt_quadObjCenter hH xStar y).hasFDerivAt.bregmanDivergence_eq]
  simp only [quadObjCenter_def, InnerProductSpace.toDual_apply_apply]
  have hx : x - xStar = (x - y) + (y - xStar) := by abel
  rw [hx, map_add, inner_add_left, inner_add_right, inner_add_right,
    inner_toEuclideanCLM_symm hH (y - xStar) (x - y), real_inner_comm (A (y - xStar)) (x - y)]
  ring

private lemma rayleigh_eq_sum_eigenvalues {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    (v : EuclideanSpace ℝ (Fin n)) :
    let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Uᵀ *ᵥ v.ofLp)
    ‖v‖ ^ 2 = ∑ i : Fin n, (w i) ^ 2 ∧
    ⟪v, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H v⟫_ℝ =
      ∑ i : Fin n, hH.eigenvalues i * (w i) ^ 2 := by
  intro U w
  have hU := hH.eigenvectorUnitary.2
  have hv_eq : U *ᵥ w.ofLp = v.ofLp := by
    dsimp [w]; rw [Matrix.mulVec_mulVec, unitary_mul_transpose_self hU, Matrix.one_mulVec]
  have hnorm_sq : ‖v‖ ^ 2 = ∑ i : Fin n, (w i) ^ 2 := by
    have hwn : ‖w‖ ^ 2 = ∑ i : Fin n, (w i) ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq w
    rw [← hwn, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    change v.ofLp ⬝ᵥ v.ofLp = w.ofLp ⬝ᵥ w.ofLp
    calc v.ofLp ⬝ᵥ v.ofLp = (U *ᵥ w.ofLp) ⬝ᵥ (U *ᵥ w.ofLp) := by rw [hv_eq]
      _ = (w.ofLp ᵥ* Uᵀ) ⬝ᵥ (U *ᵥ w.ofLp) := by
        conv_lhs => lhs; rw [← Matrix.transpose_transpose U, Matrix.mulVec_transpose]
      _ = w.ofLp ⬝ᵥ (Uᵀ *ᵥ (U *ᵥ w.ofLp)) := (Matrix.dotProduct_mulVec w.ofLp Uᵀ _).symm
      _ = w.ofLp ⬝ᵥ ((Uᵀ * U) *ᵥ w.ofLp) := by rw [Matrix.mulVec_mulVec]
      _ = w.ofLp ⬝ᵥ w.ofLp := by rw [unitary_transpose_mul_self hU, Matrix.one_mulVec]
  have hray : ⟪v, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H v⟫_ℝ =
      ∑ i : Fin n, hH.eigenvalues i * (w i) ^ 2 := by
    rw [Matrix.inner_toEuclideanCLM]
    calc v.ofLp ⬝ᵥ (H *ᵥ v.ofLp) = (U *ᵥ w.ofLp) ⬝ᵥ (H *ᵥ (U *ᵥ w.ofLp)) := by rw [hv_eq]
      _ = (w.ofLp ᵥ* Uᵀ) ⬝ᵥ (H *ᵥ (U *ᵥ w.ofLp)) := by
        conv_lhs => lhs; rw [← Matrix.transpose_transpose U, Matrix.mulVec_transpose]
      _ = w.ofLp ⬝ᵥ (Uᵀ *ᵥ (H *ᵥ (U *ᵥ w.ofLp))) := (Matrix.dotProduct_mulVec w.ofLp Uᵀ _).symm
      _ = w.ofLp ⬝ᵥ ((Uᵀ * H * U) *ᵥ w.ofLp) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = w.ofLp ⬝ᵥ (Matrix.diagonal hH.eigenvalues *ᵥ w.ofLp) := by
        rw [conj_eigenvectorUnitary_eq_diagonal hH]
      _ = ∑ i : Fin n, hH.eigenvalues i * (w i) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec_diagonal]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        change w i * (hH.eigenvalues i * w i) = _; ring
  exact ⟨hnorm_sq, hray⟩

private lemma rayleigh_eigenvector {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    (i : Fin n) :
    let v : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 ((hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single i 1)
    ‖v‖ ^ 2 = 1 ∧
    ⟪v, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H v⟫_ℝ = hH.eigenvalues i := by
  intro v
  have hr := rayleigh_eq_sum_eigenvalues hH v
  have hw : ((hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ))ᵀ *ᵥ v.ofLp = Pi.single i 1 := by
    dsimp [v]; rw [Matrix.mulVec_mulVec, unitary_transpose_mul_self hH.eigenvectorUnitary.2,
      Matrix.one_mulVec]
  exact ⟨by rw [hr.1]; simp [hw, Pi.single_apply], by rw [hr.2]; simp [hw, Pi.single_apply]⟩

/-- **Strong convexity ↔ eigenvalue lower bound**: for symmetric `H`, `quadObjCenter H xStar` is
`μ`-strongly convex on `Set.univ` if and only if every eigenvalue of `H` is `≥ μ`. -/
theorem strongConvexOn_quadObjCenter_iff {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    (xStar : EuclideanSpace ℝ (Fin n)) (μ : ℝ) :
    StrongConvexOn Set.univ μ (quadObjCenter H xStar) ↔ ∀ i, μ ≤ hH.eigenvalues i := by
  rw [← TauCeti.isStronglyConvexWrt_norm_iff, TauCeti.isStronglyConvexWrt_iff_bregmanDivergence_ge
    convex_univ (fun c v ↦ by simp [norm_smul, Real.norm_eq_abs])
    (fun x _ ↦ (hasGradientAt_quadObjCenter hH xStar x).differentiableAt)]
  simp_rw [mem_univ, forall_true_left, bregmanDivergence_quadObjCenter hH]
  constructor
  · intro h i
    let v := WithLp.toLp 2 ((hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single i 1)
    have hv := @h v 0; rw [sub_zero] at hv
    obtain ⟨hn, hray⟩ := rayleigh_eigenvector hH i
    rw [hn, hray] at hv; linarith
  · intro hμ x y
    have hr := rayleigh_eq_sum_eigenvalues hH (x - y)
    dsimp only at hr
    set w : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 ((hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ (x - y).ofLp)
    have hsum : ∑ i : Fin n, μ * (w i) ^ 2 ≤ ∑ i : Fin n, hH.eigenvalues i * (w i) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hμ i) (sq_nonneg _)
    rw [← Finset.mul_sum, ← hr.1, ← hr.2] at hsum
    linarith

/-- **Smoothness ↔ eigenvalue upper bound**: for symmetric `H`, `quadObjCenter H xStar` is
`L`-smooth with respect to `norm` on `Set.univ` if and only if every eigenvalue of `H` is `≤ L`. -/
theorem isSmoothWrt_quadObjCenter_iff {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    (xStar : EuclideanSpace ℝ (Fin n)) (L : ℝ) :
    TauCeti.IsSmoothWrt Set.univ norm L (quadObjCenter H xStar) ↔ ∀ i, hH.eigenvalues i ≤ L := by
  rw [TauCeti.isSmoothWrt_iff]
  simp_rw [mem_univ, forall_true_left, bregmanDivergence_quadObjCenter hH]
  constructor
  · intro ⟨_, h⟩ i
    let v := WithLp.toLp 2 ((hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *ᵥ Pi.single i 1)
    have hv := @h 0 v; rw [sub_zero] at hv
    obtain ⟨hn, hray⟩ := rayleigh_eigenvector hH i
    rw [hn, hray] at hv; linarith
  · intro hL
    refine ⟨fun x ↦ (hasGradientAt_quadObjCenter hH xStar x).differentiableAt, fun x y ↦ ?_⟩
    have hr := rayleigh_eq_sum_eigenvalues hH (y - x)
    dsimp only at hr
    set w : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 ((hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ (y - x).ofLp)
    have hsum : ∑ i : Fin n, hH.eigenvalues i * (w i) ^ 2 ≤ ∑ i : Fin n, L * (w i) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hL i) (sq_nonneg _)
    rw [← Finset.mul_sum, ← hr.1, ← hr.2] at hsum
    linarith

/-- **Fenchel conjugate of `quadObjCenter`**: for symmetric positive definite `H`,
`quadConjCenter H xStar` is the Fenchel conjugate of `quadObjCenter H xStar`. -/
theorem fenchelConjugate_quadObjCenter {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    (hpos : ∀ i, 0 < hH.eigenvalues i) (xStar g : EuclideanSpace ℝ (Fin n)) :
    (quadConjCenter H xStar g : EReal) =
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (quadObjCenter H xStar z : EReal)) g := by
  let A := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H
  let Ainv := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H⁻¹
  have hunit := isUnit_det_of_eigenvalues_pos hH hpos
  have hAAinv : ∀ v : EuclideanSpace ℝ (Fin n), A (Ainv v) = v := fun v ↦ by
    apply (WithLp.equiv 2 (Fin n → ℝ)).injective
    change H *ᵥ (H⁻¹ *ᵥ v.ofLp) = v.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hunit, Matrix.one_mulVec]
  let x₀ : EuclideanSpace ℝ (Fin n) := xStar + Ainv g
  have hidentity : ∀ x : EuclideanSpace ℝ (Fin n),
      ⟪x, g⟫_ℝ - quadObjCenter H xStar x =
        quadConjCenter H xStar g - (1 / 2 : ℝ) * ⟪x - x₀, A (x - x₀)⟫_ℝ := fun x ↦ by
    have hsplit : x - xStar = (x - x₀) + Ainv g := by simp only [x₀]; abel
    have hx_split : x = (x - x₀) + (xStar + Ainv g) := by simp only [x₀]; abel
    simp only [quadObjCenter_def, quadConjCenter_def]
    rw [hsplit]
    conv_lhs => lhs; rw [hx_split]
    simp only [map_add, inner_add_left, inner_add_right]
    dsimp only [A] at hAAinv ⊢
    rw [inner_toEuclideanCLM_symm hH (Ainv g) (x - x₀), hAAinv g,
      real_inner_comm g (x - x₀), real_inner_comm (Ainv g) g]
    ring
  refine le_antisymm ?_ ?_
  · have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ (quadObjCenter H xStar z : EReal)) x₀ g
    have heq : ⟪x₀, g⟫_ℝ - quadObjCenter H xStar x₀ = quadConjCenter H xStar g := by
      rw [hidentity x₀, sub_self, map_zero, inner_zero_left, mul_zero, sub_zero]
    simpa only [innerₗ_apply_apply, ← EReal.coe_sub, heq] using hsub
  · refine TauCeti.fenchelConjugate_le _ fun x ↦ ?_
    rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff, hidentity x]
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * ⟪x - x₀, A (x - x₀)⟫_ℝ := by
      have hr := rayleigh_eq_sum_eigenvalues hH (x - x₀); dsimp only at hr; rw [hr.2]
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hpos i).le (sq_nonneg _))
    linarith

/-- Gradient of `quadConjCenter H xStar` at `g`. -/
theorem hasGradientAt_quadConjCenter {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    (hpos : ∀ i, 0 < hH.eigenvalues i) (xStar g : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (quadConjCenter H xStar)
      (xStar + Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H⁻¹ g) g := by
  have hHinv := isHermitian_inv_of_eigenvalues_pos hH hpos
  have h1 : HasGradientAt (fun w : EuclideanSpace ℝ (Fin n) ↦ ⟪xStar, w⟫_ℝ) xStar g := by
    rw [hasGradientAt_iff_hasFDerivAt]; exact (innerSL ℝ xStar).hasFDerivAt
  have h2 : HasGradientAt (quadObjCenter H⁻¹ 0)
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H⁻¹ (g - 0)) g :=
    hasGradientAt_quadObjCenter hHinv 0 g
  rw [sub_zero] at h2
  have hfn : quadConjCenter H xStar = fun w ↦ ⟪xStar, w⟫_ℝ + quadObjCenter H⁻¹ 0 w := by
    ext w; simp [quadConjCenter_def, quadObjCenter_def]
  rw [hfn, hasGradientAt_iff_hasFDerivAt, map_add]
  exact h1.hasFDerivAt.add h2.hasFDerivAt

/-- `gradient (quadConjCenter H xStar) g = xStar + Matrix.toEuclideanCLM H⁻¹ g`. -/
theorem gradient_quadConjCenter {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    (hpos : ∀ i, 0 < hH.eigenvalues i) (xStar g : EuclideanSpace ℝ (Fin n)) :
    gradient (quadConjCenter H xStar) g =
      xStar + Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H⁻¹ g :=
  (hasGradientAt_quadConjCenter hH hpos xStar g).gradient

private noncomputable def inlCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n ⊕ Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ Sum.elim v.ofLp 0
      map_add' := fun u v ↦ by ext idx; rcases idx with i | i <;> simp
      map_smul' := fun r u ↦ by ext idx; rcases idx with i | i <;> simp }

private noncomputable def inrCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n ⊕ Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ Sum.elim 0 w.ofLp
      map_add' := fun u v ↦ by ext idx; rcases idx with i | i <;> simp
      map_smul' := fun r u ↦ by ext idx; rcases idx with i | i <;> simp }

private noncomputable def projLeftCLM (n : ℕ) :
    (Fin n ⊕ Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (v ∘ Sum.inl)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private noncomputable def projRightCLM (n : ℕ) :
    (Fin n ⊕ Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (v ∘ Sum.inr)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma hasDerivAt_sumElim_iff (z g : ℝ → EuclideanSpace ℝ (Fin n))
    (z' g' : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s ↦ Sum.elim (z s).ofLp (g s).ofLp) (Sum.elim z'.ofLp g'.ofLp) t ↔
      HasDerivAt z z' t ∧ HasDerivAt g g' t := by
  constructor
  · intro hu
    exact ⟨(projLeftCLM n).hasFDerivAt.comp_hasDerivAt t hu,
      (projRightCLM n).hasFDerivAt.comp_hasDerivAt t hu⟩
  · rintro ⟨hz, hg⟩
    have hfun : (fun s ↦ Sum.elim (z s).ofLp (g s).ofLp) =
        fun s ↦ inlCLM n (z s) + inrCLM n (g s) := by
      ext s idx; rcases idx with i | i <;> simp [inlCLM, inrCLM]
    have hval : Sum.elim z'.ofLp g'.ofLp = inlCLM n z' + inrCLM n g' := by
      ext idx; rcases idx with i | i <;> simp [inlCLM, inrCLM]
    rw [hfun, hval]
    exact ((inlCLM n).hasFDerivAt.comp_hasDerivAt t hz).add
      ((inrCLM n).hasFDerivAt.comp_hasDerivAt t hg)

/-- Equivalence between `IsProxODE (quadConjCenter H xStar) η (1 / η) 1 z g` and the linear
matrix ODE `u' = proxODEMatrix H η *ᵥ (u - u*)` for `u = Sum.elim z g`, `u* = Sum.elim x* 0`. -/
theorem isProxODE_quadConjCenter {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    (hpos : ∀ i, 0 < hH.eigenvalues i) {η : ℝ} (hη : η ≠ 0)
    (xStar : EuclideanSpace ℝ (Fin n)) (z g : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsProxODE (quadConjCenter H xStar) η (1 / η) 1 z g ↔
      ∀ t : ℝ, HasDerivAt (fun s ↦ Sum.elim (z s).ofLp (g s).ofLp)
        (proxODEMatrix H η *ᵥ (Sum.elim (z t).ofLp (g t).ofLp - Sum.elim xStar.ofLp 0)) t := by
  refine forall_congr' fun t ↦ ?_
  let gRhs := -(1 / (1 / η)) • (gradient (quadConjCenter H xStar) (g t) - z t)
  have hgRhs_eq : gRhs.ofLp = -η • (H⁻¹ *ᵥ (g t).ofLp) + η • (z t - xStar).ofLp := by
    simp only [gRhs, one_div_one_div, gradient_quadConjCenter hH hpos]
    ext i; simp [Matrix.ofLp_toEuclideanCLM]; ring
  let zRhs := -(1 / η) • g t - (1 / η) • gRhs
  have hmul : proxODEMatrix H η *ᵥ (Sum.elim (z t).ofLp (g t).ofLp - Sum.elim xStar.ofLp 0) =
      Sum.elim zRhs.ofLp gRhs.ofLp :=
    (proxODE_eq_mulVec H hη (z t).ofLp (g t).ofLp xStar.ofLp zRhs.ofLp gRhs.ofLp
      hgRhs_eq (by simp [zRhs])).symm
  rw [hmul, hasDerivAt_sumElim_iff]
  constructor
  · rintro ⟨hg, hz⟩
    refine ⟨?_, hg⟩
    rw [hg.deriv] at hz
    exact hz
  · rintro ⟨hz, hg⟩
    refine ⟨hg, ?_⟩
    rw [hg.deriv]
    exact hz

/-- Equivalence between `IsAGMODE (quadConjCenter H xStar) η τ α z g` and the linear matrix ODE
`u' = agmODEMatrix H η τ α *ᵥ (u - u*)` for `u = Sum.elim z g`, `u* = Sum.elim x* 0`. -/
theorem isAGMODE_quadConjCenter {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian)
    (hpos : ∀ i, 0 < hH.eigenvalues i) (η τ α : ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (z g : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsAGMODE (quadConjCenter H xStar) η τ α z g ↔
      ∀ t : ℝ, HasDerivAt (fun s ↦ Sum.elim (z s).ofLp (g s).ofLp)
        (agmODEMatrix H η τ α *ᵥ (Sum.elim (z t).ofLp (g t).ofLp - Sum.elim xStar.ofLp 0)) t := by
  have hunit := isUnit_det_of_eigenvalues_pos hH hpos
  let A := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H
  let Ainv := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) H⁻¹
  have hAAinv : ∀ v : EuclideanSpace ℝ (Fin n), A (Ainv v) = v := fun v ↦ by
    apply (WithLp.equiv 2 (Fin n → ℝ)).injective
    change H *ᵥ (H⁻¹ *ᵥ v.ofLp) = v.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hunit, Matrix.one_mulVec]
  have hAinvA : ∀ v : EuclideanSpace ℝ (Fin n), Ainv (A v) = v := fun v ↦ by
    apply (WithLp.equiv 2 (Fin n → ℝ)).injective
    change H⁻¹ *ᵥ (H *ᵥ v.ofLp) = v.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H hunit, Matrix.one_mulVec]
  have hgrad_fn : (fun s ↦ gradient (quadConjCenter H xStar) (g s)) =
      fun s ↦ xStar + Ainv (g s) := funext fun s ↦ gradient_quadConjCenter hH hpos xStar (g s)
  refine forall_congr' fun t ↦ ?_
  let fg := -(1 / τ) • (gradient (quadConjCenter H xStar) (g t) - z t)
  let gRhs := A fg
  let zRhs := -(1 / η) • g t - (α / η) • gRhs
  have hgRhs_inv :
      H⁻¹ *ᵥ gRhs.ofLp = -(1 / τ) • (H⁻¹ *ᵥ (g t).ofLp) + (1 / τ) • (z t - xStar).ofLp := by
    have hAinv_eq : Ainv gRhs = fg := hAinvA fg
    ext i; have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) hAinv_eq
    simp only [Ainv, fg, gradient_quadConjCenter hH hpos, Matrix.ofLp_toEuclideanCLM] at hi
    rw [hi]; simp [Matrix.ofLp_toEuclideanCLM]; ring
  have hmul : agmODEMatrix H η τ α *ᵥ (Sum.elim (z t).ofLp (g t).ofLp - Sum.elim xStar.ofLp 0) =
      Sum.elim zRhs.ofLp gRhs.ofLp :=
    (agmODE_eq_mulVec hunit η τ α (z t).ofLp (g t).ofLp xStar.ofLp zRhs.ofLp gRhs.ofLp
      hgRhs_inv (by simp [zRhs])).symm
  rw [hmul, hasDerivAt_sumElim_iff]
  have hfg_eq : HasDerivAt (fun s ↦ gradient (quadConjCenter H xStar) (g s)) fg t ↔
      HasDerivAt g gRhs t := by
    rw [hgrad_fn]
    constructor
    · intro h
      have hsub := A.hasFDerivAt.comp_hasDerivAt t (h.sub_const xStar)
      simpa only [Function.comp_def, add_sub_cancel_left, hAAinv] using hsub
    · intro hg
      have hadd := (Ainv.hasFDerivAt.comp_hasDerivAt t hg).const_add xStar
      simpa only [Function.comp_def, gRhs, hAinvA] using hadd
  constructor
  · rintro ⟨hgrad_d, hz⟩
    have hg := hfg_eq.mp hgrad_d
    refine ⟨?_, hg⟩
    rw [hg.deriv] at hz
    exact hz
  · rintro ⟨hz, hg⟩
    refine ⟨hfg_eq.mpr hg, ?_⟩
    rw [hg.deriv]
    exact hz

end QuadraticBridge

/-! ### 4. Proximal, AGM, and Heavy-Ball ODE Spectral Decay (Theorems 1, 3, 4, and 5) -/

section ConvergenceTheorems

/-- `2 × 2` eigenvalue-mode block for the proximal point ODE corresponding to eigenvalue `lam`. -/
@[expose] noncomputable def proxModeBlock (η lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-1, -(1 / η) + lam⁻¹], ![η, -η * lam⁻¹]]

private lemma scalar_smul_one_eq_diagonal {n : ℕ} (c : ℝ) :
    c • (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun _ ↦ c) := by
  ext i j; rcases eq_or_ne i j with rfl | hij <;> simp [*]

private lemma smul_diagonal_eq {n : ℕ} (c : ℝ) (d : Fin n → ℝ) :
    c • Matrix.diagonal d = Matrix.diagonal (fun i ↦ c * d i) := by
  ext i j; rcases eq_or_ne i j with rfl | hij <;> simp [*]

private lemma proxModeBlock_conj {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (hpos : ∀ i, 0 < hH.eigenvalues i) (η : ℝ) :
    ((↑(blockOrthogonalUnit hH)⁻¹ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) *
        proxODEMatrix H η *
        (blockOrthogonalUnit hH : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)).submatrix
      (blockInterleaveEquiv n) (blockInterleaveEquiv n) =
      Matrix.blockDiagonal' fun i : Fin n ↦ proxModeBlock η (hH.eigenvalues i) := by
  set U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hUtU : Uᵀ * U = 1 := unitary_transpose_mul_self hH.eigenvectorUnitary.2
  have hHinv := conj_eigenvectorUnitary_inv_eq_diagonal hH hpos
  rw [proxODEMatrix_def]
  refine conj_blockOrthogonalUnit_fromBlocks hH _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
  · rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, hUtU, ← neg_one_smul ℝ (1 : _),
      scalar_smul_one_eq_diagonal]
  · rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUtU,
      hHinv, scalar_smul_one_eq_diagonal, Matrix.diagonal_add]
  · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUtU, scalar_smul_one_eq_diagonal]
  · rw [Matrix.mul_smul, Matrix.smul_mul, hHinv, smul_diagonal_eq]

/-- For `0 < μ ≤ L`, `η = √(μ L)`, and `μ ≤ lam`, every complex eigenvalue `ν` of
`proxModeBlock η lam` satisfies `ν.re ≤ -√μ / (√μ + √L)`. -/
theorem proxModeBlock_eigenvalue_re_le {μ L lam : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hlam_lo : μ ≤ lam) (ν : ℂ)
    (hν : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      ((proxModeBlock (Real.sqrt (μ * L)) lam).map Complex.ofReal) *ᵥ v = ν • v) :
    ν.re ≤ -(Real.sqrt μ / (Real.sqrt μ + Real.sqrt L)) := by
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hlam : 0 < lam := lt_of_lt_of_le hμ hlam_lo
  set η : ℝ := Real.sqrt (μ * L)
  have hη : 0 < η := Real.sqrt_pos.mpr (mul_pos hμ hL)
  set s : ℝ := 1 + η / lam
  have hs_pos : 0 < s := by positivity
  have hbounds := fin_two_eigenvalue_re_le (proxModeBlock η lam) ν hν
  dsimp only at hbounds
  have htr : proxModeBlock η lam 0 0 + proxModeBlock η lam 1 1 = -s := by
    simp only [proxModeBlock, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, s, div_eq_mul_inv]; ring
  have hdet : proxModeBlock η lam 0 0 * proxModeBlock η lam 1 1 -
      proxModeBlock η lam 0 1 * proxModeBlock η lam 1 0 = 1 := by
    simp only [proxModeBlock, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; field_simp [hη.ne', hlam.ne']; ring
  rw [htr, hdet] at hbounds
  have hsqrtμ : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hsqrtL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hsqrt_sum : 0 < Real.sqrt μ + Real.sqrt L := add_pos hsqrtμ hsqrtL
  by_cases hle : s ^ 2 - 4 ≤ 0
  · have hre := hbounds.1 (by nlinarith)
    have hρ_le : Real.sqrt μ / (Real.sqrt μ + Real.sqrt L) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hsqrt_sum (by norm_num : (0 : ℝ) < 2)]
      linarith [Real.sqrt_le_sqrt hμL]
    have hs_gt : 1 < s := by linarith [div_pos hη hlam]
    linarith
  · push Not at hle
    have hs_ge_two : 2 ≤ s := by nlinarith
    have hre := hbounds.2 (by nlinarith)
    have hsqrt_bound : Real.sqrt (s ^ 2 - 4) ≤ s - 2 / s := by
      have hrhs_nonneg : 0 ≤ s - 2 / s := by linarith [(div_le_one hs_pos).mpr hs_ge_two]
      calc Real.sqrt (s ^ 2 - 4) ≤ Real.sqrt ((s - 2 / s) ^ 2) := by
            apply Real.sqrt_le_sqrt
            have hsq : (s - 2 / s) ^ 2 = s ^ 2 - 4 + (2 / s) ^ 2 := by
              field_simp [hs_pos.ne']; ring
            nlinarith [sq_nonneg (2 / s)]
        _ = s - 2 / s := Real.sqrt_sq hrhs_nonneg
    have hinv_bound : Real.sqrt μ / (Real.sqrt μ + Real.sqrt L) ≤ 1 / s := by
      have hs_le : s ≤ (Real.sqrt μ + Real.sqrt L) / Real.sqrt μ := by
        have h1 : η / lam ≤ η / μ := div_le_div_of_nonneg_left hη.le hμ hlam_lo
        have h2 : η / μ = Real.sqrt L / Real.sqrt μ := by
          rw [show η = Real.sqrt μ * Real.sqrt L from Real.sqrt_mul hμ.le L,
            div_eq_div_iff hμ.ne' hsqrtμ.ne']
          calc Real.sqrt μ * Real.sqrt L * Real.sqrt μ =
                (Real.sqrt μ * Real.sqrt μ) * Real.sqrt L := by ring
            _ = Real.sqrt L * μ := by rw [Real.mul_self_sqrt hμ.le]; ring
        have h3 : (Real.sqrt μ + Real.sqrt L) / Real.sqrt μ = 1 + Real.sqrt L / Real.sqrt μ := by
          field_simp [hsqrtμ.ne']
        linarith [show s = 1 + η / lam from rfl]
      rw [div_le_div_iff₀ hsqrt_sum hs_pos, one_mul]; rw [le_div_iff₀ hsqrtμ] at hs_le; nlinarith
    have hrew : (-s) ^ 2 - 4 * 1 = s ^ 2 - 4 := by ring
    rw [hrew] at hre
    have hupper : (-s + Real.sqrt (s ^ 2 - 4)) / 2 ≤ -(1 / s) := by
      have h2s : (-s + (s - 2 / s)) / 2 = -(1 / s) := by ring
      linarith
    linarith [hre, hupper, hinv_bound]

private lemma proxModeBlock_isDiagonalizable_iff {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) :
    ((proxModeBlock η lam).map Complex.ofReal).IsDiagonalizable ↔ lam ≠ η := by
  have hoff : ((proxModeBlock η lam).map Complex.ofReal) 1 0 ≠ 0 := by
    simp [proxModeBlock, Complex.ofReal_ne_zero.mpr hη.ne']
  rw [PaperLib.Matrix.isDiagonalizable_fin_two_of_offDiag_ne_zero
    (by norm_num : (2 : ℂ) ≠ 0) (Or.inr hoff)]
  have hdisc_cast : (((proxModeBlock η lam).map Complex.ofReal 0 0 -
        (proxModeBlock η lam).map Complex.ofReal 1 1) ^ 2 +
      4 * (proxModeBlock η lam).map Complex.ofReal 0 1 *
        (proxModeBlock η lam).map Complex.ofReal 1 0) = ((((1 + η / lam) ^ 2 - 4 : ℝ)) : ℂ) := by
    have hreal : (-1 - -η * lam⁻¹) ^ 2 + 4 * (-(1 / η) + lam⁻¹) * η = (1 + η / lam) ^ 2 - 4 := by
      field_simp [hη.ne', hlam.ne']; ring
    simpa [proxModeBlock, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using
      congrArg Complex.ofReal hreal
  rw [hdisc_cast, ne_eq, Complex.ofReal_eq_zero]
  have hs_pos : 0 < 1 + η / lam := by positivity
  constructor
  · intro hne heq; apply hne; rw [heq, div_self hη.ne']; norm_num
  · intro hne heq; apply hne
    have h2 : 1 + η / lam = 2 := by nlinarith [show (1 + η / lam) ^ 2 = 2 ^ 2 by linarith]
    exact ((div_eq_one_iff_eq hlam.ne').mp (by linarith)).symm

/-- `proxODEMatrix H η` is diagonalizable over `ℂ` iff `∀ i, hH.eigenvalues i ≠ η`. -/
theorem proxODEMatrix_isDiagonalizable_iff {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (hpos : ∀ i, 0 < hH.eigenvalues i) {η : ℝ} (hη : 0 < η) :
    ((proxODEMatrix H η).map Complex.ofReal).IsDiagonalizable ↔ ∀ i, hH.eigenvalues i ≠ η := by
  let Wℂ : (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)ˣ :=
    Units.map (Complex.ofRealHom.mapMatrix.toMonoidHom) (blockOrthogonalUnit hH)
  have hW : ((↑Wℂ⁻¹ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) *
      (proxODEMatrix H η).map Complex.ofReal *
      (Wℂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)).submatrix
      (blockInterleaveEquiv n) (blockInterleaveEquiv n) =
      Matrix.blockDiagonal' fun i : Fin n ↦
        (proxModeBlock η (hH.eigenvalues i)).map Complex.ofReal := by
    have h1 := congrArg (Matrix.map · Complex.ofReal) (proxModeBlock_conj hH hpos η)
    ext p q; by_cases hpq : p.fst = q.fst <;>
      simpa [Wℂ, Matrix.submatrix_apply, Matrix.mul_apply, Complex.ofReal_sum,
        Matrix.blockDiagonal'_apply, hpq] using congrFun (congrFun h1 p) q
  rw [← PaperLib.Matrix.isDiagonalizable_conj_iff ((proxODEMatrix H η).map Complex.ofReal) Wℂ,
    ← PaperLib.Matrix.isDiagonalizable_submatrix_equiv_iff _ (blockInterleaveEquiv n),
    hW, PaperLib.Matrix.isDiagonalizable_blockDiagonal'_iff]
  exact forall_congr' fun i ↦ proxModeBlock_isDiagonalizable_iff hη (hpos i)

/-- **Theorem 3 (`thm:prox-ode-linear`, Appendix B)**: for ALL `0 < μ ≤ L`, symmetric `H` with
eigenvalues `≥ μ`, `η = √(μ L)`, and `ρ = √μ / (√μ + √L)`:
1. Every complex eigenvalue `ν` of every mode block satisfies `ν.re ≤ -ρ`.
2. Unconditionally (including `lam = η`), there exists `C ≥ 1` such that every solution decays at
   rate `ρ` (`‖WithLp.toLp 2 (u t - u*)‖ ≤ C * Real.exp (-t * ρ) * ‖WithLp.toLp 2 (u 0 - u*)‖`).
3. Whenever `∀ i, hH.eigenvalues i ≠ η`, `(proxODEMatrix H η).map Complex.ofReal` is diagonalizable.
-/
theorem thm_prox_ode_linear {n : ℕ} {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsHermitian) (hμ_eig : ∀ i, μ ≤ hH.eigenvalues i) :
    let η : ℝ := Real.sqrt (μ * L)
    let ρ : ℝ := Real.sqrt μ / (Real.sqrt μ + Real.sqrt L)
    (∀ (i : Fin n) (ν : ℂ),
      (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
        ((proxModeBlock η (hH.eigenvalues i)).map Complex.ofReal) *ᵥ v = ν • v) → ν.re ≤ -ρ) ∧
    (∃ C : ℝ, 1 ≤ C ∧ ∀ (u : ℝ → (Fin n ⊕ Fin n → ℝ)) (uStar : Fin n ⊕ Fin n → ℝ),
      (∀ t : ℝ, HasDerivAt u (proxODEMatrix H η *ᵥ (u t - uStar)) t) →
      ∀ t : ℝ, 0 ≤ t →
        ‖WithLp.toLp (2 : ENNReal) (u t - uStar)‖ ≤
          C * Real.exp (-t * ρ) * ‖WithLp.toLp (2 : ENNReal) (u 0 - uStar)‖) ∧
    ((∀ i, hH.eigenvalues i ≠ η) →
      ((proxODEMatrix H η).map Complex.ofReal).IsDiagonalizable) := by
  intro η ρ
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hη : 0 < η := Real.sqrt_pos.mpr (mul_pos hμ hL)
  have hpos : ∀ i, 0 < hH.eigenvalues i := fun i ↦ lt_of_lt_of_le hμ (hμ_eig i)
  refine ⟨fun i ν hν ↦ proxModeBlock_eigenvalue_re_le hμ hμL (hμ_eig i) ν hν, ?_,
    fun hne ↦ (proxODEMatrix_isDiagonalizable_iff hH hpos hη).mpr hne⟩
  refine decay_exists_const_of_block_twoByTwo_general (proxODEMatrix H η) (blockOrthogonalUnit hH)
    (fun i ↦ proxModeBlock η (hH.eigenvalues i)) ρ (proxModeBlock_conj hH hpos η) fun i ↦ ?_
  by_cases hne : hH.eigenvalues i ≠ η
  · exact Or.inl ⟨(proxModeBlock_isDiagonalizable_iff hη (hpos i)).mpr hne,
      fun ν hν ↦ proxModeBlock_eigenvalue_re_le hμ hμL (hμ_eig i) ν hν⟩
  · push Not at hne
    right
    have htr : proxModeBlock η (hH.eigenvalues i) 0 0 +
        proxModeBlock η (hH.eigenvalues i) 1 1 = -2 := by
      simp [proxModeBlock, hne]; field_simp [hη.ne']; ring
    have hdet : proxModeBlock η (hH.eigenvalues i) 0 0 *
        proxModeBlock η (hH.eigenvalues i) 1 1 -
        proxModeBlock η (hH.eigenvalues i) 0 1 *
        proxModeBlock η (hH.eigenvalues i) 1 0 = 1 := by
      simp [proxModeBlock, hne]; field_simp [hη.ne']
    have hρ_le : ρ ≤ 1 / 2 := by
      have hsqrt_sum : 0 < Real.sqrt μ + Real.sqrt L :=
        add_pos (Real.sqrt_pos.mpr hμ) (Real.sqrt_pos.mpr hL)
      change Real.sqrt μ / (Real.sqrt μ + Real.sqrt L) ≤ 1 / 2
      rw [div_le_div_iff₀ hsqrt_sum (by norm_num : (0 : ℝ) < 2)]
      linarith [Real.sqrt_le_sqrt hμL]
    refine ⟨by rw [htr, hdet]; norm_num, 1 / 2, by norm_num, by rw [htr]; linarith⟩

/-- `2 × 2` eigenvalue-mode block for the continuous-time AGM ODE. -/
@[expose] noncomputable def agmModeBlock (η τ α lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-(α / (η * τ)) * lam, -(1 / η) + α / (η * τ)], ![(1 / τ) * lam, -(1 / τ)]]

private lemma agmModeBlock_conj {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (η τ α : ℝ) :
    ((↑(blockOrthogonalUnit hH)⁻¹ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) *
        agmODEMatrix H η τ α *
        (blockOrthogonalUnit hH : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)).submatrix
      (blockInterleaveEquiv n) (blockInterleaveEquiv n) =
      Matrix.blockDiagonal' fun i : Fin n ↦ agmModeBlock η τ α (hH.eigenvalues i) := by
  set U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hUtU : Uᵀ * U = 1 := unitary_transpose_mul_self hH.eigenvectorUnitary.2
  have hHeig := conj_eigenvectorUnitary_eq_diagonal hH
  rw [agmODEMatrix_def]
  refine conj_blockOrthogonalUnit_fromBlocks hH _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
  · rw [Matrix.mul_smul, Matrix.smul_mul, hHeig, smul_diagonal_eq]
  · rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hUtU, ← add_smul, scalar_smul_one_eq_diagonal]
  · rw [Matrix.mul_smul, Matrix.smul_mul, hHeig, smul_diagonal_eq]
  · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUtU, scalar_smul_one_eq_diagonal]

private lemma inv_tau_eq_sqrt_div {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    1 / (L / Real.sqrt (μ * L)) = Real.sqrt (μ / L) := by
  have hsqrtL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  rw [one_div_div, Real.sqrt_mul hμ.le L, Real.sqrt_div hμ.le, div_eq_div_iff hL.ne' hsqrtL.ne']
  calc Real.sqrt μ * Real.sqrt L * Real.sqrt L = Real.sqrt μ * (Real.sqrt L * Real.sqrt L) := by
        ring
    _ = Real.sqrt μ * L := by rw [Real.mul_self_sqrt hL.le]

private lemma agmModeBlock_tr_det_disc {μ L α lam : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    let η : ℝ := Real.sqrt (μ * L)
    let τ : ℝ := L / η
    let T := agmModeBlock η τ α lam
    T 0 0 + T 1 1 = -(α * lam / L + Real.sqrt (μ / L)) ∧
    T 0 0 * T 1 1 - T 0 1 * T 1 0 = lam / L := by
  intro η τ T
  have hη : 0 < η := Real.sqrt_pos.mpr (mul_pos hμ hL)
  have hητ : η * τ = L := mul_div_cancel₀ L hη.ne'
  have hinvτ : 1 / τ = Real.sqrt (μ / L) := inv_tau_eq_sqrt_div hμ hL
  refine ⟨?_, ?_⟩
  · simp only [T, agmModeBlock, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; rw [hητ, hinvτ]; ring
  · simp only [T, agmModeBlock, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hcalc : (-(α / (η * τ)) * lam) * -(1 / τ) -
        (-(1 / η) + α / (η * τ)) * ((1 / τ) * lam) = lam / (η * τ) := by ring
    rw [hcalc, hητ]

private lemma agmModeBlock_disc_le_zero {μ L α lam : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam_lo : μ ≤ lam) (hlam_hi : lam ≤ L) :
    let η : ℝ := Real.sqrt (μ * L)
    let τ : ℝ := L / η
    let T := agmModeBlock η τ α lam
    (T 0 0 + T 1 1) ^ 2 - 4 * (T 0 0 * T 1 1 - T 0 1 * T 1 0) ≤ 0 ∧
    ((μ < L ∨ α < 1) → (T 0 0 + T 1 1) ^ 2 - 4 * (T 0 0 * T 1 1 - T 0 1 * T 1 0) < 0) := by
  intro η τ T
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hlam : 0 < lam := lt_of_lt_of_le hμ hlam_lo
  obtain ⟨htr, hdet⟩ := agmModeBlock_tr_det_disc (α := α) (lam := lam) hμ hL
  rw [htr, hdet, neg_sq]
  have hquad : (α * lam / L + Real.sqrt (μ / L)) ^ 2 ≤ 2 * (α * lam / L) ^ 2 + 2 * (μ / L) := by
    have hsq_sqrt : Real.sqrt (μ / L) ^ 2 = μ / L := Real.sq_sqrt (div_nonneg hμ.le hL.le)
    nlinarith [sq_nonneg (α * lam / L - Real.sqrt (μ / L))]
  have hq_le_one : lam / L ≤ 1 := (div_le_one hL).mpr hlam_hi
  have hq_nonneg : 0 ≤ lam / L := div_nonneg hlam.le hL.le
  have hα_sq : α ^ 2 ≤ 1 := by nlinarith
  have hterm1 : (α * lam / L) ^ 2 ≤ (lam / L) ^ 2 := by
    rw [show (α * lam / L) ^ 2 = α ^ 2 * (lam / L) ^ 2 by ring]; nlinarith [sq_nonneg (lam / L)]
  have hq_sq : (lam / L) ^ 2 ≤ lam / L := by nlinarith
  have hμ_le_lam : μ / L ≤ lam / L := div_le_div_of_nonneg_right hlam_lo hL.le
  refine ⟨by linarith, fun hlt ↦ ?_⟩
  rcases hlt with hμ_lt_L | hα_lt_1
  · rcases lt_or_eq_of_le hlam_lo with hμ_lt_lam | rfl
    · linarith [div_lt_div_of_pos_right hμ_lt_lam hL]
    · have hq_lt_one : μ / L < 1 := (div_lt_one hL).mpr hμ_lt_L
      have hq_pos : 0 < μ / L := div_pos hμ hL
      linarith [show (μ / L) ^ 2 < μ / L by nlinarith]
  · have hα_sq_lt : α ^ 2 < 1 := by nlinarith
    rcases eq_or_lt_of_le hlam_lo with rfl | hμ_lt_lam
    · have hq_pos : 0 < μ / L := div_pos hμ hL
      have hlt_t1 : (α * μ / L) ^ 2 < (μ / L) ^ 2 := by
        rw [show (α * μ / L) ^ 2 = α ^ 2 * (μ / L) ^ 2 by ring]
        exact mul_lt_of_lt_one_left (sq_pos_of_pos hq_pos) hα_sq_lt
      linarith
    · linarith [div_lt_div_of_pos_right hμ_lt_lam hL]

/-- **Theorem 4 (`thm_agm_ode_linear`, Appendix B)**: for ALL `0 < μ ≤ L`, symmetric `H` with
eigenvalues in `[μ, L]`, `η = √(μ L)`, `τ = L / η`, `α ∈ [0, 1]`, and `ρ = (1 / 2) * √(μ / L)`:
1. Whenever `μ < L ∨ α < 1`, `(agmODEMatrix H η τ α).map Complex.ofReal` is diagonalizable over `ℂ`.
2. Every complex eigenvalue `ν` of every mode block satisfies `ν.re ≤ -ρ`.
3. Unconditionally (including `μ = L ∧ α = 1`), there exists `C ≥ 1` such that every solution
   decays at rate `ρ`. -/
theorem thm_agm_ode_linear {n : ℕ} {μ L α : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsHermitian)
    (hμ_eig : ∀ i, μ ≤ hH.eigenvalues i) (hL_eig : ∀ i, hH.eigenvalues i ≤ L) :
    let η : ℝ := Real.sqrt (μ * L)
    let τ : ℝ := L / η
    let ρ : ℝ := (1 / 2 : ℝ) * Real.sqrt (μ / L)
    ((μ < L ∨ α < 1) → ((agmODEMatrix H η τ α).map Complex.ofReal).IsDiagonalizable) ∧
    (∀ (i : Fin n) (ν : ℂ),
      (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
        ((agmModeBlock η τ α (hH.eigenvalues i)).map Complex.ofReal) *ᵥ v = ν • v) → ν.re ≤ -ρ) ∧
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u : ℝ → (Fin n ⊕ Fin n → ℝ)) (uStar : Fin n ⊕ Fin n → ℝ),
      (∀ t : ℝ, HasDerivAt u (agmODEMatrix H η τ α *ᵥ (u t - uStar)) t) →
      ∀ t : ℝ, 0 ≤ t →
        ‖WithLp.toLp (2 : ENNReal) (u t - uStar)‖ ≤
          C * Real.exp (-t * ρ) * ‖WithLp.toLp (2 : ENNReal) (u 0 - uStar)‖ := by
  intro η τ ρ
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hρ_pos : 0 < ρ := mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos hμ hL))
  have hT_eig : ∀ (i : Fin n) (ν : ℂ),
      (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
        ((agmModeBlock η τ α (hH.eigenvalues i)).map Complex.ofReal) *ᵥ v = ν • v) →
      ν.re ≤ -ρ := by
    intro i ν hν
    have hdisc := (agmModeBlock_disc_le_zero hμ hμL hα0 hα1 (hμ_eig i) (hL_eig i)).1
    have hbounds := fin_two_eigenvalue_re_le (agmModeBlock η τ α (hH.eigenvalues i)) ν hν
    dsimp only at hbounds
    have hre := hbounds.1 hdisc
    have htr := (agmModeBlock_tr_det_disc (α := α) (lam := hH.eigenvalues i) hμ hL).1
    rw [htr] at hre
    have hlam : 0 < hH.eigenvalues i := lt_of_lt_of_le hμ (hμ_eig i)
    have hnonneg : 0 ≤ α * hH.eigenvalues i / L := div_nonneg (mul_nonneg hα0 hlam.le) hL.le
    linarith [show ρ = (1 / 2 : ℝ) * Real.sqrt (μ / L) from rfl]
  refine ⟨fun hlt ↦ ?_, hT_eig, ?_⟩
  · refine isDiagonalizable_of_block_twoByTwo (agmODEMatrix H η τ α) (blockOrthogonalUnit hH)
      (fun i ↦ agmModeBlock η τ α (hH.eigenvalues i)) (agmModeBlock_conj hH η τ α) fun i ↦ ?_
    exact fin_two_isDiagonalizable_of_disc_ne_zero _
      ((agmModeBlock_disc_le_zero hμ hμL hα0 hα1 (hμ_eig i) (hL_eig i)).2 hlt).ne
  · refine decay_exists_const_of_block_twoByTwo_general (agmODEMatrix H η τ α)
      (blockOrthogonalUnit hH) (fun i ↦ agmModeBlock η τ α (hH.eigenvalues i)) ρ
      (agmModeBlock_conj hH η τ α) fun i ↦ ?_
    have hdisc_le := (agmModeBlock_disc_le_zero hμ hμL hα0 hα1 (hμ_eig i) (hL_eig i)).1
    rcases lt_or_eq_of_le hdisc_le with hlt | heq
    · exact Or.inl ⟨fin_two_isDiagonalizable_of_disc_ne_zero _ hlt.ne, hT_eig i⟩
    · right
      obtain ⟨htr, hdet⟩ := agmModeBlock_tr_det_disc (α := α) (lam := hH.eigenvalues i) hμ hL
      set tr := agmModeBlock η τ α (hH.eigenvalues i) 0 0 +
        agmModeBlock η τ α (hH.eigenvalues i) 1 1
      have hlam : 0 < hH.eigenvalues i := lt_of_lt_of_le hμ (hμ_eig i)
      have htr_neg : 0 ≤ -tr := by
        rw [htr, neg_neg]
        exact add_nonneg (div_nonneg (mul_nonneg hα0 hlam.le) hL.le) (Real.sqrt_nonneg _)
      have hsq : (4 * ρ) ^ 2 ≤ (-tr) ^ 2 := by
        have h4ρ : (4 * ρ) ^ 2 = 4 * (μ / L) := by
          simp only [ρ]
          rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hμ.le hL.le)]
          ring
        have hdet_ge : 4 * (μ / L) ≤ 4 * (hH.eigenvalues i / L) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hμ_eig i) hL.le) (by norm_num)
        linarith [show tr ^ 2 = 4 * (hH.eigenvalues i / L) by linarith,
          show (-tr) ^ 2 = tr ^ 2 by ring]
      have h4ρ_le : 4 * ρ ≤ -tr := (abs_le_of_sq_le_sq' hsq htr_neg).2
      exact ⟨heq, ρ, hρ_pos, by linarith⟩

/-- **Theorem 1 (`thm_continuous_time_rates`, Section 7)**: for ALL `0 < μ ≤ L`, symmetric `H`
with eigenvalues in `[μ, L]`, `η = √(μ L)`, `τ = L / η`, and `α ∈ [0, 1]`, the proximal ODE
decays at rate `ρ_prox = √μ / (√μ + √L)` and the AGM ODE decays at rate
`ρ_AGM = (1 / 2) * √(μ / L)`. -/
theorem thm_continuous_time_rates {n : ℕ} {μ L α : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsHermitian)
    (hμ_eig : ∀ i, μ ≤ hH.eigenvalues i) (hL_eig : ∀ i, hH.eigenvalues i ≤ L) :
    let η : ℝ := Real.sqrt (μ * L)
    let τ : ℝ := L / η
    let ρ_prox : ℝ := Real.sqrt μ / (Real.sqrt μ + Real.sqrt L)
    let ρ_AGM : ℝ := (1 / 2 : ℝ) * Real.sqrt (μ / L)
    (∀ (i : Fin n) (ν : ℂ),
      (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
        ((proxModeBlock η (hH.eigenvalues i)).map Complex.ofReal) *ᵥ v = ν • v) → ν.re ≤ -ρ_prox) ∧
    (∀ (i : Fin n) (ν : ℂ),
      (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
        ((agmModeBlock η τ α (hH.eigenvalues i)).map Complex.ofReal) *ᵥ v = ν • v) →
        ν.re ≤ -ρ_AGM) ∧
    (∃ C_prox : ℝ, 1 ≤ C_prox ∧ ∀ (u : ℝ → (Fin n ⊕ Fin n → ℝ)) (uStar : Fin n ⊕ Fin n → ℝ),
      (∀ t : ℝ, HasDerivAt u (proxODEMatrix H η *ᵥ (u t - uStar)) t) →
      ∀ t : ℝ, 0 ≤ t →
        ‖WithLp.toLp (2 : ENNReal) (u t - uStar)‖ ≤
          C_prox * Real.exp (-t * ρ_prox) * ‖WithLp.toLp (2 : ENNReal) (u 0 - uStar)‖) ∧
    (∃ C_AGM : ℝ, 1 ≤ C_AGM ∧ ∀ (u : ℝ → (Fin n ⊕ Fin n → ℝ)) (uStar : Fin n ⊕ Fin n → ℝ),
      (∀ t : ℝ, HasDerivAt u (agmODEMatrix H η τ α *ᵥ (u t - uStar)) t) →
      ∀ t : ℝ, 0 ≤ t →
        ‖WithLp.toLp (2 : ENNReal) (u t - uStar)‖ ≤
          C_AGM * Real.exp (-t * ρ_AGM) * ‖WithLp.toLp (2 : ENNReal) (u 0 - uStar)‖) := by
  have hprox := thm_prox_ode_linear hμ hμL H hH hμ_eig
  have hagm := thm_agm_ode_linear hμ hμL hα0 hα1 H hH hμ_eig hL_eig
  exact ⟨hprox.1, hagm.2.1, hprox.2.1, hagm.2.2⟩

/-- **Theorem 1 on quadratic objectives (Section 7)**: for any `μ`-strongly convex and `L`-smooth
quadratic `quadObjCenter H xStar` (`0 < μ ≤ L`) and `α ∈ [0, 1]`, any solution `(z, g)` to
`IsProxODE (quadConjCenter H xStar) η (1 / η) 1 z g` decays at rate `√μ / (√μ + √L)`, and any
solution to `IsAGMODE (quadConjCenter H xStar) η τ α z g` decays at rate `(1 / 2) * √(μ / L)`. -/
theorem thm_continuous_time_rates_quad {n : ℕ} {μ L α : ℝ} (hμ : 0 < μ)
    (hμL : μ ≤ L) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsHermitian) (xStar : EuclideanSpace ℝ (Fin n))
    (h_sc : StrongConvexOn Set.univ μ (quadObjCenter H xStar))
    (h_sm : TauCeti.IsSmoothWrt Set.univ norm L (quadObjCenter H xStar)) :
    let η : ℝ := Real.sqrt (μ * L)
    let τ : ℝ := L / η
    let ρ_prox : ℝ := Real.sqrt μ / (Real.sqrt μ + Real.sqrt L)
    let ρ_AGM : ℝ := (1 / 2 : ℝ) * Real.sqrt (μ / L)
    let fStar := quadConjCenter H xStar
    (∃ C_prox : ℝ, 1 ≤ C_prox ∧ ∀ (z g : ℝ → EuclideanSpace ℝ (Fin n)),
      IsProxODE fStar η (1 / η) 1 z g → ∀ t : ℝ, 0 ≤ t →
        ‖WithLp.toLp (2 : ENNReal) (Sum.elim (z t).ofLp (g t).ofLp - Sum.elim xStar.ofLp 0)‖ ≤
          C_prox * Real.exp (-t * ρ_prox) * ‖WithLp.toLp (2 : ENNReal)
            (Sum.elim (z 0).ofLp (g 0).ofLp - Sum.elim xStar.ofLp 0)‖) ∧
    (∃ C_AGM : ℝ, 1 ≤ C_AGM ∧ ∀ (z g : ℝ → EuclideanSpace ℝ (Fin n)),
      IsAGMODE fStar η τ α z g → ∀ t : ℝ, 0 ≤ t →
        ‖WithLp.toLp (2 : ENNReal) (Sum.elim (z t).ofLp (g t).ofLp - Sum.elim xStar.ofLp 0)‖ ≤
          C_AGM * Real.exp (-t * ρ_AGM) * ‖WithLp.toLp (2 : ENNReal)
            (Sum.elim (z 0).ofLp (g 0).ofLp - Sum.elim xStar.ofLp 0)‖) := by
  intro η τ ρ_prox ρ_AGM fStar
  have hμ_eig := (strongConvexOn_quadObjCenter_iff hH xStar μ).mp h_sc
  have hL_eig := (isSmoothWrt_quadObjCenter_iff hH xStar L).mp h_sm
  have hpos : ∀ i, 0 < hH.eigenvalues i := fun i ↦ lt_of_lt_of_le hμ (hμ_eig i)
  have hη_ne : η ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hμ (lt_of_lt_of_le hμ hμL))).ne'
  obtain ⟨_, _, ⟨C_prox, hCp1, hCp_dec⟩, ⟨C_AGM, hCa1, hCa_dec⟩⟩ :=
    thm_continuous_time_rates hμ hμL hα0 hα1 H hH hμ_eig hL_eig
  refine ⟨⟨C_prox, hCp1, fun z g hODE t ht ↦ ?_⟩, ⟨C_AGM, hCa1, fun z g hODE t ht ↦ ?_⟩⟩
  · exact hCp_dec _ _ ((isProxODE_quadConjCenter hH hpos hη_ne xStar z g).mp hODE) t ht
  · exact hCa_dec _ _ ((isAGMODE_quadConjCenter hH hpos η τ α xStar z g).mp hODE) t ht

/-- `2 × 2` eigenvalue-mode block for the continuous-time heavy-ball ODE. -/
@[expose] def heavyBallModeBlock (β γ lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![-γ * lam, -(1 - β)]]

private lemma heavyBallModeBlock_conj {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) (β γ : ℝ) :
    ((↑(blockOrthogonalUnit hH)⁻¹ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) *
        heavyBallODEMatrix H β γ *
        (blockOrthogonalUnit hH : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)).submatrix
      (blockInterleaveEquiv n) (blockInterleaveEquiv n) =
      Matrix.blockDiagonal' fun i : Fin n ↦ heavyBallModeBlock β γ (hH.eigenvalues i) := by
  set U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hUtU : Uᵀ * U = 1 := unitary_transpose_mul_self hH.eigenvectorUnitary.2
  have hHeig := conj_eigenvectorUnitary_eq_diagonal hH
  rw [heavyBallODEMatrix_def]
  refine conj_blockOrthogonalUnit_fromBlocks hH _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
  · simp [Matrix.diagonal_zero]
  · rw [Matrix.mul_one, hUtU, ← one_smul ℝ (1 : _), scalar_smul_one_eq_diagonal]
  · rw [Matrix.mul_smul, Matrix.smul_mul, hHeig, smul_diagonal_eq]
  · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUtU, scalar_smul_one_eq_diagonal]

private lemma heavyBallModeBlock_disc_lt_zero {μ L lam : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hlam_lo : μ ≤ lam) :
    let β : ℝ := (Real.sqrt L - Real.sqrt μ) / (Real.sqrt L + Real.sqrt μ)
    let γ : ℝ := 4 / (Real.sqrt L + Real.sqrt μ) ^ 2
    let T := heavyBallModeBlock β γ lam
    (T 0 0 + T 1 1) ^ 2 - 4 * (T 0 0 * T 1 1 - T 0 1 * T 1 0) < 0 := by
  intro β γ T
  have hsum : 0 < Real.sqrt L + Real.sqrt μ :=
    add_pos (Real.sqrt_pos.mpr (lt_of_lt_of_le hμ hμL)) (Real.sqrt_pos.mpr hμ)
  have h1β : 1 - β = 2 * Real.sqrt μ / (Real.sqrt L + Real.sqrt μ) := by
    simp only [β]; field_simp [hsum.ne']; ring
  have htr : T 0 0 + T 1 1 = -(1 - β) := by simp [T, heavyBallModeBlock]
  have hdet : T 0 0 * T 1 1 - T 0 1 * T 1 0 = γ * lam := by simp [T, heavyBallModeBlock]
  rw [htr, hdet, neg_sq, h1β]
  simp only [γ]
  have hrew : (2 * Real.sqrt μ / (Real.sqrt L + Real.sqrt μ)) ^ 2 -
      4 * (4 / (Real.sqrt L + Real.sqrt μ) ^ 2 * lam) =
      4 * (Real.sqrt μ ^ 2 - 4 * lam) / (Real.sqrt L + Real.sqrt μ) ^ 2 := by
    field_simp [hsum.ne']; ring
  rw [hrew, Real.sq_sqrt hμ.le]
  exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hsum)

/-- **Theorem 5 (`thm_heavy_ball_ode_linear`, Appendix C)**: for `0 < μ ≤ L`, symmetric `H` with
eigenvalues `≥ μ`, `β = (√L - √μ) / (√L + √μ)`, `γ = 4 / (√L + √μ)^2`, and
`ρ = √μ / (√L + √μ)`: `(heavyBallODEMatrix H β γ).map Complex.ofReal` is diagonalizable over `ℂ`,
every eigenvalue satisfies `ν.re = -ρ`, and every solution decays at rate `ρ`. -/
theorem thm_heavy_ball_ode_linear {n : ℕ} {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsHermitian) (hμ_eig : ∀ i, μ ≤ hH.eigenvalues i) :
    let β : ℝ := (Real.sqrt L - Real.sqrt μ) / (Real.sqrt L + Real.sqrt μ)
    let γ : ℝ := 4 / (Real.sqrt L + Real.sqrt μ) ^ 2
    let ρ : ℝ := Real.sqrt μ / (Real.sqrt L + Real.sqrt μ)
    ((heavyBallODEMatrix H β γ).map Complex.ofReal).IsDiagonalizable ∧
    (∀ (i : Fin n) (ν : ℂ),
      (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
        ((heavyBallModeBlock β γ (hH.eigenvalues i)).map Complex.ofReal) *ᵥ v = ν • v) →
      ν.re = -ρ) ∧
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (u : ℝ → (Fin n ⊕ Fin n → ℝ)) (uStar : Fin n ⊕ Fin n → ℝ),
      (∀ t : ℝ, HasDerivAt u (heavyBallODEMatrix H β γ *ᵥ (u t - uStar)) t) →
      ∀ t : ℝ, 0 ≤ t →
        ‖WithLp.toLp (2 : ENNReal) (u t - uStar)‖ ≤
          C * Real.exp (-t * ρ) * ‖WithLp.toLp (2 : ENNReal) (u 0 - uStar)‖ := by
  intro β γ ρ
  have hsum : 0 < Real.sqrt L + Real.sqrt μ :=
    add_pos (Real.sqrt_pos.mpr (lt_of_lt_of_le hμ hμL)) (Real.sqrt_pos.mpr hμ)
  have h1β : 1 - β = 2 * Real.sqrt μ / (Real.sqrt L + Real.sqrt μ) := by
    simp only [β]; field_simp [hsum.ne']; ring
  have hT_diag : ∀ i,
      ((heavyBallModeBlock β γ (hH.eigenvalues i)).map Complex.ofReal).IsDiagonalizable :=
    fun i ↦ fin_two_isDiagonalizable_of_disc_ne_zero _
      (heavyBallModeBlock_disc_lt_zero hμ hμL (hμ_eig i)).ne
  have hT_eig : ∀ (i : Fin n) (ν : ℂ),
      (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
        ((heavyBallModeBlock β γ (hH.eigenvalues i)).map Complex.ofReal) *ᵥ v = ν • v) →
      ν.re = -ρ := by
    intro i ν hν
    have hbounds := fin_two_eigenvalue_re_le (heavyBallModeBlock β γ (hH.eigenvalues i)) ν hν
    dsimp only at hbounds
    have hre := hbounds.1 (heavyBallModeBlock_disc_lt_zero hμ hμL (hμ_eig i)).le
    have htr : heavyBallModeBlock β γ (hH.eigenvalues i) 0 0 +
        heavyBallModeBlock β γ (hH.eigenvalues i) 1 1 = -(1 - β) := by simp [heavyBallModeBlock]
    rw [htr, h1β] at hre
    rw [hre, show ρ = Real.sqrt μ / (Real.sqrt L + Real.sqrt μ) from rfl]; ring
  exact ⟨isDiagonalizable_of_block_twoByTwo (heavyBallODEMatrix H β γ) (blockOrthogonalUnit hH)
      (fun i ↦ heavyBallModeBlock β γ (hH.eigenvalues i)) (heavyBallModeBlock_conj hH β γ) hT_diag,
    hT_eig, decay_exists_const_of_block_twoByTwo (heavyBallODEMatrix H β γ)
      (blockOrthogonalUnit hH) (fun i ↦ heavyBallModeBlock β γ (hH.eigenvalues i)) ρ
      (heavyBallModeBlock_conj hH β γ) hT_diag (fun i ν hν ↦ (hT_eig i ν hν).le)⟩

end ConvergenceTheorems

end Papers.arxiv_1812_04634
