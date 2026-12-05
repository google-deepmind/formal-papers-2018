module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Amrein,
   "Adaptive Newton-Type Schemes Based on Projections", arXiv:1809.04337v2,
   https://arxiv.org/abs/1809.04337. Original paper copyright (c) 2018 Mario Amrein,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Optimization.SecondOrder.NewtonKantorovich
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Core Definitions and Projection Algebra for Adaptive Newton-Type Schemes

Core vector-field, discretization, solution-predicate, orthogonal-projection, and finite-dimensional
bridge definitions for Mario Amrein's *Adaptive Newton-Type Schemes Based on Projections*
(`arXiv:1809.04337v2`), built over `Mathlib`, `TauCeti`, and
`PaperLib.Optimization.SecondOrder.NewtonKantorovich`.

## Main declarations

- **Preconditioned and continuous Newton vector fields**: `precondField`, `precondField_def`,
  `precondField_apply`, `precondField_of_eq_zero`, `precondField_neg_id`, `continuousNewtonField`,
  `continuousNewtonField_def`, `continuousNewtonField_apply`, `continuousNewtonField_of_eq_zero`,
  `continuousNewtonField_eq_precondField`, `add_continuousNewtonField_eq_newtonStep`,
  `hasFDerivAt_continuousNewtonField_eq`, `hasFDerivAt_continuousNewtonField_eq_symm`.
- **Forward Euler discretization**: `eulerStep`, `eulerStep_def`, `eulerStep_apply`,
  `eulerStep_zero_step`, `eulerStep_of_eq_zero`, `eulerStep_one_continuousNewtonField`,
  `eulerIter`, `eulerIter_def`, `eulerIter_zero`, `eulerIter_succ`,
  `eulerIter_one_continuousNewtonField_eq_newtonIter`.
- **ODE and continuous Newton solution predicates**: `IsODESolOn`, `isODESolOn_def`,
  `isODESolOn_iff`, `IsODESolOn.apply_zero`, `IsODESolOn.continuousOn`, `IsODESolOn.mem`,
  `IsODESolOn.hasDerivWithinAt`, `IsODESolOn.mono`, `IsODESolOn.hasDerivAt`,
  `IsContinuousNewtonSolOn`, `isContinuousNewtonSolOn_def`, `isContinuousNewtonSolOn_iff`,
  `IsContinuousNewtonSolOn.toIsODESolOn`, `IsContinuousNewtonSolOn.isInvertible_fderiv`,
  `IsContinuousNewtonSolOn.mono`.
- **Orthogonal projection onto a vector**: `orthoProjVec`, `orthoProjVec_def`,
  `orthoProjVec_apply`, `orthoProjVec_zero_left`, `orthoProjVec_zero_right`, `orthoProjVec_self`,
  `orthoProjVec_smul_left`, `orthoProjVec_smul_right`, `orthoProjVec_add_left`,
  `orthoProjVec_sub_left`, `orthoProjVec_idempotent`, `inner_sub_orthoProjVec_self`,
  `norm_orthoProjVec_le`, `norm_sub_orthoProjVec_le_smul`, `orthoProjVec_eq_starProjection`.
- **Adaptive projection step and error indicator**: `adaptiveProjDir`, `adaptiveProjDir_def`,
  `adaptiveProjDir_apply`, `adaptiveProjStep`, `adaptiveProjStep_def`, `adaptiveProjStep_apply`,
  `projErrorIndicator`, `projErrorIndicator_def`, `projErrorIndicator_nonneg`,
  `projErrorIndicator_eq_zero_of_eq`, `projErrorIndicator_eq_abs_norm_sq_sub_div`,
  `projErrorIndicator_le_half_norm_sub`, `projErrorIndicator_le_half_norm_add`,
  `norm_sub_orthoProjVec_adaptiveProjDir_le`, `eulerStep_sub_adaptiveProjStep`,
  `sub_adaptiveProjStep_eq`, `norm_sub_adaptiveProjStep_le`.
- **Euclidean 2D and matrix bridges**: `isInvertible_toEuclideanCLM_iff_det_ne_zero`,
  `toEuclideanCLM_inverse_of_det_ne_zero`, `euclid2`, `euclid2_zero`, `euclid2_one`,
  `euclid2_ext_iff`, `euclid2_eta`, `euclid2_zero_zero`, `euclid2_add`, `euclid2_sub`,
  `euclid2_neg`, `euclid2_smul`, `euclid2_inner`, `euclid2_norm_sq`, `complexEquivEuclid2`,
  `complexEquivEuclid2_apply`, `complexEquivEuclid2_symm_apply`,
  `euclid2_orthoProjVec_projErrorIndicator_witness`.

## Source correspondence

- `arXiv:1809.04337v2`:
  - Section 1 (Eqs. (1)–(3)): `precondField`, `continuousNewtonField`, `eulerStep`, `eulerIter`,
    `IsODESolOn`.
  - Section 2 (Eqs. (5), (7)):
    `continuousNewtonField_eq_precondField`, `IsContinuousNewtonSolOn`.
  - Section 3 (Eqs. (9)–(11), (15)): `orthoProjVec`, `adaptiveProjDir`, `adaptiveProjStep`,
    `projErrorIndicator`, `eulerStep_sub_adaptiveProjStep`, `sub_adaptiveProjStep_eq`,
    `norm_sub_adaptiveProjStep_le`.
  - Section 4 (Examples 4.1–4.3):
    `isInvertible_toEuclideanCLM_iff_det_ne_zero`, `toEuclideanCLM_inverse_of_det_ne_zero`,
    `euclid2`, `complexEquivEuclid2`, `euclid2_orthoProjVec_projErrorIndicator_witness`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_1809_04337

/-! ### 1. Preconditioned and Continuous Newton Vector Fields -/

section PreconditionedAndNewton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Preconditioned vector field `x ↦ A x (f x)` associated with a root-finding map `f : E → E`
and an operator-valued preconditioner `A : E → E →L[ℝ] E`. -/
def precondField (A : E → E →L[ℝ] E) (f : E → E) (x : E) : E := A x (f x)

/-- Function-level defining formula for `precondField`. -/
theorem precondField_def (A : E → E →L[ℝ] E) (f : E → E) :
    precondField A f = fun x ↦ A x (f x) := rfl

/-- Pointwise evaluation formula for `precondField`. -/
@[simp, grind =]
theorem precondField_apply (A : E → E →L[ℝ] E) (f : E → E) (x : E) :
    precondField A f x = A x (f x) := rfl

/-- Every zero of `f` is a zero of `precondField A f`. -/
theorem precondField_of_eq_zero {A : E → E →L[ℝ] E} {f : E → E} {x : E} (hx : f x = 0) :
    precondField A f x = 0 := by simp [hx]

/-- Preconditioning by the constant negative identity `-id` recovers `-f`. -/
theorem precondField_neg_id (f : E → E) (x : E) :
    precondField (fun _ ↦ -ContinuousLinearMap.id ℝ E) f x = -f x := by simp

/-- The continuous Newton vector field `x ↦ -(fderiv ℝ f x).inverse (f x)`, using the totalized
continuous linear map inverse `ContinuousLinearMap.inverse`. -/
noncomputable def continuousNewtonField (f : E → E) (x : E) : E :=
  -(fderiv ℝ f x).inverse (f x)

/-- Function-level defining formula for `continuousNewtonField`. -/
theorem continuousNewtonField_def (f : E → E) :
    continuousNewtonField f = fun x ↦ -(fderiv ℝ f x).inverse (f x) := rfl

/-- Pointwise evaluation formula for `continuousNewtonField`. -/
@[simp, grind =]
theorem continuousNewtonField_apply (f : E → E) (x : E) :
    continuousNewtonField f x = -(fderiv ℝ f x).inverse (f x) := rfl

/-- Every zero of `f` is a zero of `continuousNewtonField f`. -/
theorem continuousNewtonField_of_eq_zero {f : E → E} {x : E} (hx : f x = 0) :
    continuousNewtonField f x = 0 := by simp [hx]

/-- `continuousNewtonField f` is `precondField` with preconditioner
`x ↦ -(fderiv ℝ f x).inverse`. -/
theorem continuousNewtonField_eq_precondField (f : E → E) :
    continuousNewtonField f = precondField (fun x ↦ -(fderiv ℝ f x).inverse) f := rfl

/-- Adding the continuous Newton vector field at `x` recovers
`PaperLib.Optimization.newtonStep f x`. -/
theorem add_continuousNewtonField_eq_newtonStep (f : E → E) (x : E) :
    x + continuousNewtonField f x = PaperLib.Optimization.newtonStep f x := by
  rw [continuousNewtonField_apply, PaperLib.Optimization.newtonStep_def, sub_eq_add_neg]

/-- When `f` has Fréchet derivative `L : E →L[ℝ] E` at `x`, `continuousNewtonField f x` equals
`-L.inverse (f x)`. -/
theorem hasFDerivAt_continuousNewtonField_eq {f : E → E} {L : E →L[ℝ] E} {x : E}
    (hf : HasFDerivAt f L x) :
    continuousNewtonField f x = -L.inverse (f x) := by
  rw [continuousNewtonField_apply, hf.fderiv]

/-- When `f` has invertible Fréchet derivative `(L : E →L[ℝ] E)` from `L : E ≃L[ℝ] E` at `x`,
`continuousNewtonField f x` equals `-L.symm (f x)`. -/
theorem hasFDerivAt_continuousNewtonField_eq_symm {f : E → E} {L : E ≃L[ℝ] E} {x : E}
    (hf : HasFDerivAt f (L : E →L[ℝ] E) x) :
    continuousNewtonField f x = -L.symm (f x) := by
  rw [hasFDerivAt_continuousNewtonField_eq hf, ContinuousLinearMap.inverse_equiv]
  rfl

end PreconditionedAndNewton

/-! ### 2. Forward Euler Discretization -/

section Euler

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- One forward Euler step `x + t • F x` along a vector field `F : E → E` with step size `t`. -/
def eulerStep (F : E → E) (t : ℝ) (x : E) : E := x + t • F x

/-- Function-level defining formula for `eulerStep`. -/
theorem eulerStep_def (F : E → E) (t : ℝ) : eulerStep F t = fun x ↦ x + t • F x := rfl

/-- Pointwise evaluation formula for `eulerStep`. -/
@[simp, grind =]
theorem eulerStep_apply (F : E → E) (t : ℝ) (x : E) : eulerStep F t x = x + t • F x := rfl

/-- A zero-step forward Euler update leaves `x` unchanged. -/
theorem eulerStep_zero_step (F : E → E) (x : E) : eulerStep F 0 x = x := by simp

/-- Every zero of `F` is a fixed point of `eulerStep F t`. -/
theorem eulerStep_of_eq_zero {F : E → E} {t : ℝ} {x : E} (hx : F x = 0) :
    eulerStep F t x = x := by simp [hx]

/-- Sequence of forward Euler iterates generated from `x₀` by step-size sequence `tSeq`. -/
def eulerIter (F : E → E) (tSeq : ℕ → ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | n + 1 => eulerStep F (tSeq n) (eulerIter F tSeq x₀ n)

/-- Initial iterate of `eulerIter` at index `0`. -/
@[simp, grind =]
theorem eulerIter_zero (F : E → E) (tSeq : ℕ → ℝ) (x₀ : E) : eulerIter F tSeq x₀ 0 = x₀ := rfl

/-- One-step recursion identity for `eulerIter`. -/
@[simp, grind =]
theorem eulerIter_succ (F : E → E) (tSeq : ℕ → ℝ) (x₀ : E) (n : ℕ) :
    eulerIter F tSeq x₀ (n + 1) = eulerStep F (tSeq n) (eulerIter F tSeq x₀ n) := rfl

/-- Defining formula for `eulerIter` via `Nat.rec`. -/
theorem eulerIter_def (F : E → E) (tSeq : ℕ → ℝ) (x₀ : E) (n : ℕ) :
    eulerIter F tSeq x₀ n = Nat.rec x₀ (fun k acc ↦ eulerStep F (tSeq k) acc) n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [eulerIter_succ, ih]

end Euler

section EulerNewtonBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Unit-step forward Euler along `continuousNewtonField f` coincides with
`PaperLib.Optimization.newtonStep f`. -/
theorem eulerStep_one_continuousNewtonField (f : E → E) (x : E) :
    eulerStep (continuousNewtonField f) 1 x = PaperLib.Optimization.newtonStep f x := by
  rw [eulerStep_apply, one_smul, add_continuousNewtonField_eq_newtonStep]

/-- Iterated unit-step forward Euler along `continuousNewtonField f` coincides with
`PaperLib.Optimization.newtonIter f`. -/
theorem eulerIter_one_continuousNewtonField_eq_newtonIter (f : E → E) (x₀ : E)
    (n : ℕ) :
    eulerIter (continuousNewtonField f) (fun _ ↦ 1) x₀ n =
      PaperLib.Optimization.newtonIter f x₀ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [eulerIter_succ, ih, eulerStep_one_continuousNewtonField,
      PaperLib.Optimization.newtonIter_succ]

end EulerNewtonBridge

/-! ### 3. ODE and Continuous Newton Solution Predicates -/

section ODESolutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Predicate asserting that `x : ℝ → E` solves the initial value problem `x'(t) = F (x t)`
within `s : Set ℝ` with `x 0 = x₀` and trajectory confined to `Ω : Set E`. -/
def IsODESolOn (F : E → E) (Ω : Set E) (x₀ : E) (s : Set ℝ) (x : ℝ → E) : Prop :=
  x 0 = x₀ ∧ ContinuousOn x s ∧ (∀ t ∈ s, x t ∈ Ω) ∧ ∀ t ∈ s, HasDerivWithinAt x (F (x t)) s t

/-- Defining equality for `IsODESolOn`. -/
theorem isODESolOn_def (F : E → E) (Ω : Set E) (x₀ : E) (s : Set ℝ) (x : ℝ → E) :
    IsODESolOn F Ω x₀ s x =
      (x 0 = x₀ ∧ ContinuousOn x s ∧ (∀ t ∈ s, x t ∈ Ω) ∧
        ∀ t ∈ s, HasDerivWithinAt x (F (x t)) s t) := rfl

/-- Characterization of `IsODESolOn` by its four defining conditions. -/
@[simp, grind =]
theorem isODESolOn_iff {F : E → E} {Ω : Set E} {x₀ : E} {s : Set ℝ} {x : ℝ → E} :
    IsODESolOn F Ω x₀ s x ↔
      x 0 = x₀ ∧ ContinuousOn x s ∧ (∀ t ∈ s, x t ∈ Ω) ∧
        ∀ t ∈ s, HasDerivWithinAt x (F (x t)) s t := Iff.rfl

section ODESolProjections

variable {F : E → E} {Ω : Set E} {x₀ : E} {s : Set ℝ} {x : ℝ → E}

/-- Initial condition `x 0 = x₀` of an ODE solution on `s`. -/
theorem IsODESolOn.apply_zero (hx : IsODESolOn F Ω x₀ s x) : x 0 = x₀ := hx.1

/-- Continuity of an ODE solution `x` on `s`. -/
theorem IsODESolOn.continuousOn (hx : IsODESolOn F Ω x₀ s x) : ContinuousOn x s := hx.2.1

/-- Domain membership `x t ∈ Ω` for every `t ∈ s`. -/
theorem IsODESolOn.mem (hx : IsODESolOn F Ω x₀ s x) {t : ℝ} (ht : t ∈ s) : x t ∈ Ω :=
  hx.2.2.1 t ht

/-- Derivative within `s` at `t ∈ s` for an ODE solution. -/
theorem IsODESolOn.hasDerivWithinAt (hx : IsODESolOn F Ω x₀ s x) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt x (F (x t)) s t :=
  hx.2.2.2 t ht

/-- Restriction of an ODE solution from `s` to a subset `u ⊆ s`. -/
theorem IsODESolOn.mono (hx : IsODESolOn F Ω x₀ s x) {u : Set ℝ} (hus : u ⊆ s) :
    IsODESolOn F Ω x₀ u x :=
  ⟨hx.apply_zero, hx.continuousOn.mono hus, fun _ ht ↦ hx.mem (hus ht),
    fun _ ht ↦ (hx.hasDerivWithinAt (hus ht)).mono hus⟩

/-- Unconstrained derivative `HasDerivAt` at an interior time `t` where `s ∈ 𝓝 t`. -/
theorem IsODESolOn.hasDerivAt (hx : IsODESolOn F Ω x₀ s x) {t : ℝ} (hts : s ∈ 𝓝 t) :
    HasDerivAt x (F (x t)) t :=
  (hx.hasDerivWithinAt (mem_of_mem_nhds hts)).hasDerivAt hts

end ODESolProjections

/-- Predicate asserting that `x : ℝ → E` solves the continuous Newton ODE for `f` on `s`
starting from `x₀`, remaining in `Ω` with invertible Fréchet derivative `fderiv ℝ f (x t)`
throughout `s`. -/
def IsContinuousNewtonSolOn (f : E → E) (Ω : Set E) (x₀ : E) (s : Set ℝ) (x : ℝ → E) : Prop :=
  IsODESolOn (continuousNewtonField f) Ω x₀ s x ∧ ∀ t ∈ s, (fderiv ℝ f (x t)).IsInvertible

/-- Defining equality for `IsContinuousNewtonSolOn`. -/
theorem isContinuousNewtonSolOn_def (f : E → E) (Ω : Set E) (x₀ : E) (s : Set ℝ) (x : ℝ → E) :
    IsContinuousNewtonSolOn f Ω x₀ s x =
      (IsODESolOn (continuousNewtonField f) Ω x₀ s x ∧
        ∀ t ∈ s, (fderiv ℝ f (x t)).IsInvertible) := rfl

/-- Characterization of `IsContinuousNewtonSolOn`. -/
@[simp, grind =]
theorem isContinuousNewtonSolOn_iff {f : E → E} {Ω : Set E} {x₀ : E} {s : Set ℝ} {x : ℝ → E} :
    IsContinuousNewtonSolOn f Ω x₀ s x ↔
      IsODESolOn (continuousNewtonField f) Ω x₀ s x ∧
        ∀ t ∈ s, (fderiv ℝ f (x t)).IsInvertible := Iff.rfl

section ContinuousNewtonProjections

variable {f : E → E} {Ω : Set E} {x₀ : E} {s : Set ℝ} {x : ℝ → E}

/-- Underlying `IsODESolOn` predicate of a continuous Newton solution. -/
theorem IsContinuousNewtonSolOn.toIsODESolOn (hx : IsContinuousNewtonSolOn f Ω x₀ s x) :
    IsODESolOn (continuousNewtonField f) Ω x₀ s x := hx.1

/-- Invertibility of `fderiv ℝ f (x t)` at every `t ∈ s` along a continuous Newton solution. -/
theorem IsContinuousNewtonSolOn.isInvertible_fderiv (hx : IsContinuousNewtonSolOn f Ω x₀ s x)
    {t : ℝ} (ht : t ∈ s) : (fderiv ℝ f (x t)).IsInvertible :=
  hx.2 t ht

/-- Restriction of a continuous Newton solution from `s` to a subset `u ⊆ s`. -/
theorem IsContinuousNewtonSolOn.mono (hx : IsContinuousNewtonSolOn f Ω x₀ s x) {u : Set ℝ}
    (hus : u ⊆ s) : IsContinuousNewtonSolOn f Ω x₀ u x :=
  ⟨hx.toIsODESolOn.mono hus, fun _ ht ↦ hx.isInvertible_fderiv (hus ht)⟩

end ContinuousNewtonProjections

end ODESolutions

/-! ### 4. Orthogonal Projection onto a Vector -/

section OrthoProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthogonal projection of `x : E` onto the line spanned by `y : E`, defined by
`(⟪x, y⟫_ℝ / ‖y‖ ^ 2) • y` (totalized to `0` when `y = 0`). -/
noncomputable def orthoProjVec (y x : E) : E := (⟪x, y⟫_ℝ / ‖y‖ ^ 2) • y

/-- Function-level defining formula for `orthoProjVec`. -/
theorem orthoProjVec_def (y : E) : orthoProjVec y = fun x ↦ (⟪x, y⟫_ℝ / ‖y‖ ^ 2) • y := rfl

/-- Pointwise evaluation formula for `orthoProjVec`. -/
@[simp, grind =]
theorem orthoProjVec_apply (y x : E) : orthoProjVec y x = (⟪x, y⟫_ℝ / ‖y‖ ^ 2) • y := rfl

/-- Projecting onto `0` gives `0`. -/
@[simp 1100, grind =]
theorem orthoProjVec_zero_left (x : E) : orthoProjVec (0 : E) x = 0 := by simp

/-- Projecting `0` onto any vector gives `0`. -/
@[simp 1100, grind =]
theorem orthoProjVec_zero_right (y : E) : orthoProjVec y 0 = 0 := by simp

/-- Projecting a nonzero vector `y` onto itself returns `y`. -/
theorem orthoProjVec_self {y : E} (hy : y ≠ 0) : orthoProjVec y y = y := by
  have hnorm : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)
  rw [orthoProjVec_apply, real_inner_self_eq_norm_sq, div_self hnorm, one_smul]

/-- Linearity of `orthoProjVec y` under scalar multiplication of the projected vector `x`. -/
theorem orthoProjVec_smul_left (y : E) (c : ℝ) (x : E) :
    orthoProjVec y (c • x) = c • orthoProjVec y x := by
  simp only [orthoProjVec_apply, inner_smul_left, RCLike.conj_to_real, mul_div_assoc', smul_smul]

/-- Invariance of `orthoProjVec` under nonzero scaling of the target direction `y`. -/
theorem orthoProjVec_smul_right {c : ℝ} (hc : c ≠ 0) (y x : E) :
    orthoProjVec (c • y) x = orthoProjVec y x := by
  by_cases hy : y = 0
  · simp [hy]
  have hnorm : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  simp only [orthoProjVec_apply, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    smul_smul]
  congr 1
  field_simp [hc, hnorm]

/-- Additivity of `orthoProjVec y` in the projected vector `x`. -/
theorem orthoProjVec_add_left (y x₁ x₂ : E) :
    orthoProjVec y (x₁ + x₂) = orthoProjVec y x₁ + orthoProjVec y x₂ := by
  simp only [orthoProjVec_apply, inner_add_left, add_div, add_smul]

/-- Subtraction compatibility of `orthoProjVec y` in the projected vector `x`. -/
theorem orthoProjVec_sub_left (y x₁ x₂ : E) :
    orthoProjVec y (x₁ - x₂) = orthoProjVec y x₁ - orthoProjVec y x₂ := by
  simp only [orthoProjVec_apply, inner_sub_left, sub_div, sub_smul]

/-- Idempotence of `orthoProjVec y`. -/
theorem orthoProjVec_idempotent (y x : E) :
    orthoProjVec y (orthoProjVec y x) = orthoProjVec y x := by
  by_cases hy : y = 0
  · simp [hy]
  conv_lhs =>
    rhs
    rw [orthoProjVec_apply]
  rw [orthoProjVec_smul_left, orthoProjVec_self hy, ← orthoProjVec_apply]

/-- Residual `x - orthoProjVec y x` is orthogonal to `y`. -/
theorem inner_sub_orthoProjVec_self (y x : E) : ⟪x - orthoProjVec y x, y⟫_ℝ = 0 := by
  by_cases hy : y = 0
  · simp [hy]
  have hnorm : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)
  rw [orthoProjVec_apply, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hnorm, sub_self]

/-- Characterization of `orthoProjVec y x` as Mathlib's `Submodule.starProjection` onto `ℝ ∙ y`. -/
theorem orthoProjVec_eq_starProjection (y x : E) :
    orthoProjVec y x = (ℝ ∙ y).starProjection x := by
  rw [orthoProjVec_apply, Submodule.starProjection_singleton, real_inner_comm]
  simp only [RCLike.ofReal_real_eq_id, id_eq]

/-- Nonexpansiveness `‖orthoProjVec y x‖ ≤ ‖x‖` of orthogonal projection onto a vector. -/
theorem norm_orthoProjVec_le (y x : E) : ‖orthoProjVec y x‖ ≤ ‖x‖ := by
  rw [orthoProjVec_eq_starProjection]
  exact (ℝ ∙ y).norm_starProjection_apply_le x

/-- Best-approximation optimality: `orthoProjVec y x` minimizes `‖x - c • y‖` over `c : ℝ`. -/
theorem norm_sub_orthoProjVec_le_smul {y x : E} (c : ℝ) :
    ‖x - orthoProjVec y x‖ ≤ ‖x - c • y‖ := by
  have hortho : ⟪x - orthoProjVec y x, orthoProjVec y x - c • y⟫_ℝ = 0 := by
    conv_lhs =>
      rhs
      lhs
      rw [orthoProjVec_apply]
    rw [← sub_smul, inner_smul_right, inner_sub_orthoProjVec_self, mul_zero]
  have hsplit : x - c • y = (x - orthoProjVec y x) + (orthoProjVec y x - c • y) := by
    abel
  have hsq : ‖x - orthoProjVec y x‖ ^ 2 ≤ ‖x - c • y‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, hortho, mul_zero, add_zero]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end OrthoProjection

/-! ### 5. Adaptive Projection Step and Error Indicator -/

section AdaptiveProjection

section Dir

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Secant direction `F x₀ + F (eulerStep F t x₀)` used in the adaptive projection step. -/
def adaptiveProjDir (F : E → E) (t : ℝ) (x₀ : E) : E :=
  F x₀ + F (eulerStep F t x₀)

/-- Function-level defining formula for `adaptiveProjDir`. -/
theorem adaptiveProjDir_def (F : E → E) (t : ℝ) :
    adaptiveProjDir F t = fun x₀ ↦ F x₀ + F (eulerStep F t x₀) := rfl

/-- Pointwise evaluation formula for `adaptiveProjDir`. -/
@[simp, grind =]
theorem adaptiveProjDir_apply (F : E → E) (t : ℝ) (x₀ : E) :
    adaptiveProjDir F t x₀ = F x₀ + F (eulerStep F t x₀) := rfl

end Dir

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Adaptive projected update `x₀ + t • orthoProjVec (adaptiveProjDir F t x₀) (F x₀)`. -/
noncomputable def adaptiveProjStep (F : E → E) (t : ℝ) (x₀ : E) : E :=
  x₀ + t • orthoProjVec (adaptiveProjDir F t x₀) (F x₀)

/-- Function-level defining formula for `adaptiveProjStep`. -/
theorem adaptiveProjStep_def (F : E → E) (t : ℝ) :
    adaptiveProjStep F t = fun x₀ ↦ x₀ + t • orthoProjVec (adaptiveProjDir F t x₀) (F x₀) := rfl

/-- Pointwise evaluation formula for `adaptiveProjStep`. -/
@[simp, grind =]
theorem adaptiveProjStep_apply (F : E → E) (t : ℝ) (x₀ : E) :
    adaptiveProjStep F t x₀ = x₀ + t • orthoProjVec (adaptiveProjDir F t x₀) (F x₀) := rfl

/-- Projection-based local error indicator
`γ(x₀, x₁) = ‖(2⁻¹ : ℝ) • (F x₀ + F x₁) - orthoProjVec (F x₀ + F x₁) (F x₀)‖`. -/
noncomputable def projErrorIndicator (F : E → E) (x₀ x₁ : E) : ℝ :=
  ‖(2⁻¹ : ℝ) • (F x₀ + F x₁) - orthoProjVec (F x₀ + F x₁) (F x₀)‖

/-- Defining formula for `projErrorIndicator`. -/
theorem projErrorIndicator_def (F : E → E) (x₀ x₁ : E) :
    projErrorIndicator F x₀ x₁ =
      ‖(2⁻¹ : ℝ) • (F x₀ + F x₁) - orthoProjVec (F x₀ + F x₁) (F x₀)‖ := rfl

/-- Nonnegativity of `projErrorIndicator`. -/
theorem projErrorIndicator_nonneg (F : E → E) (x₀ x₁ : E) :
    0 ≤ projErrorIndicator F x₀ x₁ := norm_nonneg _

/-- The projection error indicator vanishes whenever `F x₀ = F x₁`. -/
theorem projErrorIndicator_eq_zero_of_eq {F : E → E} {x₀ x₁ : E} (h : F x₀ = F x₁) :
    projErrorIndicator F x₀ x₁ = 0 := by
  rw [projErrorIndicator_def, ← h]
  by_cases h0 : F x₀ = 0
  · simp [h0]
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hsum : F x₀ + F x₀ = (2 : ℝ) • F x₀ := (two_smul ℝ (F x₀)).symm
  rw [hsum, orthoProjVec_smul_right h2, orthoProjVec_self h0, smul_smul]
  norm_num

/-- Closed-form expression for `projErrorIndicator F x₀ x₁` when `F x₀ + F x₁ ≠ 0`:
`projErrorIndicator F x₀ x₁ = |‖F x₁‖ ^ 2 - ‖F x₀‖ ^ 2| / (2 * ‖F x₀ + F x₁‖)`. -/
theorem projErrorIndicator_eq_abs_norm_sq_sub_div {F : E → E} {x₀ x₁ : E}
    (hv : F x₀ + F x₁ ≠ 0) :
    projErrorIndicator F x₀ x₁ = |‖F x₁‖ ^ 2 - ‖F x₀‖ ^ 2| / (2 * ‖F x₀ + F x₁‖) := by
  set v := F x₀ + F x₁
  have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hv_sq : ‖v‖ ^ 2 = ‖F x₀‖ ^ 2 + 2 * ⟪F x₀, F x₁⟫_ℝ + ‖F x₁‖ ^ 2 := norm_add_sq_real _ _
  have hinner : ⟪F x₀, v⟫_ℝ = ‖F x₀‖ ^ 2 + ⟪F x₀, F x₁⟫_ℝ := by
    rw [inner_add_right, real_inner_self_eq_norm_sq]
  have hcoeff : (2⁻¹ : ℝ) - ⟪F x₀, v⟫_ℝ / ‖v‖ ^ 2 =
      (‖F x₁‖ ^ 2 - ‖F x₀‖ ^ 2) / (2 * ‖v‖ ^ 2) := by
    field_simp [hv_norm]
    linarith
  rw [projErrorIndicator_def, orthoProjVec_apply, ← sub_smul, hcoeff, norm_smul, Real.norm_eq_abs,
    abs_div, abs_of_pos (by positivity : 0 < 2 * ‖v‖ ^ 2)]
  dsimp [v]
  field_simp [hv_norm]

/-- Half-difference bound `projErrorIndicator F x₀ x₁ ≤ 2⁻¹ * ‖F x₀ - F x₁‖`. -/
theorem projErrorIndicator_le_half_norm_sub (F : E → E) (x₀ x₁ : E) :
    projErrorIndicator F x₀ x₁ ≤ 2⁻¹ * ‖F x₀ - F x₁‖ := by
  rw [projErrorIndicator_def]
  by_cases hv : F x₀ + F x₁ = 0
  · rw [hv, smul_zero, orthoProjVec_zero_left, sub_zero, norm_zero]
    positivity
  have hdecomp : F x₀ = (2⁻¹ : ℝ) • (F x₀ + F x₁) + (2⁻¹ : ℝ) • (F x₀ - F x₁) := by
    rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ (F x₀), smul_smul]
    norm_num
  have hproj : orthoProjVec (F x₀ + F x₁) (F x₀) =
      (2⁻¹ : ℝ) • (F x₀ + F x₁) + (2⁻¹ : ℝ) • orthoProjVec (F x₀ + F x₁) (F x₀ - F x₁) := by
    calc
      orthoProjVec (F x₀ + F x₁) (F x₀)
        = orthoProjVec (F x₀ + F x₁) ((2⁻¹ : ℝ) • (F x₀ + F x₁) + (2⁻¹ : ℝ) • (F x₀ - F x₁)) := by
          rw [← hdecomp]
      _ = (2⁻¹ : ℝ) • (F x₀ + F x₁) + (2⁻¹ : ℝ) • orthoProjVec (F x₀ + F x₁) (F x₀ - F x₁) := by
          rw [orthoProjVec_add_left, orthoProjVec_smul_left, orthoProjVec_smul_left,
            orthoProjVec_self hv]
  have hvec : (2⁻¹ : ℝ) • (F x₀ + F x₁) - orthoProjVec (F x₀ + F x₁) (F x₀) =
      -((2⁻¹ : ℝ) • orthoProjVec (F x₀ + F x₁) (F x₀ - F x₁)) := by
    rw [hproj]
    abel
  rw [hvec, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
  gcongr
  exact norm_orthoProjVec_le _ _

/-- Half-sum-of-norms bound `projErrorIndicator F x₀ x₁ ≤ 2⁻¹ * (‖F x₀‖ + ‖F x₁‖)`. -/
theorem projErrorIndicator_le_half_norm_add (F : E → E) (x₀ x₁ : E) :
    projErrorIndicator F x₀ x₁ ≤ 2⁻¹ * (‖F x₀‖ + ‖F x₁‖) := by
  refine (projErrorIndicator_le_half_norm_sub F x₀ x₁).trans ?_
  gcongr
  exact norm_sub_le _ _

/-- Distance from `F x₀` to its projection onto `F x₀ + F x₁` is bounded by `‖F x₁‖`. -/
theorem norm_sub_orthoProjVec_adaptiveProjDir_le (F : E → E) (x₀ x₁ : E) :
    ‖F x₀ - orthoProjVec (F x₀ + F x₁) (F x₀)‖ ≤ ‖F x₁‖ := by
  calc
    ‖F x₀ - orthoProjVec (F x₀ + F x₁) (F x₀)‖
      ≤ ‖F x₀ - (1 : ℝ) • (F x₀ + F x₁)‖ := norm_sub_orthoProjVec_le_smul 1
    _ = ‖F x₁‖ := by rw [one_smul, sub_add_cancel_left, norm_neg]

/-- Difference between the forward Euler step and the adaptive projection step. -/
theorem eulerStep_sub_adaptiveProjStep (F : E → E) (t : ℝ) (x₀ : E) :
    eulerStep F t x₀ - adaptiveProjStep F t x₀ =
      t • (F x₀ - orthoProjVec (adaptiveProjDir F t x₀) (F x₀)) := by
  simp only [eulerStep_apply, adaptiveProjStep_apply, add_sub_add_left_eq_sub, smul_sub]

/-- Algebraic decomposition of `x t - adaptiveProjStep F t x₀` into the trapezoidal residual
plus `t` times the projection residual. -/
theorem sub_adaptiveProjStep_eq (x : ℝ → E) (F : E → E) (t : ℝ) (x₀ : E) :
    x t - adaptiveProjStep F t x₀ =
      (x t - eulerStep F t x₀ - (t / 2) • (F (eulerStep F t x₀) - F x₀)) +
        t • ((2⁻¹ : ℝ) • (F x₀ + F (eulerStep F t x₀)) -
          orthoProjVec (adaptiveProjDir F t x₀) (F x₀)) := by
  simp only [eulerStep_apply, adaptiveProjStep_apply, div_eq_mul_inv]
  module

/-- Norm estimate for `x t - adaptiveProjStep F t x₀` separating the trapezoidal quadrature error
from `|t| * projErrorIndicator F x₀ (eulerStep F t x₀)`. -/
theorem norm_sub_adaptiveProjStep_le (x : ℝ → E) (F : E → E) (t : ℝ) (x₀ : E) :
    ‖x t - adaptiveProjStep F t x₀‖ ≤
      ‖x t - eulerStep F t x₀ - (t / 2) • (F (eulerStep F t x₀) - F x₀)‖ +
        |t| * projErrorIndicator F x₀ (eulerStep F t x₀) := by
  rw [sub_adaptiveProjStep_eq]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, Real.norm_eq_abs, projErrorIndicator_def, adaptiveProjDir_apply]

end AdaptiveProjection

/-! ### 6. Euclidean 2D and Matrix Bridges -/

section Euclidean2DAndMatrix

/-- Invertibility of the continuous linear map `Matrix.toEuclideanCLM M` on
`EuclideanSpace ℝ n` is equivalent to `M.det ≠ 0`. -/
theorem isInvertible_toEuclideanCLM_iff_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) M).IsInvertible ↔ M.det ≠ 0 := by
  constructor
  · rintro ⟨e, he⟩
    rw [← Matrix.det_toEuclideanCLM (𝕜 := ℝ) M, ← he]
    exact ((e.toLinearEquiv).isUnit_det').ne_zero
  · intro hM
    exact ⟨Matrix.toEuclideanCLE (𝕜 := ℝ) M hM, Matrix.coe_toEuclideanCLE (𝕜 := ℝ) M hM⟩

/-- When `M.det ≠ 0`, the inverse of `Matrix.toEuclideanCLM M` is
`Matrix.toEuclideanCLM M⁻¹`. -/
theorem toEuclideanCLM_inverse_of_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.det ≠ 0) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) M).inverse = Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹ := by
  rw [← Matrix.coe_toEuclideanCLE (𝕜 := ℝ) M hM, ContinuousLinearMap.inverse_equiv]
  ext x
  simp [Matrix.toEuclideanCLE_symm_apply]

/-- Constructor for elements of `EuclideanSpace ℝ (Fin 2)` from real coordinates `(x, y)`. -/
def euclid2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm ![x, y]

/-- First coordinate of `euclid2 x y`. -/
@[simp]
theorem euclid2_zero (x y : ℝ) : euclid2 x y 0 = x := rfl

/-- Second coordinate of `euclid2 x y`. -/
@[simp]
theorem euclid2_one (x y : ℝ) : euclid2 x y 1 = y := rfl

/-- Coordinatewise equality characterization for `euclid2`. -/
@[simp]
theorem euclid2_ext_iff (x₁ y₁ x₂ y₂ : ℝ) :
    euclid2 x₁ y₁ = euclid2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h,
      by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Every vector in `EuclideanSpace ℝ (Fin 2)` equals `euclid2 (v 0) (v 1)`. -/
theorem euclid2_eta (v : EuclideanSpace ℝ (Fin 2)) : euclid2 (v 0) (v 1) = v := by
  ext i
  fin_cases i <;> rfl

/-- `euclid2 0 0` equals the zero vector. -/
@[simp]
theorem euclid2_zero_zero : euclid2 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

/-- Coordinatewise addition formula for `euclid2`. -/
theorem euclid2_add (x₁ y₁ x₂ y₂ : ℝ) :
    euclid2 x₁ y₁ + euclid2 x₂ y₂ = euclid2 (x₁ + x₂) (y₁ + y₂) := by
  ext i
  fin_cases i <;> rfl

/-- Coordinatewise subtraction formula for `euclid2`. -/
theorem euclid2_sub (x₁ y₁ x₂ y₂ : ℝ) :
    euclid2 x₁ y₁ - euclid2 x₂ y₂ = euclid2 (x₁ - x₂) (y₁ - y₂) := by
  ext i
  fin_cases i <;> rfl

/-- Coordinatewise negation formula for `euclid2`. -/
theorem euclid2_neg (x y : ℝ) : -euclid2 x y = euclid2 (-x) (-y) := by
  ext i
  fin_cases i <;> rfl

/-- Coordinatewise scalar multiplication formula for `euclid2`. -/
theorem euclid2_smul (c x y : ℝ) : c • euclid2 x y = euclid2 (c * x) (c * y) := by
  ext i
  fin_cases i <;> rfl

/-- Explicit inner product formula on `EuclideanSpace ℝ (Fin 2)` in `euclid2` coordinates. -/
theorem euclid2_inner (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪euclid2 x₁ y₁, euclid2 x₂ y₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- Squared Euclidean norm formula for `euclid2 x y`. -/
theorem euclid2_norm_sq (x y : ℝ) : ‖euclid2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, euclid2_zero, euclid2_one]

/-- Real-linear isometric equivalence identifying `ℂ` with `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def complexEquivEuclid2 : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr

/-- Forward evaluation of `complexEquivEuclid2` on `z : ℂ`. -/
@[simp]
theorem complexEquivEuclid2_apply (z : ℂ) : complexEquivEuclid2 z = euclid2 z.re z.im := by
  ext i
  fin_cases i <;> rfl

/-- Inverse evaluation of `complexEquivEuclid2` on `v : EuclideanSpace ℝ (Fin 2)`. -/
@[simp]
theorem complexEquivEuclid2_symm_apply (v : EuclideanSpace ℝ (Fin 2)) :
    complexEquivEuclid2.symm v = v 0 + v 1 * Complex.I := rfl

/-- Non-degenerate sanity check on `EuclideanSpace ℝ (Fin 2)` evaluating `orthoProjVec` and
`projErrorIndicator` on nonzero non-collinear vectors. -/
theorem euclid2_orthoProjVec_projErrorIndicator_witness :
    orthoProjVec (euclid2 3 4) (euclid2 3 0) = euclid2 (27 / 25) (36 / 25) ∧
      projErrorIndicator id (euclid2 3 0) (euclid2 0 4) = 7 / 10 := by
  have hsum : euclid2 3 0 + euclid2 0 4 = euclid2 3 4 := by
    rw [euclid2_add]
    norm_num
  have hv_ne : euclid2 3 4 ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp at h0
  have hnorm_sq : ‖euclid2 3 4‖ ^ 2 = 25 := by
    rw [euclid2_norm_sq]
    norm_num
  have hnorm : ‖euclid2 3 4‖ = 5 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), hnorm_sq]
    norm_num
  have hnorm0 : ‖euclid2 3 0‖ ^ 2 = 9 := by
    rw [euclid2_norm_sq]
    norm_num
  have hnorm1 : ‖euclid2 0 4‖ ^ 2 = 16 := by
    rw [euclid2_norm_sq]
    norm_num
  constructor
  · rw [orthoProjVec_apply, euclid2_inner, hnorm_sq, euclid2_smul]
    norm_num
  · have hne : id (euclid2 3 0) + id (euclid2 0 4) ≠ 0 := by simpa [hsum] using hv_ne
    rw [projErrorIndicator_eq_abs_norm_sq_sub_div hne]
    simp only [id_eq, hsum, hnorm, hnorm0, hnorm1]
    norm_num

end Euclidean2DAndMatrix

end Papers.arxiv_1809_04337
