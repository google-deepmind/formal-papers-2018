module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Kolar, Hubert Rams, Markus Schöberl,
   "Application of Symmetry Groups to the Observability Analysis of Partial Differential
   Equations", arXiv:1804.01717 (v1), https://arxiv.org/abs/1804.01717. Original paper copyright
   (c) 2018 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1804_01717.LinearObservability
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Linear Wave Equation Observability Example (Section V-A)

Explicit formal verification of Section V-A of Kolar, Rams, and Schöberl (`arXiv:1804.01717v1`),
together with energy
uniqueness, explicit well-posedness, and unconditional non-observability, under standard Lean
axioms:

1. **System (`linearWaveExSys`)**: `∂_t x¹ = x²`, `∂_t x² = ∂_z² x¹ + u`, Dirichlet BCs
   `x¹(0, t) = x¹(1, t) = 0`, and midpoint displacement output `y(t) = x¹(1/2, t)` at `z₀ = 1/2`.
2. **Non-observable homogeneous mode (`linearWaveExSol`)**:
   `x¹(z, t) = sin(2π z) cos(2π t)`, `x²(z, t) = -2π sin(2π z) sin(2π t)` solves the homogeneous
   PDE + BCs globally with zero output; its initial state `linearWaveExInit = ![sin(2π z), 0]`
   belongs to the non-observable subspace and is nonzero at `z = 1/4`.
3. **Symmetry group & Theorem 2 (`linearWaveExVF`, `linearWaveExFlow`)**:
   `v = sin(2π z) cos(2π t) ∂_{x¹} - 2π sin(2π z) sin(2π t) ∂_{x²}` satisfies all Lie-derivative
   conditions of Theorem 2, generates `linearWaveExFlow`, and proves
   `¬ linearWaveExSys.toNonlinearOutputPDESystem.IsObservableOn T U (X₀ : Set _)`.
4. **Energy uniqueness & unconditional non-observability**: conservation of
   `E(t) = (1/2) ∫₀¹ ((∂_z w₁)² + w₂²) dz` along homogeneous solutions yields
   `linearWaveExSys_homog_eq_zero`, `linearWaveExSys_unique_of_same_initial_input`,
   `linearWaveExSys_isWellPosedOn`, and `linearWaveExSys_not_observableOn_witness` on both `[0, ∞)`
   and `[0, τ]`.

## Main declarations

- `linearWaveExSys`, `linearWaveExSys_isSmooth`, `linearWaveExSys_isRegularBC`.
- `linearWaveExSol`, `linearWaveExSol_contDiff`, `linearWaveExSol_isGlobalHomogeneous`,
  `linearWaveExSol_isHomogeneousPDESolution`, `linearWaveExSol_linearOutput_eq_zero`.
- `linearWaveExInit`, `linearWaveExInit_mem_nonObservableSubspace`, `linearWaveExVF`,
  `linearWaveExVF_lieDeriv_conds`, `linearWaveExFlow`, `linearWaveExSys_not_observableOn`.
- `linearWaveExSys_homog_eq_zero`, `linearWaveExSys_unique_of_same_initial_input`,
  `linearWaveExStateSet`, `linearWaveExSys_isWellPosedOn`,
  `linearWaveExSys_not_observableOn_witness`, `linearWaveExSys_not_observableOn_nonnegTimeDom`,
  `linearWaveExSys_not_observableOn_finiteTimeDom`.

## Source correspondence

- Kolar, Rams, and Schöberl (`arXiv:1804.01717v1`, MTNS 2018), Section V-A
  (linear wave equation observability example).

-/

public section

noncomputable section

namespace Papers.arxiv_1804_01717

open Filter Function Manifold MeasureTheory Set TopologicalSpace
open scoped ContDiff Manifold Matrix Matrix.Norms.Elementwise Topology

/-! ### 1. Linear wave equation system (Section V-A) -/

section LinearWaveSystem

/-- Linear wave equation on `[0, 1] × T` (Section V-A):
`∂_t x¹ = x²`, `∂_t x² = ∂_z² x¹ + u`, Dirichlet BCs `x¹(0, t) = x¹(1, t) = 0`, and midpoint
point output `y = x¹(1/2, t)` at `z₀ = 1/2`. -/
def linearWaveExSys : LinearPDESystem 2 1 1 where
  A := fun _ ↦ Matrix.of ![![0, 1], ![0, 0]]
  Az := fun _ ↦ 0
  Azz := fun _ ↦ Matrix.of ![![0, 0], ![1, 0]]
  B := fun _ ↦ ![0, 1]
  G := Matrix.of ![![1, 0]]
  Gz := 0
  H := Matrix.of ![![1, 0]]
  Hz := 0
  z₀ := 1 / 2
  hz₀ := ⟨by norm_num, by norm_num⟩
  C := ![1, 0]
  Cz := 0

@[simp] theorem linearWaveExSys_A (z : ℝ) :
    linearWaveExSys.A z = Matrix.of ![![0, 1], ![0, 0]] := by rfl
@[simp] theorem linearWaveExSys_Az (z : ℝ) : linearWaveExSys.Az z = 0 := by rfl
@[simp] theorem linearWaveExSys_Azz (z : ℝ) :
    linearWaveExSys.Azz z = Matrix.of ![![0, 0], ![1, 0]] := by rfl
@[simp] theorem linearWaveExSys_B (z : ℝ) : linearWaveExSys.B z = ![0, 1] := by rfl
@[simp] theorem linearWaveExSys_G : linearWaveExSys.G = Matrix.of ![![1, 0]] := by rfl
@[simp] theorem linearWaveExSys_Gz : linearWaveExSys.Gz = 0 := by rfl
@[simp] theorem linearWaveExSys_H : linearWaveExSys.H = Matrix.of ![![1, 0]] := by rfl
@[simp] theorem linearWaveExSys_Hz : linearWaveExSys.Hz = 0 := by rfl
@[simp] theorem linearWaveExSys_z₀ : linearWaveExSys.z₀ = 1 / 2 := by rfl
@[simp] theorem linearWaveExSys_C : linearWaveExSys.C = ![1, 0] := by rfl
@[simp] theorem linearWaveExSys_Cz : linearWaveExSys.Cz = 0 := by rfl

/-- Smoothness (`C^∞`) of `linearWaveExSys`. -/
theorem linearWaveExSys_isSmooth : linearWaveExSys.IsSmooth := by
  rw [LinearPDESystem.isSmooth_iff]
  exact ⟨contDiff_const, contDiff_const, contDiff_const, contDiff_const⟩

/-- Maximal-rank Dirichlet boundary condition regularity for `linearWaveExSys`. -/
theorem linearWaveExSys_isRegularBC : linearWaveExSys.IsRegularBC := by
  rw [LinearPDESystem.isRegularBC_iff]
  refine ⟨fun y ↦ ⟨(![y 0, 0], 0), ?_⟩, fun y ↦ ⟨(![y 0, 0], 0), ?_⟩⟩ <;>
  · ext i; fin_cases i
    simp

end LinearWaveSystem

/-! ### 2. Explicit homogeneous mode, Lie-derivative verification, and symmetry flow -/

section LinearWaveMode

/-- Explicit non-observable homogeneous solution (Section V-A):
`x¹(z, t) = sin(2π z) cos(2π t)`, `x²(z, t) = -2π sin(2π z) sin(2π t)`. -/
def linearWaveExSol (p : ℝ × ℝ) : Fin 2 → ℝ :=
  ![Real.sin (2 * Real.pi * p.1) * Real.cos (2 * Real.pi * p.2),
    -2 * Real.pi * Real.sin (2 * Real.pi * p.1) * Real.sin (2 * Real.pi * p.2)]

theorem linearWaveExSol_def (p : ℝ × ℝ) :
    linearWaveExSol p =
      ![Real.sin (2 * Real.pi * p.1) * Real.cos (2 * Real.pi * p.2),
        -2 * Real.pi * Real.sin (2 * Real.pi * p.1) * Real.sin (2 * Real.pi * p.2)] := by rfl

/-- `linearWaveExSol` is `C^∞` on `ℝ × ℝ`. -/
theorem linearWaveExSol_contDiff : ContDiff ℝ ∞ linearWaveExSol := by
  have hsol : linearWaveExSol = fun p ↦
      ![Real.sin (2 * Real.pi * p.1) * Real.cos (2 * Real.pi * p.2),
        -2 * Real.pi * Real.sin (2 * Real.pi * p.1) * Real.sin (2 * Real.pi * p.2)] :=
    funext linearWaveExSol_def
  rw [hsol]
  have hz : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ 2 * Real.pi * p.1) :=
    contDiff_const.mul contDiff_fst
  have ht : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ 2 * Real.pi * p.2) :=
    contDiff_const.mul contDiff_snd
  have h0 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
      Real.sin (2 * Real.pi * p.1) * Real.cos (2 * Real.pi * p.2)) :=
    (Real.contDiff_sin.comp hz).mul (Real.contDiff_cos.comp ht)
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
      -2 * Real.pi * Real.sin (2 * Real.pi * p.1) * Real.sin (2 * Real.pi * p.2)) :=
    ((contDiff_const.mul (Real.contDiff_sin.comp hz)).mul (Real.contDiff_sin.comp ht))
  exact contDiff_pi.mpr fun i ↦ by fin_cases i <;> assumption

private lemma fderiv_apply_eq_of_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {p v : E} {d : F}
    (hf : DifferentiableAt ℝ f p) (hd : HasDerivAt (fun s : ℝ ↦ f (p + s • v)) d 0) :
    fderiv ℝ f p v = d := by
  have hline : HasDerivAt (fun s : ℝ ↦ p + s • v) v 0 := by
    have h0 : HasDerivAt (fun s : ℝ ↦ p + s • v) ((0 : E) + (1 : ℝ) • v) 0 :=
      (hasDerivAt_const (0 : ℝ) p).add ((hasDerivAt_id (0 : ℝ)).smul_const v)
    exact h0.congr_deriv (by simp)
  have hcomp : HasDerivAt (fun s : ℝ ↦ f (p + s • v)) (fderiv ℝ f p v) 0 := by
    have hfd : HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]; exact hf.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hline
  exact hcomp.unique hd

private lemma hasDerivAt_shift_mul (a : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * (a + s)) (2 * Real.pi) 0 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ a + s) (0 + 1) 0 :=
    (hasDerivAt_const (0 : ℝ) a).add (hasDerivAt_id (0 : ℝ))
  simpa [mul_one] using h1.const_mul (2 * Real.pi)

private lemma linearWaveExSol_fderiv_z (p : ℝ × ℝ) :
    fderiv ℝ linearWaveExSol p (1, 0) =
      ![2 * Real.pi * Real.cos (2 * Real.pi * p.1) * Real.cos (2 * Real.pi * p.2),
        -(2 * Real.pi) ^ 2 * Real.cos (2 * Real.pi * p.1) * Real.sin (2 * Real.pi * p.2)] := by
  refine fderiv_apply_eq_of_line (linearWaveExSol_contDiff.differentiable (by simp) p) ?_
  have hsin := (hasDerivAt_shift_mul p.1).sin
  simp only [add_zero] at hsin
  have hfn : (fun s : ℝ ↦ linearWaveExSol (p + s • (1, 0))) = fun s ↦
      ![Real.sin (2 * Real.pi * (p.1 + s)) * Real.cos (2 * Real.pi * p.2),
        -2 * Real.pi * Real.sin (2 * Real.pi * (p.1 + s)) * Real.sin (2 * Real.pi * p.2)] := by
    funext s; rw [linearWaveExSol_def]; simp
  rw [hfn, hasDerivAt_pi]; intro i; fin_cases i
  · exact (hsin.mul_const (Real.cos (2 * Real.pi * p.2))).congr_deriv
      (by dsimp [Matrix.vecCons, Fin.cases]; ring)
  · exact ((hsin.const_mul (-2 * Real.pi)).mul_const
      (Real.sin (2 * Real.pi * p.2))).congr_deriv
      (by dsimp [Matrix.vecCons, Fin.cases, Fin.cons]; ring)

private lemma linearWaveExSol_fderiv_t (p : ℝ × ℝ) :
    fderiv ℝ linearWaveExSol p (0, 1) =
      ![-2 * Real.pi * Real.sin (2 * Real.pi * p.1) * Real.sin (2 * Real.pi * p.2),
        -(2 * Real.pi) ^ 2 * Real.sin (2 * Real.pi * p.1) * Real.cos (2 * Real.pi * p.2)] := by
  refine fderiv_apply_eq_of_line (linearWaveExSol_contDiff.differentiable (by simp) p) ?_
  have hcos := (hasDerivAt_shift_mul p.2).cos
  have hsin := (hasDerivAt_shift_mul p.2).sin
  simp only [add_zero] at hcos hsin
  have hfn : (fun s : ℝ ↦ linearWaveExSol (p + s • (0, 1))) = fun s ↦
      ![Real.sin (2 * Real.pi * p.1) * Real.cos (2 * Real.pi * (p.2 + s)),
        -2 * Real.pi * Real.sin (2 * Real.pi * p.1) * Real.sin (2 * Real.pi * (p.2 + s))] := by
    funext s; rw [linearWaveExSol_def]; simp
  rw [hfn, hasDerivAt_pi]; intro i; fin_cases i
  · exact (hcos.const_mul (Real.sin (2 * Real.pi * p.1))).congr_deriv (by simp; ring)
  · exact (hsin.const_mul (-2 * Real.pi * Real.sin (2 * Real.pi * p.1))).congr_deriv
      (by simp; ring)

private lemma linearWaveExSol_fderiv_zz (p : ℝ × ℝ) :
    fderiv ℝ (fun y ↦ fderiv ℝ linearWaveExSol y (1, 0)) p (1, 0) =
      ![-(2 * Real.pi) ^ 2 * Real.sin (2 * Real.pi * p.1) * Real.cos (2 * Real.pi * p.2),
        (2 * Real.pi) ^ 3 * Real.sin (2 * Real.pi * p.1) * Real.sin (2 * Real.pi * p.2)] := by
  have hdiff : DifferentiableAt ℝ (fun y ↦ fderiv ℝ linearWaveExSol y (1, 0)) p :=
    ((linearWaveExSol_contDiff.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
      p).clm_apply (differentiableAt_const (1, 0))
  refine fderiv_apply_eq_of_line hdiff ?_
  have hfun : (fun s : ℝ ↦ fderiv ℝ linearWaveExSol (p + s • (1, 0)) (1, 0)) = fun s ↦
      ![2 * Real.pi * Real.cos (2 * Real.pi * (p.1 + s)) * Real.cos (2 * Real.pi * p.2),
        -(2 * Real.pi) ^ 2 * Real.cos (2 * Real.pi * (p.1 + s)) *
          Real.sin (2 * Real.pi * p.2)] := by
    funext s; rw [linearWaveExSol_fderiv_z]; simp
  rw [hfun]
  have hcos := (hasDerivAt_shift_mul p.1).cos
  simp only [add_zero] at hcos
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · exact ((hcos.const_mul (2 * Real.pi)).mul_const (Real.cos (2 * Real.pi * p.2))).congr_deriv
      (by dsimp [Matrix.vecCons, Fin.cases]; ring)
  · exact ((hcos.const_mul (-(2 * Real.pi) ^ 2)).mul_const
      (Real.sin (2 * Real.pi * p.2))).congr_deriv
      (by dsimp [Matrix.vecCons, Fin.cases, Fin.cons]; ring)

/-- `linearWaveExSol` globally solves the homogeneous linear wave PDE (Section V-A),
Dirichlet boundary conditions (Section V-A), and zero output condition
(Section V-A) everywhere on `ℝ × ℝ`. -/
theorem linearWaveExSol_isGlobalHomogeneous :
    (∀ p : ℝ × ℝ, partialT linearWaveExSol Set.univ p =
      linearWaveExSys.A p.1 *ᵥ linearWaveExSol p +
      linearWaveExSys.Az p.1 *ᵥ partialZ linearWaveExSol Set.univ p +
      linearWaveExSys.Azz p.1 *ᵥ
        partialZ (partialZ linearWaveExSol Set.univ) Set.univ p) ∧
    (∀ t : ℝ, linearWaveExSys.G *ᵥ linearWaveExSol (0, t) +
      linearWaveExSys.Gz *ᵥ partialZ linearWaveExSol Set.univ (0, t) = 0) ∧
    (∀ t : ℝ, linearWaveExSys.H *ᵥ linearWaveExSol (1, t) +
      linearWaveExSys.Hz *ᵥ partialZ linearWaveExSol Set.univ (1, t) = 0) ∧
    (∀ t : ℝ, dotProduct linearWaveExSys.C (linearWaveExSol (linearWaveExSys.z₀, t)) +
      dotProduct linearWaveExSys.Cz (partialZ linearWaveExSol Set.univ (linearWaveExSys.z₀, t)) =
        0) := by
  have ht_eq (p : ℝ × ℝ) : partialT linearWaveExSol Set.univ p =
      fderiv ℝ linearWaveExSol p (0, 1) := by rw [partialT_univ]
  have hzz_eq (p : ℝ × ℝ) : partialZ (partialZ linearWaveExSol Set.univ) Set.univ p =
      fderiv ℝ (fun y ↦ fderiv ℝ linearWaveExSol y (1, 0)) p (1, 0) := by
    rw [funext (partialZ_univ linearWaveExSol), partialZ_univ]
  refine ⟨fun p ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [ht_eq, hzz_eq, linearWaveExSol_fderiv_t, linearWaveExSol_fderiv_zz]
    ext i; fin_cases i <;> simp [linearWaveExSol_def]
  · ext i; fin_cases i; simp [linearWaveExSol_def]
  · ext i; fin_cases i
    simp [linearWaveExSol_def, show (2 : ℝ) * Real.pi * 1 = 2 * Real.pi by ring, Real.sin_two_pi]
  · rw [linearWaveExSys_C, linearWaveExSys_Cz, linearWaveExSys_z₀, linearWaveExSol_def]
    simp only [one_div, Matrix.cons_dotProduct, one_mul, zero_mul, Matrix.dotProduct_of_isEmpty,
      add_zero, zero_dotProduct, Matrix.vecHead, Matrix.cons_val_zero]
    rw [show (2 : ℝ) * Real.pi * 2⁻¹ = Real.pi by ring, Real.sin_pi, zero_mul]

/-- `linearWaveExSol` is a smooth homogeneous PDE solution on `[0, 1] × T` for any
`UniqueDiffOn ℝ T` (Section V-A). -/
theorem linearWaveExSol_isHomogeneousPDESolution {T : Set ℝ} (hT : UniqueDiffOn ℝ T) :
    linearWaveExSys.IsHomogeneousPDESolution T linearWaveExSol := by
  rw [LinearPDESystem.isHomogeneousPDESolution_iff]
  have hU := uniqueDiffOn_closedSpatial_prod hT
  have hdiff := linearWaveExSol_contDiff.differentiable (by simp)
  have hdz_eq : Set.EqOn (partialZ linearWaveExSol (closedSpatialDom ×ˢ T))
      (fun y ↦ fderiv ℝ linearWaveExSol y (1, 0)) (closedSpatialDom ×ˢ T) := fun r hr ↦
    partialZ_eq_fderiv (hdiff r) (hU r hr)
  refine ⟨linearWaveExSol_contDiff.contDiffOn, fun p hp ↦ ?_, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · have hc : p ∈ closedSpatialDom ×ˢ T := ⟨spatialDom_subset_closedSpatialDom hp.1, hp.2⟩
    have hpde := linearWaveExSol_isGlobalHomogeneous.1 p
    rw [partialT_univ, funext (partialZ_univ linearWaveExSol), partialZ_univ] at hpde
    rw [partialT_eq_fderiv (hdiff p) (hU p hc), partialZ_eq_fderiv (hdiff p) (hU p hc),
      partialZ_def, fderivWithin_congr hdz_eq (hdz_eq hc), ← partialZ_def,
      partialZ_eq_fderiv (((linearWaveExSol_contDiff.fderiv_right (m := 1)
        (by norm_num)).differentiable one_ne_zero p).clm_apply (differentiableAt_const (1, 0)))
        (hU p hc)]
    exact hpde
  · simp [linearWaveExSol_def]
  · simp [linearWaveExSol_def, show (2 : ℝ) * Real.pi * 1 = 2 * Real.pi by ring, Real.sin_two_pi]

/-- `linearWaveExSol` produces identically zero output on `T` (Section V-A). -/
theorem linearWaveExSol_linearOutput_eq_zero {T : Set ℝ} (_hT : UniqueDiffOn ℝ T) {t : ℝ}
    (_ht : t ∈ T) : linearWaveExSys.linearOutput T linearWaveExSol t = 0 := by
  rw [linearWaveExSys.linearOutput_eq, linearWaveExSys_C, linearWaveExSys_Cz,
    linearWaveExSys_z₀, linearWaveExSol_def]
  simp only [one_div, Matrix.cons_dotProduct, one_mul, zero_mul, Matrix.dotProduct_of_isEmpty,
    add_zero, zero_dotProduct, Matrix.vecHead, Matrix.cons_val_zero]
  rw [show (2 : ℝ) * Real.pi * 2⁻¹ = Real.pi by ring, Real.sin_pi, zero_mul]

/-- Initial state `x¹(z, 0) = sin(2π z)`, `x²(z, 0) = 0` (Section V-A). -/
def linearWaveExInit (z : ℝ) : Fin 2 → ℝ := ![Real.sin (2 * Real.pi * z), 0]

theorem linearWaveExInit_def (z : ℝ) :
    linearWaveExInit z = ![Real.sin (2 * Real.pi * z), 0] := by rfl

theorem linearWaveExSol_at_zero (z : ℝ) : linearWaveExSol (z, 0) = linearWaveExInit z := by
  ext i; fin_cases i <;> simp [linearWaveExSol_def, linearWaveExInit_def]

theorem linearWaveExInit_at_quarter : linearWaveExInit (1 / 4) ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp only [linearWaveExInit_def, Matrix.cons_val_zero, Pi.zero_apply] at h0
  rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two] at h0
  exact one_ne_zero h0

theorem linearWaveExInit_not_eqOn_zero : ¬ Set.EqOn linearWaveExInit 0 closedSpatialDom := by
  intro heq
  exact linearWaveExInit_at_quarter (heq ⟨by norm_num, by norm_num⟩)

/-- `linearWaveExInit` lies in the non-observable subspace of `linearWaveExSys` whenever `0 ∈ T`
and `linearWaveExInit ∈ X₀` (Section V-A). -/
theorem linearWaveExInit_mem_nonObservableSubspace {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    (h0T : (0 : ℝ) ∈ T) {X₀ : Submodule ℝ (ℝ → (Fin 2 → ℝ))} (hX₀ : linearWaveExInit ∈ X₀) :
    linearWaveExInit ∈ linearWaveExSys.nonObservableSubspace T hT h0T X₀ := by
  rw [LinearPDESystem.mem_nonObservableSubspace_iff, LinearPDESystem.mem_nonObservableSet_iff]
  exact ⟨hX₀, h0T, linearWaveExSol, linearWaveExSol_isHomogeneousPDESolution hT,
    fun z _ ↦ linearWaveExSol_at_zero z, fun _ ht ↦ linearWaveExSol_linearOutput_eq_zero hT ht⟩

/-- Infinitesimal symmetry generator `v = sin(2π z) cos(2π t) ∂_{x¹} - 2π sin(2π z) sin(2π t)
∂_{x²}` (Section V-A). -/
def linearWaveExVF : VerticalVF 2 := linearVerticalVF linearWaveExSol

theorem linearWaveExVF_def : linearWaveExVF = linearVerticalVF linearWaveExSol := by rfl

/-- `linearWaveExVF` satisfies all Lie-derivative and initial-condition hypotheses of Theorem 2
(Theorem 2) globally on `J²(E)`, `B_A`, and `B_B` (Section V-A).
-/
theorem linearWaveExVF_lieDeriv_conds :
    (∀ y ∈ linearWaveExSys.toNonlinearOutputPDESystem.Edom, linearWaveExVF.vu y = 0) ∧
    (∀ p ∈ linearWaveExSys.toNonlinearOutputPDESystem.Edom, p.t = 0 →
      deriv (fun u' : ℝ ↦ linearWaveExVF.vx (p.z, 0, p.x, u')) p.u = 0) ∧
    (∀ q ∈ linearWaveExSys.toNonlinearOutputPDESystem.pdeVariety,
      lieDerivJ2 linearWaveExSys.toNonlinearOutputPDESystem.Edom linearWaveExVF
        linearWaveExSys.toNonlinearOutputPDESystem.pdeMap q = 0) ∧
    (∀ q ∈ linearWaveExSys.toNonlinearOutputPDESystem.bdyVarietyA,
      lieDerivBdy linearWaveExSys.toNonlinearOutputPDESystem.Edom linearWaveExVF 0
        linearWaveExSys.toNonlinearOutputPDESystem.bdyMapA q = 0) ∧
    (∀ q ∈ linearWaveExSys.toNonlinearOutputPDESystem.bdyVarietyB,
      lieDerivBdy linearWaveExSys.toNonlinearOutputPDESystem.Edom linearWaveExVF 1
        linearWaveExSys.toNonlinearOutputPDESystem.bdyMapB q = 0) ∧
    (∀ q : bdySpaceAt linearWaveExSys.toNonlinearOutputPDESystem.Edom
        linearWaveExSys.toNonlinearOutputPDESystem.z₀,
      lieDerivBdy linearWaveExSys.toNonlinearOutputPDESystem.Edom linearWaveExVF
        linearWaveExSys.toNonlinearOutputPDESystem.z₀
        linearWaveExSys.toNonlinearOutputPDESystem.outputMap q = 0) ∧
    linearWaveExVF.vx (1 / 4, 0, 0, 0) ≠ 0 := by
  obtain ⟨hpde, hbcA, hbcB, hout⟩ :=
    (linearWaveExSys.globalHomogeneous_iff_lieDeriv linearWaveExSys_isSmooth
      linearWaveExSol_contDiff).mp linearWaveExSol_isGlobalHomogeneous
  rw [linearWaveExVF_def]
  refine ⟨fun _ _ ↦ linearVerticalVF_vu _ _,
    fun p _ _ ↦ linearVerticalVF_du_at_zero linearWaveExSol p, hpde, hbcA, hbcB, hout, ?_⟩
  rw [linearVerticalVF_vx]
  change linearWaveExSol (1 / 4, 0) ≠ 0
  rw [linearWaveExSol_at_zero]
  exact linearWaveExInit_at_quarter

/-- Explicit global 1-parameter symmetry group flow (Section V-A):
`Φ_ε(z, t, x¹, x², u) = (z, t, x¹ + sin(2π z) cos(2π t) ε, x² - 2π sin(2π z) sin(2π t) ε, u)`. -/
def linearWaveExFlow (ε : ℝ) (p : BundleCoord 2) : BundleCoord 2 :=
  (p.z, p.t, p.x + ε • linearWaveExSol (p.z, p.t), p.u)

theorem linearWaveExFlow_def (ε : ℝ) (p : BundleCoord 2) :
    linearWaveExFlow ε p = (p.z, p.t, p.x + ε • linearWaveExSol (p.z, p.t), p.u) := by rfl

theorem bundleFlow_linearWaveExVF_eq (ε : ℝ) (p : (⊤ : Opens (BundleCoord 2))) :
    (bundleFlow ⊤ linearWaveExVF ε p).1 = linearWaveExFlow ε p.1 := by
  rw [linearWaveExVF_def, bundleFlow_linearVerticalVF linearWaveExSol_contDiff ε p,
    linearWaveExFlow_def]

theorem flowSection_linearWaveExVF_eq (ε : ℝ) (γ : ℝ × ℝ → (Fin 2 → ℝ) × ℝ) (p : ℝ × ℝ) :
    flowSection ⊤ linearWaveExVF ε γ p =
      ((γ p).1 + ε • linearWaveExSol p, (γ p).2) := by
  rw [linearWaveExVF_def, flowSection_linearVerticalVF linearWaveExSol_contDiff ε γ p]

theorem flowSection_linearWaveExVF_preserves_solutions {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    {γ : ℝ × ℝ → (Fin 2 → ℝ) × ℝ}
    (hγ : linearWaveExSys.toNonlinearOutputPDESystem.IsPDESolution T γ) (ε : ℝ) :
    linearWaveExSys.toNonlinearOutputPDESystem.IsPDESolution T
      (flowSection ⊤ linearWaveExVF ε γ) ∧
    (∀ p ∈ closedSpatialDom ×ˢ T, (flowSection ⊤ linearWaveExVF ε γ p).2 = (γ p).2) ∧
    (∀ t ∈ T, linearWaveExSys.toNonlinearOutputPDESystem.outputTraj T
        (flowSection ⊤ linearWaveExVF ε γ) t =
      linearWaveExSys.toNonlinearOutputPDESystem.outputTraj T γ t) := by
  obtain ⟨hvu0, _, hpde, hbcA, hbcB, hout, _⟩ := linearWaveExVF_lieDeriv_conds
  have hE : linearWaveExSys.toNonlinearOutputPDESystem.Edom = ⊤ :=
    linearWaveExSys.toNonlinearOutputPDESystem_Edom
  have hvf : ContDiffOn ℝ ∞ linearWaveExVF.vx linearWaveExSys.toNonlinearOutputPDESystem.Edom ∧
      ContDiffOn ℝ ∞ linearWaveExVF.vu linearWaveExSys.toNonlinearOutputPDESystem.Edom := by
    rw [hE, linearWaveExVF_def]; exact contDiffOn_linearVerticalVF linearWaveExSol_contDiff
  have hdom : ∀ p ∈ closedSpatialDom ×ˢ T,
      ∃ h : bundleSection γ p ∈ linearWaveExSys.toNonlinearOutputPDESystem.Edom,
        (ε, ⟨bundleSection γ p, h⟩) ∈ TauCeti.flowDomain
          (linearWaveExVF.toBundleVF linearWaveExSys.toNonlinearOutputPDESystem.Edom) := by
    rw [hE, linearWaveExVF_def]
    exact fun p _ ↦ ⟨trivial, mem_flowDomain_linearVerticalVF linearWaveExSol_contDiff ε
      ⟨bundleSection γ p, trivial⟩⟩
  have hsymm := (NonlinearPDESystem.isVerticalSymmetryGroup_def _ T linearWaveExVF).mp
    (linearWaveExSys.toNonlinearOutputPDESystem.isVerticalSymmetryGroup_of_lieDeriv
      ((NonlinearOutputPDESystem.isSmooth_iff _).mp
        (linearWaveExSys.toNonlinearOutputPDESystem_isSmooth linearWaveExSys_isSmooth)).1
      (linearWaveExSys.toNonlinearOutputPDESystem_isRegularBC linearWaveExSys_isRegularBC)
      hT hvf.1 hvf.2 hpde hbcA hbcB) ε γ hγ hdom
  have hflow_eq : flowSection linearWaveExSys.toNonlinearOutputPDESystem.Edom linearWaveExVF ε γ =
      flowSection ⊤ linearWaveExVF ε γ := by congr 1
  have hdom_all : ∀ p ∈ closedSpatialDom ×ˢ T,
      (h : bundleSection γ p ∈ linearWaveExSys.toNonlinearOutputPDESystem.Edom) →
      (ε, ⟨bundleSection γ p, h⟩) ∈ TauCeti.flowDomain
        (linearWaveExVF.toBundleVF linearWaveExSys.toNonlinearOutputPDESystem.Edom) := by
    rw [hE, linearWaveExVF_def]
    exact fun q _ _ ↦ mem_flowDomain_linearVerticalVF linearWaveExSol_contDiff ε
      ⟨bundleSection γ q, trivial⟩
  refine ⟨hflow_eq ▸ hsymm, fun p hp ↦ ?_, fun t ht ↦ ?_⟩
  · rw [← hflow_eq]
    exact flowSection_snd_eq_of_vu_eq_zero hvf.1 hvf.2 hvu0
      (fun q hq ↦ (hdom q hq).1) hdom_all hp
  · rw [← hflow_eq]
    have hz₀_mem : linearWaveExSys.toNonlinearOutputPDESystem.z₀ ∈ closedSpatialDom :=
      linearWaveExSys.toNonlinearOutputPDESystem_z₀ ▸ linearWaveExSys.hz₀
    have hpE := (hdom (linearWaveExSys.toNonlinearOutputPDESystem.z₀, t) ⟨hz₀_mem, ht⟩).1
    exact linearWaveExSys.toNonlinearOutputPDESystem.outputTraj_flowSection_eq
      (linearWaveExSys.toNonlinearOutputPDESystem_isSmooth linearWaveExSys_isSmooth)
      hT hvf.1 hvf.2 hout ((NonlinearPDESystem.isPDEOnlySolution_def _ T γ ▸
        (NonlinearPDESystem.isPDESolution_def _ T γ ▸ hγ).1).1) ht hpE
      (hdom_all _ ⟨hz₀_mem, ht⟩ hpE)

/-- **Non-observability of the linear wave equation via Theorem 2 (Section V-A)**: whenever `X₀`
contains `linearWaveExInit = ![sin(2π z), 0]` (and is closed under equality on `[0, 1]`) and
`linearWaveExSys` is well-posed on `(T, U, X₀)` with `0 ∈ T` and `U.Nonempty`, the system is
**not** observable on `(T, U, X₀)`. -/
theorem linearWaveExSys_not_observableOn {T : Set ℝ} (hT : UniqueDiffOn ℝ T) (h0T : (0 : ℝ) ∈ T)
    {U : Set (ℝ → ℝ)} (hU_ne : U.Nonempty) {X₀ : Submodule ℝ (ℝ → (Fin 2 → ℝ))}
    (hwp : linearWaveExSys.toNonlinearOutputPDESystem.IsWellPosedOn T U (X₀ : Set _))
    (hX₀_congr : ∀ {f g : ℝ → (Fin 2 → ℝ)}, Set.EqOn f g closedSpatialDom → f ∈ X₀ → g ∈ X₀)
    (hinit_mem : linearWaveExInit ∈ X₀) :
    ¬ linearWaveExSys.toNonlinearOutputPDESystem.IsObservableOn T U (X₀ : Set _) := by
  obtain ⟨_, _, hpde, hbcA, hbcB, hout, _⟩ := linearWaveExVF_lieDeriv_conds
  rw [linearWaveExVF_def] at hpde hbcA hbcB hout
  have hw_X₀ : (fun z ↦ linearWaveExSol (z, 0)) ∈ X₀ :=
    hX₀_congr (fun z _ ↦ (linearWaveExSol_at_zero z).symm) hinit_mem
  exact linearWaveExSys.not_observableOn_of_linearVerticalVF_theorem2
    linearWaveExSys_isSmooth linearWaveExSys_isRegularBC hT h0T hU_ne hwp hX₀_congr
    linearWaveExSol_contDiff hpde hbcA hbcB hout hw_X₀ (z_star := 1 / 4)
    ⟨by norm_num, by norm_num⟩ (by
      rw [linearWaveExSol_at_zero]; exact linearWaveExInit_at_quarter)

/-- Non-observability of `linearWaveExSys` via `nonObservableSubspace` (with `0 ∈ T` and
`U.Nonempty`, without requiring `hX₀_congr`). -/
theorem linearWaveExSys_not_observableOn_of_subspace {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    (h0T : (0 : ℝ) ∈ T) {U : Set (ℝ → ℝ)} (hU_ne : U.Nonempty)
    {X₀ : Submodule ℝ (ℝ → (Fin 2 → ℝ))}
    (hwp : linearWaveExSys.toNonlinearOutputPDESystem.IsWellPosedOn T U (X₀ : Set _))
    (hinit_mem : linearWaveExInit ∈ X₀) :
    ¬ linearWaveExSys.toNonlinearOutputPDESystem.IsObservableOn T U (X₀ : Set _) := by
  have hw_X₀ : (fun z ↦ linearWaveExSol (z, 0)) ∈ X₀ := by
    have hfun : (fun z ↦ linearWaveExSol (z, 0)) = linearWaveExInit :=
      funext linearWaveExSol_at_zero
    rwa [hfun]
  exact linearWaveExSys.not_observableOn_of_linearVerticalVF hT h0T hU_ne hwp
    (linearWaveExSol_isHomogeneousPDESolution hT)
    (fun _ ht ↦ linearWaveExSol_linearOutput_eq_zero hT ht) hw_X₀ (z_star := 1 / 4)
    ⟨by norm_num, by norm_num⟩ (by
      rw [linearWaveExSol_at_zero]; exact linearWaveExInit_at_quarter)

end LinearWaveMode

/-! ### 3. Energy uniqueness, concrete well-posedness, and unconditional non-observability -/

section LinearWaveWellPosedness

private lemma partialZ_proj {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S)
    {x : ℝ × ℝ → Fin 2 → ℝ} (hx : ContDiffOn ℝ ∞ x S)
    (i : Fin 2) {p : ℝ × ℝ} (hp : p ∈ S) :
    partialZ (fun q ↦ x q i) S p = partialZ x S p i := by
  let π : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  have hc := partialZ_comp (φ := π) (F := x) π.differentiableAt
    ((hx p hp).differentiableWithinAt (by simp)) (hS p hp)
  rw [π.hasFDerivAt.fderiv] at hc
  exact hc

private lemma partialT_proj {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S)
    {x : ℝ × ℝ → Fin 2 → ℝ} (hx : ContDiffOn ℝ ∞ x S)
    (i : Fin 2) {p : ℝ × ℝ} (hp : p ∈ S) :
    partialT (fun q ↦ x q i) S p = partialT x S p i := by
  let π : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  have hc := partialT_comp (φ := π) (F := x) π.differentiableAt
    ((hx p hp).differentiableWithinAt (by simp)) (hS p hp)
  rw [π.hasFDerivAt.fderiv] at hc
  exact hc

private lemma eqOn_zero_of_intervalIntegral_sq_eq_zero {f : ℝ → ℝ}
    (hf : ContinuousOn f closedSpatialDom) (hint : ∫ z in (0 : ℝ)..1, f z ^ 2 = 0) :
    ∀ z ∈ closedSpatialDom, f z = 0 := fun z hz ↦ by_contra fun hne ↦
  lt_irrefl 0 (hint ▸ intervalIntegral.integral_pos zero_lt_one (hf.pow 2)
    (fun _ _ ↦ sq_nonneg _) ⟨z, hz, sq_pos_of_ne_zero hne⟩)

private lemma le_at_zero_of_hasDerivWithinAt_nonpos {E E' : ℝ → ℝ} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hE : ∀ t ∈ Set.Icc 0 t₀, HasDerivWithinAt E (E' t) (Set.Icc 0 t₀) t)
    (hE' : ∀ t ∈ Set.Icc 0 t₀, E' t ≤ 0) : E t₀ ≤ E 0 := by
  rcases eq_or_lt_of_le ht₀ with rfl | _
  · exact le_rfl
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t₀)
    (fun t ht ↦ (hE t ht).continuousWithinAt)
    (fun t ht ↦ (hE t (interior_subset ht)).mono interior_subset)
    (fun t ht ↦ hE' t (interior_subset ht)) ⟨le_rfl, ht₀⟩ ⟨ht₀, le_rfl⟩ ht₀

private lemma eq_at_zero_of_hasDerivWithinAt_zero {f : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf : ContinuousOn f (Set.Icc 0 b)) (hf' : ∀ x ∈ Set.Ioo 0 b, HasDerivAt f 0 x) :
    f b = f 0 := by
  rcases eq_or_lt_of_le hb with rfl | _
  · rfl
  have hanti : AntitoneOn f (Set.Icc 0 b) := antitoneOn_of_hasDerivWithinAt_nonpos
    (convex_Icc 0 b) hf (fun x hx ↦ (hf' x (by rwa [interior_Icc] at hx)).hasDerivWithinAt)
    (fun _ _ ↦ le_rfl)
  have hmono : AntitoneOn (-f) (Set.Icc 0 b) := antitoneOn_of_hasDerivWithinAt_nonpos
    (convex_Icc 0 b) hf.neg
    (fun x hx ↦ (hf' x (by rwa [interior_Icc] at hx)).neg.hasDerivWithinAt)
    (fun _ _ ↦ by norm_num)
  exact le_antisymm (hanti ⟨le_rfl, hb⟩ ⟨hb, le_rfl⟩ hb)
    (neg_le_neg_iff.mp (hmono ⟨le_rfl, hb⟩ ⟨hb, le_rfl⟩ hb))

/-- Energy conservation uniqueness for the homogeneous linear wave equation: every smooth
homogeneous solution `w` on `[0, 1] × T` with `w(z, 0) = 0` vanishes identically on
`[0, 1] × T`. -/
theorem linearWaveExSys_homog_eq_zero {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    (hTcl : closure (interior T) = T) (h0T : (0 : ℝ) ∈ T)
    (hT_nn : ∀ t ∈ T, 0 ≤ t) (hIcc : ∀ t ∈ T, Set.Icc 0 t ⊆ T)
    {w : ℝ × ℝ → Fin 2 → ℝ} (hw : linearWaveExSys.IsHomogeneousPDESolution T w)
    (hinit : ∀ z ∈ closedSpatialDom, w (z, 0) = 0) :
    ∀ p ∈ closedSpatialDom ×ˢ T, w p = 0 := by
  let S := closedSpatialDom ×ˢ T
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_closedSpatial_prod hT
  have hw_iff := (linearWaveExSys.isHomogeneousPDESolution_iff T w).mp hw
  have hw_cd : ContDiffOn ℝ ∞ w S := hw_iff.1
  have hγ : linearWaveExSys.toNonlinearOutputPDESystem.IsPDESolution T (fun p ↦ (w p, 0)) :=
    (linearWaveExSys.isHomogeneousPDESolution_iff_isPDESolution T w).mp hw
  have hγ_def := (NonlinearPDESystem.isPDESolution_def _ T _).mp hγ
  have hsm := (NonlinearOutputPDESystem.isSmooth_iff _).mp
    (linearWaveExSys.toNonlinearOutputPDESystem_isSmooth linearWaveExSys_isSmooth)
  let w₁ : ℝ × ℝ → ℝ := fun q ↦ w q 0
  let w₂ : ℝ × ℝ → ℝ := fun q ↦ w q 1
  have hw₁_cd : ContDiffOn ℝ ∞ w₁ S :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp_contDiffOn hw_cd
  have hw₂_cd : ContDiffOn ℝ ∞ w₂ S :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp_contDiffOn hw_cd
  let wz₁ : ℝ × ℝ → ℝ := partialZ w₁ S
  let wzz₁ : ℝ × ℝ → ℝ := partialZ wz₁ S
  let wz₂ : ℝ × ℝ → ℝ := partialZ w₂ S
  let wt₁ : ℝ × ℝ → ℝ := partialT w₁ S
  let wt₂ : ℝ × ℝ → ℝ := partialT w₂ S
  let wzt₁ : ℝ × ℝ → ℝ := partialT wz₁ S
  have hwz₁_cd : ContDiffOn ℝ ∞ wz₁ S := contDiffOn_partialZ hw₁_cd hS (by simp)
  have hwzz₁_cd : ContDiffOn ℝ ∞ wzz₁ S := contDiffOn_partialZ hwz₁_cd hS (by simp)
  have hwz₂_cd : ContDiffOn ℝ ∞ wz₂ S := contDiffOn_partialZ hw₂_cd hS (by simp)
  have hwt₁_cd : ContDiffOn ℝ ∞ wt₁ S := contDiffOn_partialT hw₁_cd hS (by simp)
  have hwt₂_cd : ContDiffOn ℝ ∞ wt₂ S := contDiffOn_partialT hw₂_cd hS (by simp)
  have hwzt₁_cd : ContDiffOn ℝ ∞ wzt₁ S := contDiffOn_partialT hwz₁_cd hS (by simp)
  have hwz₁_eq : ∀ p ∈ S, wz₁ p = partialZ w S p 0 :=
    fun _ hp ↦ partialZ_proj hS hw_cd 0 hp
  have hwzz₁_eq : ∀ p ∈ S, wzz₁ p = partialZ (partialZ w S) S p 0 := fun p hp ↦ by
    have hcon := partialZ_congr (Filter.eventuallyEq_of_mem self_mem_nhdsWithin hwz₁_eq) hp
    have hpproj := partialZ_proj hS (contDiffOn_partialZ hw_cd hS (m := ∞) (by simp)) 0 hp
    exact hcon.trans hpproj
  have hwt₁_eq : ∀ p ∈ S, wt₁ p = w₂ p := fun p hp ↦ by
    have hp_pde := (hγ_def.1.pde_at_closedSpatial _ hsm.1 hT hTcl hp).1
    have ht0 := congrFun hp_pde 0
    change partialT w S p 0 = (linearWaveExSys.toNonlinearOutputPDESystem.f
      (bundleSection (fun q ↦ (w q, 0)) p, (j2Section (fun q ↦ (w q, 0)) S p).1.xz,
        (j2Section (fun q ↦ (w q, 0)) S p).xzz)) 0 at ht0
    have ht0' : partialT w S p 0 = w p 1 := by
      simpa [dotProduct, Fin.sum_univ_two] using ht0
    dsimp only [wt₁, w₂]
    rw [partialT_proj hS hw_cd 0 hp, ht0']
  have hwt₂_eq : ∀ p ∈ S, wt₂ p = wzz₁ p := fun p hp ↦ by
    have hp_pde := (hγ_def.1.pde_at_closedSpatial _ hsm.1 hT hTcl hp).1
    have ht1 := congrFun hp_pde 1
    change partialT w S p 1 = (linearWaveExSys.toNonlinearOutputPDESystem.f
      (bundleSection (fun q ↦ (w q, 0)) p, (j2Section (fun q ↦ (w q, 0)) S p).1.xz,
        (j2Section (fun q ↦ (w q, 0)) S p).xzz)) 1 at ht1
    have ht1' : partialT w S p 1 = partialZ (partialZ w S) S p 0 := by
      simpa [dotProduct, Fin.sum_univ_two] using ht1
    dsimp only [wt₂]
    rw [partialT_proj hS hw_cd 1 hp, ht1', hwzz₁_eq p hp]
  have hwzt₁_eq : ∀ p ∈ S, wzt₁ p = wz₂ p := fun p hp ↦ by
    have hschw := partialT_partialZ_closedSpatial_prod (hw₁_cd.of_le (by simp)) hT hTcl hp
    exact hschw.trans (partialZ_congr (Filter.eventuallyEq_of_mem self_mem_nhdsWithin hwt₁_eq) hp)
  have hw₁_bdy0 : Set.EqOn (fun τ : ℝ ↦ w₁ (0, τ)) (fun _ ↦ (0 : ℝ)) T := fun t ht ↦ by
    have hb := congrFun (hw_iff.2.2.1 t ht) 0
    simp only [linearWaveExSys_G, linearWaveExSys_Gz, Matrix.zero_mulVec, add_zero,
      Matrix.mulVec, Matrix.of_apply, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, zero_mul, Pi.zero_apply] at hb
    exact hb
  have hw₁_bdy1 : Set.EqOn (fun τ : ℝ ↦ w₁ (1, τ)) (fun _ ↦ (0 : ℝ)) T := fun t ht ↦ by
    have hb := congrFun (hw_iff.2.2.2 t ht) 0
    simp only [linearWaveExSys_H, linearWaveExSys_Hz, Matrix.zero_mulVec, add_zero,
      Matrix.mulVec, Matrix.of_apply, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, zero_mul, Pi.zero_apply] at hb
    exact hb
  have hw₂_bdy0 : ∀ t ∈ T, w₂ (0, t) = 0 := fun t ht ↦ by
    have hd := hasDerivWithinAt_sliceT_of_contDiffOn zero_mem_closedSpatialDom ht
      (hw₁_cd.of_le (by simp))
    have h1' : derivWithin (fun τ ↦ w₁ (0, τ)) T t = wt₁ (0, t) := hd.derivWithin (hT t ht)
    have h2' : derivWithin (fun _ : ℝ ↦ (0 : ℝ)) T t = 0 :=
      (hasDerivWithinAt_const t T (0 : ℝ)).derivWithin (hT t ht)
    have hwt0 : wt₁ (0, t) = 0 := by
      rw [← h1', derivWithin_congr hw₁_bdy0 (hw₁_bdy0 ht), h2']
    exact (hwt₁_eq (0, t) ⟨zero_mem_closedSpatialDom, ht⟩).symm.trans hwt0
  have hw₂_bdy1 : ∀ t ∈ T, w₂ (1, t) = 0 := fun t ht ↦ by
    have hd := hasDerivWithinAt_sliceT_of_contDiffOn one_mem_closedSpatialDom ht
      (hw₁_cd.of_le (by simp))
    have h1' : derivWithin (fun τ ↦ w₁ (1, τ)) T t = wt₁ (1, t) := hd.derivWithin (hT t ht)
    have h2' : derivWithin (fun _ : ℝ ↦ (0 : ℝ)) T t = 0 :=
      (hasDerivWithinAt_const t T (0 : ℝ)).derivWithin (hT t ht)
    have hwt0 : wt₁ (1, t) = 0 := by
      rw [← h1', derivWithin_congr hw₁_bdy1 (hw₁_bdy1 ht), h2']
    exact (hwt₁_eq (1, t) ⟨one_mem_closedSpatialDom, ht⟩).symm.trans hwt0
  have hw₂_zero : ∀ p ∈ S, w₂ p = 0 := by
    intro p hp
    rcases p with ⟨z₀, t₀⟩
    have ht₀_nn : 0 ≤ t₀ := hT_nn t₀ hp.2
    let E : ℝ → ℝ := fun t ↦
      (1 / 2 : ℝ) * (∫ z in (0 : ℝ)..1, wz₁ (z, t) ^ 2) +
      (1 / 2 : ℝ) * (∫ z in (0 : ℝ)..1, w₂ (z, t) ^ 2)
    have hE_deriv : ∀ t ∈ Set.Icc 0 t₀, HasDerivWithinAt E 0 (Set.Icc 0 t₀) t := by
      intro t ht
      have htT : t ∈ T := hIcc t₀ hp.2 ht
      have hsub : closedSpatialDom ×ˢ Set.Icc 0 t₀ ⊆ S :=
        Set.prod_mono Subset.rfl (hIcc t₀ hp.2)
      have h1 := intervalIntegral.hasDerivWithinAt_half_integral_sq
        (w := fun z τ ↦ wz₁ (z, τ)) (wt := fun z τ ↦ wzt₁ (z, τ)) (s := fun _ ↦ (1 : ℝ))
        (hwz₁_cd.continuousOn.mono hsub) (hwzt₁_cd.continuousOn.mono hsub)
        (fun z hz τ hτ ↦ (hasDerivWithinAt_sliceT_of_contDiffOn hz (hIcc t₀ hp.2 hτ)
          (hwz₁_cd.of_le (by simp))).mono (hIcc t₀ hp.2))
        zero_mem_closedSpatialDom ht (Eventually.of_forall fun _ ↦ one_mem_closedSpatialDom)
        (hasDerivWithinAt_const t (Set.Icc 0 t₀) (1 : ℝ))
      have h2 := intervalIntegral.hasDerivWithinAt_half_integral_sq
        (w := fun z τ ↦ w₂ (z, τ)) (wt := fun z τ ↦ wt₂ (z, τ)) (s := fun _ ↦ (1 : ℝ))
        (hw₂_cd.continuousOn.mono hsub) (hwt₂_cd.continuousOn.mono hsub)
        (fun z hz τ hτ ↦ (hasDerivWithinAt_sliceT_of_contDiffOn hz (hIcc t₀ hp.2 hτ)
          (hw₂_cd.of_le (by simp))).mono (hIcc t₀ hp.2))
        zero_mem_closedSpatialDom ht (Eventually.of_forall fun _ ↦ one_mem_closedSpatialDom)
        (hasDerivWithinAt_const t (Set.Icc 0 t₀) (1 : ℝ))
      have hcont_z : ∀ {F : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ F S →
          ContinuousOn (fun z ↦ F (z, t)) closedSpatialDom := fun hF ↦
        hF.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          fun z hz ↦ ⟨hz, htT⟩
      have hint_ibp := intervalIntegral.integral_deriv_mul_deriv_time_eq_of_nonneg zero_le_one
        (hcont_z hwz₁_cd) (hcont_z hw₂_cd)
        (fun z hz ↦ hasDerivAt_sliceZ_of_contDiffOn htT hz (hwz₁_cd.of_le (by simp)))
        (fun z hz ↦ hasDerivAt_sliceZ_of_contDiffOn htT hz (hw₂_cd.of_le (by simp)))
        ((hcont_z hwzz₁_cd).intervalIntegrable_of_Icc zero_le_one)
        ((hcont_z hwz₂_cd).intervalIntegrable_of_Icc zero_le_one)
      rw [hw₂_bdy1 t htT, hw₂_bdy0 t htT, mul_zero, mul_zero, sub_self, zero_sub] at hint_ibp
      have hrew₁ : ∫ z in (0 : ℝ)..1, wz₁ (z, t) * wzt₁ (z, t) =
          ∫ z in (0 : ℝ)..1, wz₁ (z, t) * wz₂ (z, t) :=
        intervalIntegral.integral_congr fun z hz ↦ by
          rw [Set.uIcc_of_le zero_le_one] at hz; rw [hwzt₁_eq (z, t) ⟨hz, htT⟩]
      have hrew₂ : ∫ z in (0 : ℝ)..1, w₂ (z, t) * wt₂ (z, t) =
          ∫ z in (0 : ℝ)..1, wzz₁ (z, t) * w₂ (z, t) :=
        intervalIntegral.integral_congr fun z hz ↦ by
          rw [Set.uIcc_of_le zero_le_one] at hz; rw [hwt₂_eq (z, t) ⟨hz, htT⟩, mul_comm]
      refine (h1.add h2).congr_deriv ?_
      simp only [mul_zero, zero_add]
      rw [hrew₁, hint_ibp, hrew₂]
      dsimp only [wzz₁, S]
      rw [neg_add_cancel]
    have hle := le_at_zero_of_hasDerivWithinAt_nonpos ht₀_nn hE_deriv (fun _ _ ↦ le_rfl)
    have hw₁_at0 : ∀ z ∈ closedSpatialDom, w₁ (z, 0) = 0 := fun z hz ↦ by
      dsimp only [w₁]; rw [hinit z hz]; rfl
    have hw₂_at0 : ∀ z ∈ closedSpatialDom, w₂ (z, 0) = 0 := fun z hz ↦ by
      dsimp only [w₂]; rw [hinit z hz]; rfl
    have hwz₁_at0_int : ∀ z ∈ spatialDom, wz₁ (z, 0) = 0 := fun z hz ↦ by
      have hd := hasDerivAt_sliceZ_of_contDiffOn h0T hz (hw₁_cd.of_le (by simp))
      have hev : (fun z' ↦ w₁ (z', 0)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
        Filter.mem_of_superset (isOpen_spatialDom.mem_nhds hz) fun z' hz' ↦
          hw₁_at0 z' (spatialDom_subset_closedSpatialDom hz')
      exact hd.unique ((hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hev)
    have hwz₁_at0 : ∀ z ∈ closedSpatialDom, wz₁ (z, 0) = 0 := fun z hz ↦ by
      have hcont : ContinuousOn (fun z' ↦ wz₁ (z', 0)) closedSpatialDom :=
        hwz₁_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          fun z' hz' ↦ ⟨hz', h0T⟩
      have hzcl : z ∈ closure spatialDom := by rwa [closure_spatialDom]
      have : NeBot (𝓝[spatialDom] z) := mem_closure_iff_nhdsWithin_neBot.mp hzcl
      exact tendsto_nhds_unique
        ((hcont z hz).mono_left (nhdsWithin_mono z spatialDom_subset_closedSpatialDom))
        (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono
          fun z' hz' ↦ (hwz₁_at0_int z' hz').symm))
    have hE0 : E 0 = 0 := by
      have h1 : ∫ z in (0 : ℝ)..1, wz₁ (z, 0) ^ 2 = ∫ _ in (0 : ℝ)..1, (0 : ℝ) :=
        intervalIntegral.integral_congr fun z hz ↦ by
          rw [Set.uIcc_of_le zero_le_one] at hz; rw [hwz₁_at0 z hz, zero_pow two_ne_zero]
      have h2 : ∫ z in (0 : ℝ)..1, w₂ (z, 0) ^ 2 = ∫ _ in (0 : ℝ)..1, (0 : ℝ) :=
        intervalIntegral.integral_congr fun z hz ↦ by
          rw [Set.uIcc_of_le zero_le_one] at hz; rw [hw₂_at0 z hz, zero_pow two_ne_zero]
      simp only [E, h1, h2, intervalIntegral.integral_zero, mul_zero, add_zero]
    rw [hE0] at hle
    have hint₁_nn : 0 ≤ ∫ z in (0 : ℝ)..1, wz₁ (z, t₀) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    have hint₂_nn : 0 ≤ ∫ z in (0 : ℝ)..1, w₂ (z, t₀) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    have hint₂_zero : ∫ z in (0 : ℝ)..1, w₂ (z, t₀) ^ 2 = 0 := by
      dsimp only [E] at hle; linarith
    exact eqOn_zero_of_intervalIntegral_sq_eq_zero
      (hw₂_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun z hz ↦ ⟨hz, hp.2⟩) hint₂_zero z₀ hp.1
  have hw₁_zero : ∀ p ∈ S, w₁ p = 0 := fun ⟨z₀, t₀⟩ hp ↦ by
    have hcont : ContinuousOn (fun τ ↦ w₁ (z₀, τ)) (Set.Icc 0 t₀) :=
      hw₁_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun τ hτ ↦ ⟨hp.1, hIcc t₀ hp.2 hτ⟩
    have hderiv : ∀ τ ∈ Set.Ioo 0 t₀, HasDerivAt (fun s ↦ w₁ (z₀, s)) 0 τ := fun τ hτ ↦ by
      have hd := (hasDerivWithinAt_sliceT_of_contDiffOn hp.1
        (hIcc t₀ hp.2 (Set.Ioo_subset_Icc_self hτ)) (hw₁_cd.of_le (by simp))).mono
        (hIcc t₀ hp.2)
      have hd0 := hd.hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
      change HasDerivAt (fun s ↦ w₁ (z₀, s)) (wt₁ (z₀, τ)) τ at hd0
      rwa [hwt₁_eq (z₀, τ) ⟨hp.1, hIcc t₀ hp.2 (Set.Ioo_subset_Icc_self hτ)⟩,
        hw₂_zero (z₀, τ) ⟨hp.1, hIcc t₀ hp.2 (Set.Ioo_subset_Icc_self hτ)⟩] at hd0
    have heq0 := eq_at_zero_of_hasDerivWithinAt_zero (hT_nn t₀ hp.2) hcont hderiv
    dsimp only [w₁] at heq0 ⊢; rw [heq0, hinit z₀ hp.1]; rfl
  intro p hp
  ext i; fin_cases i
  · exact hw₁_zero p hp
  · exact hw₂_zero p hp

/-- Uniqueness for `linearWaveExSys`: any two smooth solutions sharing the same initial condition
on `[0, 1]` and input on `[0, 1] × T` coincide everywhere on `[0, 1] × T`. -/
theorem linearWaveExSys_unique_of_same_initial_input {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    (hTcl : closure (interior T) = T) (h0T : (0 : ℝ) ∈ T)
    (hT_nn : ∀ t ∈ T, 0 ≤ t) (hIcc : ∀ t ∈ T, Set.Icc 0 t ⊆ T)
    {γ₁ γ₂ : ℝ × ℝ → (Fin 2 → ℝ) × ℝ}
    (h₁ : linearWaveExSys.toNonlinearOutputPDESystem.IsPDESolution T γ₁)
    (h₂ : linearWaveExSys.toNonlinearOutputPDESystem.IsPDESolution T γ₂)
    (hinit : ∀ z ∈ closedSpatialDom, (γ₁ (z, 0)).1 = (γ₂ (z, 0)).1)
    (hu : ∀ p ∈ closedSpatialDom ×ˢ T, (γ₁ p).2 = (γ₂ p).2) :
    ∀ p ∈ closedSpatialDom ×ˢ T, γ₁ p = γ₂ p := by
  have hw := linearWaveExSys.isHomogeneousPDESolution_sub_of_same_input hT h₁ h₂ hu
  have hw0 := linearWaveExSys_homog_eq_zero hT hTcl h0T hT_nn hIcc hw fun z hz ↦ by
    rw [hinit z hz, sub_self]
  intro p hp
  exact Prod.ext (sub_eq_zero.mp (hw0 p hp)).symm (hu p hp)

/-- Admissible `Submodule ℝ` state space spanned on `[0, 1]` by the non-observable harmonic
initial profile `linearWaveExInit = ![sin(2π z), 0]`. -/
def linearWaveExStateSet : Submodule ℝ (ℝ → (Fin 2 → ℝ)) where
  carrier := {f | ∃ c : ℝ, Set.EqOn f (c • linearWaveExInit) closedSpatialDom}
  zero_mem' := ⟨0, fun _ _ ↦ by simp⟩
  add_mem' := fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦ ⟨c₁ + c₂, fun z hz ↦ by
    simp only [Pi.add_apply, hc₁ hz, hc₂ hz, Pi.smul_apply, add_smul]⟩
  smul_mem' := fun a _ ⟨c, hc⟩ ↦ ⟨a * c, fun z hz ↦ by
    simp only [Pi.smul_apply, hc hz, mul_smul]⟩

theorem mem_linearWaveExStateSet {f : ℝ → (Fin 2 → ℝ)} :
    f ∈ linearWaveExStateSet ↔ ∃ c : ℝ, Set.EqOn f (c • linearWaveExInit) closedSpatialDom :=
  by exact Iff.rfl

theorem linearWaveExInit_mem_linearWaveExStateSet : linearWaveExInit ∈ linearWaveExStateSet :=
  ⟨1, fun _ _ ↦ by simp⟩

theorem linearWaveExStateSet_congr {f g : ℝ → (Fin 2 → ℝ)}
    (hfg : Set.EqOn f g closedSpatialDom) (hf : f ∈ linearWaveExStateSet) :
    g ∈ linearWaveExStateSet := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨c, fun z hz ↦ (hfg hz).symm.trans (hc hz)⟩

/-- Concrete well-posedness (`IsWellPosedOn`) of `linearWaveExSys` on `(T, {0},
linearWaveExStateSet)` for any interval-type `T` (in particular `nonnegTimeDom` and
`finiteTimeDom τ`). -/
theorem linearWaveExSys_isWellPosedOn {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    (hTcl : closure (interior T) = T) (h0T : (0 : ℝ) ∈ T)
    (hT_nn : ∀ t ∈ T, 0 ≤ t) (hIcc : ∀ t ∈ T, Set.Icc 0 t ⊆ T) :
    linearWaveExSys.toNonlinearOutputPDESystem.IsWellPosedOn T {fun _ ↦ (0 : ℝ)}
      (linearWaveExStateSet : Set (ℝ → (Fin 2 → ℝ))) := by
  rw [NonlinearOutputPDESystem.isWellPosedOn_def]
  rintro x₀ ⟨c, hc⟩ u hu
  obtain rfl := Set.mem_singleton_iff.mp hu
  let γ : ℝ × ℝ → (Fin 2 → ℝ) × ℝ := fun p ↦ (c • linearWaveExSol p, 0)
  have hhom_comb := linearWaveExSys.isHomogeneousPDESolution_linear_comb hT c 0
    (linearWaveExSol_isHomogeneousPDESolution hT) (linearWaveExSol_isHomogeneousPDESolution hT)
  have hhom_c : linearWaveExSys.IsHomogeneousPDESolution T (c • linearWaveExSol) := by
    rwa [show c • linearWaveExSol + (0 : ℝ) • linearWaveExSol = c • linearWaveExSol from by
      funext p; simp] at hhom_comb
  have hγ_sol : linearWaveExSys.toNonlinearOutputPDESystem.IsPDESolution T γ :=
    (linearWaveExSys.isHomogeneousPDESolution_iff_isPDESolution T (c • linearWaveExSol)).mp hhom_c
  have hγ_init : linearWaveExSys.toNonlinearOutputPDESystem.HasInitialAndInput T γ x₀
      (fun _ ↦ (0 : ℝ)) :=
    (NonlinearOutputPDESystem.hasInitialAndInput_iff _ _ _ _ _).mpr
      ⟨fun z hz ↦ by
        dsimp only [γ]; rw [linearWaveExSol_at_zero]; exact (hc hz).symm,
        fun _ _ _ _ ↦ rfl⟩
  refine ⟨⟨γ, hγ_sol, hγ_init⟩, fun γ₁ γ₂ hs₁ hi₁ hs₂ hi₂ p hp ↦ ?_⟩
  rw [NonlinearOutputPDESystem.hasInitialAndInput_iff] at hi₁ hi₂
  exact linearWaveExSys_unique_of_same_initial_input hT hTcl h0T hT_nn hIcc hs₁ hs₂
    (fun z hz ↦ (hi₁.1 z hz).trans (hi₂.1 z hz).symm)
    (fun q hq ↦ (hi₁.2 q.1 hq.1 q.2 hq.2).trans (hi₂.2 q.1 hq.1 q.2 hq.2).symm) p hp

/-- **Unconditional non-observability witness** for `linearWaveExSys` on `(T, {0},
linearWaveExStateSet)` via Theorem 2 (`linearWaveExSys_not_observableOn`), requiring zero unproved
well-posedness assumptions (instantiated for `T = nonnegTimeDom` and `T = finiteTimeDom τ` below).
-/
theorem linearWaveExSys_not_observableOn_witness {T : Set ℝ} (hT : UniqueDiffOn ℝ T)
    (hTcl : closure (interior T) = T) (h0T : (0 : ℝ) ∈ T)
    (hT_nn : ∀ t ∈ T, 0 ≤ t) (hIcc : ∀ t ∈ T, Set.Icc 0 t ⊆ T) :
    ¬ linearWaveExSys.toNonlinearOutputPDESystem.IsObservableOn T {fun _ ↦ (0 : ℝ)}
      (linearWaveExStateSet : Set (ℝ → (Fin 2 → ℝ))) :=
  linearWaveExSys_not_observableOn hT h0T (Set.singleton_nonempty _)
    (linearWaveExSys_isWellPosedOn hT hTcl h0T hT_nn hIcc)
    linearWaveExStateSet_congr linearWaveExInit_mem_linearWaveExStateSet

theorem linearWaveExSys_not_observableOn_nonnegTimeDom :
    ¬ linearWaveExSys.toNonlinearOutputPDESystem.IsObservableOn nonnegTimeDom
      {fun _ ↦ (0 : ℝ)} (linearWaveExStateSet : Set (ℝ → (Fin 2 → ℝ))) :=
  linearWaveExSys_not_observableOn_witness uniqueDiffOn_nonnegTimeDom
    closure_interior_nonnegTimeDom zero_mem_nonnegTimeDom (fun _ ht ↦ ht) fun _ _ _ hτ ↦ hτ.1

theorem linearWaveExSys_not_observableOn_finiteTimeDom {τ : ℝ} (hτ : 0 < τ) :
    ¬ linearWaveExSys.toNonlinearOutputPDESystem.IsObservableOn (finiteTimeDom τ)
      {fun _ ↦ (0 : ℝ)} (linearWaveExStateSet : Set (ℝ → (Fin 2 → ℝ))) :=
  linearWaveExSys_not_observableOn_witness (uniqueDiffOn_finiteTimeDom hτ)
    (closure_interior_finiteTimeDom hτ) (zero_mem_finiteTimeDom hτ.le) (fun _ ht ↦ ht.1)
    fun _ ht _ hs ↦ ⟨hs.1, hs.2.trans ht.2⟩

end LinearWaveWellPosedness

end Papers.arxiv_1804_01717
