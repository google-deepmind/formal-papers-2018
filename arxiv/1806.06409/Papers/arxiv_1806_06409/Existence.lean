module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo J. Díaz, Sebastián A. Pérez,
   "Hénon-like families and blender-horseshoes at non-transverse heterodimensional cycles",
   arXiv:1806.06409v1, https://arxiv.org/abs/1806.06409, DOI:
   https://doi.org/10.1142/S0218127419300064. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_1806_06409.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.DiscConfiguration
import TauCeti.Geometry.Manifold.Diffeomorph.Extend
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Orientation.Basic
import TauCeti.Geometry.Manifold.Orientation.Preserving
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph

/-!
# Existence of Non-Transverse Cycles Satisfying the Blender Restrictions

This module formalizes Section 9 (Lemma 9.1) of Díaz–Pérez, *Hénon-like families and
blender-horseshoes at non-transverse heterodimensional cycles* (`arXiv:1806.06409v1`), proving the
regular-value property of the conjugacy parameter map `γ_ξ` and constructing an explicit `C^∞`
diffeomorphism of the unit 3-sphere `S³` exhibiting a non-transverse heterodimensional cycle
satisfying Conditions (A)–(C), an irrational spectral exponent, and the blender-horseshoe parameter
restrictions for every `ε > 0`, `ξ ∈ (1.18, 1.19)`, and `μ ∈ (-10, -9)`.

## Main declarations

* `sphere3`: the closed boundaryless unit 3-sphere `S³ ⊆ ℝ⁴`.
* `TransitionCoeffsPQ.toVec`, `gammaXi`, `gammaXi_eq_limitCoeffs`: the conjugacy parameter map
  `γ_ξ(v) = (κ(v, ξ), η(v, ξ))` on the 10-tuple of `P → Q` transition coefficients and its
  identification with `(ς₁² ς₃ ς₂⁻¹, ς₁ ς₄ ς₂⁻¹)` from `limitCoeffs`.
* `surjective_fderiv_gammaXi`, `surjective_fderiv_gammaXi_of_valid`,
  `exists_transitionCoeffsPQ_blenderRestrictions`: submersion and regular-value theorems showing
  that every `(κ₀, η₀) ∈ ℝ²` is a regular value of `γ_ξ` attained by valid transition coefficients.
* `exists_nonTransverseCycle_blender`: for every `r : ℕ`, there exist a `C^r` diffeomorphism
  `f` of `S³` and a `NonTransverseCycle f` with irrational spectral exponent satisfying
  `SatisfiesBlenderRestrictions ε ξ μ (limitCoeffs ξ c.qCoeffs c.pCoeffs)` for all `ε > 0`,
  `ξ ∈ (1.18, 1.19)`, and `μ ∈ (-10, -9)`.

## Source correspondence

* `gammaXi`, `surjective_fderiv_gammaXi`, `surjective_fderiv_gammaXi_of_valid`: Section 9,
  proof of Lemma 9.1.
* `exists_nonTransverseCycle_blender`: Section 9, Lemma 9.1.

## Implementation notes

In `arXiv:1806.06409v1`, Lemma 9.1 prints `η(v, ξ) = ς₁ ς₅ ς₂⁻¹` (inherited from Eq. (2.3)),
whereas the linear conjugacy `Θ` of Section 2.1 gives `η(v, ξ) = ς₁ ς₄ ς₂⁻¹`. `gammaXi` uses the
conjugated formula `ς₁ ς₄ ς₂⁻¹`, under which every `(κ₀, η₀) ∈ ℝ²` is a regular value (see
`README.md`, Formalization Notes, Note 1).
-/

public section

open Set Function Filter Metric OpenPartialHomeomorph
open scoped Manifold ContDiff Topology

namespace Papers.arxiv_1806_06409

/-- The unit 3-sphere `S³` in `ℝ⁴`, a compact boundaryless smooth 3-manifold. -/
abbrev sphere3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-! ### Part 1: Regular Value Property of the Conjugacy Map `γ_ξ` -/

/-- Pack the ten `P → Q` transition coefficients `(a₁, a₂, a₃, b₁, b₂, b₃, b₄, c₁, c₂, c₃)` into
a vector in `ℝ¹⁰`. -/
@[expose] def TransitionCoeffsPQ.toVec (p : TransitionCoeffsPQ) : Fin 10 → ℝ :=
  ![p.a₁, p.a₂, p.a₃, p.b₁, p.b₂, p.b₃, p.b₄, p.c₁, p.c₂, p.c₃]

@[simp] lemma TransitionCoeffsPQ.toVec_zero (p : TransitionCoeffsPQ) : p.toVec 0 = p.a₁ := rfl
@[simp] lemma TransitionCoeffsPQ.toVec_one (p : TransitionCoeffsPQ) : p.toVec 1 = p.a₂ := rfl
@[simp] lemma TransitionCoeffsPQ.toVec_two (p : TransitionCoeffsPQ) : p.toVec 2 = p.a₃ := rfl
@[simp] lemma TransitionCoeffsPQ.toVec_three (p : TransitionCoeffsPQ) : p.toVec 3 = p.b₁ := rfl
@[simp] lemma TransitionCoeffsPQ.toVec_four (p : TransitionCoeffsPQ) : p.toVec 4 = p.b₂ := rfl
@[simp] lemma TransitionCoeffsPQ.toVec_five (p : TransitionCoeffsPQ) : p.toVec 5 = p.b₃ := rfl
@[simp] lemma TransitionCoeffsPQ.toVec_six (p : TransitionCoeffsPQ) : p.toVec 6 = p.b₄ := rfl
@[simp] lemma TransitionCoeffsPQ.toVec_seven (p : TransitionCoeffsPQ) : p.toVec 7 = p.c₁ := rfl
@[simp] lemma TransitionCoeffsPQ.toVec_eight (p : TransitionCoeffsPQ) : p.toVec 8 = p.c₂ := rfl
@[simp] lemma TransitionCoeffsPQ.toVec_nine (p : TransitionCoeffsPQ) : p.toVec 9 = p.c₃ := rfl

/-- Conjugacy parameter map `γ_ξ(v) = (κ(v, ξ), η(v, ξ))` on the 10-tuple
`v = (a₁, a₂, a₃, b₁, b₂, b₃, b₄, c₁, c₂, c₃)` of `P → Q` transition coefficients. -/
@[expose] noncomputable def gammaXi (ξ : ℝ) (v : Fin 10 → ℝ) : ℝ × ℝ :=
  (ξ ^ 2 * ((v 1 + v 2) / (v 2 - v 1)) ^ 2 * ((v 4 + v 5 - v 6) / (v 4 + v 5 + v 6)),
    2 * ξ * ((v 1 + v 2) / (v 2 - v 1)) * ((v 5 - v 4) / (v 4 + v 5 + v 6)))

lemma gammaXi_def (ξ : ℝ) (v : Fin 10 → ℝ) :
    gammaXi ξ v =
      (ξ ^ 2 * ((v 1 + v 2) / (v 2 - v 1)) ^ 2 * ((v 4 + v 5 - v 6) / (v 4 + v 5 + v 6)),
        2 * ξ * ((v 1 + v 2) / (v 2 - v 1)) * ((v 5 - v 4) / (v 4 + v 5 + v 6))) := rfl

@[simp] lemma gammaXi_fst (ξ : ℝ) (v : Fin 10 → ℝ) :
    (gammaXi ξ v).1 =
      ξ ^ 2 * ((v 1 + v 2) / (v 2 - v 1)) ^ 2 * ((v 4 + v 5 - v 6) / (v 4 + v 5 + v 6)) := rfl

@[simp] lemma gammaXi_snd (ξ : ℝ) (v : Fin 10 → ℝ) :
    (gammaXi ξ v).2 =
      2 * ξ * ((v 1 + v 2) / (v 2 - v 1)) * ((v 5 - v 4) / (v 4 + v 5 + v 6)) := rfl

/-- The conjugated Hénon-like parameters `(ς₁² ς₃ ς₂⁻¹, ς₁ ς₄ ς₂⁻¹)` produced by `limitCoeffs`
depend only on `ξ` and the `P → Q` transition coefficients, agreeing identically with `gammaXi`. -/
theorem gammaXi_eq_limitCoeffs (ξ : ℝ) (q : TransitionCoeffsQP) (p : TransitionCoeffsPQ) :
    let c := limitCoeffs ξ q p
    (c.s1 ^ 2 * c.s3 * c.s2⁻¹, c.s1 * c.s4 * c.s2⁻¹) = gammaXi ξ p.toVec := by
  have hβ : q.β₂ ≠ 0 := q.β₂_ne_zero
  have ha : p.a₃ - p.a₂ ≠ 0 := p.a₃_sub_a₂_ne_zero
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  by_cases hb : p.b₂ + p.b₃ + p.b₄ = 0
  · ext <;> simp [gammaXi, limitCoeffs_s1, limitCoeffs_s2, limitCoeffs_s3, limitCoeffs_s4, hb]
  · ext
    · simp only [gammaXi_fst, limitCoeffs_s1, limitCoeffs_s2, limitCoeffs_s3,
        TransitionCoeffsPQ.toVec_one, TransitionCoeffsPQ.toVec_two, TransitionCoeffsPQ.toVec_four,
        TransitionCoeffsPQ.toVec_five, TransitionCoeffsPQ.toVec_six]
      field_simp [hβ, ha, hb, hsqrt]
      rw [hsq]
      ring
    · simp only [gammaXi_snd, limitCoeffs_s1, limitCoeffs_s2, limitCoeffs_s4,
        TransitionCoeffsPQ.toVec_one, TransitionCoeffsPQ.toVec_two, TransitionCoeffsPQ.toVec_four,
        TransitionCoeffsPQ.toVec_five, TransitionCoeffsPQ.toVec_six]
      field_simp [hβ, ha, hb, hsqrt]

private lemma differentiableAt_gammaXi_aux (ξ : ℝ) {v : Fin 10 → ℝ}
    (ha : v 2 - v 1 ≠ 0) (hb : v 4 + v 5 + v 6 ≠ 0) :
    DifferentiableAt ℝ (gammaXi ξ) v := by
  have hc : ∀ i : Fin 10, DifferentiableAt ℝ (fun w : Fin 10 → ℝ ↦ w i) v :=
    fun i ↦ differentiableAt_pi.mp differentiableAt_id i
  have hnumA : DifferentiableAt ℝ (fun w : Fin 10 → ℝ ↦ w 1 + w 2) v := (hc 1).fun_add (hc 2)
  have hdenA : DifferentiableAt ℝ (fun w : Fin 10 → ℝ ↦ w 2 - w 1) v := (hc 2).fun_sub (hc 1)
  have hqA : DifferentiableAt ℝ (fun w : Fin 10 → ℝ ↦ (w 1 + w 2) / (w 2 - w 1)) v := by
    simpa only [div_eq_mul_inv] using hnumA.fun_mul (hdenA.fun_inv ha)
  have hdenB : DifferentiableAt ℝ (fun w : Fin 10 → ℝ ↦ w 4 + w 5 + w 6) v :=
    ((hc 4).fun_add (hc 5)).fun_add (hc 6)
  have hnum1 : DifferentiableAt ℝ (fun w : Fin 10 → ℝ ↦ w 4 + w 5 - w 6) v :=
    ((hc 4).fun_add (hc 5)).fun_sub (hc 6)
  have hnum2 : DifferentiableAt ℝ (fun w : Fin 10 → ℝ ↦ w 5 - w 4) v := (hc 5).fun_sub (hc 4)
  have hq1 : DifferentiableAt ℝ (fun w : Fin 10 → ℝ ↦ (w 4 + w 5 - w 6) / (w 4 + w 5 + w 6)) v := by
    simpa only [div_eq_mul_inv] using hnum1.fun_mul (hdenB.fun_inv hb)
  have hq2 : DifferentiableAt ℝ (fun w : Fin 10 → ℝ ↦ (w 5 - w 4) / (w 4 + w 5 + w 6)) v := by
    simpa only [div_eq_mul_inv] using hnum2.fun_mul (hdenB.fun_inv hb)
  have h1 : DifferentiableAt ℝ (fun w ↦ (gammaXi ξ w).1) v :=
    ((hqA.pow 2).const_mul (ξ ^ 2)).fun_mul hq1
  have h2 : DifferentiableAt ℝ (fun w ↦ (gammaXi ξ w).2) v :=
    (hqA.const_mul (2 * ξ)).fun_mul hq2
  exact h1.prodMk h2

/-- `gammaXi ξ` is a submersion at every non-degenerate coefficient tuple `v` whenever `ξ ≠ 0`. -/
theorem surjective_fderiv_gammaXi {ξ : ℝ} (hξ : ξ ≠ 0) {v : Fin 10 → ℝ}
    (haSub : v 2 - v 1 ≠ 0) (haAdd : v 1 + v 2 ≠ 0) (hbSum : v 4 + v 5 + v 6 ≠ 0) :
    DifferentiableAt ℝ (gammaXi ξ) v ∧ Function.Surjective (fderiv ℝ (gammaXi ξ) v) := by
  have hdiff : DifferentiableAt ℝ (gammaXi ξ) v := differentiableAt_gammaXi_aux ξ haSub hbSum
  refine ⟨hdiff, ?_⟩
  let d₁ : Fin 10 → ℝ := ![0, 0, 0, 0, -1, 1, 0, 0, 0, 0]
  let d₂ : Fin 10 → ℝ := ![0, 0, 0, 0, 1, 1, -2, 0, 0, 0]
  set rA : ℝ := (v 1 + v 2) / (v 2 - v 1)
  set S : ℝ := v 4 + v 5 + v 6
  set c₁ : ℝ := 4 * ξ * rA / S
  set c₂ : ℝ := 4 * ξ ^ 2 * rA ^ 2 / S
  have hrA : rA ≠ 0 := div_ne_zero haAdd haSub
  have hc₁ : c₁ ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hξ) hrA) hbSum
  have hc₂ : c₂ ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hξ)) (pow_ne_zero 2 hrA))
      hbSum
  have hline : ∀ d : Fin 10 → ℝ, HasDerivAt (fun t : ℝ ↦ v + t • d) d (0 : ℝ) := fun d ↦ by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add v
  have hfd1 : fderiv ℝ (gammaXi ξ) v d₁ = (0, c₁) := by
    have hdiff0 : HasFDerivAt (gammaXi ξ) (fderiv ℝ (gammaXi ξ) v) (v + (0 : ℝ) • d₁) := by
      simpa using hdiff.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ gammaXi ξ (v + t • d₁))
        (fderiv ℝ (gammaXi ξ) v d₁) (0 : ℝ) := by
      change HasDerivAt (gammaXi ξ ∘ fun t : ℝ ↦ v + t • d₁) _ 0
      exact hdiff0.comp_hasDerivAt (0 : ℝ) (hline d₁)
    have hform : (fun t : ℝ ↦ gammaXi ξ (v + t • d₁)) =
        fun t ↦ ((gammaXi ξ v).1, (gammaXi ξ v).2 + c₁ * t) := by
      funext t; ext
      · simp only [gammaXi_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, d₁,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring_nf
      · simp only [gammaXi_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, d₁, c₁, rA, S,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp [haSub, hbSum]; ring
    have hdir2 : HasDerivAt (fun t : ℝ ↦ (gammaXi ξ v).2 + c₁ * t) c₁ (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c₁).const_add (gammaXi ξ v).2
    have hdir : HasDerivAt (fun t : ℝ ↦ gammaXi ξ (v + t • d₁)) (0, c₁) (0 : ℝ) := by
      rw [hform]; exact (hasDerivAt_const (0 : ℝ) (gammaXi ξ v).1).prodMk hdir2
    exact hcomp.unique hdir
  have hfd2 : fderiv ℝ (gammaXi ξ) v d₂ = (c₂, 0) := by
    have hdiff0 : HasFDerivAt (gammaXi ξ) (fderiv ℝ (gammaXi ξ) v) (v + (0 : ℝ) • d₂) := by
      simpa using hdiff.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ gammaXi ξ (v + t • d₂))
        (fderiv ℝ (gammaXi ξ) v d₂) (0 : ℝ) := by
      change HasDerivAt (gammaXi ξ ∘ fun t : ℝ ↦ v + t • d₂) _ 0
      exact hdiff0.comp_hasDerivAt (0 : ℝ) (hline d₂)
    have hform : (fun t : ℝ ↦ gammaXi ξ (v + t • d₂)) =
        fun t ↦ ((gammaXi ξ v).1 + c₂ * t, (gammaXi ξ v).2) := by
      funext t; ext
      · simp only [gammaXi_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, d₂, c₂, rA, S,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        field_simp [haSub, hbSum]; ring
      · simp only [gammaXi_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, d₂,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring_nf
    have hdir1 : HasDerivAt (fun t : ℝ ↦ (gammaXi ξ v).1 + c₂ * t) c₂ (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c₂).const_add (gammaXi ξ v).1
    have hdir : HasDerivAt (fun t : ℝ ↦ gammaXi ξ (v + t • d₂)) (c₂, 0) (0 : ℝ) := by
      rw [hform]; exact hdir1.prodMk (hasDerivAt_const (0 : ℝ) (gammaXi ξ v).2)
    exact hcomp.unique hdir
  rintro ⟨x, y⟩
  refine ⟨(x / c₂) • d₂ + (y / c₁) • d₁, ?_⟩
  rw [map_add, map_smul, map_smul, hfd1, hfd2]
  ext <;> simp [div_mul_cancel₀ _ hc₁, div_mul_cancel₀ _ hc₂]

/-- Every `(κ₀, η₀) ∈ ℝ²` is a regular value of `gammaXi ξ` attained by a valid `P → Q` transition
coefficient tuple whenever `ξ ≠ 0`. -/
theorem surjective_fderiv_gammaXi_of_valid {ξ : ℝ} (hξ : ξ ≠ 0) (κ₀ η₀ : ℝ) :
    ∃ p : TransitionCoeffsPQ,
      0 < p.a₃ - p.a₂ ∧ p.a₂ + p.a₃ ≠ 0 ∧ p.b₂ + p.b₃ + p.b₄ ≠ 0 ∧
        gammaXi ξ p.toVec = (κ₀, η₀) ∧
        Function.Surjective (fderiv ℝ (gammaXi ξ) p.toVec) := by
  let p : TransitionCoeffsPQ :=
    { a₁ := 0, a₂ := 0, a₃ := 1, b₁ := 1
      b₂ := (1 + κ₀ / ξ ^ 2 - η₀ / ξ) / 2
      b₃ := (1 + κ₀ / ξ ^ 2 + η₀ / ξ) / 2
      b₄ := 1 - κ₀ / ξ ^ 2
      c₁ := 0, c₂ := 1, c₃ := 1
      hc := rfl
      hNonDeg := by norm_num }
  have haSub : p.toVec 2 - p.toVec 1 ≠ 0 := by norm_num [p]
  have haAdd : p.toVec 1 + p.toVec 2 ≠ 0 := by norm_num [p]
  have hbSumEq : p.b₂ + p.b₃ + p.b₄ = 2 := by simp only [p]; ring
  have hbDiff1 : p.b₂ + p.b₃ - p.b₄ = 2 * κ₀ / ξ ^ 2 := by simp only [p]; ring
  have hbDiff2 : p.b₃ - p.b₂ = η₀ / ξ := by simp only [p]; ring
  have hbSum : p.toVec 4 + p.toVec 5 + p.toVec 6 ≠ 0 := by
    simp only [TransitionCoeffsPQ.toVec_four, TransitionCoeffsPQ.toVec_five,
      TransitionCoeffsPQ.toVec_six, hbSumEq]
    norm_num
  refine ⟨p, by norm_num [p], by norm_num [p], hbSum, ?_,
    (surjective_fderiv_gammaXi hξ haSub haAdd hbSum).2⟩
  ext
  · simp only [gammaXi_fst, TransitionCoeffsPQ.toVec_one, TransitionCoeffsPQ.toVec_two,
      TransitionCoeffsPQ.toVec_four, TransitionCoeffsPQ.toVec_five, TransitionCoeffsPQ.toVec_six,
      hbSumEq, hbDiff1]
    have ha : (p.a₂ + p.a₃) / (p.a₃ - p.a₂) = 1 := by norm_num [p]
    rw [ha]; field_simp [hξ]
  · simp only [gammaXi_snd, TransitionCoeffsPQ.toVec_one, TransitionCoeffsPQ.toVec_two,
      TransitionCoeffsPQ.toVec_four, TransitionCoeffsPQ.toVec_five, TransitionCoeffsPQ.toVec_six,
      hbSumEq, hbDiff2]
    have ha : (p.a₂ + p.a₃) / (p.a₃ - p.a₂) = 1 := by norm_num [p]
    rw [ha]; field_simp [hξ]

/-- Given any `Q → P` transition with `γ₃ > 0` and any blender parameters `(ξ, μ, κ₀, η₀) ∈ O_ε`,
there exist valid `P → Q` transition coefficients realizing `(κ₀, η₀)` as a regular value of
`gammaXi ξ` and satisfying `SatisfiesBlenderRestrictions`. -/
theorem exists_transitionCoeffsPQ_blenderRestrictions {ε ξ μ κ₀ η₀ : ℝ}
    (hξ : ξ ∈ Ioo (118 / 100 : ℝ) (119 / 100)) (hμ : μ ∈ Ioo (-10 : ℝ) (-9))
    (hκ : κ₀ ∈ Ioo (-ε) ε) (hη : η₀ ∈ Ioo (-ε) ε)
    (q : TransitionCoeffsQP) (hγ : 0 < q.γ₃) :
    ∃ p : TransitionCoeffsPQ,
      0 < q.γ₃ * (p.a₃ - p.a₂) ∧
        gammaXi ξ p.toVec = (κ₀, η₀) ∧
        Function.Surjective (fderiv ℝ (gammaXi ξ) p.toVec) ∧
        SatisfiesBlenderRestrictions ε ξ μ (limitCoeffs ξ q p) := by
  have hξne : ξ ≠ 0 := by linarith [hξ.1]
  obtain ⟨p, haPos, haAdd, hbSum, hgam, hsurj⟩ := surjective_fderiv_gammaXi_of_valid hξne κ₀ η₀
  have hcEq := gammaXi_eq_limitCoeffs ξ q p
  rw [hgam] at hcEq
  have hsqrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs1 : (limitCoeffs ξ q p).s1 ≠ 0 := div_ne_zero (mul_ne_zero q.β₂_ne_zero haAdd) hsqrt
  have hs2 : (limitCoeffs ξ q p).s2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero 2 q.β₂_ne_zero) hbSum) (by norm_num)
  have hs5 : (limitCoeffs ξ q p).s5 ≠ 0 := by
    simp only [limitCoeffs_s5, ← p.hc]
    exact div_ne_zero (mul_ne_zero q.β₂_ne_zero fun h ↦ p.c₂_ne_zero (by linarith)) hsqrt
  have h1 : (limitCoeffs ξ q p).s1 ^ 2 * (limitCoeffs ξ q p).s3 * (limitCoeffs ξ q p).s2⁻¹ = κ₀ :=
    congrArg Prod.fst hcEq
  have h2 : (limitCoeffs ξ q p).s1 * (limitCoeffs ξ q p).s4 * (limitCoeffs ξ q p).s2⁻¹ = η₀ :=
    congrArg Prod.snd hcEq
  refine ⟨p, mul_pos hγ haPos, hgam, hsurj, mul_ne_zero (mul_ne_zero hs1 hs2) hs5, ?_⟩
  rw [mem_blenderOpenSet, h1, h2]
  exact ⟨hξ, hμ, hκ, hη⟩

/-! ### Part 2: Concrete `C^∞` Diffeomorphism on `S³` Realizing a Cycle for Lemma 9.1 -/

private lemma det_linearMap3 (a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ : ℝ) :
    LinearMap.det ((linearMap3 a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) =
      a₀₀ * (a₁₁ * a₂₂ - a₁₂ * a₂₁) - a₀₁ * (a₁₀ * a₂₂ - a₁₂ * a₂₀) +
        a₀₂ * (a₁₀ * a₂₁ - a₁₁ * a₂₀) := by
  let b : Module.Basis (Fin 3) ℝ E3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  have hentry : ∀ i j : Fin 3,
      LinearMap.toMatrix b b
        ((linearMap3 a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) i j =
      (linearMap3 a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ (b j)) i := fun i j ↦ by
    simp [LinearMap.toMatrix_apply, b]
  have hb0 : b 0 = vec3 1 0 0 := by apply vec3_ext <;> simp [b]
  have hb1 : b 1 = vec3 0 1 0 := by apply vec3_ext <;> simp [b]
  have hb2 : b 2 = vec3 0 0 1 := by apply vec3_ext <;> simp [b]
  simp only [hentry, hb0, hb1, hb2, linearMap3_apply, vec3_apply_zero, vec3_apply_one,
    vec3_apply_two]
  ring

private noncomputable def stdOrientE3 : TauCeti.Manifold.Orientation modelE3 E3 (Fin 3) :=
  TauCeti.Manifold.Orientation.model (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation
    (by simp)

private lemma isOrientationPreservingAt_of_hasFDerivAt {f : E3 → E3} {L : E3 ≃L[ℝ] E3} {x : E3}
    (hf : HasFDerivAt f (L : E3 →L[ℝ] E3) x)
    (hdet : 0 < LinearMap.det ((L : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3)) :
    stdOrientE3.IsOrientationPreservingAt stdOrientE3 f x := by
  refine (TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq
    stdOrientE3 stdOrientE3 f x L ?_).mpr ?_
  · rw [mfderiv_eq_fderiv, hf.fderiv]; ext v; rfl
  · rw [TauCeti.Manifold.Orientation.orientationAt_eq_orientationAt stdOrientE3 (f x) x]
    exact (_root_.Orientation.map_eq_iff_det_pos _ _ stdOrientE3.card_eq).mpr hdet

private lemma isLocalDiffeomorph_univBall (c : E3) {r : ℝ} (hr : 0 < r) :
    IsLocalDiffeomorph modelE3 modelE3 ∞ (univBall c r) := fun y ↦
  TauCeti.isLocalDiffeomorphAt_of_eqOn
    (Φ := TauCeti.PartialDiffeomorph.ofOpenPartialHomeomorph (univBall c r)
      contDiff_univBall.contDiffOn
      (by rw [univBall_target c hr]; exact contDiffOn_univBall_symm))
    (by simp) fun _ _ ↦ by simp

private noncomputable def ballEmb (c : E3) {r : ℝ} (hr : 0 < r) :
    TauCeti.SmoothEmbedding modelE3 modelE3 ∞ E3 E3 :=
  (TauCeti.SmoothEmbedding.ofDiffeomorph (Diffeomorph.refl modelE3 E3 ∞)).compLocalDiffeomorph
    (univBall c r) (isLocalDiffeomorph_univBall c hr)
    ((univBall c r).isOpenEmbedding (univBall_source c r)).isEmbedding

private lemma coe_ballEmb (c : E3) {r : ℝ} (hr : 0 < r) : ⇑(ballEmb c hr) = univBall c r := by
  ext x; simp [ballEmb]

private lemma range_ballEmb (c : E3) {r : ℝ} (hr : 0 < r) :
    range (ballEmb c hr) = ball c r := by
  rw [coe_ballEmb, ← univBall_target c hr, ← (univBall c r).image_source_eq_target,
    univBall_source, image_univ]

private lemma univBall_eq_formula (c : E3) {r : ℝ} (hr : 0 < r) (x : E3) :
    univBall c r x = r • (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • x + c := by
  simp only [univBall, hr, ↓reduceDIte]; rfl

private lemma isOrientationPreservingAt_ballEmb (c : E3) {r : ℝ} (hr : 0 < r) :
    stdOrientE3.IsOrientationPreservingAt stdOrientE3 (ballEmb c hr) 0 := by
  rw [coe_ballEmb]
  have hfun : (univBall c r : E3 → E3) =
      fun x ↦ r • (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • x + c := funext (univBall_eq_formula c hr)
  have h0 : (0 : ℝ) < 1 + ‖(0 : E3)‖ ^ 2 := by simp
  have hsc : DifferentiableAt ℝ (fun x : E3 ↦ (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹) 0 :=
    (((contDiffAt_const.add (contDiff_norm_sq ℝ).contDiffAt).sqrt h0.ne').inv
      (Real.sqrt_ne_zero'.mpr h0)).differentiableAt (n := 1) (by simp)
  have hunit : HasFDerivAt (fun x : E3 ↦ (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • x)
      (ContinuousLinearMap.id ℝ E3) 0 := by
    refine (hsc.hasFDerivAt.smul (hasFDerivAt_id (0 : E3))).congr_fderiv ?_
    ext v; simp
  have hfd : HasFDerivAt (univBall c r) (r • ContinuousLinearMap.id ℝ E3) 0 := by
    rw [hfun]; exact (hunit.const_smul r).add_const c
  let L : E3 ≃L[ℝ] E3 := ContinuousLinearEquiv.equivOfInverse
    (linearMap3 r 0 0 0 r 0 0 0 r) (linearMap3 r⁻¹ 0 0 0 r⁻¹ 0 0 0 r⁻¹)
    (fun _ ↦ by apply vec3_ext <;> simp [linearMap3_apply, inv_mul_cancel_left₀ hr.ne'])
    (fun _ ↦ by apply vec3_ext <;> simp [linearMap3_apply, mul_inv_cancel_left₀ hr.ne'])
  have hLcoe : (L : E3 →L[ℝ] E3) = r • ContinuousLinearMap.id ℝ E3 :=
    ContinuousLinearMap.ext fun v ↦ by apply vec3_ext <;> simp [L, linearMap3_apply]
  refine isOrientationPreservingAt_of_hasFDerivAt (L := L) (hLcoe ▸ hfd) ?_
  change 0 < LinearMap.det ((linearMap3 r 0 0 0 r 0 0 0 r : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3)
  rw [det_linearMap3]; simp only [mul_zero, sub_zero, zero_mul, add_zero]; positivity

private lemma mem_image_ballEmb_closedBall {c p : E3} {r : ℝ} (hr : 0 < r)
    (hp : 27 * ‖p - c‖ ^ 2 ≤ 25 * r ^ 2) :
    p ∈ ballEmb c hr '' closedBall (0 : E3) 10 := by
  have hlt : ‖p - c‖ < r := by nlinarith [norm_nonneg (p - c), sq_pos_of_pos hr]
  have hp_mem : p ∈ (univBall c r).target := by
    rw [univBall_target c hr, mem_ball, dist_eq_norm]; exact hlt
  refine ⟨(univBall c r).symm p, ?_, ?_⟩
  · set y := (univBall c r).symm p
    have hy : univBall c r y = p := (univBall c r).right_inv hp_mem
    have hsub : p - c = r • (Real.sqrt (1 + ‖y‖ ^ 2))⁻¹ • y := by
      rw [← hy, univBall_eq_formula c hr, add_sub_cancel_right]
    have hpos : 0 < 1 + ‖y‖ ^ 2 := by positivity
    have hnorm : ‖p - c‖ ^ 2 = r ^ 2 * ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) := by
      rw [hsub, norm_smul, norm_smul, Real.norm_of_nonneg hr.le,
        Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, inv_pow, Real.sq_sqrt hpos.le]
      ring
    rw [hnorm, mul_div_assoc', div_le_iff₀ hpos] at hp
    have hyle : ‖y‖ ^ 2 ≤ 10 ^ 2 := by nlinarith [sq_pos_of_pos hr]
    rw [mem_closedBall_zero_iff]
    nlinarith [norm_nonneg y]
  · rw [coe_ballEmb]; exact (univBall c r).right_inv hp_mem

/-! #### Explicit Parameters, Linear Maps, and Polynomial Diffeomorphism -/

private noncomputable def witnessAP : E3 →L[ℝ] E3 := localLinearP (1 / 1000000) 20 (1 / 8)
private noncomputable def witnessAPInv : E3 →L[ℝ] E3 := localLinearP 1000000 (1 / 20) (-1 / 8)
private noncomputable def witnessAQ : E3 →L[ℝ] E3 := localLinearQ (1 / 30) 20 (1 / 4)
private noncomputable def witnessAQInv : E3 →L[ℝ] E3 := localLinearQ 30 (1 / 20) (-1 / 4)

private def cQ : E3 := vec3 1000 0 0
private def ptX1 : E3 := vec3 1000 20 0
private noncomputable def ptY1 : E3 := vec3 0 0 (20 * Real.sqrt 2)

private lemma localLinearP_inv {lam σ φ : ℝ} (hlam : lam ≠ 0) (hσ : σ ≠ 0) (v : E3) :
    localLinearP lam⁻¹ σ⁻¹ (-φ) (localLinearP lam σ φ v) = v := by
  have hneg : 2 * Real.pi * (-φ) = -(2 * Real.pi * φ) := by ring
  apply vec3_ext <;>
    simp only [localLinearP_apply, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
      hneg, Real.cos_neg, Real.sin_neg]
  · field_simp [hlam]
  · have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * φ)
    field_simp [hσ]; linear_combination v 1 * hsc
  · have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * φ)
    field_simp [hσ]; linear_combination v 2 * hsc

private lemma witnessAQ_apply (v : E3) :
    witnessAQ v = vec3 (-v 2 / 30) (20 * v 1) (v 0 / 30) := by
  have hpi : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
  apply vec3_ext
  · simp only [witnessAQ, localLinearQ_apply, vec3_apply_zero, hpi, Real.cos_pi_div_two,
      Real.sin_pi_div_two]; ring
  · simp only [witnessAQ, localLinearQ_apply, vec3_apply_one]
  · simp only [witnessAQ, localLinearQ_apply, vec3_apply_two, hpi, Real.cos_pi_div_two,
      Real.sin_pi_div_two]; ring

private lemma witnessAQInv_apply (v : E3) :
    witnessAQInv v = vec3 (30 * v 2) (v 1 / 20) (-30 * v 0) := by
  have hpi : 2 * Real.pi * (-1 / 4 : ℝ) = -(Real.pi / 2) := by ring
  apply vec3_ext
  · simp only [witnessAQInv, localLinearQ_apply, vec3_apply_zero, hpi, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  · simp only [witnessAQInv, localLinearQ_apply, vec3_apply_one]; ring
  · simp only [witnessAQInv, localLinearQ_apply, vec3_apply_two, hpi, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; ring

private lemma witnessAP_ptY : witnessAP ptY = ptY1 := by
  have hpi : 2 * Real.pi * (1 / 8 : ℝ) = Real.pi / 4 := by ring
  apply vec3_ext
  · simp [witnessAP, ptY1]
  · simp only [witnessAP, ptY1, localLinearP_apply, ptY_one, ptY_two, vec3_apply_one,
      hpi, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  · simp only [witnessAP, ptY1, localLinearP_apply, ptY_one, ptY_two, vec3_apply_two,
      hpi, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring

private lemma cQ_add_witnessAQ_ptX : cQ + witnessAQ ptX = ptX1 := by
  apply vec3_ext <;> simp [cQ, ptX1, witnessAQ_apply]

private noncomputable def witnessAPEquiv : E3 ≃L[ℝ] E3 :=
  ContinuousLinearEquiv.equivOfInverse witnessAP witnessAPInv
    (fun v ↦ by
      have heq : witnessAPInv = localLinearP (1 / 1000000 : ℝ)⁻¹ (20 : ℝ)⁻¹ (-(1 / 8 : ℝ)) := by
        unfold witnessAPInv; congr 1 <;> norm_num
      rw [heq]
      exact localLinearP_inv (by norm_num) (by norm_num) v)
    (fun v ↦ by
      have heq : witnessAP = localLinearP (1000000 : ℝ)⁻¹ (1 / 20 : ℝ)⁻¹ (-(-1 / 8 : ℝ)) := by
        unfold witnessAP; congr 1 <;> norm_num
      rw [heq]
      exact localLinearP_inv (by norm_num) (by norm_num) v)

private noncomputable def witnessAQEquiv : E3 ≃L[ℝ] E3 :=
  ContinuousLinearEquiv.equivOfInverse witnessAQ witnessAQInv
    (fun v ↦ by
      apply vec3_ext <;> simp only [witnessAQ_apply, witnessAQInv_apply, vec3_apply_zero,
        vec3_apply_one, vec3_apply_two] <;> ring)
    (fun v ↦ by
      apply vec3_ext <;> simp only [witnessAQ_apply, witnessAQInv_apply, vec3_apply_zero,
        vec3_apply_one, vec3_apply_two] <;> ring)

private lemma det_localLinearP_pos {lam σ : ℝ} (φ : ℝ) (hlam : 0 < lam) (hσ : 0 < σ) :
    0 < LinearMap.det ((localLinearP lam σ φ : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) := by
  have heqL : localLinearP lam σ φ =
      linearMap3 lam 0 0 0 (σ * Real.cos (2 * Real.pi * φ)) (-(σ * Real.sin (2 * Real.pi * φ)))
        0 (σ * Real.sin (2 * Real.pi * φ)) (σ * Real.cos (2 * Real.pi * φ)) := by
    ext v i; fin_cases i <;> simp [localLinearP_apply, linearMap3_apply] <;> ring
  rw [heqL, det_linearMap3]
  have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * φ)
  have heq : lam * (σ * Real.cos (2 * Real.pi * φ) * (σ * Real.cos (2 * Real.pi * φ)) -
      -(σ * Real.sin (2 * Real.pi * φ)) * (σ * Real.sin (2 * Real.pi * φ))) -
      0 * (0 * (σ * Real.cos (2 * Real.pi * φ)) - -(σ * Real.sin (2 * Real.pi * φ)) * 0) +
      0 * (0 * (σ * Real.sin (2 * Real.pi * φ)) - σ * Real.cos (2 * Real.pi * φ) * 0) =
      lam * σ ^ 2 * (Real.sin (2 * Real.pi * φ) ^ 2 + Real.cos (2 * Real.pi * φ) ^ 2) := by ring
  rw [heq, hsc]
  positivity

private lemma det_localLinearQ_pos {lam σ : ℝ} (φ : ℝ) (hlam : 0 < lam) (hσ : 0 < σ) :
    0 < LinearMap.det ((localLinearQ lam σ φ : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) := by
  have heqL : localLinearQ lam σ φ =
      linearMap3 (lam * Real.cos (2 * Real.pi * φ)) 0 (-(lam * Real.sin (2 * Real.pi * φ)))
        0 σ 0 (lam * Real.sin (2 * Real.pi * φ)) 0 (lam * Real.cos (2 * Real.pi * φ)) := by
    ext v i; fin_cases i <;> simp [localLinearQ_apply, linearMap3_apply] <;> ring
  rw [heqL, det_linearMap3]
  have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * φ)
  have heq : lam * Real.cos (2 * Real.pi * φ) * (σ * (lam * Real.cos (2 * Real.pi * φ)) - 0 * 0) -
      0 * (0 * (lam * Real.cos (2 * Real.pi * φ)) - 0 * (lam * Real.sin (2 * Real.pi * φ))) +
      -(lam * Real.sin (2 * Real.pi * φ)) * (0 * 0 - σ * (lam * Real.sin (2 * Real.pi * φ))) =
      σ * lam ^ 2 * (Real.sin (2 * Real.pi * φ) ^ 2 + Real.cos (2 * Real.pi * φ) ^ 2) := by ring
  rw [heq, hsc]
  positivity

/-- Polynomial diffeomorphism realizing the quadratic `P → Q` transition map. -/
private def polyT2 (w : E3) : E3 :=
  vec3 (1 + w 2) (w 0 + (w 1 + w 2) ^ 2) (1 + w 1 + w 2)

private def polyT2Inv (q : E3) : E3 :=
  vec3 (q 1 - (q 2 - 1) ^ 2) (q 2 - q 0) (q 0 - 1)

private lemma contDiff_vec3 {f₀ f₁ f₂ : E3 → ℝ}
    (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂) :
    ContDiff ℝ ∞ (fun u ↦ vec3 (f₀ u) (f₁ u) (f₂ u)) := by
  have hsum : (fun u ↦ vec3 (f₀ u) (f₁ u) (f₂ u)) =
      fun u ↦ f₀ u • vec3 1 0 0 + f₁ u • vec3 0 1 0 + f₂ u • vec3 0 0 1 := by
    funext u; apply vec3_ext <;> simp
  rw [hsum]
  exact ((h₀.smul contDiff_const).add (h₁.smul contDiff_const)).add (h₂.smul contDiff_const)

private noncomputable def polyT2Diffeo : E3 ≃ₘ^∞⟮modelE3, modelE3⟯ E3 where
  toFun := polyT2
  invFun := polyT2Inv
  left_inv w := by
    apply vec3_ext <;> simp only [polyT2, polyT2Inv, vec3_apply_zero, vec3_apply_one,
      vec3_apply_two] <;> ring
  right_inv q := by
    apply vec3_ext <;> simp only [polyT2, polyT2Inv, vec3_apply_zero, vec3_apply_one,
      vec3_apply_two] <;> ring
  contMDiff_toFun := by
    have hc : ∀ i : Fin 3, ContDiff ℝ ∞ (fun u : E3 ↦ u i) :=
      fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    exact (contDiff_vec3 (contDiff_const.add (hc 2))
      ((hc 0).add (((hc 1).add (hc 2)).pow 2))
      ((contDiff_const.add (hc 1)).add (hc 2))).contMDiff
  contMDiff_invFun := by
    have hc : ∀ i : Fin 3, ContDiff ℝ ∞ (fun u : E3 ↦ u i) :=
      fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    exact (contDiff_vec3 ((hc 1).sub (((hc 2).sub contDiff_const).pow 2))
      ((hc 2).sub (hc 0)) ((hc 0).sub contDiff_const)).contMDiff

private lemma polyT2Diffeo_apply (w : E3) : polyT2Diffeo w = polyT2 w := rfl

private lemma isOrientationPreservingAt_polyT2_zero :
    stdOrientE3.IsOrientationPreservingAt stdOrientE3 polyT2 0 := by
  have hp : ∀ i : Fin 3, HasFDerivAt (fun u : E3 ↦ u i) (EuclideanSpace.proj (𝕜 := ℝ) i) 0 :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hsq : HasFDerivAt (fun u : E3 ↦ (u 1 + u 2) ^ 2) (0 : E3 →L[ℝ] ℝ) 0 :=
    (((hp 1).fun_add (hp 2)).pow 2).congr_fderiv (by simp)
  have h0 : HasFDerivAt (fun u : E3 ↦ 1 + u 2) (EuclideanSpace.proj (𝕜 := ℝ) 2) 0 :=
    (hp 2).const_add 1
  have h1 : HasFDerivAt (fun u : E3 ↦ u 0 + (u 1 + u 2) ^ 2)
      (EuclideanSpace.proj (𝕜 := ℝ) 0) 0 := ((hp 0).fun_add hsq).congr_fderiv (by simp)
  have h2 : HasFDerivAt (fun u : E3 ↦ 1 + u 1 + u 2)
      (EuclideanSpace.proj (𝕜 := ℝ) 1 + EuclideanSpace.proj (𝕜 := ℝ) 2) 0 :=
    ((hp 1).const_add 1).fun_add (hp 2)
  have hsum : polyT2 = fun u ↦ (1 + u 2) • vec3 1 0 0 +
      (u 0 + (u 1 + u 2) ^ 2) • vec3 0 1 0 + (1 + u 1 + u 2) • vec3 0 0 1 := by
    funext u; apply vec3_ext <;> simp [polyT2]
  let L : E3 ≃L[ℝ] E3 := ContinuousLinearEquiv.equivOfInverse
    (linearMap3 0 0 1 1 0 0 0 1 1) (linearMap3 0 1 0 (-1) 0 1 1 0 0)
    (fun _ ↦ by apply vec3_ext <;> simp [linearMap3_apply])
    (fun _ ↦ by apply vec3_ext <;> simp [linearMap3_apply])
  have hfd : HasFDerivAt polyT2 (L : E3 →L[ℝ] E3) 0 := by
    rw [hsum]
    refine (((h0.smul_const (vec3 1 0 0)).fun_add (h1.smul_const (vec3 0 1 0))).fun_add
      (h2.smul_const (vec3 0 0 1))).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun v ↦ by apply vec3_ext <;> simp [L, linearMap3_apply]
  refine isOrientationPreservingAt_of_hasFDerivAt (L := L) hfd ?_
  change 0 < LinearMap.det ((linearMap3 0 0 1 1 0 0 0 1 1 : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3)
  rw [det_linearMap3]; norm_num

private noncomputable def translateDiffeo (v : E3) : E3 ≃ₘ^∞⟮modelE3, modelE3⟯ E3 where
  toFun x := v + x
  invFun x := x - v
  left_inv x := add_sub_cancel_left v x
  right_inv x := add_sub_cancel v x
  contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
  contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff

private lemma translateDiffeo_apply (v x : E3) : translateDiffeo v x = v + x := rfl

private lemma isOrientationPreservingAt_translate (v x : E3) :
    stdOrientE3.IsOrientationPreservingAt stdOrientE3 (fun y : E3 ↦ v + y) x :=
  isOrientationPreservingAt_of_hasFDerivAt (L := ContinuousLinearEquiv.refl ℝ E3)
    ((hasFDerivAt_id x).const_add v) (by simp)

/-! #### Four Disjoint Embeddings and Compactly Supported Diffeomorphism on `ℝ³` -/

private noncomputable def psiDiffeo : Fin 4 → (E3 ≃ₘ^∞⟮modelE3, modelE3⟯ E3)
  | 0 => witnessAPEquiv.toDiffeomorph
  | 1 => ((translateDiffeo (-cQ)).trans witnessAQEquiv.toDiffeomorph).trans (translateDiffeo cQ)
  | 2 => ((translateDiffeo (-ptX1)).trans witnessAQEquiv.symm.toDiffeomorph).trans
      (translateDiffeo ptXTilde)
  | 3 => (((translateDiffeo (-ptY1)).trans witnessAPEquiv.symm.toDiffeomorph).trans
      polyT2Diffeo).trans (translateDiffeo cQ)

private noncomputable def srcCenter : Fin 4 → E3
  | 0 => 0
  | 1 => cQ
  | 2 => ptX1
  | 3 => ptY1

private noncomputable def srcRadius : Fin 4 → ℝ
  | 0 => 18
  | 1 => 18
  | 2 => 1 / 500
  | 3 => 1

private lemma srcRadius_pos : ∀ i : Fin 4, 0 < srcRadius i := fun i ↦ by
  fin_cases i <;> norm_num [srcRadius]

private noncomputable def srcEmb (i : Fin 4) :
    TauCeti.SmoothEmbedding modelE3 modelE3 ∞ E3 E3 :=
  ballEmb (srcCenter i) (srcRadius_pos i)

private noncomputable def dstEmb (i : Fin 4) :
    TauCeti.SmoothEmbedding modelE3 modelE3 ∞ E3 E3 :=
  (srcEmb i).transDiffeomorph (psiDiffeo i)

private lemma abs_coord_le_norm (v : E3) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  simpa using PiLp.norm_apply_le v i

private lemma pairwise_disjoint_srcEmb : Pairwise (Disjoint on fun i ↦ range (srcEmb i)) := by
  have hrange : ∀ i : Fin 4, range (srcEmb i) = ball (srcCenter i) (srcRadius i) :=
    fun i ↦ range_ballEmb (srcCenter i) (srcRadius_pos i)
  have hdisj : ∀ i j : Fin 4, i < j → Disjoint (range (srcEmb i)) (range (srcEmb j)) := by
    intro i j hij
    rw [hrange i, hrange j, Set.disjoint_left]
    intro p hpi hpj
    rw [mem_ball, dist_eq_norm] at hpi hpj
    have hcoord : ∀ (q c : E3) (r : ℝ), ‖q - c‖ < r → |q 0 - c 0| < r := fun q c r h ↦
      lt_of_le_of_lt (abs_coord_le_norm (q - c) 0) h
    fin_cases i <;> fin_cases j <;> simp only [Fin.mk_lt_mk] at hij <;> try omega
    · have h0 := abs_lt.mp (hcoord p 0 18 hpi)
      have h1 := abs_lt.mp (hcoord p cQ 18 hpj)
      simp [cQ] at h0 h1; linarith
    · have h0 := abs_lt.mp (hcoord p 0 18 hpi)
      have h2 := abs_lt.mp (hcoord p ptX1 (1 / 500) hpj)
      simp [ptX1] at h0 h2; linarith
    · simp only [srcCenter, srcRadius, sub_zero] at hpi hpj
      have hY1 : 19 < ‖ptY1‖ := by
        have hsq : ‖ptY1‖ ^ 2 = 800 := by
          rw [ptY1, norm_vec3_sq, zero_pow two_ne_zero, zero_add, zero_add, mul_pow,
            Real.sq_sqrt (by norm_num)]
          norm_num
        nlinarith [norm_nonneg ptY1]
      have htri : ‖ptY1‖ ≤ ‖p‖ + ‖p - ptY1‖ := by simpa using norm_sub_le p (p - ptY1)
      linarith
    · simp only [srcCenter, srcRadius] at hpi hpj
      have h12 : ‖ptX1 - cQ‖ = 20 := by
        have hsub : ptX1 - cQ = vec3 0 20 0 := by apply vec3_ext <;> simp [ptX1, cQ]
        have hsq : ‖ptX1 - cQ‖ ^ 2 = 400 := by rw [hsub, norm_vec3_sq]; norm_num
        nlinarith [norm_nonneg (ptX1 - cQ)]
      have htri : ‖ptX1 - cQ‖ ≤ ‖p - cQ‖ + ‖p - ptX1‖ := by
        simpa [sub_sub_sub_cancel_left] using norm_sub_le (p - cQ) (p - ptX1)
      linarith
    · have h1 := abs_lt.mp (hcoord p cQ 18 hpi)
      have h3 := abs_lt.mp (hcoord p ptY1 1 hpj)
      simp [cQ, ptY1] at h1 h3; linarith
    · have h2 := abs_lt.mp (hcoord p ptX1 (1 / 500) hpi)
      have h3 := abs_lt.mp (hcoord p ptY1 1 hpj)
      simp [ptX1, ptY1] at h2 h3; linarith
  intro i j hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hdisj i j hlt
  · exact (hdisj j i hgt).symm

private lemma dstEmb_x_bounds :
    (∀ q ∈ range (dstEmb 0), q 0 ∈ Ioo (-1 / 1000 : ℝ) (1 / 1000)) ∧
    (∀ q ∈ range (dstEmb 1), q 0 ∈ Ioo (999 + 4 / 10 : ℝ) (1000 + 6 / 10)) ∧
    (∀ q ∈ range (dstEmb 2), q 0 ∈ Ioo (9 / 10 : ℝ) (11 / 10)) ∧
    (∀ q ∈ range (dstEmb 3), q 0 ∈ Ioo (1000 + 9 / 10 : ℝ) (1001 + 1 / 10)) := by
  have hmem : ∀ i q, q ∈ range (dstEmb i) → ∃ p ∈ ball (srcCenter i) (srcRadius i),
      psiDiffeo i p = q := by
    intro i q ⟨x, hx⟩
    refine ⟨srcEmb i x, ?_, by simpa [dstEmb] using hx⟩
    rw [← range_ballEmb (srcCenter i) (srcRadius_pos i)]
    exact mem_range_self x
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := hmem 0 q hq
    rw [mem_ball, dist_eq_norm, srcCenter, srcRadius, sub_zero] at hp
    have hx := abs_lt.mp (lt_of_le_of_lt (abs_coord_le_norm p 0) hp)
    change (witnessAP p) 0 ∈ _
    simp only [witnessAP, localLinearP_apply, vec3_apply_zero, mem_Ioo]
    constructor <;> linarith
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := hmem 1 q hq
    rw [mem_ball, dist_eq_norm, srcCenter, srcRadius] at hp
    have hz := abs_lt.mp (lt_of_le_of_lt (abs_coord_le_norm (p - cQ) 2) hp)
    have hval : (psiDiffeo 1 p) 0 = 1000 + -(p - cQ) 2 / 30 := by
      change (cQ + witnessAQ ((-cQ) + p)) 0 = _
      rw [show (-cQ) + p = p - cQ by abel, witnessAQ_apply]
      rfl
    rw [hval, mem_Ioo]; constructor <;> linarith
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := hmem 2 q hq
    rw [mem_ball, dist_eq_norm, srcCenter, srcRadius] at hp
    have hz := abs_lt.mp (lt_of_le_of_lt (abs_coord_le_norm (p - ptX1) 2) hp)
    have hval : (psiDiffeo 2 p) 0 = 1 + 30 * (p - ptX1) 2 := by
      change (ptXTilde + witnessAQInv ((-ptX1) + p)) 0 = _
      rw [show (-ptX1) + p = p - ptX1 by abel, witnessAQInv_apply]
      rfl
    rw [hval, mem_Ioo]; constructor <;> linarith
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := hmem 3 q hq
    rw [mem_ball, dist_eq_norm, srcCenter, srcRadius] at hp
    have hv1 : |(p - ptY1) 1| < 1 := lt_of_le_of_lt (abs_coord_le_norm (p - ptY1) 1) hp
    have hv2 : |(p - ptY1) 2| < 1 := lt_of_le_of_lt (abs_coord_le_norm (p - ptY1) 2) hp
    set θ : ℝ := 2 * Real.pi * (-1 / 8 : ℝ)
    have hval : (psiDiffeo 3 p) 0 =
        1000 + (1 + 1 / 20 * (Real.sin θ * (p - ptY1) 1 + Real.cos θ * (p - ptY1) 2)) := by
      change (cQ + polyT2 (witnessAPInv ((-ptY1) + p))) 0 = _
      rw [show (-ptY1) + p = p - ptY1 by abel]
      simp only [cQ, polyT2, witnessAPInv, localLinearP_apply, vec3_add, vec3_apply_zero,
        vec3_apply_two, θ]
    have habs : |Real.sin θ * (p - ptY1) 1 + Real.cos θ * (p - ptY1) 2| < 2 := by
      calc |Real.sin θ * (p - ptY1) 1 + Real.cos θ * (p - ptY1) 2|
          ≤ |Real.sin θ * (p - ptY1) 1| + |Real.cos θ * (p - ptY1) 2| := abs_add_le _ _
        _ = |Real.sin θ| * |(p - ptY1) 1| + |Real.cos θ| * |(p - ptY1) 2| := by
            rw [abs_mul, abs_mul]
        _ ≤ 1 * |(p - ptY1) 1| + 1 * |(p - ptY1) 2| := by
            gcongr
            · exact Real.abs_sin_le_one θ
            · exact Real.abs_cos_le_one θ
        _ < 2 := by linarith
    have hlt := abs_lt.mp habs
    rw [hval, mem_Ioo]; constructor <;> linarith

private lemma pairwise_disjoint_dstEmb : Pairwise (Disjoint on fun i ↦ range (dstEmb i)) := by
  obtain ⟨hb0, hb1, hb2, hb3⟩ := dstEmb_x_bounds
  have hdisj : ∀ i j : Fin 4, i < j → Disjoint (range (dstEmb i)) (range (dstEmb j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro q hqi hqj
    fin_cases i <;> fin_cases j <;> simp only [Fin.mk_lt_mk] at hij <;> try omega
    · have := hb0 q hqi; have := hb1 q hqj; simp only [mem_Ioo] at *; linarith
    · have := hb0 q hqi; have := hb2 q hqj; simp only [mem_Ioo] at *; linarith
    · have := hb0 q hqi; have := hb3 q hqj; simp only [mem_Ioo] at *; linarith
    · have := hb1 q hqi; have := hb2 q hqj; simp only [mem_Ioo] at *; linarith
    · have := hb1 q hqi; have := hb3 q hqj; simp only [mem_Ioo] at *; linarith
    · have := hb2 q hqi; have := hb3 q hqj; simp only [mem_Ioo] at *; linarith
  intro i j hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hdisj i j hlt
  · exact (hdisj j i hgt).symm

private lemma isOrientationPreservingAt_psiDiffeo (i : Fin 4) :
    stdOrientE3.IsOrientationPreservingAt stdOrientE3 (psiDiffeo i) (srcCenter i) := by
  fin_cases i
  · exact TauCeti.Manifold.Orientation.isOrientationPreservingAt_of_det_pos stdOrientE3
      witnessAPEquiv (det_localLinearP_pos (1 / 8) (by norm_num) (by norm_num)) 0
  · have h1 := (TauCeti.Manifold.Orientation.isOrientationPreservingAt_of_det_pos stdOrientE3
      witnessAQEquiv (det_localLinearQ_pos (1 / 4) (by norm_num) (by norm_num)) ((-cQ) + cQ)).comp
      (isOrientationPreservingAt_translate (-cQ) cQ)
    exact (isOrientationPreservingAt_translate cQ _).comp h1
  · have h1 := (TauCeti.Manifold.Orientation.isOrientationPreservingAt_of_det_pos stdOrientE3
      witnessAQEquiv.symm (det_localLinearQ_pos (-1 / 4) (by norm_num) (by norm_num))
      ((-ptX1) + ptX1)).comp (isOrientationPreservingAt_translate (-ptX1) ptX1)
    exact (isOrientationPreservingAt_translate ptXTilde _).comp h1
  · have h1 := (TauCeti.Manifold.Orientation.isOrientationPreservingAt_of_det_pos stdOrientE3
      witnessAPEquiv.symm (det_localLinearP_pos (-1 / 8) (by norm_num) (by norm_num))
      ((-ptY1) + ptY1)).comp (isOrientationPreservingAt_translate (-ptY1) ptY1)
    have h0 : (⇑witnessAPEquiv.symm ∘ fun y ↦ (-ptY1) + y) ptY1 = 0 := by simp
    have h2 := (h0.symm ▸ isOrientationPreservingAt_polyT2_zero).comp h1
    exact (isOrientationPreservingAt_translate cQ _).comp h2

private lemma exists_witnessE3Diffeo :
    ∃ (Φ : E3 ≃ₘ^∞⟮modelE3, modelE3⟯ E3) (K : Set E3),
      IsCompact K ∧ (∀ y ∉ K, Φ y = y) ∧
        (∀ w ∈ chartCube, Φ w = witnessAP w) ∧
        (∀ w ∈ chartCube, Φ (w + cQ) = witnessAQ w + cQ) ∧
        (∀ w ∈ ball (0 : E3) (1 / 20000), Φ (ptX1 + witnessAQ w) = ptXTilde + w) ∧
        (∀ w ∈ ball (0 : E3) (1 / 100), Φ (ptY1 + witnessAP w) = polyT2 w + cQ) := by
  have hdim : 1 < Module.rank ℝ E3 := by
    have hfin : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
    rw [← Module.finrank_eq_rank, hfin]; norm_num
  have hfo : ∀ i : Fin 4, stdOrientE3.IsOrientationPreservingAt stdOrientE3 (srcEmb i) 0 :=
    fun i ↦ isOrientationPreservingAt_ballEmb (srcCenter i) (srcRadius_pos i)
  have hgo : ∀ i : Fin 4, stdOrientE3.IsOrientationPreservingAt stdOrientE3 (dstEmb i) 0 := by
    intro i
    rw [dstEmb, TauCeti.SmoothEmbedding.coe_transDiffeomorph]
    have h0 : srcEmb i 0 = srcCenter i := by rw [srcEmb, coe_ballEmb, univBall_apply_zero]
    exact (h0.symm ▸ isOrientationPreservingAt_psiDiffeo i).comp (hfo i)
  obtain ⟨Φ, K, hK, -, hΦK, hΦeq⟩ :=
    TauCeti.SmoothEmbedding.exists_diffeotopy_eqOn_of_pairwise_disjoint
      hdim isOpen_univ isPreconnected_univ srcEmb dstEmb
      pairwise_disjoint_srcEmb pairwise_disjoint_dstEmb
      (fun _ ↦ subset_univ _) (fun _ ↦ subset_univ _)
      stdOrientE3 stdOrientE3 hfo hgo (isCompact_closedBall (0 : E3) 10)
  have hact : ∀ (i : Fin 4) (p : E3),
      27 * ‖p - srcCenter i‖ ^ 2 ≤ 25 * srcRadius i ^ 2 → Φ.final p = psiDiffeo i p := by
    intro i p hp
    obtain ⟨x, hxA, rfl⟩ := mem_image_ballEmb_closedBall (srcRadius_pos i) hp
    simpa [srcEmb, dstEmb] using hΦeq i hxA
  have hcube_norm : ∀ w ∈ chartCube, ‖w‖ ^ 2 < 300 := fun w hw ↦ by
    have h0 := hw 0; have h1 := hw 1; have h2 := hw 2
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    simp only [mem_Ioo] at h0 h1 h2
    nlinarith
  refine ⟨Φ.final, K, hK, fun y hy ↦ (Φ.final_apply y).trans (hΦK 1 y hy), ?_, ?_, ?_, ?_⟩
  · intro w hw
    exact hact 0 w (by simp only [srcCenter, srcRadius, sub_zero]; linarith [hcube_norm w hw])
  · intro w hw
    have h := hact 1 (w + cQ) (by
      simp only [srcCenter, srcRadius, add_sub_cancel_right]; linarith [hcube_norm w hw])
    rw [h]; simp only [psiDiffeo, Diffeomorph.coe_trans, Function.comp_apply,
      translateDiffeo_apply, ContinuousLinearEquiv.coe_toDiffeomorph]
    rw [show (-cQ) + (w + cQ) = w by abel, add_comm]
    rfl
  · intro w hw
    rw [mem_ball_zero_iff] at hw
    have hAQ_sq : ‖witnessAQ w‖ ^ 2 ≤ 400 * ‖w‖ ^ 2 := by
      rw [witnessAQ_apply, norm_vec3_sq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]; nlinarith
    have hnorm : 27 * ‖ptX1 + witnessAQ w - ptX1‖ ^ 2 ≤ 25 * (1 / 500 : ℝ) ^ 2 := by
      rw [add_sub_cancel_left]; nlinarith [norm_nonneg w]
    rw [hact 2 (ptX1 + witnessAQ w) hnorm]
    simp only [psiDiffeo, Diffeomorph.coe_trans, Function.comp_apply, translateDiffeo_apply,
      ContinuousLinearEquiv.coe_toDiffeomorph, neg_add_cancel_left]
    exact congrArg (ptXTilde + ·) (witnessAQEquiv.symm_apply_apply w)
  · intro w hw
    rw [mem_ball_zero_iff] at hw
    have hAP_sq : ‖witnessAP w‖ ^ 2 ≤ 400 * ‖w‖ ^ 2 := by
      rw [witnessAP, localLinearP_apply, norm_vec3_sq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * (1 / 8 : ℝ))
      nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
    have hnorm : 27 * ‖ptY1 + witnessAP w - ptY1‖ ^ 2 ≤ 25 * (1 : ℝ) ^ 2 := by
      rw [add_sub_cancel_left]; nlinarith [norm_nonneg w]
    rw [hact 3 (ptY1 + witnessAP w) hnorm]
    simp only [psiDiffeo, Diffeomorph.coe_trans, Function.comp_apply, translateDiffeo_apply,
      polyT2Diffeo_apply, ContinuousLinearEquiv.coe_toDiffeomorph, neg_add_cancel_left]
    rw [show witnessAPEquiv.symm (witnessAP w) = w from witnessAPEquiv.symm_apply_apply w, add_comm]

/-! #### Spectral Condition, Irrationality, and Extension to `S³` -/

private lemma witness_mem_spectralSet :
    ((1 / 1000000 : ℝ), (20 : ℝ), (1 / 30 : ℝ), (20 : ℝ)) ∈ spectralSet := by
  have hsqrt : (1 / 1000000 : ℝ) ^ ((1 : ℝ) / 2) = 1 / 1000 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
  have hη : 1 < spectralExponent 20 (1 / 30) := by
    rw [spectralExponent_def, one_div, inv_inv, one_lt_div (Real.log_pos (by norm_num))]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hbase : (1 / 1000000 : ℝ) ^ ((1 : ℝ) / 2) * 20 = 1 / 50 := by rw [hsqrt]; norm_num
  have hpow_pos : 0 < (1 / 50 : ℝ) ^ spectralExponent 20 (1 / 30) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hpow_lt : (1 / 50 : ℝ) ^ spectralExponent 20 (1 / 30) < 1 / 50 := by
    simpa using Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0 : ℝ) < 1 / 50) (by norm_num) hη
  rw [mem_spectralSet, hbase]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by positivity, by linarith⟩

private lemma witness_irrational_spectralExponent :
    Irrational (spectralExponent 20 (1 / 30)) := by
  rw [Irrational]
  rintro ⟨q, hq⟩
  have hpos : 0 < spectralExponent 20 (1 / 30) :=
    spectralExponent_pos (by norm_num) (by norm_num) (by norm_num)
  have hqpos : (0 : ℚ) < q := by exact_mod_cast (hq.symm ▸ hpos)
  set m : ℕ := q.num.toNat
  set n : ℕ := q.den
  have hm : (m : ℝ) = (q.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_pos.mpr hqpos).le
  have hn_pos : 0 < n := q.pos
  have hlog : Real.log 30 / Real.log 20 = (m : ℝ) / (n : ℝ) := by
    rw [hm, ← Rat.cast_def, hq, spectralExponent_def, one_div, inv_inv]
  have hmul : (n : ℝ) * Real.log 30 = (m : ℝ) * Real.log 20 := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hlog20_ne : Real.log 20 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hn_ne, hlog20_ne] at hlog; linarith
  have hreal : (30 : ℝ) ^ n = (20 : ℝ) ^ m :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
      (by rw [Real.log_pow, Real.log_pow, hmul])
  have hnat : 30 ^ n = 20 ^ m := by exact_mod_cast hreal
  have h3dvd20 : 3 ∣ 20 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three
    (hnat ▸ dvd_pow (by norm_num : 3 ∣ 30) hn_pos.ne')
  omega

private def witnessQCoeffs : TransitionCoeffsQP where
  α₁ := 1
  α₂ := 0
  α₃ := 0
  β₂ := 1
  γ₃ := 1
  hNonDeg := by norm_num

private def witnessPCoeffs : TransitionCoeffsPQ where
  a₁ := 0
  a₂ := 0
  a₃ := 1
  b₁ := 1
  b₂ := 1
  b₃ := 1
  b₄ := 2
  c₁ := 0
  c₂ := 1
  c₃ := 1
  hc := rfl
  hNonDeg := by norm_num

private lemma fact_finrank_E4 : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨by simp⟩

private noncomputable def northPole : sphere3 :=
  ⟨WithLp.toLp 2 ![0, 0, 0, 1], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_four]⟩

private noncomputable def stereo3 : OpenPartialHomeomorph sphere3 E3 :=
  @stereographic' (EuclideanSpace ℝ (Fin 4)) _ _ 3 fact_finrank_E4 northPole

private noncomputable def shiftChart (c : E3) : OpenPartialHomeomorph sphere3 E3 :=
  (stereo3.trans (Homeomorph.subRight c).toOpenPartialHomeomorph).trans
    (OpenPartialHomeomorph.ofSet chartCube isOpen_chartCube)

private lemma stereo3_target : stereo3.target = univ := by
  have := fact_finrank_E4; exact stereographic'_target northPole

private lemma shiftChart_target (c : E3) : (shiftChart c).target = chartCube := by
  ext w; simp [shiftChart, stereo3_target]

private lemma shiftChart_symm_apply (c w : E3) :
    (shiftChart c).symm w = stereo3.symm (w + c) := rfl

private lemma shiftChart_apply (c : E3) (x : sphere3) :
    shiftChart c x = stereo3 x - c := rfl

private lemma stereo3_symm_mem_shiftChart_source (c z : E3) :
    stereo3.symm z ∈ (shiftChart c).source ↔ z - c ∈ chartCube := by
  have hmem : stereo3.symm z ∈ stereo3.source := stereo3.map_target (by simp [stereo3_target])
  have hinv : stereo3 (stereo3.symm z) = z := stereo3.right_inv (by simp [stereo3_target])
  simp [shiftChart, hmem, hinv]

private lemma shiftChart_mem_maximalAtlas (r : ℕ) (c : E3) :
    shiftChart c ∈ IsManifold.maximalAtlas modelE3 (r : ℕ∞) sphere3 := by
  have : IsManifold modelE3 (r : ℕ∞) sphere3 := IsManifold.of_le (by exact_mod_cast le_top)
  have hσ : stereo3 ∈ IsManifold.maximalAtlas modelE3 (r : ℕ∞) sphere3 :=
    IsManifold.subset_maximalAtlas ⟨northPole, rfl⟩
  refine (shiftChart c).mem_maximalAtlas_of_contMDiffOn ?_ ?_
  · exact (contDiff_id.sub contDiff_const).contMDiff.comp_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hσ).mono fun _ hx ↦ hx.1.1)
  · exact (contMDiffOn_symm_of_mem_maximalAtlas hσ).comp
      (contDiff_id.add contDiff_const).contMDiff.contMDiffOn fun _ _ ↦ by simp [stereo3_target]

private lemma add_mem_chartCube_of_ball {w p : E3} {δ : ℝ}
    (hw : w ∈ ball (0 : E3) δ) (hp : ∀ i : Fin 3, |p i| + δ ≤ 10) :
    w + p ∈ chartCube := fun i ↦ by
  have hwi : |w i| < δ := lt_of_le_of_lt (abs_coord_le_norm w i) (mem_ball_zero_iff.mp hw)
  have hsum : |(w + p) i| < 10 := by
    calc |(w + p) i| = |w i + p i| := rfl
      _ ≤ |w i| + |p i| := abs_add_le _ _
      _ < 10 := by linarith [hp i]
  exact abs_lt.mp hsum

/-- **Lemma 9.1 (`l.ultimolema`)**: For every regularity `r : ℕ`, there exist a `C^r`
diffeomorphism `f` of the unit 3-sphere `S³` and a `NonTransverseCycle f` satisfying Conditions
(A)–(C), with irrational spectral exponent and with limit coefficients satisfying
`SatisfiesBlenderRestrictions ε ξ μ` for every `ε > 0`, `ξ ∈ (1.18, 1.19)`, and `μ ∈ (-10, -9)`. -/
theorem exists_nonTransverseCycle_blender (r : ℕ) :
    ∃ (f : sphere3 ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ sphere3) (c : NonTransverseCycle f),
      Irrational (spectralExponent c.σP c.lamQ) ∧
        ∀ ε > 0, ∀ ξ ∈ Ioo (118 / 100 : ℝ) (119 / 100), ∀ μ ∈ Ioo (-10 : ℝ) (-9),
          SatisfiesBlenderRestrictions ε ξ μ (limitCoeffs ξ c.qCoeffs c.pCoeffs) := by
  obtain ⟨Φ, K, hK, hΦK, hΦP, hΦQ, hΦT1, hΦT2⟩ := exists_witnessE3Diffeo
  have : IsManifold modelE3 ∞ sphere3 := IsManifold.of_le le_top
  have : IsManifold modelE3 (r : ℕ∞) sphere3 := IsManifold.of_le (by exact_mod_cast le_top)
  have hσ_atlas : stereo3 ∈ IsManifold.maximalAtlas modelE3 ∞ sphere3 :=
    IsManifold.subset_maximalAtlas ⟨northPole, rfl⟩
  have hχo : Topology.IsOpenEmbedding stereo3.symm := stereo3.symm.isOpenEmbedding stereo3_target
  have hχ : IsLocalDiffeomorph modelE3 modelE3 ∞ stereo3.symm := fun w ↦
    stereo3.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hσ_atlas (by simp [stereo3_target])
  obtain ⟨fInf, hfInf_eq, -⟩ := hχ.exists_diffeomorph_extend_of_isCompact hχo Φ hK hΦK
  let f : sphere3 ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ sphere3 :=
    { toEquiv := fInf.toEquiv
      contMDiff_toFun := fInf.contMDiff_toFun.of_le (by exact_mod_cast le_top)
      contMDiff_invFun := fInf.contMDiff_invFun.of_le (by exact_mod_cast le_top) }
  have hf_eq : ∀ z : E3, f (stereo3.symm z) = stereo3.symm (Φ z) := hfInf_eq
  have hf_iter : ∀ (k : ℕ) (z : E3), f^[k] (stereo3.symm z) = stereo3.symm (Φ^[k] z) := fun k ↦ by
    induction k with
    | zero => intro z; rfl
    | succ k ih =>
      intro z; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hf_eq]
  have hdisj : Disjoint (shiftChart 0).source (shiftChart cQ).source := by
    rw [Set.disjoint_left]
    intro x hxP hxQ
    have h0P : (stereo3 x) 0 < 10 := by simpa [shiftChart] using (hxP.2 0).2
    have h0Q : -10 < (stereo3 x - cQ) 0 := by simpa [shiftChart] using (hxQ.2 0).1
    simp [cQ] at h0Q; linarith
  have hP_ne_Q : stereo3.symm 0 ≠ stereo3.symm cQ := fun h ↦ by
    have h0 := congrArg (fun p : E3 ↦ p 0) (hχo.injective h)
    simp [cQ] at h0
  have hUX_sub : ∀ w ∈ ball (0 : E3) (1 / 20000), w + ptX ∈ chartCube := fun w hw ↦
    add_mem_chartCube_of_ball hw fun i ↦ by fin_cases i <;> simp <;> norm_num
  have hUY_sub : ∀ w ∈ ball (0 : E3) (1 / 100), w + ptY ∈ chartCube := fun w hw ↦
    add_mem_chartCube_of_ball hw fun i ↦ by fin_cases i <;> simp <;> norm_num
  have hordZero : IsOrderTwoAtZero (fun _ : E3 ↦ (0 : ℝ)) := by
    rw [isOrderTwoAtZero_iff]; simp
  have htanZero : IsTangencyRemainderAtZero (fun _ : E3 ↦ (0 : ℝ)) :=
    ⟨hordZero, fun _ _ _ _ ↦ by simp [iteratedFDeriv_const_of_ne (by norm_num : (2 : ℕ) ≠ 0)]⟩
  let cyc : NonTransverseCycle f :=
    { P := stereo3.symm 0
      Q := stereo3.symm cQ
      hPQ := hP_ne_Q
      chartP := shiftChart 0
      chartQ := shiftChart cQ
      chartP_mem := shiftChart_mem_maximalAtlas r 0
      chartQ_mem := shiftChart_mem_maximalAtlas r cQ
      disjoint_charts := hdisj
      chartP_target := shiftChart_target 0
      chartQ_target := shiftChart_target cQ
      P_mem := (stereo3_symm_mem_shiftChart_source 0 0).mpr (by simp)
      Q_mem := (stereo3_symm_mem_shiftChart_source cQ cQ).mpr (by simp)
      chartP_P := by simp [shiftChart_apply, stereo3.right_inv (by simp [stereo3_target])]
      chartQ_Q := by simp [shiftChart_apply, stereo3.right_inv (by simp [stereo3_target])]
      lamP := 1 / 1000000
      σP := 20
      φP := 1 / 8
      lamQ := 1 / 30
      σQ := 20
      φQ := 1 / 4
      hφP := by norm_num
      hφQ := by norm_num
      hφ_ne := by norm_num
      hNonRealP := by
        rw [show 2 * Real.pi * (1 / 8 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four]; positivity
      hNonRealQ := by
        rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]; norm_num
      hSpectral := witness_mem_spectralSet
      hfP := fun w hw _ ↦ by
        rw [shiftChart_symm_apply, add_zero, hf_eq, hΦP w hw, shiftChart_symm_apply, add_zero]; rfl
      hfQ := fun w hw _ ↦ by
        rw [shiftChart_symm_apply, hf_eq, hΦQ w hw, shiftChart_symm_apply]; rfl
      N₁ := 2
      hN₁ := by norm_num
      qCoeffs := witnessQCoeffs
      UX := ball (0 : E3) (1 / 20000)
      hUX_open := isOpen_ball
      hUX_zero := mem_ball_self (by norm_num)
      hUX_sub := hUX_sub
      Htilde := fun _ _ ↦ 0
      hHtilde_smooth := fun _ ↦ contDiffOn_const
      hHtilde_ord := fun _ ↦ hordZero
      hTrans1 := fun w hw ↦ by
        have hstep : f^[2] ((shiftChart cQ).symm (w + ptX)) = stereo3.symm (ptXTilde + w) := by
          rw [shiftChart_symm_apply, hf_iter]
          simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
          rw [hΦQ (w + ptX) (hUX_sub w hw), witnessAQ.map_add,
            show witnessAQ w + witnessAQ ptX + cQ = cQ + witnessAQ ptX + witnessAQ w by abel,
            cQ_add_witnessAQ_ptX, hΦT1 w hw]
        have hcube : ptXTilde + w ∈ chartCube := by
          rw [add_comm]
          exact add_mem_chartCube_of_ball hw fun i ↦ by fin_cases i <;> simp <;> norm_num
        refine ⟨hstep ▸ (stereo3_symm_mem_shiftChart_source 0 _).mpr (by simpa using hcube), ?_⟩
        rw [hstep, shiftChart_apply, stereo3.right_inv (by simp [stereo3_target]), sub_zero]
        apply vec3_ext <;> simp [witnessQCoeffs]
      hFirstHitP := fun j hj0 hj2 ↦ by
        have hj1 : j = 1 := by omega
        subst hj1
        rw [Function.iterate_one, shiftChart_symm_apply, hf_eq, hΦQ ptX ptX_mem_chartCube,
          add_comm, cQ_add_witnessAQ_ptX, stereo3_symm_mem_shiftChart_source]
        intro hmem; have h0 := (hmem 0).2; simp [ptX1] at h0; linarith
      hAvoidQ_X := fun j hj0 hj2 hmem ↦ by
        have hj1 : j = 1 := by omega
        subst hj1
        rw [Function.iterate_one, shiftChart_symm_apply, hf_eq, hΦQ ptX ptX_mem_chartCube,
          add_comm, cQ_add_witnessAQ_ptX, stereo3_symm_mem_shiftChart_source] at hmem
        have h1 := (hmem 1).2; simp [ptX1, cQ] at h1; linarith
      N₂ := 2
      hN₂ := by norm_num
      pCoeffs := witnessPCoeffs
      UY := ball (0 : E3) (1 / 100)
      hUY_open := isOpen_ball
      hUY_zero := mem_ball_self (by norm_num)
      hUY_sub := hUY_sub
      Hmap := fun _ _ ↦ 0
      hHmap_smooth := fun _ ↦ contDiffOn_const
      hHmap_ord0 := hordZero
      hHmap_ord1 := htanZero
      hHmap_ord2 := hordZero
      hTrans2 := fun w hw ↦ by
        have hstep : f^[2] ((shiftChart 0).symm (w + ptY)) = stereo3.symm (polyT2 w + cQ) := by
          rw [shiftChart_symm_apply, add_zero, hf_iter]
          simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
          rw [hΦP (w + ptY) (hUY_sub w hw), witnessAP.map_add, witnessAP_ptY, add_comm, hΦT2 w hw]
        have hcube : polyT2 w ∈ chartCube := fun i ↦ by
          have hw0 := abs_lt.mp (lt_of_le_of_lt (abs_coord_le_norm w 0) (mem_ball_zero_iff.mp hw))
          have hw1 := abs_lt.mp (lt_of_le_of_lt (abs_coord_le_norm w 1) (mem_ball_zero_iff.mp hw))
          have hw2 := abs_lt.mp (lt_of_le_of_lt (abs_coord_le_norm w 2) (mem_ball_zero_iff.mp hw))
          fin_cases i <;> simp [polyT2] <;> constructor <;> nlinarith
        refine ⟨hstep ▸ (stereo3_symm_mem_shiftChart_source cQ _).mpr (by simpa using hcube), ?_⟩
        rw [hstep, shiftChart_apply, stereo3.right_inv (by simp [stereo3_target]),
          add_sub_cancel_right]
        apply vec3_ext <;> simp [witnessPCoeffs, polyT2]; ring
      hFirstHitQ := fun j hj0 hj2 ↦ by
        have hj1 : j = 1 := by omega
        subst hj1
        rw [Function.iterate_one, shiftChart_symm_apply, add_zero, hf_eq, hΦP ptY ptY_mem_chartCube,
          witnessAP_ptY, stereo3_symm_mem_shiftChart_source]
        intro hmem; have h0 := (hmem 0).1; simp [ptY1, cQ] at h0; linarith
      hAvoidP_Y := fun j hj0 hj2 hmem ↦ by
        have hj1 : j = 1 := by omega
        subst hj1
        rw [Function.iterate_one, shiftChart_symm_apply, add_zero, hf_eq, hΦP ptY ptY_mem_chartCube,
          witnessAP_ptY, stereo3_symm_mem_shiftChart_source] at hmem
        have h2 := (hmem 2).2; simp [ptY1] at h2
        have hsq : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        linarith
      hSign := by norm_num [witnessQCoeffs, witnessPCoeffs] }
  refine ⟨f, cyc, witness_irrational_spectralExponent, fun ε hε ξ hξ μ hμ ↦ ?_⟩
  rw [satisfiesBlenderRestrictions_iff, mem_blenderOpenSet]
  refine ⟨?_, hξ, hμ, ?_, ?_⟩
  · simp only [cyc, limitCoeffs_s1, limitCoeffs_s2, limitCoeffs_s5, witnessQCoeffs, witnessPCoeffs]
    positivity
  · simp only [cyc, limitCoeffs_s1, limitCoeffs_s2, limitCoeffs_s3, witnessQCoeffs,
      witnessPCoeffs, mem_Ioo]
    norm_num; exact hε
  · simp only [cyc, limitCoeffs_s1, limitCoeffs_s2, limitCoeffs_s4, witnessQCoeffs,
      witnessPCoeffs, mem_Ioo]
    norm_num; exact hε

end Papers.arxiv_1806_06409
