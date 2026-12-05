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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Core Definitions, Conjugacy, and Spectral Conditions

Foundational definitions, endomorphism conjugacies, spectral conditions, local linear dynamics,
transition maps, and the non-transverse heterodimensional cycle structure for Díaz–Pérez,
*Hénon-like families and blender-horseshoes at non-transverse heterodimensional cycles*
(`arXiv:1806.06409v1`).

## Main declarations

* `vec3`, `modelE3`, `linearMap3`: Euclidean 3-space helpers and standard manifold model.
* `henonG`, `EndomorphismCoeffs`, `endomorphismE`, `thetaConj`, `thetaSpatial`, `thetaConjEquiv`,
  `thetaConj_equiv`, `thetaConj_semiconj`, `blenderOpenSet`, `SatisfiesBlenderRestrictions`:
  the center-unstable Hénon-like family `G`, the endomorphism family `E`, their linear conjugacy
  `Θ`, and the blender-horseshoe parameter domain `O_ε`.
* `spectralExponent`, `spectralSet`, `spectralAuxSet`, `exists_interval_spectral`,
  `isOpen_spectralSet`, `nonempty_spectralSet`: the spectral condition and its openness and
  nonemptiness.
* `rotX`, `rotY`, `localLinearP`, `localLinearQ`, `localLinearP_iterate`, `localLinearQ_iterate`:
  three-dimensional axis rotations and local linearizations at the saddle-focus fixed points.
* `ptX`, `ptXTilde`, `ptY`, `ptYTilde`, `chartCube`, `TransitionCoeffsQP`, `TransitionCoeffsPQ`,
  `limitCoeffs`, `tauConst`, `IsOrderTwoAtZero`, `IsTangencyRemainderAtZero`, `transition1Map`,
  `transition2Map`, `transition1_quasiTransverse`, `transition2_heterodimensionalTangency`:
  semi-local transition maps, limit coefficients, and differential characterizations of the
  quasi-transverse intersection and heterodimensional tangency.
* `NonTransverseCycle`: complete specification of a `C^r` diffeomorphism on a 3-manifold
  exhibiting a non-transverse heterodimensional cycle satisfying Conditions (A)–(C).

## Source correspondence

* `henonG`, `endomorphismE`, `thetaConj`, `thetaConj_semiconj`, `blenderOpenSet`: Section 2.1
  (Eqs. (2.1)–(2.2), conjugacy `Θ`, open set `O_ε`).
* `SatisfiesBlenderRestrictions`: Section 2.2 (Eq. (2.3), aligned with Section 2.1).
* `localLinearP`, `localLinearQ`, `spectralExponent`, `spectralSet`, `spectralAuxSet`,
  `exists_interval_spectral`, `isOpen_spectralSet`, `nonempty_spectralSet`: Section 3.1
  (Eqs. (3.1)–(3.4), Lemma 3.1, Claim 3.2).
* `TransitionCoeffsQP`, `transition1_quasiTransverse`, `TransitionCoeffsPQ`,
  `transition2_heterodimensionalTangency`, `NonTransverseCycle`: Sections 3.2–3.3
  (Eqs. (3.6)–(3.22), Remark 3.3, Remark 3.4).
* `tauConst`, `localLinearP_iterate`, `localLinearQ_iterate`, `limitCoeffs`: Remark 6.2,
  Remark 6.6, and Eq. (8.1).

## Implementation notes

In `arXiv:1806.06409v1`, Eq. (2.3) prints `ς₁ ς₅ ς₂⁻¹` as the fourth component of the conjugated
parameter tuple, whereas the conjugacy `Θ` in Section 2.1 produces `ς₁ ς₄ ς₂⁻¹`.
`SatisfiesBlenderRestrictions` uses the conjugated formula `ς₁ ς₄ ς₂⁻¹` (see `README.md`,
Formalization Notes, Note 1).
-/

@[expose] public section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Papers.arxiv_1806_06409

/-! ### Canonical Euclidean 3-Space Helpers -/

/-- Standard boundaryless real 3-dimensional manifold model `𝓘(ℝ, EuclideanSpace ℝ (Fin 3))`. -/
noncomputable abbrev modelE3 :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

/-- Construct a vector `(x, y, z)` in `EuclideanSpace ℝ (Fin 3)`. -/
def vec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x, y, z]

lemma vec3_def (x y z : ℝ) : vec3 x y z = WithLp.toLp 2 ![x, y, z] := rfl
@[simp] lemma vec3_apply_zero (x y z : ℝ) : vec3 x y z 0 = x := rfl
@[simp] lemma vec3_apply_one (x y z : ℝ) : vec3 x y z 1 = y := rfl
@[simp] lemma vec3_apply_two (x y z : ℝ) : vec3 x y z 2 = z := rfl

/-- Extensionality for vectors in `EuclideanSpace ℝ (Fin 3)` via their three coordinates. -/
lemma vec3_ext {p q : EuclideanSpace ℝ (Fin 3)}
    (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p = q := by
  ext i
  fin_cases i <;> assumption

@[simp] lemma vec3_eta (p : EuclideanSpace ℝ (Fin 3)) : vec3 (p 0) (p 1) (p 2) = p :=
  vec3_ext rfl rfl rfl

@[simp] lemma vec3_zero : vec3 0 0 0 = 0 := vec3_ext rfl rfl rfl

@[simp] lemma vec3_add (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    vec3 x₁ y₁ z₁ + vec3 x₂ y₂ z₂ = vec3 (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) := vec3_ext rfl rfl rfl

@[simp] lemma vec3_sub (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    vec3 x₁ y₁ z₁ - vec3 x₂ y₂ z₂ = vec3 (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) := vec3_ext rfl rfl rfl

@[simp] lemma vec3_neg (x y z : ℝ) : -vec3 x y z = vec3 (-x) (-y) (-z) := vec3_ext rfl rfl rfl

@[simp] lemma vec3_smul (c x y z : ℝ) :
    c • vec3 x y z = vec3 (c * x) (c * y) (c * z) := vec3_ext rfl rfl rfl

@[simp] lemma vec3_inj {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ} :
    vec3 x₁ y₁ z₁ = vec3 x₂ y₂ z₂ ↔ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ :=
  ⟨fun h ↦ ⟨congrFun (congrArg WithLp.ofLp h) 0, congrFun (congrArg WithLp.ofLp h) 1,
    congrFun (congrArg WithLp.ofLp h) 2⟩, fun ⟨h0, h1, h2⟩ ↦ by subst h0 h1 h2; rfl⟩

lemma vec3_eq_iff (p : EuclideanSpace ℝ (Fin 3)) (x y z : ℝ) :
    p = vec3 x y z ↔ p 0 = x ∧ p 1 = y ∧ p 2 = z :=
  ⟨fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩, fun ⟨h0, h1, h2⟩ ↦ vec3_ext h0 h1 h2⟩

private lemma norm_sq_eq_coords (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, add_assoc]

/-- Squared Euclidean norm of `vec3 x y z`. -/
lemma norm_vec3_sq (x y z : ℝ) : ‖vec3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  simpa using norm_sq_eq_coords (vec3 x y z)

/-- Continuous linear map on `EuclideanSpace ℝ (Fin 3)` specified by a `3 × 3` real matrix. -/
noncomputable def linearMap3 (a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        vec3 (a₀₀ * v 0 + a₀₁ * v 1 + a₀₂ * v 2)
          (a₁₀ * v 0 + a₁₁ * v 1 + a₁₂ * v 2)
          (a₂₀ * v 0 + a₂₁ * v 1 + a₂₂ * v 2)
      map_add' := fun _ _ ↦ by apply vec3_ext <;> simp <;> ring
      map_smul' := fun _ _ ↦ by apply vec3_ext <;> simp <;> ring }

lemma linearMap3_apply (a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    linearMap3 a₀₀ a₀₁ a₀₂ a₁₀ a₁₁ a₁₂ a₂₀ a₂₁ a₂₂ v =
      vec3 (a₀₀ * v 0 + a₀₁ * v 1 + a₀₂ * v 2)
        (a₁₀ * v 0 + a₁₁ * v 1 + a₁₂ * v 2)
        (a₂₀ * v 0 + a₂₁ * v 1 + a₂₂ * v 2) := rfl

private lemma hasFDerivAt_vec3 {g₀ g₁ g₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {d₀ d₁ d₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (h₀ : HasFDerivAt g₀ d₀ p) (h₁ : HasFDerivAt g₁ d₁ p) (h₂ : HasFDerivAt g₂ d₂ p) :
    HasFDerivAt (fun u ↦ vec3 (g₀ u) (g₁ u) (g₂ u))
      (d₀.smulRight (vec3 1 0 0) + d₁.smulRight (vec3 0 1 0) +
        d₂.smulRight (vec3 0 0 1)) p := by
  have hsum : (fun u ↦ vec3 (g₀ u) (g₁ u) (g₂ u)) =
      fun u ↦ g₀ u • vec3 1 0 0 + g₁ u • vec3 0 1 0 + g₂ u • vec3 0 0 1 := by
    funext u; apply vec3_ext <;> simp
  rw [hsum]
  exact ((h₀.smul_const (vec3 1 0 0)).add (h₁.smul_const (vec3 0 1 0))).add
    (h₂.smul_const (vec3 0 0 1))

/-! ### Center-Unstable Hénon-Like Family `G`, Endomorphism `E`, and Conjugacy `Θ` -/

/-- Center-unstable Hénon-like endomorphism `G_{ξ,μ,κ₁,κ₂}` on `ℝ³`. -/
def henonG (ξ μ κ₁ κ₂ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (p 1) (μ + p 1 ^ 2 + κ₁ * p 2 ^ 2 + κ₂ * p 1 * p 2) (ξ * p 2 + p 1)

lemma henonG_def (ξ μ κ₁ κ₂ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    henonG ξ μ κ₁ κ₂ p =
      vec3 (p 1) (μ + p 1 ^ 2 + κ₁ * p 2 ^ 2 + κ₂ * p 1 * p 2) (ξ * p 2 + p 1) := rfl

@[simp] lemma henonG_apply_zero (ξ μ κ₁ κ₂ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    henonG ξ μ κ₁ κ₂ p 0 = p 1 := rfl
@[simp] lemma henonG_apply_one (ξ μ κ₁ κ₂ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    henonG ξ μ κ₁ κ₂ p 1 = μ + p 1 ^ 2 + κ₁ * p 2 ^ 2 + κ₂ * p 1 * p 2 := rfl
@[simp] lemma henonG_apply_two (ξ μ κ₁ κ₂ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    henonG ξ μ κ₁ κ₂ p 2 = ξ * p 2 + p 1 := rfl

/-- Coefficient tuple `ς̄ = (ς₁, ς₂, ς₃, ς₄, ς₅)` for the limit endomorphism family `E`. -/
@[ext]
structure EndomorphismCoeffs where
  /-- Coefficient `ς₁` of `y` in the first coordinate of `E_{ξ,μ,ς̄}`. -/
  s1 : ℝ
  /-- Coefficient `ς₂` of `y²` in the second coordinate of `E_{ξ,μ,ς̄}`. -/
  s2 : ℝ
  /-- Coefficient `ς₃` of `x²` in the second coordinate of `E_{ξ,μ,ς̄}`. -/
  s3 : ℝ
  /-- Coefficient `ς₄` of `xy` in the second coordinate of `E_{ξ,μ,ς̄}`. -/
  s4 : ℝ
  /-- Coefficient `ς₅` of `y` in the third coordinate of `E_{ξ,μ,ς̄}`. -/
  s5 : ℝ

/-- Limit endomorphism family `E_{ξ,μ,ς̄}` on `ℝ³`. -/
def endomorphismE (ξ μ : ℝ) (c : EndomorphismCoeffs) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  vec3 (ξ * p 0 + c.s1 * p 1)
    (μ + c.s2 * p 1 ^ 2 + c.s3 * p 0 ^ 2 + c.s4 * p 0 * p 1)
    (c.s5 * p 1)

lemma endomorphismE_def (ξ μ : ℝ) (c : EndomorphismCoeffs) (p : EuclideanSpace ℝ (Fin 3)) :
    endomorphismE ξ μ c p =
      vec3 (ξ * p 0 + c.s1 * p 1)
        (μ + c.s2 * p 1 ^ 2 + c.s3 * p 0 ^ 2 + c.s4 * p 0 * p 1)
        (c.s5 * p 1) := rfl

@[simp] lemma endomorphismE_apply_zero (ξ μ : ℝ) (c : EndomorphismCoeffs)
    (p : EuclideanSpace ℝ (Fin 3)) : endomorphismE ξ μ c p 0 = ξ * p 0 + c.s1 * p 1 := rfl
@[simp] lemma endomorphismE_apply_one (ξ μ : ℝ) (c : EndomorphismCoeffs)
    (p : EuclideanSpace ℝ (Fin 3)) :
    endomorphismE ξ μ c p 1 = μ + c.s2 * p 1 ^ 2 + c.s3 * p 0 ^ 2 + c.s4 * p 0 * p 1 := rfl
@[simp] lemma endomorphismE_apply_two (ξ μ : ℝ) (c : EndomorphismCoeffs)
    (p : EuclideanSpace ℝ (Fin 3)) : endomorphismE ξ μ c p 2 = c.s5 * p 1 := rfl

/-- Linear parameter-space conjugacy `Θ(μ, x, y, z)` between `(μ, G)` and `(μ, E)`. -/
noncomputable def thetaConj (c : EndomorphismCoeffs) (q : ℝ × EuclideanSpace ℝ (Fin 3)) :
    ℝ × EuclideanSpace ℝ (Fin 3) :=
  (c.s2⁻¹ * q.1, vec3 (c.s2⁻¹ * c.s1 * q.2 2) (c.s2⁻¹ * q.2 1) (c.s2⁻¹ * c.s5 * q.2 0))

lemma thetaConj_def (c : EndomorphismCoeffs) (q : ℝ × EuclideanSpace ℝ (Fin 3)) :
    thetaConj c q =
      (c.s2⁻¹ * q.1, vec3 (c.s2⁻¹ * c.s1 * q.2 2) (c.s2⁻¹ * q.2 1) (c.s2⁻¹ * c.s5 * q.2 0)) :=
  rfl

/-- Spatial component of `Θ` as a continuous linear equivalence on `ℝ³` when `ς₁ ς₂ ς₅ ≠ 0`. -/
noncomputable def thetaSpatial (c : EndomorphismCoeffs) (hc : c.s1 * c.s2 * c.s5 ≠ 0) :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  have hs1 : c.s1 ≠ 0 := fun h ↦ hc (by simp [h])
  have hs2 : c.s2 ≠ 0 := fun h ↦ hc (by simp [h])
  have hs5 : c.s5 ≠ 0 := fun h ↦ hc (by simp [h])
  ContinuousLinearEquiv.equivOfInverse
    (linearMap3 0 0 (c.s2⁻¹ * c.s1) 0 c.s2⁻¹ 0 (c.s2⁻¹ * c.s5) 0 0)
    (linearMap3 0 0 (c.s2 * c.s5⁻¹) 0 c.s2 0 (c.s2 * c.s1⁻¹) 0 0)
    (fun _ ↦ by apply vec3_ext <;> simp [linearMap3_apply] <;> field_simp)
    (fun _ ↦ by apply vec3_ext <;> simp [linearMap3_apply] <;> field_simp)

@[simp] lemma thetaSpatial_apply (c : EndomorphismCoeffs) (hc : c.s1 * c.s2 * c.s5 ≠ 0)
    (p : EuclideanSpace ℝ (Fin 3)) :
    thetaSpatial c hc p =
      vec3 (c.s2⁻¹ * c.s1 * p 2) (c.s2⁻¹ * p 1) (c.s2⁻¹ * c.s5 * p 0) := by
  change linearMap3 0 0 (c.s2⁻¹ * c.s1) 0 c.s2⁻¹ 0 (c.s2⁻¹ * c.s5) 0 0 p = _
  apply vec3_ext <;> simp [linearMap3_apply]

@[simp] lemma thetaSpatial_symm_apply (c : EndomorphismCoeffs) (hc : c.s1 * c.s2 * c.s5 ≠ 0)
    (p : EuclideanSpace ℝ (Fin 3)) :
    (thetaSpatial c hc).symm p =
      vec3 (c.s2 * c.s5⁻¹ * p 2) (c.s2 * p 1) (c.s2 * c.s1⁻¹ * p 0) := by
  change linearMap3 0 0 (c.s2 * c.s5⁻¹) 0 c.s2 0 (c.s2 * c.s1⁻¹) 0 0 p = _
  apply vec3_ext <;> simp [linearMap3_apply]

/-- Full conjugacy `Θ` as a continuous linear equivalence on `ℝ × ℝ³` when `ς₁ ς₂ ς₅ ≠ 0`. -/
noncomputable def thetaConjEquiv (c : EndomorphismCoeffs) (hc : c.s1 * c.s2 * c.s5 ≠ 0) :
    (ℝ × EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] (ℝ × EuclideanSpace ℝ (Fin 3)) :=
  have hs2 : c.s2 ≠ 0 := fun h ↦ hc (by simp [h])
  (ContinuousLinearEquiv.equivOfInverse
    (c.s2⁻¹ • ContinuousLinearMap.id ℝ ℝ) (c.s2 • ContinuousLinearMap.id ℝ ℝ)
    (fun _ ↦ by simp [mul_inv_cancel_left₀ hs2])
    (fun _ ↦ by simp [inv_mul_cancel_left₀ hs2])).prodCongr (thetaSpatial c hc)

@[simp] lemma thetaConjEquiv_apply (c : EndomorphismCoeffs) (hc : c.s1 * c.s2 * c.s5 ≠ 0)
    (q : ℝ × EuclideanSpace ℝ (Fin 3)) :
    thetaConjEquiv c hc q = thetaConj c q := by
  ext <;> simp [thetaConjEquiv, thetaConj]

@[simp] lemma thetaConjEquiv_symm_apply (c : EndomorphismCoeffs) (hc : c.s1 * c.s2 * c.s5 ≠ 0)
    (q : ℝ × EuclideanSpace ℝ (Fin 3)) :
    (thetaConjEquiv c hc).symm q =
      (c.s2 * q.1, vec3 (c.s2 * c.s5⁻¹ * q.2 2) (c.s2 * q.2 1) (c.s2 * c.s1⁻¹ * q.2 0)) := by
  ext <;> simp [thetaConjEquiv]

/-- When `ς₁ ς₂ ς₅ ≠ 0`, `thetaConj c` is realized by a continuous linear equivalence of
`ℝ × ℝ³`. -/
theorem thetaConj_equiv (c : EndomorphismCoeffs) (hc : c.s1 * c.s2 * c.s5 ≠ 0) :
    ∃ e : (ℝ × EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] (ℝ × EuclideanSpace ℝ (Fin 3)),
      ⇑e = thetaConj c :=
  ⟨thetaConjEquiv c hc, funext (thetaConjEquiv_apply c hc)⟩

/-- `thetaConj c` semiconjugates `(μ, G_{ξ,μ,κ,η})` to `(μ, E_{ξ,μ,ς̄})` when `ς₂ ≠ 0`. -/
theorem thetaConj_semiconj (ξ : ℝ) (c : EndomorphismCoeffs) (hs2 : c.s2 ≠ 0)
    (q : ℝ × EuclideanSpace ℝ (Fin 3)) :
    thetaConj c
        (q.1, henonG ξ q.1 (c.s1 ^ 2 * c.s3 * c.s2⁻¹) (c.s1 * c.s4 * c.s2⁻¹) q.2) =
      ((thetaConj c q).1, endomorphismE ξ (thetaConj c q).1 c (thetaConj c q).2) := by
  refine Prod.ext rfl ?_
  apply vec3_ext <;> simp [thetaConj, henonG, endomorphismE] <;> field_simp

/-- Spatial conjugacy intertwining `henonG` and `endomorphismE` via `thetaSpatial`. -/
theorem thetaSpatial_semiconj (ξ μ : ℝ) (c : EndomorphismCoeffs) (hc : c.s1 * c.s2 * c.s5 ≠ 0)
    (p : EuclideanSpace ℝ (Fin 3)) :
    thetaSpatial c hc
        (henonG ξ μ (c.s1 ^ 2 * c.s3 * c.s2⁻¹) (c.s1 * c.s4 * c.s2⁻¹) p) =
      endomorphismE ξ (c.s2⁻¹ * μ) c (thetaSpatial c hc p) := by
  have hs2 : c.s2 ≠ 0 := fun h ↦ hc (by simp [h])
  simpa [thetaConj] using congrArg Prod.snd (thetaConj_semiconj ξ c hs2 (μ, p))

/-- Inverse spatial conjugacy intertwining `endomorphismE` and `henonG` via
`(thetaSpatial c).symm`. -/
theorem thetaSpatial_symm_semiconj (ξ μ : ℝ) (c : EndomorphismCoeffs)
    (hc : c.s1 * c.s2 * c.s5 ≠ 0) (p : EuclideanSpace ℝ (Fin 3)) :
    henonG ξ (c.s2 * μ) (c.s1 ^ 2 * c.s3 * c.s2⁻¹) (c.s1 * c.s4 * c.s2⁻¹)
        ((thetaSpatial c hc).symm p) =
      (thetaSpatial c hc).symm (endomorphismE ξ μ c p) := by
  have hs2 : c.s2 ≠ 0 := fun h ↦ hc (by simp [h])
  apply (thetaSpatial c hc).injective
  rw [thetaSpatial_semiconj, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply, inv_mul_cancel_left₀ hs2]

/-- Open parameter box `O_ε = (1.18, 1.19) × (-10, -9) × (-ε, ε)²` for blender-horseshoes. -/
noncomputable def blenderOpenSet (ε : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  Ioo (118 / 100) (119 / 100) ×ˢ Ioo (-10) (-9) ×ˢ Ioo (-ε) ε ×ˢ Ioo (-ε) ε

@[simp] lemma mem_blenderOpenSet {ε ξ μ κ₁ κ₂ : ℝ} :
    (ξ, μ, κ₁, κ₂) ∈ blenderOpenSet ε ↔
      ξ ∈ Ioo (118 / 100 : ℝ) (119 / 100) ∧ μ ∈ Ioo (-10 : ℝ) (-9) ∧
        κ₁ ∈ Ioo (-ε) ε ∧ κ₂ ∈ Ioo (-ε) ε := by
  simp [blenderOpenSet, and_assoc]

/-- The blender-horseshoe parameter box `O_ε` is open in `ℝ⁴`. -/
theorem isOpen_blenderOpenSet (ε : ℝ) : IsOpen (blenderOpenSet ε) :=
  isOpen_Ioo.prod (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo))

/-- Condition guaranteeing that `E_{ξ,μ,ς̄}` conjugates into `blenderOpenSet ε`. -/
def SatisfiesBlenderRestrictions (ε ξ μ : ℝ) (c : EndomorphismCoeffs) : Prop :=
  c.s1 * c.s2 * c.s5 ≠ 0 ∧
    (ξ, μ, c.s1 ^ 2 * c.s3 * c.s2⁻¹, c.s1 * c.s4 * c.s2⁻¹) ∈ blenderOpenSet ε

@[simp] lemma satisfiesBlenderRestrictions_iff (ε ξ μ : ℝ) (c : EndomorphismCoeffs) :
    SatisfiesBlenderRestrictions ε ξ μ c ↔
      c.s1 * c.s2 * c.s5 ≠ 0 ∧
        (ξ, μ, c.s1 ^ 2 * c.s3 * c.s2⁻¹, c.s1 * c.s4 * c.s2⁻¹) ∈ blenderOpenSet ε :=
  Iff.rfl

/-! ### Spectral Conditions and Local Linear Dynamics -/

/-- Spectral exponent `η = log(λ_Q⁻¹) / log(σ_P)` associated to the saddle-focus multipliers. -/
noncomputable def spectralExponent (σP lamQ : ℝ) : ℝ :=
  Real.log lamQ⁻¹ / Real.log σP

lemma spectralExponent_def (σP lamQ : ℝ) :
    spectralExponent σP lamQ = Real.log lamQ⁻¹ / Real.log σP := rfl

/-- The spectral exponent is strictly positive when `1 < σ_P` and `0 < λ_Q < 1`. -/
lemma spectralExponent_pos {σP lamQ : ℝ} (hσP : 1 < σP) (hlamQ0 : 0 < lamQ) (hlamQ1 : lamQ < 1) :
    0 < spectralExponent σP lamQ :=
  div_pos (Real.log_pos ((one_lt_inv₀ hlamQ0).mpr hlamQ1)) (Real.log_pos hσP)

/-- Set `P ⊆ ℝ⁴` of saddle-focus multiplier quadruples `(λ_P, σ_P, λ_Q, σ_Q)` satisfying the
spectral condition. -/
def spectralSet : Set (ℝ × ℝ × ℝ × ℝ) :=
  {q | 0 < q.1 ∧ q.1 < 1 ∧ 1 < q.2.1 ∧ 0 < q.2.2.1 ∧ q.2.2.1 < 1 ∧ 1 < q.2.2.2 ∧
    0 < (q.1 ^ ((1 : ℝ) / 2) * q.2.1) ^ (spectralExponent q.2.1 q.2.2.1) * q.2.2.2 ∧
    (q.1 ^ ((1 : ℝ) / 2) * q.2.1) ^ (spectralExponent q.2.1 q.2.2.1) * q.2.2.2 < 1}

@[simp] lemma mem_spectralSet {lamP σP lamQ σQ : ℝ} :
    (lamP, σP, lamQ, σQ) ∈ spectralSet ↔
      0 < lamP ∧ lamP < 1 ∧ 1 < σP ∧ 0 < lamQ ∧ lamQ < 1 ∧ 1 < σQ ∧
        0 < (lamP ^ ((1 : ℝ) / 2) * σP) ^ (spectralExponent σP lamQ) * σQ ∧
        (lamP ^ ((1 : ℝ) / 2) * σP) ^ (spectralExponent σP lamQ) * σQ < 1 :=
  Iff.rfl

/-- Auxiliary domain `Z̃ ⊆ ℝ²` of pairs `(λ_P, σ_P)` satisfying `0 < λ_P^{1/2} σ_P < 1`. -/
def spectralAuxSet : Set (ℝ × ℝ) :=
  {q | 0 < q.1 ∧ q.1 < 1 ∧ 1 < q.2 ∧
    0 < q.1 ^ ((1 : ℝ) / 2) * q.2 ∧ q.1 ^ ((1 : ℝ) / 2) * q.2 < 1}

@[simp] lemma mem_spectralAuxSet {lamP σP : ℝ} :
    (lamP, σP) ∈ spectralAuxSet ↔
      0 < lamP ∧ lamP < 1 ∧ 1 < σP ∧ 0 < lamP ^ ((1 : ℝ) / 2) * σP ∧
        lamP ^ ((1 : ℝ) / 2) * σP < 1 :=
  Iff.rfl

/-- For every `(λ_P, σ_P) ∈ Z̃` and `λ_Q ∈ (0, 1)`, there is an open interval `(1, σ*)` of
expanding multipliers `σ_Q` placing `(λ_P, σ_P, λ_Q, σ_Q)` in `spectralSet`. -/
theorem exists_interval_spectral {lamP σP lamQ : ℝ}
    (hZ : (lamP, σP) ∈ spectralAuxSet) (hlamQ : lamQ ∈ Ioo 0 1) :
    ∃ σStar > 1, ∀ σQ ∈ Ioo 1 σStar, (lamP, σP, lamQ, σQ) ∈ spectralSet := by
  rcases hZ with ⟨hlamP0, hlamP1, hσP1, ha0, ha1⟩
  rcases hlamQ with ⟨hlamQ0, hlamQ1⟩
  set a : ℝ := lamP ^ ((1 : ℝ) / 2) * σP
  set η : ℝ := spectralExponent σP lamQ
  have hη0 : 0 < η := spectralExponent_pos hσP1 hlamQ0 hlamQ1
  have haη0 : 0 < a ^ η := Real.rpow_pos_of_pos ha0 η
  have haη1 : a ^ η < 1 := Real.rpow_lt_one ha0.le ha1 hη0
  refine ⟨(a ^ η)⁻¹, (one_lt_inv₀ haη0).mpr haη1, fun σQ ⟨hσQ1, hσQlt⟩ ↦ ?_⟩
  refine ⟨hlamP0, hlamP1, hσP1, hlamQ0, hlamQ1, hσQ1, mul_pos haη0 (by linarith), ?_⟩
  calc
    a ^ η * σQ < a ^ η * (a ^ η)⁻¹ := mul_lt_mul_of_pos_left hσQlt haη0
    _ = 1 := mul_inv_cancel₀ haη0.ne'

/-- The spectral condition set `spectralSet` is open in `ℝ⁴`. -/
theorem isOpen_spectralSet : IsOpen spectralSet := by
  rw [isOpen_iff_mem_nhds]
  rintro q ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hbase_pos : 0 < q.1 ^ ((1 : ℝ) / 2) * q.2.1 :=
    mul_pos (Real.rpow_pos_of_pos h1 _) (by linarith)
  have hc2 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.1) := continuous_fst.comp continuous_snd
  have hc3 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hc4 : Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hbase_cont : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.1 ^ ((1 : ℝ) / 2) * p.2.1) q :=
    (continuous_fst.continuousAt.rpow continuousAt_const (Or.inl h1.ne')).mul hc2.continuousAt
  have hexp_cont : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ spectralExponent p.2.1 p.2.2.1) q :=
    ((hc3.continuousAt.inv₀ h4.ne').log (inv_ne_zero h4.ne')).div
      (hc2.continuousAt.log (by linarith)) (Real.log_pos h3).ne'
  have hF_cont : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ ↦
      (p.1 ^ ((1 : ℝ) / 2) * p.2.1) ^ (spectralExponent p.2.1 p.2.2.1) * p.2.2.2) q :=
    (hbase_cont.rpow hexp_cont (Or.inl hbase_pos.ne')).mul hc4.continuousAt
  filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds ⟨h1, h2⟩,
    (isOpen_Ioi.preimage hc2).mem_nhds h3, (isOpen_Ioo.preimage hc3).mem_nhds ⟨h4, h5⟩,
    (isOpen_Ioi.preimage hc4).mem_nhds h6, hF_cont.preimage_mem_nhds (isOpen_Ioo.mem_nhds ⟨h7, h8⟩)]
    with p hp12 hp3 hp45 hp6 hp78
  exact ⟨hp12.1, hp12.2, hp3, hp45.1, hp45.2, hp6, hp78.1, hp78.2⟩

/-- The spectral condition set `spectralSet` is nonempty. -/
theorem nonempty_spectralSet : spectralSet.Nonempty := by
  have hsqrt : (1 / 4 : ℝ) ^ ((1 : ℝ) / 2) = 1 / 2 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  have hZ : ((1 / 4 : ℝ), (3 / 2 : ℝ)) ∈ spectralAuxSet := by
    refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩ <;> rw [hsqrt] <;> norm_num
  obtain ⟨σStar, hσStar, hIoo⟩ :=
    exists_interval_spectral (lamQ := 1 / 2) hZ ⟨by norm_num, by norm_num⟩
  exact ⟨(1 / 4, 3 / 2, 1 / 2, (1 + σStar) / 2),
    hIoo ((1 + σStar) / 2) ⟨by linarith, by linarith⟩⟩

/-- Rotation by angle `2πφ` in the `(y, z)`-plane fixing the `x`-coordinate. -/
noncomputable def rotX (φ : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  linearMap3 1 0 0
    0 (Real.cos (2 * Real.pi * φ)) (-Real.sin (2 * Real.pi * φ))
    0 (Real.sin (2 * Real.pi * φ)) (Real.cos (2 * Real.pi * φ))

@[simp] lemma rotX_apply (φ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    rotX φ v =
      vec3 (v 0)
        (Real.cos (2 * Real.pi * φ) * v 1 - Real.sin (2 * Real.pi * φ) * v 2)
        (Real.sin (2 * Real.pi * φ) * v 1 + Real.cos (2 * Real.pi * φ) * v 2) := by
  apply vec3_ext <;> simp [rotX, linearMap3_apply]; ring

@[simp] lemma rotX_zero : rotX 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) :=
  ContinuousLinearMap.ext fun v ↦ by apply vec3_ext <;> simp [rotX_apply]

lemma rotX_comp_rotX (φ ψ : ℝ) : (rotX φ).comp (rotX ψ) = rotX (φ + ψ) :=
  ContinuousLinearMap.ext fun v ↦ by
    have hmul : 2 * Real.pi * (φ + ψ) = 2 * Real.pi * φ + 2 * Real.pi * ψ := by ring
    apply vec3_ext <;> simp [rotX_apply, hmul, Real.cos_add, Real.sin_add] <;> ring

lemma rotX_iterate (φ : ℝ) (n : ℕ) (v : EuclideanSpace ℝ (Fin 3)) :
    (rotX φ)^[n] v = rotX (n * φ) v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simpa [ContinuousLinearMap.comp_apply, Nat.cast_succ, add_mul, add_comm] using
      congrArg (fun L ↦ L v) (rotX_comp_rotX φ (n * φ))

lemma rotX_pow (φ : ℝ) (n : ℕ) : (⇑(rotX φ))^[n] = ⇑(rotX (n * φ)) :=
  funext (rotX_iterate φ n)

/-- `rotX φ` preserves the Euclidean norm on `ℝ³`. -/
lemma norm_rotX (φ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ‖rotX φ v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), rotX_apply, norm_vec3_sq, norm_sq_eq_coords]
  nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * φ)]

/-- `rotX φ` is an isometry of `EuclideanSpace ℝ (Fin 3)`. -/
lemma isometry_rotX (φ : ℝ) : Isometry (rotX φ) :=
  AddMonoidHomClass.isometry_of_norm (rotX φ) (norm_rotX φ)

/-- Rotation by angle `2πφ` in the `(x, z)`-plane fixing the `y`-coordinate. -/
noncomputable def rotY (φ : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  linearMap3 (Real.cos (2 * Real.pi * φ)) 0 (-Real.sin (2 * Real.pi * φ))
    0 1 0
    (Real.sin (2 * Real.pi * φ)) 0 (Real.cos (2 * Real.pi * φ))

@[simp] lemma rotY_apply (φ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    rotY φ v =
      vec3 (Real.cos (2 * Real.pi * φ) * v 0 - Real.sin (2 * Real.pi * φ) * v 2)
        (v 1)
        (Real.sin (2 * Real.pi * φ) * v 0 + Real.cos (2 * Real.pi * φ) * v 2) := by
  apply vec3_ext <;> simp [rotY, linearMap3_apply]; ring

@[simp] lemma rotY_zero : rotY 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) :=
  ContinuousLinearMap.ext fun v ↦ by apply vec3_ext <;> simp [rotY_apply]

lemma rotY_comp_rotY (φ ψ : ℝ) : (rotY φ).comp (rotY ψ) = rotY (φ + ψ) :=
  ContinuousLinearMap.ext fun v ↦ by
    have hmul : 2 * Real.pi * (φ + ψ) = 2 * Real.pi * φ + 2 * Real.pi * ψ := by ring
    apply vec3_ext <;> simp [rotY_apply, hmul, Real.cos_add, Real.sin_add] <;> ring

lemma rotY_iterate (φ : ℝ) (n : ℕ) (v : EuclideanSpace ℝ (Fin 3)) :
    (rotY φ)^[n] v = rotY (n * φ) v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simpa [ContinuousLinearMap.comp_apply, Nat.cast_succ, add_mul, add_comm] using
      congrArg (fun L ↦ L v) (rotY_comp_rotY φ (n * φ))

lemma rotY_pow (φ : ℝ) (n : ℕ) : (⇑(rotY φ))^[n] = ⇑(rotY (n * φ)) :=
  funext (rotY_iterate φ n)

/-- `rotY φ` preserves the Euclidean norm on `ℝ³`. -/
lemma norm_rotY (φ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ‖rotY φ v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), rotY_apply, norm_vec3_sq, norm_sq_eq_coords]
  nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * φ)]

/-- `rotY φ` is an isometry of `EuclideanSpace ℝ (Fin 3)`. -/
lemma isometry_rotY (φ : ℝ) : Isometry (rotY φ) :=
  AddMonoidHomClass.isometry_of_norm (rotY φ) (norm_rotY φ)

/-- Local linear model at the index-2 saddle-focus `P`. -/
noncomputable def localLinearP (lamP σP φP : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  linearMap3 lamP 0 0
    0 (σP * Real.cos (2 * Real.pi * φP)) (-σP * Real.sin (2 * Real.pi * φP))
    0 (σP * Real.sin (2 * Real.pi * φP)) (σP * Real.cos (2 * Real.pi * φP))

@[simp] lemma localLinearP_apply (lamP σP φP : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    localLinearP lamP σP φP v =
      vec3 (lamP * v 0)
        (σP * (Real.cos (2 * Real.pi * φP) * v 1 - Real.sin (2 * Real.pi * φP) * v 2))
        (σP * (Real.sin (2 * Real.pi * φP) * v 1 + Real.cos (2 * Real.pi * φP) * v 2)) := by
  apply vec3_ext <;> simp [localLinearP, linearMap3_apply] <;> ring

/-- Composing `rotX α` with `localLinearP` shifts the rotation argument by `α`. -/
lemma rotX_localLinearP (α lamP σP φP : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    rotX α (localLinearP lamP σP φP v) = localLinearP lamP σP (φP + α) v := by
  have hmul : 2 * Real.pi * (φP + α) = 2 * Real.pi * φP + 2 * Real.pi * α := by ring
  apply vec3_ext <;> simp [rotX_apply, localLinearP_apply, hmul, Real.cos_add, Real.sin_add] <;>
    ring

/-- Explicit formula for the `m`-th iterate of `localLinearP`. -/
theorem localLinearP_iterate (lamP σP φP : ℝ) (m : ℕ) (v : EuclideanSpace ℝ (Fin 3)) :
    (localLinearP lamP σP φP)^[m] v = localLinearP (lamP ^ m) (σP ^ m) (m * φP) v := by
  induction m with
  | zero => apply vec3_ext <;> simp [localLinearP_apply]
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    have hmul :
        2 * Real.pi * (↑(m + 1) * φP) = 2 * Real.pi * φP + 2 * Real.pi * (↑m * φP) := by
      push_cast; ring
    simp only [localLinearP_apply, pow_succ', hmul, Real.cos_add, Real.sin_add]
    apply vec3_ext <;> simp <;> ring

/-- Local linear model at the index-1 saddle-focus `Q`. -/
noncomputable def localLinearQ (lamQ σQ φQ : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  linearMap3 (lamQ * Real.cos (2 * Real.pi * φQ)) 0 (-lamQ * Real.sin (2 * Real.pi * φQ))
    0 σQ 0
    (lamQ * Real.sin (2 * Real.pi * φQ)) 0 (lamQ * Real.cos (2 * Real.pi * φQ))

@[simp] lemma localLinearQ_apply (lamQ σQ φQ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    localLinearQ lamQ σQ φQ v =
      vec3 (lamQ * (Real.cos (2 * Real.pi * φQ) * v 0 - Real.sin (2 * Real.pi * φQ) * v 2))
        (σQ * v 1)
        (lamQ * (Real.sin (2 * Real.pi * φQ) * v 0 + Real.cos (2 * Real.pi * φQ) * v 2)) := by
  apply vec3_ext <;> simp [localLinearQ, linearMap3_apply] <;> ring

/-- Composing `rotY β` with `localLinearQ` shifts the rotation argument by `β`. -/
lemma rotY_localLinearQ (β lamQ σQ φQ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    rotY β (localLinearQ lamQ σQ φQ v) = localLinearQ lamQ σQ (φQ + β) v := by
  have hmul : 2 * Real.pi * (φQ + β) = 2 * Real.pi * φQ + 2 * Real.pi * β := by ring
  apply vec3_ext <;> simp [rotY_apply, localLinearQ_apply, hmul, Real.cos_add, Real.sin_add] <;>
    ring

/-- Explicit formula for the `n`-th iterate of `localLinearQ`. -/
theorem localLinearQ_iterate (lamQ σQ φQ : ℝ) (n : ℕ) (v : EuclideanSpace ℝ (Fin 3)) :
    (localLinearQ lamQ σQ φQ)^[n] v = localLinearQ (lamQ ^ n) (σQ ^ n) (n * φQ) v := by
  induction n with
  | zero => apply vec3_ext <;> simp [localLinearQ_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have hmul :
        2 * Real.pi * (↑(n + 1) * φQ) = 2 * Real.pi * φQ + 2 * Real.pi * (↑n * φQ) := by
      push_cast; ring
    simp only [localLinearQ_apply, pow_succ', hmul, Real.cos_add, Real.sin_add]
    apply vec3_ext <;> simp <;> ring

/-! ### Transitions (B) & (C), Limit Coefficients, and `NonTransverseCycle` -/

/-- Local coordinates `(0, 1, 0)` of the quasi-transverse heteroclinic point `X ∈ U_Q`. -/
def ptX : EuclideanSpace ℝ (Fin 3) := vec3 0 1 0
/-- Local coordinates `(1, 0, 0)` of the image point `X̃ = f^{N₁}(X) ∈ U_P`. -/
def ptXTilde : EuclideanSpace ℝ (Fin 3) := vec3 1 0 0
/-- Local coordinates `(0, 1, 1)` of the heterodimensional tangency point `Y ∈ U_P`. -/
def ptY : EuclideanSpace ℝ (Fin 3) := vec3 0 1 1
/-- Local coordinates `(1, 0, 1)` of the image point `Ỹ = f^{N₂}(Y) ∈ U_Q`. -/
def ptYTilde : EuclideanSpace ℝ (Fin 3) := vec3 1 0 1

/-- Standard linearizing chart cube `(-10, 10)³ ⊆ ℝ³`. -/
def chartCube : Set (EuclideanSpace ℝ (Fin 3)) := {p | ∀ i : Fin 3, p i ∈ Ioo (-10 : ℝ) 10}

@[simp] lemma ptX_zero : ptX 0 = 0 := rfl
@[simp] lemma ptX_one : ptX 1 = 1 := rfl
@[simp] lemma ptX_two : ptX 2 = 0 := rfl
@[simp] lemma ptXTilde_zero : ptXTilde 0 = 1 := rfl
@[simp] lemma ptXTilde_one : ptXTilde 1 = 0 := rfl
@[simp] lemma ptXTilde_two : ptXTilde 2 = 0 := rfl
@[simp] lemma ptY_zero : ptY 0 = 0 := rfl
@[simp] lemma ptY_one : ptY 1 = 1 := rfl
@[simp] lemma ptY_two : ptY 2 = 1 := rfl
@[simp] lemma ptYTilde_zero : ptYTilde 0 = 1 := rfl
@[simp] lemma ptYTilde_one : ptYTilde 1 = 0 := rfl
@[simp] lemma ptYTilde_two : ptYTilde 2 = 1 := rfl

@[simp] lemma mem_chartCube {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ chartCube ↔ ∀ i : Fin 3, p i ∈ Ioo (-10 : ℝ) 10 := Iff.rfl

lemma isOpen_chartCube : IsOpen chartCube := by
  have heq : chartCube =
      ⋂ i : Fin 3, (fun p : EuclideanSpace ℝ (Fin 3) ↦ p i) ⁻¹' Ioo (-10) 10 := by
    ext p; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous

private lemma vec3_mem_chartCube {x y z : ℝ}
    (hx : x ∈ Ioo (-10 : ℝ) 10) (hy : y ∈ Ioo (-10 : ℝ) 10) (hz : z ∈ Ioo (-10 : ℝ) 10) :
    vec3 x y z ∈ chartCube := fun i ↦ by
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

lemma zero_mem_chartCube : (0 : EuclideanSpace ℝ (Fin 3)) ∈ chartCube :=
  fun _ ↦ ⟨by norm_num, by norm_num⟩

lemma ptX_mem_chartCube : ptX ∈ chartCube :=
  vec3_mem_chartCube (by norm_num) (by norm_num) (by norm_num)
lemma ptXTilde_mem_chartCube : ptXTilde ∈ chartCube :=
  vec3_mem_chartCube (by norm_num) (by norm_num) (by norm_num)
lemma ptY_mem_chartCube : ptY ∈ chartCube :=
  vec3_mem_chartCube (by norm_num) (by norm_num) (by norm_num)
lemma ptYTilde_mem_chartCube : ptYTilde ∈ chartCube :=
  vec3_mem_chartCube (by norm_num) (by norm_num) (by norm_num)

/-- Linear jet coefficients of the transition map `f^{N₁} : U_X → U_{X̃}` from `Q` to `P`. -/
@[ext]
structure TransitionCoeffsQP where
  /-- Linear `x`-coefficient `α₁` in the first coordinate of the `Q → P` transition. -/
  α₁ : ℝ
  /-- Linear `y`-coefficient `α₂` in the first coordinate of the `Q → P` transition. -/
  α₂ : ℝ
  /-- Linear `z`-coefficient `α₃` in the first coordinate of the `Q → P` transition. -/
  α₃ : ℝ
  /-- Linear `y`-coefficient `β₂` in the second coordinate of the `Q → P` transition. -/
  β₂ : ℝ
  /-- Linear `z`-coefficient `γ₃` in the third coordinate of the `Q → P` transition. -/
  γ₃ : ℝ
  /-- Non-degeneracy condition `α₁ β₂ γ₃ ≠ 0` of the local diffeomorphism `f^{N₁}`. -/
  hNonDeg : α₁ * β₂ * γ₃ ≠ 0

lemma TransitionCoeffsQP.α₁_ne_zero (q : TransitionCoeffsQP) : q.α₁ ≠ 0 :=
  fun h ↦ q.hNonDeg (by simp [h])
lemma TransitionCoeffsQP.β₂_ne_zero (q : TransitionCoeffsQP) : q.β₂ ≠ 0 :=
  fun h ↦ q.hNonDeg (by simp [h])
lemma TransitionCoeffsQP.γ₃_ne_zero (q : TransitionCoeffsQP) : q.γ₃ ≠ 0 :=
  fun h ↦ q.hNonDeg (by simp [h])

/-- Linear and quadratic jet coefficients of the transition map `f^{N₂} : U_Y → U_{Ỹ}`
from `P` to `Q`. -/
@[ext]
structure TransitionCoeffsPQ where
  /-- Linear `x`-coefficient `a₁` in the first coordinate of the `P → Q` transition. -/
  a₁ : ℝ
  /-- Linear `y`-coefficient `a₂` in the first coordinate of the `P → Q` transition. -/
  a₂ : ℝ
  /-- Linear `z`-coefficient `a₃` in the first coordinate of the `P → Q` transition. -/
  a₃ : ℝ
  /-- Linear `x`-coefficient `b₁` in the second coordinate of the `P → Q` transition. -/
  b₁ : ℝ
  /-- Quadratic `y²`-coefficient `b₂` in the second coordinate of the `P → Q` transition. -/
  b₂ : ℝ
  /-- Quadratic `z²`-coefficient `b₃` in the second coordinate of the `P → Q` transition. -/
  b₃ : ℝ
  /-- Quadratic `yz`-coefficient `b₄` in the second coordinate of the `P → Q` transition. -/
  b₄ : ℝ
  /-- Linear `x`-coefficient `c₁` in the third coordinate of the `P → Q` transition. -/
  c₁ : ℝ
  /-- Linear `y`-coefficient `c₂` in the third coordinate of the `P → Q` transition. -/
  c₂ : ℝ
  /-- Linear `z`-coefficient `c₃` in the third coordinate of the `P → Q` transition. -/
  c₃ : ℝ
  /-- Symmetry assumption `c₂ = c₃` for the `P → Q` transition. -/
  hc : c₂ = c₃
  /-- Non-degeneracy condition `b₁ c₂ (a₃ - a₂) ≠ 0` of the local diffeomorphism `f^{N₂}`. -/
  hNonDeg : b₁ * c₂ * (a₃ - a₂) ≠ 0

lemma TransitionCoeffsPQ.b₁_ne_zero (p : TransitionCoeffsPQ) : p.b₁ ≠ 0 :=
  fun h ↦ p.hNonDeg (by simp [h])
lemma TransitionCoeffsPQ.c₂_ne_zero (p : TransitionCoeffsPQ) : p.c₂ ≠ 0 :=
  fun h ↦ p.hNonDeg (by simp [h])
lemma TransitionCoeffsPQ.a₃_sub_a₂_ne_zero (p : TransitionCoeffsPQ) : p.a₃ - p.a₂ ≠ 0 :=
  fun h ↦ p.hNonDeg (by simp [h])

/-- Limit endomorphism coefficients `ς̄(ξ, f)` produced by the renormalization scheme. -/
noncomputable def limitCoeffs (ξ : ℝ) (q : TransitionCoeffsQP) (p : TransitionCoeffsPQ) :
    EndomorphismCoeffs where
  s1 := q.β₂ * (p.a₂ + p.a₃) / Real.sqrt 2
  s2 := q.β₂ ^ 2 * (p.b₂ + p.b₃ + p.b₄) / 2
  s3 := ξ ^ 2 * ((p.b₂ + p.b₃ - p.b₄) / (p.a₃ - p.a₂) ^ 2)
  s4 := ξ * Real.sqrt 2 * (q.β₂ * (p.b₃ - p.b₂) / (p.a₃ - p.a₂))
  s5 := q.β₂ * (p.c₂ + p.c₃) / Real.sqrt 2

@[simp] lemma limitCoeffs_s1 (ξ : ℝ) (q : TransitionCoeffsQP) (p : TransitionCoeffsPQ) :
    (limitCoeffs ξ q p).s1 = q.β₂ * (p.a₂ + p.a₃) / Real.sqrt 2 := rfl
@[simp] lemma limitCoeffs_s2 (ξ : ℝ) (q : TransitionCoeffsQP) (p : TransitionCoeffsPQ) :
    (limitCoeffs ξ q p).s2 = q.β₂ ^ 2 * (p.b₂ + p.b₃ + p.b₄) / 2 := rfl
@[simp] lemma limitCoeffs_s3 (ξ : ℝ) (q : TransitionCoeffsQP) (p : TransitionCoeffsPQ) :
    (limitCoeffs ξ q p).s3 = ξ ^ 2 * ((p.b₂ + p.b₃ - p.b₄) / (p.a₃ - p.a₂) ^ 2) := rfl
@[simp] lemma limitCoeffs_s4 (ξ : ℝ) (q : TransitionCoeffsQP) (p : TransitionCoeffsPQ) :
    (limitCoeffs ξ q p).s4 = ξ * Real.sqrt 2 * (q.β₂ * (p.b₃ - p.b₂) / (p.a₃ - p.a₂)) := rfl
@[simp] lemma limitCoeffs_s5 (ξ : ℝ) (q : TransitionCoeffsQP) (p : TransitionCoeffsPQ) :
    (limitCoeffs ξ q p).s5 = q.β₂ * (p.c₂ + p.c₃) / Real.sqrt 2 := rfl

/-- Scaling constant `τ = γ₃ (a₃ - a₂) / √2` governing the sojourn time asymptotics. -/
noncomputable def tauConst (q : TransitionCoeffsQP) (p : TransitionCoeffsPQ) : ℝ :=
  q.γ₃ * (p.a₃ - p.a₂) / Real.sqrt 2

lemma tauConst_def (q : TransitionCoeffsQP) (p : TransitionCoeffsPQ) :
    tauConst q p = q.γ₃ * (p.a₃ - p.a₂) / Real.sqrt 2 := rfl

/-- A scalar remainder on `ℝ³` vanishes to order at least two at the origin (`H(0) = 0` and
`DH(0) = 0`). -/
def IsOrderTwoAtZero (H : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  H 0 = 0 ∧ fderiv ℝ H 0 = 0

@[simp] lemma isOrderTwoAtZero_iff (H : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsOrderTwoAtZero H ↔ H 0 = 0 ∧ fderiv ℝ H 0 = 0 := Iff.rfl

/-- A scalar remainder on `ℝ³` vanishes to order two at `0` and has vanishing second directional
derivatives along the `(y, z)`-plane (`∂_{yy} H(0) = ∂_{zz} H(0) = ∂_{yz} H(0) = 0`). -/
def IsTangencyRemainderAtZero (H : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  IsOrderTwoAtZero H ∧
    ∀ u v : EuclideanSpace ℝ (Fin 3), u 0 = 0 → v 0 = 0 →
      iteratedFDeriv ℝ 2 H 0 ![u, v] = 0

@[simp] lemma isTangencyRemainderAtZero_iff (H : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsTangencyRemainderAtZero H ↔
      IsOrderTwoAtZero H ∧
        ∀ u v : EuclideanSpace ℝ (Fin 3), u 0 = 0 → v 0 = 0 →
          iteratedFDeriv ℝ 2 H 0 ![u, v] = 0 := Iff.rfl

/-- Local coordinate formula for the transition map `f^{N₁}` near `X = (0, 1, 0)`. -/
def transition1Map (q : TransitionCoeffsQP)
    (Htilde : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  let w := u - ptX
  vec3 (1 + q.α₁ * w 0 + q.α₂ * w 1 + q.α₃ * w 2 + Htilde 0 w)
    (q.β₂ * w 1 + Htilde 1 w) (q.γ₃ * w 2 + Htilde 2 w)

/-- Local coordinate formula for the transition map `f^{N₂}` near `Y = (0, 1, 1)`. -/
def transition2Map (p : TransitionCoeffsPQ)
    (Hmap : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  let w := u - ptY
  vec3 (1 + p.a₁ * w 0 + p.a₂ * w 1 + p.a₃ * w 2 + Hmap 0 w)
    (p.b₁ * w 0 + p.b₂ * w 1 ^ 2 + p.b₃ * w 2 ^ 2 + p.b₄ * w 1 * w 2 + Hmap 1 w)
    (1 + p.c₁ * w 0 + p.c₂ * w 1 + p.c₃ * w 2 + Hmap 2 w)

private lemma hasFDerivAt_coord_sub (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ (u - p) i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) p := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p
    ((hasFDerivAt_id (𝕜 := ℝ) p).sub_const p)
  rwa [ContinuousLinearMap.comp_id] at h

private lemma hasFDerivAt_remainder_sub {H : EuclideanSpace ℝ (Fin 3) → ℝ}
    (p : EuclideanSpace ℝ (Fin 3)) (hdiff : DifferentiableAt ℝ H 0) (hord : IsOrderTwoAtZero H) :
    HasFDerivAt (fun u ↦ H (u - p)) (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p := by
  have h0 : HasFDerivAt H (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (p - p) := by
    rw [sub_self]
    exact hord.2 ▸ hdiff.hasFDerivAt
  have hcomp := HasFDerivAt.comp (f := fun u ↦ u - p) p h0
    ((hasFDerivAt_id (𝕜 := ℝ) p).sub_const p)
  rwa [ContinuousLinearMap.zero_comp] at hcomp

private lemma hasFDerivAt_affine_rem (p : EuclideanSpace ℝ (Fin 3)) (c₀ c₁ c₂ c₃ : ℝ)
    {H : EuclideanSpace ℝ (Fin 3) → ℝ} (hd : DifferentiableAt ℝ H 0) (ho : IsOrderTwoAtZero H) :
    HasFDerivAt (fun u ↦ c₀ + c₁ * (u - p) 0 + c₂ * (u - p) 1 + c₃ * (u - p) 2 + H (u - p))
      (c₁ • EuclideanSpace.proj (𝕜 := ℝ) 0 + c₂ • EuclideanSpace.proj (𝕜 := ℝ) 1 +
        c₃ • EuclideanSpace.proj (𝕜 := ℝ) 2) p := by
  have h := ((((hasFDerivAt_const c₀ p).fun_add ((hasFDerivAt_coord_sub p 0).const_mul c₁)).fun_add
    ((hasFDerivAt_coord_sub p 1).const_mul c₂)).fun_add
    ((hasFDerivAt_coord_sub p 2).const_mul c₃)).fun_add (hasFDerivAt_remainder_sub p hd ho)
  exact h.congr_fderiv (by simp)

/-- Fréchet derivative of `transition1Map` at `ptX`. -/
theorem hasFDerivAt_transition1Map (q : TransitionCoeffsQP)
    (Htilde : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hdiff : ∀ i, DifferentiableAt ℝ (Htilde i) 0)
    (hord : ∀ i, IsOrderTwoAtZero (Htilde i)) :
    HasFDerivAt (transition1Map q Htilde)
      (linearMap3 q.α₁ q.α₂ q.α₃ 0 q.β₂ 0 0 0 q.γ₃) ptX := by
  have h0 := hasFDerivAt_affine_rem ptX 1 q.α₁ q.α₂ q.α₃ (hdiff 0) (hord 0)
  have h1 : HasFDerivAt (fun u ↦ q.β₂ * (u - ptX) 1 + Htilde 1 (u - ptX))
      (q.β₂ • EuclideanSpace.proj (𝕜 := ℝ) 1) ptX :=
    (((hasFDerivAt_coord_sub ptX 1).const_mul q.β₂).fun_add
      (hasFDerivAt_remainder_sub ptX (hdiff 1) (hord 1))).congr_fderiv (by simp)
  have h2 : HasFDerivAt (fun u ↦ q.γ₃ * (u - ptX) 2 + Htilde 2 (u - ptX))
      (q.γ₃ • EuclideanSpace.proj (𝕜 := ℝ) 2) ptX :=
    (((hasFDerivAt_coord_sub ptX 2).const_mul q.γ₃).fun_add
      (hasFDerivAt_remainder_sub ptX (hdiff 2) (hord 2))).congr_fderiv (by simp)
  exact (hasFDerivAt_vec3 h0 h1 h2).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by apply vec3_ext <;> simp [linearMap3_apply])

/-- Quasi-transversality of the `Q → P` transition at `X`: `Df^{N₁}(X)(0, 1, 0) = (α₂, β₂, 0)`
does not lie in `T_{X̃} W^s(P) = ℝ · (1, 0, 0)`, so the tangent subspaces meet trivially. -/
theorem transition1_quasiTransverse (q : TransitionCoeffsQP)
    (Htilde : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hdiff : ∀ i, DifferentiableAt ℝ (Htilde i) 0)
    (hord : ∀ i, IsOrderTwoAtZero (Htilde i)) :
    fderiv ℝ (transition1Map q Htilde) ptX (vec3 0 1 0) = vec3 q.α₂ q.β₂ 0 ∧
      vec3 q.α₂ q.β₂ 0 ∉ Submodule.span ℝ ({vec3 1 0 0} : Set (EuclideanSpace ℝ (Fin 3))) ∧
      Submodule.span ℝ ({fderiv ℝ (transition1Map q Htilde) ptX (vec3 0 1 0)} :
          Set (EuclideanSpace ℝ (Fin 3))) ⊓
        Submodule.span ℝ ({vec3 1 0 0} : Set (EuclideanSpace ℝ (Fin 3))) = ⊥ := by
  have hfd : fderiv ℝ (transition1Map q Htilde) ptX (vec3 0 1 0) = vec3 q.α₂ q.β₂ 0 := by
    rw [(hasFDerivAt_transition1Map q Htilde hdiff hord).fderiv]
    apply vec3_ext <;> simp [linearMap3_apply]
  have hnotmem :
      vec3 q.α₂ q.β₂ 0 ∉ Submodule.span ℝ ({vec3 1 0 0} : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨t, ht⟩
    have h1 := congrFun (congrArg WithLp.ofLp ht) 1
    simp at h1
    exact q.β₂_ne_zero h1.symm
  refine ⟨hfd, hnotmem, eq_bot_iff.mpr fun v hv ↦ ?_⟩
  obtain ⟨hv1, hv2⟩ := Submodule.mem_inf.mp hv
  rw [hfd, Submodule.mem_span_singleton] at hv1
  rw [Submodule.mem_span_singleton] at hv2
  rcases hv1 with ⟨s, rfl⟩
  rcases hv2 with ⟨t, ht⟩
  have h1 := congrFun (congrArg WithLp.ofLp ht) 1
  simp at h1
  have hs : s = 0 := h1.resolve_right q.β₂_ne_zero
  simp [hs]

/-- Fréchet derivative of `transition2Map` at `ptY`. -/
theorem hasFDerivAt_transition2Map (p : TransitionCoeffsPQ)
    (Hmap : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hdiff : ∀ i, DifferentiableAt ℝ (Hmap i) 0)
    (hord : ∀ i, IsOrderTwoAtZero (Hmap i)) :
    HasFDerivAt (transition2Map p Hmap)
      (linearMap3 p.a₁ p.a₂ p.a₃ p.b₁ 0 0 p.c₁ p.c₂ p.c₃) ptY := by
  have h0 := hasFDerivAt_affine_rem ptY 1 p.a₁ p.a₂ p.a₃ (hdiff 0) (hord 0)
  have h2 := hasFDerivAt_affine_rem ptY 1 p.c₁ p.c₂ p.c₃ (hdiff 2) (hord 2)
  have hsq1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ (u - ptY) 1 ^ 2)
      (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ptY :=
    ((hasFDerivAt_coord_sub ptY 1).pow 2).congr_fderiv (by simp)
  have hsq2 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ (u - ptY) 2 ^ 2)
      (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ptY :=
    ((hasFDerivAt_coord_sub ptY 2).pow 2).congr_fderiv (by simp)
  have hprod : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) ↦ p.b₄ * (u - ptY) 1 * (u - ptY) 2)
      (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ptY :=
    (((hasFDerivAt_coord_sub ptY 1).const_mul p.b₄).fun_mul
      (hasFDerivAt_coord_sub ptY 2)).congr_fderiv (by simp)
  have h1 : HasFDerivAt
      (fun u ↦ p.b₁ * (u - ptY) 0 + p.b₂ * (u - ptY) 1 ^ 2 + p.b₃ * (u - ptY) 2 ^ 2 +
        p.b₄ * (u - ptY) 1 * (u - ptY) 2 + Hmap 1 (u - ptY))
      (p.b₁ • EuclideanSpace.proj (𝕜 := ℝ) 0) ptY :=
    ((((((hasFDerivAt_coord_sub ptY 0).const_mul p.b₁).fun_add
      (hsq1.const_mul p.b₂)).fun_add (hsq2.const_mul p.b₃)).fun_add hprod).fun_add
      (hasFDerivAt_remainder_sub ptY (hdiff 1) (hord 1))).congr_fderiv (by simp)
  exact (hasFDerivAt_vec3 h0 h1 h2).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by apply vec3_ext <;> simp [linearMap3_apply])

/-- Heterodimensional tangency of the `P → Q` transition at `Y`: `Df^{N₂}(Y)` maps both basis
vectors `(0, 1, 0)` and `(0, 0, 1)` of `T_Y W^u(P)` into `T_{Ỹ} W^s(Q) = {v | v 1 = 0}`. -/
theorem transition2_heterodimensionalTangency (p : TransitionCoeffsPQ)
    (Hmap : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hdiff : ∀ i, DifferentiableAt ℝ (Hmap i) 0)
    (hord : ∀ i, IsOrderTwoAtZero (Hmap i)) :
    fderiv ℝ (transition2Map p Hmap) ptY (vec3 0 1 0) = vec3 p.a₂ 0 p.c₂ ∧
      fderiv ℝ (transition2Map p Hmap) ptY (vec3 0 0 1) = vec3 p.a₃ 0 p.c₃ ∧
      fderiv ℝ (transition2Map p Hmap) ptY (vec3 0 1 0) ∈
        {v : EuclideanSpace ℝ (Fin 3) | v 1 = 0} ∧
      fderiv ℝ (transition2Map p Hmap) ptY (vec3 0 0 1) ∈
        {v : EuclideanSpace ℝ (Fin 3) | v 1 = 0} := by
  have hv1 : fderiv ℝ (transition2Map p Hmap) ptY (vec3 0 1 0) = vec3 p.a₂ 0 p.c₂ := by
    rw [(hasFDerivAt_transition2Map p Hmap hdiff hord).fderiv]
    apply vec3_ext <;> simp [linearMap3_apply]
  have hv2 : fderiv ℝ (transition2Map p Hmap) ptY (vec3 0 0 1) = vec3 p.a₃ 0 p.c₃ := by
    rw [(hasFDerivAt_transition2Map p Hmap hdiff hord).fderiv]
    apply vec3_ext <;> simp [linearMap3_apply]
  exact ⟨hv1, hv2, by simp [hv1], by simp [hv2]⟩

/-- A `C^r` diffeomorphism `f` of a boundaryless 3-manifold `M` having a non-transverse
heterodimensional cycle associated to saddle-focus fixed points `P` and `Q` satisfying
Conditions (A)–(C). -/
structure NonTransverseCycle {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {r : ℕ} (f : M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M) where
  /-- Index-2 saddle-focus fixed point `P`. -/
  P : M
  /-- Index-1 saddle-focus fixed point `Q`. -/
  Q : M
  /-- The two saddle-focus fixed points are distinct. -/
  hPQ : P ≠ Q
  /-- Local `C^r`-linearizing chart `U_P` around `P`. -/
  chartP : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))
  /-- Local `C^r`-linearizing chart `U_Q` around `Q`. -/
  chartQ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))
  /-- `chartP` belongs to the maximal `C^r` atlas of `M`. -/
  chartP_mem : chartP ∈ IsManifold.maximalAtlas modelE3 (r : ℕ∞) M
  /-- `chartQ` belongs to the maximal `C^r` atlas of `M`. -/
  chartQ_mem : chartQ ∈ IsManifold.maximalAtlas modelE3 (r : ℕ∞) M
  /-- The linearizing neighborhoods `U_P` and `U_Q` are disjoint. -/
  disjoint_charts : Disjoint chartP.source chartQ.source
  /-- Image of `chartP` is the standard cube `(-10, 10)³`. -/
  chartP_target : chartP.target = chartCube
  /-- Image of `chartQ` is the standard cube `(-10, 10)³`. -/
  chartQ_target : chartQ.target = chartCube
  /-- `P` lies in the domain of `chartP`. -/
  P_mem : P ∈ chartP.source
  /-- `Q` lies in the domain of `chartQ`. -/
  Q_mem : Q ∈ chartQ.source
  /-- `chartP` sends `P` to the origin `0`. -/
  chartP_P : chartP P = 0
  /-- `chartQ` sends `Q` to the origin `0`. -/
  chartQ_Q : chartQ Q = 0
  /-- Real contracting multiplier `λ_P` of `Df(P)`. -/
  lamP : ℝ
  /-- Modulus `σ_P` of the complex expanding eigenvalues of `Df(P)`. -/
  σP : ℝ
  /-- Normalized argument `φ_P ∈ [0, 1]` of the complex eigenvalues of `Df(P)`. -/
  φP : ℝ
  /-- Modulus `λ_Q` of the complex contracting eigenvalues of `Df(Q)`. -/
  lamQ : ℝ
  /-- Real expanding multiplier `σ_Q` of `Df(Q)`. -/
  σQ : ℝ
  /-- Normalized argument `φ_Q ∈ [0, 1]` of the complex eigenvalues of `Df(Q)`. -/
  φQ : ℝ
  /-- `φ_P ∈ [0, 1]`. -/
  hφP : φP ∈ Icc 0 1
  /-- `φ_Q ∈ [0, 1]`. -/
  hφQ : φQ ∈ Icc 0 1
  /-- The rotation arguments `φ_P` and `φ_Q` are distinct. -/
  hφ_ne : φP ≠ φQ
  /-- Non-real expanding eigenvalues at `P` (`sin(2πφ_P) ≠ 0`). -/
  hNonRealP : Real.sin (2 * Real.pi * φP) ≠ 0
  /-- Non-real contracting eigenvalues at `Q` (`sin(2πφ_Q) ≠ 0`). -/
  hNonRealQ : Real.sin (2 * Real.pi * φQ) ≠ 0
  /-- Spectral condition `(λ_P, σ_P, λ_Q, σ_Q) ∈ spectralSet`. -/
  hSpectral : (lamP, σP, lamQ, σQ) ∈ spectralSet
  /-- `f` agrees with `localLinearP` in `chartP` whenever the image stays in `chartCube`. -/
  hfP : ∀ w ∈ chartCube, localLinearP lamP σP φP w ∈ chartCube →
    f (chartP.symm w) = chartP.symm (localLinearP lamP σP φP w)
  /-- `f` agrees with `localLinearQ` in `chartQ` whenever the image stays in `chartCube`. -/
  hfQ : ∀ w ∈ chartCube, localLinearQ lamQ σQ φQ w ∈ chartCube →
    f (chartQ.symm w) = chartQ.symm (localLinearQ lamQ σQ φQ w)
  /-- Transition time `N₁ > 0` from `X ∈ U_Q` to `X̃ ∈ U_P`. -/
  N₁ : ℕ
  /-- Positivity of `N₁`. -/
  hN₁ : 0 < N₁
  /-- Linear jet coefficients of the transition `f^{N₁}` from `Q` to `P`. -/
  qCoeffs : TransitionCoeffsQP
  /-- Open neighborhood `U_X - X` of `0` in `ℝ³` on which the transition formula holds. -/
  UX : Set (EuclideanSpace ℝ (Fin 3))
  /-- `UX` is open. -/
  hUX_open : IsOpen UX
  /-- `0 ∈ UX`. -/
  hUX_zero : (0 : EuclideanSpace ℝ (Fin 3)) ∈ UX
  /-- Translates `w + ptX` for `w ∈ UX` remain in `chartCube`. -/
  hUX_sub : ∀ w ∈ UX, w + ptX ∈ chartCube
  /-- Higher-order remainder components `H̃₁, H̃₂, H̃₃` of the `Q → P` transition. -/
  Htilde : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ
  /-- Each remainder `H̃ᵢ` is `C^r` on `UX`. -/
  hHtilde_smooth : ∀ i, ContDiffOn ℝ (r : ℕ∞) (Htilde i) UX
  /-- Each remainder `H̃ᵢ` vanishes to order at least two at `0`. -/
  hHtilde_ord : ∀ i, IsOrderTwoAtZero (Htilde i)
  /-- Transition formula for `f^{N₁}` near `X`. -/
  hTrans1 : ∀ w ∈ UX, f^[N₁] (chartQ.symm (w + ptX)) ∈ chartP.source ∧
    chartP (f^[N₁] (chartQ.symm (w + ptX))) =
      vec3 (1 + qCoeffs.α₁ * w 0 + qCoeffs.α₂ * w 1 + qCoeffs.α₃ * w 2 + Htilde 0 w)
        (qCoeffs.β₂ * w 1 + Htilde 1 w) (qCoeffs.γ₃ * w 2 + Htilde 2 w)
  /-- `X̃ = f^{N₁}(X)` is the first forward iterate of `X` entering `U_P`. -/
  hFirstHitP : ∀ j, 0 < j → j < N₁ → f^[j] (chartQ.symm ptX) ∉ chartP.source
  /-- Intermediate iterates of `X` inside `U_Q` stay outside `{|y| ≤ 1}`. -/
  hAvoidQ_X : ∀ j, 0 < j → j < N₁ → f^[j] (chartQ.symm ptX) ∈ chartQ.source →
    1 < |(chartQ (f^[j] (chartQ.symm ptX))) 1|
  /-- Transition time `N₂ > 0` from `Y ∈ U_P` to `Ỹ ∈ U_Q`. -/
  N₂ : ℕ
  /-- Positivity of `N₂`. -/
  hN₂ : 0 < N₂
  /-- Jet coefficients of the transition `f^{N₂}` from `P` to `Q`. -/
  pCoeffs : TransitionCoeffsPQ
  /-- Open neighborhood `U_Y - Y` of `0` in `ℝ³` on which the transition formula holds. -/
  UY : Set (EuclideanSpace ℝ (Fin 3))
  /-- `UY` is open. -/
  hUY_open : IsOpen UY
  /-- `0 ∈ UY`. -/
  hUY_zero : (0 : EuclideanSpace ℝ (Fin 3)) ∈ UY
  /-- Translates `w + ptY` for `w ∈ UY` remain in `chartCube`. -/
  hUY_sub : ∀ w ∈ UY, w + ptY ∈ chartCube
  /-- Higher-order remainder components `H₁, H₂, H₃` of the `P → Q` transition. -/
  Hmap : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ
  /-- Each remainder `Hᵢ` is `C^r` on `UY`. -/
  hHmap_smooth : ∀ i, ContDiffOn ℝ (r : ℕ∞) (Hmap i) UY
  /-- Remainder `H₁` vanishes to order at least two at `0`. -/
  hHmap_ord0 : IsOrderTwoAtZero (Hmap 0)
  /-- Remainder `H₂` satisfies the tangency vanishing conditions at `0`. -/
  hHmap_ord1 : IsTangencyRemainderAtZero (Hmap 1)
  /-- Remainder `H₃` vanishes to order at least two at `0`. -/
  hHmap_ord2 : IsOrderTwoAtZero (Hmap 2)
  /-- Transition formula for `f^{N₂}` near `Y`. -/
  hTrans2 : ∀ w ∈ UY, f^[N₂] (chartP.symm (w + ptY)) ∈ chartQ.source ∧
    chartQ (f^[N₂] (chartP.symm (w + ptY))) =
      vec3 (1 + pCoeffs.a₁ * w 0 + pCoeffs.a₂ * w 1 + pCoeffs.a₃ * w 2 + Hmap 0 w)
        (pCoeffs.b₁ * w 0 + pCoeffs.b₂ * w 1 ^ 2 + pCoeffs.b₃ * w 2 ^ 2 +
          pCoeffs.b₄ * w 1 * w 2 + Hmap 1 w)
        (1 + pCoeffs.c₁ * w 0 + pCoeffs.c₂ * w 1 + pCoeffs.c₃ * w 2 + Hmap 2 w)
  /-- `Ỹ = f^{N₂}(Y)` is the first forward iterate of `Y` entering `U_Q`. -/
  hFirstHitQ : ∀ j, 0 < j → j < N₂ → f^[j] (chartP.symm ptY) ∉ chartQ.source
  /-- Intermediate iterates of `Y` inside `U_P` stay outside `{√(y² + z²) ≤ √2}`. -/
  hAvoidP_Y : ∀ j, 0 < j → j < N₂ → f^[j] (chartP.symm ptY) ∈ chartP.source →
    Real.sqrt 2 <
      Real.sqrt (((chartP (f^[j] (chartP.symm ptY))) 1) ^ 2 +
        ((chartP (f^[j] (chartP.symm ptY))) 2) ^ 2)
  /-- Sign compatibility condition `γ₃ (a₃ - a₂) > 0`. -/
  hSign : 0 < qCoeffs.γ₃ * (pCoeffs.a₃ - pCoeffs.a₂)

namespace NonTransverseCycle

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {r : ℕ} {f : M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M}

/-- Quasi-transverse heteroclinic point `X ∈ U_Q` on `M`. -/
def pointX (c : NonTransverseCycle f) : M := c.chartQ.symm ptX
/-- First hit `X̃ = f^{N₁}(X) ∈ U_P` on `M`. -/
def pointXTilde (c : NonTransverseCycle f) : M := c.chartP.symm ptXTilde
/-- Heterodimensional tangency point `Y ∈ U_P` on `M`. -/
def pointY (c : NonTransverseCycle f) : M := c.chartP.symm ptY
/-- First hit `Ỹ = f^{N₂}(Y) ∈ U_Q` on `M`. -/
def pointYTilde (c : NonTransverseCycle f) : M := c.chartQ.symm ptYTilde

lemma pointX_mem (c : NonTransverseCycle f) : c.pointX ∈ c.chartQ.source :=
  c.chartQ.map_target (c.chartQ_target.symm ▸ ptX_mem_chartCube)
lemma pointXTilde_mem (c : NonTransverseCycle f) : c.pointXTilde ∈ c.chartP.source :=
  c.chartP.map_target (c.chartP_target.symm ▸ ptXTilde_mem_chartCube)
lemma pointY_mem (c : NonTransverseCycle f) : c.pointY ∈ c.chartP.source :=
  c.chartP.map_target (c.chartP_target.symm ▸ ptY_mem_chartCube)
lemma pointYTilde_mem (c : NonTransverseCycle f) : c.pointYTilde ∈ c.chartQ.source :=
  c.chartQ.map_target (c.chartQ_target.symm ▸ ptYTilde_mem_chartCube)

@[simp] lemma chartQ_pointX (c : NonTransverseCycle f) : c.chartQ c.pointX = ptX :=
  c.chartQ.right_inv (c.chartQ_target.symm ▸ ptX_mem_chartCube)
@[simp] lemma chartP_pointXTilde (c : NonTransverseCycle f) : c.chartP c.pointXTilde = ptXTilde :=
  c.chartP.right_inv (c.chartP_target.symm ▸ ptXTilde_mem_chartCube)
@[simp] lemma chartP_pointY (c : NonTransverseCycle f) : c.chartP c.pointY = ptY :=
  c.chartP.right_inv (c.chartP_target.symm ▸ ptY_mem_chartCube)
@[simp] lemma chartQ_pointYTilde (c : NonTransverseCycle f) : c.chartQ c.pointYTilde = ptYTilde :=
  c.chartQ.right_inv (c.chartQ_target.symm ▸ ptYTilde_mem_chartCube)

lemma lamP_pos (c : NonTransverseCycle f) : 0 < c.lamP := c.hSpectral.1
lemma lamP_lt_one (c : NonTransverseCycle f) : c.lamP < 1 := c.hSpectral.2.1
lemma σP_gt_one (c : NonTransverseCycle f) : 1 < c.σP := c.hSpectral.2.2.1
lemma lamQ_pos (c : NonTransverseCycle f) : 0 < c.lamQ := c.hSpectral.2.2.2.1
lemma lamQ_lt_one (c : NonTransverseCycle f) : c.lamQ < 1 := c.hSpectral.2.2.2.2.1
lemma σQ_gt_one (c : NonTransverseCycle f) : 1 < c.σQ := c.hSpectral.2.2.2.2.2.1
lemma tauConst_pos (c : NonTransverseCycle f) : 0 < tauConst c.qCoeffs c.pCoeffs :=
  div_pos c.hSign (Real.sqrt_pos.mpr (by norm_num))

/-- `P` is a fixed point of `f`. -/
lemma f_P (c : NonTransverseCycle f) : f c.P = c.P := by
  have hP0 : c.chartP.symm 0 = c.P := by rw [← c.chartP_P, c.chartP.left_inv c.P_mem]
  have h0 : localLinearP c.lamP c.σP c.φP 0 = 0 := map_zero _
  simpa [h0, hP0] using c.hfP 0 zero_mem_chartCube (h0.symm ▸ zero_mem_chartCube)

/-- `Q` is a fixed point of `f`. -/
lemma f_Q (c : NonTransverseCycle f) : f c.Q = c.Q := by
  have hQ0 : c.chartQ.symm 0 = c.Q := by rw [← c.chartQ_Q, c.chartQ.left_inv c.Q_mem]
  have h0 : localLinearQ c.lamQ c.σQ c.φQ 0 = 0 := map_zero _
  simpa [h0, hQ0] using c.hfQ 0 zero_mem_chartCube (h0.symm ▸ zero_mem_chartCube)

/-- The `N₁`-th iterate of `X` equals `X̃`. -/
lemma f_iter_N1_X (c : NonTransverseCycle f) : f^[c.N₁] c.pointX = c.pointXTilde := by
  have h := c.hTrans1 0 c.hUX_zero
  have hmem : f^[c.N₁] c.pointX ∈ c.chartP.source := by simpa [pointX] using h.1
  have hval : c.chartP (f^[c.N₁] c.pointX) = ptXTilde := by
    simpa [pointX, ptXTilde, (c.hHtilde_ord 0).1, (c.hHtilde_ord 1).1, (c.hHtilde_ord 2).1] using
      h.2
  rw [pointXTilde, ← hval, c.chartP.left_inv hmem]

/-- The `N₂`-th iterate of `Y` equals `Ỹ`. -/
lemma f_iter_N2_Y (c : NonTransverseCycle f) : f^[c.N₂] c.pointY = c.pointYTilde := by
  have h := c.hTrans2 0 c.hUY_zero
  have hmem : f^[c.N₂] c.pointY ∈ c.chartQ.source := by simpa [pointY] using h.1
  have hval : c.chartQ (f^[c.N₂] c.pointY) = ptYTilde := by
    simpa [pointY, ptYTilde, c.hHmap_ord0.1, c.hHmap_ord1.1.1, c.hHmap_ord2.1] using h.2
  rw [pointYTilde, ← hval, c.chartQ.left_inv hmem]

/-- The preimage `f⁻¹(X̃)` does not belong to the linearizing chart `U_P`. -/
lemma f_inv_XTilde_notMem_U_P (c : NonTransverseCycle f) :
    f.symm c.pointXTilde ∉ c.chartP.source := by
  have hstep : f.symm c.pointXTilde = f^[c.N₁ - 1] c.pointX := by
    have hN : c.N₁ = (c.N₁ - 1) + 1 := (Nat.sub_add_cancel c.hN₁).symm
    conv_lhs => rw [← c.f_iter_N1_X, hN, Function.iterate_succ_apply']
    exact f.symm_apply_apply _
  rw [hstep]
  rcases Nat.eq_or_lt_of_le c.hN₁ with h1 | hgt
  · rw [← h1]; exact Set.disjoint_right.mp c.disjoint_charts c.pointX_mem
  · exact c.hFirstHitP (c.N₁ - 1) (Nat.sub_pos_of_lt hgt) (Nat.sub_lt c.hN₁ Nat.zero_lt_one)

/-- The preimage `f⁻¹(Ỹ)` does not belong to the linearizing chart `U_Q`. -/
lemma f_inv_YTilde_notMem_U_Q (c : NonTransverseCycle f) :
    f.symm c.pointYTilde ∉ c.chartQ.source := by
  have hstep : f.symm c.pointYTilde = f^[c.N₂ - 1] c.pointY := by
    have hN : c.N₂ = (c.N₂ - 1) + 1 := (Nat.sub_add_cancel c.hN₂).symm
    conv_lhs => rw [← c.f_iter_N2_Y, hN, Function.iterate_succ_apply']
    exact f.symm_apply_apply _
  rw [hstep]
  rcases Nat.eq_or_lt_of_le c.hN₂ with h1 | hgt
  · rw [← h1]; exact Set.disjoint_left.mp c.disjoint_charts c.pointY_mem
  · exact c.hFirstHitQ (c.N₂ - 1) (Nat.sub_pos_of_lt hgt) (Nat.sub_lt c.hN₂ Nat.zero_lt_one)

/-- Forward iterates of `X̃` stay in the local stable manifold of `P` inside `U_P`. -/
lemma f_iter_pointXTilde (c : NonTransverseCycle f) (k : ℕ) :
    f^[k] c.pointXTilde = c.chartP.symm (vec3 (c.lamP ^ k) 0 0) ∧
      f^[k] c.pointXTilde ∈ c.chartP.source := by
  have hcube : ∀ n : ℕ, vec3 (c.lamP ^ n) 0 0 ∈ chartCube := fun n ↦ by
    have hpos : 0 < c.lamP ^ n := pow_pos c.lamP_pos n
    have hle : c.lamP ^ n ≤ 1 := pow_le_one₀ c.lamP_pos.le c.lamP_lt_one.le
    exact vec3_mem_chartCube ⟨by linarith, by linarith⟩ (by norm_num) (by norm_num)
  induction k with
  | zero => exact ⟨rfl, c.pointXTilde_mem⟩
  | succ k ih =>
    have hlin : localLinearP c.lamP c.σP c.φP (vec3 (c.lamP ^ k) 0 0) =
        vec3 (c.lamP ^ (k + 1)) 0 0 := by
      apply vec3_ext <;> simp [localLinearP_apply, pow_succ']
    have hnext : f^[k + 1] c.pointXTilde = c.chartP.symm (vec3 (c.lamP ^ (k + 1)) 0 0) := by
      rw [Function.iterate_succ_apply', ih.1, c.hfP _ (hcube k) (hlin.symm ▸ hcube (k + 1)), hlin]
    exact ⟨hnext, hnext ▸ c.chartP.map_target (c.chartP_target.symm ▸ hcube (k + 1))⟩

/-- Forward iterates of `Ỹ` stay in the local stable manifold of `Q` inside `U_Q`. -/
lemma f_iter_pointYTilde (c : NonTransverseCycle f) (k : ℕ) :
    f^[k] c.pointYTilde =
        c.chartQ.symm ((localLinearQ c.lamQ c.σQ c.φQ)^[k] ptYTilde) ∧
      f^[k] c.pointYTilde ∈ c.chartQ.source := by
  have hcube : ∀ n : ℕ, (localLinearQ c.lamQ c.σQ c.φQ)^[n] ptYTilde ∈ chartCube := fun n ↦ by
    rw [localLinearQ_iterate]
    set θ := 2 * Real.pi * (↑n * c.φQ)
    set w := localLinearQ (c.lamQ ^ n) (c.σQ ^ n) (↑n * c.φQ) ptYTilde
    have hle : c.lamQ ^ n ≤ 1 := pow_le_one₀ c.lamQ_pos.le c.lamQ_lt_one.le
    have hpos : 0 ≤ c.lamQ ^ n := (pow_pos c.lamQ_pos n).le
    have hsq : w 0 ^ 2 + w 2 ^ 2 = 2 * (c.lamQ ^ n) ^ 2 := by
      have hw0 : w 0 = c.lamQ ^ n * (Real.cos θ - Real.sin θ) := by
        simp [w, θ, localLinearQ_apply]
      have hw2 : w 2 = c.lamQ ^ n * (Real.sin θ + Real.cos θ) := by
        simp [w, θ, localLinearQ_apply]
      rw [hw0, hw2]; nlinarith [Real.sin_sq_add_cos_sq θ]
    have hsq_le : w 0 ^ 2 + w 2 ^ 2 ≤ 2 := by nlinarith
    have hw1 : w 1 = 0 := by simp [w, localLinearQ_apply]
    rw [← vec3_eta w]
    exact vec3_mem_chartCube
      ⟨by nlinarith [sq_nonneg (w 2)], by nlinarith [sq_nonneg (w 2)]⟩
      (by rw [hw1]; norm_num)
      ⟨by nlinarith [sq_nonneg (w 0)], by nlinarith [sq_nonneg (w 0)]⟩
  induction k with
  | zero => exact ⟨rfl, c.pointYTilde_mem⟩
  | succ k ih =>
    have hnext : f^[k + 1] c.pointYTilde =
        c.chartQ.symm ((localLinearQ c.lamQ c.σQ c.φQ)^[k + 1] ptYTilde) := by
      rw [Function.iterate_succ_apply', ih.1, Function.iterate_succ_apply']
      exact c.hfQ _ (hcube k) (by simpa [Function.iterate_succ_apply'] using hcube (k + 1))
    exact ⟨hnext, hnext ▸ c.chartQ.map_target (c.chartQ_target.symm ▸ hcube (k + 1))⟩

/-- No forward iterate of `X` ever hits `Ỹ`. -/
theorem f_iter_X_ne_YTilde (c : NonTransverseCycle f) (j : ℕ) :
    f^[j] c.pointX ≠ c.pointYTilde := by
  by_cases hj0 : j = 0
  · subst hj0; intro heq; have h := congrArg (fun p ↦ c.chartQ p 0) heq; simp at h
  · by_cases hjN : j < c.N₁
    · intro heq
      have hav := c.hAvoidQ_X j (Nat.pos_of_ne_zero hj0) hjN (heq ▸ c.pointYTilde_mem)
      have hval : c.chartQ (f^[j] (c.chartQ.symm ptX)) 1 = 0 := by
        change c.chartQ (f^[j] c.pointX) 1 = 0; rw [heq, c.chartQ_pointYTilde]; rfl
      rw [hval, abs_zero] at hav; linarith
    · intro heq
      rw [← Nat.sub_add_cancel (Nat.le_of_not_lt hjN), Function.iterate_add_apply,
        c.f_iter_N1_X] at heq
      exact Set.disjoint_left.mp c.disjoint_charts (c.f_iter_pointXTilde (j - c.N₁)).2
        (heq ▸ c.pointYTilde_mem)

/-- No forward iterate of `Y` ever hits `X̃`. -/
theorem f_iter_Y_ne_XTilde (c : NonTransverseCycle f) (j : ℕ) :
    f^[j] c.pointY ≠ c.pointXTilde := by
  by_cases hj0 : j = 0
  · subst hj0; intro heq; have h := congrArg (fun p ↦ c.chartP p 0) heq; simp at h
  · by_cases hjN : j < c.N₂
    · intro heq
      have hav := c.hAvoidP_Y j (Nat.pos_of_ne_zero hj0) hjN (heq ▸ c.pointXTilde_mem)
      have h1 : c.chartP (f^[j] (c.chartP.symm ptY)) 1 = 0 := by
        change c.chartP (f^[j] c.pointY) 1 = 0; rw [heq, c.chartP_pointXTilde]; rfl
      have h2 : c.chartP (f^[j] (c.chartP.symm ptY)) 2 = 0 := by
        change c.chartP (f^[j] c.pointY) 2 = 0; rw [heq, c.chartP_pointXTilde]; rfl
      rw [h1, h2] at hav
      have hsqrt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      simp at hav; linarith
    · intro heq
      rw [← Nat.sub_add_cancel (Nat.le_of_not_lt hjN), Function.iterate_add_apply,
        c.f_iter_N2_Y] at heq
      exact Set.disjoint_right.mp c.disjoint_charts (c.f_iter_pointYTilde (j - c.N₂)).2
        (heq ▸ c.pointXTilde_mem)

/-- Local chart expression of `f^{N₁}` near `ptX` exhibits a quasi-transverse intersection
whenever `1 ≤ r`. -/
theorem fderiv_transition1_quasiTransverse (c : NonTransverseCycle f) (hr : 1 ≤ r) :
    fderiv ℝ (fun u ↦ c.chartP (f^[c.N₁] (c.chartQ.symm u))) ptX (vec3 0 1 0) =
        vec3 c.qCoeffs.α₂ c.qCoeffs.β₂ 0 ∧
      vec3 c.qCoeffs.α₂ c.qCoeffs.β₂ 0 ∉
        Submodule.span ℝ ({vec3 1 0 0} : Set (EuclideanSpace ℝ (Fin 3))) := by
  have hev : (fun u ↦ c.chartP (f^[c.N₁] (c.chartQ.symm u))) =ᶠ[𝓝 ptX]
      transition1Map c.qCoeffs c.Htilde := by
    have hnhds : (fun u ↦ u - ptX) ⁻¹' c.UX ∈ 𝓝 ptX :=
      (c.hUX_open.preimage (continuous_id.sub continuous_const)).mem_nhds
        (by simpa using c.hUX_zero)
    filter_upwards [hnhds] with u hu
    simpa [transition1Map, sub_add_cancel] using (c.hTrans1 (u - ptX) hu).2
  have hdiff : ∀ i, DifferentiableAt ℝ (c.Htilde i) 0 := fun i ↦
    ((c.hHtilde_smooth i).contDiffAt (c.hUX_open.mem_nhds c.hUX_zero)).differentiableAt
      (by exact_mod_cast (by omega : r ≠ 0))
  have hqt := transition1_quasiTransverse c.qCoeffs c.Htilde hdiff c.hHtilde_ord
  rw [hev.fderiv_eq]
  exact ⟨hqt.1, hqt.2.1⟩

/-- Local chart expression of `f^{N₂}` near `ptY` exhibits a heterodimensional tangency
whenever `1 ≤ r`. -/
theorem fderiv_transition2_tangency (c : NonTransverseCycle f) (hr : 1 ≤ r) :
    fderiv ℝ (fun u ↦ c.chartQ (f^[c.N₂] (c.chartP.symm u))) ptY (vec3 0 1 0) =
        vec3 c.pCoeffs.a₂ 0 c.pCoeffs.c₂ ∧
      fderiv ℝ (fun u ↦ c.chartQ (f^[c.N₂] (c.chartP.symm u))) ptY (vec3 0 0 1) =
        vec3 c.pCoeffs.a₃ 0 c.pCoeffs.c₃ := by
  have hev : (fun u ↦ c.chartQ (f^[c.N₂] (c.chartP.symm u))) =ᶠ[𝓝 ptY]
      transition2Map c.pCoeffs c.Hmap := by
    have hnhds : (fun u ↦ u - ptY) ⁻¹' c.UY ∈ 𝓝 ptY :=
      (c.hUY_open.preimage (continuous_id.sub continuous_const)).mem_nhds
        (by simpa using c.hUY_zero)
    filter_upwards [hnhds] with u hu
    simpa [transition2Map, sub_add_cancel] using (c.hTrans2 (u - ptY) hu).2
  have hdiff : ∀ i, DifferentiableAt ℝ (c.Hmap i) 0 := fun i ↦
    ((c.hHmap_smooth i).contDiffAt (c.hUY_open.mem_nhds c.hUY_zero)).differentiableAt
      (by exact_mod_cast (by omega : r ≠ 0))
  have hord : ∀ i, IsOrderTwoAtZero (c.Hmap i) := fun i ↦ by
    fin_cases i
    · exact c.hHmap_ord0
    · exact c.hHmap_ord1.1
    · exact c.hHmap_ord2
  have htg := transition2_heterodimensionalTangency c.pCoeffs c.Hmap hdiff hord
  rw [hev.fderiv_eq]
  exact ⟨htg.1, htg.2.1⟩

end NonTransverseCycle

end Papers.arxiv_1806_06409
