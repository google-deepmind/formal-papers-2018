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

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Papers.arxiv_1806_06409.Defs
public import TauCeti.Geometry.Diffeomorphism.Composition
public import TauCeti.Geometry.Diffeomorphism.Topology
public import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Translation-Like, Rotation-Like, Cylindrical Perturbations, and Chart Extensions

Formalization of Section 4 and the perturbation, parameter-space, and chart-extension
infrastructure for Section 5 of Díaz–Pérez, *Hénon-like families and blender-horseshoes at
non-transverse heterodimensional cycles* (`arXiv:1806.06409v1`).

## Main declarations

* `vec2`, `bump1DGen`, `bump1D`, `bump3D`, `bumpBall`: smooth 1D, 3D-cube, and 3D-ball bump
  functions (`b_ρ`, `B_ρ`) and their smoothness, support, and bound lemmas.
* `translationMap`, `translationMapBox`, `translationMap_iteratedFDeriv_bound`,
  `translationMapBox_iteratedFDeriv_bound`, `exists_translationMapBox_diffeo`,
  `exists_translationDiffeo`: Section 4.1 translation-like perturbations (`T_{Z₀, w̄}`), their `C^r`
  derivative bounds, and jointly `C^∞` diffeomorphism families supported in `B_ρ(Z₀)` translating
  `closedBall Z₀ (ρ / 2)`.
* `rotLikeX`, `rotLikeY`, `rotLikeXDiffeo`, `rotLikeYDiffeo`: Section 4.2 spherical rotation-like
  perturbations (`R^x_{ω, ρ}`, `R^y_{ω, ρ}`) as jointly `C^∞` diffeomorphism families.
* `cylBumpP`, `cylBumpQ`, `cylRotX`, `cylRotY`, `cylRotXDiffeo`, `cylRotYDiffeo`, `cylScaleP`,
  `exists_cylScalePDiffeo`: cylindrical rotation and radial scaling perturbations with compact
  cylindrical supports isolating the local neighborhoods around `P` and `Q` from `B_ρ(X̃)` and
  `B_ρ(Ỹ)`.
* `paramMu`, `paramNu`, `paramAlpha`, `paramBeta`, `paramScale`, `paramMuYZ`, `mkParam8`:
  canonical 8-dimensional unfolding parameter space `ℝ⁸`.
* `chartExtendMap`, `contMDiff_chartExtendMap`, `diffeoThroughChart`,
  `continuous_diffeoThroughChart_weakWhitney`: extending compactly supported Euclidean `C^∞`
  diffeomorphisms and jointly `C^∞` families through atlas charts into
  `M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M` continuously in `TauCeti.DiffeomorphWeakWhitney`.

## Source correspondence

* `bump1D`, `bump3D`, `translationMap`, `translationMapBox`, `exists_translationDiffeo`:
  Section 4.1 (Eq. (4.1)).
* `rotLikeX`, `rotLikeY`, `rotLikeXDiffeo`, `rotLikeYDiffeo`: Section 4.2 (Eq. (4.2)).
* `cylBumpP`, `cylBumpQ`, `cylRotXDiffeo`, `cylRotYDiffeo`, `exists_cylScalePDiffeo`, `mkParam8`,
  `diffeoThroughChart`, `continuous_diffeoThroughChart_weakWhitney`: perturbation and parameter
  infrastructure for Section 5 (Eqs. (5.1)–(5.2)).
-/

public section

open Set Function Filter Metric
open scoped Manifold ContDiff Topology NNReal TauCeti.DiffeomorphWeakWhitney

namespace Papers.arxiv_1806_06409

/-! ### Auxiliary 2D Euclidean Helpers and Smoothness Utilities -/

/-- Construct a vector `(a, b)` in `EuclideanSpace ℝ (Fin 2)`. -/
def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]

@[simp] lemma vec2_apply_zero (a b : ℝ) : vec2 a b 0 = a := by rfl
@[simp] lemma vec2_apply_one (a b : ℝ) : vec2 a b 1 = b := by rfl

/-- Squared Euclidean norm of `vec2 a b`. -/
lemma norm_vec2_sq (a b : ℝ) : ‖vec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, vec2]

/-- Euclidean norm of `vec2 a b` equals `√(a² + b²)`. -/
lemma norm_vec2 (a b : ℝ) : ‖vec2 a b‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (vec2 a b)), norm_vec2_sq]

private lemma norm_sq_coords3 (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [← vec3_eta p, norm_vec3_sq]; rfl

private lemma contDiff_vec3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g₀ g₁ g₂ : E → ℝ} {n : WithTop ℕ∞}
    (h₀ : ContDiff ℝ n g₀) (h₁ : ContDiff ℝ n g₁) (h₂ : ContDiff ℝ n g₂) :
    ContDiff ℝ n (fun x ↦ vec3 (g₀ x) (g₁ x) (g₂ x)) := by
  have heq : (fun x ↦ vec3 (g₀ x) (g₁ x) (g₂ x)) =
      fun x ↦ g₀ x • vec3 1 0 0 + g₁ x • vec3 0 1 0 + g₂ x • vec3 0 0 1 := by
    funext x; apply vec3_ext <;> simp
  rw [heq]
  exact ((h₀.smul contDiff_const).add (h₁.smul contDiff_const)).add (h₂.smul contDiff_const)

private lemma contDiff_coord3 (i : Fin 3) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) ↦ p i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private noncomputable def projYZ :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ vec2 (p 1) (p 2)
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [vec2]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [vec2] }

private noncomputable def projXZ :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ vec2 (p 0) (p 2)
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [vec2]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [vec2] }

private lemma projYZ_apply (p : EuclideanSpace ℝ (Fin 3)) : projYZ p = vec2 (p 1) (p 2) := rfl
private lemma projXZ_apply (p : EuclideanSpace ℝ (Fin 3)) : projXZ p = vec2 (p 0) (p 2) := rfl

private lemma norm_projYZ_rotX (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    ‖projYZ (rotX θ p)‖ = ‖projYZ p‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), projYZ_apply, projYZ_apply,
    norm_vec2_sq, norm_vec2_sq, rotX_apply]
  simp only [vec3_apply_one, vec3_apply_two]
  nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * θ)]

private lemma norm_projXZ_rotY (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    ‖projXZ (rotY θ p)‖ = ‖projXZ p‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), projXZ_apply, projXZ_apply,
    norm_vec2_sq, norm_vec2_sq, rotY_apply]
  simp only [vec3_apply_zero, vec3_apply_two]
  nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * θ)]

private lemma image_eq_of_eq_self {α : Type*} (φ : α ≃ α) {s : Set α}
    (h : ∀ x ∉ s, φ x = x) : φ '' s = s := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_contra hy
    exact hy ((φ.injective (h (φ x) hy)).symm ▸ hx)
  · intro hy
    refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
    by_contra hx
    have h1 := h (φ.symm y) hx
    rw [φ.apply_symm_apply] at h1
    exact hx (h1 ▸ hy)

private lemma mapsTo_of_eq_self {α : Type*} {φ : α → α} {K : Set α}
    (hinj : Injective φ) (hφ : ∀ p ∉ K, φ p = p) : MapsTo φ K K := by
  intro p hp
  by_contra hnot
  exact hnot ((hinj (hφ (φ p) hnot)).symm ▸ hp)

/-! ### Section 4: Smooth Bump Functions (`b_ρ`, `B_ρ`) -/

/-- Smooth 1D bump function centered at `0` equal to `1` on `[-rIn, rIn]` and `0` outside
`(-rOut, rOut)`. -/
def bump1DGen (rIn rOut : ℝ) (hrIn : 0 < rIn) (hLt : rIn < rOut) : ContDiffBump (0 : ℝ) where
  rIn := rIn
  rOut := rOut
  rIn_pos := hrIn
  rIn_lt_rOut := hLt

/-- Paper bump function `b_ρ : ℝ → ℝ` with inner radius `ρ / 2` and outer radius `ρ`. -/
noncomputable def bump1D (ρ : ℝ) (hρ : 0 < ρ) : ContDiffBump (0 : ℝ) :=
  bump1DGen (ρ / 2) ρ (by positivity) (by linarith)

/-- Smooth 3D Euclidean ball bump function centered at `Z₀` with inner radius `ρ / 2` and
outer radius `ρ`. -/
noncomputable def bumpBall (Z₀ : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) (hρ : 0 < ρ) :
    ContDiffBump Z₀ where
  rIn := ρ / 2
  rOut := ρ
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

/-- Product 3D bump function `B_ρ(x, y, z) = b_ρ(x) b_ρ(y) b_ρ(z)` from Section 4. -/
noncomputable def bump3D (ρ : ℝ) (hρ : 0 < ρ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  bump1D ρ hρ (p 0) * bump1D ρ hρ (p 1) * bump1D ρ hρ (p 2)

/-- `bump3D ρ hρ` is `C^∞` on `ℝ³`. -/
theorem contDiff_bump3D (ρ : ℝ) (hρ : 0 < ρ) : ContDiff ℝ ∞ (bump3D ρ hρ) :=
  (((bump1D ρ hρ).contDiff.comp (contDiff_coord3 0)).mul
    ((bump1D ρ hρ).contDiff.comp (contDiff_coord3 1))).mul
    ((bump1D ρ hρ).contDiff.comp (contDiff_coord3 2))

/-- `bump3D ρ hρ` is nonnegative everywhere. -/
lemma bump3D_nonneg (ρ : ℝ) (hρ : 0 < ρ) (p : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ bump3D ρ hρ p :=
  mul_nonneg (mul_nonneg (bump1D ρ hρ).nonneg (bump1D ρ hρ).nonneg) (bump1D ρ hρ).nonneg

/-- `bump3D ρ hρ` is bounded above by `1`. -/
lemma bump3D_le_one (ρ : ℝ) (hρ : 0 < ρ) (p : EuclideanSpace ℝ (Fin 3)) :
    bump3D ρ hρ p ≤ 1 := by
  have h0 := (bump1D ρ hρ).nonneg (x := p 0)
  have h1 := (bump1D ρ hρ).nonneg (x := p 1)
  have h2 := (bump1D ρ hρ).nonneg (x := p 2)
  have h0' := (bump1D ρ hρ).le_one (x := p 0)
  have h1' := (bump1D ρ hρ).le_one (x := p 1)
  have h2' := (bump1D ρ hρ).le_one (x := p 2)
  have h01 : bump1D ρ hρ (p 0) * bump1D ρ hρ (p 1) ≤ 1 := by nlinarith
  have h01_nn : 0 ≤ bump1D ρ hρ (p 0) * bump1D ρ hρ (p 1) := mul_nonneg h0 h1
  change bump1D ρ hρ (p 0) * bump1D ρ hρ (p 1) * bump1D ρ hρ (p 2) ≤ 1
  nlinarith

private lemma bump1DGen_eq_one {rIn rOut : ℝ} {hrIn : 0 < rIn} {hLt : rIn < rOut} {t : ℝ}
    (ht : |t| ≤ rIn) : bump1DGen rIn rOut hrIn hLt t = 1 :=
  (bump1DGen rIn rOut hrIn hLt).one_of_mem_closedBall (by simpa [bump1DGen] using ht)

private lemma bump1DGen_eq_zero {rIn rOut : ℝ} {hrIn : 0 < rIn} {hLt : rIn < rOut} {t : ℝ}
    (ht : rOut ≤ |t|) : bump1DGen rIn rOut hrIn hLt t = 0 :=
  (bump1DGen rIn rOut hrIn hLt).zero_of_le_dist (by simpa [bump1DGen] using ht)

/-- `bump3D ρ hρ p = 1` whenever every coordinate satisfies `|p i| ≤ ρ / 2`. -/
lemma bump3D_eq_one_of_abs_le {ρ : ℝ} {hρ : 0 < ρ} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : ∀ i : Fin 3, |p i| ≤ ρ / 2) : bump3D ρ hρ p = 1 := by
  simp [bump3D, bump1D, bump1DGen_eq_one (hp 0), bump1DGen_eq_one (hp 1),
    bump1DGen_eq_one (hp 2)]

/-- `bump3D ρ hρ p = 1` whenever `‖p‖ ≤ ρ / 2`. -/
lemma bump3D_eq_one_of_norm_le {ρ : ℝ} {hρ : 0 < ρ} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : ‖p‖ ≤ ρ / 2) : bump3D ρ hρ p = 1 :=
  bump3D_eq_one_of_abs_le fun i ↦ (Real.norm_eq_abs (p i) ▸ PiLp.norm_apply_le p i).trans hp

/-- `bump3D ρ hρ p = 0` whenever some coordinate satisfies `ρ ≤ |p i|`. -/
lemma bump3D_eq_zero_of_notMem_cube {ρ : ℝ} {hρ : 0 < ρ} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : ∃ i : Fin 3, ρ ≤ |p i|) : bump3D ρ hρ p = 0 := by
  rcases hp with ⟨i, hi⟩
  fin_cases i
  · have h0 : ρ ≤ |p 0| := hi
    simp [bump3D, bump1D, bump1DGen_eq_zero h0]
  · have h1 : ρ ≤ |p 1| := hi
    simp [bump3D, bump1D, bump1DGen_eq_zero h1]
  · have h2 : ρ ≤ |p 2| := hi
    simp [bump3D, bump1D, bump1DGen_eq_zero h2]

/-- `bump3D ρ hρ` has compact support in `ℝ³`. -/
theorem hasCompactSupport_bump3D (ρ : ℝ) (hρ : 0 < ρ) : HasCompactSupport (bump3D ρ hρ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : _) (2 * ρ)) ?_
  intro p hp
  rw [mem_closedBall_zero_iff]
  have hlt : ∀ i : Fin 3, |p i| < ρ := fun i ↦ by
    by_contra h
    exact hp (bump3D_eq_zero_of_notMem_cube ⟨i, not_lt.mp h⟩)
  have hsq : ∀ i : Fin 3, p i ^ 2 ≤ ρ ^ 2 := fun i ↦ by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hlt i).le 2
  nlinarith [norm_sq_coords3 p, norm_nonneg p, hsq 0, hsq 1, hsq 2]

private lemma contDiff_bump1DGen_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (rIn rOut : ℝ) (hrIn : 0 < rIn) (hLt : rIn < rOut) :
    ContDiff ℝ ∞ (fun v : E ↦ bump1DGen rIn rOut hrIn hLt ‖v‖) := by
  rw [contDiff_iff_contDiffAt]
  intro v
  by_cases hv : v = 0
  · subst hv
    refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : E) hrIn] with w hw
    exact bump1DGen_eq_one (by simpa [abs_of_nonneg (norm_nonneg w)] using
      (mem_ball_zero_iff.mp hw).le)
  · exact (bump1DGen rIn rOut hrIn hLt).contDiff.contDiffAt.comp v (contDiffAt_id.norm ℝ hv)

/-! ### Section 4.1: Translation-Like Perturbations -/

/-- Ball-supported translation-like map `p ↦ p + bumpBall Z₀ ρ hρ p • w` on `ℝ³`. -/
noncomputable def translationMap (Z₀ : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) (hρ : 0 < ρ)
    (w p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  p + bumpBall Z₀ ρ hρ p • w

/-- Cube-supported translation-like map `p ↦ p + B_ρ(p - Z₀) • w` from `e.traslationfamily`. -/
noncomputable def translationMapBox (Z₀ : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) (hρ : 0 < ρ)
    (w p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  p + bump3D ρ hρ (p - Z₀) • w

private lemma exists_iteratedFDeriv_smul_bound {ψ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) (r : ℕ) :
    ∃ C ≥ 0, ∀ w : EuclideanSpace ℝ (Fin 3), ∀ j ≤ r, ∀ p : EuclideanSpace ℝ (Fin 3),
      ‖iteratedFDeriv ℝ j (fun x ↦ ψ x • w) p‖ ≤ C * ‖w‖ := by
  have hbd : ∀ j : ℕ, ∃ Cj ≥ 0, ∀ p, ‖iteratedFDeriv ℝ j ψ p‖ ≤ Cj := fun j ↦ by
    obtain ⟨C, hC⟩ := (hsupp.iteratedFDeriv j).exists_bound_of_continuous
      ((hψ.of_le (by simp)).continuous_iteratedFDeriv (n := j) le_rfl)
    exact ⟨max C 0, le_max_right _ _, fun p ↦ (hC p).trans (le_max_left _ _)⟩
  choose Cj hCj0 hCj using hbd
  refine ⟨(Finset.range (r + 1)).sup' (by simp) Cj,
    le_trans (hCj0 0) (Finset.le_sup' Cj (by simp)), fun w j hj p ↦ ?_⟩
  have heq : (fun x ↦ ψ x • w) = (ContinuousLinearMap.toSpanSingleton ℝ w) ∘ ψ := rfl
  rw [heq]
  have hL := (ContinuousLinearMap.toSpanSingleton ℝ w).norm_iteratedFDeriv_comp_left
    (x := p) (n := j) hψ.contDiffAt (by simp)
  have hnorm : ‖ContinuousLinearMap.toSpanSingleton ℝ w‖ = ‖w‖ := by simp
  rw [hnorm] at hL
  have hCj_le : Cj j ≤ (Finset.range (r + 1)).sup' (by simp) Cj :=
    Finset.le_sup' Cj (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  calc ‖iteratedFDeriv ℝ j (ContinuousLinearMap.toSpanSingleton ℝ w ∘ ψ) p‖
      ≤ ‖w‖ * ‖iteratedFDeriv ℝ j ψ p‖ := hL
    _ ≤ ‖w‖ * Cj j := mul_le_mul_of_nonneg_left (hCj j p) (norm_nonneg w)
    _ ≤ ‖w‖ * (Finset.range (r + 1)).sup' (by simp) Cj :=
        mul_le_mul_of_nonneg_left hCj_le (norm_nonneg w)
    _ = _ := mul_comm _ _

/-- Uniform `C^r` derivative bound `‖D^j(T_{Z₀, w} - id)(p)‖ ≤ C ‖w‖` for `translationMap`. -/
theorem translationMap_iteratedFDeriv_bound (Z₀ : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) (hρ : 0 < ρ)
    (r : ℕ) :
    ∃ C ≥ 0, ∀ w : EuclideanSpace ℝ (Fin 3), ∀ j ≤ r, ∀ p : EuclideanSpace ℝ (Fin 3),
      ‖iteratedFDeriv ℝ j (fun x ↦ translationMap Z₀ ρ hρ w x - x) p‖ ≤ C * ‖w‖ := by
  simpa [translationMap] using
    exists_iteratedFDeriv_smul_bound (bumpBall Z₀ ρ hρ).contDiff
      (bumpBall Z₀ ρ hρ).hasCompactSupport r

/-- Uniform `C^r` derivative bound `‖D^j(T^{box}_{Z₀, w} - id)(p)‖ ≤ C ‖w‖` for
`translationMapBox`. -/
theorem translationMapBox_iteratedFDeriv_bound (Z₀ : EuclideanSpace ℝ (Fin 3)) (ρ : ℝ) (hρ : 0 < ρ)
    (r : ℕ) :
    ∃ C ≥ 0, ∀ w : EuclideanSpace ℝ (Fin 3), ∀ j ≤ r, ∀ p : EuclideanSpace ℝ (Fin 3),
      ‖iteratedFDeriv ℝ j (fun x ↦ translationMapBox Z₀ ρ hρ w x - x) p‖ ≤ C * ‖w‖ := by
  have hcomp : ContDiff ℝ ∞ (fun x ↦ bump3D ρ hρ (x - Z₀)) :=
    (contDiff_bump3D ρ hρ).comp (contDiff_id.sub contDiff_const)
  have hsupp : HasCompactSupport (fun x ↦ bump3D ρ hρ (x - Z₀)) :=
    (hasCompactSupport_bump3D ρ hρ).comp_homeomorph (Homeomorph.subRight Z₀)
  simpa [translationMapBox] using exists_iteratedFDeriv_smul_bound hcomp hsupp r

/-- For small `‖w‖`, `translationMapBox Z₀ ρ hρ w` is a `C^∞` diffeomorphism of `ℝ³`. -/
theorem exists_translationMapBox_diffeo (Z₀ : EuclideanSpace ℝ (Fin 3)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > 0, ∀ w : EuclideanSpace ℝ (Fin 3), ‖w‖ < δ →
      ∃ φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮modelE3, modelE3⟯ EuclideanSpace ℝ (Fin 3),
        ∀ p, φ p = translationMapBox Z₀ ρ hρ w p := by
  have hcomp : ContDiff ℝ ∞ (fun x ↦ bump3D ρ hρ (x - Z₀)) :=
    (contDiff_bump3D ρ hρ).comp (contDiff_id.sub contDiff_const)
  have hsupp : HasCompactSupport (fun x ↦ bump3D ρ hρ (x - Z₀)) :=
    (hasCompactSupport_bump3D ρ hρ).comp_homeomorph (Homeomorph.subRight Z₀)
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hsupp (hcomp.of_le (by simp))
    one_ne_zero
  refine ⟨1 / (2 * (L + 1)), by positivity, fun w hw ↦ ?_⟩
  have hlip : LipschitzWith (L * ‖w‖₊) (fun p ↦ bump3D ρ hρ (p - Z₀) • w) := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    rw [dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm, NNReal.coe_mul, coe_nnNorm,
      mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hL.dist_le_mul p q) (norm_nonneg _)
  have hlt : L * ‖w‖₊ < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, coe_nnNorm, NNReal.coe_one]
    have hLB : (L : ℝ) * (1 / (2 * ((L : ℝ) + 1))) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]; linarith [L.coe_nonneg]
    exact (mul_le_mul_of_nonneg_left hw.le L.coe_nonneg).trans_lt hLB
  exact ContDiff.exists_diffeomorph_apply_eq_add_of_lipschitzWith
    (hcomp.smul contDiff_const) (by simp) hlip hlt

/-- Jointly `C^∞` family of compactly supported translation-like diffeomorphisms of `ℝ³`
supported in `B_ρ(Z₀)` and equal to the exact translation `p ↦ p + w` on the entire inner ball
`closedBall Z₀ (ρ / 2)` for `‖w‖ < δ`. -/
theorem exists_translationDiffeo (Z₀ : EuclideanSpace ℝ (Fin 3)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > 0, ∃ T : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮modelE3, modelE3⟯ EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ T q.1 q.2) ∧
      T 0 = Diffeomorph.refl modelE3 (EuclideanSpace ℝ (Fin 3)) ∞ ∧
      (∀ w, ∀ p ∉ ball Z₀ ρ, T w p = p) ∧
      (∀ w, ‖w‖ < δ → ∀ p ∈ closedBall Z₀ (ρ / 2), T w p = p + w) ∧
      (∀ w, T w '' ball Z₀ ρ = ball Z₀ ρ) := by
  let ψ : ContDiffBump Z₀ := bumpBall Z₀ ρ hρ
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport ψ.hasCompactSupport
    (ψ.contDiff (n := 1)) one_ne_zero
  set B : ℝ := 1 / (2 * (L + 1)) with hB
  have hB0 : 0 < B := by positivity
  have hLB : (L : ℝ) * B < 1 := by
    rw [hB, mul_one_div, div_lt_one (by positivity)]; linarith [L.coe_nonneg]
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨B / 2, B, by positivity, by linarith⟩
  let κ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun w ↦ χ w • w
  have hκ (w : EuclideanSpace ℝ (Fin 3)) : ‖κ w‖ < B ∨ κ w = 0 := by
    by_cases hw : ‖w‖ < B
    · left
      calc ‖κ w‖ = χ w * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
        _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right χ.le_one (norm_nonneg w)
        _ < B := by rwa [one_mul]
    · right; simp [κ, χ.zero_of_le_dist (by simpa using hw)]
  have hlip (w : EuclideanSpace ℝ (Fin 3)) : LipschitzWith (L * ‖κ w‖₊) (fun p ↦ ψ p • κ w) := by
    refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    rw [dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm, NNReal.coe_mul, coe_nnNorm,
      mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hL.dist_le_mul p q) (norm_nonneg _)
  have hlt (w : EuclideanSpace ℝ (Fin 3)) : L * ‖κ w‖₊ < 1 := by
    rcases hκ w with h | h
    · rw [← NNReal.coe_lt_coe, NNReal.coe_mul, coe_nnNorm, NNReal.coe_one]
      exact (mul_le_mul_of_nonneg_left h.le L.coe_nonneg).trans_lt hLB
    · simp [h]
  have hT (w : EuclideanSpace ℝ (Fin 3)) :=
    ContDiff.exists_diffeomorph_apply_eq_add_of_lipschitzWith
      (u := fun p ↦ ψ p • κ w) (n := ∞) (ψ.contDiff.smul contDiff_const) (by simp)
      (hlip w) (hlt w)
  choose T hT using hT
  have hout : ∀ w, ∀ p ∉ ball Z₀ ρ, T w p = p := fun w p hp ↦ by
    rw [hT, ψ.zero_of_le_dist (by simpa [ψ, bumpBall, mem_ball] using hp), zero_smul, add_zero]
  refine ⟨B / 2, by positivity, T, ?_, ?_, hout, ?_,
    fun w ↦ image_eq_of_eq_self (T w).toEquiv (hout w)⟩
  · simp only [hT]
    exact contDiff_snd.add ((ψ.contDiff.comp contDiff_snd).smul
      ((χ.contDiff.smul contDiff_id).comp contDiff_fst))
  · ext p; simp [hT, κ]
  · intro w hw p hp
    have hwB : w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (B / 2) :=
      mem_closedBall_zero_iff.2 hw.le
    rw [hT, ψ.one_of_mem_closedBall (by simpa [ψ, bumpBall] using hp), one_smul]
    simp only [κ, χ.one_of_mem_closedBall hwB, one_smul]

/-! ### Section 4.2: Spherical and Cylindrical Rotation-Like Perturbations -/

/-- Spherical rotation-like map `R^x_{θ, ρ}(W) = I^x_{θ b_ρ(‖W‖)} W` (`e.rotationfamily`). -/
noncomputable def rotLikeX (θ ρ : ℝ) (hρ : 0 < ρ) (W : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  rotX (θ * bump1D ρ hρ ‖W‖) W

/-- Spherical rotation-like map `R^y_{θ, ρ}(W) = I^y_{θ b_ρ(‖W‖)} W` (`e.rotationfamily`). -/
noncomputable def rotLikeY (θ ρ : ℝ) (hρ : 0 < ρ) (W : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  rotY (θ * bump1D ρ hρ ‖W‖) W

lemma norm_rotLikeX_eq (θ ρ : ℝ) (hρ : 0 < ρ) (W : EuclideanSpace ℝ (Fin 3)) :
    ‖rotLikeX θ ρ hρ W‖ = ‖W‖ :=
  norm_rotX _ W

lemma norm_rotLikeY_eq (θ ρ : ℝ) (hρ : 0 < ρ) (W : EuclideanSpace ℝ (Fin 3)) :
    ‖rotLikeY θ ρ hρ W‖ = ‖W‖ :=
  norm_rotY _ W

lemma rotLikeX_inv (θ ρ : ℝ) (hρ : 0 < ρ) (W : EuclideanSpace ℝ (Fin 3)) :
    rotLikeX (-θ) ρ hρ (rotLikeX θ ρ hρ W) = W := by
  simp only [rotLikeX, norm_rotX]
  have hcomp := congrArg (fun L ↦ L W) (rotX_comp_rotX (-θ * bump1D ρ hρ ‖W‖) (θ * bump1D ρ hρ ‖W‖))
  simpa [ContinuousLinearMap.comp_apply, neg_mul] using hcomp

lemma rotLikeY_inv (θ ρ : ℝ) (hρ : 0 < ρ) (W : EuclideanSpace ℝ (Fin 3)) :
    rotLikeY (-θ) ρ hρ (rotLikeY θ ρ hρ W) = W := by
  simp only [rotLikeY, norm_rotY]
  have hcomp := congrArg (fun L ↦ L W) (rotY_comp_rotY (-θ * bump1D ρ hρ ‖W‖) (θ * bump1D ρ hρ ‖W‖))
  simpa [ContinuousLinearMap.comp_apply, neg_mul] using hcomp

lemma rotLikeX_eq_rotX_of_mem_closedBall {θ ρ : ℝ} {hρ : 0 < ρ} {W : EuclideanSpace ℝ (Fin 3)}
    (hW : W ∈ closedBall 0 (ρ / 2)) : rotLikeX θ ρ hρ W = rotX θ W := by
  have hb : bump1D ρ hρ ‖W‖ = 1 :=
    bump1DGen_eq_one (by simpa [abs_of_nonneg (norm_nonneg W)] using mem_closedBall_zero_iff.mp hW)
  simp [rotLikeX, hb]

lemma rotLikeX_eq_self_of_notMem_ball {θ ρ : ℝ} {hρ : 0 < ρ} {W : EuclideanSpace ℝ (Fin 3)}
    (hW : W ∉ ball 0 ρ) : rotLikeX θ ρ hρ W = W := by
  have hb : bump1D ρ hρ ‖W‖ = 0 :=
    bump1DGen_eq_zero (by simpa [abs_of_nonneg (norm_nonneg W), mem_ball_zero_iff] using hW)
  simp [rotLikeX, hb]

lemma rotLikeY_eq_rotY_of_mem_closedBall {θ ρ : ℝ} {hρ : 0 < ρ} {W : EuclideanSpace ℝ (Fin 3)}
    (hW : W ∈ closedBall 0 (ρ / 2)) : rotLikeY θ ρ hρ W = rotY θ W := by
  have hb : bump1D ρ hρ ‖W‖ = 1 :=
    bump1DGen_eq_one (by simpa [abs_of_nonneg (norm_nonneg W)] using mem_closedBall_zero_iff.mp hW)
  simp [rotLikeY, hb]

lemma rotLikeY_eq_self_of_notMem_ball {θ ρ : ℝ} {hρ : 0 < ρ} {W : EuclideanSpace ℝ (Fin 3)}
    (hW : W ∉ ball 0 ρ) : rotLikeY θ ρ hρ W = W := by
  have hb : bump1D ρ hρ ‖W‖ = 0 :=
    bump1DGen_eq_zero (by simpa [abs_of_nonneg (norm_nonneg W), mem_ball_zero_iff] using hW)
  simp [rotLikeY, hb]

private lemma contDiff_rotX_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : E → ℝ} {v : E → EuclideanSpace ℝ (Fin 3)}
    (hθ : ContDiff ℝ ∞ θ) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun x ↦ rotX (θ x) (v x)) := by
  have h0 : ContDiff ℝ ∞ (fun x ↦ v x 0) := (contDiff_coord3 0).comp hv
  have h1 : ContDiff ℝ ∞ (fun x ↦ v x 1) := (contDiff_coord3 1).comp hv
  have h2 : ContDiff ℝ ∞ (fun x ↦ v x 2) := (contDiff_coord3 2).comp hv
  have ha : ContDiff ℝ ∞ (fun x ↦ 2 * Real.pi * θ x) := contDiff_const.mul hθ
  have hcos : ContDiff ℝ ∞ (fun x ↦ Real.cos (2 * Real.pi * θ x)) := Real.contDiff_cos.comp ha
  have hsin : ContDiff ℝ ∞ (fun x ↦ Real.sin (2 * Real.pi * θ x)) := Real.contDiff_sin.comp ha
  simp only [rotX_apply]
  exact contDiff_vec3 h0 ((hcos.mul h1).sub (hsin.mul h2)) ((hsin.mul h1).add (hcos.mul h2))

private lemma contDiff_rotY_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : E → ℝ} {v : E → EuclideanSpace ℝ (Fin 3)}
    (hθ : ContDiff ℝ ∞ θ) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun x ↦ rotY (θ x) (v x)) := by
  have h0 : ContDiff ℝ ∞ (fun x ↦ v x 0) := (contDiff_coord3 0).comp hv
  have h1 : ContDiff ℝ ∞ (fun x ↦ v x 1) := (contDiff_coord3 1).comp hv
  have h2 : ContDiff ℝ ∞ (fun x ↦ v x 2) := (contDiff_coord3 2).comp hv
  have ha : ContDiff ℝ ∞ (fun x ↦ 2 * Real.pi * θ x) := contDiff_const.mul hθ
  have hcos : ContDiff ℝ ∞ (fun x ↦ Real.cos (2 * Real.pi * θ x)) := Real.contDiff_cos.comp ha
  have hsin : ContDiff ℝ ∞ (fun x ↦ Real.sin (2 * Real.pi * θ x)) := Real.contDiff_sin.comp ha
  simp only [rotY_apply]
  exact contDiff_vec3 ((hcos.mul h0).sub (hsin.mul h2)) h1 ((hsin.mul h0).add (hcos.mul h2))

/-- Joint `C^∞` regularity of `(θ, W) ↦ rotLikeX θ ρ hρ W`. -/
theorem contDiff_rotLikeX (ρ : ℝ) (hρ : 0 < ρ) :
    ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ rotLikeX q.1 ρ hρ q.2) :=
  contDiff_rotX_apply
    (contDiff_fst.mul ((contDiff_bump1DGen_norm (ρ / 2) ρ (by positivity) (by linarith)).comp
      contDiff_snd))
    contDiff_snd

/-- Joint `C^∞` regularity of `(θ, W) ↦ rotLikeY θ ρ hρ W`. -/
theorem contDiff_rotLikeY (ρ : ℝ) (hρ : 0 < ρ) :
    ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ rotLikeY q.1 ρ hρ q.2) :=
  contDiff_rotY_apply
    (contDiff_fst.mul ((contDiff_bump1DGen_norm (ρ / 2) ρ (by positivity) (by linarith)).comp
      contDiff_snd))
    contDiff_snd

private lemma contMDiff_rotLikeX_fixed (ρ : ℝ) (hρ : 0 < ρ) (θ : ℝ) :
    ContMDiff modelE3 modelE3 ∞ (rotLikeX θ ρ hρ) :=
  ((contDiff_rotLikeX ρ hρ).comp
    ((contDiff_const (c := θ)).prodMk contDiff_id)).contMDiff

private lemma contMDiff_rotLikeY_fixed (ρ : ℝ) (hρ : 0 < ρ) (θ : ℝ) :
    ContMDiff modelE3 modelE3 ∞ (rotLikeY θ ρ hρ) :=
  ((contDiff_rotLikeY ρ hρ).comp
    ((contDiff_const (c := θ)).prodMk contDiff_id)).contMDiff

/-- Spherical rotation-like diffeomorphism `R^x_{θ, ρ} ∈ Diff^∞(ℝ³)`. -/
noncomputable def rotLikeXDiffeo (ρ : ℝ) (hρ : 0 < ρ) (θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮modelE3, modelE3⟯ EuclideanSpace ℝ (Fin 3) where
  toFun := rotLikeX θ ρ hρ
  invFun := rotLikeX (-θ) ρ hρ
  left_inv := rotLikeX_inv θ ρ hρ
  right_inv := fun W ↦ by have h := rotLikeX_inv (-θ) ρ hρ W; rwa [neg_neg] at h
  contMDiff_toFun := contMDiff_rotLikeX_fixed ρ hρ θ
  contMDiff_invFun := contMDiff_rotLikeX_fixed ρ hρ (-θ)

/-- Spherical rotation-like diffeomorphism `R^y_{θ, ρ} ∈ Diff^∞(ℝ³)`. -/
noncomputable def rotLikeYDiffeo (ρ : ℝ) (hρ : 0 < ρ) (θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮modelE3, modelE3⟯ EuclideanSpace ℝ (Fin 3) where
  toFun := rotLikeY θ ρ hρ
  invFun := rotLikeY (-θ) ρ hρ
  left_inv := rotLikeY_inv θ ρ hρ
  right_inv := fun W ↦ by have h := rotLikeY_inv (-θ) ρ hρ W; rwa [neg_neg] at h
  contMDiff_toFun := contMDiff_rotLikeY_fixed ρ hρ θ
  contMDiff_invFun := contMDiff_rotLikeY_fixed ρ hρ (-θ)

/-- Function-valued formula for `rotLikeXDiffeo`. -/
lemma rotLikeXDiffeo_def (ρ : ℝ) (hρ : 0 < ρ) (θ : ℝ) :
    (rotLikeXDiffeo ρ hρ θ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =
      rotLikeX θ ρ hρ := by rfl

/-- Evaluation formula for `rotLikeXDiffeo`. -/
@[simp] lemma rotLikeXDiffeo_apply (ρ : ℝ) (hρ : 0 < ρ) (θ : ℝ)
    (W : EuclideanSpace ℝ (Fin 3)) :
    rotLikeXDiffeo ρ hρ θ W = rotLikeX θ ρ hρ W := by rfl

/-- Inverse evaluation formula for `rotLikeXDiffeo`. -/
@[simp] lemma rotLikeXDiffeo_symm_apply (ρ : ℝ) (hρ : 0 < ρ) (θ : ℝ)
    (W : EuclideanSpace ℝ (Fin 3)) :
    (rotLikeXDiffeo ρ hρ θ).symm W = rotLikeX (-θ) ρ hρ W := by rfl

/-- At `θ = 0`, `rotLikeXDiffeo` is the identity diffeomorphism. -/
@[simp] lemma rotLikeXDiffeo_zero (ρ : ℝ) (hρ : 0 < ρ) :
    rotLikeXDiffeo ρ hρ 0 = Diffeomorph.refl modelE3 (EuclideanSpace ℝ (Fin 3)) ∞ := by
  ext W; simp [rotLikeX]

/-- Function-valued formula for `rotLikeYDiffeo`. -/
lemma rotLikeYDiffeo_def (ρ : ℝ) (hρ : 0 < ρ) (θ : ℝ) :
    (rotLikeYDiffeo ρ hρ θ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =
      rotLikeY θ ρ hρ := by rfl

/-- Evaluation formula for `rotLikeYDiffeo`. -/
@[simp] lemma rotLikeYDiffeo_apply (ρ : ℝ) (hρ : 0 < ρ) (θ : ℝ)
    (W : EuclideanSpace ℝ (Fin 3)) :
    rotLikeYDiffeo ρ hρ θ W = rotLikeY θ ρ hρ W := by rfl

/-- Inverse evaluation formula for `rotLikeYDiffeo`. -/
@[simp] lemma rotLikeYDiffeo_symm_apply (ρ : ℝ) (hρ : 0 < ρ) (θ : ℝ)
    (W : EuclideanSpace ℝ (Fin 3)) :
    (rotLikeYDiffeo ρ hρ θ).symm W = rotLikeY (-θ) ρ hρ W := by rfl

/-- At `θ = 0`, `rotLikeYDiffeo` is the identity diffeomorphism. -/
@[simp] lemma rotLikeYDiffeo_zero (ρ : ℝ) (hρ : 0 < ρ) :
    rotLikeYDiffeo ρ hρ 0 = Diffeomorph.refl modelE3 (EuclideanSpace ℝ (Fin 3)) ∞ := by
  ext W; simp [rotLikeY]

/-- Cylindrical bump function around `P`: product of an `x`-bump and a `(y, z)`-radial bump. -/
noncomputable def cylBumpP (r₁In r₁Out r₂In r₂Out : ℝ)
    (hr₁ : 0 < r₁In) (h₁ : r₁In < r₁Out) (hr₂ : 0 < r₂In) (h₂ : r₂In < r₂Out)
    (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  bump1DGen r₁In r₁Out hr₁ h₁ (p 0) * bump1DGen r₂In r₂Out hr₂ h₂ ‖vec2 (p 1) (p 2)‖

/-- Cylindrical bump function around `Q`: product of an `(x, z)`-radial bump and a `y`-bump. -/
noncomputable def cylBumpQ (r₁In r₁Out r₂In r₂Out : ℝ)
    (hr₁ : 0 < r₁In) (h₁ : r₁In < r₁Out) (hr₂ : 0 < r₂In) (h₂ : r₂In < r₂Out)
    (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  bump1DGen r₁In r₁Out hr₁ h₁ ‖vec2 (p 0) (p 2)‖ * bump1DGen r₂In r₂Out hr₂ h₂ (p 1)

lemma contDiff_cylBumpP {r₁In r₁Out r₂In r₂Out : ℝ}
    (hr₁ : 0 < r₁In) (h₁ : r₁In < r₁Out) (hr₂ : 0 < r₂In) (h₂ : r₂In < r₂Out) :
    ContDiff ℝ ∞ (cylBumpP r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂) :=
  ((bump1DGen r₁In r₁Out hr₁ h₁).contDiff.comp (contDiff_coord3 0)).mul
    ((contDiff_bump1DGen_norm r₂In r₂Out hr₂ h₂).comp projYZ.contDiff)

lemma contDiff_cylBumpQ {r₁In r₁Out r₂In r₂Out : ℝ}
    (hr₁ : 0 < r₁In) (h₁ : r₁In < r₁Out) (hr₂ : 0 < r₂In) (h₂ : r₂In < r₂Out) :
    ContDiff ℝ ∞ (cylBumpQ r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂) :=
  ((contDiff_bump1DGen_norm r₁In r₁Out hr₁ h₁).comp projXZ.contDiff).mul
    ((bump1DGen r₂In r₂Out hr₂ h₂).contDiff.comp (contDiff_coord3 1))

lemma cylBumpP_nonneg {r₁In r₁Out r₂In r₂Out : ℝ}
    (hr₁ : 0 < r₁In) (h₁ : r₁In < r₁Out) (hr₂ : 0 < r₂In) (h₂ : r₂In < r₂Out)
    (p : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ cylBumpP r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ p :=
  mul_nonneg (bump1DGen r₁In r₁Out hr₁ h₁).nonneg (bump1DGen r₂In r₂Out hr₂ h₂).nonneg

lemma cylBumpP_le_one {r₁In r₁Out r₂In r₂Out : ℝ}
    (hr₁ : 0 < r₁In) (h₁ : r₁In < r₁Out) (hr₂ : 0 < r₂In) (h₂ : r₂In < r₂Out)
    (p : EuclideanSpace ℝ (Fin 3)) :
    cylBumpP r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ p ≤ 1 := by
  have h0 := (bump1DGen r₁In r₁Out hr₁ h₁).nonneg (x := p 0)
  have h1 := (bump1DGen r₂In r₂Out hr₂ h₂).nonneg (x := ‖vec2 (p 1) (p 2)‖)
  have h0' := (bump1DGen r₁In r₁Out hr₁ h₁).le_one (x := p 0)
  have h1' := (bump1DGen r₂In r₂Out hr₂ h₂).le_one (x := ‖vec2 (p 1) (p 2)‖)
  change bump1DGen r₁In r₁Out hr₁ h₁ (p 0) * bump1DGen r₂In r₂Out hr₂ h₂ ‖vec2 (p 1) (p 2)‖ ≤ 1
  nlinarith

lemma cylBumpP_eq_one {r₁In r₁Out r₂In r₂Out : ℝ}
    {hr₁ : 0 < r₁In} {h₁ : r₁In < r₁Out} {hr₂ : 0 < r₂In} {h₂ : r₂In < r₂Out}
    {p : EuclideanSpace ℝ (Fin 3)} (hx : |p 0| ≤ r₁In) (hyz : ‖vec2 (p 1) (p 2)‖ ≤ r₂In) :
    cylBumpP r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ p = 1 := by
  have h2 : |‖vec2 (p 1) (p 2)‖| ≤ r₂In := by rwa [abs_of_nonneg (norm_nonneg _)]
  simp [cylBumpP, bump1DGen_eq_one hx, bump1DGen_eq_one h2]

lemma cylBumpP_eq_zero {r₁In r₁Out r₂In r₂Out : ℝ}
    {hr₁ : 0 < r₁In} {h₁ : r₁In < r₁Out} {hr₂ : 0 < r₂In} {h₂ : r₂In < r₂Out}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : r₁Out ≤ |p 0| ∨ r₂Out ≤ ‖vec2 (p 1) (p 2)‖) :
    cylBumpP r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ p = 0 := by
  rcases hp with hx | hyz
  · simp [cylBumpP, bump1DGen_eq_zero hx]
  · have h2 : r₂Out ≤ |‖vec2 (p 1) (p 2)‖| := by rwa [abs_of_nonneg (norm_nonneg _)]
    simp [cylBumpP, bump1DGen_eq_zero h2]

lemma cylBumpQ_eq_one {r₁In r₁Out r₂In r₂Out : ℝ}
    {hr₁ : 0 < r₁In} {h₁ : r₁In < r₁Out} {hr₂ : 0 < r₂In} {h₂ : r₂In < r₂Out}
    {p : EuclideanSpace ℝ (Fin 3)} (hxz : ‖vec2 (p 0) (p 2)‖ ≤ r₁In) (hy : |p 1| ≤ r₂In) :
    cylBumpQ r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ p = 1 := by
  have h1 : |‖vec2 (p 0) (p 2)‖| ≤ r₁In := by rwa [abs_of_nonneg (norm_nonneg _)]
  simp [cylBumpQ, bump1DGen_eq_one h1, bump1DGen_eq_one hy]

lemma cylBumpQ_eq_zero {r₁In r₁Out r₂In r₂Out : ℝ}
    {hr₁ : 0 < r₁In} {h₁ : r₁In < r₁Out} {hr₂ : 0 < r₂In} {h₂ : r₂In < r₂Out}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : r₁Out ≤ ‖vec2 (p 0) (p 2)‖ ∨ r₂Out ≤ |p 1|) :
    cylBumpQ r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ p = 0 := by
  rcases hp with hxz | hy
  · have h1 : r₁Out ≤ |‖vec2 (p 0) (p 2)‖| := by rwa [abs_of_nonneg (norm_nonneg _)]
    simp [cylBumpQ, bump1DGen_eq_zero h1]
  · simp [cylBumpQ, bump1DGen_eq_zero hy]

lemma cylBumpP_rotX {r₁In r₁Out r₂In r₂Out : ℝ}
    (hr₁ : 0 < r₁In) (h₁ : r₁In < r₁Out) (hr₂ : 0 < r₂In) (h₂ : r₂In < r₂Out)
    (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    cylBumpP r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ (rotX θ p) =
      cylBumpP r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ p := by
  have hnorm : ‖vec2 (rotX θ p 1) (rotX θ p 2)‖ = ‖vec2 (p 1) (p 2)‖ := norm_projYZ_rotX θ p
  have hx : rotX θ p 0 = p 0 := by simp [rotX_apply]
  simp only [cylBumpP, hnorm, hx]

lemma cylBumpQ_rotY {r₁In r₁Out r₂In r₂Out : ℝ}
    (hr₁ : 0 < r₁In) (h₁ : r₁In < r₁Out) (hr₂ : 0 < r₂In) (h₂ : r₂In < r₂Out)
    (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    cylBumpQ r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ (rotY θ p) =
      cylBumpQ r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ p := by
  have hnorm : ‖vec2 (rotY θ p 0) (rotY θ p 2)‖ = ‖vec2 (p 0) (p 2)‖ := norm_projXZ_rotY θ p
  have hy : rotY θ p 1 = p 1 := by simp [rotY_apply]
  simp only [cylBumpQ, hnorm, hy]

/-- Cylindrical rotation around the `x`-axis supported in `{|x| < r₁Out, √(y²+z²) < r₂Out}`. -/
noncomputable def cylRotX (r₁In r₁Out r₂In r₂Out : ℝ)
    (hr₁ : 0 < r₁In) (h₁ : r₁In < r₁Out) (hr₂ : 0 < r₂In) (h₂ : r₂In < r₂Out)
    (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  rotX (θ * cylBumpP r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ p) p

/-- Cylindrical rotation around the `y`-axis supported in `{√(x²+z²) < r₁Out, |y| < r₂Out}`. -/
noncomputable def cylRotY (r₁In r₁Out r₂In r₂Out : ℝ)
    (hr₁ : 0 < r₁In) (h₁ : r₁In < r₁Out) (hr₂ : 0 < r₂In) (h₂ : r₂In < r₂Out)
    (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  rotY (θ * cylBumpQ r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ p) p

lemma cylRotX_inv {r₁In r₁Out r₂In r₂Out : ℝ}
    (hr₁ : 0 < r₁In) (h₁ : r₁In < r₁Out) (hr₂ : 0 < r₂In) (h₂ : r₂In < r₂Out)
    (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    cylRotX r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ (-θ)
      (cylRotX r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ θ p) = p := by
  simp only [cylRotX, cylBumpP_rotX]
  have hcomp := congrArg (fun L ↦ L p)
    (rotX_comp_rotX (-θ * cylBumpP r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ p)
      (θ * cylBumpP r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ p))
  simpa [ContinuousLinearMap.comp_apply, neg_mul] using hcomp

lemma cylRotY_inv {r₁In r₁Out r₂In r₂Out : ℝ}
    (hr₁ : 0 < r₁In) (h₁ : r₁In < r₁Out) (hr₂ : 0 < r₂In) (h₂ : r₂In < r₂Out)
    (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    cylRotY r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ (-θ)
      (cylRotY r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ θ p) = p := by
  simp only [cylRotY, cylBumpQ_rotY]
  have hcomp := congrArg (fun L ↦ L p)
    (rotY_comp_rotY (-θ * cylBumpQ r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ p)
      (θ * cylBumpQ r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ p))
  simpa [ContinuousLinearMap.comp_apply, neg_mul] using hcomp

/-- Joint `C^∞` regularity of `(θ, p) ↦ cylRotX ... θ p`. -/
theorem contDiff_cylRotX {r₁In r₁Out r₂In r₂Out : ℝ}
    (hr₁ : 0 < r₁In) (h₁ : r₁In < r₁Out) (hr₂ : 0 < r₂In) (h₂ : r₂In < r₂Out) :
    ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      cylRotX r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ q.1 q.2) :=
  contDiff_rotX_apply
    (contDiff_fst.mul ((contDiff_cylBumpP hr₁ h₁ hr₂ h₂).comp contDiff_snd)) contDiff_snd

/-- Joint `C^∞` regularity of `(θ, p) ↦ cylRotY ... θ p`. -/
theorem contDiff_cylRotY {r₁In r₁Out r₂In r₂Out : ℝ}
    (hr₁ : 0 < r₁In) (h₁ : r₁In < r₁Out) (hr₂ : 0 < r₂In) (h₂ : r₂In < r₂Out) :
    ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦
      cylRotY r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ q.1 q.2) :=
  contDiff_rotY_apply
    (contDiff_fst.mul ((contDiff_cylBumpQ hr₁ h₁ hr₂ h₂).comp contDiff_snd)) contDiff_snd

private lemma contMDiff_cylRotX_fixed {r₁In r₁Out r₂In r₂Out : ℝ}
    (hr₁ : 0 < r₁In) (h₁ : r₁In < r₁Out) (hr₂ : 0 < r₂In) (h₂ : r₂In < r₂Out) (θ : ℝ) :
    ContMDiff modelE3 modelE3 ∞ (cylRotX r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ θ) :=
  ((contDiff_cylRotX hr₁ h₁ hr₂ h₂).comp
    ((contDiff_const (c := θ)).prodMk contDiff_id)).contMDiff

private lemma contMDiff_cylRotY_fixed {r₁In r₁Out r₂In r₂Out : ℝ}
    (hr₁ : 0 < r₁In) (h₁ : r₁In < r₁Out) (hr₂ : 0 < r₂In) (h₂ : r₂In < r₂Out) (θ : ℝ) :
    ContMDiff modelE3 modelE3 ∞ (cylRotY r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ θ) :=
  ((contDiff_cylRotY hr₁ h₁ hr₂ h₂).comp
    ((contDiff_const (c := θ)).prodMk contDiff_id)).contMDiff

/-- Jointly `C^∞` family of cylindrical rotation diffeomorphisms around the `x`-axis. -/
noncomputable def cylRotXDiffeo (r₁In r₁Out r₂In r₂Out : ℝ)
    (hr₁ : 0 < r₁In) (h₁ : r₁In < r₁Out) (hr₂ : 0 < r₂In) (h₂ : r₂In < r₂Out) (θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮modelE3, modelE3⟯ EuclideanSpace ℝ (Fin 3) where
  toFun := cylRotX r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ θ
  invFun := cylRotX r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ (-θ)
  left_inv := cylRotX_inv hr₁ h₁ hr₂ h₂ θ
  right_inv := fun p ↦ by have h := cylRotX_inv hr₁ h₁ hr₂ h₂ (-θ) p; rwa [neg_neg] at h
  contMDiff_toFun := contMDiff_cylRotX_fixed hr₁ h₁ hr₂ h₂ θ
  contMDiff_invFun := contMDiff_cylRotX_fixed hr₁ h₁ hr₂ h₂ (-θ)

/-- Jointly `C^∞` family of cylindrical rotation diffeomorphisms around the `y`-axis. -/
noncomputable def cylRotYDiffeo (r₁In r₁Out r₂In r₂Out : ℝ)
    (hr₁ : 0 < r₁In) (h₁ : r₁In < r₁Out) (hr₂ : 0 < r₂In) (h₂ : r₂In < r₂Out) (θ : ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮modelE3, modelE3⟯ EuclideanSpace ℝ (Fin 3) where
  toFun := cylRotY r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ θ
  invFun := cylRotY r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ (-θ)
  left_inv := cylRotY_inv hr₁ h₁ hr₂ h₂ θ
  right_inv := fun p ↦ by have h := cylRotY_inv hr₁ h₁ hr₂ h₂ (-θ) p; rwa [neg_neg] at h
  contMDiff_toFun := contMDiff_cylRotY_fixed hr₁ h₁ hr₂ h₂ θ
  contMDiff_invFun := contMDiff_cylRotY_fixed hr₁ h₁ hr₂ h₂ (-θ)

/-- Function-valued formula for `cylRotXDiffeo`. -/
lemma cylRotXDiffeo_def {r₁In r₁Out r₂In r₂Out : ℝ}
    (hr₁ : 0 < r₁In) (h₁ : r₁In < r₁Out) (hr₂ : 0 < r₂In) (h₂ : r₂In < r₂Out) (θ : ℝ) :
    (cylRotXDiffeo r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ θ :
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =
      cylRotX r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ θ := by rfl

/-- Evaluation formula for `cylRotXDiffeo`. -/
@[simp] lemma cylRotXDiffeo_apply {r₁In r₁Out r₂In r₂Out : ℝ}
    (hr₁ : 0 < r₁In) (h₁ : r₁In < r₁Out) (hr₂ : 0 < r₂In) (h₂ : r₂In < r₂Out)
    (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    cylRotXDiffeo r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ θ p =
      cylRotX r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ θ p := by rfl

/-- Inverse evaluation formula for `cylRotXDiffeo`. -/
@[simp] lemma cylRotXDiffeo_symm_apply {r₁In r₁Out r₂In r₂Out : ℝ}
    (hr₁ : 0 < r₁In) (h₁ : r₁In < r₁Out) (hr₂ : 0 < r₂In) (h₂ : r₂In < r₂Out)
    (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    (cylRotXDiffeo r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ θ).symm p =
      cylRotX r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ (-θ) p := by rfl

/-- At `θ = 0`, `cylRotXDiffeo` is the identity diffeomorphism. -/
@[simp] lemma cylRotXDiffeo_zero {r₁In r₁Out r₂In r₂Out : ℝ}
    (hr₁ : 0 < r₁In) (h₁ : r₁In < r₁Out) (hr₂ : 0 < r₂In) (h₂ : r₂In < r₂Out) :
    cylRotXDiffeo r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ 0 =
      Diffeomorph.refl modelE3 (EuclideanSpace ℝ (Fin 3)) ∞ := by
  ext p; simp [cylRotX]

/-- Function-valued formula for `cylRotYDiffeo`. -/
lemma cylRotYDiffeo_def {r₁In r₁Out r₂In r₂Out : ℝ}
    (hr₁ : 0 < r₁In) (h₁ : r₁In < r₁Out) (hr₂ : 0 < r₂In) (h₂ : r₂In < r₂Out) (θ : ℝ) :
    (cylRotYDiffeo r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ θ :
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =
      cylRotY r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ θ := by rfl

/-- Evaluation formula for `cylRotYDiffeo`. -/
@[simp] lemma cylRotYDiffeo_apply {r₁In r₁Out r₂In r₂Out : ℝ}
    (hr₁ : 0 < r₁In) (h₁ : r₁In < r₁Out) (hr₂ : 0 < r₂In) (h₂ : r₂In < r₂Out)
    (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    cylRotYDiffeo r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ θ p =
      cylRotY r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ θ p := by rfl

/-- Inverse evaluation formula for `cylRotYDiffeo`. -/
@[simp] lemma cylRotYDiffeo_symm_apply {r₁In r₁Out r₂In r₂Out : ℝ}
    (hr₁ : 0 < r₁In) (h₁ : r₁In < r₁Out) (hr₂ : 0 < r₂In) (h₂ : r₂In < r₂Out)
    (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    (cylRotYDiffeo r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ θ).symm p =
      cylRotY r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ (-θ) p := by rfl

/-- At `θ = 0`, `cylRotYDiffeo` is the identity diffeomorphism. -/
@[simp] lemma cylRotYDiffeo_zero {r₁In r₁Out r₂In r₂Out : ℝ}
    (hr₁ : 0 < r₁In) (h₁ : r₁In < r₁Out) (hr₂ : 0 < r₂In) (h₂ : r₂In < r₂Out) :
    cylRotYDiffeo r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ 0 =
      Diffeomorph.refl modelE3 (EuclideanSpace ℝ (Fin 3)) ∞ := by
  ext p; simp [cylRotY]

/-- Cylindrical radial scaling in the `(y, z)`-plane supported in the `P`-cylinder. -/
noncomputable def cylScaleP (r₁In r₁Out r₂In r₂Out : ℝ)
    (hr₁ : 0 < r₁In) (h₁ : r₁In < r₁Out) (hr₂ : 0 < r₂In) (h₂ : r₂In < r₂Out)
    (δ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let s := Real.exp (δ * cylBumpP r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ p)
  vec3 (p 0) (s * p 1) (s * p 2)

/-- Where `cylBumpP = 1`, composing `cylScaleP δ` after `rotX α` on `localLinearP` multiplies
`σ_P` by `exp δ` and shifts `φ_P` by `α`. -/
lemma cylScaleP_rotX_localLinearP {r₁In r₁Out r₂In r₂Out : ℝ}
    {hr₁ : 0 < r₁In} {h₁ : r₁In < r₁Out} {hr₂ : 0 < r₂In} {h₂ : r₂In < r₂Out}
    {δ α lamP σP φP : ℝ} {w : EuclideanSpace ℝ (Fin 3)}
    (hx : |(localLinearP lamP σP φP w) 0| ≤ r₁In)
    (hyz : ‖vec2 ((localLinearP lamP σP φP w) 1) ((localLinearP lamP σP φP w) 2)‖ ≤ r₂In) :
    cylScaleP r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ δ (rotX α (localLinearP lamP σP φP w)) =
      localLinearP lamP (σP * Real.exp δ) (φP + α) w := by
  have hb : cylBumpP r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂
      (rotX α (localLinearP lamP σP φP w)) = 1 := by
    rw [cylBumpP_rotX]; exact cylBumpP_eq_one hx hyz
  dsimp only [cylScaleP]
  rw [hb, mul_one, rotX_localLinearP]
  apply vec3_ext <;> simp [localLinearP_apply] <;> ring

private lemma abs_exp_sub_one_le_exp_one_mul {t : ℝ} (ht : |t| ≤ 1) :
    |Real.exp t - 1| ≤ Real.exp 1 * |t| := by
  have hbd : ∀ x ∈ Icc (-1 : ℝ) 1, ‖deriv Real.exp x‖ ≤ Real.exp 1 := fun x hx ↦ by
    rw [Real.deriv_exp, Real.norm_of_nonneg (Real.exp_pos x).le]
    exact Real.exp_le_exp.mpr hx.2
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ Real.differentiableAt_exp) hbd h0 (abs_le.mp ht)
  simpa [Real.norm_eq_abs, Real.exp_zero] using h

private lemma hasCompactSupport_cylBumpP {r₁In r₁Out r₂In r₂Out : ℝ}
    (hr₁ : 0 < r₁In) (h₁ : r₁In < r₁Out) (hr₂ : 0 < r₂In) (h₂ : r₂In < r₂Out) :
    HasCompactSupport (cylBumpP r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : _) (r₁Out + r₂Out)) ?_
  intro p hp
  rw [mem_closedBall_zero_iff]
  have hx : |p 0| < r₁Out := by
    by_contra h; exact hp (cylBumpP_eq_zero (Or.inl (not_lt.mp h)))
  have hyz : ‖vec2 (p 1) (p 2)‖ < r₂Out := by
    by_contra h; exact hp (cylBumpP_eq_zero (Or.inr (not_lt.mp h)))
  have hsq1 : p 0 ^ 2 ≤ r₁Out ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx.le 2
  have hsq2 : p 1 ^ 2 + p 2 ^ 2 ≤ r₂Out ^ 2 := by
    rw [← norm_vec2_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hyz.le 2
  nlinarith [norm_sq_coords3 p, norm_nonneg p, hr₁, h₁, hr₂, h₂]

/-- Jointly `C^∞` family of cylindrical radial scaling diffeomorphisms supported in the
`P`-cylinder `{|x| ≤ r₁Out, √(y²+z²) ≤ r₂Out}` and equal to `cylScaleP δ` for `|δ| < δ₀`. -/
theorem exists_cylScalePDiffeo (r₁In r₁Out r₂In r₂Out : ℝ)
    (hr₁ : 0 < r₁In) (h₁ : r₁In < r₁Out) (hr₂ : 0 < r₂In) (h₂ : r₂In < r₂Out) :
    ∃ δ₀ > 0, ∃ S : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮modelE3, modelE3⟯ EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ S q.1 q.2) ∧
      S 0 = Diffeomorph.refl modelE3 (EuclideanSpace ℝ (Fin 3)) ∞ ∧
      (∀ δ p, (r₁Out ≤ |p 0| ∨ r₂Out ≤ ‖vec2 (p 1) (p 2)‖) → S δ p = p) ∧
      (∀ δ, |δ| < δ₀ → ∀ p, S δ p = cylScaleP r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂ δ p) := by
  set ψ := cylBumpP r₁In r₁Out r₂In r₂Out hr₁ h₁ hr₂ h₂
  have hψC : ContDiff ℝ ∞ ψ := contDiff_cylBumpP hr₁ h₁ hr₂ h₂
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (hasCompactSupport_cylBumpP hr₁ h₁ hr₂ h₂) (hψC.of_le (by simp)) one_ne_zero
  set π : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    linearMap3 0 0 0 0 1 0 0 0 1
  have hπ_norm : ∀ p, ‖π p‖ ≤ ‖p‖ := fun p ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_coords3, norm_sq_coords3]
    simp only [π, linearMap3_apply, vec3_apply_zero, vec3_apply_one, vec3_apply_two]
    nlinarith [sq_nonneg (p 0)]
  have hπ_op : ‖π‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound π zero_le_one
    (fun p ↦ by simpa using hπ_norm p)
  set R : ℝ := r₁Out + r₂Out
  have hR_pos : 0 < R := by linarith
  set C : ℝ := Real.exp 1 * (1 + (L : ℝ) * R)
  have hC_pos : 0 < C := by positivity
  set B : ℝ := min 1 (1 / (2 * (C + 1)))
  have hB_pos : 0 < B := lt_min one_pos (by positivity)
  have hCB : C * B < 1 := by
    have h1 : C * (1 / (2 * (C + 1))) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]; linarith
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le).trans_lt h1
  let χ : ContDiffBump (0 : ℝ) := bump1DGen (B / 2) B (by positivity) (by linarith)
  let κ : ℝ → ℝ := fun δ ↦ χ δ * δ
  have hκ_lt : ∀ δ, |κ δ| < B := fun δ ↦ by
    by_cases hδ : |δ| < B
    · calc |κ δ| = χ δ * |δ| := by rw [abs_mul, abs_of_nonneg χ.nonneg]
        _ ≤ 1 * |δ| := mul_le_mul_of_nonneg_right χ.le_one (abs_nonneg δ)
        _ < B := by rwa [one_mul]
    · simpa [κ, χ, bump1DGen_eq_zero (not_lt.mp hδ)] using hB_pos
  set u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun t p ↦ (Real.exp (t * ψ p) - 1) • π p
  have hu_cd : ∀ t, ContDiff ℝ ∞ (u t) := fun t ↦
    ((Real.contDiff_exp.comp (contDiff_const.mul hψC)).sub contDiff_const).smul π.contDiff
  have hlip : ∀ t, |t| < B → LipschitzWith (⟨C * B, by positivity⟩ : ℝ≥0) (u t) := fun t ht ↦ by
    have ht1 : |t| ≤ 1 := ht.le.trans (min_le_left _ _)
    refine lipschitzWith_of_nnNorm_fderiv_le ((hu_cd t).differentiable (by simp)) fun p ↦ ?_
    change ‖fderiv ℝ (u t) p‖ ≤ C * B
    have hg : HasFDerivAt (fun x ↦ Real.exp (t * ψ x) - 1)
        ((Real.exp (t * ψ p) * t) • fderiv ℝ ψ p) p := by
      refine (((Real.hasDerivAt_exp (t * ψ p)).comp_hasFDerivAt p
        ((hψC.differentiable (by simp) p).hasFDerivAt.const_mul t)).sub_const 1).congr_fderiv ?_
      ext v; simp [mul_assoc]
    have hfu : HasFDerivAt (u t)
        ((Real.exp (t * ψ p) - 1) • π +
          ((Real.exp (t * ψ p) * t) • fderiv ℝ ψ p).smulRight (π p)) p :=
      hg.smul π.hasFDerivAt
    by_cases hp : r₁Out ≤ |p 0| ∨ r₂Out ≤ ‖vec2 (p 1) (p 2)‖
    · have hψ0 : ψ p = 0 := cylBumpP_eq_zero hp
      have hmin : IsLocalMin ψ p := Filter.Eventually.of_forall fun q ↦ by
        rw [hψ0]; exact cylBumpP_nonneg hr₁ h₁ hr₂ h₂ q
      have hf0 : fderiv ℝ ψ p = 0 := IsLocalMin.fderiv_eq_zero hmin
      rw [hfu.fderiv, hψ0, hf0]
      simp only [mul_zero, Real.exp_zero, sub_self, zero_smul, one_mul, smul_zero,
        ContinuousLinearMap.zero_smulRight, add_zero, norm_zero]
      positivity
    · push Not at hp
      have hsq1 : p 0 ^ 2 ≤ r₁Out ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp.1.le 2
      have hsq2 : p 1 ^ 2 + p 2 ^ 2 ≤ r₂Out ^ 2 := by
        rw [← norm_vec2_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hp.2.le 2
      have hpR : ‖p‖ ≤ R := by nlinarith [norm_sq_coords3 p, norm_nonneg p, hr₁, h₁, hr₂, h₂]
      have hψ1 : 0 ≤ ψ p ∧ ψ p ≤ 1 :=
        ⟨cylBumpP_nonneg hr₁ h₁ hr₂ h₂ p, cylBumpP_le_one hr₁ h₁ hr₂ h₂ p⟩
      have htψ : |t * ψ p| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hψ1.1]; nlinarith [abs_nonneg t]
      rw [hfu.fderiv]
      have h1 : ‖(Real.exp (t * ψ p) - 1) • π‖ ≤ Real.exp 1 * |t| := by
        rw [norm_smul, Real.norm_eq_abs]
        have hmul : |t * ψ p| ≤ |t| := by
          rw [abs_mul, abs_of_nonneg hψ1.1]; nlinarith [abs_nonneg t]
        calc |Real.exp (t * ψ p) - 1| * ‖π‖
            ≤ (Real.exp 1 * |t * ψ p|) * 1 :=
              mul_le_mul (abs_exp_sub_one_le_exp_one_mul htψ) hπ_op (norm_nonneg _) (by positivity)
          _ ≤ Real.exp 1 * |t| := by nlinarith [Real.exp_pos 1]
      have h2 : ‖((Real.exp (t * ψ p) * t) • fderiv ℝ ψ p).smulRight (π p)‖ ≤
          Real.exp 1 * |t| * (L : ℝ) * R := by
        rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs,
          abs_mul, abs_of_nonneg (Real.exp_pos _).le]
        have hstep1 : Real.exp (t * ψ p) * |t| * ‖fderiv ℝ ψ p‖ ≤ Real.exp 1 * |t| * (L : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (abs_le.mp htψ).2)
            (abs_nonneg t)) (norm_fderiv_le_of_lipschitz ℝ hL) (norm_nonneg _) (by positivity)
        exact mul_le_mul hstep1 ((hπ_norm p).trans hpR) (norm_nonneg _) (by positivity)
      calc ‖(Real.exp (t * ψ p) - 1) • π +
              ((Real.exp (t * ψ p) * t) • fderiv ℝ ψ p).smulRight (π p)‖
          ≤ ‖(Real.exp (t * ψ p) - 1) • π‖ +
              ‖((Real.exp (t * ψ p) * t) • fderiv ℝ ψ p).smulRight (π p)‖ := norm_add_le _ _
        _ ≤ Real.exp 1 * |t| + Real.exp 1 * |t| * (L : ℝ) * R := add_le_add h1 h2
        _ = C * |t| := by ring
        _ ≤ C * B := mul_le_mul_of_nonneg_left ht.le hC_pos.le
  have hS (δ : ℝ) := ContDiff.exists_diffeomorph_apply_eq_add_of_lipschitzWith
    (u := u (κ δ)) (n := ∞) (hu_cd (κ δ)) (by simp) (hlip (κ δ) (hκ_lt δ))
    (by exact_mod_cast hCB)
  choose S hS using hS
  refine ⟨B / 2, by positivity, S, ?_, ?_, ?_, ?_⟩
  · simp only [hS, u]
    exact contDiff_snd.add
      (((Real.contDiff_exp.comp (((χ.contDiff.mul contDiff_id).comp contDiff_fst).mul
        (hψC.comp contDiff_snd))).sub contDiff_const).smul (π.contDiff.comp contDiff_snd))
  · ext p; simp [hS, u, κ]
  · intro δ p hp
    rw [hS]; simp [u, ψ, cylBumpP_eq_zero hp]
  · intro δ hδ p
    have hχ1 : χ δ = 1 := bump1DGen_eq_one hδ.le
    rw [hS]; apply vec3_ext <;> simp [u, π, κ, hχ1, cylScaleP, linearMap3_apply] <;> ring

/-! ### Section 5: 8-Parameter Space `ℝ⁸` -/

/-- Extract `μ̄ = (υ₀, υ₁, υ₂)` from an 8-dimensional unfolding parameter `ῡ ∈ ℝ⁸`. -/
def paramMu (v : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ (Fin 3) := vec3 (v 0) (v 1) (v 2)

/-- Extract `ν̄ = (υ₃, υ₄, υ₅)` from an 8-dimensional unfolding parameter `ῡ ∈ ℝ⁸`. -/
def paramNu (v : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ (Fin 3) := vec3 (v 3) (v 4) (v 5)

/-- Extract the `P`-rotation parameter `α = υ₆` from `ῡ ∈ ℝ⁸`. -/
def paramAlpha (v : EuclideanSpace ℝ (Fin 8)) : ℝ := v 6

/-- Extract the `Q`-rotation parameter `β = υ₇` from `ῡ ∈ ℝ⁸`. -/
def paramBeta (v : EuclideanSpace ℝ (Fin 8)) : ℝ := v 7

/-- Extract the radial scaling slot `υ₀` used by `unfoldingFamilyScaled`. -/
def paramScale (v : EuclideanSpace ℝ (Fin 8)) : ℝ := v 0

/-- Extract the `(0, υ₁, υ₂)` translation block used by `unfoldingFamilyScaled`. -/
def paramMuYZ (v : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ (Fin 3) := vec3 0 (v 1) (v 2)

/-- Assemble `ῡ = (μ̄, ν̄, α, β) ∈ ℝ⁸` from its four blocks. -/
def mkParam8 (μ ν : EuclideanSpace ℝ (Fin 3)) (α β : ℝ) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 ![μ 0, μ 1, μ 2, ν 0, ν 1, ν 2, α, β]

/-- Function-valued formula for `paramMu`. -/
lemma paramMu_def : paramMu = fun v ↦ vec3 (v 0) (v 1) (v 2) := by rfl

/-- Evaluation formula for `paramMu`. -/
lemma paramMu_apply (v : EuclideanSpace ℝ (Fin 8)) :
    paramMu v = vec3 (v 0) (v 1) (v 2) := by rfl

/-- Function-valued formula for `paramNu`. -/
lemma paramNu_def : paramNu = fun v ↦ vec3 (v 3) (v 4) (v 5) := by rfl

/-- Evaluation formula for `paramNu`. -/
lemma paramNu_apply (v : EuclideanSpace ℝ (Fin 8)) :
    paramNu v = vec3 (v 3) (v 4) (v 5) := by rfl

/-- Function-valued formula for `paramAlpha`. -/
lemma paramAlpha_def : paramAlpha = fun v ↦ v 6 := by rfl

/-- Evaluation formula for `paramAlpha`. -/
lemma paramAlpha_apply (v : EuclideanSpace ℝ (Fin 8)) : paramAlpha v = v 6 := by rfl

/-- Function-valued formula for `paramBeta`. -/
lemma paramBeta_def : paramBeta = fun v ↦ v 7 := by rfl

/-- Evaluation formula for `paramBeta`. -/
lemma paramBeta_apply (v : EuclideanSpace ℝ (Fin 8)) : paramBeta v = v 7 := by rfl

/-- Function-valued formula for `paramScale`. -/
lemma paramScale_def : paramScale = fun v ↦ v 0 := by rfl

/-- Evaluation formula for `paramScale`. -/
lemma paramScale_apply (v : EuclideanSpace ℝ (Fin 8)) : paramScale v = v 0 := by rfl

/-- Function-valued formula for `paramMuYZ`. -/
lemma paramMuYZ_def : paramMuYZ = fun v ↦ vec3 0 (v 1) (v 2) := by rfl

/-- Evaluation formula for `paramMuYZ`. -/
lemma paramMuYZ_apply (v : EuclideanSpace ℝ (Fin 8)) :
    paramMuYZ v = vec3 0 (v 1) (v 2) := by rfl

@[simp] lemma paramMu_mkParam8 (μ ν : EuclideanSpace ℝ (Fin 3)) (α β : ℝ) :
    paramMu (mkParam8 μ ν α β) = μ := by exact vec3_ext rfl rfl rfl
@[simp] lemma paramNu_mkParam8 (μ ν : EuclideanSpace ℝ (Fin 3)) (α β : ℝ) :
    paramNu (mkParam8 μ ν α β) = ν := by exact vec3_ext rfl rfl rfl
@[simp] lemma paramAlpha_mkParam8 (μ ν : EuclideanSpace ℝ (Fin 3)) (α β : ℝ) :
    paramAlpha (mkParam8 μ ν α β) = α := by rfl
@[simp] lemma paramBeta_mkParam8 (μ ν : EuclideanSpace ℝ (Fin 3)) (α β : ℝ) :
    paramBeta (mkParam8 μ ν α β) = β := by rfl
@[simp] lemma paramScale_mkParam8 (μ ν : EuclideanSpace ℝ (Fin 3)) (α β : ℝ) :
    paramScale (mkParam8 μ ν α β) = μ 0 := by rfl
@[simp] lemma paramMuYZ_mkParam8 (μ ν : EuclideanSpace ℝ (Fin 3)) (α β : ℝ) :
    paramMuYZ (mkParam8 μ ν α β) = vec3 0 (μ 1) (μ 2) := by exact vec3_ext rfl rfl rfl
@[simp] lemma paramMu_zero : paramMu 0 = 0 := by exact vec3_ext rfl rfl rfl
@[simp] lemma paramNu_zero : paramNu 0 = 0 := by exact vec3_ext rfl rfl rfl
@[simp] lemma paramAlpha_zero : paramAlpha 0 = 0 := by rfl
@[simp] lemma paramBeta_zero : paramBeta 0 = 0 := by rfl
@[simp] lemma paramScale_zero : paramScale 0 = 0 := by rfl
@[simp] lemma paramMuYZ_zero : paramMuYZ 0 = 0 := by exact vec3_ext rfl rfl rfl
@[simp] lemma mkParam8_zero : mkParam8 0 0 0 0 = 0 := by ext i; fin_cases i <;> rfl
@[simp] lemma mkParam8_eta (v : EuclideanSpace ℝ (Fin 8)) :
    mkParam8 (paramMu v) (paramNu v) (paramAlpha v) (paramBeta v) = v := by
  ext i; fin_cases i <;> rfl

private lemma norm_sq_param8 (v : EuclideanSpace ℝ (Fin 8)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2 + v 7 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_eight, add_assoc]

lemma norm_paramMu_le (v : EuclideanSpace ℝ (Fin 8)) : ‖paramMu v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), paramMu, norm_vec3_sq, norm_sq_param8]
  nlinarith [sq_nonneg (v 3), sq_nonneg (v 4), sq_nonneg (v 5), sq_nonneg (v 6), sq_nonneg (v 7)]

lemma norm_paramNu_le (v : EuclideanSpace ℝ (Fin 8)) : ‖paramNu v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), paramNu, norm_vec3_sq, norm_sq_param8]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 6), sq_nonneg (v 7)]

lemma norm_paramMuYZ_le (v : EuclideanSpace ℝ (Fin 8)) : ‖paramMuYZ v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), paramMuYZ, norm_vec3_sq, norm_sq_param8]
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 3), sq_nonneg (v 4), sq_nonneg (v 5),
    sq_nonneg (v 6), sq_nonneg (v 7)]

lemma abs_paramAlpha_le (v : EuclideanSpace ℝ (Fin 8)) : |paramAlpha v| ≤ ‖v‖ :=
  Real.norm_eq_abs (v 6) ▸ PiLp.norm_apply_le v 6

lemma abs_paramBeta_le (v : EuclideanSpace ℝ (Fin 8)) : |paramBeta v| ≤ ‖v‖ :=
  Real.norm_eq_abs (v 7) ▸ PiLp.norm_apply_le v 7

lemma abs_paramScale_le (v : EuclideanSpace ℝ (Fin 8)) : |paramScale v| ≤ ‖v‖ :=
  Real.norm_eq_abs (v 0) ▸ PiLp.norm_apply_le v 0

private lemma contDiff_coord8 (i : Fin 8) :
    ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 8) ↦ v i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

lemma contDiff_paramMu : ContDiff ℝ ∞ paramMu :=
  contDiff_vec3 (contDiff_coord8 0) (contDiff_coord8 1) (contDiff_coord8 2)
lemma contDiff_paramNu : ContDiff ℝ ∞ paramNu :=
  contDiff_vec3 (contDiff_coord8 3) (contDiff_coord8 4) (contDiff_coord8 5)
lemma contDiff_paramMuYZ : ContDiff ℝ ∞ paramMuYZ :=
  contDiff_vec3 contDiff_const (contDiff_coord8 1) (contDiff_coord8 2)
lemma contDiff_paramAlpha : ContDiff ℝ ∞ paramAlpha := contDiff_coord8 6
lemma contDiff_paramBeta : ContDiff ℝ ∞ paramBeta := contDiff_coord8 7
lemma contDiff_paramScale : ContDiff ℝ ∞ paramScale := contDiff_coord8 0

/-! ### Extending Compactly Supported Diffeomorphisms Through Atlas Charts -/

section ChartExtend

variable {M : Type*} [TopologicalSpace M]

/-- Extend a map `φ : ℝ³ → ℝ³` to `M` by conjugating with a chart `e` on `e.source` and acting as
the identity outside `e.source`. -/
noncomputable def chartExtendMap
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (z : M) : M := by
  classical
  exact if z ∈ e.source then e.symm (φ (e z)) else z

/-- Evaluation of `chartExtendMap` on `e.source`. -/
lemma chartExtendMap_of_mem {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {z : M} (hz : z ∈ e.source) :
    chartExtendMap e φ z = e.symm (φ (e z)) := by
  classical
  simp only [chartExtendMap, hz, ↓reduceIte]

/-- Evaluation of `chartExtendMap` outside `e.source`. -/
lemma chartExtendMap_of_notMem {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {z : M} (hz : z ∉ e.source) :
    chartExtendMap e φ z = z := by
  classical
  simp only [chartExtendMap, hz, ↓reduceIte]

/-- Evaluation of `chartExtendMap` at `e.symm p` for `p ∈ e.target`. -/
lemma chartExtendMap_symm {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ e.target) : chartExtendMap e φ (e.symm p) = e.symm (φ p) := by
  rw [chartExtendMap_of_mem (e.map_target hp), e.right_inv hp]

/-- Outside the chart image `e.symm '' K`, `chartExtendMap e φ` acts as the identity whenever `φ`
acts as the identity outside `K`. -/
lemma chartExtendMap_eq_self {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hφ : ∀ p ∉ K, φ p = p) {z : M} (hz : z ∉ e.symm '' K) : chartExtendMap e φ z = z := by
  by_cases hs : z ∈ e.source
  · have hK : e z ∉ K := fun h ↦ hz ⟨e z, h, e.left_inv hs⟩
    rw [chartExtendMap_of_mem hs, hφ _ hK, e.left_inv hs]
  · exact chartExtendMap_of_notMem hs

/-- Extending the identity map through a chart yields the identity map on `M`. -/
lemma chartExtendMap_id (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) :
    chartExtendMap e id = id := by
  ext z
  by_cases hs : z ∈ e.source
  · rw [chartExtendMap_of_mem hs, id, id, e.left_inv hs]
  · exact chartExtendMap_of_notMem hs

/-- Composition law for `chartExtendMap` when the inner map preserves a subset `K ⊆ e.target` and
fixes its complement. -/
lemma chartExtendMap_comp {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {f g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hKt : K ⊆ e.target) (hg : ∀ p ∉ K, g p = p)
    (hgK : MapsTo g K K) :
    chartExtendMap e f ∘ chartExtendMap e g = chartExtendMap e (f ∘ g) := by
  ext z
  by_cases hs : z ∈ e.source
  · rw [comp_apply, chartExtendMap_of_mem hs, chartExtendMap_of_mem hs]
    by_cases hK : e z ∈ K
    · rw [chartExtendMap_symm (hKt (hgK hK)), comp_apply]
    · rw [hg _ hK, e.left_inv hs, chartExtendMap_of_mem hs, comp_apply, hg _ hK]
  · rw [comp_apply, chartExtendMap_of_notMem hs, chartExtendMap_of_notMem hs,
      chartExtendMap_of_notMem hs]

section ChartExtendManifold

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- Joint `C^r` regularity of a smooth family of maps supported in a compact subset `K ⊆ e.target`
extended through an atlas chart `e`. -/
theorem contMDiff_chartExtendMap [T2Space M] {r : ℕ}
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ IsManifold.maximalAtlas modelE3 (r : ℕ∞) M)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) (hKt : K ⊆ e.target)
    {Φ : P → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hΦ : ContDiff ℝ ∞ (fun q : P × EuclideanSpace ℝ (Fin 3) ↦ Φ q.1 q.2))
    (hΦK : ∀ q, MapsTo (Φ q) K K) (hΦ' : ∀ q, ∀ p ∉ K, Φ q p = p) :
    ContMDiff (𝓘(ℝ, P).prod modelE3) modelE3 (r : ℕ∞)
      (fun q : P × M ↦ chartExtendMap e (Φ q.1) q.2) := by
  rintro ⟨q₀, z₀⟩
  by_cases hz₀ : z₀ ∈ e.symm '' K
  · obtain ⟨p₀, hp₀, rfl⟩ := hz₀
    have hs : e.symm p₀ ∈ e.source := e.map_target (hKt hp₀)
    have hsymm : ContMDiffAt modelE3 modelE3 (r : ℕ∞) e.symm (Φ q₀ p₀) :=
      contMDiffAt_symm_of_mem_maximalAtlas he (hKt (hΦK q₀ hp₀))
    have hchart : ContMDiffAt (𝓘(ℝ, P).prod modelE3) (𝓘(ℝ, P).prod modelE3) (r : ℕ∞)
        (fun q : P × M ↦ (q.1, e q.2)) (q₀, e.symm p₀) :=
      contMDiffAt_fst.prodMk
        ((contMDiffAt_of_mem_maximalAtlas he hs).comp (q₀, e.symm p₀) contMDiffAt_snd)
    have hΦm : ContMDiff (𝓘(ℝ, P).prod modelE3) modelE3 (r : ℕ∞)
        (fun q : P × EuclideanSpace ℝ (Fin 3) ↦ Φ q.1 q.2) := by
      have h' : ContMDiff 𝓘(ℝ, P × EuclideanSpace ℝ (Fin 3)) modelE3 (r : ℕ∞)
          (fun q : P × EuclideanSpace ℝ (Fin 3) ↦ Φ q.1 q.2) :=
        contMDiff_iff_contDiff.mpr (hΦ.of_le (by simp))
      rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h'
    have hΦc := (hΦm _).comp _ hchart
    refine (hsymm.comp_of_eq hΦc (congrArg (Φ q₀) (e.right_inv (hKt hp₀)))).congr_of_eventuallyEq ?_
    filter_upwards [prod_mem_nhds Filter.univ_mem (e.open_source.mem_nhds hs)] with q hq
    exact chartExtendMap_of_mem hq.2
  · have hL : IsClosed (e.symm '' K) :=
      (hK.image_of_continuousOn (e.continuousOn_symm.mono hKt)).isClosed
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [prod_mem_nhds Filter.univ_mem (hL.isOpen_compl.mem_nhds hz₀)] with q hq
    exact chartExtendMap_eq_self (hΦ' q.1) hq.2

/-- Extend a compactly supported `C^∞` diffeomorphism of `ℝ³` through an atlas chart `e` to a
global `C^r` diffeomorphism of `M`. -/
noncomputable def diffeoThroughChart [T2Space M] {r : ℕ}
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (he : e ∈ IsManifold.maximalAtlas modelE3 (r : ℕ∞) M)
    (K : Set (EuclideanSpace ℝ (Fin 3))) (hK : IsCompact K) (hKt : K ⊆ e.target)
    (φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮modelE3, modelE3⟯ EuclideanSpace ℝ (Fin 3))
    (hφ : ∀ p ∉ K, φ p = p) : M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M :=
  have hφ' : ∀ p ∉ K, φ.symm p = p := fun p hp ↦
    (congrArg φ.symm (hφ p hp)).symm.trans (φ.symm_apply_apply p)
  have hsmooth (ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮modelE3, modelE3⟯ EuclideanSpace ℝ (Fin 3))
      (hψ : ∀ p ∉ K, ψ p = p) : ContMDiff modelE3 modelE3 (r : ℕ∞) (chartExtendMap e ψ) :=
    (contMDiff_chartExtendMap (P := ℝ) he hK hKt (Φ := fun _ ↦ ψ)
      (ψ.contDiff.comp contDiff_snd) (fun _ ↦ mapsTo_of_eq_self ψ.injective hψ)
      (fun _ ↦ hψ)).comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
  { toFun := chartExtendMap e φ
    invFun := chartExtendMap e φ.symm
    left_inv := fun z ↦ by
      have h1 : ⇑φ.symm ∘ ⇑φ = id := funext φ.symm_apply_apply
      rw [← comp_apply (f := chartExtendMap e φ.symm),
        chartExtendMap_comp hKt hφ (mapsTo_of_eq_self φ.injective hφ), h1, chartExtendMap_id, id]
    right_inv := fun z ↦ by
      have h1 : ⇑φ ∘ ⇑φ.symm = id := funext φ.apply_symm_apply
      rw [← comp_apply (f := chartExtendMap e φ),
        chartExtendMap_comp hKt hφ' (mapsTo_of_eq_self φ.symm.injective hφ'), h1,
        chartExtendMap_id, id]
    contMDiff_toFun := hsmooth φ hφ
    contMDiff_invFun := hsmooth φ.symm hφ' }

/-- Function-valued formula for `diffeoThroughChart`. -/
lemma diffeoThroughChart_def [T2Space M] {r : ℕ}
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (he : e ∈ IsManifold.maximalAtlas modelE3 (r : ℕ∞) M)
    (K : Set (EuclideanSpace ℝ (Fin 3))) (hK : IsCompact K) (hKt : K ⊆ e.target)
    (φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮modelE3, modelE3⟯ EuclideanSpace ℝ (Fin 3))
    (hφ : ∀ p ∉ K, φ p = p) :
    (diffeoThroughChart e he K hK hKt φ hφ : M → M) = chartExtendMap e φ := by rfl

/-- Evaluation formula for `diffeoThroughChart`. -/
@[simp] lemma diffeoThroughChart_apply [T2Space M] {r : ℕ}
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {he : e ∈ IsManifold.maximalAtlas modelE3 (r : ℕ∞) M}
    {K : Set (EuclideanSpace ℝ (Fin 3))} {hK : IsCompact K} {hKt : K ⊆ e.target}
    {φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮modelE3, modelE3⟯ EuclideanSpace ℝ (Fin 3)}
    {hφ : ∀ p ∉ K, φ p = p} (z : M) :
    diffeoThroughChart e he K hK hKt φ hφ z = chartExtendMap e φ z := by rfl

/-- Inverse evaluation formula for `diffeoThroughChart`. -/
@[simp] lemma diffeoThroughChart_symm_apply [T2Space M] {r : ℕ}
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {he : e ∈ IsManifold.maximalAtlas modelE3 (r : ℕ∞) M}
    {K : Set (EuclideanSpace ℝ (Fin 3))} {hK : IsCompact K} {hKt : K ⊆ e.target}
    {φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮modelE3, modelE3⟯ EuclideanSpace ℝ (Fin 3)}
    {hφ : ∀ p ∉ K, φ p = p} (z : M) :
    (diffeoThroughChart e he K hK hKt φ hφ).symm z = chartExtendMap e φ.symm z := by rfl

/-- Evaluation of `diffeoThroughChart` on points `e.symm p` with `p ∈ e.target`. -/
lemma diffeoThroughChart_apply_symm [T2Space M] {r : ℕ}
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {he : e ∈ IsManifold.maximalAtlas modelE3 (r : ℕ∞) M}
    {K : Set (EuclideanSpace ℝ (Fin 3))} {hK : IsCompact K} {hKt : K ⊆ e.target}
    {φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮modelE3, modelE3⟯ EuclideanSpace ℝ (Fin 3)}
    {hφ : ∀ p ∉ K, φ p = p} {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ e.target) :
    diffeoThroughChart e he K hK hKt φ hφ (e.symm p) = e.symm (φ p) :=
  chartExtendMap_symm hp

/-- Outside `e.symm '' K`, `diffeoThroughChart` acts as the identity on `M`. -/
lemma diffeoThroughChart_eq_self [T2Space M] {r : ℕ}
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {he : e ∈ IsManifold.maximalAtlas modelE3 (r : ℕ∞) M}
    {K : Set (EuclideanSpace ℝ (Fin 3))} {hK : IsCompact K} {hKt : K ⊆ e.target}
    {φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮modelE3, modelE3⟯ EuclideanSpace ℝ (Fin 3)}
    {hφ : ∀ p ∉ K, φ p = p} {z : M} (hz : z ∉ e.symm '' K) :
    diffeoThroughChart e he K hK hKt φ hφ z = z :=
  chartExtendMap_eq_self hφ hz

/-- Extending the identity diffeomorphism of `ℝ³` through a chart gives the identity diffeomorphism
of `M`. -/
lemma diffeoThroughChart_refl [T2Space M] {r : ℕ}
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {he : e ∈ IsManifold.maximalAtlas modelE3 (r : ℕ∞) M}
    {K : Set (EuclideanSpace ℝ (Fin 3))} {hK : IsCompact K} {hKt : K ⊆ e.target}
    {φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮modelE3, modelE3⟯ EuclideanSpace ℝ (Fin 3)}
    {hφ : ∀ p ∉ K, φ p = p} (h1 : φ = Diffeomorph.refl modelE3 (EuclideanSpace ℝ (Fin 3)) ∞) :
    diffeoThroughChart e he K hK hKt φ hφ = Diffeomorph.refl modelE3 M (r : ℕ∞) := by
  ext z
  rw [diffeoThroughChart_apply]
  subst h1
  exact congrFun (chartExtendMap_id e) z

/-- Extending a jointly `C^∞` family of Euclidean diffeomorphisms supported in a compact subset
`K ⊆ e.target` through an atlas chart `e` yields a continuous map into
`M ≃ₘ^(r : ℕ∞)⟮modelE3, modelE3⟯ M` equipped with the weak Whitney `C^r` topology. -/
theorem continuous_diffeoThroughChart_weakWhitney [CompactSpace M] [T2Space M] {r : ℕ}
    [IsManifold modelE3 (r : ℕ∞) M]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ IsManifold.maximalAtlas modelE3 (r : ℕ∞) M)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) (hKt : K ⊆ e.target)
    (Φ : P → EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮modelE3, modelE3⟯ EuclideanSpace ℝ (Fin 3))
    (hΦ : ContDiff ℝ ∞ (fun q : P × EuclideanSpace ℝ (Fin 3) ↦ Φ q.1 q.2))
    (hΦ' : ∀ q, ∀ p ∉ K, Φ q p = p) :
    Continuous (fun q : P ↦ diffeoThroughChart e he K hK hKt (Φ q) (hΦ' q)) :=
  ContMDiff.continuous_diffeomorphWeakWhitney (I' := 𝓘(ℝ, P))
    (f := fun q : P ↦ diffeoThroughChart e he K hK hKt (Φ q) (hΦ' q)) <|
    contMDiff_chartExtendMap he hK hKt hΦ
      (fun q ↦ mapsTo_of_eq_self (Φ q).injective (hΦ' q)) hΦ'

end ChartExtendManifold

end ChartExtend

end Papers.arxiv_1806_06409
