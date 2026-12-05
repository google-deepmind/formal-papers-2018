module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Pinaki Ranjan Ghosh,
   "Rectifying curves on a smooth surface immersed in the euclidean space", arXiv:1808.03270
   (v1), https://arxiv.org/abs/1808.03270. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Basic
public import PaperLib.Geometry.DifferentialGeometry.RectifyingCurve

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Regular Surface Patches, Surface Isometries, and Rectifying Curves on Surfaces

This module formalizes Sections 2 and 3 of Absos Ali Shaikh and Pinaki Ranjan Ghosh,
*"Rectifying curves on a smooth surface immersed in the euclidean space"* (`arXiv:1808.03270v1`),
under standard Lean axioms on top of `PaperLib.Geometry.DifferentialGeometry.ParametricSurface`
and `PaperLib.Geometry.DifferentialGeometry.RectifyingCurve`:

1. **Regular surface patches and surface isometries (Section 2)**:
   - `Papers.arxiv_1808_03270.IsRegularSurfacePatchOn`: $C^3$ regular surface patches
     $\varphi : U \to \mathbb{R}^3$ on open sets $U \subseteq \mathbb{R}^2$ with nonvanishing
     normal cross product $\varphi_u \times \varphi_v \neq 0$, together with positive definiteness
     of the first fundamental form and injectivity of the differential.
   - `Papers.arxiv_1808_03270.IsSurfaceIsometryOn` and
     `Papers.arxiv_1808_03270.isSurfaceIsometryOn_iff_firstFundForm_eq`: curve-speed-preserving
     surface isometries characterized by equality of first fundamental forms $I_{\bar{\varphi}} =
     I_\varphi$.
   - `Papers.arxiv_1808_03270.not_isRectifyingCurveOn_rigidMotion`: non-invariance of
     rectifying curves under ambient rigid motions $x \mapsto R(x) + v$ of $\mathbb{R}^3$.
2. **Coordinate-curve differential calculus and rectifying curves on patches (Sections 2–3)**:
   - `Papers.arxiv_1808_03270.coordCurve`, `Papers.arxiv_1808_03270.deriv_comp_surfacePatch`,
     `Papers.arxiv_1808_03270.norm_sq_deriv_comp_surfacePatch`,
     `Papers.arxiv_1808_03270.secondDeriv_comp_surfacePatch`, and
     `Papers.arxiv_1808_03270.cross3_deriv_secondDeriv_comp_surfacePatch`.
   - `Papers.arxiv_1808_03270.curveBinormal_comp_surfacePatch`,
     `Papers.arxiv_1808_03270.rectifyingCurve_comp_surfacePatch_eq`,
     `Papers.arxiv_1808_03270.inner_rectifyingCurve_normalCross`, and
     `Papers.arxiv_1808_03270.inner_rectifyingCurve_unitNormal`: coordinate formulas for the
     binormal, position vector, and surface-normal components of a rectifying curve on a patch.

## Main declarations

- `Papers.arxiv_1808_03270.IsRegularSurfacePatchOn`
- `Papers.arxiv_1808_03270.IsSurfaceIsometryOn`,
  `Papers.arxiv_1808_03270.isSurfaceIsometryOn_iff_firstFundForm_eq`
- `Papers.arxiv_1808_03270.not_isRectifyingCurveOn_rigidMotion`
- `Papers.arxiv_1808_03270.coordCurve`,
  `Papers.arxiv_1808_03270.deriv_comp_surfacePatch`,
  `Papers.arxiv_1808_03270.norm_sq_deriv_comp_surfacePatch`,
  `Papers.arxiv_1808_03270.secondDeriv_comp_surfacePatch`,
  `Papers.arxiv_1808_03270.cross3_deriv_secondDeriv_comp_surfacePatch`,
  `Papers.arxiv_1808_03270.curveBinormal_comp_surfacePatch`,
  `Papers.arxiv_1808_03270.rectifyingCurve_comp_surfacePatch_eq`,
  `Papers.arxiv_1808_03270.inner_rectifyingCurve_normalCross`,
  `Papers.arxiv_1808_03270.inner_rectifyingCurve_unitNormal`,
  `Papers.arxiv_1808_03270.rectifyingCurve_comp_surfacePatch_iff`
- `Papers.arxiv_1808_03270.exists_isSurfaceIsometryOn_regularPatches`,
  `Papers.arxiv_1808_03270.exists_rectifyingCurve_on_regularSurfacePatch`,
  `Papers.arxiv_1808_03270.exists_not_isRectifyingCurveOn_rigidMotion`

## Source correspondence

- Section 2 (`arXiv:1808.03270v1`, Definitions 2.1–2.2 and rigid-motion remark):
  `IsRegularSurfacePatchOn`, `IsSurfaceIsometryOn`, `isSurfaceIsometryOn_iff_firstFundForm_eq`,
  `norm_sq_deriv_comp_surfacePatch`, `not_isRectifyingCurveOn_rigidMotion`.
- Section 3 (`arXiv:1808.03270v1`, compiled eq. `(1)` at `main.tex` lines 97–101, velocity
  eq. `(2)` at `main.tex` line 104, unnumbered rectifying decomposition at `main.tex`
  lines 128–133, and normal-component eq. `(3)` at `main.tex` line 146):
  `coordCurve`, `deriv_comp_surfacePatch`, `secondDeriv_comp_surfacePatch`,
  `cross3_deriv_secondDeriv_comp_surfacePatch`, `curveBinormal_comp_surfacePatch`,
  `rectifyingCurve_comp_surfacePatch_eq`, `inner_rectifyingCurve_normalCross`,
  `inner_rectifyingCurve_unitNormal`, `rectifyingCurve_comp_surfacePatch_iff`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for package-level notes.
-/

@[expose] public section

open Set WithLp
open scoped ComplexOrder ContDiff Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_1808_03270

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Regular surface patches and surface isometries (Section 2) -/

section SurfacePatchesAndIsometries

/-- A map $\varphi : \mathbb{R}^2 \to \mathbb{R}^3$ is a *regular surface patch* on
$U \subseteq \mathbb{R}^2$ if $U$ is open, $\varphi$ is $C^3$ on $U$, and the coordinate normal
cross product $\varphi_u \times \varphi_v$ never vanishes on $U$. -/
def IsRegularSurfacePatchOn (φ : ℝ² → ℝ³) (U : Set ℝ²) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 3 φ U ∧ ∀ p ∈ U, ParametricSurface.normalCross φ p ≠ 0

/-- Definitional unfolding of `IsRegularSurfacePatchOn`. -/
lemma isRegularSurfacePatchOn_def (φ : ℝ² → ℝ³) (U : Set ℝ²) :
    IsRegularSurfacePatchOn φ U =
      (IsOpen U ∧ ContDiffOn ℝ 3 φ U ∧ ∀ p ∈ U, ParametricSurface.normalCross φ p ≠ 0) :=
  rfl

/-- Logical characterization of `IsRegularSurfacePatchOn`. -/
@[simp, grind =]
lemma isRegularSurfacePatchOn_iff {φ : ℝ² → ℝ³} {U : Set ℝ²} :
    IsRegularSurfacePatchOn φ U ↔
      IsOpen U ∧ ContDiffOn ℝ 3 φ U ∧ ∀ p ∈ U, ParametricSurface.normalCross φ p ≠ 0 :=
  Iff.rfl

namespace IsRegularSurfacePatchOn

variable {φ : ℝ² → ℝ³} {U : Set ℝ²}

/-- The domain $U$ of a regular surface patch is open in $\mathbb{R}^2$. -/
theorem isOpen (h : IsRegularSurfacePatchOn φ U) : IsOpen U :=
  h.1

/-- A regular surface patch on $U$ is $C^3$ on $U$. -/
theorem contDiffOn (h : IsRegularSurfacePatchOn φ U) : ContDiffOn ℝ 3 φ U :=
  h.2.1

/-- A regular surface patch on $U$ is $C^3$ at every point $p \in U$. -/
theorem contDiffAt (h : IsRegularSurfacePatchOn φ U) {p : ℝ²} (hp : p ∈ U) :
    ContDiffAt ℝ 3 φ p :=
  h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hp)

/-- A regular surface patch on $U$ is $C^n$ at every point $p \in U$ for any $n \le 3$. -/
theorem contDiffAt_of_le (h : IsRegularSurfacePatchOn φ U) {n : WithTop ℕ∞} (hn : n ≤ 3)
    {p : ℝ²} (hp : p ∈ U) : ContDiffAt ℝ n φ p :=
  (h.contDiffAt hp).of_le hn

/-- The normal cross product $\varphi_u(p) \times \varphi_v(p)$ is nonzero at every $p \in U$. -/
theorem normalCross_ne_zero (h : IsRegularSurfacePatchOn φ U) {p : ℝ²} (hp : p ∈ U) :
    ParametricSurface.normalCross φ p ≠ 0 :=
  h.2.2 p hp

/-- The first fundamental form of a regular surface patch is positive definite on $U$. -/
theorem firstFundForm_posDef (h : IsRegularSurfacePatchOn φ U) {p : ℝ²} (hp : p ∈ U) :
    (ParametricSurface.firstFundForm φ p).PosDef :=
  (ParametricSurface.firstFundForm_posDef_iff_normalCross_ne_zero φ p).mpr
    (h.normalCross_ne_zero hp)

/-- The Fréchet derivative of a regular surface patch is injective at every $p \in U$. -/
theorem injective_fderiv (h : IsRegularSurfacePatchOn φ U) {p : ℝ²} (hp : p ∈ U) :
    Function.Injective (fderiv ℝ φ p) :=
  (ParametricSurface.injective_fderiv_iff_normalCross_ne_zero φ p).mpr
    (h.normalCross_ne_zero hp)

/-- Restricting a regular surface patch to an open subset yields a regular surface patch. -/
theorem mono (h : IsRegularSurfacePatchOn φ U) {V : Set ℝ²} (hV : IsOpen V) (hVU : V ⊆ U) :
    IsRegularSurfacePatchOn φ V :=
  ⟨hV, h.contDiffOn.mono hVU, fun _ hp ↦ h.normalCross_ne_zero (hVU hp)⟩

end IsRegularSurfacePatchOn

/-- Two surface parametrizations $\varphi, \bar{\varphi} : \mathbb{R}^2 \to \mathbb{R}^3$ are
*isometric on* $U \subseteq \mathbb{R}^2$ if they induce equal speeds $\|\frac{d}{dt}
\bar{\varphi}(c(t))\| = \|\frac{d}{dt}\varphi(c(t))\|$ along every differentiable curve
$c : \mathbb{R} \to \mathbb{R}^2$ passing through $U$. -/
def IsSurfaceIsometryOn (φ barPhi : ℝ² → ℝ³) (U : Set ℝ²) : Prop :=
  ∀ (c : ℝ → ℝ²) (t : ℝ), c t ∈ U → DifferentiableAt ℝ c t →
    ‖deriv (barPhi ∘ c) t‖ = ‖deriv (φ ∘ c) t‖

/-- Definitional unfolding of `IsSurfaceIsometryOn`. -/
lemma isSurfaceIsometryOn_def (φ barPhi : ℝ² → ℝ³) (U : Set ℝ²) :
    IsSurfaceIsometryOn φ barPhi U =
      (∀ (c : ℝ → ℝ²) (t : ℝ), c t ∈ U → DifferentiableAt ℝ c t →
        ‖deriv (barPhi ∘ c) t‖ = ‖deriv (φ ∘ c) t‖) :=
  rfl

/-- Logical characterization of `IsSurfaceIsometryOn`. -/
@[simp, grind =]
lemma isSurfaceIsometryOn_iff {φ barPhi : ℝ² → ℝ³} {U : Set ℝ²} :
    IsSurfaceIsometryOn φ barPhi U ↔
      ∀ (c : ℝ → ℝ²) (t : ℝ), c t ∈ U → DifferentiableAt ℝ c t →
        ‖deriv (barPhi ∘ c) t‖ = ‖deriv (φ ∘ c) t‖ :=
  Iff.rfl

private lemma inner_fderiv_self_eq_of_isSurfaceIsometryOn {φ barPhi : ℝ² → ℝ³} {U : Set ℝ²}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 1 φ U) (hbar : ContDiffOn ℝ 1 barPhi U)
    (hiso : IsSurfaceIsometryOn φ barPhi U) {p : ℝ²} (hp : p ∈ U) (v : ℝ²) :
    ⟪fderiv ℝ barPhi p v, fderiv ℝ barPhi p v⟫ = ⟪fderiv ℝ φ p v, fderiv ℝ φ p v⟫ := by
  let c : ℝ → ℝ² := fun s ↦ p + s • v
  have hc0 : c 0 = p := by simp [c]
  have hc : HasDerivAt c v 0 := by
    simpa [c] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hφd : DifferentiableAt ℝ φ p := (hφ.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
  have hbard : DifferentiableAt ℝ barPhi p :=
    (hbar.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
  have hdφ : deriv (φ ∘ c) 0 = fderiv ℝ φ p v :=
    (hφd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hc0.symm).deriv
  have hdbar : deriv (barPhi ∘ c) 0 = fderiv ℝ barPhi p v :=
    (hbard.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hc0.symm).deriv
  have hnorm : ‖fderiv ℝ barPhi p v‖ = ‖fderiv ℝ φ p v‖ := by
    rw [← hdbar, ← hdφ]
    exact hiso c 0 (hc0 ▸ hp) hc.differentiableAt
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnorm]

/-- **First fundamental form characterization of surface isometries.** Two $C^1$ surface
parametrizations $\varphi, \bar{\varphi} : \mathbb{R}^2 \to \mathbb{R}^3$ on an open set
$U \subseteq \mathbb{R}^2$ are isometric on $U$ if and only if they have identical first
fundamental forms at every point of $U$. -/
theorem isSurfaceIsometryOn_iff_firstFundForm_eq {φ barPhi : ℝ² → ℝ³} {U : Set ℝ²}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 1 φ U) (hbar : ContDiffOn ℝ 1 barPhi U) :
    IsSurfaceIsometryOn φ barPhi U ↔
      ∀ p ∈ U, ParametricSurface.firstFundForm barPhi p = ParametricSurface.firstFundForm φ p := by
  refine ⟨fun hiso p hp ↦ ?_, fun hI c t hct hc ↦ ?_⟩
  · have hquad : ∀ v : ℝ²,
        ⟪fderiv ℝ barPhi p v, fderiv ℝ barPhi p v⟫ = ⟪fderiv ℝ φ p v, fderiv ℝ φ p v⟫ :=
      inner_fderiv_self_eq_of_isSurfaceIsometryOn hU hφ hbar hiso hp
    have h00 : ParametricSurface.firstFundForm barPhi p 0 0 =
        ParametricSurface.firstFundForm φ p 0 0 := by
      simpa [ParametricSurface.firstFundForm_apply, ParametricSurface.paramTangent_def] using
        hquad (EuclideanSpace.single 0 1)
    have h11 : ParametricSurface.firstFundForm barPhi p 1 1 =
        ParametricSurface.firstFundForm φ p 1 1 := by
      simpa [ParametricSurface.firstFundForm_apply, ParametricSurface.paramTangent_def] using
        hquad (EuclideanSpace.single 1 1)
    have h01 : ParametricSurface.firstFundForm barPhi p 0 1 =
        ParametricSurface.firstFundForm φ p 0 1 := by
      have hsum := hquad (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)
      have hexp : ∀ σ : ℝ² → ℝ³,
          ⟪fderiv ℝ σ p (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1),
            fderiv ℝ σ p (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)⟫ =
          ParametricSurface.firstFundForm σ p 0 0 + 2 * ParametricSurface.firstFundForm σ p 0 1 +
            ParametricSurface.firstFundForm σ p 1 1 := fun σ ↦ by
        rw [map_add, ← ParametricSurface.paramTangent_def, ← ParametricSurface.paramTangent_def,
          inner_add_left, inner_add_right, inner_add_right,
          ← ParametricSurface.firstFundForm_apply, ← ParametricSurface.firstFundForm_apply,
          ← ParametricSurface.firstFundForm_apply, ← ParametricSurface.firstFundForm_apply,
          (ParametricSurface.firstFundForm_isSymm σ p).apply 1 0]
        ring
      rw [hexp barPhi, hexp φ, h00, h11] at hsum
      linarith
    have h10 : ParametricSurface.firstFundForm barPhi p 1 0 =
        ParametricSurface.firstFundForm φ p 1 0 := by
      rw [(ParametricSurface.firstFundForm_isSymm barPhi p).apply 0 1,
        (ParametricSurface.firstFundForm_isSymm φ p).apply 0 1, h01]
    ext i j
    fin_cases i <;> fin_cases j
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  · refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hφd : DifferentiableAt ℝ φ (c t) :=
      (hφ.contDiffAt (hU.mem_nhds hct)).differentiableAt one_ne_zero
    have hbard : DifferentiableAt ℝ barPhi (c t) :=
      (hbar.contDiffAt (hU.mem_nhds hct)).differentiableAt one_ne_zero
    have hdφ : deriv (φ ∘ c) t = fderiv ℝ φ (c t) (deriv c t) :=
      (hφd.hasFDerivAt.comp_hasDerivAt t hc.hasDerivAt).deriv
    have hdbar : deriv (barPhi ∘ c) t = fderiv ℝ barPhi (c t) (deriv c t) :=
      (hbard.hasFDerivAt.comp_hasDerivAt t hc.hasDerivAt).deriv
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hdbar, hdφ,
      ParametricSurface.inner_fderiv_eq_dotProduct_firstFundForm_mulVec,
      ParametricSurface.inner_fderiv_eq_dotProduct_firstFundForm_mulVec, hI (c t) hct]

private lemma deriv_comp_linearIsometryEquiv (R : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (f : ℝ → ℝ³) (t : ℝ) :
    deriv (fun s ↦ R (f s)) t = R (deriv f t) := by
  by_cases hf : DifferentiableAt ℝ f t
  · exact (R.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt).deriv
  · have hRf : ¬ DifferentiableAt ℝ (fun s ↦ R (f s)) t := by
      intro h
      have hback : DifferentiableAt ℝ (fun s ↦ R.symm (R (f s))) t :=
        R.symm.toContinuousLinearMap.differentiableAt.comp t h
      simp only [LinearIsometryEquiv.symm_apply_apply] at hback
      exact hf hback
    rw [deriv_zero_of_not_differentiableAt hRf, deriv_zero_of_not_differentiableAt hf, map_zero]

/-- **Non-invariance of rectifying curves under ambient rigid motions.** If $\gamma$ has
nonvanishing velocity and normal acceleration at $t_0 \in s$ with $\langle \gamma(t_0),
N_\gamma(t_0) \rangle = 0$, and $R : \mathbb{R}^3 \simeq_{\mathrm{li}} \mathbb{R}^3$ is an
orthogonal transformation and $v \in \mathbb{R}^3$ satisfies $\langle v, R(N_\gamma(t_0)) \rangle
\neq 0$, then the rigidly moved curve $t \mapsto R(\gamma(t)) + v$ is not a rectifying curve
on $s$. -/
theorem not_isRectifyingCurveOn_rigidMotion {γ : ℝ → ℝ³} {s : Set ℝ} {t₀ : ℝ}
    (ht₀ : t₀ ∈ s) (hreg : deriv γ t₀ ≠ 0)
    (hacc : InnerProductGeometry.curveNormalAccel γ t₀ ≠ 0)
    (hrect : ⟪γ t₀, InnerProductGeometry.principalNormal γ t₀⟫ = 0)
    (R : ℝ³ ≃ₗᵢ[ℝ] ℝ³) {v : ℝ³}
    (hv : ⟪v, R (InnerProductGeometry.principalNormal γ t₀)⟫ ≠ 0) :
    ¬ InnerProductGeometry.IsRectifyingCurveOn (fun t ↦ R (γ t) + v) s := by
  let η : ℝ → ℝ³ := fun t ↦ R (γ t)
  have hd1 : ∀ t : ℝ, deriv η t = R (deriv γ t) := deriv_comp_linearIsometryEquiv R γ
  have hd2 : deriv (deriv η) t₀ = R (deriv (deriv γ) t₀) := by
    have hfun : deriv η = fun t ↦ R (deriv γ t) := funext hd1
    rw [hfun]
    exact deriv_comp_linearIsometryEquiv R (deriv γ) t₀
  have hacc_η : InnerProductGeometry.curveNormalAccel η t₀ =
      R (InnerProductGeometry.curveNormalAccel γ t₀) := by
    rw [InnerProductGeometry.curveNormalAccel_def, InnerProductGeometry.curveNormalAccel_def,
      hd1 t₀, hd2, R.norm_map, R.inner_map_map, map_sub, map_smul, map_smul]
  have hN_η : InnerProductGeometry.principalNormal η t₀ =
      R (InnerProductGeometry.principalNormal γ t₀) := by
    rw [InnerProductGeometry.principalNormal_def, InnerProductGeometry.principalNormal_def,
      hacc_η, R.norm_map, map_smul]
  have hreg_η : deriv η t₀ ≠ 0 := by
    rw [hd1 t₀]
    exact fun h ↦ hreg (R.injective (h.trans (map_zero R).symm))
  have hacc_η_ne : InnerProductGeometry.curveNormalAccel η t₀ ≠ 0 := by
    rw [hacc_η]
    exact fun h ↦ hacc (R.injective (h.trans (map_zero R).symm))
  have hrect_η : ⟪η t₀, InnerProductGeometry.principalNormal η t₀⟫ = 0 := by
    rw [hN_η, R.inner_map_map, hrect]
  have hv_η : ⟪v, InnerProductGeometry.principalNormal η t₀⟫ ≠ 0 := by
    rw [hN_η]
    exact hv
  exact InnerProductGeometry.not_isRectifyingCurveOn_add_const ht₀ hreg_η hacc_η_ne hrect_η hv_η

end SurfacePatchesAndIsometries

/-! ### Curve-on-patch differential calculus and rectifying curves (Sections 2–3) -/

section CurveOnPatchCalculus

/-- Plane coordinate curve $s \mapsto (u(s), v(s)) \in \mathbb{R}^2$ associated with two real
coordinate functions $u, v : \mathbb{R} \to \mathbb{R}$. -/
def coordCurve (u v : ℝ → ℝ) (s : ℝ) : ℝ² :=
  WithLp.toLp 2 ![u s, v s]

/-- Definitional unfolding of `coordCurve`. -/
lemma coordCurve_def (u v : ℝ → ℝ) (s : ℝ) :
    coordCurve u v s = WithLp.toLp 2 ![u s, v s] :=
  rfl

/-- First coordinate of `coordCurve`. -/
@[simp, grind =]
lemma coordCurve_apply_zero (u v : ℝ → ℝ) (s : ℝ) :
    coordCurve u v s 0 = u s :=
  rfl

/-- Second coordinate of `coordCurve`. -/
@[simp, grind =]
lemma coordCurve_apply_one (u v : ℝ → ℝ) (s : ℝ) :
    coordCurve u v s 1 = v s :=
  rfl

/-- Derivative of `coordCurve u v` at `s` in terms of `HasDerivAt u u' s` and
`HasDerivAt v v' s`. -/
theorem hasDerivAt_coordCurve {u v : ℝ → ℝ} {u' v' s : ℝ}
    (hu : HasDerivAt u u' s) (hv : HasDerivAt v v' s) :
    HasDerivAt (coordCurve u v) (WithLp.toLp 2 ![u', v']) s := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (WithLp.toLp 2 ![u', v'] : ℝ²) =
      ContinuousLinearMap.toSpanSingleton ℝ ((![u', v'] : Fin 2 → ℝ) i) := by
    ext
    simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i
  · exact hu
  · exact hv

/-- Differentiability of `coordCurve u v` at `s` from differentiability of `u` and `v`. -/
theorem differentiableAt_coordCurve {u v : ℝ → ℝ} {s : ℝ}
    (hu : DifferentiableAt ℝ u s) (hv : DifferentiableAt ℝ v s) :
    DifferentiableAt ℝ (coordCurve u v) s :=
  (hasDerivAt_coordCurve hu.hasDerivAt hv.hasDerivAt).differentiableAt

/-- Derivative formula for `coordCurve u v` at `s`. -/
theorem deriv_coordCurve {u v : ℝ → ℝ} {s : ℝ}
    (hu : DifferentiableAt ℝ u s) (hv : DifferentiableAt ℝ v s) :
    deriv (coordCurve u v) s = WithLp.toLp 2 ![deriv u s, deriv v s] :=
  (hasDerivAt_coordCurve hu.hasDerivAt hv.hasDerivAt).deriv

/-- Regularity `ContDiffAt ℝ n` of `coordCurve u v` at `s` from `ContDiffAt ℝ n` of `u` and
`v`. -/
theorem contDiffAt_coordCurve {n : WithTop ℕ∞} {u v : ℝ → ℝ} {s : ℝ}
    (hu : ContDiffAt ℝ n u s) (hv : ContDiffAt ℝ n v s) :
    ContDiffAt ℝ n (coordCurve u v) s := by
  refine contDiffAt_euclidean.mpr fun i ↦ ?_
  fin_cases i
  · exact hu
  · exact hv

/-- Chain rule (`HasDerivAt` form) for a curve $t \mapsto \varphi(u(t), v(t))$ on a surface
parametrization $\varphi : \mathbb{R}^2 \to \mathbb{R}^3$. -/
theorem hasDerivAt_comp_surfacePatch {φ : ℝ² → ℝ³} {u v : ℝ → ℝ} {s : ℝ}
    (hφ : ContDiffAt ℝ 1 φ (coordCurve u v s))
    (hu : DifferentiableAt ℝ u s) (hv : DifferentiableAt ℝ v s) :
    HasDerivAt (fun t ↦ φ (coordCurve u v t))
      (deriv u s • ParametricSurface.paramTangent φ (coordCurve u v s) 0 +
        deriv v s • ParametricSurface.paramTangent φ (coordCurve u v s) 1) s := by
  have hφd : DifferentiableAt ℝ φ (coordCurve u v s) := hφ.differentiableAt one_ne_zero
  have hc : HasDerivAt (coordCurve u v) (WithLp.toLp 2 ![deriv u s, deriv v s]) s :=
    hasDerivAt_coordCurve hu.hasDerivAt hv.hasDerivAt
  have hcomp := hφd.hasFDerivAt.comp_hasDerivAt s hc
  rwa [ParametricSurface.fderiv_apply_fin_two] at hcomp

/-- **Chain rule for a curve on a surface patch.** For a $C^1$ surface parametrization $\varphi$
and differentiable coordinate curves $u, v$,
$(\varphi \circ (u, v))'(s) = u'(s)\varphi_u + v'(s)\varphi_v$. -/
theorem deriv_comp_surfacePatch {φ : ℝ² → ℝ³} {u v : ℝ → ℝ} {s : ℝ}
    (hφ : ContDiffAt ℝ 1 φ (coordCurve u v s))
    (hu : DifferentiableAt ℝ u s) (hv : DifferentiableAt ℝ v s) :
    deriv (fun t ↦ φ (coordCurve u v t)) s =
      deriv u s • ParametricSurface.paramTangent φ (coordCurve u v s) 0 +
        deriv v s • ParametricSurface.paramTangent φ (coordCurve u v s) 1 :=
  (hasDerivAt_comp_surfacePatch hφ hu hv).deriv

/-- **First fundamental form quadratic speed formula.** For a curve $\gamma(t) =
\varphi(u(t), v(t))$ on a $C^1$ surface patch $\varphi$,
$\|\gamma'(s)\|^2 = E\,u'(s)^2 + 2 F\,u'(s)v'(s) + G\,v'(s)^2$. -/
theorem norm_sq_deriv_comp_surfacePatch {φ : ℝ² → ℝ³} {u v : ℝ → ℝ} {s : ℝ}
    (hφ : ContDiffAt ℝ 1 φ (coordCurve u v s))
    (hu : DifferentiableAt ℝ u s) (hv : DifferentiableAt ℝ v s) :
    ‖deriv (fun t ↦ φ (coordCurve u v t)) s‖ ^ 2 =
      ParametricSurface.firstFundForm φ (coordCurve u v s) 0 0 * deriv u s ^ 2 +
        2 * ParametricSurface.firstFundForm φ (coordCurve u v s) 0 1 * deriv u s * deriv v s +
        ParametricSurface.firstFundForm φ (coordCurve u v s) 1 1 * deriv v s ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, deriv_comp_surfacePatch hφ hu hv,
    inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right,
    ← ParametricSurface.firstFundForm_apply,
    ← ParametricSurface.firstFundForm_apply,
    ← ParametricSurface.firstFundForm_apply,
    ← ParametricSurface.firstFundForm_apply,
    (ParametricSurface.firstFundForm_isSymm φ (coordCurve u v s)).apply 1 0]
  ring

private lemma hasDerivAt_paramTangent_coordCurve {φ : ℝ² → ℝ³} {u v : ℝ → ℝ} {s : ℝ}
    (hφ : ContDiffAt ℝ 2 φ (coordCurve u v s))
    (hu : DifferentiableAt ℝ u s) (hv : DifferentiableAt ℝ v s) (i : Fin 2) :
    HasDerivAt (fun t ↦ ParametricSurface.paramTangent φ (coordCurve u v t) i)
      (deriv u s • ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 0 i +
        deriv v s • ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 1 i) s := by
  let p := coordCurve u v s
  have hF : HasFDerivAt (fun q ↦ ParametricSurface.paramTangent φ q i)
      ((fderiv ℝ (fderiv ℝ φ) p).flip (EuclideanSpace.single i 1)) p := by
    simpa only [ParametricSurface.paramTangent_def] using
      hφ.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single i 1)
  have hc : HasDerivAt (coordCurve u v) (WithLp.toLp 2 ![deriv u s, deriv v s]) s :=
    hasDerivAt_coordCurve hu.hasDerivAt hv.hasDerivAt
  refine (hF.comp_hasDerivAt s hc).congr_deriv ?_
  have hvec : (WithLp.toLp 2 ![deriv u s, deriv v s] : ℝ²) =
      deriv u s • EuclideanSpace.single 0 1 + deriv v s • EuclideanSpace.single 1 1 := by
    ext k
    fin_cases k <;> simp
  change fderiv ℝ (fderiv ℝ φ) p (WithLp.toLp 2 ![deriv u s, deriv v s])
      (EuclideanSpace.single i 1) = _
  rw [hvec, map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply,
    ← ParametricSurface.paramSecondDeriv_eq_fderiv_fderiv hφ 0 i,
    ← ParametricSurface.paramSecondDeriv_eq_fderiv_fderiv hφ 1 i]

/-- **Acceleration formula for a curve on a surface patch.** For a $C^2$ surface
parametrization $\varphi$ and $C^2$ coordinate functions $u, v$,
$(\varphi \circ (u, v))''(s) = u''(s)\varphi_u + v''(s)\varphi_v + u'(s)^2 \varphi_{uu} +
2 u'(s)v'(s) \varphi_{uv} + v'(s)^2 \varphi_{vv}$. -/
theorem secondDeriv_comp_surfacePatch {φ : ℝ² → ℝ³} {u v : ℝ → ℝ} {s : ℝ}
    (hφ : ContDiffAt ℝ 2 φ (coordCurve u v s))
    (hu : ContDiffAt ℝ 2 u s) (hv : ContDiffAt ℝ 2 v s) :
    deriv (deriv (fun t ↦ φ (coordCurve u v t))) s =
      deriv (deriv u) s • ParametricSurface.paramTangent φ (coordCurve u v s) 0 +
        deriv (deriv v) s • ParametricSurface.paramTangent φ (coordCurve u v s) 1 +
        deriv u s ^ 2 • ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 0 0 +
        (2 * deriv u s * deriv v s) •
          ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 0 1 +
        deriv v s ^ 2 • ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 1 1 := by
  have hu_ev : ∀ᶠ t in 𝓝 s, ContDiffAt ℝ 2 u t := hu.eventually (by simp)
  have hv_ev : ∀ᶠ t in 𝓝 s, ContDiffAt ℝ 2 v t := hv.eventually (by simp)
  have hφ_ev : ∀ᶠ t in 𝓝 s, ContDiffAt ℝ 2 φ (coordCurve u v t) :=
    (contDiffAt_coordCurve hu hv).continuousAt.eventually (hφ.eventually (by simp))
  have hd_ev : deriv (fun t ↦ φ (coordCurve u v t)) =ᶠ[𝓝 s]
      fun t ↦ deriv u t • ParametricSurface.paramTangent φ (coordCurve u v t) 0 +
        deriv v t • ParametricSurface.paramTangent φ (coordCurve u v t) 1 := by
    filter_upwards [hφ_ev, hu_ev, hv_ev] with t hφt hut hvt
    exact deriv_comp_surfacePatch (hφt.of_le one_le_two)
      (hut.differentiableAt (by norm_num)) (hvt.differentiableAt (by norm_num))
  have hud : DifferentiableAt ℝ u s := hu.differentiableAt (by norm_num)
  have hvd : DifferentiableAt ℝ v s := hv.differentiableAt (by norm_num)
  have hdu : HasDerivAt (deriv u) (deriv (deriv u) s) s :=
    ((hu.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hdv : HasDerivAt (deriv v) (deriv (deriv v) s) s :=
    ((hv.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hT0 := hasDerivAt_paramTangent_coordCurve hφ hud hvd 0
  have hT1 := hasDerivAt_paramTangent_coordCurve hφ hud hvd 1
  have hsum := (hdu.fun_smul hT0).fun_add (hdv.fun_smul hT1)
  rw [hd_ev.deriv_eq, hsum.deriv, ParametricSurface.paramSecondDeriv_comm hφ 1 0]
  module

/-- Open-patch variant of `secondDeriv_comp_surfacePatch` for a $C^2$ surface parametrization
$\varphi$ on an open set $U \subseteq \mathbb{R}^2$. -/
theorem secondDeriv_comp_surfacePatchOn {φ : ℝ² → ℝ³} {U : Set ℝ²} {u v : ℝ → ℝ} {s : ℝ}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U) (hp : coordCurve u v s ∈ U)
    (hu : ContDiffAt ℝ 2 u s) (hv : ContDiffAt ℝ 2 v s) :
    deriv (deriv (fun t ↦ φ (coordCurve u v t))) s =
      deriv (deriv u) s • ParametricSurface.paramTangent φ (coordCurve u v s) 0 +
        deriv (deriv v) s • ParametricSurface.paramTangent φ (coordCurve u v s) 1 +
        deriv u s ^ 2 • ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 0 0 +
        (2 * deriv u s * deriv v s) •
          ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 0 1 +
        deriv v s ^ 2 • ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 1 1 :=
  secondDeriv_comp_surfacePatch (hφ.contDiffAt (hU.mem_nhds hp)) hu hv

/-- **Unnormalized binormal expansion on a surface patch.** For $\gamma(t) = \varphi(u(t), v(t))$,
expands $\gamma'(s) \times \gamma''(s)$ in terms of the surface normal cross product $\vec{N} =
\varphi_u \times \varphi_v$ and the cross products $\varphi_i \times \varphi_{jk}$. -/
theorem cross3_deriv_secondDeriv_comp_surfacePatch {φ : ℝ² → ℝ³} {u v : ℝ → ℝ} {s : ℝ}
    (hφ : ContDiffAt ℝ 2 φ (coordCurve u v s))
    (hu : ContDiffAt ℝ 2 u s) (hv : ContDiffAt ℝ 2 v s) :
    InnerProductGeometry.cross3
        (deriv (fun t ↦ φ (coordCurve u v t)) s)
        (deriv (deriv (fun t ↦ φ (coordCurve u v t))) s) =
      (deriv u s * deriv (deriv v) s - deriv (deriv u) s * deriv v s) •
          ParametricSurface.normalCross φ (coordCurve u v s) +
        deriv u s ^ 3 •
          InnerProductGeometry.cross3
            (ParametricSurface.paramTangent φ (coordCurve u v s) 0)
            (ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 0 0) +
        (2 * deriv u s ^ 2 * deriv v s) •
          InnerProductGeometry.cross3
            (ParametricSurface.paramTangent φ (coordCurve u v s) 0)
            (ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 0 1) +
        (deriv u s * deriv v s ^ 2) •
          InnerProductGeometry.cross3
            (ParametricSurface.paramTangent φ (coordCurve u v s) 0)
            (ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 1 1) +
        (deriv u s ^ 2 * deriv v s) •
          InnerProductGeometry.cross3
            (ParametricSurface.paramTangent φ (coordCurve u v s) 1)
            (ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 0 0) +
        (2 * deriv u s * deriv v s ^ 2) •
          InnerProductGeometry.cross3
            (ParametricSurface.paramTangent φ (coordCurve u v s) 1)
            (ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 0 1) +
        deriv v s ^ 3 •
          InnerProductGeometry.cross3
            (ParametricSurface.paramTangent φ (coordCurve u v s) 1)
            (ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 1 1) := by
  have hd1 := deriv_comp_surfacePatch (hφ.of_le one_le_two)
    (hu.differentiableAt (by norm_num)) (hv.differentiableAt (by norm_num))
  have hd2 := secondDeriv_comp_surfacePatch hφ hu hv
  have hN :
      InnerProductGeometry.cross3
          (ParametricSurface.paramTangent φ (coordCurve u v s) 0)
          (ParametricSurface.paramTangent φ (coordCurve u v s) 1) =
        ParametricSurface.normalCross φ (coordCurve u v s) :=
    (InnerProductGeometry.cross3_def _ _).trans
      (ParametricSurface.normalCross_def φ (coordCurve u v s)).symm
  have hN' :
      InnerProductGeometry.cross3
          (ParametricSurface.paramTangent φ (coordCurve u v s) 1)
          (ParametricSurface.paramTangent φ (coordCurve u v s) 0) =
        -ParametricSurface.normalCross φ (coordCurve u v s) := by
    rw [InnerProductGeometry.cross3_anticomm, hN]
  rw [hd1, hd2]
  simp only [InnerProductGeometry.cross3_add_left, InnerProductGeometry.cross3_add_right,
    InnerProductGeometry.cross3_smul_left, InnerProductGeometry.cross3_smul_right,
    InnerProductGeometry.cross3_self, smul_zero, add_zero, zero_add, hN, hN']
  module

/-- **Binormal vector of a unit-speed Frenet curve on a surface patch.** Expresses
$\vec{b}(s) = \kappa_\gamma(s)^{-1}(\gamma'(s) \times \gamma''(s))$ in surface coordinates. -/
theorem curveBinormal_comp_surfacePatch {φ : ℝ² → ℝ³} {u v : ℝ → ℝ} {I : Set ℝ} {s : ℝ}
    (hφ : ContDiffAt ℝ 2 φ (coordCurve u v s))
    (hu : ContDiffAt ℝ 2 u s) (hv : ContDiffAt ℝ 2 v s)
    (hfrenet : InnerProductGeometry.IsFrenetCurveOn (fun t ↦ φ (coordCurve u v t)) I)
    (hs : s ∈ I) :
    InnerProductGeometry.curveBinormal (fun t ↦ φ (coordCurve u v t)) s =
      (InnerProductGeometry.frenetCurvature (fun t ↦ φ (coordCurve u v t)) s)⁻¹ •
        ((deriv u s * deriv (deriv v) s - deriv (deriv u) s * deriv v s) •
            ParametricSurface.normalCross φ (coordCurve u v s) +
          deriv u s ^ 3 •
            InnerProductGeometry.cross3
              (ParametricSurface.paramTangent φ (coordCurve u v s) 0)
              (ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 0 0) +
          (2 * deriv u s ^ 2 * deriv v s) •
            InnerProductGeometry.cross3
              (ParametricSurface.paramTangent φ (coordCurve u v s) 0)
              (ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 0 1) +
          (deriv u s * deriv v s ^ 2) •
            InnerProductGeometry.cross3
              (ParametricSurface.paramTangent φ (coordCurve u v s) 0)
              (ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 1 1) +
          (deriv u s ^ 2 * deriv v s) •
            InnerProductGeometry.cross3
              (ParametricSurface.paramTangent φ (coordCurve u v s) 1)
              (ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 0 0) +
          (2 * deriv u s * deriv v s ^ 2) •
            InnerProductGeometry.cross3
              (ParametricSurface.paramTangent φ (coordCurve u v s) 1)
              (ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 0 1) +
          deriv v s ^ 3 •
            InnerProductGeometry.cross3
              (ParametricSurface.paramTangent φ (coordCurve u v s) 1)
              (ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 1 1)) := by
  let γ := fun t ↦ φ (coordCurve u v t)
  have hκ_ne : InnerProductGeometry.frenetCurvature γ s ≠ 0 :=
    (hfrenet.frenetCurvature_pos hs).ne'
  have hcross := InnerProductGeometry.cross3_deriv_deriv_of_unitSpeed (hfrenet.norm_deriv hs)
  have hbin : InnerProductGeometry.curveBinormal γ s =
      (InnerProductGeometry.frenetCurvature γ s)⁻¹ •
        InnerProductGeometry.cross3 (deriv γ s) (deriv (deriv γ) s) := by
    rw [hcross, inv_smul_smul₀ hκ_ne]
  rw [hbin, cross3_deriv_secondDeriv_comp_surfacePatch hφ hu hv]

/-- **Position-vector decomposition of a rectifying curve on a surface patch.** For a unit-speed
Frenet rectifying curve $\gamma(s) = \varphi(u(s), v(s))$, expresses $\gamma(s)$ in terms of
its rectifying coordinates $\lambda_\gamma(s)$ and $\mu_\gamma(s)$ and the coordinate partials
of $\varphi$. -/
theorem rectifyingCurve_comp_surfacePatch_eq {φ : ℝ² → ℝ³} {u v : ℝ → ℝ} {I : Set ℝ} {s : ℝ}
    (hφ : ContDiffAt ℝ 2 φ (coordCurve u v s))
    (hu : ContDiffAt ℝ 2 u s) (hv : ContDiffAt ℝ 2 v s)
    (hfrenet : InnerProductGeometry.IsFrenetCurveOn (fun t ↦ φ (coordCurve u v t)) I)
    (hrect : InnerProductGeometry.IsRectifyingCurveOn (fun t ↦ φ (coordCurve u v t)) I)
    (hs : s ∈ I) :
    φ (coordCurve u v s) =
      InnerProductGeometry.rectifyingTangentCoord (fun t ↦ φ (coordCurve u v t)) s •
          (deriv u s • ParametricSurface.paramTangent φ (coordCurve u v s) 0 +
            deriv v s • ParametricSurface.paramTangent φ (coordCurve u v s) 1) +
        (InnerProductGeometry.rectifyingBinormalCoord (fun t ↦ φ (coordCurve u v t)) s /
            InnerProductGeometry.frenetCurvature (fun t ↦ φ (coordCurve u v t)) s) •
          ((deriv u s * deriv (deriv v) s - deriv (deriv u) s * deriv v s) •
              ParametricSurface.normalCross φ (coordCurve u v s) +
            deriv u s ^ 3 •
              InnerProductGeometry.cross3
                (ParametricSurface.paramTangent φ (coordCurve u v s) 0)
                (ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 0 0) +
            (2 * deriv u s ^ 2 * deriv v s) •
              InnerProductGeometry.cross3
                (ParametricSurface.paramTangent φ (coordCurve u v s) 0)
                (ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 0 1) +
            (deriv u s * deriv v s ^ 2) •
              InnerProductGeometry.cross3
                (ParametricSurface.paramTangent φ (coordCurve u v s) 0)
                (ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 1 1) +
            (deriv u s ^ 2 * deriv v s) •
              InnerProductGeometry.cross3
                (ParametricSurface.paramTangent φ (coordCurve u v s) 1)
                (ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 0 0) +
            (2 * deriv u s * deriv v s ^ 2) •
              InnerProductGeometry.cross3
                (ParametricSurface.paramTangent φ (coordCurve u v s) 1)
                (ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 0 1) +
            deriv v s ^ 3 •
              InnerProductGeometry.cross3
                (ParametricSurface.paramTangent φ (coordCurve u v s) 1)
                (ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 1 1)) := by
  let γ := fun t ↦ φ (coordCurve u v t)
  obtain ⟨lam, mu, hdecomp⟩ := hrect s hs
  obtain ⟨rfl, rfl⟩ :=
    InnerProductGeometry.eq_rectifyingTangentCoord_smul_add_rectifyingBinormalCoord
      (hfrenet.deriv_ne_zero hs) (hfrenet.curveNormalAccel_ne_zero hs) hdecomp
  have ht : InnerProductGeometry.curveTangent γ s =
      deriv u s • ParametricSurface.paramTangent φ (coordCurve u v s) 0 +
        deriv v s • ParametricSurface.paramTangent φ (coordCurve u v s) 1 := by
    rw [InnerProductGeometry.curveTangent_def, hfrenet.norm_deriv hs, inv_one, one_smul]
    exact deriv_comp_surfacePatch (hφ.of_le one_le_two)
      (hu.differentiableAt (by norm_num)) (hv.differentiableAt (by norm_num))
  have hb := curveBinormal_comp_surfacePatch hφ hu hv hfrenet hs
  change (fun t ↦ φ (coordCurve u v t)) s = _
  rw [hdecomp, ht, hb, smul_smul, div_eq_mul_inv]

/-- **Normal cross-product component of a rectifying curve on a surface patch.** Expresses
$\langle \gamma(s), \vec{N} \rangle$ where $\vec{N} = \varphi_u \times \varphi_v$ in terms of
the first fundamental form coefficients $E, F, G$ and the inner products $\varphi_{ij} \cdot
\varphi_k$. -/
theorem inner_rectifyingCurve_normalCross {φ : ℝ² → ℝ³} {u v : ℝ → ℝ} {I : Set ℝ} {s : ℝ}
    (hφ : ContDiffAt ℝ 2 φ (coordCurve u v s))
    (hu : ContDiffAt ℝ 2 u s) (hv : ContDiffAt ℝ 2 v s)
    (hfrenet : InnerProductGeometry.IsFrenetCurveOn (fun t ↦ φ (coordCurve u v t)) I)
    (hrect : InnerProductGeometry.IsRectifyingCurveOn (fun t ↦ φ (coordCurve u v t)) I)
    (hs : s ∈ I) :
    ⟪φ (coordCurve u v s), ParametricSurface.normalCross φ (coordCurve u v s)⟫ =
      (InnerProductGeometry.rectifyingBinormalCoord (fun t ↦ φ (coordCurve u v t)) s /
          InnerProductGeometry.frenetCurvature (fun t ↦ φ (coordCurve u v t)) s) *
        ((deriv u s * deriv (deriv v) s - deriv (deriv u) s * deriv v s) *
            (ParametricSurface.firstFundForm φ (coordCurve u v s) 0 0 *
                ParametricSurface.firstFundForm φ (coordCurve u v s) 1 1 -
              ParametricSurface.firstFundForm φ (coordCurve u v s) 0 1 ^ 2) +
          deriv u s ^ 3 *
            (ParametricSurface.firstFundForm φ (coordCurve u v s) 0 0 *
                ⟪ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 0 0,
                  ParametricSurface.paramTangent φ (coordCurve u v s) 1⟫ -
              ParametricSurface.firstFundForm φ (coordCurve u v s) 0 1 *
                ⟪ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 0 0,
                  ParametricSurface.paramTangent φ (coordCurve u v s) 0⟫) +
          2 * deriv u s ^ 2 * deriv v s *
            (ParametricSurface.firstFundForm φ (coordCurve u v s) 0 0 *
                ⟪ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 0 1,
                  ParametricSurface.paramTangent φ (coordCurve u v s) 1⟫ -
              ParametricSurface.firstFundForm φ (coordCurve u v s) 0 1 *
                ⟪ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 0 1,
                  ParametricSurface.paramTangent φ (coordCurve u v s) 0⟫) +
          deriv u s * deriv v s ^ 2 *
            (ParametricSurface.firstFundForm φ (coordCurve u v s) 0 0 *
                ⟪ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 1 1,
                  ParametricSurface.paramTangent φ (coordCurve u v s) 1⟫ -
              ParametricSurface.firstFundForm φ (coordCurve u v s) 0 1 *
                ⟪ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 1 1,
                  ParametricSurface.paramTangent φ (coordCurve u v s) 0⟫) +
          deriv u s ^ 2 * deriv v s *
            (ParametricSurface.firstFundForm φ (coordCurve u v s) 0 1 *
                ⟪ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 0 0,
                  ParametricSurface.paramTangent φ (coordCurve u v s) 1⟫ -
              ParametricSurface.firstFundForm φ (coordCurve u v s) 1 1 *
                ⟪ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 0 0,
                  ParametricSurface.paramTangent φ (coordCurve u v s) 0⟫) +
          2 * deriv u s * deriv v s ^ 2 *
            (ParametricSurface.firstFundForm φ (coordCurve u v s) 0 1 *
                ⟪ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 0 1,
                  ParametricSurface.paramTangent φ (coordCurve u v s) 1⟫ -
              ParametricSurface.firstFundForm φ (coordCurve u v s) 1 1 *
                ⟪ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 0 1,
                  ParametricSurface.paramTangent φ (coordCurve u v s) 0⟫) +
          deriv v s ^ 3 *
            (ParametricSurface.firstFundForm φ (coordCurve u v s) 0 1 *
                ⟪ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 1 1,
                  ParametricSurface.paramTangent φ (coordCurve u v s) 1⟫ -
              ParametricSurface.firstFundForm φ (coordCurve u v s) 1 1 *
                ⟪ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 1 1,
                  ParametricSurface.paramTangent φ (coordCurve u v s) 0⟫)) := by
  let p := coordCurve u v s
  let T0 := ParametricSurface.paramTangent φ p 0
  let T1 := ParametricSurface.paramTangent φ p 1
  let N := ParametricSurface.normalCross φ p
  have hN_def : N = InnerProductGeometry.cross3 T0 T1 :=
    (ParametricSurface.normalCross_def φ p).trans (InnerProductGeometry.cross3_def _ _).symm
  have hNN : ⟪N, N⟫ =
      ParametricSurface.firstFundForm φ p 0 0 * ParametricSurface.firstFundForm φ p 1 1 -
        ParametricSurface.firstFundForm φ p 0 1 ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← ParametricSurface.firstFundForm_det_eq_norm_sq_normalCross,
      Matrix.det_fin_two, (ParametricSurface.firstFundForm_isSymm φ p).apply 0 1]
    ring
  have h0_cross : ∀ S : ℝ³,
      ⟪InnerProductGeometry.cross3 T0 S, N⟫ =
        ParametricSurface.firstFundForm φ p 0 0 * ⟪S, T1⟫ -
          ParametricSurface.firstFundForm φ p 0 1 * ⟪S, T0⟫ := fun S ↦ by
    rw [hN_def, InnerProductGeometry.inner_cross3_cross3,
      ParametricSurface.firstFundForm_apply, ParametricSurface.firstFundForm_apply]
  have h1_cross : ∀ S : ℝ³,
      ⟪InnerProductGeometry.cross3 T1 S, N⟫ =
        ParametricSurface.firstFundForm φ p 0 1 * ⟪S, T1⟫ -
          ParametricSurface.firstFundForm φ p 1 1 * ⟪S, T0⟫ := fun S ↦ by
    rw [hN_def, InnerProductGeometry.inner_cross3_cross3,
      ← ParametricSurface.firstFundForm_apply, ← ParametricSurface.firstFundForm_apply,
      (ParametricSurface.firstFundForm_isSymm φ p).apply 1 0]
  rw [rectifyingCurve_comp_surfacePatch_eq hφ hu hv hfrenet hrect hs]
  simp only [inner_add_left, real_inner_smul_left,
    ParametricSurface.inner_paramTangent_normalCross_zero, mul_zero, add_zero, zero_add]
  change (InnerProductGeometry.rectifyingBinormalCoord (fun t ↦ φ (coordCurve u v t)) s /
      InnerProductGeometry.frenetCurvature (fun t ↦ φ (coordCurve u v t)) s) *
    ((deriv u s * deriv (deriv v) s - deriv (deriv u) s * deriv v s) * ⟪N, N⟫ +
      deriv u s ^ 3 * ⟪InnerProductGeometry.cross3 T0 (ParametricSurface.paramSecondDeriv φ p 0 0),
        N⟫ +
      2 * deriv u s ^ 2 * deriv v s *
        ⟪InnerProductGeometry.cross3 T0 (ParametricSurface.paramSecondDeriv φ p 0 1), N⟫ +
      deriv u s * deriv v s ^ 2 *
        ⟪InnerProductGeometry.cross3 T0 (ParametricSurface.paramSecondDeriv φ p 1 1), N⟫ +
      deriv u s ^ 2 * deriv v s *
        ⟪InnerProductGeometry.cross3 T1 (ParametricSurface.paramSecondDeriv φ p 0 0), N⟫ +
      2 * deriv u s * deriv v s ^ 2 *
        ⟪InnerProductGeometry.cross3 T1 (ParametricSurface.paramSecondDeriv φ p 0 1), N⟫ +
      deriv v s ^ 3 *
        ⟪InnerProductGeometry.cross3 T1 (ParametricSurface.paramSecondDeriv φ p 1 1), N⟫) = _
  rw [hNN, h0_cross, h0_cross, h0_cross, h1_cross, h1_cross, h1_cross]

/-- **Unit-normal component of a rectifying curve on a surface patch.** Divides
`inner_rectifyingCurve_normalCross` by $\|\vec{N}\| = \sqrt{EG - F^2}$ to express
$\langle \gamma(s), \vec{N}_{\mathrm{unit}} \rangle$. -/
theorem inner_rectifyingCurve_unitNormal {φ : ℝ² → ℝ³} {u v : ℝ → ℝ} {I : Set ℝ} {s : ℝ}
    (hφ : ContDiffAt ℝ 2 φ (coordCurve u v s))
    (hu : ContDiffAt ℝ 2 u s) (hv : ContDiffAt ℝ 2 v s)
    (hfrenet : InnerProductGeometry.IsFrenetCurveOn (fun t ↦ φ (coordCurve u v t)) I)
    (hrect : InnerProductGeometry.IsRectifyingCurveOn (fun t ↦ φ (coordCurve u v t)) I)
    (hs : s ∈ I) :
    ⟪φ (coordCurve u v s), ParametricSurface.unitNormal φ (coordCurve u v s)⟫ =
      (InnerProductGeometry.rectifyingBinormalCoord (fun t ↦ φ (coordCurve u v t)) s /
          (InnerProductGeometry.frenetCurvature (fun t ↦ φ (coordCurve u v t)) s *
            √(ParametricSurface.firstFundForm φ (coordCurve u v s) 0 0 *
                ParametricSurface.firstFundForm φ (coordCurve u v s) 1 1 -
              ParametricSurface.firstFundForm φ (coordCurve u v s) 0 1 ^ 2))) *
        ((deriv u s * deriv (deriv v) s - deriv (deriv u) s * deriv v s) *
            (ParametricSurface.firstFundForm φ (coordCurve u v s) 0 0 *
                ParametricSurface.firstFundForm φ (coordCurve u v s) 1 1 -
              ParametricSurface.firstFundForm φ (coordCurve u v s) 0 1 ^ 2) +
          deriv u s ^ 3 *
            (ParametricSurface.firstFundForm φ (coordCurve u v s) 0 0 *
                ⟪ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 0 0,
                  ParametricSurface.paramTangent φ (coordCurve u v s) 1⟫ -
              ParametricSurface.firstFundForm φ (coordCurve u v s) 0 1 *
                ⟪ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 0 0,
                  ParametricSurface.paramTangent φ (coordCurve u v s) 0⟫) +
          2 * deriv u s ^ 2 * deriv v s *
            (ParametricSurface.firstFundForm φ (coordCurve u v s) 0 0 *
                ⟪ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 0 1,
                  ParametricSurface.paramTangent φ (coordCurve u v s) 1⟫ -
              ParametricSurface.firstFundForm φ (coordCurve u v s) 0 1 *
                ⟪ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 0 1,
                  ParametricSurface.paramTangent φ (coordCurve u v s) 0⟫) +
          deriv u s * deriv v s ^ 2 *
            (ParametricSurface.firstFundForm φ (coordCurve u v s) 0 0 *
                ⟪ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 1 1,
                  ParametricSurface.paramTangent φ (coordCurve u v s) 1⟫ -
              ParametricSurface.firstFundForm φ (coordCurve u v s) 0 1 *
                ⟪ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 1 1,
                  ParametricSurface.paramTangent φ (coordCurve u v s) 0⟫) +
          deriv u s ^ 2 * deriv v s *
            (ParametricSurface.firstFundForm φ (coordCurve u v s) 0 1 *
                ⟪ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 0 0,
                  ParametricSurface.paramTangent φ (coordCurve u v s) 1⟫ -
              ParametricSurface.firstFundForm φ (coordCurve u v s) 1 1 *
                ⟪ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 0 0,
                  ParametricSurface.paramTangent φ (coordCurve u v s) 0⟫) +
          2 * deriv u s * deriv v s ^ 2 *
            (ParametricSurface.firstFundForm φ (coordCurve u v s) 0 1 *
                ⟪ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 0 1,
                  ParametricSurface.paramTangent φ (coordCurve u v s) 1⟫ -
              ParametricSurface.firstFundForm φ (coordCurve u v s) 1 1 *
                ⟪ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 0 1,
                  ParametricSurface.paramTangent φ (coordCurve u v s) 0⟫) +
          deriv v s ^ 3 *
            (ParametricSurface.firstFundForm φ (coordCurve u v s) 0 1 *
                ⟪ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 1 1,
                  ParametricSurface.paramTangent φ (coordCurve u v s) 1⟫ -
              ParametricSurface.firstFundForm φ (coordCurve u v s) 1 1 *
                ⟪ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 1 1,
                  ParametricSurface.paramTangent φ (coordCurve u v s) 0⟫)) := by
  let p := coordCurve u v s
  have hnorm : ‖ParametricSurface.normalCross φ p‖ =
      √(ParametricSurface.firstFundForm φ p 0 0 * ParametricSurface.firstFundForm φ p 1 1 -
        ParametricSurface.firstFundForm φ p 0 1 ^ 2) := by
    rw [ParametricSurface.norm_normalCross_eq_sqrt_det, Matrix.det_fin_two,
      (ParametricSurface.firstFundForm_isSymm φ p).apply 0 1]
    ring_nf
  rw [ParametricSurface.unitNormal_def, real_inner_smul_right,
    inner_rectifyingCurve_normalCross hφ hu hv hfrenet hrect hs, hnorm]
  ring

/-- **Coordinate characterization of rectifying curves on a surface patch.** Along a unit-speed
Frenet curve $\gamma(s) = \varphi(u(s), v(s))$ with $C^2$ patch $\varphi$ and $C^2$ coordinate
functions $u, v$ on $I \subseteq \mathbb{R}$, $\gamma$ is a rectifying curve on $I$ if and only
if at every $s \in I$, $\gamma(s)$ admits the surface-coordinate rectifying decomposition. -/
theorem rectifyingCurve_comp_surfacePatch_iff {φ : ℝ² → ℝ³} {u v : ℝ → ℝ} {I : Set ℝ}
    (hφ : ∀ s ∈ I, ContDiffAt ℝ 2 φ (coordCurve u v s))
    (hu : ∀ s ∈ I, ContDiffAt ℝ 2 u s) (hv : ∀ s ∈ I, ContDiffAt ℝ 2 v s)
    (hfrenet : InnerProductGeometry.IsFrenetCurveOn (fun t ↦ φ (coordCurve u v t)) I) :
    InnerProductGeometry.IsRectifyingCurveOn (fun t ↦ φ (coordCurve u v t)) I ↔
      ∀ s ∈ I, ∃ lam mu : ℝ,
        φ (coordCurve u v s) =
          lam • (deriv u s • ParametricSurface.paramTangent φ (coordCurve u v s) 0 +
              deriv v s • ParametricSurface.paramTangent φ (coordCurve u v s) 1) +
            (mu / InnerProductGeometry.frenetCurvature (fun t ↦ φ (coordCurve u v t)) s) •
              ((deriv u s * deriv (deriv v) s - deriv (deriv u) s * deriv v s) •
                  ParametricSurface.normalCross φ (coordCurve u v s) +
                deriv u s ^ 3 •
                  InnerProductGeometry.cross3
                    (ParametricSurface.paramTangent φ (coordCurve u v s) 0)
                    (ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 0 0) +
                (2 * deriv u s ^ 2 * deriv v s) •
                  InnerProductGeometry.cross3
                    (ParametricSurface.paramTangent φ (coordCurve u v s) 0)
                    (ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 0 1) +
                (deriv u s * deriv v s ^ 2) •
                  InnerProductGeometry.cross3
                    (ParametricSurface.paramTangent φ (coordCurve u v s) 0)
                    (ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 1 1) +
                (deriv u s ^ 2 * deriv v s) •
                  InnerProductGeometry.cross3
                    (ParametricSurface.paramTangent φ (coordCurve u v s) 1)
                    (ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 0 0) +
                (2 * deriv u s * deriv v s ^ 2) •
                  InnerProductGeometry.cross3
                    (ParametricSurface.paramTangent φ (coordCurve u v s) 1)
                    (ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 0 1) +
                deriv v s ^ 3 •
                  InnerProductGeometry.cross3
                    (ParametricSurface.paramTangent φ (coordCurve u v s) 1)
                    (ParametricSurface.paramSecondDeriv φ (coordCurve u v s) 1 1)) := by
  refine ⟨fun hrect s hs ↦
    ⟨InnerProductGeometry.rectifyingTangentCoord (fun t ↦ φ (coordCurve u v t)) s,
      InnerProductGeometry.rectifyingBinormalCoord (fun t ↦ φ (coordCurve u v t)) s,
      rectifyingCurve_comp_surfacePatch_eq (hφ s hs) (hu s hs) (hv s hs) hfrenet hrect hs⟩,
    fun hcoord s hs ↦ ?_⟩
  rcases hcoord s hs with ⟨lam, mu, hdecomp⟩
  refine ⟨lam, mu, ?_⟩
  let γ := fun t ↦ φ (coordCurve u v t)
  have ht : InnerProductGeometry.curveTangent γ s =
      deriv u s • ParametricSurface.paramTangent φ (coordCurve u v s) 0 +
        deriv v s • ParametricSurface.paramTangent φ (coordCurve u v s) 1 := by
    rw [InnerProductGeometry.curveTangent_def, hfrenet.norm_deriv hs, inv_one, one_smul]
    exact deriv_comp_surfacePatch ((hφ s hs).of_le one_le_two)
      ((hu s hs).differentiableAt (by norm_num)) ((hv s hs).differentiableAt (by norm_num))
  have hb := curveBinormal_comp_surfacePatch (hφ s hs) (hu s hs) (hv s hs) hfrenet hs
  change (fun t ↦ φ (coordCurve u v t)) s = _
  rw [ht, hb, smul_smul, ← div_eq_mul_inv]
  exact hdecomp

end CurveOnPatchCalculus

/-! ### Non-vacuity witnesses on regular surface patches -/

section Witnesses

private noncomputable def cylinderPatch (p : ℝ²) : ℝ³ :=
  WithLp.toLp 2 ![Real.cos (p 0), Real.sin (p 0), p 1]

private def flatPlanePatch (p : ℝ²) : ℝ³ :=
  WithLp.toLp 2 ![p 0, p 1, 0]

private lemma contDiff_cylinderPatch : ContDiff ℝ 3 cylinderPatch := by
  refine contDiff_euclidean.mpr fun i ↦ ?_
  fin_cases i
  · exact Real.contDiff_cos.comp
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).contDiff
  · exact Real.contDiff_sin.comp
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).contDiff
  · exact (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).contDiff

private lemma contDiff_flatPlanePatch : ContDiff ℝ 3 flatPlanePatch := by
  refine contDiff_euclidean.mpr fun i ↦ ?_
  fin_cases i
  · exact (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).contDiff
  · exact (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).contDiff
  · exact contDiff_const

private lemma fderiv_cylinderPatch (p : ℝ²) :
    fderiv ℝ cylinderPatch p =
      (-Real.sin (p 0) • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
          (EuclideanSpace.single (0 : Fin 3) 1) +
        (Real.cos (p 0) • PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
          (EuclideanSpace.single (1 : Fin 3) 1) +
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight
          (EuclideanSpace.single (2 : Fin 3) 1) := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hfun : cylinderPatch =
      fun q ↦ Real.cos (P0 q) • e0 + Real.sin (P0 q) • e1 + P1 q • e2 := by
    funext q
    ext k
    fin_cases k <;> simp [cylinderPatch, P0, P1, e0, e1, e2]
  have h0 := ((Real.hasDerivAt_cos (P0 p)).comp_hasFDerivAt p
    (P0.hasFDerivAt (x := p))).smul_const e0
  have h1 := ((Real.hasDerivAt_sin (P0 p)).comp_hasFDerivAt p
    (P0.hasFDerivAt (x := p))).smul_const e1
  have h2 := (P1.hasFDerivAt (x := p)).smul_const e2
  dsimp only [Function.comp_def] at h0 h1
  rw [hfun]
  exact ((h0.fun_add h1).fun_add h2).fderiv

private lemma fderiv_flatPlanePatch (p : ℝ²) :
    fderiv ℝ flatPlanePatch p =
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
          (EuclideanSpace.single (0 : Fin 3) 1) +
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight
          (EuclideanSpace.single (1 : Fin 3) 1) := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  have hfun : flatPlanePatch = fun q ↦ P0 q • e0 + P1 q • e1 := by
    funext q
    ext k
    fin_cases k <;> simp [flatPlanePatch, P0, P1, e0, e1]
  rw [hfun]
  exact (((P0.hasFDerivAt (x := p)).smul_const e0).fun_add
    ((P1.hasFDerivAt (x := p)).smul_const e1)).fderiv

private lemma firstFundForm_cylinderPatch (p : ℝ²) :
    ParametricSurface.firstFundForm cylinderPatch p = 1 := by
  have hT0 : ParametricSurface.paramTangent cylinderPatch p 0 =
      WithLp.toLp 2 ![-Real.sin (p 0), Real.cos (p 0), 0] := by
    ext k
    rw [ParametricSurface.paramTangent_def, fderiv_cylinderPatch]
    fin_cases k <;> simp
  have hT1 : ParametricSurface.paramTangent cylinderPatch p 1 =
      WithLp.toLp 2 ![0, 0, 1] := by
    ext k
    rw [ParametricSurface.paramTangent_def, fderiv_cylinderPatch]
    fin_cases k <;> simp
  ext i j
  rw [ParametricSurface.firstFundForm_apply]
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one]
     try rw [hT0]
     try rw [hT1]
     rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.vec3_dotProduct]
     simp)
  linear_combination Real.sin_sq_add_cos_sq (p 0)

private lemma firstFundForm_flatPlanePatch (p : ℝ²) :
    ParametricSurface.firstFundForm flatPlanePatch p = 1 := by
  have hT0 : ParametricSurface.paramTangent flatPlanePatch p 0 =
      WithLp.toLp 2 ![1, 0, 0] := by
    ext k
    rw [ParametricSurface.paramTangent_def, fderiv_flatPlanePatch]
    fin_cases k <;> simp
  have hT1 : ParametricSurface.paramTangent flatPlanePatch p 1 =
      WithLp.toLp 2 ![0, 1, 0] := by
    ext k
    rw [ParametricSurface.paramTangent_def, fderiv_flatPlanePatch]
    fin_cases k <;> simp
  ext i j
  rw [ParametricSurface.firstFundForm_apply]
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one]
     try rw [hT0]
     try rw [hT1]
     rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.vec3_dotProduct]
     simp)

private lemma isRegularSurfacePatchOn_cylinderPatch :
    IsRegularSurfacePatchOn cylinderPatch univ := by
  refine ⟨isOpen_univ, contDiff_cylinderPatch.contDiffOn, fun p _ ↦ ?_⟩
  rw [← ParametricSurface.firstFundForm_posDef_iff_normalCross_ne_zero,
    firstFundForm_cylinderPatch]
  exact Matrix.PosDef.one

private lemma isRegularSurfacePatchOn_flatPlanePatch :
    IsRegularSurfacePatchOn flatPlanePatch univ := by
  refine ⟨isOpen_univ, contDiff_flatPlanePatch.contDiffOn, fun p _ ↦ ?_⟩
  rw [← ParametricSurface.firstFundForm_posDef_iff_normalCross_ne_zero,
    firstFundForm_flatPlanePatch]
  exact Matrix.PosDef.one

/-- **Non-vacuity witness for surface isometries.** The circular cylinder patch and flat plane
patch are regular surface patches on $\mathbb{R}^2$ that are isometric on $\mathbb{R}^2$. -/
theorem exists_isSurfaceIsometryOn_regularPatches :
    ∃ φ barPhi : ℝ² → ℝ³,
      IsRegularSurfacePatchOn φ univ ∧ IsRegularSurfacePatchOn barPhi univ ∧
        IsSurfaceIsometryOn φ barPhi univ := by
  refine ⟨cylinderPatch, flatPlanePatch, isRegularSurfacePatchOn_cylinderPatch,
    isRegularSurfacePatchOn_flatPlanePatch, ?_⟩
  rw [isSurfaceIsometryOn_iff_firstFundForm_eq isOpen_univ
    (contDiff_cylinderPatch.contDiffOn.of_le (by norm_num))
    (contDiff_flatPlanePatch.contDiffOn.of_le (by norm_num))]
  intro p _
  rw [firstFundForm_flatPlanePatch, firstFundForm_cylinderPatch]

/-- **Non-vacuity witness for rectifying curves on regular surface patches.** Exhibits a regular
surface patch $\varphi$ (the unit circular cylinder) and $C^3$ coordinate functions $u, v$ whose
composition is a unit-speed Frenet rectifying curve on all of $\mathbb{R}$. -/
theorem exists_rectifyingCurve_on_regularSurfacePatch :
    ∃ (φ : ℝ² → ℝ³) (u v : ℝ → ℝ),
      IsRegularSurfacePatchOn φ univ ∧ ContDiff ℝ 3 u ∧ ContDiff ℝ 3 v ∧
        InnerProductGeometry.IsFrenetCurveOn (fun t ↦ φ (coordCurve u v t)) univ ∧
        InnerProductGeometry.IsRectifyingCurveOn (fun t ↦ φ (coordCurve u v t)) univ := by
  let u : ℝ → ℝ := fun s ↦ √2 * Real.arsinh (s / √2)
  let v : ℝ → ℝ := fun s ↦ √(s ^ 2 + 2)
  have hcomp : (fun t ↦ cylinderPatch (coordCurve u v t)) =
      InnerProductGeometry.cylindricalRectifyingCurve 1 := by
    ext t i
    rw [InnerProductGeometry.cylindricalRectifyingCurve_def]
    fin_cases i <;> simp [cylinderPatch, coordCurve, u, v]
  refine ⟨cylinderPatch, u, v, isRegularSurfacePatchOn_cylinderPatch,
    contDiff_const.mul (Real.contDiff_arsinh.comp (contDiff_id.div_const √2)),
    ((contDiff_id.pow 2).add contDiff_const).sqrt fun s ↦ by positivity, ?_, ?_⟩
  · rw [hcomp]
    exact InnerProductGeometry.isFrenetCurveOn_cylindricalRectifyingCurve one_ne_zero
  · rw [hcomp]
    exact InnerProductGeometry.isRectifyingCurveOn_cylindricalRectifyingCurve one_ne_zero

/-- **Non-vacuity witness for rigid-motion non-invariance of rectifying curves.** Exhibits a
rectifying curve $\gamma$, an orthogonal transformation $R$, and a translation vector $v$ such
that $t \mapsto R(\gamma(t)) + v$ fails to be a rectifying curve. -/
theorem exists_not_isRectifyingCurveOn_rigidMotion :
    ∃ (γ : ℝ → ℝ³) (R : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (v : ℝ³),
      ¬ InnerProductGeometry.IsRectifyingCurveOn (fun t ↦ R (γ t) + v) univ := by
  let γ := InnerProductGeometry.cylindricalRectifyingCurve 1
  have hfrenet := InnerProductGeometry.isFrenetCurveOn_cylindricalRectifyingCurve one_ne_zero
  have hrect := InnerProductGeometry.isRectifyingCurveOn_cylindricalRectifyingCurve one_ne_zero
  have hreg : deriv γ 0 ≠ 0 := hfrenet.deriv_ne_zero (mem_univ 0)
  have hacc : InnerProductGeometry.curveNormalAccel γ 0 ≠ 0 :=
    hfrenet.curveNormalAccel_ne_zero (mem_univ 0)
  have hperp : ⟪γ 0, InnerProductGeometry.principalNormal γ 0⟫ = 0 :=
    (InnerProductGeometry.isRectifyingCurveOn_iff_inner_principalNormal_eq_zero
      (fun t ht ↦ hfrenet.deriv_ne_zero ht)
      (fun t ht ↦ hfrenet.curveNormalAccel_ne_zero ht)).mp hrect 0 (mem_univ 0)
  refine ⟨γ, LinearIsometryEquiv.refl ℝ ℝ³, InnerProductGeometry.principalNormal γ 0,
    not_isRectifyingCurveOn_rigidMotion (mem_univ 0) hreg hacc hperp
      (LinearIsometryEquiv.refl ℝ ℝ³) ?_⟩
  simp [InnerProductGeometry.norm_principalNormal hacc]

end Witnesses

end Papers.arxiv_1808_03270
