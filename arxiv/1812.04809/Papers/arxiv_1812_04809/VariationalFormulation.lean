module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yerlan Amanbek, Mary F. Wheeler, "A priori
   error analysis for transient problems using Enhanced Velocity approach in the discrete-time
   setting", arXiv:1812.04809v1 (2018-12-12), https://arxiv.org/abs/1812.04809, DOI:
   https://doi.org/10.1016/j.cam.2019.05.009. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.EnhancedVelocity.Permeability
public import PaperLib.NumericalAnalysis.FiniteElement.EnhancedVelocity.Projection
public import Papers.arxiv_1812_04809.TimeDiscretization

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Strong, Semi-Discrete, and Fully Discrete Enhanced Velocity Formulations

This module formalizes Sections 2.1, 2.2, 3.1, 3.3, and the discrete error equations of Section 3.4
of Amanbek and Wheeler (`arXiv:1812.04809v1`):

- Slightly compressible fluid density relation `ρ = ρ_ref exp(C_f (p - p_ref))`, its linear Taylor
  approximation `ρ_lin = ρ_ref (1 + C_f (p - p_ref))`, and the linearized accumulation identity
  `∂(φ ρ_lin)/∂t = φ C₁ ∂p/∂t` (`C₁ = C_f ρ_ref`, Section 2.1, Equation `(2)`).
- Strong transient Darcy flow problem (Equations `(6)`–`(9)`):
  `u = -K ∇p`, `∂p/∂t + ∇ · u = f` in `Ω × [0, T]`, `p = g` on `∂Ω × [0, T]`, `p(·, 0) = p₀`.
- Derivation of the continuous weak flux equation (Equation `(11)`) via the global discrete
  Gauss–Green identity, continuous time-derivative `W_h`-orthogonality of the pressure projection
  error (Section 3.1 Lemma, Equation `(25)`), and discrete difference-quotient orthogonality used
  in Theorem 1's proof (Section 3.4, lines 510–513).
- Fully discrete `θ`-weighted Enhanced Velocity Mixed Finite Element scheme (Eqs. `(36)`–`(38)`)
  covering Backward Euler (`θ = 1`) and Crank–Nicolson (`θ = 0`), together with the exact discrete
  error equations (Equations `(42)`–`(43)`).

## Source correspondence

- Amanbek and Wheeler (`arXiv:1812.04809v1`, Sections 2.1–2.2, lines 178–249; Sections 3.1,
  3.3–3.4, lines 254–361, 425–490).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_1812_04809

open FiniteElement PaperLib.FiniteElement

/-- Ambient spatial coordinate space `ℝ^{n+1}` for `arXiv:1812.04809v1`. -/
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-! ### 1. Slightly Compressible Fluid Density Linearization (Section 2.1, Eq. `(2)`) -/

/-- Exponential density law `ρ(p) = ρ_ref exp(C_f (p - p_ref))` for a slightly compressible fluid
(`arXiv:1812.04809v1`, Section 2.1, line 186). -/
def fluidDensity (ρ_ref C_f p_ref p : ℝ) : ℝ :=
  ρ_ref * Real.exp (C_f * (p - p_ref))

/-- Linearized Taylor density `ρ_lin(p) = ρ_ref (1 + C_f (p - p_ref))`
(`arXiv:1812.04809v1`, Section 2.1, line 186). -/
def linearizedFluidDensity (ρ_ref C_f p_ref p : ℝ) : ℝ :=
  ρ_ref * (1 + C_f * (p - p_ref))

/-- Linearized slightly compressible accumulation identity (`arXiv:1812.04809v1`, Eq. `(2)`):
`d/dt (φ ρ_lin(p(t))) = φ (C_f ρ_ref) dp/dt` for time-invariant porosity `φ`. -/
theorem deriv_linearizedFluidDensity (φ ρ_ref C_f p_ref : ℝ) {p : ℝ → ℝ} {t : ℝ}
    (hp : DifferentiableAt ℝ p t) :
    deriv (fun s ↦ φ * linearizedFluidDensity ρ_ref C_f p_ref (p s)) t =
      φ * (C_f * ρ_ref) * deriv p t := by
  have hlin : (fun s ↦ φ * linearizedFluidDensity ρ_ref C_f p_ref (p s)) =
      fun s ↦ (φ * (C_f * ρ_ref)) * p s + φ * ρ_ref * (1 - C_f * p_ref) := by
    ext s
    unfold linearizedFluidDensity
    ring
  rw [hlin, deriv_add_const, deriv_const_mul _ hp]

/-! ### 2. Strong Transient Darcy Problem (Eqs. `(6)`–`(9)`) -/

/-- Strong transient single-phase Darcy flow problem on a rectangular multiblock mesh
(`arXiv:1812.04809v1`, Equations `(6)`–`(9)`). -/
structure StrongTransientProblem {n : ℕ} {Ω : Opens (Vec n)}
    (mesh : EnhancedMesh n Ω) (K : PermeabilityTensor n Ω) (T : ℝ) where
  /-- True pressure `p(t, x)`. -/
  p : ℝ → Vec n → ℝ
  /-- True Darcy velocity `u(t, x)`. -/
  u : ℝ → Vec n → Vec n
  /-- Distributed source/sink forcing `f(t, x)`. -/
  f : ℝ → Vec n → ℝ
  /-- Dirichlet boundary pressure `g(t, x)`. -/
  g : ℝ → Vec n → ℝ
  /-- Initial pressure field `p₀(x)`. -/
  p₀ : Vec n → ℝ
  /-- Piecewise-`C^1` spatial regularity of `p(t, ·)` on `mesh` for all `t ∈ [0, T]`. -/
  p_piecewiseC1 : ∀ t ∈ Icc 0 T, IsPiecewiseC1OnMesh mesh (p t)
  /-- Piecewise-`C^1` spatial regularity of `∂_t p(t, ·)` on `mesh` for all `t ∈ [0, T]`. -/
  pt_piecewiseC1 : ∀ t ∈ Icc 0 T, IsPiecewiseC1OnMesh mesh (fun x ↦ deriv (fun s ↦ p s x) t)
  /-- Piecewise-`C^1` spatial regularity of `u(t, ·)` on `mesh` for all `t ∈ [0, T]`. -/
  u_piecewiseC1 : ∀ t ∈ Icc 0 T, IsVectorPiecewiseC1OnMesh mesh (u t)
  /-- Darcy's law `u = -K ∇p` in `Ω × [0, T]` (Eq. `(6)`). -/
  darcy : ∀ t ∈ Icc 0 T, ∀ x ∈ (Ω : Set (Vec n)),
    u t x = -WithLp.toLp 2 ((K.K x).mulVec (gradient (p t) x).ofLp)
  /-- Mass conservation `∂p/∂t + ∇ · u = f` in `Ω × [0, T]` (Eq. `(7)`). -/
  mass_conservation : ∀ t ∈ Icc 0 T, ∀ x ∈ (Ω : Set (Vec n)),
    deriv (fun s ↦ p s x) t + strongDiv (u t) x = f t x
  /-- Dirichlet boundary condition `p = g` on boundary sub-faces of `∂Ω × [0, T]` (Eq. `(8)`). -/
  boundary_cond : ∀ t ∈ Icc 0 T, ∀ (T_el : mesh.Elem) (i : Fin (n + 1)) (s : Bool)
    (k : mesh.FaceIdx T_el i s), isBoundarySubface mesh T_el i s k →
    ∀ y ∈ ((mesh.facePart T_el i s).sub k).set,
      p t (insertCoord i (if s then (mesh.cell T_el).hi i else (mesh.cell T_el).lo i) y) =
      g t (insertCoord i (if s then (mesh.cell T_el).hi i else (mesh.cell T_el).lo i) y)
  /-- Initial condition `p(0, x) = p₀(x)` in `Ω` (Eq. `(9)`). -/
  initial_cond : ∀ x ∈ (Ω : Set (Vec n)), p 0 x = p₀ x

namespace StrongTransientProblem

variable {n : ℕ} {Ω : Opens (Vec n)} {mesh : EnhancedMesh n Ω}
  {K : PermeabilityTensor n Ω} {T : ℝ} (prob : StrongTransientProblem mesh K T)

/-- True pressure `p(t, ·)` embedded in `L^2(Ω)`. -/
@[expose]
def pL2 (t : ℝ) (ht : t ∈ Icc 0 T) : Lp ℝ 2 (volume.restrict (Ω : Set (Vec n))) :=
  (prob.p_piecewiseC1 t ht).memLp.toLp (prob.p t)

theorem pL2_def (t : ℝ) (ht : t ∈ Icc 0 T) :
    prob.pL2 t ht = (prob.p_piecewiseC1 t ht).memLp.toLp (prob.p t) := rfl

/-- True velocity `u(t, ·)` embedded in `L^2(Ω; ℝ^{n+1})`. -/
@[expose]
def uL2 (t : ℝ) (ht : t ∈ Icc 0 T) : Lp (Vec n) 2 (volume.restrict (Ω : Set (Vec n))) :=
  (prob.u_piecewiseC1 t ht).memLp.toLp (prob.u t)

/-- Orthogonal `L^2(Ω)` pressure projection `\hat{p}(t) = Π_h p(t) ∈ W_h`. -/
@[expose]
def pHat (t : ℝ) (ht : t ∈ Icc 0 T) : Lp ℝ 2 (volume.restrict (Ω : Set (Vec n))) :=
  pressureProjVal mesh (prob.pL2 t ht)

theorem pHat_def (t : ℝ) (ht : t ∈ Icc 0 T) :
    prob.pHat t ht = pressureProjVal mesh (prob.pL2 t ht) := rfl

/-- Enhanced velocity projection `Π^* u(t) ∈ V_h^*`. -/
@[expose]
def piStarU (t : ℝ) : Lp (Vec n) 2 (volume.restrict (Ω : Set (Vec n))) :=
  piStar mesh (prob.u t)

theorem piStarU_def (t : ℝ) : prob.piStarU t = piStar mesh (prob.u t) := rfl

/-- Pressure interpolation error `E_p^I(t) = p(t) - \hat{p}(t)`. -/
@[expose]
def errInterpP (t : ℝ) (ht : t ∈ Icc 0 T) : Lp ℝ 2 (volume.restrict (Ω : Set (Vec n))) :=
  prob.pL2 t ht - prob.pHat t ht

theorem errInterpP_def (t : ℝ) (ht : t ∈ Icc 0 T) :
    prob.errInterpP t ht = prob.pL2 t ht - prob.pHat t ht := rfl

/-- Velocity interpolation error `E_u^I(t) = u(t) - Π^* u(t)`. -/
@[expose]
def errInterpU (t : ℝ) (ht : t ∈ Icc 0 T) : Lp (Vec n) 2 (volume.restrict (Ω : Set (Vec n))) :=
  prob.uL2 t ht - prob.piStarU t

theorem errInterpU_def (t : ℝ) (ht : t ∈ Icc 0 T) :
    prob.errInterpU t ht = prob.uL2 t ht - prob.piStarU t := rfl

lemma pHat_mem (t : ℝ) (ht : t ∈ Icc 0 T) : prob.pHat t ht ∈ piecewiseConstantSpace mesh :=
  pressureProjVal_mem mesh (prob.pL2 t ht)

lemma piStarU_mem (t : ℝ) : prob.piStarU t ∈ enhancedVelocitySpace mesh :=
  piStar_mem_enhancedVelocitySpace mesh (prob.u t)

/-- Orthogonality `(E_p^I(t), w)_Ω = 0` for all `w ∈ W_h` (Eq. `(21)`). -/
theorem errInterpP_inner_eq_zero (t : ℝ) (ht : t ∈ Icc 0 T)
    {w : Lp ℝ 2 (volume.restrict (Ω : Set (Vec n)))} (hw : w ∈ piecewiseConstantSpace mesh) :
    ⟪prob.errInterpP t ht, w⟫_ℝ = 0 :=
  inner_sub_pressureProjVal_eq_zero mesh (prob.pL2 t ht) hw

/-- Divergence orthogonality `(∇ · E_u^I(t), w)_Ω = 0` for all `w ∈ W_h` (Eq. `(24)`). -/
theorem div_errInterpU_inner_eq_zero (t : ℝ) (ht : t ∈ Icc 0 T)
    {w : Lp ℝ 2 (volume.restrict (Ω : Set (Vec n)))} (hw : w ∈ piecewiseConstantSpace mesh) :
    ⟪enhancedDiv mesh (piStarDof mesh (prob.u t)) -
      (prob.u_piecewiseC1 t ht).memLp_strongDiv.toLp (strongDiv (prob.u t)), w⟫_ℝ = 0 :=
  inner_enhancedDiv_piStar_sub_div_eq_zero mesh (prob.u_piecewiseC1 t ht) hw

/-- Time derivative `∂_t p(t, ·)` embedded in `L^2(Ω)`. -/
@[expose]
def ptL2 (t : ℝ) (ht : t ∈ Icc 0 T) : Lp ℝ 2 (volume.restrict (Ω : Set (Vec n))) :=
  (prob.pt_piecewiseC1 t ht).memLp.toLp (fun x ↦ deriv (fun s ↦ prob.p s x) t)

theorem ptL2_def (t : ℝ) (ht : t ∈ Icc 0 T) :
    prob.ptL2 t ht =
      (prob.pt_piecewiseC1 t ht).memLp.toLp (fun x ↦ deriv (fun s ↦ prob.p s x) t) := rfl

/-- Pointwise-in-time `W_h`-orthogonality `(∂_t p(t) - Π_h (∂_t p(t)), w)_Ω = 0` for all
`w ∈ W_h` (`arXiv:1812.04809v1`, Section 3.1 Lemma, Eq. `(25)`), directly from `pt_piecewiseC1`
and `L^2`-projection orthogonality (Eq. `(21)`). -/
theorem pt_errInterpP_inner_eq_zero (t : ℝ) (ht : t ∈ Icc 0 T)
    {w : Lp ℝ 2 (volume.restrict (Ω : Set (Vec n)))} (hw : w ∈ piecewiseConstantSpace mesh) :
    ⟪prob.ptL2 t ht - pressureProjVal mesh (prob.ptL2 t ht), w⟫_ℝ = 0 :=
  inner_sub_pressureProjVal_eq_zero mesh (prob.ptL2 t ht) hw

/-- Time differentiation commutes with the continuous linear `L^2(Ω)` orthogonal projection
`Π_h : L^2(Ω) →L[ℝ] W_h`: if `t ↦ p(t)` has `L^2(Ω)`-derivative `dp` at `t`, then
`t ↦ E_p^I(t) = p(t) - Π_h p(t)` has `L^2(Ω)`-derivative `dp - Π_h dp` at `t`. -/
theorem hasDerivAt_errInterpP {t : ℝ} {dp : Lp ℝ 2 (volume.restrict (Ω : Set (Vec n)))}
    (hp : HasDerivAt (fun s ↦ if hs : s ∈ Icc 0 T then prob.pL2 s hs else 0) dp t) :
    HasDerivAt (fun s ↦ if hs : s ∈ Icc 0 T then prob.errInterpP s hs else 0)
      (dp - pressureProjVal mesh dp) t := by
  have hproj :
      HasDerivAt
        (fun s ↦ (piecewiseConstantSpace mesh).starProjection
          (if hs : s ∈ Icc 0 T then prob.pL2 s hs else 0))
        ((piecewiseConstantSpace mesh).starProjection dp) t :=
    (piecewiseConstantSpace mesh).starProjection.hasFDerivAt.comp_hasDerivAt t hp
  have hsub := hp.sub hproj
  have heq :
      ((fun s ↦ if hs : s ∈ Icc 0 T then prob.pL2 s hs else 0) -
          fun s ↦ (piecewiseConstantSpace mesh).starProjection
            (if hs : s ∈ Icc 0 T then prob.pL2 s hs else 0)) =
        fun s ↦ if hs : s ∈ Icc 0 T then prob.errInterpP s hs else 0 := by
    funext s
    by_cases hs : s ∈ Icc 0 T
    · simp only [Pi.sub_apply, hs, ↓reduceDIte, errInterpP_def, pHat_def, pressureProjVal_def]
    · simp only [Pi.sub_apply, hs, ↓reduceDIte, map_zero, sub_self]
  rw [heq, ← pressureProjVal_def] at hsub
  exact hsub

/-- Continuous time-derivative orthogonality `(∂_t E_p^I(t), w(t))_Ω = 0` for any differentiable
`W_h`-valued curve `w : ℝ → W_h` (`arXiv:1812.04809v1`, Section 3.1 Lemma, Eq. `(25)`, lines
352–360): since `W_h` is closed, `w'(t) ∈ W_h`, so differentiating `(E_p^I(s), w(s))_Ω = 0` gives
`0 = (∂_t E_p^I(t), w(t))_Ω + (E_p^I(t), w'(t))_Ω = (∂_t E_p^I(t), w(t))_Ω`. -/
theorem deriv_errInterpP_inner_timeDep_eq_zero {t : ℝ} (ht : t ∈ Ioo 0 T)
    {dEp : Lp ℝ 2 (volume.restrict (Ω : Set (Vec n)))}
    (hEp : HasDerivAt (fun s ↦ if hs : s ∈ Icc 0 T then prob.errInterpP s hs else 0) dEp t)
    {w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (Vec n)))}
    {dw : Lp ℝ 2 (volume.restrict (Ω : Set (Vec n)))}
    (hw : ∀ s ∈ Icc 0 T, w s ∈ piecewiseConstantSpace mesh) (hw_deriv : HasDerivAt w dw t) :
    ⟪dEp, w t⟫_ℝ = 0 := by
  have ht_Icc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hdw : dw ∈ piecewiseConstantSpace mesh := by
    have hclosed : IsClosed (piecewiseConstantSpace mesh :
        Set (Lp ℝ 2 (volume.restrict (Ω : Set (Vec n))))) :=
      Submodule.isClosed_of_finiteDimensional (piecewiseConstantSpace mesh)
    have htend := hasDerivAt_iff_tendsto_slope.mp hw_deriv
    have hmem : ∀ᶠ s in nhdsWithin t {t}ᶜ, slope w t s ∈ piecewiseConstantSpace mesh := by
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds ht.1 ht.2)] with s hs
      rw [slope_def_module]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (hw s (Ioo_subset_Icc_self hs))
        (hw t ht_Icc))
    exact hclosed.mem_of_tendsto htend hmem
  have hinner_deriv := hEp.inner ℝ hw_deriv
  have hzero_ev :
      (fun s ↦ ⟪if hs : s ∈ Icc 0 T then prob.errInterpP s hs else 0, w s⟫_ℝ) =ᶠ[nhds t]
        fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have hs_Icc : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
    simp only [hs_Icc, ↓reduceDIte]
    exact prob.errInterpP_inner_eq_zero s hs_Icc (hw s hs_Icc)
  have hzero_deriv :
      HasDerivAt (fun s ↦ ⟪if hs : s ∈ Icc 0 T then prob.errInterpP s hs else 0, w s⟫_ℝ) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hzero_ev
  have hsum := hinner_deriv.unique hzero_deriv
  simp only [ht_Icc, ↓reduceDIte, prob.errInterpP_inner_eq_zero t ht_Icc hdw, zero_add] at hsum
  exact hsum

/-- Continuous time-derivative orthogonality `(∂_t E_p^I(t), w)_Ω = 0` for all `w ∈ W_h`
(`arXiv:1812.04809v1`, Section 3.1 Lemma, Eq. `(25)`, lines 352–360). -/
theorem deriv_errInterpP_inner_eq_zero {t : ℝ} (ht : t ∈ Ioo 0 T)
    {dEp : Lp ℝ 2 (volume.restrict (Ω : Set (Vec n)))}
    (hEp : HasDerivAt (fun s ↦ if hs : s ∈ Icc 0 T then prob.errInterpP s hs else 0) dEp t)
    {w : Lp ℝ 2 (volume.restrict (Ω : Set (Vec n)))} (hw : w ∈ piecewiseConstantSpace mesh) :
    ⟪dEp, w⟫_ℝ = 0 :=
  prob.deriv_errInterpP_inner_timeDep_eq_zero ht hEp (fun _ _ ↦ hw) (hasDerivAt_const t w)

/-- Boundary flux invariance `⟨v · ν, p(t)⟩_{∂Ω} = ⟨v · ν, g(t)⟩_{∂Ω}` from `p = g` on `∂Ω`. -/
theorem boundaryNormalFlux_p_eq_g (t : ℝ) (ht : t ∈ Icc 0 T) (α : FluxDof mesh) :
    boundaryNormalFlux mesh (prob.p t) α = boundaryNormalFlux mesh (prob.g t) α := by
  classical
  rw [boundaryNormalFlux_def, boundaryNormalFlux_def]
  refine Finset.sum_congr rfl fun T_el _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  have hbd : isBoundarySubface mesh T_el i s k := (Finset.mem_filter.mp hk).2
  congr 1
  refine setIntegral_congr_fun ((mesh.facePart T_el i s).sub k).isOpen_set.measurableSet ?_
  intro y hy
  exact prob.boundary_cond t ht T_el i s k hbd y hy

/-- Continuous weak Darcy flux formulation (`arXiv:1812.04809v1`, Eq. `(11)`):
`(K⁻¹ u(t), v)_Ω - (p(t), ∇ · v)_Ω = -⟨g(t), v · ν⟩_{∂Ω}` for every conforming
`v = R_h α ∈ V_h^*`. -/
theorem strong_to_weak_flux (t : ℝ) (ht : t ∈ Icc 0 T)
    {α : FluxDof mesh} (hα : IsNormalFluxConforming mesh α) :
    ⟪K.kInvOp (prob.uL2 t ht), reconstructVelocity mesh α⟫_ℝ -
      ⟪prob.pL2 t ht, enhancedDiv mesh α⟫_ℝ =
      -boundaryNormalFlux mesh (prob.g t) α := by
  have hk_inner : ⟪K.kInvOp (prob.uL2 t ht), reconstructVelocity mesh α⟫_ℝ =
      -∫ x in (Ω : Set (Vec n)), ⟪gradient (prob.p t) x, (reconstructVelocity mesh α) x⟫_ℝ := by
    rw [K.kInvOp_inner_eq, ← integral_neg]
    refine integral_congr_ae ?_
    have hae_mem : ∀ᵐ x ∂volume.restrict (Ω : Set (Vec n)), x ∈ (Ω : Set (Vec n)) :=
      ae_restrict_mem Ω.isOpen.measurableSet
    filter_upwards [(prob.u_piecewiseC1 t ht).memLp.coeFn_toLp, hae_mem] with x hx_ae hxΩ
    change ⟪K.invApply x (((prob.u_piecewiseC1 t ht).memLp.toLp (prob.u t)) x),
      (reconstructVelocity mesh α) x⟫_ℝ = _
    rw [hx_ae, prob.darcy t ht x hxΩ, K.invApply_neg,
      K.invApply_mulVec_eq hxΩ (gradient (prob.p t) x), inner_neg_left]
  have hp_inner : ⟪prob.pL2 t ht, enhancedDiv mesh α⟫_ℝ =
      ∫ x in (Ω : Set (Vec n)), prob.p t x * (enhancedDiv mesh α) x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(prob.p_piecewiseC1 t ht).memLp.coeFn_toLp] with x hx_ae
    change ⟪((prob.p_piecewiseC1 t ht).memLp.toLp (prob.p t)) x, (enhancedDiv mesh α) x⟫_ℝ = _
    rw [hx_ae, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hk_inner, hp_inner]
  have hgg := discrete_gauss_green mesh (prob.p_piecewiseC1 t ht) hα
  rw [prob.boundaryNormalFlux_p_eq_g t ht α] at hgg
  linarith

end StrongTransientProblem

/-! ### 3. Discrete Time-Difference Orthogonality of Pressure Projection Error -/

/-- Discrete-time difference-quotient orthogonality `((E_p^{I, n+1} - E_p^{I, n}) / Δt, w)_Ω = 0`
for all `w ∈ W_h`, used in the discrete difference-quotient cancellation step of Theorem 1's proof
(`arXiv:1812.04809v1`, Section 3.4, lines 510–513, from Eq. `(21)`). For the continuous
time-derivative Lemma of Section 3.1 (Eq. `(25)`), see
`StrongTransientProblem.deriv_errInterpP_inner_eq_zero` and
`StrongTransientProblem.pt_errInterpP_inner_eq_zero`. -/
theorem time_diff_errInterpP_inner_eq_zero {n : ℕ} {Ω : Opens (Vec n)}
    {mesh : EnhancedMesh n Ω} {K : PermeabilityTensor n Ω} {T : ℝ}
    (prob : StrongTransientProblem mesh K T) {N k : ℕ} (hT : 0 < T) (hN : 0 < N) (hk : k < N)
    {w : Lp ℝ 2 (volume.restrict (Ω : Set (Vec n)))} (hw : w ∈ piecewiseConstantSpace mesh) :
    ⟪(1 / timeStep T N) • (prob.errInterpP (timeNode T N (k + 1))
        (timeNode_mem_Icc hT.le hN (Nat.succ_le_of_lt hk)) -
      prob.errInterpP (timeNode T N k)
        (timeNode_mem_Icc hT.le hN hk.le)), w⟫_ℝ = 0 := by
  rw [real_inner_smul_left, inner_sub_left,
    prob.errInterpP_inner_eq_zero _ _ hw, prob.errInterpP_inner_eq_zero _ _ hw,
    sub_self, mul_zero]

/-! ### 4. Fully Discrete `θ`-Weighted Enhanced Velocity Scheme (Eqs. `(36)`–`(38)`) -/

/-- Fully discrete `θ`-weighted Enhanced Velocity Mixed Finite Element approximation
(`arXiv:1812.04809v1`, Equations `(36)`–`(38)`). -/
structure ThetaDiscreteScheme {n : ℕ} {Ω : Opens (Vec n)}
    {mesh : EnhancedMesh n Ω} {K : PermeabilityTensor n Ω} {T : ℝ}
    (prob : StrongTransientProblem mesh K T) (hT : 0 < T) (θ : ℝ) (N : ℕ) (hN : 0 < N) where
  /-- Discrete normal-flux degrees of freedom `α_h^n` at time levels `n = 0, ..., N`. -/
  uDof : ℕ → FluxDof mesh
  /-- Normal-flux conformity `u_h^n = R_h α_h^n ∈ V_h^*` at every time level `n ≤ N`. -/
  uDof_conforming : ∀ k ≤ N, IsNormalFluxConforming mesh (uDof k)
  /-- Discrete piecewise-constant pressure `p_h^n ∈ W_h` at time levels `n = 0, ..., N`. -/
  ph : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (Vec n)))
  /-- Membership `p_h^n ∈ W_h` at every time level `n ≤ N`. -/
  ph_mem : ∀ k ≤ N, ph k ∈ piecewiseConstantSpace mesh
  /-- Initial `L^2` projection condition `(p_h^0, w)_Ω = (p₀, w)_Ω` for all `w ∈ W_h`
  (Eq. `(36)`). -/
  initial_cond : ∀ w ∈ piecewiseConstantSpace mesh,
    ⟪ph 0, w⟫_ℝ = ⟪prob.pL2 (timeNode T N 0) (timeNode_mem_Icc hT.le hN (Nat.zero_le N)), w⟫_ℝ
  /-- Discrete mass conservation (Eq. `(37)`):
  `((p_h^{n+1} - p_h^n) / Δt, w)_Ω + (∇ · u_h^{n,θ}, w)_Ω = (f^{n,θ}, w)_Ω` for all `w ∈ W_h`. -/
  mass_eq : ∀ k < N, ∀ w ∈ piecewiseConstantSpace mesh,
    ⟪(1 / timeStep T N) • (ph (k + 1) - ph k), w⟫_ℝ +
      ⟪enhancedDiv mesh (thetaEval θ uDof k), w⟫_ℝ =
      ∫ x in (Ω : Set (Vec n)),
        thetaEval θ (fun j ↦ prob.f (timeNode T N j) x) k * w x
  /-- Discrete Darcy flux equation (Eq. `(38)`):
  `(K⁻¹ u_h^{n,θ}, v)_Ω - (p_h^{n,θ}, ∇ · v)_Ω = -⟨g^{n,θ}, v · ν⟩_{∂Ω}` for all `v ∈ V_h^*`. -/
  flux_eq : ∀ k < N, ∀ α : FluxDof mesh, IsNormalFluxConforming mesh α →
    ⟪K.kInvOp (reconstructVelocity mesh (thetaEval θ uDof k)), reconstructVelocity mesh α⟫_ℝ -
      ⟪thetaEval θ ph k, enhancedDiv mesh α⟫_ℝ =
      -boundaryNormalFlux mesh (thetaEval θ (fun j ↦ prob.g (timeNode T N j)) k) α

namespace ThetaDiscreteScheme

variable {n : ℕ} {Ω : Opens (Vec n)} {mesh : EnhancedMesh n Ω}
  {K : PermeabilityTensor n Ω} {T : ℝ} {prob : StrongTransientProblem mesh K T}
  {hT : 0 < T} {θ : ℝ} {N : ℕ} {hN : 0 < N}
  (scheme : ThetaDiscreteScheme prob hT θ N hN)

/-- Discrete reconstructed velocity `u_h^k = R_h α_h^k ∈ V_h^*`. -/
@[expose]
def uh (k : ℕ) : Lp (Vec n) 2 (volume.restrict (Ω : Set (Vec n))) :=
  reconstructVelocity mesh (scheme.uDof k)

theorem uh_def (k : ℕ) : scheme.uh k = reconstructVelocity mesh (scheme.uDof k) := rfl

lemma uh_mem {k : ℕ} (hk : k ≤ N) : scheme.uh k ∈ enhancedVelocitySpace mesh :=
  (mem_enhancedVelocitySpace_iff mesh (scheme.uh k)).mpr
    ⟨scheme.uDof k, scheme.uDof_conforming k hk, rfl⟩

/-- Auxiliary pressure error `E_p^{A, k} = \hat{p}^k - p_h^k ∈ W_h` (Section 3.1, Eq. `(19)`). -/
@[expose]
def errAuxP (k : ℕ) : Lp ℝ 2 (volume.restrict (Ω : Set (Vec n))) :=
  if hk : k ≤ N then
    prob.pHat (timeNode T N k) (timeNode_mem_Icc hT.le hN hk) - scheme.ph k
  else 0

/-- Auxiliary velocity error `E_u^{A, k} = Π^* u^k - u_h^k ∈ V_h^*` (Section 3.1, Eq. `(20)`). -/
@[expose]
def errAuxU (k : ℕ) : Lp (Vec n) 2 (volume.restrict (Ω : Set (Vec n))) :=
  reconstructVelocity mesh (piStarDof mesh (prob.u (timeNode T N k)) - scheme.uDof k)

theorem errAuxU_def (k : ℕ) :
    scheme.errAuxU k =
      reconstructVelocity mesh (piStarDof mesh (prob.u (timeNode T N k)) - scheme.uDof k) := rfl

lemma errAuxP_eq {k : ℕ} (hk : k ≤ N) :
    scheme.errAuxP k = prob.pHat (timeNode T N k) (timeNode_mem_Icc hT.le hN hk) - scheme.ph k := by
  simp only [errAuxP, hk, ↓reduceDIte]

lemma errAuxP_eq_zero_of_gt {k : ℕ} (hk : ¬ k ≤ N) : scheme.errAuxP k = 0 := by
  simp only [errAuxP, hk, ↓reduceDIte]

lemma errAuxP_mem {k : ℕ} (hk : k ≤ N) : scheme.errAuxP k ∈ piecewiseConstantSpace mesh := by
  rw [scheme.errAuxP_eq hk]
  exact Submodule.sub_mem _ (prob.pHat_mem _ _) (scheme.ph_mem k hk)

lemma thetaEval_errAuxP_mem {k : ℕ} (hk : k < N) :
    thetaEval θ scheme.errAuxP k ∈ piecewiseConstantSpace mesh := by
  rw [thetaEval_def]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (scheme.errAuxP_mem (Nat.succ_le_of_lt hk)))
    (Submodule.smul_mem _ _ (scheme.errAuxP_mem hk.le))

lemma thetaEval_errAuxU_conforming {k : ℕ} (hk : k < N) :
    IsNormalFluxConforming mesh
      (thetaEval θ (fun j ↦ piStarDof mesh (prob.u (timeNode T N j)) - scheme.uDof j) k) := by
  rw [isNormalFluxConforming_iff]
  intro T₁ T₂ i hhi k₁ k₂ hsub
  rw [thetaEval_def]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have h1 := piStarDof_conforming mesh (prob.u (timeNode T N (k + 1)))
  have h2 := piStarDof_conforming mesh (prob.u (timeNode T N k))
  have hu1 := scheme.uDof_conforming (k + 1) (Nat.succ_le_of_lt hk)
  have hu2 := scheme.uDof_conforming k hk.le
  rw [isNormalFluxConforming_iff] at h1 h2 hu1 hu2
  rw [h1 T₁ T₂ i hhi k₁ k₂ hsub, h2 T₁ T₂ i hhi k₁ k₂ hsub,
    hu1 T₁ T₂ i hhi k₁ k₂ hsub, hu2 T₁ T₂ i hhi k₁ k₂ hsub]

lemma errAuxU_eq (k : ℕ) :
    scheme.errAuxU k = prob.piStarU (timeNode T N k) - scheme.uh k := by
  unfold errAuxU uh StrongTransientProblem.piStarU
  rw [piStar_def, reconstructVelocity_sub]

/-- Initial auxiliary pressure error vanishes: `E_p^{A, 0} = 0` (Eqs. `(36)` and `(9)`). -/
theorem errAuxP_zero : scheme.errAuxP 0 = 0 := by
  have hmem := scheme.errAuxP_mem (Nat.zero_le N)
  have horth : ∀ w ∈ piecewiseConstantSpace mesh, ⟪scheme.errAuxP 0, w⟫_ℝ = 0 := by
    intro w hw
    rw [scheme.errAuxP_eq (Nat.zero_le N), inner_sub_left, scheme.initial_cond w hw,
      ← inner_sub_left]
    have hdiff : prob.pHat (timeNode T N 0) (timeNode_mem_Icc hT.le hN (Nat.zero_le N)) -
        prob.pL2 (timeNode T N 0) (timeNode_mem_Icc hT.le hN (Nat.zero_le N)) =
        -prob.errInterpP (timeNode T N 0) (timeNode_mem_Icc hT.le hN (Nat.zero_le N)) := by
      unfold StrongTransientProblem.errInterpP
      abel
    rw [hdiff, inner_neg_left, prob.errInterpP_inner_eq_zero _ _ hw, neg_zero]
  have hself := horth (scheme.errAuxP 0) hmem
  rw [real_inner_self_eq_norm_sq] at hself
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hself)

/-- Time-truncation residual `ρ^{p, k, θ} ∈ L^2(Ω)` defined from Equation `(39)`
(`arXiv:1812.04809v1`, Section 3.3, line 454):
`ρ^{p, k, θ} = (p^{k+1} - p^k) / Δt + (∇ · u)^{k,θ} - f^{k,θ}`. -/
@[expose] def timeTruncationResidual {k : ℕ} (hk : k < N) :
    Lp ℝ 2 (volume.restrict (Ω : Set (Vec n))) :=
  let hk1 : k + 1 ≤ N := Nat.succ_le_of_lt hk
  let hk0 : k ≤ N := hk.le
  let ht1 := timeNode_mem_Icc hT.le hN hk1
  let ht0 := timeNode_mem_Icc hT.le hN hk0
  (1 / timeStep T N) • (prob.pL2 (timeNode T N (k + 1)) ht1 - prob.pL2 (timeNode T N k) ht0) +
    thetaEval θ (fun j ↦
      if hj : j ≤ N then
        (prob.u_piecewiseC1 (timeNode T N j) (timeNode_mem_Icc hT.le hN hj)).memLp_strongDiv.toLp
          (strongDiv (prob.u (timeNode T N j)))
      else 0) k -
    (((1 / 2 : ℝ) * (1 + θ)) •
        ((prob.pt_piecewiseC1 (timeNode T N (k + 1)) ht1).memLp.add
          (prob.u_piecewiseC1 (timeNode T N (k + 1)) ht1).memLp_strongDiv).toLp
          (fun x ↦ deriv (fun s ↦ prob.p s x) (timeNode T N (k + 1)) +
            strongDiv (prob.u (timeNode T N (k + 1))) x) +
      ((1 / 2 : ℝ) * (1 - θ)) •
        ((prob.pt_piecewiseC1 (timeNode T N k) ht0).memLp.add
          (prob.u_piecewiseC1 (timeNode T N k) ht0).memLp_strongDiv).toLp
          (fun x ↦ deriv (fun s ↦ prob.p s x) (timeNode T N k) +
            strongDiv (prob.u (timeNode T N k)) x))

theorem timeTruncationResidual_def {k : ℕ} (hk : k < N) :
    timeTruncationResidual (prob := prob) (hT := hT) (θ := θ) (N := N) (hN := hN) hk =
      (1 / timeStep T N) •
          (prob.pL2 (timeNode T N (k + 1)) (timeNode_mem_Icc hT.le hN (Nat.succ_le_of_lt hk)) -
            prob.pL2 (timeNode T N k) (timeNode_mem_Icc hT.le hN hk.le)) +
        thetaEval θ (fun j ↦
          if hj : j ≤ N then
            (prob.u_piecewiseC1 (timeNode T N j)
              (timeNode_mem_Icc hT.le hN hj)).memLp_strongDiv.toLp
              (strongDiv (prob.u (timeNode T N j)))
          else 0) k -
        (((1 / 2 : ℝ) * (1 + θ)) •
            ((prob.pt_piecewiseC1 (timeNode T N (k + 1))
                (timeNode_mem_Icc hT.le hN (Nat.succ_le_of_lt hk))).memLp.add
              (prob.u_piecewiseC1 (timeNode T N (k + 1))
                (timeNode_mem_Icc hT.le hN (Nat.succ_le_of_lt hk))).memLp_strongDiv).toLp
              (fun x ↦ deriv (fun s ↦ prob.p s x) (timeNode T N (k + 1)) +
                strongDiv (prob.u (timeNode T N (k + 1))) x) +
          ((1 / 2 : ℝ) * (1 - θ)) •
            ((prob.pt_piecewiseC1 (timeNode T N k)
                (timeNode_mem_Icc hT.le hN hk.le)).memLp.add
              (prob.u_piecewiseC1 (timeNode T N k)
                (timeNode_mem_Icc hT.le hN hk.le)).memLp_strongDiv).toLp
              (fun x ↦ deriv (fun s ↦ prob.p s x) (timeNode T N k) +
                strongDiv (prob.u (timeNode T N k)) x)) := rfl

private lemma integrability_boundary_p (t : ℝ) (ht : t ∈ Icc 0 T)
    (T_el : mesh.Elem) (i : Fin (n + 1)) (s : Bool) (idx : mesh.FaceIdx T_el i s) :
    IntegrableOn (fun y ↦ prob.p t
        (insertCoord i (if s then (mesh.cell T_el).hi i else (mesh.cell T_el).lo i) y))
      ((mesh.facePart T_el i s).sub idx).set volume := by
  have hp_cont := (prob.p_piecewiseC1 t ht).continuousOn_cell T_el
  have hmaps : MapsTo (insertCoord i (if s then (mesh.cell T_el).hi i else (mesh.cell T_el).lo i))
      ((mesh.facePart T_el i s).sub idx).set (mesh.cell T_el).closedSet := by
    intro y hy
    have hface := mem_openBox_iff.mp ((mesh.facePart T_el i s).sub_subset idx hy)
    refine ((mesh.cell T_el).insertCoord_mem_closedSet_iff i _ y).mpr
      ⟨by cases s <;> simp [((mesh.cell T_el).lt i).le], ?_⟩
    rw [mem_closedBox_iff]
    intro j
    exact ⟨(hface j).1.le, (hface j).2.le⟩
  have hmeas : MeasurableSet (((mesh.facePart T_el i s).sub idx).set) :=
    ((mesh.facePart T_el i s).sub idx).isOpen_set.measurableSet
  have hfin : IsFiniteMeasure (volume.restrict (((mesh.facePart T_el i s).sub idx).set)) :=
    ⟨by simp [((mesh.facePart T_el i s).sub idx).volume_set]⟩
  have hins_cont : Continuous
      (insertCoord i (if s then (mesh.cell T_el).hi i else (mesh.cell T_el).lo i)) :=
    (continuous_insertCoord i).comp (continuous_const.prodMk continuous_id)
  have hcont_y : ContinuousOn (fun y ↦ prob.p t
      (insertCoord i (if s then (mesh.cell T_el).hi i else (mesh.cell T_el).lo i) y))
      ((mesh.facePart T_el i s).sub idx).set :=
    hp_cont.comp hins_cont.continuousOn hmaps
  rcases (mesh.cell T_el).isCompact_closedSet.exists_bound_of_continuousOn hp_cont with ⟨C, hC⟩
  refine Integrable.of_bound (hcont_y.aestronglyMeasurable hmeas) C ?_
  rw [ae_restrict_iff' hmeas]
  exact ae_of_all _ fun y hy ↦ hC _ (hmaps hy)

private lemma boundaryNormalFlux_linear (mesh : EnhancedMesh n Ω)
    (g₁ g₀ : Vec n → ℝ) (c₁ c₀ : ℝ) (α : FluxDof mesh)
    (hint₁ : ∀ (T_el : mesh.Elem) (i : Fin (n + 1)) (s : Bool)
      (idx : mesh.FaceIdx T_el i s), isBoundarySubface mesh T_el i s idx →
      IntegrableOn (fun y ↦ g₁
        (insertCoord i (if s then (mesh.cell T_el).hi i else (mesh.cell T_el).lo i) y))
        ((mesh.facePart T_el i s).sub idx).set volume)
    (hint₀ : ∀ (T_el : mesh.Elem) (i : Fin (n + 1)) (s : Bool)
      (idx : mesh.FaceIdx T_el i s), isBoundarySubface mesh T_el i s idx →
      IntegrableOn (fun y ↦ g₀
        (insertCoord i (if s then (mesh.cell T_el).hi i else (mesh.cell T_el).lo i) y))
        ((mesh.facePart T_el i s).sub idx).set volume) :
    boundaryNormalFlux mesh (fun x ↦ c₁ * g₁ x + c₀ * g₀ x) α =
      c₁ * boundaryNormalFlux mesh g₁ α + c₀ * boundaryNormalFlux mesh g₀ α := by
  classical
  rw [boundaryNormalFlux_def, boundaryNormalFlux_def, boundaryNormalFlux_def]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T_el _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun idx hidx ↦ ?_
  have hbd : isBoundarySubface mesh T_el i s idx := (Finset.mem_filter.mp hidx).2
  have h1 := (hint₁ T_el i s idx hbd).const_mul c₁
  have h0 := (hint₀ T_el i s idx hbd).const_mul c₀
  rw [integral_add h1 h0, integral_const_mul, integral_const_mul]
  ring

private lemma inner_kInvOp_thetaSub (K : PermeabilityTensor n Ω) (c₁ c₀ : ℝ)
    (u₁ u₀ uh v : Lp (Vec n) 2 (volume.restrict (Ω : Set (Vec n)))) :
    ⟪K.kInvOp ((c₁ • u₁ + c₀ • u₀) - uh), v⟫_ℝ =
      c₁ * ⟪K.kInvOp u₁, v⟫_ℝ + c₀ * ⟪K.kInvOp u₀, v⟫_ℝ - ⟪K.kInvOp uh, v⟫_ℝ := by
  have h1 : ⟪K.kInvOp ((c₁ • u₁ + c₀ • u₀) - uh), v⟫_ℝ =
      ∫ x in (Ω : Set (Vec n)),
        (c₁ * ⟪K.invApply x (u₁ x), v x⟫_ℝ + c₀ * ⟪K.invApply x (u₀ x), v x⟫_ℝ -
          ⟪K.invApply x (uh x), v x⟫_ℝ) := by
    rw [K.kInvOp_inner_eq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (c₁ • u₁ + c₀ • u₀) uh, Lp.coeFn_add (c₁ • u₁) (c₀ • u₀),
      Lp.coeFn_smul c₁ u₁, Lp.coeFn_smul c₀ u₀] with x hsub hadd hs1 hs0
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply] at hsub hadd hs1 hs0
    rw [hsub, hadd, hs1, hs0, K.invApply_sub, K.invApply_add, K.invApply_smul, K.invApply_smul,
      inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real]
  have hint : ∀ w : Lp (Vec n) 2 (volume.restrict (Ω : Set (Vec n))),
      IntegrableOn (fun x ↦ ⟪K.invApply x (w x), v x⟫_ℝ) (Ω : Set (Vec n)) volume := fun w ↦
    (L2.integrable_inner (𝕜 := ℝ) (K.kInvOp w) v).congr
      (by filter_upwards [K.kInvOp_coeFn_ae w] with x hx; rw [hx])
  have h12 : IntegrableOn
      (fun x ↦ c₁ * ⟪K.invApply x (u₁ x), v x⟫_ℝ + c₀ * ⟪K.invApply x (u₀ x), v x⟫_ℝ)
      (Ω : Set (Vec n)) volume :=
    ((hint u₁).const_mul c₁).add ((hint u₀).const_mul c₀)
  rw [h1, integral_sub h12 (hint uh),
    integral_add ((hint u₁).const_mul c₁) ((hint u₀).const_mul c₀),
    integral_const_mul, integral_const_mul,
    K.kInvOp_inner_eq u₁ v, K.kInvOp_inner_eq u₀ v, K.kInvOp_inner_eq uh v]

private lemma inner_thetaSub_scalar (c₁ c₀ : ℝ)
    (p₁ p₀ ph w : Lp ℝ 2 (volume.restrict (Ω : Set (Vec n)))) :
    ⟪(c₁ • p₁ + c₀ • p₀) - ph, w⟫_ℝ =
      c₁ * ⟪p₁, w⟫_ℝ + c₀ * ⟪p₀, w⟫_ℝ - ⟪ph, w⟫_ℝ := by
  rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]

/-- Discrete error flux equation (`arXiv:1812.04809v1`, Equation `(43)`):
`(K⁻¹ (u^{k,θ} - u_h^{k,θ}), v)_Ω - (p^{k,θ} - p_h^{k,θ}, ∇ · v)_Ω = 0` for all
`v = R_h α ∈ V_h^*`. -/
theorem discrete_error_flux_eq {k : ℕ} (hk : k < N)
    {α : FluxDof mesh} (hα : IsNormalFluxConforming mesh α) :
    ⟪K.kInvOp (thetaEval θ (fun j ↦
        if hj : j ≤ N then prob.uL2 (timeNode T N j) (timeNode_mem_Icc hT.le hN hj) else 0) k -
      reconstructVelocity mesh (thetaEval θ scheme.uDof k)), reconstructVelocity mesh α⟫_ℝ -
    ⟪thetaEval θ (fun j ↦
        if hj : j ≤ N then prob.pL2 (timeNode T N j) (timeNode_mem_Icc hT.le hN hj) else 0) k -
      thetaEval θ scheme.ph k, enhancedDiv mesh α⟫_ℝ = 0 := by
  have hk1 : k + 1 ≤ N := Nat.succ_le_of_lt hk
  have hk0 : k ≤ N := hk.le
  have ht1 := timeNode_mem_Icc hT.le hN hk1
  have ht0 := timeNode_mem_Icc hT.le hN hk0
  have hw1 := prob.strong_to_weak_flux (timeNode T N (k + 1)) ht1 hα
  have hw0 := prob.strong_to_weak_flux (timeNode T N k) ht0 hα
  have hd := scheme.flux_eq k hk α hα
  have hg_eq : thetaEval θ (fun j ↦ prob.g (timeNode T N j)) k =
      fun x ↦ ((1 / 2 : ℝ) * (1 + θ)) * prob.g (timeNode T N (k + 1)) x +
        ((1 / 2 : ℝ) * (1 - θ)) * prob.g (timeNode T N k) x := by
    ext x
    simp only [thetaEval_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hbn : boundaryNormalFlux mesh (thetaEval θ (fun j ↦ prob.g (timeNode T N j)) k) α =
      ((1 / 2 : ℝ) * (1 + θ)) * boundaryNormalFlux mesh (prob.g (timeNode T N (k + 1))) α +
      ((1 / 2 : ℝ) * (1 - θ)) * boundaryNormalFlux mesh (prob.g (timeNode T N k)) α := by
    rw [hg_eq]
    refine boundaryNormalFlux_linear mesh _ _ _ _ α ?_ ?_
    · intro T_el i s idx hbd
      exact (integrability_boundary_p (timeNode T N (k + 1)) ht1 T_el i s idx).congr_fun
        (fun y hy ↦ prob.boundary_cond (timeNode T N (k + 1)) ht1 T_el i s idx hbd y hy)
        ((mesh.facePart T_el i s).sub idx).isOpen_set.measurableSet
    · intro T_el i s idx hbd
      exact (integrability_boundary_p (timeNode T N k) ht0 T_el i s idx).congr_fun
        (fun y hy ↦ prob.boundary_cond (timeNode T N k) ht0 T_el i s idx hbd y hy)
        ((mesh.facePart T_el i s).sub idx).isOpen_set.measurableSet
  have h1_inner : ⟪K.kInvOp (thetaEval θ (fun j ↦
        if hj : j ≤ N then prob.uL2 (timeNode T N j) (timeNode_mem_Icc hT.le hN hj) else 0) k -
      reconstructVelocity mesh (thetaEval θ scheme.uDof k)), reconstructVelocity mesh α⟫_ℝ =
      ((1 / 2 : ℝ) * (1 + θ)) *
        ⟪K.kInvOp (prob.uL2 (timeNode T N (k + 1)) ht1), reconstructVelocity mesh α⟫_ℝ +
      ((1 / 2 : ℝ) * (1 - θ)) *
        ⟪K.kInvOp (prob.uL2 (timeNode T N k) ht0), reconstructVelocity mesh α⟫_ℝ -
      ⟪K.kInvOp (reconstructVelocity mesh (thetaEval θ scheme.uDof k)),
        reconstructVelocity mesh α⟫_ℝ := by
    simp only [thetaEval_def, hk1, hk0, ↓reduceDIte]
    exact inner_kInvOp_thetaSub K _ _ _ _ _ _
  have h2_inner : ⟪thetaEval θ (fun j ↦
        if hj : j ≤ N then prob.pL2 (timeNode T N j) (timeNode_mem_Icc hT.le hN hj) else 0) k -
      thetaEval θ scheme.ph k, enhancedDiv mesh α⟫_ℝ =
      ((1 / 2 : ℝ) * (1 + θ)) *
        ⟪prob.pL2 (timeNode T N (k + 1)) ht1, enhancedDiv mesh α⟫_ℝ +
      ((1 / 2 : ℝ) * (1 - θ)) *
        ⟪prob.pL2 (timeNode T N k) ht0, enhancedDiv mesh α⟫_ℝ -
      ⟪thetaEval θ scheme.ph k, enhancedDiv mesh α⟫_ℝ := by
    simp only [thetaEval_def, hk1, hk0, ↓reduceDIte]
    exact inner_thetaSub_scalar _ _ _ _ _ _
  rw [h1_inner, h2_inner]
  calc ((1 / 2 : ℝ) * (1 + θ)) *
          ⟪K.kInvOp (prob.uL2 (timeNode T N (k + 1)) ht1), reconstructVelocity mesh α⟫_ℝ +
        ((1 / 2 : ℝ) * (1 - θ)) *
          ⟪K.kInvOp (prob.uL2 (timeNode T N k) ht0), reconstructVelocity mesh α⟫_ℝ -
        ⟪K.kInvOp (reconstructVelocity mesh (thetaEval θ scheme.uDof k)),
          reconstructVelocity mesh α⟫_ℝ -
      (((1 / 2 : ℝ) * (1 + θ)) *
          ⟪prob.pL2 (timeNode T N (k + 1)) ht1, enhancedDiv mesh α⟫_ℝ +
        ((1 / 2 : ℝ) * (1 - θ)) *
          ⟪prob.pL2 (timeNode T N k) ht0, enhancedDiv mesh α⟫_ℝ -
        ⟪thetaEval θ scheme.ph k, enhancedDiv mesh α⟫_ℝ)
      = ((1 / 2 : ℝ) * (1 + θ)) *
          (⟪K.kInvOp (prob.uL2 (timeNode T N (k + 1)) ht1), reconstructVelocity mesh α⟫_ℝ -
            ⟪prob.pL2 (timeNode T N (k + 1)) ht1, enhancedDiv mesh α⟫_ℝ) +
        ((1 / 2 : ℝ) * (1 - θ)) *
          (⟪K.kInvOp (prob.uL2 (timeNode T N k) ht0), reconstructVelocity mesh α⟫_ℝ -
            ⟪prob.pL2 (timeNode T N k) ht0, enhancedDiv mesh α⟫_ℝ) -
        (⟪K.kInvOp (reconstructVelocity mesh (thetaEval θ scheme.uDof k)),
            reconstructVelocity mesh α⟫_ℝ -
          ⟪thetaEval θ scheme.ph k, enhancedDiv mesh α⟫_ℝ) := by ring
    _ = 0 := by rw [hw1, hw0, hd, hbn]; ring

/-- Discrete error mass equation (`arXiv:1812.04809v1`, Equation `(42)`):
`(((p^{k+1} - p_h^{k+1}) - (p^k - p_h^k)) / Δt, w)_Ω + (∇ · (u^{k,θ} - u_h^{k,θ}), w)_Ω
  = (ρ^{p, k, θ}, w)_Ω` for all `w ∈ W_h`. -/
theorem discrete_error_mass_eq {k : ℕ} (hk : k < N)
    {w : Lp ℝ 2 (volume.restrict (Ω : Set (Vec n)))} (hw : w ∈ piecewiseConstantSpace mesh) :
    ⟪(1 / timeStep T N) • ((prob.pL2 (timeNode T N (k + 1))
          (timeNode_mem_Icc hT.le hN (Nat.succ_le_of_lt hk)) - scheme.ph (k + 1)) -
        (prob.pL2 (timeNode T N k)
          (timeNode_mem_Icc hT.le hN hk.le) - scheme.ph k)), w⟫_ℝ +
      ⟪thetaEval θ (fun j ↦
          if hj : j ≤ N then
            (prob.u_piecewiseC1 (timeNode T N j)
              (timeNode_mem_Icc hT.le hN hj)).memLp_strongDiv.toLp
              (strongDiv (prob.u (timeNode T N j)))
          else 0) k -
        enhancedDiv mesh (thetaEval θ scheme.uDof k), w⟫_ℝ =
      ⟪timeTruncationResidual (prob := prob) (hT := hT) (θ := θ) (N := N) (hN := hN) hk, w⟫_ℝ := by
  have hk1 : k + 1 ≤ N := Nat.succ_le_of_lt hk
  have hk0 : k ≤ N := hk.le
  have ht1 := timeNode_mem_Icc hT.le hN hk1
  have ht0 := timeNode_mem_Icc hT.le hN hk0
  have hmass := scheme.mass_eq k hk w hw
  have hsplit : (1 / timeStep T N) • ((prob.pL2 (timeNode T N (k + 1)) ht1 - scheme.ph (k + 1)) -
      (prob.pL2 (timeNode T N k) ht0 - scheme.ph k)) =
      (1 / timeStep T N) • (prob.pL2 (timeNode T N (k + 1)) ht1 - prob.pL2 (timeNode T N k) ht0) -
      (1 / timeStep T N) • (scheme.ph (k + 1) - scheme.ph k) := by
    rw [← smul_sub]
    congr 1
    abel
  rw [hsplit, inner_sub_left, inner_sub_left]
  have hf_eq : ⟪((1 / 2 : ℝ) * (1 + θ)) •
        ((prob.pt_piecewiseC1 (timeNode T N (k + 1)) ht1).memLp.add
          (prob.u_piecewiseC1 (timeNode T N (k + 1)) ht1).memLp_strongDiv).toLp
          (fun x ↦ deriv (fun s ↦ prob.p s x) (timeNode T N (k + 1)) +
            strongDiv (prob.u (timeNode T N (k + 1))) x) +
      ((1 / 2 : ℝ) * (1 - θ)) •
        ((prob.pt_piecewiseC1 (timeNode T N k) ht0).memLp.add
          (prob.u_piecewiseC1 (timeNode T N k) ht0).memLp_strongDiv).toLp
          (fun x ↦ deriv (fun s ↦ prob.p s x) (timeNode T N k) +
            strongDiv (prob.u (timeNode T N k)) x), w⟫_ℝ =
      ∫ x in (Ω : Set (Vec n)),
        thetaEval θ (fun j ↦ prob.f (timeNode T N j) x) k * w x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    let f1 : Vec n → ℝ := fun x ↦ deriv (fun s ↦ prob.p s x) (timeNode T N (k + 1)) +
      strongDiv (prob.u (timeNode T N (k + 1))) x
    let f0 : Vec n → ℝ := fun x ↦ deriv (fun s ↦ prob.p s x) (timeNode T N k) +
      strongDiv (prob.u (timeNode T N k)) x
    have hm1 : MemLp f1 2 (volume.restrict (Ω : Set (Vec n))) :=
      (prob.pt_piecewiseC1 (timeNode T N (k + 1)) ht1).memLp.add
        (prob.u_piecewiseC1 (timeNode T N (k + 1)) ht1).memLp_strongDiv
    have hm0 : MemLp f0 2 (volume.restrict (Ω : Set (Vec n))) :=
      (prob.pt_piecewiseC1 (timeNode T N k) ht0).memLp.add
        (prob.u_piecewiseC1 (timeNode T N k) ht0).memLp_strongDiv
    have hae_add := Lp.coeFn_add (((1 / 2 : ℝ) * (1 + θ)) • hm1.toLp f1)
      (((1 / 2 : ℝ) * (1 - θ)) • hm0.toLp f0)
    have hae_smul1 := Lp.coeFn_smul ((1 / 2 : ℝ) * (1 + θ)) (hm1.toLp f1)
    have hae_smul0 := Lp.coeFn_smul ((1 / 2 : ℝ) * (1 - θ)) (hm0.toLp f0)
    have hae_mem : ∀ᵐ x ∂volume.restrict (Ω : Set (Vec n)), x ∈ (Ω : Set (Vec n)) :=
      ae_restrict_mem Ω.isOpen.measurableSet
    filter_upwards [hm1.coeFn_toLp, hm0.coeFn_toLp, hae_add, hae_smul1, hae_smul0, hae_mem] with
      x h1 h0 hadd hs1 hs0 hxΩ
    change ⟪(((1 / 2 : ℝ) * (1 + θ)) • hm1.toLp f1 +
      ((1 / 2 : ℝ) * (1 - θ)) • hm0.toLp f0) x, w x⟫_ℝ = _
    rw [hadd]
    dsimp only [Pi.add_apply]
    rw [hs1, hs0]
    dsimp only [Pi.smul_apply]
    rw [h1, h0, smul_eq_mul, smul_eq_mul]
    dsimp only [f1, f0]
    rw [prob.mass_conservation (timeNode T N (k + 1)) ht1 x hxΩ,
      prob.mass_conservation (timeNode T N k) ht0 x hxΩ,
      RCLike.inner_apply, conj_trivial, thetaEval_def]
    simp only [smul_eq_mul]
    ring
  unfold timeTruncationResidual
  rw [inner_sub_left, inner_add_left, hf_eq]
  clear hsplit hf_eq
  linarith

/-- Pointwise a.e. representation of the time-truncation residual `ρ^{p, k, θ}`
(`arXiv:1812.04809v1`, Eq. `(39)`, lines 454–463):
`ρ^{p, k, θ}(x) = (p^{k+1}(x) - p^k(x)) / Δt - ((1+θ)/2 ∂_t p^{k+1}(x) + (1-θ)/2 ∂_t p^k(x))`. -/
lemma timeTruncationResidual_ae_eq {k : ℕ} (hk : k < N) :
    (timeTruncationResidual (prob := prob) (hT := hT) (θ := θ) (N := N) (hN := hN) hk :
        Vec n → ℝ) =ᵐ[volume.restrict (Ω : Set (Vec n))]
      fun x ↦
        (prob.p (timeNode T N (k + 1)) x - prob.p (timeNode T N k) x) / timeStep T N -
          (((1 / 2 : ℝ) * (1 + θ)) * deriv (fun s ↦ prob.p s x) (timeNode T N (k + 1)) +
            ((1 / 2 : ℝ) * (1 - θ)) * deriv (fun s ↦ prob.p s x) (timeNode T N k)) := by
  have hk1 : k + 1 ≤ N := Nat.succ_le_of_lt hk
  have hk0 : k ≤ N := hk.le
  have ht1 := timeNode_mem_Icc hT.le hN hk1
  have ht0 := timeNode_mem_Icc hT.le hN hk0
  unfold timeTruncationResidual StrongTransientProblem.pL2
  dsimp only
  rw [thetaEval_def, dite_eq_left hk1, dite_eq_left hk0]
  let f1_fn : Vec n → ℝ := fun x ↦ deriv (fun s ↦ prob.p s x) (timeNode T N (k + 1)) +
    strongDiv (prob.u (timeNode T N (k + 1))) x
  let f0_fn : Vec n → ℝ := fun x ↦ deriv (fun s ↦ prob.p s x) (timeNode T N k) +
    strongDiv (prob.u (timeNode T N k)) x
  have hm1 : MemLp f1_fn 2 (volume.restrict (Ω : Set (Vec n))) :=
    (prob.pt_piecewiseC1 (timeNode T N (k + 1)) ht1).memLp.add
      (prob.u_piecewiseC1 (timeNode T N (k + 1)) ht1).memLp_strongDiv
  have hm0 : MemLp f0_fn 2 (volume.restrict (Ω : Set (Vec n))) :=
    (prob.pt_piecewiseC1 (timeNode T N k) ht0).memLp.add
      (prob.u_piecewiseC1 (timeNode T N k) ht0).memLp_strongDiv
  set p1 := (prob.p_piecewiseC1 (timeNode T N (k + 1)) ht1).memLp.toLp
    (prob.p (timeNode T N (k + 1)))
  set p0 := (prob.p_piecewiseC1 (timeNode T N k) ht0).memLp.toLp (prob.p (timeNode T N k))
  set u1 := (prob.u_piecewiseC1 (timeNode T N (k + 1)) ht1).memLp_strongDiv.toLp
    (strongDiv (prob.u (timeNode T N (k + 1))))
  set u0 := (prob.u_piecewiseC1 (timeNode T N k) ht0).memLp_strongDiv.toLp
    (strongDiv (prob.u (timeNode T N k)))
  set f1 := hm1.toLp f1_fn
  set f0 := hm0.toLp f0_fn
  set c1 : ℝ := (1 / 2 : ℝ) * (1 + θ)
  set c0 : ℝ := (1 / 2 : ℝ) * (1 - θ)
  set dt : ℝ := timeStep T N
  filter_upwards [Lp.coeFn_sub ((1 / dt) • (p1 - p0) + (c1 • u1 + c0 • u0)) (c1 • f1 + c0 • f0),
    Lp.coeFn_add ((1 / dt) • (p1 - p0)) (c1 • u1 + c0 • u0),
    Lp.coeFn_smul (1 / dt) (p1 - p0), Lp.coeFn_sub p1 p0,
    Lp.coeFn_add (c1 • u1) (c0 • u0), Lp.coeFn_smul c1 u1, Lp.coeFn_smul c0 u0,
    Lp.coeFn_add (c1 • f1) (c0 • f0), Lp.coeFn_smul c1 f1, Lp.coeFn_smul c0 f0,
    (prob.p_piecewiseC1 (timeNode T N (k + 1)) ht1).memLp.coeFn_toLp,
    (prob.p_piecewiseC1 (timeNode T N k) ht0).memLp.coeFn_toLp,
    (prob.u_piecewiseC1 (timeNode T N (k + 1)) ht1).memLp_strongDiv.coeFn_toLp,
    (prob.u_piecewiseC1 (timeNode T N k) ht0).memLp_strongDiv.coeFn_toLp,
    hm1.coeFn_toLp, hm0.coeFn_toLp] with
    x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hp1 hp0 hu1 hu0 hf1 hf0
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hp1, hp0, hu1, hu0, hf1, hf0]
  dsimp only [f1_fn, f0_fn]
  ring

end ThetaDiscreteScheme

end Papers.arxiv_1812_04809
