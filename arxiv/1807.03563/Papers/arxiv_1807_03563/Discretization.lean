module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonella Falini, Carlotta Giannelli, Tadej
   Kanduc, Maria Lucia Sampoli, Alessandra Sestini, "An adaptive IGA-BEM with hierarchical
   B-splines based on quasi-interpolation quadrature schemes", arXiv:1807.03563 (v1),
   https://arxiv.org/abs/1807.03563, DOI: https://doi.org/10.1002/nme.5990. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1807_03563.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.NumericalAnalysis.Approximation.BSplineCalculus
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Isogeometric Galerkin Discretization of Symm's Equation (`arXiv:1807.03563v1`)

Formalization of the continuous variational problem (`BIE.tex:78–90`), Section 3.3
(`Igabem.tex:18–62`), and the Galerkin energy orthogonality identities of Section 5.1
(`Examples.tex:12–16`) of Falini, Giannelli, Kanduč, Sampoli, and Sestini, *An adaptive IGA-BEM
with hierarchical B-splines based on quasi-interpolation quadrature schemes* (`arXiv:1807.03563v1`),
proved under standard Lean axioms:

1. **Hierarchical Spline Subspaces, Continuous & Discrete Variational Problems (`BIE.tex:78–90`,
   `Igabem.tex:18–36, 45`)**:
   * Parametric and physical hierarchical B-spline combinations (`hierarchicalCombo`,
     `liftedHierarchicalCombo`), discrete Galerkin subspaces (`hierarchicalGalerkinSubspace`,
     `liftedHierarchicalSubspace`), and linear independence on $(a, b)$
     (`exists_mem_Ioo_hierarchicalCombo_ne_zero`, `hierarchicalCombo_eq_zero_iff`).
   * Slobodeckij $H^{1/2}(\Gamma)$ test space predicate (`MemBoundaryHHalf`), continuous
     variational problem `\eqref{weakpb}` (`IsSymmVariationalSolution`), discrete Galerkin problem
     `\eqref{weakpb2}` (`IsDiscreteGalerkinSolution`), restriction to active hierarchical basis
     and $S_{\mathcal{H}}$ (`isSymmVariationalSolution_restrict_basis`,
     `isSymmVariationalSolution_restrict_subspace`), and equivalence with testing over
     $S_{\mathcal{H}}$ (`isDiscreteGalerkinSolution_iff_forall_mem_span`).
2. **System Matrix, Right-Hand Sides, Positive Definiteness & Unique Solvability
   (`Igabem.tex:41–61`)**:
   * Logarithmic matrix $A$ (`igaLogMatrix`, `\eqref{Gmatrix}`), single-layer Galerkin matrix
     $-\frac{1}{2\pi} A$ (`igaGalerkinMatrix`), right-hand sides $\beta_1$, $\beta_2$, and
     $\frac{1}{2}\beta_1 - \frac{1}{2\pi}\beta_2$ (`igaRhsIndirectVec`, `igaRhsDoubleLayerVec`,
     `igaRhsDirectVec`, `\eqref{Kt}`), and equivalence with $-\frac{1}{2\pi} A\alpha = \beta$
     (`\eqref{sistlin}`).
   * Symmetry (`igaLogMatrix_isSymm`, `igaGalerkinMatrix_isSymm`), symmetric positive definiteness
     of $-\frac{1}{2\pi} A$ and negative definiteness of $A$ (`igaGalerkinMatrix_posDef`,
     `neg_igaLogMatrix_posDef`), and unique solvability (`existsUnique_mulVec_igaGalerkinMatrix`,
     `existsUnique_isDiscreteGalerkinSolution_indirect`,
     `existsUnique_isDiscreteGalerkinSolution_direct`).
3. **Galerkin Energy Norm & Orthogonality (`Examples.tex:12–16`)**:
   * Energy norm $\vertiii{\phi}^2 = \mathcal{A}(\phi, \phi)$ (`symmEnergyNormSq`), discrete
     evaluation $\vertiii{\phi_h}^2 = \alpha^\top \beta$
     (`symmEnergyNormSq_hierarchicalCombo_eq_dotProduct`), and Galerkin Pythagoras orthogonality
     $\vertiii{\phi - \phi_h}^2 = \vertiii{\phi}^2 - \vertiii{\phi_h}^2$
     (`symmEnergyNormSq_sub_eq`, `symmEnergyNormSq_sub_eq_of_isSymmVariationalSolution`).

## Main declarations

* `Papers.«arxiv-1807.03563».MemBoundaryHHalf`,
  `Papers.«arxiv-1807.03563».IsSymmVariationalSolution`,
  `Papers.«arxiv-1807.03563».memBoundaryHHalf_of_lipschitzOnWith`,
  `Papers.«arxiv-1807.03563».memBoundaryHHalf_hierarchicalBasis`,
  `Papers.«arxiv-1807.03563».isSymmVariationalSolution_restrict_basis`,
  `Papers.«arxiv-1807.03563».isSymmVariationalSolution_restrict_subspace`
* `Papers.«arxiv-1807.03563».hierarchicalCombo`,
  `Papers.«arxiv-1807.03563».liftedHierarchicalCombo`,
  `Papers.«arxiv-1807.03563».hierarchicalGalerkinSubspace`,
  `Papers.«arxiv-1807.03563».liftedHierarchicalSubspace`,
  `Papers.«arxiv-1807.03563».exists_mem_Ioo_hierarchicalCombo_ne_zero`,
  `Papers.«arxiv-1807.03563».IsDiscreteGalerkinSolution`
* `Papers.«arxiv-1807.03563».igaLogMatrix`, `Papers.«arxiv-1807.03563».igaGalerkinMatrix`,
  `Papers.«arxiv-1807.03563».igaRhsIndirectVec`, `Papers.«arxiv-1807.03563».igaRhsDoubleLayerVec`,
  `Papers.«arxiv-1807.03563».igaRhsDirectVec`, `Papers.«arxiv-1807.03563».igaGalerkinMatrix_posDef`,
  `Papers.«arxiv-1807.03563».neg_igaLogMatrix_posDef`,
  `Papers.«arxiv-1807.03563».existsUnique_mulVec_igaGalerkinMatrix`
* `Papers.«arxiv-1807.03563».symmEnergyNormSq`,
  `Papers.«arxiv-1807.03563».symmEnergyNormSq_hierarchicalCombo_eq_dotProduct`,
  `Papers.«arxiv-1807.03563».symmEnergyNormSq_sub_eq`,
  `Papers.«arxiv-1807.03563».symmEnergyNormSq_sub_eq_of_isSymmVariationalSolution`

## Source correspondence

* `BIE.tex` (`arXiv:1807.03563v1`, lines 78–90):
  `\eqref{weakpb}`, continuous bilinear/linear variational problem over $H^{1/2}(\Gamma)$.
* `Igabem.tex` (`arXiv:1807.03563v1`, lines 18–62):
  `\eqref{weakpb2}`, `\eqref{sistlin}`, `\eqref{Gmatrix}`, `\eqref{Kt}`, symmetry and SPD system.
* `Examples.tex` (`arXiv:1807.03563v1`, lines 12–16): energy norm,
  $\vertiii{\phi_h}^2 = \alpha^\top \beta$, and Galerkin orthogonality.
-/

public section

open Finset MeasureTheory
open scoped BigOperators Interval Real Matrix

namespace Papers.arxiv_1807_03563

/-! ### 1. Hierarchical Spline Combinations and Discrete Galerkin Formulation (`Igabem.tex`) -/

/-- Parametric linear combination $\sum_{j \in \mathcal{H}} \alpha_j B_j^{\mathcal{H}}(s)$ in the
active hierarchical B-spline basis (`Igabem.tex:45`). -/
noncomputable def hierarchicalCombo (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ)
    (α : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω → ℝ) (s : ℝ) : ℝ :=
  ∑ j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
    α j * BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2 s

theorem hierarchicalCombo_def (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ)
    (α : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω → ℝ) (s : ℝ) :
    hierarchicalCombo k₀ d m₀ M Ω α s = ∑ j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      α j * BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2 s := by rfl

@[simp, grind =] theorem hierarchicalCombo_apply (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ)
    (α : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω → ℝ) (s : ℝ) :
    hierarchicalCombo k₀ d m₀ M Ω α s = ∑ j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      α j * BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2 s := by rfl

/-- Physical-boundary lift $\phi_h(x) = \sum_{j \in \mathcal{H}} \alpha_j (B_j^{\mathcal{H}} \circ
\mathbf{F}^{-1})(x)$ on $\Gamma$ (`Igabem.tex:45`). -/
noncomputable def liftedHierarchicalCombo {Γ : Type*} (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ)
    (Finv : Γ → ℝ) (α : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω → ℝ) (x : Γ) : ℝ :=
  ∑ j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
    α j * liftedHierarchicalBasis k₀ d m₀ Finv j.val x

theorem liftedHierarchicalCombo_def {Γ : Type*} (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ)
    (Finv : Γ → ℝ) (α : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω → ℝ) (x : Γ) :
    liftedHierarchicalCombo k₀ d m₀ M Ω Finv α x =
      ∑ j, α j * liftedHierarchicalBasis k₀ d m₀ Finv j.val x := by rfl

@[simp, grind =] theorem liftedHierarchicalCombo_apply {Γ : Type*} (k₀ : ℕ → ℝ) (d m₀ M : ℕ)
    (Ω : ℕ → Set ℝ) (Finv : Γ → ℝ) (α : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω → ℝ) (x : Γ) :
    liftedHierarchicalCombo k₀ d m₀ M Ω Finv α x =
      ∑ j, α j * liftedHierarchicalBasis k₀ d m₀ Finv j.val x := by rfl

theorem liftedHierarchicalCombo_eq_comp {Γ : Type*} (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ)
    (Finv : Γ → ℝ) (α : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω → ℝ) (x : Γ) :
    liftedHierarchicalCombo k₀ d m₀ M Ω Finv α x =
      hierarchicalCombo k₀ d m₀ M Ω α (Finv x) := by simp

/-- Parametric hierarchical spline Galerkin subspace spanned by `activeHierarchicalBasis`. -/
noncomputable def hierarchicalGalerkinSubspace (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ) :
    Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ (Set.range fun j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω ↦
    BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2)

theorem hierarchicalGalerkinSubspace_def (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ) :
    hierarchicalGalerkinSubspace k₀ d m₀ M Ω =
      Submodule.span ℝ (Set.range fun j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω ↦
        BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2) := by rfl

/-- Physical lifted hierarchical spline subspace $S_{\mathcal{H}} = \langle B_1^{\mathcal{H}} \circ
\mathbf{F}^{-1}, \dots, B_{N_{\mathcal{H}}}^{\mathcal{H}} \circ \mathbf{F}^{-1} \rangle$
(`Igabem.tex:30–33`). -/
noncomputable def liftedHierarchicalSubspace {Γ : Type*} (k₀ : ℕ → ℝ) (d m₀ M : ℕ)
    (Ω : ℕ → Set ℝ) (Finv : Γ → ℝ) : Submodule ℝ (Γ → ℝ) :=
  Submodule.span ℝ (Set.range fun j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω ↦
    liftedHierarchicalBasis k₀ d m₀ Finv j.val)

theorem liftedHierarchicalSubspace_def {Γ : Type*} (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ)
    (Finv : Γ → ℝ) : liftedHierarchicalSubspace k₀ d m₀ M Ω Finv =
      Submodule.span ℝ (Set.range fun j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω ↦
        liftedHierarchicalBasis k₀ d m₀ Finv j.val) := by rfl

theorem mem_hierarchicalGalerkinSubspace_iff (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ)
    (ψ : ℝ → ℝ) : ψ ∈ hierarchicalGalerkinSubspace k₀ d m₀ M Ω ↔
      ∃ β : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω → ℝ,
        ψ = hierarchicalCombo k₀ d m₀ M Ω β := by
  rw [hierarchicalGalerkinSubspace_def, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨β, hβ⟩ ↦ ⟨β, hβ ▸ funext fun s ↦ by simp [hierarchicalCombo_apply]⟩,
    fun ⟨β, hβ⟩ ↦ ⟨β, hβ ▸ funext fun s ↦ by simp [hierarchicalCombo_apply]⟩⟩

theorem hierarchicalCombo_mem_hierarchicalGalerkinSubspace (k₀ : ℕ → ℝ) (d m₀ M : ℕ)
    (Ω : ℕ → Set ℝ) (α : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω → ℝ) :
    hierarchicalCombo k₀ d m₀ M Ω α ∈ hierarchicalGalerkinSubspace k₀ d m₀ M Ω :=
  (mem_hierarchicalGalerkinSubspace_iff k₀ d m₀ M Ω _).mpr ⟨α, rfl⟩

theorem mem_liftedHierarchicalSubspace_iff {Γ : Type*} (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ)
    (Finv : Γ → ℝ) (ψ : Γ → ℝ) : ψ ∈ liftedHierarchicalSubspace k₀ d m₀ M Ω Finv ↔
      ∃ β : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω → ℝ,
        ψ = liftedHierarchicalCombo k₀ d m₀ M Ω Finv β := by
  rw [liftedHierarchicalSubspace_def, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨β, hβ⟩ ↦ ⟨β, hβ ▸ funext fun x ↦ by simp [liftedHierarchicalCombo_apply]⟩,
    fun ⟨β, hβ⟩ ↦ ⟨β, hβ ▸ funext fun x ↦ by simp [liftedHierarchicalCombo_apply]⟩⟩

/-- Active hierarchical B-spline combinations are linearly independent on $(a, b)$: every nonzero
coefficient vector $\alpha \ne 0$ defines a combination `hierarchicalCombo` that does not vanish
at some interior parameter $s \in (a, b)$. -/
theorem exists_mem_Ioo_hierarchicalCombo_ne_zero {k₀ : ℕ → ℝ} {d m₀ M : ℕ} {a b : ℝ} {Ω : ℕ → Set ℝ}
    (hk₀ : BSpline.IsSimpleOpenKnot k₀ d m₀ a b)
    (hΩ : BSpline.IsNestedSubdomainHierarchy k₀ d m₀ M a b Ω)
    {α : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω → ℝ} (hα : α ≠ 0) :
    ∃ s ∈ Set.Ioo a b, hierarchicalCombo k₀ d m₀ M Ω α s ≠ 0 := by
  classical
  by_contra hzero; push Not at hzero
  let coeff : ℕ × ℕ → ℝ := fun idx ↦
    if h : idx ∈ BSpline.activeHierarchicalBasis k₀ d m₀ M Ω then α ⟨idx, h⟩ else 0
  have hsum : ∀ x ∈ Set.Ioo a b, ∑ idx ∈ BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      coeff idx * BSpline.hierarchicalBasis k₀ d m₀ idx.1 idx.2 x = 0 := fun x hx ↦ by
    rw [← Finset.sum_attach (BSpline.activeHierarchicalBasis k₀ d m₀ M Ω)]
    have heq : (∑ j ∈ (BSpline.activeHierarchicalBasis k₀ d m₀ M Ω).attach,
        coeff j.val * BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2 x) =
        hierarchicalCombo k₀ d m₀ M Ω α x := by
      rw [hierarchicalCombo_apply, Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [coeff]; rw [dite_eq_left j.property]
    rw [heq]; exact hzero x hx
  have hall := BSpline.eq_zero_of_sum_hierarchicalBasis_eq_zero_on_Ioo hk₀ hΩ coeff hsum
  apply hα; ext j
  have hj := hall j.val j.property; dsimp only [coeff] at hj; rwa [dite_eq_left j.property] at hj

/-- A hierarchical B-spline linear combination vanishes identically if and only if its coefficient
vector is zero. -/
theorem hierarchicalCombo_eq_zero_iff {k₀ : ℕ → ℝ} {d m₀ M : ℕ} {a b : ℝ} {Ω : ℕ → Set ℝ}
    (hk₀ : BSpline.IsSimpleOpenKnot k₀ d m₀ a b)
    (hΩ : BSpline.IsNestedSubdomainHierarchy k₀ d m₀ M a b Ω)
    (α : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω → ℝ) :
    hierarchicalCombo k₀ d m₀ M Ω α = 0 ↔ α = 0 :=
  ⟨fun h0 ↦ by
    by_contra hα
    obtain ⟨s, _, hs⟩ := exists_mem_Ioo_hierarchicalCombo_ne_zero hk₀ hΩ hα
    exact hs (congrFun h0 s),
   fun hα ↦ by subst hα; ext s; simp [hierarchicalCombo_apply]⟩

/-- Parameter-domain Sobolev–Slobodeckij $H^{1/2}(\Gamma)$ membership (`BIE.tex:80–84`,
`ErrorEstimator.tex:9–15`): $\psi \in L^2(\Gamma)$ and the Slobodeckij integrand
`BoundaryElement.slobodeckijIntegrand F FDeriv ψ` is integrable on `(a, b] × (a, b]`. -/
def MemBoundaryHHalf (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (ψ : ℝ → ℝ) : Prop :=
  IntegrableOn (fun t ↦ (ψ t) ^ 2 * ‖FDeriv t‖) (Set.Ioc a b) volume ∧
    IntegrableOn (BoundaryElement.slobodeckijIntegrand F FDeriv ψ)
      (Set.Ioc a b ×ˢ Set.Ioc a b) (volume.prod volume)

theorem memBoundaryHHalf_def (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (ψ : ℝ → ℝ) :
    MemBoundaryHHalf F FDeriv a b ψ ↔
      IntegrableOn (fun t ↦ (ψ t) ^ 2 * ‖FDeriv t‖) (Set.Ioc a b) volume ∧
        IntegrableOn (BoundaryElement.slobodeckijIntegrand F FDeriv ψ)
          (Set.Ioc a b ×ˢ Set.Ioc a b) (volume.prod volume) := Iff.rfl

@[simp, grind =]
theorem memBoundaryHHalf_iff (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (ψ : ℝ → ℝ) :
    MemBoundaryHHalf F FDeriv a b ψ ↔
      IntegrableOn (fun t ↦ (ψ t) ^ 2 * ‖FDeriv t‖) (Set.Ioc a b) volume ∧
        IntegrableOn (BoundaryElement.slobodeckijIntegrand F FDeriv ψ)
          (Set.Ioc a b ×ˢ Set.Ioc a b) (volume.prod volume) := Iff.rfl

/-- Any function Lipschitz on $(a, b)$ belongs to `MemBoundaryHHalf` on any regular $C^1$
chord-arc curve $F : [a, b] \to \mathbb{R}^2$. -/
theorem memBoundaryHHalf_of_lipschitzOnWith {F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)}
    {a b : ℝ} (hab : a ≤ b) (hF_cont : ContinuousOn F (Set.Icc a b))
    (hFD_cont : ContinuousOn FDeriv (Set.Icc a b))
    {c : ℝ} (hc : 0 < c)
    (hchord : ∀ s ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo a b, c * |s - t| ≤ ‖F s - F t‖)
    {ψ : ℝ → ℝ} {K : NNReal} (hψ : LipschitzOnWith K ψ (Set.Ioo a b)) :
    MemBoundaryHHalf F FDeriv a b ψ := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp [MemBoundaryHHalf]
  have hIoo_lt : volume (Set.Ioo a b) ≠ ⊤ := measure_Ioo_lt_top.ne
  have hprod_lt : (volume.prod volume) (Set.Ioo a b ×ˢ Set.Ioo a b) ≠ ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top hIoo_lt hIoo_lt
  have hψ_cont : ContinuousOn ψ (Set.Ioo a b) := hψ.continuousOn
  have hψ_meas : AEStronglyMeasurable ψ (volume.restrict (Set.Ioo a b)) :=
    hψ_cont.aestronglyMeasurable measurableSet_Ioo
  have hFD_meas : AEStronglyMeasurable FDeriv (volume.restrict (Set.Ioo a b)) :=
    (hFD_cont.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  obtain ⟨C_D, hMD_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn hFD_cont
  let M_D : ℝ := max 0 C_D
  have hMD : ∀ t ∈ Set.Icc a b, ‖FDeriv t‖ ≤ M_D :=
    fun t ht ↦ le_max_of_le_right (hMD_bd t ht)
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Set.Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  let M_ψ : ℝ := |ψ t₀| + (K : ℝ) * (b - a)
  have hMψ : ∀ t ∈ Set.Ioo a b, |ψ t| ≤ M_ψ := fun t ht ↦ by
    have hlip := (lipschitzOnWith_iff_dist_le_mul.mp hψ) t ht t₀ ht₀
    rw [Real.dist_eq, Real.dist_eq] at hlip
    have hdist : |t - t₀| ≤ b - a := by
      dsimp only [t₀]
      rw [abs_sub_le_iff]; constructor <;> linarith [ht.1, ht.2]
    have habs : |ψ t| - |ψ t₀| ≤ |ψ t - ψ t₀| := abs_sub_abs_le_abs_sub _ _
    nlinarith [show (0 : ℝ) ≤ (K : ℝ) from K.2]
  constructor
  · rw [integrableOn_congr_set_ae Ioo_ae_eq_Ioc.symm]
    refine (integrableOn_const (C := M_ψ ^ 2 * M_D) hIoo_lt).mono'
      ((hψ_meas.pow 2).mul hFD_meas.norm) ?_
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht ↦ ?_)
    have ht_icc : t ∈ Set.Icc a b := Set.Ioo_subset_Icc_self ht
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_norm]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hMψ t ht) 2) (hMD t ht_icc)
      (norm_nonneg _) (sq_nonneg _)
  · rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
      Measure.prod_restrict, ← IntegrableOn]
    have hF_oo : ContinuousOn F (Set.Ioo a b) := hF_cont.mono Set.Ioo_subset_Icc_self
    have hFD_oo : ContinuousOn FDeriv (Set.Ioo a b) := hFD_cont.mono Set.Ioo_subset_Icc_self
    have hmeas_slob : AEStronglyMeasurable (BoundaryElement.slobodeckijIntegrand F FDeriv ψ)
        ((volume.prod volume).restrict (Set.Ioo a b ×ˢ Set.Ioo a b)) := by
      have hmS : MeasurableSet (Set.Ioo a b ×ˢ Set.Ioo a b) :=
        measurableSet_Ioo.prod measurableSet_Ioo
      have hψ1 : ContinuousOn (fun p : ℝ × ℝ ↦ ψ p.1) (Set.Ioo a b ×ˢ Set.Ioo a b) :=
        hψ_cont.comp continuousOn_fst (fun _ hp ↦ hp.1)
      have hψ2 : ContinuousOn (fun p : ℝ × ℝ ↦ ψ p.2) (Set.Ioo a b ×ˢ Set.Ioo a b) :=
        hψ_cont.comp continuousOn_snd (fun _ hp ↦ hp.2)
      have hF1 : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1) (Set.Ioo a b ×ˢ Set.Ioo a b) :=
        hF_oo.comp continuousOn_fst (fun _ hp ↦ hp.1)
      have hF2 : ContinuousOn (fun p : ℝ × ℝ ↦ F p.2) (Set.Ioo a b ×ˢ Set.Ioo a b) :=
        hF_oo.comp continuousOn_snd (fun _ hp ↦ hp.2)
      have hFD1 : ContinuousOn (fun p : ℝ × ℝ ↦ FDeriv p.1) (Set.Ioo a b ×ˢ Set.Ioo a b) :=
        hFD_oo.comp continuousOn_fst (fun _ hp ↦ hp.1)
      have hFD2 : ContinuousOn (fun p : ℝ × ℝ ↦ FDeriv p.2) (Set.Ioo a b ×ˢ Set.Ioo a b) :=
        hFD_oo.comp continuousOn_snd (fun _ hp ↦ hp.2)
      have hnum : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (ψ p.1 - ψ p.2) ^ 2)
          ((volume.prod volume).restrict (Set.Ioo a b ×ˢ Set.Ioo a b)) :=
        ((hψ1.sub hψ2).pow 2).aestronglyMeasurable hmS
      have hden_inv : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (‖F p.1 - F p.2‖ ^ 2)⁻¹)
          ((volume.prod volume).restrict (Set.Ioo a b ×ˢ Set.Ioo a b)) :=
        (measurable_inv.comp_aemeasurable
          (((hF1.sub hF2).norm.pow 2).aestronglyMeasurable hmS).aemeasurable).aestronglyMeasurable
      have hD1_m : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ‖FDeriv p.1‖)
          ((volume.prod volume).restrict (Set.Ioo a b ×ˢ Set.Ioo a b)) :=
        hFD1.norm.aestronglyMeasurable hmS
      have hD2_m : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ‖FDeriv p.2‖)
          ((volume.prod volume).restrict (Set.Ioo a b ×ˢ Set.Ioo a b)) :=
        hFD2.norm.aestronglyMeasurable hmS
      have heq : BoundaryElement.slobodeckijIntegrand F FDeriv ψ = fun p : ℝ × ℝ ↦
          ((ψ p.1 - ψ p.2) ^ 2 * (‖F p.1 - F p.2‖ ^ 2)⁻¹) * ‖FDeriv p.1‖ * ‖FDeriv p.2‖ := by
        ext p; simp [BoundaryElement.slobodeckijIntegrand_def, div_eq_mul_inv]
      rw [heq]
      exact ((hnum.mul hden_inv).mul hD1_m).mul hD2_m
    refine (integrableOn_const (C := ((K : ℝ) / c) ^ 2 * M_D ^ 2) hprod_lt).mono' hmeas_slob ?_
    refine (ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)).mpr
      (ae_of_all _ fun p hp ↦ ?_)
    have hnn : 0 ≤ BoundaryElement.slobodeckijIntegrand F FDeriv ψ p :=
      BoundaryElement.slobodeckijIntegrand_nonneg F FDeriv ψ p
    rw [Real.norm_of_nonneg hnn, BoundaryElement.slobodeckijIntegrand_apply,
      BoundaryElement.slobodeckijKernel_def]
    have hD1 : ‖FDeriv p.1‖ ≤ M_D := hMD p.1 (Set.Ioo_subset_Icc_self hp.1)
    have hD2 : ‖FDeriv p.2‖ ≤ M_D := hMD p.2 (Set.Ioo_subset_Icc_self hp.2)
    have hkern : (ψ p.1 - ψ p.2) ^ 2 / ‖F p.1 - F p.2‖ ^ 2 ≤ ((K : ℝ) / c) ^ 2 := by
      rcases eq_or_ne p.1 p.2 with h12 | h12
      · rw [h12, sub_self, zero_pow two_ne_zero, zero_div]; positivity
      · have hch := hchord p.1 hp.1 p.2 hp.2
        have hch_pos : 0 < c * |p.1 - p.2| := mul_pos hc (abs_pos.mpr (sub_ne_zero.mpr h12))
        have hlip := (lipschitzOnWith_iff_dist_le_mul.mp hψ) p.1 hp.1 p.2 hp.2
        rw [Real.dist_eq, Real.dist_eq] at hlip
        have hnum : (ψ p.1 - ψ p.2) ^ 2 ≤ ((K : ℝ) * |p.1 - p.2|) ^ 2 := by
          rw [← sq_abs (ψ p.1 - ψ p.2)]
          exact pow_le_pow_left₀ (abs_nonneg _) hlip 2
        have hden : (c * |p.1 - p.2|) ^ 2 ≤ ‖F p.1 - F p.2‖ ^ 2 :=
          pow_le_pow_left₀ hch_pos.le hch 2
        have hdiv : (ψ p.1 - ψ p.2) ^ 2 / ‖F p.1 - F p.2‖ ^ 2 ≤
            ((K : ℝ) * |p.1 - p.2|) ^ 2 / (c * |p.1 - p.2|) ^ 2 :=
          div_le_div₀ (by positivity) hnum (sq_pos_of_pos hch_pos) hden
        have hne : |p.1 - p.2| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr h12)
        refine hdiv.trans_eq ?_
        field_simp [hne, hc.ne']
    have hM_nn : 0 ≤ M_D := le_max_left _ _
    calc (ψ p.1 - ψ p.2) ^ 2 / ‖F p.1 - F p.2‖ ^ 2 * ‖FDeriv p.1‖ * ‖FDeriv p.2‖
        ≤ ((K : ℝ) / c) ^ 2 * M_D * M_D :=
          mul_le_mul (mul_le_mul hkern hD1 (norm_nonneg _) (by positivity)) hD2
            (norm_nonneg _) (by positivity)
      _ = ((K : ℝ) / c) ^ 2 * M_D ^ 2 := by ring

private lemma exists_poly_eq_basis_on_no_knot {k : ℕ → ℝ} (hk : Monotone k) {u v : ℝ}
    (hnok : ∀ r : ℕ, k r ∉ Set.Ioo u v) :
    ∀ q j : ℕ, ∃ P : Polynomial ℝ, ∀ x ∈ Set.Ioo u v, BSpline.basis k q j x = P.eval x
  | 0, j => by
    have hj : k j ≤ u ∨ v ≤ k j := by
      by_contra h; push Not at h; exact hnok j ⟨h.1, h.2⟩
    have hj1 : k (j + 1) ≤ u ∨ v ≤ k (j + 1) := by
      by_contra h; push Not at h; exact hnok (j + 1) ⟨h.1, h.2⟩
    rcases hj with hju | hvj
    · rcases hj1 with hj1u | hvj1
      · refine ⟨0, fun x hx ↦ ?_⟩
        rw [BSpline.basis_zero_apply, ite_eq_right (fun h ↦ by linarith [h.2, hx.1])]
        simp
      · refine ⟨1, fun x hx ↦ ?_⟩
        rw [BSpline.basis_zero_apply, ite_eq_left ⟨hju.trans hx.1.le, hx.2.trans_le hvj1⟩]
        simp
    · refine ⟨0, fun x hx ↦ ?_⟩
      rw [BSpline.basis_zero_apply, ite_eq_right (fun h ↦ by linarith [h.1, hx.2])]
      simp
  | q + 1, j => by
    obtain ⟨P₁, hP₁⟩ := exists_poly_eq_basis_on_no_knot hk hnok q j
    obtain ⟨P₂, hP₂⟩ := exists_poly_eq_basis_on_no_knot hk hnok q (j + 1)
    let Q₁ : Polynomial ℝ := if k (j + q + 1) = k j then 0
      else Polynomial.C ((k (j + q + 1) - k j)⁻¹) * (Polynomial.X - Polynomial.C (k j)) * P₁
    let Q₂ : Polynomial ℝ := if k (j + q + 2) = k (j + 1) then 0
      else Polynomial.C ((k (j + q + 2) - k (j + 1))⁻¹) *
        (Polynomial.C (k (j + q + 2)) - Polynomial.X) * P₂
    refine ⟨Q₁ + Q₂, fun x hx ↦ ?_⟩
    rw [BSpline.basis_succ_apply, Polynomial.eval_add]
    congr 1
    · dsimp only [Q₁]
      split_ifs <;> simp [hP₁ x hx, div_eq_inv_mul, mul_assoc]
    · dsimp only [Q₂]
      split_ifs <;> simp [hP₂ x hx, div_eq_inv_mul, mul_assoc]

private lemma lipschitzOnWith_basis_on_span {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (j c : ℕ) :
    ∃ K : NNReal, LipschitzOnWith K (BSpline.basis k d j)
      (Set.Ioo (k (d + c)) (k (d + c + 1))) := by
  have hnok : ∀ r : ℕ, k r ∉ Set.Ioo (k (d + c)) (k (d + c + 1)) := fun r hr ↦ by
    rcases le_or_gt r (d + c) with hle | hgt
    · linarith [hk.monotone hle, hr.1]
    · linarith [hk.monotone hgt, hr.2]
  obtain ⟨P, hP⟩ := exists_poly_eq_basis_on_no_knot hk.monotone hnok d j
  have hcont_deriv : Continuous fun x : ℝ ↦ (Polynomial.derivative P).eval x :=
    Polynomial.induction_on' (Polynomial.derivative P)
      (fun p₁ p₂ hp₁ hp₂ ↦ by simp only [Polynomial.eval_add]; fun_prop)
      fun _ _ ↦ by simp only [Polynomial.eval_monomial]; fun_prop
  obtain ⟨C₀, hbd⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont_deriv.continuousOn : ContinuousOn _ (Set.Icc a b))
  let M₀ : ℝ := max 0 C₀
  have hM₀_nn : 0 ≤ M₀ := le_max_left _ _
  let K : NNReal := ⟨M₀, hM₀_nn⟩
  have hP_lip : LipschitzOnWith K (fun x ↦ P.eval x) (Set.Icc a b) := by
    refine (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun x ↦ (Polynomial.derivative P).eval x) (fun x _ ↦ ?_) fun x hx ↦ ?_
    · exact P.hasDerivAt x |>.hasDerivWithinAt
    · change ‖(Polynomial.derivative P).eval x‖ ≤ M₀
      exact le_max_of_le_right (hbd x hx)
  have hsub : Set.Ioo (k (d + c)) (k (d + c + 1)) ⊆ Set.Icc a b := fun x hx ↦
    ⟨(hk.mem_Icc (d + c)).1.trans hx.1.le, hx.2.le.trans (hk.mem_Icc (d + c + 1)).2⟩
  refine ⟨K, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [hP x hx, hP y hy]
  exact (lipschitzOnWith_iff_dist_le_mul.mp (hP_lip.mono hsub)) x hx y hy

private lemma continuousAt_basis_of_isSimpleOpenKnot {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (hd : 1 ≤ d) {j : ℕ}
    (hj : j < BSpline.numBasis d m) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    ContinuousAt (BSpline.basis k d j) x := by
  let t : ℤ → ℝ := fun q ↦
    if q < 0 then a + (q : ℝ)
    else if q < (m : ℤ) then k q.toNat
    else b + ((q - (m : ℤ) + 1 : ℤ) : ℝ)
  have ht_mono : Monotone t := fun q₁ q₂ hq ↦ by
    have hab : a ≤ b := hk.lt_endpoints.le
    dsimp only [t]
    split_ifs with h1 h2 h3 h4 h5 h6
    · gcongr
    · have h1r : (q₁ : ℝ) ≤ 0 := Int.cast_nonpos.mpr h1.le
      linarith [(hk.mem_Icc q₂.toNat).1]
    · have h1r : (q₁ : ℝ) ≤ 0 := Int.cast_nonpos.mpr h1.le
      have h2r : (0 : ℝ) ≤ ((q₂ - (m : ℤ) + 1 : ℤ) : ℝ) := by
        exact_mod_cast (by omega : (0 : ℤ) ≤ q₂ - (m : ℤ) + 1)
      linarith
    · omega
    · exact hk.monotone (Int.toNat_le_toNat hq)
    · have h2r : (0 : ℝ) ≤ ((q₂ - (m : ℤ) + 1 : ℤ) : ℝ) := by
        exact_mod_cast (by omega : (0 : ℤ) ≤ q₂ - (m : ℤ) + 1)
      linarith [(hk.mem_Icc q₁.toNat).2]
    · omega
    · omega
    · gcongr
  have hm_lt : j + d + 1 < m := by rw [BSpline.numBasis_def] at hj; omega
  have heq : BSpline.basis k d j = BSpline.zBasis t d (1 + (j : ℤ)) := by
    ext y
    rw [BSpline.zBasis_eq_basis_shift t 1 d j y]
    refine BSpline.basis_congr_knots d j y fun q _ hq2 ↦ ?_
    have hqm : q < m := by omega
    have hidx : 1 + (q : ℤ) - 1 = (q : ℤ) := by omega
    dsimp only [t]
    rw [hidx, ite_eq_right (by omega : ¬ (q : ℤ) < 0),
      ite_eq_left (by omega : (q : ℤ) < (m : ℤ))]
    rfl
  rw [heq]
  refine BSpline.continuousAt_zBasis_of_knotMult_le ht_mono d (1 + (j : ℤ)) x ?_
  have hcard : BSpline.knotMult t (1 + (j : ℤ) - 1) (1 + (j : ℤ) + (d : ℤ)) x ≤ 1 := by
    rw [BSpline.knotMult_apply, Finset.card_le_one]
    intro q₁ hq₁ q₂ hq₂
    simp only [Finset.mem_filter, Finset.mem_Icc] at hq₁ hq₂
    have hmem_k : ∀ q : ℤ, 1 + (j : ℤ) - 1 ≤ q → q ≤ 1 + (j : ℤ) + (d : ℤ) →
        t q = x → q.toNat ∈ Set.Icc d (m - d - 1) ∧ q = (q.toNat : ℤ) :=
      fun q hql hqr htx ↦ by
      have hq0 : 0 ≤ q := by omega
      have hqm : q < (m : ℤ) := by omega
      have hteq : t q = k q.toNat := by
        dsimp only [t]; rw [ite_eq_right (not_lt.mpr hq0), ite_eq_left hqm]
      rw [hteq] at htx
      have h1 : d ≤ q.toNat := by
        by_contra hlt
        linarith [hk.left_clamped (by omega : q.toNat ≤ d), hx.1]
      have h2 : q.toNat ≤ m - d - 1 := by
        by_contra hlt
        linarith [hk.right_clamped (by omega : m - d - 1 ≤ q.toNat), hx.2]
      exact ⟨⟨h1, h2⟩, (Int.toNat_of_nonneg hq0).symm⟩
    obtain ⟨hm1, hq1_nat⟩ := hmem_k q₁ hq₁.1.1 hq₁.1.2 hq₁.2
    obtain ⟨hm2, hq2_nat⟩ := hmem_k q₂ hq₂.1.1 hq₂.1.2 hq₂.2
    have hkeq : k q₁.toNat = k q₂.toNat := by
      have h1 : t q₁ = k q₁.toNat := by
        dsimp only [t]
        rw [ite_eq_right (by omega : ¬ q₁ < 0), ite_eq_left (by omega : q₁ < (m : ℤ))]
      have h2 : t q₂ = k q₂.toNat := by
        dsimp only [t]
        rw [ite_eq_right (by omega : ¬ q₂ < 0), ite_eq_left (by omega : q₂ < (m : ℤ))]
      linarith [hq₁.2, hq₂.2]
    have hnat := hk.strictMonoOn.injOn hm1 hm2 hkeq
    rw [hq1_nat, hq2_nat, hnat]
  exact hcard.trans hd

private lemma lipschitzOnWith_Ioo_splice {f : ℝ → ℝ} {K : NNReal} {u w v : ℝ}
    (huw : u < w) (hwv : w < v) (h1 : LipschitzOnWith K f (Set.Ioo u w))
    (h2 : LipschitzOnWith K f (Set.Ioo w v)) (hc : ContinuousAt f w) :
    LipschitzOnWith K f (Set.Ioo u v) := by
  rw [lipschitzOnWith_iff_dist_le_mul] at h1 h2 ⊢
  have h1w : ∀ x ∈ Set.Ioo u w, dist (f x) (f w) ≤ (K : ℝ) * dist x w := fun x hx ↦ by
    have : (nhdsWithin w (Set.Ioo u w)).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsLT huw]; infer_instance
    have hL : Filter.Tendsto (fun z ↦ dist (f x) (f z)) (nhdsWithin w (Set.Ioo u w))
        (nhds (dist (f x) (f w))) :=
      continuousWithinAt_const.dist hc.continuousWithinAt
    have hR : Filter.Tendsto (fun z ↦ (K : ℝ) * dist x z) (nhdsWithin w (Set.Ioo u w))
        (nhds ((K : ℝ) * dist x w)) :=
      continuousWithinAt_const.mul (continuousWithinAt_const.dist continuousWithinAt_id)
    refine le_of_tendsto_of_tendsto hL hR ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact h1 x hx z hz
  have hw2 : ∀ y ∈ Set.Ioo w v, dist (f w) (f y) ≤ (K : ℝ) * dist w y := fun y hy ↦ by
    have : (nhdsWithin w (Set.Ioo w v)).NeBot := left_nhdsWithin_Ioo_neBot hwv
    have hL : Filter.Tendsto (fun z ↦ dist (f z) (f y)) (nhdsWithin w (Set.Ioo w v))
        (nhds (dist (f w) (f y))) :=
      hc.continuousWithinAt.dist continuousWithinAt_const
    have hR : Filter.Tendsto (fun z ↦ (K : ℝ) * dist z y) (nhdsWithin w (Set.Ioo w v))
        (nhds ((K : ℝ) * dist w y)) :=
      continuousWithinAt_const.mul (continuousWithinAt_id.dist continuousWithinAt_const)
    refine le_of_tendsto_of_tendsto hL hR ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact h2 z hz y hy
  intro x hx y hy
  rcases lt_trichotomy x w with hxw | hxw_eq | hwx
  · rcases lt_trichotomy y w with hyw | hyw_eq | hwy
    · exact h1 x ⟨hx.1, hxw⟩ y ⟨hy.1, hyw⟩
    · rw [hyw_eq]; exact h1w x ⟨hx.1, hxw⟩
    · calc dist (f x) (f y) ≤ dist (f x) (f w) + dist (f w) (f y) := dist_triangle _ _ _
        _ ≤ (K : ℝ) * dist x w + (K : ℝ) * dist w y :=
          add_le_add (h1w x ⟨hx.1, hxw⟩) (hw2 y ⟨hwy, hy.2⟩)
        _ = (K : ℝ) * dist x y := by
          rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hxw),
            abs_of_neg (sub_neg.mpr hwy), abs_of_neg (sub_neg.mpr (hxw.trans hwy))]; ring
  · rw [hxw_eq]
    rcases lt_trichotomy y w with hyw | hyw_eq | hwy
    · rw [dist_comm, dist_comm w y]; exact h1w y ⟨hy.1, hyw⟩
    · rw [hyw_eq]; simp
    · exact hw2 y ⟨hwy, hy.2⟩
  · rcases lt_trichotomy y w with hyw | hyw_eq | hwy
    · rw [dist_comm, dist_comm x y]
      calc dist (f y) (f x) ≤ dist (f y) (f w) + dist (f w) (f x) := dist_triangle _ _ _
        _ ≤ (K : ℝ) * dist y w + (K : ℝ) * dist w x :=
          add_le_add (h1w y ⟨hy.1, hyw⟩) (hw2 x ⟨hwx, hx.2⟩)
        _ = (K : ℝ) * dist y x := by
          rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hyw),
            abs_of_neg (sub_neg.mpr hwx), abs_of_neg (sub_neg.mpr (hyw.trans hwx))]; ring
    · rw [hyw_eq, dist_comm, dist_comm x w]; exact hw2 x ⟨hwx, hx.2⟩
    · exact h2 x ⟨hwx, hx.2⟩ y ⟨hwy, hy.2⟩

/-- Every degree $d \ge 1$ B-spline basis function on a simple open knot sequence is Lipschitz on
$(a, b)$. -/
theorem exists_lipschitzOnWith_basis_Ioo {k : ℕ → ℝ} {d m : ℕ} {a b : ℝ}
    (hk : BSpline.IsSimpleOpenKnot k d m a b) (hd : 1 ≤ d) (j : ℕ) :
    ∃ K : NNReal, LipschitzOnWith K (BSpline.basis k d j) (Set.Ioo a b) := by
  by_cases hj : j < BSpline.numBasis d m
  · let S := BSpline.numSpans d m
    have hS_pos : 0 < S := hk.numSpans_pos
    choose Kc hKc using fun c : Fin S ↦ lipschitzOnWith_basis_on_span hk j c.val
    let K : NNReal := Finset.univ.sup Kc
    have hspan : ∀ c < S, LipschitzOnWith K (BSpline.basis k d j)
        (Set.Ioo (k (d + c)) (k (d + c + 1))) := fun c hc ↦
      (hKc ⟨c, hc⟩).weaken (Finset.le_sup (f := Kc) (Finset.mem_univ (⟨c, hc⟩ : Fin S)))
    have hind : ∀ n : ℕ, 1 ≤ n → n ≤ S →
        LipschitzOnWith K (BSpline.basis k d j) (Set.Ioo (k d) (k (d + n))) := by
      intro n hn1 hnS
      induction n with
      | zero => omega
      | succ n ih =>
        rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · simpa using hspan 0 hS_pos
        · have hprev := ih (Nat.succ_le_of_lt hn_pos) (Nat.le_of_succ_le hnS)
          have hcur := hspan n hnS
          have hlt1 : k d < k (d + n) := by
            have hs0 := hk.strictMono_span (c := 0) hS_pos
            simp only [add_zero] at hs0
            have hle := hk.monotone (by omega : d + 1 ≤ d + n)
            linarith
          have hlt2 : k (d + n) < k (d + n + 1) := hk.strictMono_span hnS
          have hmem : k (d + n) ∈ Set.Ioo a b := by
            have hda : k d = a := hk.left_clamped le_rfl
            have hSb : k (d + S) = b := by
              have : m - d - 1 = d + S := by
                have := hk.two_mul_le; rw [show S = BSpline.numSpans d m by rfl,
                  BSpline.numSpans_def]; omega
              rw [← this]; exact hk.right_clamped le_rfl
            have hle1 : k (d + n + 1) ≤ k (d + S) := hk.monotone (by omega)
            exact ⟨hda ▸ hlt1, hSb ▸ hlt2.trans_le hle1⟩
          exact lipschitzOnWith_Ioo_splice hlt1 hlt2 hprev hcur
            (continuousAt_basis_of_isSimpleOpenKnot hk hd hj hmem)
    have hfull := hind S hS_pos le_rfl
    have hda : k d = a := hk.left_clamped le_rfl
    have hSb : k (d + S) = b := by
      have : m - d - 1 = d + S := by
        have := hk.two_mul_le; rw [show S = BSpline.numSpans d m by rfl,
          BSpline.numSpans_def]; omega
      rw [← this]; exact hk.right_clamped le_rfl
    rw [hda, hSb] at hfull
    exact ⟨K, hfull⟩
  · refine ⟨0, ?_⟩
    have hzero : ∀ x ∈ Set.Ioo a b, BSpline.basis k d j x = 0 := fun x hx ↦ by
      have hjb : m - d - 1 ≤ j := by rw [BSpline.numBasis_def] at hj; omega
      exact BSpline.basis_eq_zero_of_lt hk.monotone
        (hx.2.trans_le ((hk.right_clamped le_rfl).symm.trans_le (hk.monotone hjb)))
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy; rw [hzero x hx, hzero y hy, dist_self]; positivity

/-- Every degree $d \ge 1$ hierarchical B-spline belongs to `MemBoundaryHHalf` on any regular
$C^1$ chord-arc curve $F : [a, b] \to \mathbb{R}^2$. -/
theorem memBoundaryHHalf_hierarchicalBasis {F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)}
    {k₀ : ℕ → ℝ} {d m₀ : ℕ} {a b : ℝ} (hk₀ : BSpline.IsSimpleOpenKnot k₀ d m₀ a b)
    (hd : 1 ≤ d) (hF_cont : ContinuousOn F (Set.Icc a b))
    (hFD_cont : ContinuousOn FDeriv (Set.Icc a b))
    {c : ℝ} (hc : 0 < c)
    (hchord : ∀ s ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo a b, c * |s - t| ≤ ‖F s - F t‖)
    (ℓ j : ℕ) :
    MemBoundaryHHalf F FDeriv a b (BSpline.hierarchicalBasis k₀ d m₀ ℓ j) := by
  have hkℓ := BSpline.isSimpleOpenKnot_iteratedBisectKnot hk₀ ℓ
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_basis_Ioo hkℓ hd j
  have heq : BSpline.hierarchicalBasis k₀ d m₀ ℓ j =
      BSpline.basis (BSpline.iteratedBisectKnot k₀ d m₀ ℓ) d j := by
    ext x; rw [BSpline.hierarchicalBasis_apply, BSpline.basisAtLevel_apply]
  rw [heq]
  exact memBoundaryHHalf_of_lipschitzOnWith hk₀.lt_endpoints.le hF_cont hFD_cont hc hchord hK

/-- Continuous variational formulation `\eqref{weakpb}` of Symm's boundary integral equation
(`BIE.tex:79–84`): $\mathcal{A}(\phi, \psi) = \mathcal{F}(\psi)$ for every test function
$\psi \in H^{1/2}(\Gamma)$ (`MemBoundaryHHalf`). -/
def IsSymmVariationalSolution (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (f φ : ℝ → ℝ) : Prop :=
  ∀ ψ : ℝ → ℝ, MemBoundaryHHalf F FDeriv a b ψ →
    symmBilinearForm F FDeriv a b φ ψ = symmLinearForm FDeriv a b f ψ

theorem isSymmVariationalSolution_def (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (f φ : ℝ → ℝ) :
    IsSymmVariationalSolution F FDeriv a b f φ ↔
      ∀ ψ : ℝ → ℝ, MemBoundaryHHalf F FDeriv a b ψ →
        symmBilinearForm F FDeriv a b φ ψ = symmLinearForm FDeriv a b f ψ := by rfl

@[simp, grind =]
theorem isSymmVariationalSolution_iff (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (f φ : ℝ → ℝ) :
    IsSymmVariationalSolution F FDeriv a b f φ ↔
      ∀ ψ : ℝ → ℝ, MemBoundaryHHalf F FDeriv a b ψ →
        symmBilinearForm F FDeriv a b φ ψ = symmLinearForm FDeriv a b f ψ := by rfl

/-- Discrete Galerkin variational formulation `\eqref{weakpb2}` (`Igabem.tex:22–27`):
$\mathcal{A}(\phi_h, B_i^{\mathcal{H}}) = \mathcal{F}(B_i^{\mathcal{H}})$ for every active
hierarchical basis element $i \in \mathcal{H}$, where $\phi_h = \sum_j \alpha_j B_j^{\mathcal{H}}$.
-/
def IsDiscreteGalerkinSolution (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ) (f : ℝ → ℝ)
    (α : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω → ℝ) : Prop :=
  ∀ i : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
    symmBilinearForm F FDeriv a b (hierarchicalCombo k₀ d m₀ M Ω α)
      (BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2) =
    symmLinearForm FDeriv a b f (BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2)

theorem isDiscreteGalerkinSolution_def (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ) (f : ℝ → ℝ)
    (α : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω → ℝ) :
    IsDiscreteGalerkinSolution F FDeriv a b k₀ d m₀ M Ω f α ↔
      ∀ i : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
        symmBilinearForm F FDeriv a b (hierarchicalCombo k₀ d m₀ M Ω α)
          (BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2) =
        symmLinearForm FDeriv a b f (BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2) := by rfl

@[simp, grind =] theorem isDiscreteGalerkinSolution_iff (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2))
    (a b : ℝ) (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ) (f : ℝ → ℝ)
    (α : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω → ℝ) :
    IsDiscreteGalerkinSolution F FDeriv a b k₀ d m₀ M Ω f α ↔
      ∀ i : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
        symmBilinearForm F FDeriv a b (hierarchicalCombo k₀ d m₀ M Ω α)
          (BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2) =
        symmLinearForm FDeriv a b f (BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2) := by rfl

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ}
    {a b : ℝ} (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, g i t) volume a b :=
  (IntervalIntegrable.sum s hg).congr fun t _ ↦ Finset.sum_apply t s g

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ}
    {a b : ℝ} (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, g i t) = ∑ i ∈ s, ∫ t in a..b, g i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i₀ s hi₀ ih =>
    have h1 : IntervalIntegrable (g i₀) volume a b := hg i₀ (Finset.mem_insert_self i₀ s)
    have h2 : IntervalIntegrable (fun t ↦ ∑ i ∈ s, g i t) volume a b :=
      intervalIntegrable_finset_sum s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hcongr : (∫ t in a..b, ∑ i ∈ insert i₀ s, g i t) =
        ∫ t in a..b, (g i₀ t + ∑ i ∈ s, g i t) :=
      intervalIntegral.integral_congr fun t _ ↦ Finset.sum_insert hi₀
    rw [hcongr, intervalIntegral.integral_add h1 h2, Finset.sum_insert hi₀,
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma symmBilinearForm_right_hierarchicalCombo
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (k₀ : ℕ → ℝ) (d m₀ M : ℕ)
    (Ω : ℕ → Set ℝ) (φ : ℝ → ℝ) (β : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω → ℝ)
    (hLHS : ∀ i : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      IntervalIntegrable (fun s ↦ BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s *
        BoundaryElement.singleLayerPotentialParam F FDeriv a b φ (F s) *
        BoundaryElement.curveSpeed FDeriv s) volume a b) :
    symmBilinearForm F FDeriv a b φ (hierarchicalCombo k₀ d m₀ M Ω β) =
      ∑ i : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
        β i * symmBilinearForm F FDeriv a b φ
          (BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2) := by
  simp only [symmBilinearForm_apply, BoundaryElement.singleLayerFormParam_def,
    hierarchicalCombo_apply]
  rw [intervalIntegral.integral_congr fun s _ ↦ show _ =
    ∑ i : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      β i * (BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s *
        BoundaryElement.singleLayerPotentialParam F FDeriv a b φ (F s) *
        BoundaryElement.curveSpeed FDeriv s) by simp [Finset.sum_mul, mul_assoc],
    intervalIntegral_finset_sum Finset.univ fun i _ ↦ (hLHS i).const_mul (β i)]
  exact Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_const_mul (β i) _

private lemma symmLinearForm_hierarchicalCombo
    (FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (k₀ : ℕ → ℝ) (d m₀ M : ℕ)
    (Ω : ℕ → Set ℝ) (f : ℝ → ℝ) (β : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω → ℝ)
    (hRHS : ∀ i : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      IntervalIntegrable (fun s ↦ BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s * f s *
        ‖FDeriv s‖) volume a b) :
    symmLinearForm FDeriv a b f (hierarchicalCombo k₀ d m₀ M Ω β) =
      ∑ i : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
        β i * symmLinearForm FDeriv a b f (BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2) := by
  simp only [symmLinearForm_apply, BoundaryElement.boundaryL2Inner_def, hierarchicalCombo_apply]
  rw [intervalIntegral.integral_congr fun s _ ↦ show _ =
    ∑ i : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      β i * (BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s * f s * ‖FDeriv s‖) by
    simp [Finset.sum_mul, mul_assoc],
    intervalIntegral_finset_sum Finset.univ fun i _ ↦ (hRHS i).const_mul (β i)]
  exact Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_const_mul (β i) _

/-- Equivalence between basis-wise Galerkin testing (`IsDiscreteGalerkinSolution`) and testing
against every $\psi_h \in S_{\mathcal{H}}$ (`\eqref{weakpb2}`, `Igabem.tex:22–27`). -/
theorem isDiscreteGalerkinSolution_iff_forall_mem_span
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (k₀ : ℕ → ℝ) (d m₀ M : ℕ)
    (Ω : ℕ → Set ℝ) (f : ℝ → ℝ) (α : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω → ℝ)
    (hLHS : ∀ i : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      IntervalIntegrable (fun s ↦ BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s *
        BoundaryElement.singleLayerPotentialParam F FDeriv a b
          (hierarchicalCombo k₀ d m₀ M Ω α) (F s) *
        BoundaryElement.curveSpeed FDeriv s) volume a b)
    (hRHS : ∀ i : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      IntervalIntegrable (fun s ↦ BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s * f s *
        ‖FDeriv s‖) volume a b) :
    IsDiscreteGalerkinSolution F FDeriv a b k₀ d m₀ M Ω f α ↔
      ∀ ψ_h ∈ hierarchicalGalerkinSubspace k₀ d m₀ M Ω,
        symmBilinearForm F FDeriv a b (hierarchicalCombo k₀ d m₀ M Ω α) ψ_h =
          symmLinearForm FDeriv a b f ψ_h := by
  constructor
  · intro hsol ψ_h hψ
    obtain ⟨β, rfl⟩ := (mem_hierarchicalGalerkinSubspace_iff k₀ d m₀ M Ω ψ_h).mp hψ
    rw [symmBilinearForm_right_hierarchicalCombo F FDeriv a b k₀ d m₀ M Ω _ β hLHS,
      symmLinearForm_hierarchicalCombo FDeriv a b k₀ d m₀ M Ω f β hRHS]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hsol i]
  · exact fun hspan i ↦ hspan _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Restricting a continuous variational solution (`\eqref{weakpb}`, `IsSymmVariationalSolution`)
to active hierarchical basis functions lying in `MemBoundaryHHalf`. -/
theorem isSymmVariationalSolution_restrict_basis
    {F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} {f φ : ℝ → ℝ}
    (hsol : IsSymmVariationalSolution F FDeriv a b f φ)
    (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ)
    (hmem : ∀ i : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      MemBoundaryHHalf F FDeriv a b (BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2))
    (i : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω) :
    symmBilinearForm F FDeriv a b φ (BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2) =
      symmLinearForm FDeriv a b f (BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2) :=
  hsol _ (hmem i)

/-- Restricting a continuous variational solution (`\eqref{weakpb}`, `IsSymmVariationalSolution`)
to every test function $\psi_h \in S_{\mathcal{H}}$. -/
theorem isSymmVariationalSolution_restrict_subspace
    {F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} {f φ : ℝ → ℝ}
    (hsol : IsSymmVariationalSolution F FDeriv a b f φ)
    {k₀ : ℕ → ℝ} {d m₀ M : ℕ} {Ω : ℕ → Set ℝ}
    (hmem : ∀ i : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      MemBoundaryHHalf F FDeriv a b (BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2))
    (hout : ∀ i : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      IntervalIntegrable (fun s ↦ BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s *
        BoundaryElement.singleLayerPotentialParam F FDeriv a b φ (F s) *
        BoundaryElement.curveSpeed FDeriv s) volume a b)
    (hRHS : ∀ i : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      IntervalIntegrable (fun s ↦ BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s * f s *
        ‖FDeriv s‖) volume a b)
    {ψ_h : ℝ → ℝ} (hψ : ψ_h ∈ hierarchicalGalerkinSubspace k₀ d m₀ M Ω) :
    symmBilinearForm F FDeriv a b φ ψ_h = symmLinearForm FDeriv a b f ψ_h := by
  obtain ⟨β, rfl⟩ := (mem_hierarchicalGalerkinSubspace_iff k₀ d m₀ M Ω ψ_h).mp hψ
  rw [symmBilinearForm_right_hierarchicalCombo F FDeriv a b k₀ d m₀ M Ω φ β hout,
    symmLinearForm_hierarchicalCombo FDeriv a b k₀ d m₀ M Ω f β hRHS]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hsol _ (hmem i)]

/-! ### 2. System Matrix, Right-Hand Sides, Positive Definiteness, and Unique Solvability -/

/-- Logarithmic interaction matrix $A^{(i,j)}$ (`\eqref{Gmatrix}`, `Igabem.tex:52–53`):
$A^{(i,j)} = \int_\Gamma (B_i^{\mathcal{H}} \circ \mathbf{F}^{-1})(x) \int_\Gamma U(x, y)
(B_j^{\mathcal{H}} \circ \mathbf{F}^{-1})(y)\,d\gamma_y\,d\gamma_x$. -/
noncomputable def igaLogMatrix (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ) :
    Matrix (BSpline.activeHierarchicalBasis k₀ d m₀ M Ω)
      (BSpline.activeHierarchicalBasis k₀ d m₀ M Ω) ℝ :=
  Matrix.of fun i j ↦ BoundaryElement.logKernelEntry F FDeriv a b
    (BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2)
    (BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2)

theorem igaLogMatrix_def (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ) :
    igaLogMatrix F FDeriv a b k₀ d m₀ M Ω = Matrix.of fun i j ↦
      BoundaryElement.logKernelEntry F FDeriv a b
        (BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2)
        (BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2) := by rfl

@[simp, grind =] theorem igaLogMatrix_apply (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ) (i j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω) :
    igaLogMatrix F FDeriv a b k₀ d m₀ M Ω i j = BoundaryElement.logKernelEntry F FDeriv a b
      (BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2)
      (BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2) := by rfl

/-- Single-layer Galerkin matrix $-\frac{1}{2\pi} A$ appearing on the left-hand side of
`\eqref{sistlin}` (`Igabem.tex:43`). -/
noncomputable def igaGalerkinMatrix (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ) :
    Matrix (BSpline.activeHierarchicalBasis k₀ d m₀ M Ω)
      (BSpline.activeHierarchicalBasis k₀ d m₀ M Ω) ℝ :=
  -(1 / (2 * Real.pi)) • igaLogMatrix F FDeriv a b k₀ d m₀ M Ω

theorem igaGalerkinMatrix_def (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ) : igaGalerkinMatrix F FDeriv a b k₀ d m₀ M Ω =
      -(1 / (2 * Real.pi)) • igaLogMatrix F FDeriv a b k₀ d m₀ M Ω := by rfl

@[simp, grind =] theorem igaGalerkinMatrix_apply (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ) (i j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω) :
    igaGalerkinMatrix F FDeriv a b k₀ d m₀ M Ω i j =
      -(1 / (2 * Real.pi)) * igaLogMatrix F FDeriv a b k₀ d m₀ M Ω i j := by rfl

theorem igaGalerkinMatrix_apply_eq_symmBilinearForm (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2))
    (a b : ℝ) (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ)
    (i j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω) :
    igaGalerkinMatrix F FDeriv a b k₀ d m₀ M Ω i j =
      symmBilinearForm F FDeriv a b (BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2)
        (BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2) := by
  rw [igaGalerkinMatrix_apply, igaLogMatrix_apply, symmBilinearForm_apply,
    BoundaryElement.singleLayerFormParam_eq_neg_logKernelEntry]

/-- Indirect right-hand side vector $\beta_1^{(i)} = \int_\Gamma u_D(x)(B_i^{\mathcal{H}} \circ
\mathbf{F}^{-1})(x)\,d\gamma_x$ (`\eqref{Kt}`, `Igabem.tex:58`). -/
noncomputable def igaRhsIndirectVec (FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ) (uD : ℝ → ℝ)
    (i : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω) : ℝ :=
  BoundaryElement.boundaryL2Inner FDeriv a b
    (BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2) uD

theorem igaRhsIndirectVec_def (FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ) (uD : ℝ → ℝ)
    (i : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω) :
    igaRhsIndirectVec FDeriv a b k₀ d m₀ M Ω uD i = BoundaryElement.boundaryL2Inner FDeriv a b
      (BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2) uD := by rfl

@[simp, grind =] theorem igaRhsIndirectVec_apply (FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ) (uD : ℝ → ℝ)
    (i : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω) :
    igaRhsIndirectVec FDeriv a b k₀ d m₀ M Ω uD i = BoundaryElement.boundaryL2Inner FDeriv a b
      (BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2) uD := by rfl

/-- Double-layer normal-derivative moment vector $\beta_2^{(i)}$ (`\eqref{Kt}`, `Igabem.tex:59–61`):
$\beta_2^{(i)} = \int_\Gamma (B_i^{\mathcal{H}} \circ \mathbf{F}^{-1})(x)
\int_\Gamma \frac{\partial U}{\partial n_y}(x, y) u_D(y)\,d\gamma_y\,d\gamma_x$. -/
noncomputable def igaRhsDoubleLayerVec (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ) (uD : ℝ → ℝ)
    (i : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω) : ℝ :=
  ∫ s in a..b, BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s *
    (∫ t in a..b, normalDerivLogKernel (F s) (F t) (BoundaryElement.outerUnitNormalParam FDeriv t) *
      uD t * BoundaryElement.curveSpeed FDeriv t) * BoundaryElement.curveSpeed FDeriv s

theorem igaRhsDoubleLayerVec_def (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ) (uD : ℝ → ℝ)
    (i : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω) :
    igaRhsDoubleLayerVec F FDeriv a b k₀ d m₀ M Ω uD i =
      ∫ s in a..b, BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s *
        (∫ t in a..b, normalDerivLogKernel (F s) (F t)
          (BoundaryElement.outerUnitNormalParam FDeriv t) * uD t *
          BoundaryElement.curveSpeed FDeriv t) * BoundaryElement.curveSpeed FDeriv s := by rfl

@[simp, grind =] theorem igaRhsDoubleLayerVec_apply (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2))
    (a b : ℝ) (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ) (uD : ℝ → ℝ)
    (i : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω) :
    igaRhsDoubleLayerVec F FDeriv a b k₀ d m₀ M Ω uD i =
      ∫ s in a..b, BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s *
        (∫ t in a..b, normalDerivLogKernel (F s) (F t)
          (BoundaryElement.outerUnitNormalParam FDeriv t) * uD t *
          BoundaryElement.curveSpeed FDeriv t) * BoundaryElement.curveSpeed FDeriv s := by rfl

/-- Direct right-hand side vector $\beta = \frac{1}{2}\beta_1 - \frac{1}{2\pi}\beta_2$ for the
direct interior Symm formulation (`Igabem.tex:56–61`). -/
noncomputable def igaRhsDirectVec (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ) (uD : ℝ → ℝ) :
    BSpline.activeHierarchicalBasis k₀ d m₀ M Ω → ℝ :=
  (1 / 2 : ℝ) • igaRhsIndirectVec FDeriv a b k₀ d m₀ M Ω uD -
    (1 / (2 * Real.pi)) • igaRhsDoubleLayerVec F FDeriv a b k₀ d m₀ M Ω uD

theorem igaRhsDirectVec_def (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ) (uD : ℝ → ℝ) :
    igaRhsDirectVec F FDeriv a b k₀ d m₀ M Ω uD =
      (1 / 2 : ℝ) • igaRhsIndirectVec FDeriv a b k₀ d m₀ M Ω uD -
        (1 / (2 * Real.pi)) • igaRhsDoubleLayerVec F FDeriv a b k₀ d m₀ M Ω uD := by rfl

@[simp, grind =] theorem igaRhsDirectVec_apply (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ) (uD : ℝ → ℝ)
    (i : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω) :
    igaRhsDirectVec F FDeriv a b k₀ d m₀ M Ω uD i =
      (1 / 2 : ℝ) * igaRhsIndirectVec FDeriv a b k₀ d m₀ M Ω uD i -
        (1 / (2 * Real.pi)) * igaRhsDoubleLayerVec F FDeriv a b k₀ d m₀ M Ω uD i := by rfl

/-- Expansion of `symmBilinearForm` on `hierarchicalCombo` as the matrix-vector product
$-(1 / (2\pi)) (A\alpha)_i$. -/
theorem symmBilinearForm_hierarchicalCombo_eq_mulVec
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ)
    (α : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω → ℝ)
    (hin : ∀ j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω, ∀ s ∈ Set.uIcc a b,
      IntervalIntegrable (fun t ↦ BoundaryElement.singleLayerKernel (F s) (F t) *
        BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2 t *
        BoundaryElement.curveSpeed FDeriv t) volume a b)
    (hout : ∀ i j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      IntervalIntegrable (fun s ↦ BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s *
        BoundaryElement.singleLayerPotentialParam F FDeriv a b
          (BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2) (F s) *
        BoundaryElement.curveSpeed FDeriv s) volume a b)
    (i : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω) :
    symmBilinearForm F FDeriv a b (hierarchicalCombo k₀ d m₀ M Ω α)
        (BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2) =
      (-(1 / (2 * Real.pi)) • (igaLogMatrix F FDeriv a b k₀ d m₀ M Ω *ᵥ α)) i := by
  have hpot : ∀ s ∈ Set.uIcc a b,
      BoundaryElement.singleLayerPotentialParam F FDeriv a b
        (hierarchicalCombo k₀ d m₀ M Ω α) (F s) =
      ∑ j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
        α j * BoundaryElement.singleLayerPotentialParam F FDeriv a b
          (BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2) (F s) := fun s hs ↦ by
    simp only [BoundaryElement.singleLayerPotentialParam_def, hierarchicalCombo_apply]
    rw [intervalIntegral.integral_congr fun t _ ↦ show _ =
      ∑ j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
        α j * (BoundaryElement.singleLayerKernel (F s) (F t) *
          BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2 t *
          BoundaryElement.curveSpeed FDeriv t) by
      simp [Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_left_comm],
      intervalIntegral_finset_sum Finset.univ fun j _ ↦ (hin j s hs).const_mul (α j)]
    exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul (α j) _
  rw [symmBilinearForm_apply, BoundaryElement.singleLayerFormParam_def,
    intervalIntegral.integral_congr fun s hs ↦ show _ =
      ∑ j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
        α j * (BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s *
          BoundaryElement.singleLayerPotentialParam F FDeriv a b
            (BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2) (F s) *
          BoundaryElement.curveSpeed FDeriv s) by
      rw [hpot s hs]; simp [Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_left_comm],
    intervalIntegral_finset_sum Finset.univ fun j _ ↦ (hout i j).const_mul (α j)]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum,
    igaLogMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, ← BoundaryElement.singleLayerFormParam_def,
    BoundaryElement.singleLayerFormParam_eq_neg_logKernelEntry]
  ring

private lemma intervalIntegrable_hierarchicalCombo_singleLayer
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ)
    (α : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω → ℝ)
    (hin : ∀ j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω, ∀ s ∈ Set.uIcc a b,
      IntervalIntegrable (fun t ↦ BoundaryElement.singleLayerKernel (F s) (F t) *
        BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2 t *
        BoundaryElement.curveSpeed FDeriv t) volume a b)
    (hout : ∀ i j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      IntervalIntegrable (fun s ↦ BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s *
        BoundaryElement.singleLayerPotentialParam F FDeriv a b
          (BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2) (F s) *
        BoundaryElement.curveSpeed FDeriv s) volume a b)
    (i : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω) :
    IntervalIntegrable (fun s ↦ BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s *
      BoundaryElement.singleLayerPotentialParam F FDeriv a b
        (hierarchicalCombo k₀ d m₀ M Ω α) (F s) *
      BoundaryElement.curveSpeed FDeriv s) volume a b := by
  have heq : ∀ s ∈ Set.uIcc a b,
      BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s *
        BoundaryElement.singleLayerPotentialParam F FDeriv a b
          (hierarchicalCombo k₀ d m₀ M Ω α) (F s) * BoundaryElement.curveSpeed FDeriv s =
      ∑ j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
        α j * (BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s *
          BoundaryElement.singleLayerPotentialParam F FDeriv a b
            (BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2) (F s) *
          BoundaryElement.curveSpeed FDeriv s) := fun s hs ↦ by
    simp only [BoundaryElement.singleLayerPotentialParam_def, hierarchicalCombo_apply]
    rw [intervalIntegral.integral_congr fun t _ ↦ show _ =
      ∑ j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
        α j * (BoundaryElement.singleLayerKernel (F s) (F t) *
          BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2 t *
          BoundaryElement.curveSpeed FDeriv t) by
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
      intervalIntegral_finset_sum Finset.univ fun j _ ↦ (hin j s hs).const_mul (α j)]
    simp only [intervalIntegral.integral_const_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  exact (intervalIntegrable_finset_sum Finset.univ
    fun j _ ↦ (hout i j).const_mul (α j)).congr fun s hs ↦ (heq s (Set.uIoc_subset_uIcc hs)).symm

/-- Quadratic-form evaluation connecting `igaGalerkinMatrix` (`-\frac{1}{2\pi} A`) to Symm's
bilinear form $\mathcal{A}(\phi_h, \phi_h)$ on `hierarchicalCombo` (`Igabem.tex:43–53`). -/
theorem dotProduct_igaGalerkinMatrix_mulVec
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ)
    (α : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω → ℝ)
    (hin : ∀ j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω, ∀ s ∈ Set.uIcc a b,
      IntervalIntegrable (fun t ↦ BoundaryElement.singleLayerKernel (F s) (F t) *
        BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2 t *
        BoundaryElement.curveSpeed FDeriv t) volume a b)
    (hout : ∀ i j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      IntervalIntegrable (fun s ↦ BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s *
        BoundaryElement.singleLayerPotentialParam F FDeriv a b
          (BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2) (F s) *
        BoundaryElement.curveSpeed FDeriv s) volume a b) :
    dotProduct α (igaGalerkinMatrix F FDeriv a b k₀ d m₀ M Ω *ᵥ α) =
      symmBilinearForm F FDeriv a b (hierarchicalCombo k₀ d m₀ M Ω α)
        (hierarchicalCombo k₀ d m₀ M Ω α) := by
  rw [symmBilinearForm_right_hierarchicalCombo F FDeriv a b k₀ d m₀ M Ω _ α
    (intervalIntegrable_hierarchicalCombo_singleLayer F FDeriv a b k₀ d m₀ M Ω α hin hout),
    dotProduct, igaGalerkinMatrix_def, Matrix.smul_mulVec]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [symmBilinearForm_hierarchicalCombo_eq_mulVec F FDeriv a b k₀ d m₀ M Ω α hin hout i]

/-- Quadratic-form evaluation for the raw logarithmic matrix `igaLogMatrix` (`\eqref{Gmatrix}`):
$\alpha^\top (A\alpha) = -2\pi\,\mathcal{A}(\phi_h, \phi_h)$. -/
theorem dotProduct_igaLogMatrix_mulVec
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ)
    (α : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω → ℝ)
    (hin : ∀ j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω, ∀ s ∈ Set.uIcc a b,
      IntervalIntegrable (fun t ↦ BoundaryElement.singleLayerKernel (F s) (F t) *
        BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2 t *
        BoundaryElement.curveSpeed FDeriv t) volume a b)
    (hout : ∀ i j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      IntervalIntegrable (fun s ↦ BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s *
        BoundaryElement.singleLayerPotentialParam F FDeriv a b
          (BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2) (F s) *
        BoundaryElement.curveSpeed FDeriv s) volume a b) :
    dotProduct α (igaLogMatrix F FDeriv a b k₀ d m₀ M Ω *ᵥ α) =
      -(2 * Real.pi) * symmBilinearForm F FDeriv a b (hierarchicalCombo k₀ d m₀ M Ω α)
        (hierarchicalCombo k₀ d m₀ M Ω α) := by
  have hgal := dotProduct_igaGalerkinMatrix_mulVec F FDeriv a b k₀ d m₀ M Ω α hin hout
  rw [igaGalerkinMatrix_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hgal
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  rw [← hgal]; field_simp [hpi]

/-- **Indirect IgA-BEM algebraic equivalence** (`\eqref{weakpb2}` $\leftrightarrow$
`\eqref{sistlin}`, `Igabem.tex:22–58`): `IsDiscreteGalerkinSolution` for `symmRhsIndirect uD` is
equivalent to $-\frac{1}{2\pi} A\alpha = \beta_1$. -/
theorem isDiscreteGalerkinSolution_indirect_iff_mulVec
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ)
    (uD : ℝ → ℝ) (α : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω → ℝ)
    (hin : ∀ j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω, ∀ s ∈ Set.uIcc a b,
      IntervalIntegrable (fun t ↦ BoundaryElement.singleLayerKernel (F s) (F t) *
        BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2 t *
        BoundaryElement.curveSpeed FDeriv t) volume a b)
    (hout : ∀ i j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      IntervalIntegrable (fun s ↦ BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s *
        BoundaryElement.singleLayerPotentialParam F FDeriv a b
          (BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2) (F s) *
        BoundaryElement.curveSpeed FDeriv s) volume a b) :
    IsDiscreteGalerkinSolution F FDeriv a b k₀ d m₀ M Ω (symmRhsIndirect uD) α ↔
      -(1 / (2 * Real.pi)) • (igaLogMatrix F FDeriv a b k₀ d m₀ M Ω *ᵥ α) =
        igaRhsIndirectVec FDeriv a b k₀ d m₀ M Ω uD := by
  rw [isDiscreteGalerkinSolution_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [symmBilinearForm_hierarchicalCombo_eq_mulVec F FDeriv a b k₀ d m₀ M Ω α hin hout i,
    symmLinearForm_apply, show symmRhsIndirect uD = uD from funext (symmRhsIndirect_apply uD),
    igaRhsIndirectVec_apply]

/-- **Direct IgA-BEM algebraic equivalence** (`\eqref{weakpb2}` $\leftrightarrow$
`\eqref{sistlin}`, `Igabem.tex:22–61`): `IsDiscreteGalerkinSolution` for `symmRhsDirect` is
equivalent to $-\frac{1}{2\pi} A\alpha = \frac{1}{2}\beta_1 - \frac{1}{2\pi}\beta_2$. -/
theorem isDiscreteGalerkinSolution_direct_iff_mulVec
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ)
    (uD : ℝ → ℝ) (α : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω → ℝ)
    (hin : ∀ j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω, ∀ s ∈ Set.uIcc a b,
      IntervalIntegrable (fun t ↦ BoundaryElement.singleLayerKernel (F s) (F t) *
        BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2 t *
        BoundaryElement.curveSpeed FDeriv t) volume a b)
    (hout : ∀ i j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      IntervalIntegrable (fun s ↦ BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s *
        BoundaryElement.singleLayerPotentialParam F FDeriv a b
          (BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2) (F s) *
        BoundaryElement.curveSpeed FDeriv s) volume a b)
    (hDL₁ : ∀ i : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      IntervalIntegrable (fun s ↦ BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s * uD s *
        ‖FDeriv s‖) volume a b)
    (hDL₂ : ∀ i : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      IntervalIntegrable (fun s ↦ BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s *
        (∫ t in a..b, normalDerivLogKernel (F s) (F t)
          (BoundaryElement.outerUnitNormalParam FDeriv t) * uD t *
          BoundaryElement.curveSpeed FDeriv t) * BoundaryElement.curveSpeed FDeriv s) volume a b) :
    IsDiscreteGalerkinSolution F FDeriv a b k₀ d m₀ M Ω (symmRhsDirect F FDeriv a b uD) α ↔
      -(1 / (2 * Real.pi)) • (igaLogMatrix F FDeriv a b k₀ d m₀ M Ω *ᵥ α) =
        igaRhsDirectVec F FDeriv a b k₀ d m₀ M Ω uD := by
  rw [isDiscreteGalerkinSolution_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [symmBilinearForm_hierarchicalCombo_eq_mulVec F FDeriv a b k₀ d m₀ M Ω α hin hout i]
  have hrhs : symmLinearForm FDeriv a b (symmRhsDirect F FDeriv a b uD)
      (BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2) =
      igaRhsDirectVec F FDeriv a b k₀ d m₀ M Ω uD i := by
    rw [symmLinearForm_apply, BoundaryElement.boundaryL2Inner_def, igaRhsDirectVec_apply,
      igaRhsIndirectVec_apply, BoundaryElement.boundaryL2Inner_def, igaRhsDoubleLayerVec_apply,
      intervalIntegral.integral_congr fun s _ ↦ show _ =
        (1 / 2 : ℝ) * (BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s * uD s * ‖FDeriv s‖) -
          (1 / (2 * Real.pi)) * (BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s *
            (∫ t in a..b, normalDerivLogKernel (F s) (F t)
              (BoundaryElement.outerUnitNormalParam FDeriv t) * uD t *
              BoundaryElement.curveSpeed FDeriv t) * BoundaryElement.curveSpeed FDeriv s) by
        rw [symmRhsDirect_apply, doubleLayerPotentialParam_apply, BoundaryElement.curveSpeed_def]
        ring,
      intervalIntegral.integral_sub ((hDL₁ i).const_mul _) ((hDL₂ i).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hrhs]

/-- Symmetry (`Matrix.IsSymm`) of `igaLogMatrix` (`Igabem.tex:49`). -/
theorem igaLogMatrix_isSymm {F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    {k₀ : ℕ → ℝ} {d m₀ M : ℕ} {Ω : ℕ → Set ℝ} (hab : a ≤ b)
    (hint : ∀ i j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      IntegrableOn (fun p : ℝ × ℝ ↦ BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 p.1 *
        BoundaryElement.singleLayerKernel (F p.1) (F p.2) *
        BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2 p.2 *
        BoundaryElement.curveSpeed FDeriv p.1 * BoundaryElement.curveSpeed FDeriv p.2)
        (Set.Ioc a b ×ˢ Set.Ioc a b) (volume.prod volume)) :
    (igaLogMatrix F FDeriv a b k₀ d m₀ M Ω).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by
    rw [igaLogMatrix_apply, igaLogMatrix_apply]
    exact BoundaryElement.logKernelEntry_comm hab (hint j i)

/-- Symmetry (`Matrix.IsSymm`) of `igaGalerkinMatrix` (`-(1 / (2 * Real.pi)) • A`). -/
theorem igaGalerkinMatrix_isSymm {F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    {k₀ : ℕ → ℝ} {d m₀ M : ℕ} {Ω : ℕ → Set ℝ} (hab : a ≤ b)
    (hint : ∀ i j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      IntegrableOn (fun p : ℝ × ℝ ↦ BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 p.1 *
        BoundaryElement.singleLayerKernel (F p.1) (F p.2) *
        BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2 p.2 *
        BoundaryElement.curveSpeed FDeriv p.1 * BoundaryElement.curveSpeed FDeriv p.2)
        (Set.Ioc a b ×ˢ Set.Ioc a b) (volume.prod volume)) :
    (igaGalerkinMatrix F FDeriv a b k₀ d m₀ M Ω).IsSymm := by
  rw [igaGalerkinMatrix_def]; exact (igaLogMatrix_isSymm hab hint).smul _

/-- **Symmetric positive definiteness of the single-layer IgA-BEM Galerkin matrix**
`-\frac{1}{2\pi} A` (`Igabem.tex:43, 49`): whenever Symm's bilinear form $\mathcal{A}$ is strictly
positive on every hierarchical spline combination in $S_{\mathcal{H}}$ that does not vanish
identically on $(a, b)$, `igaGalerkinMatrix` is symmetric positive definite (`Matrix.PosDef`). -/
theorem igaGalerkinMatrix_posDef {F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    {k₀ : ℕ → ℝ} {d m₀ M : ℕ} {Ω : ℕ → Set ℝ}
    (hk₀ : BSpline.IsSimpleOpenKnot k₀ d m₀ a b)
    (hΩ : BSpline.IsNestedSubdomainHierarchy k₀ d m₀ M a b Ω)
    (hint : ∀ i j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      IntegrableOn (fun p : ℝ × ℝ ↦ BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 p.1 *
        BoundaryElement.singleLayerKernel (F p.1) (F p.2) *
        BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2 p.2 *
        BoundaryElement.curveSpeed FDeriv p.1 * BoundaryElement.curveSpeed FDeriv p.2)
        (Set.Ioc a b ×ˢ Set.Ioc a b) (volume.prod volume))
    (hin : ∀ j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω, ∀ s ∈ Set.uIcc a b,
      IntervalIntegrable (fun t ↦ BoundaryElement.singleLayerKernel (F s) (F t) *
        BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2 t *
        BoundaryElement.curveSpeed FDeriv t) volume a b)
    (hout : ∀ i j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      IntervalIntegrable (fun s ↦ BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s *
        BoundaryElement.singleLayerPotentialParam F FDeriv a b
          (BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2) (F s) *
        BoundaryElement.curveSpeed FDeriv s) volume a b)
    (hcoer : ∀ ψ ∈ hierarchicalGalerkinSubspace k₀ d m₀ M Ω,
      (∃ s ∈ Set.Ioo a b, ψ s ≠ 0) → 0 < symmBilinearForm F FDeriv a b ψ ψ) :
    (igaGalerkinMatrix F FDeriv a b k₀ d m₀ M Ω).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (igaGalerkinMatrix_isSymm hk₀.lt_endpoints.le hint))
    fun α hα ↦ ?_
  rw [star_trivial, dotProduct_igaGalerkinMatrix_mulVec F FDeriv a b k₀ d m₀ M Ω α hin hout]
  exact hcoer (hierarchicalCombo k₀ d m₀ M Ω α)
    (hierarchicalCombo_mem_hierarchicalGalerkinSubspace k₀ d m₀ M Ω α)
    (exists_mem_Ioo_hierarchicalCombo_ne_zero hk₀ hΩ hα)

/-- **Symmetric negative definiteness of the raw logarithmic matrix $A$** (`\eqref{Gmatrix}`):
under the hypotheses of `igaGalerkinMatrix_posDef`, $-A$ is symmetric positive definite
(`(-igaLogMatrix).PosDef`), confirming that $-\frac{1}{2\pi} A$ (rather than $A$) is the positive
definite matrix in `\eqref{sistlin}`. -/
theorem neg_igaLogMatrix_posDef {F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    {k₀ : ℕ → ℝ} {d m₀ M : ℕ} {Ω : ℕ → Set ℝ}
    (hk₀ : BSpline.IsSimpleOpenKnot k₀ d m₀ a b)
    (hΩ : BSpline.IsNestedSubdomainHierarchy k₀ d m₀ M a b Ω)
    (hint : ∀ i j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      IntegrableOn (fun p : ℝ × ℝ ↦ BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 p.1 *
        BoundaryElement.singleLayerKernel (F p.1) (F p.2) *
        BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2 p.2 *
        BoundaryElement.curveSpeed FDeriv p.1 * BoundaryElement.curveSpeed FDeriv p.2)
        (Set.Ioc a b ×ˢ Set.Ioc a b) (volume.prod volume))
    (hin : ∀ j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω, ∀ s ∈ Set.uIcc a b,
      IntervalIntegrable (fun t ↦ BoundaryElement.singleLayerKernel (F s) (F t) *
        BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2 t *
        BoundaryElement.curveSpeed FDeriv t) volume a b)
    (hout : ∀ i j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      IntervalIntegrable (fun s ↦ BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s *
        BoundaryElement.singleLayerPotentialParam F FDeriv a b
          (BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2) (F s) *
        BoundaryElement.curveSpeed FDeriv s) volume a b)
    (hcoer : ∀ ψ ∈ hierarchicalGalerkinSubspace k₀ d m₀ M Ω,
      (∃ s ∈ Set.Ioo a b, ψ s ≠ 0) → 0 < symmBilinearForm F FDeriv a b ψ ψ) :
    (-igaLogMatrix F FDeriv a b k₀ d m₀ M Ω).PosDef := by
  have hpd := igaGalerkinMatrix_posDef hk₀ hΩ hint hin hout hcoer
  have heq : -igaLogMatrix F FDeriv a b k₀ d m₀ M Ω =
      (2 * Real.pi) • igaGalerkinMatrix F FDeriv a b k₀ d m₀ M Ω := by
    rw [igaGalerkinMatrix_def, smul_smul]
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    rw [show (2 * Real.pi) * -(1 / (2 * Real.pi)) = -1 by field_simp [hpi], neg_one_smul]
  rw [heq]; exact Matrix.PosDef.smul hpd (by positivity : 0 < 2 * Real.pi)

/-- **Unique solvability of the discrete IgA-BEM linear system `\eqref{sistlin}`**
(`Igabem.tex:41–49`): whenever `igaGalerkinMatrix` (`-\frac{1}{2\pi} A`) is symmetric positive
definite, every right-hand side $\beta \in \mathbb{R}^{N_{\mathcal{H}}}$ admits a unique discrete
coefficient vector $\alpha$ solving $-\frac{1}{2\pi} A\alpha = \beta$. -/
theorem existsUnique_mulVec_igaGalerkinMatrix {F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    {k₀ : ℕ → ℝ} {d m₀ M : ℕ} {Ω : ℕ → Set ℝ}
    (hposDef : (igaGalerkinMatrix F FDeriv a b k₀ d m₀ M Ω).PosDef)
    (β : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω → ℝ) :
    ∃! α : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω → ℝ,
      -(1 / (2 * Real.pi)) • (igaLogMatrix F FDeriv a b k₀ d m₀ M Ω *ᵥ α) = β := by
  classical
  let G := igaGalerkinMatrix F FDeriv a b k₀ d m₀ M Ω
  have hG : ∀ α, -(1 / (2 * Real.pi)) • (igaLogMatrix F FDeriv a b k₀ d m₀ M Ω *ᵥ α) = G *ᵥ α :=
    fun α ↦ by rw [← Matrix.smul_mulVec, ← igaGalerkinMatrix_def]
  simp_rw [hG]
  have hdet : IsUnit G.det := isUnit_iff_ne_zero.mpr hposDef.det_pos.ne'
  refine ⟨G⁻¹ *ᵥ β, ?_, fun α hα ↦ ?_⟩
  · dsimp only; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hdet, Matrix.one_mulVec]
  · dsimp only at hα
    rw [← hα, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hdet, Matrix.one_mulVec]

/-- **Unique solvability of the indirect discrete Galerkin problem `\eqref{weakpb2}`**
(`Igabem.tex:22–58`) when `igaGalerkinMatrix` is positive definite. -/
theorem existsUnique_isDiscreteGalerkinSolution_indirect
    {F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    {k₀ : ℕ → ℝ} {d m₀ M : ℕ} {Ω : ℕ → Set ℝ} (uD : ℝ → ℝ)
    (hposDef : (igaGalerkinMatrix F FDeriv a b k₀ d m₀ M Ω).PosDef)
    (hin : ∀ j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω, ∀ s ∈ Set.uIcc a b,
      IntervalIntegrable (fun t ↦ BoundaryElement.singleLayerKernel (F s) (F t) *
        BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2 t *
        BoundaryElement.curveSpeed FDeriv t) volume a b)
    (hout : ∀ i j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      IntervalIntegrable (fun s ↦ BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s *
        BoundaryElement.singleLayerPotentialParam F FDeriv a b
          (BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2) (F s) *
        BoundaryElement.curveSpeed FDeriv s) volume a b) :
    ∃! α : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω → ℝ,
      IsDiscreteGalerkinSolution F FDeriv a b k₀ d m₀ M Ω (symmRhsIndirect uD) α := by
  simp_rw [isDiscreteGalerkinSolution_indirect_iff_mulVec F FDeriv a b k₀ d m₀ M Ω uD _ hin hout]
  exact existsUnique_mulVec_igaGalerkinMatrix hposDef (igaRhsIndirectVec FDeriv a b k₀ d m₀ M Ω uD)

/-- **Unique solvability of the direct discrete Galerkin problem `\eqref{weakpb2}`**
(`Igabem.tex:22–61`) when `igaGalerkinMatrix` is positive definite. -/
theorem existsUnique_isDiscreteGalerkinSolution_direct
    {F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    {k₀ : ℕ → ℝ} {d m₀ M : ℕ} {Ω : ℕ → Set ℝ} (uD : ℝ → ℝ)
    (hposDef : (igaGalerkinMatrix F FDeriv a b k₀ d m₀ M Ω).PosDef)
    (hin : ∀ j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω, ∀ s ∈ Set.uIcc a b,
      IntervalIntegrable (fun t ↦ BoundaryElement.singleLayerKernel (F s) (F t) *
        BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2 t *
        BoundaryElement.curveSpeed FDeriv t) volume a b)
    (hout : ∀ i j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      IntervalIntegrable (fun s ↦ BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s *
        BoundaryElement.singleLayerPotentialParam F FDeriv a b
          (BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2) (F s) *
        BoundaryElement.curveSpeed FDeriv s) volume a b)
    (hDL₁ : ∀ i : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      IntervalIntegrable (fun s ↦ BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s * uD s *
        ‖FDeriv s‖) volume a b)
    (hDL₂ : ∀ i : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      IntervalIntegrable (fun s ↦ BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s *
        (∫ t in a..b, normalDerivLogKernel (F s) (F t)
          (BoundaryElement.outerUnitNormalParam FDeriv t) * uD t *
          BoundaryElement.curveSpeed FDeriv t) * BoundaryElement.curveSpeed FDeriv s) volume a b) :
    ∃! α : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω → ℝ,
      IsDiscreteGalerkinSolution F FDeriv a b k₀ d m₀ M Ω (symmRhsDirect F FDeriv a b uD) α := by
  simp_rw [isDiscreteGalerkinSolution_direct_iff_mulVec F FDeriv a b k₀ d m₀ M Ω uD _
    hin hout hDL₁ hDL₂]
  exact existsUnique_mulVec_igaGalerkinMatrix hposDef
    (igaRhsDirectVec F FDeriv a b k₀ d m₀ M Ω uD)

/-! ### 3. Galerkin Energy Norm, Orthogonality, and Discrete Energy Formula (`Examples.tex`) -/

/-- Squared energy norm $\vertiii{\phi}^2 := \langle V\phi, \phi \rangle_{L^2(\Gamma)} =
\mathcal{A}(\phi, \phi)$ induced by the single-layer operator $V$ (`Examples.tex:12–14`). -/
noncomputable def symmEnergyNormSq (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (φ : ℝ → ℝ) : ℝ := symmBilinearForm F FDeriv a b φ φ

theorem symmEnergyNormSq_def (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (φ : ℝ → ℝ) :
    symmEnergyNormSq F FDeriv a b φ = symmBilinearForm F FDeriv a b φ φ := by rfl

@[simp, grind =] theorem symmEnergyNormSq_apply (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ)
    (φ : ℝ → ℝ) : symmEnergyNormSq F FDeriv a b φ = symmBilinearForm F FDeriv a b φ φ := by rfl

/-- Discrete energy identity $\vertiii{\phi_h}^2 = \alpha^\top \beta$ (`Examples.tex:15`) for any
vector $\alpha$ satisfying $-\frac{1}{2\pi} A\alpha = \beta$. -/
theorem symmEnergyNormSq_hierarchicalCombo_eq_dotProduct
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ)
    (α β : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω → ℝ)
    (hsys : -(1 / (2 * Real.pi)) • (igaLogMatrix F FDeriv a b k₀ d m₀ M Ω *ᵥ α) = β)
    (hin : ∀ j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω, ∀ s ∈ Set.uIcc a b,
      IntervalIntegrable (fun t ↦ BoundaryElement.singleLayerKernel (F s) (F t) *
        BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2 t *
        BoundaryElement.curveSpeed FDeriv t) volume a b)
    (hout : ∀ i j : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      IntervalIntegrable (fun s ↦ BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s *
        BoundaryElement.singleLayerPotentialParam F FDeriv a b
          (BSpline.hierarchicalBasis k₀ d m₀ j.val.1 j.val.2) (F s) *
        BoundaryElement.curveSpeed FDeriv s) volume a b) :
    symmEnergyNormSq F FDeriv a b (hierarchicalCombo k₀ d m₀ M Ω α) = dotProduct α β := by
  rw [symmEnergyNormSq_apply,
    ← dotProduct_igaGalerkinMatrix_mulVec F FDeriv a b k₀ d m₀ M Ω α hin hout,
    igaGalerkinMatrix_def, Matrix.smul_mulVec, hsys]

/-- **Galerkin energy orthogonality** (`Examples.tex:15`): if $\phi$ and $\phi_h =
\mathrm{hierarchicalCombo}\ \alpha$ both satisfy the Galerkin equations on $S_{\mathcal{H}}$ and
$\mathcal{A}(\phi, \phi_h) = \mathcal{A}(\phi_h, \phi)$, then
$\vertiii{\phi - \phi_h}^2 = \vertiii{\phi}^2 - \vertiii{\phi_h}^2$. -/
theorem symmEnergyNormSq_sub_eq
    (F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (k₀ : ℕ → ℝ) (d m₀ M : ℕ) (Ω : ℕ → Set ℝ)
    (f φ : ℝ → ℝ) (α : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω → ℝ)
    (hφ : ∀ i : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      symmBilinearForm F FDeriv a b φ (BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2) =
        symmLinearForm FDeriv a b f (BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2))
    (hφh : IsDiscreteGalerkinSolution F FDeriv a b k₀ d m₀ M Ω f α)
    (hsymm : symmBilinearForm F FDeriv a b φ (hierarchicalCombo k₀ d m₀ M Ω α) =
      symmBilinearForm F FDeriv a b (hierarchicalCombo k₀ d m₀ M Ω α) φ)
    (hin_φ : ∀ s ∈ Set.uIcc a b, IntervalIntegrable (fun t ↦
      BoundaryElement.singleLayerKernel (F s) (F t) * φ t *
        BoundaryElement.curveSpeed FDeriv t) volume a b)
    (hin_φh : ∀ s ∈ Set.uIcc a b, IntervalIntegrable (fun t ↦
      BoundaryElement.singleLayerKernel (F s) (F t) * hierarchicalCombo k₀ d m₀ M Ω α t *
        BoundaryElement.curveSpeed FDeriv t) volume a b)
    (hout_φ_i : ∀ i : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      IntervalIntegrable (fun s ↦ BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s *
        BoundaryElement.singleLayerPotentialParam F FDeriv a b φ (F s) *
        BoundaryElement.curveSpeed FDeriv s) volume a b)
    (hout_φh_i : ∀ i : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      IntervalIntegrable (fun s ↦ BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s *
        BoundaryElement.singleLayerPotentialParam F FDeriv a b
          (hierarchicalCombo k₀ d m₀ M Ω α) (F s) * BoundaryElement.curveSpeed FDeriv s) volume a b)
    (hout_φ_φ : IntervalIntegrable (fun s ↦
      φ s * BoundaryElement.singleLayerPotentialParam F FDeriv a b φ (F s) *
        BoundaryElement.curveSpeed FDeriv s) volume a b)
    (hout_φh_φ : IntervalIntegrable (fun s ↦
      φ s * BoundaryElement.singleLayerPotentialParam F FDeriv a b
        (hierarchicalCombo k₀ d m₀ M Ω α) (F s) * BoundaryElement.curveSpeed FDeriv s) volume a b) :
    symmEnergyNormSq F FDeriv a b (fun t ↦ φ t - hierarchicalCombo k₀ d m₀ M Ω α t) =
      symmEnergyNormSq F FDeriv a b φ -
        symmEnergyNormSq F FDeriv a b (hierarchicalCombo k₀ d m₀ M Ω α) := by
  let φ_h := hierarchicalCombo k₀ d m₀ M Ω α
  have horth : symmBilinearForm F FDeriv a b φ φ_h = symmBilinearForm F FDeriv a b φ_h φ_h := by
    rw [symmBilinearForm_right_hierarchicalCombo F FDeriv a b k₀ d m₀ M Ω φ α hout_φ_i,
      symmBilinearForm_right_hierarchicalCombo F FDeriv a b k₀ d m₀ M Ω φ_h α hout_φh_i]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hφ i, hφh i]
  have hcombo : ∀ {g : ℝ → ℝ},
      (∀ i : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
        IntervalIntegrable (fun s ↦ BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s * g s *
          BoundaryElement.curveSpeed FDeriv s) volume a b) →
      IntervalIntegrable (fun s ↦ φ_h s * g s * BoundaryElement.curveSpeed FDeriv s) volume a b :=
    fun hg ↦ (intervalIntegrable_finset_sum Finset.univ fun i _ ↦ (hg i).const_mul (α i)).congr
      fun s _ ↦ by
        dsimp only [φ_h]; rw [hierarchicalCombo_apply, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hout_φ_φh := hcombo hout_φ_i; have hout_φh_φh := hcombo hout_φh_i
  have hsub_fn : (fun t ↦ φ t - φ_h t) = fun t ↦ φ t + (-φ_h t) := funext fun _ ↦ sub_eq_add_neg _ _
  have hpot_sub : ∀ s ∈ Set.uIoc a b,
      BoundaryElement.singleLayerPotentialParam F FDeriv a b (fun t ↦ φ t + (-φ_h t)) (F s) =
        BoundaryElement.singleLayerPotentialParam F FDeriv a b φ (F s) -
          BoundaryElement.singleLayerPotentialParam F FDeriv a b φ_h (F s) := fun s hs ↦ by
    rw [← hsub_fn]; exact BoundaryElement.singleLayerPotentialParam_sub F FDeriv a b φ φ_h (F s)
      (hin_φ s (Set.uIoc_subset_uIcc hs)) (hin_φh s (Set.uIoc_subset_uIcc hs))
  have hout_diff_φ : IntervalIntegrable (fun s ↦ φ s * BoundaryElement.singleLayerPotentialParam F
      FDeriv a b (fun t ↦ φ t + (-φ_h t)) (F s) * BoundaryElement.curveSpeed FDeriv s) volume a b :=
    (hout_φ_φ.sub hout_φh_φ).congr fun s hs ↦ by rw [hpot_sub s hs]; ring
  have hout_diff_φh : IntervalIntegrable (fun s ↦ (-φ_h s) *
      BoundaryElement.singleLayerPotentialParam F FDeriv a b (fun t ↦ φ t + (-φ_h t)) (F s) *
      BoundaryElement.curveSpeed FDeriv s) volume a b :=
    (hout_φh_φh.sub hout_φ_φh).congr fun s hs ↦ by rw [hpot_sub s hs]; ring
  have hin_nφh : ∀ s ∈ Set.uIcc a b, IntervalIntegrable (fun t ↦
      BoundaryElement.singleLayerKernel (F s) (F t) * (-φ_h t) *
        BoundaryElement.curveSpeed FDeriv t) volume a b :=
    fun s hs ↦ (hin_φh s hs).neg.congr fun t _ ↦ by dsimp only [φ_h, Pi.neg_apply]; ring
  have hout_nφh_φ : IntervalIntegrable (fun s ↦ φ s *
      BoundaryElement.singleLayerPotentialParam F FDeriv a b (fun t ↦ -φ_h t) (F s) *
      BoundaryElement.curveSpeed FDeriv s) volume a b :=
    hout_φh_φ.neg.congr fun s _ ↦ by
      dsimp only [φ_h, Pi.neg_apply]; rw [BoundaryElement.singleLayerPotentialParam_neg]; ring
  have hout_nφh_φh : IntervalIntegrable (fun s ↦ φ_h s *
      BoundaryElement.singleLayerPotentialParam F FDeriv a b (fun t ↦ -φ_h t) (F s) *
      BoundaryElement.curveSpeed FDeriv s) volume a b :=
    hout_φh_φh.neg.congr fun s _ ↦ by
      dsimp only [Pi.neg_apply]; rw [BoundaryElement.singleLayerPotentialParam_neg]; ring
  simp only [symmBilinearForm_apply] at horth hsymm
  rw [symmEnergyNormSq_apply, symmEnergyNormSq_apply, symmEnergyNormSq_apply,
    symmBilinearForm_apply, symmBilinearForm_apply, symmBilinearForm_apply]
  change BoundaryElement.singleLayerFormParam F FDeriv a b (fun t ↦ φ t - φ_h t)
      (fun t ↦ φ t - φ_h t) = BoundaryElement.singleLayerFormParam F FDeriv a b φ φ -
        BoundaryElement.singleLayerFormParam F FDeriv a b φ_h φ_h
  rw [hsub_fn, BoundaryElement.singleLayerFormParam_add_right F FDeriv a b _ φ (fun t ↦ -φ_h t)
      hout_diff_φ hout_diff_φh, BoundaryElement.singleLayerFormParam_neg_right,
    BoundaryElement.singleLayerFormParam_add_left F FDeriv a b φ (fun t ↦ -φ_h t) φ hin_φ hin_nφh
      hout_φ_φ hout_nφh_φ,
    BoundaryElement.singleLayerFormParam_add_left F FDeriv a b φ (fun t ↦ -φ_h t) φ_h hin_φ hin_nφh
      hout_φ_φh hout_nφh_φh,
    BoundaryElement.singleLayerFormParam_neg_left, BoundaryElement.singleLayerFormParam_neg_left]
  linarith [horth, hsymm]

/-- **Galerkin energy orthogonality from continuous variational solution** (`\eqref{weakpb}`,
`\eqref{weakpb2}`, `Examples.tex:15`): if $\phi$ solves `\eqref{weakpb}`
(`IsSymmVariationalSolution`), $\phi_h = \mathrm{hierarchicalCombo}\ \alpha$ solves
`\eqref{weakpb2}` (`IsDiscreteGalerkinSolution`), and every active basis function lies in
`MemBoundaryHHalf`, then $\vertiii{\phi - \phi_h}^2 = \vertiii{\phi}^2 - \vertiii{\phi_h}^2$. -/
theorem symmEnergyNormSq_sub_eq_of_isSymmVariationalSolution
    {F FDeriv : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} {k₀ : ℕ → ℝ} {d m₀ M : ℕ}
    {Ω : ℕ → Set ℝ} {f φ : ℝ → ℝ} {α : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω → ℝ}
    (hφ : IsSymmVariationalSolution F FDeriv a b f φ)
    (hmem : ∀ i : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      MemBoundaryHHalf F FDeriv a b (BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2))
    (hφh : IsDiscreteGalerkinSolution F FDeriv a b k₀ d m₀ M Ω f α)
    (hsymm : symmBilinearForm F FDeriv a b φ (hierarchicalCombo k₀ d m₀ M Ω α) =
      symmBilinearForm F FDeriv a b (hierarchicalCombo k₀ d m₀ M Ω α) φ)
    (hin_φ : ∀ s ∈ Set.uIcc a b, IntervalIntegrable (fun t ↦
      BoundaryElement.singleLayerKernel (F s) (F t) * φ t *
        BoundaryElement.curveSpeed FDeriv t) volume a b)
    (hin_φh : ∀ s ∈ Set.uIcc a b, IntervalIntegrable (fun t ↦
      BoundaryElement.singleLayerKernel (F s) (F t) * hierarchicalCombo k₀ d m₀ M Ω α t *
        BoundaryElement.curveSpeed FDeriv t) volume a b)
    (hout_φ_i : ∀ i : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      IntervalIntegrable (fun s ↦ BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s *
        BoundaryElement.singleLayerPotentialParam F FDeriv a b φ (F s) *
        BoundaryElement.curveSpeed FDeriv s) volume a b)
    (hout_φh_i : ∀ i : BSpline.activeHierarchicalBasis k₀ d m₀ M Ω,
      IntervalIntegrable (fun s ↦ BSpline.hierarchicalBasis k₀ d m₀ i.val.1 i.val.2 s *
        BoundaryElement.singleLayerPotentialParam F FDeriv a b
          (hierarchicalCombo k₀ d m₀ M Ω α) (F s) * BoundaryElement.curveSpeed FDeriv s) volume a b)
    (hout_φ_φ : IntervalIntegrable (fun s ↦
      φ s * BoundaryElement.singleLayerPotentialParam F FDeriv a b φ (F s) *
        BoundaryElement.curveSpeed FDeriv s) volume a b)
    (hout_φh_φ : IntervalIntegrable (fun s ↦
      φ s * BoundaryElement.singleLayerPotentialParam F FDeriv a b
        (hierarchicalCombo k₀ d m₀ M Ω α) (F s) * BoundaryElement.curveSpeed FDeriv s) volume a b) :
    symmEnergyNormSq F FDeriv a b (fun t ↦ φ t - hierarchicalCombo k₀ d m₀ M Ω α t) =
      symmEnergyNormSq F FDeriv a b φ -
        symmEnergyNormSq F FDeriv a b (hierarchicalCombo k₀ d m₀ M Ω α) :=
  symmEnergyNormSq_sub_eq F FDeriv a b k₀ d m₀ M Ω f φ α
    (isSymmVariationalSolution_restrict_basis hφ k₀ d m₀ M Ω hmem) hφh hsymm
    hin_φ hin_φh hout_φ_i hout_φh_i hout_φ_φ hout_φh_φ

end Papers.arxiv_1807_03563
