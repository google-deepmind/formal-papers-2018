module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohd Faudzi Umar, Nurisya Mohd Shah,
   Hishamuddin Zainuddin, "Two Dimensional Plane, Modified Symplectic Structure and
   Quantization", arXiv:1802.02330 (v1), https://arxiv.org/abs/1802.02330. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1802_02330.Defs
public import Papers.arxiv_1802_02330.ModifiedSymplectic
public import Mathlib.Algebra.Lie.Cochain
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import PaperLib.Algebra.Lie.CentralExtension.Extension
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.GroupTheory.GroupExtension.UniversalCentralExtension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Canonical Group and Central Extensions for the Noncommutative Plane

Moment-map cocycle obstructions, central Lie algebra and Lie group extensions, Isham semidirect
product, and the main Proposition identifying `H²_θ` (`DeformedHeisenbergGroup θ`) as the
canonical group of `(PhaseSpace, modifiedSymplecticForm θ)` from `arXiv:1802.02330v1`.

## Main declarations

- `Papers.«arxiv-1802.02330».heisenbergCocycleZ1`, `Papers.«arxiv-1802.02330».noncommCocycleZ2`,
  `Papers.«arxiv-1802.02330».isCentralExtension_projPhaseSpace`: Lie 2-cocycles and extension.
- `Papers.«arxiv-1802.02330».DeformedHeisenbergGroup.instLieGroup`: smooth Lie group structure.
- `Papers.«arxiv-1802.02330».HeisenbergGroup2D`, `Papers.«arxiv-1802.02330».projHeisenberg5D`,
  `Papers.«arxiv-1802.02330».not_nonempty_mulEquiv_heisenbergGroup2D_prod`: 5D Heisenberg central
  extension and non-splitting / non-isomorphism.
- `Papers.«arxiv-1802.02330».MomentumCentralGroup`,
  `Papers.«arxiv-1802.02330».deformedHeisenbergSemidirectEquiv`: Isham semidirect product.
- `Papers.«arxiv-1802.02330».extendedMomentObservable`,
  `Papers.«arxiv-1802.02330».extendedPhaseAction`,
  `Papers.«arxiv-1802.02330».isCanonicalGroup_deformedHeisenberg`: canonical group Proposition.

## Source correspondence

- Eqs. (14)–(18) and Proposition:
  `Two_Dimensional_Plane,_Modified_Symplectic_Structure_and_Quantization_v2.tex`, lines 133–165.

## Formalization Notes

- In Eqs. (16)–(17), `θ^{ij}(B_i B'_j - B'_i B_j) = 2 skewThetaPairing θ B B'` when
  `θᵀ = -θ` (`double_sum_skew_eq_two_skewThetaPairing`); in Eq. (18), the uncontracted sum
  `∑_{i,j} (b_i b'_j - b'_i b_j)` vanishes identically (`paperEq18_uncontracted_sum_eq_zero`).
-/

public section

namespace Papers.arxiv_1802_02330

open scoped InnerProductSpace Matrix Manifold ContDiff commutatorElement
open TauCeti

/-! ### Moment cocycle obstruction and Lie 2-cocycles `z₁, z₂` (Eqs. (14)–(17)) -/

private theorem stdBasisVec_ne_zero (i : Fin 2) : stdBasisVec i ≠ 0 := by
  intro h; have hi := congr_fun (congrArg WithLp.ofLp h) i; simp at hi

private theorem skewThetaPairing_neg_neg (θ : Matrix (Fin 2) (Fin 2) ℝ) (u v : ConfigPlane) :
    skewThetaPairing θ (-u) (-v) = skewThetaPairing θ u v := by
  have ha := skewThetaPairing_smul_left θ (-1) u (-v)
  have hb := skewThetaPairing_smul_right θ (-1) u v
  simp only [neg_one_smul] at ha hb; linarith

/-- Exact evaluation of the moment cocycle on abelian `PhaseSpace` (Eqs. (15)–(16)). -/
theorem momentCocycle_phaseSpace_apply (θ : Matrix (Fin 2) (Fin 2) ℝ) (qp AB AB' : PhaseSpace) :
    TrivialLieModule.equiv ℝ PhaseSpace ℝ
      ((modifiedSymplecticForm θ).constSmooth.momentCocycle translationInfinitesimalAction
        ((modifiedSymplecticForm θ).translationMomentMap translationDir) qp AB AB') =
      (⟪AB.2, AB'.1⟫_ℝ - ⟪AB'.2, AB.1⟫_ℝ) + skewThetaPairing θ AB.2 AB'.2 := by
  have h (X : PhaseSpace) :
      NormedSpace.fromTangentSpace qp (translationInfinitesimalAction X qp) = translationDir X := by
    rw [NormedSpace.fromTangentSpace_apply, translationInfinitesimalAction_apply]
  rw [SmoothTwoForm.momentCocycle_apply, LinearEquiv.apply_symm_apply, phaseSpace_bracket_eq_zero,
    map_zero, sub_zero, SymplecticForm.fromTangentSpace_constSmooth_apply, h AB, h AB',
    modifiedSymplecticForm_apply, translationDir_apply, translationDir_apply]
  change ⟪AB.1, -AB'.2⟫_ℝ - ⟪-AB.2, AB'.1⟫_ℝ + skewThetaPairing θ (-AB.2) (-AB'.2) = _
  rw [inner_neg_right, inner_neg_left, real_inner_comm AB.1 AB'.2, skewThetaPairing_neg_neg]; ring

/-- Poisson bracket between two contraction observables equals `z₁(AB, AB') + z₂(AB, AB')`. -/
theorem poissonBracket_contractionObservable (θ : Matrix (Fin 2) (Fin 2) ℝ)
    (AB AB' qp : PhaseSpace) :
    (modifiedSymplecticForm θ).constSmooth.poissonBracket
        (contractionObservable θ AB) (contractionObservable θ AB') qp =
      (⟪AB.2, AB'.1⟫_ℝ - ⟪AB'.2, AB.1⟫_ℝ) + skewThetaPairing θ AB.2 AB'.2 := by
  have h (X : PhaseSpace) : contractionObservable θ X =
      fun x ↦ (modifiedSymplecticForm θ).translationMomentMap translationDir x X :=
    funext fun x ↦ contractionObservable_eq_translationMomentMap θ X x
  rw [h AB, h AB']
  have hc := congrArg (TrivialLieModule.equiv ℝ PhaseSpace ℝ)
    ((isMomentMap_contractionObservable θ).momentCocycle_apply_eq_poissonBracket
      (SymplecticForm.isNondegenerate_constSmooth (modifiedSymplecticForm θ)) AB AB' qp)
  rw [momentCocycle_phaseSpace_apply] at hc; simpa [phaseSpace_bracket_eq_zero] using hc.symm

/-- Failure of Eq. (14) on abelian `PhaseSpace` in the `(q, p)` sector for every `θ`. -/
theorem poissonBracket_contractionObservable_ne_abelian_z1 (θ : Matrix (Fin 2) (Fin 2) ℝ)
    (qp : PhaseSpace) :
    (modifiedSymplecticForm θ).constSmooth.poissonBracket
        (contractionObservable θ (0, stdBasisVec 0))
        (contractionObservable θ (stdBasisVec 0, 0)) qp ≠
      contractionObservable θ ⁅((0 : ConfigPlane), stdBasisVec 0), (stdBasisVec 0, 0)⁆ qp := by
  rw [poissonBracket_contractionObservable, phaseSpace_bracket_eq_zero, contractionObservable_def]
  exact show (⟪stdBasisVec 0, stdBasisVec 0⟫_ℝ - ⟪(0 : ConfigPlane), 0⟫_ℝ) +
      skewThetaPairing θ (stdBasisVec 0) 0 ≠
    ⟪(0 : ConfigPlane), qp.2⟫_ℝ + ⟪(0 : ConfigPlane), qp.1⟫_ℝ - skewThetaPairing θ 0 qp.2 by
    simp [stdBasisVec_ne_zero 0]

/-- Failure of Eq. (14) on abelian `PhaseSpace` in the `B` sector for `θ = skewMatrix2D ϑ`. -/
theorem poissonBracket_contractionObservable_ne_abelian_z2 {ϑ : ℝ} (hϑ : ϑ ≠ 0) (qp : PhaseSpace) :
    (modifiedSymplecticForm (skewMatrix2D ϑ)).constSmooth.poissonBracket
        (contractionObservable (skewMatrix2D ϑ) (0, stdBasisVec 0))
        (contractionObservable (skewMatrix2D ϑ) (0, stdBasisVec 1)) qp ≠
      contractionObservable (skewMatrix2D ϑ)
        ⁅((0 : ConfigPlane), stdBasisVec 0), (0, stdBasisVec 1)⁆ qp := by
  rw [poissonBracket_contractionObservable, phaseSpace_bracket_eq_zero,
    skewThetaPairing_skewMatrix2D, contractionObservable_def]
  change (⟪stdBasisVec 0, (0 : ConfigPlane)⟫_ℝ - ⟪stdBasisVec 1, 0⟫_ℝ) +
      ϑ * ((stdBasisVec 0).ofLp 0 * (stdBasisVec 1).ofLp 1 -
        (stdBasisVec 1).ofLp 0 * (stdBasisVec 0).ofLp 1) ≠
    ⟪(0 : ConfigPlane), qp.2⟫_ℝ + ⟪(0 : ConfigPlane), qp.1⟫_ℝ - _
  simp [stdBasisVec_apply, hϑ]

/-- Factor-of-2 relation explaining Eqs. (16)–(17) when `θᵀ = -θ`. -/
theorem double_sum_skew_eq_two_skewThetaPairing {θ : Matrix (Fin 2) (Fin 2) ℝ} (hθ : θᵀ = -θ)
    (B B' : ConfigPlane) :
    (∑ i : Fin 2, ∑ j : Fin 2, θ i j * (B.ofLp i * B'.ofLp j - B'.ofLp i * B.ofLp j)) =
      2 * skewThetaPairing θ B B' := by
  rw [skewThetaPairing_eq_inner hθ, eq_skewMatrix2D_of_transpose_eq_neg hθ, inner_thetaShift_eq_sum]
  simp only [Fin.sum_univ_two, skewMatrix2D_zero_zero, skewMatrix2D_zero_one,
    skewMatrix2D_one_zero, skewMatrix2D_one_one]; ring

private noncomputable def mkAbelianCocycle (f : PhaseSpace →ₗ[ℝ] PhaseSpace →ₗ[ℝ] ℝ)
    (halt : ∀ x, f x x = 0) :
    LieModule.Cohomology.twoCocycle ℝ PhaseSpace (TrivialLieModule ℝ PhaseSpace ℝ) :=
  ⟨⟨LinearMap.mk₂ ℝ (fun x y ↦ (TrivialLieModule.equiv ℝ PhaseSpace ℝ).symm (f x y))
      (fun _ _ _ ↦ (TrivialLieModule.equiv ℝ PhaseSpace ℝ).injective (by simp))
      (fun _ _ _ ↦ (TrivialLieModule.equiv ℝ PhaseSpace ℝ).injective (by simp))
      (fun _ _ _ ↦ (TrivialLieModule.equiv ℝ PhaseSpace ℝ).injective (by simp))
      (fun _ _ _ ↦ (TrivialLieModule.equiv ℝ PhaseSpace ℝ).injective (by simp)),
    LieModule.Cohomology.mem_twoCochain_iff.mpr fun x ↦
      (TrivialLieModule.equiv ℝ PhaseSpace ℝ).injective (by simp [halt x])⟩, by
    rw [LieModule.Cohomology.mem_twoCocycle_iff_of_trivial]; intro x y z; simp⟩

/-- First central-extension Lie 2-cocycle `z₁((A, B), (A', B')) = B·A' - B'·A` (Eq. (15)). -/
noncomputable def heisenbergCocycleZ1 :
    LieModule.Cohomology.twoCocycle ℝ PhaseSpace (TrivialLieModule ℝ PhaseSpace ℝ) :=
  mkAbelianCocycle (modifiedSymplecticForm 0).toBilinForm.flip fun x ↦
    (modifiedSymplecticForm 0).isAlt x

/-- Second Lie 2-cocycle `z₂((A, B), (A', B')) = skewThetaPairing θ B B'` (Eq. (16)). -/
noncomputable def noncommCocycleZ2 (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    LieModule.Cohomology.twoCocycle ℝ PhaseSpace (TrivialLieModule ℝ PhaseSpace ℝ) :=
  mkAbelianCocycle
    (LinearMap.mk₂ ℝ (fun x y ↦ skewThetaPairing θ x.2 y.2)
      (fun x₁ x₂ y ↦ skewThetaPairing_add_left θ x₁.2 x₂.2 y.2)
      (fun r x y ↦ skewThetaPairing_smul_left θ r x.2 y.2)
      (fun x y₁ y₂ ↦ skewThetaPairing_add_right θ x.2 y₁.2 y₂.2)
      (fun r x y ↦ skewThetaPairing_smul_right θ r x.2 y.2))
    fun x ↦ skewThetaPairing_self θ x.2

private theorem skewThetaPairing_zero_matrix (u v : ConfigPlane) :
    skewThetaPairing 0 u v = 0 := by rw [skewThetaPairing_def]; simp

@[simp] theorem heisenbergCocycleZ1_apply (AB AB' : PhaseSpace) :
    TrivialLieModule.equiv ℝ PhaseSpace ℝ (heisenbergCocycleZ1.1 AB AB') =
      ⟪AB.2, AB'.1⟫_ℝ - ⟪AB'.2, AB.1⟫_ℝ := by
  simp only [heisenbergCocycleZ1, mkAbelianCocycle, ← LieModule.Cohomology.twoCochain_val_apply,
    LinearMap.mk₂_apply, LinearEquiv.apply_symm_apply]
  change modifiedSymplecticForm 0 AB' AB = _
  rw [modifiedSymplecticForm_apply, skewThetaPairing_zero_matrix, real_inner_comm AB'.1 AB.2]; simp

@[simp] theorem noncommCocycleZ2_apply (θ : Matrix (Fin 2) (Fin 2) ℝ) (AB AB' : PhaseSpace) :
    TrivialLieModule.equiv ℝ PhaseSpace ℝ ((noncommCocycleZ2 θ).1 AB AB') =
      skewThetaPairing θ AB.2 AB'.2 := by
  simp [noncommCocycleZ2, mkAbelianCocycle, ← LieModule.Cohomology.twoCochain_val_apply]

/-- Decomposition of the abelian moment cocycle into `heisenbergCocycleZ1 + noncommCocycleZ2 θ`. -/
theorem momentCocycle_phaseSpace_eq_add_cocycles (θ : Matrix (Fin 2) (Fin 2) ℝ) (qp : PhaseSpace) :
    (modifiedSymplecticForm θ).constSmooth.momentCocycle translationInfinitesimalAction
      ((modifiedSymplecticForm θ).translationMomentMap translationDir) qp =
      heisenbergCocycleZ1.1 + (noncommCocycleZ2 θ).1 := by
  refine DFunLike.ext _ _ fun AB ↦ LinearMap.ext fun AB' ↦
    (TrivialLieModule.equiv ℝ PhaseSpace ℝ).injective ?_
  rw [momentCocycle_phaseSpace_apply, LieModule.Cohomology.add_apply_apply, map_add,
    heisenbergCocycleZ1_apply, noncommCocycleZ2_apply]

/-- Canonical Lie algebra projection `ℒ(H²_θ) → PhaseSpace` sending `(A, B, C, D) ↦ (A, B)`. -/
def projPhaseSpace (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    DeformedHeisenbergLieAlgebra θ →ₗ⁅ℝ⁆ PhaseSpace :=
  { toFun := fun X ↦ (X.a, X.b), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    map_lie' := fun {_ _} ↦ by simp [phaseSpace_bracket_eq_zero] }

@[simp] theorem projPhaseSpace_apply (θ : Matrix (Fin 2) (Fin 2) ℝ)
    (X : DeformedHeisenbergLieAlgebra θ) : projPhaseSpace θ X = (X.a, X.b) := by
  change (X.a, X.b) = (X.a, X.b); rfl

/-- Characterization of the 2-dimensional kernel `{(0, 0, c, d)}` of `projPhaseSpace θ`. -/
theorem mem_ker_projPhaseSpace_iff (θ : Matrix (Fin 2) (Fin 2) ℝ)
    (X : DeformedHeisenbergLieAlgebra θ) :
    X ∈ (projPhaseSpace θ).ker ↔ X.a = 0 ∧ X.b = 0 := by simp [LieHom.mem_ker, Prod.ext_iff]

/-- `projPhaseSpace θ : DeformedHeisenbergLieAlgebra θ →ₗ⁅ℝ⁆ PhaseSpace` is a central extension. -/
theorem isCentralExtension_projPhaseSpace (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    (projPhaseSpace θ).IsCentralExtension where
  surjective ab := ⟨⟨ab.1, ab.2, 0, 0⟩, Prod.ext rfl rfl⟩
  ker_le_center X hX := by
    rw [mem_ker_projPhaseSpace_iff] at hX; rw [LieModule.mem_maxTrivSubmodule]; intro Y
    apply DeformedHeisenbergLieAlgebra.ext <;> simp [hX.1, hX.2]

/-! ### Smooth Lie group structure, Discrepancy E3, 5D Heisenberg extension & semidirect product -/

namespace DeformedHeisenbergGroup

/-- Underlying Euclidean model space `ConfigPlane × ConfigPlane × ℝ × ℝ` for `H²_θ`. -/
abbrev ModelSpace : Type := ConfigPlane × ConfigPlane × ℝ × ℝ

instance instTopologicalSpace (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    TopologicalSpace (DeformedHeisenbergGroup θ) :=
  TopologicalSpace.induced (equivProd θ) inferInstance

/-- Homeomorphism between `DeformedHeisenbergGroup θ` and `ModelSpace`. -/
def homeomorphProd (θ : Matrix (Fin 2) (Fin 2) ℝ) : DeformedHeisenbergGroup θ ≃ₜ ModelSpace :=
  (equivProd θ).toHomeomorphOfIsInducing ⟨rfl⟩

@[simp] theorem homeomorphProd_apply (θ : Matrix (Fin 2) (Fin 2) ℝ)
    (g : DeformedHeisenbergGroup θ) : homeomorphProd θ g = (g.a, g.b, g.c, g.d) := by
  simp [homeomorphProd]
@[simp] theorem homeomorphProd_symm_apply (θ : Matrix (Fin 2) (Fin 2) ℝ) (p : ModelSpace) :
    (homeomorphProd θ).symm p = ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ := by simp [homeomorphProd]

/-- Charted space structure on `DeformedHeisenbergGroup θ` pulled back from `ModelSpace`. -/
@[instance_reducible] def instChartedSpace (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    ChartedSpace ModelSpace (DeformedHeisenbergGroup θ) := (homeomorphProd θ).pullbackChartedSpace
attribute [instance] instChartedSpace

instance instIsManifold (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    IsManifold 𝓘(ℝ, ModelSpace) ∞ (DeformedHeisenbergGroup θ) :=
  (homeomorphProd θ).pullback_isManifold 𝓘(ℝ, ModelSpace) ∞

/-- Global diffeomorphism between `DeformedHeisenbergGroup θ` and `ModelSpace`. -/
noncomputable def diffeomorphProd (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    DeformedHeisenbergGroup θ ≃ₘ^∞⟮𝓘(ℝ, ModelSpace), 𝓘(ℝ, ModelSpace)⟯ ModelSpace :=
  (homeomorphProd θ).pullbackDiffeomorph 𝓘(ℝ, ModelSpace) ∞

@[simp] theorem diffeomorphProd_apply (θ : Matrix (Fin 2) (Fin 2) ℝ)
    (g : DeformedHeisenbergGroup θ) : diffeomorphProd θ g = (g.a, g.b, g.c, g.d) := by
  rw [diffeomorphProd, Homeomorph.coe_pullbackDiffeomorph, homeomorphProd_apply]
@[simp] theorem diffeomorphProd_symm_apply (θ : Matrix (Fin 2) (Fin 2) ℝ) (p : ModelSpace) :
    (diffeomorphProd θ).symm p = ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ := by
  rw [diffeomorphProd, Homeomorph.coe_pullbackDiffeomorph_symm, homeomorphProd_symm_apply]

private noncomputable def mulModelFun (θ : Matrix (Fin 2) (Fin 2) ℝ)
    (pq : ModelSpace × ModelSpace) : ModelSpace :=
  (pq.1.1 + pq.2.1, pq.1.2.1 + pq.2.2.1,
   pq.1.2.2.1 + pq.2.2.2.1 + (1 / 2 : ℝ) * (⟪pq.1.2.1, pq.2.1⟫_ℝ - ⟪pq.2.2.1, pq.1.1⟫_ℝ),
   pq.1.2.2.2 + pq.2.2.2.2 + (1 / 2 : ℝ) * skewThetaPairing θ pq.1.2.1 pq.2.2.1)

private theorem contDiff_mulModelFun (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    ContDiff ℝ ∞ (mulModelFun θ) := by
  have hb : ContDiff ℝ ∞ (fun pq : ModelSpace × ModelSpace ↦
      ⟪pq.1.2.1, pq.2.1⟫_ℝ - ⟪pq.2.2.1, pq.1.1⟫_ℝ) :=
    ContDiff.sub (ContDiff.inner ℝ contDiff_fst.snd.fst contDiff_snd.fst)
      (ContDiff.inner ℝ contDiff_snd.snd.fst contDiff_fst.fst)
  have hd : ContDiff ℝ ∞ (fun pq : ModelSpace × ModelSpace ↦
      skewThetaPairing θ pq.1.2.1 pq.2.2.1) := by
    rw [show (fun pq : ModelSpace × ModelSpace ↦ skewThetaPairing θ pq.1.2.1 pq.2.2.1) =
        fun pq ↦ (1 / 2 : ℝ) * (⟪pq.1.2.1, thetaShift θ pq.2.2.1⟫_ℝ -
          ⟪pq.2.2.1, thetaShift θ pq.1.2.1⟫_ℝ) from
        funext fun pq ↦ skewThetaPairing_def θ pq.1.2.1 pq.2.2.1]
    exact contDiff_const.mul (ContDiff.sub
      (ContDiff.inner ℝ contDiff_fst.snd.fst ((thetaShift θ).contDiff.comp contDiff_snd.snd.fst))
      (ContDiff.inner ℝ contDiff_snd.snd.fst ((thetaShift θ).contDiff.comp contDiff_fst.snd.fst)))
  exact (contDiff_fst.fst.add contDiff_snd.fst).prodMk <|
    (contDiff_fst.snd.fst.add contDiff_snd.snd.fst).prodMk <|
      ((contDiff_fst.snd.snd.fst.add contDiff_snd.snd.snd.fst).add
        ((contDiff_const (c := (1 / 2 : ℝ))).mul hb)).prodMk <|
        (contDiff_fst.snd.snd.snd.add contDiff_snd.snd.snd.snd).add
          ((contDiff_const (c := (1 / 2 : ℝ))).mul hd)

instance instContMDiffMul (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    ContMDiffMul 𝓘(ℝ, ModelSpace) ∞ (DeformedHeisenbergGroup θ) where
  contMDiff_mul := by
    let φ := diffeomorphProd θ
    let Φ : DeformedHeisenbergGroup θ × DeformedHeisenbergGroup θ → ModelSpace × ModelSpace :=
      fun gh ↦ (φ gh.1, φ gh.2)
    rw [show (fun gh : DeformedHeisenbergGroup θ × DeformedHeisenbergGroup θ ↦ gh.1 * gh.2) =
        fun gh ↦ φ.symm (mulModelFun θ (Φ gh)) from
        funext fun gh ↦ by apply DeformedHeisenbergGroup.ext <;> simp [φ, Φ, mulModelFun]]
    exact φ.symm.contMDiff.comp ((contMDiff_iff_contDiff.mpr (contDiff_mulModelFun θ)).comp
      ((φ.contMDiff.comp contMDiff_fst).prodMk_space (φ.contMDiff.comp contMDiff_snd)))

/-- Smooth Lie group structure on `DeformedHeisenbergGroup θ`. -/
instance instLieGroup (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    LieGroup 𝓘(ℝ, ModelSpace) ∞ (DeformedHeisenbergGroup θ) where
  contMDiff_inv := by
    let φ := diffeomorphProd θ
    rw [show (fun g : DeformedHeisenbergGroup θ ↦ g⁻¹) = fun g ↦ φ.symm (-φ g) from
      funext fun g ↦ by apply DeformedHeisenbergGroup.ext <;> simp [φ]]
    exact φ.symm.contMDiff.comp ((contMDiff_iff_contDiff.mpr contDiff_neg).comp φ.contMDiff)

end DeformedHeisenbergGroup

/-- Discrepancy E3 counterexample on Eq. (18): the uncontracted double sum vanishes. -/
theorem paperEq18_uncontracted_sum_eq_zero (b b' : ConfigPlane) :
    (∑ i : Fin 2, ∑ j : Fin 2, (b.ofLp i * b'.ofLp j - b'.ofLp i * b.ofLp j)) = 0 := by
  simp only [Fin.sum_univ_two]; ring

/-- Standard 5D two-plane Heisenberg group `H²` as `{(a, b, c, 0)} ≤ DeformedHeisenbergGroup 0`. -/
def HeisenbergSubgroup2D : Subgroup (DeformedHeisenbergGroup 0) where
  carrier := {g | g.d = 0}
  one_mem' := rfl
  mul_mem' {g h} hg hh := by
    change g.d + h.d + (1 / 2 : ℝ) * skewThetaPairing 0 g.b h.b = 0
    rw [hg, hh, skewThetaPairing_zero_matrix]; ring
  inv_mem' {g} hg := by change -g.d = 0; rw [hg, neg_zero]

/-- The standard five-dimensional two-plane Heisenberg group `H²`. -/
abbrev HeisenbergGroup2D : Type := HeisenbergSubgroup2D

/-- Constructor `(a, b, c) ↦ (a, b, c, 0)` for `HeisenbergGroup2D`. -/
def mkHeisenberg2D (a b : ConfigPlane) (c : ℝ) : HeisenbergGroup2D := ⟨⟨a, b, c, 0⟩, rfl⟩

/-- At `θ = 0`, `DeformedHeisenbergGroup 0` splits as `HeisenbergGroup2D × Multiplicative ℝ`. -/
noncomputable def deformedHeisenbergZeroMulEquiv :
    DeformedHeisenbergGroup 0 ≃* HeisenbergGroup2D × Multiplicative ℝ where
  toFun g := (mkHeisenberg2D g.a g.b g.c, Multiplicative.ofAdd g.d)
  invFun p := ⟨p.1.1.a, p.1.1.b, p.1.1.c, Multiplicative.toAdd p.2⟩
  left_inv g := by cases g; rfl
  right_inv p := Prod.ext (Subtype.ext <| DeformedHeisenbergGroup.ext rfl rfl rfl p.1.2.symm)
    (ofAdd_toAdd p.2)
  map_mul' g h := Prod.ext (Subtype.ext <| DeformedHeisenbergGroup.ext rfl rfl rfl
    (by simp [mkHeisenberg2D, skewThetaPairing_zero_matrix]))
    (by simp [skewThetaPairing_zero_matrix, ofAdd_add])

/-- Surjective homomorphism projecting `DeformedHeisenbergGroup θ` onto `HeisenbergGroup2D`. -/
noncomputable def projHeisenberg5D (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    DeformedHeisenbergGroup θ →* HeisenbergGroup2D where
  toFun g := mkHeisenberg2D g.a g.b g.c
  map_one' := rfl
  map_mul' g h := Subtype.ext <| DeformedHeisenbergGroup.ext rfl rfl rfl
    (by simp [mkHeisenberg2D, skewThetaPairing_zero_matrix])

@[simp] theorem projHeisenberg5D_apply (θ : Matrix (Fin 2) (Fin 2) ℝ)
    (g : DeformedHeisenbergGroup θ) : projHeisenberg5D θ g = mkHeisenberg2D g.a g.b g.c := by rfl

/-- Any element of `DeformedHeisenbergGroup θ` with `a = 0` and `b = 0` is central. -/
theorem mem_center_deformedHeisenbergGroup_of_ab_eq_zero {θ : Matrix (Fin 2) (Fin 2) ℝ}
    {z : DeformedHeisenbergGroup θ} (ha : z.a = 0) (hb : z.b = 0) :
    z ∈ Subgroup.center (DeformedHeisenbergGroup θ) := by
  rw [Subgroup.mem_center_iff]; intro g
  apply DeformedHeisenbergGroup.ext <;> simp [ha, hb] <;> ring

/-- Exact characterization of `Subgroup.center (DeformedHeisenbergGroup θ)` as `{(0, 0, c, d)}`. -/
theorem mem_center_deformedHeisenbergGroup_iff (θ : Matrix (Fin 2) (Fin 2) ℝ)
    (z : DeformedHeisenbergGroup θ) :
    z ∈ Subgroup.center (DeformedHeisenbergGroup θ) ↔ z.a = 0 ∧ z.b = 0 := by
  refine ⟨fun hz ↦ ?_, fun ⟨ha, hb⟩ ↦ mem_center_deformedHeisenbergGroup_of_ab_eq_zero ha hb⟩
  rw [Subgroup.mem_center_iff] at hz
  have hc (g : DeformedHeisenbergGroup θ) : ⁅g, z⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr (hz g)
  refine ⟨?_, ?_⟩
  · ext i; simpa [DeformedHeisenbergGroup.commutatorElement_eq] using
      congrArg DeformedHeisenbergGroup.c (hc ⟨0, stdBasisVec i, 0, 0⟩)
  · ext i; have h := congrArg DeformedHeisenbergGroup.c (hc ⟨stdBasisVec i, 0, 0, 0⟩)
    simpa [DeformedHeisenbergGroup.commutatorElement_eq] using h

/-- `projHeisenberg5D θ : DeformedHeisenbergGroup θ →* HeisenbergGroup2D` is a central extension. -/
theorem isCentralExtension_projHeisenberg5D (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    (projHeisenberg5D θ).IsCentralExtension where
  surjective g := ⟨⟨g.1.a, g.1.b, g.1.c, 0⟩,
    Subtype.ext <| DeformedHeisenbergGroup.ext rfl rfl rfl g.2.symm⟩
  ker_le_center _ hz := mem_center_deformedHeisenbergGroup_of_ab_eq_zero
    (congrArg (fun x : HeisenbergGroup2D ↦ x.1.a) (MonoidHom.mem_ker.mp hz))
    (congrArg (fun x : HeisenbergGroup2D ↦ x.1.b) (MonoidHom.mem_ker.mp hz))

private theorem theta01_ne_zero_of_skew {θ : Matrix (Fin 2) (Fin 2) ℝ}
    (hθ : θᵀ = -θ) (hne : θ ≠ 0) : θ 0 1 ≠ 0 := by
  intro h01; apply hne; rw [eq_skewMatrix2D_of_transpose_eq_neg hθ, h01, skewMatrix2D_zero]

private theorem skewThetaPairing_stdBasis_01 {θ : Matrix (Fin 2) (Fin 2) ℝ} (hθ : θᵀ = -θ) :
    skewThetaPairing θ (stdBasisVec 0) (stdBasisVec 1) = θ 0 1 := by
  rw [eq_skewMatrix2D_of_transpose_eq_neg hθ, skewThetaPairing_skewMatrix2D]
  simp [stdBasisVec_apply]

/-- Non-splitting of `projHeisenberg5D θ` when `θᵀ = -θ` and `θ ≠ 0`. -/
theorem not_exists_section_projHeisenberg5D {θ : Matrix (Fin 2) (Fin 2) ℝ}
    (hθ : θᵀ = -θ) (hne : θ ≠ 0) :
    ¬ ∃ s : HeisenbergGroup2D →* DeformedHeisenbergGroup θ,
        (projHeisenberg5D θ).comp s = MonoidHom.id HeisenbergGroup2D := by
  rintro ⟨s, hs⟩
  have hs_app (x : HeisenbergGroup2D) : projHeisenberg5D θ (s x) = x :=
    congrArg (fun f : HeisenbergGroup2D →* HeisenbergGroup2D ↦ f x) hs
  let x₀ : HeisenbergGroup2D := mkHeisenberg2D 0 (stdBasisVec 0) 0
  let x₁ : HeisenbergGroup2D := mkHeisenberg2D 0 (stdBasisVec 1) 0
  have hcommH : ⁅x₀, x₁⁆ = 1 := by
    apply Subtype.ext
    change ⁅(x₀ : DeformedHeisenbergGroup 0), (x₁ : DeformedHeisenbergGroup 0)⁆ = 1
    rw [DeformedHeisenbergGroup.commutatorElement_eq]
    apply DeformedHeisenbergGroup.ext <;>
      simp [x₀, x₁, mkHeisenberg2D, skewThetaPairing_zero_matrix]
  have hs1 : s ⁅x₀, x₁⁆ = 1 := by rw [hcommH, map_one]
  rw [map_commutatorElement, DeformedHeisenbergGroup.commutatorElement_eq] at hs1
  have hd : skewThetaPairing θ (s x₀).b (s x₁).b = 0 := congrArg DeformedHeisenbergGroup.d hs1
  rw [show (s x₀).b = stdBasisVec 0 from congrArg (fun x : HeisenbergGroup2D ↦ x.1.b) (hs_app x₀),
    show (s x₁).b = stdBasisVec 1 from congrArg (fun x : HeisenbergGroup2D ↦ x.1.b) (hs_app x₁),
    skewThetaPairing_stdBasis_01 hθ] at hd
  exact theta01_ne_zero_of_skew hθ hne hd

/-- When `θᵀ = -θ` and `θ ≠ 0`, `commutator` equals `Subgroup.center` in `H²_θ`. -/
theorem commutator_deformedHeisenbergGroup_eq_center {θ : Matrix (Fin 2) (Fin 2) ℝ}
    (hθ : θᵀ = -θ) (hne : θ ≠ 0) :
    commutator (DeformedHeisenbergGroup θ) = Subgroup.center (DeformedHeisenbergGroup θ) := by
  apply le_antisymm
  · rw [commutator_def, Subgroup.commutator_le]; intro g _ h _
    rw [DeformedHeisenbergGroup.commutatorElement_eq]
    exact mem_center_deformedHeisenbergGroup_of_ab_eq_zero rfl rfl
  · intro z hz; rw [mem_center_deformedHeisenbergGroup_iff] at hz
    have h01 : θ 0 1 ≠ 0 := theta01_ne_zero_of_skew hθ hne
    let g₀ : DeformedHeisenbergGroup θ := ⟨0, stdBasisVec 0, 0, 0⟩
    let h₁ : DeformedHeisenbergGroup θ := ⟨z.c • stdBasisVec 0, 0, 0, 0⟩
    let h₂ : DeformedHeisenbergGroup θ := ⟨0, (z.d / θ 0 1) • stdBasisVec 1, 0, 0⟩
    have hc1 : ⁅g₀, h₁⁆ = ⟨0, 0, z.c, 0⟩ := by
      rw [DeformedHeisenbergGroup.commutatorElement_eq]
      apply DeformedHeisenbergGroup.ext <;> simp [g₀, h₁]
    have hc2 : ⁅g₀, h₂⁆ = ⟨0, 0, 0, z.d⟩ := by
      rw [DeformedHeisenbergGroup.commutatorElement_eq]
      refine DeformedHeisenbergGroup.ext rfl rfl (by simp [g₀, h₂]) ?_
      change skewThetaPairing θ (stdBasisVec 0) ((z.d / θ 0 1) • stdBasisVec 1) = z.d
      rw [skewThetaPairing_smul_right, skewThetaPairing_stdBasis_01 hθ]
      exact div_mul_cancel₀ z.d h01
    have hz_eq : z = ⁅g₀, h₁⁆ * ⁅g₀, h₂⁆ := by
      rw [hc1, hc2]
      exact DeformedHeisenbergGroup.ext (by simp [hz.1]) (by simp [hz.2]) (by simp) (by simp)
    rw [hz_eq]
    exact mul_mem (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))

/-- At `θ = 0`, `commutator (DeformedHeisenbergGroup 0)` is strictly smaller than the center. -/
theorem commutator_deformedHeisenbergGroup_zero_ne_center :
    commutator (DeformedHeisenbergGroup 0) ≠ Subgroup.center (DeformedHeisenbergGroup 0) := by
  intro heq
  let πd : DeformedHeisenbergGroup 0 →* Multiplicative ℝ :=
    { toFun := fun g ↦ Multiplicative.ofAdd g.d, map_one' := rfl
      map_mul' := fun g h ↦ by simp [skewThetaPairing_zero_matrix, ofAdd_add] }
  have hker : commutator (DeformedHeisenbergGroup 0) ≤ πd.ker := by
    rw [commutator_def, Subgroup.commutator_le]; intro g _ h _
    rw [MonoidHom.mem_ker, DeformedHeisenbergGroup.commutatorElement_eq]
    simp [πd, skewThetaPairing_zero_matrix]
  have hz : (⟨0, 0, 0, 1⟩ : DeformedHeisenbergGroup 0) ∈ Subgroup.center _ :=
    mem_center_deformedHeisenbergGroup_of_ab_eq_zero rfl rfl
  exact one_ne_zero (congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp (hker (heq.symm ▸ hz))))

/-- Non-isomorphism: when `θᵀ = -θ` and `θ ≠ 0`, `H²_θ` is not isomorphic to `H² × ℝ`. -/
theorem not_nonempty_mulEquiv_heisenbergGroup2D_prod {θ : Matrix (Fin 2) (Fin 2) ℝ}
    (hθ : θᵀ = -θ) (hne : θ ≠ 0) :
    ¬ Nonempty (DeformedHeisenbergGroup θ ≃* HeisenbergGroup2D × Multiplicative ℝ) := by
  rintro ⟨e⟩
  let φ : DeformedHeisenbergGroup θ ≃* DeformedHeisenbergGroup 0 :=
    e.trans deformedHeisenbergZeroMulEquiv.symm
  have hcomm : (commutator (DeformedHeisenbergGroup θ)).map φ.toMonoidHom =
      commutator (DeformedHeisenbergGroup 0) := by simp [commutator_def, Subgroup.map_commutator]
  rw [commutator_deformedHeisenbergGroup_eq_center hθ hne] at hcomm
  exact commutator_deformedHeisenbergGroup_zero_ne_center
    (hcomm.symm.trans (Subgroup.map_center_eq φ))

/-- Normal subgroup `N_θ = {(0, b, c, d)} ≤ DeformedHeisenbergGroup θ` in Isham's decomposition. -/
def MomentumCentralSubgroup (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    Subgroup (DeformedHeisenbergGroup θ) where
  carrier := {g | g.a = 0}
  one_mem' := rfl
  mul_mem' {g h} hg hh := by change g.a + h.a = 0; rw [hg, hh, add_zero]
  inv_mem' {g} hg := by change -g.a = 0; rw [hg, neg_zero]

/-- Type alias for `MomentumCentralSubgroup θ` in Isham's semidirect product. -/
abbrev MomentumCentralGroup (θ : Matrix (Fin 2) (Fin 2) ℝ) : Type := MomentumCentralSubgroup θ

/-- Constructor `(b, c, d) ↦ (0, b, c, d)` for `MomentumCentralGroup θ`. -/
def mkMomentumCentral {θ : Matrix (Fin 2) (Fin 2) ℝ} (b : ConfigPlane) (c d : ℝ) :
    MomentumCentralGroup θ := ⟨⟨0, b, c, d⟩, rfl⟩

private theorem coe_mkMomentumCentral {θ : Matrix (Fin 2) (Fin 2) ℝ} (b : ConfigPlane) (c d : ℝ) :
    (mkMomentumCentral (θ := θ) b c d : DeformedHeisenbergGroup θ) = ⟨0, b, c, d⟩ := rfl

/-- Conjugation action `a · (0, b, c, d) = (0, b, c - ⟨b, a⟩, d)` on `MomentumCentralGroup θ`. -/
noncomputable def ishamAction (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    Multiplicative ConfigPlane →* MulAut (MomentumCentralGroup θ) where
  toFun a :=
    { toFun := fun n ↦ mkMomentumCentral n.1.b (n.1.c - ⟪n.1.b, Multiplicative.toAdd a⟫_ℝ) n.1.d
      invFun := fun n ↦ mkMomentumCentral n.1.b (n.1.c + ⟪n.1.b, Multiplicative.toAdd a⟫_ℝ) n.1.d
      left_inv := fun n ↦ Subtype.ext <| DeformedHeisenbergGroup.ext n.2.symm rfl
        (by simp [coe_mkMomentumCentral]) rfl
      right_inv := fun n ↦ Subtype.ext <| DeformedHeisenbergGroup.ext n.2.symm rfl
        (by simp [coe_mkMomentumCentral]) rfl
      map_mul' := fun x y ↦ Subtype.ext <| DeformedHeisenbergGroup.ext
        (by simp [coe_mkMomentumCentral]) (by simp [coe_mkMomentumCentral])
        (by have hx : x.1.a = 0 := x.2; have hy : y.1.a = 0 := y.2
            simp only [coe_mkMomentumCentral, Subgroup.coe_mul, DeformedHeisenbergGroup.mul_c,
              DeformedHeisenbergGroup.mul_b, hx, hy, inner_zero_right, inner_add_left]; ring)
        (by simp [coe_mkMomentumCentral]) }
  map_one' := MulEquiv.ext fun n ↦ Subtype.ext <|
    DeformedHeisenbergGroup.ext n.2.symm rfl (by simp [coe_mkMomentumCentral]) rfl
  map_mul' a₁ a₂ := MulEquiv.ext fun n ↦ Subtype.ext <|
    DeformedHeisenbergGroup.ext rfl rfl (by
      change n.1.c - ⟪n.1.b, Multiplicative.toAdd (a₁ * a₂)⟫_ℝ =
        (n.1.c - ⟪n.1.b, Multiplicative.toAdd a₂⟫_ℝ) - ⟪n.1.b, Multiplicative.toAdd a₁⟫_ℝ
      rw [toAdd_mul, inner_add_right]; ring) rfl

private theorem coe_ishamAction (θ : Matrix (Fin 2) (Fin 2) ℝ) (a : Multiplicative ConfigPlane)
    (n : MomentumCentralGroup θ) :
    (ishamAction θ a n : DeformedHeisenbergGroup θ) =
      ⟨0, n.1.b, n.1.c - ⟪n.1.b, Multiplicative.toAdd a⟫_ℝ, n.1.d⟩ := by
  simp [ishamAction, coe_mkMomentumCentral]

/-- Isham semidirect product `MomentumCentralGroup θ ⋊[ishamAction θ] Multiplicative ConfigPlane
≃* DeformedHeisenbergGroup θ` sending `((0, b, c, d), a) ↦ (a, b, c + (1/2) ⟨b, a⟩, d)`. -/
noncomputable def deformedHeisenbergSemidirectEquiv (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    MomentumCentralGroup θ ⋊[ishamAction θ] Multiplicative ConfigPlane ≃*
      DeformedHeisenbergGroup θ where
  toFun x := ⟨Multiplicative.toAdd x.right, x.left.1.b,
    x.left.1.c + (1 / 2 : ℝ) * ⟪x.left.1.b, Multiplicative.toAdd x.right⟫_ℝ, x.left.1.d⟩
  invFun g := ⟨mkMomentumCentral g.b (g.c - (1 / 2 : ℝ) * ⟪g.b, g.a⟫_ℝ) g.d,
    Multiplicative.ofAdd g.a⟩
  left_inv x := SemidirectProduct.ext
    (Subtype.ext <| DeformedHeisenbergGroup.ext x.left.2.symm rfl
      (by simp [coe_mkMomentumCentral]) rfl) (by simp)
  right_inv g := DeformedHeisenbergGroup.ext rfl rfl (by simp [coe_mkMomentumCentral]) rfl
  map_mul' x y := by
    rw [SemidirectProduct.mul_def]
    refine DeformedHeisenbergGroup.ext (toAdd_mul x.right y.right) (by simp [coe_ishamAction])
      ?_ (by simp [coe_ishamAction])
    have hx : x.left.1.a = 0 := x.left.2
    simp only [Subgroup.coe_mul, DeformedHeisenbergGroup.mul_c, DeformedHeisenbergGroup.mul_b,
      coe_ishamAction, hx, inner_zero_right, toAdd_mul, inner_add_left, inner_add_right]; ring

/-! ### Main Proposition: `DeformedHeisenbergGroup θ` is the canonical group (lines 159–165) -/

/-- Extended comoment observable `P_θ^{(A,B,C,D)}(q,p) = contractionObservable θ (A,B) (q,p) + C
+ D` on `DeformedHeisenbergLieAlgebra θ`. -/
noncomputable def extendedMomentObservable (θ : Matrix (Fin 2) (Fin 2) ℝ)
    (X : DeformedHeisenbergLieAlgebra θ) (qp : PhaseSpace) : ℝ :=
  contractionObservable θ (X.a, X.b) qp + X.c + X.d

/-- Unfolded formula for `extendedMomentObservable`. -/
theorem extendedMomentObservable_def (θ : Matrix (Fin 2) (Fin 2) ℝ)
    (X : DeformedHeisenbergLieAlgebra θ) (qp : PhaseSpace) :
    extendedMomentObservable θ X qp = contractionObservable θ (X.a, X.b) qp + X.c + X.d := by rfl

/-- Bundled dual-space moment map `PhaseSpace → Module.Dual ℝ (DeformedHeisenbergLieAlgebra θ)`. -/
noncomputable def extendedMomentMap (θ : Matrix (Fin 2) (Fin 2) ℝ) (qp : PhaseSpace) :
    Module.Dual ℝ (DeformedHeisenbergLieAlgebra θ) where
  toFun X := extendedMomentObservable θ X qp
  map_add' X Y := by
    simp only [extendedMomentObservable_def, contractionObservable_def,
      DeformedHeisenbergLieAlgebra.add_a, DeformedHeisenbergLieAlgebra.add_b,
      DeformedHeisenbergLieAlgebra.add_c, DeformedHeisenbergLieAlgebra.add_d,
      inner_add_left, skewThetaPairing_add_left]; ring
  map_smul' r X := by
    simp only [extendedMomentObservable_def, contractionObservable_def,
      DeformedHeisenbergLieAlgebra.smul_a, DeformedHeisenbergLieAlgebra.smul_b,
      DeformedHeisenbergLieAlgebra.smul_c, DeformedHeisenbergLieAlgebra.smul_d,
      real_inner_smul_left, skewThetaPairing_smul_left, RingHom.id_apply, smul_eq_mul]; ring

@[simp] theorem extendedMomentMap_apply (θ : Matrix (Fin 2) (Fin 2) ℝ) (qp : PhaseSpace)
    (X : DeformedHeisenbergLieAlgebra θ) :
    extendedMomentMap θ qp X = extendedMomentObservable θ X qp := by rfl

/-- Infinitesimal phase-space action `γ : ℒ(H²_θ) → Vect(PhaseSpace)`. -/
noncomputable def extendedPhaseAction (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    InfinitesimalAction (DeformedHeisenbergLieAlgebra θ) 𝓘(ℝ, PhaseSpace) PhaseSpace :=
  translationInfinitesimalAction.comp (projPhaseSpace θ)

@[simp] theorem extendedPhaseAction_apply (θ : Matrix (Fin 2) (Fin 2) ℝ)
    (X : DeformedHeisenbergLieAlgebra θ) (qp : PhaseSpace) :
    extendedPhaseAction θ X qp = translationDir (X.a, X.b) := by
  rw [extendedPhaseAction, InfinitesimalAction.comp_apply, projPhaseSpace_apply,
    translationInfinitesimalAction_apply]

/-- `extendedMomentMap θ` is a smooth moment map for `extendedPhaseAction θ`. -/
theorem isMomentMap_extendedMomentMap (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    (modifiedSymplecticForm θ).constSmooth.IsMomentMap
      (extendedPhaseAction θ) (extendedMomentMap θ) := by
  let ν : Module.Dual ℝ (DeformedHeisenbergLieAlgebra θ) :=
    { toFun := fun X ↦ X.c + X.d, map_add' := fun _ _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ by simp; ring }
  rw [extendedPhaseAction, show extendedMomentMap θ =
      fun x ↦ ((modifiedSymplecticForm θ).translationMomentMap translationDir x).comp
        (projPhaseSpace θ : DeformedHeisenbergLieAlgebra θ →ₗ[ℝ] PhaseSpace) + ν from by
    funext qp; ext X
    simp [ν, extendedMomentObservable_def, contractionObservable_eq_translationMomentMap]; ring]
  exact ((isMomentMap_contractionObservable θ).comp (projPhaseSpace θ)).add_const ν

/-- Commutativity of Diagram (2) (`j ∘ P = γ`). -/
theorem hamiltonianVectorField_extendedMomentObservable (θ : Matrix (Fin 2) (Fin 2) ℝ)
    (X : DeformedHeisenbergLieAlgebra θ) :
    (modifiedSymplecticForm θ).constSmooth.hamiltonianVectorField
        (extendedMomentObservable θ X) = extendedPhaseAction θ X :=
  (isMomentMap_extendedMomentMap θ).hamiltonianVectorField_eq
    (SymplecticForm.isNondegenerate_constSmooth (modifiedSymplecticForm θ)) X

/-- Poisson–Lie homomorphism (Eq. (14) repaired on `DeformedHeisenbergLieAlgebra θ`):
`{P^X, P^Y}_{Ω_θ} = P^{⁅X, Y⁆}` for all `X, Y : DeformedHeisenbergLieAlgebra θ`. -/
theorem poissonBracket_extendedMomentObservable (θ : Matrix (Fin 2) (Fin 2) ℝ)
    (X Y : DeformedHeisenbergLieAlgebra θ) (qp : PhaseSpace) :
    (modifiedSymplecticForm θ).constSmooth.poissonBracket
        (extendedMomentObservable θ X) (extendedMomentObservable θ Y) qp =
      extendedMomentObservable θ ⁅X, Y⁆ qp := by
  have heval := (isMomentMap_extendedMomentMap θ).poissonBracket_eq_eval₂
    (SymplecticForm.isNondegenerate_constSmooth (modifiedSymplecticForm θ)) X Y qp
  change (modifiedSymplecticForm θ).constSmooth.poissonBracket
      (extendedMomentObservable θ X) (extendedMomentObservable θ Y) qp = _ at heval
  have hZ (Z : DeformedHeisenbergLieAlgebra θ) :
      NormedSpace.fromTangentSpace qp (extendedPhaseAction θ Z qp) = translationDir (Z.a, Z.b) := by
    rw [NormedSpace.fromTangentSpace_apply, extendedPhaseAction_apply]
  rw [heval, SymplecticForm.fromTangentSpace_constSmooth_apply, hZ X, hZ Y,
    modifiedSymplecticForm_apply, translationDir_apply, translationDir_apply,
    extendedMomentObservable_def]
  change ⟪X.a, -Y.b⟫_ℝ - ⟪-X.b, Y.a⟫_ℝ + skewThetaPairing θ (-X.b) (-Y.b) =
    contractionObservable θ (0, 0) qp + (⟪X.b, Y.a⟫_ℝ - ⟪Y.b, X.a⟫_ℝ) + skewThetaPairing θ X.b Y.b
  simp only [contractionObservable_def, inner_zero_left, skewThetaPairing_zero_left,
    inner_neg_right, inner_neg_left, real_inner_comm X.a Y.b, skewThetaPairing_neg_neg]; ring

/-- Vanishing of the moment cocycle of `extendedMomentMap θ` on `DeformedHeisenbergLieAlgebra θ`. -/
theorem momentCocycle_extendedMomentMap_eq_zero (θ : Matrix (Fin 2) (Fin 2) ℝ) (qp : PhaseSpace) :
    (modifiedSymplecticForm θ).constSmooth.momentCocycle
      (extendedPhaseAction θ) (extendedMomentMap θ) qp = 0 := by
  rw [SmoothTwoForm.momentCocycle_eq_zero_iff]; intro X Y
  rw [← (isMomentMap_extendedMomentMap θ).poissonBracket_eq_eval₂
    (SymplecticForm.isNondegenerate_constSmooth (modifiedSymplecticForm θ)) X Y qp]
  exact poissonBracket_extendedMomentObservable θ X Y qp

instance instSMulDeformedHeisenbergPhaseSpace (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    SMul (DeformedHeisenbergGroup θ) PhaseSpace := ⟨fun g qp ↦ phaseTranslation (g.a, g.b) qp⟩

@[simp] theorem deformedHeisenberg_smul_apply (θ : Matrix (Fin 2) (Fin 2) ℝ)
    (g : DeformedHeisenbergGroup θ) (qp : PhaseSpace) : g • qp = phaseTranslation (g.a, g.b) qp :=
  by rfl

instance instMulActionDeformedHeisenbergPhaseSpace (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    MulAction (DeformedHeisenbergGroup θ) PhaseSpace where
  one_smul qp := phaseTranslation_zero qp
  mul_smul g h qp := phaseTranslation_add (g.a, g.b) (h.a, h.b) qp

/-- Joint smoothness of `DeformedHeisenbergGroup θ × PhaseSpace → PhaseSpace`. -/
theorem contMDiff_deformedHeisenberg_smul (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    ContMDiff (𝓘(ℝ, DeformedHeisenbergGroup.ModelSpace).prod 𝓘(ℝ, PhaseSpace))
      𝓘(ℝ, PhaseSpace) ∞ (fun p : DeformedHeisenbergGroup θ × PhaseSpace ↦ p.1 • p.2) := by
  let φ := DeformedHeisenbergGroup.diffeomorphProd θ
  let Φ : DeformedHeisenbergGroup θ × PhaseSpace →
      DeformedHeisenbergGroup.ModelSpace × PhaseSpace := fun p ↦ (φ p.1, p.2)
  have hΦ : ContMDiff (𝓘(ℝ, DeformedHeisenbergGroup.ModelSpace).prod 𝓘(ℝ, PhaseSpace))
      𝓘(ℝ, DeformedHeisenbergGroup.ModelSpace × PhaseSpace) ∞ Φ :=
    (φ.contMDiff.comp contMDiff_fst).prodMk_space contMDiff_snd
  let F : DeformedHeisenbergGroup.ModelSpace × PhaseSpace → PhaseSpace :=
    fun q ↦ (q.2.1 + q.1.1, q.2.2 - q.1.2.1)
  have hF : ContDiff ℝ ∞ F :=
    (contDiff_snd.fst.add contDiff_fst.fst).prodMk (contDiff_snd.snd.sub contDiff_fst.snd.fst)
  rw [show (fun p : DeformedHeisenbergGroup θ × PhaseSpace ↦ p.1 • p.2) = fun p ↦ F (Φ p) from by
    funext p; simp [F, Φ, φ, phaseTranslation_apply]]
  exact (contMDiff_iff_contDiff.mpr hF).comp hΦ

/-- Every element of `DeformedHeisenbergGroup θ` acts symplectically on `PhaseSpace`. -/
theorem modifiedSymplecticForm_fderiv_smul (θ : Matrix (Fin 2) (Fin 2) ℝ)
    (g : DeformedHeisenbergGroup θ) (qp u v : PhaseSpace) :
    modifiedSymplecticForm θ (fderiv ℝ (fun x : PhaseSpace ↦ g • x) qp u)
        (fderiv ℝ (fun x : PhaseSpace ↦ g • x) qp v) = modifiedSymplecticForm θ u v :=
  modifiedSymplecticForm_fderiv_phaseTranslation θ (g.a, g.b) qp u v

/-- The ineffective kernel of the `DeformedHeisenbergGroup θ` action is `Subgroup.center`. -/
theorem smul_eq_self_iff_mem_center (θ : Matrix (Fin 2) (Fin 2) ℝ)
    (g : DeformedHeisenbergGroup θ) :
    (∀ qp : PhaseSpace, g • qp = qp) ↔ g ∈ Subgroup.center (DeformedHeisenbergGroup θ) := by
  rw [mem_center_deformedHeisenbergGroup_iff]
  simpa only [deformedHeisenberg_smul_apply, Prod.mk_eq_zero] using
    phaseTranslation_eq_self_iff (g.a, g.b)

/-- Differentiating `t ↦ expMap (t • X) • qp` at `t = 0` yields `extendedPhaseAction θ X qp`. -/
theorem hasDerivAt_expMap_smul (θ : Matrix (Fin 2) (Fin 2) ℝ)
    (X : DeformedHeisenbergLieAlgebra θ) (qp : PhaseSpace) :
    HasDerivAt (fun t : ℝ ↦ expMap (t • X) • qp) (extendedPhaseAction θ X qp) 0 := by
  simpa [deformedHeisenberg_smul_apply, extendedPhaseAction_apply] using
    hasDerivAt_phaseTranslation_smul (X.a, X.b) qp

/-- **Proposition** (`arXiv:1802.02330v1`, lines 159–165): `DeformedHeisenbergGroup θ` (`H²_θ`) is
a canonical group for `(PhaseSpace, modifiedSymplecticForm θ)`. -/
theorem isCanonicalGroup_deformedHeisenberg (θ : Matrix (Fin 2) (Fin 2) ℝ) :
    (modifiedSymplecticForm θ).constSmooth.IsMomentMap
        (extendedPhaseAction θ) (extendedMomentMap θ) ∧
      (∀ (X Y : DeformedHeisenbergLieAlgebra θ) (qp : PhaseSpace),
        (modifiedSymplecticForm θ).constSmooth.poissonBracket
          (extendedMomentObservable θ X) (extendedMomentObservable θ Y) qp =
          extendedMomentObservable θ ⁅X, Y⁆ qp) ∧
      (∀ X : DeformedHeisenbergLieAlgebra θ,
        (modifiedSymplecticForm θ).constSmooth.hamiltonianVectorField
          (extendedMomentObservable θ X) = extendedPhaseAction θ X) ∧
      (∀ qp : PhaseSpace, (modifiedSymplecticForm θ).constSmooth.momentCocycle
        (extendedPhaseAction θ) (extendedMomentMap θ) qp = 0) ∧
      (∀ (g : DeformedHeisenbergGroup θ) (qp u v : PhaseSpace),
        modifiedSymplecticForm θ (fderiv ℝ (fun x : PhaseSpace ↦ g • x) qp u)
          (fderiv ℝ (fun x : PhaseSpace ↦ g • x) qp v) = modifiedSymplecticForm θ u v) ∧
      (∀ g : DeformedHeisenbergGroup θ,
        (∀ qp : PhaseSpace, g • qp = qp) ↔ g ∈ Subgroup.center (DeformedHeisenbergGroup θ)) ∧
      (∀ (X : DeformedHeisenbergLieAlgebra θ) (qp : PhaseSpace),
        HasDerivAt (fun t : ℝ ↦ expMap (t • X) • qp) (extendedPhaseAction θ X qp) 0) :=
  ⟨isMomentMap_extendedMomentMap θ, poissonBracket_extendedMomentObservable θ,
   hamiltonianVectorField_extendedMomentObservable θ, momentCocycle_extendedMomentMap_eq_zero θ,
   modifiedSymplecticForm_fderiv_smul θ, smul_eq_self_iff_mem_center θ, hasDerivAt_expMap_smul θ⟩

/-- Intended-domain joint non-vacuity check at `θ = skewMatrix2D ϑ` (`ϑ ≠ 0`). -/
theorem canonicalGroup_nonvacuity_skewMatrix2D {ϑ : ℝ} (hϑ : ϑ ≠ 0) :
    let θ := skewMatrix2D ϑ
    θᵀ = -θ ∧ θ ≠ 0 ∧
      (⁅(⟨0, stdBasisVec 0, 0, 0⟩ : DeformedHeisenbergLieAlgebra θ),
        (⟨0, stdBasisVec 1, 0, 0⟩ : DeformedHeisenbergLieAlgebra θ)⁆ ≠ 0) ∧
      Function.Surjective (fun X : DeformedHeisenbergLieAlgebra θ ↦ extendedPhaseAction θ X 0) ∧
      heisenbergCocycleZ1 ≠ 0 ∧ noncommCocycleZ2 θ ≠ 0 ∧
      ¬ Nonempty (DeformedHeisenbergGroup θ ≃* HeisenbergGroup2D × Multiplicative ℝ) := by
  intro θ; have hskew : θᵀ = -θ := transpose_skewMatrix2D ϑ
  have hne : θ ≠ 0 := fun h0 ↦ hϑ (by simpa [θ] using congr_fun (congr_fun h0 0) 1)
  refine ⟨hskew, hne, fun hc ↦ ?_, fun v ↦ ?_, fun hz1 ↦ ?_, fun hz2 ↦ ?_,
    not_nonempty_mulEquiv_heisenbergGroup2D_prod hskew hne⟩
  · simpa [θ, skewThetaPairing_skewMatrix2D, stdBasisVec_apply, hϑ] using
      congrArg DeformedHeisenbergLieAlgebra.d hc
  · let u : PhaseSpace := NormedSpace.fromTangentSpace (0 : PhaseSpace) v
    refine ⟨⟨u.1, -u.2, 0, 0⟩, (NormedSpace.fromTangentSpace (0 : PhaseSpace)).injective ?_⟩
    have hX : NormedSpace.fromTangentSpace (0 : PhaseSpace)
        (extendedPhaseAction θ ⟨u.1, -u.2, 0, 0⟩ 0) = translationDir (u.1, -u.2) := by
      rw [NormedSpace.fromTangentSpace_apply, extendedPhaseAction_apply]
    rw [hX]; simp [u]
  · have h1 := heisenbergCocycleZ1_apply (0, stdBasisVec 0) (stdBasisVec 0, 0)
    simp only [hz1, Submodule.coe_zero, ← LieModule.Cohomology.twoCochain_val_apply,
      LinearMap.zero_apply, map_zero] at h1
    exact stdBasisVec_ne_zero 0 (by simpa using h1.symm)
  · have h2 := noncommCocycleZ2_apply θ (0, stdBasisVec 0) (0, stdBasisVec 1)
    simp [hz2, ← LieModule.Cohomology.twoCochain_val_apply, skewThetaPairing_stdBasis_01 hskew,
      θ] at h2
    exact hϑ h2.symm

end Papers.arxiv_1802_02330
