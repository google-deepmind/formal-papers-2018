module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RepresentationTheory.Character
public import PaperLib.RepresentationTheory.ProjectiveRepresentation.Schur
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.Extension
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.Finite
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.RootsOfUnity

import TauCeti.RepresentationTheory.CharacterTable.Values

/-!
# Projective representations, their characters, and the finite central extension `G_β`

Let `G` be a finite group and `β : G → G → ℂˣ` a normalized 2-cocycle. A `β`-projective
representation is a map `ρ : G → GL(V)` with `ρ(g) ρ(h) = β(g, h) ρ(g h)`. The simple objects of
`Z(Vec_G^{ω⁻¹})` are labelled by irreducible `θ_a`-projective representations of centralizers
`C(a)`, and the modular data of Theorem 2.1 is written in terms of their characters `χ_ρ`.
Section 2 of arXiv:1808.05060v3 recalls the twisted character relations, and Section 3.1 with
Appendix A reduces the whole theory to ordinary representations of a finite central extension
`G_β` of `G`. This module formalizes both, on top of
`TauCeti.RepresentationTheory.ProjectiveRepresentation` and
`PaperLib.RepresentationTheory.ProjectiveRepresentation`.

## Contents

* `IsUnitaryTwoCocycle`, `IsBetaProjectiveRep`, `projectiveCharacter`: the standing hypothesis on
  `β`, Definition 2.2 and Definition 2.3.
* `projectiveCharacter_mul_of_finrank_eq_one`, `projectiveCharacter_conj`,
  `projectiveCharacter_inv`: Equations (2.4), (2.5) and (2.6).
* `FiniteGroupExtension`, `liftToFiniteExtension`, `restrictFromFiniteExtension`: the group
  `G_β`, the map `f` and its inverse `f⁻¹` of Theorem 3.1 (restated as Theorem A.7), for a
  cocycle with values in the `m`-th roots of unity `μ_m`.
* `liftToFiniteExtension_injective`, `liftToFiniteExtension_mem_range_iff`,
  `isIrreducible_iff_liftToFiniteExtension`: Theorem 3.1 and Corollary 3.2 (restated as
  Corollary A.8) in that setting.
* `exists_rescale_to_rootsOfUnity`, `FiniteRescaledExtension`, `liftToRescaledExtension`: the
  same construction for an arbitrary normalized 2-cocycle, after rescaling.
* `exists_finiteGroupExtension_of_unitary`: Theorem 3.1 and Corollary 3.2 under the hypotheses of
  the paper.

## The construction

As in the proof of Theorem A.7, `G_β` is the set `μ_m × G` with the twisted multiplication
`(z, g) (w, h) = (z w β(g, h), g h)`, and `f(ρ)(z, g) = z ρ(g)`. Since `f(ρ)(1, g) = ρ(g)`, the
map `f` is injective, its image consists of the representations on which the central subgroup
`μ_m` acts by its tautological character, and `ρ` and `f(ρ)` have the same invariant subspaces.
The group and the linearization are those of `TauCeti` (`TauCeti.FactorSet.Extension`,
`TauCeti.IsProjectiveRep.linearizationRepresentation`), restricted from the central extension by
`ℂˣ` to the finite subgroup `μ_m × G`.

## Two remarks on the source

* Equation (2.4), `χ_ρ(g) χ_ρ(h) = β(g, h) χ_ρ(g h)`, holds when `dim V = 1`
  (`projectiveCharacter_mul_of_finrank_eq_one`) and fails in every higher dimension: at
  `g = h = 1` the two sides are `(dim V)²` and `dim V` (`not_projectiveCharacter_mul_general`).
* The proof of Theorem A.7 says that a unitary 2-cocycle takes values in the `|G|`-th roots of
  unity. That is true only up to a coboundary: `exists_rescale_to_rootsOfUnity` produces
  `c : G → ℂˣ` with `c(1) = 1` such that `c(g) c(h) c(g h)⁻¹ β(g, h)` is `μ_{|G|}`-valued. The
  general statements therefore use the extension `FiniteRescaledExtension β` attached to the
  rescaled cocycle and the lift `(z, g) ↦ z c(g) ρ(g)`. Unitarity of `β` is not needed for
  Theorem 3.1 (`exists_finiteGroupExtension`); it is needed for Equation (2.6), where it forces
  `|c(g)| = 1`.
-/

public section

namespace Papers.arxiv_1808_05060

open TauCeti

/-! ### Projective representations and their characters -/

section Definitions

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

/-- The standing hypothesis of Section 2 on `β : G → G → ℂˣ`: it is a normalized 2-cocycle,
`β(g, h) β(g h, k) = β(h, k) β(g, h k)` and `β(1, g) = 1`, and it is *unitary*,
`|β(g, h)| = 1`. -/
def IsUnitaryTwoCocycle (β : G → G → ℂˣ) : Prop :=
  TauCeti.IsFactorSet β ∧ ∀ g h : G, ‖(β g h : ℂ)‖ = 1

/-- `β` is a unitary 2-cocycle exactly when it is a normalized 2-cocycle
(`TauCeti.IsFactorSet`) with `|β(g, h)| = 1` for all `g, h`. -/
theorem isUnitaryTwoCocycle_iff {β : G → G → ℂˣ} :
    IsUnitaryTwoCocycle β ↔ TauCeti.IsFactorSet β ∧ ∀ g h : G, ‖(β g h : ℂ)‖ = 1 := by
  unfold IsUnitaryTwoCocycle; rfl

/-- **Definition 2.2**: `(V, ρ)` is a `β`-projective representation of `G` if `ρ : G → GL(V)`
satisfies `ρ(g) ρ(h) = β(g, h) ρ(g h)`. This is `TauCeti.IsProjectiveRep ρ β`, which also records
`ρ(1) = 1` and that `β` is a normalized 2-cocycle. -/
abbrev IsBetaProjectiveRep (β : G → G → ℂˣ) (ρ : G → V ≃ₗ[ℂ] V) : Prop :=
  TauCeti.IsProjectiveRep ρ β

/-- **Definition 2.3**: the projective character `χ_ρ(g) = tr(ρ(g))`. -/
noncomputable def projectiveCharacter (ρ : G → V ≃ₗ[ℂ] V) (g : G) : ℂ :=
  LinearMap.trace ℂ V (ρ g).toLinearMap

omit [Group G] in
/-- `χ_ρ(g)` is the trace of the linear map `ρ(g)`. -/
theorem projectiveCharacter_def (ρ : G → V ≃ₗ[ℂ] V) (g : G) :
    projectiveCharacter ρ g = LinearMap.trace ℂ V (ρ g).toLinearMap := by
  unfold projectiveCharacter; rfl

/-- `χ_ρ(1) = dim V`. -/
theorem projectiveCharacter_one [FiniteDimensional ℂ V] {β : G → G → ℂˣ}
    {ρ : G → V ≃ₗ[ℂ] V} (hρ : IsBetaProjectiveRep β ρ) :
    projectiveCharacter ρ 1 = (Module.finrank ℂ V : ℂ) := by
  simp [projectiveCharacter, hρ.map_one]

omit [Group G] in
/-- Linearly equivalent projective representations (Definition A.1) have the same character:
if `f ∘ ρ(g) = ψ(g) ∘ f` for an isomorphism `f : V → W`, then `χ_ρ = χ_ψ`. -/
theorem projectiveCharacter_eq_of_equiv {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ₁ : G → V ≃ₗ[ℂ] V} {ρ₂ : G → W ≃ₗ[ℂ] W}
    (e : TauCeti.ProjectiveLinearEquiv ρ₁ ρ₂) :
    projectiveCharacter ρ₁ = projectiveCharacter ρ₂ := by
  funext g
  have hconj : (ρ₂ g).toLinearMap = e.toLinearEquiv.conj (ρ₁ g).toLinearMap := by
    ext w
    have h := e.map_apply g (e.toLinearEquiv.symm w)
    rw [← ProjectiveLinearEquiv.coe_toLinearEquiv, e.toLinearEquiv.apply_symm_apply] at h
    simpa [LinearEquiv.conj_apply] using h.symm
  rw [projectiveCharacter_def, projectiveCharacter_def, hconj, LinearMap.trace_conj']

omit [Group G] in
/-- The character of a direct sum (Definition A.2) is the sum of the characters:
`χ_{ρ ⊕ ψ} = χ_ρ + χ_ψ`. -/
theorem projectiveCharacter_prod [FiniteDimensional ℂ V] {W : Type*} [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W]
    {ρ₁ : G → V ≃ₗ[ℂ] V} {ρ₂ : G → W ≃ₗ[ℂ] W} (g : G) :
    projectiveCharacter (fun x ↦ (ρ₁ x).prodCongr (ρ₂ x)) g =
      projectiveCharacter ρ₁ g + projectiveCharacter ρ₂ g := by
  unfold projectiveCharacter
  have hmap : ((ρ₁ g).prodCongr (ρ₂ g)).toLinearMap =
      LinearMap.prodMap (ρ₁ g).toLinearMap (ρ₂ g).toLinearMap := rfl
  rw [hmap]
  simpa using LinearMap.congr_fun
    (LinearMap.trace_prodMap (R := ℂ) (M := V) (N := W)) ((ρ₁ g).toLinearMap, (ρ₂ g).toLinearMap)

end Definitions

/-! ### The twisted character relations (2.4) and (2.5) -/

section CharacterIdentities

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

/-- An endomorphism of a 1-dimensional space is multiplication by its trace. -/
private lemma eq_trace_smul_one_of_finrank_eq_one (hdim : Module.finrank ℂ V = 1)
    (f : Module.End ℂ V) : f = LinearMap.trace ℂ V f • (1 : Module.End ℂ V) := by
  have : FiniteDimensional ℂ V := Module.finite_of_finrank_eq_succ hdim
  obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.mp hdim
  obtain ⟨c, hc⟩ := hv (f v)
  have hf : f = c • (1 : Module.End ℂ V) := by
    ext w
    obtain ⟨a, rfl⟩ := hv w
    simp [← hc, smul_comm a c]
  have htr : LinearMap.trace ℂ V f = c := by
    rw [hf, map_smul, LinearMap.trace_one, hdim]
    simp
  rw [htr]
  exact hf

/-- **Equation (2.4)** for 1-dimensional `β`-projective representations:
`χ_ρ(g) χ_ρ(h) = β(g, h) χ_ρ(g h)`. In dimension `1` every `ρ(g)` is the scalar `χ_ρ(g)`, so
this is the trace of the defining relation `ρ(g) ρ(h) = β(g, h) ρ(g h)`. -/
theorem projectiveCharacter_mul_of_finrank_eq_one
    (hdim : Module.finrank ℂ V = 1) {β : G → G → ℂˣ} {ρ : G → V ≃ₗ[ℂ] V}
    (hρ : IsBetaProjectiveRep β ρ) (g h : G) :
    projectiveCharacter ρ g * projectiveCharacter ρ h =
      (β g h : ℂ) * projectiveCharacter ρ (g * h) := by
  have hg : (ρ g : Module.End ℂ V) = projectiveCharacter ρ g • (1 : Module.End ℂ V) :=
    eq_trace_smul_one_of_finrank_eq_one hdim _
  calc projectiveCharacter ρ g * projectiveCharacter ρ h
      = LinearMap.trace ℂ V
          ((projectiveCharacter ρ g • (1 : Module.End ℂ V)) * (ρ h : Module.End ℂ V)) := by
        rw [smul_mul_assoc, one_mul, map_smul, smul_eq_mul, projectiveCharacter_def ρ h]
    _ = LinearMap.trace ℂ V ((ρ g : Module.End ℂ V) * (ρ h : Module.End ℂ V)) := by
        rw [← hg]
    _ = (β g h : ℂ) * projectiveCharacter ρ (g * h) := by
        rw [hρ.toLinearMap_mul, map_smul, smul_eq_mul, projectiveCharacter_def]

/-- **Equation (2.4)** fails in dimension greater than `1`: for the trivial 2-dimensional
representation of the trivial group, with `β = 1`,
`χ_ρ(1) χ_ρ(1) = 4 ≠ 2 = β(1, 1) χ_ρ(1)`. -/
theorem not_projectiveCharacter_mul_general :
    ∃ (β : Unit → Unit → ℂˣ) (ρ : Unit → (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)),
      IsUnitaryTwoCocycle β ∧
      IsBetaProjectiveRep β ρ ∧
      projectiveCharacter ρ () * projectiveCharacter ρ () ≠
        (β () () : ℂ) * projectiveCharacter ρ (() * ()) := by
  have hβ : TauCeti.IsFactorSet fun _ _ : Unit ↦ (1 : ℂˣ) :=
    { cocycle := fun _ _ _ ↦ by simp, one_left := fun _ ↦ rfl }
  refine ⟨fun _ _ ↦ 1, fun _ ↦ LinearEquiv.refl ℂ (ℂ × ℂ), ⟨hβ, fun _ _ ↦ by simp⟩,
    { map_one := rfl, mul_apply := fun _ _ _ ↦ by simp, isFactorSet := hβ }, ?_⟩
  have htr : projectiveCharacter (fun _ : Unit ↦ LinearEquiv.refl ℂ (ℂ × ℂ)) () = 2 := by
    -- Unfold `projectiveCharacter` on the identity linear equivalence.
    change LinearMap.trace ℂ (ℂ × ℂ) LinearMap.id = 2
    rw [LinearMap.trace_id, Module.finrank_prod, Module.finrank_self]
    norm_num
  rw [show () * () = () from rfl, htr]
  norm_num

/-- **Equation (2.5)**:
`χ_ρ(h g h⁻¹) = β(h⁻¹, h) / (β(h, g) β(h g, h⁻¹)) χ_ρ(g)`.
Both `β(h, g) β(h g, h⁻¹) ρ(h g h⁻¹)` and `β(h⁻¹, h) ρ(g)` are products of `ρ(h)`, `ρ(g)` and
`ρ(h⁻¹)`, in cyclically permuted orders, so they have the same trace. -/
theorem projectiveCharacter_conj {β : G → G → ℂˣ} {ρ : G → V ≃ₗ[ℂ] V}
    (hρ : IsBetaProjectiveRep β ρ) (g h : G) :
    projectiveCharacter ρ (h * g * h⁻¹) =
      ((β h⁻¹ h : ℂ) / ((β h g : ℂ) * (β (h * g) h⁻¹ : ℂ))) * projectiveCharacter ρ g := by
  have hconj : (ρ h : Module.End ℂ V) * (ρ g : Module.End ℂ V) * (ρ h⁻¹ : Module.End ℂ V) =
      ((β h g : ℂ) * (β (h * g) h⁻¹ : ℂ)) • (ρ (h * g * h⁻¹) : Module.End ℂ V) := by
    rw [hρ.toLinearMap_mul, smul_mul_assoc, hρ.toLinearMap_mul, smul_smul]
  have hcancel : (ρ h⁻¹ : Module.End ℂ V) * ((ρ h : Module.End ℂ V) * (ρ g : Module.End ℂ V)) =
      (β h⁻¹ h : ℂ) • (ρ g : Module.End ℂ V) := by
    rw [← mul_assoc, hρ.toLinearMap_mul, inv_mul_cancel, hρ.map_one, smul_mul_assoc]
    rfl
  have htr : ((β h g : ℂ) * (β (h * g) h⁻¹ : ℂ)) * projectiveCharacter ρ (h * g * h⁻¹) =
      (β h⁻¹ h : ℂ) * projectiveCharacter ρ g := by
    simpa only [hconj, hcancel, map_smul, smul_eq_mul, ← projectiveCharacter_def] using
      LinearMap.trace_mul_comm ℂ ((ρ h : Module.End ℂ V) * (ρ g : Module.End ℂ V))
        (ρ h⁻¹ : Module.End ℂ V)
  have hne : (β h g : ℂ) * (β (h * g) h⁻¹ : ℂ) ≠ 0 :=
    mul_ne_zero (β h g).ne_zero (β (h * g) h⁻¹).ne_zero
  rw [div_mul_eq_mul_div, eq_div_iff hne, mul_comm]
  exact htr

end CharacterIdentities

section FiniteGroupExtensionTheory

attribute [local instance] TauCeti.trivialMulDistribMulAction

variable {G : Type} [Group G]

/-! ### The central extension `G_β` for a cocycle with values in roots of unity -/

/-- The group extension `G_β` of Theorem 3.1, for a normalized 2-cocycle `β` whose values satisfy
`β(g, h)^m = 1`. As in the proof of Theorem A.7 it is the set `μ_m × G` with multiplication
`(z, g) (w, h) = (z w β(g, h), g h)`, a central extension of `G` by the `m`-th roots of unity. -/
abbrev FiniteGroupExtension (β : G → G → ℂˣ) [hβ : TauCeti.IsFactorSet β]
    {m : ℕ} (hpow : ∀ g h : G, β g h ^ m = 1) : Type :=
  (hβ.toRootsOfUnityFactorSet hpow).Extension

/-- `G_β` is finite when `G` is finite and `m ≠ 0`: it has `m |G|` elements. -/
instance instFiniteFiniteGroupExtension [Finite G] {β : G → G → ℂˣ} [hβ : TauCeti.IsFactorSet β]
    {m : ℕ} [NeZero m] (hpow : ∀ g h : G, β g h ^ m = 1) :
    Finite (FiniteGroupExtension β hpow) :=
  inferInstance

/-- The inclusion `(z, g) ↦ (z, g)` of `G_β = μ_m × G` into the central extension `ℂˣ × G` of
`G` by `ℂˣ` defined by the same cocycle `β`. -/
def finiteExtensionToCentralExtension {β : G → G → ℂˣ} [hβ : TauCeti.IsFactorSet β]
    {m : ℕ} (hpow : ∀ g h : G, β g h ^ m = 1) :
    FiniteGroupExtension β hpow →* (IsFactorSet.toFactorSet β (fun _ _ ↦ rfl)).Extension where
  toFun x := ⟨(x.left : ℂˣ), x.right⟩
  map_one' := FactorSet.Extension.ext (by simp) rfl
  map_mul' x y := FactorSet.Extension.ext (by
    simp only [FactorSet.Extension.mul_left, IsFactorSet.toFactorSet_apply,
      Subgroup.coe_mul, IsFactorSet.coe_toRootsOfUnityFactorSet_apply]
    rfl) rfl

/-- The inclusion of `G_β` into the `ℂˣ`-extension sends `(z, g)` to `(z, g)`. -/
@[simp]
theorem finiteExtensionToCentralExtension_apply {β : G → G → ℂˣ} [hβ : TauCeti.IsFactorSet β]
    {m : ℕ} (hpow : ∀ g h : G, β g h ^ m = 1) (x : FiniteGroupExtension β hpow) :
    finiteExtensionToCentralExtension hpow x = ⟨(x.left : ℂˣ), x.right⟩ := by
  unfold finiteExtensionToCentralExtension
  rfl

/-- A `β`-projective representation is one for the bundled factor set
`TauCeti.IsFactorSet.toFactorSet β`, the form in which the `TauCeti` linearization consumes it. -/
private lemma isProjectiveRep_toFactorSet {V : Type*} [AddCommGroup V] [Module ℂ V]
    {β : G → G → ℂˣ} [TauCeti.IsFactorSet β] {ρ : G → V ≃ₗ[ℂ] V}
    (hρ : IsBetaProjectiveRep β ρ) :
    TauCeti.IsProjectiveRep ρ (Function.curry ⇑(IsFactorSet.toFactorSet β (fun _ _ ↦ rfl))) := by
  rwa [IsFactorSet.curry_coe_toFactorSet]

/-- The map `f` of **Theorem 3.1**: a `β`-projective representation `(V, ρ)` of `G` gives the
linear representation `f(ρ)(z, g) = z ρ(g)` of `G_β` on the same space `V`. -/
noncomputable def liftToFiniteExtension {V : Type*} [AddCommGroup V] [Module ℂ V]
    {β : G → G → ℂˣ} [hβ : TauCeti.IsFactorSet β] {m : ℕ}
    (hpow : ∀ g h : G, β g h ^ m = 1)
    (ρ : G → V ≃ₗ[ℂ] V) (hρ : IsBetaProjectiveRep β ρ) :
    Representation ℂ (FiniteGroupExtension β hpow) V :=
  ((isProjectiveRep_toFactorSet hρ).linearizationRepresentation (fun _ _ ↦ rfl)).comp
    (finiteExtensionToCentralExtension hpow)

/-- `f(ρ)(z, g) v = z ρ(g) v`. -/
@[simp]
theorem liftToFiniteExtension_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    {β : G → G → ℂˣ} [hβ : TauCeti.IsFactorSet β] {m : ℕ}
    (hpow : ∀ g h : G, β g h ^ m = 1)
    (ρ : G → V ≃ₗ[ℂ] V) (hρ : IsBetaProjectiveRep β ρ)
    (x : FiniteGroupExtension β hpow) (v : V) :
    liftToFiniteExtension hpow ρ hρ x v = ((x.left : ℂˣ) : ℂ) • ρ x.right v := by
  unfold liftToFiniteExtension
  simp [MonoidHom.comp_apply, finiteExtensionToCentralExtension_apply]

/-- The inverse `f⁻¹` of **Theorem 3.1**: a linear representation `ψ` of `G_β` restricts along
the section `g ↦ (1, g)` to the family `f⁻¹(ψ)(g) = ψ(1, g)` of automorphisms of `V`. It is a
`β`-projective representation when `ψ` is in the image of `f`. -/
noncomputable def restrictFromFiniteExtension {V : Type*} [AddCommGroup V] [Module ℂ V]
    {β : G → G → ℂˣ} [hβ : TauCeti.IsFactorSet β] {m : ℕ}
    (hpow : ∀ g h : G, β g h ^ m = 1)
    (ψ : Representation ℂ (FiniteGroupExtension β hpow) V) : G → V ≃ₗ[ℂ] V :=
  fun g ↦
    LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ V
      (ψ.asGroupHom ((hβ.toRootsOfUnityFactorSet hpow).canonicalSection g))

/-- `f⁻¹(ψ)(g) v = ψ(1, g) v`. -/
@[simp]
theorem restrictFromFiniteExtension_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    {β : G → G → ℂˣ} [hβ : TauCeti.IsFactorSet β] {m : ℕ}
    (hpow : ∀ g h : G, β g h ^ m = 1)
    (ψ : Representation ℂ (FiniteGroupExtension β hpow) V) (g : G) (v : V) :
    restrictFromFiniteExtension hpow ψ g v = ψ ⟨1, g⟩ v := by
  unfold restrictFromFiniteExtension
  rw [FactorSet.canonicalSection_apply]
  rfl

/-- **Theorem 3.1** (restated as Theorem A.7), injectivity: the map `f` from `β`-projective
representations of `G` on `V` to linear representations of `G_β` on `V` is injective, because
`f(ρ)(1, g) = ρ(g)`. -/
theorem liftToFiniteExtension_injective {V : Type*} [AddCommGroup V] [Module ℂ V]
    {β : G → G → ℂˣ} [hβ : TauCeti.IsFactorSet β] {m : ℕ}
    (hpow : ∀ g h : G, β g h ^ m = 1)
    {ρ₁ ρ₂ : G → V ≃ₗ[ℂ] V} (hρ₁ : IsBetaProjectiveRep β ρ₁) (hρ₂ : IsBetaProjectiveRep β ρ₂)
    (heq : liftToFiniteExtension hpow ρ₁ hρ₁ = liftToFiniteExtension hpow ρ₂ hρ₂) :
    ρ₁ = ρ₂ := by
  funext g
  ext v
  simpa using LinearMap.congr_fun (congrArg (fun f ↦ f ⟨1, g⟩) heq) v

/-- If the central subgroup `μ_m` of `G_β` acts through `ψ` by its tautological character,
`ψ(z, 1) = z`, then `ψ(z, g) = z ψ(1, g)`. -/
private lemma apply_eq_smul_apply_section {V : Type*} [AddCommGroup V] [Module ℂ V]
    {β : G → G → ℂˣ} [hβ : TauCeti.IsFactorSet β] {m : ℕ}
    (hpow : ∀ g h : G, β g h ^ m = 1)
    {ψ : Representation ℂ (FiniteGroupExtension β hpow) V}
    (hψ : ∀ z : rootsOfUnity m ℂ, ψ ⟨z, 1⟩ = ((z : ℂˣ) : ℂ) • LinearMap.id)
    (z : rootsOfUnity m ℂ) (g : G) (v : V) :
    ψ ⟨z, g⟩ v = ((z : ℂˣ) : ℂ) • ψ ⟨1, g⟩ v := by
  have hfac : (⟨z, g⟩ : FiniteGroupExtension β hpow) = ⟨z, 1⟩ * ⟨1, g⟩ := by
    ext <;> simp
  rw [hfac, map_mul, hψ]
  rfl

/-- If `μ_m` acts through `ψ` by its tautological character, then `f⁻¹(ψ)` is a `β`-projective
representation: `(1, g) (1, h) = (β(g, h), g h)` in `G_β`, so
`ψ(1, g) ψ(1, h) = β(g, h) ψ(1, g h)`. -/
private lemma isBetaProjectiveRep_restrictFromFiniteExtension
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {β : G → G → ℂˣ} [hβ : TauCeti.IsFactorSet β] {m : ℕ}
    (hpow : ∀ g h : G, β g h ^ m = 1)
    {ψ : Representation ℂ (FiniteGroupExtension β hpow) V}
    (hψ : ∀ z : rootsOfUnity m ℂ, ψ ⟨z, 1⟩ = ((z : ℂˣ) : ℂ) • LinearMap.id) :
    IsBetaProjectiveRep β (restrictFromFiniteExtension hpow ψ) where
  isFactorSet := hβ
  map_one := LinearEquiv.ext fun v ↦ by
    have h1 : (⟨1, 1⟩ : FiniteGroupExtension β hpow) = 1 := rfl
    simp [h1]
  mul_apply g h v := by
    have hmul : (⟨1, g⟩ * ⟨1, h⟩ : FiniteGroupExtension β hpow) =
        ⟨hβ.toRootsOfUnityFactorSet hpow (g, h), g * h⟩ := by
      ext <;> simp
    have h : ψ ⟨1, g⟩ (ψ ⟨1, h⟩ v) = ψ ⟨hβ.toRootsOfUnityFactorSet hpow (g, h), g * h⟩ v := by
      rw [← hmul, map_mul]
      rfl
    rw [restrictFromFiniteExtension_apply, restrictFromFiniteExtension_apply,
      restrictFromFiniteExtension_apply, h, apply_eq_smul_apply_section hpow hψ,
      IsFactorSet.coe_toRootsOfUnityFactorSet_apply]

/-- **Theorem 3.1** (restated as Theorem A.7), the image of `f` and its inverse: a linear
representation `ψ` of `G_β` is `f(ρ)` for some `β`-projective representation `ρ` of `G` if and
only if every central element `(z, 1)` with `z ∈ μ_m` acts as the scalar `z`. In the
presentation of `G_β` in Section 3.1 this is the condition `ψ(x) = e^{2πi/m}` on the central
generator `x`. In that case `ψ = f(f⁻¹(ψ))` with `f⁻¹(ψ)(g) = ψ(1, g)`
(`restrictFromFiniteExtension`). -/
theorem liftToFiniteExtension_mem_range_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    {β : G → G → ℂˣ} [hβ : TauCeti.IsFactorSet β] {m : ℕ}
    (hpow : ∀ g h : G, β g h ^ m = 1)
    (ψ : Representation ℂ (FiniteGroupExtension β hpow) V) :
    (∃ (ρ : G → V ≃ₗ[ℂ] V) (hρ : IsBetaProjectiveRep β ρ),
        liftToFiniteExtension hpow ρ hρ = ψ) ↔
      ∀ z : rootsOfUnity m ℂ, ψ ⟨z, 1⟩ = ((z : ℂˣ) : ℂ) • LinearMap.id := by
  constructor
  · rintro ⟨ρ, hρ, rfl⟩ z
    ext v
    simp [hρ.map_one]
  · intro hψ
    refine ⟨restrictFromFiniteExtension hpow ψ,
      isBetaProjectiveRep_restrictFromFiniteExtension hpow hψ, ?_⟩
    ext x v
    simpa using (apply_eq_smul_apply_section hpow hψ x.left x.right v).symm

/-- **Corollary 3.2** (restated as Corollary A.8): a `β`-projective representation `(V, ρ)` of
`G` is irreducible if and only if `(V, f(ρ))` is an irreducible linear representation of `G_β`.
As `f(ρ)(z, g) = z ρ(g)`, a subspace of `V` is `G`-invariant exactly when it is
`G_β`-invariant. -/
theorem isIrreducible_iff_liftToFiniteExtension {V : Type*} [AddCommGroup V] [Module ℂ V]
    {β : G → G → ℂˣ} [hβ : TauCeti.IsFactorSet β] {m : ℕ}
    (hpow : ∀ g h : G, β g h ^ m = 1)
    {ρ : G → V ≃ₗ[ℂ] V} (hρ : IsBetaProjectiveRep β ρ) :
    TauCeti.IsIrreducibleProjectiveRep ρ ↔
      (liftToFiniteExtension hpow ρ hρ).IsIrreducible := by
  have hρ' := isProjectiveRep_toFactorSet hρ
  -- `TauCeti` proves the statement for the extension of `G` by all of `ℂˣ`.
  rw [hρ'.isIrreducibleProjectiveRep_iff_linearizationRepresentation (fun _ _ ↦ rfl)]
  -- A subspace is invariant under `ℂˣ × G` exactly when it is invariant under `μ_m × G`.
  have hiff : ∀ W : Submodule ℂ V,
      (∀ x : (IsFactorSet.toFactorSet β (fun _ _ ↦ rfl)).Extension, ∀ w ∈ W,
        hρ'.linearizationRepresentation (fun _ _ ↦ rfl) x w ∈ W) ↔
      (∀ x : FiniteGroupExtension β hpow, ∀ w ∈ W,
        liftToFiniteExtension hpow ρ hρ x w ∈ W) := fun W ↦ by
    constructor
    · intro hW x w hw
      exact hW (finiteExtensionToCentralExtension hpow x) w hw
    · intro hW x w hw
      have h := hW ⟨1, x.right⟩ w hw
      simpa [liftToFiniteExtension_apply] using W.smul_mem (x.left : ℂ) h
  -- So the two representations have the same lattice of subrepresentations.
  let eSub : Subrepresentation (hρ'.linearizationRepresentation (fun _ _ ↦ rfl)) ≃o
      Subrepresentation (liftToFiniteExtension hpow ρ hρ) :=
    { toFun := fun W ↦
        { toSubmodule := W.toSubmodule
          apply_mem_toSubmodule := (hiff W.toSubmodule).mp W.apply_mem_toSubmodule }
      invFun := fun W ↦
        { toSubmodule := W.toSubmodule
          apply_mem_toSubmodule := (hiff W.toSubmodule).mpr W.apply_mem_toSubmodule }
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact ⟨fun _ ↦ eSub.symm.isSimpleOrder, fun _ ↦ eSub.isSimpleOrder⟩

/-! ### Rescaling an arbitrary cocycle to roots of unity -/

/-- Every normalized 2-cocycle `β` on a finite group `G` is cohomologous to one with values in
the `|G|`-th roots of unity: there are `c : G → ℂˣ` with `c(1) = 1` and a `μ_{|G|}`-valued
cocycle `α` with `α(g, h) = c(g) c(h) c(g h)⁻¹ β(g, h)`. This replaces the claim in the proof of
Theorem A.7 that a unitary `β` is itself `μ_{|G|}`-valued. -/
theorem exists_rescale_to_rootsOfUnity (β : G → G → ℂˣ) [hβ : TauCeti.IsFactorSet β] :
    ∃ (α : FactorSet G (rootsOfUnity (Nat.card G) ℂ)) (c : G → ℂˣ),
      c 1 = 1 ∧ ∀ g h : G,
        (α (g, h) : ℂˣ) = c g * c h * (c (g * h))⁻¹ * β g h := by
  obtain ⟨c, hc1, hpow⟩ := TauCeti.IsFactorSet.exists_rescale_pow_card_eq_one β
  -- The rescaled function is again a normalized 2-cocycle: it is the factor set of the twisted
  -- regular representation of `β` rescaled by `c`.
  have hα : TauCeti.IsFactorSet fun g h ↦ c g * c h * (c (g * h))⁻¹ * β g h :=
    ((TauCeti.isProjectiveRep_twistedRegularRep ℂ G β).rescale c hc1).isFactorSet
  exact ⟨hα.toRootsOfUnityFactorSet hpow, c, hc1,
    fun g h ↦ IsFactorSet.coe_toRootsOfUnityFactorSet_apply hα hpow (g, h)⟩

/-- The rescaling `g ↦ c(g) ρ(g)` of a family `ρ : G → GL(V)` by scalars `c : G → ℂˣ`. -/
def rescaleProjRep {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : G → ℂˣ) (ρ : G → V ≃ₗ[ℂ] V) : G → V ≃ₗ[ℂ] V :=
  fun g ↦ (ρ g).trans (LinearEquiv.smulOfUnit (c g))

omit [Group G] in
/-- `(c ρ)(g) v = c(g) ρ(g) v`. -/
@[simp]
theorem rescaleProjRep_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : G → ℂˣ) (ρ : G → V ≃ₗ[ℂ] V) (g : G) (v : V) :
    rescaleProjRep c ρ g v = (c g : ℂ) • ρ g v := by
  unfold rescaleProjRep
  rfl

omit [Group G] in
/-- For fixed `c : G → ℂˣ`, the rescaling `ρ ↦ c ρ` is injective. -/
theorem rescaleProjRep_injective {V : Type*} [AddCommGroup V] [Module ℂ V] (c : G → ℂˣ) :
    Function.Injective (rescaleProjRep (V := V) c) := by
  intro ρ₁ ρ₂ h
  funext g
  ext v
  have hv := congrArg (fun f : G → V ≃ₗ[ℂ] V ↦ f g v) h
  exact smul_right_injective V (c g).ne_zero (by simpa using hv)

/-- If `ρ` is `β`-projective and `c(1) = 1`, then `g ↦ c(g) ρ(g)` is `α`-projective for the
cohomologous cocycle `α(g, h) = c(g) c(h) c(g h)⁻¹ β(g, h)`. -/
theorem isBetaProjectiveRep_rescaleProjRep {V : Type*} [AddCommGroup V] [Module ℂ V]
    {β α : G → G → ℂˣ} {c : G → ℂˣ}
    (hc1 : c 1 = 1) (hrel : ∀ g h : G, α g h = c g * c h * (c (g * h))⁻¹ * β g h)
    {ρ : G → V ≃ₗ[ℂ] V} (hρ : IsBetaProjectiveRep β ρ) :
    IsBetaProjectiveRep α (rescaleProjRep c ρ) := by
  have hα : α = fun g h ↦ c g * c h * (c (g * h))⁻¹ * β g h := funext fun g ↦ funext (hrel g)
  rw [hα]
  exact hρ.rescale c hc1

/-- Rescaling by `c` with `c(1) = 1` does not change the invariant subspaces, so `ρ` is
irreducible if and only if `g ↦ c(g) ρ(g)` is. -/
theorem isIrreducible_rescaleProjRep_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    {c : G → ℂˣ} (hc1 : c 1 = 1) (ρ : G → V ≃ₗ[ℂ] V) :
    TauCeti.IsIrreducibleProjectiveRep ρ ↔
      TauCeti.IsIrreducibleProjectiveRep (rescaleProjRep c ρ) :=
  (TauCeti.IsProjectiveRep.areProjectivelyEquiv_rescale
    (ρ₁ := ρ) c hc1).isIrreducibleProjectiveRep_iff.symm

/-- A chosen `μ_{|G|}`-valued cocycle `α` cohomologous to `β`, in bundled form
(`exists_rescale_to_rootsOfUnity`). -/
noncomputable def rescaledFactorSet (β : G → G → ℂˣ) [TauCeti.IsFactorSet β] :
    FactorSet G (rootsOfUnity (Nat.card G) ℂ) :=
  Classical.choose (exists_rescale_to_rootsOfUnity β)

/-- The cochain `c : G → ℂˣ` with `α(g, h) = c(g) c(h) c(g h)⁻¹ β(g, h)`, where `α` is
`rescaledFactorSet β`. -/
noncomputable def rescalingCochain (β : G → G → ℂˣ) [TauCeti.IsFactorSet β] : G → ℂˣ :=
  Classical.choose (Classical.choose_spec (exists_rescale_to_rootsOfUnity β))

/-- The rescaling cochain is normalized: `c(1) = 1`. -/
theorem rescalingCochain_one (β : G → G → ℂˣ) [TauCeti.IsFactorSet β] :
    rescalingCochain β 1 = 1 :=
  (Classical.choose_spec (Classical.choose_spec (exists_rescale_to_rootsOfUnity β))).left

/-- `α(g, h) = c(g) c(h) c(g h)⁻¹ β(g, h)` for `α = rescaledFactorSet β` and
`c = rescalingCochain β`. -/
theorem rescaledFactorSet_spec (β : G → G → ℂˣ) [TauCeti.IsFactorSet β] (g h : G) :
    ((rescaledFactorSet β) (g, h) : ℂˣ) =
      rescalingCochain β g * rescalingCochain β h * (rescalingCochain β (g * h))⁻¹ * β g h :=
  (Classical.choose_spec (Classical.choose_spec (exists_rescale_to_rootsOfUnity β))).right g h

/-- The cocycle `α = rescaledFactorSet β` as a function `G → G → ℂˣ`, the form in which it can
be compared with `β`. -/
noncomputable def rescaledCocycle (β : G → G → ℂˣ) [TauCeti.IsFactorSet β] : G → G → ℂˣ :=
  fun g h ↦ ((rescaledFactorSet β) (g, h) : ℂˣ)

/-- `rescaledCocycle β g h` is the value of `rescaledFactorSet β` at `(g, h)`. -/
@[simp]
theorem rescaledCocycle_apply (β : G → G → ℂˣ) [TauCeti.IsFactorSet β] (g h : G) :
    rescaledCocycle β g h = ((rescaledFactorSet β) (g, h) : ℂˣ) := by
  unfold rescaledCocycle
  rfl

/-- The rescaled cocycle `α` is a normalized 2-cocycle. -/
instance instIsFactorSetRescaledCocycle (β : G → G → ℂˣ) [TauCeti.IsFactorSet β] :
    TauCeti.IsFactorSet (rescaledCocycle β) where
  cocycle g h k := by
    have hc := congrArg (fun z : rootsOfUnity (Nat.card G) ℂ ↦ (z : ℂˣ))
      ((rescaledFactorSet β).isMulCocycle₂ g h k)
    simpa [rescaledCocycle, trivialMulDistribMulAction] using hc
  one_left g := by
    simp [rescaledCocycle]

/-- `α(g, h) = c(g) c(h) c(g h)⁻¹ β(g, h)` for `α = rescaledCocycle β` and
`c = rescalingCochain β`. -/
theorem rescaledCocycle_spec (β : G → G → ℂˣ) [TauCeti.IsFactorSet β] (g h : G) :
    rescaledCocycle β g h =
      rescalingCochain β g * rescalingCochain β h * (rescalingCochain β (g * h))⁻¹ * β g h :=
  rescaledFactorSet_spec β g h

/-- The rescaled cocycle takes values in the `|G|`-th roots of unity: `α(g, h)^{|G|} = 1`. -/
theorem rescaledCocycle_pow_card (β : G → G → ℂˣ) [TauCeti.IsFactorSet β] (g h : G) :
    rescaledCocycle β g h ^ Nat.card G = 1 :=
  (mem_rootsOfUnity _ _).mp ((rescaledFactorSet β) (g, h)).property

/-! ### Theorem 3.1 and Corollary 3.2 for an arbitrary cocycle -/

/-- The group extension `G_β` of Theorem 3.1 for an arbitrary normalized 2-cocycle `β` on a
finite group `G`: the extension `μ_{|G|} × G` defined by the cohomologous `μ_{|G|}`-valued
cocycle `α = rescaledCocycle β`. -/
noncomputable abbrev FiniteRescaledExtension (β : G → G → ℂˣ) [TauCeti.IsFactorSet β] : Type :=
  FiniteGroupExtension (rescaledCocycle β) (rescaledCocycle_pow_card β)

/-- `G_β` is finite when `G` is: it has `|G|²` elements. -/
instance instFiniteFiniteRescaledExtension [Finite G] (β : G → G → ℂˣ) [TauCeti.IsFactorSet β] :
    Finite (FiniteRescaledExtension β) := by
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  infer_instance

/-- The map `f` of **Theorem 3.1** for an arbitrary normalized 2-cocycle `β`: the linear
representation `f(ρ)(z, g) = z c(g) ρ(g)` of `G_β = FiniteRescaledExtension β`, where
`c = rescalingCochain β`. It is the lift of the `α`-projective representation `g ↦ c(g) ρ(g)`. -/
noncomputable def liftToRescaledExtension {V : Type*} [AddCommGroup V] [Module ℂ V]
    {β : G → G → ℂˣ} [TauCeti.IsFactorSet β]
    (ρ : G → V ≃ₗ[ℂ] V) (hρ : IsBetaProjectiveRep β ρ) :
    Representation ℂ (FiniteRescaledExtension β) V :=
  liftToFiniteExtension (rescaledCocycle_pow_card β) (rescaleProjRep (rescalingCochain β) ρ)
    (isBetaProjectiveRep_rescaleProjRep (rescalingCochain_one β) (rescaledCocycle_spec β) hρ)

/-- `f(ρ)(z, g) v = z c(g) ρ(g) v`. -/
@[simp]
theorem liftToRescaledExtension_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    {β : G → G → ℂˣ} [TauCeti.IsFactorSet β]
    (ρ : G → V ≃ₗ[ℂ] V) (hρ : IsBetaProjectiveRep β ρ)
    (x : FiniteRescaledExtension β) (v : V) :
    liftToRescaledExtension ρ hρ x v =
      ((x.left : ℂˣ) : ℂ) • (rescalingCochain β x.right : ℂ) • ρ x.right v := by
  unfold liftToRescaledExtension
  simp

/-- The character of `f(ρ)` is `χ_{f(ρ)}(z, g) = z c(g) χ_ρ(g)`. -/
theorem liftToRescaledExtension_character {V : Type*} [AddCommGroup V] [Module ℂ V]
    {β : G → G → ℂˣ} [TauCeti.IsFactorSet β]
    (ρ : G → V ≃ₗ[ℂ] V) (hρ : IsBetaProjectiveRep β ρ)
    (x : FiniteRescaledExtension β) :
    (liftToRescaledExtension ρ hρ).character x =
      (((x.left : ℂˣ) : ℂ) * (rescalingCochain β x.right : ℂ)) * projectiveCharacter ρ x.right := by
  have hmap : liftToRescaledExtension ρ hρ x =
      (((x.left : ℂˣ) : ℂ) * (rescalingCochain β x.right : ℂ)) • (ρ x.right).toLinearMap := by
    ext v
    simp [smul_smul]
  rw [Representation.character, hmap, map_smul, smul_eq_mul, projectiveCharacter_def]

/-- **Theorem 3.1** (restated as Theorem A.7), injectivity, for an arbitrary normalized
2-cocycle `β`: the map `f = liftToRescaledExtension` is injective. -/
theorem liftToRescaledExtension_injective {V : Type*} [AddCommGroup V] [Module ℂ V]
    {β : G → G → ℂˣ} [TauCeti.IsFactorSet β]
    {ρ₁ ρ₂ : G → V ≃ₗ[ℂ] V} (hρ₁ : IsBetaProjectiveRep β ρ₁) (hρ₂ : IsBetaProjectiveRep β ρ₂)
    (heq : liftToRescaledExtension ρ₁ hρ₁ = liftToRescaledExtension ρ₂ hρ₂) :
    ρ₁ = ρ₂ :=
  rescaleProjRep_injective (rescalingCochain β)
    (liftToFiniteExtension_injective (rescaledCocycle_pow_card β)
      (isBetaProjectiveRep_rescaleProjRep (rescalingCochain_one β) (rescaledCocycle_spec β) hρ₁)
      (isBetaProjectiveRep_rescaleProjRep (rescalingCochain_one β) (rescaledCocycle_spec β) hρ₂)
      heq)

/-- **Theorem 3.1** (restated as Theorem A.7), the image of `f`, for an arbitrary normalized
2-cocycle `β`: a linear representation `ψ` of `G_β = FiniteRescaledExtension β` is `f(ρ)` for
some `β`-projective representation `ρ` if and only if every central element `(z, 1)` with
`z ∈ μ_{|G|}` acts as the scalar `z`. -/
theorem liftToRescaledExtension_mem_range_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    {β : G → G → ℂˣ} [TauCeti.IsFactorSet β]
    (ψ : Representation ℂ (FiniteRescaledExtension β) V) :
    (∃ (ρ : G → V ≃ₗ[ℂ] V) (hρ : IsBetaProjectiveRep β ρ),
        liftToRescaledExtension ρ hρ = ψ) ↔
      ∀ z : rootsOfUnity (Nat.card G) ℂ, ψ ⟨z, 1⟩ = ((z : ℂˣ) : ℂ) • LinearMap.id := by
  rw [← liftToFiniteExtension_mem_range_iff (rescaledCocycle_pow_card β) ψ]
  -- It remains to match `β`-projective `ρ` with `α`-projective `ρ' = c ρ`.
  constructor
  · rintro ⟨ρ, hρ, hEq⟩
    exact ⟨rescaleProjRep (rescalingCochain β) ρ,
      isBetaProjectiveRep_rescaleProjRep (rescalingCochain_one β) (rescaledCocycle_spec β) hρ,
      hEq⟩
  · rintro ⟨ρ', hρ', hEq⟩
    -- Take `ρ = c⁻¹ ρ'`, which is `β`-projective because `β` is `α` rescaled by `c⁻¹`.
    let cInv : G → ℂˣ := fun g ↦ (rescalingCochain β g)⁻¹
    have hcInv1 : cInv 1 = 1 := by simp [cInv, rescalingCochain_one]
    have hrel : ∀ g h : G, β g h = cInv g * cInv h * (cInv (g * h))⁻¹ * rescaledCocycle β g h := by
      intro g h
      have hc : cInv g * cInv h * (cInv (g * h))⁻¹ =
          (rescalingCochain β g * rescalingCochain β h * (rescalingCochain β (g * h))⁻¹)⁻¹ := by
        simp only [cInv, mul_inv, inv_inv]
      rw [hc, rescaledCocycle_spec, inv_mul_cancel_left]
    have hρ : IsBetaProjectiveRep β (rescaleProjRep cInv ρ') :=
      isBetaProjectiveRep_rescaleProjRep hcInv1 hrel hρ'
    have hrec : rescaleProjRep (rescalingCochain β) (rescaleProjRep cInv ρ') = ρ' := by
      funext g; ext v
      simp [cInv, smul_smul]
    refine ⟨rescaleProjRep cInv ρ', hρ, ?_⟩
    simpa [liftToRescaledExtension, hrec] using hEq

/-- **Corollary 3.2** (restated as Corollary A.8) for an arbitrary normalized 2-cocycle `β`:
`(V, ρ)` is an irreducible `β`-projective representation of `G` if and only if `(V, f(ρ))` is an
irreducible linear representation of `G_β = FiniteRescaledExtension β`. -/
theorem isIrreducible_iff_liftToRescaledExtension {V : Type*} [AddCommGroup V] [Module ℂ V]
    {β : G → G → ℂˣ} [TauCeti.IsFactorSet β]
    {ρ : G → V ≃ₗ[ℂ] V} (hρ : IsBetaProjectiveRep β ρ) :
    TauCeti.IsIrreducibleProjectiveRep ρ ↔
      (liftToRescaledExtension ρ hρ).IsIrreducible := by
  rw [isIrreducible_rescaleProjRep_iff (rescalingCochain_one β) ρ]
  exact isIrreducible_iff_liftToFiniteExtension (rescaledCocycle_pow_card β)
    (isBetaProjectiveRep_rescaleProjRep (rescalingCochain_one β) (rescaledCocycle_spec β) hρ)

section GeneralExtensionTheorem

universe u

/-- **Theorem 3.1** and **Corollary 3.2** (restated as Theorem A.7 and Corollary A.8) for an
arbitrary normalized 2-cocycle `β` on a finite group `G`: there are a finite group `G_β` and,
for every complex vector space `V`, an injective map `f` from `β`-projective representations of
`G` on `V` to linear representations of `G_β` on `V`, such that `(V, ρ)` is irreducible if and
only if `(V, f(ρ))` is. Unitarity of `β` is not used. -/
theorem exists_finiteGroupExtension [Finite G] (β : G → G → ℂˣ) [TauCeti.IsFactorSet β] :
    ∃ (E : Type) (_ : Group E) (_ : Finite E)
      (f : ∀ {V : Type u} [AddCommGroup V] [Module ℂ V],
        {ρ : G → V ≃ₗ[ℂ] V // IsBetaProjectiveRep β ρ} → Representation ℂ E V),
      (∀ {V : Type u} [AddCommGroup V] [Module ℂ V], Function.Injective (@f V _ _)) ∧
      (∀ {V : Type u} [AddCommGroup V] [Module ℂ V]
        (ρ : {ρ : G → V ≃ₗ[ℂ] V // IsBetaProjectiveRep β ρ}),
        TauCeti.IsIrreducibleProjectiveRep ρ.val ↔ (f ρ).IsIrreducible) := by
  refine ⟨FiniteRescaledExtension β, inferInstance, inferInstance,
    fun ρ ↦ liftToRescaledExtension ρ.val ρ.property, ?_, ?_⟩
  · intro V _ _ ρ₁ ρ₂ h
    exact Subtype.ext (liftToRescaledExtension_injective ρ₁.property ρ₂.property h)
  · intro V _ _ ρ
    exact isIrreducible_iff_liftToRescaledExtension ρ.property

/-- **Theorem 3.1** (the group extension theorem, restated as Theorem A.7) together with
**Corollary 3.2** (restated as Corollary A.8): let `G` be a finite group and `β` a unitary
2-cocycle. Then there exist a finite group `G_β`, the group extension of `G`, and an injective
map `f` from `β`-projective representations of `G` to linear representations of `G_β` on the
same vector space, such that the `β`-projective representation `(V, ρ)` is irreducible if and
only if `(V, f(ρ))` is an irreducible linear representation.

Here `G_β` is `FiniteRescaledExtension β` and `f` is `liftToRescaledExtension`; the image of `f`
is described by `liftToRescaledExtension_mem_range_iff`. -/
theorem exists_finiteGroupExtension_of_unitary [Finite G] {β : G → G → ℂˣ}
    (hβ : IsUnitaryTwoCocycle β) :
    ∃ (E : Type) (_ : Group E) (_ : Finite E)
      (f : ∀ {V : Type u} [AddCommGroup V] [Module ℂ V],
        {ρ : G → V ≃ₗ[ℂ] V // IsBetaProjectiveRep β ρ} → Representation ℂ E V),
      (∀ {V : Type u} [AddCommGroup V] [Module ℂ V], Function.Injective (@f V _ _)) ∧
      (∀ {V : Type u} [AddCommGroup V] [Module ℂ V]
        (ρ : {ρ : G → V ≃ₗ[ℂ] V // IsBetaProjectiveRep β ρ}),
        TauCeti.IsIrreducibleProjectiveRep ρ.val ↔ (f ρ).IsIrreducible) := by
  have : TauCeti.IsFactorSet β := hβ.left
  exact exists_finiteGroupExtension β

end GeneralExtensionTheorem

/-! ### Equation (2.6): the character of an inverse -/

/-- For a unitary 2-cocycle `β`, the rescaling cochain is unitary as well: `|c(g)| = 1`. Taking
norms in `α(x, y) = c(x) c(y) c(x y)⁻¹ β(x, y)`, where `α(x, y)` is a root of unity, shows that
`g ↦ |c(g)|` is a homomorphism from the finite group `G` to the positive reals. -/
private lemma norm_rescalingCochain_eq_one [Finite G] {β : G → G → ℂˣ}
    (hβ : IsUnitaryTwoCocycle β) (g : G) :
    haveI : TauCeti.IsFactorSet β := hβ.left
    ‖(rescalingCochain β g : ℂ)‖ = 1 := by
  have : TauCeti.IsFactorSet β := hβ.left
  have hmul : ∀ x y : G, ‖(rescalingCochain β (x * y) : ℂ)‖ =
      ‖(rescalingCochain β x : ℂ)‖ * ‖(rescalingCochain β y : ℂ)‖ := by
    intro x y
    have hpow : (((rescaledFactorSet β) (x, y) : ℂˣ) : ℂ) ^ Nat.card G = 1 := by
      have h := rescaledCocycle_pow_card β x y
      rw [rescaledCocycle_apply] at h
      rw [← Units.val_pow_eq_pow_val, h, Units.val_one]
    have hα : ‖(((rescaledFactorSet β) (x, y) : ℂˣ) : ℂ)‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one hpow Nat.card_pos.ne'
    have h := congrArg (fun u : ℂˣ ↦ ‖(u : ℂ)‖) (rescaledFactorSet_spec β x y)
    simp only [hα, Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv, hβ.right x y,
      mul_one] at h
    have hne : ‖(rescalingCochain β (x * y) : ℂ)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (rescalingCochain β (x * y)).ne_zero
    simpa using (eq_mul_inv_iff_mul_eq₀ hne).mp h
  let φ : G →* ℝ :=
    { toFun := fun x ↦ ‖(rescalingCochain β x : ℂ)‖
      map_one' := by simp [rescalingCochain_one]
      map_mul' := hmul }
  have hφ : φ g ^ orderOf g = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (orderOf_pos g).ne').mp hφ

/-- The character of `f(ρ)` at the inverse of `(1, g) ∈ G_β`. As `(1, g)⁻¹ = (α(g, g⁻¹)⁻¹, g⁻¹)`
and `α(g, g⁻¹) = c(g) c(g⁻¹) β(g, g⁻¹)`,
`χ_{f(ρ)}((1, g)⁻¹) = c(g)⁻¹ β(g, g⁻¹)⁻¹ χ_ρ(g⁻¹)`. -/
private lemma liftToRescaledExtension_character_inv_section
    {V : Type*} [AddCommGroup V] [Module ℂ V] {β : G → G → ℂˣ} [TauCeti.IsFactorSet β]
    (ρ : G → V ≃ₗ[ℂ] V) (hρ : IsBetaProjectiveRep β ρ) (g : G) :
    (liftToRescaledExtension ρ hρ).character (⟨1, g⟩ : FiniteRescaledExtension β)⁻¹ =
      (rescalingCochain β g : ℂ)⁻¹ * (β g g⁻¹ : ℂ)⁻¹ * projectiveCharacter ρ g⁻¹ := by
  have hinv : (⟨1, g⟩ : FiniteRescaledExtension β)⁻¹ =
      ⟨((rescaledFactorSet β) (g, g⁻¹))⁻¹, g⁻¹⟩ := by
    apply inv_eq_of_mul_eq_one_right
    ext <;> simp
  have hα : ((rescaledFactorSet β) (g, g⁻¹) : ℂˣ) =
      rescalingCochain β g * rescalingCochain β g⁻¹ * β g g⁻¹ := by
    simpa [rescalingCochain_one] using rescaledFactorSet_spec β g g⁻¹
  rw [hinv, liftToRescaledExtension_character]
  congr 1
  simp only [InvMemClass.coe_inv, Units.val_inv_eq_inv_val, hα, Units.val_mul]
  field_simp

/-- **Equation (2.6)**: for a unitary 2-cocycle `β` on a finite group `G` and a
`β`-projective representation `(V, ρ)`,
`χ_ρ(g⁻¹) = β(g, g⁻¹) χ_ρ^*(g)`, where `χ^*` is the complex conjugate. (The paper takes `V`
finite-dimensional; the proof does not use this, and in infinite dimensions both sides are `0`
since Mathlib's trace is then `0`.)

For the linear representation `π = f(ρ)` of the finite group `G_β` one has
`χ_π(x⁻¹) = χ_π^*(x)`. At `x = (1, g)` this reads
`c(g)⁻¹ β(g, g⁻¹)⁻¹ χ_ρ(g⁻¹) = c(g)^* χ_ρ^*(g)`, and `c(g)^* = c(g)⁻¹` since `|c(g)| = 1`. -/
theorem projectiveCharacter_inv [Finite G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {β : G → G → ℂˣ} (hβ : IsUnitaryTwoCocycle β)
    {ρ : G → V ≃ₗ[ℂ] V} (hρ : IsBetaProjectiveRep β ρ) (g : G) :
    projectiveCharacter ρ g⁻¹ = (β g g⁻¹ : ℂ) * star (projectiveCharacter ρ g) := by
  have : TauCeti.IsFactorSet β := hβ.left
  let π := liftToRescaledExtension ρ hρ
  have hx : π.character ⟨1, g⟩ = (rescalingCochain β g : ℂ) * projectiveCharacter ρ g := by
    simpa using liftToRescaledExtension_character ρ hρ ⟨1, g⟩
  have hc : star (rescalingCochain β g : ℂ) = (rescalingCochain β g : ℂ)⁻¹ :=
    (Complex.inv_eq_conj (norm_rescalingCochain_eq_one hβ g)).symm
  have hconj : star (π.character ⟨1, g⟩) = π.character (⟨1, g⟩ : FiniteRescaledExtension β)⁻¹ :=
    Representation.conj_char π _
  rw [hx, liftToRescaledExtension_character_inv_section, star_mul', hc, mul_assoc] at hconj
  have hstar : star (projectiveCharacter ρ g) = (β g g⁻¹ : ℂ)⁻¹ * projectiveCharacter ρ g⁻¹ :=
    mul_left_cancel₀ (inv_ne_zero (rescalingCochain β g).ne_zero) hconj
  rw [hstar, mul_inv_cancel_left₀ (β g g⁻¹).ne_zero]

end FiniteGroupExtensionTheory

end Papers.arxiv_1808_05060
