module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Papers.arxiv_1808_05060.ModularData
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.RepresentationTheory.CharacterTable.Completeness

/-!
# Modularity of `Rep(D^ω G)` and `Z(Vec_G^{ω⁻¹})`

The introduction of arXiv:1808.05060v3 recalls that the Drinfeld centers `Z(Vec_G^ω)` "are
modular tensor categories", and Sections 2.1 and 2.3.3 use this: the S-matrix of Theorem 2.1 is
the S-matrix of a modular category. The paper does not prove modularity. This module does, for a
finite group `G` and a unitary normalized 3-cocycle `ω`, by showing that the normalized S-matrix
`S` of Theorem 2.1 (`sMatrixNorm ω`) is unitary.

## Main declarations

* `IsTwistedClassFunction`, `projective_classFunction_mem_span_irreducible`: the irreducible
  `β`-projective characters of a finite group span the functions satisfying Equation (2.5).
* `CommPairs`, `commInner`, `equivariantSpace`, `simpleCharFn`: the character `Φ_X(g, h) =
  tr_X(δ_g h̄)` of a simple `D^ω G`-module `X`, as a function on commuting pairs `(g, h)`, and the
  space of functions satisfying Equation (2.10) in which these characters live.
* `commInner_simpleCharFn`, `equivariantSpace_le_span_simpleCharFn`: the characters `Φ_X` form an
  orthonormal basis of that space.
* `sMatrixNorm_mul_conjTranspose`: **unitarity**, `S Sᴴ = 1`.
* `isModularCategory_repDouble`, `isModularCategory_drinfeldCenter`: `Rep(D^ω G)` and
  `Z(Vec_G^{ω⁻¹})` are modular.

## Proof strategy

By Theorem 2.1, `S_{X, Y} = |G|⁻¹ ∑_{gh = hg} conj(Φ_X(g, h)) conj(Φ_Y(h, g))`. In terms of the
Hermitian form `⟨u, v⟩ = |G|⁻¹ ∑_{gh = hg} u(g, h) conj(v(g, h))` on functions on commuting pairs,
and the antilinear involution `(J u)(g, h) = conj(u(h, g))`, this reads `S_{X, Y} = ⟨J Φ_X, Φ_Y⟩`.

1. Each `Φ_X` satisfies Equation (2.10), `Φ(g, h) = c(g, h; x) Φ(x g x⁻¹, x h x⁻¹)`, where `c` is
   the scalar `conjScalar` of that equation. Such functions form the space `equivariantSpace ω`,
   and `J` preserves it because `c(g, h; x) c(h, g; x) = 1` (`conjScalar_mul_swap`).
2. *Orthonormality*, `⟨Φ_X, Φ_Y⟩ = δ_{X, Y}`. A simple module is induced from an irreducible
   `θ_a`-projective representation `ρ` of a centralizer `C(a)` (Section 2.3.1), `Φ_X` vanishes
   unless `g` is conjugate to `a`, and `Φ_X(a, h) = χ_ρ(h)`. Equation (2.10) and the
   orbit-stabilizer theorem reduce `⟨Φ_X, Φ_Y⟩` to the orthogonality relation for the projective
   characters of `C(a)`.
3. *Completeness*. An element of `equivariantSpace ω` supported on the conjugacy class of `a` is
   determined by its restriction to `{a} × C(a)`, which satisfies Equation (2.5) for `θ_a`. So it
   is enough to know that the irreducible `θ_a`-projective characters span such functions. This
   is deduced from the corresponding fact for the ordinary characters of the finite central
   extension of Theorem 3.1.
4. By 2 and 3, Parseval's identity holds in `equivariantSpace ω`, and
   `(S Sᴴ)_{X, Y} = ∑_Z ⟨J Φ_X, Φ_Z⟩ conj⟨J Φ_Y, Φ_Z⟩ = ⟨J Φ_X, J Φ_Y⟩ = ⟨Φ_Y, Φ_X⟩ = δ_{X, Y}`.

The categorical S-matrix is `|G|` times the complex conjugate of `S`, so its determinant is
nonzero, which is the definition of modularity used here (`isModularCategory_iff`). The statement
for `Z(Vec_G^{ω⁻¹})` follows from the equivalence of Theorem 2.4, under which the two S-matrices
agree (Corollary 2.5).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.BraidedCategory TensorProduct
open scoped Matrix
open Papers.arxiv_1808_05060.TwistedDouble

namespace Papers.arxiv_1808_05060

/-! ### Completeness of irreducible projective characters -/

section ProjectiveCharacterCompleteness

attribute [local instance] TauCeti.trivialMulDistribMulAction

variable {H : Type} [Group H]

/-- A function `f : H → ℂ` is a *`β`-class function* if it transforms under conjugation as the
character of a `β`-projective representation does, Equation (2.5):
`f(h g h⁻¹) = β(h⁻¹, h) / (β(h, g) β(h g, h⁻¹)) f(g)`. -/
def IsTwistedClassFunction (β : H → H → ℂˣ) (f : H → ℂ) : Prop :=
  ∀ g h : H,
    f (h * g * h⁻¹) = ((β h⁻¹ h : ℂ) / ((β h g : ℂ) * (β (h * g) h⁻¹ : ℂ))) * f g

/-- Equation (2.5) in the form of a trace identity: `β(g, h) f(g h) = β(h, g) f(h g)`. For a
character, both sides are `tr(ρ(g) ρ(h)) = tr(ρ(h) ρ(g))`. -/
private lemma IsTwistedClassFunction.mul_apply_comm {β : H → H → ℂˣ} [hβ : TauCeti.IsFactorSet β]
    {f : H → ℂ} (hf : IsTwistedClassFunction β f) (g h : H) :
    (β g h : ℂ) * f (g * h) = (β h g : ℂ) * f (h * g) := by
  -- Conjugate `h g` by `g`, and simplify the scalar with two instances of the cocycle identity.
  have hconj := hf (h * g) g
  have h₁ := hβ.cocycle g (h * g) g⁻¹
  have h₂ := hβ.cocycle h g g⁻¹
  have h₃ := hβ.cocycle g g⁻¹ g
  simp only [mul_inv_cancel_right, mul_inv_cancel, inv_mul_cancel, hβ.one_left, hβ.one_right,
    mul_one, one_mul] at h₁ h₂ h₃
  have key : β g (h * g) * β (g * (h * g)) g⁻¹ * β h g = β g h * β g⁻¹ g := by
    rw [mul_comm (β g (h * g)), h₁, ← h₃, ← h₂, mul_comm (β (h * g) g⁻¹) (β g h), mul_assoc]
  have key' := congrArg Units.val key
  simp only [Units.val_mul] at key'
  rw [show g * h = g * (h * g) * g⁻¹ by group, hconj]
  field_simp
  linear_combination (-f (h * g)) * key'

variable {m : ℕ} {α : TauCeti.FactorSet H (rootsOfUnity m ℂ)}

/-- The function `(z, g) ↦ z c(g) φ(g)` on a central extension `μ_m × H` of `H`. If `φ` is the
character of a `β`-projective representation `ρ`, this is the character of the linear
representation `(z, g) ↦ z c(g) ρ(g)` of Theorem 3.1. -/
private def extensionLift (α : TauCeti.FactorSet H (rootsOfUnity m ℂ)) (c : H → ℂˣ)
    (φ : H → ℂ) : α.Extension → ℂ :=
  fun x ↦ ((x.left : ℂˣ) : ℂ) * (c x.right : ℂ) * φ x.right

/-- If `f` is a `β`-class function and the cocycle of the extension is
`α(g, h) = c(g) c(h) c(g h)⁻¹ β(g, h)`, then `(z, g) ↦ z c(g) f(g)` is a class function: its value
at a product `x y` is `x.left y.left c(g) c(h) β(g, h) f(g h)`, which is symmetric in `x` and `y`
by `IsTwistedClassFunction.mul_apply_comm`. -/
private lemma extensionLift_mem_classFunction {β : H → H → ℂˣ} [TauCeti.IsFactorSet β]
    {c : H → ℂˣ} (hα : ∀ g h : H, ((α (g, h) : ℂˣ) : ℂˣ) = c g * c h * (c (g * h))⁻¹ * β g h)
    {f : H → ℂ} (hf : IsTwistedClassFunction β f) :
    extensionLift α c f ∈ TauCeti.ClassFunction ℂ α.Extension := by
  have hmul (x y : α.Extension) : extensionLift α c f (x * y) =
      ((x.left : ℂˣ) : ℂ) * ((y.left : ℂˣ) : ℂ) * ((c x.right : ℂ) * (c y.right : ℂ)) *
        ((β x.right y.right : ℂ) * f (x.right * y.right)) := by
    have h := congrArg Units.val (hα x.right y.right)
    simp only [Units.val_mul, Units.val_inv_eq_inv_val] at h
    simp only [extensionLift, TauCeti.FactorSet.Extension.mul_left,
      TauCeti.FactorSet.Extension.mul_right, TauCeti.trivialMulDistribMulAction_smul,
      Subgroup.coe_mul, Units.val_mul, h]
    field_simp
  rw [TauCeti.ClassFunction.mem_iff]
  intro x y
  calc extensionLift α c f (y * x * y⁻¹)
      = extensionLift α c f (y * (x * y⁻¹)) := by rw [mul_assoc]
    _ = extensionLift α c f (x * y⁻¹ * y) := by
        rw [hmul, hmul, hf.mul_apply_comm]
        ring
    _ = extensionLift α c f x := by rw [inv_mul_cancel_right]

variable [Fintype (rootsOfUnity m ℂ)]

/-- The linear map `P` from functions on the extension `μ_m × H` to functions on `H`,
`(P φ)(g) = |μ_m|⁻¹ c(g)⁻¹ ∑_z z⁻¹ φ(z, g)`. It extracts the part of `φ` on which the central
subgroup `μ_m` acts by its tautological character, and is a left inverse of `extensionLift`. -/
private def extensionDescent (α : TauCeti.FactorSet H (rootsOfUnity m ℂ)) (c : H → ℂˣ) :
    (α.Extension → ℂ) →ₗ[ℂ] (H → ℂ) where
  toFun φ g := ((Fintype.card (rootsOfUnity m ℂ) : ℂ)⁻¹ * (c g : ℂ)⁻¹) *
    ∑ z : rootsOfUnity m ℂ, ((z : ℂˣ) : ℂ)⁻¹ * φ ⟨z, g⟩
  map_add' φ₁ φ₂ := funext fun g ↦ by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a φ := funext fun g ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by ring

private lemma extensionDescent_extensionLift (c : H → ℂˣ) (φ : H → ℂ) :
    extensionDescent α c (extensionLift α c φ) = φ := by
  ext g
  have hterm (z : rootsOfUnity m ℂ) :
      ((z : ℂˣ) : ℂ)⁻¹ * (((z : ℂˣ) : ℂ) * (c g : ℂ) * φ g) = (c g : ℂ) * φ g := by
    field_simp
  have hcard : (Fintype.card (rootsOfUnity m ℂ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [extensionDescent, extensionLift, LinearMap.coe_mk, AddHom.coe_mk, hterm,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- Schur's lemma for a central element: in an irreducible finite-dimensional complex
representation, a central element `x` acts by a scalar. An eigenspace of `ψ(x)` is a nonzero
subrepresentation, hence everything. -/
private lemma exists_eq_smul_id_of_central {E V : Type*} [Group E] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {ψ : Representation ℂ E V} (hirr : ψ.IsIrreducible) {x : E}
    (hx : ∀ y : E, x * y = y * x) : ∃ a : ℂ, ψ x = a • LinearMap.id := by
  have : Nontrivial V := hirr.nontrivial
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (ψ x)
  let sub : Subrepresentation ψ :=
    ⟨Module.End.eigenspace (ψ x) a, fun y v hv ↦ by
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      have hcomm : ψ x (ψ y v) = ψ y (ψ x v) := by
        rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, hx]
      rw [hcomm, hv, map_smul]⟩
  have htop : sub = ⊤ := (hirr.eq_bot_or_eq_top sub).resolve_left fun h ↦
    ha (congrArg Subrepresentation.toSubmodule h)
  refine ⟨a, LinearMap.ext fun v ↦ ?_⟩
  have hv : v ∈ sub.toSubmodule := by rw [htop]; trivial
  exact Module.End.mem_eigenspace_iff.mp hv

/-- If the central subgroup `μ_m` of the extension does not act on an irreducible representation
`ψ` by its tautological character, then `∑_z z⁻¹ ψ(z, 1) = 0`. By Schur's lemma `ψ(z₀, 1)` is a
scalar `a ≠ z₀`, and the substitution `z ↦ z₀ z` multiplies the sum by `z₀⁻¹ a ≠ 1`. -/
private lemma sum_inv_smul_central_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {ψ : Representation ℂ α.Extension V} (hirr : ψ.IsIrreducible)
    {z₀ : rootsOfUnity m ℂ} (hz₀ : ψ ⟨z₀, 1⟩ ≠ ((z₀ : ℂˣ) : ℂ) • LinearMap.id) :
    ∑ z : rootsOfUnity m ℂ, ((z : ℂˣ) : ℂ)⁻¹ • ψ ⟨z, 1⟩ = 0 := by
  have hmk (z w : rootsOfUnity m ℂ) : (⟨z, 1⟩ : α.Extension) * ⟨w, 1⟩ = ⟨z * w, 1⟩ := by
    ext <;> simp [TauCeti.trivialMulDistribMulAction_smul]
  have hcentral (y : α.Extension) : (⟨z₀, 1⟩ : α.Extension) * y = y * ⟨z₀, 1⟩ := by
    ext <;> simp [TauCeti.trivialMulDistribMulAction_smul, mul_comm]
  obtain ⟨a, ha⟩ := exists_eq_smul_id_of_central hirr hcentral
  have hne : ((z₀ : ℂˣ) : ℂ)⁻¹ * a ≠ 1 := fun h ↦ hz₀ <| by
    rw [ha, ← mul_one ((z₀ : ℂˣ) : ℂ), ← h, mul_inv_cancel_left₀ (Units.ne_zero _)]
  have hshift : (((z₀ : ℂˣ) : ℂ)⁻¹ * a) • ∑ z : rootsOfUnity m ℂ, ((z : ℂˣ) : ℂ)⁻¹ • ψ ⟨z, 1⟩ =
      ∑ z : rootsOfUnity m ℂ, ((z : ℂˣ) : ℂ)⁻¹ • ψ ⟨z, 1⟩ := by
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft z₀) _ _ fun z ↦ ?_
    have hid : (LinearMap.id : V →ₗ[ℂ] V) * ψ ⟨z, 1⟩ = ψ ⟨z, 1⟩ := one_mul _
    rw [Equiv.coe_mulLeft, ← hmk, map_mul, ha, smul_mul_assoc, hid, smul_smul, smul_smul,
      Subgroup.coe_mul, Units.val_mul, mul_inv]
    congr 1
    ring
  have hzero : (((z₀ : ℂˣ) : ℂ)⁻¹ * a - 1) •
      ∑ z : rootsOfUnity m ℂ, ((z : ℂˣ) : ℂ)⁻¹ • ψ ⟨z, 1⟩ = 0 := by
    rw [sub_smul, one_smul, hshift, sub_self]
  exact (smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)

/-- The map `P` kills the character of an irreducible representation of the extension on which
`μ_m` does not act by its tautological character. -/
private lemma extensionDescent_character_eq_zero (c : H → ℂˣ) {V : Type*} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] {ψ : Representation ℂ α.Extension V}
    (hirr : ψ.IsIrreducible) {z₀ : rootsOfUnity m ℂ}
    (hz₀ : ψ ⟨z₀, 1⟩ ≠ ((z₀ : ℂˣ) : ℂ) • LinearMap.id) :
    extensionDescent α c ψ.character = 0 := by
  ext g
  have hsplit (z : rootsOfUnity m ℂ) : (⟨z, g⟩ : α.Extension) = ⟨z, 1⟩ * ⟨1, g⟩ := by
    ext <;> simp [TauCeti.trivialMulDistribMulAction_smul, TauCeti.FactorSet.map_one_fst]
  have hsum : ∑ z : rootsOfUnity m ℂ, ((z : ℂˣ) : ℂ)⁻¹ * ψ.character ⟨z, g⟩ =
      LinearMap.trace ℂ V ((∑ z : rootsOfUnity m ℂ, ((z : ℂˣ) : ℂ)⁻¹ • ψ ⟨z, 1⟩) * ψ ⟨1, g⟩) := by
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [smul_mul_assoc, map_smul, smul_eq_mul, ← map_mul, ← hsplit]
    rfl
  simp only [extensionDescent, LinearMap.coe_mk, AddHom.coe_mk, hsum,
    sum_inv_smul_central_eq_zero hirr hz₀, zero_mul, map_zero, mul_zero, Pi.zero_apply]

omit [Fintype (rootsOfUnity m ℂ)] in
/-- **Completeness of irreducible projective characters.** Let `β` be a normalized 2-cocycle on a
finite group `H`. Every function `f : H → ℂ` satisfying Equation (2.5) is a linear combination of
characters of irreducible `β`-projective representations.

Let `H_β = μ × H` be the finite central extension of Theorem 3.1 and `c` the rescaling cochain.
The function `(z, g) ↦ z c(g) f(g)` is a class function on `H_β`, hence a combination of
irreducible characters of `H_β`. Apply `(P φ)(g) = |μ|⁻¹ c(g)⁻¹ ∑_z z⁻¹ φ(z, g)`: it sends this
class function back to `f`, the character of the lift of an irreducible `β`-projective
representation `ρ` to `χ_ρ`, and every other irreducible character to `0`. -/
theorem projective_classFunction_mem_span_irreducible [Finite H]
    {β : H → H → ℂˣ} [hβ : TauCeti.IsFactorSet β]
    {f : H → ℂ} (hf : IsTwistedClassFunction β f) :
    f ∈ Submodule.span ℂ
      {χ : H → ℂ | ∃ (n : ℕ) (ρ : H → (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)),
        IsBetaProjectiveRep β ρ ∧ TauCeti.IsIrreducibleProjectiveRep ρ ∧
        projectiveCharacter ρ = χ} := by
  classical
  have : NeZero (Nat.card H) := ⟨Nat.card_pos.ne'⟩
  let E := FiniteRescaledExtension β
  let α : TauCeti.FactorSet H (rootsOfUnity (Nat.card H) ℂ) :=
    (instIsFactorSetRescaledCocycle β).toRootsOfUnityFactorSet (rescaledCocycle_pow_card β)
  let c := rescalingCochain β
  let _ : Fintype (rootsOfUnity (Nat.card H) ℂ) := Fintype.ofFinite _
  let _ : Invertible (Nat.card E : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hα (g h : H) : ((α (g, h) : ℂˣ) : ℂˣ) = c g * c h * (c (g * h))⁻¹ * β g h :=
    (TauCeti.IsFactorSet.coe_toRootsOfUnityFactorSet_apply _ _ (g, h)).trans
      (rescaledCocycle_spec β g h)
  -- The lift of `f` is a combination of irreducible characters of `H_β`; apply `P`.
  have hmem := Submodule.apply_mem_span_image_of_mem_span (extensionDescent α c)
    (TauCeti.ClassFunction.le_span_irreducibleCharacters ℂ E
      (extensionLift_mem_classFunction hα hf))
  rw [extensionDescent_extensionLift] at hmem
  refine Submodule.span_le.mpr ?_ hmem
  rintro _ ⟨_, ⟨n, ψ, hirr, rfl⟩, rfl⟩
  by_cases hψ : ∀ z : rootsOfUnity (Nat.card H) ℂ, ψ ⟨z, 1⟩ = ((z : ℂˣ) : ℂ) • LinearMap.id
  · -- `ψ` is the lift of an irreducible `β`-projective representation `ρ`, and `P χ_ψ = χ_ρ`.
    obtain ⟨ρ, hρ, rfl⟩ := (liftToRescaledExtension_mem_range_iff ψ).mpr hψ
    have hchar : (liftToRescaledExtension ρ hρ).character =
        extensionLift α c (projectiveCharacter ρ) :=
      funext fun x ↦ liftToRescaledExtension_character ρ hρ x
    rw [hchar, extensionDescent_extensionLift]
    exact Submodule.subset_span
      ⟨n, ρ, hρ, (isIrreducible_iff_liftToRescaledExtension hρ).mpr hirr, rfl⟩
  · -- Otherwise `P χ_ψ = 0`.
    push Not at hψ
    obtain ⟨z₀, hz₀⟩ := hψ
    rw [SetLike.mem_coe, extensionDescent_character_eq_zero c hirr hz₀]
    exact Submodule.zero_mem _

end ProjectiveCharacterCompleteness

/-! ### Functions on commuting pairs -/

section CommutingPairs

variable {G : Type} [Group G]

/-- The set of commuting pairs `(g, h) ∈ G × G`, `g h = h g`. The basis elements `δ_g h̄` of
`D^ω G` with nonzero trace on a module are indexed by such pairs. -/
abbrev CommPairs (G : Type) [Group G] : Type :=
  { p : G × G // p.fst * p.snd = p.snd * p.fst }

/-- Simultaneous conjugation `(g, h) ↦ (x g x⁻¹, x h x⁻¹)` of a commuting pair. -/
private def conjPair (x : G) (p : CommPairs G) : CommPairs G :=
  ⟨(x * p.val.fst * x⁻¹, x * p.val.snd * x⁻¹), (Commute.conj_iff x).mpr p.property⟩

/-- The swap `(g, h) ↦ (h, g)` of a commuting pair. -/
private def swapPair (p : CommPairs G) : CommPairs G :=
  ⟨(p.val.snd, p.val.fst), p.property.symm⟩

/-- The commuting pair `(a, h)` for `h` in the centralizer `C(a)`. -/
private def slicePair (a : G) (h : Centralizer a) : CommPairs G :=
  ⟨(a, h.val), Subgroup.mem_centralizer_iff.mp h.property a (Set.mem_singleton a)⟩

/-- Conjugation by `x` maps the slice `{g} × C(g)` to the slice `{a} × C(a)`, `a = x g x⁻¹`. -/
private lemma conjPair_eq_slicePair {a x : G} (p : CommPairs G) (ha : a = x * p.val.fst * x⁻¹) :
    conjPair x p = slicePair a (conjToCentralizer ha p.property) :=
  Subtype.ext (Prod.ext ha.symm (conjToCentralizer_val _ _).symm)

/-- Conjugation by `x` as a bijection `C(g) ≃ C(a)`, `h ↦ x h x⁻¹`, where `a = x g x⁻¹`. -/
private def centralizerConjEquiv {a g : G} (x : G) (ha : a = x * g * x⁻¹) :
    Centralizer g ≃ Centralizer a where
  toFun := fun h ↦ conjToCentralizer ha
    (Subgroup.mem_centralizer_iff.mp h.property g (Set.mem_singleton g))
  invFun := fun h ↦
    have hg : g = x⁻¹ * a * (x⁻¹)⁻¹ := by rw [ha]; group
    conjToCentralizer hg (Subgroup.mem_centralizer_iff.mp h.property a (Set.mem_singleton a))
  left_inv := fun h ↦ Subtype.ext (by simp only [conjToCentralizer_val]; group)
  right_inv := fun h ↦ Subtype.ext (by simp only [conjToCentralizer_val]; group)

/-- Orbit-stabilizer theorem for conjugation: `|K_a| |C(a)| = |G|`. -/
private lemma card_conjClass_mul_card_centralizer (a : G) :
    Nat.card (ConjClassType a) * Nat.card (Centralizer a) = Nat.card G := by
  have hK : Nat.card (ConjClassType a) = Nat.card (MulAction.orbit (ConjAct G) a) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun g ↦ by
      rw [ConjAct.orbit_eq_carrier_conjClasses, ConjClasses.mem_carrier_iff_mk_eq])
  rw [hK, Subgroup.nat_card_centralizer_nat_card_stabilizer,
    Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (ConjAct G) a)]
  exact Subgroup.index_mul_card _

/-- The functions on commuting pairs supported on the pairs `(g, h)` with `g` in the conjugacy
class `K`. -/
private def supportedSpace (K : ConjClasses G) : Submodule ℂ (CommPairs G → ℂ) where
  carrier := { u | ∀ p : CommPairs G, ConjClasses.mk p.val.fst ≠ K → u p = 0 }
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := fun {u v} hu hv p hp ↦ by rw [Pi.add_apply, hu p hp, hv p hp, add_zero]
  smul_mem' := fun c {u} hu p hp ↦ by rw [Pi.smul_apply, hu p hp, smul_zero]

/-- The functions on commuting pairs satisfying Equation (2.10):
`f(g, h) = c(g, h; x) f(x g x⁻¹, x h x⁻¹)` for all `x ∈ G`, where
`c(g, h; x) = θ_{x g x⁻¹}(x, h) θ_{x g x⁻¹}(x h, x⁻¹) / θ_g(x⁻¹, x)` is `conjScalar ω g h x`. -/
def equivariantSpace (ω : NormalizedThreeCocycle G ℂ) : Submodule ℂ (CommPairs G → ℂ) where
  carrier := { f | ∀ (p : CommPairs G) (x : G),
    f p = (conjScalar ω p.val.fst p.val.snd x : ℂ) * f (conjPair x p) }
  zero_mem' := fun _ _ ↦ by simp
  add_mem' := fun {f₁ f₂} hf₁ hf₂ p x ↦ by
    rw [Pi.add_apply, Pi.add_apply, hf₁ p x, hf₂ p x, mul_add]
  smul_mem' := fun c {f} hf p x ↦ by
    rw [Pi.smul_apply, Pi.smul_apply, hf p x, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- A function satisfying Equation (2.10) is determined on the pairs `(g, h)` with `g` conjugate
to `a` by its values on the slice `{a} × C(a)`. -/
private lemma eq_of_slice_eq {ω : NormalizedThreeCocycle G ℂ} {u v : CommPairs G → ℂ}
    (hu : u ∈ equivariantSpace ω) (hv : v ∈ equivariantSpace ω) {a : G}
    (h : ∀ h : Centralizer a, u (slicePair a h) = v (slicePair a h))
    (p : CommPairs G) (hp : ConjClasses.mk p.val.fst = ConjClasses.mk a) : u p = v p := by
  obtain ⟨x, hx⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hp)
  rw [hu p x, hv p x, conjPair_eq_slicePair p hx.symm, h]

/-- The restriction to the slice `{a} × C(a)` of a function satisfying Equation (2.10) for `ω`
satisfies Equation (2.5) for the 2-cocycle `θ_a` on `C(a)`: for `x ∈ C(a)` the scalar
`c(a, h; x)` is `θ_a(x, h) θ_a(x h, x⁻¹) / θ_a(x⁻¹, x)`. -/
private lemma isTwistedClassFunction_slice {ω : NormalizedThreeCocycle G ℂ}
    {f : CommPairs G → ℂ} (hf : f ∈ equivariantSpace ω) (a : G) :
    IsTwistedClassFunction (thetaOnCentralizer ω a) (fun h ↦ f (slicePair a h)) := by
  intro h x
  have hx : x.val * a * x.val⁻¹ = a :=
    mul_inv_eq_of_eq_mul (Subgroup.mem_centralizer_iff.mp x.property a (Set.mem_singleton a)).symm
  have hpair : conjPair x.val (slicePair a h) = slicePair a (x * h * x⁻¹) :=
    Subtype.ext (Prod.ext hx rfl)
  have hfa := hf (slicePair a h) x.val
  rw [hpair] at hfa
  -- The scalar of Equation (2.10) at the pair `(a, h)` and `x ∈ C(a)`.
  change f (slicePair a h) = (conjScalar ω a h.val x.val : ℂ) * f (slicePair a (x * h * x⁻¹))
    at hfa
  rw [conjScalar_def, hx] at hfa
  simp only [thetaOnCentralizer_apply]
  rw [hfa]
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, Subgroup.coe_mul, InvMemClass.coe_inv]
  field_simp

/-- For a unitary cocycle, the integrand `u conj(v)` of the Hermitian form is invariant under
simultaneous conjugation when `u` and `v` satisfy Equation (2.10): the scalars `c(g, h; x)` have
modulus `1`. -/
private lemma mul_star_conjPair {ω : NormalizedThreeCocycle G ℂ}
    (hω : IsUnitaryThreeCocycle ω) {u v : CommPairs G → ℂ}
    (hu : u ∈ equivariantSpace ω) (hv : v ∈ equivariantSpace ω) (p : CommPairs G) (x : G) :
    u p * star (v p) = u (conjPair x p) * star (v (conjPair x p)) := by
  have hunit : (conjScalar ω p.val.fst p.val.snd x : ℂ) *
      star (conjScalar ω p.val.fst p.val.snd x : ℂ) = 1 := by
    rw [hω.star_conjScalar, Units.val_inv_eq_inv_val, mul_inv_cancel₀ (Units.ne_zero _)]
  rw [hu p x, hv p x, star_mul']
  linear_combination (u (conjPair x p) * star (v (conjPair x p))) * hunit

/-- The antilinear involution `(J u)(g, h) = conj(u(h, g))` on functions on commuting pairs. -/
private def swapConj (u : CommPairs G → ℂ) : CommPairs G → ℂ :=
  fun p ↦ star (u (swapPair p))

/-- `J` preserves the functions satisfying Equation (2.10), because
`conj(c(h, g; x)) = c(g, h; x)` for commuting `g` and `h` and a unitary cocycle. -/
private lemma swapConj_mem_equivariantSpace {ω : NormalizedThreeCocycle G ℂ}
    (hω : IsUnitaryThreeCocycle ω) {u : CommPairs G → ℂ} (hu : u ∈ equivariantSpace ω) :
    swapConj u ∈ equivariantSpace ω := fun p x ↦ by
  -- Unfold `J`; swapping commutes with simultaneous conjugation.
  change star (u (swapPair p)) =
    (conjScalar ω p.val.fst p.val.snd x : ℂ) * star (u (conjPair x (swapPair p)))
  rw [hu (swapPair p) x, star_mul', ← hω.star_conjScalar_swap p.property x]
  rfl

end CommutingPairs

/-! ### The characters `Φ_X` of the simple `D^ω G`-modules -/

section UnitarityAndModularity

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {ω : NormalizedThreeCocycle G ℂ}

/-- The finite set of simple classes of `Rep(D^ω G)`, as a `Fintype`
(`instFiniteSimpleClassesRepDouble`). -/
instance instFintypeSimpleClassesRepDouble :
    Fintype (TauCeti.SimpleClasses (RepDouble G ω)) :=
  Fintype.ofFinite _

/-- The Hermitian form `⟨u, v⟩ = |G|⁻¹ ∑_{gh = hg} u(g, h) conj(v(g, h))` on functions on
commuting pairs. -/
def commInner (u v : CommPairs G → ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ p : CommPairs G, u p * star (v p)

/-- The character `Φ_X(g, h) = tr_X(δ_g h̄)` of a simple class `X` of `Rep(D^ω G)`, as a function
on commuting pairs. -/
def simpleCharFn (X : TauCeti.SimpleClasses (RepDouble G ω)) : CommPairs G → ℂ :=
  fun p ↦ LinearMap.trace ℂ X.repr.carrier (X.repr.action (basis p.val.fst p.val.snd))

/-- The characters `Φ_X` satisfy Equation (2.10). -/
theorem simpleCharFn_mem_equivariantSpace (X : TauCeti.SimpleClasses (RepDouble G ω)) :
    simpleCharFn X ∈ equivariantSpace ω := fun p x ↦
  trace_action_basis_conj X.repr p.property x

/-- `⟨∑ᵢ cᵢ uᵢ, v⟩ = ∑ᵢ cᵢ ⟨uᵢ, v⟩`. -/
private lemma commInner_sum_smul_left {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (u : ι → CommPairs G → ℂ) (v : CommPairs G → ℂ) :
    commInner (∑ i, c i • u i) v = ∑ i, c i * commInner (u i) v := by
  simp only [commInner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring

/-- `conj⟨u, v⟩ = ⟨v, u⟩`. -/
private lemma star_commInner (u v : CommPairs G → ℂ) : star (commInner u v) = commInner v u := by
  simp only [commInner, star_mul', star_inv₀, star_natCast, star_sum, star_star]
  exact congrArg _ (Finset.sum_congr rfl fun p _ ↦ mul_comm _ _)

/-- Isomorphic `D^ω G`-modules have the same character. -/
theorem trace_action_eq_of_iso {V W : RepDouble G ω} (e : V ≅ W) (x : TwistedDouble G ω) :
    LinearMap.trace ℂ V.carrier (V.action x) = LinearMap.trace ℂ W.carrier (W.action x) := by
  let eLin : V.carrier ≃ₗ[ℂ] W.carrier :=
    LinearEquiv.ofLinearMap e.hom.hom e.inv.hom
      (congrArg RepDouble.Hom.hom e.inv_hom_id) (congrArg RepDouble.Hom.hom e.hom_inv_id)
  have hconj : eLin.conj (V.action x) = W.action x := LinearMap.ext fun v ↦
    (RepDouble.hom_comm_apply e.hom _ _).trans (congrArg (W.action x) (eLin.apply_symm_apply v))
  rw [← hconj, LinearMap.trace_conj']

/-- Every simple class of `Rep(D^ω G)` is induced from an irreducible `θ_a`-projective
representation of `C(a)`, where `a` is the chosen representative of a conjugacy class `K`
(Section 2.3.1). -/
private lemma exists_iso_induce (X : TauCeti.SimpleClasses (RepDouble G ω)) :
    ∃ (K : ConjClasses G) (d : IrrepData ω K.out),
      Nonempty (X.repr ≅ induceFromCentralizer ω K.out d.isProjRep) := by
  obtain ⟨⟨K, q⟩, rfl⟩ := (simpleClassesEquivIrreps ω).symm.surjective X
  induction q using Quotient.inductionOn with
  | h d =>
    have : Simple (induceFromCentralizer ω K.out d.isProjRep) :=
      (induce_simple_iff_isIrreducible ω K.out d.isProjRep).mpr d.isIrreducible
    rw [simpleClassesEquivIrreps_symm_mk]
    exact ⟨K, d, ⟨TauCeti.SimpleClasses.classOfReprIso _⟩⟩

section Induced

variable {a : G} {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  {ρ : Centralizer a → (U ≃ₗ[ℂ] U)} {hρ : IsBetaProjectiveRep (thetaOnCentralizer ω a) ρ}
  {X : TauCeti.SimpleClasses (RepDouble G ω)}

/-- If `X` is induced from the `θ_a`-projective representation `ρ` of `C(a)`, then
`Φ_X(a, h) = χ_ρ(h)`. -/
private lemma simpleCharFn_slicePair (e : X.repr ≅ induceFromCentralizer ω a hρ)
    (h : Centralizer a) : simpleCharFn X (slicePair a h) = projectiveCharacter ρ h :=
  (trace_action_eq_of_iso e (basis a h.val)).trans (trace_action_basis_induce_self ω a hρ h)

/-- If `X` is induced from a projective representation of `C(a)`, then `Φ_X(g, h) = 0` unless
`g` is conjugate to `a`. -/
private lemma simpleCharFn_mem_supportedSpace (e : X.repr ≅ induceFromCentralizer ω a hρ) :
    simpleCharFn X ∈ supportedSpace (ConjClasses.mk a) := fun p hp ↦
  (trace_action_eq_of_iso e (basis p.val.fst p.val.snd)).trans
    (trace_action_basis_induce_eq_zero_of_not_conj ω a hρ hp)

end Induced

/-! ### Orthonormality of the characters `Φ_X` -/

/-- For functions satisfying Equation (2.10) and supported on the conjugacy class of `a`, the
Hermitian form is the inner product of the restrictions to the slice `{a} × C(a)`:
`⟨u, v⟩ = |C(a)|⁻¹ ∑_{h ∈ C(a)} u(a, h) conj(v(a, h))`.

Only the pairs `(g, h)` with `g` conjugate to `a` contribute; for each of the `|K_a|` such `g`
the sum over `h ∈ C(g)` equals the sum over `C(a)`, by conjugation invariance of the integrand;
and `|K_a| / |G| = 1 / |C(a)|`. -/
private lemma commInner_eq_sum_slice (hω : IsUnitaryThreeCocycle ω) {u v : CommPairs G → ℂ}
    (hu : u ∈ equivariantSpace ω) (hv : v ∈ equivariantSpace ω) {a : G}
    (hu_supp : u ∈ supportedSpace (ConjClasses.mk a)) [Fintype (Centralizer a)] :
    commInner u v = (Fintype.card (Centralizer a) : ℂ)⁻¹ *
      ∑ h : Centralizer a, u (slicePair a h) * star (v (slicePair a h)) := by
  classical
  -- Fibre the commuting pairs over their first component.
  let eP : CommPairs G ≃ (g : G) × Centralizer g :=
    { toFun := fun p ↦ ⟨p.val.fst, memCentralizerOfComm p.property⟩
      invFun := fun q ↦ slicePair q.fst q.snd
      left_inv := fun _ ↦ Subtype.ext (Prod.ext rfl (memCentralizerOfComm_val _))
      right_inv := fun ⟨_, _⟩ ↦
        Sigma.ext rfl (heq_of_eq (Subtype.ext (memCentralizerOfComm_val _))) }
  have hfibre : ∑ p : CommPairs G, u p * star (v p) =
      ∑ g : G, ∑ h : Centralizer g, u (slicePair g h) * star (v (slicePair g h)) :=
    (Fintype.sum_equiv eP.symm _ _ fun _ ↦ rfl).symm.trans (Fintype.sum_sigma _)
  -- Each fibre over the conjugacy class of `a` contributes the sum over the slice at `a`.
  have hconst (g : G) (hg : ConjClasses.mk g = ConjClasses.mk a) :
      ∑ h : Centralizer g, u (slicePair g h) * star (v (slicePair g h)) =
        ∑ h : Centralizer a, u (slicePair a h) * star (v (slicePair a h)) := by
    obtain ⟨x, hx⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hg)
    refine Fintype.sum_equiv (centralizerConjEquiv x hx.symm) _ _ fun h ↦ ?_
    rw [mul_star_conjPair hω hu hv (slicePair g h) x, conjPair_eq_slicePair _ hx.symm]
    rfl
  have hfibres : ∑ g : G, ∑ h : Centralizer g, u (slicePair g h) * star (v (slicePair g h)) =
      (Nat.card (ConjClassType a) : ℂ) *
        ∑ h : Centralizer a, u (slicePair a h) * star (v (slicePair a h)) := by
    rw [← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.filter fun g : G ↦ ConjClasses.mk g = ConjClasses.mk a)) fun g _ hg ↦
        Finset.sum_eq_zero fun h _ ↦ by
          rw [hu_supp (slicePair g h) fun hmk ↦
            hg (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hmk⟩), zero_mul],
      Finset.sum_congr rfl fun g hg ↦ hconst g (Finset.mem_filter.mp hg).right,
      Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcard : (Nat.card (ConjClassType a) : ℂ) * (Fintype.card (Centralizer a) : ℂ) =
      (Fintype.card G : ℂ) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.cast_mul,
      card_conjClass_mul_card_centralizer]
  have hC_ne : (Fintype.card (Centralizer a) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hG_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [commInner, hfibre, hfibres, ← hcard]
  field_simp

/-- **Orthonormality of the characters of the simple `D^ω G`-modules**:
`⟨Φ_X, Φ_Y⟩ = δ_{X, Y}` for a unitary 3-cocycle `ω`.

Write `X` and `Y` as induced from irreducible projective representations `ρ` of `C(a)` and `ψ` of
`C(b)`. If `a` and `b` are not conjugate, the supports of `Φ_X` and `Φ_Y` are disjoint and
`X ≠ Y`. If `a = b`, then `⟨Φ_X, Φ_Y⟩ = |C(a)|⁻¹ ∑_{h ∈ C(a)} χ_ρ(h) conj(χ_ψ(h))`, which is `1`
if `ρ ≅ ψ`, that is if `X = Y`, and `0` otherwise. -/
theorem commInner_simpleCharFn [DecidableEq (TauCeti.SimpleClasses (RepDouble G ω))]
    (hω : IsUnitaryThreeCocycle ω)
    (X Y : TauCeti.SimpleClasses (RepDouble G ω)) :
    commInner (simpleCharFn X) (simpleCharFn Y) = if X = Y then 1 else 0 := by
  classical
  obtain ⟨K, d₁, ⟨eX⟩⟩ := exists_iso_induce X
  obtain ⟨L, d₂, ⟨eY⟩⟩ := exists_iso_induce Y
  have hX_supp := simpleCharFn_mem_supportedSpace eX
  have hY_supp := simpleCharFn_mem_supportedSpace eY
  by_cases hKL : K = L
  · subst hKL
    have hθ : IsUnitaryTwoCocycle (thetaOnCentralizer ω K.out) :=
      isUnitaryTwoCocycle_iff.mpr ⟨inferInstance, fun x y ↦ by
        rw [thetaOnCentralizer_apply]; exact hω.norm_theta K.out x.val y.val⟩
    have hiff : X = Y ↔ Nonempty (TauCeti.ProjectiveLinearEquiv d₁.rep d₂.rep) := by
      rw [TauCeti.SimpleClasses.eq_iff_nonempty_iso,
        ← induce_iso_iff_equiv ω K.out d₁.isProjRep d₂.isProjRep]
      exact ⟨fun ⟨e⟩ ↦ ⟨eX.symm ≪≫ e ≪≫ eY⟩, fun ⟨e⟩ ↦ ⟨eX ≪≫ e ≪≫ eY.symm⟩⟩
    rw [commInner_eq_sum_slice hω (simpleCharFn_mem_equivariantSpace X)
      (simpleCharFn_mem_equivariantSpace Y) hX_supp]
    simp_rw [simpleCharFn_slicePair eX, simpleCharFn_slicePair eY]
    rw [projectiveCharacter_first_orthogonality_unitary hθ d₁.isProjRep d₂.isProjRep
      d₁.isIrreducible d₂.isIrreducible]
    by_cases hXY : X = Y
    · rw [ite_eq_left hXY, ite_eq_left (hiff.mp hXY),
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    · rw [ite_eq_right hXY, ite_eq_right (mt hiff.mpr hXY), mul_zero]
  · have hmk : ConjClasses.mk K.out ≠ ConjClasses.mk L.out := fun h ↦
      hKL ((Quotient.out_eq K).symm.trans (h.trans (Quotient.out_eq L)))
    have hXY : X ≠ Y := by
      rintro rfl
      have : Nontrivial d₁.carrier :=
        (TauCeti.isIrreducibleProjectiveRep_iff.mp d₁.isIrreducible).left
      exact (not_iso_induce_of_ne_conjClass ω hmk d₁.isProjRep d₂.isProjRep).false
        (eX.symm ≪≫ eY)
    rw [ite_eq_right hXY, commInner, Finset.sum_eq_zero fun p _ ↦ ?_, mul_zero]
    by_cases hp : ConjClasses.mk p.val.fst = ConjClasses.mk K.out
    · rw [hY_supp p fun hpL ↦ hmk (hp.symm.trans hpL), star_zero, mul_zero]
    · rw [hX_supp p hp, zero_mul]

/-! ### Completeness of the characters `Φ_X` -/

/-- **Completeness of the characters of the simple `D^ω G`-modules**: every function on commuting
pairs satisfying Equation (2.10) is a linear combination of the characters `Φ_X`.

It suffices to treat the part of `f` supported on a conjugacy class `K`, with representative `a`.
The restriction of `f` to the slice `{a} × C(a)` satisfies Equation (2.5) for `θ_a`, so it is a
combination of irreducible `θ_a`-projective characters `χ_ρ` of `C(a)`
(`projective_classFunction_mem_span_irreducible`). Each `χ_ρ` is the restriction of the character
of the module induced from `ρ`, which is supported on `K`. The corresponding combination `F` of
characters `Φ_X` agrees with `f` on the slice, hence on all of `K` by Equation (2.10). -/
theorem equivariantSpace_le_span_simpleCharFn :
    equivariantSpace ω ≤ Submodule.span ℂ (Set.range (simpleCharFn (G := G) (ω := ω))) := by
  classical
  intro f hf
  -- Decompose `f` according to the conjugacy class of the first component.
  have hf_sum : f = ∑ K : ConjClasses G,
      fun p : CommPairs G ↦ if ConjClasses.mk p.val.fst = K then f p else 0 := by
    ext p
    rw [Finset.sum_apply, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  rw [hf_sum]
  refine Submodule.sum_mem _ fun K _ ↦ ?_
  have hK : ConjClasses.mk K.out = K := Quotient.out_eq K
  -- The characters supported on `K`, their span `N`, and the restriction map to the slice.
  let gens : Set (CommPairs G → ℂ) :=
    { u | u ∈ supportedSpace K ∧ ∃ X : TauCeti.SimpleClasses (RepDouble G ω), simpleCharFn X = u }
  let R : (CommPairs G → ℂ) →ₗ[ℂ] (Centralizer K.out → ℂ) :=
    LinearMap.funLeft ℂ ℂ (slicePair K.out)
  have hgens_span : Submodule.span ℂ gens ≤ Submodule.span ℂ (Set.range simpleCharFn) :=
    Submodule.span_mono fun _ hu ↦ hu.right
  have hgens_equiv : Submodule.span ℂ gens ≤ equivariantSpace ω :=
    Submodule.span_le.mpr fun _ ⟨_, X, hX⟩ ↦ hX ▸ simpleCharFn_mem_equivariantSpace X
  have hgens_supp : Submodule.span ℂ gens ≤ supportedSpace K :=
    Submodule.span_le.mpr fun _ hu ↦ hu.left
  -- Every irreducible `θ_a`-projective character is the restriction of an element of `gens`.
  have hchar : {χ : Centralizer K.out → ℂ |
      ∃ (n : ℕ) (ρ : Centralizer K.out → (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)),
        IsBetaProjectiveRep (thetaOnCentralizer ω K.out) ρ ∧
        TauCeti.IsIrreducibleProjectiveRep ρ ∧ projectiveCharacter ρ = χ} ⊆ R '' gens := by
    rintro _ ⟨n, ρ, hρ, hirr, rfl⟩
    have : Simple (induceFromCentralizer ω K.out hρ) :=
      (induce_simple_iff_isIrreducible ω K.out hρ).mpr hirr
    have e := TauCeti.SimpleClasses.classOfReprIso (induceFromCentralizer ω K.out hρ)
    exact ⟨_, ⟨fun p hp ↦ simpleCharFn_mem_supportedSpace e p fun h ↦ hp (h.trans hK), _, rfl⟩,
      funext fun h ↦ simpleCharFn_slicePair e h⟩
  -- So the restriction of `f` is the restriction of some `F` in `N`.
  obtain ⟨F, hF, hFf⟩ : R f ∈ Submodule.map R (Submodule.span ℂ gens) := by
    rw [Submodule.map_span]
    exact Submodule.span_mono hchar
      (projective_classFunction_mem_span_irreducible (isTwistedClassFunction_slice hf K.out))
  -- `F` is the part of `f` supported on `K`.
  suffices hpart : (fun p : CommPairs G ↦ if ConjClasses.mk p.val.fst = K then f p else 0) = F from
    hpart ▸ hgens_span hF
  ext p
  by_cases hp : ConjClasses.mk p.val.fst = K
  · rw [ite_eq_left hp]
    exact (eq_of_slice_eq (hgens_equiv hF) hf (fun h ↦ congrFun hFf h) p (hp.trans hK.symm)).symm
  · rw [ite_eq_right hp, hgens_supp hF p hp]

/-- Expansion of a function satisfying Equation (2.10) in the orthonormal basis of characters:
`f = ∑_Z ⟨f, Φ_Z⟩ Φ_Z`. -/
private lemma eq_sum_commInner_smul_simpleCharFn (hω : IsUnitaryThreeCocycle ω)
    {f : CommPairs G → ℂ} (hf : f ∈ equivariantSpace ω) :
    f = ∑ Z : TauCeti.SimpleClasses (RepDouble G ω),
      commInner f (simpleCharFn Z) • simpleCharFn Z := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (equivariantSpace_le_span_simpleCharFn hf)
  have hcoeff (Z : TauCeti.SimpleClasses (RepDouble G ω)) : commInner f (simpleCharFn Z) = c Z := by
    rw [← hc, commInner_sum_smul_left]
    simp_rw [commInner_simpleCharFn hω, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ Z)]
  simp_rw [hcoeff]
  exact hc.symm

/-- Parseval's identity for functions satisfying Equation (2.10):
`∑_Z ⟨u, Φ_Z⟩ conj⟨v, Φ_Z⟩ = ⟨u, v⟩`. -/
private lemma parseval_equivariantSpace (hω : IsUnitaryThreeCocycle ω)
    {u : CommPairs G → ℂ} (hu : u ∈ equivariantSpace ω) (v : CommPairs G → ℂ) :
    ∑ Z : TauCeti.SimpleClasses (RepDouble G ω),
        commInner u (simpleCharFn Z) * star (commInner v (simpleCharFn Z)) =
      commInner u v := by
  conv_rhs => rw [eq_sum_commInner_smul_simpleCharFn hω hu, commInner_sum_smul_left]
  simp_rw [star_commInner]

/-! ### Unitarity of the S-matrix -/

/-- The swap `(g, h) ↦ (h, g)` as a permutation of the commuting pairs. -/
private def swapEquiv : CommPairs G ≃ CommPairs G where
  toFun := swapPair
  invFun := swapPair
  left_inv _ := rfl
  right_inv _ := rfl

/-- `⟨J u, J v⟩ = ⟨v, u⟩`. -/
private lemma commInner_swapConj (u v : CommPairs G → ℂ) :
    commInner (swapConj u) (swapConj v) = commInner v u := by
  refine congrArg _ (Fintype.sum_equiv swapEquiv _ _ fun p ↦ ?_)
  -- Unfold `J` and the swap.
  change star (u (swapPair p)) * star (star (v (swapPair p))) =
    v (swapPair p) * star (u (swapPair p))
  rw [star_star, mul_comm]

/-- A sum over commuting pairs as an iterated sum, the form used in the Hopf link formulas. -/
private lemma sum_commPairs (B : G → G → ℂ) :
    ∑ p : CommPairs G, B p.val.fst p.val.snd =
      ∑ g : G, ∑ h ∈ Finset.univ.filter (fun h : G ↦ g * h = h * g), B g h := by
  simp_rw [Finset.sum_filter]
  rw [← Fintype.sum_prod_type' (f := fun g h ↦ if g * h = h * g then B g h else 0),
    ← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter fun q : G × G ↦ q.fst * q.snd = q.snd * q.fst)
    (fun q ↦ by simp) fun q ↦ B q.fst q.snd).symm

/-- The S-matrix of Theorem 2.1 in terms of the Hermitian form: `S_{X, Y} = ⟨J Φ_X, Φ_Y⟩`, that
is, `S_{X, Y} = |G|⁻¹ ∑_{gh = hg} conj(Φ_X(g, h)) conj(Φ_Y(h, g))`. -/
private lemma commInner_swapConj_simpleCharFn (hω : IsUnitaryThreeCocycle ω)
    (X Y : TauCeti.SimpleClasses (RepDouble G ω)) :
    commInner (swapConj (simpleCharFn X)) (simpleCharFn Y) = sMatrixNorm ω X Y := by
  rw [sMatrixNorm_apply, hopfLink_dual_repDouble_eq_smul hω X.repr Y.repr,
    endScalar_smul_id, ← sum_commPairs fun g h ↦
      star (LinearMap.trace ℂ X.repr.carrier (X.repr.action (basis g h))) *
        star (LinearMap.trace ℂ Y.repr.carrier (Y.repr.action (basis h g))), commInner]
  congr 1
  exact Fintype.sum_equiv (swapEquiv (G := G)) _ _ fun _ ↦ rfl

/-- **Unitarity of the S-matrix.** For a unitary 3-cocycle `ω`, the normalized S-matrix `S` of
`Rep(D^ω G)` given by Theorem 2.1 satisfies `S Sᴴ = 1`.

With `S_{X, Y} = ⟨J Φ_X, Φ_Y⟩`, Parseval's identity for the orthonormal basis `Φ_Z` gives
`(S Sᴴ)_{X, Y} = ∑_Z ⟨J Φ_X, Φ_Z⟩ conj⟨J Φ_Y, Φ_Z⟩ = ⟨J Φ_X, J Φ_Y⟩ = ⟨Φ_Y, Φ_X⟩ = δ_{X, Y}`. -/
theorem sMatrixNorm_mul_conjTranspose [DecidableEq (TauCeti.SimpleClasses (RepDouble G ω))]
    (hω : IsUnitaryThreeCocycle ω) :
    sMatrixNorm ω * (sMatrixNorm ω)ᴴ = 1 := by
  ext X Y
  rw [Matrix.mul_apply, Matrix.one_apply]
  calc ∑ Z, sMatrixNorm ω X Z * (sMatrixNorm ω)ᴴ Z Y
      = ∑ Z, commInner (swapConj (simpleCharFn X)) (simpleCharFn Z) *
          star (commInner (swapConj (simpleCharFn Y)) (simpleCharFn Z)) := by
        simp_rw [Matrix.conjTranspose_apply, commInner_swapConj_simpleCharFn hω]
    _ = commInner (swapConj (simpleCharFn X)) (swapConj (simpleCharFn Y)) :=
        parseval_equivariantSpace hω
          (swapConj_mem_equivariantSpace hω (simpleCharFn_mem_equivariantSpace X)) _
    _ = commInner (simpleCharFn Y) (simpleCharFn X) := commInner_swapConj _ _
    _ = if Y = X then 1 else 0 := commInner_simpleCharFn hω Y X
    _ = if X = Y then 1 else 0 := by simp only [eq_comm]

/-- The other half of unitarity: `Sᴴ S = 1`. -/
theorem conjTranspose_mul_sMatrixNorm [DecidableEq (TauCeti.SimpleClasses (RepDouble G ω))]
    (hω : IsUnitaryThreeCocycle ω) :
    (sMatrixNorm ω)ᴴ * sMatrixNorm ω = 1 :=
  mul_eq_one_comm.mp (sMatrixNorm_mul_conjTranspose hω)

/-- The normalized S-matrix of `Rep(D^ω G)` is non-degenerate: `det S ≠ 0`. -/
theorem det_sMatrixNorm_ne_zero [DecidableEq (TauCeti.SimpleClasses (RepDouble G ω))]
    (hω : IsUnitaryThreeCocycle ω) :
    (sMatrixNorm ω).det ≠ 0 := by
  intro h0
  have h1 := congrArg Matrix.det (sMatrixNorm_mul_conjTranspose hω)
  rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
  exact zero_ne_one h1

/-! ### Modularity -/

/-- The categorical S-matrix `s_{X, Y}` of `Rep(D^ω G)`, whose entries are the scalars of the Hopf
links, satisfies `s sᴴ = |G|² • 1`: it is `|G|` times the complex conjugate of the normalized
S-matrix of Theorem 2.1. -/
theorem categoricalSMatrix_mul_conjTranspose [DecidableEq (TauCeti.SimpleClasses (RepDouble G ω))]
    (hω : IsUnitaryThreeCocycle ω) :
    categoricalSMatrix ℂ (RepDouble G ω) * (categoricalSMatrix ℂ (RepDouble G ω))ᴴ =
      ((Fintype.card G : ℂ) ^ 2) • (1 : Matrix _ _ ℂ) := by
  have hG_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hrel : categoricalSMatrix ℂ (RepDouble G ω) =
      (Fintype.card G : ℂ) • (sMatrixNorm ω).map (starRingEnd ℂ) := by
    ext X Y
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      sMatrixNorm_eq_inv_card_mul_star_categoricalSMatrix hω]
    -- On `ℂ`, `starRingEnd ℂ` is `star`.
    change _ = (Fintype.card G : ℂ) * star ((Fintype.card G : ℂ)⁻¹ *
      star (categoricalSMatrix ℂ (RepDouble G ω) X Y))
    rw [star_mul', star_inv₀, star_natCast, star_star, mul_inv_cancel_left₀ hG_ne]
  have hconj : ((sMatrixNorm ω).map (starRingEnd ℂ)) *
      ((sMatrixNorm ω).map (starRingEnd ℂ))ᴴ = 1 := by
    have h := congrArg (Matrix.map · (starRingEnd ℂ)) (sMatrixNorm_mul_conjTranspose hω)
    rw [Matrix.map_mul, Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _)] at h
    convert h using 2
    ext A B
    simp [Matrix.conjTranspose_apply]
  rw [hrel, Matrix.smul_mul, Matrix.conjTranspose_smul, Matrix.mul_smul, hconj, star_natCast,
    smul_smul, sq]

/-- The categorical S-matrix of `Rep(D^ω G)` is non-degenerate. -/
theorem det_categoricalSMatrix_ne_zero [DecidableEq (TauCeti.SimpleClasses (RepDouble G ω))]
    (hω : IsUnitaryThreeCocycle ω) :
    (categoricalSMatrix ℂ (RepDouble G ω)).det ≠ 0 := by
  intro h0
  have h1 := congrArg Matrix.det (categoricalSMatrix_mul_conjTranspose hω)
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at h1
  have hG_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact pow_ne_zero _ (pow_ne_zero 2 hG_ne) h1.symm

/-- **`Rep(D^ω G)` is modular.** For a finite group `G` and a unitary normalized 3-cocycle `ω`,
the ribbon fusion category of representations of the twisted quantum double `D^ω G` is a modular
tensor category: its S-matrix is non-degenerate. -/
theorem isModularCategory_repDouble (hω : IsUnitaryThreeCocycle ω) :
    IsModularCategory ℂ (RepDouble G ω) := by
  let _ := Classical.decEq (TauCeti.SimpleClasses (RepDouble G ω))
  exact (isModularCategory_iff ℂ (RepDouble G ω)).mpr (det_categoricalSMatrix_ne_zero hω)

/-- **`Z(Vec_G^{ω⁻¹})` is modular** (Sections 1 and 2.1). For a finite group `G` and a unitary
normalized 3-cocycle `ω`, the Drinfeld center of the pointed fusion category `Vec_G^{ω⁻¹}` is a
modular tensor category.

Under the braided equivalence `Rep(D^ω G) ≃ Z(Vec_G^{ω⁻¹})` of Theorem 2.4 the S-matrix of the
center is the S-matrix of `Rep(D^ω G)` with its rows and columns relabelled (Corollary 2.5), so
it has the same determinant. The `let` binders supply the simplicity of the unit object and the
finiteness of the set of simple classes of the center, which the statement of modularity needs. -/
theorem isModularCategory_drinfeldCenter (hω : IsUnitaryThreeCocycle ω) :
    let _ : Simple (𝟙_ (DrinfeldCenter G (invThreeCocycle ω))) :=
      simple_unit_drinfeldCenter (G := G) (ω := ω)
    let _ : Finite (TauCeti.SimpleClasses (DrinfeldCenter G (invThreeCocycle ω))) :=
      finite_simpleClasses_drinfeldCenter (G := G) (ω := ω)
    let _ : Fintype (TauCeti.SimpleClasses (DrinfeldCenter G (invThreeCocycle ω))) :=
      Fintype.ofFinite _
    IsModularCategory ℂ (DrinfeldCenter G (invThreeCocycle ω)) := by
  let _ : Simple (𝟙_ (DrinfeldCenter G (invThreeCocycle ω))) :=
    simple_unit_drinfeldCenter (G := G) (ω := ω)
  let _ : Finite (TauCeti.SimpleClasses (DrinfeldCenter G (invThreeCocycle ω))) :=
    finite_simpleClasses_drinfeldCenter (G := G) (ω := ω)
  let _ : Fintype (TauCeti.SimpleClasses (DrinfeldCenter G (invThreeCocycle ω))) :=
    Fintype.ofFinite _
  let _ := Classical.decEq (TauCeti.SimpleClasses (DrinfeldCenter G (invThreeCocycle ω)))
  let _ := Classical.decEq (TauCeti.SimpleClasses (RepDouble G ω))
  have hdet : (categoricalSMatrix ℂ (DrinfeldCenter G (invThreeCocycle ω))).det =
      (categoricalSMatrix ℂ (RepDouble G ω)).det := by
    rw [← categoricalSMatrix_drinfeldCenter_reindex (G := G) (ω := ω), Matrix.det_reindex_self]
  rw [isModularCategory_iff, hdet]
  exact det_categoricalSMatrix_ne_zero hω

end UnitarityAndModularity

end Papers.arxiv_1808_05060
