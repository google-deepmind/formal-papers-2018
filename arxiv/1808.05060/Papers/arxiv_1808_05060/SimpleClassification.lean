module

public import Papers.arxiv_1808_05060.SimpleObjects
import PaperLib.CategoryTheory.ModularTensorExtension.OrderTwoAlgebra

/-!
# The simple objects of `Rep(D^ω G)` and `Z(Vec_G^{ω⁻¹})` (Theorem 2.1, Section 2.3.1)

Theorem 2.1 of arXiv:1808.05060v3 begins: "The simple objects of `Z(Vec_G^{ω⁻¹})` correspond to
tuples `(K, a, ρ_a)` with `K` a conjugacy class of `G` with representative `a` and `ρ_a` an
irreducible `θ_a`-projective representation of `C(a)`." This file proves that statement, following
Section 2.3.1, first for `Rep(D^ω G)` and then for the Drinfeld center through the equivalence
of Theorem 2.4.

The representative of a conjugacy class `K` is `a = K.out`. The correspondence sends
`(K, a, ρ_a)` to the module induced from `ρ_a` (`induceFromCentralizer`). It is a bijection on
isomorphism classes by the results of `SimpleObjects.lean`: a simple module lives over one
conjugacy class `K`, where it is induced from its restriction to `C(a)`; induced modules are
simple exactly when `ρ_a` is irreducible; and they are isomorphic exactly when the conjugacy
classes agree and the projective representations are equivalent.

## Main declarations

* `instIsFiniteSemisimpleRepDouble`, `instSimpleUnitRepDouble`,
  `instFiniteSimpleClassesRepDouble`: `Rep(D^ω G)` is finite semisimple, with simple unit and
  finitely many simple objects up to isomorphism.
* `isFiniteSemisimple_drinfeldCenter`, `simple_unit_drinfeldCenter`,
  `finite_simpleClasses_drinfeldCenter`, `ribbonCategory_drinfeldCenter`: the same for
  `Z(Vec_G^{ω⁻¹})`, which is therefore a ribbon fusion category.
* `IrrepData ω a`, `IrrepClass ω a`: irreducible `θ_a`-projective representations of `C(a)`, and
  their equivalence classes.
* `simpleClassesEquivIrreps`, `drinfeldSimpleClassesEquivIrreps`: the bijections between simple
  objects up to isomorphism and pairs `(K, [ρ_a])`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Papers.arxiv_1808_05060.TwistedDouble

namespace Papers.arxiv_1808_05060

open scoped Papers.arxiv_1808_05060

section SimpleClassification

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {ω : NormalizedThreeCocycle G ℂ}

/-! ### `Rep(D^ω G)` is finite semisimple with simple unit -/

/-- A module over `D^ω(K, G)` is a direct sum of simple modules: it is induced from the
`θ_a`-projective representation `V_a` of `C(a)`, which is a direct sum of irreducibles by
Theorem A.5, and induction commutes with direct sums and sends irreducibles to simples. -/
private lemma exists_iso_biproduct_simple_of_classIdempotent (V : RepDouble G ω) (a : G)
    (hsupp : V.action (classIdempotent ω (ConjClasses.mk a)) = LinearMap.id) :
    ∃ (n : ℕ) (f : Fin n → RepDouble G ω) (_ : ∀ i, Simple (f i)), Nonempty (V ≅ ⨁ f) := by
  let hρ := resToCentralizer_isProjRep V a
  obtain ⟨n, W, hW, hirr, hint⟩ := exists_decomp_irreducible hρ
  exact ⟨n, fun i ↦ induceFromCentralizer ω a (hρ.subrep (hW i)),
    fun i ↦ (induce_simple_iff_isIrreducible ω a _).mpr (hirr i),
    ⟨blockIsoInduce V a hsupp ≪≫ induceBiproductIso ω a hρ W hW hint⟩⟩

/-- **`Rep(D^ω G)` is finite semisimple** (Section 2.3.1): every `D^ω G`-module `V` is a finite
direct sum of simple modules. Indeed `V = ⨁_K e_K V` over the conjugacy classes `K`, and each
`e_K V` is a module over `D^ω(K, G)`. -/
instance instIsFiniteSemisimpleRepDouble :
    TauCeti.IsFiniteSemisimpleCategory (RepDouble G ω) where
  exists_biproduct_simples V := by
    have : Finite (ConjClasses G) :=
      Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
    let : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
    have hblock : ∀ K : ConjClasses G,
        ∃ (n : ℕ) (f : Fin n → RepDouble G ω) (_ : ∀ i, Simple (f i)),
          Nonempty (blockObj V K ≅ ⨁ f) := fun K ↦
      exists_iso_biproduct_simple_of_classIdempotent (blockObj V K) K.out <| by
        have hK : ConjClasses.mk K.out = K := Quotient.out_eq K
        rw [hK]; exact blockObj_classIdempotent_eq_id V K
    choose n f hf he using hblock
    exact ⟨(K : ConjClasses G) × Fin (n K), inferInstance, fun p ↦ f p.fst p.snd,
      fun p ↦ hf p.fst p.snd, inferInstance,
      ⟨biproductBlockIso V ≪≫ biproduct.mapIso (fun K ↦ (he K).some) ≪≫
        biproductBiproductIso _ f⟩⟩

/-- The unit object of `Rep(D^ω G)`, the one-dimensional module on which `D^ω G` acts through
the counit `ε`, is simple. -/
instance instSimpleUnitRepDouble : Simple (𝟙_ (RepDouble G ω)) where
  mono_isIso_iff_nonzero {W} f hf := by
    have hinj : Function.Injective f.hom := (mono_iff_injective f).mp hf
    refine ⟨fun hiso hf0 ↦ ?_, fun hne ↦ (isIso_iff_bijective f).mpr ⟨hinj, ?_⟩⟩
    · -- An isomorphism onto `ℂ` is not zero.
      obtain ⟨w, hw⟩ := ((isIso_iff_bijective f).mp hiso).surjective (1 : ℂ)
      have h1 : f.hom w = (1 : ℂ) := hw
      rw [hf0] at h1
      exact zero_ne_one (α := ℂ) h1
    · -- A nonzero linear map to `ℂ` is surjective.
      obtain ⟨w, hw⟩ : ∃ w : W.carrier, f.hom w ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hne (RepDouble.hom_ext (LinearMap.ext hall))
      let z : ℂ := f.hom w
      have hz : z ≠ 0 := hw
      intro (c : ℂ)
      refine ⟨(c * z⁻¹) • w, ?_⟩
      rw [map_smul]
      exact (mul_assoc c z⁻¹ z).trans (by rw [inv_mul_cancel₀ hz, mul_one])

/-- The left regular representation of `D^ω G` on itself. -/
abbrev regularRep (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (ω : NormalizedThreeCocycle G ℂ) : RepDouble G ω where
  carrier := TwistedDouble G ω
  action := Algebra.lmul ℂ (TwistedDouble G ω)

/-- `Rep(D^ω G)` has finitely many simple objects up to isomorphism: each simple module `S` is a
quotient of the regular representation, via `x ↦ x · s` for any `s ≠ 0` in `S`. -/
instance instFiniteSimpleClassesRepDouble :
    Finite (TauCeti.SimpleClasses (RepDouble G ω)) := by
  refine TauCeti.finite_simpleClasses_of_forall_simple_exists_hom_ne_zero
    (fun _ : Unit ↦ regularRep G ω) fun S hS ↦ ?_
  have hnt : Nontrivial S.carrier := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    exact Simple.not_isZero S ((isZero_iff_subsingleton S).mpr hsub)
  obtain ⟨s₀, hs₀⟩ := exists_ne (0 : S.carrier)
  let φ : regularRep G ω ⟶ S :=
    { hom :=
        { toFun := fun x ↦ S.action x s₀
          map_add' := fun x y ↦ by simp
          map_smul' := fun c x ↦ by simp }
      comm := fun x ↦ LinearMap.ext fun y ↦ by
        -- Unfold the regular action: `x` acts on `y` by left multiplication.
        change S.action (x * y) s₀ = S.action x (S.action y s₀)
        rw [map_mul]; rfl }
  have hφne : φ ≠ 0 := fun h0 ↦ hs₀ (by
    have := congrArg (fun m : regularRep G ω ⟶ S ↦ m.hom (1 : TwistedDouble G ω)) h0
    simpa [φ] using this)
  obtain ⟨ψ, hψ⟩ :=
    (TauCeti.exists_nonzero_from_simple_iff_exists_nonzero_to_simple
      (S := S) (Y := regularRep G ω)).mpr ⟨φ, hφne⟩
  exact ⟨(), ψ, hψ⟩

/-! ### Transport to the Drinfeld center `Z(Vec_G^{ω⁻¹})` along Theorem 2.4 -/

/-- `Z(Vec_G^{ω⁻¹})` is finite semisimple, being equivalent to `Rep(D^ω G)` (Theorem 2.4). -/
theorem isFiniteSemisimple_drinfeldCenter :
    TauCeti.IsFiniteSemisimpleCategory (DrinfeldCenter G (invThreeCocycle ω)) :=
  TauCeti.IsFiniteSemisimpleCategory.of_equivalence (repDoubleEquivCenter (G := G) (ω := ω))

/-- The unit object of `Z(Vec_G^{ω⁻¹})` is simple. -/
theorem simple_unit_drinfeldCenter :
    Simple (𝟙_ (DrinfeldCenter G (invThreeCocycle ω))) := by
  have : Simple (repDoubleToCenter.obj (𝟙_ (RepDouble G ω))) :=
    CategoryTheory.simple_obj (repDoubleToCenter (G := G) (ω := ω)) (𝟙_ (RepDouble G ω))
  exact Simple.of_iso (repDoubleToCenterCoreMonoidal (G := G) (ω := ω)).εIso

/-- `Z(Vec_G^{ω⁻¹})` has finitely many simple objects up to isomorphism. -/
theorem finite_simpleClasses_drinfeldCenter :
    Finite (TauCeti.SimpleClasses (DrinfeldCenter G (invThreeCocycle ω))) :=
  letI := isFiniteSemisimple_drinfeldCenter (G := G) (ω := ω)
  Finite.of_equiv (TauCeti.SimpleClasses (RepDouble G ω))
    (TauCeti.SimpleClasses.equiv (repDoubleEquivCenter (G := G) (ω := ω)))

/-- `Z(Vec_G^{ω⁻¹})` is a ribbon category: the twist of its canonical pivotal structure is a
ribbon structure, because the category is braided, finite semisimple and has simple unit. This
is the ribbon structure that Theorem 2.4 matches with the one of `Rep(D^ω G)`. -/
theorem ribbonCategory_drinfeldCenter :
    @TauCeti.RibbonCategory (DrinfeldCenter G (invThreeCocycle ω)) _ _ _ _
      (TauCeti.balancedOfBraidedPivotal (DrinfeldCenter G (invThreeCocycle ω))) := by
  let _ : TauCeti.IsFiniteSemisimpleCategory (DrinfeldCenter G (invThreeCocycle ω)) :=
    isFiniteSemisimple_drinfeldCenter (G := G) (ω := ω)
  let _ : Simple (𝟙_ (DrinfeldCenter G (invThreeCocycle ω))) :=
    simple_unit_drinfeldCenter (G := G) (ω := ω)
  exact CategoryTheory.pivTwist_isRibbon ℂ

/-! ### The classification: simple objects correspond to triples `(K, a, ρ_a)` -/

/-- An irreducible `θ_a`-projective representation `ρ_a` of the centralizer `C(a)` on a
finite-dimensional complex vector space: the third entry of a triple `(K, a, ρ_a)` of
Theorem 2.1. -/
structure IrrepData (ω : NormalizedThreeCocycle G ℂ) (a : G) where
  /-- The underlying finite-dimensional complex vector space. -/
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [module : Module ℂ carrier]
  [finiteDimensional : FiniteDimensional ℂ carrier]
  /-- The operators `ρ_a(c)` for `c ∈ C(a)`. -/
  rep : Centralizer a → (carrier ≃ₗ[ℂ] carrier)
  /-- `ρ_a(c₁) ρ_a(c₂) = θ_a(c₁, c₂) ρ_a(c₁ c₂)`. -/
  isProjRep : IsBetaProjectiveRep (thetaOnCentralizer ω a) rep
  /-- `ρ_a` is irreducible. -/
  isIrreducible : TauCeti.IsIrreducibleProjectiveRep rep

attribute [instance] IrrepData.addCommGroup IrrepData.module IrrepData.finiteDimensional

/-- The module induced from an irreducible `θ_a`-projective representation of `C(a)` is
simple. -/
instance IrrepData.simple_induce {a : G} (d : IrrepData ω a) :
    Simple (induceFromCentralizer ω a d.isProjRep) :=
  (induce_simple_iff_isIrreducible ω a d.isProjRep).mpr d.isIrreducible

/-- Equivalence of irreducible `θ_a`-projective representations of `C(a)` (Definition A.1). -/
def irrepEquivSetoid (ω : NormalizedThreeCocycle G ℂ) (a : G) : Setoid (IrrepData ω a) where
  r x y := Nonempty (TauCeti.ProjectiveLinearEquiv x.rep y.rep)
  iseqv :=
    { refl := fun x ↦ ⟨TauCeti.ProjectiveLinearEquiv.refl x.rep⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- Equivalence classes `[ρ_a]` of irreducible `θ_a`-projective representations of `C(a)`. -/
abbrev IrrepClass (ω : NormalizedThreeCocycle G ℂ) (a : G) : Type 1 :=
  Quotient (irrepEquivSetoid ω a)

/-- The correspondence of Theorem 2.1: the pair `(K, [ρ_a])`, where `a = K.out` is the chosen
representative of the conjugacy class `K`, goes to the isomorphism class of the simple
`D^ω G`-module induced from `ρ_a`. -/
def irrepPairToSimpleClass (ω : NormalizedThreeCocycle G ℂ) :
    (K : ConjClasses G) × IrrepClass ω K.out → TauCeti.SimpleClasses (RepDouble G ω) :=
  fun ⟨K, q⟩ ↦ Quotient.liftOn q
    (fun d ↦ TauCeti.SimpleClasses.classOf (induceFromCentralizer ω K.out d.isProjRep))
    (fun d₁ d₂ h ↦ (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr
      ((induce_iso_iff_equiv ω K.out d₁.isProjRep d₂.isProjRep).mpr h))

private lemma irrepPairToSimpleClass_mk (ω : NormalizedThreeCocycle G ℂ) (K : ConjClasses G)
    (d : IrrepData ω K.out) :
    irrepPairToSimpleClass ω ⟨K, Quotient.mk _ d⟩ =
      TauCeti.SimpleClasses.classOf (induceFromCentralizer ω K.out d.isProjRep) := by
  rfl

/-- Every simple `D^ω G`-module `S` is induced from an irreducible `θ_a`-projective
representation of `C(a)` for a conjugacy class representative `a`: some `e_K` acts nontrivially
on `S`, so `S = e_K S` by simplicity, and then `S` is induced from `S_a`. -/
private lemma exists_irrepData_iso (S : RepDouble G ω) [Simple S] :
    ∃ (K : ConjClasses G) (d : IrrepData ω K.out),
      Nonempty (induceFromCentralizer ω K.out d.isProjRep ≅ S) := by
  have : Finite (ConjClasses G) :=
    Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
  let : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  -- Since `∑_K e_K = 1` and `S ≠ 0`, some `e_K` acts nontrivially.
  obtain ⟨K, hK⟩ : ∃ K : ConjClasses G, S.action (classIdempotent ω K) ≠ 0 := by
    by_contra hall
    push Not at hall
    have h1 : S.action (1 : TwistedDouble G ω) = 0 := by
      rw [← sum_classIdempotent (ω := ω), map_sum, Finset.sum_eq_zero fun K _ ↦ hall K]
    rw [map_one] at h1
    exact Simple.not_isZero S ((isZero_iff_subsingleton S).mpr
      ⟨fun x y ↦ (LinearMap.congr_fun h1 x).trans (LinearMap.congr_fun h1 y).symm⟩)
  -- The inclusion `e_K S ⊆ S` is a nonzero monomorphism into a simple object.
  let incl : blockObj S K ⟶ S :=
    ⟨(LinearMap.range (S.action (classIdempotent ω K))).subtype, fun _ ↦ rfl⟩
  have : Mono incl := (mono_iff_injective incl).mpr Subtype.val_injective
  have hincl : incl ≠ 0 := fun h0 ↦ hK <| LinearMap.ext fun v ↦
    congrArg (fun m : blockObj S K ⟶ S ↦
      m.hom ⟨S.action (classIdempotent ω K) v, ⟨v, rfl⟩⟩) h0
  have : IsIso incl := (Simple.mono_isIso_iff_nonzero incl).mpr hincl
  -- `e_K S` is induced from its restriction to `C(a)`, `a = K.out`, which is then irreducible.
  have hρ := resToCentralizer_isProjRep (blockObj S K) K.out
  have e : induceFromCentralizer ω K.out hρ ≅ S :=
    (blockIsoInduce (blockObj S K) K.out (by
      have hKa : ConjClasses.mk K.out = K := Quotient.out_eq K
      rw [hKa]; exact blockObj_classIdempotent_eq_id S K)).symm ≪≫ asIso incl
  have : Simple (induceFromCentralizer ω K.out hρ) := Simple.of_iso e
  exact ⟨K, ⟨_, _, hρ, (induce_simple_iff_isIrreducible ω K.out hρ).mp inferInstance⟩, ⟨e⟩⟩

/-- Modules induced from `(K₁, ρ₁)` and `(K₂, ρ₂)` are isomorphic only if `K₁ = K₂` and `ρ₁`,
`ρ₂` are equivalent. -/
private lemma irrepPairToSimpleClass_injective (ω : NormalizedThreeCocycle G ℂ) :
    Function.Injective (irrepPairToSimpleClass (G := G) ω) := by
  rintro ⟨K₁, q₁⟩ ⟨K₂, q₂⟩ heq
  induction q₁, q₂ using Quotient.inductionOn₂ with | _ d₁ d₂ => ?_
  rw [irrepPairToSimpleClass_mk, irrepPairToSimpleClass_mk,
    TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso] at heq
  obtain rfl : K₁ = K₂ := by
    by_contra hne
    have hne' : ConjClasses.mk K₁.out ≠ ConjClasses.mk K₂.out := by
      have h₁ : ConjClasses.mk K₁.out = K₁ := Quotient.out_eq K₁
      have h₂ : ConjClasses.mk K₂.out = K₂ := Quotient.out_eq K₂
      rwa [h₁, h₂]
    have : Nontrivial d₁.carrier := d₁.isIrreducible.nontrivial
    exact (not_iso_induce_of_ne_conjClass ω hne' d₁.isProjRep d₂.isProjRep).false heq.some
  exact Sigma.ext rfl (heq_of_eq (Quotient.sound
    ((induce_iso_iff_equiv ω K₁.out d₁.isProjRep d₂.isProjRep).mp heq)))

/-- The correspondence `(K, [ρ_a]) ↦ [Ind ρ_a]` is a bijection onto the isomorphism classes of
simple `D^ω G`-modules. -/
theorem irrepPairToSimpleClass_bijective (ω : NormalizedThreeCocycle G ℂ) :
    Function.Bijective (irrepPairToSimpleClass (G := G) ω) := by
  refine ⟨irrepPairToSimpleClass_injective ω, fun S ↦ ?_⟩
  have : Simple S.repr := S.property
  obtain ⟨K, d, ⟨e⟩⟩ := exists_irrepData_iso S.repr
  exact ⟨⟨K, Quotient.mk _ d⟩, (irrepPairToSimpleClass_mk ω K d).trans <|
    ((TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ S.repr).mpr ⟨e⟩).trans
      (TauCeti.SimpleClasses.classOf_repr S)⟩

/-- **Theorem 2.1, classification of the simple objects, for `Rep(D^ω G)`** (Section 2.3.1): the
simple `D^ω G`-modules correspond to triples `(K, a, ρ_a)` with `K` a conjugacy class of `G`
with representative `a` and `ρ_a` an irreducible `θ_a`-projective representation of `C(a)`.

Precisely, isomorphism classes of simple objects of `Rep(D^ω G)` are in bijection with pairs
`(K, [ρ_a])`, where `a = K.out` is the chosen representative of `K` and `[ρ_a]` is an equivalence
class of irreducible `θ_a`-projective representations of `C(a)`. The inverse bijection sends
`(K, [ρ_a])` to the module induced from `ρ_a`; see `simpleClassesEquivIrreps_symm_mk`. -/
def simpleClassesEquivIrreps (ω : NormalizedThreeCocycle G ℂ) :
    TauCeti.SimpleClasses (RepDouble G ω) ≃ (K : ConjClasses G) × IrrepClass ω K.out :=
  (Equiv.ofBijective (irrepPairToSimpleClass (G := G) ω)
    (irrepPairToSimpleClass_bijective ω)).symm

/-- The simple `D^ω G`-module corresponding to the triple `(K, a, ρ_a)` is the module induced
from `ρ_a`. -/
theorem simpleClassesEquivIrreps_symm_mk (ω : NormalizedThreeCocycle G ℂ)
    (K : ConjClasses G) (d : IrrepData ω K.out)
    [Simple (induceFromCentralizer ω K.out d.isProjRep)] :
    (simpleClassesEquivIrreps ω).symm ⟨K, Quotient.mk _ d⟩ =
      TauCeti.SimpleClasses.classOf (induceFromCentralizer ω K.out d.isProjRep) := by
  unfold simpleClassesEquivIrreps irrepPairToSimpleClass
  simp only [Equiv.symm_symm]
  rfl

/-- **Theorem 2.1, classification of the simple objects**: the simple objects of
`Z(Vec_G^{ω⁻¹})` correspond to triples `(K, a, ρ_a)` with `K` a conjugacy class of `G` with
representative `a` and `ρ_a` an irreducible `θ_a`-projective representation of `C(a)`.

Precisely, isomorphism classes of simple objects of `Z(Vec_G^{ω⁻¹})` are in bijection with pairs
`(K, [ρ_a])`, where `a = K.out` is the chosen representative of `K` and `[ρ_a]` is an equivalence
class of irreducible `θ_a`-projective representations of `C(a)`. The bijection is
`simpleClassesEquivIrreps` transported along the equivalence `Rep(D^ω G) ≌ Z(Vec_G^{ω⁻¹})` of
Theorem 2.4; the object corresponding to `(K, a, ρ_a)` is the image of the `D^ω G`-module induced
from `ρ_a`, see `drinfeldSimpleClassesEquivIrreps_symm_mk`. The `S` and `T` matrices of
Theorem 2.1 are indexed by these triples. -/
def drinfeldSimpleClassesEquivIrreps (ω : NormalizedThreeCocycle G ℂ) :
    TauCeti.SimpleClasses (DrinfeldCenter G (invThreeCocycle ω)) ≃
      (K : ConjClasses G) × IrrepClass ω K.out :=
  (TauCeti.SimpleClasses.equiv (repDoubleEquivCenter (G := G) (ω := ω))).symm.trans
    (simpleClassesEquivIrreps ω)

/-- The simple object of `Z(Vec_G^{ω⁻¹})` corresponding to a triple is the image, under the
equivalence of Theorem 2.4, of the corresponding simple `D^ω G`-module. -/
theorem drinfeldSimpleClassesEquivIrreps_symm_eq (ω : NormalizedThreeCocycle G ℂ)
    (p : (K : ConjClasses G) × IrrepClass ω K.out) :
    (drinfeldSimpleClassesEquivIrreps ω).symm p =
      (TauCeti.SimpleClasses.equiv (repDoubleEquivCenter (G := G) (ω := ω)))
        ((simpleClassesEquivIrreps ω).symm p) := by
  simp only [drinfeldSimpleClassesEquivIrreps, Equiv.symm_trans_apply, Equiv.symm_symm]

/-- The simple object of `Z(Vec_G^{ω⁻¹})` corresponding to the triple `(K, a, ρ_a)` is the
image under `repDoubleToCenter` of the `D^ω G`-module induced from `ρ_a`. -/
theorem drinfeldSimpleClassesEquivIrreps_symm_mk (ω : NormalizedThreeCocycle G ℂ)
    (K : ConjClasses G) (d : IrrepData ω K.out)
    [Simple (repDoubleToCenter.obj (induceFromCentralizer ω K.out d.isProjRep))] :
    (drinfeldSimpleClassesEquivIrreps ω).symm ⟨K, Quotient.mk _ d⟩ =
      TauCeti.SimpleClasses.classOf
        (repDoubleToCenter.obj (induceFromCentralizer ω K.out d.isProjRep)) := by
  simp only [drinfeldSimpleClassesEquivIrreps, Equiv.symm_trans_apply, Equiv.symm_symm,
    simpleClassesEquivIrreps_symm_mk]
  -- The class of `[V]` under the equivalence is represented by `F([V].repr) ≅ F(V)`.
  let V := induceFromCentralizer ω K.out d.isProjRep
  let X := TauCeti.SimpleClasses.classOf V
  let e₁ := TauCeti.SimpleClasses.equivApplyReprIso (repDoubleEquivCenter (G := G) (ω := ω)) X
  let e₂ := (repDoubleEquivCenterFunctorIso (G := G) (ω := ω)).app X.repr
  let e₃ := (repDoubleToCenter (G := G) (ω := ω)).mapIso (TauCeti.SimpleClasses.classOfReprIso V)
  exact (TauCeti.SimpleClasses.classOf_repr _).symm.trans
    ((TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr ⟨e₁ ≪≫ e₂ ≪≫ e₃⟩)

end SimpleClassification

end Papers.arxiv_1808_05060
