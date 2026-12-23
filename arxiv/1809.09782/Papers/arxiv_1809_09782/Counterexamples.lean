module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Morrison, David Penneys, Julia
   Plavnik, "Completion for braided enriched monoidal categories", arXiv:1809.09782v1,
   https://arxiv.org/abs/1809.09782v1. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1809_09782.TensoredVMonoidal

/-!
# Counterexamples for Source Discrepancies in `arXiv:1809.09782v1`

This module formalizes three concrete counterexamples under standard Lean axioms showing the
necessity of the three sharp hypotheses added in our formalization of Morrison–Penneys–Plavnik
(`arXiv:1809.09782v1`):

1. **Definition 2.2 (Right unitality independence)**: `rightUnitalityCounterexample` constructs a
   discrete 2-object monoidal category `Z2Mon` acting on a 1-object category `BoolAndCat`
   satisfying every other axiom of an oplax right module category — including bifunctoriality,
   naturality, associativity, left unitality, and invertibility of `ρ` — while violating the
   right unitality axiom `α_{m,u,1_V} ≫ ρ_{m ◁ u} = m ⊴ ρ_u`.
2. **Lemma 4.4 & Theorem 4.5 (Missing `V`-naturality of `η^V`)**: Using `V = InvSet` (sets with
   an involution, a symmetric monoidal closed category), `C = D = V̂`, `L = R = id_{V̂}`, and
   the ordinary adjunction `uadj : Id ⊣ Id` with unit and counit given by the involution `σ`,
   we prove that `L` is tensored (`invSet_id_isTensored`), yet:
   - `uadj.unit` is not `V`-natural (`invSet_unit_not_vNatural`);
   - the formula of Lemma 4.4 (`lem:MateOfTheta`) fails verbatim (`invSet_lemma44_fails`);
   - `uadj` does not lift to a `V`-adjunction (`invSet_uadj_not_vAdjunction`).
3. **Theorems 1.1 & 1.2 (one-sided closure is not enough)**: Using `V = BoolPoset` (the
   2-element Boolean poset as a symmetric monoidal closed category) and `C = Mono3` (the
   3-element poset `{c₀ < id < c₁}` of monotone maps `Bool → Bool` with reverse composition
   `f ⊗ g = g ∘ f`), we prove that `Mono3` is left-closed (`mono3_isClosedVMonoidal`) and
   tensored (`mono3_isTensored`, with explicit `L₁ ⊣_V R^{1_C}`), yet `Mono3` is not
   right-closed (`mono3_not_isRightClosedVMonoidal`) and `L₁` admits no lift to the Drinfeld
   center `Z(Mono3^V)` (`mono3_no_drinfeldCenter_lift`). In particular `Mono3` fails the
   hypothesis of the corrected Theorem 1.1 (`mono3_not_isCentralClosedVMonoidal`).
-/

namespace Papers.arxiv_1809_09782

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
open CategoryTheory.EnrichedCategory CategoryTheory.MonoidalClosed

public section

/-! ### Part 1: Independence of Right Unitality in Definition 2.2 -/

section Def22Counterexample

/-- Discrete 2-object strict symmetric monoidal category (`ℤ/2ℤ` under `xor`), used both as the
acting category in Counterexample 1 and as a non-degenerate rigid witness in `Main.lean`. -/
structure Z2Mon : Type where
  /-- Underlying bit (`false` is the monoidal unit). -/
  val : Bool
deriving DecidableEq

/-- `Z2Mon` as a discrete category (`Hom x y = PLift (x = y)`). -/
instance instCategoryZ2Mon : Category.{0} Z2Mon where
  Hom x y := PLift (x = y)
  id _ := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Strict monoidal structure on `Z2Mon` via `xor`. -/
instance instMonoidalCategoryZ2Mon : MonoidalCategory Z2Mon where
  tensorObj x y := ⟨xor x.val y.val⟩
  whiskerLeft _ _ _ f := ⟨by cases f with | up hf => subst hf; rfl⟩
  whiskerRight f _ := ⟨by cases f with | up hf => subst hf; rfl⟩
  tensorHom f g := ⟨by
    cases f with | up hf => cases g with | up hg => subst hf; subst hg; rfl⟩
  tensorUnit := ⟨false⟩
  associator x y z :=
    { hom := ⟨by cases x with | mk bx => cases y with | mk by_ => cases z with | mk bz =>
        cases bx <;> cases by_ <;> cases bz <;> rfl⟩
      inv := ⟨by cases x with | mk bx => cases y with | mk by_ => cases z with | mk bz =>
        cases bx <;> cases by_ <;> cases bz <;> rfl⟩ }
  leftUnitor x :=
    { hom := ⟨by cases x with | mk bx => cases bx <;> rfl⟩
      inv := ⟨by cases x with | mk bx => cases bx <;> rfl⟩ }
  rightUnitor x :=
    { hom := ⟨by cases x with | mk bx => cases bx <;> rfl⟩
      inv := ⟨by cases x with | mk bx => cases bx <;> rfl⟩ }
  tensorHom_def _ _ := rfl
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality _ _ _ := rfl
  leftUnitor_naturality _ := rfl
  rightUnitor_naturality _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

/-- Symmetric braiding on `Z2Mon`. -/
instance instSymmetricCategoryZ2Mon : SymmetricCategory Z2Mon where
  braiding x y :=
    { hom := ⟨by cases x with | mk bx => cases y with | mk by_ =>
        cases bx <;> cases by_ <;> rfl⟩
      inv := ⟨by cases x with | mk bx => cases y with | mk by_ =>
        cases bx <;> cases by_ <;> rfl⟩ }
  braiding_naturality_left := by intros; rfl
  braiding_naturality_right := by intros; rfl
  hexagon_forward _ _ _ := rfl
  hexagon_reverse _ _ _ := rfl
  symmetry _ _ := rfl

/-- Monoidal closed structure on `Z2Mon` with `ihom x y = xor x y`. -/
instance instMonoidalClosedZ2Mon : MonoidalClosed Z2Mon where
  closed x :=
    { rightAdj :=
        { obj := fun y => ⟨xor x.val y.val⟩
          map := fun f => ⟨by cases f with | up hf => subst hf; rfl⟩ }
      adj := Adjunction.mkOfHomEquiv
        { homEquiv := fun y z =>
            { toFun := fun f => ⟨by
                cases x with | mk bx =>
                cases y with | mk by_ =>
                cases z with | mk bz =>
                cases f with | up hf =>
                have h := congrArg Z2Mon.val hf
                change xor bx by_ = bz at h -- unfold Boolean hom/composition
                cases bx <;> cases by_ <;> cases bz <;> first | rfl | cases h⟩
              invFun := fun g => ⟨by
                cases x with | mk bx =>
                cases y with | mk by_ =>
                cases z with | mk bz =>
                cases g with | up hg =>
                have h := congrArg Z2Mon.val hg
                change by_ = xor bx bz at h -- unfold Boolean hom/composition
                cases bx <;> cases by_ <;> cases bz <;> first | rfl | cases h⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl } } }

/-- Every object of `Z2Mon` is self-dual, making `Z2Mon` a rigid symmetric monoidal category. -/
instance instRigidCategoryZ2Mon : RigidCategory Z2Mon where
  leftDual x :=
    { leftDual := x
      exact :=
        { evaluation' := ⟨by cases x with | mk b => cases b <;> rfl⟩
          coevaluation' := ⟨by cases x with | mk b => cases b <;> rfl⟩
          evaluation_coevaluation' := rfl
          coevaluation_evaluation' := rfl } }
  rightDual x :=
    { rightDual := x
      exact :=
        { evaluation' := ⟨by cases x with | mk b => cases b <;> rfl⟩
          coevaluation' := ⟨by cases x with | mk b => cases b <;> rfl⟩
          evaluation_coevaluation' := rfl
          coevaluation_evaluation' := rfl } }

/-- One-object category whose endomorphism monoid is `(Bool, &&, true)`. -/
inductive BoolAndCat : Type
  | star

/-- Category structure on `BoolAndCat` with composition `&&` and identity `true`. -/
instance instCategoryBoolAndCat : Category.{0} BoolAndCat where
  Hom _ _ := Bool
  id _ := true
  comp f g := f && g
  id_comp f := Bool.true_and f
  comp_id f := Bool.and_true f
  assoc f g h := Bool.and_assoc f g h

/-- Data satisfying every axiom of an oplax right module category (`OplaxRightModule`) *except*
the right unitality triangle
`oplaxAssoc m u (𝟙_ V) ≫ oplaxUnit (actObj m u) = actWhiskerLeft m (ρ_ u).hom`. -/
structure OplaxRightModuleWithoutRightUnit (V : Type*) [Category V] [MonoidalCategory V]
    (M : Type*) [Category M] where
  /-- Right action on objects. -/
  actObj : M → V → M
  /-- Right whiskering on morphisms of `M`. -/
  actWhiskerRight {m₁ m₂ : M} (f : m₁ ⟶ m₂) (v : V) : actObj m₁ v ⟶ actObj m₂ v
  /-- Left whiskering on morphisms of `V`. -/
  actWhiskerLeft (m : M) {v₁ v₂ : V} (g : v₁ ⟶ v₂) : actObj m v₁ ⟶ actObj m v₂
  id_actWhiskerRight (m : M) (v : V) : actWhiskerRight (𝟙 m) v = 𝟙 (actObj m v)
  comp_actWhiskerRight {m₁ m₂ m₃ : M} (f : m₁ ⟶ m₂) (g : m₂ ⟶ m₃) (v : V) :
      actWhiskerRight (f ≫ g) v = actWhiskerRight f v ≫ actWhiskerRight g v
  actWhiskerLeft_id (m : M) (v : V) : actWhiskerLeft m (𝟙 v) = 𝟙 (actObj m v)
  actWhiskerLeft_comp (m : M) {v₁ v₂ v₃ : V} (f : v₁ ⟶ v₂) (g : v₂ ⟶ v₃) :
      actWhiskerLeft m (f ≫ g) = actWhiskerLeft m f ≫ actWhiskerLeft m g
  act_exchange {m₁ m₂ : M} {v₁ v₂ : V} (f : m₁ ⟶ m₂) (g : v₁ ⟶ v₂) :
      actWhiskerRight f v₁ ≫ actWhiskerLeft m₂ g = actWhiskerLeft m₁ g ≫ actWhiskerRight f v₂
  /-- Oplaxitor `α_{m,u,v}`. -/
  oplaxAssoc (m : M) (u v : V) : actObj m (u ⊗ v) ⟶ actObj (actObj m u) v
  /-- Unitor `ρ_m`. -/
  oplaxUnit (m : M) : actObj m (𝟙_ V) ⟶ m
  oplaxAssoc_natural_left {m₁ m₂ : M} (f : m₁ ⟶ m₂) (u v : V) :
      actWhiskerRight f (u ⊗ v) ≫ oplaxAssoc m₂ u v =
        oplaxAssoc m₁ u v ≫ actWhiskerRight (actWhiskerRight f u) v
  oplaxAssoc_natural_mid (m : M) {u₁ u₂ : V} (f : u₁ ⟶ u₂) (v : V) :
      actWhiskerLeft m (f ▷ v) ≫ oplaxAssoc m u₂ v =
        oplaxAssoc m u₁ v ≫ actWhiskerRight (actWhiskerLeft m f) v
  oplaxAssoc_natural_right (m : M) (u : V) {v₁ v₂ : V} (g : v₁ ⟶ v₂) :
      actWhiskerLeft m (u ◁ g) ≫ oplaxAssoc m u v₂ =
        oplaxAssoc m u v₁ ≫ actWhiskerLeft (actObj m u) g
  oplaxUnit_natural {m₁ m₂ : M} (f : m₁ ⟶ m₂) :
      actWhiskerRight f (𝟙_ V) ≫ oplaxUnit m₂ = oplaxUnit m₁ ≫ f
  oplax_associativity (m : M) (u v w : V) :
      actWhiskerLeft m (α_ u v w).hom ≫ oplaxAssoc m u (v ⊗ w) ≫
          oplaxAssoc (actObj m u) v w =
        oplaxAssoc m (u ⊗ v) w ≫ actWhiskerRight (oplaxAssoc m u v) w
  oplax_left_unitality (m : M) (v : V) :
      oplaxAssoc m (𝟙_ V) v ≫ actWhiskerRight (oplaxUnit m) v =
        actWhiskerLeft m (λ_ v).hom

/-- Concrete counterexample showing that right unitality is independent of all other axioms of
Definition 2.2, even when `ρ` is the identity isomorphism: `Z2Mon` acts trivially on `BoolAndCat`
with `α_{*, u, v} = !u.val` and `ρ_* = true = 𝟙 *`. -/
@[expose]
def rightUnitalityCounterexample : OplaxRightModuleWithoutRightUnit Z2Mon BoolAndCat where
  actObj _ _ := .star
  actWhiskerRight f _ := f
  actWhiskerLeft _ {_ _} _ := true
  id_actWhiskerRight _ _ := rfl
  comp_actWhiskerRight _ _ _ := rfl
  actWhiskerLeft_id _ _ := rfl
  actWhiskerLeft_comp := by intros; rfl
  act_exchange f _ := by
    change (f && true) = (true && f) -- unfold Boolean hom/composition
    simp
  oplaxAssoc _ u _ := !u.val
  oplaxUnit _ := true
  oplaxAssoc_natural_left f u _ := by
    change (f && !u.val) = (!u.val && f) -- unfold Boolean hom/composition
    exact Bool.and_comm f (!u.val)
  oplaxAssoc_natural_mid := by
    intro _ u₁ _ f _
    cases f with | up hf =>
    subst hf
    exact Bool.and_comm true (!u₁.val)
  oplaxAssoc_natural_right := by
    intro _ u _ _ g
    cases g with | up hg =>
    subst hg
    exact Bool.and_comm true (!u.val)
  oplaxUnit_natural f := by
    change (f && true) = (true && f) -- unfold Boolean hom/composition
    simp
  oplax_associativity _ u v _ := by
    cases u with | mk bu =>
    cases v with | mk bv =>
    change (true && (!bu && !bv)) = (!(xor bu bv) && !bu) -- unfold Boolean hom/composition
    cases bu <;> cases bv <;> rfl
  oplax_left_unitality _ _ := rfl

/-- `rightUnitalityCounterexample` is strongly unital (`oplaxUnit m` is an isomorphism for every
`m`), yet violates the right unitality axiom at `u = ⟨true⟩`. -/
theorem rightUnitality_independent :
    (∀ m : BoolAndCat, IsIso (rightUnitalityCounterexample.oplaxUnit m)) ∧
      ¬ (∀ (m : BoolAndCat) (u : Z2Mon),
          rightUnitalityCounterexample.oplaxAssoc m u (𝟙_ Z2Mon) ≫
            rightUnitalityCounterexample.oplaxUnit
              (rightUnitalityCounterexample.actObj m u) =
            rightUnitalityCounterexample.actWhiskerLeft m (ρ_ u).hom) := by
  refine ⟨fun m => by cases m; exact inferInstanceAs (IsIso (𝟙 BoolAndCat.star)), fun h => ?_⟩
  have h1 := h .star ⟨true⟩
  change (false && true) = true at h1 -- unfold Boolean hom/composition
  cases h1

/-- Right unitality is *derivable* from the remaining axioms of Definition 2.2 under the
introduction's notion of strong unitality (`ρ_m` invertible and `α_{m,w,1_V}` invertible for all
`m`, `w`). Hence the omission in Definition 2.2 only matters for oplax modules that are not strongly
unital in this sense, such as `rightUnitalityCounterexample`, where `α_{*,⟨true⟩,1_V}` is not
invertible. -/
theorem OplaxRightModuleWithoutRightUnit.right_unitality_of_isIso {V : Type*} [Category V]
    [MonoidalCategory V] {M : Type*} [Category M] (P : OplaxRightModuleWithoutRightUnit V M)
    [hρ : ∀ m, IsIso (P.oplaxUnit m)] [hα : ∀ m w, IsIso (P.oplaxAssoc m w (𝟙_ V))]
    (m : M) (u : V) :
    P.oplaxAssoc m u (𝟙_ V) ≫ P.oplaxUnit (P.actObj m u) = P.actWhiskerLeft m (ρ_ u).hom := by
  -- Whiskering by `1_V` is faithful because `ρ` is a natural isomorphism.
  have faithful {x y : M} (f g : x ⟶ y)
      (h : P.actWhiskerRight f (𝟙_ V) = P.actWhiskerRight g (𝟙_ V)) : f = g := by
    rw [← cancel_epi (P.oplaxUnit x), ← P.oplaxUnit_natural, ← P.oplaxUnit_natural, h]
  apply faithful
  rw [← cancel_epi (P.oplaxAssoc m (u ⊗ 𝟙_ V) (𝟙_ V)), P.comp_actWhiskerRight,
    ← P.oplaxAssoc_natural_mid, ← reassoc_of% (P.oplax_associativity m u (𝟙_ V) (𝟙_ V)),
    P.oplax_left_unitality, ← P.oplaxAssoc_natural_right, ← Category.assoc,
    ← P.actWhiskerLeft_comp, MonoidalCategory.triangle]

end Def22Counterexample

/-! ### Part 2: Counterexample to Lemma 4.4 and Unsharpened Theorem 4.5 (`V = InvSet`) -/

section Lemma44Counterexample

/-- Category of sets equipped with an involution (`ℤ/2ℤ`-sets). -/
structure InvSet : Type 1 where
  /-- Underlying type. -/
  carrier : Type 0
  /-- Involution `σ : carrier → carrier`. -/
  inv : carrier → carrier
  /-- `σ² = id`. -/
  inv_inv : ∀ x, inv (inv x) = x

/-- Equivariant maps between sets with involution. -/
structure InvSetHom (X Y : InvSet) : Type 0 where
  /-- Underlying function. -/
  toFun : X.carrier → Y.carrier
  /-- Equivariance `f (σ x) = σ (f x)`. -/
  map_inv : ∀ x, toFun (X.inv x) = Y.inv (toFun x)

@[ext]
lemma InvSetHom.ext {X Y : InvSet} {f g : InvSetHom X Y} (h : ∀ x, f.toFun x = g.toFun x) :
    f = g := by
  cases f; cases g; congr; funext x; exact h x

/-- Category instance on `InvSet`. -/
instance instCategoryInvSet : Category.{0} InvSet where
  Hom := InvSetHom
  id X := ⟨id, fun _ => rfl⟩
  comp f g := ⟨g.toFun ∘ f.toFun, fun x => by simp [f.map_inv, g.map_inv]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Cartesian monoidal structure on `InvSet` with diagonal involution. -/
instance instMonoidalCategoryInvSet : MonoidalCategory InvSet where
  tensorObj X Y :=
    { carrier := X.carrier × Y.carrier
      inv := fun p => (X.inv p.fst, Y.inv p.snd)
      inv_inv := fun p => Prod.ext (X.inv_inv p.fst) (Y.inv_inv p.snd) }
  whiskerLeft X _ _ g :=
    ⟨fun p => (p.fst, g.toFun p.snd), fun p => Prod.ext rfl (g.map_inv p.snd)⟩
  whiskerRight f Y :=
    ⟨fun p => (f.toFun p.fst, p.snd), fun p => Prod.ext (f.map_inv p.fst) rfl⟩
  tensorHom f g :=
    ⟨fun p => (f.toFun p.fst, g.toFun p.snd),
      fun p => Prod.ext (f.map_inv p.fst) (g.map_inv p.snd)⟩
  tensorUnit := ⟨PUnit, id, fun _ => rfl⟩
  associator X Y Z :=
    { hom := ⟨fun p => (p.fst.fst, (p.fst.snd, p.snd)), fun _ => rfl⟩
      inv := ⟨fun p => ((p.fst, p.snd.fst), p.snd.snd), fun _ => rfl⟩ }
  leftUnitor X :=
    { hom := ⟨fun p => p.snd, fun _ => rfl⟩
      inv := ⟨fun x => (PUnit.unit, x), fun _ => rfl⟩ }
  rightUnitor X :=
    { hom := ⟨fun p => p.fst, fun _ => rfl⟩
      inv := ⟨fun x => (x, PUnit.unit), fun _ => rfl⟩ }
  tensorHom_def _ _ := rfl
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality _ _ _ := rfl
  leftUnitor_naturality _ := rfl
  rightUnitor_naturality _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

/-- Symmetric monoidal structure on `InvSet`. -/
instance instSymmetricCategoryInvSet : SymmetricCategory InvSet where
  braiding X Y :=
    { hom := ⟨fun p => (p.snd, p.fst), fun _ => rfl⟩
      inv := ⟨fun p => (p.snd, p.fst), fun _ => rfl⟩ }
  braiding_naturality_left := by intros; rfl
  braiding_naturality_right := by intros; rfl
  hexagon_forward _ _ _ := rfl
  hexagon_reverse _ _ _ := rfl
  symmetry _ _ := rfl

/-- Internal hom on `InvSet`: all functions `X → Y` with conjugation involution
`(σ · f)(x) = σ_Y (f (σ_X x))`. -/
@[expose]
def invSetIhomObj (X Y : InvSet) : InvSet where
  carrier := X.carrier → Y.carrier
  inv f := fun x => Y.inv (f (X.inv x))
  inv_inv f := by
    funext x
    simp [X.inv_inv, Y.inv_inv]

/-- Monoidal closed structure on `InvSet`. -/
instance instMonoidalClosedInvSet : MonoidalClosed InvSet where
  closed X :=
    { rightAdj :=
        { obj := fun Y => invSetIhomObj X Y
          map := fun f =>
            ⟨fun g x => f.toFun (g x), fun g => by
              funext x; exact f.map_inv (g (X.inv x))⟩ }
      adj := Adjunction.mkOfHomEquiv
        { homEquiv := fun Y Z =>
            { toFun := fun f =>
                ⟨fun y x => f.toFun (x, y), fun y => by
                  funext x
                  have h := f.map_inv (X.inv x, y)
                  -- Unfold the product involution on `X ⊗ Y`.
                  change f.toFun (X.inv (X.inv x), Y.inv y) = Z.inv (f.toFun (X.inv x, y)) at h
                  rw [X.inv_inv] at h
                  exact h⟩
              invFun := fun g =>
                ⟨fun p => (g.toFun p.snd) p.fst, fun p => by
                  -- Unfold the product and internal-hom involutions.
                  change (g.toFun (Y.inv p.snd)) (X.inv p.fst) = Z.inv ((g.toFun p.snd) p.fst)
                  have h := congrFun (g.map_inv p.snd) (X.inv p.fst)
                  -- Unfold `invSetIhomObj.inv` on `g.map_inv`.
                  change (g.toFun (Y.inv p.snd)) (X.inv p.fst) =
                    Z.inv ((g.toFun p.snd) (X.inv (X.inv p.fst))) at h
                  rw [X.inv_inv] at h
                  exact h⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl } } }

/-- The canonical equivariant involution `σ_X : X ⟶ X` on any object of `InvSet`. -/
@[expose]
def invSetSigma (X : InvSet) : X ⟶ X where
  toFun := X.inv
  map_inv _ := rfl

/-- The trivial 1-element `InvSet`. -/
@[expose]
def invPUnit : InvSet := ⟨PUnit, id, fun _ => rfl⟩

/-- `Bool` equipped with the swap involution `(!·)`. -/
@[expose]
def invBoolSwap : InvSet := ⟨Bool, (!·), Bool.not_not⟩

attribute [local instance] MonoidalClosed.enrichedCategorySelf

private lemma invSet_uncurry'_homTo_comp {X Y Z : ForgetEnrichment InvSet InvSet}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    uncurry' (ForgetEnrichment.homTo InvSet (f ≫ g)) =
      uncurry' (ForgetEnrichment.homTo InvSet f) ≫
        uncurry' (ForgetEnrichment.homTo InvSet g) := by
  have h := (vhatForgetEquiv InvSet).functor.map_comp f g
  exact h

/-- Underlying morphism `σ_X : X ⟶ X` in `ForgetEnrichment InvSet InvSet`. -/
@[expose]
def invSetSigmaF (X : ForgetEnrichment InvSet InvSet) : X ⟶ X :=
  ForgetEnrichment.homOf InvSet
    (curry' (X := ForgetEnrichment.to InvSet X) (invSetSigma (ForgetEnrichment.to InvSet X)))

private lemma invSetSigmaF_comp_self (X : ForgetEnrichment InvSet InvSet) :
    invSetSigmaF X ≫ invSetSigmaF X = 𝟙 X := by
  apply forgetEnrichment_hom_ext (V := InvSet)
  apply uncurry'_injective (X := ForgetEnrichment.to InvSet X)
  rw [invSet_uncurry'_homTo_comp, ForgetEnrichment.homTo_id, uncurry'_eId]
  -- Unfold `InvSet` self-enriched hom and involution.
  change uncurry' (curry' (invSetSigma (ForgetEnrichment.to InvSet X))) ≫
    uncurry' (curry' (invSetSigma (ForgetEnrichment.to InvSet X))) = 𝟙 _
  rw [uncurry'_curry']
  apply InvSetHom.ext
  intro x
  exact (ForgetEnrichment.to InvSet X).inv_inv x

private lemma invSetSigmaF_natural {X Y : ForgetEnrichment InvSet InvSet} (f : X ⟶ Y) :
    f ≫ invSetSigmaF Y = invSetSigmaF X ≫ f := by
  apply forgetEnrichment_hom_ext (V := InvSet)
  apply uncurry'_injective (X := ForgetEnrichment.to InvSet X)
  rw [invSet_uncurry'_homTo_comp, invSet_uncurry'_homTo_comp]
  change uncurry' (ForgetEnrichment.homTo InvSet f) ≫ -- unfold `InvSet` self-enrichment
      uncurry' (curry' (invSetSigma (ForgetEnrichment.to InvSet Y))) =
    uncurry' (curry' (invSetSigma (ForgetEnrichment.to InvSet X))) ≫
      uncurry' (ForgetEnrichment.homTo InvSet f)
  rw [uncurry'_curry', uncurry'_curry']
  apply InvSetHom.ext
  intro x
  exact ((uncurry' (ForgetEnrichment.homTo InvSet f)).map_inv x).symm

/-- Non-trivial ordinary adjunction `(id_{InvSet})^V ⊣ (id_{InvSet})^V` whose unit and counit are
both given by the canonical involution `σ_X : X ⟶ X`. -/
def invSetSigmaAdj :
    (EnrichedFunctor.id InvSet InvSet).forget ⊣ (EnrichedFunctor.id InvSet InvSet).forget :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y =>
        { toFun := fun f => f ≫ invSetSigmaF Y
          invFun := fun g => g ≫ invSetSigmaF Y
          left_inv := fun f =>
            (Category.assoc f (invSetSigmaF Y) (invSetSigmaF Y)).trans
              ((congrArg (f ≫ ·) (invSetSigmaF_comp_self Y)).trans (Category.comp_id f))
          right_inv := fun g =>
            (Category.assoc g (invSetSigmaF Y) (invSetSigmaF Y)).trans
              ((congrArg (g ≫ ·) (invSetSigmaF_comp_self Y)).trans (Category.comp_id g)) }
      homEquiv_naturality_left_symm := fun {X' X Y} f g => by
        -- Unfold `InvSet` self-enriched hom and involution.
        change (f ≫ g) ≫ invSetSigmaF Y = f ≫ (g ≫ invSetSigmaF Y)
        exact Category.assoc _ _ _
      homEquiv_naturality_right := fun {X Y Y'} f g => by
        -- Unfold `InvSet` self-enriched hom and involution.
        change (f ≫ g) ≫ invSetSigmaF Y' = (f ≫ invSetSigmaF Y) ≫ g
        exact (Category.assoc f g (invSetSigmaF Y')).trans
          ((congrArg (f ≫ ·) (invSetSigmaF_natural g)).trans
            (Category.assoc f (invSetSigmaF Y) g).symm) }

private lemma invSetSigmaAdj_unit_app (X : ForgetEnrichment InvSet InvSet) :
    invSetSigmaAdj.unit.app X = invSetSigmaF X :=
  (Adjunction.mkOfHomEquiv_unit_app _ X).trans (Category.id_comp (invSetSigmaF X))

/-- The identity `V`-functor on `InvSet` is tensored (`IsTensoredVFunctor`). -/
theorem invSet_id_isTensored :
    IsTensoredVFunctor (vhatLeftFunctor InvSet) (vhatLeftAdj InvSet)
      (vhatLeftFunctor InvSet) (vhatLeftAdj InvSet)
      (EnrichedFunctor.id InvSet InvSet) := fun a v => by
  rw [enrichedLaxitor_id]
  exact IsIso.id _

/-- The unit `η^V = σ` of `invSetSigmaAdj` is **not** `V`-natural: at `a = invPUnit` and
`b = invBoolSwap`, post-composition with `σ_b` negates `const true` whereas pre-composition with
`σ_a = id` fixes it. -/
theorem invSet_unit_not_vNatural :
    ¬ ∃ η : VNatTrans (EnrichedFunctor.id InvSet InvSet)
        ((EnrichedFunctor.id InvSet InvSet).comp InvSet (EnrichedFunctor.id InvSet InvSet)),
      ∀ a : InvSet,
        η.app a = ForgetEnrichment.homTo InvSet
          (invSetSigmaAdj.unit.app (ForgetEnrichment.of InvSet a)) := by
  rintro ⟨η, hη⟩
  have hnat := η.naturality invPUnit invBoolSwap
  rw [hη invPUnit, hη invBoolSwap, invSetSigmaAdj_unit_app, invSetSigmaAdj_unit_app] at hnat
  have h1 : 𝟙 (EnrichedCategory.Hom (V := InvSet) invPUnit invBoolSwap) ≫
        ePostComp (V := InvSet) invPUnit (curry' (invSetSigma invBoolSwap)) =
      𝟙 (EnrichedCategory.Hom (V := InvSet) invPUnit invBoolSwap) ≫
        ePreComp (V := InvSet) (curry' (invSetSigma invPUnit)) invBoolSwap := by
    -- Unfold `InvSet` self-enriched hom and involution.
    change 𝟙 _ ≫ ePostComp (V := InvSet) invPUnit (curry' (invSetSigma invBoolSwap)) =
      (𝟙 _ ≫ 𝟙 _) ≫ ePreComp (V := InvSet) (curry' (invSetSigma invPUnit)) invBoolSwap at hnat
    exact hnat.trans (congrArg (· ≫ _) (Category.id_comp _))
  have hu := congrArg (uncurry (A := invPUnit)) h1
  rw [uncurry_comp_ePostComp_vhat, uncurry_comp_ePreComp_vhat, uncurry'_curry',
    uncurry'_curry'] at hu
  have heval := congrArg (fun k => k.toFun (PUnit.unit, fun (_ : PUnit.{1}) => true)) hu
  change false = true at heval -- unfold Boolean hom/composition
  cases heval

/-- **Disproof of unsharpened Lemma 4.4 (`lem:MateOfTheta`)**: With `L = R = id_{InvSet}` (which
is tensored) and `uadj = invSetSigmaAdj`, the identity
`θ_{a,d} = mate(η^V_{a ◁ D(L a, d)} ≫ R^V((μ^L)⁻¹) ≫ R^V(ε^D))`
fails at `a = invPUnit`, `d = invBoolSwap`. -/
theorem invSet_lemma44_fails :
    let H : InvSet := EnrichedCategory.Hom (V := InvSet) invPUnit invBoolSwap
    adjTheta invSetSigmaAdj invPUnit invBoolSwap ≠
      adjMate (vhatLeftAdj InvSet) (a := invPUnit) (b := ForgetEnrichment.of InvSet invBoolSwap)
        (invSetSigmaAdj.unit.app ((vhatLeftFunctor InvSet invPUnit).obj H) ≫
          (EnrichedFunctor.id InvSet InvSet).forget.map
            (@inv _ _ _ _
              (enrichedLaxitor (vhatLeftFunctor InvSet) (vhatLeftAdj InvSet)
                (vhatLeftFunctor InvSet) (vhatLeftAdj InvSet)
                (EnrichedFunctor.id InvSet InvSet) (ForgetEnrichment.of InvSet invPUnit) H)
              (invSet_id_isTensored (ForgetEnrichment.of InvSet invPUnit) H)) ≫
          (EnrichedFunctor.id InvSet InvSet).forget.map
            ((vhatLeftAdj InvSet invPUnit).counit.app
              (ForgetEnrichment.of InvSet invBoolSwap))) := by
  intro H heq
  have hμ : enrichedLaxitor (vhatLeftFunctor InvSet) (vhatLeftAdj InvSet)
        (vhatLeftFunctor InvSet) (vhatLeftAdj InvSet)
        (EnrichedFunctor.id InvSet InvSet) (ForgetEnrichment.of InvSet invPUnit) H = 𝟙 _ :=
    enrichedLaxitor_id (vhatLeftFunctor InvSet) (vhatLeftAdj InvSet) _ _
  have hinv : @inv _ _ _ _
        (enrichedLaxitor (vhatLeftFunctor InvSet) (vhatLeftAdj InvSet)
          (vhatLeftFunctor InvSet) (vhatLeftAdj InvSet)
          (EnrichedFunctor.id InvSet InvSet) (ForgetEnrichment.of InvSet invPUnit) H)
        (invSet_id_isTensored (ForgetEnrichment.of InvSet invPUnit) H) = 𝟙 _ := by
    refine @IsIso.inv_eq_of_hom_inv_id _ _ _ _ _
      (invSet_id_isTensored (ForgetEnrichment.of InvSet invPUnit) H) _ ?_
    rw [hμ]
    exact Category.id_comp _
  have hRHS : adjMate (vhatLeftAdj InvSet) (a := invPUnit)
        (b := ForgetEnrichment.of InvSet invBoolSwap)
        (invSetSigmaAdj.unit.app ((vhatLeftFunctor InvSet invPUnit).obj H) ≫
          (EnrichedFunctor.id InvSet InvSet).forget.map
            (@inv _ _ _ _
              (enrichedLaxitor (vhatLeftFunctor InvSet) (vhatLeftAdj InvSet)
                (vhatLeftFunctor InvSet) (vhatLeftAdj InvSet)
                (EnrichedFunctor.id InvSet InvSet) (ForgetEnrichment.of InvSet invPUnit) H)
              (invSet_id_isTensored (ForgetEnrichment.of InvSet invPUnit) H)) ≫
          (EnrichedFunctor.id InvSet InvSet).forget.map
            ((vhatLeftAdj InvSet invPUnit).counit.app
              (ForgetEnrichment.of InvSet invBoolSwap))) =
      curry (A := invPUnit)
        (invSetSigma (invPUnit ⊗ H) ≫ (ihom.ev invPUnit).app invBoolSwap) := by
    have h1 : (EnrichedFunctor.id InvSet InvSet).forget.map
          (@inv _ _ _ _
            (enrichedLaxitor (vhatLeftFunctor InvSet) (vhatLeftAdj InvSet)
              (vhatLeftFunctor InvSet) (vhatLeftAdj InvSet)
              (EnrichedFunctor.id InvSet InvSet) (ForgetEnrichment.of InvSet invPUnit) H)
            (invSet_id_isTensored (ForgetEnrichment.of InvSet invPUnit) H)) = 𝟙 _ := by
      rw [hinv]; exact (EnrichedFunctor.id InvSet InvSet).forget.map_id _
    have h2 : invSetSigmaAdj.unit.app ((vhatLeftFunctor InvSet invPUnit).obj H) ≫
          (EnrichedFunctor.id InvSet InvSet).forget.map
            (@inv _ _ _ _
              (enrichedLaxitor (vhatLeftFunctor InvSet) (vhatLeftAdj InvSet)
                (vhatLeftFunctor InvSet) (vhatLeftAdj InvSet)
                (EnrichedFunctor.id InvSet InvSet) (ForgetEnrichment.of InvSet invPUnit) H)
              (invSet_id_isTensored (ForgetEnrichment.of InvSet invPUnit) H)) ≫
          (EnrichedFunctor.id InvSet InvSet).forget.map
            ((vhatLeftAdj InvSet invPUnit).counit.app
              (ForgetEnrichment.of InvSet invBoolSwap)) =
        invSetSigmaAdj.unit.app ((vhatLeftFunctor InvSet invPUnit).obj H) ≫
          (vhatLeftAdj InvSet invPUnit).counit.app (ForgetEnrichment.of InvSet invBoolSwap) :=
      congrArg (invSetSigmaAdj.unit.app ((vhatLeftFunctor InvSet invPUnit).obj H) ≫ ·)
        ((congrArg (· ≫ _) h1).trans (Category.id_comp _))
    refine Eq.trans
      (congrArg (adjMate (vhatLeftAdj InvSet) (a := invPUnit)
        (b := ForgetEnrichment.of InvSet invBoolSwap)) h2) ?_
    -- Unfold `InvSet` self-enriched hom and involution.
    change curry (A := invPUnit) (uncurry' (ForgetEnrichment.homTo InvSet
      (invSetSigmaAdj.unit.app ((vhatLeftFunctor InvSet invPUnit).obj H) ≫
        (vhatLeftAdj InvSet invPUnit).counit.app (ForgetEnrichment.of InvSet invBoolSwap)))) = _
    refine congrArg (curry (A := invPUnit)) ?_
    refine Eq.trans (invSet_uncurry'_homTo_comp _ _) ?_
    have hc : uncurry' (ForgetEnrichment.homTo InvSet
        ((vhatLeftAdj InvSet invPUnit).counit.app (ForgetEnrichment.of InvSet invBoolSwap))) =
        (ihom.ev invPUnit).app invBoolSwap := by
      -- Unfold `InvSet` self-enriched hom and involution.
      change uncurry' (curry' ((ihom.ev invPUnit).app invBoolSwap)) = _
      exact uncurry'_curry' _
    have hu : uncurry' (ForgetEnrichment.homTo InvSet
        (invSetSigmaAdj.unit.app ((vhatLeftFunctor InvSet invPUnit).obj H))) =
        invSetSigma (invPUnit ⊗ H) := by
      rw [invSetSigmaAdj_unit_app]
      change uncurry' (curry' (invSetSigma (invPUnit ⊗ H))) = _ -- unfold `InvSet` self-enrichment
      exact uncurry'_curry' _
    exact congrArg₂ (· ≫ ·) hu hc
  have hLHS : adjTheta invSetSigmaAdj invPUnit invBoolSwap =
      ePreComp (V := InvSet) (curry' (invSetSigma invPUnit)) invBoolSwap := by
    have hu0 : ForgetEnrichment.homTo InvSet
        (invSetSigmaAdj.unit.app (ForgetEnrichment.of InvSet invPUnit)) =
        curry' (invSetSigma invPUnit) := by
      rw [invSetSigmaAdj_unit_app]; rfl
    have h0 : adjTheta invSetSigmaAdj invPUnit invBoolSwap =
        𝟙 H ≫ ePreComp (V := InvSet) (curry' (invSetSigma invPUnit)) invBoolSwap :=
      congrArg (𝟙 H ≫ ePreComp (V := InvSet) · invBoolSwap) hu0
    exact h0.trans (Category.id_comp _)
  rw [hLHS, hRHS] at heq
  have heq' : 𝟙 H ≫ ePreComp (V := InvSet) (curry' (invSetSigma invPUnit)) invBoolSwap =
      curry (A := invPUnit)
        (invSetSigma (invPUnit ⊗ H) ≫ (ihom.ev invPUnit).app invBoolSwap) :=
    (Category.id_comp _).trans heq
  have hu := congrArg (uncurry (A := invPUnit)) heq'
  rw [uncurry_comp_ePreComp_vhat, uncurry'_curry', uncurry_curry] at hu
  have heval := congrArg (fun k => k.toFun (PUnit.unit, fun (_ : PUnit.{1}) => true)) hu
  change true = false at heval -- unfold Boolean hom/composition
  cases heval

/-- **Disproof of unsharpened Theorem 4.5**: Even though `L = id_{InvSet}` is tensored, the
ordinary adjunction `invSetSigmaAdj` does **not** lift to a `V`-adjunction `VAdjunction L R`
having the same underlying unit `η^V`. -/
theorem invSet_uadj_not_vAdjunction :
    ¬ ∃ vadj : VAdjunction (EnrichedFunctor.id InvSet InvSet) (EnrichedFunctor.id InvSet InvSet),
      ∀ a : InvSet,
        ForgetEnrichment.homTo InvSet
            (vadj.toForgetAdjunction.unit.app (ForgetEnrichment.of InvSet a)) =
          ForgetEnrichment.homTo InvSet
            (invSetSigmaAdj.unit.app (ForgetEnrichment.of InvSet a)) := by
  rintro ⟨vadj, hv⟩
  apply invSet_unit_not_vNatural
  refine ⟨vadj.unitVNatTrans, fun a => ?_⟩
  rw [← hv a, VAdjunction.toForgetAdjunction_unit_app]
  rfl

end Lemma44Counterexample

/-! ### Part 3: Counterexample to One-Sided-Closed Theorems 1.1 & 1.2 (`Mono3` over `BoolPoset`) -/

section BiclosedCounterexample

/-- The 2-element Boolean poset `(Bool, ≤)` as a thin symmetric monoidal closed category. -/
structure BoolPoset : Type where
  /-- Underlying truth value (`true` is the monoidal unit). -/
  val : Bool
deriving DecidableEq

/-- Posetal category structure on `BoolPoset`: `Hom x y = PLift (x.val ≤ y.val)`. -/
instance instCategoryBoolPoset : Category.{0} BoolPoset where
  Hom x y := PLift (x.val ≤ y.val)
  id _ := ⟨le_rfl⟩
  comp f g := ⟨le_trans f.down g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

lemma boolPoset_hom_ext {x y : BoolPoset} (f g : x ⟶ y) : f = g := by
  cases f; cases g; rfl

/-- Monoidal structure on `BoolPoset` given by conjunction `&&` with unit `true`. -/
instance instMonoidalCategoryBoolPoset : MonoidalCategory BoolPoset where
  tensorObj x y := ⟨x.val && y.val⟩
  whiskerLeft x _ _ g := ⟨by
    cases x with | mk bx => cases bx <;> simp [g.down]⟩
  whiskerRight f y := ⟨by
    cases y with | mk by_ => cases by_ <;> simp [f.down]⟩
  tensorHom {x₁ y₁ x₂ y₂} f g := ⟨by
    cases x₁ with | mk bx₁ => cases y₁ with | mk by₁ =>
    cases x₂ with | mk bx₂ => cases y₂ with | mk by₂ =>
    have hf := f.down; have hg := g.down
    cases bx₁ <;> cases by₁ <;> cases bx₂ <;> cases by₂ <;> simp_all⟩
  tensorUnit := ⟨true⟩
  associator x y z :=
    { hom := ⟨by cases x with | mk bx => cases y with | mk by_ => cases z with | mk bz =>
        cases bx <;> cases by_ <;> cases bz <;> decide⟩
      inv := ⟨by cases x with | mk bx => cases y with | mk by_ => cases z with | mk bz =>
        cases bx <;> cases by_ <;> cases bz <;> decide⟩ }
  leftUnitor x :=
    { hom := ⟨by cases x with | mk bx => cases bx <;> decide⟩
      inv := ⟨by cases x with | mk bx => cases bx <;> decide⟩ }
  rightUnitor x :=
    { hom := ⟨by cases x with | mk bx => cases bx <;> decide⟩
      inv := ⟨by cases x with | mk bx => cases bx <;> decide⟩ }
  tensorHom_def _ _ := boolPoset_hom_ext _ _
  whiskerLeft_id _ _ := boolPoset_hom_ext _ _
  id_whiskerRight _ _ := boolPoset_hom_ext _ _
  associator_naturality _ _ _ := boolPoset_hom_ext _ _
  leftUnitor_naturality _ := boolPoset_hom_ext _ _
  rightUnitor_naturality _ := boolPoset_hom_ext _ _
  pentagon _ _ _ _ := boolPoset_hom_ext _ _
  triangle _ _ := boolPoset_hom_ext _ _

/-- Symmetric braiding on `BoolPoset`. -/
instance instSymmetricCategoryBoolPoset : SymmetricCategory BoolPoset where
  braiding x y :=
    { hom := ⟨by cases x with | mk bx => cases y with | mk by_ =>
        cases bx <;> cases by_ <;> decide⟩
      inv := ⟨by cases x with | mk bx => cases y with | mk by_ =>
        cases bx <;> cases by_ <;> decide⟩ }
  braiding_naturality_left := by intros; exact boolPoset_hom_ext _ _
  braiding_naturality_right := by intros; exact boolPoset_hom_ext _ _
  hexagon_forward _ _ _ := boolPoset_hom_ext _ _
  hexagon_reverse _ _ _ := boolPoset_hom_ext _ _
  symmetry _ _ := boolPoset_hom_ext _ _

/-- Monoidal closed structure on `BoolPoset` given by Boolean implication `(!x) || y`. -/
instance instMonoidalClosedBoolPoset : MonoidalClosed BoolPoset where
  closed x :=
    { rightAdj :=
        { obj := fun y => ⟨(!x.val) || y.val⟩
          map := fun {y₁ y₂} f => ⟨by
            cases x with | mk bx => cases y₁ with | mk by₁ => cases y₂ with | mk by₂ =>
            have hf := f.down
            cases bx <;> cases by₁ <;> cases by₂ <;> simp_all⟩ }
      adj := Adjunction.mkOfHomEquiv
        { homEquiv := fun y z =>
            { toFun := fun f => ⟨by
                cases x with | mk bx => cases y with | mk by_ => cases z with | mk bz =>
                have hf : (bx && by_) ≤ bz := f.down
                change by_ ≤ (!bx || bz) -- unfold Boolean hom/composition
                cases bx <;> cases by_ <;> cases bz <;> simp_all⟩
              invFun := fun g => ⟨by
                cases x with | mk bx => cases y with | mk by_ => cases z with | mk bz =>
                have hg : by_ ≤ (!bx || bz) := g.down
                change (bx && by_) ≤ bz -- unfold Boolean hom/composition
                cases bx <;> cases by_ <;> cases bz <;> simp_all⟩
              left_inv := fun _ => boolPoset_hom_ext _ _
              right_inv := fun _ => boolPoset_hom_ext _ _ } } }

/-- The 3-element poset `{c0 < id < c1}` of monotone endomaps `Bool → Bool`:
- `c0`: constant `false`,
- `id`: identity map,
- `c1`: constant `true`. -/
inductive Mono3 : Type
  | c0
  | id
  | c1
deriving DecidableEq

/-- Linear order on `Mono3` (`c0 < id < c1`). -/
@[expose]
def Mono3.leBool : Mono3 → Mono3 → Bool
  | .c0, _ => true
  | .id, .c0 => false
  | .id, _ => true
  | .c1, .c1 => true
  | .c1, _ => false

/-- Reverse composition `a ⊗ b := b ∘ a` on `Mono3`. -/
@[expose]
def Mono3.mul : Mono3 → Mono3 → Mono3
  | _, .c0 => .c0
  | a, .id => a
  | _, .c1 => .c1

/-- `Mono3` enriched over `BoolPoset` via `a ⟶[BoolPoset] b := ⟨a.leBool b⟩`. -/
instance instEnrichedCategoryMono3 : EnrichedCategory BoolPoset Mono3 where
  Hom a b := ⟨a.leBool b⟩
  id a := ⟨by cases a <;> decide⟩
  comp a b c := ⟨by cases a <;> cases b <;> cases c <;> decide⟩
  id_comp _ _ := boolPoset_hom_ext _ _
  comp_id _ _ := boolPoset_hom_ext _ _
  assoc _ _ _ _ := boolPoset_hom_ext _ _

/-- Strict `BoolPoset`-monoidal structure on `Mono3` with `a ⊗ b = b ∘ a` and unit `Mono3.id`. -/
instance instVMonoidalCategoryMono3 : VMonoidalCategory BoolPoset Mono3 where
  vTensorObj a b := a.mul b
  vTensorHom a₁ a₂ b₁ b₂ := ⟨by
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> decide⟩
  vTensorHom_id _ _ := boolPoset_hom_ext _ _
  vTensorHom_comp _ _ _ _ _ _ := boolPoset_hom_ext _ _
  vUnit := .id
  vAssociator a b c :=
    { hom := ForgetEnrichment.homOf BoolPoset ⟨by cases a <;> cases b <;> cases c <;> decide⟩
      inv := ForgetEnrichment.homOf BoolPoset ⟨by cases a <;> cases b <;> cases c <;> decide⟩
      hom_inv_id := by
        apply forgetEnrichment_hom_ext (V := BoolPoset); exact boolPoset_hom_ext _ _
      inv_hom_id := by
        apply forgetEnrichment_hom_ext (V := BoolPoset); exact boolPoset_hom_ext _ _ }
  vLeftUnitor a :=
    { hom := ForgetEnrichment.homOf BoolPoset ⟨by cases a <;> decide⟩
      inv := ForgetEnrichment.homOf BoolPoset ⟨by cases a <;> decide⟩
      hom_inv_id := by
        apply forgetEnrichment_hom_ext (V := BoolPoset); exact boolPoset_hom_ext _ _
      inv_hom_id := by
        apply forgetEnrichment_hom_ext (V := BoolPoset); exact boolPoset_hom_ext _ _ }
  vRightUnitor a :=
    { hom := ForgetEnrichment.homOf BoolPoset ⟨by cases a <;> decide⟩
      inv := ForgetEnrichment.homOf BoolPoset ⟨by cases a <;> decide⟩
      hom_inv_id := by
        apply forgetEnrichment_hom_ext (V := BoolPoset); exact boolPoset_hom_ext _ _
      inv_hom_id := by
        apply forgetEnrichment_hom_ext (V := BoolPoset); exact boolPoset_hom_ext _ _ }
  vAssociator_naturality _ _ _ _ _ _ := boolPoset_hom_ext _ _
  vLeftUnitor_naturality _ _ := boolPoset_hom_ext _ _
  vRightUnitor_naturality _ _ := boolPoset_hom_ext _ _
  vPentagon _ _ _ _ := by
    apply forgetEnrichment_hom_ext (V := BoolPoset); exact boolPoset_hom_ext _ _
  vTriangle _ _ := by
    apply forgetEnrichment_hom_ext (V := BoolPoset); exact boolPoset_hom_ext _ _

/-- Right `BoolPoset`-adjoint `[a, -]` to `a ⊗ -` (`b ↦ b ∘ a`) on `Mono3`. -/
@[expose]
def mono3LeftIhomObj : Mono3 → Mono3 → Mono3
  | .id, c => c
  | .c0, .c1 => .c1
  | .c0, _ => .id
  | .c1, .c1 => .c1
  | .c1, _ => .c0

/-- `Mono3` is **left-closed** (`IsClosedVMonoidal BoolPoset Mono3`): every `a ⊗ -` admits a right
`BoolPoset`-adjoint. -/
theorem mono3_isClosedVMonoidal : IsClosedVMonoidal BoolPoset Mono3 := fun a => by
  refine ⟨{
    obj := mono3LeftIhomObj a
    map := fun b c => ⟨by cases a <;> cases b <;> cases c <;> decide⟩
    map_id := fun _ => boolPoset_hom_ext _ _
    map_comp := fun _ _ _ => boolPoset_hom_ext _ _ }, ⟨{
    homIso := fun b c =>
      { hom := ⟨by cases a <;> cases b <;> cases c <;> decide⟩
        inv := ⟨by cases a <;> cases b <;> cases c <;> decide⟩
        hom_inv_id := boolPoset_hom_ext _ _
        inv_hom_id := boolPoset_hom_ext _ _ }
    naturality_left := fun _ _ _ => boolPoset_hom_ext _ _
    naturality_right := fun _ _ _ => boolPoset_hom_ext _ _ }⟩⟩

attribute [local instance] MonoidalClosed.enrichedCategorySelf

/-- Explicit left `BoolPoset`-adjoint `L₁ : BoolPoset → Mono3` to `R^{1_C}` (`false ↦ c0`,
`true ↦ id`). -/
@[expose]
def mono3UnitLeftVFun : EnrichedFunctor BoolPoset BoolPoset Mono3 where
  obj v := if v.val then .id else .c0
  map u v := ⟨by cases u with | mk bu => cases v with | mk bv => cases bu <;> cases bv <;> decide⟩
  map_id _ := boolPoset_hom_ext _ _
  map_comp _ _ _ := boolPoset_hom_ext _ _

/-- `V`-adjunction `L₁ ⊣_V R^{1_C}` for `Mono3`. -/
@[expose]
def mono3UnitLeftVAdj :
    VAdjunction mono3UnitLeftVFun
      (vRepFunctor BoolPoset Mono3 (VMonoidalCategory.vUnit BoolPoset)) where
  homIso v a :=
    { hom := ⟨by cases v with | mk bv => cases bv <;> cases a <;> decide⟩
      inv := ⟨by cases v with | mk bv => cases bv <;> cases a <;> decide⟩
      hom_inv_id := boolPoset_hom_ext _ _
      inv_hom_id := boolPoset_hom_ext _ _ }
  naturality_left _ _ _ := boolPoset_hom_ext _ _
  naturality_right _ _ _ := boolPoset_hom_ext _ _

/-- `Mono3` is **tensored** over `BoolPoset` (`a ◁ false = c0`, `a ◁ true = a`). -/
theorem mono3_isTensored : IsTensored BoolPoset Mono3 := fun a => by
  refine ⟨{
    obj := fun v => if v.val then a else .c0
    map := fun u v => ⟨by
      cases u with | mk bu => cases v with | mk bv =>
      cases bu <;> cases bv <;> cases a <;> decide⟩
    map_id := fun _ => boolPoset_hom_ext _ _
    map_comp := fun _ _ _ => boolPoset_hom_ext _ _ }, ⟨{
    homIso := fun v b =>
      { hom := ⟨by cases v with | mk bv => cases bv <;> cases a <;> cases b <;> decide⟩
        inv := ⟨by cases v with | mk bv => cases bv <;> cases a <;> cases b <;> decide⟩
        hom_inv_id := boolPoset_hom_ext _ _
        inv_hom_id := boolPoset_hom_ext _ _ }
    naturality_left := fun _ _ _ => boolPoset_hom_ext _ _
    naturality_right := fun _ _ _ => boolPoset_hom_ext _ _ }⟩⟩

/-- `Mono3` is **not** right-closed (`- ⊗ c1` has no right `BoolPoset`-adjoint because
`a ⊗ c1 = c1 ≰ c0` for all `a : Mono3`, including the bottom element `c0`). -/
theorem mono3_not_isRightClosedVMonoidal : ¬ IsRightClosedVMonoidal BoolPoset Mono3 := by
  intro h
  obtain ⟨R, ⟨vadj⟩⟩ := h .c1
  have h1 : EnrichedCategory.Hom (V := BoolPoset) Mono3.c1 Mono3.c0 ≅
      EnrichedCategory.Hom (V := BoolPoset) Mono3.c0 (R.obj .c0) :=
    vadj.homIso .c0 .c0
  have hinv := h1.inv.down
  -- Unfold Boolean-enriched hom/composition definition.
  change Mono3.leBool .c0 (R.obj .c0) ≤ Mono3.leBool .c1 .c0 at hinv
  have hle : Mono3.leBool .c0 (R.obj .c0) = true := by cases R.obj .c0 <;> rfl
  rw [hle] at hinv
  exact Bool.noConfusion (hinv rfl)

/-- Hence `Mono3` is not biclosed. -/
theorem mono3_not_isBiclosedVMonoidal : ¬ IsBiclosedVMonoidal BoolPoset Mono3 :=
  fun h => mono3_not_isRightClosedVMonoidal h.right

/-- In `Mono3^V`, `c1 ⊗ c0 = c0` and `c0 ⊗ c1 = c1` are **not** isomorphic: the unique morphism
`c1 ⊗ c0 → c0 ⊗ c1` has no inverse (`c1 ≰ c0`). -/
theorem mono3_halfBraiding_not_iso :
    ¬ Nonempty
      ((ForgetEnrichment.of BoolPoset Mono3.c1 ⊗ ForgetEnrichment.of BoolPoset Mono3.c0) ≅
        (ForgetEnrichment.of BoolPoset Mono3.c0 ⊗ ForgetEnrichment.of BoolPoset Mono3.c1)) := by
  rintro ⟨e⟩
  have hinv := (ForgetEnrichment.homTo BoolPoset e.inv).down
  exact Bool.noConfusion (hinv rfl)

/-- **Disproof of one-sided-closed Theorems 1.1 & 1.2**: Even though `Mono3` is a tensored,
left-closed `BoolPoset`-monoidal category with explicit `L₁ ⊣_V R^{1_C}`, **no** functor
`FZ : BoolPoset ⥤ DrinfeldCenter (ForgetEnrichment BoolPoset Mono3)` lifts `L₁` through the
forgetful functor `DrinfeldCenter.forget` up to natural isomorphism. -/
theorem mono3_no_drinfeldCenter_lift :
    ¬ ∃ FZ : BoolPoset ⥤ DrinfeldCenter (ForgetEnrichment BoolPoset Mono3),
      Nonempty ((FZ ⋙ DrinfeldCenter.forget (ForgetEnrichment BoolPoset Mono3)) ≅
        ((vhatForgetEquiv BoolPoset).inverse ⋙ mono3UnitLeftVFun.forget)) := by
  rintro ⟨FZ, ⟨e⟩⟩
  let X := FZ.obj ⟨false⟩
  have heX : X.obj ≅ ForgetEnrichment.of BoolPoset Mono3.c0 := e.app ⟨false⟩
  have hbr : (ForgetEnrichment.of BoolPoset Mono3.c1 ⊗ X.obj) ≅
      (X.obj ⊗ ForgetEnrichment.of BoolPoset Mono3.c1) :=
    X.halfBraiding (ForgetEnrichment.of BoolPoset Mono3.c1)
  have hiso : (ForgetEnrichment.of BoolPoset Mono3.c1 ⊗ ForgetEnrichment.of BoolPoset Mono3.c0) ≅
      (ForgetEnrichment.of BoolPoset Mono3.c0 ⊗ ForgetEnrichment.of BoolPoset Mono3.c1) :=
    (ForgetEnrichment.of BoolPoset Mono3.c1 ◁ᵢ heX.symm) ≪≫
      hbr ≪≫ (heX ▷ᵢ ForgetEnrichment.of BoolPoset Mono3.c1)
  exact mono3_halfBraiding_not_iso ⟨hiso⟩

/-- **The hypothesis of the corrected Theorem 1.1 cannot be weakened to closedness**: `Mono3` is
closed (`mono3_isClosedVMonoidal`) with `R_{1_C}` admitting a left `V`-adjoint, but it does not
satisfy `IsCentralClosedVMonoidal`, because its canonical half-braiding `e_{c₁, F(false)}` cannot
be invertible. -/
theorem mono3_not_isCentralClosedVMonoidal : ¬ IsCentralClosedVMonoidal BoolPoset Mono3 := by
  intro h
  let adj1 := underlyingAdjOfVRepVAdj mono3UnitLeftVAdj
  exact mono3_no_drinfeldCenter_lift ⟨centerLiftFunctor h adj1,
    ⟨centerLiftFunctorCompForget h adj1⟩⟩

end BiclosedCounterexample

end

end Papers.arxiv_1809_09782
