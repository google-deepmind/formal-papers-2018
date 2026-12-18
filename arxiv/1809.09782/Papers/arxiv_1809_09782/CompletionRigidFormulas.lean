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

public import Papers.arxiv_1809_09782.CompletionVMonoidalBase

import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Explicit formulas when `V` is rigid (Example 5.13)

When `V` is left rigid it is closed via `monoidalClosedOfLeftRigidCategory`, with
`V̂(u → v) = ᘁu ⊗ v`; Mathlib's `ε_ (ᘁv) v : v ⊗ ᘁv ⟶ 𝟙_ V` and `η_ (ᘁv) v : 𝟙_ V ⟶ ᘁv ⊗ v` play
the roles of the paper's `ev_v` and `coev_v`. This file proves the explicit descriptions of
Example 5.13, with no mates:

- `rigid_curry`, `rigid_uncurry`, `rigid_ev_app`: currying in terms of `coev` and `ev`.
- `vhat_eId_eq_coevaluation`, `vhat_eComp_eq_evaluation`: `j_v = coev_v` and
  `- ∘_{V̂} - = id_{u*} ev_v id_w`.
- `vRepFunctor_map_eq_coevaluation`: `C(a → -)_{b → c} = (coev id) ∘ (- ∘_C -)`.
- `completion_eId_eq_coevaluation`, `completion_eComp_eq_evaluation`: the identity elements and
  composition of `C̄`.
- `completionLeftVFunctor_map_eq_coevaluation`: the left `V`-adjoint `L^{a ◀ u}`, through
  `leftDualTensorIso : ᘁ(u ⊗ v) ≅ ᘁv ⊗ ᘁu` (characterized by
  `leftDualTensorIso_inv_evaluation`).
- `inclusionVFunctor_map_eq`: `I_{a → b} = id`, through the canonical iso between the rigid dual
  of `𝟙_ V` and `𝟙_ V`.
-/

namespace Papers.arxiv_1809_09782

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.EnrichedCategory
open CategoryTheory.MonoidalClosed

universe vV uV uC

public section

section RigidClosed

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [LeftRigidCategory V]

attribute [local instance] monoidalClosedOfLeftRigidCategory
attribute [local instance] MonoidalClosed.enrichedCategorySelf

lemma rigid_ihom_obj (u w : V) : (ihom u).obj w = (ᘁu) ⊗ w := rfl

lemma rigid_curry {A X Y : V} (f : A ⊗ Y ⟶ X) :
    curry f = (λ_ Y).inv ≫ (η_ (ᘁA) A ▷ Y) ≫ (α_ _ _ _).hom ≫ ((ᘁA) ◁ f) := by
  change (tensorLeftAdjunction (ᘁA) A).homEquiv _ _ f = _
  simp [tensorLeftAdjunction, tensorLeftHomEquiv]

lemma rigid_uncurry {A X Y : V} (g : Y ⟶ (ᘁA) ⊗ X) :
    uncurry g = (A ◁ g) ≫ (α_ _ _ _).inv ≫ (ε_ (ᘁA) A ▷ X) ≫ (λ_ X).hom := by
  change ((tensorLeftAdjunction (ᘁA) A).homEquiv _ _).symm g = _
  simp [tensorLeftAdjunction, tensorLeftHomEquiv]

lemma rigid_ev_app (A X : V) :
    (ihom.ev A).app X = (α_ A (ᘁA) X).inv ≫ (ε_ (ᘁA) A ▷ X) ≫ (λ_ X).hom := by
  refine (uncurry_id_eq_ev A X).symm.trans ?_
  erw [rigid_uncurry]
  change A ◁ 𝟙 ((ᘁA) ⊗ X) ≫ _ = _
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- Example 5.13: the identity element `j_v ∈ V(1_V → V̂(v → v)) = V(1_V → v* v)` is `coev_v`. -/
lemma vhat_eId_eq_coevaluation (v : V) :
    (eId V v : 𝟙_ V ⟶ (ᘁv) ⊗ v) = η_ (ᘁv) v := by
  rw [MonoidalClosed.enrichedCategorySelf_id, MonoidalClosed.id_eq, rigid_curry]
  monoidal

/-- Example 5.13: the composition morphism of `V̂` is `id_{u*} ev_v id_w` on `u* v v* w`. -/
lemma vhat_eComp_eq_evaluation (u v w : V) :
    (eComp V u v w : ((ᘁu) ⊗ v) ⊗ ((ᘁv) ⊗ w) ⟶ (ᘁu) ⊗ w) =
      (α_ (ᘁu) v ((ᘁv) ⊗ w)).hom ≫
        ((ᘁu) ◁ ((α_ v (ᘁv) w).inv ≫ (ε_ (ᘁv) v ▷ w) ≫ (λ_ w).hom)) := by
  rw [MonoidalClosed.enrichedCategorySelf_comp, MonoidalClosed.comp_eq]
  erw [curry_eq_iff, rigid_uncurry, MonoidalClosed.compTranspose_eq, rigid_ev_app, rigid_ev_app]
  change (α_ u ((ᘁu) ⊗ v) ((ᘁv) ⊗ w)).inv ≫
      (((α_ u (ᘁu) v).inv ≫ (ε_ (ᘁu) u ▷ v) ≫ (λ_ v).hom) ▷ ((ᘁv) ⊗ w)) ≫
      (α_ v (ᘁv) w).inv ≫ (ε_ (ᘁv) v ▷ w) ≫ (λ_ w).hom = _
  have hL : (α_ u ((ᘁu) ⊗ v) ((ᘁv) ⊗ w)).inv ≫
      (((α_ u (ᘁu) v).inv ≫ (ε_ (ᘁu) u ▷ v) ≫ (λ_ v).hom) ▷ ((ᘁv) ⊗ w)) ≫
      (α_ v (ᘁv) w).inv ≫ (ε_ (ᘁv) v ▷ w) ≫ (λ_ w).hom =
      (𝟙 _ ⊗≫ 𝟙 ((u ⊗ (ᘁu)) ⊗ ((v ⊗ (ᘁv)) ⊗ w))) ≫ ((ε_ (ᘁu : V) u) ⊗ₘ (ε_ (ᘁv : V) v ▷ w)) ≫
        (λ_ _).hom ≫ (λ_ w).hom := by
    rw [tensorHom_def]
    monoidal
  have hR : u ◁ ((α_ (ᘁu) v ((ᘁv) ⊗ w)).hom ≫
        ((ᘁu) ◁ ((α_ v (ᘁv) w).inv ≫ (ε_ (ᘁv) v ▷ w) ≫ (λ_ w).hom))) ≫
      (α_ u (ᘁu) w).inv ≫ (ε_ (ᘁu) u ▷ w) ≫ (λ_ w).hom =
      (𝟙 _ ⊗≫ 𝟙 ((u ⊗ (ᘁu)) ⊗ ((v ⊗ (ᘁv)) ⊗ w))) ≫ ((ε_ (ᘁu : V) u) ⊗ₘ (ε_ (ᘁv : V) v ▷ w)) ≫
        (λ_ _).hom ≫ (λ_ w).hom := by
    rw [tensorHom_def']
    monoidal
  exact hL.trans hR.symm

end RigidClosed

section DualFormulas

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V]

private lemma unitDual_aux [h : HasLeftDual (𝟙_ V)] (A : V) :
    ((λ_ A).inv ≫ (η_ h.leftDual (𝟙_ V) ▷ A) ≫ (α_ _ _ _).hom ≫
        (h.leftDual ◁ ((λ_ A).hom ≫ (ρ_ A).inv))) ≫
      ((leftDualIso h.exact exactPairingUnit).hom ▷ (A ⊗ 𝟙_ V)) =
      (λ_ A).inv ≫ (𝟙_ V ◁ (ρ_ A).inv) := by
  have hη := @coevaluation_comp_leftAdjointMate V _ _ (𝟙_ V) (𝟙_ V) ⟨𝟙_ V⟩ h (𝟙 _)
  change η_ _ _ ≫ (leftDualIso h.exact exactPairingUnit).hom ▷
    𝟙_ V = (ρ_ (𝟙_ V)).inv ≫ 𝟙_ V ◁ 𝟙 _ at hη
  rw [MonoidalCategory.whiskerLeft_id, Category.comp_id] at hη
  simp only [Category.assoc]
  rw [whisker_exchange, ← associator_naturality_left_assoc, ← comp_whiskerRight_assoc, hη]
  monoidal

variable [LeftRigidCategory V]

/-- The evaluation of `ᘁ(u ⊗ v)`, transported along `ᘁ(u ⊗ v) ≅ ᘁv ⊗ ᘁu`, is the nested
evaluation `u v v* u* → u u* → 1`. -/
lemma leftDualTensorIso_inv_evaluation (u v : V) :
    (u ⊗ v) ◁ (leftDualTensorIso u v).inv ≫ ε_ (ᘁ(u ⊗ v) : V) (u ⊗ v) =
      (α_ _ _ _).hom ≫ u ◁ (α_ _ _ _).inv ≫ u ◁ (ε_ (ᘁv : V) v ▷ (ᘁu : V)) ≫
        u ◁ (λ_ _).hom ≫ ε_ (ᘁu : V) u := by
  have h := @leftAdjointMate_comp_evaluation V _ _ (u ⊗ v) (u ⊗ v)
    ⟨ᘁ(u ⊗ v)⟩ ⟨(ᘁv : V) ⊗ (ᘁu : V)⟩ (𝟙 _)
  simp only [id_whiskerRight, Category.id_comp] at h
  refine (h.trans ?_ : _)
  change 𝟙 _ ⊗≫ u ◁ (ε_ (ᘁv : V) v ▷ (ᘁu : V)) ⊗≫ ε_ (ᘁu : V) u = _
  monoidal

/-- The zigzag identity behind `completionLeftVFunctor_map_eq_coevaluation`: whiskering by
`coev_u` and then evaluating against `ᘁv ⊗ ᘁu` is evaluation against `ᘁv` alone. -/
lemma coevaluation_nestedEvaluation (u v w : V) {Z : V} (k : u ⊗ w ⟶ Z) :
    (u ⊗ v) ◁ ((ᘁv : V) ◁ ((λ_ w).inv ≫ (η_ (ᘁu : V) u ▷ w) ≫ (α_ _ _ _).hom ≫
        ((ᘁu : V) ◁ k))) ≫ (u ⊗ v) ◁ (α_ (ᘁv : V) (ᘁu : V) Z).inv ≫
      (α_ (u ⊗ v) ((ᘁv : V) ⊗ (ᘁu : V)) Z).inv ≫
      (((α_ _ _ _).hom ≫ u ◁ (α_ _ _ _).inv ≫ u ◁ (ε_ (ᘁv : V) v ▷ (ᘁu : V)) ≫
        u ◁ (λ_ _).hom ≫ ε_ (ᘁu : V) u) ▷ Z) ≫ (λ_ Z).hom =
      (α_ u v ((ᘁv : V) ⊗ w)).hom ≫ u ◁ ((α_ v (ᘁv : V) w).inv ≫ ε_ (ᘁv : V) v ▷ w ≫
        (λ_ w).hom) ≫ k := by
  calc _ = 𝟙 _ ⊗≫ u ◁ (((v ⊗ (ᘁv : V)) ◁ η_ (ᘁu : V) u) ▷ w) ⊗≫
        u ◁ ((v ⊗ (ᘁv : V)) ◁ ((ᘁu : V) ◁ k) ≫ ε_ (ᘁv : V) v ▷ ((ᘁu : V) ⊗ Z)) ⊗≫
        ε_ (ᘁu : V) u ▷ Z ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ u ◁ (((v ⊗ (ᘁv : V)) ◁ η_ (ᘁu : V) u) ▷ w) ⊗≫
        u ◁ (ε_ (ᘁv : V) v ▷ ((ᘁu : V) ⊗ (u ⊗ w)) ≫ 𝟙_ V ◁ ((ᘁu : V) ◁ k)) ⊗≫
        ε_ (ᘁu : V) u ▷ Z ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ u ◁ (((v ⊗ (ᘁv : V)) ◁ η_ (ᘁu : V) u ≫ ε_ (ᘁv : V) v ▷ ((ᘁu : V) ⊗ u)) ▷ w)
        ⊗≫ ((u ⊗ (ᘁu : V)) ◁ k ≫ ε_ (ᘁu : V) u ▷ Z) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ u ◁ ((ε_ (ᘁv : V) v ▷ 𝟙_ V ≫ 𝟙_ V ◁ η_ (ᘁu : V) u) ▷ w)
        ⊗≫ (ε_ (ᘁu : V) u ▷ (u ⊗ w) ≫ 𝟙_ V ◁ k) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, whisker_exchange]
    _ = 𝟙 _ ⊗≫ u ◁ (ε_ (ᘁv : V) v ▷ w) ⊗≫
        (u ◁ η_ (ᘁu : V) u ⊗≫ ε_ (ᘁu : V) u ▷ u) ▷ w ⊗≫ k := by monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- Uncurrying a morphism into `ᘁ(u ⊗ v) ⊗ T` that factors through `ᘁv ⊗ (ᘁu ⊗ T)` via
`leftDualTensorIso`: the evaluation becomes the nested evaluation of `v` then `u`. -/
lemma uncurry_leftDualTensorIso_inv (u v : V) {Y T : V}
    (X : Y ⟶ (ᘁv : V) ⊗ ((ᘁu : V) ⊗ T)) :
    (u ⊗ v) ◁ (X ≫ (α_ _ _ _).inv ≫ ((leftDualTensorIso u v).inv ▷ T)) ≫
        (α_ (u ⊗ v) (ᘁ(u ⊗ v) : V) T).inv ≫ (ε_ (ᘁ(u ⊗ v) : V) (u ⊗ v) ▷ T) ≫ (λ_ T).hom =
      (u ⊗ v) ◁ X ≫ (u ⊗ v) ◁ (α_ _ _ _).inv ≫ (α_ (u ⊗ v) ((ᘁv : V) ⊗ (ᘁu : V)) T).inv ≫
        (((α_ _ _ _).hom ≫ u ◁ (α_ _ _ _).inv ≫ u ◁ (ε_ (ᘁv : V) v ▷ (ᘁu : V)) ≫
          u ◁ (λ_ _).hom ≫ ε_ (ᘁu : V) u) ▷ T) ≫ (λ_ T).hom := by
  rw [whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    leftDualTensorIso_inv_evaluation]

end DualFormulas

section RigidCompletion

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [LeftRigidCategory V]

attribute [local instance] monoidalClosedOfLeftRigidCategory
attribute [local instance] MonoidalClosed.enrichedCategorySelf

variable {C : Type uC} [EnrichedCategory V C]

/-- Example 5.13: the `V`-representable functor `C(a → -) : C → V̂` has
`C(a → -)_{b → c} = (coev_{C(a → b)} id_{C(b → c)}) ∘ (- ∘_C -)`. -/
lemma vRepFunctor_map_eq_coevaluation (a b c : C) :
    ((vRepFunctor V C a).map b c :
        (b ⟶[V] c) ⟶ (ᘁ(a ⟶[V] b) : V) ⊗ (a ⟶[V] c)) =
      (λ_ (b ⟶[V] c)).inv ≫ (η_ (ᘁ(a ⟶[V] b) : V) (a ⟶[V] b) ▷ (b ⟶[V] c)) ≫
        (α_ _ _ _).hom ≫ ((ᘁ(a ⟶[V] b) : V) ◁ eComp V a b c) := by
  rw [vRepFunctor_map]
  exact rigid_curry _

/-- Example 5.13: the identity element of `C̄` is
`j_{a ◀ u} = coev_u ∘ (id_{u*} j_a id_u) ∈ V(1_V → u* C(a → a) u)`. -/
lemma completion_eId_eq_coevaluation (a : C) (u : V) :
    (eId V (Completion.mk a u) : 𝟙_ V ⟶ (ᘁu : V) ⊗ ((a ⟶[V] a) ⊗ u)) =
      η_ (ᘁu : V) u ≫ ((ᘁu : V) ◁ ((λ_ u).inv ≫ (eId V a ▷ u))) := by
  apply uncurry_injective (A := u)
  have h := uncurry'_eId_completion (V := V) (Completion.mk a u)
  rw [MonoidalClosed.uncurry', Iso.inv_comp_eq] at h
  refine h.trans ?_
  erw [rigid_uncurry]
  have hz := ExactPairing.coevaluation_evaluation (ᘁu : V) u
  change (ρ_ u).hom ≫ (λ_ u).inv ≫ (eId V a ▷ u) =
    u ◁ (η_ (ᘁu : V) u ≫ ((ᘁu : V) ◁ ((λ_ u).inv ≫ (eId V a ▷ u)))) ≫
      (α_ u (ᘁu : V) ((a ⟶[V] a) ⊗ u)).inv ≫ (ε_ (ᘁu : V) u ▷ ((a ⟶[V] a) ⊗ u)) ≫
      (λ_ ((a ⟶[V] a) ⊗ u)).hom
  rw [whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, leftUnitor_naturality, reassoc_of% hz, Iso.inv_hom_id_assoc]

/-- Example 5.13: the composition morphism of `C̄` is
`(id_{u*} id_{C(a → b)} ev_v id_{C(b → c)} id_w) ∘ (id_{u*} (- ∘_C -) id_w)` on
`u* C(a → b) v v* C(b → c) w`. -/
lemma completion_eComp_eq_evaluation (a b c : C) (u v w : V) :
    (eComp V (Completion.mk a u) (Completion.mk b v) (Completion.mk c w) :
        ((ᘁu : V) ⊗ ((a ⟶[V] b) ⊗ v)) ⊗ ((ᘁv : V) ⊗ ((b ⟶[V] c) ⊗ w)) ⟶
          (ᘁu : V) ⊗ ((a ⟶[V] c) ⊗ w)) =
      (α_ (ᘁu : V) ((a ⟶[V] b) ⊗ v) ((ᘁv : V) ⊗ ((b ⟶[V] c) ⊗ w))).hom ≫
        ((ᘁu : V) ◁ ((α_ (a ⟶[V] b) v ((ᘁv : V) ⊗ ((b ⟶[V] c) ⊗ w))).hom ≫
          ((a ⟶[V] b) ◁ ((α_ v (ᘁv : V) ((b ⟶[V] c) ⊗ w)).inv ≫
            (ε_ (ᘁv : V) v ▷ ((b ⟶[V] c) ⊗ w)) ≫ (λ_ ((b ⟶[V] c) ⊗ w)).hom)) ≫
          (α_ (a ⟶[V] b) (b ⟶[V] c) w).inv ≫ (eComp V a b c ▷ w))) := by
  apply uncurry_injective (A := u)
  erw [uncurry_eComp_completion, rigid_ev_app, rigid_ev_app, rigid_uncurry]
  let A := a ⟶[V] b
  let B := b ⟶[V] c
  let X : A ⊗ (v ⊗ ((ᘁv : V) ⊗ (B ⊗ w))) ⟶ (a ⟶[V] c) ⊗ w :=
    (A ◁ ((α_ v (ᘁv : V) (B ⊗ w)).inv ≫ (ε_ (ᘁv : V) v ▷ (B ⊗ w)) ≫ (λ_ (B ⊗ w)).hom)) ≫
      (α_ A B w).inv ≫ (eComp V a b c ▷ w)
  change (α_ u ((ᘁu : V) ⊗ (A ⊗ v)) ((ᘁv : V) ⊗ (B ⊗ w))).inv ≫
      (((α_ u (ᘁu : V) (A ⊗ v)).inv ≫ (ε_ (ᘁu : V) u ▷ (A ⊗ v)) ≫ (λ_ (A ⊗ v)).hom) ▷
        ((ᘁv : V) ⊗ (B ⊗ w))) ≫
      (α_ A v ((ᘁv : V) ⊗ (B ⊗ w))).hom ≫
      (A ◁ ((α_ v (ᘁv : V) (B ⊗ w)).inv ≫ (ε_ (ᘁv : V) v ▷ (B ⊗ w)) ≫ (λ_ (B ⊗ w)).hom)) ≫
      (α_ A B w).inv ≫ (eComp V a b c ▷ w) =
    u ◁ ((α_ (ᘁu : V) (A ⊗ v) ((ᘁv : V) ⊗ (B ⊗ w))).hom ≫
        ((ᘁu : V) ◁ ((α_ A v ((ᘁv : V) ⊗ (B ⊗ w))).hom ≫ X))) ≫
      (α_ u (ᘁu : V) ((a ⟶[V] c) ⊗ w)).inv ≫ (ε_ (ᘁu : V) u ▷ ((a ⟶[V] c) ⊗ w)) ≫
      (λ_ ((a ⟶[V] c) ⊗ w)).hom
  have hL : (α_ u ((ᘁu : V) ⊗ (A ⊗ v)) ((ᘁv : V) ⊗ (B ⊗ w))).inv ≫
      (((α_ u (ᘁu : V) (A ⊗ v)).inv ≫ (ε_ (ᘁu : V) u ▷ (A ⊗ v)) ≫ (λ_ (A ⊗ v)).hom) ▷
        ((ᘁv : V) ⊗ (B ⊗ w))) ≫
      (α_ A v ((ᘁv : V) ⊗ (B ⊗ w))).hom ≫
      (A ◁ ((α_ v (ᘁv : V) (B ⊗ w)).inv ≫ (ε_ (ᘁv : V) v ▷ (B ⊗ w)) ≫ (λ_ (B ⊗ w)).hom)) ≫
      (α_ A B w).inv ≫ (eComp V a b c ▷ w) =
      (𝟙 _ ⊗≫ 𝟙 ((u ⊗ (ᘁu : V)) ⊗ (A ⊗ (v ⊗ ((ᘁv : V) ⊗ (B ⊗ w)))))) ≫
        ((ε_ (ᘁu : V) u) ⊗ₘ X) ≫ (λ_ _).hom := by
    rw [tensorHom_def]
    dsimp only [X]
    monoidal
  have hR : u ◁ ((α_ (ᘁu : V) (A ⊗ v) ((ᘁv : V) ⊗ (B ⊗ w))).hom ≫
        ((ᘁu : V) ◁ ((α_ A v ((ᘁv : V) ⊗ (B ⊗ w))).hom ≫ X))) ≫
      (α_ u (ᘁu : V) ((a ⟶[V] c) ⊗ w)).inv ≫ (ε_ (ᘁu : V) u ▷ ((a ⟶[V] c) ⊗ w)) ≫
      (λ_ ((a ⟶[V] c) ⊗ w)).hom =
      (𝟙 _ ⊗≫ 𝟙 ((u ⊗ (ᘁu : V)) ⊗ (A ⊗ (v ⊗ ((ᘁv : V) ⊗ (B ⊗ w)))))) ≫
        ((ε_ (ᘁu : V) u) ⊗ₘ X) ≫ (λ_ _).hom := by
    rw [tensorHom_def']
    monoidal
  exact hL.trans hR.symm

/-- Example 5.13: under `(u ⊗ v)* ≅ v* u*`, the left `V`-adjoint `L^{a ◀ u}` of `R^{a ◀ u}` is
`L^{a ◀ u}_{v → w} = (id_{v*} coev_u id_w) ∘ (id_{v*} id_{u*} j_a id_u id_w)`. -/
lemma completionLeftVFunctor_map_eq_coevaluation (a : C) (u v w : V) :
    ((completionLeftVFunctor (Completion.mk a u)).map v w :
        (ᘁv : V) ⊗ w ⟶ (ᘁ(u ⊗ v) : V) ⊗ ((a ⟶[V] a) ⊗ (u ⊗ w))) =
      ((ᘁv : V) ◁ ((λ_ w).inv ≫ (η_ (ᘁu : V) u ▷ w) ≫ (α_ _ _ _).hom ≫
          ((ᘁu : V) ◁ ((λ_ (u ⊗ w)).inv ≫ (eId V a ▷ (u ⊗ w)))))) ≫
        (α_ _ _ _).inv ≫ ((leftDualTensorIso u v).inv ▷ _) := by
  apply uncurry_injective (A := u ⊗ v)
  change uncurry (curry ((α_ u v ((ᘁv : V) ⊗ w)).hom ≫ (u ◁ (ihom.ev v).app w) ≫
    (λ_ (u ⊗ w)).inv ≫ (eId V a ▷ (u ⊗ w)))) = _
  rw [uncurry_curry, rigid_ev_app]
  erw [rigid_uncurry]
  exact (coevaluation_nestedEvaluation u v w ((λ_ (u ⊗ w)).inv ≫ eId V a ▷ (u ⊗ w))).symm.trans
    (uncurry_leftDualTensorIso_inv u v _).symm

/-- Example 5.13: the `V`-functor `I : C → C̄` is `I_{a → b} = id_{C(a → b)}`, under the
canonical identification of the dual `1_V*` (in the rigid structure) with `1_V` and unitors. -/
lemma inclusionVFunctor_map_eq (a b : C) :
    ((inclusionVFunctor V C).map a b :
        (a ⟶[V] b) ⟶ (@HasLeftDual.leftDual V _ _ (𝟙_ V) (LeftRigidCategory.leftDual _)) ⊗
          ((a ⟶[V] b) ⊗ 𝟙_ V)) ≫
      ((leftDualIso (LeftRigidCategory.leftDual (𝟙_ V)).exact exactPairingUnit).hom ▷ _) =
      (λ_ (a ⟶[V] b)).inv ≫ (𝟙_ V ◁ (ρ_ (a ⟶[V] b)).inv) := by
  change curry ((λ_ (a ⟶[V] b)).hom ≫ (ρ_ (a ⟶[V] b)).inv) ≫ _ = _
  rw [rigid_curry]
  exact unitDual_aux (h := LeftRigidCategory.leftDual _) _

end RigidCompletion

end

end Papers.arxiv_1809_09782
