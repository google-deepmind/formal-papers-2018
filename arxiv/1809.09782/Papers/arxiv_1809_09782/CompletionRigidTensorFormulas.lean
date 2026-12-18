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

public import Papers.arxiv_1809_09782.CompletionRigidFormulas
public import Papers.arxiv_1809_09782.CompletionVMonoidalInst

import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Explicit `V`-monoidal formulas when `V` is rigid (Section 8.3)

When `V` is braided and left rigid (so closed via `monoidalClosedOfLeftRigidCategory`, with
`V̂(u → v) = ᘁu ⊗ v`), this file describes the `V`-monoidal structures of `V̂` and `C̄` without
mates, as in the example at the start of Section 8.3 and the first display of the definition
following it. Duals of tensor products are identified through
`leftDualTensorIso : ᘁ(u ⊗ v) ≅ ᘁv ⊗ ᘁu`.

- `vhatTensorHom_eq_braiding`: `- ⊗_{V̂} - = β⁻¹_{u* w, v*} id_x`.
- `completionVTensorHom_eq_braiding`: `- ⊗_{C̄} - = (β⁻¹_{u* C(a → c) w, v*} id) ∘
  (id β⁻¹_{w, C(b → d)} id) ∘ (id (- ⊗_C -) id)`.
- `completion_vTensorLeft_map_eq`: `((a ◀ u) ⊗ -)_{b ◀ v → c ◀ w} =
  id_{v*} [(coev_u id) ∘ (id_{u*} β⁻¹_{u, C(b → c)}) ∘ (id_{u*} (j_a ⊗_C -) id_u)] id_w`.

The paper's braiding `β⁻¹_{x, y}` corresponds to Mathlib's `(β_ y x).inv`.
-/

namespace Papers.arxiv_1809_09782

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.EnrichedCategory
open CategoryTheory.MonoidalClosed

universe vV uV uC

public section

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V]
  [LeftRigidCategory V]

private lemma braid_evaluation (v X : V) :
    (β_ v X).hom ▷ (ᘁv : V) ≫ (α_ X v (ᘁv : V)).hom ≫ X ◁ ε_ (ᘁv : V) v =
      (α_ v X (ᘁv : V)).hom ≫ v ◁ (β_ (ᘁv : V) X).inv ≫ (α_ v (ᘁv : V) X).inv ≫
        ε_ (ᘁv : V) v ▷ X ≫ (λ_ X).hom ≫ (ρ_ X).inv := by
  have h := BraidedCategory.braiding_naturality_left (ε_ (ᘁv : V) v) X
  rw [braiding_tensorUnit_left, BraidedCategory.braiding_tensor_left_hom] at h
  rw [h]
  simp

private lemma vhatTensor_aux (u v w x : V) :
    (α_ (u ⊗ v) ((ᘁu : V) ⊗ w) ((ᘁv : V) ⊗ x)).inv ≫
      ((α_ u v ((ᘁu : V) ⊗ w)).hom ≫ u ◁ (β_ v ((ᘁu : V) ⊗ w)).hom ≫
        (α_ u ((ᘁu : V) ⊗ w) v).inv ≫
        ((α_ u (ᘁu : V) w).inv ≫ ε_ (ᘁu : V) u ▷ w ≫ (λ_ w).hom) ▷ v) ▷ ((ᘁv : V) ⊗ x) ≫
      (α_ w v ((ᘁv : V) ⊗ x)).hom ≫
      w ◁ ((α_ v (ᘁv : V) x).inv ≫ ε_ (ᘁv : V) v ▷ x ≫ (λ_ x).hom) =
    (u ⊗ v) ◁ ((α_ ((ᘁu : V) ⊗ w) (ᘁv : V) x).inv ≫
        (β_ (ᘁv : V) ((ᘁu : V) ⊗ w)).inv ▷ x ≫ (α_ (ᘁv : V) ((ᘁu : V) ⊗ w) x).hom ≫
        (ᘁv : V) ◁ (α_ (ᘁu : V) w x).hom) ≫
      (u ⊗ v) ◁ (α_ (ᘁv : V) (ᘁu : V) (w ⊗ x)).inv ≫
      (α_ (u ⊗ v) ((ᘁv : V) ⊗ (ᘁu : V)) (w ⊗ x)).inv ≫
      ((α_ u v ((ᘁv : V) ⊗ (ᘁu : V))).hom ≫ u ◁ (α_ v (ᘁv : V) (ᘁu : V)).inv ≫
        u ◁ (ε_ (ᘁv : V) v ▷ (ᘁu : V)) ≫ u ◁ (λ_ (ᘁu : V)).hom ≫ ε_ (ᘁu : V) u) ▷ (w ⊗ x) ≫
      (λ_ (w ⊗ x)).hom := by
  calc _ = 𝟙 _ ⊗≫ u ◁ (((β_ v ((ᘁu : V) ⊗ w)).hom ▷ (ᘁv : V)) ▷ x) ⊗≫
        ((ε_ (ᘁu : V) u ▷ (w ⊗ ((v ⊗ (ᘁv : V)) ⊗ x))) ≫
          (𝟙_ V ◁ (w ◁ (ε_ (ᘁv : V) v ▷ x)))) ⊗≫ 𝟙 (w ⊗ x) := by monoidal
    _ = 𝟙 _ ⊗≫ u ◁ (((β_ v ((ᘁu : V) ⊗ w)).hom ▷ (ᘁv : V)) ▷ x) ⊗≫
        (((u ⊗ (ᘁu : V)) ◁ (w ◁ (ε_ (ᘁv : V) v ▷ x))) ≫
          ε_ (ᘁu : V) u ▷ (w ⊗ (𝟙_ V ⊗ x))) ⊗≫ 𝟙 (w ⊗ x) := by
      rw [whisker_exchange (ε_ (ᘁu : V) u) (w ◁ (ε_ (ᘁv : V) v ▷ x))]
    _ = 𝟙 _ ⊗≫ u ◁ (((β_ v ((ᘁu : V) ⊗ w)).hom ▷ (ᘁv : V) ≫
          (α_ ((ᘁu : V) ⊗ w) v (ᘁv : V)).hom ≫ ((ᘁu : V) ⊗ w) ◁ ε_ (ᘁv : V) v) ▷ x) ⊗≫
          ε_ (ᘁu : V) u ▷ (w ⊗ x) ⊗≫ 𝟙 (w ⊗ x) := by monoidal
    _ = _ := by rw [braid_evaluation]; monoidal

omit [LeftRigidCategory V] in
private lemma braiding_inv_unit_natural {X Z : V} (f : 𝟙_ V ⟶ X) :
    f ▷ Z ≫ (β_ Z X).inv = (λ_ Z).hom ≫ (ρ_ Z).inv ≫ Z ◁ f := by
  rw [← Category.assoc, ← braiding_inv_tensorUnit_right, ← cancel_mono (β_ Z X).hom]
  simp

private lemma tensorLeft_aux (u v w : V) {A B Q : V} (j : 𝟙_ V ⟶ A) (T : A ⊗ B ⟶ Q) :
    (λ_ ((ᘁv : V) ⊗ (B ⊗ w))).inv ≫
      ((η_ (ᘁu : V) u ≫ (ᘁu : V) ◁ ((λ_ u).inv ≫ j ▷ u)) ▷ ((ᘁv : V) ⊗ (B ⊗ w))) ≫
      (α_ _ _ _).inv ≫ ((β_ (ᘁv : V) ((ᘁu : V) ⊗ (A ⊗ u))).inv ▷ (B ⊗ w)) ≫
      (α_ _ _ _).hom ≫
      (ᘁv : V) ◁ ((α_ _ _ _).hom ≫ (ᘁu : V) ◁ ((α_ A u (B ⊗ w)).hom ≫
        A ◁ ((α_ u B w).inv ≫ (β_ B u).inv ▷ w ≫ (α_ B u w).hom) ≫
        (α_ A B (u ⊗ w)).inv ≫ T ▷ (u ⊗ w))) =
    (ᘁv : V) ◁ ((λ_ (B ⊗ w)).inv ≫ η_ (ᘁu : V) u ▷ (B ⊗ w) ≫ (α_ _ _ _).hom ≫
      (ᘁu : V) ◁ ((α_ u B w).inv ≫ (β_ B u).inv ▷ w ≫ (α_ B u w).hom ≫
        (((λ_ B).inv ≫ j ▷ B ≫ T) ▷ (u ⊗ w)))) := by
  calc _ = 𝟙 _ ⊗≫ (((η_ (ᘁu : V) u ≫ (ᘁu : V) ◁ ((λ_ u).inv ≫ j ▷ u)) ▷ (ᘁv : V) ≫
          (β_ (ᘁv : V) ((ᘁu : V) ⊗ (A ⊗ u))).inv) ▷ (B ⊗ w)) ⊗≫
        (ᘁv : V) ◁ (ᘁu : V) ◁ A ◁ ((β_ B u).inv ▷ w) ⊗≫
        (ᘁv : V) ◁ (ᘁu : V) ◁ (T ▷ (u ⊗ w)) := by monoidal
    _ = 𝟙 _ ⊗≫ (ᘁv : V) ◁ (η_ (ᘁu : V) u ▷ (B ⊗ w)) ⊗≫
        (ᘁv : V) ◁ (ᘁu : V) ◁ ((j ▷ (u ⊗ B) ≫ A ◁ (β_ B u).inv) ▷ w) ⊗≫
        (ᘁv : V) ◁ (ᘁu : V) ◁ (T ▷ (u ⊗ w)) := by
      rw [braiding_inv_unit_natural]; monoidal
    _ = 𝟙 _ ⊗≫ (ᘁv : V) ◁ (η_ (ᘁu : V) u ▷ (B ⊗ w)) ⊗≫
        (ᘁv : V) ◁ (ᘁu : V) ◁ ((𝟙_ V ◁ (β_ B u).inv ≫ j ▷ (B ⊗ u)) ▷ w) ⊗≫
        (ᘁv : V) ◁ (ᘁu : V) ◁ (T ▷ (u ⊗ w)) := by rw [← whisker_exchange]
    _ = _ := by monoidal

attribute [local instance] monoidalClosedOfLeftRigidCategory

/-- Section 8.3: when `V` is rigid, the tensor product morphism of `V̂` is
`- ⊗_{V̂} - = β⁻¹_{u* w, v*} id_x`, followed by `v* u* ≅ (u v)*`. -/
lemma vhatTensorHom_eq_braiding (u v w x : V) :
    (vhatTensorHom u w v x : ((ᘁu : V) ⊗ w) ⊗ ((ᘁv : V) ⊗ x) ⟶ (ᘁ(u ⊗ v) : V) ⊗ (w ⊗ x)) =
      (α_ _ _ _).inv ≫ ((β_ (ᘁv : V) ((ᘁu : V) ⊗ w)).inv ▷ x) ≫ (α_ _ _ _).hom ≫
        ((ᘁv : V) ◁ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
        ((leftDualTensorIso u v).inv ▷ (w ⊗ x)) := by
  apply uncurry_injective (A := u ⊗ v)
  rw [uncurry_vhatTensorHom, rigid_ev_app, rigid_ev_app]
  erw [rigid_uncurry]
  have hR := uncurry_leftDualTensorIso_inv u v (T := w ⊗ x)
    ((α_ _ _ _).inv ≫ ((β_ (ᘁv : V) ((ᘁu : V) ⊗ w)).inv ▷ x) ≫ (α_ _ _ _).hom ≫
        ((ᘁv : V) ◁ (α_ _ _ _).hom))
  simp only [Category.assoc] at hR
  refine Eq.trans ?_ hR.symm
  exact vhatTensor_aux u v w x

omit [BraidedCategory V] in
private lemma evT_naturality (u v : V) {Y Z : V} (k : Y ⟶ Z) :
    (u ⊗ v) ◁ ((ᘁv : V) ◁ ((ᘁu : V) ◁ k)) ≫ (u ⊗ v) ◁ (α_ (ᘁv : V) (ᘁu : V) Z).inv ≫
      (α_ (u ⊗ v) ((ᘁv : V) ⊗ (ᘁu : V)) Z).inv ≫
      ((α_ u v ((ᘁv : V) ⊗ (ᘁu : V))).hom ≫ u ◁ (α_ v (ᘁv : V) (ᘁu : V)).inv ≫
        u ◁ (ε_ (ᘁv : V) v ▷ (ᘁu : V)) ≫ u ◁ (λ_ (ᘁu : V)).hom ≫ ε_ (ᘁu : V) u) ▷ Z ≫
      (λ_ Z).hom =
    (u ⊗ v) ◁ (α_ (ᘁv : V) (ᘁu : V) Y).inv ≫
      (α_ (u ⊗ v) ((ᘁv : V) ⊗ (ᘁu : V)) Y).inv ≫
      ((α_ u v ((ᘁv : V) ⊗ (ᘁu : V))).hom ≫ u ◁ (α_ v (ᘁv : V) (ᘁu : V)).inv ≫
        u ◁ (ε_ (ᘁv : V) v ▷ (ᘁu : V)) ≫ u ◁ (λ_ (ᘁu : V)).hom ≫ ε_ (ᘁu : V) u) ▷ Y ≫
      (λ_ Y).hom ≫ k := by
  rw [← whiskerLeft_comp_assoc, associator_inv_naturality_right, whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]

private lemma completionTensor_aux (u v Y₁ Y₂ : V) {Z : V} (k : Y₁ ⊗ Y₂ ⟶ Z) :
    (α_ (u ⊗ v) ((ᘁu : V) ⊗ Y₁) ((ᘁv : V) ⊗ Y₂)).inv ≫
      ((α_ u v ((ᘁu : V) ⊗ Y₁)).hom ≫ u ◁ (β_ v ((ᘁu : V) ⊗ Y₁)).hom ≫
        (α_ u ((ᘁu : V) ⊗ Y₁) v).inv ≫
        ((α_ u (ᘁu : V) Y₁).inv ≫ ε_ (ᘁu : V) u ▷ Y₁ ≫ (λ_ Y₁).hom) ▷ v) ▷ ((ᘁv : V) ⊗ Y₂) ≫
      (α_ Y₁ v ((ᘁv : V) ⊗ Y₂)).hom ≫
      Y₁ ◁ ((α_ v (ᘁv : V) Y₂).inv ≫ ε_ (ᘁv : V) v ▷ Y₂ ≫ (λ_ Y₂).hom) ≫ k =
    uncurry ((α_ _ _ _).inv ≫ ((β_ (ᘁv : V) ((ᘁu : V) ⊗ Y₁)).inv ▷ Y₂) ≫ (α_ _ _ _).hom ≫
      ((ᘁv : V) ◁ ((α_ _ _ _).hom ≫ (ᘁu : V) ◁ k)) ≫ (α_ _ _ _).inv ≫
      ((leftDualTensorIso u v).inv ▷ Z)) := by
  erw [rigid_uncurry]
  have h1 := uncurry_leftDualTensorIso_inv u v (T := Z)
    ((α_ _ _ _).inv ≫ ((β_ (ᘁv : V) ((ᘁu : V) ⊗ Y₁)).inv ▷ Y₂) ≫ (α_ _ _ _).hom ≫
      ((ᘁv : V) ◁ ((α_ _ _ _).hom ≫ (ᘁu : V) ◁ k)))
  simp only [Category.assoc] at h1
  refine Eq.trans ?_ h1.symm
  have h2 := evT_naturality u v k
  have h3 := vhatTensor_aux u v Y₁ Y₂
  simp only [Category.assoc, whiskerLeft_comp] at h2 h3 ⊢
  rw [reassoc_of% h3, h2]

variable {C : Type uC} [EnrichedCategory V C] [VMonoidalCategory V C]

/-- Section 8.3: when `V` is rigid, the tensor product morphism of `C̄` is
`(β⁻¹_{u* C(a → c) w, v*} id) ∘ (id β⁻¹_{w, C(b → d)} id) ∘ (id (- ⊗_C -) id)`, followed by
`v* u* ≅ (u v)*`. -/
lemma completionVTensorHom_eq_braiding (a b c d : C) (u v w x : V) :
    (completionVTensorHom (Completion.mk a u) (Completion.mk c w) (Completion.mk b v)
        (Completion.mk d x) :
        ((ᘁu : V) ⊗ ((a ⟶[V] c) ⊗ w)) ⊗ ((ᘁv : V) ⊗ ((b ⟶[V] d) ⊗ x)) ⟶
          (ᘁ(u ⊗ v) : V) ⊗ ((VMonoidalCategory.vTensorObj V a b ⟶[V]
            VMonoidalCategory.vTensorObj V c d) ⊗ (w ⊗ x))) =
      (α_ _ _ _).inv ≫ ((β_ (ᘁv : V) ((ᘁu : V) ⊗ ((a ⟶[V] c) ⊗ w))).inv ▷ ((b ⟶[V] d) ⊗ x)) ≫
        (α_ _ _ _).hom ≫
        ((ᘁv : V) ◁ ((α_ _ _ _).hom ≫ (ᘁu : V) ◁ ((α_ (a ⟶[V] c) w ((b ⟶[V] d) ⊗ x)).hom ≫
          (a ⟶[V] c) ◁ ((α_ w (b ⟶[V] d) x).inv ≫ ((β_ (b ⟶[V] d) w).inv ▷ x) ≫
            (α_ (b ⟶[V] d) w x).hom) ≫
          (α_ (a ⟶[V] c) (b ⟶[V] d) (w ⊗ x)).inv ≫
          (VMonoidalCategory.vTensorHom a c b d ▷ (w ⊗ x))))) ≫
        (α_ _ _ _).inv ≫ ((leftDualTensorIso u v).inv ▷ _) := by
  apply uncurry_injective (A := u ⊗ v)
  erw [uncurry_completionVTensorHom, rigid_ev_app, rigid_ev_app]
  exact completionTensor_aux u v _ _ _

/-- Section 8.3: when `V` is rigid, the left tensoring `V`-functor `(a ◀ u) ⊗ -` on `C̄` is
`id_{v*} [(coev_u id) ∘ (id_{u*} β⁻¹_{u, C(b → c)}) ∘ (id_{u*} (j_a ⊗_C -) id_u)] id_w`,
followed by `v* u* ≅ (u v)*`. -/
lemma completion_vTensorLeft_map_eq (a b c : C) (u v w : V) :
    ((vTensorLeft V (Completion.mk a u)).map (Completion.mk b v) (Completion.mk c w) :
        (ᘁv : V) ⊗ ((b ⟶[V] c) ⊗ w) ⟶ (ᘁ(u ⊗ v) : V) ⊗
          ((VMonoidalCategory.vTensorObj V a b ⟶[V] VMonoidalCategory.vTensorObj V a c) ⊗
            (u ⊗ w))) =
      (ᘁv : V) ◁ ((λ_ _).inv ≫ η_ (ᘁu : V) u ▷ _ ≫ (α_ _ _ _).hom ≫
        (ᘁu : V) ◁ ((α_ u (b ⟶[V] c) w).inv ≫ (β_ (b ⟶[V] c) u).inv ▷ w ≫
          (α_ (b ⟶[V] c) u w).hom ≫ ((vTensorLeft V a).map b c ▷ (u ⊗ w)))) ≫
        (α_ _ _ _).inv ≫ ((leftDualTensorIso u v).inv ▷ _) := by
  change (λ_ _).inv ≫ (eId V (Completion.mk a u) ▷ _) ≫
    completionVTensorHom (Completion.mk a u) (Completion.mk a u) (Completion.mk b v)
      (Completion.mk c w) = _
  erw [completion_eId_eq_coevaluation, completionVTensorHom_eq_braiding]
  have h := tensorLeft_aux u v w (eId V a) (VMonoidalCategory.vTensorHom a a b c)
  have h' := congrArg (· ≫ ((α_ (ᘁv : V) (ᘁu : V) ((VMonoidalCategory.vTensorObj V a b ⟶[V]
    VMonoidalCategory.vTensorObj V a c) ⊗ (u ⊗ w))).inv ≫
      ((leftDualTensorIso u v).inv ▷ _))) h
  simp only [Category.assoc] at h'
  exact h'

end

end Papers.arxiv_1809_09782
