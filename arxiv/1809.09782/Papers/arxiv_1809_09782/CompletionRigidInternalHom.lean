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

public import Papers.arxiv_1809_09782.CompletionRigidTensorFormulas
public import Papers.arxiv_1809_09782.CompletionVMonoidalClosed

import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The explicit internal hom `[a ◀ u, -]` of `C̄` (Definition 8.9, Proposition 8.10)

When `V` is braided and left rigid and `C` is closed, with `(a ⊗ -) ⊣_V R = [a, -]` via `θ`,
this file constructs the `V`-functor `[a ◀ u, -] : C̄ → C̄` of Definition 8.9 and the
`V`-adjunction `((a ◀ u) ⊗ -) ⊣_V [a ◀ u, -]` of Proposition 8.10, with hom-object
isomorphisms the paper's `θ̄`. The paper's `β⁻¹_{x, y}` is Mathlib's `(β_ y x).inv`, `u*` is
`ᘁu`, and `(u v)*` is identified with `v* u*` through `leftDualTensorIso`.

- `completionTwist y`: the `V`-functor `b ◀ v ↦ b ◀ y v` on `C̄`, with
  `completionTwist_map_eq` giving `id_{v*} [(coev_y id) ∘ (id_{y*} β⁻¹_{y, C(a → b)})] id_w`.
- `completionTwistVAdj u`: the `V`-adjunction `completionTwist u ⊣_V completionTwist u*`.
- `completionInternalHom R u` (**Definition 8.9**): `[a ◀ u, -]`, with
  `[a ◀ u, c ◀ w] = [a, c] ◀ u* w` (`completionInternalHom_obj`) and
  `[a ◀ u, -]_{b ◀ v → c ◀ w} = id_{v*} [[a, -]_{b → c} ∘ (coev_{u*} id) ∘
  (id_{u**} β⁻¹_{u*, C([a, b] → [a, c])})] id_w` (`completionInternalHom_map_eq`).
- `completionInternalHomVAdj adjR u` (**Proposition 8.10**): the `V`-adjunction
  `((a ◀ u) ⊗ -) ⊣_V [a ◀ u, -]`, whose hom-object isomorphism is
  `θ̄_{b ◀ v, c ◀ w} = id_{v*} [β⁻¹_{u*, C(ab → c)} ∘ (θ_{b, c} id_{u*})] id_w`
  (`completionInternalHomVAdj_homIso_hom`).
- `completion_isClosedVMonoidal_of_leftRigid_explicit`: the resulting closedness of `C̄`.
- `vTensorLeft_completion_map_eq_twist`: `(a ◀ u) ⊗ -` is `completionTwist u` followed by
  `completionMap (a ⊗ -)`, which is how the `V`-adjunction is assembled.
-/

namespace Papers.arxiv_1809_09782

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.EnrichedCategory
open CategoryTheory.MonoidalClosed

universe vV uV uC

public section

section Pure

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V]

private lemma twist_unit_aux (y v : V) {A : V} (j : 𝟙_ V ⟶ A) :
    (α_ y v (𝟙_ V)).hom ≫ y ◁ ((ρ_ v).hom ≫ (λ_ v).inv ≫ j ▷ v) ≫ (α_ y A v).inv ≫
      (β_ A y).inv ▷ v ≫ (α_ A y v).hom =
    (ρ_ (y ⊗ v)).hom ≫ (λ_ (y ⊗ v)).inv ≫ j ▷ (y ⊗ v) := by
  calc _ = 𝟙 _ ⊗≫ ((y ◁ j ≫ (β_ A y).inv) ▷ v) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [BraidedCategory.braiding_inv_naturality_right, braiding_inv_tensorUnit_left]
      monoidal

private lemma twist_comp_aux (y : V) {v v' v'' H₁ H₂ C₁ C₂ C₃ : V} (e₁ : v ⊗ H₁ ⟶ C₁ ⊗ v')
    (e₂ : v' ⊗ H₂ ⟶ C₂ ⊗ v'') (ec : C₁ ⊗ C₂ ⟶ C₃) :
    (α_ y v (H₁ ⊗ H₂)).hom ≫
      y ◁ ((α_ v H₁ H₂).inv ≫ e₁ ▷ H₂ ≫ (α_ C₁ v' H₂).hom ≫ C₁ ◁ e₂ ≫
        (α_ C₁ C₂ v'').inv ≫ ec ▷ v'') ≫
      (α_ y C₃ v'').inv ≫ (β_ C₃ y).inv ▷ v'' ≫ (α_ C₃ y v'').hom =
    (α_ (y ⊗ v) H₁ H₂).inv ≫
      (((α_ y v H₁).hom ≫ y ◁ e₁ ≫ (α_ y C₁ v').inv ≫ (β_ C₁ y).inv ▷ v' ≫
        (α_ C₁ y v').hom) ▷ H₂) ≫ (α_ C₁ (y ⊗ v') H₂).hom ≫
      C₁ ◁ ((α_ y v' H₂).hom ≫ y ◁ e₂ ≫ (α_ y C₂ v'').inv ≫ (β_ C₂ y).inv ▷ v'' ≫
        (α_ C₂ y v'').hom) ≫
      (α_ C₁ C₂ (y ⊗ v'')).inv ≫ ec ▷ (y ⊗ v'') := by
  calc _ = 𝟙 _ ⊗≫ y ◁ (e₁ ▷ H₂) ⊗≫ (y ⊗ C₁) ◁ e₂ ⊗≫
        ((y ◁ ec ≫ (β_ C₃ y).inv) ▷ v'') ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ y ◁ (e₁ ▷ H₂) ⊗≫
        ((y ⊗ C₁) ◁ e₂ ≫ (β_ C₁ y).inv ▷ (C₂ ⊗ v'')) ⊗≫
        C₁ ◁ ((β_ C₂ y).inv ▷ v'') ⊗≫ ec ▷ (y ⊗ v'') ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_inv_naturality_right,
        BraidedCategory.braiding_tensor_left_inv]; monoidal
    _ = 𝟙 _ ⊗≫ y ◁ (e₁ ▷ H₂) ⊗≫
        ((β_ C₁ y).inv ▷ (v' ⊗ H₂) ≫ (C₁ ⊗ y) ◁ e₂) ⊗≫
        C₁ ◁ ((β_ C₂ y).inv ▷ v'') ⊗≫ ec ▷ (y ⊗ v'') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by monoidal

private lemma braid_evaluation_right [LeftRigidCategory V] (u C : V) :
    u ◁ (β_ C (ᘁu : V)).hom ≫ (α_ u (ᘁu : V) C).inv ≫ ε_ (ᘁu : V) u ▷ C =
      (α_ u C (ᘁu : V)).inv ≫ (β_ C u).inv ▷ (ᘁu : V) ≫ (α_ C u (ᘁu : V)).hom ≫
        C ◁ ε_ (ᘁu : V) u ≫ (ρ_ C).hom ≫ (λ_ C).inv := by
  have h := BraidedCategory.braiding_naturality_right C (ε_ (ᘁu : V) u)
  rw [braiding_tensorUnit_right, BraidedCategory.braiding_tensor_right_hom] at h
  rw [h]
  simp

private lemma twist_adj_left_aux [LeftRigidCategory V] (u : V) {v v' w H₁ H₂ C₁ C₂ C₃ : V}
    (e₁ : v ⊗ H₁ ⟶ C₁ ⊗ v') (e₂ : v' ⊗ H₂ ⟶ C₂ ⊗ ((ᘁu : V) ⊗ w)) (ec : C₁ ⊗ C₂ ⟶ C₃) :
    (α_ u v (H₁ ⊗ H₂)).hom ≫
      u ◁ ((α_ v H₁ H₂).inv ≫ e₁ ▷ H₂ ≫ (α_ C₁ v' H₂).hom ≫ C₁ ◁ e₂ ≫
        (α_ C₁ C₂ ((ᘁu : V) ⊗ w)).inv ≫ ec ▷ ((ᘁu : V) ⊗ w)) ≫
      u ◁ ((α_ C₃ (ᘁu : V) w).inv ≫ (β_ C₃ (ᘁu : V)).hom ▷ w ≫ (α_ (ᘁu : V) C₃ w).hom) ≫
      (α_ u (ᘁu : V) (C₃ ⊗ w)).inv ≫ ε_ (ᘁu : V) u ▷ (C₃ ⊗ w) ≫ (λ_ (C₃ ⊗ w)).hom =
    (α_ (u ⊗ v) H₁ H₂).inv ≫
      (((α_ u v H₁).hom ≫ u ◁ e₁ ≫ (α_ u C₁ v').inv ≫ (β_ C₁ u).inv ▷ v' ≫
        (α_ C₁ u v').hom) ▷ H₂) ≫ (α_ C₁ (u ⊗ v') H₂).hom ≫
      C₁ ◁ ((α_ u v' H₂).hom ≫ u ◁ e₂ ≫
        u ◁ ((α_ C₂ (ᘁu : V) w).inv ≫ (β_ C₂ (ᘁu : V)).hom ▷ w ≫ (α_ (ᘁu : V) C₂ w).hom) ≫
        (α_ u (ᘁu : V) (C₂ ⊗ w)).inv ≫ ε_ (ᘁu : V) u ▷ (C₂ ⊗ w) ≫ (λ_ (C₂ ⊗ w)).hom) ≫
      (α_ C₁ C₂ w).inv ≫ ec ▷ w := by
  calc _ = 𝟙 _ ⊗≫ u ◁ (e₁ ▷ H₂) ⊗≫ u ◁ (C₁ ◁ e₂) ⊗≫
        u ◁ ((ec ▷ (ᘁu : V) ≫ (β_ C₃ (ᘁu : V)).hom) ▷ w) ⊗≫
        ε_ (ᘁu : V) u ▷ (C₃ ⊗ w) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ u ◁ (e₁ ▷ H₂) ⊗≫ u ◁ (C₁ ◁ e₂) ⊗≫
        u ◁ (C₁ ◁ ((β_ C₂ (ᘁu : V)).hom ▷ w)) ⊗≫
        u ◁ ((β_ C₁ (ᘁu : V)).hom ▷ (C₂ ⊗ w)) ⊗≫
        ((u ⊗ (ᘁu : V)) ◁ (ec ▷ w) ≫ ε_ (ᘁu : V) u ▷ (C₃ ⊗ w)) ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom]
      monoidal
    _ = 𝟙 _ ⊗≫ u ◁ (e₁ ▷ H₂) ⊗≫ u ◁ (C₁ ◁ e₂) ⊗≫
        u ◁ (C₁ ◁ ((β_ C₂ (ᘁu : V)).hom ▷ w)) ⊗≫
        u ◁ ((β_ C₁ (ᘁu : V)).hom ▷ (C₂ ⊗ w)) ⊗≫
        (ε_ (ᘁu : V) u ▷ ((C₁ ⊗ C₂) ⊗ w) ≫ 𝟙_ V ◁ (ec ▷ w)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange (ε_ (ᘁu : V) u) (ec ▷ w)]
    _ = 𝟙 _ ⊗≫ u ◁ (e₁ ▷ H₂) ⊗≫ u ◁ (C₁ ◁ e₂) ⊗≫
        u ◁ (C₁ ◁ ((β_ C₂ (ᘁu : V)).hom ▷ w)) ⊗≫
        ((u ◁ (β_ C₁ (ᘁu : V)).hom ≫ (α_ u (ᘁu : V) C₁).inv ≫ ε_ (ᘁu : V) u ▷ C₁) ▷
          (C₂ ⊗ w)) ⊗≫ ec ▷ w ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ u ◁ (e₁ ▷ H₂) ⊗≫
        ((u ⊗ C₁) ◁ (e₂ ≫ (α_ C₂ (ᘁu : V) w).inv ≫ (β_ C₂ (ᘁu : V)).hom ▷ w) ≫
          (β_ C₁ u).inv ▷ (((ᘁu : V) ⊗ C₂) ⊗ w)) ⊗≫
        C₁ ◁ (ε_ (ᘁu : V) u ▷ (C₂ ⊗ w)) ⊗≫ ec ▷ w ⊗≫ 𝟙 _ := by
      rw [braid_evaluation_right]; monoidal
    _ = 𝟙 _ ⊗≫ u ◁ (e₁ ▷ H₂) ⊗≫
        ((β_ C₁ u).inv ▷ (v' ⊗ H₂) ≫
          (C₁ ⊗ u) ◁ (e₂ ≫ (α_ C₂ (ᘁu : V) w).inv ≫ (β_ C₂ (ᘁu : V)).hom ▷ w)) ⊗≫
        C₁ ◁ (ε_ (ᘁu : V) u ▷ (C₂ ⊗ w)) ⊗≫ ec ▷ w ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by monoidal

omit [BraidedCategory V] in
private lemma uncurry_dualTensor_whisker [LeftRigidCategory V] (u v : V) {W T : V}
    (g : W ⟶ (ᘁu : V) ⊗ T) :
    (u ⊗ v) ◁ ((ᘁv : V) ◁ g ≫ (α_ _ _ _).inv ≫ ((leftDualTensorIso u v).inv ▷ T)) ≫
        (α_ (u ⊗ v) (ᘁ(u ⊗ v) : V) T).inv ≫ (ε_ (ᘁ(u ⊗ v) : V) (u ⊗ v) ▷ T) ≫ (λ_ T).hom =
      (α_ u v ((ᘁv : V) ⊗ W)).hom ≫ u ◁ ((α_ v (ᘁv : V) W).inv ≫ ε_ (ᘁv : V) v ▷ W ≫
        (λ_ W).hom) ≫ u ◁ g ≫ (α_ u (ᘁu : V) T).inv ≫ ε_ (ᘁu : V) u ▷ T ≫ (λ_ T).hom := by
  rw [uncurry_leftDualTensorIso_inv]
  calc _ = 𝟙 _ ⊗≫ u ◁ ((v ⊗ (ᘁv : V)) ◁ g ≫ ε_ (ᘁv : V) v ▷ ((ᘁu : V) ⊗ T)) ⊗≫
        ε_ (ᘁu : V) u ▷ T ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ u ◁ (ε_ (ᘁv : V) v ▷ W ≫ 𝟙_ V ◁ g) ⊗≫
        ε_ (ᘁu : V) u ▷ T ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = _ := by monoidal

omit [BraidedCategory V] in
lemma leftDualTensorIso_hom_evaluation [LeftRigidCategory V] (u v : V) :
    (u ⊗ v) ◁ (leftDualTensorIso u v).hom ≫ (α_ u v ((ᘁv : V) ⊗ (ᘁu : V))).hom ≫
      u ◁ (α_ v (ᘁv : V) (ᘁu : V)).inv ≫ u ◁ (ε_ (ᘁv : V) v ▷ (ᘁu : V)) ≫
      u ◁ (λ_ (ᘁu : V)).hom ≫ ε_ (ᘁu : V) u =
    ε_ (ᘁ(u ⊗ v) : V) (u ⊗ v) := by
  rw [← leftDualTensorIso_inv_evaluation, ← whiskerLeft_comp_assoc, Iso.hom_inv_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

private lemma twist_adj_right_aux [LeftRigidCategory V] (u v : V) {w z H₂ C₁ C₂ C₃ : V}
    (e₂ : w ⊗ H₂ ⟶ C₂ ⊗ z) (ec : C₁ ⊗ C₂ ⟶ C₃) :
    (α_ (u ⊗ v) ((ᘁ(u ⊗ v) : V) ⊗ (C₁ ⊗ w)) H₂).inv ≫
      ((α_ (u ⊗ v) (ᘁ(u ⊗ v) : V) (C₁ ⊗ w)).inv ≫ ε_ (ᘁ(u ⊗ v) : V) (u ⊗ v) ▷ (C₁ ⊗ w) ≫
        (λ_ (C₁ ⊗ w)).hom) ▷ H₂ ≫
      (α_ C₁ w H₂).hom ≫ C₁ ◁ e₂ ≫ (α_ C₁ C₂ z).inv ≫ ec ▷ z =
    (α_ u v (((ᘁ(u ⊗ v) : V) ⊗ (C₁ ⊗ w)) ⊗ H₂)).hom ≫
      u ◁ ((α_ v ((ᘁ(u ⊗ v) : V) ⊗ (C₁ ⊗ w)) H₂).inv ≫
        ((v ◁ ((leftDualTensorIso u v).hom ▷ (C₁ ⊗ w) ≫ (α_ (ᘁv : V) (ᘁu : V) (C₁ ⊗ w)).hom ≫
            (ᘁv : V) ◁ ((α_ (ᘁu : V) C₁ w).inv ≫ (β_ C₁ (ᘁu : V)).inv ▷ w ≫
              (α_ C₁ (ᘁu : V) w).hom)) ≫
          (α_ v (ᘁv : V) (C₁ ⊗ ((ᘁu : V) ⊗ w))).inv ≫ ε_ (ᘁv : V) v ▷ (C₁ ⊗ ((ᘁu : V) ⊗ w)) ≫
          (λ_ (C₁ ⊗ ((ᘁu : V) ⊗ w))).hom) ▷ H₂) ≫
        (α_ C₁ ((ᘁu : V) ⊗ w) H₂).hom ≫
        C₁ ◁ ((α_ (ᘁu : V) w H₂).hom ≫ (ᘁu : V) ◁ e₂ ≫ (α_ (ᘁu : V) C₂ z).inv ≫
          (β_ C₂ (ᘁu : V)).inv ▷ z ≫
          (α_ C₂ (ᘁu : V) z).hom) ≫
        (α_ C₁ C₂ ((ᘁu : V) ⊗ z)).inv ≫ ec ▷ ((ᘁu : V) ⊗ z)) ≫
      u ◁ ((α_ C₃ (ᘁu : V) z).inv ≫ (β_ C₃ (ᘁu : V)).hom ▷ z ≫ (α_ (ᘁu : V) C₃ z).hom) ≫
      (α_ u (ᘁu : V) (C₃ ⊗ z)).inv ≫ ε_ (ᘁu : V) u ▷ (C₃ ⊗ z) ≫ (λ_ (C₃ ⊗ z)).hom := by
  symm
  calc _ = 𝟙 _ ⊗≫ ((u ⊗ v) ◁ ((leftDualTensorIso u v).hom ▷ (C₁ ⊗ w))) ▷ H₂ ⊗≫
        (u ◁ (v ◁ ((ᘁv : V) ◁ ((β_ C₁ (ᘁu : V)).inv ▷ w)))) ▷ H₂ ⊗≫
        (u ◁ (ε_ (ᘁv : V) v ▷ (C₁ ⊗ ((ᘁu : V) ⊗ w)))) ▷ H₂ ⊗≫
        u ◁ (C₁ ◁ ((ᘁu : V) ◁ e₂)) ⊗≫ u ◁ (C₁ ◁ ((β_ C₂ (ᘁu : V)).inv ▷ z)) ⊗≫
        u ◁ ((ec ▷ (ᘁu : V) ≫ (β_ C₃ (ᘁu : V)).hom) ▷ z) ⊗≫ ε_ (ᘁu : V) u ▷ (C₃ ⊗ z) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ ((u ⊗ v) ◁ ((leftDualTensorIso u v).hom ▷ (C₁ ⊗ w))) ▷ H₂ ⊗≫
        (u ◁ (v ◁ ((ᘁv : V) ◁ ((β_ C₁ (ᘁu : V)).inv ▷ w)))) ▷ H₂ ⊗≫
        (u ◁ (ε_ (ᘁv : V) v ▷ (C₁ ⊗ ((ᘁu : V) ⊗ w)))) ▷ H₂ ⊗≫
        u ◁ (C₁ ◁ ((ᘁu : V) ◁ e₂)) ⊗≫
        u ◁ (C₁ ◁ (((β_ C₂ (ᘁu : V)).inv ≫ (β_ C₂ (ᘁu : V)).hom) ▷ z)) ⊗≫
        u ◁ ((β_ C₁ (ᘁu : V)).hom ▷ (C₂ ⊗ z)) ⊗≫ u ◁ ((ᘁu : V) ◁ (ec ▷ z)) ⊗≫
        ε_ (ᘁu : V) u ▷ (C₃ ⊗ z) ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom]
      monoidal
    _ = 𝟙 _ ⊗≫ ((u ⊗ v) ◁ ((leftDualTensorIso u v).hom ▷ (C₁ ⊗ w))) ▷ H₂ ⊗≫
        (u ◁ ((v ⊗ (ᘁv : V)) ◁ ((β_ C₁ (ᘁu : V)).inv ▷ w) ≫
          ε_ (ᘁv : V) v ▷ ((C₁ ⊗ (ᘁu : V)) ⊗ w))) ▷ H₂ ⊗≫
        u ◁ (C₁ ◁ ((ᘁu : V) ◁ e₂)) ⊗≫ u ◁ ((β_ C₁ (ᘁu : V)).hom ▷ (C₂ ⊗ z)) ⊗≫
        u ◁ ((ᘁu : V) ◁ (ec ▷ z)) ⊗≫ ε_ (ᘁu : V) u ▷ (C₃ ⊗ z) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
        MonoidalCategory.whiskerLeft_id]
      monoidal
    _ = 𝟙 _ ⊗≫ ((u ⊗ v) ◁ ((leftDualTensorIso u v).hom ▷ (C₁ ⊗ w))) ▷ H₂ ⊗≫
        (u ◁ (ε_ (ᘁv : V) v ▷ (((ᘁu : V) ⊗ C₁) ⊗ w) ≫ 𝟙_ V ◁ ((β_ C₁ (ᘁu : V)).inv ▷ w))) ▷ H₂ ⊗≫
        u ◁ (C₁ ◁ ((ᘁu : V) ◁ e₂)) ⊗≫ u ◁ ((β_ C₁ (ᘁu : V)).hom ▷ (C₂ ⊗ z)) ⊗≫
        u ◁ ((ᘁu : V) ◁ (ec ▷ z)) ⊗≫ ε_ (ᘁu : V) u ▷ (C₃ ⊗ z) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange (ε_ (ᘁv : V) v) ((β_ C₁ (ᘁu : V)).inv ▷ w)]
    _ = 𝟙 _ ⊗≫ ((u ⊗ v) ◁ ((leftDualTensorIso u v).hom ▷ (C₁ ⊗ w))) ▷ H₂ ⊗≫
        (u ◁ (ε_ (ᘁv : V) v ▷ ((ᘁu : V) ⊗ (C₁ ⊗ w)))) ▷ H₂ ⊗≫
        u ◁ ((β_ C₁ (ᘁu : V)).inv ▷ (w ⊗ H₂) ≫ (C₁ ⊗ (ᘁu : V)) ◁ e₂) ⊗≫
        u ◁ ((β_ C₁ (ᘁu : V)).hom ▷ (C₂ ⊗ z)) ⊗≫
        u ◁ ((ᘁu : V) ◁ (ec ▷ z)) ⊗≫ ε_ (ᘁu : V) u ▷ (C₃ ⊗ z) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((u ⊗ v) ◁ ((leftDualTensorIso u v).hom ▷ (C₁ ⊗ w))) ▷ H₂ ⊗≫
        (u ◁ (ε_ (ᘁv : V) v ▷ ((ᘁu : V) ⊗ (C₁ ⊗ w)))) ▷ H₂ ⊗≫
        u ◁ (((ᘁu : V) ⊗ C₁) ◁ e₂ ≫ (β_ C₁ (ᘁu : V)).inv ▷ (C₂ ⊗ z)) ⊗≫
        u ◁ ((β_ C₁ (ᘁu : V)).hom ▷ (C₂ ⊗ z)) ⊗≫
        u ◁ ((ᘁu : V) ◁ (ec ▷ z)) ⊗≫ ε_ (ᘁu : V) u ▷ (C₃ ⊗ z) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((u ⊗ v) ◁ ((leftDualTensorIso u v).hom ▷ (C₁ ⊗ w))) ▷ H₂ ⊗≫
        (u ◁ (ε_ (ᘁv : V) v ▷ ((ᘁu : V) ⊗ (C₁ ⊗ w)))) ▷ H₂ ⊗≫
        u ◁ (((ᘁu : V) ⊗ C₁) ◁ e₂) ⊗≫
        u ◁ (((β_ C₁ (ᘁu : V)).inv ≫ (β_ C₁ (ᘁu : V)).hom) ▷ (C₂ ⊗ z)) ⊗≫
        u ◁ ((ᘁu : V) ◁ (ec ▷ z)) ⊗≫ ε_ (ᘁu : V) u ▷ (C₃ ⊗ z) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((u ⊗ v) ◁ ((leftDualTensorIso u v).hom ▷ (C₁ ⊗ w))) ▷ H₂ ⊗≫
        (u ◁ (ε_ (ᘁv : V) v ▷ ((ᘁu : V) ⊗ (C₁ ⊗ w)))) ▷ H₂ ⊗≫
        ((u ⊗ (ᘁu : V)) ◁ (C₁ ◁ e₂ ≫ (α_ C₁ C₂ z).inv ≫ ec ▷ z) ≫
          ε_ (ᘁu : V) u ▷ (C₃ ⊗ z)) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, id_whiskerRight, MonoidalCategory.whiskerLeft_id]
      monoidal
    _ = 𝟙 _ ⊗≫ ((u ⊗ v) ◁ ((leftDualTensorIso u v).hom ▷ (C₁ ⊗ w))) ▷ H₂ ⊗≫
        (u ◁ (ε_ (ᘁv : V) v ▷ ((ᘁu : V) ⊗ (C₁ ⊗ w)))) ▷ H₂ ⊗≫
        (ε_ (ᘁu : V) u ▷ (C₁ ⊗ (w ⊗ H₂)) ≫ 𝟙_ V ◁ (C₁ ◁ e₂ ≫ (α_ C₁ C₂ z).inv ≫ ec ▷ z)) ⊗≫
          𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (((u ⊗ v) ◁ (leftDualTensorIso u v).hom ≫ (α_ u v ((ᘁv : V) ⊗ (ᘁu : V))).hom ≫
          u ◁ (α_ v (ᘁv : V) (ᘁu : V)).inv ≫ u ◁ (ε_ (ᘁv : V) v ▷ (ᘁu : V)) ≫
          u ◁ (λ_ (ᘁu : V)).hom ≫ ε_ (ᘁu : V) u) ▷
          (C₁ ⊗ w)) ▷ H₂ ⊗≫ C₁ ◁ e₂ ⊗≫ ec ▷ z ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [leftDualTensorIso_hom_evaluation]; monoidal

omit [BraidedCategory V] in
private lemma whisker_exchange_aux {A B K W W₁ W₂ X X₁ X₂ Z Z' : V} (h₁ : W ⟶ W₁)
    (h₂ : W₁ ⟶ W₂) (h₃ : W₂ ⟶ B ⊗ X) (q₁ : X ⟶ X₁) (q₂ : X₁ ⟶ X₂) (q₃ : X₂ ⟶ Z) (F : Z ⟶ Z')
    (k : A ⊗ B ⟶ K) :
    A ◁ (h₁ ≫ h₂ ≫ h₃ ≫ B ◁ (q₁ ≫ q₂ ≫ q₃ ≫ F)) ≫ (α_ A B Z').inv ≫ k ▷ Z' =
      (A ◁ (h₁ ≫ h₂ ≫ h₃ ≫ B ◁ (q₁ ≫ q₂ ≫ q₃)) ≫ (α_ A B Z).inv ≫ k ▷ Z) ≫ K ◁ F := by
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← whisker_exchange, associator_inv_naturality_right_assoc]

private lemma thetaBar_aux {P A B X X' w : V} (k : P ≅ A ⊗ B) (t : X ⟶ X') :
    k.inv ▷ (X ⊗ w) ≫ P ◁ (t ⊗ₘ 𝟙 w) ≫ k.hom ▷ (X' ⊗ w) ≫ (α_ A B (X' ⊗ w)).hom ≫
      A ◁ ((α_ B X' w).inv ≫ (β_ X' B).inv ▷ w ≫ (α_ X' B w).hom) =
    (α_ A B (X ⊗ w)).hom ≫
      A ◁ ((α_ B X w).inv ≫ (β_ X B).inv ▷ w ≫ (α_ X B w).hom ≫ t ▷ (B ⊗ w)) := by
  rw [tensorHom_id, ← whisker_exchange_assoc, inv_hom_whiskerRight_assoc]
  calc _ = 𝟙 _ ⊗≫ A ◁ ((B ◁ t ≫ (β_ X' B).inv) ▷ w) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [BraidedCategory.braiding_inv_naturality_right]; monoidal

end Pure

section Twist

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [MonoidalClosed V]
variable {C : Type uC} [EnrichedCategory V C]

attribute [local instance] MonoidalClosed.enrichedCategorySelf

omit [MonoidalClosed V] in
private lemma uncurry_tensorHom_aux [MonoidalClosed V] {A B H₁ H₂ X Y Z : V}
    (g₁ : H₁ ⟶ (ihom A).obj (X ⊗ B)) (g₂ : H₂ ⟶ (ihom B).obj Y) (k : X ⊗ Y ⟶ Z) :
    A ◁ (g₁ ⊗ₘ g₂) ≫ (α_ A ((ihom A).obj (X ⊗ B)) ((ihom B).obj Y)).inv ≫
      ((ihom.ev A).app (X ⊗ B) ▷ (ihom B).obj Y) ≫ (α_ X B ((ihom B).obj Y)).hom ≫
      X ◁ (ihom.ev B).app Y ≫ k =
    (α_ A H₁ H₂).inv ≫ (uncurry g₁ ▷ H₂) ≫ (α_ X B H₂).hom ≫ (X ◁ uncurry g₂) ≫ k := by
  rw [uncurry_eq, uncurry_eq, tensorHom_def', whiskerLeft_comp_assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  erw [associator_naturality_right_assoc, whiskerLeft_comp_assoc]

lemma uncurry_tensorHom_eComp_completion (x y z : Completion V C) {H₁ H₂ : V}
    (g₁ : H₁ ⟶ (ihom x.act).obj ((x.obj ⟶[V] y.obj) ⊗ y.act))
    (g₂ : H₂ ⟶ (ihom y.act).obj ((y.obj ⟶[V] z.obj) ⊗ z.act)) :
    uncurry (A := x.act) ((g₁ ⊗ₘ g₂) ≫ eComp V x y z) =
      (α_ x.act H₁ H₂).inv ≫ (uncurry g₁ ▷ H₂) ≫ (α_ (x.obj ⟶[V] y.obj) y.act H₂).hom ≫
        ((x.obj ⟶[V] y.obj) ◁ uncurry g₂) ≫ (α_ _ _ z.act).inv ≫
        (eComp V x.obj y.obj z.obj ▷ z.act) := by
  rw [uncurry_natural_left, uncurry_eComp_completion]
  exact uncurry_tensorHom_aux g₁ g₂ _

end Twist

section TwistFunctor

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V]
  [MonoidalClosed V]
variable {C : Type uC} [EnrichedCategory V C]

attribute [local instance] MonoidalClosed.enrichedCategorySelf

/-- The `V`-functor `a ◀ v ↦ a ◀ (y ⊗ v)` on `C̄`, moving `y` past `C(a → b)` with `β⁻¹`. -/
@[expose]
noncomputable def completionTwist (y : V) :
    EnrichedFunctor V (Completion V C) (Completion V C) where
  obj x := Completion.mk x.obj (y ⊗ x.act)
  map x x' := curry ((α_ y x.act _).hom ≫
    (y ◁ (ihom.ev x.act).app ((x.obj ⟶[V] x'.obj) ⊗ x'.act)) ≫
    (α_ y (x.obj ⟶[V] x'.obj) x'.act).inv ≫ ((β_ (x.obj ⟶[V] x'.obj) y).inv ▷ x'.act) ≫
    (α_ (x.obj ⟶[V] x'.obj) y x'.act).hom)
  map_id x := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have h1 := uncurry'_eId_completion x
    have h2 := uncurry'_eId_completion (Completion.mk x.obj (y ⊗ x.act))
    rw [MonoidalClosed.uncurry', Iso.inv_comp_eq] at h1 h2
    erw [h2, associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, ← uncurry_eq, h1]
    exact twist_unit_aux y x.act (eId V x.obj)
  map_comp x x' x'' := by
    apply uncurry_injective
    rw [uncurry_tensorHom_eComp_completion, uncurry_natural_left, uncurry_curry,
      associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, ← uncurry_eq,
      uncurry_eComp_completion]
    erw [uncurry_curry, uncurry_curry]
    exact twist_comp_aux y _ _ _

end TwistFunctor

section RigidTwist

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V]
  [LeftRigidCategory V]
variable {C : Type uC} [EnrichedCategory V C]

attribute [local instance] monoidalClosedOfLeftRigidCategory
attribute [local instance] MonoidalClosed.enrichedCategorySelf

lemma completionTwist_map_eq (y : V) (a b : C) (v w : V) :
    ((completionTwist y).map (Completion.mk a v) (Completion.mk b w) :
        (ᘁv : V) ⊗ ((a ⟶[V] b) ⊗ w) ⟶ (ᘁ(y ⊗ v) : V) ⊗ ((a ⟶[V] b) ⊗ (y ⊗ w))) =
      (ᘁv : V) ◁ ((λ_ _).inv ≫ η_ (ᘁy : V) y ▷ _ ≫ (α_ _ _ _).hom ≫
        (ᘁy : V) ◁ ((α_ y (a ⟶[V] b) w).inv ≫ (β_ (a ⟶[V] b) y).inv ▷ w ≫
          (α_ (a ⟶[V] b) y w).hom)) ≫
        (α_ _ _ _).inv ≫ ((leftDualTensorIso y v).inv ▷ _) := by
  apply uncurry_injective (A := y ⊗ v)
  change uncurry (curry ((α_ y v ((ᘁv : V) ⊗ ((a ⟶[V] b) ⊗ w))).hom ≫
    (y ◁ (ihom.ev v).app ((a ⟶[V] b) ⊗ w)) ≫ (α_ y (a ⟶[V] b) w).inv ≫
    ((β_ (a ⟶[V] b) y).inv ▷ w) ≫ (α_ (a ⟶[V] b) y w).hom)) = _
  rw [uncurry_curry, rigid_ev_app]
  erw [rigid_uncurry]
  exact (coevaluation_nestedEvaluation y v _ _).symm.trans
    (uncurry_leftDualTensorIso_inv y v _).symm

/-- The braiding isomorphism `y (C w) ≅ C (y w)`, i.e. `β⁻¹_{y, C} id_w` up to associators. -/
@[expose]
noncomputable def twistIso (y X w : V) : y ⊗ (X ⊗ w) ≅ X ⊗ (y ⊗ w) :=
  (α_ y X w).symm ≪≫ whiskerRightIso (β_ X y).symm w ≪≫ α_ X y w

omit [LeftRigidCategory V] in
lemma twistIso_hom (y X w : V) :
    (twistIso y X w).hom = (α_ y X w).inv ≫ (β_ X y).inv ▷ w ≫ (α_ X y w).hom := by
  simp [twistIso]

omit [LeftRigidCategory V] in
lemma twistIso_inv (y X w : V) :
    (twistIso y X w).inv = (α_ X y w).inv ≫ (β_ X y).hom ▷ w ≫ (α_ y X w).hom := by
  simp [twistIso]

/-- The hom-object isomorphism `C̄((a ◀ u v) → (c ◀ w)) ≅ C̄((a ◀ v) → (c ◀ u* w))`. -/
@[expose]
noncomputable def twistHomIso (u : V) (x z : Completion V C) :
    ((completionTwist u).obj x ⟶[V] z) ≅ (x ⟶[V] (completionTwist (ᘁu : V)).obj z) where
  hom := ((leftDualTensorIso u x.act).hom ▷ ((x.obj ⟶[V] z.obj) ⊗ z.act)) ≫ (α_ _ _ _).hom ≫
    (ᘁx.act : V) ◁ (twistIso (ᘁu : V) (x.obj ⟶[V] z.obj) z.act).hom
  inv := (ᘁx.act : V) ◁ (twistIso (ᘁu : V) (x.obj ⟶[V] z.obj) z.act).inv ≫ (α_ _ _ _).inv ≫
    ((leftDualTensorIso u x.act).inv ▷ ((x.obj ⟶[V] z.obj) ⊗ z.act))
  hom_inv_id := by
    change (((leftDualTensorIso u x.act).hom ▷ ((x.obj ⟶[V] z.obj) ⊗ z.act)) ≫
      (α_ _ _ _).hom ≫ (ᘁx.act : V) ◁ (twistIso (ᘁu : V) (x.obj ⟶[V] z.obj) z.act).hom) ≫
      ((ᘁx.act : V) ◁ (twistIso (ᘁu : V) (x.obj ⟶[V] z.obj) z.act).inv ≫ (α_ _ _ _).inv ≫
      ((leftDualTensorIso u x.act).inv ▷ ((x.obj ⟶[V] z.obj) ⊗ z.act))) =
        𝟙 ((ᘁ(u ⊗ x.act) : V) ⊗ ((x.obj ⟶[V] z.obj) ⊗ z.act))
    simp
  inv_hom_id := by
    change ((ᘁx.act : V) ◁ (twistIso (ᘁu : V) (x.obj ⟶[V] z.obj) z.act).inv ≫
      (α_ _ _ _).inv ≫ ((leftDualTensorIso u x.act).inv ▷ ((x.obj ⟶[V] z.obj) ⊗ z.act))) ≫
      (((leftDualTensorIso u x.act).hom ▷ ((x.obj ⟶[V] z.obj) ⊗ z.act)) ≫ (α_ _ _ _).hom ≫
      (ᘁx.act : V) ◁ (twistIso (ᘁu : V) (x.obj ⟶[V] z.obj) z.act).hom) =
        𝟙 ((ᘁx.act : V) ⊗ ((x.obj ⟶[V] z.obj) ⊗ ((ᘁu : V) ⊗ z.act)))
    simp

lemma twistHomIso_inv_eq (u : V) (x z : Completion V C) :
    (twistHomIso u x z).inv =
      (ᘁx.act : V) ◁ (twistIso (ᘁu : V) (x.obj ⟶[V] z.obj) z.act).inv ≫ (α_ _ _ _).inv ≫
        ((leftDualTensorIso u x.act).inv ▷ ((x.obj ⟶[V] z.obj) ⊗ z.act)) := by
  rfl

lemma twistHomIso_hom_eq (u : V) (x z : Completion V C) :
    (twistHomIso u x z).hom =
      ((leftDualTensorIso u x.act).hom ▷ ((x.obj ⟶[V] z.obj) ⊗ z.act)) ≫ (α_ _ _ _).hom ≫
        (ᘁx.act : V) ◁ (twistIso (ᘁu : V) (x.obj ⟶[V] z.obj) z.act).hom := by
  rfl

lemma uncurry_twistHomIso_inv (u : V) (x z : Completion V C) :
    uncurry (A := u ⊗ x.act) (twistHomIso u x z).inv =
      (α_ u x.act _).hom ≫ u ◁ (ihom.ev x.act).app ((x.obj ⟶[V] z.obj) ⊗ ((ᘁu : V) ⊗ z.act)) ≫
        u ◁ (twistIso (ᘁu : V) (x.obj ⟶[V] z.obj) z.act).inv ≫ (α_ u (ᘁu : V) _).inv ≫
        ε_ (ᘁu : V) u ▷ _ ≫ (λ_ _).hom := by
  rw [rigid_ev_app, twistHomIso_inv_eq]
  erw [rigid_uncurry]
  exact uncurry_dualTensor_whisker u x.act (twistIso (ᘁu : V) (x.obj ⟶[V] z.obj) z.act).inv

/-- The `V`-adjunction `(- ◀ (u ⊗ -)) ⊣_V (- ◀ (u* ⊗ -))` on `C̄` given by `twistHomIso`. -/
@[expose]
noncomputable def completionTwistVAdj (u : V) :
    VAdjunction (completionTwist (C := C) u) (completionTwist (ᘁu : V)) where
  homIso := twistHomIso u
  naturality_left x x' z := by
    apply uncurry_injective (A := u ⊗ x.act)
    refine (uncurry_natural_left (A := u ⊗ x.act) (eComp V x x' _)
      (twistHomIso u x z).inv).trans (Eq.trans ?_ (uncurry_tensorHom_eComp_completion
        ((completionTwist u).obj x) ((completionTwist u).obj x') z
        ((completionTwist u).map x x') (twistHomIso u x' z).inv).symm)
    erw [uncurry_twistHomIso_inv, uncurry_twistHomIso_inv, uncurry_curry,
      associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, ← uncurry_eq,
      uncurry_eComp_completion, twistIso_inv, twistIso_inv]
    exact twist_adj_left_aux u _ _ _
  naturality_right x z z' := by
    refine (Iso.eq_comp_inv (twistHomIso u x z')).mp ?_
    apply uncurry_injective (A := u ⊗ x.act)
    refine Eq.trans ?_ (uncurry_natural_left (A := u ⊗ x.act) _ (twistHomIso u x z').inv).symm
    erw [uncurry_eComp_completion, uncurry_twistHomIso_inv, associator_naturality_right_assoc,
      ← whiskerLeft_comp_assoc, ← uncurry_eq, uncurry_tensorHom_eComp_completion, uncurry_curry,
      uncurry_eq, twistHomIso_hom_eq, rigid_ev_app, rigid_ev_app, rigid_ev_app, twistIso_hom,
      twistIso_inv]
    exact twist_adj_right_aux u x.act _ _

end RigidTwist

section InternalHom

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V]
  [LeftRigidCategory V]
variable {C : Type uC} [EnrichedCategory V C] [VMonoidalCategory V C]

attribute [local instance] monoidalClosedOfLeftRigidCategory
attribute [local instance] MonoidalClosed.enrichedCategorySelf

/-- Definition 8.9: the `V`-functor `[a ◀ u, -] : C̄ → C̄` built from a `V`-functor
`R = [a, -] : C → C`, with `[a ◀ u, c ◀ w] = [a, c] ◀ u* w`. -/
@[expose]
noncomputable def completionInternalHom (R : EnrichedFunctor V C C) (u : V) :
    EnrichedFunctor V (Completion V C) (Completion V C) :=
  (completionMap R).comp V (completionTwist (ᘁu : V))

omit [VMonoidalCategory V C] in
lemma completionInternalHom_obj (R : EnrichedFunctor V C C) (u : V) (c : C) (w : V) :
    (completionInternalHom R u).obj (Completion.mk c w) = Completion.mk (R.obj c) ((ᘁu : V) ⊗ w) :=
  rfl

omit [VMonoidalCategory V C] in
lemma completionInternalHom_map_eq (R : EnrichedFunctor V C C) (u : V) (b c : C) (v w : V) :
    ((completionInternalHom R u).map (Completion.mk b v) (Completion.mk c w) :
        (ᘁv : V) ⊗ ((b ⟶[V] c) ⊗ w) ⟶
          (ᘁ((ᘁu : V) ⊗ v) : V) ⊗ ((R.obj b ⟶[V] R.obj c) ⊗ ((ᘁu : V) ⊗ w))) =
      (ᘁv : V) ◁ (R.map b c ▷ w ≫ (λ_ _).inv ≫ η_ (ᘁᘁu : V) (ᘁu : V) ▷ _ ≫ (α_ _ _ _).hom ≫
        (ᘁᘁu : V) ◁ ((α_ (ᘁu : V) (R.obj b ⟶[V] R.obj c) w).inv ≫
          (β_ (R.obj b ⟶[V] R.obj c) (ᘁu : V)).inv ▷ w ≫
          (α_ (R.obj b ⟶[V] R.obj c) (ᘁu : V) w).hom)) ≫
        (α_ _ _ _).inv ≫ ((leftDualTensorIso (ᘁu : V) v).inv ▷ _) := by
  change (ᘁv : V) ◁ (R.map b c ▷ w) ≫ (completionTwist (ᘁu : V)).map
    (Completion.mk (R.obj b) v) (Completion.mk (R.obj c) w) = _
  rw [completionTwist_map_eq]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rfl

lemma vTensorLeft_completion_map_eq_twist (a : C) (u : V) (x y : Completion V C) :
    (vTensorLeft V (Completion.mk a u)).map x y =
      ((completionTwist u).comp V (completionMap (vTensorLeft V a))).map x y := by
  change _ = (completionTwist u).map x y ≫
    (ᘁ(u ⊗ x.act) : V) ◁ ((vTensorLeft V a).map x.obj y.obj ▷ (u ⊗ y.act))
  erw [completion_vTensorLeft_map_eq a x.obj y.obj u x.act y.act]
  erw [completionTwist_map_eq u x.obj y.obj x.act y.act]
  exact whisker_exchange_aux (V := V) _ _ _ _ _ _ _ _

/-- Proposition 8.10: `(a ◀ u) ⊗ - ⊣_V [a ◀ u, -]`, given `(a ⊗ -) ⊣_V [a, -]`. Its
hom-object isomorphisms are the paper's `θ̄` (see `completionInternalHomVAdj_homIso_hom`). -/
@[expose]
noncomputable def completionInternalHomVAdj {a : C} {R : EnrichedFunctor V C C}
    (adjR : VAdjunction (vTensorLeft V a) R) (u : V) :
    VAdjunction (vTensorLeft V (Completion.mk a u)) (completionInternalHom R u) where
  homIso x z := (vAdjunctionComp (completionTwistVAdj u) (completionMapVAdj adjR)).homIso x z
  naturality_left x x' z := by
    rw [vTensorLeft_completion_map_eq_twist]
    exact (vAdjunctionComp (completionTwistVAdj u) (completionMapVAdj adjR)).naturality_left
      x x' z
  naturality_right x z z' :=
    (vAdjunctionComp (completionTwistVAdj u) (completionMapVAdj adjR)).naturality_right x z z'

/-- Proposition 8.10: the hom-object isomorphism of `completionInternalHomVAdj` is the paper's
`θ̄_{b ◀ v, c ◀ w} = id_{v*} [β⁻¹_{u*, C(ab → c)} ∘ (θ_{b, c} id_{u*})] id_w`, after identifying
`(u v)* ≅ v* u*` via `leftDualTensorIso`. -/
lemma completionInternalHomVAdj_homIso_hom {a : C} {R : EnrichedFunctor V C C}
    (adjR : VAdjunction (vTensorLeft V a) R) (u : V) (b c : C) (v w : V) :
    ((leftDualTensorIso u v).inv ▷ (((vTensorLeft V a).obj b ⟶[V] c) ⊗ w)) ≫
        ((completionInternalHomVAdj adjR u).homIso (Completion.mk b v)
          (Completion.mk c w)).hom =
      (α_ (ᘁv : V) (ᘁu : V) _).hom ≫ (ᘁv : V) ◁ ((α_ (ᘁu : V) _ w).inv ≫
        (β_ ((vTensorLeft V a).obj b ⟶[V] c) (ᘁu : V)).inv ▷ w ≫ (α_ _ (ᘁu : V) w).hom ≫
        (adjR.homIso b c).hom ▷ ((ᘁu : V) ⊗ w)) := by
  change ((leftDualTensorIso u v).inv ▷ (((vTensorLeft V a).obj b ⟶[V] c) ⊗ w)) ≫
      (ᘁ(u ⊗ v) : V) ◁ ((adjR.homIso b c).hom ⊗ₘ 𝟙 w) ≫
      (leftDualTensorIso u v).hom ▷ ((b ⟶[V] R.obj c) ⊗ w) ≫ (α_ _ _ _).hom ≫
      (ᘁv : V) ◁ (twistIso (ᘁu : V) (b ⟶[V] R.obj c) w).hom = _
  rw [twistIso_hom]
  exact thetaBar_aux (leftDualTensorIso u v) (adjR.homIso b c).hom

/-- Proposition 8.10 via the explicit `V`-adjunction: if `V` is left rigid and `C` is closed,
then every `(a ◀ u) ⊗ -` on `C̄` has the right `V`-adjoint `[a ◀ u, -]`, so `C̄` is closed. -/
theorem completion_isClosedVMonoidal_of_leftRigid_explicit (hC : IsClosedVMonoidal V C) :
    IsClosedVMonoidal V (Completion V C) := by
  intro x
  obtain ⟨R, ⟨adjR⟩⟩ := hC x.obj
  exact ⟨completionInternalHom R x.act, ⟨completionInternalHomVAdj adjR x.act⟩⟩

end InternalHom

end

end Papers.arxiv_1809_09782
