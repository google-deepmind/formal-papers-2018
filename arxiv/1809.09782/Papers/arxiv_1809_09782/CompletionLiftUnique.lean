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
# Uniqueness of the lift to the completion (Theorem 5.7)

This file proves the uniqueness assertion of Theorem 5.7 (`thm:LiftToCBar`) of
Morrison–Penneys–Plavnik, "Completion for braided enriched monoidal categories"
(arXiv:1809.09782): for a `V`-functor `F : C → D` into a tensored `V`-category, the lift
`(F̄, σ^{F̄})` (`liftToCompletion`, `inclusionCompLiftIso`) is unique up to unique compatible
`V`-natural isomorphism (`liftToCompletion_unique`).

Following the proof in the paper (due to Richard Garner), the comparison `τ : F̄ ⇒ G` has
component `τ_{a ◀ u} = (σ^G_a ◁ u) ≫ μ^G_{a ◀ 1_V, u}` up to the canonical isomorphism
`a ◀ (1_V ⊗ u) ≅ a ◀ u` (`homOf_liftComparison_app`). Its `V`-naturality reduces, by taking
mates, to two identities in `C̄` (`unitArrow_tensor_eComp`, `inclusion_tensor_unitArrow_eComp`,
the identity `eq:UsefulFormulaForEpsilonV` of the paper) and the `V`-naturality of `σ^G`.
Compatibility with the laxitors is automatic for `V`-natural transformations
(`enrichedLaxitor_natTrans`).
-/

namespace Papers.arxiv_1809_09782

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.EnrichedCategory
open CategoryTheory.MonoidalClosed OplaxRightModule

universe vV uV uC uD

public section

section Density

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [MonoidalClosed V]

attribute [local instance] MonoidalClosed.enrichedCategorySelf

variable {C : Type uC} [EnrichedCategory V C]

/-- Uncurrying the first factor of a tensor product of morphisms. -/
lemma whiskerLeft_tensorHom_ev {A X Y Y' Z : V} (f : X ⟶ (ihom A).obj Z) (g : Y ⟶ Y') :
    A ◁ (f ⊗ₘ g) ≫ (α_ A _ Y').inv ≫ (ihom.ev A).app Z ▷ Y' =
      (α_ A X Y).inv ≫ (uncurry f ⊗ₘ g) := by
  rw [uncurry_eq, tensorHom_def, tensorHom_def, whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_right_assoc, whisker_exchange, associator_inv_naturality_middle_assoc,
    comp_whiskerRight_assoc]
  rfl

/-- `ψ_{a,b,v} : C(a → b) ⊗ v ≅ C̄(a ◀ 1_V → b ◀ v)`. -/
noncomputable def completionInclHomIso (a b : C) (v : V) :
    (a ⟶[V] b) ⊗ v ≅ ((inclusionVFunctor V C).obj a ⟶[V] (Completion.mk b v : Completion V C)) :=
  ihomUnitIso ((a ⟶[V] b) ⊗ v)

/-- The arrow `u ⟶ C̄(a ◀ 1_V → a ◀ u)`. -/
noncomputable def completionUnitArrow (a : C) (u : V) :
    u ⟶ ((inclusionVFunctor V C).obj a ⟶[V] (Completion.mk a u : Completion V C)) :=
  (λ_ u).inv ≫ eId V a ▷ u ≫ (completionInclHomIso a a u).hom

lemma inclusion_tensor_unitArrow_eComp (a b : C) (v : V) :
    ((inclusionVFunctor V C).map a b ⊗ₘ completionUnitArrow b v) ≫
      eComp V ((inclusionVFunctor V C).obj a) ((inclusionVFunctor V C).obj b)
        (Completion.mk b v) =
      (completionInclHomIso a b v).hom := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_eComp_completion]
  let X := a ⟶[V] b
  let Bb := b ⟶[V] b
  let H1 := (ihom (𝟙_ V)).obj (X ⊗ 𝟙_ V)
  let H2 := (ihom (𝟙_ V)).obj (Bb ⊗ v)
  let I : X ⟶ H1 := curry ((λ_ X).hom ≫ (ρ_ X).inv)
  let η' : v ⟶ H2 := (λ_ v).inv ≫ eId V b ▷ v ≫ curry (λ_ (Bb ⊗ v)).hom
  change 𝟙_ V ◁ (I ⊗ₘ η') ≫ (α_ (𝟙_ V) H1 H2).inv ≫ (ihom.ev (𝟙_ V)).app (X ⊗ 𝟙_ V) ▷ H2 ≫
      (α_ X (𝟙_ V) H2).hom ≫ X ◁ (ihom.ev (𝟙_ V)).app (Bb ⊗ v) ≫ (α_ X Bb v).inv ≫
      eComp V a b b ▷ v = uncurry (curry (λ_ (X ⊗ v)).hom)
  rw [reassoc_of% whiskerLeft_tensorHom_ev, uncurry_curry, uncurry_curry]
  have hη : 𝟙_ V ◁ η' ≫ (ihom.ev (𝟙_ V)).app (Bb ⊗ v) = eId V b ▷ v := by
    rw [← uncurry_eq]
    simp only [η', uncurry_natural_left, uncurry_curry, leftUnitor_naturality]
    have hc : 𝟙_ V ◁ (λ_ v).inv ≫ (λ_ (𝟙_ V ⊗ v)).hom = 𝟙 _ := by monoidal
    rw [reassoc_of% hc]
  rw [tensorHom_def, Category.assoc, associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    hη, associator_inv_naturality_middle_assoc, ← comp_whiskerRight]
  have hj : X ◁ eId V b ≫ eComp V a b b = (ρ_ X).hom := by
    rw [← Category.comp_id (ρ_ _).hom, ← Iso.inv_comp_eq, e_comp_id]
  rw [hj]
  monoidal

lemma uncurry_completionUnitArrow (a : C) (u : V) :
    uncurry (completionUnitArrow (V := V) a u :
        u ⟶ (ihom (𝟙_ V)).obj ((a ⟶[V] a) ⊗ u)) = eId V a ▷ u := by
  change uncurry ((λ_ u).inv ≫ eId V a ▷ u ≫ curry (λ_ ((a ⟶[V] a) ⊗ u)).hom) = _
  simp only [uncurry_natural_left, uncurry_curry, leftUnitor_naturality]
  have hc : 𝟙_ V ◁ (λ_ u).inv ≫ (λ_ (𝟙_ V ⊗ u)).hom = 𝟙 _ := by monoidal
  rw [reassoc_of% hc]

lemma unitArrow_tensor_eComp (a : C) (u : V) (y : Completion V C) :
    (completionUnitArrow a u ⊗ₘ 𝟙 ((Completion.mk a u : Completion V C) ⟶[V] y)) ≫
      eComp V ((inclusionVFunctor V C).obj a) (Completion.mk a u) y =
      (ihom.ev u).app ((a ⟶[V] y.obj) ⊗ y.act) ≫ (completionInclHomIso a y.obj y.act).hom := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_eComp_completion]
  let Aa := a ⟶[V] a
  let X := a ⟶[V] y.obj
  let H1 := (ihom (𝟙_ V)).obj (Aa ⊗ u)
  let H := (ihom u).obj (X ⊗ y.act)
  let η' : u ⟶ H1 := completionUnitArrow a u
  change 𝟙_ V ◁ (η' ⊗ₘ 𝟙 H) ≫ (α_ (𝟙_ V) H1 H).inv ≫ (ihom.ev (𝟙_ V)).app (Aa ⊗ u) ▷ H ≫
      (α_ Aa u H).hom ≫ Aa ◁ (ihom.ev u).app (X ⊗ y.act) ≫ (α_ Aa X y.act).inv ≫
      eComp V a a y.obj ▷ y.act =
    uncurry ((ihom.ev u).app (X ⊗ y.act) ≫ curry (λ_ (X ⊗ y.act)).hom)
  have hη : uncurry η' = eId V a ▷ u := uncurry_completionUnitArrow a u
  rw [reassoc_of% whiskerLeft_tensorHom_ev, hη, uncurry_natural_left,
    uncurry_curry, tensorHom_id, associator_naturality_left_assoc, ← whisker_exchange_assoc]
  dsimp only [Functor.id_obj]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight]
  have hj : eId V a ▷ X ≫ eComp V a a y.obj = (λ_ X).hom := by
    rw [← Category.comp_id (λ_ _).hom, ← Iso.inv_comp_eq, e_id_comp]
  rw [hj]
  monoidal

lemma completionUnitArrow_unit (a : C) :
    completionUnitArrow (V := V) a (𝟙_ V) = eId V ((inclusionVFunctor V C).obj a) := by
  apply uncurry_injective
  refine (uncurry_completionUnitArrow a (𝟙_ V)).trans ?_
  change _ = uncurry (curry' ((λ_ (𝟙_ V)).inv ≫ eId V a ▷ 𝟙_ V))
  rw [MonoidalClosed.curry', uncurry_curry, unitors_inv_equal, Iso.hom_inv_id_assoc]

/-- `u ⟶ C̄(a ◀ 1_V → a ◀ u)` is the unit `η^{C̄}_{a ◀ 1_V, u}` followed by the canonical
isomorphism `a ◀ (1_V ⊗ u) ≅ a ◀ u`. -/
lemma completionUnitArrow_eq_adjUnit (a : C) (u : V) :
    completionUnitArrow (V := V) a u =
      adjUnit completionLeftAdj ((inclusionVFunctor V C).obj a) u ≫
        ePostComp (V := V) ((inclusionVFunctor V C).obj a)
          (ForgetEnrichment.homTo V
            (completionMkHom (𝟙 (ForgetEnrichment.of V a)) (λ_ u).hom)) := by
  apply uncurry_injective
  refine (uncurry_completionUnitArrow a u).trans ?_
  rw [uncurry_natural_left]
  erw [uncurry_ePostComp_completionMkHom]
  erw [← Category.assoc, ← uncurry_eq, adjUnit_completionLeftAdj, uncurry_curry]
  change eId V a ▷ u = ((λ_ (𝟙_ V ⊗ u)).inv ≫ eId V a ▷ (𝟙_ V ⊗ u)) ≫
    (ePostComp (V := V) a (ForgetEnrichment.homTo V (𝟙 (ForgetEnrichment.of V a))) ⊗ₘ (λ_ u).hom)
  have h0 : ForgetEnrichment.homTo V (𝟙 (ForgetEnrichment.of V a)) = eId V a :=
    ForgetEnrichment.homTo_id V _
  rw [h0, ePostComp_eId, id_tensorHom, Category.assoc, ← whisker_exchange]
  monoidal

end Density

section LiftUnique

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [MonoidalClosed V]

attribute [local instance] MonoidalClosed.enrichedCategorySelf

variable {C : Type uC} [EnrichedCategory V C] {D : Type uD} [EnrichedCategory V D]

omit [MonoidalClosed V] in
/-- Pushing a pair of `V`-functor actions through composition. -/
lemma tensor_map_ePreComp_eComp {E : Type uC} [EnrichedCategory V E]
    (G : EnrichedFunctor V E D) {P Q : V} {d : D} {x y z : E}
    (p : P ⟶ (x ⟶[V] y)) (q : Q ⟶ (y ⟶[V] z)) (f : 𝟙_ V ⟶ (d ⟶[V] G.obj x)) :
    ((p ≫ G.map x y ≫ ePreComp (V := V) f (G.obj y)) ⊗ₘ (q ≫ G.map y z)) ≫
        eComp V d (G.obj y) (G.obj z) =
      (p ⊗ₘ q) ≫ eComp V x y z ≫ G.map x z ≫ ePreComp (V := V) f (G.obj z) := by
  have h : (p ≫ G.map x y ≫ ePreComp (V := V) f (G.obj y)) ⊗ₘ (q ≫ G.map y z) =
      (p ⊗ₘ q) ≫ (G.map x y ⊗ₘ G.map y z) ≫ (ePreComp (V := V) f (G.obj y) ▷ _) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [h, Category.assoc, Category.assoc, ← eComp_ePreComp, ← G.map_comp_assoc]

variable (LV_D : D → EnrichedFunctor V V D)
  (vadj_D : ∀ d : D, VAdjunction (LV_D d) (vRepFunctor V D d))

variable (F : EnrichedFunctor V C D) {G : EnrichedFunctor V (Completion V C) D}

/-- The arrow `u ⟶ D(F a → G (a ◀ u))` whose mate is the comparison `τ_{a ◀ u}`, built from a
family `s_a : 1_V ⟶ D(F a → G(a ◀ 1_V))` (the components of `σ^G`). -/
noncomputable def liftComparisonArrow
    (s : ∀ a : C, 𝟙_ V ⟶ (F.obj a ⟶[V] G.obj ((inclusionVFunctor V C).obj a)))
    (x : Completion V C) : x.act ⟶ (F.obj x.obj ⟶[V] G.obj x) :=
  completionUnitArrow x.obj x.act ≫
    G.map ((inclusionVFunctor V C).obj x.obj) x ≫ ePreComp (V := V) (s x.obj) (G.obj x)

lemma liftComparisonArrow_def
    (s : ∀ a : C, 𝟙_ V ⟶ (F.obj a ⟶[V] G.obj ((inclusionVFunctor V C).obj a)))
    (x : Completion V C) :
    liftComparisonArrow F s x = completionUnitArrow x.obj x.act ≫
      G.map ((inclusionVFunctor V C).obj x.obj) x ≫ ePreComp (V := V) (s x.obj) (G.obj x) := by
  rw [liftComparisonArrow]

lemma tensor_liftComparisonArrow_eComp
    (s : ∀ a : C, 𝟙_ V ⟶ (F.obj a ⟶[V] G.obj ((inclusionVFunctor V C).obj a)))
    (hs : ∀ a b : C, F.map a b ≫ ePostComp (V := V) (F.obj a) (s b) =
      (inclusionVFunctor V C).map a b ≫ G.map _ _ ≫ ePreComp (V := V) (s a) _)
    (a : C) (y : Completion V C) :
    (F.map a y.obj ⊗ₘ liftComparisonArrow F s y) ≫
        eComp V (F.obj a) (F.obj y.obj) (G.obj y) =
      (completionInclHomIso a y.obj y.act).hom ≫
        G.map ((inclusionVFunctor V C).obj a) y ≫ ePreComp (V := V) (s a) (G.obj y) := by
  dsimp only [liftComparisonArrow]
  rw [← Category.assoc (completionUnitArrow y.obj y.act), tensorHom_ePreComp_eComp, hs,
    tensor_map_ePreComp_eComp,
    reassoc_of% inclusion_tensor_unitArrow_eComp]

omit [MonoidalClosed V] in
lemma tensor_ePostComp_eComp {P Q : V} {a b c d : D} (p : P ⟶ (a ⟶[V] b)) (q : Q ⟶ (b ⟶[V] c))
    (g : 𝟙_ V ⟶ (c ⟶[V] d)) :
    (p ⊗ₘ (q ≫ ePostComp (V := V) b g)) ≫ eComp V a b d =
      (p ⊗ₘ q) ≫ eComp V a b c ≫ ePostComp (V := V) a g := by
  rw [eComp_ePostComp, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]

/-- Maps into `D(L^a(u) → b)` are determined by their composite with the unit `η_{a,u}`. -/
lemma vadjUnit_tensor_eComp_cancel (a b : D) (u : V) {Z : V}
    (f₁ f₂ : Z ⟶ ((LV_D a).obj u ⟶[V] b))
    (h : (vadjUnit vadj_D a u ⊗ₘ f₁) ≫ eComp V a ((LV_D a).obj u) b =
      (vadjUnit vadj_D a u ⊗ₘ f₂) ≫ eComp V a ((LV_D a).obj u) b) : f₁ = f₂ := by
  rw [adjUnit_tensor_comp_eq_uncurry_homIso, adjUnit_tensor_comp_eq_uncurry_homIso] at h
  exact (cancel_mono _).1 (uncurry_injective h)

/-- The comparison `V`-natural transformation `τ : F̄ ⇒ G` of Theorem 5.7, whose component at
`a ◀ u` is the mate of `liftComparisonArrow`. -/
noncomputable def liftComparison
    (s : ∀ a : C, 𝟙_ V ⟶ (F.obj a ⟶[V] G.obj ((inclusionVFunctor V C).obj a)))
    (hs : ∀ a b : C, F.map a b ≫ ePostComp (V := V) (F.obj a) (s b) =
      (inclusionVFunctor V C).map a b ≫ G.map _ _ ≫ ePreComp (V := V) (s a) _) :
    VNatTrans (liftToCompletion LV_D vadj_D F) G where
  app x := ForgetEnrichment.homTo V
    (adjMateSymm (fun d => underlyingAdjOfVRepVAdj (vadj_D d)) (a := F.obj x.obj) (v := x.act)
      (b := ForgetEnrichment.of V (G.obj x)) (liftComparisonArrow F s x))
  naturality x y := by
    apply vadjUnit_tensor_eComp_cancel LV_D vadj_D (F.obj x.obj) (G.obj y) x.act
    have hmate : ∀ z : Completion V C, vadjUnit vadj_D (F.obj z.obj) z.act ≫
        ePostComp (V := V) (F.obj z.obj) (ForgetEnrichment.homTo V
          (adjMateSymm (fun d => underlyingAdjOfVRepVAdj (vadj_D d)) (a := F.obj z.obj)
            (v := z.act) (b := ForgetEnrichment.of V (G.obj z)) (liftComparisonArrow F s z))) =
        liftComparisonArrow F s z := fun z =>
      adjUnit_ePostComp_adjMateSymm (fun d => underlyingAdjOfVRepVAdj (vadj_D d)) _
    erw [tensor_ePostComp_eComp, tensorHom_ePreComp_eComp, hmate]
    have hF : (vadjUnit vadj_D (F.obj x.obj) x.act ⊗ₘ (liftToCompletion LV_D vadj_D F).map x y) ≫
        eComp V (F.obj x.obj) ((LV_D (F.obj x.obj)).obj x.act) ((LV_D (F.obj y.obj)).obj y.act) =
        (ihom.ev x.act).app _ ≫ (F.map x.obj y.obj ⊗ₘ vadjUnit vadj_D (F.obj y.obj) y.act) ≫
          eComp V _ _ _ := by
      refine (adjUnit_tensor_comp_eq_uncurry_homIso LV_D vadj_D (F.obj x.obj)
        ((LV_D (F.obj y.obj)).obj y.act) x.act (x ⟶[V] y)
        ((liftToCompletion LV_D vadj_D F).map x y)).trans ?_
      dsimp only [liftToCompletion, vadjHomIso]
      simp only [Category.assoc]
      erw [Iso.inv_hom_id, Category.comp_id, uncurry_ihom_map]
    rw [← Category.assoc]
    erw [hF]
    erw [Category.assoc, Category.assoc]
    erw [← tensor_ePostComp_eComp, hmate, tensor_liftComparisonArrow_eComp F s hs]
    dsimp only [liftComparisonArrow]
    rw [← Category.id_comp (G.map x y), tensor_map_ePreComp_eComp,
      reassoc_of% unitArrow_tensor_eComp]

omit [MonoidalClosed V] in
lemma comp_ePreComp_eq {P : V} {a b c : D} (f : P ⟶ (b ⟶[V] c)) (e : 𝟙_ V ⟶ (a ⟶[V] b)) :
    f ≫ ePreComp (V := V) e c = (λ_ P).inv ≫ (e ⊗ₘ f) ≫ eComp V a b c := by
  rw [ePreComp, leftUnitor_inv_naturality_assoc, tensorHom_def', Category.assoc]

/-- `θ_{F a, u}` applied to `F̄_{a ◀ u → b ◀ v}` is `[u, (F_{a → b} ⊗ η_{F b, v}) ≫ ∘]`. -/
lemma liftToCompletion_map_comp_homIso (x y : Completion V C) :
    (liftToCompletion LV_D vadj_D F).map x y ≫
        (vadjHomIso vadj_D (F.obj x.obj) ((LV_D (F.obj y.obj)).obj y.act) x.act).hom =
      (ihom x.act).map ((F.map x.obj y.obj ⊗ₘ vadjUnit vadj_D (F.obj y.obj) y.act) ≫
        eComp V (F.obj x.obj) (F.obj y.obj) ((LV_D (F.obj y.obj)).obj y.act)) := by
  dsimp only [liftToCompletion]
  simp only [Category.assoc]
  erw [Iso.inv_hom_id, Category.comp_id]

/-- The mate of `liftComparison` at `a ◀ u` is `liftComparisonArrow`. -/
lemma vadjUnit_ePostComp_liftComparison
    (s : ∀ a : C, 𝟙_ V ⟶ (F.obj a ⟶[V] G.obj ((inclusionVFunctor V C).obj a)))
    (hs : ∀ a b : C, F.map a b ≫ ePostComp (V := V) (F.obj a) (s b) =
      (inclusionVFunctor V C).map a b ≫ G.map _ _ ≫ ePreComp (V := V) (s a) _)
    (x : Completion V C) :
    vadjUnit vadj_D (F.obj x.obj) x.act ≫
        ePostComp (V := V) (F.obj x.obj) ((liftComparison LV_D vadj_D F s hs).app x) =
      liftComparisonArrow F s x :=
  adjUnit_ePostComp_adjMateSymm (fun d => underlyingAdjOfVRepVAdj (vadj_D d)) _

/-- The `V`-functor `F̄` sends the arrow `u ⟶ C̄(a ◀ 1_V → a ◀ u)` to the unit `η_{F a, u}`,
after precomposing with `σ_a = η_{F a, 1_V}`. -/
lemma unitArrow_liftToCompletion_map (a : C) (u : V) :
    completionUnitArrow a u ≫
        (liftToCompletion LV_D vadj_D F).map ((inclusionVFunctor V C).obj a)
          (Completion.mk a u) ≫
        ePreComp (V := V)
          (b := (liftToCompletion LV_D vadj_D F).obj ((inclusionVFunctor V C).obj a))
          (vadjUnit vadj_D (F.obj a) (𝟙_ V))
          ((liftToCompletion LV_D vadj_D F).obj (Completion.mk a u)) =
      vadjUnit vadj_D (F.obj a) u := by
  erw [← Category.assoc, comp_ePreComp_eq]
  erw [adjUnit_tensor_comp_eq_uncurry_homIso, Category.assoc, liftToCompletion_map_comp_homIso,
    uncurry_natural_left, uncurry_ihom_map]
  have hη : (𝟙_ V ◁ completionUnitArrow a u :
      𝟙_ V ⊗ u ⟶ 𝟙_ V ⊗ (ihom (𝟙_ V)).obj ((a ⟶[V] a) ⊗ u)) ≫
      (ihom.ev (𝟙_ V)).app ((a ⟶[V] a) ⊗ u) = eId V a ▷ u := by
    exact (uncurry_eq (completionUnitArrow (V := V) a u :
      u ⟶ (ihom (𝟙_ V)).obj ((a ⟶[V] a) ⊗ u))).symm.trans (uncurry_completionUnitArrow a u)
  change (λ_ u).inv ≫ (𝟙_ V ◁ completionUnitArrow a u :
      𝟙_ V ⊗ u ⟶ 𝟙_ V ⊗ (ihom (𝟙_ V)).obj ((a ⟶[V] a) ⊗ u)) ≫
      (ihom.ev (𝟙_ V)).app ((a ⟶[V] a) ⊗ u) ≫
      (F.map a a ⊗ₘ vadjUnit vadj_D (F.obj a) u) ≫
      eComp V (F.obj a) (F.obj a) ((LV_D (F.obj a)).obj u) = _
  rw [reassoc_of% hη, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, F.map_id, Category.id_comp,
    ← comp_ePreComp_eq, ePreComp_eId, Category.comp_id]

omit [MonoidalClosed V] in
lemma leftUnitor_inv_tensor_eComp {a b c : D} (f : 𝟙_ V ⟶ (a ⟶[V] b)) (g : 𝟙_ V ⟶ (b ⟶[V] c)) :
    (λ_ (𝟙_ V)).inv ≫ (f ⊗ₘ g) ≫ eComp V a b c = f ≫ ePostComp (V := V) a g := by
  rw [ePostComp, unitors_inv_equal, tensorHom_def, Category.assoc,
    ← rightUnitor_inv_naturality_assoc]

/-- `liftComparison` is compatible with `σ^{F̄}` and `σ^G`. -/
lemma liftComparison_compat
    (s : ∀ a : C, 𝟙_ V ⟶ (F.obj a ⟶[V] G.obj ((inclusionVFunctor V C).obj a)))
    (hs : ∀ a b : C, F.map a b ≫ ePostComp (V := V) (F.obj a) (s b) =
      (inclusionVFunctor V C).map a b ≫ G.map _ _ ≫ ePreComp (V := V) (s a) _) (a : C) :
    (λ_ (𝟙_ V)).inv ≫ (vadjUnit vadj_D (F.obj a) (𝟙_ V) ⊗ₘ
        (liftComparison LV_D vadj_D F s hs).app ((inclusionVFunctor V C).obj a)) ≫
        eComp V (F.obj a) ((LV_D (F.obj a)).obj (𝟙_ V)) (G.obj ((inclusionVFunctor V C).obj a)) =
      s a := by
  refine (leftUnitor_inv_tensor_eComp (a := F.obj a) (b := (LV_D (F.obj a)).obj (𝟙_ V))
    (c := G.obj ((inclusionVFunctor V C).obj a)) (vadjUnit vadj_D (F.obj a) (𝟙_ V))
    ((liftComparison LV_D vadj_D F s hs).app ((inclusionVFunctor V C).obj a))).trans ?_
  refine (vadjUnit_ePostComp_liftComparison LV_D vadj_D F s hs
    ((inclusionVFunctor V C).obj a)).trans ?_
  change completionUnitArrow a (𝟙_ V) ≫ G.map _ _ ≫ ePreComp (V := V) (s a) _ = _
  rw [completionUnitArrow_unit]
  exact (G.map_id_assoc ((inclusionVFunctor V C).obj a)
    (ePreComp (V := V) (s a) (G.obj ((inclusionVFunctor V C).obj a)))).trans
    ((comp_ePreComp_eq _ _).trans ((leftUnitor_inv_tensor_eComp _ _).trans
      (by rw [ePostComp_eId, Category.comp_id])))

/-- The component of `liftComparison` at `a ◀ u` is `(s_a ◁ u) ≫ μ^G_{a ◀ 1_V, u} ≫ G(a ◀ λ_u)`. -/
lemma homOf_liftComparison_app
    (s : ∀ a : C, 𝟙_ V ⟶ (F.obj a ⟶[V] G.obj ((inclusionVFunctor V C).obj a)))
    (hs : ∀ a b : C, F.map a b ≫ ePostComp (V := V) (F.obj a) (s b) =
      (inclusionVFunctor V C).map a b ≫ G.map _ _ ≫ ePreComp (V := V) (s a) _) (a : C) (u : V) :
    let L_D := fun d : D => (vhatForgetEquiv V).inverse ⋙ (LV_D d).forget
    let adj_D := fun d : D => underlyingAdjOfVRepVAdj (vadj_D d)
    ForgetEnrichment.homOf V ((liftComparison LV_D vadj_D F s hs).app (Completion.mk a u)) =
      @actWhiskerRight V _ _ (ForgetEnrichment V D) _ (oplaxRightModuleOfAdj L_D adj_D)
          (ForgetEnrichment.of V (F.obj a))
          (ForgetEnrichment.of V (G.obj ((inclusionVFunctor V C).obj a)))
          (ForgetEnrichment.homOf V (s a)) u ≫
        enrichedLaxitor completionLeftFunctor completionLeftAdj L_D adj_D G
          (ForgetEnrichment.of V ((inclusionVFunctor V C).obj a)) u ≫
        G.forget.map (completionMkHom (𝟙 (ForgetEnrichment.of V a)) (λ_ u).hom) := by
  intro L_D adj_D
  apply adjMate_injective adj_D (a := F.obj a) (v := u)
  have hL : adjMate adj_D (a := F.obj a) (v := u)
      (b := ForgetEnrichment.of V (G.obj (Completion.mk a u)))
      (ForgetEnrichment.homOf V ((liftComparison LV_D vadj_D F s hs).app (Completion.mk a u))) =
      liftComparisonArrow F s (Completion.mk a u) :=
    vadjUnit_ePostComp_liftComparison LV_D vadj_D F s hs (Completion.mk a u)
  refine hL.trans ?_
  let Ia := (inclusionVFunctor V C).obj a
  let ℓ := completionMkHom (C := C) (𝟙 (ForgetEnrichment.of V a)) (λ_ u).hom
  have hR : adjMate adj_D (a := F.obj a) (v := u)
      (b := ForgetEnrichment.of V (G.obj (Completion.mk a u)))
      (@actWhiskerRight V _ _ (ForgetEnrichment V D) _ (oplaxRightModuleOfAdj L_D adj_D)
          (ForgetEnrichment.of V (F.obj a)) (ForgetEnrichment.of V (G.obj Ia))
          (ForgetEnrichment.homOf V (s a)) u ≫
        enrichedLaxitor completionLeftFunctor completionLeftAdj L_D adj_D G
          (ForgetEnrichment.of V Ia) u ≫ G.forget.map ℓ) =
      adjUnit completionLeftAdj Ia u ≫ G.map Ia (Completion.mk a (𝟙_ V ⊗ u)) ≫
        ePostComp (V := V) (G.obj Ia) (ForgetEnrichment.homTo V ℓ ≫ G.map _ _) ≫
        ePreComp (V := V) (s a) (G.obj (Completion.mk a u)) := by
    rw [adjMate_comp_right]
    have h1 : adjMate adj_D (a := F.obj a) (v := u) (b := (L_D (G.obj Ia)).obj u)
        (@actWhiskerRight V _ _ (ForgetEnrichment V D) _ (oplaxRightModuleOfAdj L_D adj_D)
          (ForgetEnrichment.of V (F.obj a)) (ForgetEnrichment.of V (G.obj Ia))
          (ForgetEnrichment.homOf V (s a)) u) =
        adjUnit adj_D (G.obj Ia) u ≫ ePreComp (V := V) (s a) _ :=
      adjMate_adjMateSymm adj_D _
    rw [h1, ForgetEnrichment.homTo_comp]
    simp only [Category.assoc]
    rw [ePostComp_comp, ePreComp_ePostComp_assoc, ePreComp_ePostComp, ← Category.assoc,
      ← adjMate_eq, adjMate_enrichedLaxitor, Category.assoc]
    rfl
  refine Eq.trans ?_ hR.symm
  change completionUnitArrow a u ≫ G.map Ia (Completion.mk a u) ≫ ePreComp (V := V) (s a) _ = _
  rw [completionUnitArrow_eq_adjUnit, Category.assoc]
  have h2 : ePostComp (V := V) Ia (ForgetEnrichment.homTo V ℓ) ≫ G.map Ia (Completion.mk a u) ≫
      ePreComp (V := V) (s a) (G.obj (Completion.mk a u)) =
      G.map Ia (Completion.mk a (𝟙_ V ⊗ u)) ≫
        ePostComp (V := V) (G.obj Ia) (ForgetEnrichment.homTo V ℓ ≫ G.map _ _) ≫
        ePreComp (V := V) (s a) _ := by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ ePreComp (V := V) (s a) (G.obj (Completion.mk a u)))
      (ePostComp_comp_enrichedFunctor_map G (ForgetEnrichment.homTo V ℓ))).trans ?_
    exact Category.assoc _ _ _
  exact congrArg (adjUnit completionLeftAdj Ia u ≫ ·) h2

/-- If `G` is tensored and each `s_a` is invertible, then `liftComparison` is invertible. -/
lemma liftComparison_app_isIso
    (s : ∀ a : C, 𝟙_ V ⟶ (F.obj a ⟶[V] G.obj ((inclusionVFunctor V C).obj a)))
    (hs : ∀ a b : C, F.map a b ≫ ePostComp (V := V) (F.obj a) (s b) =
      (inclusionVFunctor V C).map a b ≫ G.map _ _ ≫ ePreComp (V := V) (s a) _)
    (hsIso : ∀ a : C, IsIso (ForgetEnrichment.homOf V (s a)))
    (hG : IsTensoredVFunctor completionLeftFunctor completionLeftAdj
      (fun d : D => (vhatForgetEquiv V).inverse ⋙ (LV_D d).forget)
      (fun d : D => underlyingAdjOfVRepVAdj (vadj_D d)) G)
    (x : Completion V C) :
    IsIso (ForgetEnrichment.homOf V ((liftComparison LV_D vadj_D F s hs).app x)) := by
  obtain ⟨a, u⟩ := x
  rw [homOf_liftComparison_app]
  refine IsIso.comp_isIso' ?_ (IsIso.comp_isIso' (hG _ u)
    (G.forget.mapIso (completionMkIso (Iso.refl (ForgetEnrichment.of V a)) (λ_ u))).isIso_hom)
  exact @isIso_actWhiskerRight V _ _ (ForgetEnrichment V D) _
    (oplaxRightModuleOfAdj (fun d : D => (vhatForgetEquiv V).inverse ⋙ (LV_D d).forget)
      (fun d : D => underlyingAdjOfVRepVAdj (vadj_D d))) _ _ _ (hsIso a) u

/-- Elements of `D(L^a(u) → b)` are determined by their composite with the unit `η_{a,u}`. -/
lemma vadjUnit_ePostComp_cancel (a b : D) (u : V) (e₁ e₂ : 𝟙_ V ⟶ ((LV_D a).obj u ⟶[V] b))
    (h : vadjUnit vadj_D a u ≫ ePostComp (V := V) a e₁ =
      vadjUnit vadj_D a u ≫ ePostComp (V := V) a e₂) : e₁ = e₂ := by
  have h' : ForgetEnrichment.homOf (C := D) V e₁ = ForgetEnrichment.homOf (C := D) V e₂ :=
    adjMate_injective (fun d => underlyingAdjOfVRepVAdj (vadj_D d)) (a := a) (v := u)
      (b := ForgetEnrichment.of V b) h
  simpa using congrArg (ForgetEnrichment.homTo (C := D) V) h'

/-- Uniqueness in Theorem 5.7: any `V`-natural transformation `τ' : F̄ ⇒ G` compatible with
`σ^{F̄}` and `σ^G` is `liftComparison`. -/
lemma liftComparison_unique
    (s : ∀ a : C, 𝟙_ V ⟶ (F.obj a ⟶[V] G.obj ((inclusionVFunctor V C).obj a)))
    (hs : ∀ a b : C, F.map a b ≫ ePostComp (V := V) (F.obj a) (s b) =
      (inclusionVFunctor V C).map a b ≫ G.map _ _ ≫ ePreComp (V := V) (s a) _)
    (τ' : VNatTrans (liftToCompletion LV_D vadj_D F) G)
    (hτ' : ∀ a : C, (λ_ (𝟙_ V)).inv ≫ (vadjUnit vadj_D (F.obj a) (𝟙_ V) ⊗ₘ
        τ'.app ((inclusionVFunctor V C).obj a)) ≫
        eComp V (F.obj a) ((LV_D (F.obj a)).obj (𝟙_ V)) (G.obj ((inclusionVFunctor V C).obj a)) =
      s a) :
    τ' = liftComparison LV_D vadj_D F s hs := by
  ext ⟨a, u⟩
  apply vadjUnit_ePostComp_cancel LV_D vadj_D (F.obj a) (G.obj (Completion.mk a u)) u
  refine Eq.trans ?_
    (vadjUnit_ePostComp_liftComparison LV_D vadj_D F s hs (Completion.mk a u)).symm
  conv_lhs => rw [← unitArrow_liftToCompletion_map LV_D vadj_D F a u]
  change (completionUnitArrow a u ≫
      (liftToCompletion LV_D vadj_D F).map ((inclusionVFunctor V C).obj a) (Completion.mk a u) ≫
      ePreComp (V := V)
        (b := (liftToCompletion LV_D vadj_D F).obj ((inclusionVFunctor V C).obj a))
        (vadjUnit vadj_D (F.obj a) (𝟙_ V))
        ((liftToCompletion LV_D vadj_D F).obj (Completion.mk a u))) ≫
      ePostComp (V := V) (F.obj a) (τ'.app (Completion.mk a u)) = _
  rw [Category.assoc, Category.assoc]
  refine (congrArg (fun k => completionUnitArrow a u ≫
    (liftToCompletion LV_D vadj_D F).map ((inclusionVFunctor V C).obj a) (Completion.mk a u) ≫ k)
    (ePreComp_ePostComp (V := V) (vadjUnit vadj_D (F.obj a) (𝟙_ V))
      (τ'.app (Completion.mk a u)))).trans ?_
  refine (congrArg (fun k => completionUnitArrow a u ≫ k)
    ((τ'.naturality_assoc _ _ _))).trans ?_
  refine (congrArg (fun k => completionUnitArrow a u ≫
    G.map ((inclusionVFunctor V C).obj a) (Completion.mk a u) ≫ k)
    (ePreComp_comp (V := V) (vadjUnit vadj_D (F.obj a) (𝟙_ V))
      (τ'.app ((inclusionVFunctor V C).obj a)) _).symm).trans ?_
  exact (congrArg (fun k => completionUnitArrow a u ≫
    G.map ((inclusionVFunctor V C).obj a) (Completion.mk a u) ≫
      ePreComp (V := V) k (G.obj (Completion.mk a u))) (hτ' a)).trans rfl

lemma inclusionCompLiftIso_hom_app (a : C) :
    (inclusionCompLiftIso LV_D vadj_D F).hom.app a = vadjUnit vadj_D (F.obj a) (𝟙_ V) := by
  rw [inclusionCompLiftIso, VNatIso.ofIsIso_hom]

/-- **Theorem 5.7 (`thm:LiftToCBar`), uniqueness**: for a `V`-functor `F : C → D` into a
tensored `V`-category `D`, the lift `(F̄, σ^{F̄})` of `liftToCompletion` and
`inclusionCompLiftIso` is unique up to unique compatible `V`-natural isomorphism. Given any
tensored `V`-functor `G : C̄ → D` and `V`-natural isomorphism `σ^G : F ≅ I ∘ G`, there is a
`V`-natural isomorphism `τ : F̄ ≅ G` compatible with `σ^{F̄}` and `σ^G`
(`σ^{F̄} ≫ I τ = σ^G`) and with the laxitors `μ^{F̄}` and `μ^G`, and every `V`-natural
transformation `F̄ ⇒ G` with these two compatibilities equals `τ`. -/
theorem liftToCompletion_unique (G : EnrichedFunctor V (Completion V C) D)
    (hG : IsTensoredVFunctor completionLeftFunctor completionLeftAdj
      (fun d : D => (vhatForgetEquiv V).inverse ⋙ (LV_D d).forget)
      (fun d : D => underlyingAdjOfVRepVAdj (vadj_D d)) G)
    (σG : VNatIso F ((inclusionVFunctor V C).comp V G)) :
    let L_D := fun d : D => (vhatForgetEquiv V).inverse ⋙ (LV_D d).forget
    let adj_D := fun d : D => underlyingAdjOfVRepVAdj (vadj_D d)
    let Fbar := liftToCompletion LV_D vadj_D F
    let MuCompat := fun τ : VNatTrans Fbar G => ∀ (c : ForgetEnrichment V (Completion V C)) (v : V),
      @actWhiskerRight V _ _ (ForgetEnrichment V D) _ (oplaxRightModuleOfAdj L_D adj_D)
          (Fbar.forget.obj c) (G.forget.obj c) (τ.forget.app c) v ≫
        enrichedLaxitor completionLeftFunctor completionLeftAdj L_D adj_D G c v =
      enrichedLaxitor completionLeftFunctor completionLeftAdj L_D adj_D Fbar c v ≫
        τ.forget.app ((completionLeftFunctor (ForgetEnrichment.to V c)).obj v)
    ∃ τ : VNatIso Fbar G,
      (inclusionCompLiftIso LV_D vadj_D F).hom.comp
          (τ.hom.whiskerLeft (inclusionVFunctor V C)) = σG.hom ∧
        MuCompat τ.hom ∧
        ∀ τ' : VNatTrans Fbar G,
          (inclusionCompLiftIso LV_D vadj_D F).hom.comp
              (τ'.whiskerLeft (inclusionVFunctor V C)) = σG.hom →
            MuCompat τ' → τ' = τ.hom := by
  intro L_D adj_D Fbar MuCompat
  have hs : ∀ a b : C, F.map a b ≫ ePostComp (V := V) (F.obj a) (σG.hom.app b) =
      (inclusionVFunctor V C).map a b ≫ G.map _ _ ≫ ePreComp (V := V) (σG.hom.app a) _ := by
    intro a b
    have h := σG.hom.naturality a b
    rw [EnrichedFunctor.comp_map] at h
    exact h.trans (Category.assoc _ _ _)
  let τ := liftComparison LV_D vadj_D F (G := G) σG.hom.app hs
  have hτ : ∀ x, IsIso (ForgetEnrichment.homOf V (τ.app x)) :=
    liftComparison_app_isIso LV_D vadj_D F _ hs (fun a => σG.isIso_app a) hG
  refine ⟨VNatIso.ofIsIso τ hτ, ?_, ?_, ?_⟩
  · rw [VNatIso.ofIsIso_hom]
    ext a
    refine Eq.trans ?_ (liftComparison_compat LV_D vadj_D F _ hs a)
    change (λ_ (𝟙_ V)).inv ≫ ((inclusionCompLiftIso LV_D vadj_D F).hom.app a ⊗ₘ τ.app _) ≫
      eComp V _ _ _ = _
    rw [inclusionCompLiftIso_hom_app]
    rfl
  · intro c v
    rw [VNatIso.ofIsIso_hom]
    exact enrichedLaxitor_natTrans completionLeftFunctor completionLeftAdj L_D adj_D τ c v
  · intro τ' h _
    rw [VNatIso.ofIsIso_hom]
    refine liftComparison_unique LV_D vadj_D F _ hs τ' (fun a => ?_)
    refine Eq.trans ?_ (congrArg (fun t => VNatTrans.app t a) h)
    change _ = (λ_ (𝟙_ V)).inv ≫ ((inclusionCompLiftIso LV_D vadj_D F).hom.app a ⊗ₘ τ'.app _) ≫
      eComp V _ _ _
    rw [inclusionCompLiftIso_hom_app]
    rfl

end LiftUnique

end

end Papers.arxiv_1809_09782
