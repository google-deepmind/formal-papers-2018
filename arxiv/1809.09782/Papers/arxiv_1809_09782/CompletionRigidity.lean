module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Morrison, David Penneys, Julia
   Plavnik, "Completion for braided enriched monoidal categories", arXiv:1809.09782,
   https://arxiv.org/abs/1809.09782. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Papers.arxiv_1809_09782.CompletionVCat

import Mathlib.CategoryTheory.Yoneda
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Tactic.TFAE

/-!
# Sections 5.3–5.4: When Tensored `V`-Categories Are Equivalent to Their Completion & Rigidity

This file formalizes Sections 5.3 and 5.4 (including Theorem 1.6) of Morrison–Penneys–Plavnik,
"Completion for braided enriched monoidal categories" (`arXiv:1809.09782`):

- Lemma 5.10 (`vhatForgetEquiv_functor_map_enrichedLaxitor_vRepFunctor`,
  `enrichedLaxitor_vRepFunctor_naturality`): explicit formula and naturality (Eq. 5.5) for the
  laxitor `μ^{C(a → -)}_{b, v}` of a `V`-representable functor.
- Proposition 5.11 (`completionCoyonedaIso`): when `C` is tensored and both `C(a → -)` and
  `C(a ◁ u → -)` are tensored, `C̄^V(a ◁ u ◀ 1_V → -) ≅ C̄^V(a ◀ u → -)`.
- Theorem 5.12 / Theorem 1.6 (`whenTensoredIsEquivalentToCompletion`): four-way equivalence
  characterizing when a tensored `V`-category `C` is `V`-equivalent to its completion `C̄`.
- Lemma 5.14 (`vhat_vRepFunctor_isTensored_iff_hasLeftDual`,
  `vhat_all_vRepFunctor_isTensored_iff_leftRigid`): characterization of rigidity (in Mathlib's
  `HasLeftDual` / `LeftRigidCategory` convention, matching the paper's right dual `v*` with
  `ev_v : v ⊗ v* ⟶ 1_V`, `coev_v : 1_V ⟶ v* ⊗ v`) via tensoredness of `V̂(v → -)`.
- Corollary 5.16 (`completion_vRepFunctor_isTensored_of_leftRigid`,
  `completion_completion_vEquivalence_of_leftRigid`): when `V` is left-rigid (hence when `V` is
  rigid), every `V`-representable functor on `C̄` is tensored and `C̄ ≃_V C̄̄`.
- Corollary 5.17 (`vRepFunctor_isTensored_of_leftRigid`, `inclusion_isTensored_of_leftRigid`,
  `self_vEquivalence_completion_of_leftRigid`): when `V` is left-rigid and `C` is tensored,
  every `V`-representable functor on `C` is tensored, `I : C → C̄` is tensored, and `C ≃_V C̄`.
-/

namespace Papers.arxiv_1809_09782
public section
open CategoryTheory MonoidalCategory MonoidalClosed EnrichedCategory OplaxRightModule
universe uV vV uC uD uM vM
variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [MonoidalClosed V]
attribute [local instance] MonoidalClosed.enrichedCategorySelf

/-! ### Helper lemmas for `ePreComp`, `ePostComp`, `VEquivalence`, and `Completion` -/

section Helpers

private lemma isIso_map_of {A : Type*} [Category A] {B : Type*} [Category B]
    (F : A ⥤ B) {X Y : A} (f : X ⟶ Y) (hf : IsIso f) : IsIso (F.map f) :=
  ⟨⟨F.map (@inv _ _ _ _ f hf),
    by rw [← F.map_comp, @IsIso.hom_inv_id _ _ _ _ f hf, F.map_id],
    by rw [← F.map_comp, @IsIso.inv_hom_id _ _ _ _ f hf, F.map_id]⟩⟩

private lemma isIso_of_equiv_map {A : Type*} [Category A] {B : Type*} [Category B]
    (E : A ≌ B) {X Y : A} (f : X ⟶ Y) (hf : IsIso (E.functor.map f)) : IsIso f := by
  have h1 : IsIso (E.inverse.map (E.functor.map f)) := isIso_map_of E.inverse _ hf
  have hnat := E.unitIso.hom.naturality f
  have hfac : f = E.unitIso.hom.app X ≫ E.inverse.map (E.functor.map f) ≫ E.unitIso.inv.app Y := by
    dsimp only [Functor.id_map, Functor.comp_map] at hnat
    rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  rw [hfac]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
    (@IsIso.comp_isIso _ _ _ _ _ _ _ h1 inferInstance)

omit [MonoidalClosed V] in
private lemma homTo_injective {C : Type uC} [EnrichedCategory V C]
    {a b : ForgetEnrichment V C} {f g : a ⟶ b}
    (h : ForgetEnrichment.homTo V f = ForgetEnrichment.homTo V g) : f = g := by
  rw [← ForgetEnrichment.homOf_homTo V f, ← ForgetEnrichment.homOf_homTo V g, h]

omit [MonoidalClosed V] in
lemma ePostComp_isIso_of_forget_isIso {C : Type uC} [EnrichedCategory V C]
    {a b c : C} (f : 𝟙_ V ⟶ (b ⟶[V] c))
    (hf : IsIso (ForgetEnrichment.homOf V f)) :
    IsIso (ePostComp (V := V) a f) :=
  isIso_map_of (repFunctor V C a) (ForgetEnrichment.homOf V f) hf

omit [MonoidalClosed V] in
lemma ePreComp_isIso_of_forget_isIso {C : Type uC} [EnrichedCategory V C]
    {a b c : C} (f : 𝟙_ V ⟶ (a ⟶[V] b))
    (hf : IsIso (ForgetEnrichment.homOf V f)) :
    IsIso (ePreComp (V := V) f c) := by
  let fi : ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V b := ForgetEnrichment.homOf V f
  let g : 𝟙_ V ⟶ (b ⟶[V] a) := ForgetEnrichment.homTo V (@inv _ _ _ _ fi hf)
  refine ⟨⟨ePreComp (V := V) g c, ?_, ?_⟩⟩
  · have h := congrArg (ForgetEnrichment.homTo V) (@IsIso.inv_hom_id _ _ _ _ fi hf)
    rw [ForgetEnrichment.homTo_comp, ForgetEnrichment.homTo_id, Category.assoc] at h
    rw [← ePreComp_comp]
    exact (congrArg (fun k => ePreComp (V := V) k c) h).trans (ePreComp_eId b c)
  · have h := congrArg (ForgetEnrichment.homTo V) (@IsIso.hom_inv_id _ _ _ _ fi hf)
    rw [ForgetEnrichment.homTo_comp, ForgetEnrichment.homTo_id, Category.assoc] at h
    rw [← ePreComp_comp]
    exact (congrArg (fun k => ePreComp (V := V) k c) h).trans (ePreComp_eId a c)

omit [MonoidalClosed V] in
lemma ePreComp_comp_enrichedFunctor_map {C : Type uC} [EnrichedCategory V C]
    {D : Type uD} [EnrichedCategory V D] (F : EnrichedFunctor V C D)
    {a b c : C} (f : 𝟙_ V ⟶ (a ⟶[V] b)) :
    ePreComp (V := V) f c ≫ F.map a c =
      F.map b c ≫ ePreComp (V := V) (f ≫ F.map a b) (F.obj c) := by
  dsimp only [ePreComp]
  rw [Category.assoc, Category.assoc, F.map_comp, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, leftUnitor_inv_naturality_assoc,
    ← Category.assoc (𝟙_ V ◁ F.map b c), ← tensorHom_def']

omit [MonoidalClosed V] in
lemma ePostComp_comp_enrichedFunctor_map {C : Type uC} [EnrichedCategory V C]
    {D : Type uD} [EnrichedCategory V D] (F : EnrichedFunctor V C D)
    {a b c : C} (f : 𝟙_ V ⟶ (b ⟶[V] c)) :
    ePostComp (V := V) a f ≫ F.map a c =
      F.map a b ≫ ePostComp (V := V) (F.obj a) (f ≫ F.map b c) := by
  dsimp only [ePostComp]
  rw [Category.assoc, Category.assoc, F.map_comp, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, rightUnitor_inv_naturality_assoc,
    ← Category.assoc (F.map a b ▷ 𝟙_ V), ← tensorHom_def]

omit [MonoidalClosed V] in
private lemma vNatIso_hom_inv_id_app {C : Type uC} [EnrichedCategory V C]
    {D : Type uD} [EnrichedCategory V D] {F G : EnrichedFunctor V C D}
    (α : VNatIso F G) (x : C) :
    (λ_ (𝟙_ V)).inv ≫ (α.hom.app x ⊗ₘ α.inv.app x) ≫ eComp V (F.obj x) (G.obj x) (F.obj x) =
      eId V (F.obj x) := congrArg (fun τ => τ.app x) α.hom_inv_id

omit [MonoidalClosed V] in
private lemma vNatIso_inv_hom_id_app {C : Type uC} [EnrichedCategory V C]
    {D : Type uD} [EnrichedCategory V D] {F G : EnrichedFunctor V C D}
    (α : VNatIso F G) (x : C) :
    (λ_ (𝟙_ V)).inv ≫ (α.inv.app x ⊗ₘ α.hom.app x) ≫ eComp V (G.obj x) (F.obj x) (G.obj x) =
      eId V (G.obj x) := congrArg (fun τ => τ.app x) α.inv_hom_id

omit [MonoidalClosed V] in
private lemma vNatIso_isIso_app {C : Type uC} [EnrichedCategory V C]
    {D : Type uD} [EnrichedCategory V D] {F G : EnrichedFunctor V C D}
    (α : VNatIso F G) (x : C) : IsIso (ForgetEnrichment.homOf V (α.hom.app x)) := by
  refine ⟨⟨ForgetEnrichment.homOf V (α.inv.app x), homTo_injective ?_, homTo_injective ?_⟩⟩
  · rw [ForgetEnrichment.homTo_comp, ForgetEnrichment.homTo_id, Category.assoc,
      ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_homOf]
    exact vNatIso_hom_inv_id_app α x
  · rw [ForgetEnrichment.homTo_comp, ForgetEnrichment.homTo_id, Category.assoc,
      ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_homOf]
    exact vNatIso_inv_hom_id_app α x

omit [MonoidalClosed V] in
/-- In a `V`-equivalence `e : C ≃_V D`, `e.inverse.map x y` is an isomorphism in `V`. -/
lemma vEquivalence_isIso_inverse_map {C : Type uC} [EnrichedCategory V C]
    {D : Type uD} [EnrichedCategory V D]
    (e : VEquivalence V C D) (x y : D) :
    IsIso (e.inverse.map x y) := by
  let a := e.inverse.obj x
  let b := e.inverse.obj y
  let cx : 𝟙_ V ⟶ (e.functor.obj a ⟶[V] x) := e.counitIso.hom.app x
  let cxi : 𝟙_ V ⟶ (x ⟶[V] e.functor.obj a) := e.counitIso.inv.app x
  let cy : 𝟙_ V ⟶ (e.functor.obj b ⟶[V] y) := e.counitIso.hom.app y
  let ua : 𝟙_ V ⟶ (a ⟶[V] e.inverse.obj (e.functor.obj a)) := e.unitIso.hom.app a
  let ub : 𝟙_ V ⟶ (b ⟶[V] e.inverse.obj (e.functor.obj b)) := e.unitIso.hom.app b
  have hcounit : (e.inverse.map x y ≫ e.functor.map a b) ≫ ePostComp (V := V) (e.functor.obj a) cy =
      ePreComp (V := V) cx y := by
    have h1 := e.counitIso.hom.naturality x y -- unfold `ePostComp`/`ePreComp`
    change (e.inverse.map x y ≫ e.functor.map a b) ≫ ePostComp (V := V) (e.functor.obj a) cy =
      𝟙 (x ⟶[V] y) ≫ ePreComp (V := V) cx y at h1
    rwa [Category.id_comp] at h1
  have hcxIso := vNatIso_isIso_app e.counitIso x
  have hcyIso := vNatIso_isIso_app e.counitIso y
  have huaIso := vNatIso_isIso_app e.unitIso a
  have hubIso := vNatIso_isIso_app e.unitIso b
  have hPreIso := ePreComp_isIso_of_forget_isIso (c := y) cx hcxIso
  let r : (a ⟶[V] b) ⟶ (x ⟶[V] y) :=
    e.functor.map a b ≫ ePostComp (V := V) (e.functor.obj a) cy ≫
      @inv _ _ _ _ (ePreComp (V := V) cx y) hPreIso
  have hRight : e.inverse.map x y ≫ r = 𝟙 (x ⟶[V] y) := by
    dsimp only [r]
    rw [← Category.assoc, ← Category.assoc, hcounit,
      @IsIso.hom_inv_id _ _ _ _ (ePreComp (V := V) cx y) hPreIso]
  have hunit : ePostComp (V := V) a ub =
      (e.functor.map a b ≫ e.inverse.map (e.functor.obj a) (e.functor.obj b)) ≫
        ePreComp (V := V) ua (e.inverse.obj (e.functor.obj b)) := by
    simpa only [EnrichedFunctor.id, EnrichedFunctor.comp, Category.id_comp] using
      e.unitIso.hom.naturality a b
  have hConj : e.inverse.map (e.functor.obj a) (e.functor.obj b) ≫
        ePostComp (V := V) (e.inverse.obj (e.functor.obj a))
          (cy ≫ e.inverse.map (e.functor.obj b) y) =
      ePostComp (V := V) (e.functor.obj a) cy ≫ ePreComp (V := V) cxi y ≫ e.inverse.map x y ≫
        ePreComp (V := V) (cx ≫ e.inverse.map (e.functor.obj a) x) b := by
    rw [← ePostComp_comp_enrichedFunctor_map e.inverse cy]
    have hpre1 := ePreComp_comp_enrichedFunctor_map e.inverse (c := y) cx
    have hcancel : ePreComp (V := V) cxi y ≫ ePreComp (V := V) cx y =
        𝟙 (e.functor.obj a ⟶[V] y) := by
      rw [← ePreComp_comp]
      exact (congrArg (fun m => ePreComp (V := V) m y) (vNatIso_hom_inv_id_app e.counitIso x)).trans
        (ePreComp_eId (e.functor.obj a) y)
    rw [← hpre1, ← Category.assoc (ePreComp cxi y), hcancel, Category.id_comp]
  have hGcounitY : IsIso (ForgetEnrichment.homOf V (cy ≫ e.inverse.map (e.functor.obj b) y)) :=
    isIso_map_of e.inverse.forget (ForgetEnrichment.homOf V cy) hcyIso
  have hGcounitX : IsIso (ForgetEnrichment.homOf V (cx ≫ e.inverse.map (e.functor.obj a) x)) :=
    isIso_map_of e.inverse.forget (ForgetEnrichment.homOf V cx) hcxIso
  have hUnitPostIso : IsIso (ePostComp (V := V) a ub) := ePostComp_isIso_of_forget_isIso ub hubIso
  have hGPostIsoA : IsIso (ePostComp (V := V) a (cy ≫ e.inverse.map (e.functor.obj b) y)) :=
    ePostComp_isIso_of_forget_isIso _ hGcounitY
  have hGPreIso : IsIso (ePreComp (V := V) (cx ≫ e.inverse.map (e.functor.obj a) x) b) :=
    ePreComp_isIso_of_forget_isIso _ hGcounitX
  have hUnitPreIso : IsIso (ePreComp (V := V) ua b) := ePreComp_isIso_of_forget_isIso ua huaIso
  let k : (a ⟶[V] b) ⟶ (a ⟶[V] b) :=
    ePostComp (V := V) a ub ≫ ePostComp (V := V) a (cy ≫ e.inverse.map (e.functor.obj b) y)
  have hkIso : IsIso k := @IsIso.comp_isIso _ _ _ _ _ _ _ hUnitPostIso hGPostIsoA
  let uIso : (a ⟶[V] b) ⟶ (a ⟶[V] b) :=
    ePreComp (V := V) (cx ≫ e.inverse.map (e.functor.obj a) x) b ≫ ePreComp (V := V) ua b
  have huIso : IsIso uIso := @IsIso.comp_isIso _ _ _ _ _ _ _ hGPreIso hUnitPreIso
  let pre := e.functor.map a b ≫ ePostComp (V := V) (e.functor.obj a) cy ≫ ePreComp (V := V) cxi y
  have hku : (pre ≫ e.inverse.map x y) ≫ uIso = k := by
    dsimp only [pre, uIso, k]
    rw [hunit]
    simp only [Category.assoc]
    rw [ePreComp_ePostComp ua,
      ← Category.assoc (e.inverse.map (e.functor.obj a) (e.functor.obj b)), hConj]
    simp only [Category.assoc]
  let l : (a ⟶[V] b) ⟶ (x ⟶[V] y) := uIso ≫ @inv _ _ _ _ k hkIso ≫ pre
  have hLeft : l ≫ e.inverse.map x y = 𝟙 (a ⟶[V] b) := by
    have h1 : @inv _ _ _ _ k hkIso ≫ pre ≫ e.inverse.map x y ≫ uIso = 𝟙 (a ⟶[V] b) := by
      rw [← Category.assoc pre, hku, @IsIso.inv_hom_id _ _ _ _ k hkIso]
    -- Unfold target to definitional `IsIso`/`IsEquivalence` form.
    change (uIso ≫ @inv _ _ _ _ k hkIso ≫ pre) ≫ e.inverse.map x y = 𝟙 (a ⟶[V] b)
    rw [← Category.comp_id (_ ≫ _), ← @IsIso.hom_inv_id _ _ _ _ uIso huIso]
    simp only [Category.assoc]
    rw [reassoc_of% h1, @IsIso.hom_inv_id _ _ _ _ uIso huIso]
  have hlr : l = r := by
    rw [← Category.comp_id l, ← hRight, ← Category.assoc, hLeft, Category.id_comp]
  exact ⟨⟨r, hRight, hlr ▸ hLeft⟩⟩

/-- Composition in `ForgetEnrichment V (Completion V C)` expressed via `uncurry'`. -/
lemma uncurry'_homTo_comp_completion {C : Type uC} [EnrichedCategory V C]
    {a b c : C} {u v w : V}
    (f : ForgetEnrichment.of V (Completion.mk a u) ⟶ ForgetEnrichment.of V (Completion.mk b v))
    (g : ForgetEnrichment.of V (Completion.mk b v) ⟶ ForgetEnrichment.of V (Completion.mk c w)) :
    uncurry' (X := u) (ForgetEnrichment.homTo V (f ≫ g)) =
      uncurry' (X := u) (ForgetEnrichment.homTo V f) ≫
        ((a ⟶[V] b) ◁ uncurry' (X := v) (ForgetEnrichment.homTo V g)) ≫
        (α_ (a ⟶[V] b) (b ⟶[V] c) w).inv ≫ (eComp V a b c ▷ w) := by
  let f₀ : 𝟙_ V ⟶ (ihom u).obj ((a ⟶[V] b) ⊗ v) := ForgetEnrichment.homTo V f
  let g₀ : 𝟙_ V ⟶ (ihom v).obj ((b ⟶[V] c) ⊗ w) := ForgetEnrichment.homTo V g
  change uncurry' (X := u) (((λ_ (𝟙_ V)).inv ≫ (f₀ ⊗ₘ g₀)) ≫ -- unfold `Completion` enriched data
      (eComp V (Completion.mk a u) (Completion.mk b v) (Completion.mk c w) :
        _ ⟶ (ihom u).obj ((a ⟶[V] c) ⊗ w))) = _
  rw [Category.assoc, MonoidalClosed.uncurry', uncurry_natural_left, uncurry_natural_left,
    uncurry_eComp_completion]
  dsimp only [Completion.obj, Completion.act, EnrichedCategory.Hom, instEnrichedCategoryCompletion]
  rw [tensorHom_def, whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc]
  dsimp only [Functor.id_obj]
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc (a ⟶[V] b)]
  have hg : v ◁ g₀ ≫ (ihom.ev v).app ((b ⟶[V] c) ⊗ w) = (ρ_ v).hom ≫ uncurry' (X := v) g₀ := by
    rw [← uncurry_eq, MonoidalClosed.uncurry', Iso.hom_inv_id_assoc]
  have hf : u ◁ f₀ ≫ (ihom.ev u).app ((a ⟶[V] b) ⊗ v) = (ρ_ u).hom ≫ uncurry' (X := u) f₀ := by
    rw [← uncurry_eq, MonoidalClosed.uncurry', Iso.hom_inv_id_assoc]
  rw [hg, associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, hf,
    comp_whiskerRight_assoc]
  have hco1 : (ρ_ u).inv ≫ (u ◁ (λ_ (𝟙_ V)).inv) ≫ (α_ u (𝟙_ V) (𝟙_ V)).inv ≫
      ((ρ_ u).hom ▷ 𝟙_ V) = (ρ_ u).inv := by monoidal
  rw [reassoc_of% hco1, ← rightUnitor_inv_naturality_assoc]
  have hco2 : (ρ_ ((a ⟶[V] b) ⊗ v)).inv ≫ (α_ (a ⟶[V] b) v (𝟙_ V)).hom ≫
      ((a ⟶[V] b) ◁ (ρ_ v).hom) = 𝟙 ((a ⟶[V] b) ⊗ v) := by monoidal
  rw [whiskerLeft_comp_assoc, reassoc_of% hco2]

end Helpers

/-! ### Section 5.3: Lemma 5.10, Proposition 5.11, and Theorem 5.12 (Theorem 1.6) -/

section WhenEquiv

/-- Lemma 5.10(1) (`lem:NaturalityForRepresentableFunctor`): Under the identification
`V̂^V ≌ V`, the laxitor `μ^{C(a → -)}_{b, v}` of a `V`-representable functor is
`(id_{C(a → b)} ⊗ η^C_{b, v}) ≫ (- ∘_C -)`. -/
lemma vhatForgetEquiv_functor_map_enrichedLaxitor_vRepFunctor {C : Type uC} [EnrichedCategory V C]
    (L_C : C → (V ⥤ ForgetEnrichment V C))
    (adj_C : ∀ x : C, L_C x ⊣ repFunctor V C x) (a : C) (b : ForgetEnrichment V C) (v : V) :
    (vhatForgetEquiv V).functor.map
        (enrichedLaxitor L_C adj_C (vhatLeftFunctor V) (vhatLeftAdj V)
          (vRepFunctor V C a) b v) =
      ((a ⟶[V] ForgetEnrichment.to V b) ◁ adjUnit adj_C (ForgetEnrichment.to V b) v) ≫
        eComp V a (ForgetEnrichment.to V b)
          (ForgetEnrichment.to V ((L_C (ForgetEnrichment.to V b)).obj v)) := by
  let b' := ForgetEnrichment.to V b
  rw [vhatForgetEquiv_functor_map]
  change uncurry' (X := (a ⟶[V] b') ⊗ v) (ForgetEnrichment.homTo V -- unfold adjunction mate/unit
      (adjMateSymm (vhatLeftAdj V) (a := a ⟶[V] b')
        (b := ForgetEnrichment.of V (a ⟶[V] ForgetEnrichment.to V ((L_C b').obj v)))
        (adjUnit adj_C b' v ≫ curry (eComp V a b' (ForgetEnrichment.to V ((L_C b').obj v)))))) = _
  rw [uncurry'_homTo_adjMateSymm_vhatLeftAdj, uncurry_natural_left, uncurry_curry]

/-- Criterion for `μ^{C(a → -)}_{b, v}` to be an isomorphism directly in `V`. -/
lemma isIso_enrichedLaxitor_vRepFunctor_iff {C : Type uC} [EnrichedCategory V C]
    (L_C : C → (V ⥤ ForgetEnrichment V C))
    (adj_C : ∀ x : C, L_C x ⊣ repFunctor V C x) (a : C) (b : ForgetEnrichment V C) (v : V) :
    IsIso (enrichedLaxitor L_C adj_C (vhatLeftFunctor V) (vhatLeftAdj V)
        (vRepFunctor V C a) b v) ↔
      IsIso (((a ⟶[V] ForgetEnrichment.to V b) ◁ adjUnit adj_C (ForgetEnrichment.to V b) v) ≫
        eComp V a (ForgetEnrichment.to V b)
          (ForgetEnrichment.to V ((L_C (ForgetEnrichment.to V b)).obj v))) := by
  rw [← vhatForgetEquiv_functor_map_enrichedLaxitor_vRepFunctor L_C adj_C a b v]
  exact ⟨fun h => isIso_map_of (vhatForgetEquiv V).functor _ h,
    fun h => isIso_of_equiv_map (vhatForgetEquiv V) _ h⟩

omit [MonoidalClosed V] in
/-- Mate formula for `(id_b ◁ g) ≫ α_{b, C(b→c), w} ≫ (ε_{b→c} ◁ id_w)` in Lemma 5.10(2). -/
lemma adjMate_oplaxLiftMap {C : Type uC} [EnrichedCategory V C]
    (L_C : C → (V ⥤ ForgetEnrichment V C))
    (adj_C : ∀ x : C, L_C x ⊣ repFunctor V C x)
    {b c : C} {v w : V} (g : v ⟶ (b ⟶[V] c) ⊗ w) :
    let instM := oplaxRightModuleOfAdj L_C adj_C
    let φ : (L_C b).obj v ⟶ (L_C c).obj w :=
      (L_C b).map g ≫
        @oplaxAssoc V _ _ (ForgetEnrichment V C) _ instM (ForgetEnrichment.of V b) (b ⟶[V] c) w ≫
        @actWhiskerRight V _ _ (ForgetEnrichment V C) _ instM _ _
          ((adj_C b).counit.app (ForgetEnrichment.of V c)) w
    (adjMate adj_C (a := b) φ : v ⟶ (b ⟶[V] ForgetEnrichment.to V ((L_C c).obj w))) =
      g ≫ ((b ⟶[V] c) ◁ adjUnit adj_C c w) ≫
        eComp V b c (ForgetEnrichment.to V ((L_C c).obj w)) := by
  intro instM φ
  let bc := ForgetEnrichment.to V ((L_C b).obj (b ⟶[V] c))
  let cw := ForgetEnrichment.to V ((L_C c).obj w)
  let bcw := ForgetEnrichment.to V ((L_C bc).obj w)
  let ε : (L_C b).obj (b ⟶[V] c) ⟶ ForgetEnrichment.of V c :=
    (adj_C b).counit.app (ForgetEnrichment.of V c)
  let α : (L_C b).obj ((b ⟶[V] c) ⊗ w) ⟶ (L_C bc).obj w :=
    @oplaxAssoc V _ _ (ForgetEnrichment V C) _ instM (ForgetEnrichment.of V b) (b ⟶[V] c) w
  let εw : (L_C bc).obj w ⟶ (L_C c).obj w :=
    @actWhiskerRight V _ _ (ForgetEnrichment V C) _ instM _ _ ε w
  have h1 : adjMate adj_C (a := b) φ =
      g ≫ adjMate adj_C (a := b) α ≫ ePostComp (V := V) b (ForgetEnrichment.homTo V εw) := by
    change adjMate adj_C (a := b) ((L_C b).map g ≫ α ≫ εw) = _ -- unfold adjunction mate/unit
    rw [adjMate_comp_left, adjMate_comp_right]
  have hα : (adjMate adj_C (a := b) α : (b ⟶[V] c) ⊗ w ⟶ (b ⟶[V] bcw)) =
      (adjUnit adj_C b (b ⟶[V] c) ⊗ₘ adjUnit adj_C bc w) ≫ eComp V b bc bcw :=
    adjMate_adjMateSymm adj_C _
  have hεw : adjUnit adj_C bc w ≫ ePostComp (V := V) bc (ForgetEnrichment.homTo V εw) =
      adjUnit adj_C c w ≫ ePreComp (V := V) (ForgetEnrichment.homTo V ε) cw :=
    adjUnit_ePostComp_adjMateSymm adj_C _
  have htri : adjUnit adj_C b (b ⟶[V] c) ≫ ePostComp (V := V) b (ForgetEnrichment.homTo V ε) =
      𝟙 (b ⟶[V] c) :=
    (adj_C b).right_triangle_components (ForgetEnrichment.of V c)
  rw [h1, hα]
  congr 1
  have hpush : ((adjUnit adj_C b (b ⟶[V] c) ⊗ₘ adjUnit adj_C bc w) ≫ eComp V b bc bcw) ≫
        ePostComp (V := V) b (ForgetEnrichment.homTo V εw) =
      (adjUnit adj_C b (b ⟶[V] c) ⊗ₘ
        (adjUnit adj_C bc w ≫ ePostComp (V := V) bc (ForgetEnrichment.homTo V εw))) ≫
        eComp V b bc cw := by
    dsimp only [ePostComp]
    rw [Category.assoc, rightUnitor_inv_naturality_assoc,
      ← whisker_exchange_assoc (eComp V b bc bcw)]
    have ha : (eComp V b bc bcw ▷ (bcw ⟶[V] cw)) ≫ eComp V b bcw cw =
        (α_ (b ⟶[V] bc) (bc ⟶[V] bcw) (bcw ⟶[V] cw)).hom ≫
          ((b ⟶[V] bc) ◁ eComp V bc bcw cw) ≫ eComp V b bc cw := by
      rw [← Iso.inv_comp_eq]; exact e_assoc V b bc bcw cw
    rw [ha, associator_naturality_right_assoc, ← whiskerLeft_comp_assoc]
    have hco : (ρ_ ((b ⟶[V] bc) ⊗ (bc ⟶[V] bcw))).inv ≫
        (α_ (b ⟶[V] bc) (bc ⟶[V] bcw) (𝟙_ V)).hom = (b ⟶[V] bc) ◁ (ρ_ (bc ⟶[V] bcw)).inv := by
      monoidal
    rw [reassoc_of% hco, tensorHom_def, Category.assoc] -- unfold adjunction mate/unit
    change adjUnit adj_C b (b ⟶[V] c) ▷ w ≫ (b ⟶[V] bc) ◁ adjUnit adj_C bc w ≫
        (b ⟶[V] bc) ◁ (ρ_ (bc ⟶[V] bcw)).inv ≫
        (b ⟶[V] bc) ◁ ((bc ⟶[V] bcw) ◁ ForgetEnrichment.homTo V εw ≫ eComp V bc bcw cw) ≫
        eComp V b bc cw =
      (adjUnit adj_C b (b ⟶[V] c) ⊗ₘ (adjUnit adj_C bc w ≫ (ρ_ (bc ⟶[V] bcw)).inv ≫
        (bc ⟶[V] bcw) ◁ ForgetEnrichment.homTo V εw ≫ eComp V bc bcw cw)) ≫ eComp V b bc cw
    rw [← whiskerLeft_comp_assoc (b ⟶[V] bc), ← whiskerLeft_comp_assoc (b ⟶[V] bc),
      ← Category.assoc (adjUnit adj_C b (b ⟶[V] c) ▷ w), Category.assoc _ (ρ_ (bc ⟶[V] bcw)).inv,
      ← tensorHom_def]
  rw [hpush, hεw, tensorHom_ePreComp_eComp, htri, id_tensorHom]

omit [MonoidalClosed V] in
private lemma ePostComp_push_left {C : Type uC} [EnrichedCategory V C]
    {a b c d : C} {v : V} (u : v ⟶ (b ⟶[V] c)) (f : 𝟙_ V ⟶ (c ⟶[V] d)) :
    (((a ⟶[V] b) ◁ u) ≫ eComp V a b c) ≫ ePostComp (V := V) a f =
      ((a ⟶[V] b) ◁ (u ≫ ePostComp (V := V) b f)) ≫ eComp V a b d := by
  dsimp only [ePostComp]
  rw [Category.assoc, rightUnitor_inv_naturality_assoc,
    ← whisker_exchange_assoc (eComp V a b c)]
  have ha : (eComp V a b c ▷ (c ⟶[V] d)) ≫ eComp V a c d =
      (α_ (a ⟶[V] b) (b ⟶[V] c) (c ⟶[V] d)).hom ≫
        ((a ⟶[V] b) ◁ eComp V b c d) ≫ eComp V a b d := by
    rw [← Iso.inv_comp_eq]; exact e_assoc V a b c d
  rw [ha, associator_naturality_right_assoc, ← whiskerLeft_comp_assoc]
  have hco : (ρ_ ((a ⟶[V] b) ⊗ (b ⟶[V] c))).inv ≫
      (α_ (a ⟶[V] b) (b ⟶[V] c) (𝟙_ V)).hom = (a ⟶[V] b) ◁ (ρ_ (b ⟶[V] c)).inv := by monoidal
  rw [reassoc_of% hco, ← whiskerLeft_comp_assoc (a ⟶[V] b),
    ← whiskerLeft_comp_assoc (a ⟶[V] b), Category.assoc]

omit [MonoidalClosed V] in
/-- Lemma 5.10(2) (`eq:NaturalForMu`): Naturality of the laxitor `μ^{C(a → -)}_{b, v}` with
respect to morphisms `g : v ⟶ C(b → c) ⊗ w`. -/
lemma enrichedLaxitor_vRepFunctor_naturality {C : Type uC} [EnrichedCategory V C]
    (L_C : C → (V ⥤ ForgetEnrichment V C))
    (adj_C : ∀ x : C, L_C x ⊣ repFunctor V C x)
    (a b c : C) {v w : V} (g : v ⟶ (b ⟶[V] c) ⊗ w) :
    let instM := oplaxRightModuleOfAdj L_C adj_C
    let φ : (L_C b).obj v ⟶ (L_C c).obj w :=
      (L_C b).map g ≫
        @oplaxAssoc V _ _ (ForgetEnrichment V C) _ instM (ForgetEnrichment.of V b) (b ⟶[V] c) w ≫
        @actWhiskerRight V _ _ (ForgetEnrichment V C) _ instM _ _
          ((adj_C b).counit.app (ForgetEnrichment.of V c)) w
    (((a ⟶[V] b) ◁ adjUnit adj_C b v) ≫ eComp V a b (ForgetEnrichment.to V ((L_C b).obj v))) ≫
        ePostComp (V := V) a (ForgetEnrichment.homTo V φ) =
      ((a ⟶[V] b) ◁ g) ≫ (α_ (a ⟶[V] b) (b ⟶[V] c) w).inv ≫ (eComp V a b c ▷ w) ≫
        ((a ⟶[V] c) ◁ adjUnit adj_C c w) ≫ eComp V a c (ForgetEnrichment.to V ((L_C c).obj w)) := by
  intro instM φ
  let cw := ForgetEnrichment.to V ((L_C c).obj w)
  have hmate : adjUnit adj_C b v ≫ ePostComp (V := V) b (ForgetEnrichment.homTo V φ) =
      g ≫ ((b ⟶[V] c) ◁ adjUnit adj_C c w) ≫ eComp V b c cw :=
    adjMate_oplaxLiftMap L_C adj_C g
  rw [ePostComp_push_left, hmate, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc]
  have ha2 : ((a ⟶[V] b) ◁ eComp V b c cw) ≫ eComp V a b cw =
      (α_ (a ⟶[V] b) (b ⟶[V] c) (c ⟶[V] cw)).inv ≫ (eComp V a b c ▷ (c ⟶[V] cw)) ≫
        eComp V a c cw :=
    (e_assoc V a b c cw).symm
  rw [ha2, associator_inv_naturality_right_assoc, ← whisker_exchange_assoc]

/-- For tensored `C`, the action of `(liftToCompletion LV vadj (EnrichedFunctor.id V C)).forget`
on a morphism `h : b ◀ v ⟶ c ◀ w` in `C̄^V` satisfies the same naturality with `μ^{C(a → -)}`. -/
lemma liftId_forget_map_naturality {C : Type uC} [EnrichedCategory V C]
    (LV : C → EnrichedFunctor V V C)
    (vadj : ∀ x : C, VAdjunction (LV x) (vRepFunctor V C x))
    (a : C) {b c : C} {v w : V}
    (h : ForgetEnrichment.of V (Completion.mk b v) ⟶ ForgetEnrichment.of V (Completion.mk c w)) :
    let F := (liftToCompletion LV vadj (EnrichedFunctor.id V C)).forget
    (((a ⟶[V] b) ◁ vadjUnit vadj b v) ≫ eComp V a b ((LV b).obj v)) ≫
        ePostComp (V := V) a (ForgetEnrichment.homTo V (F.map h)) =
      ((a ⟶[V] b) ◁ uncurry' (X := v) (ForgetEnrichment.homTo V h)) ≫
        (α_ (a ⟶[V] b) (b ⟶[V] c) w).inv ≫ (eComp V a b c ▷ w) ≫
        ((a ⟶[V] c) ◁ vadjUnit vadj c w) ≫ eComp V a c ((LV c).obj w) := by
  intro F
  let fh : 𝟙_ V ⟶ ((LV b).obj v ⟶[V] (LV c).obj w) := ForgetEnrichment.homTo V (F.map h)
  let h₀ : 𝟙_ V ⟶ (ihom v).obj ((b ⟶[V] c) ⊗ w) := ForgetEnrichment.homTo V h
  have hmate : vadjUnit vadj b v ≫ ePostComp (V := V) b fh =
      uncurry' (X := v) h₀ ≫
        ((b ⟶[V] c) ◁ vadjUnit vadj c w) ≫ eComp V b c ((LV c).obj w) := by
    have h1 : vadjUnit vadj b v ≫ ePostComp (V := V) b fh =
        (ρ_ v).inv ≫ (vadjUnit vadj b v ⊗ₘ fh) ≫ eComp V b ((LV b).obj v) ((LV c).obj w) := by
      dsimp only [ePostComp]
      rw [rightUnitor_inv_naturality_assoc, ← Category.assoc (vadjUnit vadj b v ▷ 𝟙_ V),
        ← tensorHom_def]
    rw [h1, adjUnit_tensor_comp_eq_uncurry_homIso LV vadj b ((LV c).obj w) v (𝟙_ V) fh]
    have hfh : fh ≫ (vadjHomIso vadj b ((LV c).obj w) v).hom =
        h₀ ≫ (ihom v).map ((𝟙 (b ⟶[V] c) ⊗ₘ vadjUnit vadj c w) ≫ eComp V b c ((LV c).obj w)) := by
      -- Unfold enriched adjunction mate/unit definition.
      change (h₀ ≫ ((ihom v).map _ ≫ (vadjHomIso vadj b ((LV c).obj w) v).inv)) ≫
          (vadjHomIso vadj b ((LV c).obj w) v).hom = _
      rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]; rfl
    rw [hfh, uncurry_natural_left, uncurry_eq, ihom.ev_naturality,
      ← Category.assoc (v ◁ h₀), ← uncurry_eq, id_tensorHom, ← Category.assoc,
      ← MonoidalClosed.uncurry'] -- unfold adjunction mate/unit
  change (((a ⟶[V] b) ◁ vadjUnit vadj b v) ≫ eComp V a b ((LV b).obj v)) ≫
      ePostComp (V := V) a fh = _
  rw [ePostComp_push_left, hmate, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc]
  have ha2 : ((a ⟶[V] b) ◁ eComp V b c ((LV c).obj w)) ≫ eComp V a b ((LV c).obj w) =
      (α_ (a ⟶[V] b) (b ⟶[V] c) (c ⟶[V] (LV c).obj w)).inv ≫
        (eComp V a b c ▷ (c ⟶[V] (LV c).obj w)) ≫ eComp V a c ((LV c).obj w) :=
    (e_assoc V a b c ((LV c).obj w)).symm
  rw [ha2, associator_inv_naturality_right_assoc, ← whisker_exchange_assoc]

/-- Proposition 5.11 (`prop:IsomorphismOfRepresentableFunctors`): Suppose `C` is tensored and
`a : C`, `u : V` are such that both `C(a → -)` and `C(a ◁ u → -)` are tensored. Then there is a
natural isomorphism of representable functors
`C̄^V(a ◁ u ◀ 1_V → -) ≅ C̄^V(a ◀ u → -)`. -/
@[expose]
noncomputable def completionCoyonedaIso {C : Type uC} [EnrichedCategory V C]
    (LV : C → EnrichedFunctor V V C)
    (vadj : ∀ x : C, VAdjunction (LV x) (vRepFunctor V C x))
    (a : C) (u : V)
    (hRep_a : let L_C := fun x : C => (vhatForgetEquiv V).inverse ⋙ (LV x).forget
      let adj_C := fun x : C => underlyingAdjOfVRepVAdj (vadj x)
      IsTensoredVFunctor L_C adj_C (vhatLeftFunctor V) (vhatLeftAdj V) (vRepFunctor V C a))
    (hRep_au : let L_C := fun x : C => (vhatForgetEquiv V).inverse ⋙ (LV x).forget
      let adj_C := fun x : C => underlyingAdjOfVRepVAdj (vadj x)
      IsTensoredVFunctor L_C adj_C (vhatLeftFunctor V) (vhatLeftAdj V)
        (vRepFunctor V C ((LV a).obj u))) :
    coyoneda.obj (Opposite.op (ForgetEnrichment.of V (Completion.mk ((LV a).obj u) (𝟙_ V)))) ≅
      coyoneda.obj (Opposite.op (ForgetEnrichment.of V (Completion.mk a u))) :=
  let L_C := fun x : C => (vhatForgetEquiv V).inverse ⋙ (LV x).forget
  let adj_C := fun x : C => underlyingAdjOfVRepVAdj (vadj x)
  let μ_a (b : C) (v : V) : (a ⟶[V] b) ⊗ v ⟶ (a ⟶[V] (LV b).obj v) :=
    ((a ⟶[V] b) ◁ vadjUnit vadj b v) ≫ eComp V a b ((LV b).obj v)
  let μ_au (b : C) (v : V) : ((LV a).obj u ⟶[V] b) ⊗ v ⟶ ((LV a).obj u ⟶[V] (LV b).obj v) :=
    (((LV a).obj u ⟶[V] b) ◁ vadjUnit vadj b v) ≫ eComp V ((LV a).obj u) b ((LV b).obj v)
  have hIso_a : ∀ (b : C) (v : V), IsIso (μ_a b v) := fun b v =>
    (isIso_enrichedLaxitor_vRepFunctor_iff L_C adj_C a (ForgetEnrichment.of V b) v).mp
      (hRep_a (ForgetEnrichment.of V b) v)
  have hIso_au : ∀ (b : C) (v : V), IsIso (μ_au b v) := fun b v =>
    (isIso_enrichedLaxitor_vRepFunctor_iff L_C adj_C ((LV a).obj u) (ForgetEnrichment.of V b) v).mp
      (hRep_au (ForgetEnrichment.of V b) v)
  let toLHom {d : C} (k : 𝟙_ V ⟶ ((LV a).obj u ⟶[V] d)) :
      (L_C a).obj u ⟶ ForgetEnrichment.of V d :=
    (ForgetEnrichment.homOf V k : ForgetEnrichment.of V ((LV a).obj u) ⟶ ForgetEnrichment.of V d)
  let eObj (y' : Completion V C) :
      (ForgetEnrichment.of V (Completion.mk ((LV a).obj u) (𝟙_ V)) ⟶ ForgetEnrichment.of V y') ≃
        (ForgetEnrichment.of V (Completion.mk a u) ⟶ ForgetEnrichment.of V y') :=
    { toFun := fun f =>
        let f₁ : 𝟙_ V ⟶ (((LV a).obj u) ⟶[V] y'.obj) ⊗ y'.act :=
          uncurry' (X := 𝟙_ V) (ForgetEnrichment.homTo V f)
        let f₂ : (L_C a).obj u ⟶ ForgetEnrichment.of V ((LV y'.obj).obj y'.act) :=
          toLHom (f₁ ≫ μ_au y'.obj y'.act)
        let f₃ : u ⟶ (a ⟶[V] (LV y'.obj).obj y'.act) := adjMate adj_C (a := a) f₂
        let f₄ : u ⟶ (a ⟶[V] y'.obj) ⊗ y'.act :=
          f₃ ≫ @inv _ _ _ _ (μ_a y'.obj y'.act) (hIso_a y'.obj y'.act)
        ForgetEnrichment.homOf V (curry' (X := u) f₄)
      invFun := fun g =>
        let g₁ : u ⟶ (a ⟶[V] y'.obj) ⊗ y'.act :=
          uncurry' (X := u) (ForgetEnrichment.homTo V g)
        let g₂ : u ⟶ (a ⟶[V] (LV y'.obj).obj y'.act) := g₁ ≫ μ_a y'.obj y'.act
        let g₃ : (L_C a).obj u ⟶ ForgetEnrichment.of V ((LV y'.obj).obj y'.act) :=
          adjMateSymm adj_C (a := a) g₂
        let g₄ : 𝟙_ V ⟶ (((LV a).obj u) ⟶[V] y'.obj) ⊗ y'.act :=
          (ForgetEnrichment.homTo V g₃ : 𝟙_ V ⟶ ((LV a).obj u ⟶[V] (LV y'.obj).obj y'.act)) ≫
            @inv _ _ _ _ (μ_au y'.obj y'.act) (hIso_au y'.obj y'.act)
        ForgetEnrichment.homOf V (curry' (X := 𝟙_ V) g₄)
      left_inv := fun f => by
        dsimp only
        rw [ForgetEnrichment.homTo_homOf, uncurry'_curry', Category.assoc,
          @IsIso.inv_hom_id _ _ _ _ (μ_a y'.obj y'.act) (hIso_a y'.obj y'.act), Category.comp_id]
        let f₁ : 𝟙_ V ⟶ (((LV a).obj u) ⟶[V] y'.obj) ⊗ y'.act :=
          uncurry' (X := 𝟙_ V) (ForgetEnrichment.homTo V f)
        let f₂ : (L_C a).obj u ⟶ ForgetEnrichment.of V ((LV y'.obj).obj y'.act) :=
          toLHom (f₁ ≫ μ_au y'.obj y'.act)
        have hsymm : adjMateSymm adj_C (a := a) (adjMate adj_C (a := a) f₂) = f₂ :=
          ((adj_C a).homEquiv u _).symm_apply_apply f₂
        have hf₂_to : (ForgetEnrichment.homTo V f₂ :
              𝟙_ V ⟶ ((LV a).obj u ⟶[V] (LV y'.obj).obj y'.act)) =
            f₁ ≫ μ_au y'.obj y'.act := rfl
        have heq : (ForgetEnrichment.homTo V
              (adjMateSymm adj_C (a := a) (adjMate adj_C (a := a) f₂)) :
              𝟙_ V ⟶ ((LV a).obj u ⟶[V] (LV y'.obj).obj y'.act)) ≫
              @inv _ _ _ _ (μ_au y'.obj y'.act) (hIso_au y'.obj y'.act) = f₁ := by
          rw [hsymm, hf₂_to, Category.assoc,
            @IsIso.hom_inv_id _ _ _ _ (μ_au y'.obj y'.act) (hIso_au y'.obj y'.act),
            Category.comp_id]
        change ForgetEnrichment.homOf V (curry' (X := 𝟙_ V) -- unfold adjunction mate/unit
            ((ForgetEnrichment.homTo V (adjMateSymm adj_C (a := a) (adjMate adj_C (a := a) f₂)) :
                𝟙_ V ⟶ ((LV a).obj u ⟶[V] (LV y'.obj).obj y'.act)) ≫
              @inv _ _ _ _ (μ_au y'.obj y'.act) (hIso_au y'.obj y'.act))) = f
        rw [heq]
        dsimp only [f₁]
        rw [curry'_uncurry']
        exact ForgetEnrichment.homOf_homTo V f
      right_inv := fun g => by
        dsimp only
        rw [ForgetEnrichment.homTo_homOf, uncurry'_curry']
        let g₂ : u ⟶ (a ⟶[V] (LV y'.obj).obj y'.act) :=
          uncurry' (X := u) (ForgetEnrichment.homTo V g) ≫ μ_a y'.obj y'.act
        let g₃ : (L_C a).obj u ⟶ ForgetEnrichment.of V ((LV y'.obj).obj y'.act) :=
          adjMateSymm adj_C (a := a) g₂
        let g₃_v : 𝟙_ V ⟶ ((LV a).obj u ⟶[V] (LV y'.obj).obj y'.act) := ForgetEnrichment.homTo V g₃
        have hg₃_eq : (g₃_v ≫ @inv _ _ _ _ (μ_au y'.obj y'.act) (hIso_au y'.obj y'.act)) ≫
              μ_au y'.obj y'.act = g₃_v := by
          rw [Category.assoc,
            @IsIso.inv_hom_id _ _ _ _ (μ_au y'.obj y'.act) (hIso_au y'.obj y'.act),
            Category.comp_id]
        have hhom_eq : toLHom ((g₃_v ≫ @inv _ _ _ _ (μ_au y'.obj y'.act) (hIso_au y'.obj y'.act)) ≫
              μ_au y'.obj y'.act) = g₃ := by
          rw [hg₃_eq]; exact ForgetEnrichment.homOf_homTo V g₃
        change ForgetEnrichment.homOf V (curry' (X := u) -- unfold adjunction mate/unit
            (adjMate adj_C (a := a) (toLHom
              ((g₃_v ≫ @inv _ _ _ _ (μ_au y'.obj y'.act) (hIso_au y'.obj y'.act)) ≫
                μ_au y'.obj y'.act)) ≫
              @inv _ _ _ _ (μ_a y'.obj y'.act) (hIso_a y'.obj y'.act))) = g
        rw [hhom_eq]
        have hmate : adjMate adj_C (a := a) g₃ = g₂ := adjMate_adjMateSymm adj_C g₂
        rw [hmate]
        dsimp only [g₂]
        rw [Category.assoc, @IsIso.hom_inv_id _ _ _ _ (μ_a y'.obj y'.act) (hIso_a y'.obj y'.act)]
        rw [show uncurry' (X := u) (ForgetEnrichment.homTo V g) ≫
            𝟙 ((a ⟶[V] y'.obj) ⊗ y'.act) = uncurry' (X := u) (ForgetEnrichment.homTo V g) from
          Category.comp_id _, curry'_uncurry']
        exact ForgetEnrichment.homOf_homTo V g }
  NatIso.ofComponents (fun y => (eObj (ForgetEnrichment.to V y)).toIso) (fun {y z} h => by
    ext f
    change (eObj (ForgetEnrichment.to V z)).toFun (f ≫ h) = -- unfold definitional equality
      (eObj (ForgetEnrichment.to V y)).toFun f ≫ h
    dsimp only [eObj]
    apply homTo_injective
    apply uncurry'_injective (X := u)
    let y' := ForgetEnrichment.to V y
    let z' := ForgetEnrichment.to V z
    let F := (liftToCompletion LV vadj (EnrichedFunctor.id V C)).forget
    let fhMor : ForgetEnrichment.of V ((LV y'.obj).obj y'.act) ⟶
        ForgetEnrichment.of V ((LV z'.obj).obj z'.act) := F.map h
    let fh : 𝟙_ V ⟶ ((LV y'.obj).obj y'.act ⟶[V] (LV z'.obj).obj z'.act) :=
      ForgetEnrichment.homTo V fhMor
    have hcomp_au : uncurry' (X := 𝟙_ V) (ForgetEnrichment.homTo V (f ≫ h)) ≫
          μ_au z'.obj z'.act =
        (uncurry' (X := 𝟙_ V) (ForgetEnrichment.homTo V f) ≫ μ_au y'.obj y'.act) ≫
          ePostComp (V := V) ((LV a).obj u) fh := by
      have h1 := uncurry'_homTo_comp_completion (a := (LV a).obj u) (u := 𝟙_ V)
        (b := y'.obj) (v := y'.act) (c := z'.obj) (w := z'.act) f h
      have h2 := liftId_forget_map_naturality LV vadj ((LV a).obj u) (b := y'.obj) (v := y'.act)
        (c := z'.obj) (w := z'.act) h
      have h1' : uncurry' (X := 𝟙_ V) (ForgetEnrichment.homTo V (f ≫ h)) ≫ μ_au z'.obj z'.act =
          uncurry' (X := 𝟙_ V) (ForgetEnrichment.homTo V f) ≫
            (((LV a).obj u ⟶[V] y'.obj) ◁ uncurry' (X := y'.act) (ForgetEnrichment.homTo V h)) ≫
            (α_ ((LV a).obj u ⟶[V] y'.obj) (y'.obj ⟶[V] z'.obj) z'.act).inv ≫
            (eComp V ((LV a).obj u) y'.obj z'.obj ▷ z'.act) ≫ μ_au z'.obj z'.act := by
        calc uncurry' (X := 𝟙_ V) (ForgetEnrichment.homTo V (f ≫ h)) ≫ μ_au z'.obj z'.act
            = (uncurry' (X := 𝟙_ V) (ForgetEnrichment.homTo V f) ≫
                (((LV a).obj u ⟶[V] y'.obj) ◁ uncurry' (X := y'.act) (ForgetEnrichment.homTo V h)) ≫
                (α_ ((LV a).obj u ⟶[V] y'.obj) (y'.obj ⟶[V] z'.obj) z'.act).inv ≫
                (eComp V ((LV a).obj u) y'.obj z'.obj ▷ z'.act)) ≫ μ_au z'.obj z'.act :=
              congrArg (· ≫ μ_au z'.obj z'.act) h1
          _ = _ := by simp only [Category.assoc]
      rw [h1']
      exact (congrArg (uncurry' (X := 𝟙_ V) (ForgetEnrichment.homTo V f) ≫ ·) h2.symm).trans
        (Category.assoc _ _ _).symm
    let w_y : u ⟶ (a ⟶[V] y'.obj) ⊗ y'.act :=
      adjMate adj_C (a := a) (toLHom
        (uncurry' (X := 𝟙_ V) (ForgetEnrichment.homTo V f) ≫ μ_au y'.obj y'.act)) ≫
        @inv _ _ _ _ (μ_a y'.obj y'.act) (hIso_a y'.obj y'.act)
    have hcomp_a : uncurry' (X := u) (ForgetEnrichment.homTo V
          ((ForgetEnrichment.homOf V (curry' (X := u) w_y) :
              ForgetEnrichment.of V (Completion.mk a u) ⟶ ForgetEnrichment.of V y') ≫ h)) =
        w_y ≫ ((a ⟶[V] y'.obj) ◁ uncurry' (X := y'.act) (ForgetEnrichment.homTo V h)) ≫
          (α_ (a ⟶[V] y'.obj) (y'.obj ⟶[V] z'.obj) z'.act).inv ≫
          (eComp V a y'.obj z'.obj ▷ z'.act) := by
      have h1 := uncurry'_homTo_comp_completion (a := a) (u := u)
        (b := y'.obj) (v := y'.act) (c := z'.obj) (w := z'.act)
        (ForgetEnrichment.homOf V (curry' (X := u) w_y)) h
      have h2 : uncurry' (X := u) (ForgetEnrichment.homTo V
            (ForgetEnrichment.homOf V (curry' (X := u) w_y) :
              ForgetEnrichment.of V (Completion.mk a u) ⟶ ForgetEnrichment.of V y')) = w_y := by
        rw [ForgetEnrichment.homTo_homOf, uncurry'_curry']
      exact h1.trans (congrArg (· ≫ _) h2)
    change uncurry' (X := u) (ForgetEnrichment.homTo V -- unfold currying/`ForgetEnrichment`
        ((ForgetEnrichment.homOf V (curry' (X := u)
          (adjMate adj_C (a := a) (toLHom
            (uncurry' (X := 𝟙_ V) (ForgetEnrichment.homTo V (f ≫ h)) ≫ μ_au z'.obj z'.act)) ≫
            @inv _ _ _ _ (μ_a z'.obj z'.act) (hIso_a z'.obj z'.act))) :
          ForgetEnrichment.of V (Completion.mk a u) ⟶ ForgetEnrichment.of V z'))) =
      uncurry' (X := u) (ForgetEnrichment.homTo V
        ((ForgetEnrichment.homOf V (curry' (X := u) w_y) :
          ForgetEnrichment.of V (Completion.mk a u) ⟶ ForgetEnrichment.of V y') ≫ h))
    rw [ForgetEnrichment.homTo_homOf, uncurry'_curry', hcomp_a, hcomp_au]
    have hpost_eq : (adjMate adj_C (a := a) (toLHom
            ((uncurry' (X := 𝟙_ V) (ForgetEnrichment.homTo V f) ≫ μ_au y'.obj y'.act) ≫
              ePostComp (V := V) ((LV a).obj u) fh)) ≫
            @inv _ _ _ _ (μ_a z'.obj z'.act) (hIso_a z'.obj z'.act)) ≫ μ_a z'.obj z'.act =
          (w_y ≫ ((a ⟶[V] y'.obj) ◁ uncurry' (X := y'.act) (ForgetEnrichment.homTo V h)) ≫
            (α_ (a ⟶[V] y'.obj) (y'.obj ⟶[V] z'.obj) z'.act).inv ≫
            (eComp V a y'.obj z'.obj ▷ z'.act)) ≫ μ_a z'.obj z'.act := by
      rw [Category.assoc, @IsIso.inv_hom_id _ _ _ _ (μ_a z'.obj z'.act) (hIso_a z'.obj z'.act)]
      rw [show adjMate adj_C (a := a) (toLHom
          ((uncurry' (X := 𝟙_ V) (ForgetEnrichment.homTo V f) ≫ μ_au y'.obj y'.act) ≫
            ePostComp (V := V) ((LV a).obj u) fh)) ≫ 𝟙 (a ⟶[V] (LV z'.obj).obj z'.act) =
          adjMate adj_C (a := a) (toLHom
            ((uncurry' (X := 𝟙_ V) (ForgetEnrichment.homTo V f) ≫ μ_au y'.obj y'.act) ≫
              ePostComp (V := V) ((LV a).obj u) fh)) from Category.comp_id _]
      have h2 := liftId_forget_map_naturality LV vadj a (b := y'.obj) (v := y'.act)
        (c := z'.obj) (w := z'.act) h
      have hnat_a : ((a ⟶[V] y'.obj) ◁ uncurry' (X := y'.act) (ForgetEnrichment.homTo V h)) ≫
            (α_ (a ⟶[V] y'.obj) (y'.obj ⟶[V] z'.obj) z'.act).inv ≫
            (eComp V a y'.obj z'.obj ▷ z'.act) ≫ μ_a z'.obj z'.act =
          μ_a y'.obj y'.act ≫ ePostComp (V := V) a fh :=
        (show μ_a y'.obj y'.act ≫ ePostComp (V := V) a fh = _ from h2).symm
      dsimp only [w_y]
      simp only [Category.assoc]
      rw [hnat_a, ← Category.assoc (@inv _ _ _ _ (μ_a y'.obj y'.act) (hIso_a y'.obj y'.act)),
        @IsIso.inv_hom_id _ _ _ _ (μ_a y'.obj y'.act) (hIso_a y'.obj y'.act), Category.id_comp]
      have hcomp_f : toLHom
            (uncurry' (X := 𝟙_ V) (ForgetEnrichment.homTo V f) ≫ μ_au y'.obj y'.act ≫
              ePostComp (V := V) ((LV a).obj u) fh) =
          toLHom (uncurry' (X := 𝟙_ V) (ForgetEnrichment.homTo V f) ≫ μ_au y'.obj y'.act) ≫
            fhMor := by
        apply homTo_injective -- unfold `ePostComp`/`ePreComp`
        change (uncurry' (X := 𝟙_ V) (ForgetEnrichment.homTo V f) ≫ μ_au y'.obj y'.act ≫
            ePostComp (V := V) ((LV a).obj u) fh) = _
        rw [ForgetEnrichment.homTo_comp] -- unfold currying/`ForgetEnrichment`
        change _ = ((λ_ (𝟙_ V)).inv ≫ ((uncurry' (X := 𝟙_ V) (ForgetEnrichment.homTo V f) ≫
            μ_au y'.obj y'.act) ⊗ₘ fh)) ≫
            eComp V ((LV a).obj u) ((LV y'.obj).obj y'.act) ((LV z'.obj).obj z'.act)
        dsimp only [ePostComp]
        rw [← Category.assoc (uncurry' (X := 𝟙_ V) (ForgetEnrichment.homTo V f)),
          rightUnitor_inv_naturality_assoc, ← Category.assoc (_ ▷ 𝟙_ V), ← tensorHom_def]
        have hlr : (λ_ (𝟙_ V)).inv = (ρ_ (𝟙_ V)).inv := by monoidal
        rw [hlr, Category.assoc]
      rw [hcomp_f, adjMate_comp_right]
    exact (@cancel_mono _ _ _ _ _ (μ_a z'.obj z'.act)
      (@IsIso.mono_of_iso _ _ _ _ _ (hIso_a z'.obj z'.act)) _ _).mp hpost_eq)

/-- Under the Yoneda correspondence of Proposition 5.11, `𝟙 (a ◁ u ◀ 1_V)` maps to `τ_{a ◀ u}`,
so `τ_{a ◀ u}` is an isomorphism in `C̄^V`. -/
lemma tauVNatTrans_app_isIso_of_repTensored {C : Type uC} [EnrichedCategory V C]
    (LV : C → EnrichedFunctor V V C)
    (vadj : ∀ x : C, VAdjunction (LV x) (vRepFunctor V C x))
    (a : C) (u : V)
    (hRep_a : let L_C := fun x : C => (vhatForgetEquiv V).inverse ⋙ (LV x).forget
      let adj_C := fun x : C => underlyingAdjOfVRepVAdj (vadj x)
      IsTensoredVFunctor L_C adj_C (vhatLeftFunctor V) (vhatLeftAdj V) (vRepFunctor V C a))
    (hRep_au : let L_C := fun x : C => (vhatForgetEquiv V).inverse ⋙ (LV x).forget
      let adj_C := fun x : C => underlyingAdjOfVRepVAdj (vadj x)
      IsTensoredVFunctor L_C adj_C (vhatLeftFunctor V) (vhatLeftAdj V)
        (vRepFunctor V C ((LV a).obj u))) :
    IsIso (ForgetEnrichment.homOf V ((tauVNatTrans LV vadj).app (Completion.mk a u))) := by
  let iso := completionCoyonedaIso LV vadj a u hRep_a hRep_au
  let x₁ : ForgetEnrichment V (Completion V C) :=
    ForgetEnrichment.of V (Completion.mk ((LV a).obj u) (𝟙_ V))
  let x₂ : ForgetEnrichment V (Completion V C) :=
    ForgetEnrichment.of V (Completion.mk a u)
  let e : x₂ ≅ x₁ := (Coyoneda.fullyFaithful.preimageIso iso).unop
  have he : e.hom = ForgetEnrichment.homOf V ((tauVNatTrans LV vadj).app (Completion.mk a u)) := by
    let L_C := fun x : C => (vhatForgetEquiv V).inverse ⋙ (LV x).forget
    let adj_C := fun x : C => underlyingAdjOfVRepVAdj (vadj x)
    let d := (LV a).obj u
    let μ_a : (a ⟶[V] d) ⊗ 𝟙_ V ⟶ (a ⟶[V] (LV d).obj (𝟙_ V)) :=
      ((a ⟶[V] d) ◁ vadjUnit vadj d (𝟙_ V)) ≫ eComp V a d ((LV d).obj (𝟙_ V))
    have hIso_a : IsIso μ_a :=
      (isIso_enrichedLaxitor_vRepFunctor_iff L_C adj_C a (ForgetEnrichment.of V d) (𝟙_ V)).mp
        (hRep_a (ForgetEnrichment.of V d) (𝟙_ V))
    let toLHom : {e' : C} → (𝟙_ V ⟶ (d ⟶[V] e')) → ((L_C a).obj u ⟶ ForgetEnrichment.of V e') :=
      fun k => ForgetEnrichment.homOf V k
    have hstep1 : uncurry' (X := 𝟙_ V) (ForgetEnrichment.homTo V (𝟙 x₁)) ≫
          (((d ⟶[V] d) ◁ vadjUnit vadj d (𝟙_ V)) ≫ eComp V d d ((LV d).obj (𝟙_ V))) =
        vadjUnit vadj d (𝟙_ V) := by
      rw [ForgetEnrichment.homTo_id] -- unfold currying/`ForgetEnrichment`
      change uncurry' (X := 𝟙_ V) (curry' (X := 𝟙_ V) ((λ_ (𝟙_ V)).inv ≫ (eId V d ▷ 𝟙_ V))) ≫ _ = _
      rw [uncurry'_curry', Category.assoc, ← Category.assoc (eId V d ▷ 𝟙_ V), ← tensorHom_def,
        tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc, e_id_comp,
        Category.comp_id]
    have hstep2 : adjMate adj_C (a := a) (toLHom (vadjUnit vadj d (𝟙_ V))) =
        vadjUnit vadj a u ≫ (ρ_ (a ⟶[V] d)).inv ≫ μ_a := rfl
    change ForgetEnrichment.homOf V (curry' (X := u) -- unfold adjunction mate/unit
        (adjMate adj_C (a := a) (toLHom
          (uncurry' (X := 𝟙_ V) (ForgetEnrichment.homTo V (𝟙 x₁)) ≫
            (((d ⟶[V] d) ◁ vadjUnit vadj d (𝟙_ V)) ≫ eComp V d d ((LV d).obj (𝟙_ V))))) ≫
          @inv _ _ _ _ μ_a hIso_a)) =
      (ForgetEnrichment.homOf V (curry' (X := u) (vadjUnit vadj a u ≫ (ρ_ (a ⟶[V] d)).inv)) :
        x₂ ⟶ x₁)
    rw [hstep1, hstep2, Category.assoc, Category.assoc,
      @IsIso.hom_inv_id _ _ _ _ μ_a hIso_a, Category.comp_id]
  rw [← he]; exact Iso.isIso_hom e

/-- Functorial action of morphisms `f : u ⟶ v` in `V` on `a ◀ u ⟶ a ◀ v` in `C̄^V`. -/
lemma completion_actMap_comp {C : Type uC} [EnrichedCategory V C] (a : C) {u v w : V}
    (f : u ⟶ v) (g : v ⟶ w) :
    (ForgetEnrichment.homOf V (curry' (X := u) (f ≫ (λ_ v).inv ≫ (eId V a ▷ v))) :
        ForgetEnrichment.of V (Completion.mk a u) ⟶ ForgetEnrichment.of V (Completion.mk a v)) ≫
      ForgetEnrichment.homOf V (curry' (X := v) (g ≫ (λ_ w).inv ≫ (eId V a ▷ w))) =
    (ForgetEnrichment.homOf V (curry' (X := u) ((f ≫ g) ≫ (λ_ w).inv ≫ (eId V a ▷ w))) :
      ForgetEnrichment.of V (Completion.mk a u) ⟶ ForgetEnrichment.of V (Completion.mk a w)) := by
  apply homTo_injective
  apply uncurry'_injective (X := u)
  rw [uncurry'_homTo_comp_completion, ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_homOf,
    ForgetEnrichment.homTo_homOf, uncurry'_curry', uncurry'_curry', uncurry'_curry']
  simp only [whiskerLeft_comp, Category.assoc]
  rw [← whisker_exchange_assoc (eId V a) g, ← leftUnitor_inv_naturality_assoc g]
  have h1 : (λ_ w).inv ≫ (eId V a ▷ w) ≫ ((a ⟶[V] a) ◁ (λ_ w).inv) ≫
        ((a ⟶[V] a) ◁ (eId V a ▷ w)) ≫ (α_ (a ⟶[V] a) (a ⟶[V] a) w).inv ≫ (eComp V a a a ▷ w) =
      (λ_ w).inv ≫ (eId V a ▷ w) := by
    rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc,
      associator_inv_naturality_middle_assoc, associator_inv_naturality_left_assoc]
    have hco : (λ_ (𝟙_ V ⊗ w)).inv ≫ (α_ (𝟙_ V) (𝟙_ V) w).inv = (λ_ (𝟙_ V)).inv ▷ w := by monoidal
    rw [reassoc_of% hco, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
      ← comp_whiskerRight]
    have hid : (λ_ (𝟙_ V)).inv ≫ (eId V a ▷ 𝟙_ V) ≫ ((a ⟶[V] a) ◁ eId V a) ≫ eComp V a a a =
        eId V a := by
      rw [← Category.assoc (eId V a ▷ 𝟙_ V), ← tensorHom_def, tensorHom_def', Category.assoc,
        ← leftUnitor_inv_naturality_assoc, e_id_comp, Category.comp_id]
    simp only [Category.assoc]
    rw [hid]
  rw [h1]

/-- An isomorphism `u ≅ v` in `V` induces an isomorphism `a ◀ u ≅ a ◀ v` in `C̄^V`. -/
@[expose]
noncomputable def completionActIso {C : Type uC} [EnrichedCategory V C] (a : C) {u v : V}
    (e : u ≅ v) :
    ForgetEnrichment.of V (Completion.mk a u) ≅ ForgetEnrichment.of V (Completion.mk a v) where
  hom := ForgetEnrichment.homOf V (curry' (X := u) (e.hom ≫ (λ_ v).inv ≫ (eId V a ▷ v)))
  inv := ForgetEnrichment.homOf V (curry' (X := v) (e.inv ≫ (λ_ u).inv ≫ (eId V a ▷ u)))
  hom_inv_id := by
    rw [completion_actMap_comp, Iso.hom_inv_id, Category.id_comp]
    apply homTo_injective; rw [ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_id]; rfl
  inv_hom_id := by
    rw [completion_actMap_comp, Iso.inv_hom_id, Category.id_comp]
    apply homTo_injective; rw [ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_id]; rfl

/-- In `C̄^V`, `μ^I_{a, u}` factors as `(completionActIso a (λ_ u)).hom ≫ τ_{a ◀ u}`. -/
lemma enrichedLaxitor_inclusion_eq_actIso_comp_tau {C : Type uC} [EnrichedCategory V C]
    (LV : C → EnrichedFunctor V V C)
    (vadj : ∀ x : C, VAdjunction (LV x) (vRepFunctor V C x)) (a : C) (u : V) :
    let L_C := fun x : C => (vhatForgetEquiv V).inverse ⋙ (LV x).forget
    let adj_C := fun x : C => underlyingAdjOfVRepVAdj (vadj x)
    (enrichedLaxitor L_C adj_C completionLeftFunctor completionLeftAdj
        (inclusionVFunctor V C) (ForgetEnrichment.of V a) u :
        ForgetEnrichment.of V (Completion.mk a (𝟙_ V ⊗ u)) ⟶
          ForgetEnrichment.of V (Completion.mk ((LV a).obj u) (𝟙_ V))) =
      (completionActIso a (λ_ u)).hom ≫
        ForgetEnrichment.homOf V ((tauVNatTrans LV vadj).app (Completion.mk a u)) := by
  intro L_C adj_C
  apply homTo_injective
  let m : 𝟙_ V ⟶ (ihom (𝟙_ V ⊗ u)).obj ((a ⟶[V] (LV a).obj u) ⊗ 𝟙_ V) :=
    ForgetEnrichment.homTo V (enrichedLaxitor L_C adj_C completionLeftFunctor completionLeftAdj
      (inclusionVFunctor V C) (ForgetEnrichment.of V a) u)
  have hm : m = curry' (X := 𝟙_ V ⊗ u)
      ((λ_ u).hom ≫ vadjUnit vadj a u ≫ (ρ_ (a ⟶[V] (LV a).obj u)).inv) :=
    enrichedLaxitor_inclusion_homTo L_C adj_C a u
  let t : 𝟙_ V ⟶ (ihom u).obj ((a ⟶[V] (LV a).obj u) ⊗ 𝟙_ V) :=
    curry' (vadjUnit vadj a u ≫ (ρ_ (a ⟶[V] (LV a).obj u)).inv)
  change m = ForgetEnrichment.homTo V -- unfold `ForgetEnrichment` hom
      ((completionActIso a (λ_ u)).hom ≫
        (ForgetEnrichment.homOf V t :
          ForgetEnrichment.of V (Completion.mk a u) ⟶
            ForgetEnrichment.of V (Completion.mk ((LV a).obj u) (𝟙_ V))))
  apply uncurry'_injective (X := 𝟙_ V ⊗ u)
  rw [hm, uncurry'_homTo_comp_completion]
  dsimp only [completionActIso, t]
  rw [ForgetEnrichment.homTo_homOf, ForgetEnrichment.homTo_homOf,
    uncurry'_curry', uncurry'_curry', uncurry'_curry']
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc (eId V a), ← leftUnitor_inv_naturality_assoc]
  dsimp only [ForgetEnrichment.to, ForgetEnrichment.of, Completion.obj, Completion.act]
  rw [associator_inv_naturality_left_assoc]
  have hco : (λ_ ((a ⟶[V] (LV a).obj u) ⊗ 𝟙_ V)).inv ≫
      (α_ (𝟙_ V) (a ⟶[V] (LV a).obj u) (𝟙_ V)).inv =
      (λ_ (a ⟶[V] (LV a).obj u)).inv ▷ 𝟙_ V := by monoidal
  rw [reassoc_of% hco, ← comp_whiskerRight_assoc, ← comp_whiskerRight,
    -- Unfold enriched composition `eComp` and identity `eId`.
    show ((λ_ (a ⟶[V] (LV a).obj u)).inv ≫ eId V a ▷ (a ⟶[V] (LV a).obj u)) ≫
        eComp V a a ((LV a).obj u) = 𝟙 _ by rw [Category.assoc, e_id_comp],
    id_whiskerRight, Category.comp_id]

/-- Theorem 5.12 / Theorem 1.6 (`thm:WhenTensoredIsEquivalentToCompletion`): Let `C` be a
tensored `V`-category (witnessed by `LV` and `vadj`). The following four conditions are
equivalent:
1. Every `V`-representable functor `C(a → -) : C → V̂` is tensored.
2. The inclusion `V`-functor `I : C → C̄` is tensored.
3. The `1_V`-graded `V`-natural transformation `τ : id^{C̄} ⇒ id̄^C ∘ I` is a `V`-natural
   isomorphism.
4. `I : C → C̄` and `id̄^C : C̄ → C` witness a `V`-equivalence `C ≃_V C̄`. -/
theorem whenTensoredIsEquivalentToCompletion {C : Type uC} [EnrichedCategory V C]
    (LV : C → EnrichedFunctor V V C)
    (vadj : ∀ x : C, VAdjunction (LV x) (vRepFunctor V C x)) :
    let L_C := fun x : C => (vhatForgetEquiv V).inverse ⋙ (LV x).forget
    let adj_C := fun x : C => underlyingAdjOfVRepVAdj (vadj x)
    List.TFAE
      [ ∀ a : C, IsTensoredVFunctor L_C adj_C (vhatLeftFunctor V) (vhatLeftAdj V)
          (vRepFunctor V C a),
        IsTensoredVFunctor L_C adj_C completionLeftFunctor completionLeftAdj
          (inclusionVFunctor V C),
        ∀ x : Completion V C, IsIso (ForgetEnrichment.homOf V ((tauVNatTrans LV vadj).app x)),
        ∃ e : VEquivalence V C (Completion V C),
          e.functor = inclusionVFunctor V C ∧
          e.inverse = liftToCompletion LV vadj (EnrichedFunctor.id V C) ] := by
  intro L_C adj_C
  tfae_have 1 → 3 := fun h1 x =>
    tauVNatTrans_app_isIso_of_repTensored LV vadj x.obj x.act (h1 x.obj) (h1 ((LV x.obj).obj x.act))
  tfae_have 3 ↔ 2 := by
    constructor
    · intro h3 a u
      have hfac := enrichedLaxitor_inclusion_eq_actIso_comp_tau LV vadj (ForgetEnrichment.to V a) u
      -- Unfold `enrichedLaxitor` definition.
      change IsIso (enrichedLaxitor L_C adj_C completionLeftFunctor completionLeftAdj
        (inclusionVFunctor V C) (ForgetEnrichment.of V (ForgetEnrichment.to V a)) u)
      rw [hfac]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _)
        (h3 (Completion.mk (ForgetEnrichment.to V a) u))
    · intro h2 x
      have hfac := enrichedLaxitor_inclusion_eq_actIso_comp_tau LV vadj x.obj x.act
      have hμ : IsIso ((completionActIso x.obj (λ_ x.act)).hom ≫
          ForgetEnrichment.homOf V ((tauVNatTrans LV vadj).app x)) := by
        rw [← hfac]; exact h2 (ForgetEnrichment.of V x.obj) x.act
      have heq : ForgetEnrichment.homOf V ((tauVNatTrans LV vadj).app x) =
          (completionActIso x.obj (λ_ x.act)).inv ≫
            ((completionActIso x.obj (λ_ x.act)).hom ≫
              ForgetEnrichment.homOf V ((tauVNatTrans LV vadj).app x)) := by
        rw [Iso.inv_hom_id_assoc]; rfl
      rw [heq]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_inv _) hμ
  tfae_have 3 → 4 := fun h3 =>
    ⟨{ functor := inclusionVFunctor V C
       inverse := liftToCompletion LV vadj (EnrichedFunctor.id V C)
       unitIso := inclusionCompLiftIso LV vadj (EnrichedFunctor.id V C)
       counitIso := (VNatIso.ofIsIso (tauVNatTrans LV vadj) h3).symm }, rfl, rfl⟩
  tfae_have 4 → 1 := by
    rintro ⟨e, _, hG⟩ a b v
    rw [isIso_enrichedLaxitor_vRepFunctor_iff]
    let b' := ForgetEnrichment.to V b
    let x := Completion.mk a (𝟙_ V)
    let y := Completion.mk b' v
    have hMapIso : IsIso ((liftToCompletion LV vadj (EnrichedFunctor.id V C)).map x y) := by
      rw [← hG]; exact vEquivalence_isIso_inverse_map e x y
    let μ : (a ⟶[V] b') ⊗ v ⟶ (a ⟶[V] (LV b').obj v) :=
      ((a ⟶[V] b') ◁ vadjUnit vadj b' v) ≫ eComp V a b' ((LV b').obj v)
    have hfac : (ihom (𝟙_ V)).map μ =
        (liftToCompletion LV vadj (EnrichedFunctor.id V C)).map x y ≫
          (vadjHomIso vadj a ((LV b').obj v) (𝟙_ V)).hom := by
      dsimp only [liftToCompletion, x, y, μ, EnrichedFunctor.id]
      rw [id_tensorHom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hIhomIso : IsIso ((ihom (𝟙_ V)).map μ) := by
      rw [hfac]; exact @IsIso.comp_isIso _ _ _ _ _ _ _ hMapIso (Iso.isIso_hom _)
    have hNat : μ = (ihomUnitIso (V := V) ((a ⟶[V] b') ⊗ v)).hom ≫ (ihom (𝟙_ V)).map μ ≫
        (ihomUnitIso (V := V) (a ⟶[V] (LV b').obj v)).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_natural_left, uncurry_eq, uncurry_eq, ihom.ev_naturality,
        ← Category.assoc (𝟙_ V ◁ (ihomUnitIso (V := V) ((a ⟶[V] b') ⊗ v)).hom), ← uncurry_eq,
        ← uncurry_eq]
      dsimp only [ihomUnitIso]
      rw [uncurry_curry, uncurry_curry, leftUnitor_naturality]
    change IsIso μ -- unfold `IsIso`/`IsEquivalence` goal
    rw [hNat]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _)
      (@IsIso.comp_isIso _ _ _ _ _ _ _ hIhomIso (Iso.isIso_inv _))
  tfae_finish

end WhenEquiv

/-! ### Section 5.4: Completion and Rigidity of `V` -/

section Rigidity

/-- Explicit curried formula for the laxitor `μ^{V̂(v → -)}_{b, w} : [v, b] ⊗ w ⟶ [v, b ⊗ w]`. -/
lemma vhat_vRepFunctor_laxitor_eq (v b w : V) :
    (vhatForgetEquiv V).functor.map
        (enrichedLaxitor (vhatLeftFunctor V) (vhatLeftAdj V)
          (vhatLeftFunctor V) (vhatLeftAdj V)
          (vRepFunctor V V v) (ForgetEnrichment.of V b) w) =
      curry ((α_ v ((ihom v).obj b) w).inv ≫ ((ihom.ev v).app b ▷ w)) := by
  rw [vhatForgetEquiv_functor_map_enrichedLaxitor_vRepFunctor]
  apply uncurry_injective
  let u : w ⟶ (ihom b).obj (b ⊗ w) := (ihom.coev b).app w
  have hu : (adjUnit (vhatLeftAdj V) b w : w ⟶ (ihom b).obj (b ⊗ w)) = u :=
    adjUnit_vhatLeftAdj b w -- unfold adjunction mate/unit
  change uncurry (((ihom v).obj b ◁ (adjUnit (vhatLeftAdj V) b w : w ⟶ (ihom b).obj (b ⊗ w))) ≫
      MonoidalClosed.comp v b (b ⊗ w)) =
    uncurry (curry ((α_ v ((ihom v).obj b) w).inv ≫ ((ihom.ev v).app b ▷ w)))
  rw [uncurry_curry, hu] -- unfold `MonoidalClosed` self-enrichment
  change uncurry (((ihom v).obj b ◁ u) ≫ MonoidalClosed.comp v b (b ⊗ w)) = _
  rw [← id_tensorHom, uncurry_tensor_monoidalClosed_comp, uncurry_id_eq_ev]
  -- Unfold `MonoidalClosed` self-enriched composition.
  change (α_ v ((ihom v).obj b) w).inv ≫ ((ihom.ev v).app b ▷ w) ≫ uncurry ((ihom.coev b).app w) = _
  rw [show uncurry ((ihom.coev b).app w) = 𝟙 (b ⊗ w) from uncurry_ihom_coev b w]
  dsimp only [Functor.id_obj]; rw [Category.comp_id]

/-- Lemma 5.14 (`lem:RigidCharacterization`): For a single object `v : V`, the `V`-representable
functor `V̂(v → -) : V̂ → V̂` is tensored if and only if `v` has a left dual in Mathlib's
convention (`HasLeftDual v`, i.e., an exact pairing `(ᘁv, v)` with `ev : v ⊗ ᘁv ⟶ 1_V` and
`coev : 1_V ⟶ ᘁv ⊗ v`, matching the paper's right dual `v*`). -/
theorem vhat_vRepFunctor_isTensored_iff_hasLeftDual (v : V) :
    IsTensoredVFunctor (vhatLeftFunctor V) (vhatLeftAdj V)
        (vhatLeftFunctor V) (vhatLeftAdj V) (vRepFunctor V V v) ↔
      Nonempty (HasLeftDual v) := by
  constructor
  · intro hTens
    let vDual : V := (ihom v).obj (𝟙_ V)
    let ev : v ⊗ vDual ⟶ 𝟙_ V := (ihom.ev v).app (𝟙_ V)
    let μ : vDual ⊗ v ⟶ (ihom v).obj (𝟙_ V ⊗ v) :=
      curry ((α_ v vDual v).inv ≫ (ev ▷ v))
    have hμIso : IsIso μ := by
      have h1 := isIso_map_of (vhatForgetEquiv V).functor _
        (hTens (ForgetEnrichment.of V (𝟙_ V)) v)
      rwa [vhat_vRepFunctor_laxitor_eq] at h1
    let coev : 𝟙_ V ⟶ vDual ⊗ v :=
      MonoidalClosed.id v ≫ (ihom v).map (λ_ v).inv ≫ @inv _ _ _ _ μ hμIso
    have hsnake1 : v ◁ coev ≫ (α_ v vDual v).inv ≫ (ev ▷ v) = (ρ_ v).hom ≫ (λ_ v).inv := by
      have hμu : uncurry μ = (α_ v vDual v).inv ≫ (ev ▷ v) := uncurry_curry _
      rw [← hμu, ← uncurry_natural_left]
      dsimp only [coev]
      rw [Category.assoc, Category.assoc, @IsIso.inv_hom_id _ _ _ _ μ hμIso, Category.comp_id,
        uncurry_natural_left, uncurry_eq, ihom.ev_naturality,
        ← Category.assoc (v ◁ MonoidalClosed.id v), ← uncurry_eq, uncurry_monoidalClosed_id]
    have hsnake2 : coev ▷ vDual ≫ (α_ vDual v vDual).hom ≫ (vDual ◁ ev) =
        (λ_ vDual).hom ≫ (ρ_ vDual).inv := by
      rw [Iso.eq_comp_inv]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_eq, uncurry_eq, whiskerLeft_comp, whiskerLeft_comp,
        Category.assoc, Category.assoc] -- unfold rigid duality evaluation
      change v ◁ (coev ▷ vDual) ≫ v ◁ (α_ vDual v vDual).hom ≫ v ◁ (vDual ◁ ev) ≫
          v ◁ (ρ_ vDual).hom ≫ ev = v ◁ (λ_ vDual).hom ≫ ev
      have hswap : (v ◁ (coev ▷ vDual)) ≫ (v ◁ (α_ vDual v vDual).hom) ≫
            (v ◁ (vDual ◁ ev)) ≫ (v ◁ (ρ_ vDual).hom) ≫ ev =
          (α_ v (𝟙_ V) vDual).inv ≫
            ((v ◁ coev ≫ (α_ v vDual v).inv ≫ (ev ▷ v)) ▷ vDual) ≫
            ((λ_ v).hom ▷ vDual) ≫ ev := by
        have hstep1 : (v ◁ (coev ▷ vDual)) ≫ (v ◁ (α_ vDual v vDual).hom) ≫
              (v ◁ (vDual ◁ ev)) ≫ (v ◁ (ρ_ vDual).hom) ≫ ev =
            (α_ v (𝟙_ V) vDual).inv ≫ ((v ◁ coev) ▷ vDual) ≫
              ((α_ v vDual v).inv ▷ vDual) ≫ (α_ (v ⊗ vDual) v vDual).hom ≫
              ((v ⊗ vDual) ◁ ev) ≫ (ρ_ (v ⊗ vDual)).hom ≫ ev := by
          have hco1 : (v ◁ (coev ▷ vDual)) =
              (α_ v (𝟙_ V) vDual).inv ≫ ((v ◁ coev) ▷ vDual) ≫ (α_ v (vDual ⊗ v) vDual).hom := by
            rw [Iso.eq_inv_comp, associator_naturality_middle]
          have hco2 : (α_ v (vDual ⊗ v) vDual).hom ≫ (v ◁ (α_ vDual v vDual).hom) ≫
                (v ◁ (vDual ◁ ev)) =
              ((α_ v vDual v).inv ▷ vDual) ≫ (α_ (v ⊗ vDual) v vDual).hom ≫
                ((v ⊗ vDual) ◁ ev) ≫ (α_ v vDual (𝟙_ V)).hom := by
            have hp : (α_ v (vDual ⊗ v) vDual).hom ≫ (v ◁ (α_ vDual v vDual).hom) =
                ((α_ v vDual v).inv ▷ vDual) ≫ (α_ (v ⊗ vDual) v vDual).hom ≫
                  (α_ v vDual (v ⊗ vDual)).hom := by monoidal
            rw [reassoc_of% hp, associator_naturality_right]
          have hco3 : (α_ v vDual (𝟙_ V)).hom ≫ (v ◁ (ρ_ vDual).hom) = (ρ_ (v ⊗ vDual)).hom := by
            monoidal
          rw [hco1, Category.assoc, Category.assoc, reassoc_of% hco2, reassoc_of% hco3]
        have hdisj : ((v ⊗ vDual) ◁ ev) ≫ (ρ_ (v ⊗ vDual)).hom ≫ ev =
            (ev ▷ (v ⊗ vDual)) ≫ (λ_ (v ⊗ vDual)).hom ≫ ev := by
          rw [← rightUnitor_naturality ev, ← leftUnitor_naturality ev,
            ← Category.assoc ((v ⊗ vDual) ◁ ev), ← Category.assoc (ev ▷ (v ⊗ vDual)),
            (whisker_exchange ev ev).symm]
          have hlr : (ρ_ (𝟙_ V)).hom = (λ_ (𝟙_ V)).hom := by monoidal
          rw [Category.assoc, Category.assoc, hlr]
        rw [hstep1, hdisj]
        simp only [comp_whiskerRight, Category.assoc]
        have hco4 : (α_ (v ⊗ vDual) v vDual).hom ≫ (ev ▷ (v ⊗ vDual)) ≫
              (λ_ (v ⊗ vDual)).hom =
            ((ev ▷ v) ▷ vDual) ≫ (α_ (𝟙_ V) v vDual).hom ≫ (λ_ (v ⊗ vDual)).hom := by
          rw [← associator_naturality_left_assoc]
        have hco5 : (α_ (𝟙_ V) v vDual).hom ≫ (λ_ (v ⊗ vDual)).hom = (λ_ v).hom ▷ vDual := by
          monoidal
        rw [reassoc_of% hco4, reassoc_of% hco5]
      rw [hswap, hsnake1]
      simp only [comp_whiskerRight, Category.assoc]
      have htri : (α_ v (𝟙_ V) vDual).inv ≫ ((ρ_ v).hom ▷ vDual) = v ◁ (λ_ vDual).hom := by
        monoidal
      rw [reassoc_of% htri, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
        Category.id_comp]
    exact ⟨{ leftDual := vDual
             exact :=
               { coevaluation' := coev
                 evaluation' := ev
                 coevaluation_evaluation' := hsnake1
                 evaluation_coevaluation' := hsnake2 } }⟩
  · rintro ⟨hLD⟩
    let ψ (X : V) : (ihom v).obj X ≅ (ᘁv) ⊗ X :=
      { hom := (λ_ ((ihom v).obj X)).inv ≫ (η_ (ᘁv) v ▷ (ihom v).obj X) ≫
          (α_ (ᘁv) v ((ihom v).obj X)).hom ≫ ((ᘁv) ◁ (ihom.ev v).app X)
        inv := curry ((α_ v (ᘁv) X).inv ≫ (ε_ (ᘁv) v ▷ X) ≫ (λ_ X).hom)
        hom_inv_id := by
          apply uncurry_injective
          rw [uncurry_natural_left, uncurry_curry, uncurry_id_eq_ev]
          simp only [whiskerLeft_comp, Category.assoc]
          rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
            leftUnitor_naturality]
          have hsnake : v ◁ (λ_ ((ihom v).obj X)).inv ≫ v ◁ (η_ (ᘁv) v ▷ (ihom v).obj X) ≫
                v ◁ (α_ (ᘁv) v ((ihom v).obj X)).hom ≫ (α_ v (ᘁv) (v ⊗ (ihom v).obj X)).inv ≫
                (ε_ (ᘁv) v ▷ (v ⊗ (ihom v).obj X)) ≫ (λ_ (v ⊗ (ihom v).obj X)).hom =
              𝟙 (v ⊗ (ihom v).obj X) := by
            have ha : v ◁ (λ_ ((ihom v).obj X)).inv =
                ((ρ_ v).inv ▷ (ihom v).obj X) ≫ (α_ v (𝟙_ V) ((ihom v).obj X)).hom := by monoidal
            have hb : (α_ v (𝟙_ V) ((ihom v).obj X)).hom ≫ v ◁ (η_ (ᘁv) v ▷ (ihom v).obj X) =
                ((v ◁ η_ (ᘁv) v) ▷ (ihom v).obj X) ≫ (α_ v ((ᘁv) ⊗ v) ((ihom v).obj X)).hom := by
              rw [associator_naturality_middle]
            have hc : (α_ v ((ᘁv) ⊗ v) ((ihom v).obj X)).hom ≫
                  v ◁ (α_ (ᘁv) v ((ihom v).obj X)).hom ≫
                  (α_ v (ᘁv) (v ⊗ (ihom v).obj X)).inv =
                ((α_ v (ᘁv) v).inv ▷ (ihom v).obj X) ≫
                  (α_ (v ⊗ (ᘁv)) v ((ihom v).obj X)).hom := by monoidal
            have hd : (α_ (v ⊗ (ᘁv)) v ((ihom v).obj X)).hom ≫
                  (ε_ (ᘁv) v ▷ (v ⊗ (ihom v).obj X)) ≫ (λ_ (v ⊗ (ihom v).obj X)).hom =
                ((ε_ (ᘁv) v ▷ v) ▷ (ihom v).obj X) ≫ ((λ_ v).hom ▷ (ihom v).obj X) := by
              rw [← associator_naturality_left_assoc]
              have he : (α_ (𝟙_ V) v ((ihom v).obj X)).hom ≫ (λ_ (v ⊗ (ihom v).obj X)).hom =
                  (λ_ v).hom ▷ (ihom v).obj X := by monoidal
              rw [he]
            rw [ha, Category.assoc, reassoc_of% hb, reassoc_of% hc, hd,
              ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
              Category.assoc, Category.assoc, ExactPairing.coevaluation_evaluation,
              Iso.inv_hom_id_assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]
          rw [reassoc_of% hsnake]
        inv_hom_id := by
          rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
            associator_naturality_right_assoc, ← whiskerLeft_comp, ← uncurry_eq,
            uncurry_curry]
          simp only [whiskerLeft_comp]
          have ha : (λ_ ((ᘁv) ⊗ X)).inv = ((λ_ (ᘁv)).inv ▷ X) ≫ (α_ (𝟙_ V) (ᘁv) X).hom := by
            monoidal
          have hb : (α_ (𝟙_ V) (ᘁv) X).hom ≫ (η_ (ᘁv) v ▷ ((ᘁv) ⊗ X)) =
              ((η_ (ᘁv) v ▷ (ᘁv)) ▷ X) ≫ (α_ ((ᘁv) ⊗ v) (ᘁv) X).hom := by
            rw [associator_naturality_left]
          have hc : (α_ ((ᘁv) ⊗ v) (ᘁv) X).hom ≫ (α_ (ᘁv) v ((ᘁv) ⊗ X)).hom ≫
                ((ᘁv) ◁ (α_ v (ᘁv) X).inv) =
              ((α_ (ᘁv) v (ᘁv)).hom ▷ X) ≫ (α_ (ᘁv) (v ⊗ (ᘁv)) X).hom := by monoidal
          have hd : (α_ (ᘁv) (v ⊗ (ᘁv)) X).hom ≫ ((ᘁv) ◁ (ε_ (ᘁv) v ▷ X)) ≫
                ((ᘁv) ◁ (λ_ X).hom) =
              (((ᘁv) ◁ ε_ (ᘁv) v) ▷ X) ≫ ((ρ_ (ᘁv)).hom ▷ X) := by
            rw [← associator_naturality_middle_assoc]
            have he : (α_ (ᘁv) (𝟙_ V) X).hom ≫ ((ᘁv) ◁ (λ_ X).hom) =
                (ρ_ (ᘁv)).hom ▷ X := by monoidal
            rw [he]
          rw [ha, Category.assoc, reassoc_of% hb, reassoc_of% hc, hd,
            ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
            Category.assoc, Category.assoc, ExactPairing.evaluation_coevaluation,
            Iso.inv_hom_id_assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight] }
    intro b w
    let b' := ForgetEnrichment.to V b
    change IsIso (enrichedLaxitor (vhatLeftFunctor V) (vhatLeftAdj V) -- unfold `enrichedLaxitor`
      (vhatLeftFunctor V) (vhatLeftAdj V) (vRepFunctor V V v) (ForgetEnrichment.of V b') w)
    apply isIso_of_equiv_map (vhatForgetEquiv V)
    rw [vhat_vRepFunctor_laxitor_eq]
    have hfac : curry ((α_ v ((ihom v).obj b') w).inv ≫ ((ihom.ev v).app b' ▷ w)) =
        ((ψ b').hom ▷ w) ≫ (α_ (ᘁv) b' w).hom ≫ (ψ (b' ⊗ w)).inv := by
      apply uncurry_injective
      rw [uncurry_curry, uncurry_natural_left, uncurry_natural_left, uncurry_curry]
      have hco : (α_ v (ᘁv) (b' ⊗ w)).inv ≫ (ε_ (ᘁv) v ▷ (b' ⊗ w)) ≫ (λ_ (b' ⊗ w)).hom =
          (α_ v (ᘁv) (b' ⊗ w)).inv ≫ (α_ (v ⊗ (ᘁv)) b' w).inv ≫
            ((ε_ (ᘁv) v ▷ b') ▷ w) ≫ ((λ_ b').hom ▷ w) := by
        symm
        rw [← associator_inv_naturality_left_assoc]
        have h1 : (α_ (𝟙_ V) b' w).inv ≫ ((λ_ b').hom ▷ w) = (λ_ (b' ⊗ w)).hom := by monoidal
        rw [h1]
      have hbase : v ◁ ((ψ b').hom ▷ w) ≫ v ◁ (α_ (ᘁv) b' w).hom ≫
            (α_ v (ᘁv) (b' ⊗ w)).inv ≫ (ε_ (ᘁv) v ▷ (b' ⊗ w)) ≫ (λ_ (b' ⊗ w)).hom =
          (α_ v ((ihom v).obj b') w).inv ≫ (uncurry ((ψ b').hom ≫ (ψ b').inv) ▷ w) := by
        rw [uncurry_natural_left, uncurry_curry]
        simp only [comp_whiskerRight]
        rw [← associator_inv_naturality_middle_assoc, hco]
        have h2 : (α_ v ((ᘁv) ⊗ b') w).inv ≫ ((α_ v (ᘁv) b').inv ▷ w) =
            v ◁ (α_ (ᘁv) b' w).hom ≫ (α_ v (ᘁv) (b' ⊗ w)).inv ≫
              (α_ (v ⊗ (ᘁv)) b' w).inv := by monoidal
        rw [reassoc_of% h2]
      rw [hbase, Iso.hom_inv_id, uncurry_id_eq_ev]
    rw [hfac]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_hom (whiskerRightIso (ψ b') w))
      (@IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) (Iso.isIso_inv _))

/-- Lemma 5.14 (global form): Every `V`-representable functor `V̂(v → -)` is tensored if and only
if every object of `V` has a left dual (`Nonempty (LeftRigidCategory V)`). -/
theorem vhat_all_vRepFunctor_isTensored_iff_leftRigid :
    (∀ v : V, IsTensoredVFunctor (vhatLeftFunctor V) (vhatLeftAdj V)
        (vhatLeftFunctor V) (vhatLeftAdj V) (vRepFunctor V V v)) ↔
      Nonempty (LeftRigidCategory V) := by
  constructor
  · intro h
    have hchoice : ∀ v : V, Nonempty (HasLeftDual v) :=
      fun v => (vhat_vRepFunctor_isTensored_iff_hasLeftDual v).mp (h v)
    exact ⟨{ leftDual := fun v => Classical.choice (hchoice v) }⟩
  · rintro ⟨hLR⟩ v
    exact (vhat_vRepFunctor_isTensored_iff_hasLeftDual v).mpr ⟨hLR.leftDual v⟩

/-- Corollary 5.16, part 1: When `V` is left-rigid (in particular, when `V` is rigid), every
`V`-representable functor `C̄(a ◀ u → -) : C̄ → V̂` on the completion `C̄` is tensored. -/
theorem completion_vRepFunctor_isTensored_of_leftRigid [LeftRigidCategory V]
    {C : Type uC} [EnrichedCategory V C] (x : Completion V C) :
    IsTensoredVFunctor completionLeftFunctor completionLeftAdj
      (vhatLeftFunctor V) (vhatLeftAdj V) (vRepFunctor V (Completion V C) x) := by
  intro y w
  rw [isIso_enrichedLaxitor_vRepFunctor_iff]
  let y' := ForgetEnrichment.to V y
  let μVhat : (x ⟶[V] y') ⊗ w ⟶ (ihom x.act).obj (((x.obj ⟶[V] y'.obj) ⊗ y'.act) ⊗ w) :=
    curry ((α_ x.act (x ⟶[V] y') w).inv ≫
      ((ihom.ev x.act).app ((x.obj ⟶[V] y'.obj) ⊗ y'.act) ▷ w))
  let u_c : w ⟶ (y' ⟶[V] Completion.mk y'.obj (y'.act ⊗ w)) := adjUnit completionLeftAdj y' w
  have hfac : (((x ⟶[V] y') ◁ u_c) ≫
        eComp V x y' (Completion.mk y'.obj (y'.act ⊗ w))) =
      μVhat ≫ (ihom x.act).map (α_ (x.obj ⟶[V] y'.obj) y'.act w).hom := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_eComp_completion]
    dsimp only [Completion.obj, Completion.act, EnrichedCategory.Hom,
      instEnrichedCategoryCompletion]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
    dsimp only [Functor.id_obj]
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc (x.obj ⟶[V] y'.obj),
      ← uncurry_eq]
    dsimp only [u_c]
    rw [adjUnit_completionLeftAdj, uncurry_curry, uncurry_natural_left, uncurry_eq,
      ihom.ev_naturality, ← Category.assoc (x.act ◁ μVhat), ← uncurry_eq]
    dsimp only [μVhat]
    rw [uncurry_curry]
    simp only [Category.assoc]
    congr 1; congr 1
    rw [whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc]
    have h1 : ((x.obj ⟶[V] y'.obj) ◁ (λ_ (y'.act ⊗ w)).inv) ≫
          (α_ (x.obj ⟶[V] y'.obj) (𝟙_ V) (y'.act ⊗ w)).inv =
        (ρ_ (x.obj ⟶[V] y'.obj)).inv ▷ (y'.act ⊗ w) := by monoidal
    rw [reassoc_of% h1, ← comp_whiskerRight_assoc, ← comp_whiskerRight, Category.assoc, e_comp_id,
      id_whiskerRight, Category.comp_id] -- unfold `Completion` enriched data
  change IsIso (((x ⟶[V] y') ◁ u_c) ≫ eComp V x y' (Completion.mk y'.obj (y'.act ⊗ w)))
  rw [hfac]
  have h1 : IsIso μVhat := by
    have hTens := (vhat_vRepFunctor_isTensored_iff_hasLeftDual x.act).mpr ⟨inferInstance⟩
    have h := isIso_map_of (vhatForgetEquiv V).functor _
      (hTens (ForgetEnrichment.of V ((x.obj ⟶[V] y'.obj) ⊗ y'.act)) w)
    rwa [vhat_vRepFunctor_laxitor_eq] at h
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 (isIso_map_of (ihom x.act) _ (Iso.isIso_hom _))

/-- Corollary 5.16, part 2: When `V` is left-rigid (in particular, when `V` is rigid), `C̄` is
`V`-equivalent to `C̄̄` via `I : C̄ → C̄̄` and `id̄^{C̄} : C̄̄ → C̄`. -/
theorem completion_completion_vEquivalence_of_leftRigid [LeftRigidCategory V]
    {C : Type uC} [EnrichedCategory V C] :
    ∃ e : VEquivalence V (Completion V C) (Completion V (Completion V C)),
      e.functor = inclusionVFunctor V (Completion V C) ∧
      e.inverse = liftToCompletion (V := V) completionLeftVFunctor completionLeftVAdj
        (EnrichedFunctor.id V (Completion V C)) := by
  have htfae := whenTensoredIsEquivalentToCompletion (V := V)
    (C := Completion V C) completionLeftVFunctor completionLeftVAdj
  exact (htfae.out 1 4).mp (completion_vRepFunctor_isTensored_of_leftRigid (V := V))

omit [MonoidalClosed V] in
/-- In any strong right `V`-module category `M`, an object `v : V` with a left dual `ᘁv` yields
an adjunction `(-) ◁ (ᘁv) ⊣ (-) ◁ v` on `M`. -/
private noncomputable def strongModuleDualActEquiv [LeftRigidCategory V]
    {M : Type uM} [Category.{vM} M] [OplaxRightModule V M] [OplaxRightModule.IsStrong V M]
    (v : V) (m n : M) :
    (actObj (V := V) m (ᘁv) ⟶ n) ≃ (m ⟶ actObj (V := V) n v) where
  toFun f := inv (oplaxUnit (V := V) m) ≫ actWhiskerLeft (V := V) m (η_ (ᘁv) v) ≫
    oplaxAssoc (V := V) m (ᘁv) v ≫ actWhiskerRight (V := V) f v
  invFun g := actWhiskerRight (V := V) g (ᘁv) ≫ inv (oplaxAssoc (V := V) n v (ᘁv)) ≫
    actWhiskerLeft (V := V) n (ε_ (ᘁv) v) ≫ oplaxUnit (V := V) n
  left_inv f := by
    simp only [comp_actWhiskerRight, Category.assoc]
    have hstep : actWhiskerRight (V := V) (inv (oplaxUnit (V := V) m)) (ᘁv) ≫
          actWhiskerRight (V := V) (actWhiskerLeft (V := V) m (η_ (ᘁv) v)) (ᘁv) ≫
          actWhiskerRight (V := V) (oplaxAssoc (V := V) m (ᘁv) v) (ᘁv) ≫
          inv (oplaxAssoc (V := V) (actObj (V := V) m (ᘁv)) v (ᘁv)) ≫
          actWhiskerLeft (V := V) (actObj (V := V) m (ᘁv)) (ε_ (ᘁv) v) ≫
          oplaxUnit (V := V) (actObj (V := V) m (ᘁv)) =
        𝟙 (actObj (V := V) m (ᘁv)) := by
      have hlu : actWhiskerLeft (V := V) m (λ_ (ᘁv)).inv ≫ oplaxAssoc (V := V) m (𝟙_ V) (ᘁv) =
          actWhiskerRight (V := V) (inv (oplaxUnit (V := V) m)) (ᘁv) := by
        have h := congrArg (fun k => actWhiskerLeft (V := V) m (λ_ (ᘁv)).inv ≫ k)
          (oplax_left_unitality (V := V) m (ᘁv))
        simp only [← Category.assoc, ← actWhiskerLeft_comp, Iso.inv_hom_id, actWhiskerLeft_id] at h
        have hid : actWhiskerRight (V := V) (oplaxUnit (V := V) m) (ᘁv) ≫
              actWhiskerRight (V := V) (inv (oplaxUnit (V := V) m)) (ᘁv) = 𝟙 _ := by
          rw [← comp_actWhiskerRight, IsIso.hom_inv_id, id_actWhiskerRight]
        rw [← Category.comp_id (_ ≫ _), ← hid, ← Category.assoc, h, Category.id_comp]
      have hpent : oplaxAssoc (V := V) m ((ᘁv) ⊗ v) (ᘁv) ≫
            actWhiskerRight (V := V) (oplaxAssoc (V := V) m (ᘁv) v) (ᘁv) ≫
            inv (oplaxAssoc (V := V) (actObj (V := V) m (ᘁv)) v (ᘁv)) =
          actWhiskerLeft (V := V) m (α_ (ᘁv) v (ᘁv)).hom ≫
            oplaxAssoc (V := V) m (ᘁv) (v ⊗ (ᘁv)) := by
        rw [← Category.assoc, IsIso.comp_inv_eq, Category.assoc]
        exact (oplax_associativity (V := V) m (ᘁv) v (ᘁv)).symm
      rw [← hlu, Category.assoc, ← oplaxAssoc_natural_mid_assoc, reassoc_of% hpent,
        ← oplaxAssoc_natural_right_assoc, oplax_right_unitality, ← actWhiskerLeft_comp,
        ← actWhiskerLeft_comp, ← actWhiskerLeft_comp, ← actWhiskerLeft_comp,
        reassoc_of% (ExactPairing.evaluation_coevaluation (ᘁv) v)]
      simp only [Iso.inv_hom_id_assoc, Iso.inv_hom_id, actWhiskerLeft_id]
    have h1 : actWhiskerRight (V := V) (actWhiskerRight (V := V) f v) (ᘁv) ≫
          inv (oplaxAssoc (V := V) n v (ᘁv)) =
        inv (oplaxAssoc (V := V) (actObj (V := V) m (ᘁv)) v (ᘁv)) ≫
          actWhiskerRight (V := V) f (v ⊗ (ᘁv)) := by
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
      exact (oplaxAssoc_natural_left (V := V) f v (ᘁv)).symm
    rw [reassoc_of% h1, act_exchange_assoc, oplaxUnit_natural,
      ← Category.assoc _ _ f, ← Category.assoc _ _ f, ← Category.assoc _ _ f,
      ← Category.assoc _ _ f, ← Category.assoc _ _ f, hstep, Category.id_comp]
  right_inv g := by
    simp only [comp_actWhiskerRight]
    have h1 : inv (oplaxUnit (V := V) m) ≫ actWhiskerRight (V := V) g (𝟙_ V) =
        g ≫ inv (oplaxUnit (V := V) (actObj (V := V) n v)) := by
      rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
      exact oplaxUnit_natural (V := V) g
    rw [← oplaxAssoc_natural_left_assoc g (ᘁv) v, ← act_exchange_assoc g (η_ (ᘁv) v),
      reassoc_of% h1]
    have hstep : inv (oplaxUnit (V := V) (actObj (V := V) n v)) ≫
          actWhiskerLeft (V := V) (actObj (V := V) n v) (η_ (ᘁv) v) ≫
          oplaxAssoc (V := V) (actObj (V := V) n v) (ᘁv) v ≫
          actWhiskerRight (V := V) (inv (oplaxAssoc (V := V) n v (ᘁv))) v ≫
          actWhiskerRight (V := V) (actWhiskerLeft (V := V) n (ε_ (ᘁv) v)) v ≫
          actWhiskerRight (V := V) (oplaxUnit (V := V) n) v = 𝟙 (actObj (V := V) n v) := by
      have hru : inv (oplaxUnit (V := V) (actObj (V := V) n v)) =
          actWhiskerLeft (V := V) n (ρ_ v).inv ≫ oplaxAssoc (V := V) n v (𝟙_ V) := by
        rw [IsIso.inv_eq_of_inv_hom_id]
        rw [Category.assoc, oplax_right_unitality, ← actWhiskerLeft_comp, Iso.inv_hom_id,
          actWhiskerLeft_id]
      have hpent : oplaxAssoc (V := V) n v ((ᘁv) ⊗ v) ≫
            oplaxAssoc (V := V) (actObj (V := V) n v) (ᘁv) v ≫
            actWhiskerRight (V := V) (inv (oplaxAssoc (V := V) n v (ᘁv))) v =
          actWhiskerLeft (V := V) n (α_ v (ᘁv) v).inv ≫ oplaxAssoc (V := V) n (v ⊗ (ᘁv)) v := by
        have h0 := oplax_associativity (V := V) n v (ᘁv) v
        rw [← Category.id_comp (_ ≫ _), ← actWhiskerLeft_id (V := V) n,
          ← Iso.inv_hom_id (α_ v (ᘁv) v), actWhiskerLeft_comp, Category.assoc,
          reassoc_of% h0, ← comp_actWhiskerRight, IsIso.hom_inv_id,
          id_actWhiskerRight, Category.comp_id]
      rw [hru, Category.assoc, ← oplaxAssoc_natural_right_assoc, reassoc_of% hpent,
        ← oplaxAssoc_natural_mid_assoc, oplax_left_unitality, ← actWhiskerLeft_comp,
        ← actWhiskerLeft_comp, ← actWhiskerLeft_comp, ← actWhiskerLeft_comp,
        ← Category.assoc (v ◁ η_ (ᘁv) v), ← Category.assoc _ (ε_ (ᘁv) v ▷ v),
        Category.assoc (v ◁ η_ (ᘁv) v), ExactPairing.coevaluation_evaluation]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, actWhiskerLeft_id]
    simp only [hstep, Category.comp_id]

omit [MonoidalClosed V] in
private lemma strongModuleYonedaIso [LeftRigidCategory V] {C : Type uC} [EnrichedCategory V C]
    (L_C : C → (V ⥤ ForgetEnrichment V C))
    (adj_C : ∀ x : C, L_C x ⊣ repFunctor V C x)
    (hStr : @OplaxRightModule.IsStrong V _ _ (ForgetEnrichment V C) _
      (oplaxRightModuleOfAdj L_C adj_C))
    (a b : C) (v : V) :
    IsIso (((a ⟶[V] b) ◁ adjUnit adj_C b v) ≫
      eComp V a b (ForgetEnrichment.to V ((L_C b).obj v))) := by
  let instM := oplaxRightModuleOfAdj L_C adj_C
  let αIso (m : ForgetEnrichment V C) (u₁ u₂ : V) :=
    @asIso _ _ _ _ (@oplaxAssoc V _ _ (ForgetEnrichment V C) _ instM m u₁ u₂)
      (hStr.isIso_oplaxAssoc m u₁ u₂)
  let dEq (m n : ForgetEnrichment V C) :=
    @strongModuleDualActEquiv V _ _ _ (ForgetEnrichment V C) _ instM hStr v m n
  let eObj (x : V) :
      (x ⟶ (a ⟶[V] b) ⊗ v) ≃ (x ⟶ (a ⟶[V] ForgetEnrichment.to V ((L_C b).obj v))) :=
    ((tensorRightHomEquiv x (ᘁv) v (a ⟶[V] b)).symm).trans <|
      (((adj_C a).homEquiv (x ⊗ (ᘁv)) (ForgetEnrichment.of V b)).symm).trans <|
        ((αIso (ForgetEnrichment.of V a) x (ᘁv)).homFromEquiv).trans <|
          (dEq ((L_C a).obj x) (ForgetEnrichment.of V b)).trans <|
            ((adj_C a).homEquiv x ((L_C b).obj v))
  let yIso : yoneda.obj ((a ⟶[V] b) ⊗ v) ≅
      yoneda.obj (a ⟶[V] ForgetEnrichment.to V ((L_C b).obj v)) :=
    NatIso.ofComponents (fun x => (eObj x.unop).toIso) (fun {x₁ x₂} k => by
      ext f
      let uIso (m : ForgetEnrichment V C) :=
        @asIso _ _ _ _ (@oplaxUnit V _ _ _ _ instM m) (hStr.isIso_oplaxUnit m)
      let g₁ : x₁.unop ⊗ (ᘁv) ⟶ (repFunctor V C a).obj (ForgetEnrichment.of V b) :=
        (tensorRightHomEquiv x₁.unop (ᘁv) v (a ⟶[V] b)).symm f
      have hg₂ : (tensorRightHomEquiv x₂.unop (ᘁv) v (a ⟶[V] b)).symm (k.unop ≫ f) =
          (k.unop ▷ (ᘁv)) ≫ g₁ := by -- unfold rigid duality evaluation
        change ((k.unop ≫ f) ▷ (ᘁv)) ≫ (α_ (a ⟶[V] b) v (ᘁv)).hom ≫
            ((a ⟶[V] b) ◁ ε_ (ᘁv) v) ≫ (ρ_ (a ⟶[V] b)).hom =
          (k.unop ▷ (ᘁv)) ≫ (f ▷ (ᘁv)) ≫ (α_ (a ⟶[V] b) v (ᘁv)).hom ≫
            ((a ⟶[V] b) ◁ ε_ (ᘁv) v) ≫ (ρ_ (a ⟶[V] b)).hom
        rw [comp_whiskerRight_assoc]
      have h1 : (αIso (ForgetEnrichment.of V a) x₂.unop (ᘁv)).inv ≫ (L_C a).map (k.unop ▷ (ᘁv)) =
          @actWhiskerRight V _ _ _ _ instM _ _ ((L_C a).map k.unop) (ᘁv) ≫
            (αIso (ForgetEnrichment.of V a) x₁.unop (ᘁv)).inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
        exact @oplaxAssoc_natural_mid V _ _ _ _ instM (ForgetEnrichment.of V a) _ _ k.unop (ᘁv)
      have h2 : (uIso ((L_C a).obj x₂.unop)).inv ≫
            @actWhiskerRight V _ _ _ _ instM _ _ ((L_C a).map k.unop) (𝟙_ V) =
          (L_C a).map k.unop ≫ (uIso ((L_C a).obj x₁.unop)).inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
        exact @oplaxUnit_natural V _ _ _ _ instM _ _ ((L_C a).map k.unop)
      have hslide : (uIso ((L_C a).obj x₂.unop)).inv ≫
            @actWhiskerLeft V _ _ _ _ instM ((L_C a).obj x₂.unop) _ _ (η_ (ᘁv) v) ≫
            @oplaxAssoc V _ _ _ _ instM ((L_C a).obj x₂.unop) (ᘁv) v ≫
            @actWhiskerRight V _ _ _ _ instM _ _
              ((αIso (ForgetEnrichment.of V a) x₂.unop (ᘁv)).inv ≫ (L_C a).map (k.unop ▷ (ᘁv)) ≫
                ((adj_C a).homEquiv (x₁.unop ⊗ (ᘁv)) (ForgetEnrichment.of V b)).symm g₁) v =
          (L_C a).map k.unop ≫ (uIso ((L_C a).obj x₁.unop)).inv ≫
            @actWhiskerLeft V _ _ _ _ instM ((L_C a).obj x₁.unop) _ _ (η_ (ᘁv) v) ≫
            @oplaxAssoc V _ _ _ _ instM ((L_C a).obj x₁.unop) (ᘁv) v ≫
            @actWhiskerRight V _ _ _ _ instM _ _
              ((αIso (ForgetEnrichment.of V a) x₁.unop (ᘁv)).inv ≫
                ((adj_C a).homEquiv (x₁.unop ⊗ (ᘁv)) (ForgetEnrichment.of V b)).symm g₁) v := by
        rw [← Category.assoc (αIso (ForgetEnrichment.of V a) x₂.unop (ᘁv)).inv, h1, Category.assoc]
        simp only [@comp_actWhiskerRight V _ _ _ _ instM]
        rw [← @oplaxAssoc_natural_left_assoc V _ _ _ _ instM _ _ ((L_C a).map k.unop) (ᘁv) v,
          ← @act_exchange_assoc V _ _ _ _ instM _ _ _ _ ((L_C a).map k.unop) (η_ (ᘁv) v),
          reassoc_of% h2] -- unfold oplax-module action
      change adjMate adj_C (a := a) ((uIso ((L_C a).obj x₂.unop)).inv ≫
            @actWhiskerLeft V _ _ _ _ instM ((L_C a).obj x₂.unop) _ _ (η_ (ᘁv) v) ≫
            @oplaxAssoc V _ _ _ _ instM ((L_C a).obj x₂.unop) (ᘁv) v ≫
            @actWhiskerRight V _ _ _ _ instM _ _
              ((αIso (ForgetEnrichment.of V a) x₂.unop (ᘁv)).inv ≫
                ((adj_C a).homEquiv (x₂.unop ⊗ (ᘁv)) (ForgetEnrichment.of V b)).symm
                  ((tensorRightHomEquiv x₂.unop (ᘁv) v (a ⟶[V] b)).symm (k.unop ≫ f))) v) =
        k.unop ≫ adjMate adj_C (a := a) ((uIso ((L_C a).obj x₁.unop)).inv ≫
            @actWhiskerLeft V _ _ _ _ instM ((L_C a).obj x₁.unop) _ _ (η_ (ᘁv) v) ≫
            @oplaxAssoc V _ _ _ _ instM ((L_C a).obj x₁.unop) (ᘁv) v ≫
            @actWhiskerRight V _ _ _ _ instM _ _
              ((αIso (ForgetEnrichment.of V a) x₁.unop (ᘁv)).inv ≫
                ((adj_C a).homEquiv (x₁.unop ⊗ (ᘁv)) (ForgetEnrichment.of V b)).symm g₁) v)
      rw [hg₂, (adj_C a).homEquiv_naturality_left_symm (Y := ForgetEnrichment.of V b)
        (k.unop ▷ (ᘁv)) g₁, hslide, adjMate_comp_left])
  let isoV : (a ⟶[V] b) ⊗ v ≅ (a ⟶[V] ForgetEnrichment.to V ((L_C b).obj v)) :=
    Yoneda.fullyFaithful.preimageIso yIso
  have hiso_eq : isoV.hom = ((a ⟶[V] b) ◁ adjUnit adj_C b v) ≫
      eComp V a b (ForgetEnrichment.to V ((L_C b).obj v)) := by
    have hpre : isoV.hom = (eObj ((a ⟶[V] b) ⊗ v)) (𝟙 ((a ⟶[V] b) ⊗ v)) := rfl
    rw [hpre]
    let ε_ab : (L_C a).obj (a ⟶[V] b) ⟶ ForgetEnrichment.of V b :=
      (adj_C a).counit.app (ForgetEnrichment.of V b)
    let φ : ((a ⟶[V] b) ⊗ v) ⊗ (ᘁv) ⟶ (repFunctor V C a).obj (ForgetEnrichment.of V b) :=
      (α_ (a ⟶[V] b) v (ᘁv)).hom ≫ ((a ⟶[V] b) ◁ ε_ (ᘁv) v) ≫ (ρ_ (a ⟶[V] b)).hom
    have htr : (tensorRightHomEquiv ((a ⟶[V] b) ⊗ v) (ᘁv) v (a ⟶[V] b)).symm
          (𝟙 ((a ⟶[V] b) ⊗ v)) = φ := by -- unfold rigid duality evaluation
      change (𝟙 ((a ⟶[V] b) ⊗ v) ▷ (ᘁv)) ≫ (α_ (a ⟶[V] b) v (ᘁv)).hom ≫
        ((a ⟶[V] b) ◁ ε_ (ᘁv) v) ≫ (ρ_ (a ⟶[V] b)).hom = _
      rw [id_whiskerRight, Category.id_comp]; rfl
    have hsymm : ((adj_C a).homEquiv (((a ⟶[V] b) ⊗ v) ⊗ (ᘁv)) (ForgetEnrichment.of V b)).symm φ =
        (L_C a).map ((α_ (a ⟶[V] b) v (ᘁv)).hom ≫
          ((a ⟶[V] b) ◁ ε_ (ᘁv) v) ≫ (ρ_ (a ⟶[V] b)).hom) ≫ ε_ab := by
      let id_ab : (a ⟶[V] b) ⟶ (repFunctor V C a).obj (ForgetEnrichment.of V b) := 𝟙 (a ⟶[V] b)
      have h := (adj_C a).homEquiv_naturality_left_symm (Y := ForgetEnrichment.of V b)
        ((α_ (a ⟶[V] b) v (ᘁv)).hom ≫ ((a ⟶[V] b) ◁ ε_ (ᘁv) v) ≫ (ρ_ (a ⟶[V] b)).hom) id_ab
      have hcomp : ((α_ (a ⟶[V] b) v (ᘁv)).hom ≫
          ((a ⟶[V] b) ◁ ε_ (ᘁv) v) ≫ (ρ_ (a ⟶[V] b)).hom) ≫ id_ab = φ := Category.comp_id _
      have hid : ((adj_C a).homEquiv (a ⟶[V] b) (ForgetEnrichment.of V b)).symm id_ab = ε_ab := by
        rw [Adjunction.homEquiv_symm_apply]
        exact (congrArg (· ≫ ε_ab) ((L_C a).map_id _)).trans (Category.id_comp _)
      rw [hcomp, hid] at h; exact h
    change adjMate adj_C (a := a) -- unfold adjunction mate/unit
        ((dEq ((L_C a).obj ((a ⟶[V] b) ⊗ v)) (ForgetEnrichment.of V b))
          ((αIso (ForgetEnrichment.of V a) ((a ⟶[V] b) ⊗ v) (ᘁv)).inv ≫
            ((adj_C a).homEquiv (((a ⟶[V] b) ⊗ v) ⊗ (ᘁv)) (ForgetEnrichment.of V b)).symm
              ((tensorRightHomEquiv ((a ⟶[V] b) ⊗ v) (ᘁv) v (a ⟶[V] b)).symm
                (𝟙 ((a ⟶[V] b) ⊗ v))))) = _
    rw [htr, hsymm]
    have hback : (dEq ((L_C a).obj ((a ⟶[V] b) ⊗ v)) (ForgetEnrichment.of V b)).invFun
          (@oplaxAssoc V _ _ _ _ instM (ForgetEnrichment.of V a) (a ⟶[V] b) v ≫
            @actWhiskerRight V _ _ _ _ instM _ _ ε_ab v) =
        (αIso (ForgetEnrichment.of V a) ((a ⟶[V] b) ⊗ v) (ᘁv)).inv ≫
          (L_C a).map ((α_ (a ⟶[V] b) v (ᘁv)).hom ≫
            ((a ⟶[V] b) ◁ ε_ (ᘁv) v) ≫ (ρ_ (a ⟶[V] b)).hom) ≫ ε_ab := by
      dsimp only [dEq, strongModuleDualActEquiv]
      change @actWhiskerRight V _ _ _ _ instM _ _ -- unfold oplax-module mate
            (@oplaxAssoc V _ _ _ _ instM (ForgetEnrichment.of V a) (a ⟶[V] b) v ≫
              @actWhiskerRight V _ _ _ _ instM _ _ ε_ab v) (ᘁv) ≫
          (αIso (ForgetEnrichment.of V b) v (ᘁv)).inv ≫
          @actWhiskerLeft V _ _ _ _ instM (ForgetEnrichment.of V b) _ _ (ε_ (ᘁv) v) ≫
          @oplaxUnit V _ _ _ _ instM (ForgetEnrichment.of V b) = _
      have hslide : @actWhiskerRight V _ _ _ _ instM _ _
            (@actWhiskerRight V _ _ _ _ instM _ _ ε_ab v) (ᘁv) ≫
            (αIso (ForgetEnrichment.of V b) v (ᘁv)).inv =
          (αIso ((L_C a).obj (a ⟶[V] b)) v (ᘁv)).inv ≫
            @actWhiskerRight V _ _ _ _ instM _ _ ε_ab (v ⊗ (ᘁv)) := by
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        exact (@oplaxAssoc_natural_left V _ _ _ _ instM _ _ ε_ab v (ᘁv)).symm
      rw [@comp_actWhiskerRight_assoc V _ _ _ _ instM, reassoc_of% hslide,
        @act_exchange_assoc V _ _ _ _ instM _ _ _ _ ε_ab (ε_ (ᘁv) v),
        @oplaxUnit_natural V _ _ _ _ instM, Iso.eq_inv_comp]
      have hp : (αIso (ForgetEnrichment.of V a) ((a ⟶[V] b) ⊗ v) (ᘁv)).hom ≫
            @actWhiskerRight V _ _ _ _ instM _ _
              (@oplaxAssoc V _ _ _ _ instM (ForgetEnrichment.of V a) (a ⟶[V] b) v) (ᘁv) ≫
            (αIso ((L_C a).obj (a ⟶[V] b)) v (ᘁv)).inv =
          (L_C a).map (α_ (a ⟶[V] b) v (ᘁv)).hom ≫
            @oplaxAssoc V _ _ _ _ instM (ForgetEnrichment.of V a) (a ⟶[V] b) (v ⊗ (ᘁv)) := by
        rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc]
        exact (@oplax_associativity V _ _ _ _ instM (ForgetEnrichment.of V a)
          (a ⟶[V] b) v (ᘁv)).symm
      have hnr : @oplaxAssoc V _ _ _ _ instM (ForgetEnrichment.of V a) (a ⟶[V] b) (v ⊗ (ᘁv)) ≫
            @actWhiskerLeft V _ _ _ _ instM ((L_C a).obj (a ⟶[V] b)) _ _ (ε_ (ᘁv) v) =
          (L_C a).map ((a ⟶[V] b) ◁ ε_ (ᘁv) v) ≫
            @oplaxAssoc V _ _ _ _ instM (ForgetEnrichment.of V a) (a ⟶[V] b) (𝟙_ V) :=
        (@oplaxAssoc_natural_right V _ _ _ _ instM (ForgetEnrichment.of V a) (a ⟶[V] b) _ _
          (ε_ (ᘁv) v)).symm
      have hru : @oplaxAssoc V _ _ _ _ instM (ForgetEnrichment.of V a) (a ⟶[V] b) (𝟙_ V) ≫
            @oplaxUnit V _ _ _ _ instM ((L_C a).obj (a ⟶[V] b)) =
          (L_C a).map (ρ_ (a ⟶[V] b)).hom :=
        @oplax_right_unitality V _ _ _ _ instM (ForgetEnrichment.of V a) (a ⟶[V] b)
      rw [reassoc_of% hp, reassoc_of% hnr, reassoc_of% hru]
      simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    rw [← hback]
    change adjMate adj_C (a := a) -- unfold adjunction mate/unit
        ((dEq ((L_C a).obj ((a ⟶[V] b) ⊗ v)) (ForgetEnrichment.of V b)).toFun
          ((dEq ((L_C a).obj ((a ⟶[V] b) ⊗ v)) (ForgetEnrichment.of V b)).invFun _)) = _
    rw [(dEq ((L_C a).obj ((a ⟶[V] b) ⊗ v)) (ForgetEnrichment.of V b)).right_inv]
    have hfinal := adjMate_oplaxLiftMap L_C adj_C (b := a) (c := b) (v := (a ⟶[V] b) ⊗ v)
      (w := v) (𝟙 ((a ⟶[V] b) ⊗ v))
    have hmid : (L_C a).map (𝟙 ((a ⟶[V] b) ⊗ v)) ≫
          @oplaxAssoc V _ _ _ _ instM (ForgetEnrichment.of V a) (a ⟶[V] b) v ≫
          @actWhiskerRight V _ _ _ _ instM _ _ ε_ab v =
        @oplaxAssoc V _ _ _ _ instM (ForgetEnrichment.of V a) (a ⟶[V] b) v ≫
          @actWhiskerRight V _ _ _ _ instM _ _ ε_ab v := by
      rw [(L_C a).map_id, Category.id_comp]
    exact (congrArg (adjMate adj_C (a := a)) hmid).symm.trans (hfinal.trans (Category.id_comp _))
  rw [← hiso_eq]; exact Iso.isIso_hom isoV

/-- Corollary 5.17, part 1: When `V` is left-rigid and `C` is tensored, every `V`-representable
functor `C(a → -) : C → V̂` is tensored. -/
theorem vRepFunctor_isTensored_of_leftRigid [LeftRigidCategory V]
    {C : Type uC} [EnrichedCategory V C] (LV : C → EnrichedFunctor V V C)
    (vadj : ∀ x : C, VAdjunction (LV x) (vRepFunctor V C x)) (a : C) :
    let L_C := fun x : C => (vhatForgetEquiv V).inverse ⋙ (LV x).forget
    let adj_C := fun x : C => underlyingAdjOfVRepVAdj (vadj x)
    IsTensoredVFunctor L_C adj_C (vhatLeftFunctor V) (vhatLeftAdj V) (vRepFunctor V C a) := by
  intro L_C adj_C b v
  rw [isIso_enrichedLaxitor_vRepFunctor_iff]
  exact strongModuleYonedaIso L_C adj_C
    (oplaxRightModuleOfAdj_isStrong_of_tensored (fun x => ⟨LV x, ⟨vadj x⟩⟩) L_C adj_C)
    a (ForgetEnrichment.to V b) v

/-- Corollary 5.17, part 2: When `V` is left-rigid and `C` is tensored, `I : C → C̄` is tensored. -/
theorem inclusion_isTensored_of_leftRigid [LeftRigidCategory V]
    {C : Type uC} [EnrichedCategory V C] (LV : C → EnrichedFunctor V V C)
    (vadj : ∀ x : C, VAdjunction (LV x) (vRepFunctor V C x)) :
    let L_C := fun x : C => (vhatForgetEquiv V).inverse ⋙ (LV x).forget
    let adj_C := fun x : C => underlyingAdjOfVRepVAdj (vadj x)
    IsTensoredVFunctor L_C adj_C completionLeftFunctor completionLeftAdj
      (inclusionVFunctor V C) :=
  ((whenTensoredIsEquivalentToCompletion (V := V) LV vadj).out 1 2).mp
    (vRepFunctor_isTensored_of_leftRigid LV vadj)

/-- Corollary 5.17, part 3: When `V` is left-rigid and `C` is tensored, `C` is `V`-equivalent to
its completion `C̄` via `I : C → C̄` and `id̄^C : C̄ → C`. -/
theorem self_vEquivalence_completion_of_leftRigid [LeftRigidCategory V]
    {C : Type uC} [EnrichedCategory V C] (LV : C → EnrichedFunctor V V C)
    (vadj : ∀ x : C, VAdjunction (LV x) (vRepFunctor V C x)) :
    ∃ e : VEquivalence V C (Completion V C),
      e.functor = inclusionVFunctor V C ∧
      e.inverse = liftToCompletion LV vadj (EnrichedFunctor.id V C) :=
  ((whenTensoredIsEquivalentToCompletion (V := V) LV vadj).out 1 4).mp
    (vRepFunctor_isTensored_of_leftRigid LV vadj)

end Rigidity
end
end Papers.arxiv_1809_09782
