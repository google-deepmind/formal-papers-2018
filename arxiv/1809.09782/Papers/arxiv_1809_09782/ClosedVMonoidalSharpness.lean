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

public import Papers.arxiv_1809_09782.Counterexamples
public import Papers.arxiv_1809_09782.CompletionVMonoidalClosed

/-!
# Sharpness of the Corrected Theorem 1.1

The corrected Theorem 1.1 of Morrison–Penneys–Plavnik (`arXiv:1809.09782`),
`closedVMonoidalCorrespondence`, assumes that the `V`-monoidal category `C` is centrally closed
(`IsCentralClosedVMonoidal`). This module shows that this hypothesis is best possible for the
paper's right-hand side:
- `IsClosedVMonoidal.of_vMonoidalEquivalence` and
  `IsCentralClosedVMonoidal.of_vMonoidalEquivalence`: closedness and central closedness are
  invariant under `V`-monoidal equivalence.
- `isCentralClosedVMonoidal_of_vMonoidalEquivalence_centerQuotient`: anything `V`-monoidally
  equivalent to some `T // F^Z` (with `T` closed) is centrally closed.
- `isCentralClosedVMonoidal_iff_exists_centerQuotient`: for `C` with `F ⊣ R_{1_C}`, `C` is
  centrally closed iff `C ≃_V T // F^Z` for some closed `T` and some strongly unital braided
  oplax monoidal `F^Z : V ⥤ Z(T)` whose underlying functor has a right adjoint.
- `mono3_isEmpty_vMonoidalEquivalence_centerQuotient`, `mono3_closed_not_centerQuotient`: the
  closed (but not centrally closed) `V`-monoidal category `Mono3`, which has `F ⊣ R_{1_C}`, is
  equivalent to no `T // F^Z`.

The invariance of the half-braiding condition is proved by recasting invertibility of the
canonical half-braiding `e_{a, F(v)}` as universality of its mate `rUnit` (a universal arrow from
`v` to `R_a`), which transports along equivalences of underlying categories and natural
isomorphisms of representables.
-/

public section

namespace Papers.arxiv_1809_09782

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open CategoryTheory.BraidedCategory CategoryTheory.Functor.OplaxMonoidal
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.Monoidal

universe vV uV uC₁ uC₂ uT vT

/-! ### Universal arrows -/

section UniversalArrows

variable {W : Type*} [Category W] {𝒞 : Type*} [Category 𝒞]

/-- `u : w ⟶ R.obj X` is a universal arrow from `w` to `R`. -/
private def IsUnivArrow (R : 𝒞 ⥤ W) {w : W} {X : 𝒞} (u : w ⟶ R.obj X) : Prop :=
  ∀ y : 𝒞, Function.Bijective (fun g : X ⟶ y => u ≫ R.map g)

/-- The mate of `u` under an adjunction is invertible iff `u` is a universal arrow. -/
private lemma isIso_homEquiv_symm_iff {G : W ⥤ 𝒞} {R : 𝒞 ⥤ W} (adj : G ⊣ R) {w : W} {X : 𝒞}
    (u : w ⟶ R.obj X) : IsIso ((adj.homEquiv w X).symm u) ↔ IsUnivArrow R u := by
  rw [isIso_iff_coyoneda_map_bijective]
  refine forall_congr' fun y => ?_
  have h : (fun g : X ⟶ y => u ≫ R.map g) =
      (adj.homEquiv w y) ∘ (fun g : X ⟶ y => (adj.homEquiv w X).symm u ≫ g) := by
    funext g
    simp only [Function.comp_apply, Adjunction.homEquiv_naturality_right,
      Equiv.apply_symm_apply]
  change _ ↔ Function.Bijective (fun g : X ⟶ y => u ≫ R.map g)
  rw [h, Equiv.comp_bijective]

private lemma IsUnivArrow.comp_map {R : 𝒞 ⥤ W} {w : W} {X X' : 𝒞} {u : w ⟶ R.obj X}
    (h : IsUnivArrow R u) (φ : X ≅ X') : IsUnivArrow R (u ≫ R.map φ.hom) := fun y => by
  have hφ := (isIso_iff_coyoneda_map_bijective φ.hom).mp inferInstance y
  have e : (fun g : X' ⟶ y => (u ≫ R.map φ.hom) ≫ R.map g) =
      (fun g : X ⟶ y => u ≫ R.map g) ∘ (fun g : X' ⟶ y => φ.hom ≫ g) := by
    funext g
    simp
  rw [e]
  exact (h y).comp hφ

private lemma IsUnivArrow.comp_app {R R' : 𝒞 ⥤ W} {w : W} {X : 𝒞} {u : w ⟶ R.obj X}
    (h : IsUnivArrow R u) (σ : R ≅ R') : IsUnivArrow R' (u ≫ σ.hom.app X) := fun y => by
  have hσ := (isIso_iff_yoneda_map_bijective (σ.hom.app y)).mp inferInstance w
  have e : (fun g : X ⟶ y => (u ≫ σ.hom.app X) ≫ R'.map g) =
      (fun k : w ⟶ R.obj y => k ≫ σ.hom.app y) ∘ (fun g : X ⟶ y => u ≫ R.map g) := by
    funext g
    simp
  rw [e]
  exact hσ.comp (h y)

private lemma IsUnivArrow.of_comp_app {R R' : 𝒞 ⥤ W} {w : W} {X : 𝒞} {u : w ⟶ R.obj X}
    (σ : R ≅ R') (h : IsUnivArrow R' (u ≫ σ.hom.app X)) : IsUnivArrow R u := by
  have h' := h.comp_app σ.symm
  simpa using h'

private lemma IsUnivArrow.equivalence {𝒟 : Type*} [Category 𝒟] {R : 𝒞 ⥤ W} {w : W} {X : 𝒞}
    {u : w ⟶ R.obj X} (h : IsUnivArrow R u) (E : 𝒞 ≌ 𝒟) :
    IsUnivArrow (E.inverse ⋙ R) (X := E.functor.obj X) (u ≫ R.map (E.unitIso.hom.app X)) :=
  fun y => by
  have e : (fun g : E.functor.obj X ⟶ y =>
        (u ≫ R.map (E.unitIso.hom.app X)) ≫ (E.inverse ⋙ R).map g) =
      (fun g : X ⟶ E.inverse.obj y => u ≫ R.map g) ∘ (E.toAdjunction.homEquiv X y) := by
    funext g
    simp [Adjunction.homEquiv_unit]
  rw [e]
  exact (h _).comp (Equiv.bijective _)

private lemma IsUnivArrow.congr {R : 𝒞 ⥤ W} {w : W} {X : 𝒞} {u u' : w ⟶ R.obj X}
    (h : IsUnivArrow R u) (hu : u = u') : IsUnivArrow R u' :=
  hu ▸ h

end UniversalArrows

/-! ### Invariance of the half-braiding condition -/

section HalfBraidingInvariance

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V]
variable {C₁ : Type uC₁} [EnrichedCategory V C₁] [VMonoidalCategory V C₁]
variable {C₂ : Type uC₂} [EnrichedCategory V C₂] [VMonoidalCategory V C₂]

omit [BraidedCategory V] [VMonoidalCategory V C₁] in
/-- Pre-composition with an isomorphism `of a ≅ of b` identifies `R_b` with `R_a`. -/
private noncomputable def repPreIso {a b : C₁}
    (f : ForgetEnrichment.of V a ≅ ForgetEnrichment.of V b) :
    repFunctor V C₁ b ≅ repFunctor V C₁ a :=
  NatIso.ofComponents
    (fun y => show (b ⟶[V] ForgetEnrichment.to V y) ≅ (a ⟶[V] ForgetEnrichment.to V y) from
      { hom := ePreComp (V := V) (homToOf f.hom) (ForgetEnrichment.to V y)
        inv := ePreComp (V := V) (homToOf f.inv) (ForgetEnrichment.to V y)
        hom_inv_id := by rw [ePreComp_homToOf_comp, Iso.inv_hom_id, ePreComp_homToOf_id]
        inv_hom_id := by rw [ePreComp_homToOf_comp, Iso.hom_inv_id, ePreComp_homToOf_id] })
    (fun g => (ePreComp_ePostComp _ _).symm)

/-- Transport of the universality of the mate of `e_{a, F(v)}` along a `V`-monoidal
equivalence. -/
private lemma isUnivArrow_rUnit_transport (e : VMonoidalEquivalence V C₁ C₂)
    {F₁ : V ⥤ ForgetEnrichment V C₁} (adj₁ : F₁ ⊣ repFunctor V C₁ (VMonoidalCategory.vUnit V))
    {F₂ : V ⥤ ForgetEnrichment V C₂} (adj₂ : F₂ ⊣ repFunctor V C₂ (VMonoidalCategory.vUnit V))
    (a : C₁) (v : V)
    (h : IsUnivArrow (repFunctor V C₁ a) (X := F₁.obj v ⊗ ForgetEnrichment.of V a)
      (rUnit adj₁ a v)) :
    IsUnivArrow (repFunctor V C₂ (e.functor.toVFunctor.obj a))
      (X := F₂.obj v ⊗ ForgetEnrichment.of V (e.functor.toVFunctor.obj a))
      (rUnit adj₂ (e.functor.toVFunctor.obj a) v) := by
  let E := eForgetEquiv e
  let X := F₁.obj v ⊗ ForgetEnrichment.of V a
  have h1 := (h.equivalence E).comp_app (eRepIsoGeneral e a)
  have hp := eRepIsoGeneral_hom_postComp e a X
  let φ : E.functor.obj X ≅ F₂.obj v ⊗ ForgetEnrichment.of V (e.functor.toVFunctor.obj a) :=
    e.functor.vTensorIso (ForgetEnrichment.to V (F₁.obj v)) a ≪≫
      whiskerRightIso ((centerLiftUnderlyingIso e adj₁ adj₂).app v)
        (ForgetEnrichment.of V (e.functor.toVFunctor.obj a))
  have ht := centerLiftUnderlyingIso_bAdjR_unit_transport e adj₁ adj₂ v a
  rw [bAdjRUnit, bAdjRUnit] at ht
  have key : (rUnit adj₁ a v ≫ (repFunctor V C₁ a).map (E.unitIso.hom.app X)) ≫
      (eRepIsoGeneral e a).hom.app (E.functor.obj X) =
      rUnit adj₁ a v ≫ e.functor.toVFunctor.map a (ForgetEnrichment.to V X) := by
    exact (Category.assoc _ _ _).trans (congrArg (rUnit adj₁ a v ≫ ·) hp)
  refine (h1.comp_map φ).congr ?_
  rw [← ht]
  exact (congrArg (· ≫ _) key).trans (Category.assoc _ _ _)

/-- The half-braiding part of `IsCentralClosedVMonoidal` transports along a `V`-monoidal
equivalence (for any choice of closed structure on the target). -/
private lemma isIso_halfBraiding_of_vMonoidalEquivalence (e : VMonoidalEquivalence V C₁ C₂)
    (hC : IsCentralClosedVMonoidal V C₁) (hD : IsClosedVMonoidal V C₂)
    (F : V ⥤ ForgetEnrichment V C₂) (adj₂ : F ⊣ repFunctor V C₂ (VMonoidalCategory.vUnit V))
    (b : C₂) (v : V) :
    IsIso (((closedAdjL adj₂ b (hD b).choose_spec.some).homEquiv v
      (F.obj v ⊗ ForgetEnrichment.of V b)).symm (rUnit adj₂ b v)) := by
  refine (isIso_homEquiv_symm_iff _ _).mpr ?_
  let adj₁ := transportedAdj1 e.symm adj₂
  let a := e.inverse.toVFunctor.obj b
  have hC' : IsUnivArrow (repFunctor V C₁ a)
      (X := (F ⋙ (eForgetEquiv e.symm).functor).obj v ⊗ ForgetEnrichment.of V a)
      (rUnit adj₁ a v) :=
    (isIso_homEquiv_symm_iff _ _).mp (hC.isIso_halfBraiding _ adj₁ a v)
  have h1 := isUnivArrow_rUnit_transport e adj₁ adj₂ a v hC'
  let f : ForgetEnrichment.of V (e.functor.toVFunctor.obj a) ≅ ForgetEnrichment.of V b :=
    (eForgetEquiv e).counitIso.app (ForgetEnrichment.of V b)
  have hw := rUnit_comp_whiskerLeft adj₂ f.hom v
  have h2 := h1.comp_map (whiskerLeftIso (F.obj v) f)
  exact IsUnivArrow.of_comp_app (repPreIso f) (h2.congr hw)

end HalfBraidingInvariance

/-! ### Invariance of closedness -/

section ClosedInvariance

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V]
variable {C₁ : Type uC₁} [EnrichedCategory V C₁]
variable {C₂ : Type uC₂} [EnrichedCategory V C₂]

/-- Associativity of enriched composition against pre- and post-composition. -/
private lemma ePostComp_whiskerRight_eComp {x y y' d : C₁} (f : 𝟙_ V ⟶ (y ⟶[V] y')) :
    (ePostComp (V := V) x f ▷ (y' ⟶[V] d)) ≫ eComp V x y' d =
      ((x ⟶[V] y) ◁ ePreComp (V := V) f d) ≫ eComp V x y d := by
  dsimp only [ePostComp, ePreComp]
  have hassoc : (eComp V x y y' ▷ (y' ⟶[V] d)) ≫ eComp V x y' d =
      (α_ (x ⟶[V] y) (y ⟶[V] y') (y' ⟶[V] d)).hom ≫
        ((x ⟶[V] y) ◁ eComp V y y' d) ≫ eComp V x y d := by
    rw [← e_assoc, Iso.hom_inv_id_assoc]
  have hpref : ((ρ_ (x ⟶[V] y)).inv ▷ (y' ⟶[V] d)) ≫
        (((x ⟶[V] y) ◁ f) ▷ (y' ⟶[V] d)) ≫
        (α_ (x ⟶[V] y) (y ⟶[V] y') (y' ⟶[V] d)).hom =
      ((x ⟶[V] y) ◁ (λ_ (y' ⟶[V] d)).inv) ≫ ((x ⟶[V] y) ◁ (f ▷ (y' ⟶[V] d))) := by
    rw [← tensorHom_id ((x ⟶[V] y) ◁ f), ← id_tensorHom (x ⟶[V] y) f, associator_naturality]
    have hco : ((ρ_ (x ⟶[V] y)).inv ▷ (y' ⟶[V] d)) ≫
          (α_ (x ⟶[V] y) (𝟙_ V) (y' ⟶[V] d)).hom =
        (x ⟶[V] y) ◁ (λ_ (y' ⟶[V] d)).inv := by monoidal
    rw [reassoc_of% hco, id_tensorHom, tensorHom_id]
  rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, whiskerLeft_comp, whiskerLeft_comp,
    Category.assoc, Category.assoc, hassoc, reassoc_of% hpref]

/-- Typed counit component of a `V`-equivalence. -/
private def eqvCounit (e : VEquivalence V C₁ C₂) (d : C₂) :
    𝟙_ V ⟶ (e.functor.obj (e.inverse.obj d) ⟶[V] d) :=
  e.counitIso.hom.app d

/-- `vEquivMapIso` with forward component definitionally `e.functor.map a b`. -/
private noncomputable def mapIso (e : VEquivalence V C₁ C₂) (a b : C₁) :
    (a ⟶[V] b) ≅ (e.functor.obj a ⟶[V] e.functor.obj b) where
  hom := e.functor.map a b
  inv := (vEquivMapIso e a b).inv
  hom_inv_id := by rw [← vEquivMapIso_hom]; exact (vEquivMapIso e a b).hom_inv_id
  inv_hom_id := by rw [← vEquivMapIso_hom]; exact (vEquivMapIso e a b).inv_hom_id

/-- Typed inverse counit component of a `V`-equivalence. -/
private def eqvCounitInv (e : VEquivalence V C₁ C₂) (d : C₂) :
    𝟙_ V ⟶ (d ⟶[V] e.functor.obj (e.inverse.obj d)) :=
  e.counitIso.inv.app d

/-- A `V`-equivalence `e` yields a `V`-adjunction `e.functor ⊣_V e.inverse`. -/
private noncomputable def vEquivVAdjunction (e : VEquivalence V C₁ C₂) :
    VAdjunction e.functor e.inverse where
  homIso a d :=
    (mapIso e a (e.inverse.obj d) ≪≫
      { hom := ePostComp (V := V) (e.functor.obj a) (eqvCounit e d)
        inv := ePostComp (V := V) (e.functor.obj a) (eqvCounitInv e d)
        hom_inv_id := by
          have hhi : (λ_ (𝟙_ V)).inv ≫ (e.counitIso.hom.app d ⊗ₘ e.counitIso.inv.app d) ≫
              eComp V (e.functor.obj (e.inverse.obj d)) d (e.functor.obj (e.inverse.obj d)) =
              eId V (e.functor.obj (e.inverse.obj d)) :=
            congrArg (fun τ => τ.app d) e.counitIso.hom_inv_id
          exact (ePostComp_comp (V := V) _ _ _).symm.trans
            ((congrArg (ePostComp (V := V) _) hhi).trans (ePostComp_eId _ _))
        inv_hom_id := by
          have hih : (λ_ (𝟙_ V)).inv ≫ (e.counitIso.inv.app d ⊗ₘ e.counitIso.hom.app d) ≫
              eComp V d (e.functor.obj (e.inverse.obj d)) d = eId V d :=
            congrArg (fun τ => τ.app d) e.counitIso.inv_hom_id
          exact (ePostComp_comp (V := V) _ _ _).symm.trans
            ((congrArg (ePostComp (V := V) _) hih).trans (ePostComp_eId _ _)) }).symm
  naturality_left a b d := by
    change eComp V a b (e.inverse.obj d) ≫ e.functor.map a (e.inverse.obj d) ≫
        ePostComp (V := V) (e.functor.obj a) (eqvCounit e d) =
      (e.functor.map a b ⊗ₘ (e.functor.map b (e.inverse.obj d) ≫
        ePostComp (V := V) (e.functor.obj b) (eqvCounit e d))) ≫
        eComp V (e.functor.obj a) (e.functor.obj b) d
    rw [EnrichedFunctor.map_comp_assoc, eComp_ePostComp, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.comp_id]
  naturality_right a c d := by
    refine (Iso.eq_comp_inv _).mp ?_
    have hn : e.inverse.map c d ≫ e.functor.map (e.inverse.obj c) (e.inverse.obj d) ≫
        ePostComp (V := V) (e.functor.obj (e.inverse.obj c)) (eqvCounit e d) =
        ePreComp (V := V) (eqvCounit e c) d := by
      exact (Category.assoc _ _ _).symm.trans
        ((e.counitIso.hom.naturality c d).trans (Category.id_comp _))
    have hpc : ePostComp (V := V) (e.functor.obj a) (eqvCounitInv e c) ≫
        ePostComp (V := V) (e.functor.obj a) (eqvCounit e c) = 𝟙 _ := by
      have hih : (λ_ (𝟙_ V)).inv ≫ (eqvCounitInv e c ⊗ₘ eqvCounit e c) ≫
          eComp V c (e.functor.obj (e.inverse.obj c)) c = eId V c :=
        congrArg (fun τ => τ.app c) e.counitIso.inv_hom_id
      exact (ePostComp_comp (V := V) _ _ _).symm.trans
        ((congrArg (ePostComp (V := V) _) hih).trans (ePostComp_eId _ _))
    have hm : (mapIso e a (e.inverse.obj c)).inv ≫ e.functor.map a (e.inverse.obj c) =
        𝟙 _ :=
      (mapIso e a (e.inverse.obj c)).inv_hom_id
    change eComp V (e.functor.obj a) c d =
      (((ePostComp (V := V) (e.functor.obj a) (eqvCounitInv e c) ≫
          (mapIso e a (e.inverse.obj c)).inv) ⊗ₘ e.inverse.map c d) ≫
        eComp V a (e.inverse.obj c) (e.inverse.obj d)) ≫
        e.functor.map a (e.inverse.obj d) ≫ ePostComp (V := V) (e.functor.obj a) (eqvCounit e d)
    rw [Category.assoc, EnrichedFunctor.map_comp_assoc, eComp_ePostComp,
      tensorHom_comp_tensorHom_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      Category.comp_id, Category.assoc, hm, Category.comp_id, Category.assoc, hn,
      tensorHom_def, Category.assoc, ← ePostComp_whiskerRight_eComp, ← comp_whiskerRight_assoc,
      hpc, id_whiskerRight, Category.id_comp]

end ClosedInvariance


section ClosedTransport

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V]
variable {C₁ : Type uC₁} [EnrichedCategory V C₁] [VMonoidalCategory V C₁]
variable {C₂ : Type uC₂} [EnrichedCategory V C₂] [VMonoidalCategory V C₂]

/-- `V`-naturality of the tensorator of a `V`-monoidal functor in the second variable. -/
private lemma vTensorIso_natural_right (G : VMonoidalFunctor V C₂ C₁) (b c d : C₂) :
    (vTensorLeft V b).map c d ≫
        G.toVFunctor.map (VMonoidalCategory.vTensorObj V b c) (VMonoidalCategory.vTensorObj V b d) ≫
        ePostComp (V := V) (G.toVFunctor.obj (VMonoidalCategory.vTensorObj V b c))
          (ForgetEnrichment.homTo V (G.vTensorIso b d).hom) =
      G.toVFunctor.map c d ≫
        (vTensorLeft V (G.toVFunctor.obj b)).map (G.toVFunctor.obj c) (G.toVFunctor.obj d) ≫
        ePreComp (V := V) (ForgetEnrichment.homTo V (G.vTensorIso b c).hom)
          (VMonoidalCategory.vTensorObj V (G.toVFunctor.obj b) (G.toVFunctor.obj d)) := by
  have h := G.vTensorIso_natural b c b d
  change ((λ_ (c ⟶[V] d)).inv ≫ (eId V b ▷ (c ⟶[V] d)) ≫
      VMonoidalCategory.vTensorHom b b c d) ≫ _ ≫ _ =
    G.toVFunctor.map c d ≫ ((λ_ _).inv ≫ (eId V (G.toVFunctor.obj b) ▷ _) ≫
      VMonoidalCategory.vTensorHom _ _ _ _) ≫ _
  simp only [Category.assoc]
  rw [h, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    EnrichedFunctor.map_id, tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc]

omit [BraidedCategory V] in
/-- Whiskering a `V`-naturality condition by a `V`-functor. -/
private lemma vNatCond_comp_right {X Y : EnrichedFunctor V C₂ C₁} (F : EnrichedFunctor V C₁ C₂)
    (e : ∀ c, ForgetEnrichment.of V (X.obj c) ≅ ForgetEnrichment.of V (Y.obj c))
    (he : ∀ c d, X.map c d ≫ ePostComp (V := V) (X.obj c) (ForgetEnrichment.homTo V (e d).hom) =
      Y.map c d ≫ ePreComp (V := V) (ForgetEnrichment.homTo V (e c).hom) (Y.obj d)) (c d : C₂) :
    (X.comp V F).map c d ≫ ePostComp (V := V) ((X.comp V F).obj c)
        (ForgetEnrichment.homTo V (F.forget.mapIso (e d)).hom) =
      (Y.comp V F).map c d ≫ ePreComp (V := V)
        (ForgetEnrichment.homTo V (F.forget.mapIso (e c)).hom) ((Y.comp V F).obj d) := by
  change (X.map c d ≫ F.map _ _) ≫ ePostComp (V := V) (F.obj (X.obj c))
      (ForgetEnrichment.homTo V (F.forget.map (e d).hom)) =
    (Y.map c d ≫ F.map _ _) ≫ ePreComp (V := V)
      (ForgetEnrichment.homTo V (F.forget.map (e c).hom)) (F.obj (Y.obj d))
  rw [Category.assoc, ← enrichedFunctor_ePostComp_map, Category.assoc,
    ← enrichedFunctor_ePreComp_map, ← Category.assoc, he, Category.assoc]

/-- Closedness (Definition 6.6) is invariant under `V`-monoidal equivalence. -/
theorem IsClosedVMonoidal.of_vMonoidalEquivalence (e : VMonoidalEquivalence V C₁ C₂)
    (h : IsClosedVMonoidal V C₁) : IsClosedVMonoidal V C₂ := by
  intro b
  let F := e.functor.toVFunctor
  let G := e.inverse.toVFunctor
  obtain ⟨R, ⟨hR⟩⟩ := h (G.obj b)
  let adjF : VAdjunction F G := vEquivVAdjunction e.toVEquivalence
  let adjG : VAdjunction G F := vEquivVAdjunction e.toVEquivalence.symm
  let adj0 := vAdjunctionComp (vAdjunctionComp adjG hR) adjF
  let adj1 : VAdjunction (((vTensorLeft V b).comp V G).comp V F) (G.comp V (R.comp V F)) :=
    vAdjunctionOfVNatIsoLeft (L₂ := (G.comp V (vTensorLeft V (G.obj b))).comp V F)
      (fun c => F.forget.mapIso (e.inverse.vTensorIso b c))
      (vNatCond_comp_right (X := (vTensorLeft V b).comp V G)
        (Y := G.comp V (vTensorLeft V (G.obj b))) F (fun c => e.inverse.vTensorIso b c)
        (fun c d => (Category.assoc _ _ _).trans
          ((vTensorIso_natural_right e.inverse b c d).trans (Category.assoc _ _ _).symm)))
      adj0
  let ε : ∀ c : C₂, ForgetEnrichment.of V ((vTensorLeft V b).obj c) ≅
      ForgetEnrichment.of V ((((vTensorLeft V b).comp V G).comp V F).obj c) := fun c =>
    (e.toVEquivalence.counitIso.forget.app
      (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V b c))).symm
  refine ⟨G.comp V (R.comp V F), ⟨vAdjunctionOfVNatIsoLeft (L₁ := vTensorLeft V b)
    (L₂ := ((vTensorLeft V b).comp V G).comp V F) ε (fun c d => ?_) adj1⟩⟩
  have hn := e.toVEquivalence.counitIso.inv.naturality (VMonoidalCategory.vTensorObj V b c)
    (VMonoidalCategory.vTensorObj V b d)
  exact (congrArg ((vTensorLeft V b).map c d ≫ ·) ((Category.id_comp _).symm.trans hn)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Category.assoc _ _ _).symm))

end ClosedTransport

/-! ### Invariance of central closedness and sharpness of Theorem 1.1 -/

section Sharpness

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V]
variable {C₁ : Type uC₁} [EnrichedCategory V C₁] [VMonoidalCategory V C₁]
variable {C₂ : Type uC₂} [EnrichedCategory V C₂] [VMonoidalCategory V C₂]

/-- The hypothesis of the corrected Theorem 1.1 is invariant under `V`-monoidal equivalence. -/
theorem IsCentralClosedVMonoidal.of_vMonoidalEquivalence (e : VMonoidalEquivalence V C₁ C₂)
    (h : IsCentralClosedVMonoidal V C₁) : IsCentralClosedVMonoidal V C₂ where
  left := IsClosedVMonoidal.of_vMonoidalEquivalence e h.left
  isIso_halfBraiding F adj₂ b v :=
    isIso_halfBraiding_of_vMonoidalEquivalence e h
      (IsClosedVMonoidal.of_vMonoidalEquivalence e h.left) F adj₂ b v

/-- **Necessity of the hypothesis of the corrected Theorem 1.1.** Every `V`-monoidal category
that is `V`-monoidally equivalent to some `T // F^Z` (with `T` closed monoidal and
`F^Z : V ⥤ Z(T)` strongly unital braided oplax monoidal with `F^Z ⋙ forget ⊣ R`) is centrally
closed. -/
theorem isCentralClosedVMonoidal_of_vMonoidalEquivalence_centerQuotient
    {T : Type uT} [Category.{vT} T] [MonoidalCategory T] [MonoidalClosed T]
    (FZ : V ⥤ DrinfeldCenter T) [FZ.OplaxMonoidal] [FZ.OplaxBraided] [IsIso (η FZ)]
    {R : T ⥤ V} (adj : centerForgetComp FZ ⊣ R)
    (e : VMonoidalEquivalence V C₁ (CenterQuotient FZ adj)) : IsCentralClosedVMonoidal V C₁ :=
  (centerQuotient_isCentralClosed FZ adj).of_vMonoidalEquivalence e.symm

/-- **Sharpness of the corrected Theorem 1.1.** Let `C` be a `V`-monoidal category with a left
adjoint `F ⊣ R_{1_C}`. Then `C` is `V`-monoidally equivalent to `T // F^Z` for some closed
monoidal category `T` and some strongly unital braided oplax monoidal functor
`F^Z : V ⥤ Z(T)` whose underlying functor `F^Z ⋙ forget` has a right adjoint, if and only if
`C` is centrally closed (`IsCentralClosedVMonoidal`).

The forward direction is round-trip 1 (`vMonoidalRoundTripEquiv`, with `T = C^V`); the reverse
direction combines `centerQuotient_isCentralClosed` with the invariance of central closedness
under `V`-monoidal equivalence. Hence the hypothesis `IsCentralClosedVMonoidal` of
`closedVMonoidalCorrespondence` is best possible: it is exactly the class of `V`-monoidal
categories (with `F ⊣ R_{1_C}`) reached by the paper's right-hand side. -/
theorem isCentralClosedVMonoidal_iff_exists_centerQuotient
    {F : V ⥤ ForgetEnrichment V C₁} (adj1 : F ⊣ repFunctor V C₁ (VMonoidalCategory.vUnit V)) :
    IsCentralClosedVMonoidal V C₁ ↔
      ∃ (T : Type uC₁) (_ : Category.{vV} T) (_ : MonoidalCategory T) (_ : MonoidalClosed T)
        (FZ : V ⥤ DrinfeldCenter T) (_ : FZ.OplaxMonoidal) (_ : FZ.OplaxBraided)
        (_ : IsIso (η FZ)) (R : T ⥤ V) (adj : centerForgetComp FZ ⊣ R),
        Nonempty (VMonoidalEquivalence V C₁ (CenterQuotient FZ adj)) := by
  constructor
  · intro hbi
    let : MonoidalClosed (ForgetEnrichment V C₁) := closedVMonoidalMonoidalClosed hbi.left
    exact ⟨ForgetEnrichment V C₁, inferInstance, inferInstance, inferInstance,
      centerLiftFunctor hbi adj1, inferInstance, inferInstance, inferInstance, _,
      adj1.ofNatIsoLeft (centerLiftIsoF hbi adj1), ⟨vMonoidalRoundTripEquiv hbi adj1⟩⟩
  · rintro ⟨T, _, _, _, FZ, _, _, _, R, adj, ⟨e⟩⟩
    exact isCentralClosedVMonoidal_of_vMonoidalEquivalence_centerQuotient FZ adj e

end Sharpness

/-! ### The `Mono3` counterexample is not of the form `T // F^Z` -/

/-- `Mono3` is not `V`-monoidally equivalent to any `T // F^Z` with `T` closed. -/
theorem mono3_isEmpty_vMonoidalEquivalence_centerQuotient
    {T : Type uT} [Category.{vT} T] [MonoidalCategory T] [MonoidalClosed T]
    (FZ : BoolPoset ⥤ DrinfeldCenter T) [FZ.OplaxMonoidal] [FZ.OplaxBraided] [IsIso (η FZ)]
    {R : T ⥤ BoolPoset} (adj : centerForgetComp FZ ⊣ R) :
    IsEmpty (VMonoidalEquivalence BoolPoset Mono3 (CenterQuotient FZ adj)) :=
  ⟨fun e => mono3_not_isCentralClosedVMonoidal
    (isCentralClosedVMonoidal_of_vMonoidalEquivalence_centerQuotient FZ adj e)⟩

/-- The side hypotheses of `isCentralClosedVMonoidal_iff_exists_centerQuotient` do not suffice:
`Mono3` is closed and `R_{1_C}` has a left adjoint, yet `Mono3` is not `V`-monoidally equivalent
to any `T // F^Z`. -/
theorem mono3_closed_not_centerQuotient :
    IsClosedVMonoidal BoolPoset Mono3 ∧
      (repFunctor BoolPoset Mono3 (VMonoidalCategory.vUnit BoolPoset)).IsRightAdjoint ∧
      ¬ ∃ (T : Type) (_ : Category.{0} T) (_ : MonoidalCategory T) (_ : MonoidalClosed T)
        (FZ : BoolPoset ⥤ DrinfeldCenter T) (_ : FZ.OplaxMonoidal) (_ : FZ.OplaxBraided)
        (_ : IsIso (η FZ)) (R : T ⥤ BoolPoset) (adj : centerForgetComp FZ ⊣ R),
        Nonempty (VMonoidalEquivalence BoolPoset Mono3 (CenterQuotient FZ adj)) :=
  ⟨mono3_isClosedVMonoidal, ⟨_, ⟨underlyingAdjOfVRepVAdj mono3UnitLeftVAdj⟩⟩,
    fun h => mono3_not_isCentralClosedVMonoidal
      ((isCentralClosedVMonoidal_iff_exists_centerQuotient
        (underlyingAdjOfVRepVAdj mono3UnitLeftVAdj)).mpr h)⟩

end Papers.arxiv_1809_09782
