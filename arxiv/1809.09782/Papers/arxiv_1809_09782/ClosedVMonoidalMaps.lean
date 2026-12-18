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

public import Papers.arxiv_1809_09782.ClosedVMonoidalForward
public import Papers.arxiv_1809_09782.DrinfeldCenterEquiv

import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Forward Functoriality for Centrally Closed `V`-Monoidal Categories (Section 6)

This module establishes well-definedness up to equivalence of the forward construction
`C ↦ (C^V, F^Z)` of Theorem 1.1 / Theorem 6.9:
- `eForgetEquiv`: exposed underlying strong monoidal equivalence `C₁^V ≌ C₂^V` of a
  `V`-monoidal equivalence `e : VMonoidalEquivalence V C₁ C₂`.
- `vEquivMapIso`: every `V`-equivalence acts by isomorphisms on enriched hom-objects.
- `centerLiftEquivIso` & `centerLift_equiv_iso_isOplax`: a `V`-monoidal equivalence `e`
  induces an oplax monoidal natural isomorphism
  `centerLiftFunctor hbi₁ adj₁ ⋙ DrinfeldCenter.map (eForgetEquiv e) ≅ centerLiftFunctor hbi₂ adj₂`.
- `centerLiftAdjUniq` & `centerLift_adj_uniq_isOplax`: uniqueness of `centerLiftFunctor` up to
  oplax monoidal natural isomorphism independent of the choice of left adjoint `F ⊣ repFunctor`.
-/

public section

namespace Papers.arxiv_1809_09782

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open CategoryTheory.BraidedCategory CategoryTheory.Functor.OplaxMonoidal
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.Monoidal

universe vV uV uC₁ uC₂

section ForwardFunctoriality

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V]
variable {C₁ : Type uC₁} [EnrichedCategory V C₁] [VMonoidalCategory V C₁]
variable {C₂ : Type uC₂} [EnrichedCategory V C₂] [VMonoidalCategory V C₂]

/-- Exposed underlying equivalence `C₁^V ≌ C₂^V` of a `V`-monoidal equivalence, whose `.functor`
is definitionally `e.functor.toVFunctor.forget` and `.inverse` is `e.inverse.toVFunctor.forget`. -/
@[expose]
noncomputable def eForgetEquiv (e : VMonoidalEquivalence V C₁ C₂) :
    ForgetEnrichment V C₁ ≌ ForgetEnrichment V C₂ :=
  CategoryTheory.Equivalence.mk e.functor.toVFunctor.forget e.inverse.toVFunctor.forget
    ((EnrichedFunctor.forgetId V C₁).symm ≪≫ e.unitIso.toVNatIso.forget ≪≫
      EnrichedFunctor.forgetComp e.functor.toVFunctor e.inverse.toVFunctor)
    ((EnrichedFunctor.forgetComp e.inverse.toVFunctor e.functor.toVFunctor).symm ≪≫
      e.counitIso.toVNatIso.forget ≪≫ EnrichedFunctor.forgetId V C₂)

noncomputable instance eForgetEquivMonoidal (e : VMonoidalEquivalence V C₁ C₂) :
    (eForgetEquiv e).functor.Monoidal :=
  e.functor.forgetMonoidal

/-- Every `V`-equivalence acts by isomorphisms on enriched hom-objects. -/
noncomputable def vEquivMapIso (e : VEquivalence V C₁ C₂) (a b : C₁) :
    (a ⟶[V] b) ≅ (e.functor.obj a ⟶[V] e.functor.obj b) := by
  let f : (a ⟶[V] b) ⟶ (e.functor.obj a ⟶[V] e.functor.obj b) := e.functor.map a b
  let g : (e.functor.obj a ⟶[V] e.functor.obj b) ⟶
      (e.inverse.obj (e.functor.obj a) ⟶[V] e.inverse.obj (e.functor.obj b)) :=
    e.inverse.map (e.functor.obj a) (e.functor.obj b)
  let h : (e.inverse.obj (e.functor.obj a) ⟶[V] e.inverse.obj (e.functor.obj b)) ⟶
      (a ⟶[V] b) :=
    ePreComp (V := V) (e.unitIso.hom.app a) (e.inverse.obj (e.functor.obj b)) ≫
      ePostComp (V := V) a (e.unitIso.inv.app b)
  have hcomp_fg : f ≫ g ≫ h = 𝟙 (a ⟶[V] b) := by
    let c := EnrichedFunctor.comp V e.functor e.inverse
    let uHa : 𝟙_ V ⟶ (a ⟶[V] c.obj a) := e.unitIso.hom.app a
    let uHb : 𝟙_ V ⟶ (b ⟶[V] c.obj b) := e.unitIso.hom.app b
    let uIb : 𝟙_ V ⟶ (c.obj b ⟶[V] b) := e.unitIso.inv.app b
    have hnat : c.map a b ≫ ePreComp (V := V) uHa (c.obj b) = ePostComp (V := V) a uHb := by
      have hn := e.unitIso.hom.naturality a b
      simpa [c, uHa, uHb, EnrichedFunctor.id, EnrichedFunctor.comp] using hn.symm
    have hfg : f ≫ g ≫ h = (c.map a b ≫ ePreComp (V := V) uHa (c.obj b)) ≫
        ePostComp (V := V) a uIb := by
      simp only [f, g, h, c, uHa, uIb, EnrichedFunctor.comp, Category.assoc]
      rfl
    have hhi : (λ_ (𝟙_ V)).inv ≫ (uHb ⊗ₘ uIb) ≫ eComp V b (c.obj b) b = eId V b :=
      congrArg (fun τ => τ.app b) e.unitIso.hom_inv_id
    rw [hfg, hnat, ← ePostComp_comp, hhi, ePostComp_eId]
  let k : (e.inverse.obj (e.functor.obj a) ⟶[V] e.inverse.obj (e.functor.obj b)) ⟶
      (e.functor.obj (e.inverse.obj (e.functor.obj a)) ⟶[V]
        e.functor.obj (e.inverse.obj (e.functor.obj b))) :=
    e.functor.map _ _
  let h' : (e.functor.obj (e.inverse.obj (e.functor.obj a)) ⟶[V]
        e.functor.obj (e.inverse.obj (e.functor.obj b))) ⟶
      (e.functor.obj a ⟶[V] e.functor.obj b) :=
    ePreComp (V := V) (e.counitIso.inv.app (e.functor.obj a)) _ ≫
      ePostComp (V := V) (e.functor.obj a) (e.counitIso.hom.app (e.functor.obj b))
  have hcomp_gk : g ≫ k ≫ h' = 𝟙 _ := by
    let c' := EnrichedFunctor.comp V e.inverse e.functor
    let cIa : 𝟙_ V ⟶ (e.functor.obj a ⟶[V] c'.obj (e.functor.obj a)) :=
      e.counitIso.inv.app (e.functor.obj a)
    let cIb : 𝟙_ V ⟶ (e.functor.obj b ⟶[V] c'.obj (e.functor.obj b)) :=
      e.counitIso.inv.app (e.functor.obj b)
    let cHb : 𝟙_ V ⟶ (c'.obj (e.functor.obj b) ⟶[V] e.functor.obj b) :=
      e.counitIso.hom.app (e.functor.obj b)
    have hnat : c'.map (e.functor.obj a) (e.functor.obj b) ≫
          ePreComp (V := V) cIa (c'.obj (e.functor.obj b)) =
        ePostComp (V := V) (e.functor.obj a) cIb := by
      have hn := e.counitIso.inv.naturality (e.functor.obj a) (e.functor.obj b)
      simpa [c', cIa, cIb, EnrichedFunctor.id, EnrichedFunctor.comp] using hn.symm
    have hgk : g ≫ k ≫ h' = (c'.map (e.functor.obj a) (e.functor.obj b) ≫
        ePreComp (V := V) cIa (c'.obj (e.functor.obj b))) ≫
        ePostComp (V := V) (e.functor.obj a) cHb := by
      simp only [g, k, h', c', cIa, cHb, EnrichedFunctor.comp, Category.assoc]
      rfl
    have hih : (λ_ (𝟙_ V)).inv ≫ (cIb ⊗ₘ cHb) ≫
          eComp V (e.functor.obj b) (c'.obj (e.functor.obj b)) (e.functor.obj b) =
        eId V (e.functor.obj b) :=
      congrArg (fun τ => τ.app (e.functor.obj b)) e.counitIso.inv_hom_id
    rw [hgk, hnat, ← ePostComp_comp, hih, ePostComp_eId]
  have hh_iso : IsIso h := by
    let c := EnrichedFunctor.comp V e.functor e.inverse
    let uHa : 𝟙_ V ⟶ (a ⟶[V] c.obj a) := e.unitIso.hom.app a
    let uIa : 𝟙_ V ⟶ (c.obj a ⟶[V] a) := e.unitIso.inv.app a
    let uHb : 𝟙_ V ⟶ (b ⟶[V] c.obj b) := e.unitIso.hom.app b
    let uIb : 𝟙_ V ⟶ (c.obj b ⟶[V] b) := e.unitIso.inv.app b
    have hhiA : (λ_ (𝟙_ V)).inv ≫ (uHa ⊗ₘ uIa) ≫ eComp V a (c.obj a) a = eId V a :=
      congrArg (fun τ => τ.app a) e.unitIso.hom_inv_id
    have hhiB : (λ_ (𝟙_ V)).inv ≫ (uHb ⊗ₘ uIb) ≫ eComp V b (c.obj b) b = eId V b :=
      congrArg (fun τ => τ.app b) e.unitIso.hom_inv_id
    have hihA : (λ_ (𝟙_ V)).inv ≫ (uIa ⊗ₘ uHa) ≫ eComp V (c.obj a) a (c.obj a) = eId V (c.obj a) :=
      congrArg (fun τ => τ.app a) e.unitIso.inv_hom_id
    have hihB : (λ_ (𝟙_ V)).inv ≫ (uIb ⊗ₘ uHb) ≫ eComp V (c.obj b) b (c.obj b) = eId V (c.obj b) :=
      congrArg (fun τ => τ.app b) e.unitIso.inv_hom_id
    refine ⟨⟨ePostComp (V := V) a uHb ≫ ePreComp (V := V) uIa (c.obj b), ?_, ?_⟩⟩
    -- Unfold `h` as pre-composition by `uHa` followed by post-composition by `uIb`.
    · change (ePreComp (V := V) uHa (c.obj b) ≫ ePostComp (V := V) a uIb) ≫
        (ePostComp (V := V) a uHb ≫ ePreComp (V := V) uIa (c.obj b)) = 𝟙 (c.obj a ⟶[V] c.obj b)
      rw [Category.assoc, ← Category.assoc (ePostComp _ _), ← ePostComp_comp,
        hihB, ePostComp_eId, Category.id_comp, ← ePreComp_comp, hihA, ePreComp_eId]
    -- Unfold `h` in the reverse composition order.
    · change (ePostComp (V := V) a uHb ≫ ePreComp (V := V) uIa (c.obj b)) ≫
        (ePreComp (V := V) uHa (c.obj b) ≫ ePostComp (V := V) a uIb) = 𝟙 (a ⟶[V] b)
      rw [Category.assoc, ← Category.assoc (ePreComp _ _), ← ePreComp_comp,
        hhiA, ePreComp_eId, Category.id_comp, ← ePostComp_comp, hhiB, ePostComp_eId]
  have hg_splitMono : IsSplitMono g := ⟨⟨⟨k ≫ h', hcomp_gk⟩⟩⟩
  have hg_splitEpi : IsSplitEpi g :=
    ⟨⟨⟨h ≫ f, by
      rw [← cancel_mono h, Category.assoc, Category.assoc, Category.id_comp,
        hcomp_fg, Category.comp_id]⟩⟩⟩
  have hg_iso : IsIso g := isIso_of_epi_of_isSplitMono g
  have hgh_iso : IsIso (g ≫ h) := inferInstance
  exact
    { hom := f
      inv := g ≫ h
      hom_inv_id := hcomp_fg
      inv_hom_id := by
        rw [← cancel_mono (g ≫ h), Category.assoc, hcomp_fg, Category.comp_id, Category.id_comp] }

omit [BraidedCategory V] [VMonoidalCategory V C₁] [VMonoidalCategory V C₂] in
/-- The forward component of `vEquivMapIso` is the action of `e.functor` on hom-objects. -/
lemma vEquivMapIso_hom (e : VEquivalence V C₁ C₂) (a b : C₁) :
    (vEquivMapIso e a b).hom = e.functor.map a b := by
  rfl

/-- Natural isomorphism `E.inverse ⋙ repFunctor V C₁ a ≅ repFunctor V C₂ (e.functor.obj a)`
compatible with `E.toAdjunction`. -/
noncomputable def eRepIsoGeneral (e : VMonoidalEquivalence V C₁ C₂) (a : C₁) :
    (eForgetEquiv e).inverse ⋙ repFunctor V C₁ a ≅
      repFunctor V C₂ (e.functor.toVFunctor.obj a) :=
  NatIso.ofComponents
    (fun b =>
      let b' := ForgetEnrichment.to V b
      let F := e.functor.toVFunctor
      let G := e.inverse.toVFunctor
      let ch : ForgetEnrichment.of V (F.obj (G.obj b')) ⟶ ForgetEnrichment.of V b' :=
        (eForgetEquiv e).counitIso.hom.app b
      let ci : ForgetEnrichment.of V b' ⟶ ForgetEnrichment.of V (F.obj (G.obj b')) :=
        (eForgetEquiv e).counitIso.inv.app b
      vEquivMapIso e.toVEquivalence a (G.obj b') ≪≫
        { hom := ePostComp (V := V) (F.obj a) (homToOf ch)
          inv := ePostComp (V := V) (F.obj a) (homToOf ci)
          hom_inv_id := by
            have hhi : ch ≫ ci = 𝟙 (ForgetEnrichment.of V (F.obj (G.obj b'))) :=
              (eForgetEquiv e).counitIso.hom_inv_id_app b
            -- Unfold `ePostComp` composition on `homToOf ch` and `homToOf ci`.
            change ePostComp (V := V) (F.obj a) (homToOf ch) ≫
                ePostComp (V := V) (F.obj a) (homToOf ci) =
              𝟙 (F.obj a ⟶[V] F.obj (G.obj b'))
            rw [ePostComp_homToOf_comp, hhi, ePostComp_homToOf_id]
          inv_hom_id := by
            have hih : ci ≫ ch = 𝟙 (ForgetEnrichment.of V b') :=
              (eForgetEquiv e).counitIso.inv_hom_id_app b
            -- Unfold `ePostComp` composition on `homToOf ci` and `homToOf ch`.
            change ePostComp (V := V) (F.obj a) (homToOf ci) ≫
                ePostComp (V := V) (F.obj a) (homToOf ch) =
              𝟙 (F.obj a ⟶[V] b')
            rw [ePostComp_homToOf_comp, hih, ePostComp_homToOf_id] })
    (fun {b₁ b₂} f => by
      let E := eForgetEquiv e
      let F := e.functor.toVFunctor
      let G := e.inverse.toVFunctor
      let b₁' := ForgetEnrichment.to V b₁
      let b₂' := ForgetEnrichment.to V b₂
      let gf : ForgetEnrichment.of V (G.obj b₁') ⟶ ForgetEnrichment.of V (G.obj b₂') :=
        G.forget.map f
      let Fgf : ForgetEnrichment.of V (F.obj (G.obj b₁')) ⟶
          ForgetEnrichment.of V (F.obj (G.obj b₂')) := F.forget.map gf
      let ch₁ : ForgetEnrichment.of V (F.obj (G.obj b₁')) ⟶ ForgetEnrichment.of V b₁' :=
        E.counitIso.hom.app b₁
      let ch₂ : ForgetEnrichment.of V (F.obj (G.obj b₂')) ⟶ ForgetEnrichment.of V b₂' :=
        E.counitIso.hom.app b₂
      let f' : ForgetEnrichment.of V b₁' ⟶ ForgetEnrichment.of V b₂' := f
      -- Unfold `repFunctor.map` and `eRepIsoGeneral.hom` components as `ePostComp`/`F.map`.
      change ePostComp (V := V) a (homToOf gf) ≫ F.map a (G.obj b₂') ≫
          ePostComp (V := V) (F.obj a) (homToOf ch₂) =
        (F.map a (G.obj b₁') ≫ ePostComp (V := V) (F.obj a) (homToOf ch₁)) ≫
          ePostComp (V := V) (F.obj a) (homToOf f')
      have hpost : ePostComp (V := V) a (homToOf gf) ≫ F.map a (G.obj b₂') =
          F.map a (G.obj b₁') ≫ ePostComp (V := V) (F.obj a) (homToOf Fgf) :=
        enrichedFunctor_ePostComp_map F gf
      have hnat : Fgf ≫ ch₂ = ch₁ ≫ f' := E.counitIso.hom.naturality f
      rw [← Category.assoc, hpost, Category.assoc, ePostComp_homToOf_comp, hnat,
        ← ePostComp_homToOf_comp, Category.assoc])

/-- Natural isomorphism `E.inverse ⋙ repFunctor V C₁ (vUnit V) ≅ repFunctor V C₂ (vUnit V)`. -/
noncomputable def eRepUnitIso (e : VMonoidalEquivalence V C₁ C₂) :
    (eForgetEquiv e).inverse ⋙ repFunctor V C₁ (VMonoidalCategory.vUnit V) ≅
      repFunctor V C₂ (VMonoidalCategory.vUnit V) :=
  eRepIsoGeneral e (VMonoidalCategory.vUnit V) ≪≫
    NatIso.ofComponents
      (fun b =>
        let b' := ForgetEnrichment.to V b
        { hom := ePreComp (V := V) (homToOf e.functor.vUnitIso.inv) b'
          inv := ePreComp (V := V) (homToOf e.functor.vUnitIso.hom) b'
          hom_inv_id := by
            -- Unfold `ePreComp` composition on `vUnitIso.inv` and `vUnitIso.hom`.
            change ePreComp (V := V) (homToOf e.functor.vUnitIso.inv) b' ≫
                ePreComp (V := V) (homToOf e.functor.vUnitIso.hom) b' =
              𝟙 (e.functor.toVFunctor.obj (VMonoidalCategory.vUnit V) ⟶[V] b')
            rw [ePreComp_homToOf_comp, Iso.hom_inv_id, ePreComp_homToOf_id]
          inv_hom_id := by
            -- Unfold `ePreComp` composition on `vUnitIso.hom` and `vUnitIso.inv`.
            change ePreComp (V := V) (homToOf e.functor.vUnitIso.hom) b' ≫
                ePreComp (V := V) (homToOf e.functor.vUnitIso.inv) b' =
              𝟙 (VMonoidalCategory.vUnit V ⟶[V] b')
            rw [ePreComp_homToOf_comp, Iso.inv_hom_id, ePreComp_homToOf_id] })
      (fun {b₁ b₂} f => by
        -- Unfold `repFunctor.map` as `ePostComp` to commute with `ePreComp`.
        change ePostComp (V := V) _ (homToOf f) ≫
            ePreComp (V := V) (homToOf e.functor.vUnitIso.inv) _ =
          ePreComp (V := V) (homToOf e.functor.vUnitIso.inv) _ ≫
            ePostComp (V := V) _ (homToOf f)
        exact (ePreComp_ePostComp _ _).symm)

lemma eRepIsoGeneral_hom_postComp (e : VMonoidalEquivalence V C₁ C₂)
    (a : C₁) (x : ForgetEnrichment V C₁) :
    (repFunctor V C₁ a).map ((eForgetEquiv e).unitIso.hom.app x) ≫
        (eRepIsoGeneral e a).hom.app ((eForgetEquiv e).functor.obj x) =
      e.functor.toVFunctor.map a (ForgetEnrichment.to V x) := by
  let E := eForgetEquiv e
  let F := e.functor.toVFunctor
  let G := e.inverse.toVFunctor
  let x' := ForgetEnrichment.to V x
  let ux : ForgetEnrichment.of V x' ⟶ ForgetEnrichment.of V (G.obj (F.obj x')) :=
    E.unitIso.hom.app x
  let Fux : ForgetEnrichment.of V (F.obj x') ⟶ ForgetEnrichment.of V (F.obj (G.obj (F.obj x'))) :=
    F.forget.map ux
  let cFx : ForgetEnrichment.of V (F.obj (G.obj (F.obj x'))) ⟶ ForgetEnrichment.of V (F.obj x') :=
    E.counitIso.hom.app (E.functor.obj x)
  -- Unfold `repFunctor.map` and `eRepIsoGeneral.hom` in terms of `ePostComp` and `F.map`.
  change ePostComp (V := V) a (homToOf ux) ≫ F.map a (G.obj (F.obj x')) ≫
      ePostComp (V := V) (F.obj a) (homToOf cFx) = F.map a x'
  have hpost : ePostComp (V := V) a (homToOf ux) ≫ F.map a (G.obj (F.obj x')) =
      F.map a x' ≫ ePostComp (V := V) (F.obj a) (homToOf Fux) :=
    enrichedFunctor_ePostComp_map F ux
  have htri : Fux ≫ cFx = 𝟙 (ForgetEnrichment.of V (F.obj x')) :=
    E.functor_unitIso_comp x
  rw [← Category.assoc, hpost, Category.assoc, ePostComp_homToOf_comp, htri,
    ePostComp_homToOf_id, Category.comp_id]

omit [BraidedCategory V] in
private lemma homToOf_comp_ePostComp {C : Type uC₁} [EnrichedCategory V C]
    {a b c : C}
    (f : ForgetEnrichment.of V a ⟶ ForgetEnrichment.of V b)
    (g : ForgetEnrichment.of V b ⟶ ForgetEnrichment.of V c) :
    homToOf f ≫ ePostComp (V := V) a (homToOf g) = homToOf (f ≫ g) := by
  rw [← eId_comp_ePostComp (V := V) (homToOf f), Category.assoc, ePostComp_homToOf_comp,
    eId_comp_ePostComp]

private lemma homToOf_tensorHom_eq {C : Type uC₁} [EnrichedCategory V C] [VMonoidalCategory V C]
    {a₁ a₂ b₁ b₂ : C}
    (f : ForgetEnrichment.of V a₁ ⟶ ForgetEnrichment.of V a₂)
    (g : ForgetEnrichment.of V b₁ ⟶ ForgetEnrichment.of V b₂) :
    homToOf (f ⊗ₘ g) =
      (λ_ (𝟙_ V)).inv ≫ (homToOf f ⊗ₘ homToOf g) ≫
        VMonoidalCategory.vTensorHom a₁ a₂ b₁ b₂ :=
  rfl

section CenterLiftEquiv

variable (e : VMonoidalEquivalence V C₁ C₂)
variable (hbi₁ : IsCentralClosedVMonoidal V C₁) (hbi₂ : IsCentralClosedVMonoidal V C₂)
variable {F₁ : V ⥤ ForgetEnrichment V C₁}
  (adj₁ : F₁ ⊣ repFunctor V C₁ (VMonoidalCategory.vUnit V))
variable {F₂ : V ⥤ ForgetEnrichment V C₂}
  (adj₂ : F₂ ⊣ repFunctor V C₂ (VMonoidalCategory.vUnit V))

/-- Transported adjunction `F₁ ⋙ (eForgetEquiv e).functor ⊣ repFunctor V C₂ (vUnit V)`. -/
noncomputable def transportedAdj1 :
    F₁ ⋙ (eForgetEquiv e).functor ⊣ repFunctor V C₂ (VMonoidalCategory.vUnit V) :=
  (adj₁.comp (eForgetEquiv e).toAdjunction).ofNatIsoRight (eRepUnitIso e)

private lemma transportedAdj1_homEquiv_map (v : V) (x : ForgetEnrichment V C₁)
    (g : F₁.obj v ⟶ x) :
    (transportedAdj1 e adj₁).homEquiv v ((eForgetEquiv e).functor.obj x)
        ((eForgetEquiv e).functor.map g) =
      adj1Mate adj₁ g ≫
        e.functor.toVFunctor.map (VMonoidalCategory.vUnit V) (ForgetEnrichment.to V x) ≫
        ePreComp (V := V) (homToOf e.functor.vUnitIso.inv)
          (e.functor.toVFunctor.obj (ForgetEnrichment.to V x)) := by
  let E := eForgetEquiv e
  have hstep : (transportedAdj1 e adj₁).homEquiv v (E.functor.obj x) (E.functor.map g) =
      (adj₁.homEquiv v (E.inverse.obj (E.functor.obj x))
        (E.unitIso.hom.app (F₁.obj v) ≫ E.inverse.map (E.functor.map g))) ≫
        (eRepUnitIso e).hom.app (E.functor.obj x) := by
    rw [transportedAdj1, Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv]
    rfl
  rw [hstep]
  have hnat : E.unitIso.hom.app (F₁.obj v) ≫ E.inverse.map (E.functor.map g) =
      g ≫ E.unitIso.hom.app x := (E.unitIso.hom.naturality g).symm
  rw [hnat, adj₁.homEquiv_naturality_right]
  have hp : (repFunctor V C₁ (VMonoidalCategory.vUnit V)).map (E.unitIso.hom.app x) ≫
        (eRepIsoGeneral e (VMonoidalCategory.vUnit V)).hom.app (E.functor.obj x) =
      e.functor.toVFunctor.map (VMonoidalCategory.vUnit V) (ForgetEnrichment.to V x) :=
    eRepIsoGeneral_hom_postComp e (VMonoidalCategory.vUnit V) x
  have hp' : (repFunctor V C₁ (VMonoidalCategory.vUnit V)).map (E.unitIso.hom.app x) ≫
        (eRepUnitIso e).hom.app (E.functor.obj x) =
      e.functor.toVFunctor.map (VMonoidalCategory.vUnit V) (ForgetEnrichment.to V x) ≫
        ePreComp (V := V) (homToOf e.functor.vUnitIso.inv)
          (e.functor.toVFunctor.obj (ForgetEnrichment.to V x)) := by
    simp only [eRepUnitIso, Iso.trans_hom, NatTrans.comp_app]
    rw [← Category.assoc, hp]
    rfl
  rw [Category.assoc, hp']
  rfl

/-- Canonical natural isomorphism `F₁ ⋙ (eForgetEquiv e).functor ≅ F₂` from uniqueness of left
adjoints to `repFunctor V C₂ (vUnit V)`. -/
noncomputable def centerLiftUnderlyingIso :
    F₁ ⋙ (eForgetEquiv e).functor ≅ F₂ :=
  (transportedAdj1 e adj₁).leftAdjointUniq adj₂

private lemma centerLiftUnderlyingIso_hom_mate (v : V) (b : ForgetEnrichment V C₂)
    (h : F₂.obj v ⟶ b) :
    (transportedAdj1 e adj₁).homEquiv v b ((centerLiftUnderlyingIso e adj₁ adj₂).hom.app v ≫ h) =
      adj₂.homEquiv v b h := by
  dsimp only [centerLiftUnderlyingIso]
  rw [(transportedAdj1 e adj₁).homEquiv_naturality_right,
    (transportedAdj1 e adj₁).homEquiv_leftAdjointUniq_hom_app adj₂ v, ← adj₂.homEquiv_unit]

private lemma centerLiftUnderlyingIso_unit (v : V) :
    adj1Unit adj₁ v ≫
        e.functor.toVFunctor.map (VMonoidalCategory.vUnit V) (ForgetEnrichment.to V (F₁.obj v)) ≫
        ePreComp (V := V) (homToOf e.functor.vUnitIso.inv)
          (e.functor.toVFunctor.obj (ForgetEnrichment.to V (F₁.obj v))) ≫
        ePostComp (V := V) (VMonoidalCategory.vUnit V)
          (homToOf ((centerLiftUnderlyingIso e adj₁ adj₂).hom.app v)) =
      adj1Unit adj₂ v := by
  let φv : (eForgetEquiv e).functor.obj (F₁.obj v) ⟶ F₂.obj v :=
    (centerLiftUnderlyingIso e adj₁ adj₂).hom.app v
  have h1 : (transportedAdj1 e adj₁).homEquiv v (F₂.obj v) φv = adj1Unit adj₂ v :=
    (transportedAdj1 e adj₁).homEquiv_leftAdjointUniq_hom_app adj₂ v
  have h2 : (transportedAdj1 e adj₁).homEquiv v (F₂.obj v) φv =
      (transportedAdj1 e adj₁).homEquiv v ((eForgetEquiv e).functor.obj (F₁.obj v))
        ((eForgetEquiv e).functor.map (𝟙 (F₁.obj v))) ≫
        (repFunctor V C₂ (VMonoidalCategory.vUnit V)).map φv := by
    rw [← (transportedAdj1 e adj₁).homEquiv_naturality_right, (eForgetEquiv e).functor.map_id]
    exact congrArg ((transportedAdj1 e adj₁).homEquiv v (F₂.obj v)) (Category.id_comp φv).symm
  rw [h2, transportedAdj1_homEquiv_map] at h1
  have hu1 : adj1Mate adj₁ (𝟙 (F₁.obj v)) = adj1Unit adj₁ v := by
    simp only [adj1Mate, adj1Unit, Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  rw [hu1] at h1
  -- Unfold `(repFunctor V C₂ (vUnit V)).map φv` as `ePostComp` on `homToOf φv`.
  change (adj1Unit adj₁ v ≫
        e.functor.toVFunctor.map (VMonoidalCategory.vUnit V) (ForgetEnrichment.to V (F₁.obj v)) ≫
        ePreComp (V := V) (homToOf e.functor.vUnitIso.inv)
          (e.functor.toVFunctor.obj (ForgetEnrichment.to V (F₁.obj v)))) ≫
      ePostComp (V := V) (VMonoidalCategory.vUnit V) (homToOf φv) = adj1Unit adj₂ v at h1
  simpa only [Category.assoc] using h1

private lemma mapHalfBraiding_at_functor_obj (X : DrinfeldCenter (ForgetEnrichment V C₁))
    (a : ForgetEnrichment V C₁) :
    (DrinfeldCenter.mapHalfBraiding (eForgetEquiv e) X ((eForgetEquiv e).functor.obj a)).hom =
      (e.functor.vTensorIso (ForgetEnrichment.to V a) (ForgetEnrichment.to V X.obj)).inv ≫
        (eForgetEquiv e).functor.map (X.rBraid a).hom ≫
        (e.functor.vTensorIso (ForgetEnrichment.to V X.obj) (ForgetEnrichment.to V a)).hom := by
  let E := eForgetEquiv e
  let x := X.obj
  let ua : a ⟶ E.inverse.obj (E.functor.obj a) := E.unitIso.hom.app a
  let uia : E.inverse.obj (E.functor.obj a) ⟶ a := E.unitIso.inv.app a
  rw [DrinfeldCenter.mapHalfBraiding_hom_eq]
  have htriI : E.counitIso.inv.app (E.functor.obj a) = E.functor.map ua := by
    rw [← cancel_mono (E.counitIso.hom.app (E.functor.obj a)), Iso.inv_hom_id_app]
    exact (E.functor_unitIso_comp a).symm
  have htriH : E.counitIso.hom.app (E.functor.obj a) = E.functor.map uia := by
    have hhi : ua ≫ uia = 𝟙 a := E.unitIso.hom_inv_id_app a
    rw [← cancel_epi (E.counitIso.inv.app (E.functor.obj a)), Iso.inv_hom_id_app, htriI,
      ← E.functor.map_comp, hhi, E.functor.map_id]
    rfl
  rw [htriI, htriH]
  have hL : (E.functor.map ua ▷ E.functor.obj x) ≫
        μ E.functor (E.inverse.obj (E.functor.obj a)) x =
      μ E.functor a x ≫ E.functor.map (ua ▷ x) := by
    rw [← tensorHom_id (E.functor.map ua), ← E.functor.map_id x, μ_natural E.functor, tensorHom_id]
  have hR : E.functor.map (x ◁ uia) ≫ δ E.functor x a =
      δ E.functor x (E.inverse.obj (E.functor.obj a)) ≫
        (E.functor.obj x ◁ E.functor.map uia) := by
    rw [← id_tensorHom x, ← δ_natural E.functor, E.functor.map_id, id_tensorHom]
  have hhb : (ua ▷ x) ≫ (X.rBraid (E.inverse.obj (E.functor.obj a))).hom ≫
        (x ◁ uia) = (X.rBraid a).hom := by
    have hhi : ua ≫ uia = 𝟙 a := E.unitIso.hom_inv_id_app a
    rw [X.rBraid_naturality_assoc ua, ← whiskerLeft_comp, hhi, whiskerLeft_id, Category.comp_id]
  rw [reassoc_of% hL, ← hR, ← E.functor.map_comp_assoc, ← E.functor.map_comp_assoc,
    Category.assoc, hhb]
  have hμ : μ E.functor a x =
      (e.functor.vTensorIso (ForgetEnrichment.to V a) (ForgetEnrichment.to V x)).inv :=
    e.functor.forget_μ a x
  have hδ : δ E.functor x a =
      (e.functor.vTensorIso (ForgetEnrichment.to V x) (ForgetEnrichment.to V a)).hom :=
    e.functor.forget_δ x a
  rw [hμ, hδ]
  rfl

private lemma vMonoidalFunctor_rightUnitor_inv (a' : C₁) :
    e.functor.toVFunctor.forget.map (VMonoidalCategory.vRightUnitor (V := V) a').inv ≫
        (e.functor.vTensorIso a' (VMonoidalCategory.vUnit V)).hom =
      (VMonoidalCategory.vRightUnitor (V := V) (e.functor.toVFunctor.obj a')).inv ≫
        (ForgetEnrichment.of V (e.functor.toVFunctor.obj a') ◁ e.functor.vUnitIso.inv) := by
  let Fa := ForgetEnrichment.of V (e.functor.toVFunctor.obj a')
  let rFa := VMonoidalCategory.vRightUnitor (V := V) (e.functor.toVFunctor.obj a')
  rw [← cancel_mono (Fa ◁ e.functor.vUnitIso.hom), Category.assoc, Category.assoc]
  have hw : (Fa ◁ e.functor.vUnitIso.inv) ≫ (Fa ◁ e.functor.vUnitIso.hom) = 𝟙 _ := by
    rw [← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]
  have hr : rFa.inv ≫ (Fa ◁ e.functor.vUnitIso.inv) ≫ (Fa ◁ e.functor.vUnitIso.hom) = rFa.inv := by
    rw [hw]
    exact Category.comp_id rFa.inv
  -- Match the RHS with `hr` by unfolding `rFa` and `Fa`.
  change _ = rFa.inv ≫ (Fa ◁ e.functor.vUnitIso.inv) ≫ (Fa ◁ e.functor.vUnitIso.hom)
  rw [hr, ← cancel_mono rFa.hom, Category.assoc, Category.assoc, Iso.inv_hom_id]
  rw [e.functor.vRightUnitality a', ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id]

private lemma vMonoidalFunctor_leftUnitor_inv (a' : C₁) :
    e.functor.toVFunctor.forget.map (VMonoidalCategory.vLeftUnitor (V := V) a').inv ≫
        (e.functor.vTensorIso (VMonoidalCategory.vUnit V) a').hom =
      (VMonoidalCategory.vLeftUnitor (V := V) (e.functor.toVFunctor.obj a')).inv ≫
        (e.functor.vUnitIso.inv ▷ ForgetEnrichment.of V (e.functor.toVFunctor.obj a')) := by
  let Fa := ForgetEnrichment.of V (e.functor.toVFunctor.obj a')
  let lFa := VMonoidalCategory.vLeftUnitor (V := V) (e.functor.toVFunctor.obj a')
  rw [← cancel_mono (e.functor.vUnitIso.hom ▷ Fa), Category.assoc, Category.assoc]
  have hw : (e.functor.vUnitIso.inv ▷ Fa) ≫ (e.functor.vUnitIso.hom ▷ Fa) = 𝟙 _ := by
    rw [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]
  have hl : lFa.inv ≫ (e.functor.vUnitIso.inv ▷ Fa) ≫ (e.functor.vUnitIso.hom ▷ Fa) = lFa.inv := by
    rw [hw]
    exact Category.comp_id lFa.inv
  -- Match the RHS with `hl` by unfolding `lFa` and `Fa`.
  change _ = lFa.inv ≫ (e.functor.vUnitIso.inv ▷ Fa) ≫ (e.functor.vUnitIso.hom ▷ Fa)
  rw [hl, ← cancel_mono lFa.hom, Category.assoc, Category.assoc, Iso.inv_hom_id]
  rw [e.functor.vLeftUnitality a', ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id]

private lemma centerLiftUnderlyingIso_bAdjL_unit_transport (v : V) (a' : C₁) :
    bAdjLUnit hbi₁ adj₁ a' v ≫
        e.functor.toVFunctor.map a' (VMonoidalCategory.vTensorObj V a'
          (ForgetEnrichment.to V (F₁.obj v))) ≫
        ePostComp (V := V) (e.functor.toVFunctor.obj a')
          (homToOf ((e.functor.vTensorIso a' (ForgetEnrichment.to V (F₁.obj v))).hom ≫
            (ForgetEnrichment.of V (e.functor.toVFunctor.obj a') ◁
              (centerLiftUnderlyingIso e adj₁ adj₂).hom.app v))) =
      bAdjLUnit hbi₂ adj₂ (e.functor.toVFunctor.obj a') v := by
  let Fa' := e.functor.toVFunctor.obj a'
  let f1v' := ForgetEnrichment.to V (F₁.obj v)
  let f2v' := ForgetEnrichment.to V (F₂.obj v)
  let φv' : ForgetEnrichment.of V (e.functor.toVFunctor.obj f1v') ⟶
      ForgetEnrichment.of V f2v' := (centerLiftUnderlyingIso e adj₁ adj₂).hom.app v
  let fru : ForgetEnrichment.of V Fa' ⟶
      ForgetEnrichment.of V (e.functor.toVFunctor.obj
        (VMonoidalCategory.vTensorObj V a' (VMonoidalCategory.vUnit V))) :=
    e.functor.toVFunctor.forget.map (VMonoidalCategory.vRightUnitor (V := V) a').inv
  let wL : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V Fa'
        (e.functor.toVFunctor.obj f1v')) ⟶
      ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V Fa' f2v') :=
    ForgetEnrichment.of V Fa' ◁ φv'
  rw [bAdjLUnit, closed_adjL_unit_tensor_eq, bAdjLUnit, closed_adjL_unit_tensor_eq]
  rw [← ePostComp_homToOf_comp]
  simp only [Category.assoc]
  have hpre : ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) a').inv)
        (VMonoidalCategory.vTensorObj V a' f1v') ≫
      e.functor.toVFunctor.map a' (VMonoidalCategory.vTensorObj V a' f1v') =
    e.functor.toVFunctor.map (VMonoidalCategory.vTensorObj V a' (VMonoidalCategory.vUnit V))
        (VMonoidalCategory.vTensorObj V a' f1v') ≫
      ePreComp (V := V) (homToOf fru)
        (e.functor.toVFunctor.obj (VMonoidalCategory.vTensorObj V a' f1v')) :=
    enrichedFunctor_ePreComp_map e.functor.toVFunctor
      (VMonoidalCategory.vRightUnitor (V := V) a').inv
  rw [reassoc_of% hpre, ePreComp_ePostComp_assoc, ePreComp_ePostComp]
  have hnatL : VMonoidalCategory.vTensorHom a' a' (VMonoidalCategory.vUnit V) f1v' ≫
        e.functor.toVFunctor.map (VMonoidalCategory.vTensorObj V a' (VMonoidalCategory.vUnit V))
          (VMonoidalCategory.vTensorObj V a' f1v') ≫
        ePostComp (V := V) (e.functor.toVFunctor.obj
          (VMonoidalCategory.vTensorObj V a' (VMonoidalCategory.vUnit V)))
          (homToOf (e.functor.vTensorIso a' f1v').hom) =
      (e.functor.toVFunctor.map a' a' ⊗ₘ
          e.functor.toVFunctor.map (VMonoidalCategory.vUnit V) f1v') ≫
        VMonoidalCategory.vTensorHom Fa' Fa'
          (e.functor.toVFunctor.obj (VMonoidalCategory.vUnit V))
          (e.functor.toVFunctor.obj f1v') ≫
        ePreComp (V := V) (homToOf (e.functor.vTensorIso a' (VMonoidalCategory.vUnit V)).hom)
          (VMonoidalCategory.vTensorObj V Fa' (e.functor.toVFunctor.obj f1v')) :=
    e.functor.vTensorIso_natural a' (VMonoidalCategory.vUnit V) a' f1v'
  rw [reassoc_of% hnatL]
  have hRU : ∀ c : C₂,
      ePreComp (V := V) (homToOf
          (e.functor.vTensorIso a' (VMonoidalCategory.vUnit V)).hom) c ≫
        ePreComp (V := V) (homToOf fru) c =
      ePreComp (V := V) (homToOf
          (ForgetEnrichment.of V Fa' ◁ e.functor.vUnitIso.inv)) c ≫
        ePreComp (V := V) (homToOf
          (VMonoidalCategory.vRightUnitor (V := V) Fa').inv) c := fun c => by
    rw [ePreComp_homToOf_comp, ePreComp_homToOf_comp]
    congr 1
    exact congrArg homToOf (vMonoidalFunctor_rightUnitor_inv e a')
  rw [ePreComp_ePostComp_assoc, hRU, ← ePreComp_ePostComp_assoc]
  have hwPre : homToOf (ForgetEnrichment.of V Fa' ◁ e.functor.vUnitIso.inv) =
      (λ_ (𝟙_ V)).inv ≫ (eId V Fa' ⊗ₘ homToOf e.functor.vUnitIso.inv) ≫
        VMonoidalCategory.vTensorHom Fa' Fa' (VMonoidalCategory.vUnit V)
          (e.functor.toVFunctor.obj (VMonoidalCategory.vUnit V)) := by
    rw [← id_tensorHom, homToOf_tensorHom_eq]
    exact congrArg (fun x => (λ_ (𝟙_ V)).inv ≫ (x ⊗ₘ _) ≫ _)
      (ForgetEnrichment.homTo_id V (ForgetEnrichment.of V Fa'))
  have hwPost : homToOf wL =
      (λ_ (𝟙_ V)).inv ≫ (eId V Fa' ⊗ₘ homToOf φv') ≫
        VMonoidalCategory.vTensorHom Fa' Fa' (e.functor.toVFunctor.obj f1v') f2v' := by
    -- Unfold `wL` as left whiskering by `Fa'` to apply `homToOf_tensorHom_eq`.
    change homToOf (ForgetEnrichment.of V Fa' ◁ φv') = _
    rw [← id_tensorHom, homToOf_tensorHom_eq]
    exact congrArg (fun x => (λ_ (𝟙_ V)).inv ≫ (x ⊗ₘ _) ≫ _)
      (ForgetEnrichment.homTo_id V (ForgetEnrichment.of V Fa'))
  rw [hwPre, hwPost, tensorHom_comp_tensorHom_assoc,
    vTensorHom_ePreComp_tensorHom_assoc]
  dsimp only [ForgetEnrichment.to_of]
  rw [vTensorHom_ePostComp_tensorHom_assoc]
  have hL1 : eId V a' ≫ e.functor.toVFunctor.map a' a' ≫
        ePreComp (V := V) (eId V Fa') Fa' ≫ ePostComp (V := V) Fa' (eId V Fa') =
      eId V Fa' := by
    rw [ePreComp_eId, ePostComp_eId, Category.comp_id, Category.comp_id,
      e.functor.toVFunctor.map_id]
  have hR1 : adj1Unit adj₁ v ≫
        e.functor.toVFunctor.map (VMonoidalCategory.vUnit V) f1v' ≫
        ePreComp (V := V) (homToOf e.functor.vUnitIso.inv) (e.functor.toVFunctor.obj f1v') ≫
        ePostComp (V := V) (VMonoidalCategory.vUnit V) (homToOf φv') =
      adj1Unit adj₂ v :=
    centerLiftUnderlyingIso_unit e adj₁ adj₂ v
  simp only [Category.assoc] at hL1 hR1 ⊢
  rw [hL1, hR1]

lemma centerLiftUnderlyingIso_bAdjR_unit_transport (v : V) (a' : C₁) :
    bAdjRUnit adj₁ a' v ≫
        e.functor.toVFunctor.map a' (VMonoidalCategory.vTensorObj V
          (ForgetEnrichment.to V (F₁.obj v)) a') ≫
        ePostComp (V := V) (e.functor.toVFunctor.obj a')
          (homToOf ((e.functor.vTensorIso (ForgetEnrichment.to V (F₁.obj v)) a').hom ≫
            ((centerLiftUnderlyingIso e adj₁ adj₂).hom.app v ▷
              ForgetEnrichment.of V (e.functor.toVFunctor.obj a')))) =
      bAdjRUnit adj₂ (e.functor.toVFunctor.obj a') v := by
  let Fa' := e.functor.toVFunctor.obj a'
  let f1v' := ForgetEnrichment.to V (F₁.obj v)
  let f2v' := ForgetEnrichment.to V (F₂.obj v)
  let φv' : ForgetEnrichment.of V (e.functor.toVFunctor.obj f1v') ⟶
      ForgetEnrichment.of V f2v' := (centerLiftUnderlyingIso e adj₁ adj₂).hom.app v
  let wR : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V
        (e.functor.toVFunctor.obj f1v') Fa') ⟶
      ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V f2v' Fa') :=
    φv' ▷ ForgetEnrichment.of V Fa'
  let flu : ForgetEnrichment.of V Fa' ⟶
      ForgetEnrichment.of V (e.functor.toVFunctor.obj
        (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V) a')) :=
    e.functor.toVFunctor.forget.map (VMonoidalCategory.vLeftUnitor (V := V) a').inv
  -- Rewrite the right whiskering as `wR` with explicit `ForgetEnrichment.of` endpoints.
  change bAdjRUnit adj₁ a' v ≫
      e.functor.toVFunctor.map a' (VMonoidalCategory.vTensorObj V f1v' a') ≫
      ePostComp (V := V) Fa' (homToOf ((e.functor.vTensorIso f1v' a').hom ≫ wR)) =
    bAdjRUnit adj₂ Fa' v
  rw [bAdjRUnit, rUnit_tensor_eq, bAdjRUnit, rUnit_tensor_eq]
  rw [← ePostComp_homToOf_comp]
  simp only [Category.assoc]
  have hpre : ePreComp (V := V) (homToOf (VMonoidalCategory.vLeftUnitor (V := V) a').inv)
        (VMonoidalCategory.vTensorObj V f1v' a') ≫
      e.functor.toVFunctor.map a' (VMonoidalCategory.vTensorObj V f1v' a') =
    e.functor.toVFunctor.map (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V) a')
        (VMonoidalCategory.vTensorObj V f1v' a') ≫
      ePreComp (V := V) (homToOf flu)
        (e.functor.toVFunctor.obj (VMonoidalCategory.vTensorObj V f1v' a')) :=
    enrichedFunctor_ePreComp_map e.functor.toVFunctor
      (VMonoidalCategory.vLeftUnitor (V := V) a').inv
  rw [reassoc_of% hpre, ePreComp_ePostComp_assoc, ePreComp_ePostComp]
  have hnatR : VMonoidalCategory.vTensorHom (VMonoidalCategory.vUnit V) f1v' a' a' ≫
        e.functor.toVFunctor.map (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V) a')
          (VMonoidalCategory.vTensorObj V f1v' a') ≫
        ePostComp (V := V) (e.functor.toVFunctor.obj
          (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V) a'))
          (homToOf (e.functor.vTensorIso f1v' a').hom) =
      (e.functor.toVFunctor.map (VMonoidalCategory.vUnit V) f1v' ⊗ₘ
          e.functor.toVFunctor.map a' a') ≫
        VMonoidalCategory.vTensorHom (e.functor.toVFunctor.obj (VMonoidalCategory.vUnit V))
          (e.functor.toVFunctor.obj f1v') Fa' Fa' ≫
        ePreComp (V := V) (homToOf (e.functor.vTensorIso (VMonoidalCategory.vUnit V) a').hom)
          (VMonoidalCategory.vTensorObj V (e.functor.toVFunctor.obj f1v') Fa') :=
    e.functor.vTensorIso_natural (VMonoidalCategory.vUnit V) a' f1v' a'
  rw [reassoc_of% hnatR]
  have hLU : ∀ c : C₂,
      ePreComp (V := V) (homToOf
          (e.functor.vTensorIso (VMonoidalCategory.vUnit V) a').hom) c ≫
        ePreComp (V := V) (homToOf flu) c =
      ePreComp (V := V) (homToOf
          (e.functor.vUnitIso.inv ▷ ForgetEnrichment.of V Fa')) c ≫
        ePreComp (V := V) (homToOf
          (VMonoidalCategory.vLeftUnitor (V := V) Fa').inv) c := fun c => by
    rw [ePreComp_homToOf_comp, ePreComp_homToOf_comp]
    congr 1
    exact congrArg homToOf (vMonoidalFunctor_leftUnitor_inv e a')
  rw [ePreComp_ePostComp_assoc, hLU, ← ePreComp_ePostComp_assoc]
  have hwPre : homToOf (e.functor.vUnitIso.inv ▷ ForgetEnrichment.of V Fa') =
      (λ_ (𝟙_ V)).inv ≫ (homToOf e.functor.vUnitIso.inv ⊗ₘ eId V Fa') ≫
        VMonoidalCategory.vTensorHom (VMonoidalCategory.vUnit V)
          (e.functor.toVFunctor.obj (VMonoidalCategory.vUnit V)) Fa' Fa' := by
    rw [← tensorHom_id, homToOf_tensorHom_eq]
    exact congrArg (fun x => (λ_ (𝟙_ V)).inv ≫ (_ ⊗ₘ x) ≫ _)
      (ForgetEnrichment.homTo_id V (ForgetEnrichment.of V Fa'))
  have hwPost : homToOf wR =
      (λ_ (𝟙_ V)).inv ≫ (homToOf φv' ⊗ₘ eId V Fa') ≫
        VMonoidalCategory.vTensorHom (e.functor.toVFunctor.obj f1v') f2v' Fa' Fa' := by
    -- Unfold `wR` as right whiskering by `Fa'` to apply `homToOf_tensorHom_eq`.
    change homToOf (φv' ▷ ForgetEnrichment.of V Fa') = _
    rw [← tensorHom_id, homToOf_tensorHom_eq]
    exact congrArg (fun x => (λ_ (𝟙_ V)).inv ≫ (_ ⊗ₘ x) ≫ _)
      (ForgetEnrichment.homTo_id V (ForgetEnrichment.of V Fa'))
  rw [hwPre, hwPost, tensorHom_comp_tensorHom_assoc,
    vTensorHom_ePreComp_tensorHom_assoc]
  dsimp only [ForgetEnrichment.to_of]
  rw [vTensorHom_ePostComp_tensorHom_assoc]
  have hR1 : eId V a' ≫ e.functor.toVFunctor.map a' a' ≫
        ePreComp (V := V) (eId V Fa') Fa' ≫ ePostComp (V := V) Fa' (eId V Fa') =
      eId V Fa' := by
    rw [ePreComp_eId, ePostComp_eId, Category.comp_id, Category.comp_id,
      e.functor.toVFunctor.map_id]
  have hL1 : adj1Unit adj₁ v ≫
        e.functor.toVFunctor.map (VMonoidalCategory.vUnit V) f1v' ≫
        ePreComp (V := V) (homToOf e.functor.vUnitIso.inv) (e.functor.toVFunctor.obj f1v') ≫
        ePostComp (V := V) (VMonoidalCategory.vUnit V) (homToOf φv') =
      adj1Unit adj₂ v :=
    centerLiftUnderlyingIso_unit e adj₁ adj₂ v
  simp only [Category.assoc] at hL1 hR1 ⊢
  rw [hL1, hR1]

private lemma centerLiftUnderlyingIso_comm_halfBraiding (v : V) (b : ForgetEnrichment V C₂) :
    (b ◁ (centerLiftUnderlyingIso e adj₁ adj₂).hom.app v) ≫
        (centerHalfBraiding hbi₂ adj₂ v b).hom =
      (DrinfeldCenter.mapHalfBraiding (eForgetEquiv e)
          ((centerLiftFunctor hbi₁ adj₁).obj v) b).hom ≫
        ((centerLiftUnderlyingIso e adj₁ adj₂).hom.app v ▷ b) := by
  let E := eForgetEquiv e
  let φv : E.functor.obj (F₁.obj v) ⟶ F₂.obj v := (centerLiftUnderlyingIso e adj₁ adj₂).hom.app v
  suffices hObj : ∀ a : ForgetEnrichment V C₁,
      (E.functor.obj a ◁ φv) ≫ (centerHalfBraiding hbi₂ adj₂ v (E.functor.obj a)).hom =
        (DrinfeldCenter.mapHalfBraiding E ((centerLiftFunctor hbi₁ adj₁).obj v)
          (E.functor.obj a)).hom ≫ (φv ▷ E.functor.obj a) by
    let a := E.inverse.obj b
    let ch : E.functor.obj a ⟶ b := E.counitIso.hom.app b
    let ci : b ⟶ E.functor.obj a := E.counitIso.inv.app b
    have hih : ci ≫ ch = 𝟙 b := E.counitIso.inv_hom_id_app b
    have h1 := hObj a
    have hnatL : (ci ▷ E.functor.obj (F₁.obj v)) ≫ (E.functor.obj a ◁ φv) =
        (b ◁ φv) ≫ (ci ▷ F₂.obj v) := (whisker_exchange ci φv).symm
    have hnatR : (φv ▷ E.functor.obj a) ≫ (F₂.obj v ◁ ch) =
        (E.functor.obj (F₁.obj v) ◁ ch) ≫ (φv ▷ b) := (whisker_exchange φv ch).symm
    have hchb2 : (ci ▷ F₂.obj v) ≫ (centerHalfBraiding hbi₂ adj₂ v (E.functor.obj a)).hom ≫
          (F₂.obj v ◁ ch) = (centerHalfBraiding hbi₂ adj₂ v b).hom := by
      rw [← Category.assoc, centerHalfBraiding_naturality hbi₂ adj₂ v ci, Category.assoc,
        ← whiskerLeft_comp, hih, whiskerLeft_id, Category.comp_id]
    let X₁ := (centerLiftFunctor hbi₁ adj₁).obj v
    let mHa : E.functor.obj a ⊗ E.functor.obj (F₁.obj v) ⟶
        E.functor.obj (F₁.obj v) ⊗ E.functor.obj a :=
      (DrinfeldCenter.mapHalfBraiding E X₁ (E.functor.obj a)).hom
    let mHb : b ⊗ E.functor.obj (F₁.obj v) ⟶ E.functor.obj (F₁.obj v) ⊗ b :=
      (DrinfeldCenter.mapHalfBraiding E X₁ b).hom
    have hchb1 : (ci ▷ E.functor.obj (F₁.obj v)) ≫ mHa ≫ (E.functor.obj (F₁.obj v) ◁ ch) =
        mHb := by
      have h0 : (ci ▷ E.functor.obj X₁.obj) ≫
            (DrinfeldCenter.mapHalfBraiding E X₁ (E.functor.obj a)).hom ≫
            (E.functor.obj X₁.obj ◁ ch) =
          (DrinfeldCenter.mapHalfBraiding E X₁ b).hom := by
        rw [← Category.assoc, DrinfeldCenter.mapHalfBraiding_naturality E X₁ ci,
          Category.assoc, ← whiskerLeft_comp, hih, whiskerLeft_id, Category.comp_id]
      exact h0
    have h1' : (E.functor.obj a ◁ φv) ≫ (centerHalfBraiding hbi₂ adj₂ v (E.functor.obj a)).hom =
        mHa ≫ (φv ▷ E.functor.obj a) := h1
    -- Express the goal using the local `φv` and `mHb` abbreviations.
    change (b ◁ φv) ≫ (centerHalfBraiding hbi₂ adj₂ v b).hom = mHb ≫ (φv ▷ b)
    calc
      (b ◁ φv) ≫ (centerHalfBraiding hbi₂ adj₂ v b).hom
          = (b ◁ φv) ≫ (ci ▷ F₂.obj v) ≫
              (centerHalfBraiding hbi₂ adj₂ v (E.functor.obj a)).hom ≫ (F₂.obj v ◁ ch) := by
            rw [hchb2]
      _ = (ci ▷ E.functor.obj (F₁.obj v)) ≫ ((E.functor.obj a ◁ φv) ≫
            (centerHalfBraiding hbi₂ adj₂ v (E.functor.obj a)).hom) ≫ (F₂.obj v ◁ ch) := by
            rw [← Category.assoc, ← hnatL, Category.assoc, Category.assoc]
      _ = (ci ▷ E.functor.obj (F₁.obj v)) ≫ mHa ≫ (φv ▷ E.functor.obj a) ≫ (F₂.obj v ◁ ch) := by
            rw [h1', Category.assoc]
      _ = ((ci ▷ E.functor.obj (F₁.obj v)) ≫ mHa ≫ (E.functor.obj (F₁.obj v) ◁ ch)) ≫
            (φv ▷ b) := by
            rw [hnatR, Category.assoc, Category.assoc]
      _ = mHb ≫ (φv ▷ b) := by
            rw [hchb1]
  intro a
  let a' := ForgetEnrichment.to V a
  let Fa' := e.functor.toVFunctor.obj a'
  let f1v' := ForgetEnrichment.to V (F₁.obj v)
  let νL : E.functor.obj (a ⊗ F₁.obj v) ≅ E.functor.obj a ⊗ E.functor.obj (F₁.obj v) :=
    e.functor.vTensorIso a' f1v'
  let νR : E.functor.obj (F₁.obj v ⊗ a) ≅ E.functor.obj (F₁.obj v) ⊗ E.functor.obj a :=
    e.functor.vTensorIso f1v' a'
  have hmap := mapHalfBraiding_at_functor_obj e ((centerLiftFunctor hbi₁ adj₁).obj v) a
  have hmap' : (DrinfeldCenter.mapHalfBraiding E ((centerLiftFunctor hbi₁ adj₁).obj v)
        (E.functor.obj a)).hom =
      νL.inv ≫ E.functor.map (centerHalfBraiding hbi₁ adj₁ v a).hom ≫ νR.hom := hmap
  rw [hmap']
  -- Reassociate using the local `νL`, `νR`, `φv` abbreviations.
  change (E.functor.obj a ◁ φv) ≫ (centerHalfBraiding hbi₂ adj₂ v (E.functor.obj a)).hom =
    (νL.inv ≫ E.functor.map (centerHalfBraiding hbi₁ adj₁ v a).hom ≫ νR.hom) ≫
      (φv ▷ E.functor.obj a)
  rw [Category.assoc, Category.assoc]
  rw [← cancel_epi νL.hom, Iso.hom_inv_id_assoc]
  let adjL₁' : (F₁ ⋙ tensorLeft a) ⋙ E.functor ⊣ repFunctor V C₂ Fa' :=
    ((biclosedAdjL hbi₁ adj₁ a').comp E.toAdjunction).ofNatIsoRight (eRepIsoGeneral e a')
  apply (adjL₁'.homEquiv v (F₂.obj v ⊗ E.functor.obj a)).injective
  have hAdjL₁'_map : ∀ (x : ForgetEnrichment V C₁) (g : a ⊗ F₁.obj v ⟶ x),
      adjL₁'.homEquiv v (E.functor.obj x) (E.functor.map g) =
        (biclosedAdjL hbi₁ adj₁ a').homEquiv v x g ≫
          e.functor.toVFunctor.map a' (ForgetEnrichment.to V x) := by
    intro x g
    have hstep : adjL₁'.homEquiv v (E.functor.obj x) (E.functor.map g) =
        ((biclosedAdjL hbi₁ adj₁ a').homEquiv v (E.inverse.obj (E.functor.obj x))
          (E.unitIso.hom.app (a ⊗ F₁.obj v) ≫ E.inverse.map (E.functor.map g))) ≫
          (eRepIsoGeneral e a').hom.app (E.functor.obj x) := by
      rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv]
      rfl
    rw [hstep]
    have hnat : E.unitIso.hom.app (a ⊗ F₁.obj v) ≫ E.inverse.map (E.functor.map g) =
        g ≫ E.unitIso.hom.app x := (E.unitIso.hom.naturality g).symm
    rw [hnat, (biclosedAdjL hbi₁ adj₁ a').homEquiv_naturality_right]
    rw [Category.assoc, eRepIsoGeneral_hom_postComp]
    rfl
  have hAdjL₁'_unit :
      adjL₁'.homEquiv v (E.functor.obj (a ⊗ F₁.obj v)) (𝟙 (E.functor.obj (a ⊗ F₁.obj v))) =
        bAdjLUnit hbi₁ adj₁ a' v ≫
          e.functor.toVFunctor.map a' (VMonoidalCategory.vTensorObj V a' f1v') := by
    have h := hAdjL₁'_map (a ⊗ F₁.obj v) (𝟙 (a ⊗ F₁.obj v))
    have hmid : E.functor.map (𝟙 (a ⊗ F₁.obj v)) = 𝟙 (E.functor.obj (a ⊗ F₁.obj v)) :=
      E.functor.map_id _
    rw [hmid] at h
    rw [h]
    congr 1
    have hu : (biclosedAdjL hbi₁ adj₁ a').homEquiv v (a ⊗ F₁.obj v) (𝟙 (a ⊗ F₁.obj v)) =
        (biclosedAdjL hbi₁ adj₁ a').unit.app v := by
      rw [(biclosedAdjL hbi₁ adj₁ a').homEquiv_unit]
      exact (congrArg ((biclosedAdjL hbi₁ adj₁ a').unit.app v ≫ ·)
        ((repFunctor V C₁ a').map_id (a ⊗ F₁.obj v))).trans (Category.comp_id _)
    exact hu.trans (biclosed_adjL_unit_app hbi₁ adj₁ a' v)
  have hLHS_pre :
      adjL₁'.homEquiv v (E.functor.obj a ⊗ F₂.obj v) (νL.hom ≫ (E.functor.obj a ◁ φv)) =
        bAdjLUnit hbi₂ adj₂ Fa' v := by
    rw [← Category.id_comp (νL.hom ≫ _), adjL₁'.homEquiv_naturality_right, hAdjL₁'_unit]
    -- Unfold `(repFunctor V C₂ Fa').map` as `ePostComp` to match the transport lemma.
    change (bAdjLUnit hbi₁ adj₁ a' v ≫
        e.functor.toVFunctor.map a' (VMonoidalCategory.vTensorObj V a' f1v')) ≫
        ePostComp (V := V) Fa'
          (homToOf ((e.functor.vTensorIso a' f1v').hom ≫
            (ForgetEnrichment.of V Fa' ◁ φv))) =
      bAdjLUnit hbi₂ adj₂ Fa' v
    rw [Category.assoc]
    exact centerLiftUnderlyingIso_bAdjL_unit_transport e hbi₁ hbi₂ adj₁ adj₂ v a'
  have hLHS : adjL₁'.homEquiv v (F₂.obj v ⊗ E.functor.obj a)
        (νL.hom ≫ (E.functor.obj a ◁ φv) ≫ (centerHalfBraiding hbi₂ adj₂ v (E.functor.obj a)).hom) =
      bAdjRUnit adj₂ Fa' v := by
    rw [← Category.assoc, adjL₁'.homEquiv_naturality_right, hLHS_pre]
    exact centerHalfBraiding_hom_mate hbi₂ adj₂ v (E.functor.obj a)
  have hRHS : adjL₁'.homEquiv v (F₂.obj v ⊗ E.functor.obj a)
        (E.functor.map (centerHalfBraiding hbi₁ adj₁ v a).hom ≫ νR.hom ≫ (φv ▷ E.functor.obj a)) =
      bAdjRUnit adj₂ Fa' v := by
    rw [adjL₁'.homEquiv_naturality_right, hAdjL₁'_map]
    have hm1 : (biclosedAdjL hbi₁ adj₁ a').homEquiv v (F₁.obj v ⊗ a)
          (centerHalfBraiding hbi₁ adj₁ v a).hom =
        bAdjRUnit adj₁ a' v := by
      rw [(biclosedAdjL hbi₁ adj₁ a').homEquiv_unit, biclosed_adjL_unit_app]
      exact centerHalfBraiding_hom_mate hbi₁ adj₁ v a
    rw [hm1]
    -- Unfold `(repFunctor V C₂ Fa').map` as `ePostComp` to match the transport lemma.
    change (bAdjRUnit adj₁ a' v ≫
        e.functor.toVFunctor.map a' (VMonoidalCategory.vTensorObj V f1v' a')) ≫
        ePostComp (V := V) Fa'
          (homToOf ((e.functor.vTensorIso f1v' a').hom ≫
            (φv ▷ ForgetEnrichment.of V Fa'))) =
      bAdjRUnit adj₂ Fa' v
    rw [Category.assoc]
    exact centerLiftUnderlyingIso_bAdjR_unit_transport e adj₁ adj₂ v a'
  rw [hLHS, hRHS]

/-- Forward functoriality: a `V`-monoidal equivalence `e : C₁ ≃_V C₂` induces a natural
isomorphism `centerLiftFunctor hbi₁ adj₁ ⋙ DrinfeldCenter.map (eForgetEquiv e) ≅
centerLiftFunctor hbi₂ adj₂`. -/
noncomputable def centerLiftEquivIso :
    centerLiftFunctor hbi₁ adj₁ ⋙ DrinfeldCenter.map (eForgetEquiv e) ≅
      centerLiftFunctor hbi₂ adj₂ :=
  NatIso.ofComponents
    (fun v =>
      let h : (DrinfeldCenter.map (eForgetEquiv e)).obj ((centerLiftFunctor hbi₁ adj₁).obj v) ⟶
          (centerLiftFunctor hbi₂ adj₂).obj v :=
        DrinfeldCenter.mkHom ((centerLiftUnderlyingIso e adj₁ adj₂).hom.app v)
          (fun b => centerLiftUnderlyingIso_comm_halfBraiding e hbi₁ hbi₂ adj₁ adj₂ v b)
      letI : IsIso h.toCenterHom.f :=
        inferInstanceAs (IsIso ((centerLiftUnderlyingIso e adj₁ adj₂).hom.app v))
      DrinfeldCenter.isoMk h)
    (fun {u v} f => by
      apply DrinfeldCenter.Hom.ext_homF
      exact (centerLiftUnderlyingIso e adj₁ adj₂).hom.naturality f)

/-- `centerLiftEquivIso` is an oplax monoidal natural isomorphism. -/
lemma centerLift_equiv_iso_isOplax :
    NatTrans.IsOplaxMonoidal (centerLiftEquivIso e hbi₁ hbi₂ adj₁ adj₂).hom where
  counit := by
    apply DrinfeldCenter.Hom.ext_homF
    let E := eForgetEquiv e
    let φ1 : E.functor.obj (F₁.obj (𝟙_ V)) ⟶ F₂.obj (𝟙_ V) :=
      (centerLiftUnderlyingIso e adj₁ adj₂).hom.app (𝟙_ V)
    let ηM : ForgetEnrichment.of V (e.functor.toVFunctor.obj (VMonoidalCategory.vUnit V)) ⟶
        ForgetEnrichment.of V (VMonoidalCategory.vUnit V) :=
      (η (DrinfeldCenter.map E)).homF
    have hηMap : ηM = e.functor.vUnitIso.hom := by
      have h : e.functor.vUnitIso.inv ≫ ηM =
          𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vUnit V)) := by
        have h0 := congrArg DrinfeldCenter.Hom.homF (ε_η (DrinfeldCenter.map E))
        simp only [DrinfeldCenter.Hom.homF_comp, DrinfeldCenter.Hom.homF_id,
          DrinfeldCenter.map_ε_homF] at h0
        have hε : ε E.functor = e.functor.vUnitIso.inv := e.functor.forget_ε
        rw [hε] at h0
        exact h0
      rw [← cancel_epi e.functor.vUnitIso.inv, h, Iso.inv_hom_id]
    let ηF : E.functor.obj (𝟙_ (ForgetEnrichment V C₁)) ⟶ 𝟙_ (ForgetEnrichment V C₂) :=
      e.functor.vUnitIso.hom
    -- Express oplax unit coherence using local `φ1` and `ηM` abbreviations.
    change φ1 ≫ (centerLiftEtaIso adj₂).hom = E.functor.map (centerLiftEtaIso adj₁).hom ≫ ηM
    rw [hηMap]
    -- Rewrite `e.functor.vUnitIso.hom` as `ηF` typed on `𝟙_ (ForgetEnrichment V C₂)`.
    change φ1 ≫ (centerLiftEtaIso adj₂).hom = E.functor.map (centerLiftEtaIso adj₁).hom ≫ ηF
    apply ((transportedAdj1 e adj₁).homEquiv (𝟙_ V) (𝟙_ (ForgetEnrichment V C₂))).injective
    rw [centerLiftUnderlyingIso_hom_mate, (transportedAdj1 e adj₁).homEquiv_naturality_right,
      transportedAdj1_homEquiv_map]
    -- Unfold `adj₂.homEquiv` and `repFunctor.map` as `adj1Mate` and `ePostComp`.
    change adj1Mate adj₂ (centerLiftEtaIso adj₂).hom =
      (adj1Mate adj₁ (centerLiftEtaIso adj₁).hom ≫
        e.functor.toVFunctor.map (VMonoidalCategory.vUnit V) (VMonoidalCategory.vUnit V) ≫
        ePreComp (V := V) (homToOf e.functor.vUnitIso.inv) _) ≫
        ePostComp (V := V) (VMonoidalCategory.vUnit V) (homToOf e.functor.vUnitIso.hom)
    rw [centerLift_etaIso_hom_mate, centerLift_etaIso_hom_mate]
    simp only [Category.assoc]
    rw [← Category.assoc (eId V _), e.functor.toVFunctor.map_id, eId_comp_ePreComp_assoc,
      homToOf_comp_ePostComp, Iso.inv_hom_id]
    exact (ForgetEnrichment.homTo_id V (ForgetEnrichment.of V (VMonoidalCategory.vUnit V))).symm
  comul u v := by
    apply DrinfeldCenter.Hom.ext_homF
    let E := eForgetEquiv e
    let φ : ∀ w : V, E.functor.obj (F₁.obj w) ⟶ F₂.obj w :=
      fun w => (centerLiftUnderlyingIso e adj₁ adj₂).hom.app w
    let f1u := ForgetEnrichment.to V (F₁.obj u)
    let f1v := ForgetEnrichment.to V (F₁.obj v)
    let δM : ForgetEnrichment.of V
          (e.functor.toVFunctor.obj (VMonoidalCategory.vTensorObj V f1u f1v)) ⟶
        ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V
          (e.functor.toVFunctor.obj f1u) (e.functor.toVFunctor.obj f1v)) :=
      (δ (DrinfeldCenter.map E) ((centerLiftFunctor hbi₁ adj₁).obj u)
        ((centerLiftFunctor hbi₁ adj₁).obj v)).homF
    have hδMap : δM = (e.functor.vTensorIso f1u f1v).hom := by
      have h : (e.functor.vTensorIso f1u f1v).inv ≫ δM =
          𝟙 (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V
            (e.functor.toVFunctor.obj f1u) (e.functor.toVFunctor.obj f1v))) := by
        have h0 := congrArg DrinfeldCenter.Hom.homF
          (μ_δ (DrinfeldCenter.map E) ((centerLiftFunctor hbi₁ adj₁).obj u)
            ((centerLiftFunctor hbi₁ adj₁).obj v))
        simp only [DrinfeldCenter.Hom.homF_comp, DrinfeldCenter.Hom.homF_id,
          DrinfeldCenter.map_μ_homF] at h0
        have hμ : μ E.functor ((centerLiftFunctor hbi₁ adj₁).obj u).obj
              ((centerLiftFunctor hbi₁ adj₁).obj v).obj = (e.functor.vTensorIso f1u f1v).inv :=
          e.functor.forget_μ (F₁.obj u) (F₁.obj v)
        rw [hμ] at h0
        exact h0
      rw [← cancel_epi (e.functor.vTensorIso f1u f1v).inv, h, Iso.inv_hom_id]
    let δF : E.functor.obj (F₁.obj u ⊗ F₁.obj v) ⟶
        E.functor.obj (F₁.obj u) ⊗ E.functor.obj (F₁.obj v) :=
      (e.functor.vTensorIso f1u f1v).hom
    -- Express oplax tensor coherence using local `φ` and `δM` abbreviations.
    change φ (u ⊗ v) ≫ centerLiftDeltaHom adj₂ u v =
      (E.functor.map (centerLiftDeltaHom adj₁ u v) ≫ δM) ≫ (φ u ⊗ₘ φ v)
    rw [hδMap]
    -- Rewrite `(e.functor.vTensorIso f1u f1v).hom` as `δF` on `ForgetEnrichment` tensors.
    change φ (u ⊗ v) ≫ centerLiftDeltaHom adj₂ u v =
      (E.functor.map (centerLiftDeltaHom adj₁ u v) ≫ δF) ≫ (φ u ⊗ₘ φ v)
    rw [Category.assoc]
    apply ((transportedAdj1 e adj₁).homEquiv (u ⊗ v) (F₂.obj u ⊗ F₂.obj v)).injective
    rw [centerLiftUnderlyingIso_hom_mate, (transportedAdj1 e adj₁).homEquiv_naturality_right,
      transportedAdj1_homEquiv_map]
    let f1u' := ForgetEnrichment.to V (F₁.obj u)
    let f1v' := ForgetEnrichment.to V (F₁.obj v)
    let f2u' := ForgetEnrichment.to V (F₂.obj u)
    let f2v' := ForgetEnrichment.to V (F₂.obj v)
    let φu : ForgetEnrichment.of V (e.functor.toVFunctor.obj f1u') ⟶ ForgetEnrichment.of V f2u' :=
      φ u
    let φv : ForgetEnrichment.of V (e.functor.toVFunctor.obj f1v') ⟶ ForgetEnrichment.of V f2v' :=
      φ v
    let φuv : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V
          (e.functor.toVFunctor.obj f1u') (e.functor.toVFunctor.obj f1v')) ⟶
        ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V f2u' f2v') :=
      φu ⊗ₘ φv
    -- Unfold `adj₂.homEquiv` and `repFunctor.map` as `adj1Mate` and `ePostComp`.
    change adj1Mate adj₂ (centerLiftDeltaHom adj₂ u v) =
      (adj1Mate adj₁ (centerLiftDeltaHom adj₁ u v) ≫
        e.functor.toVFunctor.map (VMonoidalCategory.vUnit V)
          (VMonoidalCategory.vTensorObj V f1u' f1v') ≫
        ePreComp (V := V) (homToOf e.functor.vUnitIso.inv)
          (e.functor.toVFunctor.obj (VMonoidalCategory.vTensorObj V f1u' f1v'))) ≫
        ePostComp (V := V) (VMonoidalCategory.vUnit V)
          (homToOf ((e.functor.vTensorIso f1u' f1v').hom ≫ φuv))
    rw [centerLift_deltaHom_mate, centerLift_deltaHom_mate]
    symm
    let flu1 : ForgetEnrichment.of V (e.functor.toVFunctor.obj (VMonoidalCategory.vUnit V)) ⟶
        ForgetEnrichment.of V (e.functor.toVFunctor.obj
          (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V)
            (VMonoidalCategory.vUnit V))) :=
      e.functor.toVFunctor.forget.map
        (VMonoidalCategory.vLeftUnitor (V := V) (VMonoidalCategory.vUnit V)).inv
    rw [← ePostComp_homToOf_comp]
    simp only [Category.assoc]
    have hpre : ePreComp (V := V)
          (homToOf (VMonoidalCategory.vLeftUnitor (V := V) (VMonoidalCategory.vUnit V)).inv)
          (VMonoidalCategory.vTensorObj V f1u' f1v') ≫
        e.functor.toVFunctor.map (VMonoidalCategory.vUnit V)
          (VMonoidalCategory.vTensorObj V f1u' f1v') =
      e.functor.toVFunctor.map (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V)
          (VMonoidalCategory.vUnit V)) (VMonoidalCategory.vTensorObj V f1u' f1v') ≫
        ePreComp (V := V) (homToOf flu1)
          (e.functor.toVFunctor.obj (VMonoidalCategory.vTensorObj V f1u' f1v')) :=
      enrichedFunctor_ePreComp_map e.functor.toVFunctor
        (VMonoidalCategory.vLeftUnitor (V := V) (VMonoidalCategory.vUnit V)).inv
    rw [reassoc_of% hpre, ePreComp_ePostComp_assoc, ePreComp_ePostComp_assoc,
      ePreComp_ePostComp]
    have hnat : VMonoidalCategory.vTensorHom (VMonoidalCategory.vUnit V) f1u'
          (VMonoidalCategory.vUnit V) f1v' ≫
          e.functor.toVFunctor.map (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vUnit V)
            (VMonoidalCategory.vUnit V)) (VMonoidalCategory.vTensorObj V f1u' f1v') ≫
          ePostComp (V := V) (e.functor.toVFunctor.obj
            (VMonoidalCategory.vTensorObj V
              (VMonoidalCategory.vUnit V) (VMonoidalCategory.vUnit V)))
            (homToOf (e.functor.vTensorIso f1u' f1v').hom) =
        (e.functor.toVFunctor.map (VMonoidalCategory.vUnit V) f1u' ⊗ₘ
            e.functor.toVFunctor.map (VMonoidalCategory.vUnit V) f1v') ≫
          VMonoidalCategory.vTensorHom (e.functor.toVFunctor.obj (VMonoidalCategory.vUnit V))
            (e.functor.toVFunctor.obj f1u')
            (e.functor.toVFunctor.obj (VMonoidalCategory.vUnit V))
            (e.functor.toVFunctor.obj f1v') ≫
          ePreComp (V := V) (homToOf (e.functor.vTensorIso (VMonoidalCategory.vUnit V)
              (VMonoidalCategory.vUnit V)).hom)
            (VMonoidalCategory.vTensorObj V (e.functor.toVFunctor.obj f1u')
              (e.functor.toVFunctor.obj f1v')) :=
      e.functor.vTensorIso_natural (VMonoidalCategory.vUnit V)
        (VMonoidalCategory.vUnit V) f1u' f1v'
    rw [reassoc_of% hnat]
    have hUnit : ∀ c : C₂,
        ePreComp (V := V) (homToOf
            (e.functor.vTensorIso (VMonoidalCategory.vUnit V) (VMonoidalCategory.vUnit V)).hom) c ≫
          ePreComp (V := V) (homToOf flu1) c ≫
          ePreComp (V := V) (homToOf e.functor.vUnitIso.inv) c =
        ePreComp (V := V) (homToOf (e.functor.vUnitIso.inv ⊗ₘ e.functor.vUnitIso.inv)) c ≫
          ePreComp (V := V) (homToOf
            (VMonoidalCategory.vLeftUnitor (V := V) (VMonoidalCategory.vUnit V)).inv) c :=
      fun c => by
      rw [ePreComp_homToOf_comp, ePreComp_homToOf_comp, ePreComp_homToOf_comp]
      congr 1
      apply congrArg homToOf
      have hL := vMonoidalFunctor_leftUnitor_inv e (VMonoidalCategory.vUnit V)
      -- Unfold `ePreComp` composition on `vUnitIso.inv`, `flu1`, and `vTensorIso`.
      change (e.functor.vUnitIso.inv ≫ flu1) ≫
          (e.functor.vTensorIso (VMonoidalCategory.vUnit V) (VMonoidalCategory.vUnit V)).hom = _
      rw [Category.assoc, hL]
      -- Unfold `vLeftUnitor` as monoidal `λ_` on `ForgetEnrichment V C₂`.
      change e.functor.vUnitIso.inv ≫ (λ_ _).inv ≫ (e.functor.vUnitIso.inv ▷ _) =
        (λ_ _).inv ≫ (e.functor.vUnitIso.inv ⊗ₘ e.functor.vUnitIso.inv)
      rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def']
    rw [ePreComp_ePostComp_assoc, ePreComp_ePostComp_assoc, hUnit, ← ePreComp_ePostComp_assoc]
    have hφuv : homToOf φuv =
        (λ_ (𝟙_ V)).inv ≫ (homToOf φu ⊗ₘ homToOf φv) ≫
          VMonoidalCategory.vTensorHom (e.functor.toVFunctor.obj f1u') f2u'
            (e.functor.toVFunctor.obj f1v') f2v' :=
      homToOf_tensorHom_eq φu φv
    rw [homToOf_tensorHom_eq e.functor.vUnitIso.inv e.functor.vUnitIso.inv,
      hφuv, tensorHom_comp_tensorHom_assoc,
      vTensorHom_ePreComp_tensorHom_assoc]
    dsimp only [ForgetEnrichment.to_of]
    rw [vTensorHom_ePostComp_tensorHom_assoc]
    have hu := centerLiftUnderlyingIso_unit e adj₁ adj₂ u
    have hv := centerLiftUnderlyingIso_unit e adj₁ adj₂ v
    simp only [Category.assoc] at hu hv ⊢
    rw [hu, hv]

end CenterLiftEquiv

/-- Independence of `centerLiftFunctor` from the choice of left adjoint `F ⊣ repFunctor V C 1_C`. -/
noncomputable def centerLiftAdjUniq (hbi : IsCentralClosedVMonoidal V C₁)
    {F₁ : V ⥤ ForgetEnrichment V C₁}
    (adj₁ : F₁ ⊣ repFunctor V C₁ (VMonoidalCategory.vUnit V))
    {F₂ : V ⥤ ForgetEnrichment V C₁}
    (adj₂ : F₂ ⊣ repFunctor V C₁ (VMonoidalCategory.vUnit V)) :
    centerLiftFunctor hbi adj₁ ≅ centerLiftFunctor hbi adj₂ :=
  NatIso.ofComponents
    (fun v =>
      let φ := adj₁.leftAdjointUniq adj₂
      let h : (centerLiftFunctor hbi adj₁).obj v ⟶ (centerLiftFunctor hbi adj₂).obj v :=
        DrinfeldCenter.mkHom (φ.hom.app v) (fun b => by
          let b' := ForgetEnrichment.to V b
          -- Unfold `centerLiftFunctor` half-braiding components as `centerHalfBraiding`.
          change (b ◁ φ.hom.app v) ≫ (centerHalfBraiding hbi adj₂ v b).hom =
            (centerHalfBraiding hbi adj₁ v b).hom ≫ (φ.hom.app v ▷ b)
          apply ((biclosedAdjL hbi adj₁ b').homEquiv v (F₂.obj v ⊗ b)).injective
          have hφ : ∀ w : V, adj1Unit adj₁ w ≫
                ePostComp (V := V) (VMonoidalCategory.vUnit V) (homToOf (φ.hom.app w)) =
              adj1Unit adj₂ w := by
            intro w
            have hu : adj₁.homEquiv w (F₂.obj w) (φ.hom.app w) = adj₂.unit.app w :=
              adj₁.homEquiv_leftAdjointUniq_hom_app adj₂ w
            rw [adj₁.homEquiv_unit] at hu
            exact hu
          have hLpre : (biclosedAdjL hbi adj₁ b').homEquiv v (b ⊗ F₂.obj v) (b ◁ φ.hom.app v) =
              bAdjLUnit hbi adj₂ b' v := by
            let f1v := ForgetEnrichment.to V (F₁.obj v)
            let f2v := ForgetEnrichment.to V (F₂.obj v)
            let φv : ForgetEnrichment.of V f1v ⟶ ForgetEnrichment.of V f2v := φ.hom.app v
            rw [(biclosedAdjL hbi adj₁ b').homEquiv_unit, biclosed_adjL_unit_app]
            -- Unfold `(repFunctor V C₁ b').map` as `ePostComp` on `homToOf`.
            change bAdjLUnit hbi adj₁ b' v ≫
                ePostComp (V := V) b' (homToOf (ForgetEnrichment.of V b' ◁ φv)) =
              bAdjLUnit hbi adj₂ b' v
            rw [bAdjLUnit, closed_adjL_unit_tensor_eq, bAdjLUnit, closed_adjL_unit_tensor_eq]
            simp only [Category.assoc]
            rw [ePreComp_ePostComp]
            have hw : homToOf (ForgetEnrichment.of V b' ◁ φv) =
                (λ_ (𝟙_ V)).inv ≫ (eId V b' ⊗ₘ homToOf φv) ≫
                  VMonoidalCategory.vTensorHom b' b' f1v f2v := by
              rw [← id_tensorHom, homToOf_tensorHom_eq]
              -- Rewrite `homToOf (𝟙 _)` as `ForgetEnrichment.homTo V (𝟙 _)` for `homTo_id`.
              change _ ≫ (ForgetEnrichment.homTo V (𝟙 (ForgetEnrichment.of V b')) ⊗ₘ _) ≫ _ = _
              rw [ForgetEnrichment.homTo_id]
              rfl
            rw [hw, vTensorHom_ePostComp_tensorHom_assoc, ePostComp_eId, Category.comp_id, hφ v]
            rfl
          have hLHS : (biclosedAdjL hbi adj₁ b').homEquiv v (F₂.obj v ⊗ b)
                ((b ◁ φ.hom.app v) ≫ (centerHalfBraiding hbi adj₂ v b).hom) =
              bAdjRUnit adj₂ b' v := by
            rw [(biclosedAdjL hbi adj₁ b').homEquiv_naturality_right, hLpre]
            exact centerHalfBraiding_hom_mate hbi adj₂ v b
          have hRHS : (biclosedAdjL hbi adj₁ b').homEquiv v (F₂.obj v ⊗ b)
                ((centerHalfBraiding hbi adj₁ v b).hom ≫ (φ.hom.app v ▷ b)) =
              bAdjRUnit adj₂ b' v := by
            let f1v := ForgetEnrichment.to V (F₁.obj v)
            let f2v := ForgetEnrichment.to V (F₂.obj v)
            let φv : ForgetEnrichment.of V f1v ⟶ ForgetEnrichment.of V f2v := φ.hom.app v
            rw [(biclosedAdjL hbi adj₁ b').homEquiv_naturality_right]
            have hm1 : (biclosedAdjL hbi adj₁ b').homEquiv v (F₁.obj v ⊗ b)
                  (centerHalfBraiding hbi adj₁ v b).hom =
                bAdjRUnit adj₁ b' v := by
              rw [(biclosedAdjL hbi adj₁ b').homEquiv_unit, biclosed_adjL_unit_app]
              exact centerHalfBraiding_hom_mate hbi adj₁ v b
            rw [hm1]
            -- Unfold `(repFunctor V C₁ b').map` as `ePostComp` on `homToOf`.
            change bAdjRUnit adj₁ b' v ≫
                ePostComp (V := V) b' (homToOf (φv ▷ ForgetEnrichment.of V b')) =
              bAdjRUnit adj₂ b' v
            rw [bAdjRUnit, rUnit_tensor_eq, bAdjRUnit,
              rUnit_tensor_eq]
            simp only [Category.assoc]
            rw [ePreComp_ePostComp]
            have hw : homToOf (φv ▷ ForgetEnrichment.of V b') =
                (λ_ (𝟙_ V)).inv ≫ (homToOf φv ⊗ₘ eId V b') ≫
                  VMonoidalCategory.vTensorHom f1v f2v b' b' := by
              rw [← tensorHom_id, homToOf_tensorHom_eq]
              -- Rewrite `homToOf (𝟙 _)` as `ForgetEnrichment.homTo V (𝟙 _)` for `homTo_id`.
              change _ ≫ (_ ⊗ₘ ForgetEnrichment.homTo V (𝟙 (ForgetEnrichment.of V b'))) ≫ _ = _
              rw [ForgetEnrichment.homTo_id]
              rfl
            rw [hw, vTensorHom_ePostComp_tensorHom_assoc, ePostComp_eId, Category.comp_id, hφ v]
            rfl
          rw [hLHS, hRHS])
      letI : IsIso h.toCenterHom.f := inferInstanceAs (IsIso (φ.hom.app v))
      DrinfeldCenter.isoMk h)
    (fun {u v} f => by
      apply DrinfeldCenter.Hom.ext_homF
      exact (adj₁.leftAdjointUniq adj₂).hom.naturality f)

lemma centerLift_adj_uniq_isOplax (hbi : IsCentralClosedVMonoidal V C₁)
    {F₁ : V ⥤ ForgetEnrichment V C₁}
    (adj₁ : F₁ ⊣ repFunctor V C₁ (VMonoidalCategory.vUnit V))
    {F₂ : V ⥤ ForgetEnrichment V C₁}
    (adj₂ : F₂ ⊣ repFunctor V C₁ (VMonoidalCategory.vUnit V)) :
    NatTrans.IsOplaxMonoidal (centerLiftAdjUniq hbi adj₁ adj₂).hom where
  counit := by
    apply DrinfeldCenter.Hom.ext_homF
    let φ := adj₁.leftAdjointUniq adj₂
    -- Unfold `centerLiftAdjUniq` and oplax unit components via `φ` and `centerLiftEtaIso`.
    change φ.hom.app (𝟙_ V) ≫ (centerLiftEtaIso adj₂).hom = (centerLiftEtaIso adj₁).hom
    apply (adj₁.homEquiv (𝟙_ V) (𝟙_ (ForgetEnrichment V C₁))).injective
    rw [adj₁.homEquiv_naturality_right, adj₁.homEquiv_leftAdjointUniq_hom_app adj₂,
      ← adj₂.homEquiv_unit]
    exact (centerLift_etaIso_hom_mate adj₂).trans (centerLift_etaIso_hom_mate adj₁).symm
  comul u v := by
    apply DrinfeldCenter.Hom.ext_homF
    let φ := adj₁.leftAdjointUniq adj₂
    let f1u := ForgetEnrichment.to V (F₁.obj u)
    let f1v := ForgetEnrichment.to V (F₁.obj v)
    let f2u := ForgetEnrichment.to V (F₂.obj u)
    let f2v := ForgetEnrichment.to V (F₂.obj v)
    let φu : ForgetEnrichment.of V f1u ⟶ ForgetEnrichment.of V f2u := φ.hom.app u
    let φv : ForgetEnrichment.of V f1v ⟶ ForgetEnrichment.of V f2v := φ.hom.app v
    -- Unfold `centerLiftAdjUniq` and oplax tensor components via `φ` and `centerLiftDeltaHom`.
    change φ.hom.app (u ⊗ v) ≫ centerLiftDeltaHom adj₂ u v =
      centerLiftDeltaHom adj₁ u v ≫ (φu ⊗ₘ φv)
    apply (adj₁.homEquiv (u ⊗ v) (F₂.obj u ⊗ F₂.obj v)).injective
    rw [adj₁.homEquiv_naturality_right, adj₁.homEquiv_leftAdjointUniq_hom_app adj₂,
      ← adj₂.homEquiv_unit, adj₁.homEquiv_naturality_right]
    -- Unfold `adj₁`/`adj₂` mates and `repFunctor.map` as `adj1Mate` and `ePostComp`.
    change adj1Mate adj₂ (centerLiftDeltaHom adj₂ u v) =
      adj1Mate adj₁ (centerLiftDeltaHom adj₁ u v) ≫
        ePostComp (V := V) (VMonoidalCategory.vUnit V) (homToOf (φu ⊗ₘ φv))
    rw [centerLift_deltaHom_mate, centerLift_deltaHom_mate]
    simp only [Category.assoc]
    rw [ePreComp_ePostComp, homToOf_tensorHom_eq φu φv, vTensorHom_ePostComp_tensorHom_assoc]
    have hφ : ∀ w : V, adj1Unit adj₁ w ≫
          ePostComp (V := V) (VMonoidalCategory.vUnit V) (homToOf (φ.hom.app w)) =
        adj1Unit adj₂ w := by
      intro w
      have hu : adj₁.homEquiv w (F₂.obj w) (φ.hom.app w) = adj₂.unit.app w :=
        adj₁.homEquiv_leftAdjointUniq_hom_app adj₂ w
      rw [adj₁.homEquiv_unit] at hu
      exact hu
    rw [hφ u, hφ v]
    rfl

end ForwardFunctoriality

end Papers.arxiv_1809_09782
