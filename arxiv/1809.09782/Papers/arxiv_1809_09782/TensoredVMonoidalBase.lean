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

public import Papers.arxiv_1809_09782.ClosedVMonoidalEquiv
public import Papers.arxiv_1809_09782.StrongModulesEquiv
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Section 7 (Base): Transfer of `IsTensored`, Lemma 7.2, and Corollary 7.3

This module formalizes the core constructions of Section 7.1 of Morrison–Penneys–Plavnik
(`arXiv:1809.09782`), assuming `V` is braided closed monoidal:

1. **Transfer of `IsTensored` along `V`-equivalences** (`vEquiv_functor_map_isIso`,
   `isTensored_of_vEquiv`).
2. **Lemma 7.2 (`lem:VMonoidalAdjoint`)**: For a centrally closed `V`-monoidal category `C` where
   `R^{1_C} = C(1_C → -) : C → V̂` admits a left `V`-adjoint `L : V̂ → C`:
   - (1) `L` is tensored with `(μ^L_{u,v})⁻¹ = ν_{u,v}` (`vMonoidal_leftVAdj_delta_comp_laxitor`,
     `vMonoidal_leftVAdj_laxitor_comp_delta`, `vMonoidal_leftVAdj_isTensoredVFunctor`);
   - (2) `((L^V)^Z, ν) : V ⥤ Z(C^V)` is braided strong monoidal
     (`centerLiftFunctor_isIso_delta`, `centerLiftFunctorMonoidalOfLeftVAdj`,
     `centerLiftFunctorBraidedOfLeftVAdj`);
   - (3) `(L, ν)` is a `V`-monoidal functor `V̂ → C` (`vMonoidalFunctorOfLeftVAdj`);
   - (4) `C` is tensored (`isTensored_of_repUnit_leftVAdj`).
3. **Corollary 7.3 (`biclosed_isTensored_iff_repUnit_leftVAdj`)**: A centrally closed `V`-monoidal
   category `C` is tensored if and only if `R^{1_C}` admits a left `V`-adjoint.
-/

public section

namespace Papers.arxiv_1809_09782

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open CategoryTheory.BraidedCategory CategoryTheory.Functor.OplaxMonoidal
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.Monoidal

universe vV uV uC uD uT

/-! ### Part 1: Transfer of `IsTensored` along `V`-Equivalences -/

section VEquivTensored

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V]

private lemma vNatIso_hom_inv_app {C : Type uC} [EnrichedCategory V C]
    {D : Type uD} [EnrichedCategory V D] {F G : EnrichedFunctor V C D}
    (e : VNatIso F G) (a : C) :
    (λ_ (𝟙_ V)).inv ≫ (e.hom.app a ⊗ₘ e.inv.app a) ≫ eComp V (F.obj a) (G.obj a) (F.obj a) =
      eId V (F.obj a) := by
  have h := congrArg (fun t => t.app a) e.hom_inv_id
  simpa [VNatTrans.comp, VNatTrans.id, Category.assoc] using h

private lemma vNatIso_inv_hom_app {C : Type uC} [EnrichedCategory V C]
    {D : Type uD} [EnrichedCategory V D] {F G : EnrichedFunctor V C D}
    (e : VNatIso F G) (a : C) :
    (λ_ (𝟙_ V)).inv ≫ (e.inv.app a ⊗ₘ e.hom.app a) ≫ eComp V (G.obj a) (F.obj a) (G.obj a) =
      eId V (G.obj a) := by
  have h := congrArg (fun t => t.app a) e.inv_hom_id
  simpa [VNatTrans.comp, VNatTrans.id, Category.assoc] using h

private lemma ePreComp_iso_ePostComp {C : Type uC} [EnrichedCategory V C]
    {a b c d : C} (f : 𝟙_ V ⟶ (a ⟶[V] b)) (fInv : 𝟙_ V ⟶ (b ⟶[V] a))
    (hf1 : (λ_ (𝟙_ V)).inv ≫ (f ⊗ₘ fInv) ≫ eComp V a b a = eId V a)
    (hf2 : (λ_ (𝟙_ V)).inv ≫ (fInv ⊗ₘ f) ≫ eComp V b a b = eId V b)
    (g : 𝟙_ V ⟶ (c ⟶[V] d)) (gInv : 𝟙_ V ⟶ (d ⟶[V] c))
    (hg1 : (λ_ (𝟙_ V)).inv ≫ (g ⊗ₘ gInv) ≫ eComp V c d c = eId V c)
    (hg2 : (λ_ (𝟙_ V)).inv ≫ (gInv ⊗ₘ g) ≫ eComp V d c d = eId V d) :
    IsIso (ePostComp (V := V) b g ≫ ePreComp (V := V) f d) := by
  have h1 : (ePostComp (V := V) b g ≫ ePreComp (V := V) f d) ≫
      (ePreComp (V := V) fInv d ≫ ePostComp (V := V) b gInv) = 𝟙 _ := by
    rw [Category.assoc, ← Category.assoc (ePreComp (V := V) f d),
      ← ePreComp_comp, hf2, ePreComp_eId, Category.id_comp,
      ← ePostComp_comp, hg1, ePostComp_eId]
  have h2 : (ePreComp (V := V) fInv d ≫ ePostComp (V := V) b gInv) ≫
      (ePostComp (V := V) b g ≫ ePreComp (V := V) f d) = 𝟙 _ := by
    rw [Category.assoc, ← Category.assoc (ePostComp (V := V) b gInv),
      ← ePostComp_comp, hg2, ePostComp_eId, Category.id_comp,
      ← ePreComp_comp, hf1, ePreComp_eId]
  exact ⟨⟨ePreComp (V := V) fInv d ≫ ePostComp (V := V) b gInv, h1, h2⟩⟩

/-- Every `V`-equivalence is `V`-fully faithful: `e.functor.map a b` is an isomorphism in `V`. -/
lemma vEquiv_functor_map_isIso {C : Type uC} [EnrichedCategory V C]
    {D : Type uD} [EnrichedCategory V D] (e : VEquivalence V C D) (a b : C) :
    IsIso (e.functor.map a b) := by
  have hGF : ∀ x y : C,
      e.functor.map x y ≫ e.inverse.map (e.functor.obj x) (e.functor.obj y) =
        ePostComp (V := V) x (e.unitIso.hom.app y) ≫
          ePreComp (V := V) (e.unitIso.inv.app x) (e.inverse.obj (e.functor.obj y)) := by
    intro x y
    have hnat := e.unitIso.hom.naturality x y
    -- Unfold enriched naturality of `e.unitIso.hom` for `id ⟶ e.functor ⋙ e.inverse`.
    change 𝟙 (x ⟶[V] y) ≫ ePostComp (V := V) x (e.unitIso.hom.app y) =
      (e.functor.map x y ≫ e.inverse.map (e.functor.obj x) (e.functor.obj y)) ≫
        ePreComp (V := V) (e.unitIso.hom.app x) (e.inverse.obj (e.functor.obj y)) at hnat
    rw [Category.id_comp] at hnat
    have h := congrArg (· ≫ ePreComp (V := V) (e.unitIso.inv.app x)
      (e.inverse.obj (e.functor.obj y))) hnat.symm
    have hcomp : ePreComp (V := V) (e.unitIso.hom.app x) (e.inverse.obj (e.functor.obj y)) ≫
        ePreComp (V := V) (e.unitIso.inv.app x) (e.inverse.obj (e.functor.obj y)) = 𝟙 _ := by
      rw [← ePreComp_comp, vNatIso_inv_hom_app e.unitIso x, ePreComp_eId]
    exact ((Category.comp_id _).symm.trans
      ((congrArg (_ ≫ ·) hcomp.symm).trans ((Category.assoc _ _ _).symm.trans h)))
  have hFG : ∀ x y : D,
      e.inverse.map x y ≫ e.functor.map (e.inverse.obj x) (e.inverse.obj y) =
        ePostComp (V := V) x (e.counitIso.inv.app y) ≫
          ePreComp (V := V) (e.counitIso.hom.app x) (e.functor.obj (e.inverse.obj y)) := by
    intro x y
    have hnat := e.counitIso.inv.naturality x y
    -- Unfold enriched naturality of `e.counitIso.inv` for `id ⟶ e.inverse ⋙ e.functor`.
    change 𝟙 (x ⟶[V] y) ≫ ePostComp (V := V) x (e.counitIso.inv.app y) =
      (e.inverse.map x y ≫ e.functor.map (e.inverse.obj x) (e.inverse.obj y)) ≫
        ePreComp (V := V) (e.counitIso.inv.app x) (e.functor.obj (e.inverse.obj y)) at hnat
    rw [Category.id_comp] at hnat
    have h := congrArg (· ≫ ePreComp (V := V) (e.counitIso.hom.app x)
      (e.functor.obj (e.inverse.obj y))) hnat.symm
    have hcomp : ePreComp (V := V) (e.counitIso.inv.app x) (e.functor.obj (e.inverse.obj y)) ≫
        ePreComp (V := V) (e.counitIso.hom.app x) (e.functor.obj (e.inverse.obj y)) = 𝟙 _ := by
      rw [← ePreComp_comp, vNatIso_hom_inv_app e.counitIso x, ePreComp_eId]
    exact ((Category.comp_id _).symm.trans
      ((congrArg (_ ≫ ·) hcomp.symm).trans ((Category.assoc _ _ _).symm.trans h)))
  have hφ : IsIso (e.functor.map a b ≫ e.inverse.map (e.functor.obj a) (e.functor.obj b)) := by
    rw [hGF]
    exact ePreComp_iso_ePostComp (e.unitIso.inv.app a) (e.unitIso.hom.app a)
      (vNatIso_inv_hom_app e.unitIso a) (vNatIso_hom_inv_app e.unitIso a)
      (e.unitIso.hom.app b) (e.unitIso.inv.app b)
      (vNatIso_hom_inv_app e.unitIso b) (vNatIso_inv_hom_app e.unitIso b)
  have hψ : IsIso (e.inverse.map (e.functor.obj a) (e.functor.obj b) ≫
      e.functor.map (e.inverse.obj (e.functor.obj a)) (e.inverse.obj (e.functor.obj b))) := by
    rw [hFG]
    exact ePreComp_iso_ePostComp (e.counitIso.hom.app (e.functor.obj a))
      (e.counitIso.inv.app (e.functor.obj a))
      (vNatIso_hom_inv_app e.counitIso (e.functor.obj a))
      (vNatIso_inv_hom_app e.counitIso (e.functor.obj a))
      (e.counitIso.inv.app (e.functor.obj b))
      (e.counitIso.hom.app (e.functor.obj b))
      (vNatIso_inv_hom_app e.counitIso (e.functor.obj b))
      (vNatIso_hom_inv_app e.counitIso (e.functor.obj b))
  have hInv : IsIso (e.inverse.map (e.functor.obj a) (e.functor.obj b)) := by
    let l := inv (e.functor.map a b ≫ e.inverse.map (e.functor.obj a) (e.functor.obj b)) ≫
      e.functor.map a b
    let r := e.functor.map (e.inverse.obj (e.functor.obj a)) (e.inverse.obj (e.functor.obj b)) ≫
      inv (e.inverse.map (e.functor.obj a) (e.functor.obj b) ≫
        e.functor.map (e.inverse.obj (e.functor.obj a)) (e.inverse.obj (e.functor.obj b)))
    have hl : l ≫ e.inverse.map (e.functor.obj a) (e.functor.obj b) = 𝟙 _ := by
      dsimp only [l]; rw [Category.assoc, IsIso.inv_hom_id]
    have hr : e.inverse.map (e.functor.obj a) (e.functor.obj b) ≫ r = 𝟙 _ := by
      dsimp only [r]; rw [← Category.assoc, IsIso.hom_inv_id]
    have hlr : l = r := by
      calc l = l ≫ 𝟙 _ := (Category.comp_id _).symm
        _ = l ≫ (e.inverse.map (e.functor.obj a) (e.functor.obj b) ≫ r) := by rw [hr]
        _ = (l ≫ e.inverse.map (e.functor.obj a) (e.functor.obj b)) ≫ r :=
            (Category.assoc _ _ _).symm
        _ = r := by rw [hl, Category.id_comp]
    exact ⟨⟨l, by rw [hlr, hr], hl⟩⟩
  exact IsIso.of_isIso_comp_right (e.functor.map a b)
    (e.inverse.map (e.functor.obj a) (e.functor.obj b))

private def vEquivCounitInv
    {C : Type uC} [EnrichedCategory V C] {D : Type uD} [EnrichedCategory V D]
    (e : VEquivalence V C D) (x : D) : 𝟙_ V ⟶ (x ⟶[V] e.functor.obj (e.inverse.obj x)) :=
  e.counitIso.inv.app x

private def vEquivCounitHom
    {C : Type uC} [EnrichedCategory V C] {D : Type uD} [EnrichedCategory V D]
    (e : VEquivalence V C D) (x : D) : 𝟙_ V ⟶ (e.functor.obj (e.inverse.obj x) ⟶[V] x) :=
  e.counitIso.hom.app x

private lemma vEquivCounitInv_comp_hom
    {C : Type uC} [EnrichedCategory V C] {D : Type uD} [EnrichedCategory V D]
    (e : VEquivalence V C D) (x : D) :
    (λ_ (𝟙_ V)).inv ≫ (vEquivCounitInv e x ⊗ₘ vEquivCounitHom e x) ≫
      eComp V x (e.functor.obj (e.inverse.obj x)) x = eId V x :=
  vNatIso_inv_hom_app e.counitIso x

private lemma vEquivCounitHom_comp_inv
    {C : Type uC} [EnrichedCategory V C] {D : Type uD} [EnrichedCategory V D]
    (e : VEquivalence V C D) (x : D) :
    (λ_ (𝟙_ V)).inv ≫ (vEquivCounitHom e x ⊗ₘ vEquivCounitInv e x) ≫
      eComp V (e.functor.obj (e.inverse.obj x)) x (e.functor.obj (e.inverse.obj x)) =
      eId V (e.functor.obj (e.inverse.obj x)) :=
  vNatIso_hom_inv_app e.counitIso x

section VEquivTensoredClosed

variable [MonoidalClosed V]
attribute [local instance] MonoidalClosed.enrichedCategorySelf

private noncomputable def vEquivAdjIso
    {C : Type uC} [EnrichedCategory V C] {D : Type uD} [EnrichedCategory V D]
    (e : VEquivalence V C D) (LD : EnrichedFunctor V V D) (u : V) (b : C) :
    ((LD.comp V e.inverse).obj u ⟶[V] b) ≅ (LD.obj u ⟶[V] e.functor.obj b) :=
  let f : ((LD.comp V e.inverse).obj u ⟶[V] b) ⟶
      (e.functor.obj (e.inverse.obj (LD.obj u)) ⟶[V] e.functor.obj b) :=
    e.functor.map (e.inverse.obj (LD.obj u)) b
  haveI : IsIso f := vEquiv_functor_map_isIso e _ _
  asIso f ≪≫
    { hom := ePreComp (V := V) (vEquivCounitInv e (LD.obj u)) (e.functor.obj b)
      inv := ePreComp (V := V) (vEquivCounitHom e (LD.obj u)) (e.functor.obj b)
      hom_inv_id := by
        rw [← ePreComp_comp, vEquivCounitHom_comp_inv e (LD.obj u), ePreComp_eId]
      inv_hom_id := by
        rw [← ePreComp_comp, vEquivCounitInv_comp_hom e (LD.obj u), ePreComp_eId] }

private noncomputable def vEquivRepIso
    {C : Type uC} [EnrichedCategory V C] {D : Type uD} [EnrichedCategory V D]
    (e : VEquivalence V C D) (a b : C) :
    (vRepFunctor V C a).obj b ≅
      (vRepFunctor V D (e.functor.obj a)).obj (e.functor.obj b) :=
  let f : (vRepFunctor V C a).obj b ⟶
      (vRepFunctor V D (e.functor.obj a)).obj (e.functor.obj b) := e.functor.map a b
  haveI : IsIso f := vEquiv_functor_map_isIso e a b
  asIso f

private lemma vEquivAdjIso_naturality_right
    {C : Type uC} [EnrichedCategory V C] {D : Type uD} [EnrichedCategory V D]
    (e : VEquivalence V C D) (LD : EnrichedFunctor V V D) (u : V) (b c : C) :
    eComp V ((LD.comp V e.inverse).obj u) b c ≫ (vEquivAdjIso e LD u c).hom =
      ((vEquivAdjIso e LD u b).hom ⊗ₘ e.functor.map b c) ≫
        eComp V (LD.obj u) (e.functor.obj b) (e.functor.obj c) := by
  dsimp only [vEquivAdjIso, Iso.trans_hom, asIso_hom, EnrichedFunctor.comp]
  rw [e.functor.map_comp_assoc, eComp_ePreComp_eq_whiskerRight,
    ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]

private lemma vEquivAdjIso_naturality_left
    {C : Type uC} [EnrichedCategory V C] {D : Type uD} [EnrichedCategory V D]
    (e : VEquivalence V C D) (LD : EnrichedFunctor V V D) (u v : V) (b : C) :
    ((LD.comp V e.inverse).map u v ⊗ₘ (vEquivAdjIso e LD v b).inv) ≫
        eComp V ((LD.comp V e.inverse).obj u) ((LD.comp V e.inverse).obj v) b =
      ((LD.map u v ⊗ₘ 𝟙 _) ≫ eComp V (LD.obj u) (LD.obj v) (e.functor.obj b)) ≫
        (vEquivAdjIso e LD u b).inv := by
  let cInv := vEquivCounitInv e
  let cHom := vEquivCounitHom e
  rw [Iso.eq_comp_inv]
  let iv : (LD.obj v ⟶[V] e.functor.obj b) ⟶ (e.inverse.obj (LD.obj v) ⟶[V] b) :=
    (vEquivAdjIso e LD v b).inv
  let ih : (e.inverse.obj (LD.obj v) ⟶[V] b) ⟶ (LD.obj v ⟶[V] e.functor.obj b) :=
    (vEquivAdjIso e LD v b).hom
  let uh : (e.inverse.obj (LD.obj u) ⟶[V] b) ⟶ (LD.obj u ⟶[V] e.functor.obj b) :=
    (vEquivAdjIso e LD u b).hom
  have hinv : iv ≫ ih = 𝟙 _ := (vEquivAdjIso e LD v b).inv_hom_id
  have huh : uh = e.functor.map (e.inverse.obj (LD.obj u)) b ≫
      ePreComp (V := V) (cInv (LD.obj u)) (e.functor.obj b) := rfl
  have hih : ih = e.functor.map (e.inverse.obj (LD.obj v)) b ≫
      ePreComp (V := V) (cInv (LD.obj v)) (e.functor.obj b) := rfl
  -- Unfold `(LD.comp V e.inverse).map` and local abbreviations `iv`, `uh`.
  change (((LD.map u v ≫ e.inverse.map (LD.obj u) (LD.obj v)) ⊗ₘ iv) ≫
      eComp V (e.inverse.obj (LD.obj u)) (e.inverse.obj (LD.obj v)) b) ≫ uh = _
  calc (((LD.map u v ≫ e.inverse.map (LD.obj u) (LD.obj v)) ⊗ₘ iv) ≫
          eComp V (e.inverse.obj (LD.obj u)) (e.inverse.obj (LD.obj v)) b) ≫ uh
      = (LD.map u v ⊗ₘ iv) ≫
          ((e.inverse.map (LD.obj u) (LD.obj v) ≫
              e.functor.map (e.inverse.obj (LD.obj u)) (e.inverse.obj (LD.obj v))) ⊗ₘ
            e.functor.map (e.inverse.obj (LD.obj v)) b) ≫
          eComp V (e.functor.obj (e.inverse.obj (LD.obj u)))
            (e.functor.obj (e.inverse.obj (LD.obj v))) (e.functor.obj b) ≫
          ePreComp (V := V) (cInv (LD.obj u)) (e.functor.obj b) := by
        rw [huh, Category.assoc, e.functor.map_comp_assoc]
        simp only [tensorHom_comp_tensorHom_assoc, Category.assoc]
    _ = (LD.map u v ⊗ₘ iv) ≫
          ((ePostComp (V := V) (LD.obj u) (cInv (LD.obj v)) ≫
              ePreComp (V := V) (cHom (LD.obj u))
                (e.functor.obj (e.inverse.obj (LD.obj v)))) ⊗ₘ
            e.functor.map (e.inverse.obj (LD.obj v)) b) ≫
          eComp V (e.functor.obj (e.inverse.obj (LD.obj u)))
            (e.functor.obj (e.inverse.obj (LD.obj v))) (e.functor.obj b) ≫
          ePreComp (V := V) (cInv (LD.obj u)) (e.functor.obj b) := by
        have hnat := e.counitIso.inv.naturality (LD.obj u) (LD.obj v)
        -- Unfold enriched naturality of `e.counitIso.inv` at `(LD.obj u, LD.obj v)`.
        change 𝟙 _ ≫ ePostComp (V := V) (LD.obj u) (cInv (LD.obj v)) =
          (e.inverse.map (LD.obj u) (LD.obj v) ≫ e.functor.map _ _) ≫
            ePreComp (V := V) (cInv (LD.obj u)) _ at hnat
        rw [Category.id_comp] at hnat
        have heq := congrArg (· ≫ ePreComp (V := V) (cHom (LD.obj u)) _) hnat.symm
        have hcc : ePreComp (V := V) (cInv (LD.obj u))
              (e.functor.obj (e.inverse.obj (LD.obj v))) ≫
            ePreComp (V := V) (cHom (LD.obj u))
              (e.functor.obj (e.inverse.obj (LD.obj v))) = 𝟙 _ := by
          rw [← ePreComp_comp, vEquivCounitHom_comp_inv e (LD.obj u), ePreComp_eId]
        have hfin : e.inverse.map (LD.obj u) (LD.obj v) ≫
              e.functor.map (e.inverse.obj (LD.obj u)) (e.inverse.obj (LD.obj v)) =
            ePostComp (V := V) (LD.obj u) (cInv (LD.obj v)) ≫
              ePreComp (V := V) (cHom (LD.obj u))
                (e.functor.obj (e.inverse.obj (LD.obj v))) :=
          (Category.comp_id _).symm.trans
            ((congrArg (_ ≫ ·) hcc.symm).trans ((Category.assoc _ _ _).symm.trans heq))
        rw [hfin]
    _ = (LD.map u v ⊗ₘ iv) ≫
          (ePostComp (V := V) (LD.obj u) (cInv (LD.obj v)) ⊗ₘ
            e.functor.map (e.inverse.obj (LD.obj v)) b) ≫
          eComp V (LD.obj u) (e.functor.obj (e.inverse.obj (LD.obj v))) (e.functor.obj b) := by
        rw [← Category.comp_id (e.functor.map (e.inverse.obj (LD.obj v)) b),
          ← tensorHom_comp_tensorHom_assoc, tensorHom_id,
          ← eComp_ePreComp_eq_whiskerRight_assoc, ← ePreComp_comp,
          vEquivCounitInv_comp_hom e (LD.obj u), ePreComp_eId, Category.comp_id,
          Category.comp_id]
    _ = (LD.map u v ⊗ₘ (iv ≫ ih)) ≫
          eComp V (LD.obj u) (LD.obj v) (e.functor.obj b) := by
        rw [hih, ← Category.id_comp (ePostComp (V := V) (LD.obj u) (cInv (LD.obj v))),
          ← Category.comp_id (e.functor.map (e.inverse.obj (LD.obj v)) b),
          ← tensorHom_comp_tensorHom_assoc, tensorHom_id,
          ePostComp_eComp_eq_ePreComp_eComp, ← id_tensorHom,
          tensorHom_comp_tensorHom_assoc, Category.comp_id, tensorHom_comp_tensorHom_assoc,
          Category.comp_id, Category.assoc, Category.comp_id]
    _ = (LD.map u v ⊗ₘ 𝟙 _) ≫ eComp V (LD.obj u) (LD.obj v) (e.functor.obj b) := by
        rw [hinv]

private lemma isTensored_of_vEquiv_naturality_left
    {C : Type uC} [EnrichedCategory V C] {D : Type uD} [EnrichedCategory V D]
    (e : VEquivalence V C D) (a : C) (LD : EnrichedFunctor V V D)
    (vadjD : VAdjunction LD (vRepFunctor V D (e.functor.obj a))) (u v : V) (b : C) :
    let homIso : ∀ (x : V) (y : C),
        ((LD.comp V e.inverse).obj x ⟶[V] y) ≅ (ihom x).obj ((vRepFunctor V C a).obj y) :=
      fun x y => vEquivAdjIso e LD x y ≪≫ vadjD.homIso x (e.functor.obj y) ≪≫
        (ihom x).mapIso (vEquivRepIso e a y).symm
    eComp V u v ((vRepFunctor V C a).obj b) ≫ (homIso u b).inv =
      ((LD.comp V e.inverse).map u v ⊗ₘ (homIso v b).inv) ≫
        eComp V ((LD.comp V e.inverse).obj u) ((LD.comp V e.inverse).obj v) b := by
  dsimp only [Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv]
  have hcomp_map : MonoidalClosed.comp u v ((vRepFunctor V C a).obj b) ≫
        (ihom u).map (vEquivRepIso e a b).hom =
      (𝟙 ((ihom u).obj v) ⊗ₘ (ihom v).map (vEquivRepIso e a b).hom) ≫
        MonoidalClosed.comp u v
          ((vRepFunctor V D (e.functor.obj a)).obj (e.functor.obj b)) := by
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_monoidalClosed_comp,
      uncurry_natural_left, uncurry_monoidalClosed_comp, id_tensorHom,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc]
    simp only [Category.assoc]
    congr 2
    exact ((ihom.ev v).naturality (vEquivRepIso e a b).hom).symm
  -- Unfold `eComp` in `V̂` as `MonoidalClosed.comp`.
  change MonoidalClosed.comp u v ((vRepFunctor V C a).obj b) ≫
      (((ihom u).map (vEquivRepIso e a b).hom ≫ (vadjD.homIso u (e.functor.obj b)).inv) ≫
        (vEquivAdjIso e LD u b).inv) = _
  have hstep1 : MonoidalClosed.comp u v ((vRepFunctor V C a).obj b) ≫
        (((ihom u).map (vEquivRepIso e a b).hom ≫ (vadjD.homIso u (e.functor.obj b)).inv) ≫
          (vEquivAdjIso e LD u b).inv) =
      ((𝟙 ((ihom u).obj v) ⊗ₘ (ihom v).map (vEquivRepIso e a b).hom) ≫
        (MonoidalClosed.comp u v
          ((vRepFunctor V D (e.functor.obj a)).obj (e.functor.obj b)) ≫
          (vadjD.homIso u (e.functor.obj b)).inv)) ≫ (vEquivAdjIso e LD u b).inv := by
    rw [← Category.assoc, ← Category.assoc (MonoidalClosed.comp _ _ _), hcomp_map]
    simp only [Category.assoc]
  have hnlD : MonoidalClosed.comp u v
        ((vRepFunctor V D (e.functor.obj a)).obj (e.functor.obj b)) ≫
        (vadjD.homIso u (e.functor.obj b)).inv =
      (LD.map u v ⊗ₘ (vadjD.homIso v (e.functor.obj b)).inv) ≫
        eComp V (LD.obj u) (LD.obj v) (e.functor.obj b) :=
    vadjD.naturality_left u v (e.functor.obj b)
  rw [hstep1, hnlD]
  have hstep2 : ((𝟙 ((ihom u).obj v) ⊗ₘ (ihom v).map (vEquivRepIso e a b).hom) ≫
        ((LD.map u v ⊗ₘ (vadjD.homIso v (e.functor.obj b)).inv) ≫
          eComp V (LD.obj u) (LD.obj v) (e.functor.obj b))) ≫ (vEquivAdjIso e LD u b).inv =
      (𝟙 ((ihom u).obj v) ⊗ₘ (ihom v).map (vEquivRepIso e a b).hom ≫
        (vadjD.homIso v (e.functor.obj b)).inv) ≫
        (((LD.map u v ⊗ₘ 𝟙 _) ≫ eComp V (LD.obj u) (LD.obj v) (e.functor.obj b)) ≫
          (vEquivAdjIso e LD u b).inv) := by
    simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]
  rw [hstep2, ← vEquivAdjIso_naturality_left e LD u v b, ← Category.assoc,
    tensorHom_comp_tensorHom, Category.id_comp]

private lemma isTensored_of_vEquiv_naturality_right
    {C : Type uC} [EnrichedCategory V C] {D : Type uD} [EnrichedCategory V D]
    (e : VEquivalence V C D) (a : C) (LD : EnrichedFunctor V V D)
    (vadjD : VAdjunction LD (vRepFunctor V D (e.functor.obj a))) (u : V) (b c : C) :
    let homIso : ∀ (x : V) (y : C),
        ((LD.comp V e.inverse).obj x ⟶[V] y) ≅ (ihom x).obj ((vRepFunctor V C a).obj y) :=
      fun x y => vEquivAdjIso e LD x y ≪≫ vadjD.homIso x (e.functor.obj y) ≪≫
        (ihom x).mapIso (vEquivRepIso e a y).symm
    eComp V ((LD.comp V e.inverse).obj u) b c ≫ (homIso u c).hom =
      ((homIso u b).hom ⊗ₘ (vRepFunctor V C a).map b c) ≫
        eComp V u ((vRepFunctor V C a).obj b) ((vRepFunctor V C a).obj c) := by
  dsimp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← Category.assoc, ← Category.assoc, vEquivAdjIso_naturality_right e LD u b c]
  simp only [Category.assoc]
  have hnrD : eComp V (LD.obj u) (e.functor.obj b) (e.functor.obj c) ≫
        (vadjD.homIso u (e.functor.obj c)).hom =
      ((vadjD.homIso u (e.functor.obj b)).hom ⊗ₘ
        (vRepFunctor V D (e.functor.obj a)).map (e.functor.obj b) (e.functor.obj c)) ≫
        MonoidalClosed.comp u ((vRepFunctor V D (e.functor.obj a)).obj (e.functor.obj b))
          ((vRepFunctor V D (e.functor.obj a)).obj (e.functor.obj c)) :=
    vadjD.naturality_right u (e.functor.obj b) (e.functor.obj c)
  rw [reassoc_of% hnrD]
  have hcomp_map : ((ihom u).map (vEquivRepIso e a b).inv ⊗ₘ (vRepFunctor V C a).map b c) ≫
        MonoidalClosed.comp u ((vRepFunctor V C a).obj b) ((vRepFunctor V C a).obj c) =
      (𝟙 ((ihom u).obj ((vRepFunctor V D (e.functor.obj a)).obj (e.functor.obj b))) ⊗ₘ
        e.functor.map b c ≫
          (vRepFunctor V D (e.functor.obj a)).map (e.functor.obj b) (e.functor.obj c)) ≫
        MonoidalClosed.comp u ((vRepFunctor V D (e.functor.obj a)).obj (e.functor.obj b))
          ((vRepFunctor V D (e.functor.obj a)).obj (e.functor.obj c)) ≫
          (ihom u).map (vEquivRepIso e a c).inv := by
    rw [← Functor.mapIso_inv (ihom u) (vEquivRepIso e a c), ← Category.assoc, Iso.eq_comp_inv]
    dsimp only [Functor.mapIso_hom]
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_natural_left, uncurry_monoidalClosed_comp,
      uncurry_natural_left, uncurry_monoidalClosed_comp]
    let mC : (b ⟶[V] c) ⟶
        (ihom ((vRepFunctor V C a).obj b)).obj ((vRepFunctor V C a).obj c) :=
      (vRepFunctor V C a).map b c
    let mD : (e.functor.obj b ⟶[V] e.functor.obj c) ⟶
        (ihom ((vRepFunctor V D (e.functor.obj a)).obj (e.functor.obj b))).obj
          ((vRepFunctor V D (e.functor.obj a)).obj (e.functor.obj c)) :=
      (vRepFunctor V D (e.functor.obj a)).map (e.functor.obj b) (e.functor.obj c)
    have h1 : uncurry ((ihom u).map (vEquivRepIso e a b).inv) =
        (ihom.ev u).app ((vRepFunctor V D (e.functor.obj a)).obj (e.functor.obj b)) ≫
          (vEquivRepIso e a b).inv := by
      rw [uncurry_ihom_map]
    have h2 : uncurry mC ≫ (vEquivRepIso e a c).hom =
        ((vEquivRepIso e a b).hom ⊗ₘ e.functor.map b c) ≫ uncurry mD := by
      -- Unfold `vRepFunctor.map` as `curry (eComp ...)` and `vEquivRepIso.hom` as `e.functor.map`.
      change uncurry (curry (eComp V a b c)) ≫ e.functor.map a c =
        (e.functor.map a b ⊗ₘ e.functor.map b c) ≫
          uncurry (curry (eComp V (e.functor.obj a) (e.functor.obj b) (e.functor.obj c)))
      rw [uncurry_curry, uncurry_curry]
      exact e.functor.map_comp a b c
    -- Express the `uncurry` equation using local abbreviations `mC` and `mD`.
    change (u ◁ ((ihom u).map (vEquivRepIso e a b).inv ⊗ₘ mC) ≫ _) ≫ _ =
      u ◁ (𝟙 _ ⊗ₘ e.functor.map b c ≫ mD) ≫ _
    simp only [Category.assoc]
    let evC : u ⊗ (ihom u).obj ((vRepFunctor V C a).obj b) ⟶ (vRepFunctor V C a).obj b :=
      (ihom.ev u).app ((vRepFunctor V C a).obj b)
    let evD : u ⊗ (ihom u).obj ((vRepFunctor V D (e.functor.obj a)).obj (e.functor.obj b)) ⟶
        (vRepFunctor V D (e.functor.obj a)).obj (e.functor.obj b) :=
      (ihom.ev u).app ((vRepFunctor V D (e.functor.obj a)).obj (e.functor.obj b))
    rw [← id_tensorHom u, associator_inv_naturality_assoc, id_tensorHom,
      tensorHom_def_assoc (u ◁ (ihom u).map (vEquivRepIso e a b).inv) mC,
      whisker_exchange_assoc evC mC,
      ← comp_whiskerRight_assoc, ← uncurry_eq, h1,
      comp_whiskerRight_assoc, ← Category.assoc (_ ◁ mC),
      ← uncurry_eq, h2,
      ← tensorHom_id ((vEquivRepIso e a b).inv), tensorHom_comp_tensorHom_assoc,
      Iso.inv_hom_id, Category.id_comp, id_tensorHom]
    rw [id_tensorHom, associator_inv_naturality_right_assoc,
      whisker_exchange_assoc evD (e.functor.map b c ≫ mD),
      ← uncurry_eq, uncurry_natural_left]
  rw [tensorHom_comp_tensorHom_assoc]
  have hstep : (((vEquivAdjIso e LD u b).hom ≫ (vadjD.homIso u (e.functor.obj b)).hom) ⊗ₘ
        e.functor.map b c ≫
          (vRepFunctor V D (e.functor.obj a)).map (e.functor.obj b) (e.functor.obj c)) ≫
      MonoidalClosed.comp u ((vRepFunctor V D (e.functor.obj a)).obj (e.functor.obj b))
        ((vRepFunctor V D (e.functor.obj a)).obj (e.functor.obj c)) ≫
        (ihom u).map (vEquivRepIso e a c).inv =
      ((((vEquivAdjIso e LD u b).hom ≫ (vadjD.homIso u (e.functor.obj b)).hom) ≫
          (ihom u).map (vEquivRepIso e a b).inv) ⊗ₘ (vRepFunctor V C a).map b c) ≫
        MonoidalClosed.comp u ((vRepFunctor V C a).obj b) ((vRepFunctor V C a).obj c) := by
    symm
    let q : ((LD.comp V e.inverse).obj u ⟶[V] b) ⟶
        (ihom u).obj ((vRepFunctor V D (e.functor.obj a)).obj (e.functor.obj b)) :=
      (vEquivAdjIso e LD u b).hom ≫ (vadjD.homIso u (e.functor.obj b)).hom
    -- Introduce local abbreviation `q` on both sides to factor `tensorHom_comp_tensorHom`.
    change ((q ≫ (ihom u).map (vEquivRepIso e a b).inv) ⊗ₘ (vRepFunctor V C a).map b c) ≫ _ =
      (q ⊗ₘ _) ≫ _
    rw [← Category.id_comp ((vRepFunctor V C a).map b c), ← tensorHom_comp_tensorHom_assoc,
      hcomp_map, ← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  exact hstep.trans (by simp only [Category.assoc]; rfl)

/-- `IsTensored` transfers across any `V`-equivalence `e : VEquivalence V C D`. -/
lemma isTensored_of_vEquiv
    {C : Type uC} [EnrichedCategory V C] {D : Type uD} [EnrichedCategory V D]
    (e : VEquivalence V C D) (hD : IsTensored V D) :
    IsTensored V C := by
  intro a
  rcases hD (e.functor.obj a) with ⟨LD, ⟨vadjD⟩⟩
  refine ⟨LD.comp V e.inverse, ⟨?_⟩⟩
  exact
    { homIso := fun u b =>
        vEquivAdjIso e LD u b ≪≫ vadjD.homIso u (e.functor.obj b) ≪≫
          (ihom u).mapIso (vEquivRepIso e a b).symm
      naturality_left := isTensored_of_vEquiv_naturality_left e a LD vadjD
      naturality_right := isTensored_of_vEquiv_naturality_right e a LD vadjD }

end VEquivTensoredClosed

end VEquivTensored

/-! ### Part 2: Lemma 7.2 & Corollary 7.3 -/

section Lemma7_2

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V] [MonoidalClosed V]
variable {C : Type uC} [EnrichedCategory V C] [VMonoidalCategory V C]

attribute [local instance] MonoidalClosed.enrichedCategorySelf
attribute [local instance] vhatVMonoidal

/-- Key mate identity for Lemma 7.2: given `vadj : L ⊣_V R^{1_C}` with underlying adjunction
`adj1 := underlyingAdjOfVRepVAdj vadj`, for any `g : F u ⊗ F v ⟶ of b`,
`adj1Mate adj1 (centerLiftDeltaHom adj1 u v ≫ g)` equals
`uncurry (biclosedMate g ≫ (vadj.homIso u b).hom)`. -/
private lemma adj1Mate_delta_comp_eq_uncurry_vadj (hbi : IsCentralClosedVMonoidal V C)
    {L : EnrichedFunctor V V C}
    (vadj : VAdjunction L (vRepFunctor V C (VMonoidalCategory.vUnit V)))
    (u v : V) {b : C}
    (g : ((vhatForgetEquiv V).inverse ⋙ L.forget).obj u ⊗
        ((vhatForgetEquiv V).inverse ⋙ L.forget).obj v ⟶ ForgetEnrichment.of V b) :
    let adj1 := underlyingAdjOfVRepVAdj vadj
    adj1Mate adj1 (centerLiftDeltaHom adj1 u v ≫ g) =
      uncurry (((biclosedAdjL hbi adj1 (L.obj u)).homEquiv v (ForgetEnrichment.of V b) g) ≫
        (vadj.homIso u b).hom) := by
  dsimp only
  let adj1 := underlyingAdjOfVRepVAdj vadj
  have h1 : adj1Mate adj1 (centerLiftDeltaHom adj1 u v ≫ g) =
      adj1Mate adj1 (centerLiftDeltaHom adj1 u v) ≫
        ePostComp (V := V) (VMonoidalCategory.vUnit V) (homToOf g) :=
    Adjunction.homEquiv_naturality_right adj1 _ _
  let g' : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V (L.obj u) (L.obj v)) ⟶
      ForgetEnrichment.of V b := g
  let a1 : u ⟶ (VMonoidalCategory.vUnit V ⟶[V] L.obj u) := adj1Unit adj1 u
  let b1 : v ⟶ (L.obj u ⟶[V] VMonoidalCategory.vTensorObj V (L.obj u) (L.obj v)) :=
    bAdjLUnit hbi adj1 (L.obj u) v
  have hc := congrArg (· ≫ ePostComp (V := V) (VMonoidalCategory.vUnit V) (homToOf g))
    (centerLift_deltaHom_mate_eq_comp hbi adj1 u v)
  have heq : (a1 ⊗ₘ b1) ≫
        eComp V (VMonoidalCategory.vUnit V) (L.obj u)
          (VMonoidalCategory.vTensorObj V (L.obj u) (L.obj v)) ≫
        ePostComp (V := V) (VMonoidalCategory.vUnit V) (homToOf g') =
      (a1 ⊗ₘ b1 ≫ ePostComp (V := V) (L.obj u) (homToOf g')) ≫
        eComp V (VMonoidalCategory.vUnit V) (L.obj u) b := by
    rw [eComp_ePostComp_eq_whiskerLeft, ← id_tensorHom (VMonoidalCategory.vUnit V ⟶[V] L.obj u),
      tensorHom_comp_tensorHom_assoc, Category.comp_id]
  have h2 : b1 ≫ ePostComp (V := V) (L.obj u) (homToOf g') =
      (biclosedAdjL hbi adj1 (L.obj u)).homEquiv v (ForgetEnrichment.of V b) g := by
    have hu := (biclosedAdjL hbi adj1 (L.obj u)).homEquiv_unit (X := v)
      (Y := ForgetEnrichment.of V b) (f := g)
    rw [biclosed_adjL_unit_app] at hu
    exact hu.symm
  exact h1.trans <| hc.trans <| (Category.assoc _ _ _).trans <| heq.trans <|
    (congrArg (· ≫ eComp V (VMonoidalCategory.vUnit V) (L.obj u) b)
      (congrArg (a1 ⊗ₘ ·) h2)).trans (uncurry_comp_vadj_hom vadj u b _).symm

/-- **Lemma 7.2 (1), first inverse identity**: `ν_{u,v} ≫ μ^L_{u,v} = 𝟙 (L(u ⊗ v))`. -/
lemma vMonoidal_leftVAdj_delta_comp_laxitor (hbi : IsCentralClosedVMonoidal V C)
    {L : EnrichedFunctor V V C}
    (vadj : VAdjunction L (vRepFunctor V C (VMonoidalCategory.vUnit V))) (u v : V) :
    let F := (vhatForgetEquiv V).inverse ⋙ L.forget
    let adj1 := underlyingAdjOfVRepVAdj vadj
    centerLiftDeltaHom adj1 u v ≫
      enrichedLaxitor (vhatLeftFunctor V) (vhatLeftAdj V)
        (fun a => F ⋙ tensorLeft (ForgetEnrichment.of V a))
        (biclosedAdjL hbi adj1) L (ForgetEnrichment.of V u) v =
      𝟙 (F.obj (u ⊗ v)) := by
  let F := (vhatForgetEquiv V).inverse ⋙ L.forget
  let adj1 := underlyingAdjOfVRepVAdj vadj
  let μL : F.obj u ⊗ F.obj v ⟶ ForgetEnrichment.of V (L.obj (u ⊗ v)) :=
    enrichedLaxitor (vhatLeftFunctor V) (vhatLeftAdj V)
      (fun a => F ⋙ tensorLeft (ForgetEnrichment.of V a))
      (biclosedAdjL hbi adj1) L (ForgetEnrichment.of V u) v
  apply (adj1.homEquiv (u ⊗ v) (F.obj (u ⊗ v))).injective
  -- Unfold `adj1.homEquiv` as `adj1Mate adj1`.
  change adj1Mate adj1 (centerLiftDeltaHom adj1 u v ≫ μL) = adj1Mate adj1 (𝟙 (F.obj (u ⊗ v)))
  rw [adj1Mate_delta_comp_eq_uncurry_vadj hbi vadj u v μL]
  have hmate_μ : (biclosedAdjL hbi adj1 (L.obj u)).homEquiv v
        (ForgetEnrichment.of V (L.obj (u ⊗ v))) μL =
      (ihom.coev u).app v ≫ L.map u (u ⊗ v) := by
    have h := ((biclosedAdjL hbi adj1 (L.obj u)).homEquiv v
      (ForgetEnrichment.of V (L.obj (u ⊗ v)))).apply_symm_apply
      (adjUnit (vhatLeftAdj V) u v ≫ L.map u (u ⊗ v))
    exact h.trans (congrArg (· ≫ L.map u (u ⊗ v)) (adjUnit_vhatLeftAdj u v))
  have hcomp_vadj : ((biclosedAdjL hbi adj1 (L.obj u)).homEquiv v
        (ForgetEnrichment.of V (L.obj (u ⊗ v))) μL) ≫ (vadj.homIso u (L.obj (u ⊗ v))).hom =
      (ihom.coev u).app v ≫ L.map u (u ⊗ v) ≫ (vadj.homIso u (L.obj (u ⊗ v))).hom :=
    (congrArg (· ≫ (vadj.homIso u (L.obj (u ⊗ v))).hom) hmate_μ).trans (Category.assoc _ _ _)
  rw [hcomp_vadj]
  have hnat : L.map u (u ⊗ v) ≫ (vadj.homIso u (L.obj (u ⊗ v))).hom =
      ePostComp (V := V) u (vadj.unitApp (u ⊗ v)) := by
    have hnl := vadj.naturality_left u (u ⊗ v) (L.obj (u ⊗ v))
    have hu : (ρ_ ((ihom u).obj (u ⊗ v))).inv ≫
          (𝟙 ((ihom u).obj (u ⊗ v)) ⊗ₘ vadj.unitApp (u ⊗ v)) ≫
          eComp V u (u ⊗ v) ((vRepFunctor V C (VMonoidalCategory.vUnit V)).obj (L.obj (u ⊗ v))) =
        ePostComp (V := V) u (vadj.unitApp (u ⊗ v)) := by
      simp only [ePostComp, id_tensorHom]; rfl
    have hinv_u : vadj.unitApp (u ⊗ v) ≫ (vadj.homIso (u ⊗ v) (L.obj (u ⊗ v))).inv =
        eId V (L.obj (u ⊗ v)) := by
      dsimp only [VAdjunction.unitApp]; rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hstep : ePostComp (V := V) u (vadj.unitApp (u ⊗ v)) ≫
          (vadj.homIso u (L.obj (u ⊗ v))).inv = L.map u (u ⊗ v) := by
      rw [← hu]
      calc ((ρ_ ((ihom u).obj (u ⊗ v))).inv ≫
              (𝟙 ((ihom u).obj (u ⊗ v)) ⊗ₘ vadj.unitApp (u ⊗ v)) ≫
              eComp V u (u ⊗ v)
                ((vRepFunctor V C (VMonoidalCategory.vUnit V)).obj (L.obj (u ⊗ v)))) ≫
              (vadj.homIso u (L.obj (u ⊗ v))).inv
          = (ρ_ ((ihom u).obj (u ⊗ v))).inv ≫
              (𝟙 ((ihom u).obj (u ⊗ v)) ⊗ₘ vadj.unitApp (u ⊗ v)) ≫
              (eComp V u (u ⊗ v)
                ((vRepFunctor V C (VMonoidalCategory.vUnit V)).obj (L.obj (u ⊗ v))) ≫
                (vadj.homIso u (L.obj (u ⊗ v))).inv) := by simp only [Category.assoc]
        _ = (ρ_ ((ihom u).obj (u ⊗ v))).inv ≫
              ((L.map u (u ⊗ v) ⊗ₘ eId V (L.obj (u ⊗ v))) ≫
                eComp V (L.obj u) (L.obj (u ⊗ v)) (L.obj (u ⊗ v))) := by
            rw [hnl, ← Category.assoc (𝟙 _ ⊗ₘ _), tensorHom_comp_tensorHom, Category.id_comp,
              hinv_u]
        _ = L.map u (u ⊗ v) := by
            rw [tensorHom_def]
            simp only [Category.assoc]
            rw [← rightUnitor_inv_naturality_assoc]
            exact (congrArg (L.map u (u ⊗ v) ≫ ·)
              (ePostComp_eId (V := V) (L.obj u) (L.obj (u ⊗ v)))).trans (Category.comp_id _)
    rw [← hstep, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hnat, uncurry_comp_ePostComp_vhat, uncurry_ihom_coev, Category.id_comp,
    ← adjUnit_underlyingAdjOfVRepVAdj vadj (u ⊗ v)]
  -- Unfold `adjUnit` and `adj1Mate` into `adj1.unit.app` and `adj1.homEquiv`.
  change adj1.unit.app (u ⊗ v) = adj1.homEquiv (u ⊗ v) (F.obj (u ⊗ v)) (𝟙 (F.obj (u ⊗ v)))
  rw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id]
  exact (Category.comp_id _).symm

/-- **Lemma 7.2 (1), second inverse identity**: `μ^L_{u,v} ≫ ν_{u,v} = 𝟙 (L u ⊗ L v)`. -/
lemma vMonoidal_leftVAdj_laxitor_comp_delta (hbi : IsCentralClosedVMonoidal V C)
    {L : EnrichedFunctor V V C}
    (vadj : VAdjunction L (vRepFunctor V C (VMonoidalCategory.vUnit V))) (u v : V) :
    let F := (vhatForgetEquiv V).inverse ⋙ L.forget
    let adj1 := underlyingAdjOfVRepVAdj vadj
    enrichedLaxitor (vhatLeftFunctor V) (vhatLeftAdj V)
        (fun a => F ⋙ tensorLeft (ForgetEnrichment.of V a))
        (biclosedAdjL hbi adj1) L (ForgetEnrichment.of V u) v ≫
      centerLiftDeltaHom adj1 u v =
      𝟙 (F.obj u ⊗ F.obj v) := by
  let F := (vhatForgetEquiv V).inverse ⋙ L.forget
  let adj1 := underlyingAdjOfVRepVAdj vadj
  let μL : F.obj u ⊗ F.obj v ⟶ F.obj (u ⊗ v) :=
    enrichedLaxitor (vhatLeftFunctor V) (vhatLeftAdj V)
      (fun a => F ⋙ tensorLeft (ForgetEnrichment.of V a))
      (biclosedAdjL hbi adj1) L (ForgetEnrichment.of V u) v
  let b := VMonoidalCategory.vTensorObj V (L.obj u) (L.obj v)
  have heq : adj1Mate adj1 (centerLiftDeltaHom adj1 u v ≫ (μL ≫ centerLiftDeltaHom adj1 u v)) =
      adj1Mate adj1 (centerLiftDeltaHom adj1 u v ≫ 𝟙 (ForgetEnrichment.of V b)) :=
    congrArg (adj1Mate adj1) <|
      (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ centerLiftDeltaHom adj1 u v)
        (vMonoidal_leftVAdj_delta_comp_laxitor hbi vadj u v)).trans <|
      (Category.id_comp _).trans (Category.comp_id _).symm
  rw [adj1Mate_delta_comp_eq_uncurry_vadj hbi vadj u v (μL ≫ centerLiftDeltaHom adj1 u v),
    adj1Mate_delta_comp_eq_uncurry_vadj hbi vadj u v (𝟙 (ForgetEnrichment.of V b))] at heq
  have h1 := uncurry_injective heq
  have h2 := (cancel_mono (vadj.homIso u b).hom).mp h1
  exact ((biclosedAdjL hbi adj1 (L.obj u)).homEquiv v (ForgetEnrichment.of V b)).injective h2

/-- **Lemma 7.2 (1)**: `L : V̂ → C` is a tensored `V`-functor. -/
lemma vMonoidal_leftVAdj_isTensoredVFunctor (hbi : IsCentralClosedVMonoidal V C)
    {L : EnrichedFunctor V V C}
    (vadj : VAdjunction L (vRepFunctor V C (VMonoidalCategory.vUnit V))) :
    let F := (vhatForgetEquiv V).inverse ⋙ L.forget
    let adj1 := underlyingAdjOfVRepVAdj vadj
    IsTensoredVFunctor (vhatLeftFunctor V) (vhatLeftAdj V)
      (fun a => F ⋙ tensorLeft (ForgetEnrichment.of V a))
      (biclosedAdjL hbi adj1) L := fun u v =>
  ⟨⟨centerLiftDeltaHom (underlyingAdjOfVRepVAdj vadj) (ForgetEnrichment.to V u) v,
    vMonoidal_leftVAdj_laxitor_comp_delta hbi vadj (ForgetEnrichment.to V u) v,
    vMonoidal_leftVAdj_delta_comp_laxitor hbi vadj (ForgetEnrichment.to V u) v⟩⟩

/-- **Lemma 7.2 (2), `IsIso δ`**: `δ (centerLiftFunctor hbi adj1) u v` is an isomorphism in
`DrinfeldCenter (ForgetEnrichment V C)`. -/
lemma centerLiftFunctor_isIso_delta (hbi : IsCentralClosedVMonoidal V C)
    {L : EnrichedFunctor V V C}
    (vadj : VAdjunction L (vRepFunctor V C (VMonoidalCategory.vUnit V))) (u v : V) :
    IsIso (δ (centerLiftFunctor hbi (underlyingAdjOfVRepVAdj vadj)) u v) := by
  let F := (vhatForgetEquiv V).inverse ⋙ L.forget
  let adj1 := underlyingAdjOfVRepVAdj vadj
  have : IsIso (δ (centerLiftFunctor hbi adj1) u v).toCenterHom.f :=
    ⟨⟨enrichedLaxitor (vhatLeftFunctor V) (vhatLeftAdj V)
        (fun a => F ⋙ tensorLeft (ForgetEnrichment.of V a))
        (biclosedAdjL hbi adj1) L (ForgetEnrichment.of V u) v,
      vMonoidal_leftVAdj_delta_comp_laxitor hbi vadj u v,
      vMonoidal_leftVAdj_laxitor_comp_delta hbi vadj u v⟩⟩
  exact ⟨⟨(DrinfeldCenter.isoMk (δ (centerLiftFunctor hbi adj1) u v)).inv,
    (DrinfeldCenter.isoMk (δ (centerLiftFunctor hbi adj1) u v)).hom_inv_id,
    (DrinfeldCenter.isoMk (δ (centerLiftFunctor hbi adj1) u v)).inv_hom_id⟩⟩

/-- **Lemma 7.2 (2), strong monoidal**: `centerLiftFunctor` is strong monoidal when `R^{1_C}`
admits a left `V`-adjoint. -/
@[expose, instance_reducible]
noncomputable def centerLiftFunctorMonoidalOfLeftVAdj (hbi : IsCentralClosedVMonoidal V C)
    {L : EnrichedFunctor V V C}
    (vadj : VAdjunction L (vRepFunctor V C (VMonoidalCategory.vUnit V))) :
    (centerLiftFunctor hbi (underlyingAdjOfVRepVAdj vadj)).Monoidal :=
  haveI : ∀ u v, IsIso (δ (centerLiftFunctor hbi (underlyingAdjOfVRepVAdj vadj)) u v) :=
    centerLiftFunctor_isIso_delta hbi vadj
  let M := Functor.Monoidal.ofOplaxMonoidal (centerLiftFunctor hbi (underlyingAdjOfVRepVAdj vadj))
  { toLaxMonoidal := M.toLaxMonoidal
    toOplaxMonoidal := centerLiftFunctorOplaxMonoidal hbi (underlyingAdjOfVRepVAdj vadj)
    ε_η := M.ε_η
    η_ε := M.η_ε
    μ_δ := M.μ_δ
    δ_μ := M.δ_μ }

/-- **Lemma 7.2 (2), braided strong monoidal**: `centerLiftFunctor` is braided strong monoidal
when `R^{1_C}` admits a left `V`-adjoint. -/
@[expose, instance_reducible]
noncomputable def centerLiftFunctorBraidedOfLeftVAdj (hbi : IsCentralClosedVMonoidal V C)
    {L : EnrichedFunctor V V C}
    (vadj : VAdjunction L (vRepFunctor V C (VMonoidalCategory.vUnit V))) :
    letI := centerLiftFunctorMonoidalOfLeftVAdj hbi vadj
    (centerLiftFunctor hbi (underlyingAdjOfVRepVAdj vadj)).Braided :=
  letI := centerLiftFunctorMonoidalOfLeftVAdj hbi vadj
  { braided := fun u v => by
      have h := Functor.OplaxBraided.braided
        (F := centerLiftFunctor hbi (underlyingAdjOfVRepVAdj vadj)) u v
      have h1 := congrArg (fun k =>
        μ (centerLiftFunctor hbi (underlyingAdjOfVRepVAdj vadj)) u v ≫ k ≫
          μ (centerLiftFunctor hbi (underlyingAdjOfVRepVAdj vadj)) v u) h
      simp only [Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id,
        Functor.Monoidal.μ_δ_assoc] at h1
      exact h1 }

/-- Equation `(eq:MateOf F u to w)` from Lemma 7.2(3):
`(F u ◁ F (L.map u w)) ≫ ε_{F u, F w} = μ^L_{u, [u,w]} ≫ F (ev_{u,w})`. -/
private lemma vMonoidal_leftVAdj_eval_eq (hbi : IsCentralClosedVMonoidal V C)
    {L : EnrichedFunctor V V C}
    (vadj : VAdjunction L (vRepFunctor V C (VMonoidalCategory.vUnit V))) (u w : V) :
    let F := (vhatForgetEquiv V).inverse ⋙ L.forget
    let adj1 := underlyingAdjOfVRepVAdj vadj
    (F.obj u ◁ F.map (L.map u w)) ≫
        (biclosedAdjL hbi adj1 (L.obj u)).counit.app (ForgetEnrichment.of V (L.obj w)) =
      enrichedLaxitor (vhatLeftFunctor V) (vhatLeftAdj V)
          (fun a => F ⋙ tensorLeft (ForgetEnrichment.of V a))
          (biclosedAdjL hbi adj1) L (ForgetEnrichment.of V u) ((ihom u).obj w) ≫
        F.map ((ihom.ev u).app w) := by
  let F := (vhatForgetEquiv V).inverse ⋙ L.forget
  let adj1 := underlyingAdjOfVRepVAdj vadj
  let μL : F.obj u ⊗ F.obj ((ihom u).obj w) ⟶ ForgetEnrichment.of V (L.obj (u ⊗ (ihom u).obj w)) :=
    enrichedLaxitor (vhatLeftFunctor V) (vhatLeftAdj V)
      (fun a => F ⋙ tensorLeft (ForgetEnrichment.of V a))
      (biclosedAdjL hbi adj1) L (ForgetEnrichment.of V u) ((ihom u).obj w)
  apply ((biclosedAdjL hbi adj1 (L.obj u)).homEquiv ((ihom u).obj w)
    (ForgetEnrichment.of V (L.obj w))).injective
  have hL : (biclosedAdjL hbi adj1 (L.obj u)).homEquiv ((ihom u).obj w)
        (ForgetEnrichment.of V (L.obj w))
        ((F.obj u ◁ F.map (L.map u w)) ≫
          (biclosedAdjL hbi adj1 (L.obj u)).counit.app (ForgetEnrichment.of V (L.obj w))) =
      L.map u w := by
    have h := ((biclosedAdjL hbi adj1 (L.obj u)).homEquiv ((ihom u).obj w)
      (ForgetEnrichment.of V (L.obj w))).apply_symm_apply (L.map u w)
    have hc := (biclosedAdjL hbi adj1 (L.obj u)).homEquiv_counit (X := (ihom u).obj w)
      (Y := ForgetEnrichment.of V (L.obj w)) (g := L.map u w)
    exact (congrArg ((biclosedAdjL hbi adj1 (L.obj u)).homEquiv _ _) hc.symm).trans h
  have hR : (biclosedAdjL hbi adj1 (L.obj u)).homEquiv ((ihom u).obj w)
        (ForgetEnrichment.of V (L.obj w)) (μL ≫ F.map ((ihom.ev u).app w)) =
      L.map u w := by
    have hnat := (biclosedAdjL hbi adj1 (L.obj u)).homEquiv_naturality_right
      (X := (ihom u).obj w) (Y := ForgetEnrichment.of V (L.obj (u ⊗ (ihom u).obj w)))
      (Y' := ForgetEnrichment.of V (L.obj w)) μL (F.map ((ihom.ev u).app w))
    rw [hnat]
    have hmate_μ : (biclosedAdjL hbi adj1 (L.obj u)).homEquiv ((ihom u).obj w)
          (ForgetEnrichment.of V (L.obj (u ⊗ (ihom u).obj w))) μL =
        (ihom.coev u).app ((ihom u).obj w) ≫ L.map u (u ⊗ (ihom u).obj w) := by
      have h := ((biclosedAdjL hbi adj1 (L.obj u)).homEquiv ((ihom u).obj w)
        (ForgetEnrichment.of V (L.obj (u ⊗ (ihom u).obj w)))).apply_symm_apply
        (adjUnit (vhatLeftAdj V) u ((ihom u).obj w) ≫ L.map u (u ⊗ (ihom u).obj w))
      exact h.trans (congrArg (· ≫ L.map u _) (adjUnit_vhatLeftAdj u ((ihom u).obj w)))
    rw [hmate_μ]
    -- Unfold right-adjoint action of `biclosedAdjL` on `F.map ((ihom.ev u).app w)`.
    change ((ihom.coev u).app ((ihom u).obj w) ≫ L.map u (u ⊗ (ihom u).obj w)) ≫
        ePostComp (V := V) (L.obj u)
          (curry' ((ihom.ev u).app w) ≫ L.map (u ⊗ (ihom u).obj w) w) = L.map u w
    rw [Category.assoc, map_ePostComp L u (u ⊗ (ihom u).obj w) w (curry' ((ihom.ev u).app w)),
      ← Category.assoc]
    have htri : (ihom.coev u).app ((ihom u).obj w) ≫
          ePostComp (V := V) u (curry' ((ihom.ev u).app w)) = 𝟙 ((ihom u).obj w) := by
      apply uncurry_injective
      rw [uncurry_comp_ePostComp_vhat, uncurry_ihom_coev, uncurry'_curry']
      exact (Category.id_comp _).trans (uncurry_id_eq_ev u w).symm
    exact (congrArg (· ≫ L.map u w) htri).trans (Category.id_comp _)
  exact hL.trans hR.symm

private lemma vMonoidalFunctorOfLeftVAdj_vAssociativity (hbi : IsCentralClosedVMonoidal V C)
    {L : EnrichedFunctor V V C}
    (vadj : VAdjunction L (vRepFunctor V C (VMonoidalCategory.vUnit V))) (u v w : V) :
    let F := (vhatForgetEquiv V).inverse ⋙ L.forget
    let adj1 := underlyingAdjOfVRepVAdj vadj
    F.map (α_ u v w).hom ≫ centerLiftDeltaHom adj1 u (v ⊗ w) ≫
        (F.obj u ◁ centerLiftDeltaHom adj1 v w) =
      centerLiftDeltaHom adj1 (u ⊗ v) w ≫ (centerLiftDeltaHom adj1 u v ▷ F.obj w) ≫
        (α_ (F.obj u) (F.obj v) (F.obj w)).hom := by
  let F := (vhatForgetEquiv V).inverse ⋙ L.forget
  let adj1 := underlyingAdjOfVRepVAdj vadj
  have hass := Functor.OplaxMonoidal.oplax_associativity (centerLiftFunctor hbi adj1) u v w
  have h := congrArg (fun k => k.toCenterHom.f) hass
  -- Unfold `oplax_associativity` on underlying morphisms in `ForgetEnrichment V C`.
  change centerLiftDeltaHom adj1 (u ⊗ v) w ≫ (centerLiftDeltaHom adj1 u v ▷ F.obj w) ≫
      (α_ (F.obj u) (F.obj v) (F.obj w)).hom =
    F.map (α_ u v w).hom ≫ centerLiftDeltaHom adj1 u (v ⊗ w) ≫
      (F.obj u ◁ centerLiftDeltaHom adj1 v w) at h
  exact h.symm

private lemma vMonoidalFunctorOfLeftVAdj_vLeftUnitality (hbi : IsCentralClosedVMonoidal V C)
    {L : EnrichedFunctor V V C}
    (vadj : VAdjunction L (vRepFunctor V C (VMonoidalCategory.vUnit V))) (u : V) :
    let F := (vhatForgetEquiv V).inverse ⋙ L.forget
    let adj1 := underlyingAdjOfVRepVAdj vadj
    centerLiftDeltaHom adj1 (𝟙_ V) u ≫ ((centerLiftEtaIso adj1).hom ▷ F.obj u) ≫
        (λ_ (F.obj u)).hom =
      F.map (λ_ u).hom := by
  let F := (vhatForgetEquiv V).inverse ⋙ L.forget
  let adj1 := underlyingAdjOfVRepVAdj vadj
  have hl := Functor.OplaxMonoidal.oplax_left_unitality (centerLiftFunctor hbi adj1) u
  have h := congrArg (fun k => k.toCenterHom.f) hl
  have hlu : (λ_ ((centerLiftFunctor hbi adj1).obj u)).inv.toCenterHom.f =
      (λ_ (F.obj u)).inv := by
    have hi := congrArg (fun k => k.toCenterHom.f)
      (λ_ ((centerLiftFunctor hbi adj1).obj u)).inv_hom_id
    -- Unfold underlying morphism of `(λ_ _).hom` in `DrinfeldCenter`.
    change (λ_ ((centerLiftFunctor hbi adj1).obj u)).inv.toCenterHom.f ≫
        (λ_ (F.obj u)).hom = 𝟙 (F.obj u) at hi
    exact (cancel_mono (λ_ (F.obj u)).hom).mp (hi.trans (Iso.inv_hom_id (λ_ (F.obj u))).symm)
  rw [hlu] at h
  -- Unfold `oplax_left_unitality` on underlying morphisms in `ForgetEnrichment V C`.
  change (λ_ (F.obj u)).inv = F.map (λ_ u).inv ≫ centerLiftDeltaHom adj1 (𝟙_ V) u ≫
      ((centerLiftEtaIso adj1).hom ▷ F.obj u) at h
  have h1 := congrArg (fun k => F.map (λ_ u).hom ≫ k ≫ (λ_ (F.obj u)).hom) h.symm
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ← F.map_comp_assoc,
    Iso.hom_inv_id, F.map_id, Category.id_comp] at h1
  exact h1

private lemma vMonoidalFunctorOfLeftVAdj_vRightUnitality (hbi : IsCentralClosedVMonoidal V C)
    {L : EnrichedFunctor V V C}
    (vadj : VAdjunction L (vRepFunctor V C (VMonoidalCategory.vUnit V))) (u : V) :
    let F := (vhatForgetEquiv V).inverse ⋙ L.forget
    let adj1 := underlyingAdjOfVRepVAdj vadj
    centerLiftDeltaHom adj1 u (𝟙_ V) ≫ (F.obj u ◁ (centerLiftEtaIso adj1).hom) ≫
        (ρ_ (F.obj u)).hom =
      F.map (ρ_ u).hom := by
  let F := (vhatForgetEquiv V).inverse ⋙ L.forget
  let adj1 := underlyingAdjOfVRepVAdj vadj
  have hr := Functor.OplaxMonoidal.oplax_right_unitality (centerLiftFunctor hbi adj1) u
  have h := congrArg (fun k => k.toCenterHom.f) hr
  have hru : (ρ_ ((centerLiftFunctor hbi adj1).obj u)).inv.toCenterHom.f =
      (ρ_ (F.obj u)).inv := by
    have hi := congrArg (fun k => k.toCenterHom.f)
      (ρ_ ((centerLiftFunctor hbi adj1).obj u)).inv_hom_id
    -- Unfold underlying morphism of `(ρ_ _).hom` in `DrinfeldCenter`.
    change (ρ_ ((centerLiftFunctor hbi adj1).obj u)).inv.toCenterHom.f ≫
        (ρ_ (F.obj u)).hom = 𝟙 (F.obj u) at hi
    exact (cancel_mono (ρ_ (F.obj u)).hom).mp (hi.trans (Iso.inv_hom_id (ρ_ (F.obj u))).symm)
  rw [hru] at h
  -- Unfold `oplax_right_unitality` on underlying morphisms in `ForgetEnrichment V C`.
  change (ρ_ (F.obj u)).inv = F.map (ρ_ u).inv ≫ centerLiftDeltaHom adj1 u (𝟙_ V) ≫
      (F.obj u ◁ (centerLiftEtaIso adj1).hom) at h
  have h1 := congrArg (fun k => F.map (ρ_ u).hom ≫ k ≫ (ρ_ (F.obj u)).hom) h.symm
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ← F.map_comp_assoc,
    Iso.hom_inv_id, F.map_id, Category.id_comp] at h1
  exact h1

private noncomputable def vMonoidalLeftVAdjLaxitor (hbi : IsCentralClosedVMonoidal V C)
    {L : EnrichedFunctor V V C}
    (vadj : VAdjunction L (vRepFunctor V C (VMonoidalCategory.vUnit V))) (s t : V) :
    ((vhatForgetEquiv V).inverse ⋙ L.forget).obj s ⊗
        ((vhatForgetEquiv V).inverse ⋙ L.forget).obj t ⟶
      ((vhatForgetEquiv V).inverse ⋙ L.forget).obj (s ⊗ t) :=
  enrichedLaxitor (vhatLeftFunctor V) (vhatLeftAdj V)
    (fun a => ((vhatForgetEquiv V).inverse ⋙ L.forget) ⋙ tensorLeft (ForgetEnrichment.of V a))
    (biclosedAdjL hbi (underlyingAdjOfVRepVAdj vadj)) L (ForgetEnrichment.of V s) t

private lemma delta_comp_vMonoidalLeftVAdjLaxitor (hbi : IsCentralClosedVMonoidal V C)
    {L : EnrichedFunctor V V C}
    (vadj : VAdjunction L (vRepFunctor V C (VMonoidalCategory.vUnit V))) (s t : V) :
    centerLiftDeltaHom (underlyingAdjOfVRepVAdj vadj) s t ≫
      vMonoidalLeftVAdjLaxitor hbi vadj s t =
      𝟙 (((vhatForgetEquiv V).inverse ⋙ L.forget).obj (s ⊗ t)) :=
  vMonoidal_leftVAdj_delta_comp_laxitor hbi vadj s t

private lemma vMonoidalLeftVAdjLaxitor_comp_delta (hbi : IsCentralClosedVMonoidal V C)
    {L : EnrichedFunctor V V C}
    (vadj : VAdjunction L (vRepFunctor V C (VMonoidalCategory.vUnit V))) (s t : V) :
    vMonoidalLeftVAdjLaxitor hbi vadj s t ≫
      centerLiftDeltaHom (underlyingAdjOfVRepVAdj vadj) s t =
      𝟙 (((vhatForgetEquiv V).inverse ⋙ L.forget).obj s ⊗
        ((vhatForgetEquiv V).inverse ⋙ L.forget).obj t) :=
  vMonoidal_leftVAdj_laxitor_comp_delta hbi vadj s t

private lemma vMonoidal_leftVAdj_laxitor_natural (hbi : IsCentralClosedVMonoidal V C)
    {L : EnrichedFunctor V V C}
    (vadj : VAdjunction L (vRepFunctor V C (VMonoidalCategory.vUnit V)))
    {s₁ s₂ t₁ t₂ : V} (f : s₁ ⟶ s₂) (g : t₁ ⟶ t₂) :
    let F := (vhatForgetEquiv V).inverse ⋙ L.forget
    (F.map f ⊗ₘ F.map g) ≫ vMonoidalLeftVAdjLaxitor hbi vadj s₂ t₂ =
      vMonoidalLeftVAdjLaxitor hbi vadj s₁ t₁ ≫ F.map (f ⊗ₘ g) := by
  let F := (vhatForgetEquiv V).inverse ⋙ L.forget
  let adj1 := underlyingAdjOfVRepVAdj vadj
  have hdn := congrArg (fun k => k.toCenterHom.f)
    (Functor.OplaxMonoidal.δ_natural (centerLiftFunctor hbi adj1) f g)
  -- Unfold `δ_natural` on underlying morphisms in `ForgetEnrichment V C`.
  change centerLiftDeltaHom adj1 s₁ t₁ ≫ (F.map f ⊗ₘ F.map g) =
    F.map (f ⊗ₘ g) ≫ centerLiftDeltaHom adj1 s₂ t₂ at hdn
  have h1 := congrArg (fun k =>
    vMonoidalLeftVAdjLaxitor hbi vadj s₁ t₁ ≫ k ≫ vMonoidalLeftVAdjLaxitor hbi vadj s₂ t₂) hdn
  simp only [Category.assoc] at h1
  rw [delta_comp_vMonoidalLeftVAdjLaxitor hbi vadj s₂ t₂, Category.comp_id,
    ← Category.assoc (vMonoidalLeftVAdjLaxitor hbi vadj s₁ t₁),
    vMonoidalLeftVAdjLaxitor_comp_delta hbi vadj s₁ t₁, Category.id_comp] at h1
  exact h1

private lemma vMonoidal_leftVAdj_laxitor_assoc (hbi : IsCentralClosedVMonoidal V C)
    {L : EnrichedFunctor V V C}
    (vadj : VAdjunction L (vRepFunctor V C (VMonoidalCategory.vUnit V))) (r s t : V) :
    let F := (vhatForgetEquiv V).inverse ⋙ L.forget
    (vMonoidalLeftVAdjLaxitor hbi vadj r s ▷ F.obj t) ≫
        vMonoidalLeftVAdjLaxitor hbi vadj (r ⊗ s) t ≫ F.map (α_ r s t).hom =
      (α_ (F.obj r) (F.obj s) (F.obj t)).hom ≫
        (F.obj r ◁ vMonoidalLeftVAdjLaxitor hbi vadj s t) ≫
        vMonoidalLeftVAdjLaxitor hbi vadj r (s ⊗ t) := by
  let F := (vhatForgetEquiv V).inverse ⋙ L.forget
  let adj1 := underlyingAdjOfVRepVAdj vadj
  let := centerLiftFunctorMonoidalOfLeftVAdj hbi vadj
  have ha := Functor.LaxMonoidal.associativity (centerLiftFunctor hbi adj1) r s t
  have h := congrArg (fun k => k.toCenterHom.f) ha
  have hμ_eq : ∀ a b : V,
      (Functor.LaxMonoidal.μ (centerLiftFunctor hbi adj1) a b).toCenterHom.f =
        vMonoidalLeftVAdjLaxitor hbi vadj a b :=
    fun a b => by
      have hdm := congrArg (fun k => k.toCenterHom.f)
        (Functor.Monoidal.δ_μ (centerLiftFunctor hbi adj1) a b)
      -- Unfold `δ_μ` on underlying morphisms in `ForgetEnrichment V C`.
      change centerLiftDeltaHom adj1 a b ≫
          (Functor.LaxMonoidal.μ (centerLiftFunctor hbi adj1) a b).toCenterHom.f =
        𝟙 (F.obj (a ⊗ b)) at hdm
      have h1 := congrArg (vMonoidalLeftVAdjLaxitor hbi vadj a b ≫ ·) hdm
      exact (Category.id_comp _).symm.trans <|
        (congrArg (· ≫ _) (vMonoidal_leftVAdj_laxitor_comp_delta hbi vadj a b).symm).trans <|
        (Category.assoc _ _ _).trans <| h1.trans (Category.comp_id _)
  -- Unfold `LaxMonoidal.associativity` on underlying morphisms in `ForgetEnrichment V C`.
  change ((Functor.LaxMonoidal.μ (centerLiftFunctor hbi adj1) r s).toCenterHom.f ▷ F.obj t) ≫
      (Functor.LaxMonoidal.μ (centerLiftFunctor hbi adj1) (r ⊗ s) t).toCenterHom.f ≫
      F.map (α_ r s t).hom =
    (α_ (F.obj r) (F.obj s) (F.obj t)).hom ≫
      (F.obj r ◁ (Functor.LaxMonoidal.μ (centerLiftFunctor hbi adj1) s t).toCenterHom.f) ≫
      (Functor.LaxMonoidal.μ (centerLiftFunctor hbi adj1) r (s ⊗ t)).toCenterHom.f at h
  rw [hμ_eq, hμ_eq, hμ_eq, hμ_eq] at h
  exact h

private lemma vMonoidal_leftVAdj_laxitor_braid (hbi : IsCentralClosedVMonoidal V C)
    {L : EnrichedFunctor V V C}
    (vadj : VAdjunction L (vRepFunctor V C (VMonoidalCategory.vUnit V))) (s t : V) :
    let F := (vhatForgetEquiv V).inverse ⋙ L.forget
    let adj1 := underlyingAdjOfVRepVAdj vadj
    vMonoidalLeftVAdjLaxitor hbi vadj s t ≫ F.map (β_ s t).hom =
      (centerHalfBraiding hbi adj1 t (F.obj s)).hom ≫ vMonoidalLeftVAdjLaxitor hbi vadj t s := by
  let F := (vhatForgetEquiv V).inverse ⋙ L.forget
  let adj1 := underlyingAdjOfVRepVAdj vadj
  have hb := congrArg (fun k => k.toCenterHom.f)
    (Functor.OplaxBraided.braided (F := centerLiftFunctor hbi adj1) s t)
  -- Unfold `OplaxBraided.braided` on underlying morphisms in `ForgetEnrichment V C`.
  change F.map (β_ s t).hom ≫ centerLiftDeltaHom adj1 t s =
    centerLiftDeltaHom adj1 s t ≫ (β_ ((centerLiftFunctor hbi adj1).obj s)
      ((centerLiftFunctor hbi adj1).obj t)).hom.toCenterHom.f at hb
  rw [DrinfeldCenter.braiding_hom_f] at hb
  -- Unfold half-braiding of `(centerLiftFunctor hbi adj1).obj t` as `centerHalfBraiding`.
  change F.map (β_ s t).hom ≫ centerLiftDeltaHom adj1 t s =
    centerLiftDeltaHom adj1 s t ≫ (centerHalfBraiding hbi adj1 t (F.obj s)).hom at hb
  have h := congrArg (fun k =>
    vMonoidalLeftVAdjLaxitor hbi vadj s t ≫ k ≫ vMonoidalLeftVAdjLaxitor hbi vadj t s) hb
  simp only [Category.assoc] at h
  rw [delta_comp_vMonoidalLeftVAdjLaxitor hbi vadj t s, Category.comp_id,
    ← Category.assoc (vMonoidalLeftVAdjLaxitor hbi vadj s t),
    vMonoidalLeftVAdjLaxitor_comp_delta hbi vadj s t, Category.id_comp] at h
  exact h

private lemma biclosedAdjL_homEquiv_symm_ePostComp (hbi : IsCentralClosedVMonoidal V C)
    {L : EnrichedFunctor V V C}
    (vadj : VAdjunction L (vRepFunctor V C (VMonoidalCategory.vUnit V)))
    {a b c : C} {z : V} (g : z ⟶ (a ⟶[V] b))
    (k : ForgetEnrichment.of V b ⟶ ForgetEnrichment.of V c) :
    let adj1 := underlyingAdjOfVRepVAdj vadj
    ((biclosedAdjL hbi adj1 a).homEquiv z (ForgetEnrichment.of V c)).symm
        (g ≫ ePostComp (V := V) a (homToOf k)) =
      ((biclosedAdjL hbi adj1 a).homEquiv z (ForgetEnrichment.of V b)).symm g ≫ k := by
  let adj1 := underlyingAdjOfVRepVAdj vadj
  apply ((biclosedAdjL hbi adj1 a).homEquiv z (ForgetEnrichment.of V c)).injective
  have h1 := ((biclosedAdjL hbi adj1 a).homEquiv z
    (ForgetEnrichment.of V c)).apply_symm_apply (g ≫ ePostComp (V := V) a (homToOf k))
  have h2 := (biclosedAdjL hbi adj1 a).homEquiv_naturality_right
    (((biclosedAdjL hbi adj1 a).homEquiv z (ForgetEnrichment.of V b)).symm g) k
  have h3 := ((biclosedAdjL hbi adj1 a).homEquiv z
    (ForgetEnrichment.of V b)).apply_symm_apply g
  exact h1.trans ((congrArg (· ≫ ePostComp (V := V) a (homToOf k)) h3.symm).trans h2.symm)

private lemma biclosedAdjL_homEquiv_symm_ePreComp (hbi : IsCentralClosedVMonoidal V C)
    {L : EnrichedFunctor V V C}
    (vadj : VAdjunction L (vRepFunctor V C (VMonoidalCategory.vUnit V)))
    {a₁ a₂ b : C} {z : V} (g : z ⟶ (a₂ ⟶[V] b))
    (k : ForgetEnrichment.of V a₁ ⟶ ForgetEnrichment.of V a₂) :
    let F := (vhatForgetEquiv V).inverse ⋙ L.forget
    let adj1 := underlyingAdjOfVRepVAdj vadj
    ((biclosedAdjL hbi adj1 a₁).homEquiv z (ForgetEnrichment.of V b)).symm
        (g ≫ ePreComp (V := V) (homToOf k) b) =
      (k ▷ F.obj z) ≫
        ((biclosedAdjL hbi adj1 a₂).homEquiv z (ForgetEnrichment.of V b)).symm g := by
  dsimp only
  let F := (vhatForgetEquiv V).inverse ⋙ L.forget
  let adj1 := underlyingAdjOfVRepVAdj vadj
  apply ((biclosedAdjL hbi adj1 a₁).homEquiv z (ForgetEnrichment.of V b)).injective
  have hL : (biclosedAdjL hbi adj1 a₁).homEquiv z (ForgetEnrichment.of V b)
        (((biclosedAdjL hbi adj1 a₁).homEquiv z (ForgetEnrichment.of V b)).symm
          (g ≫ ePreComp (V := V) (homToOf k) b)) =
      g ≫ ePreComp (V := V) (homToOf k) b :=
    ((biclosedAdjL hbi adj1 a₁).homEquiv z (ForgetEnrichment.of V b)).apply_symm_apply _
  have hSymmEq : ((biclosedAdjL hbi adj1 a₂).homEquiv z (ForgetEnrichment.of V b)).symm g =
      (ForgetEnrichment.of V a₂ ◁ F.map g) ≫
        (biclosedAdjL hbi adj1 a₂).counit.app (ForgetEnrichment.of V b) :=
    (biclosedAdjL hbi adj1 a₂).homEquiv_counit (X := z) (Y := ForgetEnrichment.of V b) (g := g)
  refine hL.trans ?_
  have hRHS := congrArg (fun m => (biclosedAdjL hbi adj1 a₁).homEquiv z (ForgetEnrichment.of V b)
      ((k ▷ F.obj z) ≫ m)) hSymmEq
  refine Eq.trans ?_ hRHS.symm
  have h1 : (biclosedAdjL hbi adj1 a₁).homEquiv z (ForgetEnrichment.of V b)
        ((k ▷ F.obj z) ≫ (ForgetEnrichment.of V a₂ ◁ F.map g) ≫
          (biclosedAdjL hbi adj1 a₂).counit.app (ForgetEnrichment.of V b)) =
      (biclosedAdjL hbi adj1 a₁).homEquiv z (ForgetEnrichment.of V b)
        ((ForgetEnrichment.of V a₁ ◁ F.map g) ≫
          ((k ▷ F.obj (a₂ ⟶[V] b)) ≫
            (biclosedAdjL hbi adj1 a₂).counit.app (ForgetEnrichment.of V b))) :=
    congrArg ((biclosedAdjL hbi adj1 a₁).homEquiv z (ForgetEnrichment.of V b)) <|
      (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ (biclosedAdjL hbi adj1 a₂).counit.app (ForgetEnrichment.of V b))
        (whisker_exchange k (F.map g)).symm).trans (Category.assoc _ _ _)
  refine Eq.trans ?_ h1.symm
  let εa₂ : ForgetEnrichment.of V a₂ ⊗ F.obj (a₂ ⟶[V] b) ⟶ ForgetEnrichment.of V b :=
    (biclosedAdjL hbi adj1 a₂).counit.app (ForgetEnrichment.of V b)
  have hnatL := (biclosedAdjL hbi adj1 a₁).homEquiv_naturality_left
    (X := a₂ ⟶[V] b) (X' := z) (Y := ForgetEnrichment.of V b) g
    ((k ▷ F.obj (a₂ ⟶[V] b)) ≫ εa₂)
  have hu := (biclosedAdjL hbi adj1 a₁).homEquiv_unit
    (X := a₂ ⟶[V] b) (Y := ForgetEnrichment.of V b)
    ((k ▷ F.obj (a₂ ⟶[V] b)) ≫ εa₂)
  rw [biclosed_adjL_unit_app] at hu
  have hc : bAdjLUnit hbi adj1 a₁ (a₂ ⟶[V] b) ≫
        ePostComp (V := V) a₁ (homToOf ((k ▷ F.obj (a₂ ⟶[V] b)) ≫ εa₂)) =
      ePreComp (V := V) (homToOf k) b := by
    rw [← ePostComp_homToOf_comp, ← Category.assoc,
      bAdjLUnit_ePostComp_whiskerRight hbi adj1 k (a₂ ⟶[V] b),
      Category.assoc, ePreComp_ePostComp, ← Category.assoc]
    have htri := (biclosedAdjL hbi adj1 a₂).right_triangle_components (ForgetEnrichment.of V b)
    rw [biclosed_adjL_unit_app] at htri
    -- Unfold right-adjoint action of `biclosedAdjL hbi adj1 a₂` on `εa₂`.
    change bAdjLUnit hbi adj1 a₂ (a₂ ⟶[V] b) ≫ ePostComp (V := V) a₂ (homToOf εa₂) =
      𝟙 (a₂ ⟶[V] b) at htri
    -- Match the left factor of the goal with `htri`.
    change (bAdjLUnit hbi adj1 a₂ (a₂ ⟶[V] b) ≫
        ePostComp (V := V) a₂ (homToOf εa₂)) ≫ ePreComp (V := V) (homToOf k) b = _
    rw [htri, Category.id_comp]
  exact ((congrArg (g ≫ ·) hc.symm).trans (congrArg (g ≫ ·) hu.symm)).trans hnatL.symm

private lemma vMonoidalFunctorOfLeftVAdj_vTensorIso_natural_rhs_push
    (hbi : IsCentralClosedVMonoidal V C) {L : EnrichedFunctor V V C}
    (vadj : VAdjunction L (vRepFunctor V C (VMonoidalCategory.vUnit V))) (u v w x : V) :
    let F := (vhatForgetEquiv V).inverse ⋙ L.forget
    let adj1 := underlyingAdjOfVRepVAdj vadj
    let A := (ihom u).obj w
    let B := (ihom v).obj x
    let εuw : F.obj u ⊗ F.obj (L.obj u ⟶[V] L.obj w) ⟶ F.obj w :=
      (biclosedAdjL hbi adj1 (L.obj u)).counit.app (ForgetEnrichment.of V (L.obj w))
    let εvx : F.obj v ⊗ F.obj (L.obj v ⟶[V] L.obj x) ⟶ F.obj x :=
      (biclosedAdjL hbi adj1 (L.obj v)).counit.app (ForgetEnrichment.of V (L.obj x))
    (centerLiftDeltaHom adj1 u v ▷ F.obj (A ⊗ B)) ≫
      ((F.obj u ⊗ F.obj v) ◁ F.map (L.map u w ⊗ₘ L.map v x)) ≫
      ((F.obj u ⊗ F.obj v) ◁ centerLiftDeltaHom adj1 (L.obj u ⟶[V] L.obj w)
        (L.obj v ⟶[V] L.obj x)) ≫
      (α_ (F.obj u ⊗ F.obj v) (F.obj (L.obj u ⟶[V] L.obj w))
        (F.obj (L.obj v ⟶[V] L.obj x))).inv ≫
      (((α_ (F.obj u) (F.obj v) (F.obj (L.obj u ⟶[V] L.obj w))).hom ≫
        (F.obj u ◁ (centerHalfBraiding hbi adj1 (L.obj u ⟶[V] L.obj w) (F.obj v)).hom) ≫
        (α_ (F.obj u) (F.obj (L.obj u ⟶[V] L.obj w)) (F.obj v)).inv) ▷
          F.obj (L.obj v ⟶[V] L.obj x)) ≫
      (α_ (F.obj u ⊗ F.obj (L.obj u ⟶[V] L.obj w)) (F.obj v)
        (F.obj (L.obj v ⟶[V] L.obj x))).hom ≫
      (εuw ⊗ₘ εvx) =
    (centerLiftDeltaHom adj1 u v ⊗ₘ centerLiftDeltaHom adj1 A B) ≫
      (α_ (F.obj u ⊗ F.obj v) (F.obj A) (F.obj B)).inv ≫
      (((α_ (F.obj u) (F.obj v) (F.obj A)).hom ≫
        (F.obj u ◁ (centerHalfBraiding hbi adj1 A (F.obj v)).hom) ≫
        (α_ (F.obj u) (F.obj A) (F.obj v)).inv) ▷ F.obj B) ≫
      (α_ (F.obj u ⊗ F.obj A) (F.obj v) (F.obj B)).hom ≫
      ((vMonoidalLeftVAdjLaxitor hbi vadj u A ≫ F.map ((ihom.ev u).app w)) ⊗ₘ
        (vMonoidalLeftVAdjLaxitor hbi vadj v B ≫ F.map ((ihom.ev v).app x))) := by
  dsimp only
  let F := (vhatForgetEquiv V).inverse ⋙ L.forget
  let adj1 := underlyingAdjOfVRepVAdj vadj
  let A := (ihom u).obj w
  let B := (ihom v).obj x
  let εuw : F.obj u ⊗ F.obj (L.obj u ⟶[V] L.obj w) ⟶ F.obj w :=
    (biclosedAdjL hbi adj1 (L.obj u)).counit.app (ForgetEnrichment.of V (L.obj w))
  let εvx : F.obj v ⊗ F.obj (L.obj v ⟶[V] L.obj x) ⟶ F.obj x :=
    (biclosedAdjL hbi adj1 (L.obj v)).counit.app (ForgetEnrichment.of V (L.obj x))
  have hdn := congrArg (fun k => k.toCenterHom.f)
    (Functor.OplaxMonoidal.δ_natural (centerLiftFunctor hbi adj1) (L.map u w) (L.map v x)).symm
  -- Unfold `δ_natural` on underlying morphisms in `ForgetEnrichment V C`.
  change F.map (L.map u w ⊗ₘ L.map v x) ≫
      centerLiftDeltaHom adj1 (L.obj u ⟶[V] L.obj w) (L.obj v ⟶[V] L.obj x) =
    centerLiftDeltaHom adj1 A B ≫ (F.map (L.map u w) ⊗ₘ F.map (L.map v x)) at hdn
  rw [← whiskerLeft_comp_assoc, hdn, whiskerLeft_comp_assoc, ← tensorHom_def_assoc]
  have hnat_hb : (F.obj v ◁ F.map (L.map u w)) ≫
        (centerHalfBraiding hbi adj1 (L.obj u ⟶[V] L.obj w) (F.obj v)).hom =
      (centerHalfBraiding hbi adj1 A (F.obj v)).hom ≫
        (F.map (L.map u w) ▷ F.obj v) := by
    have hc := ((centerLiftFunctor hbi adj1).map (L.map u w)).toCenterHom.comm (F.obj v)
    -- Unfold half-braiding commutativity for `(centerLiftFunctor hbi adj1).map (L.map u w)`.
    change (F.map (L.map u w) ▷ F.obj v) ≫
        (centerHalfBraiding hbi adj1 (L.obj u ⟶[V] L.obj w) (F.obj v)).inv =
      (centerHalfBraiding hbi adj1 A (F.obj v)).inv ≫ (F.obj v ◁ F.map (L.map u w)) at hc
    rw [Iso.comp_inv_eq, Category.assoc] at hc
    exact ((Iso.inv_comp_eq _).mp hc.symm)
  have hstep :
      (((F.obj u ⊗ F.obj v) ◁ F.map (L.map u w)) ⊗ₘ F.map (L.map v x)) ≫
        (((α_ (F.obj u) (F.obj v) (F.obj (L.obj u ⟶[V] L.obj w))).hom ≫
          (F.obj u ◁ (centerHalfBraiding hbi adj1 (L.obj u ⟶[V] L.obj w) (F.obj v)).hom) ≫
          (α_ (F.obj u) (F.obj (L.obj u ⟶[V] L.obj w)) (F.obj v)).inv) ▷
            F.obj (L.obj v ⟶[V] L.obj x)) ≫
        (α_ (F.obj u ⊗ F.obj (L.obj u ⟶[V] L.obj w)) (F.obj v)
          (F.obj (L.obj v ⟶[V] L.obj x))).hom ≫ (εuw ⊗ₘ εvx) =
      (((α_ (F.obj u) (F.obj v) (F.obj A)).hom ≫
        (F.obj u ◁ (centerHalfBraiding hbi adj1 A (F.obj v)).hom) ≫
        (α_ (F.obj u) (F.obj A) (F.obj v)).inv) ▷ F.obj B) ≫
        (α_ (F.obj u ⊗ F.obj A) (F.obj v) (F.obj B)).hom ≫
        (((F.obj u ◁ F.map (L.map u w)) ≫ εuw) ⊗ₘ ((F.obj v ◁ F.map (L.map v x)) ≫ εvx)) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id,
      associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, hnat_hb,
      whiskerLeft_comp_assoc, associator_inv_naturality_middle,
      ← Category.assoc (F.obj u ◁ _), ← Category.assoc (α_ _ _ _).hom,
      ← Category.comp_id (F.map (L.map v x)), ← tensorHom_comp_tensorHom_assoc,
      tensorHom_id, tensorHom_def_assoc _ (F.map (L.map v x)), whisker_exchange_assoc,
      associator_naturality_right_assoc, associator_naturality_left_assoc,
      ← tensorHom_def_assoc, tensorHom_comp_tensorHom, Category.comp_id]
    rfl
  have hmv : ((F.obj u ⊗ F.obj v) ◁ (F.map (L.map u w) ⊗ₘ F.map (L.map v x))) ≫
        (α_ (F.obj u ⊗ F.obj v) (F.obj (L.obj u ⟶[V] L.obj w))
          (F.obj (L.obj v ⟶[V] L.obj x))).inv =
      (α_ (F.obj u ⊗ F.obj v) (F.obj A) (F.obj B)).inv ≫
        (((F.obj u ⊗ F.obj v) ◁ F.map (L.map u w)) ⊗ₘ F.map (L.map v x)) := by
    rw [← id_tensorHom (F.obj u ⊗ F.obj v), associator_inv_naturality, id_tensorHom]
    rfl
  have hEval_uw : (F.obj u ◁ F.map (L.map u w)) ≫ εuw =
      vMonoidalLeftVAdjLaxitor hbi vadj u A ≫ F.map ((ihom.ev u).app w) :=
    vMonoidal_leftVAdj_eval_eq hbi vadj u w
  have hEval_vx : (F.obj v ◁ F.map (L.map v x)) ≫ εvx =
      vMonoidalLeftVAdjLaxitor hbi vadj v B ≫ F.map ((ihom.ev v).app x) :=
    vMonoidal_leftVAdj_eval_eq hbi vadj v x
  rw [reassoc_of% hmv, hstep, hEval_uw, hEval_vx]

private lemma vMonoidalFunctorOfLeftVAdj_vTensorIso_natural_lhs_end
    (hbi : IsCentralClosedVMonoidal V C) {L : EnrichedFunctor V V C}
    (vadj : VAdjunction L (vRepFunctor V C (VMonoidalCategory.vUnit V))) (u v w x : V) :
    let F := (vhatForgetEquiv V).inverse ⋙ L.forget
    let adj1 := underlyingAdjOfVRepVAdj vadj
    let uv := u ⊗ v
    let A := (ihom u).obj w
    let B := (ihom v).obj x
    (vMonoidalLeftVAdjLaxitor hbi vadj u v ▷ F.obj (A ⊗ B)) ≫
      vMonoidalLeftVAdjLaxitor hbi vadj uv (A ⊗ B) ≫
      F.map ((α_ (u ⊗ v) A B).inv ≫
        (((α_ u v A).hom ≫ (u ◁ (β_ v A).hom) ≫ (α_ u A v).inv ≫
          ((ihom.ev u).app w ▷ v)) ▷ B) ≫
        (α_ w v B).hom ≫ (w ◁ (ihom.ev v).app x)) ≫ centerLiftDeltaHom adj1 w x =
    ((F.obj u ⊗ F.obj v) ◁ centerLiftDeltaHom adj1 A B) ≫
      (α_ (F.obj u ⊗ F.obj v) (F.obj A) (F.obj B)).inv ≫
      (((α_ (F.obj u) (F.obj v) (F.obj A)).hom ≫
        (F.obj u ◁ (centerHalfBraiding hbi adj1 A (F.obj v)).hom) ≫
        (α_ (F.obj u) (F.obj A) (F.obj v)).inv) ▷ F.obj B) ≫
      (α_ (F.obj u ⊗ F.obj A) (F.obj v) (F.obj B)).hom ≫
      ((vMonoidalLeftVAdjLaxitor hbi vadj u A ≫ F.map ((ihom.ev u).app w)) ⊗ₘ
        (vMonoidalLeftVAdjLaxitor hbi vadj v B ≫ F.map ((ihom.ev v).app x))) := by
  let F := (vhatForgetEquiv V).inverse ⋙ L.forget
  let adj1 := underlyingAdjOfVRepVAdj vadj
  let uv := u ⊗ v
  let A := (ihom u).obj w
  let B := (ihom v).obj x
  let μ := vMonoidalLeftVAdjLaxitor hbi vadj
  have hνμ (s t : V) : centerLiftDeltaHom adj1 s t ≫ μ s t = 𝟙 (F.obj (s ⊗ t)) :=
    vMonoidal_leftVAdj_delta_comp_laxitor hbi vadj s t
  have hμν (s t : V) : μ s t ≫ centerLiftDeltaHom adj1 s t = 𝟙 (F.obj s ⊗ F.obj t) :=
    vMonoidal_leftVAdj_laxitor_comp_delta hbi vadj s t
  have hμ_nat {s₁ s₂ t₁ t₂ : V} (f : s₁ ⟶ s₂) (g : t₁ ⟶ t₂) :
      (F.map f ⊗ₘ F.map g) ≫ μ s₂ t₂ = μ s₁ t₁ ≫ F.map (f ⊗ₘ g) :=
    vMonoidal_leftVAdj_laxitor_natural hbi vadj f g
  have hμ_assoc (r s t : V) :
      (μ r s ▷ F.obj t) ≫ μ (r ⊗ s) t ≫ F.map (α_ r s t).hom =
        (α_ (F.obj r) (F.obj s) (F.obj t)).hom ≫ (F.obj r ◁ μ s t) ≫ μ r (s ⊗ t) :=
    vMonoidal_leftVAdj_laxitor_assoc hbi vadj r s t
  have hμ_braid (s t : V) :
      μ s t ≫ F.map (β_ s t).hom = (centerHalfBraiding hbi adj1 t (F.obj s)).hom ≫ μ t s :=
    vMonoidal_leftVAdj_laxitor_braid hbi vadj s t
  have : IsIso (μ w x) := ⟨⟨centerLiftDeltaHom adj1 w x, hμν w x, hνμ w x⟩⟩
  have : IsIso (μ A B) := ⟨⟨centerLiftDeltaHom adj1 A B, hμν A B, hνμ A B⟩⟩
  rw [← cancel_mono (μ w x), Category.assoc, Category.assoc, Category.assoc, hνμ]
  dsimp only [Functor.id_obj]
  rw [Category.comp_id]
  rw [← cancel_epi ((F.obj u ⊗ F.obj v) ◁ μ A B)]
  simp only [Category.assoc]
  rw [← whiskerLeft_comp_assoc, hμν, whiskerLeft_id, Category.id_comp]
  have h1 : ((F.obj u ⊗ F.obj v) ◁ μ A B) ≫ (μ u v ▷ F.obj (A ⊗ B)) =
      (μ u v ▷ (F.obj A ⊗ F.obj B)) ≫ (F.obj uv ◁ μ A B) := by
    rw [← whisker_exchange]
  rw [← Category.assoc ((F.obj u ⊗ F.obj v) ◁ μ A B), h1, Category.assoc]
  have h2 : (F.obj uv ◁ μ A B) ≫ μ uv (A ⊗ B) =
      (α_ (F.obj uv) (F.obj A) (F.obj B)).inv ≫ (μ uv A ▷ F.obj B) ≫ μ (uv ⊗ A) B ≫
        F.map (α_ uv A B).hom := by
    rw [Iso.eq_inv_comp]
    exact (hμ_assoc uv A B).symm
  rw [reassoc_of% h2, ← F.map_comp, Iso.hom_inv_id_assoc]
  rw [associator_inv_naturality_left_assoc]
  have h3 : (μ u v ▷ F.obj A) ≫ μ uv A ≫ F.map (α_ u v A).hom =
      (α_ (F.obj u) (F.obj v) (F.obj A)).hom ≫ (F.obj u ◁ μ v A) ≫ μ u (v ⊗ A) :=
    hμ_assoc u v A
  rw [F.map_comp, F.map_comp]
  have h4 : ((μ u v ▷ F.obj A) ≫ μ uv A) ▷ F.obj B ≫ μ (uv ⊗ A) B ≫
        F.map (((α_ u v A).hom ≫ (u ◁ (β_ v A).hom) ≫ (α_ u A v).inv ≫
          ((ihom.ev u).app w ▷ v)) ▷ B) =
      (((μ u v ▷ F.obj A) ≫ μ uv A ≫ F.map (α_ u v A).hom ≫
          F.map (u ◁ (β_ v A).hom) ≫ F.map (α_ u A v).inv ≫
          F.map ((ihom.ev u).app w ▷ v)) ▷ F.obj B) ≫ μ (w ⊗ v) B := by
    rw [← tensorHom_id _ B, ← hμ_nat _ (𝟙 B), F.map_id B, tensorHom_id,
      ← comp_whiskerRight_assoc, F.map_comp, F.map_comp, F.map_comp]
    simp only [Category.assoc]
    rfl
  rw [← comp_whiskerRight_assoc, reassoc_of% h4]
  have h5 : (μ u v ▷ F.obj A) ≫ μ uv A ≫ F.map (α_ u v A).hom ≫
        F.map (u ◁ (β_ v A).hom) ≫ F.map (α_ u A v).inv ≫
        F.map ((ihom.ev u).app w ▷ v) =
      (α_ (F.obj u) (F.obj v) (F.obj A)).hom ≫
        (F.obj u ◁ (centerHalfBraiding hbi adj1 A (F.obj v)).hom) ≫
        (α_ (F.obj u) (F.obj A) (F.obj v)).inv ≫
        ((μ u A ≫ F.map ((ihom.ev u).app w)) ▷ F.obj v) ≫ μ w v := by
    rw [reassoc_of% h3, ← id_tensorHom u, ← reassoc_of% (hμ_nat (𝟙 u) (β_ v A).hom),
      F.map_id u, id_tensorHom, ← whiskerLeft_comp_assoc, hμ_braid v A,
      whiskerLeft_comp_assoc]
    have h6 : (F.obj u ◁ μ A v) ≫ μ u (A ⊗ v) ≫ F.map (α_ u A v).inv =
        (α_ (F.obj u) (F.obj A) (F.obj v)).inv ≫ (μ u A ▷ F.obj v) ≫ μ (u ⊗ A) v := by
      rw [Iso.eq_inv_comp]
      have ha := congrArg (· ≫ F.map (α_ u A v).inv) (hμ_assoc u A v).symm
      simp only [Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id] at ha
      rw [Category.comp_id] at ha
      exact ha
    have hev : μ (u ⊗ A) v ≫ F.map ((ihom.ev u).app w ⊗ₘ 𝟙 v) =
        (F.map ((ihom.ev u).app w) ⊗ₘ F.map (𝟙 v)) ≫ μ w v :=
      (hμ_nat ((ihom.ev u).app w) (𝟙 v)).symm
    rw [reassoc_of% h6, ← tensorHom_id _ v, hev, F.map_id v, tensorHom_id,
      ← comp_whiskerRight_assoc]
  rw [h5]
  simp only [comp_whiskerRight, Category.assoc]
  have hlast : μ w (v ⊗ B) ≫ F.map (𝟙 w ⊗ₘ (ihom.ev v).app x) =
      (F.map (𝟙 w) ⊗ₘ F.map ((ihom.ev v).app x)) ≫ μ w x :=
    (hμ_nat (𝟙 w) ((ihom.ev v).app x)).symm
  rw [reassoc_of% (hμ_assoc w v B), ← id_tensorHom w, hlast,
    F.map_id w, id_tensorHom, ← whiskerLeft_comp_assoc]
  let evuw : F.obj (u ⊗ A) ⟶ F.obj w := F.map ((ihom.ev u).app w)
  -- Introduce local abbreviation `evuw` to align whiskering terms for associator naturality.
  change _ ≫ _ ≫ _ ≫ _ ≫ (μ u A ▷ F.obj v ▷ F.obj B) ≫ (evuw ▷ F.obj v ▷ F.obj B) ≫ _ =
    _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ ((μ u A ≫ evuw) ⊗ₘ _) ≫ _
  rw [associator_naturality_left_assoc, associator_naturality_left_assoc,
    ← tensorHom_def_assoc evuw, ← tensorHom_id (μ u A),
    tensorHom_comp_tensorHom_assoc, Category.id_comp]

private lemma vMonoidalFunctorOfLeftVAdj_vTensorIso_natural (hbi : IsCentralClosedVMonoidal V C)
    {L : EnrichedFunctor V V C}
    (vadj : VAdjunction L (vRepFunctor V C (VMonoidalCategory.vUnit V))) (u v w x : V) :
    let adj1 := underlyingAdjOfVRepVAdj vadj
    vhatTensorHom u w v x ≫ L.map (u ⊗ v) (w ⊗ x) ≫
        ePostComp (V := V) (L.obj (u ⊗ v))
          (homToOf (a := L.obj (w ⊗ x))
            (b := VMonoidalCategory.vTensorObj V (L.obj w) (L.obj x))
            (centerLiftDeltaHom adj1 w x)) =
      (L.map u w ⊗ₘ L.map v x) ≫
        VMonoidalCategory.vTensorHom (L.obj u) (L.obj w) (L.obj v) (L.obj x) ≫
        ePreComp (V := V)
          (homToOf (a := L.obj (u ⊗ v))
            (b := VMonoidalCategory.vTensorObj V (L.obj u) (L.obj v))
            (centerLiftDeltaHom adj1 u v))
          (VMonoidalCategory.vTensorObj V (L.obj w) (L.obj x)) := by
  let F := (vhatForgetEquiv V).inverse ⋙ L.forget
  let adj1 := underlyingAdjOfVRepVAdj vadj
  let uv := u ⊗ v
  let wx := w ⊗ x
  let A := (ihom u).obj w
  let B := (ihom v).obj x
  let εuw : F.obj u ⊗ F.obj (L.obj u ⟶[V] L.obj w) ⟶ F.obj w :=
    (biclosedAdjL hbi adj1 (L.obj u)).counit.app (ForgetEnrichment.of V (L.obj w))
  let εvx : F.obj v ⊗ F.obj (L.obj v ⟶[V] L.obj x) ⟶ F.obj x :=
    (biclosedAdjL hbi adj1 (L.obj v)).counit.app (ForgetEnrichment.of V (L.obj x))
  let μ := vMonoidalLeftVAdjLaxitor hbi vadj
  have hνμ (s t : V) : centerLiftDeltaHom adj1 s t ≫ μ s t = 𝟙 (F.obj (s ⊗ t)) :=
    vMonoidal_leftVAdj_delta_comp_laxitor hbi vadj s t
  have hμν (s t : V) : μ s t ≫ centerLiftDeltaHom adj1 s t = 𝟙 (F.obj s ⊗ F.obj t) :=
    vMonoidal_leftVAdj_laxitor_comp_delta hbi vadj s t
  apply ((biclosedAdjL hbi adj1 (L.obj uv)).homEquiv (A ⊗ B)
    (ForgetEnrichment.of V
      (VMonoidalCategory.vTensorObj V (L.obj w) (L.obj x)))).symm.injective
  have hnat_symm : ∀ {a b : C} {z₁ z₂ : V} (f : z₁ ⟶ z₂) (g : z₂ ⟶ (a ⟶[V] b)),
      ((biclosedAdjL hbi adj1 a).homEquiv z₁ (ForgetEnrichment.of V b)).symm (f ≫ g) =
        (ForgetEnrichment.of V a ◁ F.map f) ≫
          ((biclosedAdjL hbi adj1 a).homEquiv z₂ (ForgetEnrichment.of V b)).symm g :=
    fun f g => Adjunction.homEquiv_naturality_left_symm _ _ _
  have hLHS_rew : ((biclosedAdjL hbi adj1 (L.obj uv)).homEquiv (A ⊗ B)
        (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V (L.obj w) (L.obj x)))).symm
        (vhatTensorHom u w v x ≫ L.map uv wx ≫ ePostComp (V := V) (L.obj uv)
          (homToOf (a := L.obj wx) (b := VMonoidalCategory.vTensorObj V (L.obj w) (L.obj x))
            (centerLiftDeltaHom adj1 w x))) =
      (F.obj uv ◁ F.map (vhatTensorHom u w v x)) ≫
        μ uv ((ihom uv).obj wx) ≫ F.map ((ihom.ev uv).app wx) ≫ centerLiftDeltaHom adj1 w x := by
    have h1 := congrArg (((biclosedAdjL hbi adj1 (L.obj uv)).homEquiv (A ⊗ B)
        (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V (L.obj w) (L.obj x)))).symm)
      (Category.assoc (vhatTensorHom u w v x) (L.map uv wx)
        (ePostComp (V := V) (L.obj uv)
          (homToOf (a := L.obj wx) (b := VMonoidalCategory.vTensorObj V (L.obj w) (L.obj x))
            (centerLiftDeltaHom adj1 w x)))).symm
    refine h1.trans <| (biclosedAdjL_homEquiv_symm_ePostComp hbi vadj
      (vhatTensorHom u w v x ≫ L.map uv wx)
      (centerLiftDeltaHom adj1 w x :
        ForgetEnrichment.of V (L.obj wx) ⟶
          ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V (L.obj w) (L.obj x)))).trans ?_
    have h2 : ((biclosedAdjL hbi adj1 (L.obj uv)).homEquiv (A ⊗ B)
          (ForgetEnrichment.of V (L.obj wx))).symm (vhatTensorHom u w v x ≫ L.map uv wx) =
        (F.obj uv ◁ F.map (vhatTensorHom u w v x)) ≫
          (μ uv ((ihom uv).obj wx) ≫ F.map ((ihom.ev uv).app wx)) :=
      (hnat_symm (vhatTensorHom u w v x) (L.map uv wx)).trans <|
      congrArg (F.obj uv ◁ F.map (vhatTensorHom u w v x) ≫ ·) <|
        ((biclosedAdjL hbi adj1 (L.obj uv)).homEquiv_counit (X := (ihom uv).obj wx)
          (Y := ForgetEnrichment.of V (L.obj wx)) (g := L.map uv wx)).trans
          (vMonoidal_leftVAdj_eval_eq hbi vadj uv wx)
    exact (congrArg (· ≫ centerLiftDeltaHom adj1 w x) h2).trans <|
      (Category.assoc _ _ _).trans <|
      congrArg (F.obj uv ◁ F.map (vhatTensorHom u w v x) ≫ ·) (Category.assoc _ _ _)
  have hRHS_rew : ((biclosedAdjL hbi adj1 (L.obj uv)).homEquiv (A ⊗ B)
        (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V (L.obj w) (L.obj x)))).symm
        ((L.map u w ⊗ₘ L.map v x) ≫
          VMonoidalCategory.vTensorHom (L.obj u) (L.obj w) (L.obj v) (L.obj x) ≫
          ePreComp (V := V)
            (homToOf (a := L.obj uv) (b := VMonoidalCategory.vTensorObj V (L.obj u) (L.obj v))
              (centerLiftDeltaHom adj1 u v))
            (VMonoidalCategory.vTensorObj V (L.obj w) (L.obj x))) =
      (centerLiftDeltaHom adj1 u v ▷ F.obj (A ⊗ B)) ≫
        ((F.obj u ⊗ F.obj v) ◁ F.map (L.map u w ⊗ₘ L.map v x)) ≫
        ((F.obj u ⊗ F.obj v) ◁ centerLiftDeltaHom adj1 (L.obj u ⟶[V] L.obj w)
          (L.obj v ⟶[V] L.obj x)) ≫
        (α_ (F.obj u ⊗ F.obj v) (F.obj (L.obj u ⟶[V] L.obj w))
          (F.obj (L.obj v ⟶[V] L.obj x))).inv ≫
        (((α_ (F.obj u) (F.obj v) (F.obj (L.obj u ⟶[V] L.obj w))).hom ≫
          (F.obj u ◁ (centerHalfBraiding hbi adj1 (L.obj u ⟶[V] L.obj w) (F.obj v)).hom) ≫
          (α_ (F.obj u) (F.obj (L.obj u ⟶[V] L.obj w)) (F.obj v)).inv) ▷
            F.obj (L.obj v ⟶[V] L.obj x)) ≫
        (α_ (F.obj u ⊗ F.obj (L.obj u ⟶[V] L.obj w)) (F.obj v)
          (F.obj (L.obj v ⟶[V] L.obj x))).hom ≫ (εuw ⊗ₘ εvx) := by
    have h1 := congrArg (((biclosedAdjL hbi adj1 (L.obj uv)).homEquiv (A ⊗ B)
        (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V (L.obj w) (L.obj x)))).symm)
      (Category.assoc (L.map u w ⊗ₘ L.map v x)
        (VMonoidalCategory.vTensorHom (L.obj u) (L.obj w) (L.obj v) (L.obj x))
        (ePreComp (V := V)
          (homToOf (a := L.obj uv) (b := VMonoidalCategory.vTensorObj V (L.obj u) (L.obj v))
            (centerLiftDeltaHom adj1 u v))
          (VMonoidalCategory.vTensorObj V (L.obj w) (L.obj x)))).symm
    refine h1.trans <| (biclosedAdjL_homEquiv_symm_ePreComp hbi vadj _
      (centerLiftDeltaHom adj1 u v :
        ForgetEnrichment.of V (L.obj uv) ⟶
          ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V (L.obj u) (L.obj v)))).trans ?_
    exact congrArg ((centerLiftDeltaHom adj1 u v ▷ F.obj (A ⊗ B)) ≫ ·) <|
      (hnat_symm (L.map u w ⊗ₘ L.map v x)
        (VMonoidalCategory.vTensorHom (L.obj u) (L.obj w) (L.obj v) (L.obj x))).trans <|
      congrArg ((F.obj u ⊗ F.obj v) ◁ F.map (L.map u w ⊗ₘ L.map v x) ≫ ·) <|
      biclosed_vTensorHom_mate_symm hbi adj1 (L.obj u) (L.obj w) (L.obj v) (L.obj x)
  refine hLHS_rew.trans (Eq.trans ?_ hRHS_rew.symm)
  have hLHS_simp :
      (F.obj uv ◁ F.map (vhatTensorHom u w v x)) ≫ μ uv ((ihom uv).obj wx) ≫
        F.map ((ihom.ev uv).app wx) =
      μ uv (A ⊗ B) ≫ F.map (uncurry (vhatTensorHom u w v x)) := by
    rw [← id_tensorHom, ← F.map_id uv, ← Category.assoc,
      vMonoidal_leftVAdj_laxitor_natural hbi vadj, Category.assoc, ← F.map_comp, id_tensorHom]
    exact congrArg (μ uv (A ⊗ B) ≫ F.map ·) (uncurry_eq (vhatTensorHom u w v x)).symm
  have hLHS_step :
      (F.obj uv ◁ F.map (vhatTensorHom u w v x)) ≫
        μ uv ((ihom uv).obj wx) ≫ F.map ((ihom.ev uv).app wx) ≫ centerLiftDeltaHom adj1 w x =
      μ uv (A ⊗ B) ≫ F.map (uncurry (vhatTensorHom u w v x)) ≫ centerLiftDeltaHom adj1 w x :=
    ((congrArg (F.obj uv ◁ F.map (vhatTensorHom u w v x) ≫ ·)
        (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ centerLiftDeltaHom adj1 w x) hLHS_simp))).trans (Category.assoc _ _ _)
  rw [hLHS_step, uncurry_vhatTensorHom,
    vMonoidalFunctorOfLeftVAdj_vTensorIso_natural_rhs_push hbi vadj u v w x]
  -- Unfold domain/codomain types of `centerLiftDeltaHom adj1 w x` to `F.obj w ⊗ F.obj x`.
  change (μ uv (A ⊗ B) ≫
      F.map ((α_ (u ⊗ v) A B).inv ≫
        (((α_ u v A).hom ≫ (u ◁ (β_ v A).hom) ≫ (α_ u A v).inv ≫
          ((ihom.ev u).app w ▷ v)) ▷ B) ≫
        (α_ w v B).hom ≫ (w ◁ (ihom.ev v).app x)) ≫ centerLiftDeltaHom adj1 w x :
      F.obj uv ⊗ F.obj (A ⊗ B) ⟶ F.obj w ⊗ F.obj x) = _
  have : IsIso (μ u v) := ⟨⟨centerLiftDeltaHom adj1 u v, hμν u v, hνμ u v⟩⟩
  rw [← cancel_epi (μ u v ▷ F.obj (A ⊗ B)), ← tensorHom_id (μ u v),
    tensorHom_comp_tensorHom_assoc, hμν, Category.id_comp, id_tensorHom]
  exact vMonoidalFunctorOfLeftVAdj_vTensorIso_natural_lhs_end hbi vadj u v w x

/-- **Lemma 7.2 (3)**: The isomorphisms `η : L(1_V) ≅ 1_C` and `ν_{u,v} : L(u ⊗ v) ≅ L u ⊗ L v`
endow `L : V̂ → C` with the structure of a `V`-monoidal functor. -/
noncomputable def vMonoidalFunctorOfLeftVAdj (hbi : IsCentralClosedVMonoidal V C)
    {L : EnrichedFunctor V V C}
    (vadj : VAdjunction L (vRepFunctor V C (VMonoidalCategory.vUnit V))) :
    VMonoidalFunctor V V C := by
  let F := (vhatForgetEquiv V).inverse ⋙ L.forget
  let adj1 := underlyingAdjOfVRepVAdj vadj
  let ν : ∀ u v : V, ForgetEnrichment.of V (L.obj (u ⊗ v)) ≅
      ForgetEnrichment.of V (L.obj u) ⊗ ForgetEnrichment.of V (L.obj v) := fun u v =>
    { hom := centerLiftDeltaHom adj1 u v
      inv := enrichedLaxitor (vhatLeftFunctor V) (vhatLeftAdj V)
        (fun a => F ⋙ tensorLeft (ForgetEnrichment.of V a))
        (biclosedAdjL hbi adj1) L (ForgetEnrichment.of V u) v
      hom_inv_id := vMonoidal_leftVAdj_delta_comp_laxitor hbi vadj u v
      inv_hom_id := vMonoidal_leftVAdj_laxitor_comp_delta hbi vadj u v }
  exact
    { toVFunctor := L
      vUnitIso := centerLiftEtaIso adj1
      vTensorIso := ν
      vAssociativity := vMonoidalFunctorOfLeftVAdj_vAssociativity hbi vadj
      vLeftUnitality := vMonoidalFunctorOfLeftVAdj_vLeftUnitality hbi vadj
      vRightUnitality := vMonoidalFunctorOfLeftVAdj_vRightUnitality hbi vadj
      vTensorIso_natural := vMonoidalFunctorOfLeftVAdj_vTensorIso_natural hbi vadj }

/-- **Lemma 7.2 (4)**: If `C` is a centrally closed `V`-monoidal category and `R^{1_C}` admits a
left `V`-adjoint, then `C` is tensored (`IsTensored V C`). -/
lemma isTensored_of_repUnit_leftVAdj (hbi : IsCentralClosedVMonoidal V C)
    {L : EnrichedFunctor V V C}
    (vadj : VAdjunction L (vRepFunctor V C (VMonoidalCategory.vUnit V))) :
    IsTensored V C := by
  let F := (vhatForgetEquiv V).inverse ⋙ L.forget
  let adj1 := underlyingAdjOfVRepVAdj vadj
  let : MonoidalClosed (ForgetEnrichment V C) := closedVMonoidalMonoidalClosed hbi.left
  let FZ := centerLiftFunctor hbi adj1
  let adjFZ : centerForgetComp FZ ⊣ repFunctor V C (VMonoidalCategory.vUnit V) :=
    adj1.ofNatIsoLeft (centerLiftIsoF hbi adj1)
  have : ∀ u v, IsIso (δ FZ u v) := centerLiftFunctor_isIso_delta hbi vadj
  have : OplaxRightModule.IsStrong V (CenterOplaxMod FZ) :=
    { isIso_oplaxUnit := fun _ => inferInstance
      isIso_oplaxAssoc := fun m u v => by
        -- Unfold `oplaxAssoc` of `CenterOplaxMod FZ` to expose `centerLiftDeltaHom`.
        change IsIso ((CenterOplaxMod.to FZ m ◁ centerLiftDeltaHom adj1 u v) ≫
          (α_ (CenterOplaxMod.to FZ m) (F.obj u) (F.obj v)).inv)
        have : IsIso (centerLiftDeltaHom adj1 u v) :=
          ⟨⟨enrichedLaxitor (vhatLeftFunctor V) (vhatLeftAdj V)
              (fun a => F ⋙ tensorLeft (ForgetEnrichment.of V a))
              (biclosedAdjL hbi adj1) L (ForgetEnrichment.of V u) v,
            vMonoidal_leftVAdj_delta_comp_laxitor hbi vadj u v,
            vMonoidal_leftVAdj_laxitor_comp_delta hbi vadj u v⟩⟩
        infer_instance }
  have hTensQ : IsTensored V (CenterQuotient FZ adjFZ) :=
    enrichedOfOplax_isTensored_of_isStrong
      (qRightAdj FZ (repFunctor V C (VMonoidalCategory.vUnit V))) (qAdjL FZ adjFZ)
  let eRT := vMonoidalRoundTripEquiv hbi adj1
  exact isTensored_of_vEquiv
    { functor := eRT.functor.toVFunctor
      inverse := eRT.inverse.toVFunctor
      unitIso := eRT.unitIso.toVNatIso
      counitIso := eRT.counitIso.toVNatIso } hTensQ

/-- **Corollary 7.3**: A centrally closed `V`-monoidal category `C` is tensored if and only if
`R^{1_C} = C(1_C → -) : C → V̂` admits a left `V`-adjoint. -/
theorem biclosed_isTensored_iff_repUnit_leftVAdj (hbi : IsCentralClosedVMonoidal V C) :
    IsTensored V C ↔
      ∃ L : EnrichedFunctor V V C,
        Nonempty (VAdjunction L (vRepFunctor V C (VMonoidalCategory.vUnit V))) :=
  ⟨fun h => h (VMonoidalCategory.vUnit V),
   fun ⟨_, ⟨vadj⟩⟩ => isTensored_of_repUnit_leftVAdj hbi vadj⟩

end Lemma7_2

end Papers.arxiv_1809_09782
