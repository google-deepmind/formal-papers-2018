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

public import Papers.arxiv_1809_09782.CompletionVMonoidalUniversal

import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Equivalences for `V`-Monoidal Completion (Section 8, Lemma 8.4 – Corollary 8.7)

This file completes Section 8 of Morrison–Penneys–Plavnik (`arXiv:1809.09782v1`):
- **Lemma 8.4** (`lem:TauIsMonoidal`): `tauVMonoidalNatTrans`, proving that
  `τ : id^{C̄} ⇒ id̄^C ∘ I` is a `V`-monoidal natural transformation.
- **Theorem 8.5 / Corollary 1.7** (`thm:EquivalentConditionsForVMonoidalCComplete`):
  `vMonoidalComplete_tfae`, establishing the four-way equivalence characterizing when a tensored
  biclosed `V`-monoidal category `C` is `V`-monoidally equivalent to its completion `C̄`.
- **Corollary 8.7** (`cor:TensoredCompleteWhenVRigid`): `self_vMonoidalEquiv_completion_of_rigid`
  and `self_vMonoidalEquiv_completion_of_rigid_vadj`. When `V` is rigid, every tensored biclosed
  `V`-monoidal category `C` is `V`-monoidally equivalent to `C̄`.
- **Corollary 8.6** (`cor:DoubleCompletionVMonoidalEquiv`):
  `completion_completion_vMonoidalEquiv_of_rigid`. When `V` is rigid and `C` is a biclosed
  `V`-monoidal category, `C̄` is `V`-monoidally equivalent to `C̄̄`.
-/

namespace Papers.arxiv_1809_09782

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
open CategoryTheory.EnrichedCategory CategoryTheory.MonoidalClosed

universe vV uV uC

public section

/-! ### Part 1: Lemma 8.4 — `τ : id^{C̄} ⇒ id̄^C ∘ I` is `V`-Monoidal -/

section TauMonoidal

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V] [MonoidalClosed V]
variable {C : Type uC} [EnrichedCategory V C] [VMonoidalCategory V C]

attribute [local instance] MonoidalClosed.enrichedCategorySelf
attribute [local instance] vhatVMonoidal

private lemma tauVMonoidalNatTrans_vUnit (hbi : IsBiclosedVMonoidal V C)
    {L₁ : EnrichedFunctor V V C}
    (vadj1 : VAdjunction L₁ (vRepFunctor V C (VMonoidalCategory.vUnit V))) :
    let idBar := liftToCompletionVMonoidal hbi vadj1 (VMonoidalFunctor.id V C)
    let τ := tauVNatTrans (vTensorLeftVFun L₁) (vTensorLeftVAdj hbi vadj1)
    let F := VMonoidalFunctor.id V (Completion V C)
    let H := idBar.comp (inclusionVMonoidalFunctor V C)
    ForgetEnrichment.homOf V (τ.app (VMonoidalCategory.vUnit V)) ≫ H.vUnitIso.hom =
      F.vUnitIso.hom := by
  let adj1 := underlyingAdjOfVRepVAdj vadj1
  let vadjC := vTensorLeftVAdj hbi vadj1
  let I_C : C := VMonoidalCategory.vUnit V
  let G := (vhatForgetEquiv V).inverse ⋙ L₁.forget
  let idBar := liftToCompletionVMonoidal hbi vadj1 (VMonoidalFunctor.id V C)
  let τ := tauVNatTrans (vTensorLeftVFun L₁) vadjC
  let I_1 : C := VMonoidalCategory.vTensorObj V I_C (ForgetEnrichment.to V (G.obj (𝟙_ V)))
  let fU : ForgetEnrichment.of V I_1 ⟶ ForgetEnrichment.of V I_C := idBar.vUnitIso.hom
  have hmap : (inclusionVFunctor V C).forget.map fU = completionMkHom fU (𝟙 (𝟙_ V)) :=
    inclusionVFunctor_forget_map fU
  have h2 : (inclusionVFunctor V C).forget.map fU ≫
        𝟙 ((inclusionVFunctor V C).forget.obj (ForgetEnrichment.of V I_C)) =
      completionMkHom fU (𝟙 (𝟙_ V)) :=
    (Category.comp_id _).trans hmap
  refine Eq.trans (congrArg
    (ForgetEnrichment.homOf V (τ.app (Completion.mk I_C (𝟙_ V))) ≫ ·) h2) ?_
  -- Unfold unit objects of `Completion V C` and `(idBar ∘ I).obj (I_C, 𝟙_ V)`
  change (ForgetEnrichment.homOf V (τ.app (Completion.mk I_C (𝟙_ V))) :
        ForgetEnrichment.of V (Completion.mk I_C (𝟙_ V)) ⟶
          ForgetEnrichment.of V (Completion.mk I_1 (𝟙_ V))) ≫
      completionMkHom fU (𝟙 (𝟙_ V)) =
    𝟙 (ForgetEnrichment.of V (Completion.mk I_C (𝟙_ V)))
  apply forgetEnrichment_hom_ext (V := V)
  apply uncurry'_injective (X := 𝟙_ V)
  rw [uncurry'_homTo_comp_completion, uncurry'_homTo_completionMkHom]
  have hτ : uncurry' (X := 𝟙_ V) (ForgetEnrichment.homTo V
        (ForgetEnrichment.homOf V (τ.app (Completion.mk I_C (𝟙_ V))) :
          ForgetEnrichment.of V (Completion.mk I_C (𝟙_ V)) ⟶
            ForgetEnrichment.of V (Completion.mk I_1 (𝟙_ V)))) =
      bAdjLUnit hbi adj1 I_C (𝟙_ V) ≫ (ρ_ (I_C ⟶[V] I_1)).inv := by
    -- Unfold `τ.app` to `curry' (vadjUnit ...)`
    change uncurry' (X := 𝟙_ V) (curry' (vadjUnit vadjC I_C (𝟙_ V) ≫ _)) = _
    rw [uncurry'_curry', vTensorLeftVAdj_unit_eq hbi vadj1 I_C (𝟙_ V)]; rfl
  rw [hτ, ForgetEnrichment.homTo_id, uncurry'_eId_completion]
  have hfU_eq : fU = (ForgetEnrichment.of V I_C ◁ (centerLiftEtaIso adj1).hom) ≫
      (ρ_ (ForgetEnrichment.of V I_C)).hom := by
    -- Unfold `fU = idBar.vUnitIso.hom` and rewrite `ForgetEnrichment.of V I_C` as `𝟙_`
    change (𝟙 (ForgetEnrichment.of V I_C) ⊗ₘ (centerLiftEtaIso adj1).hom) ≫
      (λ_ (ForgetEnrichment.of V I_C)).hom = _
    -- Identify `ForgetEnrichment.of V I_C` with the monoidal unit `𝟙_ (ForgetEnrichment V C)`
    change (𝟙 (𝟙_ (ForgetEnrichment V C)) ⊗ₘ (centerLiftEtaIso adj1).hom) ≫
      (λ_ (𝟙_ (ForgetEnrichment V C))).hom =
      (𝟙_ (ForgetEnrichment V C) ◁ (centerLiftEtaIso adj1).hom) ≫
        (ρ_ (𝟙_ (ForgetEnrichment V C))).hom
    monoidal
  have hcomp_id : (ForgetEnrichment.homOf V (bAdjLUnit hbi adj1 I_C (𝟙_ V)) :
        ForgetEnrichment.of V I_C ⟶ ForgetEnrichment.of V I_1) ≫ fU =
      𝟙 (ForgetEnrichment.of V I_C) := by
    -- Unfold `ForgetEnrichment.of V I_1` to `ForgetEnrichment.of V I_C ⊗ G.obj (𝟙_ V)`
    change (ForgetEnrichment.homOf V (bAdjLUnit hbi adj1 I_C (𝟙_ V)) :
          ForgetEnrichment.of V I_C ⟶ ForgetEnrichment.of V I_C ⊗ G.obj (𝟙_ V)) ≫ fU =
        𝟙 (ForgetEnrichment.of V I_C)
    rw [homOf_bAdjLUnit_unit hbi adj1 I_C, hfU_eq, Category.assoc, ← whiskerLeft_comp_assoc,
      Iso.inv_hom_id, whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]
  have hpost_id : bAdjLUnit hbi adj1 I_C (𝟙_ V) ≫
        ePostComp (V := V) I_C (ForgetEnrichment.homTo V fU) =
      eId V I_C := by
    have h1 := congrArg (ForgetEnrichment.homTo V) hcomp_id
    rw [ForgetEnrichment.homTo_comp, ForgetEnrichment.homTo_homOf,
      ForgetEnrichment.homTo_id] at h1
    -- Unfold composition in `ForgetEnrichment V C` to `eComp`
    change ((λ_ (𝟙_ V)).inv ≫ (bAdjLUnit hbi adj1 I_C (𝟙_ V) ⊗ₘ ForgetEnrichment.homTo V fU)) ≫
      eComp V I_C I_1 I_C = eId V I_C at h1
    dsimp only [ePostComp]
    -- Re-associate `ePostComp` to match `h1`
    change bAdjLUnit hbi adj1 I_C (𝟙_ V) ≫
        ((ρ_ (I_C ⟶[V] I_1)).inv ≫ ((I_C ⟶[V] I_1) ◁ ForgetEnrichment.homTo V fU) ≫
          eComp V I_C I_1 I_C) = eId V I_C
    rw [← h1, Category.assoc, tensorHom_def]
    monoidal
  have hLHS_simp : (bAdjLUnit hbi adj1 I_C (𝟙_ V) ≫ (ρ_ (I_C ⟶[V] I_1)).inv) ≫
        ((I_C ⟶[V] I_1) ◁
          ((λ_ (𝟙_ V)).inv ≫ (ForgetEnrichment.homTo V fU ⊗ₘ 𝟙 (𝟙_ V)))) ≫
        (α_ (I_C ⟶[V] I_1) (I_1 ⟶[V] I_C) (𝟙_ V)).inv ≫
        (eComp V I_C I_1 I_C ▷ 𝟙_ V) =
      (bAdjLUnit hbi adj1 I_C (𝟙_ V) ≫ ePostComp (V := V) I_C (ForgetEnrichment.homTo V fU)) ≫
        (ρ_ (I_C ⟶[V] I_C)).inv := by
    dsimp only [ePostComp]
    monoidal
  rw [hLHS_simp, hpost_id]
  have hunit : eId V I_C ≫ (ρ_ (I_C ⟶[V] I_C)).inv = (λ_ (𝟙_ V)).inv ≫ (eId V I_C ▷ 𝟙_ V) := by
    monoidal
  exact hunit

private lemma tauVMonoidalNatTrans_vTensor_RHS (hbi : IsBiclosedVMonoidal V C)
    {L₁ : EnrichedFunctor V V C}
    (vadj1 : VAdjunction L₁ (vRepFunctor V C (VMonoidalCategory.vUnit V)))
    (x y : Completion V C) :
    let adj1 := underlyingAdjOfVRepVAdj vadj1
    let vadjC := vTensorLeftVAdj hbi vadj1
    let G := (vhatForgetEquiv V).inverse ⋙ L₁.forget
    let τ := tauVNatTrans (vTensorLeftVFun L₁) vadjC
    let a := x.obj; let u := x.act
    let b := y.obj; let v := y.act
    let ab := VMonoidalCategory.vTensorObj V a b
    let x' : C := VMonoidalCategory.vTensorObj V a (ForgetEnrichment.to V (G.obj u))
    let y' : C := VMonoidalCategory.vTensorObj V b (ForgetEnrichment.to V (G.obj v))
    let x'y' : C := VMonoidalCategory.vTensorObj V x' y'
    uncurry' (X := u ⊗ v) (ForgetEnrichment.homTo V
          ((ForgetEnrichment.homOf V (τ.app x) :
              ForgetEnrichment.of V x ⟶ ForgetEnrichment.of V (Completion.mk x' (𝟙_ V))) ⊗ₘ
            (ForgetEnrichment.homOf V (τ.app y) :
              ForgetEnrichment.of V y ⟶ ForgetEnrichment.of V (Completion.mk y' (𝟙_ V))))) =
        ((bAdjLUnit hbi adj1 a u ⊗ₘ bAdjLUnit hbi adj1 b v) ≫
          VMonoidalCategory.vTensorHom a x' b y') ≫
          (ρ_ (ab ⟶[V] x'y')).inv ≫ ((ab ⟶[V] x'y') ◁ (λ_ (𝟙_ V)).inv) := by
  intro adj1 vadjC G τ a u b v ab x' y' x'y'
  have hτ : ∀ z : Completion V C,
      uncurry' (X := z.act) (ForgetEnrichment.homTo V
        (ForgetEnrichment.homOf V (τ.app z) :
          ForgetEnrichment.of V z ⟶ ForgetEnrichment.of V
            (Completion.mk (VMonoidalCategory.vTensorObj V z.obj
              (ForgetEnrichment.to V (G.obj z.act))) (𝟙_ V)))) =
        bAdjLUnit hbi adj1 z.obj z.act ≫
          (ρ_ (z.obj ⟶[V] VMonoidalCategory.vTensorObj V z.obj
            (ForgetEnrichment.to V (G.obj z.act)))).inv :=
    fun z => by
      -- Unfold `τ.app z` to `curry' (vadjUnit ...)`
      change uncurry' (X := z.act) (curry' (vadjUnit vadjC z.obj z.act ≫ _)) = _
      rw [uncurry'_curry', vTensorLeftVAdj_unit_eq hbi vadj1 z.obj z.act]; rfl
  let Hx := (ihom u).obj ((a ⟶[V] x') ⊗ 𝟙_ V)
  let Hy := (ihom v).obj ((b ⟶[V] y') ⊗ 𝟙_ V)
  let fx : 𝟙_ V ⟶ Hx := τ.app x
  let fy : 𝟙_ V ⟶ Hy := τ.app y
  -- Unfold `uncurry'` and `ForgetEnrichment.homTo` of tensor product in `Completion V C`
  change (ρ_ (u ⊗ v)).inv ≫ uncurry (A := u ⊗ v)
    ((λ_ (𝟙_ V)).inv ≫ (fx ⊗ₘ fy) ≫ completionVTensorHom x (Completion.mk x' (𝟙_ V))
      y (Completion.mk y' (𝟙_ V))) = _
  rw [uncurry_natural_left, uncurry_natural_left, uncurry_completionVTensorHom]
  have hfx : (ρ_ u).inv ≫ (u ◁ fx) ≫ (ihom.ev u).app ((a ⟶[V] x') ⊗ 𝟙_ V) =
      bAdjLUnit hbi adj1 a u ≫ (ρ_ (a ⟶[V] x')).inv := hτ x
  have hfy : (ρ_ v).inv ≫ (v ◁ fy) ≫ (ihom.ev v).app ((b ⟶[V] y') ⊗ 𝟙_ V) =
      bAdjLUnit hbi adj1 b v ≫ (ρ_ (b ⟶[V] y')).inv := hτ y
  have hfy' : (v ◁ fy) ≫ (ihom.ev v).app ((b ⟶[V] y') ⊗ 𝟙_ V) =
      (ρ_ v).hom ≫ bAdjLUnit hbi adj1 b v ≫ (ρ_ (b ⟶[V] y')).inv := by
    rw [← hfy, Iso.hom_inv_id_assoc]
  have hβ1 : (β_ v (𝟙_ V)).hom = (ρ_ v).hom ≫ (λ_ v).inv := braiding_tensorUnit_right v
  have hβ2 : (β_ (b ⟶[V] y') (𝟙_ V)).inv = (λ_ (b ⟶[V] y')).hom ≫ (ρ_ (b ⟶[V] y')).inv := by
    have h2 : (β_ (b ⟶[V] y') (𝟙_ V)).hom ≫
          ((λ_ (b ⟶[V] y')).hom ≫ (ρ_ (b ⟶[V] y')).inv) = 𝟙 _ := by
      rw [braiding_tensorUnit_right, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
    exact (cancel_epi (β_ (b ⟶[V] y') (𝟙_ V)).hom).mp ((Iso.hom_inv_id _).trans h2.symm)
  have hbrnat : (v ◁ fx) ≫ (β_ v Hx).hom = (β_ v (𝟙_ V)).hom ≫ (fx ▷ v) :=
    BraidedCategory.braiding_naturality_right v fx
  let g : (u ⊗ v) ⊗ Hx ⟶ ((a ⟶[V] x') ⊗ 𝟙_ V) ⊗ v :=
    (α_ u v Hx).hom ≫ (u ◁ (β_ v Hx).hom) ≫ (α_ u Hx v).inv ≫
      ((ihom.ev u).app ((a ⟶[V] x') ⊗ 𝟙_ V) ▷ v)
  have hstep : (ρ_ (u ⊗ v)).inv ≫ ((u ⊗ v) ◁ (λ_ (𝟙_ V)).inv) ≫
        ((u ⊗ v) ◁ (fx ⊗ₘ fy)) ≫
        (α_ (u ⊗ v) Hx Hy).inv ≫
        (g ▷ Hy) ≫
        (α_ ((a ⟶[V] x') ⊗ 𝟙_ V) v Hy).hom ≫
        (((a ⟶[V] x') ⊗ 𝟙_ V) ◁ (ihom.ev v).app ((b ⟶[V] y') ⊗ 𝟙_ V)) =
      (ρ_ (u ⊗ v)).inv ≫ ((u ⊗ v) ◁ (λ_ (𝟙_ V)).inv) ≫
        (α_ (u ⊗ v) (𝟙_ V) (𝟙_ V)).inv ≫
        (((α_ u v (𝟙_ V)).hom ≫
          (u ◁ ((v ◁ fx) ≫ (β_ v Hx).hom)) ≫
          (α_ u Hx v).inv ≫
          ((ihom.ev u).app ((a ⟶[V] x') ⊗ 𝟙_ V) ▷ v)) ▷ 𝟙_ V) ≫
        (α_ ((a ⟶[V] x') ⊗ 𝟙_ V) v (𝟙_ V)).hom ≫
        (((a ⟶[V] x') ⊗ 𝟙_ V) ◁ ((v ◁ fy) ≫ (ihom.ev v).app ((b ⟶[V] y') ⊗ 𝟙_ V))) := by
    have hsw : (((u ⊗ v) ⊗ Hx) ◁ fy) ≫ (g ▷ Hy) =
        (g ▷ 𝟙_ V) ≫ ((((a ⟶[V] x') ⊗ 𝟙_ V) ⊗ v) ◁ fy) := whisker_exchange g fy
    rw [tensorHom_def fx fy, whiskerLeft_comp_assoc,
      associator_inv_naturality_right_assoc, reassoc_of% hsw]
    dsimp only [g]
    monoidal
  dsimp only [g] at hstep
  -- Match goal prefix to `hstep` after unfolding `uncurry_completionVTensorHom`
  change (ρ_ (u ⊗ v)).inv ≫ ((u ⊗ v) ◁ (λ_ (𝟙_ V)).inv) ≫ ((u ⊗ v) ◁ (fx ⊗ₘ fy)) ≫
      (α_ (u ⊗ v) Hx Hy).inv ≫
      (((α_ u v Hx).hom ≫ (u ◁ (β_ v Hx).hom) ≫ (α_ u Hx v).inv ≫
        ((ihom.ev u).app ((a ⟶[V] x') ⊗ 𝟙_ V) ▷ v)) ▷ Hy) ≫
      (α_ ((a ⟶[V] x') ⊗ 𝟙_ V) v Hy).hom ≫
      (((a ⟶[V] x') ⊗ 𝟙_ V) ◁ (ihom.ev v).app ((b ⟶[V] y') ⊗ 𝟙_ V)) ≫ _ = _
  rw [reassoc_of% hstep, hbrnat, hβ1, Category.assoc, hfy', hβ2]
  have hstep2 : (ρ_ (u ⊗ v)).inv ≫ ((u ⊗ v) ◁ (λ_ (𝟙_ V)).inv) ≫
        (α_ (u ⊗ v) (𝟙_ V) (𝟙_ V)).inv ≫
        (((α_ u v (𝟙_ V)).hom ≫
          (u ◁ ((ρ_ v).hom ≫ (λ_ v).inv ≫ (fx ▷ v))) ≫
          (α_ u Hx v).inv ≫
          ((ihom.ev u).app ((a ⟶[V] x') ⊗ 𝟙_ V) ▷ v)) ▷ 𝟙_ V) ≫
        (α_ ((a ⟶[V] x') ⊗ 𝟙_ V) v (𝟙_ V)).hom ≫
        (((a ⟶[V] x') ⊗ 𝟙_ V) ◁
          ((ρ_ v).hom ≫ bAdjLUnit hbi adj1 b v ≫ (ρ_ (b ⟶[V] y')).inv)) =
      ((ρ_ u).inv ≫ (u ◁ fx) ≫ (ihom.ev u).app ((a ⟶[V] x') ⊗ 𝟙_ V)) ⊗ₘ
        (bAdjLUnit hbi adj1 b v ≫ (ρ_ (b ⟶[V] y')).inv) := by
    rw [tensorHom_def ((ρ_ u).inv ≫ (u ◁ fx) ≫ (ihom.ev u).app ((a ⟶[V] x') ⊗ 𝟙_ V))]
    monoidal
  rw [reassoc_of% hstep2, hfx]
  monoidal

private lemma tauVMonoidalNatTrans_vTensor_mate (hbi : IsBiclosedVMonoidal V C)
    {L₁ : EnrichedFunctor V V C}
    (vadj1 : VAdjunction L₁ (vRepFunctor V C (VMonoidalCategory.vUnit V)))
    (x y : Completion V C) :
    let adj1 := underlyingAdjOfVRepVAdj vadj1
    let G := (vhatForgetEquiv V).inverse ⋙ L₁.forget
    let idBar := liftToCompletionVMonoidal hbi vadj1 (VMonoidalFunctor.id V C)
    let a := x.obj; let u := x.act
    let b := y.obj; let v := y.act
    let x' : C := VMonoidalCategory.vTensorObj V a (ForgetEnrichment.to V (G.obj u))
    let y' : C := VMonoidalCategory.vTensorObj V b (ForgetEnrichment.to V (G.obj v))
    let εa : ForgetEnrichment.of V a ⊗ G.obj (a ⟶[V] x') ⟶ ForgetEnrichment.of V x' :=
      (biclosedAdjL hbi adj1 a).counit.app (ForgetEnrichment.of V x')
    let εb : ForgetEnrichment.of V b ⊗ G.obj (b ⟶[V] y') ⟶ ForgetEnrichment.of V y' :=
      (biclosedAdjL hbi adj1 b).counit.app (ForgetEnrichment.of V y')
    ((ForgetEnrichment.of V a ⊗ ForgetEnrichment.of V b) ◁
        G.map (bAdjLUnit hbi adj1 a u ⊗ₘ bAdjLUnit hbi adj1 b v)) ≫
      ((ForgetEnrichment.of V a ⊗ ForgetEnrichment.of V b) ◁
        centerLiftDeltaHom adj1 (a ⟶[V] x') (b ⟶[V] y')) ≫
      (α_ (ForgetEnrichment.of V a ⊗ ForgetEnrichment.of V b)
        (G.obj (a ⟶[V] x')) (G.obj (b ⟶[V] y'))).inv ≫
      (((α_ (ForgetEnrichment.of V a) (ForgetEnrichment.of V b) (G.obj (a ⟶[V] x'))).hom ≫
        (ForgetEnrichment.of V a ◁
          (centerHalfBraiding hbi adj1 (a ⟶[V] x') (ForgetEnrichment.of V b)).hom) ≫
        (α_ (ForgetEnrichment.of V a) (G.obj (a ⟶[V] x')) (ForgetEnrichment.of V b)).inv) ▷
          G.obj (b ⟶[V] y')) ≫
      (α_ (ForgetEnrichment.of V a ⊗ G.obj (a ⟶[V] x')) (ForgetEnrichment.of V b)
        (G.obj (b ⟶[V] y'))).hom ≫ (εa ⊗ₘ εb) = (idBar.vTensorIso x y).hom := by
  intro adj1 G idBar a u b v x' y' εa εb
  have hδnat : G.map (bAdjLUnit hbi adj1 a u ⊗ₘ bAdjLUnit hbi adj1 b v) ≫
        centerLiftDeltaHom adj1 (a ⟶[V] x') (b ⟶[V] y') =
      centerLiftDeltaHom adj1 u v ≫
        (G.map (bAdjLUnit hbi adj1 a u) ⊗ₘ G.map (bAdjLUnit hbi adj1 b v)) := by
    have hdn := congrArg (fun k => k.toCenterHom.f)
      (Functor.OplaxMonoidal.δ_natural (centerLiftFunctor hbi adj1)
        (bAdjLUnit hbi adj1 a u) (bAdjLUnit hbi adj1 b v))
    exact hdn.symm
  have hcomm : (ForgetEnrichment.of V b ◁ G.map (bAdjLUnit hbi adj1 a u)) ≫
        (centerHalfBraiding hbi adj1 (a ⟶[V] x') (ForgetEnrichment.of V b)).hom =
      (centerHalfBraiding hbi adj1 u (ForgetEnrichment.of V b)).hom ≫
        (G.map (bAdjLUnit hbi adj1 a u) ▷ ForgetEnrichment.of V b) :=
    DrinfeldCenter.hom_comm_rBraid
      ((centerLiftFunctor hbi adj1).map (bAdjLUnit hbi adj1 a u)) (ForgetEnrichment.of V b)
  have htriA : (ForgetEnrichment.of V a ◁ G.map (bAdjLUnit hbi adj1 a u)) ≫ εa =
      𝟙 (ForgetEnrichment.of V a ⊗ G.obj u) := by
    have ht := (biclosedAdjL hbi adj1 a).left_triangle_components u
    rw [biclosed_adjL_unit_app] at ht
    exact ht
  have htriB : (ForgetEnrichment.of V b ◁ G.map (bAdjLUnit hbi adj1 b v)) ≫ εb =
      𝟙 (ForgetEnrichment.of V b ⊗ G.obj v) := by
    have ht := (biclosedAdjL hbi adj1 b).left_triangle_components v
    rw [biclosed_adjL_unit_app] at ht
    exact ht
  rw [← whiskerLeft_comp_assoc, hδnat, whiskerLeft_comp_assoc]
  have hpush : ((ForgetEnrichment.of V a ⊗ ForgetEnrichment.of V b) ◁
          (G.map (bAdjLUnit hbi adj1 a u) ⊗ₘ G.map (bAdjLUnit hbi adj1 b v))) ≫
        (α_ (ForgetEnrichment.of V a ⊗ ForgetEnrichment.of V b)
          (G.obj (a ⟶[V] x')) (G.obj (b ⟶[V] y'))).inv ≫
        (((α_ (ForgetEnrichment.of V a) (ForgetEnrichment.of V b) (G.obj (a ⟶[V] x'))).hom ≫
          (ForgetEnrichment.of V a ◁
            (centerHalfBraiding hbi adj1 (a ⟶[V] x') (ForgetEnrichment.of V b)).hom) ≫
          (α_ (ForgetEnrichment.of V a) (G.obj (a ⟶[V] x')) (ForgetEnrichment.of V b)).inv) ▷
            G.obj (b ⟶[V] y')) ≫
        (α_ (ForgetEnrichment.of V a ⊗ G.obj (a ⟶[V] x')) (ForgetEnrichment.of V b)
          (G.obj (b ⟶[V] y'))).hom ≫ (εa ⊗ₘ εb) =
      (α_ (ForgetEnrichment.of V a ⊗ ForgetEnrichment.of V b) (G.obj u) (G.obj v)).inv ≫
        (((α_ (ForgetEnrichment.of V a) (ForgetEnrichment.of V b) (G.obj u)).hom ≫
          (ForgetEnrichment.of V a ◁
            ((ForgetEnrichment.of V b ◁ G.map (bAdjLUnit hbi adj1 a u)) ≫
              (centerHalfBraiding hbi adj1 (a ⟶[V] x') (ForgetEnrichment.of V b)).hom)) ≫
          (α_ (ForgetEnrichment.of V a) (G.obj (a ⟶[V] x')) (ForgetEnrichment.of V b)).inv) ▷
            G.obj v) ≫
        (α_ (ForgetEnrichment.of V a ⊗ G.obj (a ⟶[V] x')) (ForgetEnrichment.of V b)
          (G.obj v)).hom ≫
        (εa ⊗ₘ ((ForgetEnrichment.of V b ◁ G.map (bAdjLUnit hbi adj1 b v)) ≫ εb)) := by
    let k : (ForgetEnrichment.of V a ⊗ ForgetEnrichment.of V b) ⊗ G.obj (a ⟶[V] x') ⟶
        (ForgetEnrichment.of V a ⊗ G.obj (a ⟶[V] x')) ⊗ ForgetEnrichment.of V b :=
      (α_ (ForgetEnrichment.of V a) (ForgetEnrichment.of V b) (G.obj (a ⟶[V] x'))).hom ≫
        (ForgetEnrichment.of V a ◁
          (centerHalfBraiding hbi adj1 (a ⟶[V] x') (ForgetEnrichment.of V b)).hom) ≫
        (α_ (ForgetEnrichment.of V a) (G.obj (a ⟶[V] x')) (ForgetEnrichment.of V b)).inv
    have hsw : (((ForgetEnrichment.of V a ⊗ ForgetEnrichment.of V b) ⊗ G.obj (a ⟶[V] x')) ◁
          G.map (bAdjLUnit hbi adj1 b v)) ≫ (k ▷ G.obj (b ⟶[V] y')) =
        (k ▷ G.obj v) ≫ (((ForgetEnrichment.of V a ⊗ G.obj (a ⟶[V] x')) ⊗
          ForgetEnrichment.of V b) ◁ G.map (bAdjLUnit hbi adj1 b v)) :=
      whisker_exchange k (G.map (bAdjLUnit hbi adj1 b v))
    -- Fold middle braiding composite as `k` to apply `whisker_exchange`
    change ((ForgetEnrichment.of V a ⊗ ForgetEnrichment.of V b) ◁
          (G.map (bAdjLUnit hbi adj1 a u) ⊗ₘ G.map (bAdjLUnit hbi adj1 b v))) ≫
        (α_ (ForgetEnrichment.of V a ⊗ ForgetEnrichment.of V b)
          (G.obj (a ⟶[V] x')) (G.obj (b ⟶[V] y'))).inv ≫
        (k ▷ G.obj (b ⟶[V] y')) ≫
        (α_ (ForgetEnrichment.of V a ⊗ G.obj (a ⟶[V] x')) (ForgetEnrichment.of V b)
          (G.obj (b ⟶[V] y'))).hom ≫ (εa ⊗ₘ εb) = _
    rw [tensorHom_def (G.map (bAdjLUnit hbi adj1 a u)) (G.map (bAdjLUnit hbi adj1 b v)),
      whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc, reassoc_of% hsw,
      tensorHom_def' εa εb, tensorHom_def' εa]
    dsimp only [k]
    monoidal
  rw [hpush, hcomm, htriB]
  have hpush2 : (α_ (ForgetEnrichment.of V a ⊗ ForgetEnrichment.of V b) (G.obj u)
          (G.obj v)).inv ≫
        (((α_ (ForgetEnrichment.of V a) (ForgetEnrichment.of V b) (G.obj u)).hom ≫
          (ForgetEnrichment.of V a ◁
            ((centerHalfBraiding hbi adj1 u (ForgetEnrichment.of V b)).hom ≫
              (G.map (bAdjLUnit hbi adj1 a u) ▷ ForgetEnrichment.of V b))) ≫
          (α_ (ForgetEnrichment.of V a) (G.obj (a ⟶[V] x')) (ForgetEnrichment.of V b)).inv) ▷
            G.obj v) ≫
        (α_ (ForgetEnrichment.of V a ⊗ G.obj (a ⟶[V] x')) (ForgetEnrichment.of V b)
          (G.obj v)).hom ≫ (εa ⊗ₘ 𝟙 (ForgetEnrichment.of V b ⊗ G.obj v)) =
      (α_ (ForgetEnrichment.of V a ⊗ ForgetEnrichment.of V b) (G.obj u) (G.obj v)).inv ≫
        (((α_ (ForgetEnrichment.of V a) (ForgetEnrichment.of V b) (G.obj u)).hom ≫
          (ForgetEnrichment.of V a ◁
            (centerHalfBraiding hbi adj1 u (ForgetEnrichment.of V b)).hom) ≫
          (α_ (ForgetEnrichment.of V a) (G.obj u) (ForgetEnrichment.of V b)).inv) ▷ G.obj v) ≫
        (α_ (ForgetEnrichment.of V a ⊗ G.obj u) (ForgetEnrichment.of V b) (G.obj v)).hom ≫
        (((ForgetEnrichment.of V a ◁ G.map (bAdjLUnit hbi adj1 a u)) ≫ εa) ⊗ₘ
          𝟙 (ForgetEnrichment.of V b ⊗ G.obj v)) := by monoidal
  rw [hpush2, htriA]
  have hν : (idBar.vTensorIso x y).hom =
      ((𝟙 (ForgetEnrichment.of V a ⊗ ForgetEnrichment.of V b) ⊗ₘ
          centerLiftDeltaHom adj1 u v) ≫
        (α_ (ForgetEnrichment.of V a) (ForgetEnrichment.of V b) (G.obj u ⊗ G.obj v)).hom ≫
        (ForgetEnrichment.of V a ◁
          (α_ (ForgetEnrichment.of V b) (G.obj u) (G.obj v)).inv) ≫
        (ForgetEnrichment.of V a ◁
          ((centerHalfBraiding hbi adj1 u (ForgetEnrichment.of V b)).hom ▷ G.obj v)) ≫
        (ForgetEnrichment.of V a ◁
          (α_ (G.obj u) (ForgetEnrichment.of V b) (G.obj v)).hom) ≫
        (α_ (ForgetEnrichment.of V a) (G.obj u) (ForgetEnrichment.of V b ⊗ G.obj v)).inv) := by
    rfl
  rw [hν]
  monoidal

private lemma tauVMonoidalNatTrans_vTensor (hbi : IsBiclosedVMonoidal V C)
    {L₁ : EnrichedFunctor V V C}
    (vadj1 : VAdjunction L₁ (vRepFunctor V C (VMonoidalCategory.vUnit V)))
    (x y : Completion V C) :
    let idBar := liftToCompletionVMonoidal hbi vadj1 (VMonoidalFunctor.id V C)
    let τ := tauVNatTrans (vTensorLeftVFun L₁) (vTensorLeftVAdj hbi vadj1)
    let F := VMonoidalFunctor.id V (Completion V C)
    let H := idBar.comp (inclusionVMonoidalFunctor V C)
    ForgetEnrichment.homOf V (τ.app (VMonoidalCategory.vTensorObj V x y)) ≫
        (H.vTensorIso x y).hom =
      (F.vTensorIso x y).hom ≫
        (ForgetEnrichment.homOf V (τ.app x) ⊗ₘ ForgetEnrichment.homOf V (τ.app y)) := by
  let adj1 := underlyingAdjOfVRepVAdj vadj1
  let vadjC := vTensorLeftVAdj hbi vadj1
  let G := (vhatForgetEquiv V).inverse ⋙ L₁.forget
  let idBar := liftToCompletionVMonoidal hbi vadj1 (VMonoidalFunctor.id V C)
  let τ := tauVNatTrans (vTensorLeftVFun L₁) vadjC
  let a := x.obj; let u := x.act
  let b := y.obj; let v := y.act
  let ab := VMonoidalCategory.vTensorObj V a b
  let x' : C := VMonoidalCategory.vTensorObj V a (ForgetEnrichment.to V (G.obj u))
  let y' : C := VMonoidalCategory.vTensorObj V b (ForgetEnrichment.to V (G.obj v))
  let xy' : C := VMonoidalCategory.vTensorObj V ab (ForgetEnrichment.to V (G.obj (u ⊗ v)))
  let x'y' : C := VMonoidalCategory.vTensorObj V x' y'
  let νxy : ForgetEnrichment.of V xy' ⟶ ForgetEnrichment.of V x'y' := (idBar.vTensorIso x y).hom
  let νxy' : (((vhatForgetEquiv V).inverse ⋙ L₁.forget) ⋙
      tensorLeft (ForgetEnrichment.of V ab)).obj (u ⊗ v) ⟶ ForgetEnrichment.of V x'y' := νxy
  have hcompInc : ((inclusionVFunctor V C).forget.map νxy ≫
        ((inclusionVMonoidalFunctor V C).vTensorIso x' y').hom) =
      completionMkHom νxy (λ_ (𝟙_ V)).inv := by
    rw [inclusionVFunctor_forget_map νxy]
    -- Unfold `(inclusionVMonoidalFunctor V C).vTensorIso` to `completionMkHom`
    change completionMkHom νxy (𝟙 (𝟙_ V)) ≫ completionMkHom (𝟙 _) (λ_ (𝟙_ V)).inv = _
    rw [completionMkHom_comp, Category.comp_id, Category.id_comp]
  refine Eq.trans (congrArg
    (ForgetEnrichment.homOf V (τ.app (VMonoidalCategory.vTensorObj V x y)) ≫ ·) hcompInc) ?_
  refine Eq.trans ?_ (Category.id_comp _).symm
  -- Unfold tensor objects in `Completion V C` and `(idBar ∘ I).obj`
  change (ForgetEnrichment.homOf V (τ.app (Completion.mk ab (u ⊗ v))) :
        ForgetEnrichment.of V (Completion.mk ab (u ⊗ v)) ⟶
          ForgetEnrichment.of V (Completion.mk xy' (𝟙_ V))) ≫
      completionMkHom νxy (λ_ (𝟙_ V)).inv =
    (ForgetEnrichment.homOf V (τ.app x) :
        ForgetEnrichment.of V x ⟶ ForgetEnrichment.of V (Completion.mk x' (𝟙_ V))) ⊗ₘ
      (ForgetEnrichment.homOf V (τ.app y) :
        ForgetEnrichment.of V y ⟶ ForgetEnrichment.of V (Completion.mk y' (𝟙_ V)))
  apply forgetEnrichment_hom_ext (V := V)
  apply uncurry'_injective (X := u ⊗ v)
  have hLHS : uncurry' (X := u ⊗ v) (ForgetEnrichment.homTo V
        ((ForgetEnrichment.homOf V (τ.app (Completion.mk ab (u ⊗ v))) :
            ForgetEnrichment.of V (Completion.mk ab (u ⊗ v)) ⟶
              ForgetEnrichment.of V (Completion.mk xy' (𝟙_ V))) ≫
          completionMkHom νxy (λ_ (𝟙_ V)).inv)) =
      ((biclosedAdjL hbi adj1 ab).homEquiv (u ⊗ v) (ForgetEnrichment.of V x'y') νxy') ≫
        (ρ_ (ab ⟶[V] x'y')).inv ≫ ((ab ⟶[V] x'y') ◁ (λ_ (𝟙_ V)).inv) := by
    rw [uncurry'_homTo_comp_completion, uncurry'_homTo_completionMkHom]
    have hτab : uncurry' (X := u ⊗ v) (ForgetEnrichment.homTo V
          (ForgetEnrichment.homOf V (τ.app (Completion.mk ab (u ⊗ v))) :
            ForgetEnrichment.of V (Completion.mk ab (u ⊗ v)) ⟶
              ForgetEnrichment.of V (Completion.mk xy' (𝟙_ V)))) =
        bAdjLUnit hbi adj1 ab (u ⊗ v) ≫ (ρ_ (ab ⟶[V] xy')).inv := by
      -- Unfold `τ.app` to `curry' (vadjUnit ...)`
      change uncurry' (X := u ⊗ v) (curry' (vadjUnit vadjC ab (u ⊗ v) ≫ _)) = _
      rw [uncurry'_curry', vTensorLeftVAdj_unit_eq hbi vadj1 ab (u ⊗ v)]; rfl
    rw [hτab]
    have hm : (biclosedAdjL hbi adj1 ab).homEquiv (u ⊗ v) (ForgetEnrichment.of V x'y') νxy' =
        bAdjLUnit hbi adj1 ab (u ⊗ v) ≫ ePostComp (V := V) ab (ForgetEnrichment.homTo V νxy) := by
      rw [Adjunction.homEquiv_unit, biclosed_adjL_unit_app]; rfl
    rw [hm]
    dsimp only [ePostComp]
    monoidal
  rw [hLHS, tauVMonoidalNatTrans_vTensor_RHS hbi vadj1 x y]
  congr 1
  apply ((biclosedAdjL hbi adj1 ab).homEquiv (u ⊗ v) (ForgetEnrichment.of V x'y')).symm.injective
  rw [Equiv.symm_apply_apply]
  have hnat := (biclosedAdjL hbi adj1 ab).homEquiv_naturality_left_symm
    (bAdjLUnit hbi adj1 a u ⊗ₘ bAdjLUnit hbi adj1 b v)
    (VMonoidalCategory.vTensorHom a x' b y')
  have hvt := biclosed_vTensorHom_mate_symm hbi adj1 a x' b y'
  refine Eq.symm <| hnat.trans <| (congrArg _ hvt).trans ?_
  exact tauVMonoidalNatTrans_vTensor_mate hbi vadj1 x y

/-- **Lemma 8.4 (`lem:TauIsMonoidal`)**: For a biclosed `V`-monoidal category `C` whose unit
representable `R^{1_C}` admits a left `V`-adjoint `L₁`, the `1_V`-graded `V`-natural
transformation `τ : id^{C̄} ⇒ id̄^C ∘ I` of Lemma 5.9 is `V`-monoidal. -/
@[expose]
noncomputable def tauVMonoidalNatTrans (hbi : IsBiclosedVMonoidal V C)
    {L₁ : EnrichedFunctor V V C}
    (vadj1 : VAdjunction L₁ (vRepFunctor V C (VMonoidalCategory.vUnit V))) :
    VMonoidalNatTrans (VMonoidalFunctor.id V (Completion V C))
      ((liftToCompletionVMonoidal hbi vadj1 (VMonoidalFunctor.id V C)).comp
        (inclusionVMonoidalFunctor V C)) where
  toVNatTrans := tauVNatTrans (vTensorLeftVFun L₁) (vTensorLeftVAdj hbi vadj1)
  vUnit := by exact tauVMonoidalNatTrans_vUnit hbi vadj1
  vTensor x y := by exact tauVMonoidalNatTrans_vTensor hbi vadj1 x y

end TauMonoidal

/-! ### Part 2: Theorem 8.5 (Corollary 1.7) and Corollaries 8.6–8.7 -/

section VMonoidalEquivalences

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V] [MonoidalClosed V]
variable {C : Type uC} [EnrichedCategory V C] [VMonoidalCategory V C]

attribute [local instance] MonoidalClosed.enrichedCategorySelf
attribute [local instance] vhatVMonoidal

/-- **Theorem 8.5 / Corollary 1.7 (`thm:EquivalentConditionsForVMonoidalCComplete`)**:
For a tensored biclosed `V`-monoidal category `C` (given via a left `V`-adjoint `L₁` to
`R^{1_C}`), the following four conditions are equivalent:
1. Every `V`-representable functor `R^a : C → V̂` is tensored.
2. The inclusion `V`-monoidal functor `I : C → C̄` is tensored.
3. The `1_V`-graded `V`-monoidal natural transformation `τ : id^{C̄} ⇒ id̄^C ∘ I` is an
   isomorphism.
4. `I : C → C̄` and `id̄^C : C̄ → C` witness a `V`-monoidal equivalence `C ≃_V^⊗ C̄`. -/
theorem vMonoidalComplete_tfae (hbi : IsBiclosedVMonoidal V C)
    {L₁ : EnrichedFunctor V V C}
    (vadj1 : VAdjunction L₁ (vRepFunctor V C (VMonoidalCategory.vUnit V))) :
    let LV := vTensorLeftVFun L₁
    let vadj := vTensorLeftVAdj hbi vadj1
    let L_C := fun a : C => (vhatForgetEquiv V).inverse ⋙ (LV a).forget
    let adj_C := fun a : C => underlyingAdjOfVRepVAdj (vadj a)
    List.TFAE
      [ ∀ a : C, IsTensoredVFunctor L_C adj_C (vhatLeftFunctor V) (vhatLeftAdj V)
          (vRepFunctor V C a),
        IsTensoredVFunctor L_C adj_C completionLeftFunctor completionLeftAdj
          (inclusionVFunctor V C),
        ∀ x : Completion V C,
          IsIso (ForgetEnrichment.homOf V ((tauVMonoidalNatTrans hbi vadj1).toVNatTrans.app x)),
        ∃ e : VMonoidalEquivalence V C (Completion V C),
          e.functor = inclusionVMonoidalFunctor V C ∧
          e.inverse = liftToCompletionVMonoidal hbi vadj1 (VMonoidalFunctor.id V C) ] := by
  intro LV vadj L_C adj_C
  have htfae5 := whenTensoredIsEquivalentToCompletion LV vadj
  tfae_have 1 ↔ 2 := htfae5.out 1 2
  tfae_have 2 ↔ 3 := by
    have h23 := htfae5.out 2 3
    exact h23
  tfae_have 3 → 4 := by
    intro h3
    let τM := tauVMonoidalNatTrans hbi vadj1
    let τIso : VMonoidalNatIso (VMonoidalFunctor.id V (Completion V C))
        ((liftToCompletionVMonoidal hbi vadj1 (VMonoidalFunctor.id V C)).comp
          (inclusionVMonoidalFunctor V C)) :=
      { toVNatIso := VNatIso.ofIsIso τM.toVNatTrans h3
        vUnit := by rw [VNatIso.ofIsIso_hom]; exact τM.vUnit
        vTensor a b := by rw [VNatIso.ofIsIso_hom]; exact τM.vTensor a b }
    exact ⟨{
      functor := inclusionVMonoidalFunctor V C
      inverse := liftToCompletionVMonoidal hbi vadj1 (VMonoidalFunctor.id V C)
      unitIso := inclusionCompLiftVMonoidalIso hbi vadj1 (VMonoidalFunctor.id V C)
      counitIso := τIso.symm }, rfl, rfl⟩
  tfae_have 4 → 1 := by
    rintro ⟨e, hfun, hinv⟩
    have heV : ∃ e' : VEquivalence V C (Completion V C),
        e'.functor = inclusionVFunctor V C ∧
        e'.inverse = liftToCompletion LV vadj (EnrichedFunctor.id V C) :=
      ⟨e.toVEquivalence, congrArg VMonoidalFunctor.toVFunctor hfun,
        congrArg VMonoidalFunctor.toVFunctor hinv⟩
    exact (htfae5.out 4 1).mp heV
  tfae_finish

/-- **Corollary 8.7 (`cor:TensoredCompleteWhenVRigid`), explicit construction**: When `V` is
rigid and `C` is a biclosed `V`-monoidal category whose unit representable `R^{1_C}` admits a
left `V`-adjoint `L₁`, `I : C → C̄` and `id̄^C : C̄ → C` form a `V`-monoidal equivalence
`C ≃_V^⊗ C̄`. -/
theorem self_vMonoidalEquiv_completion_of_rigid_vadj [LeftRigidCategory V]
    (hbi : IsBiclosedVMonoidal V C) {L₁ : EnrichedFunctor V V C}
    (vadj1 : VAdjunction L₁ (vRepFunctor V C (VMonoidalCategory.vUnit V))) :
    ∃ e : VMonoidalEquivalence V C (Completion V C),
      e.functor = inclusionVMonoidalFunctor V C ∧
      e.inverse = liftToCompletionVMonoidal hbi vadj1 (VMonoidalFunctor.id V C) := by
  have htfae := vMonoidalComplete_tfae hbi vadj1
  exact (htfae.out 1 4).mp (vRepFunctor_isTensored_of_leftRigid (vTensorLeftVFun L₁)
    (vTensorLeftVAdj hbi vadj1))

/-- **Corollary 8.7 (`cor:TensoredCompleteWhenVRigid`)**: When `V` is rigid, every tensored
biclosed `V`-monoidal category `C` is `V`-monoidally equivalent to its completion `C̄`. -/
theorem self_vMonoidalEquiv_completion_of_rigid [RigidCategory V]
    (hbi : IsBiclosedVMonoidal V C) (htens : IsTensored V C) :
    Nonempty (VMonoidalEquivalence V C (Completion V C)) := by
  obtain ⟨L₁, ⟨vadj1⟩⟩ := (biclosed_isTensored_iff_repUnit_leftVAdj hbi).mp htens
  obtain ⟨e, _, _⟩ := self_vMonoidalEquiv_completion_of_rigid_vadj hbi vadj1
  exact ⟨e⟩

/-- **Corollary 8.6 (`cor:DoubleCompletionVMonoidalEquiv`)**: When `V` is rigid and `C` is a
biclosed `V`-monoidal category, `C̄` is `V`-monoidally equivalent to `C̄̄`. -/
theorem completion_completion_vMonoidalEquiv_of_rigid [RigidCategory V]
    (hbi : IsBiclosedVMonoidal V C) :
    Nonempty (VMonoidalEquivalence V (Completion V C) (Completion V (Completion V C))) :=
  self_vMonoidalEquiv_completion_of_rigid
    (completion_isBiclosedVMonoidal_of_rigid hbi)
    (completion_isTensored (V := V) (C := C))

end VMonoidalEquivalences

end

end Papers.arxiv_1809_09782
