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

public import Papers.arxiv_1809_09782.CompletionVMonoidalNat

import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Universal Property of Completion for `V`-Monoidal Categories (Section 8, Theorem 8.3)

This file formalizes **Theorem 8.3** (`thm:UniversalPropertyForVMonoidal`) of
Morrison–Penneys–Plavnik (`arXiv:1809.09782v1`):
- `liftVTensorIso` and `liftToCompletionVMonoidal`: given a `V`-monoidal functor `F : C → D`
  into a centrally closed `V`-monoidal category `D` whose unit representable `R^{1_D}` admits a left
  `V`-adjoint `L₁`, the lifted `V`-functor `F̄ : C̄ → D` admits a strong `V`-monoidal structure.
- `inclusionCompLiftVMonoidalIso`: the `V`-natural isomorphism `σ : F ≅ I ∘ F̄` of
  Proposition 5.7 is `V`-monoidal.
- `universalPropertyForVMonoidal` and `universalPropertyForVMonoidal_of_isTensored`: universal
  property of the completion `C̄` for `V`-monoidal categories.
-/

namespace Papers.arxiv_1809_09782

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
open CategoryTheory.EnrichedCategory CategoryTheory.MonoidalClosed

universe vV uV uC uD

public section

/-! ### Part 1: Theorem 8.3 — Universal Property of Completion for `V`-Monoidal Categories -/

section UniversalProperty

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V] [MonoidalClosed V]
variable {C : Type uC} [EnrichedCategory V C] [VMonoidalCategory V C]
variable {D : Type uD} [EnrichedCategory V D] [VMonoidalCategory V D]

attribute [local instance] MonoidalClosed.enrichedCategorySelf
attribute [local instance] vhatVMonoidal

private lemma liftToCompletionVMonoidal_vAssoc_L1 (hbiD : IsCentralClosedVMonoidal V D)
    {L₁ : EnrichedFunctor V V D}
    (vadj1 : VAdjunction L₁ (vRepFunctor V D (VMonoidalCategory.vUnit V)))
    (F : VMonoidalFunctor V C D) (x y z : Completion V C) :
    let adj1 := underlyingAdjOfVRepVAdj vadj1
    let G := (vhatForgetEquiv V).inverse ⋙ L₁.forget
    let a := x.obj; let b := y.obj; let c := z.obj
    let u := x.act; let v := y.act; let w := z.act
    let Fa := ForgetEnrichment.of V (F.toVFunctor.obj a)
    let Fb := ForgetEnrichment.of V (F.toVFunctor.obj b)
    let Fc := ForgetEnrichment.of V (F.toVFunctor.obj c)
    let Fbc := ForgetEnrichment.of V (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V b c))
    let Gu := G.obj u; let Gv := G.obj v; let Gw := G.obj w
    let fAss : ForgetEnrichment.of V (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V
        (VMonoidalCategory.vTensorObj V a b) c)) ⟶
        ForgetEnrichment.of V (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V a
          (VMonoidalCategory.vTensorObj V b c))) :=
      F.toVFunctor.forget.map (VMonoidalCategory.vAssociator (V := V) a b c).hom
    let e_u_Fbc : Fbc ⊗ Gu ⟶ Gu ⊗ Fbc := (centerHalfBraiding hbiD adj1 u Fbc).hom
    let e_v_Fc : Fc ⊗ Gv ⟶ Gv ⊗ Fc := (centerHalfBraiding hbiD adj1 v Fc).hom
    (fAss ⊗ₘ G.map (α_ u v w).hom) ≫
      (((F.vTensorIso a (VMonoidalCategory.vTensorObj V b c)).hom ⊗ₘ
        centerLiftDeltaHom adj1 u (v ⊗ w)) ≫
        (α_ Fa Fbc (Gu ⊗ G.obj (v ⊗ w))).hom ≫
        (Fa ◁ (α_ Fbc Gu (G.obj (v ⊗ w))).inv) ≫
        (Fa ◁ (e_u_Fbc ▷ G.obj (v ⊗ w))) ≫
        (Fa ◁ (α_ Gu Fbc (G.obj (v ⊗ w))).hom) ≫
        (α_ Fa Gu (Fbc ⊗ G.obj (v ⊗ w))).inv) ≫
      ((Fa ⊗ Gu) ◁ (((F.vTensorIso b c).hom ⊗ₘ centerLiftDeltaHom adj1 v w) ≫
        (α_ Fb Fc (Gv ⊗ Gw)).hom ≫
        (Fb ◁ (α_ Fc Gv Gw).inv) ≫
        (Fb ◁ (e_v_Fc ▷ Gw)) ≫
        (Fb ◁ (α_ Gv Fc Gw).hom) ≫
        (α_ Fb Gv (Fc ⊗ Gw)).inv)) =
    (((fAss ≫ (F.vTensorIso a (VMonoidalCategory.vTensorObj V b c)).hom) ⊗ₘ
      (G.map (α_ u v w).hom ≫ centerLiftDeltaHom adj1 u (v ⊗ w) ≫
        (Gu ◁ centerLiftDeltaHom adj1 v w)))) ≫
      (α_ Fa Fbc (Gu ⊗ (Gv ⊗ Gw))).hom ≫
      (Fa ◁ (α_ Fbc Gu (Gv ⊗ Gw)).inv) ≫
      (Fa ◁ ((e_u_Fbc ≫ (Gu ◁ (F.vTensorIso b c).hom)) ▷ (Gv ⊗ Gw))) ≫
      (Fa ◁ (α_ Gu (Fb ⊗ Fc) (Gv ⊗ Gw)).hom) ≫
      (α_ Fa Gu ((Fb ⊗ Fc) ⊗ (Gv ⊗ Gw))).inv ≫
      ((Fa ⊗ Gu) ◁ ((α_ Fb Fc (Gv ⊗ Gw)).hom ≫
        (Fb ◁ (α_ Fc Gv Gw).inv) ≫
        (Fb ◁ (e_v_Fc ▷ Gw)) ≫
        (Fb ◁ (α_ Gv Fc Gw).hom) ≫
        (α_ Fb Gv (Fc ⊗ Gw)).inv)) := by
  intro adj1 G a b c u v w Fa Fb Fc Fbc Gu Gv Gw fAss e_u_Fbc e_v_Fc
  have hswap : (e_u_Fbc ▷ G.obj (v ⊗ w)) ≫ ((Gu ⊗ Fbc) ◁ centerLiftDeltaHom adj1 v w) =
      ((Fbc ⊗ Gu) ◁ centerLiftDeltaHom adj1 v w) ≫ (e_u_Fbc ▷ (Gv ⊗ Gw)) :=
    (whisker_exchange e_u_Fbc (centerLiftDeltaHom adj1 v w)).symm
  have h1 : (fAss ⊗ₘ G.map (α_ u v w).hom) ≫
        (((F.vTensorIso a (VMonoidalCategory.vTensorObj V b c)).hom ⊗ₘ
          centerLiftDeltaHom adj1 u (v ⊗ w)) ≫
          (α_ Fa Fbc (Gu ⊗ G.obj (v ⊗ w))).hom ≫
          (Fa ◁ (α_ Fbc Gu (G.obj (v ⊗ w))).inv) ≫
          (Fa ◁ (e_u_Fbc ▷ G.obj (v ⊗ w))) ≫
          (Fa ◁ (α_ Gu Fbc (G.obj (v ⊗ w))).hom) ≫
          (α_ Fa Gu (Fbc ⊗ G.obj (v ⊗ w))).inv) ≫
        ((Fa ⊗ Gu) ◁ (((F.vTensorIso b c).hom ⊗ₘ centerLiftDeltaHom adj1 v w) ≫
          (α_ Fb Fc (Gv ⊗ Gw)).hom ≫
          (Fb ◁ (α_ Fc Gv Gw).inv) ≫
          (Fb ◁ (e_v_Fc ▷ Gw)) ≫
          (Fb ◁ (α_ Gv Fc Gw).hom) ≫
          (α_ Fb Gv (Fc ⊗ Gw)).inv)) =
      (((fAss ≫ (F.vTensorIso a (VMonoidalCategory.vTensorObj V b c)).hom) ⊗ₘ
        (G.map (α_ u v w).hom ≫ centerLiftDeltaHom adj1 u (v ⊗ w)))) ≫
        (α_ Fa Fbc (Gu ⊗ G.obj (v ⊗ w))).hom ≫
        (Fa ◁ (α_ Fbc Gu (G.obj (v ⊗ w))).inv) ≫
        (Fa ◁ ((e_u_Fbc ▷ G.obj (v ⊗ w)) ≫ ((Gu ⊗ Fbc) ◁ centerLiftDeltaHom adj1 v w))) ≫
        (Fa ◁ ((Gu ◁ (F.vTensorIso b c).hom) ▷ (Gv ⊗ Gw))) ≫
        (Fa ◁ (α_ Gu (Fb ⊗ Fc) (Gv ⊗ Gw)).hom) ≫
        (α_ Fa Gu ((Fb ⊗ Fc) ⊗ (Gv ⊗ Gw))).inv ≫
        ((Fa ⊗ Gu) ◁ ((α_ Fb Fc (Gv ⊗ Gw)).hom ≫
          (Fb ◁ (α_ Fc Gv Gw).inv) ≫
          (Fb ◁ (e_v_Fc ▷ Gw)) ≫
          (Fb ◁ (α_ Gv Fc Gw).hom) ≫
          (α_ Fb Gv (Fc ⊗ Gw)).inv)) := by
    rw [tensorHom_def' (F.vTensorIso b c).hom]
    monoidal
  rw [h1, hswap]
  monoidal

private lemma liftToCompletionVMonoidal_vAssoc_R1 (hbiD : IsCentralClosedVMonoidal V D)
    {L₁ : EnrichedFunctor V V D}
    (vadj1 : VAdjunction L₁ (vRepFunctor V D (VMonoidalCategory.vUnit V)))
    (F : VMonoidalFunctor V C D) (x y z : Completion V C) :
    let adj1 := underlyingAdjOfVRepVAdj vadj1
    let G := (vhatForgetEquiv V).inverse ⋙ L₁.forget
    let a := x.obj; let b := y.obj; let c := z.obj
    let u := x.act; let v := y.act; let w := z.act
    let Fa := ForgetEnrichment.of V (F.toVFunctor.obj a)
    let Fb := ForgetEnrichment.of V (F.toVFunctor.obj b)
    let Fc := ForgetEnrichment.of V (F.toVFunctor.obj c)
    let Fab := ForgetEnrichment.of V (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V a b))
    let Gu := G.obj u; let Gv := G.obj v; let Gw := G.obj w
    let e_u_Fb : Fb ⊗ Gu ⟶ Gu ⊗ Fb := (centerHalfBraiding hbiD adj1 u Fb).hom
    let e_uv_Fc : Fc ⊗ G.obj (u ⊗ v) ⟶ G.obj (u ⊗ v) ⊗ Fc :=
      (centerHalfBraiding hbiD adj1 (u ⊗ v) Fc).hom
    (((F.vTensorIso (VMonoidalCategory.vTensorObj V a b) c).hom ⊗ₘ
        centerLiftDeltaHom adj1 (u ⊗ v) w) ≫
        (α_ Fab Fc (G.obj (u ⊗ v) ⊗ Gw)).hom ≫
        (Fab ◁ (α_ Fc (G.obj (u ⊗ v)) Gw).inv) ≫
        (Fab ◁ (e_uv_Fc ▷ Gw)) ≫
        (Fab ◁ (α_ (G.obj (u ⊗ v)) Fc Gw).hom) ≫
        (α_ Fab (G.obj (u ⊗ v)) (Fc ⊗ Gw)).inv) ≫
      ((((F.vTensorIso a b).hom ⊗ₘ centerLiftDeltaHom adj1 u v) ≫
        (α_ Fa Fb (Gu ⊗ Gv)).hom ≫
        (Fa ◁ (α_ Fb Gu Gv).inv) ≫
        (Fa ◁ (e_u_Fb ▷ Gv)) ≫
        (Fa ◁ (α_ Gu Fb Gv).hom) ≫
        (α_ Fa Gu (Fb ⊗ Gv)).inv) ▷ (Fc ⊗ Gw)) ≫
      (α_ (Fa ⊗ Gu) (Fb ⊗ Gv) (Fc ⊗ Gw)).hom =
    (((F.vTensorIso (VMonoidalCategory.vTensorObj V a b) c).hom ≫
        ((F.vTensorIso a b).hom ▷ Fc)) ⊗ₘ
      centerLiftDeltaHom adj1 (u ⊗ v) w) ≫
      (α_ (Fa ⊗ Fb) Fc (G.obj (u ⊗ v) ⊗ Gw)).hom ≫
      ((Fa ⊗ Fb) ◁ (α_ Fc (G.obj (u ⊗ v)) Gw).inv) ≫
      ((Fa ⊗ Fb) ◁ ((e_uv_Fc ≫ (centerLiftDeltaHom adj1 u v ▷ Fc)) ▷ Gw)) ≫
      ((Fa ⊗ Fb) ◁ (α_ (Gu ⊗ Gv) Fc Gw).hom) ≫
      (α_ (Fa ⊗ Fb) (Gu ⊗ Gv) (Fc ⊗ Gw)).inv ≫
      (((α_ Fa Fb (Gu ⊗ Gv)).hom ≫ (Fa ◁ (α_ Fb Gu Gv).inv) ≫ (Fa ◁ (e_u_Fb ▷ Gv)) ≫
        (Fa ◁ (α_ Gu Fb Gv).hom) ≫ (α_ Fa Gu (Fb ⊗ Gv)).inv) ▷ (Fc ⊗ Gw)) ≫
      (α_ (Fa ⊗ Gu) (Fb ⊗ Gv) (Fc ⊗ Gw)).hom := by
  intro adj1 G a b c u v w Fa Fb Fc Fab Gu Gv Gw e_u_Fb e_uv_Fc
  have hswap : (Fab ◁ (e_uv_Fc ▷ Gw)) ≫ ((F.vTensorIso a b).hom ▷ ((G.obj (u ⊗ v) ⊗ Fc) ⊗ Gw)) =
      ((F.vTensorIso a b).hom ▷ ((Fc ⊗ G.obj (u ⊗ v)) ⊗ Gw)) ≫
        ((Fa ⊗ Fb) ◁ (e_uv_Fc ▷ Gw)) :=
    whisker_exchange (F.vTensorIso a b).hom (e_uv_Fc ▷ Gw)
  have h1 : (((F.vTensorIso (VMonoidalCategory.vTensorObj V a b) c).hom ⊗ₘ
          centerLiftDeltaHom adj1 (u ⊗ v) w) ≫
          (α_ Fab Fc (G.obj (u ⊗ v) ⊗ Gw)).hom ≫
          (Fab ◁ (α_ Fc (G.obj (u ⊗ v)) Gw).inv) ≫
          (Fab ◁ (e_uv_Fc ▷ Gw)) ≫
          (Fab ◁ (α_ (G.obj (u ⊗ v)) Fc Gw).hom) ≫
          (α_ Fab (G.obj (u ⊗ v)) (Fc ⊗ Gw)).inv) ≫
        ((((F.vTensorIso a b).hom ⊗ₘ centerLiftDeltaHom adj1 u v) ≫
          (α_ Fa Fb (Gu ⊗ Gv)).hom ≫
          (Fa ◁ (α_ Fb Gu Gv).inv) ≫
          (Fa ◁ (e_u_Fb ▷ Gv)) ≫
          (Fa ◁ (α_ Gu Fb Gv).hom) ≫
          (α_ Fa Gu (Fb ⊗ Gv)).inv) ▷ (Fc ⊗ Gw)) ≫
        (α_ (Fa ⊗ Gu) (Fb ⊗ Gv) (Fc ⊗ Gw)).hom =
      ((F.vTensorIso (VMonoidalCategory.vTensorObj V a b) c).hom ⊗ₘ
        centerLiftDeltaHom adj1 (u ⊗ v) w) ≫
        (α_ Fab Fc (G.obj (u ⊗ v) ⊗ Gw)).hom ≫
        (Fab ◁ (α_ Fc (G.obj (u ⊗ v)) Gw).inv) ≫
        ((Fab ◁ (e_uv_Fc ▷ Gw)) ≫
          ((F.vTensorIso a b).hom ▷ ((G.obj (u ⊗ v) ⊗ Fc) ⊗ Gw))) ≫
        ((Fa ⊗ Fb) ◁ ((centerLiftDeltaHom adj1 u v ▷ Fc) ▷ Gw)) ≫
        ((Fa ⊗ Fb) ◁ (α_ (Gu ⊗ Gv) Fc Gw).hom) ≫
        (α_ (Fa ⊗ Fb) (Gu ⊗ Gv) (Fc ⊗ Gw)).inv ≫
        (((α_ Fa Fb (Gu ⊗ Gv)).hom ≫ (Fa ◁ (α_ Fb Gu Gv).inv) ≫ (Fa ◁ (e_u_Fb ▷ Gv)) ≫
          (Fa ◁ (α_ Gu Fb Gv).hom) ≫ (α_ Fa Gu (Fb ⊗ Gv)).inv) ▷ (Fc ⊗ Gw)) ≫
        (α_ (Fa ⊗ Gu) (Fb ⊗ Gv) (Fc ⊗ Gw)).hom := by
    rw [tensorHom_def (F.vTensorIso a b).hom]
    monoidal
  rw [h1, hswap, tensorHom_def' ((F.vTensorIso (VMonoidalCategory.vTensorObj V a b) c).hom ≫ _),
    tensorHom_def' (F.vTensorIso (VMonoidalCategory.vTensorObj V a b) c).hom]
  monoidal

private lemma liftToCompletionVMonoidal_vAssociativity (hbiD : IsCentralClosedVMonoidal V D)
    {L₁ : EnrichedFunctor V V D}
    (vadj1 : VAdjunction L₁ (vRepFunctor V D (VMonoidalCategory.vUnit V)))
    (F : VMonoidalFunctor V C D) (x y z : Completion V C) :
    let Fbar := liftToCompletion (vTensorLeftVFun L₁) (vTensorLeftVAdj hbiD vadj1) F.toVFunctor
    let μ := liftVTensorIso hbiD vadj1 F
    Fbar.forget.map (VMonoidalCategory.vAssociator (V := V) x y z).hom ≫
      (μ x (VMonoidalCategory.vTensorObj V y z)).hom ≫
      (ForgetEnrichment.of V (Fbar.obj x) ◁ (μ y z).hom) =
    (μ (VMonoidalCategory.vTensorObj V x y) z).hom ≫
      ((μ x y).hom ▷ ForgetEnrichment.of V (Fbar.obj z)) ≫
      (VMonoidalCategory.vAssociator (V := V) (Fbar.obj x) (Fbar.obj y) (Fbar.obj z)).hom := by
  let adj1 := underlyingAdjOfVRepVAdj vadj1
  let G := (vhatForgetEquiv V).inverse ⋙ L₁.forget
  let a := x.obj; let b := y.obj; let c := z.obj
  let u := x.act; let v := y.act; let w := z.act
  let Fa := ForgetEnrichment.of V (F.toVFunctor.obj a)
  let Fb := ForgetEnrichment.of V (F.toVFunctor.obj b)
  let Fc := ForgetEnrichment.of V (F.toVFunctor.obj c)
  let Fbc := ForgetEnrichment.of V (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V b c))
  let Fab := ForgetEnrichment.of V (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V a b))
  let Gu := G.obj u; let Gv := G.obj v; let Gw := G.obj w
  let fAss : ForgetEnrichment.of V (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V
      (VMonoidalCategory.vTensorObj V a b) c)) ⟶
      ForgetEnrichment.of V (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V a
        (VMonoidalCategory.vTensorObj V b c))) :=
    F.toVFunctor.forget.map (VMonoidalCategory.vAssociator (V := V) a b c).hom
  have hmap : (liftToCompletion (vTensorLeftVFun L₁) (vTensorLeftVAdj hbiD vadj1)
        F.toVFunctor).forget.map (VMonoidalCategory.vAssociator (V := V) x y z).hom =
      fAss ⊗ₘ G.map (α_ u v w).hom :=
    liftToCompletion_forget_map_completionMkHom hbiD vadj1 F.toVFunctor
      (VMonoidalCategory.vAssociator (V := V) a b c).hom (α_ u v w).hom
  dsimp only
  rw [hmap]
  let e_u_Fbc : Fbc ⊗ Gu ⟶ Gu ⊗ Fbc := (centerHalfBraiding hbiD adj1 u Fbc).hom
  let e_u_Fb : Fb ⊗ Gu ⟶ Gu ⊗ Fb := (centerHalfBraiding hbiD adj1 u Fb).hom
  let e_u_Fc : Fc ⊗ Gu ⟶ Gu ⊗ Fc := (centerHalfBraiding hbiD adj1 u Fc).hom
  let e_v_Fc : Fc ⊗ Gv ⟶ Gv ⊗ Fc := (centerHalfBraiding hbiD adj1 v Fc).hom
  let e_uv_Fc : Fc ⊗ G.obj (u ⊗ v) ⟶ G.obj (u ⊗ v) ⊗ Fc :=
    (centerHalfBraiding hbiD adj1 (u ⊗ v) Fc).hom
  -- Unfold `liftVTensorIso` and associator on both sides of the pentagon
  change (fAss ⊗ₘ G.map (α_ u v w).hom) ≫
      (((F.vTensorIso a (VMonoidalCategory.vTensorObj V b c)).hom ⊗ₘ
        centerLiftDeltaHom adj1 u (v ⊗ w)) ≫
        (α_ Fa Fbc (Gu ⊗ G.obj (v ⊗ w))).hom ≫
        (Fa ◁ (α_ Fbc Gu (G.obj (v ⊗ w))).inv) ≫
        (Fa ◁ (e_u_Fbc ▷ G.obj (v ⊗ w))) ≫
        (Fa ◁ (α_ Gu Fbc (G.obj (v ⊗ w))).hom) ≫
        (α_ Fa Gu (Fbc ⊗ G.obj (v ⊗ w))).inv) ≫
      ((Fa ⊗ Gu) ◁ (((F.vTensorIso b c).hom ⊗ₘ centerLiftDeltaHom adj1 v w) ≫
        (α_ Fb Fc (Gv ⊗ Gw)).hom ≫
        (Fb ◁ (α_ Fc Gv Gw).inv) ≫
        (Fb ◁ (e_v_Fc ▷ Gw)) ≫
        (Fb ◁ (α_ Gv Fc Gw).hom) ≫
        (α_ Fb Gv (Fc ⊗ Gw)).inv)) =
    (((F.vTensorIso (VMonoidalCategory.vTensorObj V a b) c).hom ⊗ₘ
        centerLiftDeltaHom adj1 (u ⊗ v) w) ≫
        (α_ Fab Fc (G.obj (u ⊗ v) ⊗ Gw)).hom ≫
        (Fab ◁ (α_ Fc (G.obj (u ⊗ v)) Gw).inv) ≫
        (Fab ◁ (e_uv_Fc ▷ Gw)) ≫
        (Fab ◁ (α_ (G.obj (u ⊗ v)) Fc Gw).hom) ≫
        (α_ Fab (G.obj (u ⊗ v)) (Fc ⊗ Gw)).inv) ≫
      ((((F.vTensorIso a b).hom ⊗ₘ centerLiftDeltaHom adj1 u v) ≫
        (α_ Fa Fb (Gu ⊗ Gv)).hom ≫
        (Fa ◁ (α_ Fb Gu Gv).inv) ≫
        (Fa ◁ (e_u_Fb ▷ Gv)) ≫
        (Fa ◁ (α_ Gu Fb Gv).hom) ≫
        (α_ Fa Gu (Fb ⊗ Gv)).inv) ▷ (Fc ⊗ Gw)) ≫
      (α_ (Fa ⊗ Gu) (Fb ⊗ Gv) (Fc ⊗ Gw)).hom
  have hnat_u : e_u_Fbc ≫ (Gu ◁ (F.vTensorIso b c).hom) =
      ((F.vTensorIso b c).hom ▷ Gu) ≫ (centerHalfBraiding hbiD adj1 u (Fb ⊗ Fc)).hom :=
    (centerHalfBraiding_naturality hbiD adj1 u (F.vTensorIso b c).hom).symm
  have hmon_u : (centerHalfBraiding hbiD adj1 u (Fb ⊗ Fc)).hom =
      (α_ Fb Fc Gu).hom ≫ (Fb ◁ e_u_Fc) ≫ (α_ Fb Gu Fc).inv ≫
        (e_u_Fb ▷ Fc) ≫ (α_ Gu Fb Fc).hom :=
    centerHalfBraiding_monoidal hbiD adj1 u Fb Fc
  have hdel_c : e_uv_Fc ≫ (centerLiftDeltaHom adj1 u v ▷ Fc) =
      (Fc ◁ centerLiftDeltaHom adj1 u v) ≫ (α_ Fc Gu Gv).inv ≫ (e_u_Fc ▷ Gv) ≫
        (α_ Gu Fc Gv).hom ≫ (Gu ◁ e_v_Fc) ≫ (α_ Gu Gv Fc).inv :=
    centerHalfBraiding_tensor_comp_delta hbiD adj1 u v Fc
  rw [liftToCompletionVMonoidal_vAssoc_L1 hbiD vadj1 F x y z, hnat_u, hmon_u]
  have hL2 : (((fAss ≫ (F.vTensorIso a (VMonoidalCategory.vTensorObj V b c)).hom) ⊗ₘ
        (G.map (α_ u v w).hom ≫ centerLiftDeltaHom adj1 u (v ⊗ w) ≫
          (Gu ◁ centerLiftDeltaHom adj1 v w)))) ≫
        (α_ Fa Fbc (Gu ⊗ (Gv ⊗ Gw))).hom ≫
        (Fa ◁ (α_ Fbc Gu (Gv ⊗ Gw)).inv) ≫
        (Fa ◁ ((((F.vTensorIso b c).hom ▷ Gu) ≫ (α_ Fb Fc Gu).hom ≫ (Fb ◁ e_u_Fc) ≫
          (α_ Fb Gu Fc).inv ≫ (e_u_Fb ▷ Fc) ≫ (α_ Gu Fb Fc).hom) ▷ (Gv ⊗ Gw))) ≫
        (Fa ◁ (α_ Gu (Fb ⊗ Fc) (Gv ⊗ Gw)).hom) ≫
        (α_ Fa Gu ((Fb ⊗ Fc) ⊗ (Gv ⊗ Gw))).inv ≫
        ((Fa ⊗ Gu) ◁ ((α_ Fb Fc (Gv ⊗ Gw)).hom ≫
          (Fb ◁ (α_ Fc Gv Gw).inv) ≫
          (Fb ◁ (e_v_Fc ▷ Gw)) ≫
          (Fb ◁ (α_ Gv Fc Gw).hom) ≫
          (α_ Fb Gv (Fc ⊗ Gw)).inv)) =
      (((fAss ≫ (F.vTensorIso a (VMonoidalCategory.vTensorObj V b c)).hom ≫
          (Fa ◁ (F.vTensorIso b c).hom)) ⊗ₘ
        (G.map (α_ u v w).hom ≫ centerLiftDeltaHom adj1 u (v ⊗ w) ≫
          (Gu ◁ centerLiftDeltaHom adj1 v w)))) ≫
        (α_ Fa (Fb ⊗ Fc) (Gu ⊗ (Gv ⊗ Gw))).hom ≫
        (Fa ◁ (α_ (Fb ⊗ Fc) Gu (Gv ⊗ Gw)).inv) ≫
        (Fa ◁ (((α_ Fb Fc Gu).hom ≫ (Fb ◁ e_u_Fc) ≫ (α_ Fb Gu Fc).inv ≫
          (e_u_Fb ▷ Fc) ≫ (α_ Gu Fb Fc).hom) ▷ (Gv ⊗ Gw))) ≫
        (Fa ◁ (α_ Gu (Fb ⊗ Fc) (Gv ⊗ Gw)).hom) ≫
        (α_ Fa Gu ((Fb ⊗ Fc) ⊗ (Gv ⊗ Gw))).inv ≫
        ((Fa ⊗ Gu) ◁ ((α_ Fb Fc (Gv ⊗ Gw)).hom ≫
          (Fb ◁ (α_ Fc Gv Gw).inv) ≫
          (Fb ◁ (e_v_Fc ▷ Gw)) ≫
          (Fb ◁ (α_ Gv Fc Gw).hom) ≫
          (α_ Fb Gv (Fc ⊗ Gw)).inv)) := by
    rw [tensorHom_def' (fAss ≫ (F.vTensorIso a (VMonoidalCategory.vTensorObj V b c)).hom),
      tensorHom_def' (fAss ≫ (F.vTensorIso a (VMonoidalCategory.vTensorObj V b c)).hom ≫
        (Fa ◁ (F.vTensorIso b c).hom))]
    monoidal
  have hFass : fAss ≫ (F.vTensorIso a (VMonoidalCategory.vTensorObj V b c)).hom ≫
        (Fa ◁ (F.vTensorIso b c).hom) =
      (F.vTensorIso (VMonoidalCategory.vTensorObj V a b) c).hom ≫
        ((F.vTensorIso a b).hom ▷ Fc) ≫ (α_ Fa Fb Fc).hom :=
    F.vAssociativity a b c
  rw [hL2, hFass, centerLift_deltaHom_assoc hbiD adj1 u v w,
    liftToCompletionVMonoidal_vAssoc_R1 hbiD vadj1 F x y z, hdel_c]
  have hswap_ef : (e_u_Fb ▷ (Fc ⊗ Gv)) ≫ ((Gu ⊗ Fb) ◁ e_v_Fc) =
      ((Fb ⊗ Gu) ◁ e_v_Fc) ≫ (e_u_Fb ▷ (Gv ⊗ Fc)) :=
    (whisker_exchange e_u_Fb e_v_Fc).symm
  have hfinL : ((((F.vTensorIso (VMonoidalCategory.vTensorObj V a b) c).hom ≫
          ((F.vTensorIso a b).hom ▷ Fc) ≫ (α_ Fa Fb Fc).hom) ⊗ₘ
        (centerLiftDeltaHom adj1 (u ⊗ v) w ≫ (centerLiftDeltaHom adj1 u v ▷ Gw) ≫
          (α_ Gu Gv Gw).hom)) ≫
        (α_ Fa (Fb ⊗ Fc) (Gu ⊗ (Gv ⊗ Gw))).hom ≫
        (Fa ◁ (α_ (Fb ⊗ Fc) Gu (Gv ⊗ Gw)).inv) ≫
        (Fa ◁ (((α_ Fb Fc Gu).hom ≫ (Fb ◁ e_u_Fc) ≫ (α_ Fb Gu Fc).inv ≫
          (e_u_Fb ▷ Fc) ≫ (α_ Gu Fb Fc).hom) ▷ (Gv ⊗ Gw))) ≫
        (Fa ◁ (α_ Gu (Fb ⊗ Fc) (Gv ⊗ Gw)).hom) ≫
        (α_ Fa Gu ((Fb ⊗ Fc) ⊗ (Gv ⊗ Gw))).inv ≫
        ((Fa ⊗ Gu) ◁ ((α_ Fb Fc (Gv ⊗ Gw)).hom ≫
          (Fb ◁ (α_ Fc Gv Gw).inv) ≫
          (Fb ◁ (e_v_Fc ▷ Gw)) ≫
          (Fb ◁ (α_ Gv Fc Gw).hom) ≫
          (α_ Fb Gv (Fc ⊗ Gw)).inv))) =
      ((((F.vTensorIso (VMonoidalCategory.vTensorObj V a b) c).hom ≫
          ((F.vTensorIso a b).hom ▷ Fc)) ⊗ₘ
        centerLiftDeltaHom adj1 (u ⊗ v) w) ≫
        (α_ (Fa ⊗ Fb) Fc (G.obj (u ⊗ v) ⊗ Gw)).hom ≫
        ((Fa ⊗ Fb) ◁ (α_ Fc (G.obj (u ⊗ v)) Gw).inv) ≫
        ((Fa ⊗ Fb) ◁ (((Fc ◁ centerLiftDeltaHom adj1 u v) ≫ (α_ Fc Gu Gv).inv ≫
          (e_u_Fc ▷ Gv) ≫ (α_ Gu Fc Gv).hom) ▷ Gw)) ≫
        (α_ Fa Fb ((Gu ⊗ (Fc ⊗ Gv)) ⊗ Gw)).hom ≫
        (Fa ◁ (α_ Fb (Gu ⊗ (Fc ⊗ Gv)) Gw).inv) ≫
        (Fa ◁ (((α_ Fb Gu (Fc ⊗ Gv)).inv ≫
          ((e_u_Fb ▷ (Fc ⊗ Gv)) ≫ ((Gu ⊗ Fb) ◁ e_v_Fc)) ≫
          (α_ (Gu ⊗ Fb) Gv Fc).inv ≫ ((α_ Gu Fb Gv).hom ▷ Fc)) ▷ Gw)) ≫
        (Fa ◁ (α_ (Gu ⊗ (Fb ⊗ Gv)) Fc Gw).hom) ≫
        (α_ Fa (Gu ⊗ (Fb ⊗ Gv)) (Fc ⊗ Gw)).inv ≫
        ((α_ Fa Gu (Fb ⊗ Gv)).inv ▷ (Fc ⊗ Gw)) ≫
        (α_ (Fa ⊗ Gu) (Fb ⊗ Gv) (Fc ⊗ Gw)).hom) := by
    rw [tensorHom_def ((F.vTensorIso (VMonoidalCategory.vTensorObj V a b) c).hom ≫ _),
      tensorHom_def ((F.vTensorIso (VMonoidalCategory.vTensorObj V a b) c).hom ≫ _)]
    monoidal
  rw [hfinL, hswap_ef]
  monoidal

private lemma liftToCompletionVMonoidal_vLeftUnitality (hbiD : IsCentralClosedVMonoidal V D)
    {L₁ : EnrichedFunctor V V D}
    (vadj1 : VAdjunction L₁ (vRepFunctor V D (VMonoidalCategory.vUnit V)))
    (F : VMonoidalFunctor V C D) (x : Completion V C) :
    let Fbar := liftToCompletion (vTensorLeftVFun L₁) (vTensorLeftVAdj hbiD vadj1) F.toVFunctor
    let ε := tensorIso F.vUnitIso (centerLiftEtaIso (underlyingAdjOfVRepVAdj vadj1)) ≪≫
      λ_ (ForgetEnrichment.of V (VMonoidalCategory.vUnit V))
    let μ := liftVTensorIso hbiD vadj1 F
    (μ (VMonoidalCategory.vUnit V) x).hom ≫
      (ε.hom ▷ ForgetEnrichment.of V (Fbar.obj x)) ≫
      (VMonoidalCategory.vLeftUnitor (V := V) (Fbar.obj x)).hom =
    Fbar.forget.map (VMonoidalCategory.vLeftUnitor (V := V) x).hom := by
  let adj1 := underlyingAdjOfVRepVAdj vadj1
  let G := (vhatForgetEquiv V).inverse ⋙ L₁.forget
  let a := x.obj; let u := x.act
  let I_C : C := VMonoidalCategory.vUnit V
  let I_D : D := VMonoidalCategory.vUnit V
  let FI := ForgetEnrichment.of V (F.toVFunctor.obj I_C)
  let Fa := ForgetEnrichment.of V (F.toVFunctor.obj a)
  let Gu := G.obj u
  have hmap : (liftToCompletion (vTensorLeftVFun L₁) (vTensorLeftVAdj hbiD vadj1)
        F.toVFunctor).forget.map (VMonoidalCategory.vLeftUnitor (V := V) x).hom =
      F.toVFunctor.forget.map (VMonoidalCategory.vLeftUnitor (V := V) a).hom ⊗ₘ
        G.map (λ_ u).hom :=
    liftToCompletion_forget_map_completionMkHom hbiD vadj1 F.toVFunctor
      (VMonoidalCategory.vLeftUnitor (V := V) a).hom (λ_ u).hom
  dsimp only
  rw [hmap, ← F.vLeftUnitality a, ← centerLift_deltaHom_leftUnitality hbiD adj1 u]
  let e_1_Fa : Fa ⊗ G.obj (𝟙_ V) ⟶ G.obj (𝟙_ V) ⊗ Fa :=
    (centerHalfBraiding hbiD adj1 (𝟙_ V) Fa).hom
  let η : G.obj (𝟙_ V) ⟶ 𝟙_ (ForgetEnrichment V D) := (centerLiftEtaIso adj1).hom
  let fU : FI ⟶ 𝟙_ (ForgetEnrichment V D) := F.vUnitIso.hom
  have hη : e_1_Fa ≫ (η ▷ Fa) = (Fa ◁ η) ≫ (ρ_ Fa).hom ≫ (λ_ Fa).inv :=
    centerHalfBraiding_unit_comp_eta hbiD adj1 Fa
  -- Unfold `liftVTensorIso`, `vUnitIso`, and `vLeftUnitor`
  change (((F.vTensorIso I_C a).hom ⊗ₘ centerLiftDeltaHom adj1 (𝟙_ V) u) ≫
        (α_ FI Fa (G.obj (𝟙_ V) ⊗ Gu)).hom ≫
        (FI ◁ (α_ Fa (G.obj (𝟙_ V)) Gu).inv) ≫
        (FI ◁ (e_1_Fa ▷ Gu)) ≫
        (FI ◁ (α_ (G.obj (𝟙_ V)) Fa Gu).hom) ≫
        (α_ FI (G.obj (𝟙_ V)) (Fa ⊗ Gu)).inv) ≫
      (((fU ⊗ₘ η) ≫ (λ_ (𝟙_ (ForgetEnrichment V D))).hom) ▷ (Fa ⊗ Gu)) ≫
      (λ_ (Fa ⊗ Gu)).hom =
    ((F.vTensorIso I_C a).hom ≫ (fU ▷ Fa) ≫ (λ_ Fa).hom) ⊗ₘ
      (centerLiftDeltaHom adj1 (𝟙_ V) u ≫ (η ▷ Gu) ≫ (λ_ Gu).hom)
  have hmove : (((F.vTensorIso I_C a).hom ⊗ₘ centerLiftDeltaHom adj1 (𝟙_ V) u) ≫
        (α_ FI Fa (G.obj (𝟙_ V) ⊗ Gu)).hom ≫
        (FI ◁ (α_ Fa (G.obj (𝟙_ V)) Gu).inv) ≫
        (FI ◁ (e_1_Fa ▷ Gu)) ≫
        (FI ◁ (α_ (G.obj (𝟙_ V)) Fa Gu).hom) ≫
        (α_ FI (G.obj (𝟙_ V)) (Fa ⊗ Gu)).inv) ≫
      (((fU ⊗ₘ η) ≫ (λ_ (𝟙_ (ForgetEnrichment V D))).hom) ▷ (Fa ⊗ Gu)) ≫
      (λ_ (Fa ⊗ Gu)).hom =
      ((F.vTensorIso I_C a).hom ⊗ₘ centerLiftDeltaHom adj1 (𝟙_ V) u) ≫
        (α_ FI Fa (G.obj (𝟙_ V) ⊗ Gu)).hom ≫
        (FI ◁ (α_ Fa (G.obj (𝟙_ V)) Gu).inv) ≫
        (FI ◁ ((e_1_Fa ≫ (η ▷ Fa)) ▷ Gu)) ≫
        (FI ◁ (α_ (𝟙_ (ForgetEnrichment V D)) Fa Gu).hom) ≫
        (α_ FI (𝟙_ (ForgetEnrichment V D)) (Fa ⊗ Gu)).inv ≫
        (((fU ▷ 𝟙_ (ForgetEnrichment V D)) ≫
          (λ_ (𝟙_ (ForgetEnrichment V D))).hom) ▷ (Fa ⊗ Gu)) ≫
        (λ_ (Fa ⊗ Gu)).hom := by
    dsimp only [I_C, I_D, FI, Fa, Gu, G, e_1_Fa, η, fU]
    rw [tensorHom_def' F.vUnitIso.hom]
    monoidal
  rw [hmove, hη]
  rw [← tensorHom_comp_tensorHom (F.vTensorIso I_C a).hom,
    tensorHom_def' ((fU ▷ Fa) ≫ (λ_ Fa).hom)]
  monoidal

private lemma liftToCompletionVMonoidal_vRightUnitality (hbiD : IsCentralClosedVMonoidal V D)
    {L₁ : EnrichedFunctor V V D}
    (vadj1 : VAdjunction L₁ (vRepFunctor V D (VMonoidalCategory.vUnit V)))
    (F : VMonoidalFunctor V C D) (x : Completion V C) :
    let Fbar := liftToCompletion (vTensorLeftVFun L₁) (vTensorLeftVAdj hbiD vadj1) F.toVFunctor
    let ε := tensorIso F.vUnitIso (centerLiftEtaIso (underlyingAdjOfVRepVAdj vadj1)) ≪≫
      λ_ (ForgetEnrichment.of V (VMonoidalCategory.vUnit V))
    let μ := liftVTensorIso hbiD vadj1 F
    (μ x (VMonoidalCategory.vUnit V)).hom ≫
      (ForgetEnrichment.of V (Fbar.obj x) ◁ ε.hom) ≫
      (VMonoidalCategory.vRightUnitor (V := V) (Fbar.obj x)).hom =
    Fbar.forget.map (VMonoidalCategory.vRightUnitor (V := V) x).hom := by
  let adj1 := underlyingAdjOfVRepVAdj vadj1
  let G := (vhatForgetEquiv V).inverse ⋙ L₁.forget
  let a := x.obj; let u := x.act
  let I_C : C := VMonoidalCategory.vUnit V
  let FI := ForgetEnrichment.of V (F.toVFunctor.obj I_C)
  let Fa := ForgetEnrichment.of V (F.toVFunctor.obj a)
  let Gu := G.obj u
  have hmap : (liftToCompletion (vTensorLeftVFun L₁) (vTensorLeftVAdj hbiD vadj1)
        F.toVFunctor).forget.map (VMonoidalCategory.vRightUnitor (V := V) x).hom =
      F.toVFunctor.forget.map (VMonoidalCategory.vRightUnitor (V := V) a).hom ⊗ₘ
        G.map (ρ_ u).hom :=
    liftToCompletion_forget_map_completionMkHom hbiD vadj1 F.toVFunctor
      (VMonoidalCategory.vRightUnitor (V := V) a).hom (ρ_ u).hom
  dsimp only
  rw [hmap, ← F.vRightUnitality a, ← centerLift_deltaHom_rightUnitality hbiD adj1 u]
  let e_u_FI : FI ⊗ Gu ⟶ Gu ⊗ FI := (centerHalfBraiding hbiD adj1 u FI).hom
  let η : G.obj (𝟙_ V) ⟶ 𝟙_ (ForgetEnrichment V D) := (centerLiftEtaIso adj1).hom
  let fU : FI ⟶ 𝟙_ (ForgetEnrichment V D) := F.vUnitIso.hom
  have hnat : e_u_FI ≫ (Gu ◁ fU) =
      (fU ▷ Gu) ≫ (centerHalfBraiding hbiD adj1 u (𝟙_ (ForgetEnrichment V D))).hom :=
    (centerHalfBraiding_naturality hbiD adj1 u fU).symm
  have hunit : (centerHalfBraiding hbiD adj1 u (𝟙_ (ForgetEnrichment V D))).hom =
      (λ_ Gu).hom ≫ (ρ_ Gu).inv :=
    centerHalfBraiding_tensorUnit hbiD adj1 u
  -- Unfold `liftVTensorIso`, `vUnitIso`, and `vRightUnitor`
  change (((F.vTensorIso a I_C).hom ⊗ₘ centerLiftDeltaHom adj1 u (𝟙_ V)) ≫
        (α_ Fa FI (Gu ⊗ G.obj (𝟙_ V))).hom ≫
        (Fa ◁ (α_ FI Gu (G.obj (𝟙_ V))).inv) ≫
        (Fa ◁ (e_u_FI ▷ G.obj (𝟙_ V))) ≫
        (Fa ◁ (α_ Gu FI (G.obj (𝟙_ V))).hom) ≫
        (α_ Fa Gu (FI ⊗ G.obj (𝟙_ V))).inv) ≫
      ((Fa ⊗ Gu) ◁ ((fU ⊗ₘ η) ≫ (λ_ (𝟙_ (ForgetEnrichment V D))).hom)) ≫
      (ρ_ (Fa ⊗ Gu)).hom =
    ((F.vTensorIso a I_C).hom ≫ (Fa ◁ fU) ≫ (ρ_ Fa).hom) ⊗ₘ
      (centerLiftDeltaHom adj1 u (𝟙_ V) ≫ (Gu ◁ η) ≫ (ρ_ Gu).hom)
  have hmove : (((F.vTensorIso a I_C).hom ⊗ₘ centerLiftDeltaHom adj1 u (𝟙_ V)) ≫
        (α_ Fa FI (Gu ⊗ G.obj (𝟙_ V))).hom ≫
        (Fa ◁ (α_ FI Gu (G.obj (𝟙_ V))).inv) ≫
        (Fa ◁ (e_u_FI ▷ G.obj (𝟙_ V))) ≫
        (Fa ◁ (α_ Gu FI (G.obj (𝟙_ V))).hom) ≫
        (α_ Fa Gu (FI ⊗ G.obj (𝟙_ V))).inv) ≫
      ((Fa ⊗ Gu) ◁ ((fU ⊗ₘ η) ≫ (λ_ (𝟙_ (ForgetEnrichment V D))).hom)) ≫
      (ρ_ (Fa ⊗ Gu)).hom =
      ((F.vTensorIso a I_C).hom ⊗ₘ centerLiftDeltaHom adj1 u (𝟙_ V)) ≫
        (α_ Fa FI (Gu ⊗ G.obj (𝟙_ V))).hom ≫
        (Fa ◁ (α_ FI Gu (G.obj (𝟙_ V))).inv) ≫
        (Fa ◁ ((e_u_FI ≫ (Gu ◁ fU)) ▷ G.obj (𝟙_ V))) ≫
        (Fa ◁ (α_ Gu (𝟙_ (ForgetEnrichment V D)) (G.obj (𝟙_ V))).hom) ≫
        (α_ Fa Gu (𝟙_ (ForgetEnrichment V D) ⊗ G.obj (𝟙_ V))).inv ≫
        ((Fa ⊗ Gu) ◁ ((𝟙_ (ForgetEnrichment V D) ◁ η) ≫
          (λ_ (𝟙_ (ForgetEnrichment V D))).hom)) ≫
        (ρ_ (Fa ⊗ Gu)).hom := by
    rw [tensorHom_def fU η]
    monoidal
  rw [hmove, hnat, hunit]
  rw [← tensorHom_comp_tensorHom (F.vTensorIso a I_C).hom,
    tensorHom_def ((Fa ◁ fU) ≫ (ρ_ Fa).hom)]
  monoidal

/-- **Theorem 8.3 (`thm:UniversalPropertyForVMonoidal`), functor construction**: Given a
`V`-monoidal functor `F : C → D` into a centrally closed `V`-monoidal category `D` whose unit
representable `R^{1_D}` admits a left `V`-adjoint `L₁`, the lifted `V`-functor `F̄ : C̄ → D`
admits the structure of a strong `V`-monoidal functor. -/
@[expose]
noncomputable def liftToCompletionVMonoidal (hbiD : IsCentralClosedVMonoidal V D)
    {L₁ : EnrichedFunctor V V D}
    (vadj1 : VAdjunction L₁ (vRepFunctor V D (VMonoidalCategory.vUnit V)))
    (F : VMonoidalFunctor V C D) :
    VMonoidalFunctor V (Completion V C) D where
  toVFunctor := liftToCompletion (vTensorLeftVFun L₁) (vTensorLeftVAdj hbiD vadj1) F.toVFunctor
  vUnitIso :=
    tensorIso F.vUnitIso (centerLiftEtaIso (underlyingAdjOfVRepVAdj vadj1)) ≪≫
      λ_ (ForgetEnrichment.of V (VMonoidalCategory.vUnit V))
  vTensorIso := liftVTensorIso hbiD vadj1 F
  vAssociativity x y z := by exact liftToCompletionVMonoidal_vAssociativity hbiD vadj1 F x y z
  vLeftUnitality x := by exact liftToCompletionVMonoidal_vLeftUnitality hbiD vadj1 F x
  vRightUnitality x := by exact liftToCompletionVMonoidal_vRightUnitality hbiD vadj1 F x
  vTensorIso_natural x₁ y₁ x₂ y₂ := liftVTensorIso_natural hbiD vadj1 F x₁ y₁ x₂ y₂

/-- **Theorem 8.3 (`thm:UniversalPropertyForVMonoidal`), natural isomorphism**: The `V`-natural
isomorphism `σ : F ≅ I ∘ F̄` of Proposition 5.7 is a `V`-monoidal natural isomorphism. -/
@[expose]
noncomputable def inclusionCompLiftVMonoidalIso (hbiD : IsCentralClosedVMonoidal V D)
    {L₁ : EnrichedFunctor V V D}
    (vadj1 : VAdjunction L₁ (vRepFunctor V D (VMonoidalCategory.vUnit V)))
    (F : VMonoidalFunctor V C D) :
    VMonoidalNatIso F
      ((inclusionVMonoidalFunctor V C).comp (liftToCompletionVMonoidal hbiD vadj1 F)) where
  toVNatIso :=
    inclusionCompLiftIso (vTensorLeftVFun L₁) (vTensorLeftVAdj hbiD vadj1) F.toVFunctor
  vUnit := by
    let adj1 := underlyingAdjOfVRepVAdj vadj1
    let vadjD := vTensorLeftVAdj hbiD vadj1
    let I_C : C := VMonoidalCategory.vUnit V
    let I_D : D := VMonoidalCategory.vUnit V
    let FI := ForgetEnrichment.of V (F.toVFunctor.obj I_C)
    let η := (centerLiftEtaIso adj1).hom
    let ηinv := (centerLiftEtaIso adj1).inv
    have hσ : (ForgetEnrichment.homOf V
          ((inclusionCompLiftIso (vTensorLeftVFun L₁) vadjD F.toVFunctor).hom.app I_C) :
          FI ⟶ FI ⊗ ((vhatForgetEquiv V).inverse ⋙ L₁.forget).obj (𝟙_ V)) =
        (ρ_ FI).inv ≫ (FI ◁ ηinv) := by
      have hu : vadjUnit vadjD (F.toVFunctor.obj I_C) (𝟙_ V) =
          bAdjLUnit hbiD adj1 (F.toVFunctor.obj I_C) (𝟙_ V) :=
        vTensorLeftVAdj_unit_eq hbiD vadj1 (F.toVFunctor.obj I_C) (𝟙_ V)
      dsimp only [inclusionCompLiftIso]
      rw [VNatIso.ofIsIso_hom]
      dsimp only
      rw [hu]
      exact homOf_bAdjLUnit_unit hbiD adj1 (F.toVFunctor.obj I_C)
    have hid : (liftToCompletion (vTensorLeftVFun L₁) vadjD F.toVFunctor).forget.map
          (𝟙 (ForgetEnrichment.of V ((inclusionVFunctor V C).obj I_C))) ≫
          ((F.vUnitIso.hom ⊗ₘ η) ≫ (λ_ (ForgetEnrichment.of V I_D)).hom) =
        (F.vUnitIso.hom ⊗ₘ η) ≫ (λ_ (ForgetEnrichment.of V I_D)).hom := by
      rw [CategoryTheory.Functor.map_id]
      exact Category.id_comp _
    refine Eq.trans (congrArg₂ (· ≫ ·) hσ hid) ?_
    -- Unfold `vUnitIso` of `I ∘ F̄` after substituting `hσ` and `hid`
    change ((ρ_ FI).inv ≫ (FI ◁ ηinv)) ≫
        ((F.vUnitIso.hom ⊗ₘ η) ≫ (λ_ (ForgetEnrichment.of V I_D)).hom) =
      F.vUnitIso.hom
    have hcan : (ρ_ FI).inv ≫ (FI ◁ ηinv) ≫ (F.vUnitIso.hom ⊗ₘ η) ≫
          (λ_ (ForgetEnrichment.of V I_D)).hom =
        (ρ_ FI).inv ≫ (FI ◁ (ηinv ≫ η)) ≫ (F.vUnitIso.hom ▷ 𝟙_ (ForgetEnrichment V D)) ≫
          (λ_ (ForgetEnrichment.of V I_D)).hom := by
      rw [tensorHom_def' F.vUnitIso.hom]
      monoidal
    rw [Category.assoc, hcan, Iso.inv_hom_id]
    -- Identify `ForgetEnrichment.of V I_D` with `𝟙_ (ForgetEnrichment V D)`
    change (ρ_ FI).inv ≫ (FI ◁ 𝟙 (𝟙_ (ForgetEnrichment V D))) ≫
      (F.vUnitIso.hom ▷ 𝟙_ (ForgetEnrichment V D)) ≫
      (λ_ (𝟙_ (ForgetEnrichment V D))).hom = F.vUnitIso.hom
    monoidal
  vTensor a b := by
    let adj1 := underlyingAdjOfVRepVAdj vadj1
    let vadjD := vTensorLeftVAdj hbiD vadj1
    let G := (vhatForgetEquiv V).inverse ⋙ L₁.forget
    let Fa := ForgetEnrichment.of V (F.toVFunctor.obj a)
    let Fb := ForgetEnrichment.of V (F.toVFunctor.obj b)
    let ab := VMonoidalCategory.vTensorObj V a b
    let Fab := ForgetEnrichment.of V (F.toVFunctor.obj ab)
    let η := (centerLiftEtaIso adj1).hom
    let ηinv := (centerLiftEtaIso adj1).inv
    have hσ : ∀ x : C, (ForgetEnrichment.homOf V
          ((inclusionCompLiftIso (vTensorLeftVFun L₁) vadjD F.toVFunctor).hom.app x) :
          ForgetEnrichment.of V (F.toVFunctor.obj x) ⟶
            ForgetEnrichment.of V (F.toVFunctor.obj x) ⊗ G.obj (𝟙_ V)) =
        (ρ_ (ForgetEnrichment.of V (F.toVFunctor.obj x))).inv ≫
          (ForgetEnrichment.of V (F.toVFunctor.obj x) ◁ ηinv) := fun x => by
      have hu : vadjUnit vadjD (F.toVFunctor.obj x) (𝟙_ V) =
          bAdjLUnit hbiD adj1 (F.toVFunctor.obj x) (𝟙_ V) :=
        vTensorLeftVAdj_unit_eq hbiD vadj1 (F.toVFunctor.obj x) (𝟙_ V)
      dsimp only [inclusionCompLiftIso]
      rw [VNatIso.ofIsIso_hom]
      dsimp only
      rw [hu]
      exact homOf_bAdjLUnit_unit hbiD adj1 (F.toVFunctor.obj x)
    have hmap : (liftToCompletion (vTensorLeftVFun L₁) vadjD F.toVFunctor).forget.map
          ((inclusionVMonoidalFunctor V C).vTensorIso a b).hom =
        𝟙 Fab ⊗ₘ G.map (λ_ (𝟙_ V)).inv := by
      have h1 := liftToCompletion_forget_map_completionMkHom hbiD vadj1 F.toVFunctor
        (𝟙 (ForgetEnrichment.of V ab)) (λ_ (𝟙_ V)).inv
      rw [CategoryTheory.Functor.map_id] at h1
      exact h1
    have hGη : ηinv ≫ G.map (λ_ (𝟙_ V)).inv ≫ centerLiftDeltaHom adj1 (𝟙_ V) (𝟙_ V) =
        (λ_ (𝟙_ (ForgetEnrichment V D))).inv ≫ (ηinv ⊗ₘ ηinv) := by
      have hl := centerLift_deltaHom_leftUnitality hbiD adj1 (𝟙_ V)
      have h1 := congrArg (fun k => ηinv ≫ G.map (λ_ (𝟙_ V)).inv ≫ k ≫
        (λ_ (G.obj (𝟙_ V))).inv ≫ (ηinv ▷ G.obj (𝟙_ V))) hl
      dsimp only [G, η, ηinv] at h1 ⊢
      simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
        Iso.hom_inv_id_assoc] at h1
      rw [CategoryTheory.Functor.map_id, Category.id_comp] at h1
      have h2 : ((centerLiftEtaIso adj1).hom ▷
              ((vhatForgetEquiv V).inverse ⋙ L₁.forget).obj (𝟙_ V)) ≫
            ((centerLiftEtaIso adj1).inv ▷
              ((vhatForgetEquiv V).inverse ⋙ L₁.forget).obj (𝟙_ V)) =
          𝟙 _ := by
        rw [← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight]
      rw [h2, Category.comp_id] at h1
      rw [h1, tensorHom_def' (centerLiftEtaIso adj1).inv]
      monoidal
    -- Invert `centerHalfBraiding_unit_comp_eta`.
    have hηB : (Fb ◁ ηinv) ≫ (centerHalfBraiding hbiD adj1 (𝟙_ V) Fb).hom =
        (ρ_ Fb).hom ≫ (λ_ Fb).inv ≫ (ηinv ▷ Fb) := by
      have hc := centerHalfBraiding_unit_comp_eta hbiD adj1 Fb
      have h1 := congrArg (fun k => (Fb ◁ ηinv) ≫ k ≫ (ηinv ▷ Fb)) hc.symm
      dsimp only [ηinv] at h1 ⊢
      simp only [Category.assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id,
        Category.id_comp, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight,
        Category.comp_id] at h1
      exact h1.symm
    have hstep1 : ((ρ_ Fab).inv ≫ (Fab ◁ ηinv)) ≫
          ((𝟙 Fab ⊗ₘ G.map (λ_ (𝟙_ V)).inv) ≫
            ((F.vTensorIso a b).hom ⊗ₘ centerLiftDeltaHom adj1 (𝟙_ V) (𝟙_ V)) ≫
            (α_ Fa Fb (G.obj (𝟙_ V) ⊗ G.obj (𝟙_ V))).hom ≫
            (Fa ◁ (α_ Fb (G.obj (𝟙_ V)) (G.obj (𝟙_ V))).inv) ≫
            (Fa ◁ ((centerHalfBraiding hbiD adj1 (𝟙_ V) Fb).hom ▷ G.obj (𝟙_ V))) ≫
            (Fa ◁ (α_ (G.obj (𝟙_ V)) Fb (G.obj (𝟙_ V))).hom) ≫
            (α_ Fa (G.obj (𝟙_ V)) (Fb ⊗ G.obj (𝟙_ V))).inv) =
        (F.vTensorIso a b).hom ≫ (ρ_ (Fa ⊗ Fb)).inv ≫
          ((Fa ⊗ Fb) ◁ (ηinv ≫ G.map (λ_ (𝟙_ V)).inv ≫ centerLiftDeltaHom adj1 (𝟙_ V) (𝟙_ V))) ≫
          (α_ Fa Fb (G.obj (𝟙_ V) ⊗ G.obj (𝟙_ V))).hom ≫
          (Fa ◁ (α_ Fb (G.obj (𝟙_ V)) (G.obj (𝟙_ V))).inv) ≫
          (Fa ◁ ((centerHalfBraiding hbiD adj1 (𝟙_ V) Fb).hom ▷ G.obj (𝟙_ V))) ≫
          (Fa ◁ (α_ (G.obj (𝟙_ V)) Fb (G.obj (𝟙_ V))).hom) ≫
          (α_ Fa (G.obj (𝟙_ V)) (Fb ⊗ G.obj (𝟙_ V))).inv := by
      rw [tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.assoc,
        ← Category.assoc (Fab ◁ ηinv), ← id_tensorHom Fab ηinv,
        tensorHom_comp_tensorHom, Category.id_comp,
        tensorHom_def (F.vTensorIso a b).hom, Category.assoc, ← rightUnitor_inv_naturality_assoc]
      monoidal
    -- Unfold `vTensorIso` of `I ∘ F̄` and `σ` components
    change (ForgetEnrichment.homOf V
          ((inclusionCompLiftIso (vTensorLeftVFun L₁) vadjD F.toVFunctor).hom.app ab) :
          Fab ⟶ Fab ⊗ G.obj (𝟙_ V)) ≫
        ((liftToCompletion (vTensorLeftVFun L₁) vadjD F.toVFunctor).forget.map
            ((inclusionVMonoidalFunctor V C).vTensorIso a b).hom ≫
          (liftVTensorIso hbiD vadj1 F (Completion.mk a (𝟙_ V)) (Completion.mk b (𝟙_ V))).hom) =
      (F.vTensorIso a b).hom ≫
        ((ForgetEnrichment.homOf V
            ((inclusionCompLiftIso (vTensorLeftVFun L₁) vadjD F.toVFunctor).hom.app a) :
            Fa ⟶ Fa ⊗ G.obj (𝟙_ V)) ⊗ₘ
          (ForgetEnrichment.homOf V
            ((inclusionCompLiftIso (vTensorLeftVFun L₁) vadjD F.toVFunctor).hom.app b) :
            Fb ⟶ Fb ⊗ G.obj (𝟙_ V)))
    have hν : (liftVTensorIso hbiD vadj1 F (Completion.mk a (𝟙_ V))
          (Completion.mk b (𝟙_ V))).hom =
        ((F.vTensorIso a b).hom ⊗ₘ centerLiftDeltaHom adj1 (𝟙_ V) (𝟙_ V)) ≫
          (α_ Fa Fb (G.obj (𝟙_ V) ⊗ G.obj (𝟙_ V))).hom ≫
          (Fa ◁ (α_ Fb (G.obj (𝟙_ V)) (G.obj (𝟙_ V))).inv) ≫
          (Fa ◁ ((centerHalfBraiding hbiD adj1 (𝟙_ V) Fb).hom ▷ G.obj (𝟙_ V))) ≫
          (Fa ◁ (α_ (G.obj (𝟙_ V)) Fb (G.obj (𝟙_ V))).hom) ≫
          (α_ Fa (G.obj (𝟙_ V)) (Fb ⊗ G.obj (𝟙_ V))).inv := by rfl
    rw [hσ ab, hσ a, hσ b, hmap, hν]
    -- Re-associate LHS to match `hstep1`
    change ((ρ_ Fab).inv ≫ (Fab ◁ ηinv)) ≫
        ((𝟙 Fab ⊗ₘ G.map (λ_ (𝟙_ V)).inv) ≫
          ((F.vTensorIso a b).hom ⊗ₘ centerLiftDeltaHom adj1 (𝟙_ V) (𝟙_ V)) ≫
          (α_ Fa Fb (G.obj (𝟙_ V) ⊗ G.obj (𝟙_ V))).hom ≫
          (Fa ◁ (α_ Fb (G.obj (𝟙_ V)) (G.obj (𝟙_ V))).inv) ≫
          (Fa ◁ ((centerHalfBraiding hbiD adj1 (𝟙_ V) Fb).hom ▷ G.obj (𝟙_ V))) ≫
          (Fa ◁ (α_ (G.obj (𝟙_ V)) Fb (G.obj (𝟙_ V))).hom) ≫
          (α_ Fa (G.obj (𝟙_ V)) (Fb ⊗ G.obj (𝟙_ V))).inv) =
      (F.vTensorIso a b).hom ≫
        (((ρ_ Fa).inv ≫ (Fa ◁ ηinv)) ⊗ₘ ((ρ_ Fb).inv ≫ (Fb ◁ ηinv)))
    rw [hstep1, hGη]
    have hstep2 : (F.vTensorIso a b).hom ≫ (ρ_ (Fa ⊗ Fb)).inv ≫
          ((Fa ⊗ Fb) ◁ ((λ_ (𝟙_ (ForgetEnrichment V D))).inv ≫ (ηinv ⊗ₘ ηinv))) ≫
          (α_ Fa Fb (G.obj (𝟙_ V) ⊗ G.obj (𝟙_ V))).hom ≫
          (Fa ◁ (α_ Fb (G.obj (𝟙_ V)) (G.obj (𝟙_ V))).inv) ≫
          (Fa ◁ ((centerHalfBraiding hbiD adj1 (𝟙_ V) Fb).hom ▷ G.obj (𝟙_ V))) ≫
          (Fa ◁ (α_ (G.obj (𝟙_ V)) Fb (G.obj (𝟙_ V))).hom) ≫
          (α_ Fa (G.obj (𝟙_ V)) (Fb ⊗ G.obj (𝟙_ V))).inv =
        (F.vTensorIso a b).hom ≫ (ρ_ (Fa ⊗ Fb)).inv ≫
          ((Fa ⊗ Fb) ◁ (λ_ (𝟙_ (ForgetEnrichment V D))).inv) ≫
          (α_ Fa Fb (𝟙_ (ForgetEnrichment V D) ⊗ 𝟙_ (ForgetEnrichment V D))).hom ≫
          (Fa ◁ (α_ Fb (𝟙_ (ForgetEnrichment V D)) (𝟙_ (ForgetEnrichment V D))).inv) ≫
          (Fa ◁ (((Fb ◁ ηinv) ≫ (centerHalfBraiding hbiD adj1 (𝟙_ V) Fb).hom) ⊗ₘ ηinv)) ≫
          (Fa ◁ (α_ (G.obj (𝟙_ V)) Fb (G.obj (𝟙_ V))).hom) ≫
          (α_ Fa (G.obj (𝟙_ V)) (Fb ⊗ G.obj (𝟙_ V))).inv := by monoidal
    rw [hstep2, hηB]
    monoidal

/-- **Theorem 8.3 (`thm:UniversalPropertyForVMonoidal`)**: For any `V`-monoidal functor
`F : C → D` into a centrally closed `V`-monoidal category `D` whose unit representable `R^{1_D}`
admits a left `V`-adjoint `L₁`, there exists a tensored `V`-monoidal functor `F̄ : C̄ → D` together
with a `V`-monoidal natural isomorphism `σ : F ≅ I ∘ F̄`. -/
theorem universalPropertyForVMonoidal (hbiD : IsCentralClosedVMonoidal V D)
    {L₁ : EnrichedFunctor V V D}
    (vadj1 : VAdjunction L₁ (vRepFunctor V D (VMonoidalCategory.vUnit V)))
    (F : VMonoidalFunctor V C D) :
    let L_D := fun d : D => (vhatForgetEquiv V).inverse ⋙ (vTensorLeftVFun L₁ d).forget
    let adj_D := fun d : D => underlyingAdjOfVRepVAdj (vTensorLeftVAdj hbiD vadj1 d)
    ∃ (Fbar : VMonoidalFunctor V (Completion V C) D),
      IsTensoredVFunctor completionLeftFunctor completionLeftAdj L_D adj_D Fbar.toVFunctor ∧
      Nonempty (VMonoidalNatIso F ((inclusionVMonoidalFunctor V C).comp Fbar)) :=
  ⟨liftToCompletionVMonoidal hbiD vadj1 F,
    liftToCompletion_isTensoredVFunctor (vTensorLeftVFun L₁) (vTensorLeftVAdj hbiD vadj1)
      F.toVFunctor,
    ⟨inclusionCompLiftVMonoidalIso hbiD vadj1 F⟩⟩

/-- **Theorem 8.3 (`thm:UniversalPropertyForVMonoidal`), `IsTensored` formulation**: Given any
`V`-monoidal functor `F : C → D` into a tensored centrally closed `V`-monoidal category `D`, there
exists a `V`-monoidal functor `F̄ : C̄ → D` whose underlying `V`-functor is tensored, together
with a `V`-monoidal natural isomorphism `σ : F ≅ I ∘ F̄`. -/
theorem universalPropertyForVMonoidal_of_isTensored (hbiD : IsCentralClosedVMonoidal V D)
    (htensD : IsTensored V D) (F : VMonoidalFunctor V C D) :
    ∃ (L₁ : EnrichedFunctor V V D)
      (vadj1 : VAdjunction L₁ (vRepFunctor V D (VMonoidalCategory.vUnit V)))
      (Fbar : VMonoidalFunctor V (Completion V C) D),
      IsTensoredVFunctor completionLeftFunctor completionLeftAdj
        (fun d : D => (vhatForgetEquiv V).inverse ⋙ (vTensorLeftVFun L₁ d).forget)
        (fun d : D => underlyingAdjOfVRepVAdj (vTensorLeftVAdj hbiD vadj1 d))
        Fbar.toVFunctor ∧
      Nonempty (VMonoidalNatIso F ((inclusionVMonoidalFunctor V C).comp Fbar)) := by
  obtain ⟨L₁, ⟨vadj1⟩⟩ := (biclosed_isTensored_iff_repUnit_leftVAdj hbiD).mp htensD
  exact ⟨L₁, vadj1, universalPropertyForVMonoidal hbiD vadj1 F⟩

end UniversalProperty

end

end Papers.arxiv_1809_09782
