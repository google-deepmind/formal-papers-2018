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

public import Papers.arxiv_1809_09782.CompletionVMonoidalLift

import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Enriched Naturality of the Lifted Tensorator (Section 8, Theorem 8.3 Helper)

This file constructs `liftVTensorIso` and proves its enriched naturality
`liftVTensorIso_natural` for the lifted `V`-monoidal functor `F̄ : C̄ → D` in
**Theorem 8.3** (`thm:UniversalPropertyForVMonoidal`) of Morrison–Penneys–Plavnik
(`arXiv:1809.09782v1`).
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

/-- Key half-braiding push lemma for `vTensorIso_natural`: pushing `μ ≫ G(ev) ≫ δ` past
`centerHalfBraiding` of an arbitrary object `b : D^V`. -/
private lemma centerHalfBraiding_push_mu_ev_delta (hbiD : IsBiclosedVMonoidal V D)
    {L₁ : EnrichedFunctor V V D}
    (vadj1 : VAdjunction L₁ (vRepFunctor V D (VMonoidalCategory.vUnit V)))
    (u H A w : V) (ev : u ⊗ H ⟶ A ⊗ w) (b : ForgetEnrichment V D) :
    let adj1 := underlyingAdjOfVRepVAdj vadj1
    let G := (vhatForgetEquiv V).inverse ⋙ L₁.forget
    let μ := fun s t => (centerLiftDeltaIso hbiD vadj1 s t).inv
    let φ : G.obj u ⊗ G.obj H ⟶ G.obj A ⊗ G.obj w :=
      μ u H ≫ G.map ev ≫ centerLiftDeltaHom adj1 A w
    (b ◁ φ) ≫
      (α_ b (G.obj A) (G.obj w)).inv ≫
      ((centerHalfBraiding hbiD adj1 A b).hom ▷ G.obj w) ≫
      (α_ (G.obj A) b (G.obj w)).hom ≫
      (G.obj A ◁ (centerHalfBraiding hbiD adj1 w b).hom) ≫
      (α_ (G.obj A) (G.obj w) b).inv =
    (α_ b (G.obj u) (G.obj H)).inv ≫
      ((centerHalfBraiding hbiD adj1 u b).hom ▷ G.obj H) ≫
      (α_ (G.obj u) b (G.obj H)).hom ≫
      (G.obj u ◁ (centerHalfBraiding hbiD adj1 H b).hom) ≫
      (α_ (G.obj u) (G.obj H) b).inv ≫
      (φ ▷ b) := by
  intro adj1 G μ φ
  have h1 := centerHalfBraiding_tensor_comp_delta hbiD adj1 A w b
  have h2 := centerHalfBraiding_tensor_comp_delta hbiD adj1 u H b
  have hcomm : (b ◁ G.map ev) ≫ (centerHalfBraiding hbiD adj1 (A ⊗ w) b).hom =
      (centerHalfBraiding hbiD adj1 (u ⊗ H) b).hom ≫ (G.map ev ▷ b) :=
    DrinfeldCenter.hom_comm_rBraid ((centerLiftFunctor hbiD adj1).map ev) b
  have h2' : (b ◁ μ u H) ≫ (centerHalfBraiding hbiD adj1 (u ⊗ H) b).hom =
      (α_ b (G.obj u) (G.obj H)).inv ≫
      ((centerHalfBraiding hbiD adj1 u b).hom ▷ G.obj H) ≫
      (α_ (G.obj u) b (G.obj H)).hom ≫
      (G.obj u ◁ (centerHalfBraiding hbiD adj1 H b).hom) ≫
      (α_ (G.obj u) (G.obj H) b).inv ≫ (μ u H ▷ b) := by
    have hμδ : μ u H ≫ centerLiftDeltaHom adj1 u H = 𝟙 (G.obj u ⊗ G.obj H) :=
      (centerLiftDeltaIso hbiD vadj1 u H).inv_hom_id
    have hδμ : centerLiftDeltaHom adj1 u H ≫ μ u H = 𝟙 (G.obj (u ⊗ H)) :=
      (centerLiftDeltaIso hbiD vadj1 u H).hom_inv_id
    have hstep := congrArg (fun k => (b ◁ μ u H) ≫ k ≫ (μ u H ▷ b)) h2.symm
    simp only [Category.assoc, ← whiskerLeft_comp_assoc, hμδ, ← comp_whiskerRight, hδμ] at hstep
    rw [whiskerLeft_id, Category.id_comp, id_whiskerRight, Category.comp_id] at hstep
    exact hstep.symm
  dsimp only [φ]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [← h1, ← Category.assoc (b ◁ G.map ev), hcomm, Category.assoc,
    ← Category.assoc (b ◁ μ u H), h2']
  simp only [Category.assoc]

/-- The oplax tensorator isomorphism `F̄(x ⊗ y) ≅ F̄(x) ⊗ F̄(y)` in `D^V` for the lifted
`V`-monoidal functor `F̄ : C̄ → D`. -/
@[expose]
noncomputable def liftVTensorIso (hbiD : IsBiclosedVMonoidal V D)
    {L₁ : EnrichedFunctor V V D}
    (vadj1 : VAdjunction L₁ (vRepFunctor V D (VMonoidalCategory.vUnit V)))
    (F : VMonoidalFunctor V C D) (x y : Completion V C) :
    let vadjD := vTensorLeftVAdj hbiD vadj1
    let Fbar := liftToCompletion (vTensorLeftVFun L₁) vadjD F.toVFunctor
    ForgetEnrichment.of V (Fbar.obj (VMonoidalCategory.vTensorObj V x y)) ≅
      ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V (Fbar.obj x) (Fbar.obj y)) :=
  let adj1 := underlyingAdjOfVRepVAdj vadj1
  let G := (vhatForgetEquiv V).inverse ⋙ L₁.forget
  let Fa := ForgetEnrichment.of V (F.toVFunctor.obj x.obj)
  let Fb := ForgetEnrichment.of V (F.toVFunctor.obj y.obj)
  let Gu := G.obj x.act
  let Gv := G.obj y.act
  tensorIso (F.vTensorIso x.obj y.obj) (centerLiftDeltaIso hbiD vadj1 x.act y.act) ≪≫
    α_ Fa Fb (Gu ⊗ Gv) ≪≫
    whiskerLeftIso Fa (α_ Fb Gu Gv).symm ≪≫
    whiskerLeftIso Fa (whiskerRightIso (centerHalfBraiding hbiD adj1 x.act Fb) Gv) ≪≫
    whiskerLeftIso Fa (α_ Gu Fb Gv) ≪≫
    (α_ Fa Gu (Fb ⊗ Gv)).symm


/-- Step 2 helper for `liftVTensorIso_natural`: expanding
`G.map (uncurry (completionVTensorHom))`. -/
private lemma liftVTensorIso_nat_comp_G (hbiD : IsBiclosedVMonoidal V D)
    {L₁ : EnrichedFunctor V V D}
    (vadj1 : VAdjunction L₁ (vRepFunctor V D (VMonoidalCategory.vUnit V)))
    (x₁ y₁ x₂ y₂ : Completion V C) :
    let adj1 := underlyingAdjOfVRepVAdj vadj1
    let G := (vhatForgetEquiv V).inverse ⋙ L₁.forget
    let μ := fun s t => (centerLiftDeltaIso hbiD vadj1 s t).inv
    let δ := fun s t => centerLiftDeltaHom adj1 s t
    let a := x₁.obj; let u := x₁.act
    let b := y₁.obj; let v := y₁.act
    let c := x₂.obj; let w := x₂.act
    let d := y₂.obj; let z := y₂.act
    let A := a ⟶[V] c; let B := b ⟶[V] d
    let H₁ := x₁ ⟶[V] x₂; let H₂ := y₁ ⟶[V] y₂
    let ab := VMonoidalCategory.vTensorObj V a b
    let cd := VMonoidalCategory.vTensorObj V c d
    let ev₁ : u ⊗ H₁ ⟶ A ⊗ w := (ihom.ev u).app (A ⊗ w)
    let ev₂ : v ⊗ H₂ ⟶ B ⊗ z := (ihom.ev v).app (B ⊗ z)
    let φ₁ : G.obj u ⊗ G.obj H₁ ⟶ G.obj A ⊗ G.obj w := μ u H₁ ≫ G.map ev₁ ≫ δ A w
    let φ₂ : G.obj v ⊗ G.obj H₂ ⟶ G.obj B ⊗ G.obj z := μ v H₂ ≫ G.map ev₂ ≫ δ B z
    μ (u ⊗ v) (H₁ ⊗ H₂) ≫
        G.map (uncurry (A := u ⊗ v) (completionVTensorHom x₁ x₂ y₁ y₂)) ≫
        δ (ab ⟶[V] cd) (w ⊗ z) =
      (δ u v ⊗ₘ δ H₁ H₂) ≫
        (α_ (G.obj u) (G.obj v) (G.obj H₁ ⊗ G.obj H₂)).hom ≫
        (G.obj u ◁ (α_ (G.obj v) (G.obj H₁) (G.obj H₂)).inv) ≫
        (G.obj u ◁ ((centerHalfBraiding hbiD adj1 H₁ (G.obj v)).hom ▷ G.obj H₂)) ≫
        (G.obj u ◁ (α_ (G.obj H₁) (G.obj v) (G.obj H₂)).hom) ≫
        (α_ (G.obj u) (G.obj H₁) (G.obj v ⊗ G.obj H₂)).inv ≫
        (φ₁ ⊗ₘ φ₂) ≫
        (α_ (G.obj A) (G.obj w) (G.obj B ⊗ G.obj z)).hom ≫
        (G.obj A ◁ (α_ (G.obj w) (G.obj B) (G.obj z)).inv) ≫
        (G.obj A ◁ ((centerHalfBraiding hbiD adj1 w (G.obj B)).inv ▷ G.obj z)) ≫
        (G.obj A ◁ (α_ (G.obj B) (G.obj w) (G.obj z)).hom) ≫
        (α_ (G.obj A) (G.obj B) (G.obj w ⊗ G.obj z)).inv ≫
        ((μ A B ≫ G.map (VMonoidalCategory.vTensorHom a c b d)) ▷ (G.obj w ⊗ G.obj z)) ≫
        (G.obj (ab ⟶[V] cd) ◁ μ w z) := by
  intro adj1 G μ δ a u b v c w d z A B H₁ H₂ ab cd ev₁ ev₂ φ₁ φ₂
  have hμ_nat : ∀ {s₁ s₂ t₁ t₂ : V} (f : s₁ ⟶ s₂) (g : t₁ ⟶ t₂),
      (G.map f ⊗ₘ G.map g) ≫ μ s₂ t₂ = μ s₁ t₁ ≫ G.map (f ⊗ₘ g) :=
    fun f g => centerLiftDeltaIso_inv_natural hbiD vadj1 f g
  have hμ_assoc : ∀ r s t : V,
      (μ r s ▷ G.obj t) ≫ μ (r ⊗ s) t ≫ G.map (α_ r s t).hom =
        (α_ (G.obj r) (G.obj s) (G.obj t)).hom ≫ (G.obj r ◁ μ s t) ≫ μ r (s ⊗ t) :=
    fun r s t => centerLiftDeltaIso_inv_assoc hbiD vadj1 r s t
  have hμ_assoc_inv : ∀ r s t : V,
      (G.obj r ◁ μ s t) ≫ μ r (s ⊗ t) ≫ G.map (α_ r s t).inv =
        (α_ (G.obj r) (G.obj s) (G.obj t)).inv ≫ (μ r s ▷ G.obj t) ≫ μ (r ⊗ s) t := by
    intro r s t
    have h := congrArg (fun k => (α_ (G.obj r) (G.obj s) (G.obj t)).inv ≫ k ≫
      G.map (α_ r s t).inv) (hμ_assoc r s t).symm
    simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Iso.inv_hom_id_assoc] at h
    rw [Category.comp_id] at h
    exact h
  have hμ_braid : μ v H₁ ≫ G.map (β_ v H₁).hom =
      (centerHalfBraiding hbiD adj1 H₁ (G.obj v)).hom ≫ μ H₁ v :=
    centerLiftDeltaIso_inv_braid hbiD vadj1 v H₁
  have hμ_braid_inv : μ w B ≫ G.map (β_ B w).inv =
      (centerHalfBraiding hbiD adj1 w (G.obj B)).inv ≫ μ B w :=
    centerLiftDeltaIso_inv_braid_inv hbiD vadj1 B w
  have hμδ : ∀ s t, μ s t ≫ δ s t = 𝟙 (G.obj s ⊗ G.obj t) :=
    fun s t => (centerLiftDeltaIso hbiD vadj1 s t).inv_hom_id
  have hδμ : ∀ s t, δ s t ≫ μ s t = 𝟙 (G.obj (s ⊗ t)) :=
    fun s t => (centerLiftDeltaIso hbiD vadj1 s t).hom_inv_id
  rw [← Iso.cancel_iso_hom_left
    (tensorIso (centerLiftDeltaIso hbiD vadj1 u v) (centerLiftDeltaIso hbiD vadj1 H₁ H₂)).symm]
  dsimp only [Iso.symm_hom, tensorIso_inv]
  rw [tensorHom_comp_tensorHom_assoc, hμδ u v, hμδ H₁ H₂, id_tensorHom_id, Category.id_comp]
  have hunc : uncurry (A := u ⊗ v) (completionVTensorHom x₁ x₂ y₁ y₂) =
      (α_ (u ⊗ v) H₁ H₂).inv ≫
      (((α_ u v H₁).hom ≫ (u ◁ (β_ v H₁).hom) ≫ (α_ u H₁ v).inv ≫ (ev₁ ▷ v)) ▷ H₂) ≫
      (α_ (A ⊗ w) v H₂).hom ≫ ((A ⊗ w) ◁ ev₂) ≫
      (α_ A w (B ⊗ z)).hom ≫
      (A ◁ ((α_ w B z).inv ≫ ((β_ B w).inv ▷ z) ≫ (α_ B w z).hom)) ≫
      (α_ A B (w ⊗ z)).inv ≫ (VMonoidalCategory.vTensorHom a c b d ▷ (w ⊗ z)) :=
    uncurry_completionVTensorHom x₁ x₂ y₁ y₂
  rw [hunc]
  simp only [Functor.map_comp, Category.assoc]
  dsimp only [G, Functor.comp_obj, Functor.comp_map] at hμ_nat hμ_assoc hμ_assoc_inv
  dsimp only [G, Functor.comp_obj, Functor.comp_map] at hμ_braid hμ_braid_inv hμδ hδμ ⊢
  -- Factors 1–4:
  have hF1 : (μ u v ⊗ₘ μ H₁ H₂) ≫ μ (u ⊗ v) (H₁ ⊗ H₂) ≫
        L₁.forget.map ((vhatForgetEquiv V).inverse.map (α_ (u ⊗ v) H₁ H₂).inv) =
      (μ u v ▷ (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj H₁) ⊗
          L₁.forget.obj ((vhatForgetEquiv V).inverse.obj H₂))) ≫
        (α_ (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj (u ⊗ v)))
          (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj H₁))
          (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj H₂))).inv ≫
        (μ (u ⊗ v) H₁ ▷ L₁.forget.obj ((vhatForgetEquiv V).inverse.obj H₂)) ≫
        μ ((u ⊗ v) ⊗ H₁) H₂ := by
    rw [tensorHom_def (μ u v) (μ H₁ H₂), Category.assoc]
    dsimp only [Functor.comp_obj]
    rw [← Category.assoc (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj (u ⊗ v)) ◁ μ H₁ H₂),
      Category.assoc _ (μ (u ⊗ v) (H₁ ⊗ H₂)), hμ_assoc_inv (u ⊗ v) H₁ H₂]
  have hF2 : (μ u v ▷ L₁.forget.obj ((vhatForgetEquiv V).inverse.obj H₁)) ≫ μ (u ⊗ v) H₁ ≫
        L₁.forget.map ((vhatForgetEquiv V).inverse.map
          ((α_ u v H₁).hom ≫ (u ◁ (β_ v H₁).hom) ≫ (α_ u H₁ v).inv ≫ (ev₁ ▷ v))) =
      (α_ (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj u))
        (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj v))
        (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj H₁))).hom ≫
        (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj u) ◁
          (centerHalfBraiding hbiD adj1 H₁
            (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj v))).hom) ≫
        (α_ (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj u))
          (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj H₁))
          (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj v))).inv ≫
        ((μ u H₁ ≫ L₁.forget.map ((vhatForgetEquiv V).inverse.map ev₁)) ▷
          L₁.forget.obj ((vhatForgetEquiv V).inverse.obj v)) ≫ μ (A ⊗ w) v := by
    simp only [Functor.map_comp]
    rw [reassoc_of% hμ_assoc u v H₁]
    have hn1 : (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj u) ◁ μ v H₁) ≫
          μ u (v ⊗ H₁) ≫
          L₁.forget.map ((vhatForgetEquiv V).inverse.map (u ◁ (β_ v H₁).hom)) =
        (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj u) ◁
          (μ v H₁ ≫ L₁.forget.map ((vhatForgetEquiv V).inverse.map (β_ v H₁).hom))) ≫
          μ u (H₁ ⊗ v) := by
      rw [← id_tensorHom u (β_ v H₁).hom, ← hμ_nat (𝟙 u) (β_ v H₁).hom,
        CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, id_tensorHom,
        whiskerLeft_comp_assoc]
    rw [reassoc_of% hn1, hμ_braid, whiskerLeft_comp_assoc,
      reassoc_of% hμ_assoc_inv u H₁ v]
    have hn2 : (μ u H₁ ▷ L₁.forget.obj ((vhatForgetEquiv V).inverse.obj v)) ≫
          μ (u ⊗ H₁) v ≫ L₁.forget.map ((vhatForgetEquiv V).inverse.map (ev₁ ▷ v)) =
        ((μ u H₁ ≫ L₁.forget.map ((vhatForgetEquiv V).inverse.map ev₁)) ▷
          L₁.forget.obj ((vhatForgetEquiv V).inverse.obj v)) ≫ μ (A ⊗ w) v := by
      rw [← tensorHom_id ev₁ v, ← hμ_nat ev₁ (𝟙 v), CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id, tensorHom_id, comp_whiskerRight_assoc]
    rw [hn2]
  have hstep2 : (μ (u ⊗ v) H₁ ▷ L₁.forget.obj ((vhatForgetEquiv V).inverse.obj H₂)) ≫
        μ ((u ⊗ v) ⊗ H₁) H₂ ≫
        L₁.forget.map ((vhatForgetEquiv V).inverse.map
          (((α_ u v H₁).hom ≫ (u ◁ (β_ v H₁).hom) ≫ (α_ u H₁ v).inv ≫ (ev₁ ▷ v)) ▷ H₂)) =
      (((μ (u ⊗ v) H₁ ≫ L₁.forget.map ((vhatForgetEquiv V).inverse.map
          ((α_ u v H₁).hom ≫ (u ◁ (β_ v H₁).hom) ≫ (α_ u H₁ v).inv ≫ (ev₁ ▷ v)))) ▷
          L₁.forget.obj ((vhatForgetEquiv V).inverse.obj H₂)) ≫ μ ((A ⊗ w) ⊗ v) H₂) := by
    rw [← tensorHom_id _ H₂, ← hμ_nat _ (𝟙 H₂), CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id, tensorHom_id, comp_whiskerRight_assoc]
  -- Factors 5–8:
  have hF58 : (μ A w ⊗ₘ μ B z) ≫ μ (A ⊗ w) (B ⊗ z) ≫
        L₁.forget.map ((vhatForgetEquiv V).inverse.map (α_ A w (B ⊗ z)).hom) ≫
        L₁.forget.map ((vhatForgetEquiv V).inverse.map
          (A ◁ ((α_ w B z).inv ≫ ((β_ B w).inv ▷ z) ≫ (α_ B w z).hom))) ≫
        L₁.forget.map ((vhatForgetEquiv V).inverse.map (α_ A B (w ⊗ z)).inv) ≫
        L₁.forget.map ((vhatForgetEquiv V).inverse.map
          (VMonoidalCategory.vTensorHom a c b d ▷ (w ⊗ z))) ≫
        δ (ab ⟶[V] cd) (w ⊗ z) =
      (α_ (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj A))
        (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj w))
        (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj B) ⊗
          L₁.forget.obj ((vhatForgetEquiv V).inverse.obj z))).hom ≫
        (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj A) ◁
          (α_ (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj w))
            (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj B))
            (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj z))).inv) ≫
        (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj A) ◁
          ((centerHalfBraiding hbiD adj1 w
            (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj B))).inv ▷
            L₁.forget.obj ((vhatForgetEquiv V).inverse.obj z))) ≫
        (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj A) ◁
          (α_ (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj B))
            (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj w))
            (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj z))).hom) ≫
        (α_ (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj A))
          (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj B))
          (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj w) ⊗
            L₁.forget.obj ((vhatForgetEquiv V).inverse.obj z))).inv ≫
        ((μ A B ≫ L₁.forget.map ((vhatForgetEquiv V).inverse.map
          (VMonoidalCategory.vTensorHom a c b d))) ▷
          (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj w) ⊗
            L₁.forget.obj ((vhatForgetEquiv V).inverse.obj z))) ≫
        (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj (ab ⟶[V] cd)) ◁ μ w z) := by
    rw [tensorHom_def' (μ A w) (μ B z), Category.assoc]
    dsimp only [Functor.comp_obj]
    rw [reassoc_of% hμ_assoc A w (B ⊗ z)]
    have hmid : (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj w) ◁ μ B z) ≫ μ w (B ⊗ z) ≫
          L₁.forget.map ((vhatForgetEquiv V).inverse.map
            ((α_ w B z).inv ≫ ((β_ B w).inv ▷ z) ≫ (α_ B w z).hom)) =
        (α_ (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj w))
          (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj B))
          (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj z))).inv ≫
          ((centerHalfBraiding hbiD adj1 w
            (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj B))).inv ▷
            L₁.forget.obj ((vhatForgetEquiv V).inverse.obj z)) ≫
          (α_ (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj B))
            (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj w))
            (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj z))).hom ≫
          (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj B) ◁ μ w z) ≫ μ B (w ⊗ z) := by
      simp only [Functor.map_comp]
      rw [reassoc_of% hμ_assoc_inv w B z]
      have hnb : (μ w B ▷ L₁.forget.obj ((vhatForgetEquiv V).inverse.obj z)) ≫ μ (w ⊗ B) z ≫
            L₁.forget.map ((vhatForgetEquiv V).inverse.map ((β_ B w).inv ▷ z)) =
          ((μ w B ≫ L₁.forget.map ((vhatForgetEquiv V).inverse.map (β_ B w).inv)) ▷
            L₁.forget.obj ((vhatForgetEquiv V).inverse.obj z)) ≫ μ (B ⊗ w) z := by
        rw [← tensorHom_id (β_ B w).inv z, ← hμ_nat (β_ B w).inv (𝟙 z),
          CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, tensorHom_id,
          comp_whiskerRight_assoc]
      rw [reassoc_of% hnb, hμ_braid_inv, comp_whiskerRight_assoc, hμ_assoc B w z]
    have hpushA : ((L₁.forget.obj ((vhatForgetEquiv V).inverse.obj A) ⊗
            L₁.forget.obj ((vhatForgetEquiv V).inverse.obj w)) ◁ μ B z) ≫
          (α_ (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj A))
            (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj w))
            (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj (B ⊗ z)))).hom ≫
          (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj A) ◁ μ w (B ⊗ z)) ≫
          μ A (w ⊗ (B ⊗ z)) ≫
          L₁.forget.map ((vhatForgetEquiv V).inverse.map
            (A ◁ ((α_ w B z).inv ≫ ((β_ B w).inv ▷ z) ≫ (α_ B w z).hom))) =
        (α_ (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj A))
          (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj w))
          (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj B) ⊗
            L₁.forget.obj ((vhatForgetEquiv V).inverse.obj z))).hom ≫
          (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj A) ◁
            ((L₁.forget.obj ((vhatForgetEquiv V).inverse.obj w) ◁ μ B z) ≫ μ w (B ⊗ z) ≫
            L₁.forget.map ((vhatForgetEquiv V).inverse.map
              ((α_ w B z).inv ≫ ((β_ B w).inv ▷ z) ≫ (α_ B w z).hom)))) ≫
          μ A (B ⊗ (w ⊗ z)) := by
      have ha : ((L₁.forget.obj ((vhatForgetEquiv V).inverse.obj A) ⊗
              L₁.forget.obj ((vhatForgetEquiv V).inverse.obj w)) ◁ μ B z) ≫
            (α_ (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj A))
              (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj w))
              (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj (B ⊗ z)))).hom =
          (α_ (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj A))
            (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj w))
            (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj B) ⊗
              L₁.forget.obj ((vhatForgetEquiv V).inverse.obj z))).hom ≫
            (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj A) ◁
              (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj w) ◁ μ B z)) :=
        associator_naturality_right (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj A))
          (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj w)) (μ B z)
      rw [← Category.assoc, ha, Category.assoc, ← whiskerLeft_comp_assoc,
        ← id_tensorHom A _, ← hμ_nat (𝟙 A) _,
        CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, id_tensorHom]
      simp only [whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% hpushA, hmid]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% hμ_assoc_inv A B (w ⊗ z)]
    have hnv : (μ A B ▷ L₁.forget.obj ((vhatForgetEquiv V).inverse.obj (w ⊗ z))) ≫
          μ (A ⊗ B) (w ⊗ z) ≫
          L₁.forget.map ((vhatForgetEquiv V).inverse.map
            (VMonoidalCategory.vTensorHom a c b d ▷ (w ⊗ z))) ≫
          δ (ab ⟶[V] cd) (w ⊗ z) =
        (μ A B ≫ L₁.forget.map ((vhatForgetEquiv V).inverse.map
          (VMonoidalCategory.vTensorHom a c b d))) ▷
          L₁.forget.obj ((vhatForgetEquiv V).inverse.obj (w ⊗ z)) := by
      have hn : (μ A B ▷ L₁.forget.obj ((vhatForgetEquiv V).inverse.obj (w ⊗ z))) ≫
            μ (A ⊗ B) (w ⊗ z) ≫
            L₁.forget.map ((vhatForgetEquiv V).inverse.map
              (VMonoidalCategory.vTensorHom a c b d ▷ (w ⊗ z))) =
          ((μ A B ≫ L₁.forget.map ((vhatForgetEquiv V).inverse.map
            (VMonoidalCategory.vTensorHom a c b d))) ▷
            L₁.forget.obj ((vhatForgetEquiv V).inverse.obj (w ⊗ z))) ≫
            μ (ab ⟶[V] cd) (w ⊗ z) := by
        rw [← tensorHom_id (VMonoidalCategory.vTensorHom a c b d) (w ⊗ z),
          ← hμ_nat (VMonoidalCategory.vTensorHom a c b d) (𝟙 (w ⊗ z)),
          CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, tensorHom_id,
          comp_whiskerRight_assoc]
      rw [reassoc_of% hn, hμδ (ab ⟶[V] cd) (w ⊗ z), Category.comp_id]
    rw [hnv]
    have hsw_v : ((L₁.forget.obj ((vhatForgetEquiv V).inverse.obj A) ⊗
            L₁.forget.obj ((vhatForgetEquiv V).inverse.obj B)) ◁ μ w z) ≫
          ((μ A B ≫ L₁.forget.map ((vhatForgetEquiv V).inverse.map
            (VMonoidalCategory.vTensorHom a c b d))) ▷
            L₁.forget.obj ((vhatForgetEquiv V).inverse.obj (w ⊗ z))) =
        ((μ A B ≫ L₁.forget.map ((vhatForgetEquiv V).inverse.map
            (VMonoidalCategory.vTensorHom a c b d))) ▷
            (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj w) ⊗
              L₁.forget.obj ((vhatForgetEquiv V).inverse.obj z))) ≫
          (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj (ab ⟶[V] cd)) ◁ μ w z) :=
      whisker_exchange (μ A B ≫ L₁.forget.map ((vhatForgetEquiv V).inverse.map
        (VMonoidalCategory.vTensorHom a c b d))) (μ w z)
    have hpre58 : (α_ (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj A))
            (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj w))
            (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj B) ⊗
              L₁.forget.obj ((vhatForgetEquiv V).inverse.obj z))).hom ≫
          (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj A) ◁
            (α_ (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj w))
              (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj B))
              (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj z))).inv) ≫
          (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj A) ◁
            ((centerHalfBraiding hbiD adj1 w
              (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj B))).inv ▷
              L₁.forget.obj ((vhatForgetEquiv V).inverse.obj z))) ≫
          (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj A) ◁
            (α_ (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj B))
              (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj w))
              (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj z))).hom) ≫
          (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj A) ◁
            (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj B) ◁ μ w z)) ≫
          (α_ (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj A))
            (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj B))
            (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj (w ⊗ z)))).inv ≫
          ((μ A B ≫ L₁.forget.map ((vhatForgetEquiv V).inverse.map
            (VMonoidalCategory.vTensorHom a c b d))) ▷
            L₁.forget.obj ((vhatForgetEquiv V).inverse.obj (w ⊗ z))) =
        (α_ (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj A))
            (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj w))
            (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj B) ⊗
              L₁.forget.obj ((vhatForgetEquiv V).inverse.obj z))).hom ≫
          (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj A) ◁
            (α_ (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj w))
              (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj B))
              (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj z))).inv) ≫
          (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj A) ◁
            ((centerHalfBraiding hbiD adj1 w
              (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj B))).inv ▷
              L₁.forget.obj ((vhatForgetEquiv V).inverse.obj z))) ≫
          (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj A) ◁
            (α_ (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj B))
              (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj w))
              (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj z))).hom) ≫
          (α_ (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj A))
            (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj B))
            (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj w) ⊗
              L₁.forget.obj ((vhatForgetEquiv V).inverse.obj z))).inv ≫
          (((L₁.forget.obj ((vhatForgetEquiv V).inverse.obj A) ⊗
              L₁.forget.obj ((vhatForgetEquiv V).inverse.obj B)) ◁ μ w z) ≫
            ((μ A B ≫ L₁.forget.map ((vhatForgetEquiv V).inverse.map
              (VMonoidalCategory.vTensorHom a c b d))) ▷
              L₁.forget.obj ((vhatForgetEquiv V).inverse.obj (w ⊗ z)))) := by monoidal
    rw [hpre58, hsw_v]
  -- Assemble Factors 1–4 and `hF58`!
  rw [reassoc_of% hF1, associator_inv_naturality_left_assoc,
    reassoc_of% hstep2, ← comp_whiskerRight_assoc, hF2]
  simp only [comp_whiskerRight, Category.assoc]
  rw [reassoc_of% hμ_assoc (A ⊗ w) v H₂]
  have hstep4 : (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj (A ⊗ w)) ◁ μ v H₂) ≫
        μ (A ⊗ w) (v ⊗ H₂) ≫
        L₁.forget.map ((vhatForgetEquiv V).inverse.map ((A ⊗ w) ◁ ev₂)) =
      (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj (A ⊗ w)) ◁
        (μ v H₂ ≫ L₁.forget.map ((vhatForgetEquiv V).inverse.map ev₂))) ≫
        μ (A ⊗ w) (B ⊗ z) := by
    rw [← id_tensorHom (A ⊗ w) ev₂, ← hμ_nat (𝟙 (A ⊗ w)) ev₂, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id, id_tensorHom, whiskerLeft_comp_assoc]
  rw [reassoc_of% hstep4]
  have hsp1 : μ u H₁ ≫ L₁.forget.map ((vhatForgetEquiv V).inverse.map ev₁) = φ₁ ≫ μ A w := by
    dsimp only [φ₁, G, Functor.comp_map]
    rw [Category.assoc, Category.assoc, hδμ A w]
    exact congrArg (μ u H₁ ≫ ·) (Category.comp_id _).symm
  have hsp2 : μ v H₂ ≫ L₁.forget.map ((vhatForgetEquiv V).inverse.map ev₂) = φ₂ ≫ μ B z := by
    dsimp only [φ₂, G, Functor.comp_map]
    rw [Category.assoc, Category.assoc, hδμ B z]
    exact congrArg (μ v H₂ ≫ ·) (Category.comp_id _).symm
  have hsp1' : (μ u H₁ ▷ L₁.forget.obj ((vhatForgetEquiv V).inverse.obj v) ▷
        L₁.forget.obj ((vhatForgetEquiv V).inverse.obj H₂)) ≫
      (L₁.forget.map ((vhatForgetEquiv V).inverse.map ev₁) ▷
        L₁.forget.obj ((vhatForgetEquiv V).inverse.obj v) ▷
        L₁.forget.obj ((vhatForgetEquiv V).inverse.obj H₂)) =
      ((φ₁ ≫ μ A w) ▷ L₁.forget.obj ((vhatForgetEquiv V).inverse.obj v) ▷
        L₁.forget.obj ((vhatForgetEquiv V).inverse.obj H₂)) := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, hsp1]
  rw [reassoc_of% hsp1', hsp2]
  have hgather : ((φ₁ ≫ μ A w) ▷ L₁.forget.obj ((vhatForgetEquiv V).inverse.obj v) ▷
          L₁.forget.obj ((vhatForgetEquiv V).inverse.obj H₂)) ≫
        (α_ (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj (A ⊗ w)))
          (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj v))
          (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj H₂))).hom ≫
        (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj (A ⊗ w)) ◁ (φ₂ ≫ μ B z)) =
      (α_ (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj u) ⊗
            L₁.forget.obj ((vhatForgetEquiv V).inverse.obj H₁))
          (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj v))
          (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj H₂))).hom ≫
        ((φ₁ ⊗ₘ φ₂) ≫ (μ A w ⊗ₘ μ B z)) := by
    rw [tensorHom_comp_tensorHom, tensorHom_def (φ₁ ≫ μ A w) (φ₂ ≫ μ B z)]
    monoidal
  rw [reassoc_of% hgather, hF58]
  simp only [comp_whiskerRight, Category.assoc]
  monoidal

/-- LHS mate computation for `liftVTensorIso_natural`. -/
private lemma liftVTensorIso_nat_LHS (hbiD : IsBiclosedVMonoidal V D)
    {L₁ : EnrichedFunctor V V D}
    (vadj1 : VAdjunction L₁ (vRepFunctor V D (VMonoidalCategory.vUnit V)))
    (F : VMonoidalFunctor V C D) (x₁ y₁ x₂ y₂ : Completion V C) :
    let adj1 := underlyingAdjOfVRepVAdj vadj1
    let vadjD := vTensorLeftVAdj hbiD vadj1
    let G := (vhatForgetEquiv V).inverse ⋙ L₁.forget
    let Fbar := liftToCompletion (vTensorLeftVFun L₁) vadjD F.toVFunctor
    let μ := fun s t => (centerLiftDeltaIso hbiD vadj1 s t).inv
    let δ := fun s t => centerLiftDeltaHom adj1 s t
    let a := x₁.obj; let u := x₁.act
    let b := y₁.obj; let v := y₁.act
    let c := x₂.obj; let w := x₂.act
    let d := y₂.obj; let z := y₂.act
    let A := a ⟶[V] c; let B := b ⟶[V] d
    let H₁ := x₁ ⟶[V] x₂; let H₂ := y₁ ⟶[V] y₂
    let ab := VMonoidalCategory.vTensorObj V a b
    let cd := VMonoidalCategory.vTensorObj V c d
    let x₁y₁ := VMonoidalCategory.vTensorObj V x₁ y₁
    let x₂y₂ := VMonoidalCategory.vTensorObj V x₂ y₂
    let Fa := ForgetEnrichment.of V (F.toVFunctor.obj a)
    let Fb := ForgetEnrichment.of V (F.toVFunctor.obj b)
    let Fc := ForgetEnrichment.of V (F.toVFunctor.obj c)
    let Fd := ForgetEnrichment.of V (F.toVFunctor.obj d)
    let Fab := ForgetEnrichment.of V (F.toVFunctor.obj ab)
    let Fcd := ForgetEnrichment.of V (F.toVFunctor.obj cd)
    let evalF := fun p q : C =>
      ((biclosedAdjL hbiD adj1 (F.toVFunctor.obj p)).homEquiv (p ⟶[V] q)
        (ForgetEnrichment.of V (F.toVFunctor.obj q))).symm (F.toVFunctor.map p q)
    let ν₂ : Fcd ⊗ G.obj (w ⊗ z) ⟶ (Fc ⊗ G.obj w) ⊗ (Fd ⊗ G.obj z) :=
      (liftVTensorIso hbiD vadj1 F x₂ y₂).hom
    let targetObj := VMonoidalCategory.vTensorObj V (Fbar.obj x₂) (Fbar.obj y₂)
    let ev₁ : u ⊗ H₁ ⟶ A ⊗ w := (ihom.ev u).app (A ⊗ w)
    let ev₂ : v ⊗ H₂ ⟶ B ⊗ z := (ihom.ev v).app (B ⊗ z)
    let φ₁ : G.obj u ⊗ G.obj H₁ ⟶ G.obj A ⊗ G.obj w := μ u H₁ ≫ G.map ev₁ ≫ δ A w
    let φ₂ : G.obj v ⊗ G.obj H₂ ⟶ G.obj B ⊗ G.obj z := μ v H₂ ≫ G.map ev₂ ≫ δ B z
    ((biclosedAdjL hbiD adj1 (Fbar.obj x₁y₁)).homEquiv (H₁ ⊗ H₂)
        (ForgetEnrichment.of V targetObj)).symm
        (VMonoidalCategory.vTensorHom x₁ x₂ y₁ y₂ ≫ Fbar.map x₁y₁ x₂y₂ ≫
          ePostComp (V := V) (Fbar.obj x₁y₁) (ForgetEnrichment.homTo V ν₂)) =
      (α_ Fab (G.obj (u ⊗ v)) (G.obj (H₁ ⊗ H₂))).hom ≫
        ((F.vTensorIso a b).hom ⊗ₘ δ u v ▷ G.obj (H₁ ⊗ H₂)) ≫
        ((Fa ⊗ Fb) ◁ ((G.obj u ⊗ G.obj v) ◁ δ H₁ H₂)) ≫
        ((Fa ⊗ Fb) ◁ (α_ (G.obj u) (G.obj v) (G.obj H₁ ⊗ G.obj H₂)).hom) ≫
        ((Fa ⊗ Fb) ◁ (G.obj u ◁ (α_ (G.obj v) (G.obj H₁) (G.obj H₂)).inv)) ≫
        ((Fa ⊗ Fb) ◁ (G.obj u ◁ ((centerHalfBraiding hbiD adj1 H₁ (G.obj v)).hom ▷ G.obj H₂))) ≫
        ((Fa ⊗ Fb) ◁ (G.obj u ◁ (α_ (G.obj H₁) (G.obj v) (G.obj H₂)).hom)) ≫
        ((Fa ⊗ Fb) ◁ (α_ (G.obj u) (G.obj H₁) (G.obj v ⊗ G.obj H₂)).inv) ≫
        ((Fa ⊗ Fb) ◁ (φ₁ ⊗ₘ φ₂)) ≫
        (α_ Fa Fb ((G.obj A ⊗ G.obj w) ⊗ (G.obj B ⊗ G.obj z))).hom ≫
        (Fa ◁ (α_ Fb (G.obj A ⊗ G.obj w) (G.obj B ⊗ G.obj z)).inv) ≫
        (Fa ◁ ((α_ Fb (G.obj A) (G.obj w)).inv ▷ (G.obj B ⊗ G.obj z))) ≫
        (Fa ◁ (((centerHalfBraiding hbiD adj1 A Fb).hom ▷ G.obj w) ▷ (G.obj B ⊗ G.obj z))) ≫
        (Fa ◁ ((α_ (G.obj A) Fb (G.obj w)).hom ▷ (G.obj B ⊗ G.obj z))) ≫
        (Fa ◁ ((G.obj A ◁ (centerHalfBraiding hbiD adj1 w Fb).hom) ▷ (G.obj B ⊗ G.obj z))) ≫
        (Fa ◁ ((α_ (G.obj A) (G.obj w) Fb).inv ▷ (G.obj B ⊗ G.obj z))) ≫
        (Fa ◁ (α_ (G.obj A ⊗ G.obj w) Fb (G.obj B ⊗ G.obj z)).hom) ≫
        (α_ Fa (G.obj A ⊗ G.obj w) (Fb ⊗ (G.obj B ⊗ G.obj z))).inv ≫
        (((α_ Fa (G.obj A) (G.obj w)).inv ≫ (evalF a c ▷ G.obj w)) ⊗ₘ
          ((α_ Fb (G.obj B) (G.obj z)).inv ≫ (evalF b d ▷ G.obj z))) := by
  intro adj1 vadjD G Fbar μ δ a u b v c w d z A B H₁ H₂ ab cd x₁y₁ x₂y₂
    Fa Fb Fc Fd Fab Fcd evalF ν₂ targetObj ev₁ ev₂ φ₁ φ₂
  have hLHS_mate : ((biclosedAdjL hbiD adj1 (Fbar.obj x₁y₁)).homEquiv (H₁ ⊗ H₂)
        (ForgetEnrichment.of V targetObj)).symm
        (VMonoidalCategory.vTensorHom x₁ x₂ y₁ y₂ ≫ Fbar.map x₁y₁ x₂y₂ ≫
          ePostComp (V := V) (Fbar.obj x₁y₁) (ForgetEnrichment.homTo V ν₂)) =
      (α_ Fab (G.obj (u ⊗ v)) (G.obj (H₁ ⊗ H₂))).hom ≫
        (Fab ◁ (μ (u ⊗ v) (H₁ ⊗ H₂) ≫
          G.map (uncurry (A := u ⊗ v) (completionVTensorHom x₁ x₂ y₁ y₂)) ≫
          δ (ab ⟶[V] cd) (w ⊗ z))) ≫
        (α_ Fab (G.obj (ab ⟶[V] cd)) (G.obj (w ⊗ z))).inv ≫
        (evalF ab cd ▷ G.obj (w ⊗ z)) ≫ ν₂ := by
    have h1 := biclosed_symm_ePostComp hbiD adj1
      (VMonoidalCategory.vTensorHom x₁ x₂ y₁ y₂ ≫ Fbar.map x₁y₁ x₂y₂) ν₂
    have h2 := (biclosedAdjL hbiD adj1 (Fbar.obj x₁y₁)).homEquiv_naturality_left_symm
      (VMonoidalCategory.vTensorHom x₁ x₂ y₁ y₂) (Fbar.map x₁y₁ x₂y₂)
    have h3 : ((biclosedAdjL hbiD adj1 (Fbar.obj x₁y₁)).homEquiv (x₁y₁ ⟶[V] x₂y₂)
          (ForgetEnrichment.of V (Fbar.obj x₂y₂))).symm (Fbar.map x₁y₁ x₂y₂) =
        (α_ Fab (G.obj (u ⊗ v)) (G.obj (x₁y₁ ⟶[V] x₂y₂))).hom ≫
          (Fab ◁ (μ (u ⊗ v) (x₁y₁ ⟶[V] x₂y₂) ≫
            G.map ((ihom.ev (u ⊗ v)).app ((ab ⟶[V] cd) ⊗ (w ⊗ z))) ≫
            δ (ab ⟶[V] cd) (w ⊗ z))) ≫
          (α_ Fab (G.obj (ab ⟶[V] cd)) (G.obj (w ⊗ z))).inv ≫
          (evalF ab cd ▷ G.obj (w ⊗ z)) :=
      liftToCompletion_eval_eq hbiD vadj1 F.toVFunctor x₁y₁ x₂y₂
    have hass : VMonoidalCategory.vTensorHom x₁ x₂ y₁ y₂ ≫ Fbar.map x₁y₁ x₂y₂ ≫
          ePostComp (V := V) (Fbar.obj x₁y₁) (homToOf ν₂) =
        (VMonoidalCategory.vTensorHom x₁ x₂ y₁ y₂ ≫ Fbar.map x₁y₁ x₂y₂) ≫
          ePostComp (V := V) (Fbar.obj x₁y₁) (homToOf ν₂) := (Category.assoc _ _ _).symm
    refine (congrArg _ hass).trans <| h1.trans <|
      (congrArg (· ≫ ν₂) (h2.trans (congrArg _ h3))).trans ?_
    have hnat : ((Fab ⊗ G.obj (u ⊗ v)) ◁ G.map (completionVTensorHom x₁ x₂ y₁ y₂)) ≫
          (α_ Fab (G.obj (u ⊗ v)) (G.obj (x₁y₁ ⟶[V] x₂y₂))).hom ≫
          (Fab ◁ (μ (u ⊗ v) (x₁y₁ ⟶[V] x₂y₂) ≫
            G.map ((ihom.ev (u ⊗ v)).app ((ab ⟶[V] cd) ⊗ (w ⊗ z))) ≫
            δ (ab ⟶[V] cd) (w ⊗ z))) =
        (α_ Fab (G.obj (u ⊗ v)) (G.obj (H₁ ⊗ H₂))).hom ≫
          (Fab ◁ (μ (u ⊗ v) (H₁ ⊗ H₂) ≫
            G.map (uncurry (A := u ⊗ v) (completionVTensorHom x₁ x₂ y₁ y₂)) ≫
            δ (ab ⟶[V] cd) (w ⊗ z))) := by
      have ha : ((Fab ⊗ G.obj (u ⊗ v)) ◁ G.map (completionVTensorHom x₁ x₂ y₁ y₂)) ≫
            (α_ Fab (G.obj (u ⊗ v)) (G.obj (x₁y₁ ⟶[V] x₂y₂))).hom =
          (α_ Fab (G.obj (u ⊗ v)) (G.obj (H₁ ⊗ H₂))).hom ≫
            (Fab ◁ (G.obj (u ⊗ v) ◁ G.map (completionVTensorHom x₁ x₂ y₁ y₂))) :=
        associator_naturality_right Fab (G.obj (u ⊗ v))
          (G.map (completionVTensorHom x₁ x₂ y₁ y₂))
      have hμn : ((G.obj (u ⊗ v) ◁ G.map (completionVTensorHom x₁ x₂ y₁ y₂)) ≫
            μ (u ⊗ v) (x₁y₁ ⟶[V] x₂y₂)) =
          μ (u ⊗ v) (H₁ ⊗ H₂) ≫ G.map ((u ⊗ v) ◁ completionVTensorHom x₁ x₂ y₁ y₂) := by
        have hn := centerLiftDeltaIso_inv_natural hbiD vadj1
          (𝟙 (u ⊗ v)) (completionVTensorHom x₁ x₂ y₁ y₂)
        change (G.map (𝟙 (u ⊗ v)) ⊗ₘ G.map (completionVTensorHom x₁ x₂ y₁ y₂)) ≫
            μ (u ⊗ v) (x₁y₁ ⟶[V] x₂y₂) =
          μ (u ⊗ v) (H₁ ⊗ H₂) ≫ G.map (𝟙 (u ⊗ v) ⊗ₘ completionVTensorHom x₁ x₂ y₁ y₂) at hn
        rw [G.map_id, id_tensorHom, id_tensorHom] at hn
        exact hn
      calc
        _ = (α_ Fab (G.obj (u ⊗ v)) (G.obj (H₁ ⊗ H₂))).hom ≫
              (Fab ◁ (G.obj (u ⊗ v) ◁ G.map (completionVTensorHom x₁ x₂ y₁ y₂))) ≫
              (Fab ◁ (μ (u ⊗ v) (x₁y₁ ⟶[V] x₂y₂) ≫
                G.map ((ihom.ev (u ⊗ v)).app ((ab ⟶[V] cd) ⊗ (w ⊗ z))) ≫
                δ (ab ⟶[V] cd) (w ⊗ z))) := by
          rw [← Category.assoc ((Fab ⊗ G.obj (u ⊗ v)) ◁ _), ha, Category.assoc]
        _ = (α_ Fab (G.obj (u ⊗ v)) (G.obj (H₁ ⊗ H₂))).hom ≫
              (Fab ◁ ((G.obj (u ⊗ v) ◁ G.map (completionVTensorHom x₁ x₂ y₁ y₂)) ≫
                μ (u ⊗ v) (x₁y₁ ⟶[V] x₂y₂) ≫
                G.map ((ihom.ev (u ⊗ v)).app ((ab ⟶[V] cd) ⊗ (w ⊗ z))) ≫
                δ (ab ⟶[V] cd) (w ⊗ z))) := by
          rw [← whiskerLeft_comp]
        _ = _ := by
          rw [← Category.assoc (G.obj (u ⊗ v) ◁ _), hμn, Category.assoc,
            ← G.map_comp_assoc, ← uncurry_eq]
    have hnat' : (((Fab ⊗ G.obj (u ⊗ v)) ◁ G.map (completionVTensorHom x₁ x₂ y₁ y₂)) ≫
          (α_ Fab (G.obj (u ⊗ v)) (G.obj (x₁y₁ ⟶[V] x₂y₂))).hom ≫
          (Fab ◁ (μ (u ⊗ v) (x₁y₁ ⟶[V] x₂y₂) ≫
            G.map ((ihom.ev (u ⊗ v)).app ((ab ⟶[V] cd) ⊗ (w ⊗ z))) ≫
            δ (ab ⟶[V] cd) (w ⊗ z))) ≫
          (α_ Fab (G.obj (ab ⟶[V] cd)) (G.obj (w ⊗ z))).inv ≫
          (evalF ab cd ▷ G.obj (w ⊗ z))) ≫ ν₂ =
        (α_ Fab (G.obj (u ⊗ v)) (G.obj (H₁ ⊗ H₂))).hom ≫
          (Fab ◁ (μ (u ⊗ v) (H₁ ⊗ H₂) ≫
            G.map (uncurry (A := u ⊗ v) (completionVTensorHom x₁ x₂ y₁ y₂)) ≫
            δ (ab ⟶[V] cd) (w ⊗ z))) ≫
          (α_ Fab (G.obj (ab ⟶[V] cd)) (G.obj (w ⊗ z))).inv ≫
          (evalF ab cd ▷ G.obj (w ⊗ z)) ≫ ν₂ := by
      have h := congrArg (· ≫ (α_ Fab (G.obj (ab ⟶[V] cd)) (G.obj (w ⊗ z))).inv ≫
        (evalF ab cd ▷ G.obj (w ⊗ z)) ≫ ν₂) hnat
      simpa only [Category.assoc] using h
    exact hnat'
  have hcomp_G := liftVTensorIso_nat_comp_G hbiD vadj1 x₁ y₁ x₂ y₂
  dsimp only at hcomp_G
  rw [hLHS_mate, hcomp_G]
  -- Unfold `ν₂` and cancel `μ w z ≫ δ w z = 𝟙`
  have hμδ_wz : μ w z ≫ δ w z = 𝟙 (G.obj w ⊗ G.obj z) :=
    (centerLiftDeltaIso hbiD vadj1 w z).inv_hom_id
  have hδμ_AB : μ A B ≫ δ A B = 𝟙 (G.obj A ⊗ G.obj B) :=
    (centerLiftDeltaIso hbiD vadj1 A B).inv_hom_id
  -- Apply `evalF_vTensorIso_natural` composed with `μ A B`
  have hevF := evalF_vTensorIso_natural hbiD vadj1 F a b c d
  have hevF_μ : (Fab ◁ (μ A B ≫ G.map (VMonoidalCategory.vTensorHom a c b d))) ≫
        evalF ab cd ≫ (F.vTensorIso c d).hom =
      ((F.vTensorIso a b).hom ▷ (G.obj A ⊗ G.obj B)) ≫
        (α_ (Fa ⊗ Fb) (G.obj A) (G.obj B)).inv ≫
        (((α_ Fa Fb (G.obj A)).hom ≫
          (Fa ◁ (centerHalfBraiding hbiD adj1 A Fb).hom) ≫
          (α_ Fa (G.obj A) Fb).inv) ▷ G.obj B) ≫
        (α_ (Fa ⊗ G.obj A) Fb (G.obj B)).hom ≫
        (evalF a c ⊗ₘ evalF b d) := by
    have h1 := congrArg ((Fab ◁ μ A B) ≫ ·) hevF
    change ((Fab ◁ μ A B) ≫
          (Fab ◁ G.map (VMonoidalCategory.vTensorHom a c b d)) ≫
          evalF ab cd ≫ (F.vTensorIso c d).hom) =
        (Fab ◁ μ A B) ≫
          ((F.vTensorIso a b).hom ▷ G.obj (A ⊗ B)) ≫
          ((Fa ⊗ Fb) ◁ δ A B) ≫
          (α_ (Fa ⊗ Fb) (G.obj A) (G.obj B)).inv ≫
          (((α_ Fa Fb (G.obj A)).hom ≫
            (Fa ◁ (centerHalfBraiding hbiD adj1 A Fb).hom) ≫
            (α_ Fa (G.obj A) Fb).inv) ▷ G.obj B) ≫
          (α_ (Fa ⊗ G.obj A) Fb (G.obj B)).hom ≫
          (evalF a c ⊗ₘ evalF b d) at h1
    rw [← whiskerLeft_comp_assoc] at h1
    have hpush : (Fab ◁ μ A B) ≫ ((F.vTensorIso a b).hom ▷ G.obj (A ⊗ B)) ≫
          ((Fa ⊗ Fb) ◁ δ A B) =
        (F.vTensorIso a b).hom ▷ (G.obj A ⊗ G.obj B) := by
      rw [whisker_exchange_assoc]
      change ((F.vTensorIso a b).hom ▷ (G.obj A ⊗ G.obj B)) ≫
        ((Fa ⊗ Fb) ◁ μ A B) ≫ ((Fa ⊗ Fb) ◁ δ A B) = _
      rw [← whiskerLeft_comp, hδμ_AB, whiskerLeft_id]
      exact Category.comp_id _
    rw [← Category.assoc (Fab ◁ μ A B), ← Category.assoc _ ((Fa ⊗ Fb) ◁ δ A B),
      Category.assoc (Fab ◁ μ A B), hpush] at h1
    exact h1
  -- Cancel `e_{w, G B}⁻¹` against `e_{w, Fd}` pulled back through `evalF b d`!
  have hpull : (evalF b d ▷ G.obj w) ≫ (centerHalfBraiding hbiD adj1 w Fd).hom =
      (α_ Fb (G.obj B) (G.obj w)).hom ≫
        (Fb ◁ (centerHalfBraiding hbiD adj1 w (G.obj B)).hom) ≫
        (α_ Fb (G.obj w) (G.obj B)).inv ≫
        ((centerHalfBraiding hbiD adj1 w Fb).hom ▷ G.obj B) ≫
        (α_ (G.obj w) Fb (G.obj B)).hom ≫
        (G.obj w ◁ evalF b d) := by
    have hnat : (evalF b d ▷ G.obj w) ≫ (centerHalfBraiding hbiD adj1 w Fd).hom =
        (centerHalfBraiding hbiD adj1 w (Fb ⊗ G.obj B)).hom ≫ (G.obj w ◁ evalF b d) :=
      centerHalfBraiding_naturality hbiD adj1 w (evalF b d)
    rw [hnat, centerHalfBraiding_monoidal hbiD adj1 w Fb (G.obj B)]
    simp only [Category.assoc]; rfl
  have hcanB : (centerHalfBraiding hbiD adj1 w (G.obj B)).inv ≫
        (centerHalfBraiding hbiD adj1 w (G.obj B)).hom =
      𝟙 (G.obj w ⊗ G.obj B) :=
    Iso.inv_hom_id (centerHalfBraiding hbiD adj1 w (G.obj B))
  -- Rewrite `ν₂` explicitly without mangling `ForgetEnrichment.of`
  have hν₂ : ν₂ = ((F.vTensorIso c d).hom ⊗ₘ δ w z) ≫
      (α_ Fc Fd (G.obj w ⊗ G.obj z)).hom ≫
      (Fc ◁ (α_ Fd (G.obj w) (G.obj z)).inv) ≫
      (Fc ◁ ((centerHalfBraiding hbiD adj1 w Fd).hom ▷ G.obj z)) ≫
      (Fc ◁ (α_ (G.obj w) Fd (G.obj z)).hom) ≫
      (α_ Fc (G.obj w) (Fd ⊗ G.obj z)).inv := by rfl
  rw [hν₂]
  -- Step A: Push `(μ w z)` to cancel `δ w z`, and isolate `evalF ab cd ≫ F.vTensorIso c d`
  have hstepA : (α_ Fab (G.obj (u ⊗ v)) (G.obj (H₁ ⊗ H₂))).hom ≫
        (Fab ◁ ((δ u v ⊗ₘ δ H₁ H₂) ≫
          (α_ (G.obj u) (G.obj v) (G.obj H₁ ⊗ G.obj H₂)).hom ≫
          (G.obj u ◁ (α_ (G.obj v) (G.obj H₁) (G.obj H₂)).inv) ≫
          (G.obj u ◁ ((centerHalfBraiding hbiD adj1 H₁ (G.obj v)).hom ▷ G.obj H₂)) ≫
          (G.obj u ◁ (α_ (G.obj H₁) (G.obj v) (G.obj H₂)).hom) ≫
          (α_ (G.obj u) (G.obj H₁) (G.obj v ⊗ G.obj H₂)).inv ≫
          (φ₁ ⊗ₘ φ₂) ≫
          (α_ (G.obj A) (G.obj w) (G.obj B ⊗ G.obj z)).hom ≫
          (G.obj A ◁ (α_ (G.obj w) (G.obj B) (G.obj z)).inv) ≫
          (G.obj A ◁ ((centerHalfBraiding hbiD adj1 w (G.obj B)).inv ▷ G.obj z)) ≫
          (G.obj A ◁ (α_ (G.obj B) (G.obj w) (G.obj z)).hom) ≫
          (α_ (G.obj A) (G.obj B) (G.obj w ⊗ G.obj z)).inv ≫
          ((μ A B ≫ G.map (VMonoidalCategory.vTensorHom a c b d)) ▷ (G.obj w ⊗ G.obj z)) ≫
          (G.obj (ab ⟶[V] cd) ◁ μ w z))) ≫
        (α_ Fab (G.obj (ab ⟶[V] cd)) (G.obj (w ⊗ z))).inv ≫
        (evalF ab cd ▷ G.obj (w ⊗ z)) ≫
        ((F.vTensorIso c d).hom ⊗ₘ δ w z) ≫
        (α_ Fc Fd (G.obj w ⊗ G.obj z)).hom ≫
        (Fc ◁ (α_ Fd (G.obj w) (G.obj z)).inv) ≫
        (Fc ◁ ((centerHalfBraiding hbiD adj1 w Fd).hom ▷ G.obj z)) ≫
        (Fc ◁ (α_ (G.obj w) Fd (G.obj z)).hom) ≫
        (α_ Fc (G.obj w) (Fd ⊗ G.obj z)).inv =
      (α_ Fab (G.obj (u ⊗ v)) (G.obj (H₁ ⊗ H₂))).hom ≫
        (Fab ◁ ((δ u v ⊗ₘ δ H₁ H₂) ≫
          (α_ (G.obj u) (G.obj v) (G.obj H₁ ⊗ G.obj H₂)).hom ≫
          (G.obj u ◁ (α_ (G.obj v) (G.obj H₁) (G.obj H₂)).inv) ≫
          (G.obj u ◁ ((centerHalfBraiding hbiD adj1 H₁ (G.obj v)).hom ▷ G.obj H₂)) ≫
          (G.obj u ◁ (α_ (G.obj H₁) (G.obj v) (G.obj H₂)).hom) ≫
          (α_ (G.obj u) (G.obj H₁) (G.obj v ⊗ G.obj H₂)).inv ≫
          (φ₁ ⊗ₘ φ₂) ≫
          (α_ (G.obj A) (G.obj w) (G.obj B ⊗ G.obj z)).hom ≫
          (G.obj A ◁ (α_ (G.obj w) (G.obj B) (G.obj z)).inv) ≫
          (G.obj A ◁ ((centerHalfBraiding hbiD adj1 w (G.obj B)).inv ▷ G.obj z)) ≫
          (G.obj A ◁ (α_ (G.obj B) (G.obj w) (G.obj z)).hom) ≫
          (α_ (G.obj A) (G.obj B) (G.obj w ⊗ G.obj z)).inv)) ≫
        (α_ Fab (G.obj A ⊗ G.obj B) (G.obj w ⊗ G.obj z)).inv ≫
        (((Fab ◁ (μ A B ≫ G.map (VMonoidalCategory.vTensorHom a c b d))) ≫
          evalF ab cd ≫ (F.vTensorIso c d).hom) ⊗ₘ (μ w z ≫ δ w z)) ≫
        (α_ Fc Fd (G.obj w ⊗ G.obj z)).hom ≫
        (Fc ◁ (α_ Fd (G.obj w) (G.obj z)).inv) ≫
        (Fc ◁ ((centerHalfBraiding hbiD adj1 w Fd).hom ▷ G.obj z)) ≫
        (Fc ◁ (α_ (G.obj w) Fd (G.obj z)).hom) ≫
        (α_ Fc (G.obj w) (Fd ⊗ G.obj z)).inv := by
    have hswap1 : ((Fab ⊗ G.obj (ab ⟶[V] cd)) ◁ μ w z) ≫ (evalF ab cd ▷ G.obj (w ⊗ z)) =
        (evalF ab cd ▷ (G.obj w ⊗ G.obj z)) ≫ (Fcd ◁ μ w z) :=
      whisker_exchange (evalF ab cd) (μ w z)
    have h1 : (α_ Fab (G.obj (u ⊗ v)) (G.obj (H₁ ⊗ H₂))).hom ≫
          (Fab ◁ ((δ u v ⊗ₘ δ H₁ H₂) ≫
            (α_ (G.obj u) (G.obj v) (G.obj H₁ ⊗ G.obj H₂)).hom ≫
            (G.obj u ◁ (α_ (G.obj v) (G.obj H₁) (G.obj H₂)).inv) ≫
            (G.obj u ◁ ((centerHalfBraiding hbiD adj1 H₁ (G.obj v)).hom ▷ G.obj H₂)) ≫
            (G.obj u ◁ (α_ (G.obj H₁) (G.obj v) (G.obj H₂)).hom) ≫
            (α_ (G.obj u) (G.obj H₁) (G.obj v ⊗ G.obj H₂)).inv ≫
            (φ₁ ⊗ₘ φ₂) ≫
            (α_ (G.obj A) (G.obj w) (G.obj B ⊗ G.obj z)).hom ≫
            (G.obj A ◁ (α_ (G.obj w) (G.obj B) (G.obj z)).inv) ≫
            (G.obj A ◁ ((centerHalfBraiding hbiD adj1 w (G.obj B)).inv ▷ G.obj z)) ≫
            (G.obj A ◁ (α_ (G.obj B) (G.obj w) (G.obj z)).hom) ≫
            (α_ (G.obj A) (G.obj B) (G.obj w ⊗ G.obj z)).inv ≫
            ((μ A B ≫ G.map (VMonoidalCategory.vTensorHom a c b d)) ▷ (G.obj w ⊗ G.obj z)) ≫
            (G.obj (ab ⟶[V] cd) ◁ μ w z))) ≫
          (α_ Fab (G.obj (ab ⟶[V] cd)) (G.obj (w ⊗ z))).inv ≫
          (evalF ab cd ▷ G.obj (w ⊗ z)) ≫
          ((F.vTensorIso c d).hom ⊗ₘ δ w z) =
        (α_ Fab (G.obj (u ⊗ v)) (G.obj (H₁ ⊗ H₂))).hom ≫
          (Fab ◁ ((δ u v ⊗ₘ δ H₁ H₂) ≫
            (α_ (G.obj u) (G.obj v) (G.obj H₁ ⊗ G.obj H₂)).hom ≫
            (G.obj u ◁ (α_ (G.obj v) (G.obj H₁) (G.obj H₂)).inv) ≫
            (G.obj u ◁ ((centerHalfBraiding hbiD adj1 H₁ (G.obj v)).hom ▷ G.obj H₂)) ≫
            (G.obj u ◁ (α_ (G.obj H₁) (G.obj v) (G.obj H₂)).hom) ≫
            (α_ (G.obj u) (G.obj H₁) (G.obj v ⊗ G.obj H₂)).inv ≫
            (φ₁ ⊗ₘ φ₂) ≫
            (α_ (G.obj A) (G.obj w) (G.obj B ⊗ G.obj z)).hom ≫
            (G.obj A ◁ (α_ (G.obj w) (G.obj B) (G.obj z)).inv) ≫
            (G.obj A ◁ ((centerHalfBraiding hbiD adj1 w (G.obj B)).inv ▷ G.obj z)) ≫
            (G.obj A ◁ (α_ (G.obj B) (G.obj w) (G.obj z)).hom) ≫
            (α_ (G.obj A) (G.obj B) (G.obj w ⊗ G.obj z)).inv)) ≫
          (α_ Fab (G.obj A ⊗ G.obj B) (G.obj w ⊗ G.obj z)).inv ≫
          ((Fab ◁ (μ A B ≫ G.map (VMonoidalCategory.vTensorHom a c b d))) ▷
            (G.obj w ⊗ G.obj z)) ≫
          (((Fab ⊗ G.obj (ab ⟶[V] cd)) ◁ μ w z) ≫ (evalF ab cd ▷ G.obj (w ⊗ z))) ≫
          ((F.vTensorIso c d).hom ⊗ₘ δ w z) := by monoidal
    rw [reassoc_of% h1, reassoc_of% hswap1, tensorHom_def' (F.vTensorIso c d).hom,
      tensorHom_def ((Fab ◁ _) ≫ evalF ab cd ≫ (F.vTensorIso c d).hom)]
    have hmid_wz : Fcd ◁ μ w z ≫ (Fcd ◁ δ w z ≫ (F.vTensorIso c d).hom ▷ (G.obj w ⊗ G.obj z)) =
        (F.vTensorIso c d).hom ▷ (G.obj w ⊗ G.obj z) ≫ ((Fc ⊗ Fd) ◁ (μ w z ≫ δ w z)) := by
      rw [← Category.assoc, ← whiskerLeft_comp, whisker_exchange]; rfl
    have hmid_wz' : Fcd ◁ μ w z ≫
          ForgetEnrichment.of V (F.toVFunctor.obj (VMonoidalCategory.vTensorObj V c d)) ◁ δ w z ≫
            (F.vTensorIso c d).hom ▷
              (L₁.forget.obj ((vhatForgetEquiv V).inverse.obj w) ⊗
                L₁.forget.obj ((vhatForgetEquiv V).inverse.obj z)) =
        (F.vTensorIso c d).hom ▷ (G.obj w ⊗ G.obj z) ≫
          ((Fc ⊗ Fd) ◁ (μ w z ≫ δ w z)) := hmid_wz
    simp only [Category.assoc]
    rw [reassoc_of% hmid_wz']
    monoidal
  rw [hstepA, hevF_μ, hμδ_wz]
  -- Step B: Push `evalF b d` onto `centerHalfBraiding w Fd`, apply `hpull`, and cancel `hcanB`
  have hstepB : (α_ Fab (G.obj (u ⊗ v)) (G.obj (H₁ ⊗ H₂))).hom ≫
        (Fab ◁ ((δ u v ⊗ₘ δ H₁ H₂) ≫
          (α_ (G.obj u) (G.obj v) (G.obj H₁ ⊗ G.obj H₂)).hom ≫
          (G.obj u ◁ (α_ (G.obj v) (G.obj H₁) (G.obj H₂)).inv) ≫
          (G.obj u ◁ ((centerHalfBraiding hbiD adj1 H₁ (G.obj v)).hom ▷ G.obj H₂)) ≫
          (G.obj u ◁ (α_ (G.obj H₁) (G.obj v) (G.obj H₂)).hom) ≫
          (α_ (G.obj u) (G.obj H₁) (G.obj v ⊗ G.obj H₂)).inv ≫
          (φ₁ ⊗ₘ φ₂) ≫
          (α_ (G.obj A) (G.obj w) (G.obj B ⊗ G.obj z)).hom ≫
          (G.obj A ◁ (α_ (G.obj w) (G.obj B) (G.obj z)).inv) ≫
          (G.obj A ◁ ((centerHalfBraiding hbiD adj1 w (G.obj B)).inv ▷ G.obj z)) ≫
          (G.obj A ◁ (α_ (G.obj B) (G.obj w) (G.obj z)).hom) ≫
          (α_ (G.obj A) (G.obj B) (G.obj w ⊗ G.obj z)).inv)) ≫
        (α_ Fab (G.obj A ⊗ G.obj B) (G.obj w ⊗ G.obj z)).inv ≫
        ((((F.vTensorIso a b).hom ▷ (G.obj A ⊗ G.obj B)) ≫
          (α_ (Fa ⊗ Fb) (G.obj A) (G.obj B)).inv ≫
          (((α_ Fa Fb (G.obj A)).hom ≫
            (Fa ◁ (centerHalfBraiding hbiD adj1 A Fb).hom) ≫
            (α_ Fa (G.obj A) Fb).inv) ▷ G.obj B) ≫
          (α_ (Fa ⊗ G.obj A) Fb (G.obj B)).hom ≫
          (evalF a c ⊗ₘ evalF b d)) ⊗ₘ 𝟙 (G.obj w ⊗ G.obj z)) ≫
        (α_ Fc Fd (G.obj w ⊗ G.obj z)).hom ≫
        (Fc ◁ (α_ Fd (G.obj w) (G.obj z)).inv) ≫
        (Fc ◁ ((centerHalfBraiding hbiD adj1 w Fd).hom ▷ G.obj z)) ≫
        (Fc ◁ (α_ (G.obj w) Fd (G.obj z)).hom) ≫
        (α_ Fc (G.obj w) (Fd ⊗ G.obj z)).inv =
      (α_ Fab (G.obj (u ⊗ v)) (G.obj (H₁ ⊗ H₂))).hom ≫
        ((F.vTensorIso a b).hom ⊗ₘ δ u v ▷ G.obj (H₁ ⊗ H₂)) ≫
        ((Fa ⊗ Fb) ◁ ((G.obj u ⊗ G.obj v) ◁ δ H₁ H₂)) ≫
        ((Fa ⊗ Fb) ◁ (α_ (G.obj u) (G.obj v) (G.obj H₁ ⊗ G.obj H₂)).hom) ≫
        ((Fa ⊗ Fb) ◁ (G.obj u ◁ (α_ (G.obj v) (G.obj H₁) (G.obj H₂)).inv)) ≫
        ((Fa ⊗ Fb) ◁ (G.obj u ◁ ((centerHalfBraiding hbiD adj1 H₁ (G.obj v)).hom ▷ G.obj H₂))) ≫
        ((Fa ⊗ Fb) ◁ (G.obj u ◁ (α_ (G.obj H₁) (G.obj v) (G.obj H₂)).hom)) ≫
        ((Fa ⊗ Fb) ◁ (α_ (G.obj u) (G.obj H₁) (G.obj v ⊗ G.obj H₂)).inv) ≫
        ((Fa ⊗ Fb) ◁ (φ₁ ⊗ₘ φ₂)) ≫
        ((Fa ⊗ Fb) ◁ (α_ (G.obj A) (G.obj w) (G.obj B ⊗ G.obj z)).hom) ≫
        ((Fa ⊗ Fb) ◁ (G.obj A ◁ (α_ (G.obj w) (G.obj B) (G.obj z)).inv)) ≫
        ((Fa ⊗ Fb) ◁ (G.obj A ◁ ((centerHalfBraiding hbiD adj1 w (G.obj B)).inv ▷ G.obj z))) ≫
        ((Fa ⊗ Fb) ◁ (G.obj A ◁ (α_ (G.obj B) (G.obj w) (G.obj z)).hom)) ≫
        ((Fa ⊗ Fb) ◁ (α_ (G.obj A) (G.obj B) (G.obj w ⊗ G.obj z)).inv) ≫
        (α_ (Fa ⊗ Fb) (G.obj A ⊗ G.obj B) (G.obj w ⊗ G.obj z)).inv ≫
        (((α_ (Fa ⊗ Fb) (G.obj A) (G.obj B)).inv ≫
          (((α_ Fa Fb (G.obj A)).hom ≫
            (Fa ◁ (centerHalfBraiding hbiD adj1 A Fb).hom) ≫
            (α_ Fa (G.obj A) Fb).inv) ▷ G.obj B) ≫
          (α_ (Fa ⊗ G.obj A) Fb (G.obj B)).hom ≫
          (evalF a c ▷ (Fb ⊗ G.obj B))) ▷ (G.obj w ⊗ G.obj z)) ≫
        (α_ Fc (Fb ⊗ G.obj B) (G.obj w ⊗ G.obj z)).hom ≫
        (Fc ◁ (α_ (Fb ⊗ G.obj B) (G.obj w) (G.obj z)).inv) ≫
        (Fc ◁ (((evalF b d ▷ G.obj w) ≫ (centerHalfBraiding hbiD adj1 w Fd).hom) ▷ G.obj z)) ≫
        (Fc ◁ (α_ (G.obj w) Fd (G.obj z)).hom) ≫
        (α_ Fc (G.obj w) (Fd ⊗ G.obj z)).inv := by
    let body : G.obj (u ⊗ v) ⊗ G.obj (H₁ ⊗ H₂) ⟶ (G.obj A ⊗ G.obj B) ⊗ (G.obj w ⊗ G.obj z) :=
      (δ u v ⊗ₘ δ H₁ H₂) ≫
        (α_ (G.obj u) (G.obj v) (G.obj H₁ ⊗ G.obj H₂)).hom ≫
        (G.obj u ◁ (α_ (G.obj v) (G.obj H₁) (G.obj H₂)).inv) ≫
        (G.obj u ◁ ((centerHalfBraiding hbiD adj1 H₁ (G.obj v)).hom ▷ G.obj H₂)) ≫
        (G.obj u ◁ (α_ (G.obj H₁) (G.obj v) (G.obj H₂)).hom) ≫
        (α_ (G.obj u) (G.obj H₁) (G.obj v ⊗ G.obj H₂)).inv ≫
        (φ₁ ⊗ₘ φ₂) ≫
        (α_ (G.obj A) (G.obj w) (G.obj B ⊗ G.obj z)).hom ≫
        (G.obj A ◁ (α_ (G.obj w) (G.obj B) (G.obj z)).inv) ≫
        (G.obj A ◁ ((centerHalfBraiding hbiD adj1 w (G.obj B)).inv ▷ G.obj z)) ≫
        (G.obj A ◁ (α_ (G.obj B) (G.obj w) (G.obj z)).hom) ≫
        (α_ (G.obj A) (G.obj B) (G.obj w ⊗ G.obj z)).inv
    have hswap_F : (Fab ◁ body) ≫
          ((F.vTensorIso a b).hom ▷ ((G.obj A ⊗ G.obj B) ⊗ (G.obj w ⊗ G.obj z))) =
        ((F.vTensorIso a b).hom ▷ (G.obj (u ⊗ v) ⊗ G.obj (H₁ ⊗ H₂))) ≫
          ((Fa ⊗ Fb) ◁ body) :=
      whisker_exchange (F.vTensorIso a b).hom body
    have hpreB : (α_ Fab (G.obj (u ⊗ v)) (G.obj (H₁ ⊗ H₂))).hom ≫
          (Fab ◁ body) ≫
          (α_ Fab (G.obj A ⊗ G.obj B) (G.obj w ⊗ G.obj z)).inv ≫
          ((((F.vTensorIso a b).hom ▷ (G.obj A ⊗ G.obj B)) ≫
            (α_ (Fa ⊗ Fb) (G.obj A) (G.obj B)).inv ≫
            (((α_ Fa Fb (G.obj A)).hom ≫
              (Fa ◁ (centerHalfBraiding hbiD adj1 A Fb).hom) ≫
              (α_ Fa (G.obj A) Fb).inv) ▷ G.obj B) ≫
            (α_ (Fa ⊗ G.obj A) Fb (G.obj B)).hom ≫
            (evalF a c ⊗ₘ evalF b d)) ⊗ₘ 𝟙 (G.obj w ⊗ G.obj z)) =
        (α_ Fab (G.obj (u ⊗ v)) (G.obj (H₁ ⊗ H₂))).hom ≫
          ((Fab ◁ body) ≫
            ((F.vTensorIso a b).hom ▷ ((G.obj A ⊗ G.obj B) ⊗ (G.obj w ⊗ G.obj z)))) ≫
          (α_ (Fa ⊗ Fb) (G.obj A ⊗ G.obj B) (G.obj w ⊗ G.obj z)).inv ≫
          (((α_ (Fa ⊗ Fb) (G.obj A) (G.obj B)).inv ≫
            (((α_ Fa Fb (G.obj A)).hom ≫
              (Fa ◁ (centerHalfBraiding hbiD adj1 A Fb).hom) ≫
              (α_ Fa (G.obj A) Fb).inv) ▷ G.obj B) ≫
            (α_ (Fa ⊗ G.obj A) Fb (G.obj B)).hom ≫
            (evalF a c ▷ (Fb ⊗ G.obj B))) ▷ (G.obj w ⊗ G.obj z)) ≫
          ((Fc ⊗ (Fb ⊗ G.obj B)) ◁ 𝟙 (G.obj w ⊗ G.obj z)) ≫
          ((Fc ◁ evalF b d) ▷ (G.obj w ⊗ G.obj z)) := by
      rw [tensorHom_def (evalF a c) (evalF b d)]
      monoidal
    change (α_ Fab (G.obj (u ⊗ v)) (G.obj (H₁ ⊗ H₂))).hom ≫
        (Fab ◁ body) ≫
        (α_ Fab (G.obj A ⊗ G.obj B) (G.obj w ⊗ G.obj z)).inv ≫
        ((((F.vTensorIso a b).hom ▷ (G.obj A ⊗ G.obj B)) ≫
          (α_ (Fa ⊗ Fb) (G.obj A) (G.obj B)).inv ≫
          (((α_ Fa Fb (G.obj A)).hom ≫
            (Fa ◁ (centerHalfBraiding hbiD adj1 A Fb).hom) ≫
            (α_ Fa (G.obj A) Fb).inv) ▷ G.obj B) ≫
          (α_ (Fa ⊗ G.obj A) Fb (G.obj B)).hom ≫
          (evalF a c ⊗ₘ evalF b d)) ⊗ₘ 𝟙 (G.obj w ⊗ G.obj z)) ≫
        (α_ Fc Fd (G.obj w ⊗ G.obj z)).hom ≫
        (Fc ◁ (α_ Fd (G.obj w) (G.obj z)).inv) ≫
        (Fc ◁ ((centerHalfBraiding hbiD adj1 w Fd).hom ▷ G.obj z)) ≫
        (Fc ◁ (α_ (G.obj w) Fd (G.obj z)).hom) ≫
        (α_ Fc (G.obj w) (Fd ⊗ G.obj z)).inv = _
    rw [reassoc_of% hpreB, reassoc_of% hswap_F]
    dsimp only [body]
    rw [tensorHom_def (F.vTensorIso a b).hom, tensorHom_def (δ u v) (δ H₁ H₂)]
    monoidal
  rw [hstepB, hpull]
  have hstepC_clean : ((Fa ⊗ Fb) ◁ (α_ (G.obj A) (G.obj w) (G.obj B ⊗ G.obj z)).hom) ≫
        ((Fa ⊗ Fb) ◁ (G.obj A ◁ (α_ (G.obj w) (G.obj B) (G.obj z)).inv)) ≫
        ((Fa ⊗ Fb) ◁ (G.obj A ◁ ((centerHalfBraiding hbiD adj1 w (G.obj B)).inv ▷ G.obj z))) ≫
        ((Fa ⊗ Fb) ◁ (G.obj A ◁ (α_ (G.obj B) (G.obj w) (G.obj z)).hom)) ≫
        ((Fa ⊗ Fb) ◁ (α_ (G.obj A) (G.obj B) (G.obj w ⊗ G.obj z)).inv) ≫
        (α_ (Fa ⊗ Fb) (G.obj A ⊗ G.obj B) (G.obj w ⊗ G.obj z)).inv ≫
        (((α_ (Fa ⊗ Fb) (G.obj A) (G.obj B)).inv ≫
          (((α_ Fa Fb (G.obj A)).hom ≫
            (Fa ◁ (centerHalfBraiding hbiD adj1 A Fb).hom) ≫
            (α_ Fa (G.obj A) Fb).inv) ▷ G.obj B) ≫
          (α_ (Fa ⊗ G.obj A) Fb (G.obj B)).hom ≫
          (evalF a c ▷ (Fb ⊗ G.obj B))) ▷ (G.obj w ⊗ G.obj z)) ≫
        (α_ Fc (Fb ⊗ G.obj B) (G.obj w ⊗ G.obj z)).hom ≫
        (Fc ◁ (α_ (Fb ⊗ G.obj B) (G.obj w) (G.obj z)).inv) ≫
        (Fc ◁ (((α_ Fb (G.obj B) (G.obj w)).hom ≫
          (Fb ◁ (centerHalfBraiding hbiD adj1 w (G.obj B)).hom) ≫
          (α_ Fb (G.obj w) (G.obj B)).inv ≫
          ((centerHalfBraiding hbiD adj1 w Fb).hom ▷ G.obj B) ≫
          (α_ (G.obj w) Fb (G.obj B)).hom ≫
          (G.obj w ◁ evalF b d)) ▷ G.obj z)) ≫
        (Fc ◁ (α_ (G.obj w) Fd (G.obj z)).hom) ≫
        (α_ Fc (G.obj w) (Fd ⊗ G.obj z)).inv =
      (α_ Fa Fb ((G.obj A ⊗ G.obj w) ⊗ (G.obj B ⊗ G.obj z))).hom ≫
        (Fa ◁ (α_ Fb (G.obj A ⊗ G.obj w) (G.obj B ⊗ G.obj z)).inv) ≫
        (Fa ◁ ((α_ Fb (G.obj A) (G.obj w)).inv ▷ (G.obj B ⊗ G.obj z))) ≫
        (Fa ◁ (((centerHalfBraiding hbiD adj1 A Fb).hom ▷ G.obj w) ▷ (G.obj B ⊗ G.obj z))) ≫
        (Fa ◁ ((α_ (G.obj A) Fb (G.obj w)).hom ▷ (G.obj B ⊗ G.obj z))) ≫
        (Fa ◁ ((G.obj A ◁ (centerHalfBraiding hbiD adj1 w Fb).hom) ▷ (G.obj B ⊗ G.obj z))) ≫
        (Fa ◁ ((α_ (G.obj A) (G.obj w) Fb).inv ▷ (G.obj B ⊗ G.obj z))) ≫
        (Fa ◁ (α_ (G.obj A ⊗ G.obj w) Fb (G.obj B ⊗ G.obj z)).hom) ≫
        (α_ Fa (G.obj A ⊗ G.obj w) (Fb ⊗ (G.obj B ⊗ G.obj z))).inv ≫
        (((α_ Fa (G.obj A) (G.obj w)).inv ≫ (evalF a c ▷ G.obj w)) ⊗ₘ
          ((α_ Fb (G.obj B) (G.obj z)).inv ≫ (evalF b d ▷ G.obj z))) := by
    let eBinv := (centerHalfBraiding hbiD adj1 w (G.obj B)).inv
    let eB := (centerHalfBraiding hbiD adj1 w (G.obj B)).hom
    let eAFb := (centerHalfBraiding hbiD adj1 A Fb).hom
    let ewFb := (centerHalfBraiding hbiD adj1 w Fb).hom
    -- Swap 1: `eBinv` commutes with `eAFb`
    have hsw1 : ((Fb ⊗ G.obj A) ◁ eBinv) ≫ (eAFb ▷ (G.obj B ⊗ G.obj w)) =
        (eAFb ▷ (G.obj w ⊗ G.obj B)) ≫ ((G.obj A ⊗ Fb) ◁ eBinv) :=
      whisker_exchange eAFb eBinv
    -- Swap 2: `evalF a c` commutes with `((Fb ◁ eB) ≫ ... ≫ (ewFb ▷ G B))`
    let restB : Fb ⊗ (G.obj B ⊗ G.obj w) ⟶ G.obj w ⊗ (Fb ⊗ G.obj B) :=
      (Fb ◁ eB) ≫ (α_ Fb (G.obj w) (G.obj B)).inv ≫
        (ewFb ▷ G.obj B) ≫ (α_ (G.obj w) Fb (G.obj B)).hom
    have hsw2 : (evalF a c ▷ (Fb ⊗ (G.obj B ⊗ G.obj w))) ≫ (Fc ◁ restB) =
        ((Fa ⊗ G.obj A) ◁ restB) ≫ (evalF a c ▷ (G.obj w ⊗ (Fb ⊗ G.obj B))) :=
      (whisker_exchange (evalF a c) restB).symm
    have hstepC' : ((Fa ⊗ Fb) ◁ (α_ (G.obj A) (G.obj w) (G.obj B ⊗ G.obj z)).hom) ≫
          ((Fa ⊗ Fb) ◁ (G.obj A ◁ (α_ (G.obj w) (G.obj B) (G.obj z)).inv)) ≫
          ((Fa ⊗ Fb) ◁ (G.obj A ◁ (eBinv ▷ G.obj z))) ≫
          ((Fa ⊗ Fb) ◁ (G.obj A ◁ (α_ (G.obj B) (G.obj w) (G.obj z)).hom)) ≫
          ((Fa ⊗ Fb) ◁ (α_ (G.obj A) (G.obj B) (G.obj w ⊗ G.obj z)).inv) ≫
          (α_ (Fa ⊗ Fb) (G.obj A ⊗ G.obj B) (G.obj w ⊗ G.obj z)).inv ≫
          (((α_ (Fa ⊗ Fb) (G.obj A) (G.obj B)).inv ≫
            (((α_ Fa Fb (G.obj A)).hom ≫
              (Fa ◁ eAFb) ≫
              (α_ Fa (G.obj A) Fb).inv) ▷ G.obj B) ≫
            (α_ (Fa ⊗ G.obj A) Fb (G.obj B)).hom ≫
            (evalF a c ▷ (Fb ⊗ G.obj B))) ▷ (G.obj w ⊗ G.obj z)) ≫
          (α_ Fc (Fb ⊗ G.obj B) (G.obj w ⊗ G.obj z)).hom ≫
          (Fc ◁ (α_ (Fb ⊗ G.obj B) (G.obj w) (G.obj z)).inv) ≫
          (Fc ◁ (((α_ Fb (G.obj B) (G.obj w)).hom ≫
            restB ≫
            (G.obj w ◁ evalF b d)) ▷ G.obj z)) ≫
          (Fc ◁ (α_ (G.obj w) Fd (G.obj z)).hom) ≫
          (α_ Fc (G.obj w) (Fd ⊗ G.obj z)).inv =
        (α_ Fa Fb ((G.obj A ⊗ G.obj w) ⊗ (G.obj B ⊗ G.obj z))).hom ≫
          (Fa ◁ (α_ Fb (G.obj A ⊗ G.obj w) (G.obj B ⊗ G.obj z)).inv) ≫
          (Fa ◁ ((α_ Fb (G.obj A) (G.obj w)).inv ▷ (G.obj B ⊗ G.obj z))) ≫
          (Fa ◁ ((α_ (Fb ⊗ G.obj A) (G.obj w) (G.obj B ⊗ G.obj z)).hom)) ≫
          (Fa ◁ ((Fb ⊗ G.obj A) ◁ (α_ (G.obj w) (G.obj B) (G.obj z)).inv)) ≫
          (Fa ◁ (α_ (Fb ⊗ G.obj A) (G.obj w ⊗ G.obj B) (G.obj z)).inv) ≫
          (Fa ◁ ((((Fb ⊗ G.obj A) ◁ eBinv) ≫ (eAFb ▷ (G.obj B ⊗ G.obj w))) ▷ G.obj z)) ≫
          (Fa ◁ (α_ (G.obj A ⊗ Fb) (G.obj B ⊗ G.obj w) (G.obj z)).hom) ≫
          (Fa ◁ (α_ (G.obj A) Fb ((G.obj B ⊗ G.obj w) ⊗ G.obj z)).hom) ≫
          (α_ Fa (G.obj A) (Fb ⊗ ((G.obj B ⊗ G.obj w) ⊗ G.obj z))).inv ≫
          ((Fa ⊗ G.obj A) ◁ (α_ Fb (G.obj B ⊗ G.obj w) (G.obj z)).inv) ≫
          (α_ (Fa ⊗ G.obj A) (Fb ⊗ (G.obj B ⊗ G.obj w)) (G.obj z)).inv ≫
          (((evalF a c ▷ (Fb ⊗ (G.obj B ⊗ G.obj w))) ≫ (Fc ◁ restB)) ▷ G.obj z) ≫
          (α_ Fc (G.obj w ⊗ (Fb ⊗ G.obj B)) (G.obj z)).hom ≫
          (Fc ◁ (α_ (G.obj w) (Fb ⊗ G.obj B) (G.obj z)).hom) ≫
          (α_ Fc (G.obj w) ((Fb ⊗ G.obj B) ⊗ G.obj z)).inv ≫
          ((Fc ⊗ G.obj w) ◁ (evalF b d ▷ G.obj z)) := by monoidal
    have hstepC_mid : ((Fa ⊗ Fb) ◁ (α_ (G.obj A) (G.obj w) (G.obj B ⊗ G.obj z)).hom) ≫
          ((Fa ⊗ Fb) ◁ (G.obj A ◁ (α_ (G.obj w) (G.obj B) (G.obj z)).inv)) ≫
          ((Fa ⊗ Fb) ◁ (G.obj A ◁ (eBinv ▷ G.obj z))) ≫
          ((Fa ⊗ Fb) ◁ (G.obj A ◁ (α_ (G.obj B) (G.obj w) (G.obj z)).hom)) ≫
          ((Fa ⊗ Fb) ◁ (α_ (G.obj A) (G.obj B) (G.obj w ⊗ G.obj z)).inv) ≫
          (α_ (Fa ⊗ Fb) (G.obj A ⊗ G.obj B) (G.obj w ⊗ G.obj z)).inv ≫
          (((α_ (Fa ⊗ Fb) (G.obj A) (G.obj B)).inv ≫
            (((α_ Fa Fb (G.obj A)).hom ≫
              (Fa ◁ eAFb) ≫
              (α_ Fa (G.obj A) Fb).inv) ▷ G.obj B) ≫
            (α_ (Fa ⊗ G.obj A) Fb (G.obj B)).hom ≫
            (evalF a c ▷ (Fb ⊗ G.obj B))) ▷ (G.obj w ⊗ G.obj z)) ≫
          (α_ Fc (Fb ⊗ G.obj B) (G.obj w ⊗ G.obj z)).hom ≫
          (Fc ◁ (α_ (Fb ⊗ G.obj B) (G.obj w) (G.obj z)).inv) ≫
          (Fc ◁ (((α_ Fb (G.obj B) (G.obj w)).hom ≫
            restB ≫
            (G.obj w ◁ evalF b d)) ▷ G.obj z)) ≫
          (Fc ◁ (α_ (G.obj w) Fd (G.obj z)).hom) ≫
          (α_ Fc (G.obj w) (Fd ⊗ G.obj z)).inv =
        (α_ Fa Fb ((G.obj A ⊗ G.obj w) ⊗ (G.obj B ⊗ G.obj z))).hom ≫
          (Fa ◁ (α_ Fb (G.obj A ⊗ G.obj w) (G.obj B ⊗ G.obj z)).inv) ≫
          (Fa ◁ ((α_ Fb (G.obj A) (G.obj w)).inv ▷ (G.obj B ⊗ G.obj z))) ≫
          (Fa ◁ ((eAFb ▷ G.obj w) ▷ (G.obj B ⊗ G.obj z))) ≫
          (Fa ◁ ((α_ (G.obj A) Fb (G.obj w)).hom ▷ (G.obj B ⊗ G.obj z))) ≫
          (Fa ◁ (α_ (G.obj A) (Fb ⊗ G.obj w) (G.obj B ⊗ G.obj z)).hom) ≫
          (Fa ◁ (G.obj A ◁ (α_ Fb (G.obj w) (G.obj B ⊗ G.obj z)).hom)) ≫
          (Fa ◁ (G.obj A ◁ (Fb ◁ (α_ (G.obj w) (G.obj B) (G.obj z)).inv))) ≫
          (Fa ◁ (G.obj A ◁ (Fb ◁ ((eBinv ≫ eB) ▷ G.obj z)))) ≫
          (Fa ◁ (G.obj A ◁ (Fb ◁ (α_ (G.obj w) (G.obj B) (G.obj z)).hom))) ≫
          (Fa ◁ (G.obj A ◁ (α_ Fb (G.obj w) (G.obj B ⊗ G.obj z)).inv)) ≫
          (Fa ◁ (G.obj A ◁ (ewFb ▷ (G.obj B ⊗ G.obj z)))) ≫
          (Fa ◁ (α_ (G.obj A) (G.obj w ⊗ Fb) (G.obj B ⊗ G.obj z)).inv) ≫
          (α_ Fa (G.obj A ⊗ (G.obj w ⊗ Fb)) (G.obj B ⊗ G.obj z)).inv ≫
          (((α_ Fa (G.obj A) (G.obj w ⊗ Fb)).inv ≫ (evalF a c ▷ (G.obj w ⊗ Fb))) ▷
            (G.obj B ⊗ G.obj z)) ≫
          (α_ Fc (G.obj w ⊗ Fb) (G.obj B ⊗ G.obj z)).hom ≫
          (Fc ◁ (α_ (G.obj w) Fb (G.obj B ⊗ G.obj z)).hom) ≫
          (α_ Fc (G.obj w) (Fb ⊗ (G.obj B ⊗ G.obj z))).inv ≫
          ((Fc ⊗ G.obj w) ◁ ((α_ Fb (G.obj B) (G.obj z)).inv ≫ (evalF b d ▷ G.obj z))) := by
      rw [hstepC', hsw1, hsw2]
      dsimp only [restB]
      monoidal
    dsimp only [restB, eBinv, eB, eAFb, ewFb] at hstepC_mid
    simp only [Category.assoc] at hstepC_mid
    rw [hstepC_mid, hcanB, tensorHom_def ((α_ Fa (G.obj A) (G.obj w)).inv ≫ (evalF a c ▷ G.obj w))]
    monoidal
  rw [hstepC_clean]

/-- RHS mate computation for `liftVTensorIso_natural`. -/
private lemma liftVTensorIso_nat_RHS (hbiD : IsBiclosedVMonoidal V D)
    {L₁ : EnrichedFunctor V V D}
    (vadj1 : VAdjunction L₁ (vRepFunctor V D (VMonoidalCategory.vUnit V)))
    (F : VMonoidalFunctor V C D) (x₁ y₁ x₂ y₂ : Completion V C) :
    let adj1 := underlyingAdjOfVRepVAdj vadj1
    let vadjD := vTensorLeftVAdj hbiD vadj1
    let G := (vhatForgetEquiv V).inverse ⋙ L₁.forget
    let Fbar := liftToCompletion (vTensorLeftVFun L₁) vadjD F.toVFunctor
    let μ := fun s t => (centerLiftDeltaIso hbiD vadj1 s t).inv
    let δ := fun s t => centerLiftDeltaHom adj1 s t
    let a := x₁.obj; let u := x₁.act
    let b := y₁.obj; let v := y₁.act
    let c := x₂.obj; let w := x₂.act
    let d := y₂.obj; let z := y₂.act
    let A := a ⟶[V] c; let B := b ⟶[V] d
    let H₁ := x₁ ⟶[V] x₂; let H₂ := y₁ ⟶[V] y₂
    let ab := VMonoidalCategory.vTensorObj V a b
    let x₁y₁ := VMonoidalCategory.vTensorObj V x₁ y₁
    let Fa := ForgetEnrichment.of V (F.toVFunctor.obj a)
    let Fb := ForgetEnrichment.of V (F.toVFunctor.obj b)
    let Fab := ForgetEnrichment.of V (F.toVFunctor.obj ab)
    let evalF := fun p q : C =>
      ((biclosedAdjL hbiD adj1 (F.toVFunctor.obj p)).homEquiv (p ⟶[V] q)
        (ForgetEnrichment.of V (F.toVFunctor.obj q))).symm (F.toVFunctor.map p q)
    let ν₁ : Fab ⊗ G.obj (u ⊗ v) ⟶ (Fa ⊗ G.obj u) ⊗ (Fb ⊗ G.obj v) :=
      (liftVTensorIso hbiD vadj1 F x₁ y₁).hom
    let targetObj := VMonoidalCategory.vTensorObj V (Fbar.obj x₂) (Fbar.obj y₂)
    let ev₁ : u ⊗ H₁ ⟶ A ⊗ w := (ihom.ev u).app (A ⊗ w)
    let ev₂ : v ⊗ H₂ ⟶ B ⊗ z := (ihom.ev v).app (B ⊗ z)
    let φ₁ : G.obj u ⊗ G.obj H₁ ⟶ G.obj A ⊗ G.obj w := μ u H₁ ≫ G.map ev₁ ≫ δ A w
    let φ₂ : G.obj v ⊗ G.obj H₂ ⟶ G.obj B ⊗ G.obj z := μ v H₂ ≫ G.map ev₂ ≫ δ B z
    ((biclosedAdjL hbiD adj1 (Fbar.obj x₁y₁)).homEquiv (H₁ ⊗ H₂)
        (ForgetEnrichment.of V targetObj)).symm
        ((Fbar.map x₁ x₂ ⊗ₘ Fbar.map y₁ y₂) ≫
          VMonoidalCategory.vTensorHom (Fbar.obj x₁) (Fbar.obj x₂) (Fbar.obj y₁) (Fbar.obj y₂) ≫
          ePreComp (V := V) (ForgetEnrichment.homTo V ν₁) targetObj) =
      (α_ Fab (G.obj (u ⊗ v)) (G.obj (H₁ ⊗ H₂))).hom ≫
        ((F.vTensorIso a b).hom ⊗ₘ δ u v ▷ G.obj (H₁ ⊗ H₂)) ≫
        ((Fa ⊗ Fb) ◁ ((G.obj u ⊗ G.obj v) ◁ δ H₁ H₂)) ≫
        ((Fa ⊗ Fb) ◁ (α_ (G.obj u) (G.obj v) (G.obj H₁ ⊗ G.obj H₂)).hom) ≫
        ((Fa ⊗ Fb) ◁ (G.obj u ◁ (α_ (G.obj v) (G.obj H₁) (G.obj H₂)).inv)) ≫
        ((Fa ⊗ Fb) ◁ (G.obj u ◁ ((centerHalfBraiding hbiD adj1 H₁ (G.obj v)).hom ▷ G.obj H₂))) ≫
        ((Fa ⊗ Fb) ◁ (G.obj u ◁ (α_ (G.obj H₁) (G.obj v) (G.obj H₂)).hom)) ≫
        ((Fa ⊗ Fb) ◁ (α_ (G.obj u) (G.obj H₁) (G.obj v ⊗ G.obj H₂)).inv) ≫
        ((Fa ⊗ Fb) ◁ (φ₁ ⊗ₘ φ₂)) ≫
        (α_ Fa Fb ((G.obj A ⊗ G.obj w) ⊗ (G.obj B ⊗ G.obj z))).hom ≫
        (Fa ◁ (α_ Fb (G.obj A ⊗ G.obj w) (G.obj B ⊗ G.obj z)).inv) ≫
        (Fa ◁ ((α_ Fb (G.obj A) (G.obj w)).inv ▷ (G.obj B ⊗ G.obj z))) ≫
        (Fa ◁ (((centerHalfBraiding hbiD adj1 A Fb).hom ▷ G.obj w) ▷ (G.obj B ⊗ G.obj z))) ≫
        (Fa ◁ ((α_ (G.obj A) Fb (G.obj w)).hom ▷ (G.obj B ⊗ G.obj z))) ≫
        (Fa ◁ ((G.obj A ◁ (centerHalfBraiding hbiD adj1 w Fb).hom) ▷ (G.obj B ⊗ G.obj z))) ≫
        (Fa ◁ ((α_ (G.obj A) (G.obj w) Fb).inv ▷ (G.obj B ⊗ G.obj z))) ≫
        (Fa ◁ (α_ (G.obj A ⊗ G.obj w) Fb (G.obj B ⊗ G.obj z)).hom) ≫
        (α_ Fa (G.obj A ⊗ G.obj w) (Fb ⊗ (G.obj B ⊗ G.obj z))).inv ≫
        (((α_ Fa (G.obj A) (G.obj w)).inv ≫ (evalF a c ▷ G.obj w)) ⊗ₘ
          ((α_ Fb (G.obj B) (G.obj z)).inv ≫ (evalF b d ▷ G.obj z))) := by
  intro adj1 vadjD G Fbar μ δ a u b v c w d z A B H₁ H₂ ab x₁y₁
    Fa Fb Fab evalF ν₁ targetObj ev₁ ev₂ φ₁ φ₂
  let Fc := ForgetEnrichment.of V (F.toVFunctor.obj c)
  let Fd := ForgetEnrichment.of V (F.toVFunctor.obj d)
  let fx₁ := Fbar.obj x₁; let fx₂ := Fbar.obj x₂
  let fy₁ := Fbar.obj y₁; let fy₂ := Fbar.obj y₂
  let Fx₁ : ForgetEnrichment V D := Fa ⊗ G.obj u
  let Fy₁ : ForgetEnrichment V D := Fb ⊗ G.obj v
  let Fx₂ : ForgetEnrichment V D := Fc ⊗ G.obj w
  let Fy₂ : ForgetEnrichment V D := Fd ⊗ G.obj z
  have h1 := biclosed_symm_ePreComp hbiD adj1
    ((Fbar.map x₁ x₂ ⊗ₘ Fbar.map y₁ y₂) ≫
      VMonoidalCategory.vTensorHom fx₁ fx₂ fy₁ fy₂) ν₁
  have h2 :=
    (biclosedAdjL hbiD adj1 (VMonoidalCategory.vTensorObj V fx₁ fy₁)).homEquiv_naturality_left_symm
    (Fbar.map x₁ x₂ ⊗ₘ Fbar.map y₁ y₂) (VMonoidalCategory.vTensorHom fx₁ fx₂ fy₁ fy₂)
  have h3 := biclosed_vTensorHom_mate_symm hbiD adj1 fx₁ fx₂ fy₁ fy₂
  have hass : (Fbar.map x₁ x₂ ⊗ₘ Fbar.map y₁ y₂) ≫
        VMonoidalCategory.vTensorHom fx₁ fx₂ fy₁ fy₂ ≫
        ePreComp (V := V) (homToOf ν₁) targetObj =
      ((Fbar.map x₁ x₂ ⊗ₘ Fbar.map y₁ y₂) ≫
        VMonoidalCategory.vTensorHom fx₁ fx₂ fy₁ fy₂) ≫
        ePreComp (V := V) (homToOf ν₁) targetObj := (Category.assoc _ _ _).symm
  refine (congrArg _ hass).trans <| h1.trans <|
    (congrArg (ν₁ ▷ G.obj (H₁ ⊗ H₂) ≫ ·) (h2.trans (congrArg _ h3))).trans ?_
  -- Push `G.map (Fbar.map x₁ x₂ ⊗ₘ Fbar.map y₁ y₂)` past `δ` and `e_{_, Fy₁}` into the counits!
  have hδnat : G.map (Fbar.map x₁ x₂ ⊗ₘ Fbar.map y₁ y₂) ≫ δ (fx₁ ⟶[V] fx₂) (fy₁ ⟶[V] fy₂) =
      δ H₁ H₂ ≫ (G.map (Fbar.map x₁ x₂) ⊗ₘ G.map (Fbar.map y₁ y₂)) := by
    have hdn := congrArg (fun k => k.toCenterHom.f)
      (Functor.OplaxMonoidal.δ_natural (centerLiftFunctor hbiD adj1)
        (Fbar.map x₁ x₂) (Fbar.map y₁ y₂))
    exact hdn.symm
  have hcomm : (Fy₁ ◁ G.map (Fbar.map x₁ x₂)) ≫
        (centerHalfBraiding hbiD adj1 (fx₁ ⟶[V] fx₂) Fy₁).hom =
      (centerHalfBraiding hbiD adj1 H₁ Fy₁).hom ≫ (G.map (Fbar.map x₁ x₂) ▷ Fy₁) :=
    DrinfeldCenter.hom_comm_rBraid ((centerLiftFunctor hbiD adj1).map (Fbar.map x₁ x₂)) Fy₁
  let ε₁ : Fx₁ ⊗ G.obj (fx₁ ⟶[V] fx₂) ⟶ Fx₂ :=
    (biclosedAdjL hbiD adj1 fx₁).counit.app (ForgetEnrichment.of V fx₂)
  let ε₂ : Fy₁ ⊗ G.obj (fy₁ ⟶[V] fy₂) ⟶ Fy₂ :=
    (biclosedAdjL hbiD adj1 fy₁).counit.app (ForgetEnrichment.of V fy₂)
  have hev₁ : (Fx₁ ◁ G.map (Fbar.map x₁ x₂)) ≫ ε₁ =
      (α_ Fa (G.obj u) (G.obj H₁)).hom ≫ (Fa ◁ φ₁) ≫
        (α_ Fa (G.obj A) (G.obj w)).inv ≫ (evalF a c ▷ G.obj w) := by
    have hc := ((biclosedAdjL hbiD adj1 fx₁).homEquiv_counit (X := H₁)
      (Y := ForgetEnrichment.of V fx₂) (g := Fbar.map x₁ x₂)).symm
    exact hc.trans (liftToCompletion_eval_eq hbiD vadj1 F.toVFunctor x₁ x₂)
  have hev₂ : (Fy₁ ◁ G.map (Fbar.map y₁ y₂)) ≫ ε₂ =
      (α_ Fb (G.obj v) (G.obj H₂)).hom ≫ (Fb ◁ φ₂) ≫
        (α_ Fb (G.obj B) (G.obj z)).inv ≫ (evalF b d ▷ G.obj z) := by
    have hc := ((biclosedAdjL hbiD adj1 fy₁).homEquiv_counit (X := H₂)
      (Y := ForgetEnrichment.of V fy₂) (g := Fbar.map y₁ y₂)).symm
    exact hc.trans (liftToCompletion_eval_eq hbiD vadj1 F.toVFunctor y₁ y₂)
  have hinner : ((Fx₁ ⊗ Fy₁) ◁ G.map (Fbar.map x₁ x₂ ⊗ₘ Fbar.map y₁ y₂)) ≫
        ((Fx₁ ⊗ Fy₁) ◁ δ (fx₁ ⟶[V] fx₂) (fy₁ ⟶[V] fy₂)) ≫
        (α_ (Fx₁ ⊗ Fy₁) (G.obj (fx₁ ⟶[V] fx₂)) (G.obj (fy₁ ⟶[V] fy₂))).inv ≫
        (((α_ Fx₁ Fy₁ (G.obj (fx₁ ⟶[V] fx₂))).hom ≫
          (Fx₁ ◁ (centerHalfBraiding hbiD adj1 (fx₁ ⟶[V] fx₂) Fy₁).hom) ≫
          (α_ Fx₁ (G.obj (fx₁ ⟶[V] fx₂)) Fy₁).inv) ▷ G.obj (fy₁ ⟶[V] fy₂)) ≫
        (α_ (Fx₁ ⊗ G.obj (fx₁ ⟶[V] fx₂)) Fy₁ (G.obj (fy₁ ⟶[V] fy₂))).hom ≫ (ε₁ ⊗ₘ ε₂) =
      ((Fx₁ ⊗ Fy₁) ◁ δ H₁ H₂) ≫
        (α_ (Fx₁ ⊗ Fy₁) (G.obj H₁) (G.obj H₂)).inv ≫
        (((α_ Fx₁ Fy₁ (G.obj H₁)).hom ≫
          (Fx₁ ◁ (centerHalfBraiding hbiD adj1 H₁ Fy₁).hom) ≫
          (α_ Fx₁ (G.obj H₁) Fy₁).inv) ▷ G.obj H₂) ≫
        (α_ (Fx₁ ⊗ G.obj H₁) Fy₁ (G.obj H₂)).hom ≫
        (((α_ Fa (G.obj u) (G.obj H₁)).hom ≫ (Fa ◁ φ₁) ≫
            (α_ Fa (G.obj A) (G.obj w)).inv ≫ (evalF a c ▷ G.obj w)) ⊗ₘ
          ((α_ Fb (G.obj v) (G.obj H₂)).hom ≫ (Fb ◁ φ₂) ≫
            (α_ Fb (G.obj B) (G.obj z)).inv ≫ (evalF b d ▷ G.obj z))) := by
    rw [← whiskerLeft_comp_assoc, hδnat, whiskerLeft_comp_assoc]
    congr 1
    rw [tensorHom_def (G.map (Fbar.map x₁ x₂)), whiskerLeft_comp_assoc,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc,
      ← id_tensorHom (Fx₁ ⊗ G.obj (fx₁ ⟶[V] fx₂)) (Fy₁ ◁ G.map (Fbar.map y₁ y₂)),
      tensorHom_comp_tensorHom, Category.id_comp, hev₂]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, hcomm,
      whiskerLeft_comp_assoc, associator_inv_naturality_middle,
      comp_whiskerRight_assoc, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
      associator_naturality_left_assoc,
      ← tensorHom_id (Fx₁ ◁ G.map (Fbar.map x₁ x₂)) (Fy₁ ⊗ G.obj H₂),
      tensorHom_comp_tensorHom, Category.id_comp, hev₁,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc]
  refine (congrArg (ν₁ ▷ G.obj (H₁ ⊗ H₂) ≫ ·) hinner).trans ?_
  -- Push `δ H₁ H₂` past `ν₁`, rewrite `ν₁` explicitly, split `centerHalfBraiding H₁ (Fb ⊗ G v)`,
  -- and push `φ₁` past `centerHalfBraiding _ Fb` via `centerHalfBraiding_push_mu_ev_delta`!
  have hswap_ν₁ : (ν₁ ▷ G.obj (H₁ ⊗ H₂)) ≫ ((Fx₁ ⊗ Fy₁) ◁ δ H₁ H₂) =
      ((Fab ⊗ G.obj (u ⊗ v)) ◁ δ H₁ H₂) ≫ (ν₁ ▷ (G.obj H₁ ⊗ G.obj H₂)) :=
    (whisker_exchange ν₁ (δ H₁ H₂)).symm
  have hν₁ : ν₁ = ((F.vTensorIso a b).hom ⊗ₘ δ u v) ≫
      (α_ Fa Fb (G.obj u ⊗ G.obj v)).hom ≫
      (Fa ◁ (α_ Fb (G.obj u) (G.obj v)).inv) ≫
      (Fa ◁ ((centerHalfBraiding hbiD adj1 u Fb).hom ▷ G.obj v)) ≫
      (Fa ◁ (α_ (G.obj u) Fb (G.obj v)).hom) ≫
      (α_ Fa (G.obj u) (Fb ⊗ G.obj v)).inv := by rfl
  rw [← Category.assoc (ν₁ ▷ _), hswap_ν₁, Category.assoc, hν₁]
  dsimp only [Fx₁, Fy₁]
  rw [centerHalfBraiding_monoidal hbiD adj1 H₁ Fb (G.obj v)]
  have hpush := centerHalfBraiding_push_mu_ev_delta hbiD vadj1 u H₁ A w ev₁ Fb
  have hR1 : ((Fab ⊗ G.obj (u ⊗ v)) ◁ δ H₁ H₂) ≫
        ((((F.vTensorIso a b).hom ⊗ₘ δ u v) ≫
          (α_ Fa Fb (G.obj u ⊗ G.obj v)).hom ≫
          (Fa ◁ (α_ Fb (G.obj u) (G.obj v)).inv) ≫
          (Fa ◁ ((centerHalfBraiding hbiD adj1 u Fb).hom ▷ G.obj v)) ≫
          (Fa ◁ (α_ (G.obj u) Fb (G.obj v)).hom) ≫
          (α_ Fa (G.obj u) (Fb ⊗ G.obj v)).inv) ▷ (G.obj H₁ ⊗ G.obj H₂)) ≫
      (α_ ((Fa ⊗ G.obj u) ⊗ (Fb ⊗ G.obj v)) (G.obj H₁) (G.obj H₂)).inv ≫
      (((α_ (Fa ⊗ G.obj u) (Fb ⊗ G.obj v) (G.obj H₁)).hom ≫
        ((Fa ⊗ G.obj u) ◁ ((α_ Fb (G.obj v) (G.obj H₁)).hom ≫
          (Fb ◁ (centerHalfBraiding hbiD adj1 H₁ (G.obj v)).hom) ≫
          (α_ Fb (G.obj H₁) (G.obj v)).inv ≫
          ((centerHalfBraiding hbiD adj1 H₁ Fb).hom ▷ G.obj v) ≫
          (α_ (G.obj H₁) Fb (G.obj v)).hom)) ≫
        (α_ (Fa ⊗ G.obj u) (G.obj H₁) (Fb ⊗ G.obj v)).inv) ▷ G.obj H₂) ≫
      (α_ ((Fa ⊗ G.obj u) ⊗ G.obj H₁) (Fb ⊗ G.obj v) (G.obj H₂)).hom ≫
      (((α_ Fa (G.obj u) (G.obj H₁)).hom ≫ (Fa ◁ φ₁) ≫
          (α_ Fa (G.obj A) (G.obj w)).inv ≫ (evalF a c ▷ G.obj w)) ⊗ₘ
        ((α_ Fb (G.obj v) (G.obj H₂)).hom ≫ (Fb ◁ φ₂) ≫
          (α_ Fb (G.obj B) (G.obj z)).inv ≫ (evalF b d ▷ G.obj z))) =
    (α_ Fab (G.obj (u ⊗ v)) (G.obj (H₁ ⊗ H₂))).hom ≫
      ((F.vTensorIso a b).hom ⊗ₘ δ u v ▷ G.obj (H₁ ⊗ H₂)) ≫
      ((Fa ⊗ Fb) ◁ ((G.obj u ⊗ G.obj v) ◁ δ H₁ H₂)) ≫
      ((Fa ⊗ Fb) ◁ (α_ (G.obj u) (G.obj v) (G.obj H₁ ⊗ G.obj H₂)).hom) ≫
      ((Fa ⊗ Fb) ◁ (G.obj u ◁ (α_ (G.obj v) (G.obj H₁) (G.obj H₂)).inv)) ≫
      ((Fa ⊗ Fb) ◁ (G.obj u ◁ ((centerHalfBraiding hbiD adj1 H₁ (G.obj v)).hom ▷ G.obj H₂))) ≫
      ((Fa ⊗ Fb) ◁ (G.obj u ◁ (α_ (G.obj H₁) (G.obj v) (G.obj H₂)).hom)) ≫
      ((Fa ⊗ Fb) ◁ (α_ (G.obj u) (G.obj H₁) (G.obj v ⊗ G.obj H₂)).inv) ≫
      (α_ Fa Fb ((G.obj u ⊗ G.obj H₁) ⊗ (G.obj v ⊗ G.obj H₂))).hom ≫
      (Fa ◁ (α_ Fb (G.obj u ⊗ G.obj H₁) (G.obj v ⊗ G.obj H₂)).inv) ≫
      (Fa ◁ (((α_ Fb (G.obj u) (G.obj H₁)).inv ≫
        ((centerHalfBraiding hbiD adj1 u Fb).hom ▷ G.obj H₁) ≫
        (α_ (G.obj u) Fb (G.obj H₁)).hom ≫
        (G.obj u ◁ (centerHalfBraiding hbiD adj1 H₁ Fb).hom) ≫
        (α_ (G.obj u) (G.obj H₁) Fb).inv ≫
        (φ₁ ▷ Fb)) ▷ (G.obj v ⊗ G.obj H₂))) ≫
      (Fa ◁ (α_ (G.obj A ⊗ G.obj w) Fb (G.obj v ⊗ G.obj H₂)).hom) ≫
      (α_ Fa (G.obj A ⊗ G.obj w) (Fb ⊗ (G.obj v ⊗ G.obj H₂))).inv ≫
      (((α_ Fa (G.obj A) (G.obj w)).inv ≫ (evalF a c ▷ G.obj w)) ⊗ₘ
        ((Fb ◁ φ₂) ≫ (α_ Fb (G.obj B) (G.obj z)).inv ≫ (evalF b d ▷ G.obj z))) := by
    -- Swap `e_{u, Fb}` past `e_{H₁, G v}` once!
    have hswap_u : ((centerHalfBraiding hbiD adj1 u Fb).hom ▷ (G.obj v ⊗ G.obj H₁)) ≫
          ((G.obj u ⊗ Fb) ◁ (centerHalfBraiding hbiD adj1 H₁ (G.obj v)).hom) =
        ((Fb ⊗ G.obj u) ◁ (centerHalfBraiding hbiD adj1 H₁ (G.obj v)).hom) ≫
          ((centerHalfBraiding hbiD adj1 u Fb).hom ▷ (G.obj H₁ ⊗ G.obj v)) :=
      (whisker_exchange (centerHalfBraiding hbiD adj1 u Fb).hom
        (centerHalfBraiding hbiD adj1 H₁ (G.obj v)).hom).symm
    have hswap_δ : (G.obj (u ⊗ v) ◁ δ H₁ H₂) ≫ (δ u v ▷ (G.obj H₁ ⊗ G.obj H₂)) =
        (δ u v ▷ G.obj (H₁ ⊗ H₂)) ≫ ((G.obj u ⊗ G.obj v) ◁ δ H₁ H₂) :=
      whisker_exchange (δ u v) (δ H₁ H₂)
    have hpre : ((Fab ⊗ G.obj (u ⊗ v)) ◁ δ H₁ H₂) ≫
          ((((F.vTensorIso a b).hom ⊗ₘ δ u v) ≫
            (α_ Fa Fb (G.obj u ⊗ G.obj v)).hom ≫
            (Fa ◁ (α_ Fb (G.obj u) (G.obj v)).inv) ≫
            (Fa ◁ ((centerHalfBraiding hbiD adj1 u Fb).hom ▷ G.obj v)) ≫
            (Fa ◁ (α_ (G.obj u) Fb (G.obj v)).hom) ≫
            (α_ Fa (G.obj u) (Fb ⊗ G.obj v)).inv) ▷ (G.obj H₁ ⊗ G.obj H₂)) ≫
        (α_ ((Fa ⊗ G.obj u) ⊗ (Fb ⊗ G.obj v)) (G.obj H₁) (G.obj H₂)).inv ≫
        (((α_ (Fa ⊗ G.obj u) (Fb ⊗ G.obj v) (G.obj H₁)).hom ≫
          ((Fa ⊗ G.obj u) ◁ ((α_ Fb (G.obj v) (G.obj H₁)).hom ≫
            (Fb ◁ (centerHalfBraiding hbiD adj1 H₁ (G.obj v)).hom) ≫
            (α_ Fb (G.obj H₁) (G.obj v)).inv ≫
            ((centerHalfBraiding hbiD adj1 H₁ Fb).hom ▷ G.obj v) ≫
            (α_ (G.obj H₁) Fb (G.obj v)).hom)) ≫
          (α_ (Fa ⊗ G.obj u) (G.obj H₁) (Fb ⊗ G.obj v)).inv) ▷ G.obj H₂) ≫
        (α_ ((Fa ⊗ G.obj u) ⊗ G.obj H₁) (Fb ⊗ G.obj v) (G.obj H₂)).hom ≫
        (((α_ Fa (G.obj u) (G.obj H₁)).hom ≫ (Fa ◁ φ₁) ≫
            (α_ Fa (G.obj A) (G.obj w)).inv ≫ (evalF a c ▷ G.obj w)) ⊗ₘ
          ((α_ Fb (G.obj v) (G.obj H₂)).hom ≫ (Fb ◁ φ₂) ≫
            (α_ Fb (G.obj B) (G.obj z)).inv ≫ (evalF b d ▷ G.obj z))) =
      (α_ Fab (G.obj (u ⊗ v)) (G.obj (H₁ ⊗ H₂))).hom ≫
        (Fab ◁ ((G.obj (u ⊗ v) ◁ δ H₁ H₂) ≫ (δ u v ▷ (G.obj H₁ ⊗ G.obj H₂)))) ≫
        ((F.vTensorIso a b).hom ▷ ((G.obj u ⊗ G.obj v) ⊗ (G.obj H₁ ⊗ G.obj H₂))) ≫
        (α_ Fa Fb ((G.obj u ⊗ G.obj v) ⊗ (G.obj H₁ ⊗ G.obj H₂))).hom ≫
        (Fa ◁ (α_ Fb (G.obj u ⊗ G.obj v) (G.obj H₁ ⊗ G.obj H₂)).inv) ≫
        (Fa ◁ ((α_ (Fb ⊗ (G.obj u ⊗ G.obj v)) (G.obj H₁) (G.obj H₂)).inv)) ≫
        (Fa ◁ ((((α_ Fb (G.obj u) (G.obj v)).inv ▷ G.obj H₁) ≫
          (α_ (Fb ⊗ G.obj u) (G.obj v) (G.obj H₁)).hom ≫
          (((centerHalfBraiding hbiD adj1 u Fb).hom ▷ (G.obj v ⊗ G.obj H₁)) ≫
            ((G.obj u ⊗ Fb) ◁ (centerHalfBraiding hbiD adj1 H₁ (G.obj v)).hom)) ≫
          (α_ (G.obj u ⊗ Fb) (G.obj H₁) (G.obj v)).inv ≫
          ((α_ (G.obj u) Fb (G.obj H₁)).hom ▷ G.obj v) ≫
          ((G.obj u ◁ (centerHalfBraiding hbiD adj1 H₁ Fb).hom) ▷ G.obj v) ≫
          ((α_ (G.obj u) (G.obj H₁) Fb).inv ▷ G.obj v) ≫
          ((φ₁ ▷ Fb) ▷ G.obj v)) ▷ G.obj H₂)) ≫
        (Fa ◁ (α_ ((G.obj A ⊗ G.obj w) ⊗ Fb) (G.obj v) (G.obj H₂)).hom) ≫
        (Fa ◁ (α_ (G.obj A ⊗ G.obj w) Fb (G.obj v ⊗ G.obj H₂)).hom) ≫
        (α_ Fa (G.obj A ⊗ G.obj w) (Fb ⊗ (G.obj v ⊗ G.obj H₂))).inv ≫
        (((α_ Fa (G.obj A) (G.obj w)).inv ≫ (evalF a c ▷ G.obj w)) ⊗ₘ
          ((Fb ◁ φ₂) ≫ (α_ Fb (G.obj B) (G.obj z)).inv ≫ (evalF b d ▷ G.obj z))) := by
      rw [tensorHom_def' (F.vTensorIso a b).hom,
        tensorHom_def ((α_ Fa (G.obj u) (G.obj H₁)).hom ≫ _),
        tensorHom_def ((α_ Fa (G.obj A) (G.obj w)).inv ≫ _)]
      monoidal
    have hswap_F : (Fab ◁ ((G.obj u ⊗ G.obj v) ◁ δ H₁ H₂)) ≫
          ((F.vTensorIso a b).hom ▷ ((G.obj u ⊗ G.obj v) ⊗ (G.obj H₁ ⊗ G.obj H₂))) =
        ((F.vTensorIso a b).hom ▷ ((G.obj u ⊗ G.obj v) ⊗ G.obj (H₁ ⊗ H₂))) ≫
          ((Fa ⊗ Fb) ◁ ((G.obj u ⊗ G.obj v) ◁ δ H₁ H₂)) :=
      whisker_exchange (F.vTensorIso a b).hom ((G.obj u ⊗ G.obj v) ◁ δ H₁ H₂)
    rw [hpre, hswap_δ, hswap_u, tensorHom_def' (F.vTensorIso a b).hom,
      whiskerLeft_comp_assoc, reassoc_of% hswap_F]
    monoidal
  rw [hR1, ← hpush]
  -- Swap `φ₂` left past the half-braiding composite `βAw : Fb ⊗ (G A ⊗ G w) ⟶ (G A ⊗ G w) ⊗ Fb`!
  let βAw : Fb ⊗ (G.obj A ⊗ G.obj w) ⟶ (G.obj A ⊗ G.obj w) ⊗ Fb :=
    (α_ Fb (G.obj A) (G.obj w)).inv ≫
      ((centerHalfBraiding hbiD adj1 A Fb).hom ▷ G.obj w) ≫
      (α_ (G.obj A) Fb (G.obj w)).hom ≫
      (G.obj A ◁ (centerHalfBraiding hbiD adj1 w Fb).hom) ≫
      (α_ (G.obj A) (G.obj w) Fb).inv
  have hswap_φ₂ : (βAw ▷ (G.obj v ⊗ G.obj H₂)) ≫ (((G.obj A ⊗ G.obj w) ⊗ Fb) ◁ φ₂) =
      ((Fb ⊗ (G.obj A ⊗ G.obj w)) ◁ φ₂) ≫ (βAw ▷ (G.obj B ⊗ G.obj z)) :=
    (whisker_exchange βAw φ₂).symm
  have hpost : (α_ Fab (G.obj (u ⊗ v)) (G.obj (H₁ ⊗ H₂))).hom ≫
        ((F.vTensorIso a b).hom ⊗ₘ δ u v ▷ G.obj (H₁ ⊗ H₂)) ≫
        ((Fa ⊗ Fb) ◁ ((G.obj u ⊗ G.obj v) ◁ δ H₁ H₂)) ≫
        ((Fa ⊗ Fb) ◁ (α_ (G.obj u) (G.obj v) (G.obj H₁ ⊗ G.obj H₂)).hom) ≫
        ((Fa ⊗ Fb) ◁ (G.obj u ◁ (α_ (G.obj v) (G.obj H₁) (G.obj H₂)).inv)) ≫
        ((Fa ⊗ Fb) ◁ (G.obj u ◁ ((centerHalfBraiding hbiD adj1 H₁ (G.obj v)).hom ▷ G.obj H₂))) ≫
        ((Fa ⊗ Fb) ◁ (G.obj u ◁ (α_ (G.obj H₁) (G.obj v) (G.obj H₂)).hom)) ≫
        ((Fa ⊗ Fb) ◁ (α_ (G.obj u) (G.obj H₁) (G.obj v ⊗ G.obj H₂)).inv) ≫
        (α_ Fa Fb ((G.obj u ⊗ G.obj H₁) ⊗ (G.obj v ⊗ G.obj H₂))).hom ≫
        (Fa ◁ (α_ Fb (G.obj u ⊗ G.obj H₁) (G.obj v ⊗ G.obj H₂)).inv) ≫
        (Fa ◁ (((Fb ◁ φ₁) ≫ βAw) ▷ (G.obj v ⊗ G.obj H₂))) ≫
        (Fa ◁ (α_ (G.obj A ⊗ G.obj w) Fb (G.obj v ⊗ G.obj H₂)).hom) ≫
        (α_ Fa (G.obj A ⊗ G.obj w) (Fb ⊗ (G.obj v ⊗ G.obj H₂))).inv ≫
        (((α_ Fa (G.obj A) (G.obj w)).inv ≫ (evalF a c ▷ G.obj w)) ⊗ₘ
          ((Fb ◁ φ₂) ≫ (α_ Fb (G.obj B) (G.obj z)).inv ≫ (evalF b d ▷ G.obj z))) =
      (α_ Fab (G.obj (u ⊗ v)) (G.obj (H₁ ⊗ H₂))).hom ≫
        ((F.vTensorIso a b).hom ⊗ₘ δ u v ▷ G.obj (H₁ ⊗ H₂)) ≫
        ((Fa ⊗ Fb) ◁ ((G.obj u ⊗ G.obj v) ◁ δ H₁ H₂)) ≫
        ((Fa ⊗ Fb) ◁ (α_ (G.obj u) (G.obj v) (G.obj H₁ ⊗ G.obj H₂)).hom) ≫
        ((Fa ⊗ Fb) ◁ (G.obj u ◁ (α_ (G.obj v) (G.obj H₁) (G.obj H₂)).inv)) ≫
        ((Fa ⊗ Fb) ◁ (G.obj u ◁ ((centerHalfBraiding hbiD adj1 H₁ (G.obj v)).hom ▷ G.obj H₂))) ≫
        ((Fa ⊗ Fb) ◁ (G.obj u ◁ (α_ (G.obj H₁) (G.obj v) (G.obj H₂)).hom)) ≫
        ((Fa ⊗ Fb) ◁ (α_ (G.obj u) (G.obj H₁) (G.obj v ⊗ G.obj H₂)).inv) ≫
        ((Fa ⊗ Fb) ◁ (φ₁ ▷ (G.obj v ⊗ G.obj H₂))) ≫
        (α_ Fa Fb ((G.obj A ⊗ G.obj w) ⊗ (G.obj v ⊗ G.obj H₂))).hom ≫
        (Fa ◁ (α_ Fb (G.obj A ⊗ G.obj w) (G.obj v ⊗ G.obj H₂)).inv) ≫
        (Fa ◁ ((βAw ▷ (G.obj v ⊗ G.obj H₂)) ≫ (((G.obj A ⊗ G.obj w) ⊗ Fb) ◁ φ₂))) ≫
        (Fa ◁ (α_ (G.obj A ⊗ G.obj w) Fb (G.obj B ⊗ G.obj z)).hom) ≫
        (α_ Fa (G.obj A ⊗ G.obj w) (Fb ⊗ (G.obj B ⊗ G.obj z))).inv ≫
        (((α_ Fa (G.obj A) (G.obj w)).inv ≫ (evalF a c ▷ G.obj w)) ⊗ₘ
          ((α_ Fb (G.obj B) (G.obj z)).inv ≫ (evalF b d ▷ G.obj z))) := by
    rw [tensorHom_def' ((α_ Fa (G.obj A) (G.obj w)).inv ≫ _),
      tensorHom_def' ((α_ Fa (G.obj A) (G.obj w)).inv ≫ _)]
    monoidal
  change (α_ Fab (G.obj (u ⊗ v)) (G.obj (H₁ ⊗ H₂))).hom ≫
      ((F.vTensorIso a b).hom ⊗ₘ δ u v ▷ G.obj (H₁ ⊗ H₂)) ≫
      ((Fa ⊗ Fb) ◁ ((G.obj u ⊗ G.obj v) ◁ δ H₁ H₂)) ≫
      ((Fa ⊗ Fb) ◁ (α_ (G.obj u) (G.obj v) (G.obj H₁ ⊗ G.obj H₂)).hom) ≫
      ((Fa ⊗ Fb) ◁ (G.obj u ◁ (α_ (G.obj v) (G.obj H₁) (G.obj H₂)).inv)) ≫
      ((Fa ⊗ Fb) ◁ (G.obj u ◁ ((centerHalfBraiding hbiD adj1 H₁ (G.obj v)).hom ▷ G.obj H₂))) ≫
      ((Fa ⊗ Fb) ◁ (G.obj u ◁ (α_ (G.obj H₁) (G.obj v) (G.obj H₂)).hom)) ≫
      ((Fa ⊗ Fb) ◁ (α_ (G.obj u) (G.obj H₁) (G.obj v ⊗ G.obj H₂)).inv) ≫
      (α_ Fa Fb ((G.obj u ⊗ G.obj H₁) ⊗ (G.obj v ⊗ G.obj H₂))).hom ≫
      (Fa ◁ (α_ Fb (G.obj u ⊗ G.obj H₁) (G.obj v ⊗ G.obj H₂)).inv) ≫
      (Fa ◁ (((Fb ◁ φ₁) ≫ βAw) ▷ (G.obj v ⊗ G.obj H₂))) ≫
      (Fa ◁ (α_ (G.obj A ⊗ G.obj w) Fb (G.obj v ⊗ G.obj H₂)).hom) ≫
      (α_ Fa (G.obj A ⊗ G.obj w) (Fb ⊗ (G.obj v ⊗ G.obj H₂))).inv ≫
      (((α_ Fa (G.obj A) (G.obj w)).inv ≫ (evalF a c ▷ G.obj w)) ⊗ₘ
        ((Fb ◁ φ₂) ≫ (α_ Fb (G.obj B) (G.obj z)).inv ≫ (evalF b d ▷ G.obj z))) = _
  rw [hpost, hswap_φ₂, tensorHom_def φ₁ φ₂]
  dsimp only [βAw]
  monoidal

theorem liftVTensorIso_natural (hbiD : IsBiclosedVMonoidal V D)
    {L₁ : EnrichedFunctor V V D}
    (vadj1 : VAdjunction L₁ (vRepFunctor V D (VMonoidalCategory.vUnit V)))
    (F : VMonoidalFunctor V C D) (x₁ y₁ x₂ y₂ : Completion V C) :
    let Fbar := liftToCompletion (vTensorLeftVFun L₁) (vTensorLeftVAdj hbiD vadj1) F.toVFunctor
    VMonoidalCategory.vTensorHom x₁ x₂ y₁ y₂ ≫
        Fbar.map (VMonoidalCategory.vTensorObj V x₁ y₁) (VMonoidalCategory.vTensorObj V x₂ y₂) ≫
        ePostComp (V := V) (Fbar.obj (VMonoidalCategory.vTensorObj V x₁ y₁))
          (ForgetEnrichment.homTo V (liftVTensorIso hbiD vadj1 F x₂ y₂).hom) =
      (Fbar.map x₁ x₂ ⊗ₘ Fbar.map y₁ y₂) ≫
        VMonoidalCategory.vTensorHom (Fbar.obj x₁) (Fbar.obj x₂) (Fbar.obj y₁) (Fbar.obj y₂) ≫
        ePreComp (V := V)
          (ForgetEnrichment.homTo V (liftVTensorIso hbiD vadj1 F x₁ y₁).hom)
          (VMonoidalCategory.vTensorObj V (Fbar.obj x₂) (Fbar.obj y₂)) := by
  intro Fbar_let
  let adj1 := underlyingAdjOfVRepVAdj vadj1
  apply ((biclosedAdjL hbiD (underlyingAdjOfVRepVAdj vadj1)
    (Fbar_let.obj (VMonoidalCategory.vTensorObj V x₁ y₁))).homEquiv
    ((x₁ ⟶[V] x₂) ⊗ (y₁ ⟶[V] y₂))
    (ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V (Fbar_let.obj x₂)
      (Fbar_let.obj y₂)))).symm.injective
  exact (liftVTensorIso_nat_LHS hbiD vadj1 F x₁ y₁ x₂ y₂).trans
    (liftVTensorIso_nat_RHS hbiD vadj1 F x₁ y₁ x₂ y₂).symm

end UniversalProperty

end

end Papers.arxiv_1809_09782
