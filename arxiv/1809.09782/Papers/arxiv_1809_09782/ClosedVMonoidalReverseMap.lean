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

public import Papers.arxiv_1809_09782.ClosedVMonoidalReverse
public import Papers.arxiv_1809_09782.DrinfeldCenterEquiv

import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Reverse Functoriality for Biclosed `V`-Monoidal Categories (Section 6)

This module establishes well-definedness up to equivalence of the reverse construction
`(T, F^Z) ↦ T // F` of Theorem 1.1 / Theorem 6.10:
- `centerQuotientMap`: a strong monoidal equivalence `E : T₁ ≌ T₂` together with an oplax monoidal
  natural isomorphism `α : FZ₁ ⋙ DrinfeldCenter.map E ≅ FZ₂` induces a strong `V`-monoidal functor
  `VMonoidalFunctor V (CenterQuotient FZ₁ adj₁) (CenterQuotient FZ₂ adj₂)`.
- `centerQuotientEquiv`: upgrading `centerQuotientMap` to a `V`-monoidal equivalence
  `VMonoidalEquivalence V (CenterQuotient FZ₁ adj₁) (CenterQuotient FZ₂ adj₂)`.
-/

public section

namespace Papers.arxiv_1809_09782

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open CategoryTheory.BraidedCategory CategoryTheory.Functor.OplaxMonoidal
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.Monoidal

universe vV uV vT₁ uT₁ vT₂ uT₂

section ReverseFunctoriality

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V]
variable {T₁ : Type uT₁} [Category.{vT₁} T₁] [MonoidalCategory T₁] [BiclosedMonoidal T₁]
variable {T₂ : Type uT₂} [Category.{vT₂} T₂] [MonoidalCategory T₂] [BiclosedMonoidal T₂]
variable {FZ₁ : V ⥤ DrinfeldCenter T₁} [FZ₁.OplaxMonoidal] [FZ₁.OplaxBraided] [IsIso (η FZ₁)]
variable {FZ₂ : V ⥤ DrinfeldCenter T₂} [FZ₂.OplaxMonoidal] [FZ₂.OplaxBraided] [IsIso (η FZ₂)]
variable {R₁ : T₁ ⥤ V} (adj₁ : centerForgetComp FZ₁ ⊣ R₁)
variable {R₂ : T₂ ⥤ V} (adj₂ : centerForgetComp FZ₂ ⊣ R₂)

section QuotientMap

variable (E : T₁ ≌ T₂) [E.functor.Monoidal]
variable (α : FZ₁ ⋙ DrinfeldCenter.map E ≅ FZ₂) [IsOplaxMonoidalNatTrans α.hom]

/-- Typed underlying morphism `FZ₂(v) ⟶ E(FZ₁(v))` of `α.inv.app v`. -/
@[expose]
noncomputable def alphaInvF (v : V) :
    (centerForgetComp FZ₂).obj v ⟶ E.functor.obj ((centerForgetComp FZ₁).obj v) :=
  (α.inv.app v).homF

/-- Typed underlying morphism `E(FZ₁(v)) ⟶ FZ₂(v)` of `α.hom.app v`. -/
@[expose]
noncomputable def alphaHomF (v : V) :
    E.functor.obj ((centerForgetComp FZ₁).obj v) ⟶ (centerForgetComp FZ₂).obj v :=
  (α.hom.app v).homF

omit [MonoidalCategory V] [BraidedCategory V] [BiclosedMonoidal T₁] [BiclosedMonoidal T₂]
  [FZ₁.OplaxMonoidal] [FZ₁.OplaxBraided] [IsIso (η FZ₁)] [FZ₂.OplaxMonoidal] [FZ₂.OplaxBraided]
  [IsIso (η FZ₂)] [IsOplaxMonoidalNatTrans α.hom] in
private lemma alphaInvF_comp_homF (v : V) :
    alphaInvF E α v ≫ alphaHomF E α v = 𝟙 ((centerForgetComp FZ₂).obj v) := by
  have h := congrArg DrinfeldCenter.Hom.homF (α.inv_hom_id_app v)
  simp only [DrinfeldCenter.Hom.homF_comp, DrinfeldCenter.Hom.homF_id] at h
  exact h

omit [MonoidalCategory V] [BraidedCategory V] [BiclosedMonoidal T₁] [BiclosedMonoidal T₂]
  [FZ₁.OplaxMonoidal] [FZ₁.OplaxBraided] [IsIso (η FZ₁)] [FZ₂.OplaxMonoidal] [FZ₂.OplaxBraided]
  [IsIso (η FZ₂)] [IsOplaxMonoidalNatTrans α.hom] in
private lemma alphaHomF_comp_invF (v : V) :
    alphaHomF E α v ≫ alphaInvF E α v = 𝟙 (E.functor.obj ((centerForgetComp FZ₁).obj v)) := by
  have h := congrArg DrinfeldCenter.Hom.homF (α.hom_inv_id_app v)
  simp only [DrinfeldCenter.Hom.homF_comp, DrinfeldCenter.Hom.homF_id] at h
  exact h

omit [MonoidalCategory V] [BraidedCategory V] [BiclosedMonoidal T₁] [BiclosedMonoidal T₂]
  [FZ₁.OplaxMonoidal] [FZ₁.OplaxBraided] [IsIso (η FZ₁)] [FZ₂.OplaxMonoidal] [FZ₂.OplaxBraided]
  [IsIso (η FZ₂)] [IsOplaxMonoidalNatTrans α.hom] in
private lemma alphaInvF_natural {u v : V} (g : u ⟶ v) :
    (centerForgetComp FZ₂).map g ≫ alphaInvF E α v =
      alphaInvF E α u ≫ E.functor.map ((centerForgetComp FZ₁).map g) := by
  have h := congrArg DrinfeldCenter.Hom.homF (α.inv.naturality g)
  simp only [DrinfeldCenter.Hom.homF_comp] at h
  exact h

omit [BraidedCategory V] [BiclosedMonoidal T₁] [BiclosedMonoidal T₂] [FZ₁.OplaxBraided]
  [IsIso (η FZ₁)] [FZ₂.OplaxBraided] [IsIso (η FZ₂)] in
private lemma alphaInvF_cEta :
    alphaInvF E α (𝟙_ V) ≫ E.functor.map (cEta FZ₁) = cEta FZ₂ ≫ ε E.functor := by
  have h1 : alphaHomF E α (𝟙_ V) ≫ cEta FZ₂ =
      (η (FZ₁ ⋙ DrinfeldCenter.map E)).homF := by
    have h0 := congrArg DrinfeldCenter.Hom.homF (IsOplaxMonoidalNatTrans.unit (τ := α.hom))
    simp only [DrinfeldCenter.Hom.homF_comp] at h0
    exact h0
  let ηM : E.functor.obj (𝟙_ T₁) ⟶ 𝟙_ T₂ := (η (DrinfeldCenter.map E)).homF
  have hηMap : ηM = η E.functor := by
    have h0 : ε E.functor ≫ ηM = 𝟙 (𝟙_ T₂) := by
      have h := congrArg DrinfeldCenter.Hom.homF (ε_η (DrinfeldCenter.map E))
      simp only [DrinfeldCenter.Hom.homF_comp, DrinfeldCenter.Hom.homF_id,
        DrinfeldCenter.map_ε_homF] at h
      exact h
    rw [← cancel_epi (ε E.functor), h0, ε_η]
  have hcomp : (η (FZ₁ ⋙ DrinfeldCenter.map E)).homF = E.functor.map (cEta FZ₁) ≫ η E.functor := by
    rw [Functor.OplaxMonoidal.comp_η, DrinfeldCenter.Hom.homF_comp, DrinfeldCenter.map_map_homF]
    -- Rewrite `(η (DrinfeldCenter.map E)).homF` using local abbreviation `ηM`.
    change E.functor.map (cEta FZ₁) ≫ ηM = _
    rw [hηMap]
  rw [hcomp] at h1
  rw [← cancel_mono (η E.functor), Category.assoc, Category.assoc, ε_η, Category.comp_id,
    ← h1, ← Category.assoc, alphaInvF_comp_homF, Category.id_comp]

omit [BraidedCategory V] [BiclosedMonoidal T₁] [BiclosedMonoidal T₂] [FZ₁.OplaxBraided]
  [IsIso (η FZ₁)] [FZ₂.OplaxBraided] [IsIso (η FZ₂)] in
private lemma alphaInvF_cDelta (u v : V) :
    alphaInvF E α (u ⊗ v) ≫ E.functor.map (cDelta FZ₁ u v) =
      cDelta FZ₂ u v ≫ (alphaInvF E α u ⊗ₘ alphaInvF E α v) ≫
        μ E.functor ((centerForgetComp FZ₁).obj u) ((centerForgetComp FZ₁).obj v) := by
  have h1 : alphaHomF E α (u ⊗ v) ≫ cDelta FZ₂ u v =
      (δ (FZ₁ ⋙ DrinfeldCenter.map E) u v).homF ≫
        (alphaHomF E α u ⊗ₘ alphaHomF E α v) := by
    have h0 := congrArg DrinfeldCenter.Hom.homF (IsOplaxMonoidalNatTrans.tensor (τ := α.hom) u v)
    simp only [DrinfeldCenter.Hom.homF_comp, DrinfeldCenter.Hom.homF_tensorHom] at h0
    exact h0
  let fu₁ := (centerForgetComp FZ₁).obj u
  let fv₁ := (centerForgetComp FZ₁).obj v
  let δM : E.functor.obj (fu₁ ⊗ fv₁) ⟶ E.functor.obj fu₁ ⊗ E.functor.obj fv₁ :=
    (δ (DrinfeldCenter.map E) (FZ₁.obj u) (FZ₁.obj v)).homF
  have hδMap : δM = δ E.functor fu₁ fv₁ := by
    have h0 : μ E.functor fu₁ fv₁ ≫ δM = 𝟙 (E.functor.obj fu₁ ⊗ E.functor.obj fv₁) := by
      have h := congrArg DrinfeldCenter.Hom.homF
        (μ_δ (DrinfeldCenter.map E) (FZ₁.obj u) (FZ₁.obj v))
      simp only [DrinfeldCenter.Hom.homF_comp, DrinfeldCenter.Hom.homF_id,
        DrinfeldCenter.map_μ_homF] at h
      exact h
    rw [← cancel_epi (μ E.functor fu₁ fv₁), h0, μ_δ]
  have hcomp : (δ (FZ₁ ⋙ DrinfeldCenter.map E) u v).homF =
      E.functor.map (cDelta FZ₁ u v) ≫ δ E.functor fu₁ fv₁ := by
    rw [Functor.OplaxMonoidal.comp_δ, DrinfeldCenter.Hom.homF_comp, DrinfeldCenter.map_map_homF]
    -- Rewrite `(δ (DrinfeldCenter.map E) _ _).homF` using local abbreviation `δM`.
    change E.functor.map (cDelta FZ₁ u v) ≫ δM = _
    rw [hδMap]
  rw [hcomp] at h1
  have h1' : alphaHomF E α (u ⊗ v) ≫ cDelta FZ₂ u v =
      (E.functor.map (cDelta FZ₁ u v) ≫ δ E.functor fu₁ fv₁) ≫
        (alphaHomF E α u ⊗ₘ alphaHomF E α v) := h1
  rw [← cancel_mono (δ E.functor fu₁ fv₁), Category.assoc, Category.assoc, Category.assoc,
    μ_δ, Category.comp_id]
  have h2 := congrArg (fun f => alphaInvF E α (u ⊗ v) ≫ f ≫
      (alphaInvF E α u ⊗ₘ alphaInvF E α v)) h1'
  simp only [Category.assoc] at h2
  rw [← Category.assoc (alphaInvF E α (u ⊗ v)), alphaInvF_comp_homF E α (u ⊗ v),
    Category.id_comp, tensorHom_comp_tensorHom, alphaHomF_comp_invF E α u,
    alphaHomF_comp_invF E α v, id_tensorHom_id, Category.comp_id] at h2
  exact h2.symm

omit [MonoidalCategory V] [BraidedCategory V] [BiclosedMonoidal T₁] [BiclosedMonoidal T₂]
  [FZ₁.OplaxMonoidal] [FZ₁.OplaxBraided] [IsIso (η FZ₁)] [FZ₂.OplaxMonoidal] [FZ₂.OplaxBraided]
  [IsIso (η FZ₂)] [IsOplaxMonoidalNatTrans α.hom] in
private lemma alphaInvF_comm_halfBraid (v : V) (a : T₁) :
    (E.functor.obj a ◁ alphaInvF E α v) ≫ μ E.functor a ((centerForgetComp FZ₁).obj v) ≫
        E.functor.map (cHalfBraid FZ₁ v a).hom =
      (cHalfBraid FZ₂ v (E.functor.obj a)).hom ≫ (alphaInvF E α v ▷ E.functor.obj a) ≫
        μ E.functor ((centerForgetComp FZ₁).obj v) a := by
  let x := (centerForgetComp FZ₁).obj v
  have hcomm : (E.functor.obj a ◁ alphaInvF E α v) ≫
        (DrinfeldCenter.mapHalfBraiding E (FZ₁.obj v) (E.functor.obj a)).hom =
      (cHalfBraid FZ₂ v (E.functor.obj a)).hom ≫ (alphaInvF E α v ▷ E.functor.obj a) :=
    DrinfeldCenter.hom_comm_rBraid (α.inv.app v) (E.functor.obj a)
  let ua : a ⟶ E.inverse.obj (E.functor.obj a) := E.unitIso.hom.app a
  let uia : E.inverse.obj (E.functor.obj a) ⟶ a := E.unitIso.inv.app a
  have hmap : (DrinfeldCenter.mapHalfBraiding E (FZ₁.obj v) (E.functor.obj a)).hom =
      μ E.functor a x ≫ E.functor.map (cHalfBraid FZ₁ v a).hom ≫ δ E.functor x a := by
    rw [DrinfeldCenter.mapHalfBraiding_hom_eq]
    have hhi : ua ≫ uia = 𝟙 a := E.unitIso.hom_inv_id_app a
    have htriI : E.counitIso.inv.app (E.functor.obj a) = E.functor.map ua := by
      rw [← cancel_mono (E.counitIso.hom.app (E.functor.obj a)), Iso.inv_hom_id_app]
      exact (E.functor_unitIso_comp a).symm
    have htriH : E.counitIso.hom.app (E.functor.obj a) = E.functor.map uia := by
      rw [← cancel_epi (E.counitIso.inv.app (E.functor.obj a)), Iso.inv_hom_id_app, htriI,
        ← E.functor.map_comp, hhi, E.functor.map_id]
      rfl
    rw [htriI, htriH]
    have hL : (E.functor.map ua ▷ E.functor.obj x) ≫
          μ E.functor (E.inverse.obj (E.functor.obj a)) x =
        μ E.functor a x ≫ E.functor.map (ua ▷ x) := by
      rw [← tensorHom_id (E.functor.map ua), ← E.functor.map_id x, μ_natural E.functor,
        tensorHom_id]
    have hR : E.functor.map (x ◁ uia) ≫ δ E.functor x a =
        δ E.functor x (E.inverse.obj (E.functor.obj a)) ≫
          (E.functor.obj x ◁ E.functor.map uia) := by
      rw [← id_tensorHom x, ← δ_natural E.functor, E.functor.map_id, id_tensorHom]
    have hhb : (ua ▷ x) ≫ (cHalfBraid FZ₁ v (E.inverse.obj (E.functor.obj a))).hom ≫
          (x ◁ uia) = (cHalfBraid FZ₁ v a).hom := by
      rw [cHalfBraid_natural_T_assoc, ← whiskerLeft_comp, hhi, whiskerLeft_id, Category.comp_id]
    -- Express the half-braiding via local `x`, `ua`, `uia` abbreviations.
    change (E.functor.map ua ▷ E.functor.obj x) ≫
        μ E.functor (E.inverse.obj (E.functor.obj a)) x ≫
        E.functor.map (cHalfBraid FZ₁ v (E.inverse.obj (E.functor.obj a))).hom ≫
        δ E.functor x (E.inverse.obj (E.functor.obj a)) ≫
        (E.functor.obj x ◁ E.functor.map uia) = _
    rw [reassoc_of% hL, ← hR, ← E.functor.map_comp_assoc, ← E.functor.map_comp_assoc,
      Category.assoc, hhb]
  rw [hmap] at hcomm
  rw [← cancel_mono (δ E.functor x a), Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, μ_δ, Category.comp_id]
  exact hcomm

/-- Hom-object map of `centerQuotientMap E α`. -/
noncomputable def qMapHom (a b : T₁) :
    (CenterQuotient.of FZ₁ adj₁ a ⟶[V] CenterQuotient.of FZ₁ adj₁ b) ⟶
      (CenterQuotient.of FZ₂ adj₂ (E.functor.obj a) ⟶[V]
        CenterQuotient.of FZ₂ adj₂ (E.functor.obj b)) :=
  qMate FZ₂ adj₂
    ((E.functor.obj a ◁ alphaInvF E α _) ≫
      μ E.functor a ((centerForgetComp FZ₁).obj
        (CenterQuotient.of FZ₁ adj₁ a ⟶[V] CenterQuotient.of FZ₁ adj₁ b)) ≫
      E.functor.map (qCounit FZ₁ adj₁ a b))

omit [BraidedCategory V] [FZ₁.OplaxBraided] [IsIso (η FZ₁)] [FZ₂.OplaxBraided]
  [IsIso (η FZ₂)] [IsOplaxMonoidalNatTrans α.hom] in
private lemma qMateSymm_qMapHom (a b : T₁) :
    qMateSymm FZ₂ adj₂ (qMapHom adj₁ adj₂ E α a b) =
      (E.functor.obj a ◁ alphaInvF E α _) ≫
        μ E.functor a ((centerForgetComp FZ₁).obj
          (CenterQuotient.of FZ₁ adj₁ a ⟶[V] CenterQuotient.of FZ₁ adj₁ b)) ≫
        E.functor.map (qCounit FZ₁ adj₁ a b) :=
  qMateSymm_qMate FZ₂ adj₂ _

omit [BraidedCategory V] [FZ₁.OplaxBraided] [IsIso (η FZ₁)] [FZ₂.OplaxBraided]
  [IsIso (η FZ₂)] [IsOplaxMonoidalNatTrans α.hom] in
private lemma qMateSymm_comp_qMapHom {v : V} {a b : T₁}
    (g : v ⟶ (CenterQuotient.of FZ₁ adj₁ a ⟶[V] CenterQuotient.of FZ₁ adj₁ b)) :
    qMateSymm FZ₂ adj₂ (g ≫ qMapHom adj₁ adj₂ E α a b) =
      (E.functor.obj a ◁ alphaInvF E α v) ≫
        μ E.functor a ((centerForgetComp FZ₁).obj v) ≫
        E.functor.map (qMateSymm FZ₁ adj₁ g) := by
  rw [qMateSymm_comp_left FZ₂ adj₂, qMateSymm_qMapHom]
  have hμ : (E.functor.obj a ◁ E.functor.map ((centerForgetComp FZ₁).map g)) ≫
        μ E.functor a _ =
      μ E.functor a ((centerForgetComp FZ₁).obj v) ≫
        E.functor.map (a ◁ (centerForgetComp FZ₁).map g) := by
    rw [← id_tensorHom (E.functor.obj a), ← E.functor.map_id a, μ_natural E.functor, id_tensorHom]
  rw [← whiskerLeft_comp_assoc, alphaInvF_natural E α g, whiskerLeft_comp_assoc, reassoc_of% hμ,
    ← E.functor.map_comp]
  rfl

/-- Underlying `V`-functor `CenterQuotient FZ₁ adj₁ → CenterQuotient FZ₂ adj₂`. -/
noncomputable def centerQuotientMapVFunctor :
    EnrichedFunctor V (CenterQuotient FZ₁ adj₁) (CenterQuotient FZ₂ adj₂) where
  obj a := CenterQuotient.of FZ₂ adj₂ (E.functor.obj (CenterQuotient.to FZ₁ adj₁ a))
  map a b := qMapHom adj₁ adj₂ E α (CenterQuotient.to FZ₁ adj₁ a) (CenterQuotient.to FZ₁ adj₁ b)
  map_id a := by
    let a' := CenterQuotient.to FZ₁ adj₁ a
    apply qMateSymm_injective FZ₂ adj₂
    -- Unfold `centerQuotientMapVFunctor.map` as `qMapHom` under `qMateSymm`.
    change qMateSymm FZ₂ adj₂
          (eId V (CenterQuotient.of FZ₁ adj₁ a') ≫ qMapHom adj₁ adj₂ E α a' a') =
      qMateSymm FZ₂ adj₂ (eId V (CenterQuotient.of FZ₂ adj₂ (E.functor.obj a')))
    rw [qMateSymm_comp_qMapHom, qMateSymm_eId, qMateSymm_eId, E.functor.map_comp]
    have hμ : (E.functor.obj a' ◁ E.functor.map (cEta FZ₁)) ≫ μ E.functor a' (𝟙_ T₁) =
        μ E.functor a' ((centerForgetComp FZ₁).obj (𝟙_ V)) ≫
          E.functor.map (a' ◁ cEta FZ₁) := by
      rw [← id_tensorHom (E.functor.obj a'), ← E.functor.map_id a', μ_natural E.functor,
        id_tensorHom]
    rw [← reassoc_of% hμ, ← whiskerLeft_comp_assoc, alphaInvF_cEta E α,
      whiskerLeft_comp_assoc, ← Functor.LaxMonoidal.right_unitality E.functor a']
  map_comp a b c := by
    let a' := CenterQuotient.to FZ₁ adj₁ a
    let b' := CenterQuotient.to FZ₁ adj₁ b
    let c' := CenterQuotient.to FZ₁ adj₁ c
    let u := CenterQuotient.of FZ₁ adj₁ a' ⟶[V] CenterQuotient.of FZ₁ adj₁ b'
    let w := CenterQuotient.of FZ₁ adj₁ b' ⟶[V] CenterQuotient.of FZ₁ adj₁ c'
    apply qMateSymm_injective FZ₂ adj₂
    -- Unfold `centerQuotientMapVFunctor.map` as `qMapHom` under `qMateSymm`.
    change qMateSymm FZ₂ adj₂ (eComp V (CenterQuotient.of FZ₁ adj₁ a')
          (CenterQuotient.of FZ₁ adj₁ b') (CenterQuotient.of FZ₁ adj₁ c') ≫
          qMapHom adj₁ adj₂ E α a' c') =
      qMateSymm FZ₂ adj₂ ((qMapHom adj₁ adj₂ E α a' b' ⊗ₘ qMapHom adj₁ adj₂ E α b' c') ≫
        eComp V (CenterQuotient.of FZ₂ adj₂ (E.functor.obj a'))
          (CenterQuotient.of FZ₂ adj₂ (E.functor.obj b'))
          (CenterQuotient.of FZ₂ adj₂ (E.functor.obj c')))
    rw [qMateSymm_comp_qMapHom, qMateSymm_eComp, qMateSymm_tensorHom_comp_eComp,
      qMateSymm_qMapHom, qMateSymm_qMapHom]
    simp only [E.functor.map_comp]
    have hμD : (E.functor.obj a' ◁ E.functor.map (cDelta FZ₁ u w)) ≫
          μ E.functor a' ((centerForgetComp FZ₁).obj u ⊗ (centerForgetComp FZ₁).obj w) =
        μ E.functor a' ((centerForgetComp FZ₁).obj (u ⊗ w)) ≫
          E.functor.map (a' ◁ cDelta FZ₁ u w) := by
      rw [← id_tensorHom (E.functor.obj a'), ← E.functor.map_id a', μ_natural E.functor,
        id_tensorHom]
    have hAinv : μ E.functor a' ((centerForgetComp FZ₁).obj u ⊗ (centerForgetComp FZ₁).obj w) ≫
          E.functor.map (α_ a' ((centerForgetComp FZ₁).obj u) ((centerForgetComp FZ₁).obj w)).inv =
        (E.functor.obj a' ◁ δ E.functor ((centerForgetComp FZ₁).obj u)
            ((centerForgetComp FZ₁).obj w)) ≫
          (α_ (E.functor.obj a') (E.functor.obj ((centerForgetComp FZ₁).obj u))
            (E.functor.obj ((centerForgetComp FZ₁).obj w))).inv ≫
          (μ E.functor a' ((centerForgetComp FZ₁).obj u) ▷
            E.functor.obj ((centerForgetComp FZ₁).obj w)) ≫
          μ E.functor (a' ⊗ (centerForgetComp FZ₁).obj u) ((centerForgetComp FZ₁).obj w) := by
      rw [← cancel_mono (E.functor.map (α_ a' ((centerForgetComp FZ₁).obj u)
            ((centerForgetComp FZ₁).obj w)).hom),
        Category.assoc, ← E.functor.map_comp, Iso.inv_hom_id, E.functor.map_id, Category.comp_id]
      simp only [Category.assoc]
      rw [Functor.LaxMonoidal.associativity E.functor a' ((centerForgetComp FZ₁).obj u)
        ((centerForgetComp FZ₁).obj w), Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, δ_μ,
        whiskerLeft_id, Category.id_comp]
    have hμC : (E.functor.map (qCounit FZ₁ adj₁ a' b') ▷
            E.functor.obj ((centerForgetComp FZ₁).obj w)) ≫
          μ E.functor b' ((centerForgetComp FZ₁).obj w) =
        μ E.functor (a' ⊗ (centerForgetComp FZ₁).obj u) ((centerForgetComp FZ₁).obj w) ≫
          E.functor.map (qCounit FZ₁ adj₁ a' b' ▷ (centerForgetComp FZ₁).obj w) := by
      rw [← tensorHom_id (E.functor.map (qCounit FZ₁ adj₁ a' b')), ← E.functor.map_id _,
        μ_natural E.functor, tensorHom_id]
    rw [← reassoc_of% hμD, ← whiskerLeft_comp_assoc, alphaInvF_cDelta E α u w,
      whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, reassoc_of% hAinv,
      ← whiskerLeft_comp_assoc (E.functor.obj a') (μ E.functor _ _),
      μ_δ, whiskerLeft_id, Category.id_comp, ← reassoc_of% hμC]
    rw [tensorHom_def (alphaInvF E α u) (alphaInvF E α w), whiskerLeft_comp_assoc,
      associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight_assoc, whisker_exchange_assoc _ (alphaInvF E α w),
      ← comp_whiskerRight_assoc]

omit [BraidedCategory V] [FZ₁.OplaxBraided] [IsIso (η FZ₁)] [FZ₂.OplaxBraided]
  [IsIso (η FZ₂)] in
private lemma centerQuotientMap_forget_map {a b : T₁} (f : a ⟶ b) :
    (centerQuotientMapVFunctor adj₁ adj₂ E α).forget.map (qForgetHom FZ₁ adj₁ f) =
      qForgetHom FZ₂ adj₂ (E.functor.map f) := by
  rw [← ForgetEnrichment.homOf_homTo V ((centerQuotientMapVFunctor adj₁ adj₂ E α).forget.map _),
    ← ForgetEnrichment.homOf_homTo V (qForgetHom FZ₂ adj₂ _)]
  congr 1
  have h1 : ForgetEnrichment.homTo V
        ((centerQuotientMapVFunctor adj₁ adj₂ E α).forget.map (qForgetHom FZ₁ adj₁ f)) =
      qHomToV FZ₁ adj₁ f ≫ qMapHom adj₁ adj₂ E α a b :=
    (homTo_enrichedFunctor_forget_map _ _).trans (congrArg (· ≫ _) (homToOf_qForgetHom FZ₁ adj₁ f))
  have h2 : qHomToV FZ₁ adj₁ f ≫ qMapHom adj₁ adj₂ E α a b =
      qHomToV FZ₂ adj₂ (E.functor.map f) := by
    apply qMateSymm_injective FZ₂ adj₂
    rw [qMateSymm_comp_qMapHom, qMateSymm_qHomToV, qMateSymm_qHomToV, E.functor.map_comp,
      E.functor.map_comp]
    have hμ : (E.functor.obj a ◁ E.functor.map (cEta FZ₁)) ≫ μ E.functor a (𝟙_ T₁) =
        μ E.functor a ((centerForgetComp FZ₁).obj (𝟙_ V)) ≫ E.functor.map (a ◁ cEta FZ₁) := by
      rw [← id_tensorHom (E.functor.obj a), ← E.functor.map_id a, μ_natural E.functor, id_tensorHom]
    rw [← reassoc_of% hμ, ← whiskerLeft_comp_assoc, alphaInvF_cEta E α,
      whiskerLeft_comp_assoc, ← Functor.LaxMonoidal.right_unitality_assoc E.functor a]
  exact (h1.trans h2).trans (homToOf_qForgetHom FZ₂ adj₂ (E.functor.map f)).symm

private lemma qForgetHom_tensorHom {T : Type uT₁} [Category.{vT₁} T] [MonoidalCategory T]
    [BiclosedMonoidal T] {FZ : V ⥤ DrinfeldCenter T} [FZ.OplaxMonoidal] [FZ.OplaxBraided]
    {R : T ⥤ V} (adj : centerForgetComp FZ ⊣ R)
    {a b c d : T} (f : a ⟶ b) (g : c ⟶ d) :
    (qForgetHom FZ adj f ⊗ₘ qForgetHom FZ adj g) = qForgetHom FZ adj (f ⊗ₘ g) := by
  rw [← ForgetEnrichment.homOf_homTo V (qForgetHom FZ adj f ⊗ₘ qForgetHom FZ adj g),
    ← ForgetEnrichment.homOf_homTo V (qForgetHom FZ adj (f ⊗ₘ g))]
  congr 1
  -- Unfold `tensorHom` on `ForgetEnrichment` in terms of `homToOf` and `qTensorHom`.
  change (λ_ (𝟙_ V)).inv ≫
      (homToOf (qForgetHom FZ adj f) ⊗ₘ homToOf (qForgetHom FZ adj g)) ≫
      qTensorHom FZ adj a b c d =
    homToOf (qForgetHom FZ adj (f ⊗ₘ g))
  rw [homToOf_qForgetHom, homToOf_qForgetHom, homToOf_qForgetHom, qHomToV_tensorHom]

private lemma qForgetHom_whiskerLeft {T : Type uT₁} [Category.{vT₁} T] [MonoidalCategory T]
    [BiclosedMonoidal T] {FZ : V ⥤ DrinfeldCenter T} [FZ.OplaxMonoidal] [FZ.OplaxBraided]
    {R : T ⥤ V} (adj : centerForgetComp FZ ⊣ R)
    (a : T) {b c : T} (g : b ⟶ c) :
    (ForgetEnrichment.of V (CenterQuotient.of FZ adj a) ◁ qForgetHom FZ adj g) =
      qForgetHom FZ adj (a ◁ g) := by
  rw [← id_tensorHom, ← qForgetHom_id FZ adj, qForgetHom_tensorHom, id_tensorHom]

private lemma qForgetHom_whiskerRight {T : Type uT₁} [Category.{vT₁} T] [MonoidalCategory T]
    [BiclosedMonoidal T] {FZ : V ⥤ DrinfeldCenter T} [FZ.OplaxMonoidal] [FZ.OplaxBraided]
    {R : T ⥤ V} (adj : centerForgetComp FZ ⊣ R)
    {a b : T} (f : a ⟶ b) (c : T) :
    (qForgetHom FZ adj f ▷ ForgetEnrichment.of V (CenterQuotient.of FZ adj c)) =
      qForgetHom FZ adj (f ▷ c) := by
  rw [← tensorHom_id, ← qForgetHom_id FZ adj, qForgetHom_tensorHom, tensorHom_id]

/-- Reverse functoriality: a strong monoidal equivalence `E : T₁ ≌ T₂` and an oplax monoidal
natural iso `α : FZ₁ ⋙ DrinfeldCenter.map E ≅ FZ₂` induce a strong `V`-monoidal functor
`CenterQuotient FZ₁ adj₁ → CenterQuotient FZ₂ adj₂`. -/
noncomputable def centerQuotientMap :
    VMonoidalFunctor V (CenterQuotient FZ₁ adj₁) (CenterQuotient FZ₂ adj₂) where
  toVFunctor := centerQuotientMapVFunctor adj₁ adj₂ E α
  vUnitIso := qForgetIso FZ₂ adj₂ (Functor.Monoidal.εIso E.functor).symm
  vTensorIso a b :=
    qForgetIso FZ₂ adj₂
      (Functor.Monoidal.μIso E.functor
        (CenterQuotient.to FZ₁ adj₁ a) (CenterQuotient.to FZ₁ adj₁ b)).symm
  vAssociativity a b c := by
    let a' := CenterQuotient.to FZ₁ adj₁ a
    let b' := CenterQuotient.to FZ₁ adj₁ b
    let c' := CenterQuotient.to FZ₁ adj₁ c
    have hmap : (centerQuotientMapVFunctor adj₁ adj₂ E α).forget.map
          (qForgetHom FZ₁ adj₁ (α_ a' b' c').hom) =
        qForgetHom FZ₂ adj₂ (E.functor.map (α_ a' b' c').hom) :=
      centerQuotientMap_forget_map adj₁ adj₂ E α (α_ a' b' c').hom
    have hwl := qForgetHom_whiskerLeft adj₂ (E.functor.obj a') (δ E.functor b' c')
    have hwr := qForgetHom_whiskerRight adj₂ (δ E.functor a' b') (E.functor.obj c')
    have hgoal : qForgetHom FZ₂ adj₂ (E.functor.map (α_ a' b' c').hom) ≫
          qForgetHom FZ₂ adj₂ (δ E.functor a' (b' ⊗ c')) ≫
          qForgetHom FZ₂ adj₂ (E.functor.obj a' ◁ δ E.functor b' c') =
        qForgetHom FZ₂ adj₂ (δ E.functor (a' ⊗ b') c') ≫
          qForgetHom FZ₂ adj₂ (δ E.functor a' b' ▷ E.functor.obj c') ≫
          qForgetHom FZ₂ adj₂
            (α_ (E.functor.obj a') (E.functor.obj b') (E.functor.obj c')).hom := by
      rw [← qForgetHom_comp, ← qForgetHom_comp, ← qForgetHom_comp, ← qForgetHom_comp]
      exact congrArg (qForgetHom FZ₂ adj₂)
        (Functor.OplaxMonoidal.associativity E.functor a' b' c').symm
    exact ((congrArg (· ≫ _) hmap).trans
      (congrArg (fun g => qForgetHom FZ₂ adj₂ (E.functor.map (α_ a' b' c').hom) ≫
        qForgetHom FZ₂ adj₂ (δ E.functor a' (b' ⊗ c')) ≫ g) hwl)).trans
      (hgoal.trans (congrArg (fun g => qForgetHom FZ₂ adj₂ (δ E.functor (a' ⊗ b') c') ≫
        g ≫ qForgetHom FZ₂ adj₂
          (α_ (E.functor.obj a') (E.functor.obj b') (E.functor.obj c')).hom) hwr.symm))
  vLeftUnitality a := by
    let a' := CenterQuotient.to FZ₁ adj₁ a
    have hmap : (centerQuotientMapVFunctor adj₁ adj₂ E α).forget.map
          (qForgetHom FZ₁ adj₁ (λ_ a').hom) =
        qForgetHom FZ₂ adj₂ (E.functor.map (λ_ a').hom) :=
      centerQuotientMap_forget_map adj₁ adj₂ E α (λ_ a').hom
    have hwr := qForgetHom_whiskerRight adj₂ (η E.functor) (E.functor.obj a')
    have hgoal : qForgetHom FZ₂ adj₂ (δ E.functor (𝟙_ T₁) a') ≫
          qForgetHom FZ₂ adj₂ (η E.functor ▷ E.functor.obj a') ≫
          qForgetHom FZ₂ adj₂ (λ_ (E.functor.obj a')).hom =
        qForgetHom FZ₂ adj₂ (E.functor.map (λ_ a').hom) := by
      rw [← qForgetHom_comp, ← qForgetHom_comp]
      congr 1
      rw [← cancel_epi (E.functor.map (λ_ a').inv), ← E.functor.map_comp, Iso.inv_hom_id,
        E.functor.map_id, ← Category.assoc, ← Category.assoc, Category.assoc (E.functor.map _),
        ← Functor.OplaxMonoidal.left_unitality E.functor a', Iso.inv_hom_id]
    exact (congrArg (fun g => qForgetHom FZ₂ adj₂ (δ E.functor (𝟙_ T₁) a') ≫
      g ≫ qForgetHom FZ₂ adj₂ (λ_ (E.functor.obj a')).hom) hwr).trans (hgoal.trans hmap.symm)
  vRightUnitality a := by
    let a' := CenterQuotient.to FZ₁ adj₁ a
    have hmap : (centerQuotientMapVFunctor adj₁ adj₂ E α).forget.map
          (qForgetHom FZ₁ adj₁ (ρ_ a').hom) =
        qForgetHom FZ₂ adj₂ (E.functor.map (ρ_ a').hom) :=
      centerQuotientMap_forget_map adj₁ adj₂ E α (ρ_ a').hom
    have hwl := qForgetHom_whiskerLeft adj₂ (E.functor.obj a') (η E.functor)
    have hgoal : qForgetHom FZ₂ adj₂ (δ E.functor a' (𝟙_ T₁)) ≫
          qForgetHom FZ₂ adj₂ (E.functor.obj a' ◁ η E.functor) ≫
          qForgetHom FZ₂ adj₂ (ρ_ (E.functor.obj a')).hom =
        qForgetHom FZ₂ adj₂ (E.functor.map (ρ_ a').hom) := by
      rw [← qForgetHom_comp, ← qForgetHom_comp]
      congr 1
      rw [← cancel_epi (E.functor.map (ρ_ a').inv), ← E.functor.map_comp, Iso.inv_hom_id,
        E.functor.map_id, ← Category.assoc, ← Category.assoc, Category.assoc (E.functor.map _),
        ← Functor.OplaxMonoidal.right_unitality E.functor a', Iso.inv_hom_id]
    exact (congrArg (fun g => qForgetHom FZ₂ adj₂ (δ E.functor a' (𝟙_ T₁)) ≫
      g ≫ qForgetHom FZ₂ adj₂ (ρ_ (E.functor.obj a')).hom) hwl).trans (hgoal.trans hmap.symm)
  vTensorIso_natural a b c d := by
    let a' := CenterQuotient.to FZ₁ adj₁ a
    let b' := CenterQuotient.to FZ₁ adj₁ b
    let c' := CenterQuotient.to FZ₁ adj₁ c
    let d' := CenterQuotient.to FZ₁ adj₁ d
    let u := CenterQuotient.of FZ₁ adj₁ a' ⟶[V] CenterQuotient.of FZ₁ adj₁ c'
    let w := CenterQuotient.of FZ₁ adj₁ b' ⟶[V] CenterQuotient.of FZ₁ adj₁ d'
    let fu₁ := (centerForgetComp FZ₁).obj u
    let fw₁ := (centerForgetComp FZ₁).obj w
    let fu₂ := (centerForgetComp FZ₂).obj u
    let fw₂ := (centerForgetComp FZ₂).obj w
    let iau : fu₂ ⟶ E.functor.obj fu₁ := alphaInvF E α u
    let iaw : fw₂ ⟶ E.functor.obj fw₁ := alphaInvF E α w
    apply qMateSymm_injective FZ₂ adj₂
    -- Unfold `vTensorHom`, `toVFunctor.map`, and `vTensorIso` in terms of `qMapHom`/`qForgetHom`.
    change qMateSymm FZ₂ adj₂ (qTensorHom FZ₁ adj₁ a' c' b' d' ≫
          qMapHom adj₁ adj₂ E α (a' ⊗ b') (c' ⊗ d') ≫
          ePostComp (V := V) (CenterQuotient.of FZ₂ adj₂ (E.functor.obj (a' ⊗ b')))
            (homToOf (qForgetHom FZ₂ adj₂ (δ E.functor c' d')))) =
      qMateSymm FZ₂ adj₂ ((qMapHom adj₁ adj₂ E α a' c' ⊗ₘ qMapHom adj₁ adj₂ E α b' d') ≫
          qTensorHom FZ₂ adj₂ (E.functor.obj a') (E.functor.obj c')
            (E.functor.obj b') (E.functor.obj d') ≫
          ePreComp (V := V) (homToOf (qForgetHom FZ₂ adj₂ (δ E.functor a' b')))
            (CenterQuotient.of FZ₂ adj₂ (E.functor.obj c' ⊗ E.functor.obj d')))
    rw [homToOf_qForgetHom, homToOf_qForgetHom, ← Category.assoc (qTensorHom _ _ _ _ _ _),
      qMateSymm_comp_ePostComp, qMateSymm_comp_qMapHom, qMateSymm_qTensorHom,
      ← Category.assoc (_ ⊗ₘ _), qMateSymm_comp_ePreComp,
      qMateSymm_tensorHom_comp_qTensorHom, qMateSymm_qMapHom, qMateSymm_qMapHom]
    rw [← cancel_epi (μ E.functor a' b' ▷ (centerForgetComp FZ₂).obj (u ⊗ w)),
      ← comp_whiskerRight_assoc, μ_δ, id_whiskerRight, Category.id_comp]
    simp only [Category.assoc]
    rw [← whisker_exchange_assoc (μ E.functor a' b')]
    rw [← cancel_mono (μ E.functor c' d'), Category.assoc, Category.assoc, Category.assoc,
      Category.assoc, δ_μ, Category.comp_id]
    simp only [E.functor.map_comp, Category.assoc]
    have hμD : (E.functor.obj (a' ⊗ b') ◁ E.functor.map (cDelta FZ₁ u w)) ≫
          μ E.functor (a' ⊗ b') (fu₁ ⊗ fw₁) =
        μ E.functor (a' ⊗ b') ((centerForgetComp FZ₁).obj (u ⊗ w)) ≫
          E.functor.map ((a' ⊗ b') ◁ cDelta FZ₁ u w) := by
      rw [← id_tensorHom (E.functor.obj (a' ⊗ b')), ← E.functor.map_id _, μ_natural E.functor,
        id_tensorHom]
    rw [← reassoc_of% hμD, ← whisker_exchange_assoc (μ E.functor a' b'),
      ← whiskerLeft_comp_assoc, alphaInvF_cDelta E α u w,
      whiskerLeft_comp_assoc, whiskerLeft_comp_assoc]
    have hμOut : ((E.functor.map (qCounit FZ₁ adj₁ a' c') ⊗ₘ
            E.functor.map (qCounit FZ₁ adj₁ b' d')) ≫ μ E.functor c' d') =
        μ E.functor (a' ⊗ fu₁) (b' ⊗ fw₁) ≫
          E.functor.map (qCounit FZ₁ adj₁ a' c' ⊗ₘ qCounit FZ₁ adj₁ b' d') :=
      μ_natural E.functor (qCounit FZ₁ adj₁ a' c') (qCounit FZ₁ adj₁ b' d')
    have hCore : (μ E.functor a' b' ▷ (E.functor.obj fu₁ ⊗ E.functor.obj fw₁)) ≫
          (E.functor.obj (a' ⊗ b') ◁ μ E.functor fu₁ fw₁) ≫
          μ E.functor (a' ⊗ b') (fu₁ ⊗ fw₁) ≫
          E.functor.map ((α_ (a' ⊗ b') fu₁ fw₁).inv ≫
            (((α_ a' b' fu₁).hom ≫ (a' ◁ (cHalfBraid FZ₁ u b').hom) ≫
              (α_ a' fu₁ b').inv) ▷ fw₁) ≫
            (α_ (a' ⊗ fu₁) b' fw₁).hom) =
        (α_ (E.functor.obj a' ⊗ E.functor.obj b') (E.functor.obj fu₁) (E.functor.obj fw₁)).inv ≫
          (((α_ (E.functor.obj a') (E.functor.obj b') (E.functor.obj fu₁)).hom ≫
            (E.functor.obj a' ◁ (μ E.functor b' fu₁ ≫ E.functor.map (cHalfBraid FZ₁ u b').hom ≫
              δ E.functor fu₁ b')) ≫
            (α_ (E.functor.obj a') (E.functor.obj fu₁) (E.functor.obj b')).inv) ▷
              E.functor.obj fw₁) ≫
          (α_ (E.functor.obj a' ⊗ E.functor.obj fu₁) (E.functor.obj b') (E.functor.obj fw₁)).hom ≫
          (μ E.functor a' fu₁ ⊗ₘ μ E.functor b' fw₁) ≫
          μ E.functor (a' ⊗ fu₁) (b' ⊗ fw₁) := by
      have h1 : (μ E.functor a' b' ▷ (E.functor.obj fu₁ ⊗ E.functor.obj fw₁)) ≫
            (E.functor.obj (a' ⊗ b') ◁ μ E.functor fu₁ fw₁) ≫
            μ E.functor (a' ⊗ b') (fu₁ ⊗ fw₁) ≫ E.functor.map (α_ (a' ⊗ b') fu₁ fw₁).inv =
          (α_ (E.functor.obj a' ⊗ E.functor.obj b') (E.functor.obj fu₁) (E.functor.obj fw₁)).inv ≫
            ((μ E.functor a' b' ▷ E.functor.obj fu₁) ▷ E.functor.obj fw₁) ≫
            (μ E.functor (a' ⊗ b') fu₁ ▷ E.functor.obj fw₁) ≫
            μ E.functor ((a' ⊗ b') ⊗ fu₁) fw₁ := by
        rw [← cancel_mono (E.functor.map (α_ (a' ⊗ b') fu₁ fw₁).hom), Category.assoc,
          Category.assoc, Category.assoc, ← E.functor.map_comp, Iso.inv_hom_id, E.functor.map_id,
          Category.comp_id, Category.assoc, Category.assoc, Category.assoc,
          Functor.LaxMonoidal.associativity E.functor (a' ⊗ b') fu₁ fw₁,
          ← associator_inv_naturality_left_assoc (μ E.functor a' b'),
          Iso.inv_hom_id_assoc, ← whisker_exchange_assoc (μ E.functor a' b') (μ E.functor fu₁ fw₁)]
      have h2 : (μ E.functor a' b' ▷ E.functor.obj fu₁) ≫ μ E.functor (a' ⊗ b') fu₁ ≫
            E.functor.map ((α_ a' b' fu₁).hom ≫ (a' ◁ (cHalfBraid FZ₁ u b').hom) ≫
              (α_ a' fu₁ b').inv) =
          (α_ (E.functor.obj a') (E.functor.obj b') (E.functor.obj fu₁)).hom ≫
            (E.functor.obj a' ◁ (μ E.functor b' fu₁ ≫ E.functor.map (cHalfBraid FZ₁ u b').hom ≫
              δ E.functor fu₁ b')) ≫
            (α_ (E.functor.obj a') (E.functor.obj fu₁) (E.functor.obj b')).inv ≫
            (μ E.functor a' fu₁ ▷ E.functor.obj b') ≫ μ E.functor (a' ⊗ fu₁) b' := by
        rw [E.functor.map_comp, E.functor.map_comp,
          Functor.LaxMonoidal.associativity_assoc E.functor a' b' fu₁]
        have hW : μ E.functor a' (b' ⊗ fu₁) ≫ E.functor.map (a' ◁ (cHalfBraid FZ₁ u b').hom) =
            (E.functor.obj a' ◁ E.functor.map (cHalfBraid FZ₁ u b').hom) ≫
              μ E.functor a' (fu₁ ⊗ b') := by
          rw [← id_tensorHom (E.functor.obj a'), ← E.functor.map_id a', μ_natural E.functor,
            id_tensorHom]
        have hAi : μ E.functor a' (fu₁ ⊗ b') ≫ E.functor.map (α_ a' fu₁ b').inv =
            (E.functor.obj a' ◁ δ E.functor fu₁ b') ≫
              (α_ (E.functor.obj a') (E.functor.obj fu₁) (E.functor.obj b')).inv ≫
              (μ E.functor a' fu₁ ▷ E.functor.obj b') ≫ μ E.functor (a' ⊗ fu₁) b' := by
          rw [← cancel_mono (E.functor.map (α_ a' fu₁ b').hom), Category.assoc,
            ← E.functor.map_comp, Iso.inv_hom_id, E.functor.map_id, Category.comp_id,
            Category.assoc, Category.assoc, Category.assoc,
            Functor.LaxMonoidal.associativity E.functor a' fu₁ b', Iso.inv_hom_id_assoc,
            ← whiskerLeft_comp_assoc, δ_μ, whiskerLeft_id, Category.id_comp]
        rw [reassoc_of% hW, hAi]
        simp only [whiskerLeft_comp, Category.assoc]
      have h3 : (μ E.functor ((a' ⊗ b') ⊗ fu₁) fw₁) ≫
            E.functor.map ((((α_ a' b' fu₁).hom ≫ (a' ◁ (cHalfBraid FZ₁ u b').hom) ≫
              (α_ a' fu₁ b').inv) ▷ fw₁)) =
          (E.functor.map ((α_ a' b' fu₁).hom ≫ (a' ◁ (cHalfBraid FZ₁ u b').hom) ≫
            (α_ a' fu₁ b').inv) ▷ E.functor.obj fw₁) ≫ μ E.functor ((a' ⊗ fu₁) ⊗ b') fw₁ := by
        rw [← tensorHom_id (E.functor.map _), ← E.functor.map_id fw₁, μ_natural E.functor,
          tensorHom_id]
      rw [E.functor.map_comp, E.functor.map_comp, reassoc_of% h1, reassoc_of% h3,
        ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, h2]
      simp only [comp_whiskerRight, Category.assoc]
      rw [Functor.LaxMonoidal.associativity E.functor (a' ⊗ fu₁) b' fw₁,
        associator_naturality_left_assoc (μ E.functor a' fu₁), tensorHom_def, Category.assoc]
    rw [whisker_exchange_assoc (μ E.functor a' b') (μ E.functor fu₁ fw₁),
      ← E.functor.map_comp_assoc, ← E.functor.map_comp_assoc, Category.assoc (α_ (a' ⊗ b') _ _).inv,
      reassoc_of% hCore]
    have hHB : (E.functor.obj b' ◁ iau) ≫ μ E.functor b' fu₁ ≫
          E.functor.map (cHalfBraid FZ₁ u b').hom ≫ δ E.functor fu₁ b' =
        (cHalfBraid FZ₂ u (E.functor.obj b')).hom ≫ (iau ▷ E.functor.obj b') := by
      rw [← cancel_mono (μ E.functor fu₁ b'), Category.assoc, Category.assoc, Category.assoc,
        Category.assoc, δ_μ, Category.comp_id]
      exact alphaInvF_comm_halfBraid E α u b'
    have hMid : ((E.functor.obj a' ⊗ E.functor.obj b') ◁ iau) ≫
          (α_ (E.functor.obj a') (E.functor.obj b') (E.functor.obj fu₁)).hom ≫
          (E.functor.obj a' ◁ (μ E.functor b' fu₁ ≫ E.functor.map (cHalfBraid FZ₁ u b').hom ≫
            δ E.functor fu₁ b')) ≫
          (α_ (E.functor.obj a') (E.functor.obj fu₁) (E.functor.obj b')).inv =
        ((α_ (E.functor.obj a') (E.functor.obj b') fu₂).hom ≫
          (E.functor.obj a' ◁ (cHalfBraid FZ₂ u (E.functor.obj b')).hom) ≫
          (α_ (E.functor.obj a') fu₂ (E.functor.obj b')).inv) ≫
          ((E.functor.obj a' ◁ iau) ▷ E.functor.obj b') := by
      simp only [Category.assoc]
      rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, hHB,
        whiskerLeft_comp_assoc, associator_inv_naturality_middle]
    rw [tensorHom_def iau iaw, whiskerLeft_comp_assoc,
      associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc,
      whisker_exchange_assoc _ iaw, ← comp_whiskerRight_assoc, hMid, comp_whiskerRight_assoc,
      associator_naturality_right_assoc,
      associator_naturality_left_assoc (E.functor.obj a' ◁ iau)]
    have hEnd : ((E.functor.obj a' ◁ iau) ▷ (E.functor.obj b' ⊗ fw₂)) ≫
          ((E.functor.obj a' ⊗ E.functor.obj fu₁) ◁ (E.functor.obj b' ◁ iaw)) ≫
          (μ E.functor a' fu₁ ⊗ₘ μ E.functor b' fw₁) ≫
          μ E.functor (a' ⊗ fu₁) (b' ⊗ fw₁) ≫
          E.functor.map (qCounit FZ₁ adj₁ a' c' ⊗ₘ qCounit FZ₁ adj₁ b' d') =
        (((E.functor.obj a' ◁ iau) ≫ μ E.functor a' fu₁ ≫
            E.functor.map (qCounit FZ₁ adj₁ a' c')) ⊗ₘ
          ((E.functor.obj b' ◁ iaw) ≫ μ E.functor b' fw₁ ≫
            E.functor.map (qCounit FZ₁ adj₁ b' d'))) ≫
          μ E.functor c' d' := by
      rw [← hμOut, ← tensorHom_def_assoc, tensorHom_comp_tensorHom_assoc,
        tensorHom_comp_tensorHom_assoc]
      simp only [Category.assoc]
    rw [hEnd]

end QuotientMap

omit [BraidedCategory V] [FZ₁.OplaxBraided] [IsIso (η FZ₁)] [FZ₂.OplaxBraided]
  [IsIso (η FZ₂)] in
private lemma centerQuotientEquiv_unit_hom_nat (E : T₁ ≌ T₂) [E.functor.Monoidal]
    [E.inverse.Monoidal] [E.IsMonoidal]
    (α : FZ₁ ⋙ DrinfeldCenter.map E ≅ FZ₂) (α' : FZ₂ ⋙ DrinfeldCenter.map E.symm ≅ FZ₁)
    (hα'_inv_comp : ∀ v : V,
      alphaInvF E.symm α' v ≫ E.inverse.map (alphaInvF E α v) =
        E.unitIso.hom.app ((centerForgetComp FZ₁).obj v))
    (a' b' : T₁) :
    𝟙 (CenterQuotient.of FZ₁ adj₁ a' ⟶[V] CenterQuotient.of FZ₁ adj₁ b') ≫
      ePostComp (V := V) (CenterQuotient.of FZ₁ adj₁ a')
        (qHomToV FZ₁ adj₁ (E.unitIso.hom.app b')) =
    (qMapHom adj₁ adj₂ E α a' b' ≫
        qMapHom adj₂ adj₁ E.symm α' (E.functor.obj a') (E.functor.obj b')) ≫
      ePreComp (V := V) (qHomToV FZ₁ adj₁ (E.unitIso.hom.app a'))
        (CenterQuotient.of FZ₁ adj₁ (E.inverse.obj (E.functor.obj b'))) := by
  let u := CenterQuotient.of FZ₁ adj₁ a' ⟶[V] CenterQuotient.of FZ₁ adj₁ b'
  apply qMateSymm_injective FZ₁ adj₁
  dsimp only [Functor.id_obj, Functor.comp_obj]
  rw [qMateSymm_comp_ePostComp, qMateSymm_id,
    qMateSymm_comp_ePreComp, qMateSymm_comp_qMapHom, qMateSymm_qMapHom]
  dsimp only [Equivalence.symm_functor]
  rw [E.inverse.map_comp, E.inverse.map_comp]
  have hμ : (E.inverse.obj (E.functor.obj a') ◁
        E.inverse.map (alphaInvF E α u)) ≫
      μ E.inverse (E.functor.obj a')
        (E.functor.obj ((centerForgetComp FZ₁).obj u)) =
    μ E.inverse (E.functor.obj a') ((centerForgetComp FZ₂).obj u) ≫
      E.inverse.map (E.functor.obj a' ◁ alphaInvF E α u) := by
    rw [← id_tensorHom _, ← E.inverse.map_id _, μ_natural E.inverse, id_tensorHom]
  let ua : a' ⟶ E.inverse.obj (E.functor.obj a') := E.unitIso.hom.app a'
  let uu : (centerForgetComp FZ₁).obj u ⟶
      E.inverse.obj (E.functor.obj ((centerForgetComp FZ₁).obj u)) :=
    E.unitIso.hom.app ((centerForgetComp FZ₁).obj u)
  rw [← reassoc_of% hμ, ← whiskerLeft_comp_assoc, hα'_inv_comp u]
  -- Rewrite unit components as local abbreviations `ua` and `uu`.
  change qCounit FZ₁ adj₁ a' b' ≫ E.unitIso.hom.app b' =
    (ua ▷ (centerForgetComp FZ₁).obj u) ≫
    (E.inverse.obj (E.functor.obj a') ◁ uu) ≫ _
  rw [← tensorHom_def_assoc ua uu]
  have huM : (E.unitIso.hom.app a' ⊗ₘ
        E.unitIso.hom.app ((centerForgetComp FZ₁).obj u)) ≫
      μ E.inverse (E.functor.obj a')
        (E.functor.obj ((centerForgetComp FZ₁).obj u)) ≫
      E.inverse.map (μ E.functor a' ((centerForgetComp FZ₁).obj u)) =
    E.unitIso.hom.app (a' ⊗ (centerForgetComp FZ₁).obj u) := by
    rw [← cancel_mono (E.inverse.map
        (δ E.functor a' ((centerForgetComp FZ₁).obj u))),
      Category.assoc, Category.assoc, ← E.inverse.map_comp, μ_δ,
      E.inverse.map_id, Category.comp_id]
    exact (E.unitIso_hom_app_tensor_comp_inverse_map_δ_functor a' _).symm
  rw [reassoc_of% huM]
  exact E.unitIso.hom.naturality (qCounit FZ₁ adj₁ a' b')

omit [BraidedCategory V] [FZ₁.OplaxBraided] [IsIso (η FZ₁)] [FZ₂.OplaxBraided]
  [IsIso (η FZ₂)] in
private lemma centerQuotientEquiv_unit_inv_nat (E : T₁ ≌ T₂) [E.functor.Monoidal]
    [E.inverse.Monoidal] [E.IsMonoidal]
    (α : FZ₁ ⋙ DrinfeldCenter.map E ≅ FZ₂) (α' : FZ₂ ⋙ DrinfeldCenter.map E.symm ≅ FZ₁)
    (hα'_inv_comp : ∀ v : V,
      alphaInvF E.symm α' v ≫ E.inverse.map (alphaInvF E α v) =
        E.unitIso.hom.app ((centerForgetComp FZ₁).obj v))
    (a' b' : T₁) :
    (qMapHom adj₁ adj₂ E α a' b' ≫
        qMapHom adj₂ adj₁ E.symm α' (E.functor.obj a') (E.functor.obj b')) ≫
      ePostComp (V := V) (CenterQuotient.of FZ₁ adj₁ (E.inverse.obj (E.functor.obj a')))
        (qHomToV FZ₁ adj₁ (E.unitIso.inv.app b')) =
    𝟙 (CenterQuotient.of FZ₁ adj₁ a' ⟶[V] CenterQuotient.of FZ₁ adj₁ b') ≫
      ePreComp (V := V) (qHomToV FZ₁ adj₁ (E.unitIso.inv.app a'))
        (CenterQuotient.of FZ₁ adj₁ b') := by
  let u := CenterQuotient.of FZ₁ adj₁ a' ⟶[V] CenterQuotient.of FZ₁ adj₁ b'
  apply qMateSymm_injective FZ₁ adj₁
  dsimp only [Functor.id_obj, Functor.comp_obj]
  rw [qMateSymm_comp_ePostComp, qMateSymm_comp_qMapHom,
    qMateSymm_qMapHom, qMateSymm_comp_ePreComp, qMateSymm_id]
  dsimp only [Equivalence.symm_functor]
  rw [E.inverse.map_comp, E.inverse.map_comp]
  have hμ : (E.inverse.obj (E.functor.obj a') ◁
        E.inverse.map (alphaInvF E α u)) ≫
      μ E.inverse (E.functor.obj a')
        (E.functor.obj ((centerForgetComp FZ₁).obj u)) =
    μ E.inverse (E.functor.obj a') ((centerForgetComp FZ₂).obj u) ≫
      E.inverse.map (E.functor.obj a' ◁ alphaInvF E α u) := by
    rw [← id_tensorHom _, ← E.inverse.map_id _, μ_natural E.inverse, id_tensorHom]
  let ua : a' ⟶ E.inverse.obj (E.functor.obj a') := E.unitIso.hom.app a'
  let uu : (centerForgetComp FZ₁).obj u ⟶
      E.inverse.obj (E.functor.obj ((centerForgetComp FZ₁).obj u)) :=
    E.unitIso.hom.app ((centerForgetComp FZ₁).obj u)
  rw [← reassoc_of% hμ, ← whiskerLeft_comp_assoc, hα'_inv_comp u]
  rw [← cancel_epi (ua ▷ (centerForgetComp FZ₁).obj u),
    ← comp_whiskerRight_assoc, Iso.hom_inv_id_app]
  dsimp only [Functor.id_obj]
  rw [id_whiskerRight, Category.id_comp, Category.assoc, Category.assoc]
  -- Rewrite unit components as local abbreviations `ua` and `uu`.
  change (ua ▷ (centerForgetComp FZ₁).obj u) ≫
      (E.inverse.obj (E.functor.obj a') ◁ uu) ≫ _ = _
  rw [← tensorHom_def_assoc ua uu]
  have huM : (E.unitIso.hom.app a' ⊗ₘ
        E.unitIso.hom.app ((centerForgetComp FZ₁).obj u)) ≫
      μ E.inverse (E.functor.obj a')
        (E.functor.obj ((centerForgetComp FZ₁).obj u)) ≫
      E.inverse.map (μ E.functor a' ((centerForgetComp FZ₁).obj u)) =
    E.unitIso.hom.app (a' ⊗ (centerForgetComp FZ₁).obj u) := by
    rw [← cancel_mono (E.inverse.map
        (δ E.functor a' ((centerForgetComp FZ₁).obj u))),
      Category.assoc, Category.assoc, ← E.inverse.map_comp, μ_δ,
      E.inverse.map_id, Category.comp_id]
    exact (E.unitIso_hom_app_tensor_comp_inverse_map_δ_functor a' _).symm
  simp only [Category.assoc]
  rw [reassoc_of% huM]
  have hnat : E.unitIso.hom.app (a' ⊗ (centerForgetComp FZ₁).obj u) ≫
        E.inverse.map (E.functor.map (qCounit FZ₁ adj₁ a' b')) =
      qCounit FZ₁ adj₁ a' b' ≫ E.unitIso.hom.app b' :=
    (E.unitIso.hom.naturality (qCounit FZ₁ adj₁ a' b')).symm
  rw [reassoc_of% hnat, Iso.hom_inv_id_app]
  dsimp only [Functor.id_obj]
  exact Category.comp_id _

omit [BraidedCategory V] [FZ₁.OplaxBraided] [IsIso (η FZ₁)] [FZ₂.OplaxBraided]
  [IsIso (η FZ₂)] in
private lemma centerQuotientEquiv_counit_hom_nat (E : T₁ ≌ T₂) [E.functor.Monoidal]
    [E.inverse.Monoidal] [E.IsMonoidal]
    (α : FZ₁ ⋙ DrinfeldCenter.map E ≅ FZ₂) (α' : FZ₂ ⋙ DrinfeldCenter.map E.symm ≅ FZ₁)
    (hα_inv_comp : ∀ v : V,
      alphaInvF E α v ≫ E.functor.map (alphaInvF E.symm α' v) =
        E.counitIso.inv.app ((centerForgetComp FZ₂).obj v))
    (a' b' : T₂) :
    (qMapHom adj₂ adj₁ E.symm α' a' b' ≫
        qMapHom adj₁ adj₂ E α (E.symm.functor.obj a') (E.symm.functor.obj b')) ≫
      ePostComp (V := V) (CenterQuotient.of FZ₂ adj₂ (E.functor.obj (E.inverse.obj a')))
        (qHomToV FZ₂ adj₂ (E.counitIso.hom.app b')) =
    𝟙 (CenterQuotient.of FZ₂ adj₂ a' ⟶[V] CenterQuotient.of FZ₂ adj₂ b') ≫
      ePreComp (V := V) (qHomToV FZ₂ adj₂ (E.counitIso.hom.app a'))
        (CenterQuotient.of FZ₂ adj₂ b') := by
  let u := CenterQuotient.of FZ₂ adj₂ a' ⟶[V] CenterQuotient.of FZ₂ adj₂ b'
  apply qMateSymm_injective FZ₂ adj₂
  dsimp only [Functor.id_obj, Functor.comp_obj]
  rw [qMateSymm_comp_ePostComp, qMateSymm_comp_qMapHom,
    qMateSymm_qMapHom, qMateSymm_comp_ePreComp, qMateSymm_id,
    E.functor.map_comp, E.functor.map_comp]
  dsimp only [Equivalence.symm_functor]
  let α'u : (centerForgetComp FZ₁).obj u ⟶
      E.inverse.obj ((centerForgetComp FZ₂).obj u) := alphaInvF E.symm α' u
  have hμ : (E.functor.obj (E.inverse.obj a') ◁ E.functor.map α'u) ≫
      μ E.functor (E.inverse.obj a')
        (E.inverse.obj ((centerForgetComp FZ₂).obj u)) =
    μ E.functor (E.inverse.obj a') ((centerForgetComp FZ₁).obj u) ≫
      E.functor.map (E.inverse.obj a' ◁ α'u) := by
    rw [← id_tensorHom _, ← E.functor.map_id _, μ_natural E.functor, id_tensorHom]
  let ca : a' ⟶ E.functor.obj (E.inverse.obj a') := E.counitIso.inv.app a'
  let cu : (centerForgetComp FZ₂).obj u ⟶
      E.functor.obj (E.inverse.obj ((centerForgetComp FZ₂).obj u)) :=
    E.counitIso.inv.app ((centerForgetComp FZ₂).obj u)
  rw [← reassoc_of% hμ, ← whiskerLeft_comp_assoc, hα_inv_comp u]
  rw [← cancel_epi (ca ▷ (centerForgetComp FZ₂).obj u),
    ← comp_whiskerRight_assoc, Iso.inv_hom_id_app]
  dsimp only [Functor.id_obj]
  rw [id_whiskerRight, Category.id_comp, Category.assoc, Category.assoc]
  -- Rewrite counit-inverse components as local abbreviations `ca` and `cu`.
  change (ca ▷ (centerForgetComp FZ₂).obj u) ≫
      (E.functor.obj (E.inverse.obj a') ◁ cu) ≫ _ = _
  rw [← tensorHom_def_assoc ca cu]
  have hcM : (E.counitIso.inv.app a' ⊗ₘ
        E.counitIso.inv.app ((centerForgetComp FZ₂).obj u)) ≫
      μ E.functor (E.inverse.obj a')
        (E.inverse.obj ((centerForgetComp FZ₂).obj u)) ≫
      E.functor.map (μ E.inverse a' ((centerForgetComp FZ₂).obj u)) =
    E.counitIso.inv.app (a' ⊗ (centerForgetComp FZ₂).obj u) := by
    rw [← cancel_mono (E.counitIso.hom.app _), Category.assoc, Category.assoc,
      Iso.inv_hom_id_app,
      E.functor_map_μ_inverse_comp_counitIso_hom_app_tensor a' _,
      μ_δ_assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id_app,
      Iso.inv_hom_id_app, id_tensorHom_id]
    rfl
  simp only [Category.assoc]
  rw [reassoc_of% hcM]
  have hnat : E.counitIso.inv.app (a' ⊗ (centerForgetComp FZ₂).obj u) ≫
        E.functor.map (E.inverse.map (qCounit FZ₂ adj₂ a' b')) =
      qCounit FZ₂ adj₂ a' b' ≫ E.counitIso.inv.app b' :=
    (E.counitIso.inv.naturality (qCounit FZ₂ adj₂ a' b')).symm
  rw [reassoc_of% hnat, Iso.inv_hom_id_app]
  dsimp only [Functor.id_obj]
  exact Category.comp_id _

omit [BraidedCategory V] [FZ₁.OplaxBraided] [IsIso (η FZ₁)] [FZ₂.OplaxBraided]
  [IsIso (η FZ₂)] in
private lemma centerQuotientEquiv_counit_inv_nat (E : T₁ ≌ T₂) [E.functor.Monoidal]
    [E.inverse.Monoidal] [E.IsMonoidal]
    (α : FZ₁ ⋙ DrinfeldCenter.map E ≅ FZ₂) (α' : FZ₂ ⋙ DrinfeldCenter.map E.symm ≅ FZ₁)
    (hα_inv_comp : ∀ v : V,
      alphaInvF E α v ≫ E.functor.map (alphaInvF E.symm α' v) =
        E.counitIso.inv.app ((centerForgetComp FZ₂).obj v))
    (a' b' : T₂) :
    𝟙 (CenterQuotient.of FZ₂ adj₂ a' ⟶[V] CenterQuotient.of FZ₂ adj₂ b') ≫
      ePostComp (V := V) (CenterQuotient.of FZ₂ adj₂ a')
        (qHomToV FZ₂ adj₂ (E.counitIso.inv.app b')) =
    (qMapHom adj₂ adj₁ E.symm α' a' b' ≫
        qMapHom adj₁ adj₂ E α (E.symm.functor.obj a') (E.symm.functor.obj b')) ≫
      ePreComp (V := V) (qHomToV FZ₂ adj₂ (E.counitIso.inv.app a'))
        (CenterQuotient.of FZ₂ adj₂ (E.functor.obj (E.inverse.obj b'))) := by
  let u := CenterQuotient.of FZ₂ adj₂ a' ⟶[V] CenterQuotient.of FZ₂ adj₂ b'
  apply qMateSymm_injective FZ₂ adj₂
  dsimp only [Functor.id_obj, Functor.comp_obj]
  rw [qMateSymm_comp_ePostComp, qMateSymm_id,
    qMateSymm_comp_ePreComp, qMateSymm_comp_qMapHom, qMateSymm_qMapHom,
    E.functor.map_comp, E.functor.map_comp]
  dsimp only [Equivalence.symm_functor]
  let α'u : (centerForgetComp FZ₁).obj u ⟶
      E.inverse.obj ((centerForgetComp FZ₂).obj u) := alphaInvF E.symm α' u
  have hμ : (E.functor.obj (E.inverse.obj a') ◁ E.functor.map α'u) ≫
      μ E.functor (E.inverse.obj a')
        (E.inverse.obj ((centerForgetComp FZ₂).obj u)) =
    μ E.functor (E.inverse.obj a') ((centerForgetComp FZ₁).obj u) ≫
      E.functor.map (E.inverse.obj a' ◁ α'u) := by
    rw [← id_tensorHom _, ← E.functor.map_id _, μ_natural E.functor, id_tensorHom]
  let ca : a' ⟶ E.functor.obj (E.inverse.obj a') := E.counitIso.inv.app a'
  let cu : (centerForgetComp FZ₂).obj u ⟶
      E.functor.obj (E.inverse.obj ((centerForgetComp FZ₂).obj u)) :=
    E.counitIso.inv.app ((centerForgetComp FZ₂).obj u)
  rw [← reassoc_of% hμ, ← whiskerLeft_comp_assoc, hα_inv_comp u]
  -- Rewrite counit-inverse components as local abbreviations `ca` and `cu`.
  change qCounit FZ₂ adj₂ a' b' ≫ E.counitIso.inv.app b' =
    (ca ▷ (centerForgetComp FZ₂).obj u) ≫
    (E.functor.obj (E.inverse.obj a') ◁ cu) ≫ _
  rw [← tensorHom_def_assoc ca cu]
  have hcM : (E.counitIso.inv.app a' ⊗ₘ
        E.counitIso.inv.app ((centerForgetComp FZ₂).obj u)) ≫
      μ E.functor (E.inverse.obj a')
        (E.inverse.obj ((centerForgetComp FZ₂).obj u)) ≫
      E.functor.map (μ E.inverse a' ((centerForgetComp FZ₂).obj u)) =
    E.counitIso.inv.app (a' ⊗ (centerForgetComp FZ₂).obj u) := by
    rw [← cancel_mono (E.counitIso.hom.app _), Category.assoc, Category.assoc,
      Iso.inv_hom_id_app,
      E.functor_map_μ_inverse_comp_counitIso_hom_app_tensor a' _,
      μ_δ_assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id_app,
      Iso.inv_hom_id_app, id_tensorHom_id]
    rfl
  rw [reassoc_of% hcM]
  exact E.counitIso.inv.naturality (qCounit FZ₂ adj₂ a' b')

/-- Reverse well-definedness: a strong monoidal equivalence `E : T₁ ≌ T₂` and an oplax monoidal
natural isomorphism `α : FZ₁ ⋙ DrinfeldCenter.map E ≅ FZ₂` induce a `V`-monoidal equivalence
`VMonoidalEquivalence V (CenterQuotient FZ₁ adj₁) (CenterQuotient FZ₂ adj₂)`. -/
noncomputable def centerQuotientEquiv (E : T₁ ≌ T₂) [E.functor.Monoidal]
    (α : FZ₁ ⋙ DrinfeldCenter.map E ≅ FZ₂) [IsOplaxMonoidalNatTrans α.hom] :
    VMonoidalEquivalence V (CenterQuotient FZ₁ adj₁) (CenterQuotient FZ₂ adj₂) := by
  letI : E.inverse.Monoidal := E.inverseMonoidal
  let α' : FZ₂ ⋙ DrinfeldCenter.map E.symm ≅ FZ₁ :=
    (Functor.isoWhiskerRight α.symm (DrinfeldCenter.map E.symm)) ≪≫
      Functor.associator FZ₁ (DrinfeldCenter.map E) (DrinfeldCenter.map E.symm) ≪≫
      Functor.isoWhiskerLeft FZ₁ (DrinfeldCenter.mapSymmCompIso E) ≪≫
      FZ₁.rightUnitor
  haveI : IsOplaxMonoidalNatTrans α.inv := isOplaxMonoidalNatTrans_inv α
  haveI : IsOplaxMonoidalNatTrans
      (Functor.isoWhiskerRight α.symm (DrinfeldCenter.map E.symm)).hom :=
    isOplaxMonoidalNatTrans_whiskerRight α.inv (DrinfeldCenter.map E.symm)
  haveI : IsOplaxMonoidalNatTrans
      (Functor.associator FZ₁ (DrinfeldCenter.map E) (DrinfeldCenter.map E.symm)).hom :=
    isOplaxMonoidalNatTrans_associator_hom FZ₁ (DrinfeldCenter.map E) (DrinfeldCenter.map E.symm)
  haveI : IsOplaxMonoidalNatTrans (DrinfeldCenter.mapSymmCompIso E).hom :=
    DrinfeldCenter.map_symm_comp_iso_isOplax E
  haveI : IsOplaxMonoidalNatTrans
      (Functor.isoWhiskerLeft FZ₁ (DrinfeldCenter.mapSymmCompIso E)).hom :=
    isOplaxMonoidalNatTrans_whiskerLeft FZ₁ (DrinfeldCenter.mapSymmCompIso E).hom
  haveI : IsOplaxMonoidalNatTrans FZ₁.rightUnitor.hom :=
    isOplaxMonoidalNatTrans_rightUnitor_hom FZ₁
  haveI : IsOplaxMonoidalNatTrans α'.hom := by
    dsimp only [α', Iso.trans_hom]
    infer_instance
  let F := centerQuotientMap adj₁ adj₂ E α
  let G := centerQuotientMap adj₂ adj₁ E.symm α'
  have hα'_inv_comp : ∀ v : V,
      alphaInvF E.symm α' v ≫ E.inverse.map (alphaInvF E α v) =
        E.unitIso.hom.app ((centerForgetComp FZ₁).obj v) := by
    intro v
    have hα'_hom : alphaHomF E.symm α' v =
        E.inverse.map (alphaInvF E α v) ≫ E.unitIso.inv.app ((centerForgetComp FZ₁).obj v) := by
      -- Unfold `α'.hom.app v` along the composition of natural isomorphisms.
      change ((DrinfeldCenter.map E.symm).map (α.inv.app v) ≫
          𝟙 _ ≫ (DrinfeldCenter.mapSymmCompIso E).hom.app (FZ₁.obj v) ≫ 𝟙 _).homF = _
      simp only [Category.id_comp, Category.comp_id, DrinfeldCenter.Hom.homF_comp,
        DrinfeldCenter.map_map_homF, DrinfeldCenter.map_symm_comp_iso_hom_app_homF]
      rfl
    have h2 := congrArg (fun f => alphaInvF E.symm α' v ≫ f ≫
        E.unitIso.hom.app ((centerForgetComp FZ₁).obj v)) hα'_hom
    rw [← Category.assoc, alphaInvF_comp_homF E.symm α' v, Category.id_comp, Category.assoc,
      Iso.inv_hom_id_app] at h2
    simp only [Functor.comp_obj, Category.comp_id] at h2
    exact h2.symm
  have hα_inv_comp : ∀ v : V,
      alphaInvF E α v ≫ E.functor.map (alphaInvF E.symm α' v) =
        E.counitIso.inv.app ((centerForgetComp FZ₂).obj v) := by
    intro v
    have h1 := congrArg E.functor.map (hα'_inv_comp v)
    dsimp only [Equivalence.symm_functor] at h1
    rw [E.functor.map_comp] at h1
    have htri : E.functor.map (E.unitIso.hom.app ((centerForgetComp FZ₁).obj v)) =
        E.counitIso.inv.app (E.functor.obj ((centerForgetComp FZ₁).obj v)) := by
      rw [← cancel_mono (E.counitIso.hom.app _), Iso.inv_hom_id_app]
      exact E.functor_unitIso_comp _
    rw [htri] at h1
    have hnat : alphaInvF E α v ≫
          E.counitIso.inv.app (E.functor.obj ((centerForgetComp FZ₁).obj v)) =
        E.counitIso.inv.app ((centerForgetComp FZ₂).obj v) ≫
          E.functor.map (E.inverse.map (alphaInvF E α v)) :=
      E.counitIso.inv.naturality (alphaInvF E α v)
    let f' : E.inverse.obj (E.functor.obj ((centerForgetComp FZ₁).obj v)) ⟶
        E.inverse.obj ((centerForgetComp FZ₂).obj v) :=
      E.inverse.map (alphaHomF E α v)
    let g' : (centerForgetComp FZ₁).obj v ⟶
        E.inverse.obj ((centerForgetComp FZ₂).obj v) :=
      alphaInvF E.symm α' v
    have h1' : E.functor.map g' ≫ E.functor.map (E.inverse.map (alphaInvF E α v)) =
        E.counitIso.inv.app (E.functor.obj ((centerForgetComp FZ₁).obj v)) := h1
    have h2 := congrArg (fun f => alphaInvF E α v ≫ f ≫ E.functor.map f') h1'
    have hinv : E.functor.map (E.inverse.map (alphaInvF E α v)) ≫ E.functor.map f' =
        𝟙 (E.functor.obj (E.inverse.obj ((centerForgetComp FZ₂).obj v))) := by
      rw [← E.functor.map_comp, ← E.inverse.map_comp, alphaInvF_comp_homF E α v,
        E.inverse.map_id, E.functor.map_id]
    rw [Category.assoc, hinv, Category.comp_id, ← Category.assoc (alphaInvF E α v), hnat,
      Category.assoc, hinv] at h2
    simp only [Functor.comp_obj, Category.comp_id] at h2
    exact h2
  exact
    { functor := F
      inverse := G
      unitIso :=
        { toVNatIso :=
            { hom :=
                { app := fun a =>
                    qHomToV FZ₁ adj₁ (E.unitIso.hom.app (CenterQuotient.to FZ₁ adj₁ a))
                  naturality := fun a b =>
                    centerQuotientEquiv_unit_hom_nat adj₁ adj₂ E α α' hα'_inv_comp
                      (CenterQuotient.to FZ₁ adj₁ a) (CenterQuotient.to FZ₁ adj₁ b) }
              inv :=
                { app := fun a =>
                    qHomToV FZ₁ adj₁ (E.unitIso.inv.app (CenterQuotient.to FZ₁ adj₁ a))
                  naturality := fun a b =>
                    centerQuotientEquiv_unit_inv_nat adj₁ adj₂ E α α' hα'_inv_comp
                      (CenterQuotient.to FZ₁ adj₁ a) (CenterQuotient.to FZ₁ adj₁ b) }
              hom_inv_id := by
                ext a
                let a' := CenterQuotient.to FZ₁ adj₁ a
                exact (qHomToV_comp FZ₁ adj₁ (E.unitIso.hom.app a')
                  (E.unitIso.inv.app a')).trans (by rw [Iso.hom_inv_id_app, qHomToV_id]; rfl)
              inv_hom_id := by
                ext a
                let a' := CenterQuotient.to FZ₁ adj₁ a
                exact (qHomToV_comp FZ₁ adj₁ (E.unitIso.inv.app a')
                  (E.unitIso.hom.app a')).trans (by rw [Iso.inv_hom_id_app, qHomToV_id]; rfl) }
          vUnit := by
            have hmap := centerQuotientMap_forget_map adj₂ adj₁ E.symm α' (η E.functor)
            have hgoal : qForgetHom FZ₁ adj₁ (E.unitIso.hom.app (𝟙_ T₁)) ≫
                  qForgetHom FZ₁ adj₁ (E.inverse.map (η E.functor)) ≫
                  qForgetHom FZ₁ adj₁ (η E.inverse) =
                qForgetHom FZ₁ adj₁ (𝟙 (𝟙_ T₁)) := by
              rw [← qForgetHom_comp, ← qForgetHom_comp]
              congr 1
              rw [← E.ε_comp_map_ε, Category.assoc, ← E.inverse.map_comp_assoc, ε_η,
                E.inverse.map_id, Category.id_comp, ε_η]
            exact (congrArg (fun g => qForgetHom FZ₁ adj₁ (E.unitIso.hom.app (𝟙_ T₁)) ≫ g ≫ _)
              hmap).trans (hgoal.trans (qForgetHom_id FZ₁ adj₁ (𝟙_ T₁)))
          vTensor := fun a b => by
            let a' := CenterQuotient.to FZ₁ adj₁ a
            let b' := CenterQuotient.to FZ₁ adj₁ b
            have hmap := centerQuotientMap_forget_map adj₂ adj₁ E.symm α' (δ E.functor a' b')
            have ht := qForgetHom_tensorHom adj₁ (E.unitIso.hom.app a') (E.unitIso.hom.app b')
            have hgoal : qForgetHom FZ₁ adj₁ (E.unitIso.hom.app (a' ⊗ b')) ≫
                  qForgetHom FZ₁ adj₁ (E.inverse.map (δ E.functor a' b')) ≫
                  qForgetHom FZ₁ adj₁ (δ E.inverse (E.functor.obj a') (E.functor.obj b')) =
                qForgetHom FZ₁ adj₁ (E.unitIso.hom.app a' ⊗ₘ E.unitIso.hom.app b') := by
              rw [← qForgetHom_comp, ← qForgetHom_comp]
              congr 1
              rw [E.unitIso_hom_app_tensor_comp_inverse_map_δ_functor_assoc a' b', μ_δ,
                Category.comp_id]
            exact (congrArg (fun g => qForgetHom FZ₁ adj₁ (E.unitIso.hom.app (a' ⊗ b')) ≫ g ≫ _)
              hmap).trans (hgoal.trans (ht.symm.trans (Category.id_comp _).symm)) }
      counitIso :=
        { toVNatIso :=
            { hom :=
                { app := fun b =>
                    qHomToV FZ₂ adj₂ (E.counitIso.hom.app (CenterQuotient.to FZ₂ adj₂ b))
                  naturality := fun a b =>
                    centerQuotientEquiv_counit_hom_nat adj₁ adj₂ E α α' hα_inv_comp
                      (CenterQuotient.to FZ₂ adj₂ a) (CenterQuotient.to FZ₂ adj₂ b) }
              inv :=
                { app := fun b =>
                    qHomToV FZ₂ adj₂ (E.counitIso.inv.app (CenterQuotient.to FZ₂ adj₂ b))
                  naturality := fun a b =>
                    centerQuotientEquiv_counit_inv_nat adj₁ adj₂ E α α' hα_inv_comp
                      (CenterQuotient.to FZ₂ adj₂ a) (CenterQuotient.to FZ₂ adj₂ b) }
              hom_inv_id := by
                ext b
                let b' := CenterQuotient.to FZ₂ adj₂ b
                exact (qHomToV_comp FZ₂ adj₂ (E.counitIso.hom.app b')
                  (E.counitIso.inv.app b')).trans (by rw [Iso.hom_inv_id_app, qHomToV_id]; rfl)
              inv_hom_id := by
                ext b
                let b' := CenterQuotient.to FZ₂ adj₂ b
                exact (qHomToV_comp FZ₂ adj₂ (E.counitIso.inv.app b')
                  (E.counitIso.hom.app b')).trans (by rw [Iso.inv_hom_id_app, qHomToV_id]; rfl) }
          vUnit := by
            have hmap := centerQuotientMap_forget_map adj₁ adj₂ E α (η E.inverse)
            have hgoal : qForgetHom FZ₂ adj₂ (E.counitIso.hom.app (𝟙_ T₂)) =
                qForgetHom FZ₂ adj₂ (E.functor.map (η E.inverse)) ≫
                  qForgetHom FZ₂ adj₂ (η E.functor) := by
              rw [← qForgetHom_comp]
              congr 1
              rw [← cancel_epi (E.functor.map (ε E.inverse)),
                ← cancel_mono (ε E.functor), Category.assoc, Category.assoc, Category.assoc, η_ε,
                Category.comp_id, ← E.functor.map_comp, ε_η, E.functor.map_id]
              have hnat := E.counitIso.hom.naturality (ε E.functor)
              -- Unfold functor composition in `E.counitIso.hom.naturality (ε E.functor)`.
              change E.functor.map (E.inverse.map (ε E.functor)) ≫
                  E.counitIso.hom.app (E.functor.obj (𝟙_ T₁)) =
                E.counitIso.hom.app (𝟙_ T₂) ≫ ε E.functor at hnat
              rw [← hnat, ← E.functor.map_comp_assoc, E.ε_comp_map_ε, E.functor_unitIso_comp]
            exact (Category.comp_id _).trans (hgoal.trans
              (congrArg (· ≫ qForgetHom FZ₂ adj₂ (η E.functor)) hmap.symm))
          vTensor := fun a b => by
            let a' := CenterQuotient.to FZ₂ adj₂ a
            let b' := CenterQuotient.to FZ₂ adj₂ b
            have hmap := centerQuotientMap_forget_map adj₁ adj₂ E α (δ E.inverse a' b')
            have ht := qForgetHom_tensorHom adj₂ (E.counitIso.hom.app a') (E.counitIso.hom.app b')
            have hgoal : qForgetHom FZ₂ adj₂ (E.counitIso.hom.app (a' ⊗ b')) =
                (qForgetHom FZ₂ adj₂ (E.functor.map (δ E.inverse a' b')) ≫
                  qForgetHom FZ₂ adj₂ (δ E.functor (E.inverse.obj a') (E.inverse.obj b'))) ≫
                qForgetHom FZ₂ adj₂ (E.counitIso.hom.app a' ⊗ₘ E.counitIso.hom.app b') := by
              rw [← qForgetHom_comp, ← qForgetHom_comp]
              congr 1
              rw [← cancel_epi (E.functor.map (μ E.inverse a' b')),
                E.functor_map_μ_inverse_comp_counitIso_hom_app_tensor a' b',
                ← Category.assoc, ← E.functor.map_comp_assoc, μ_δ, E.functor.map_id,
                Category.id_comp]
            exact (Category.comp_id _).trans (hgoal.trans
              ((congrArg (fun g => (g ≫ _) ≫ _) hmap.symm).trans
                (congrArg (_ ≫ ·) ht.symm))) } }

end ReverseFunctoriality

end Papers.arxiv_1809_09782
