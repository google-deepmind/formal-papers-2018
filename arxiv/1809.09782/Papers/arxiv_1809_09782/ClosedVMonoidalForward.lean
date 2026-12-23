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

public import Papers.arxiv_1809_09782.ClosedVMonoidalAdj
public import PaperLib.CategoryTheory.Monoidal.HopfMonad.Basic

import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Forward Direction for Centrally Closed `V`-Monoidal Categories (Sections 6.3–6.4)

Given a centrally closed `V`-monoidal category `C` (`IsCentralClosedVMonoidal V C`) and a left
adjoint `F ⊣ repFunctor V C (vUnit V)`, this module formalizes:
- The canonical right half-braiding `centerHalfBraiding v a : a ⊗ F(v) ≅ F(v) ⊗ a`
- The lifted functor `centerLiftFunctor : V ⥤ DrinfeldCenter (ForgetEnrichment V C)`
- Remark 6.13 (`vMonoidal_oplaxAssoc_eq_whiskerLeft_delta`)
- The strongly unital braided oplax monoidal structure on `centerLiftFunctor`
  (`Functor.OplaxMonoidal`, `IsIso (OplaxMonoidal.η ...)`, and `Functor.OplaxBraided`).
-/

public section

namespace Papers.arxiv_1809_09782

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open CategoryTheory.BraidedCategory CategoryTheory.Functor.OplaxMonoidal

universe vV uV uC

section CentralClosed

variable (V : Type uV) [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V]
variable (C : Type uC) [EnrichedCategory V C] [VMonoidalCategory V C]

/-- Central closedness, the extra hypothesis of the corrected Theorem 1.1: `C` is closed
(Definition 6.6), and for every left adjoint `F ⊣ R_{1_C}` the canonical morphisms
`e_{a, F(v)} : a F(v) → F(v) a` of Section 6.4 (the mates of `η_v ≫ (- ⊗ a)_{1_C → F(v)}`) are
invertible. Equivalently, each `V`-functor `- ⊗ a` preserves the copowers `1_C ◁ v`.

The invertibility condition quantifies over left adjoints, so it holds vacuously when `R_{1_C}`
has none; Theorem 1.1 separately requires one to exist (`ClosedOplaxVMonoidalData.hasLeftAdj`).
Biclosed (in particular rigid) `V`-monoidal categories are centrally closed
(`IsBiclosedVMonoidal.isCentralClosed`), but one-sided closedness alone does not suffice
(`mono3_not_isCentralClosedVMonoidal`). -/
structure IsCentralClosedVMonoidal : Prop where
  /-- `C` is closed: every `a ⊗ -` has a right `V`-adjoint. -/
  left : IsClosedVMonoidal V C
  /-- The canonical half-braidings `e_{a, F(v)}` are invertible. -/
  isIso_halfBraiding : ∀ (F : V ⥤ ForgetEnrichment V C)
    (adj1 : F ⊣ repFunctor V C (VMonoidalCategory.vUnit V)) (a : C) (v : V),
    IsIso (((closedAdjL adj1 a (left a).choose_spec.some).homEquiv v
      (F.obj v ⊗ ForgetEnrichment.of V a)).symm (rUnit adj1 a v))

variable {V C} in
/-- The invertibility of the canonical half-braiding does not depend on the choice of left
adjoint `F ⊣ R_{1_C}`: transporting along `F ≅ F'` conjugates `e_{a, F(v)}` into
`e_{a, F'(v)}`. -/
theorem halfBraidingMate_isIso_transport (hcl : IsClosedVMonoidal V C)
    {F F' : V ⥤ ForgetEnrichment V C} (adj1 : F ⊣ repFunctor V C (VMonoidalCategory.vUnit V))
    (adj1' : F' ⊣ repFunctor V C (VMonoidalCategory.vUnit V)) (a : C) (v : V)
    (h : IsIso (((closedAdjL adj1 a (hcl a).choose_spec.some).homEquiv v
      (F.obj v ⊗ ForgetEnrichment.of V a)).symm (rUnit adj1 a v))) :
    IsIso (((closedAdjL adj1' a (hcl a).choose_spec.some).homEquiv v
      (F'.obj v ⊗ ForgetEnrichment.of V a)).symm (rUnit adj1' a v)) := by
  let hL := (hcl a).choose_spec.some
  let L := closedAdjL adj1 a hL
  let L' := closedAdjL adj1' a hL
  let A := ForgetEnrichment.of V a
  let φ := adj1.leftAdjointUniq adj1'
  let e := (L.homEquiv v (F.obj v ⊗ A)).symm (rUnit adj1 a v)
  let e' := (L'.homEquiv v (F'.obj v ⊗ A)).symm (rUnit adj1' a v)
  have hφ : adj1.homEquiv v (ForgetEnrichment.of V (ForgetEnrichment.to V (F'.obj v)))
      (φ.hom.app v) = adj1Unit adj1' v :=
    (adj1.homEquiv_unit _ _ _).trans (Adjunction.unit_leftAdjointUniq_hom_app adj1 adj1' v)
  have hR : L.homEquiv v (F.obj v ⊗ A) e ≫ (repFunctor V C a).map (φ.hom.app v ▷ A) =
      rUnit adj1' a v := by
    have h2 : L.homEquiv v (F.obj v ⊗ A) e = rUnit adj1 a v := Equiv.apply_symm_apply _ _
    have h3 := rUnit_comp_whiskerRight adj1 a (b := ForgetEnrichment.to V (F'.obj v))
      (φ.hom.app v)
    rw [hφ] at h3
    rw [h2]
    exact h3
  have h5 : L.homEquiv v (A ⊗ F'.obj v) (A ◁ φ.hom.app v) = L'.unit.app v := by
    have h := closed_adjL_homEquiv_whiskerLeft adj1 a hL (b := ForgetEnrichment.to V (F'.obj v))
      (φ.hom.app v)
    rw [hφ] at h
    exact h.trans (closed_adjL_unit_eq adj1' a hL v).symm
  have key : (A ◁ φ.hom.app v) ≫ e' = e ≫ (φ.hom.app v ▷ A) := by
    apply (L.homEquiv v (F'.obj v ⊗ A)).injective
    refine (L.homEquiv_naturality_right _ _).trans ?_
    rw [h5]
    refine ((L'.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)).trans ?_
    exact hR.symm.trans (L.homEquiv_naturality_right _ _).symm
  have : IsIso e := h
  have : IsIso ((A ◁ φ.hom.app v) ≫ e') := by rw [key]; infer_instance
  exact IsIso.of_isIso_comp_left (A ◁ φ.hom.app v) e'

variable {V C} in
/-- To check central closedness of a closed `C` it suffices to check invertibility of the
canonical half-braidings for one left adjoint `F ⊣ R_{1_C}`. -/
theorem IsCentralClosedVMonoidal.of_adj (hcl : IsClosedVMonoidal V C)
    {F₀ : V ⥤ ForgetEnrichment V C} (adj₀ : F₀ ⊣ repFunctor V C (VMonoidalCategory.vUnit V))
    (h : ∀ (a : C) (v : V), IsIso (((closedAdjL adj₀ a (hcl a).choose_spec.some).homEquiv v
      (F₀.obj v ⊗ ForgetEnrichment.of V a)).symm (rUnit adj₀ a v))) :
    IsCentralClosedVMonoidal V C where
  left := hcl
  isIso_halfBraiding _ adj1 a v := halfBraidingMate_isIso_transport hcl adj₀ adj1 a v (h a v)

variable {V C} in
/-- Biclosed `V`-monoidal categories are centrally closed: the canonical half-braiding is the
comparison isomorphism between the two left adjoints `F ⋙ tensorLeft a` and `F ⋙ tensorRight a`
of `repFunctor V C a`. A biclosed `C` satisfies the hypotheses of the corrected Theorem 1.1 when
in addition `R_{1_C}` has a left adjoint (`ClosedOplaxVMonoidalData.hasLeftAdj`). -/
theorem IsBiclosedVMonoidal.isCentralClosed (h : IsBiclosedVMonoidal V C) :
    IsCentralClosedVMonoidal V C where
  left := h.left
  isIso_halfBraiding F adj1 a v := by
    let adjL := closedAdjL adj1 a (h.left a).choose_spec.some
    let adjR := rightClosedAdjR adj1 a (h.right a).choose_spec.some
    have he : (adjL.homEquiv v (F.obj v ⊗ ForgetEnrichment.of V a)).symm (rUnit adj1 a v) =
        (adjL.leftAdjointUniq adjR).hom.app v := by
      apply (adjL.homEquiv v (F.obj v ⊗ ForgetEnrichment.of V a)).injective
      refine (Equiv.apply_symm_apply _ _).trans ?_
      rw [Adjunction.homEquiv_unit, Adjunction.unit_leftAdjointUniq_hom_app]
      exact (rightClosed_adjR_unit_eq adj1 a (h.right a).choose_spec.some v).symm
    change IsIso ((adjL.homEquiv v (F.obj v ⊗ ForgetEnrichment.of V a)).symm (rUnit adj1 a v))
    rw [he]
    infer_instance

variable {V C} in
/-- Rigid `V`-monoidal categories are centrally closed (they are biclosed). A rigid `C` satisfies
the hypotheses of the corrected Theorem 1.1 when in addition `R_{1_C}` has a left adjoint
(`ClosedOplaxVMonoidalData.hasLeftAdj`). -/
theorem rigid_isCentralClosedVMonoidal [RigidCategory (ForgetEnrichment V C)] :
    IsCentralClosedVMonoidal V C :=
  rigid_isBiclosedVMonoidal.isCentralClosed

end CentralClosed

section CenterLift

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [BraidedCategory V]
variable {C : Type uC} [EnrichedCategory V C] [VMonoidalCategory V C]
variable (hbi : IsCentralClosedVMonoidal V C)
variable {F : V ⥤ ForgetEnrichment V C} (adj1 : F ⊣ repFunctor V C (VMonoidalCategory.vUnit V))

/-- Chosen left-closed `V`-adjunction for `a : C`. -/
noncomputable def biclosedHL (a : C) :
    VAdjunction (vTensorLeft V a) (hbi.left a).choose :=
  (hbi.left a).choose_spec.some

/-- Chosen left-closed adjunction `F ⋙ tensorLeft a ⊣ repFunctor V C a`. -/
noncomputable def biclosedAdjL (a : C) :
    F ⋙ tensorLeft (ForgetEnrichment.of V a) ⊣ repFunctor V C a :=
  closedAdjL adj1 a (biclosedHL hbi a)

/-- Typed unit of `biclosedAdjL`. -/
@[expose]
noncomputable def bAdjLUnit (a : C) (v : V) :
    v ⟶ (a ⟶[V] VMonoidalCategory.vTensorObj V a (ForgetEnrichment.to V (F.obj v))) :=
  adjLUnit adj1 a (biclosedHL hbi a) v

lemma biclosed_adjL_unit_app (a : C) (v : V) :
    (biclosedAdjL hbi adj1 a).unit.app v = bAdjLUnit hbi adj1 a v := by rfl

/-- The right-hand unit formula `rUnit` (the mate of `e_{a, F(v)}`), with the same arguments as
`bAdjLUnit`. -/
@[expose]
noncomputable def bAdjRUnit (a : C) (v : V) :
    v ⟶ (a ⟶[V] VMonoidalCategory.vTensorObj V (ForgetEnrichment.to V (F.obj v)) a) :=
  rUnit adj1 a v

/-- Typed mate under `adj1 : F ⊣ repFunctor V C (vUnit V)`. -/
@[expose]
noncomputable def adj1Mate {v : V} {b : ForgetEnrichment V C} (g : F.obj v ⟶ b) :
    v ⟶ (VMonoidalCategory.vUnit V ⟶[V] ForgetEnrichment.to V b) :=
  adj1.homEquiv v b g

private lemma adj1Mate_id (v : V) :
    adj1Mate adj1 (𝟙 (F.obj v)) = adj1Unit adj1 v := by
  have h : adj1.homEquiv v (F.obj v) (𝟙 (F.obj v)) = adj1.unit.app v := by
    rw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  exact h

private lemma adj1Mate_map {u₁ u₂ : V} (f : u₁ ⟶ u₂) :
    adj1Mate adj1 (F.map f) = f ≫ adj1Unit adj1 u₂ := by
  have h := Adjunction.homEquiv_naturality_left adj1 f (𝟙 (F.obj u₂))
  rw [Category.comp_id] at h
  exact h.trans (congrArg (f ≫ ·) (adj1Mate_id adj1 u₂))

/-- The canonical right half-braiding `e_{a, F(v)} : a ⊗ F(v) ≅ F(v) ⊗ a` of Section 6.4: the
mate of `bAdjRUnit` under `biclosedAdjL`, invertible by hypothesis. -/
noncomputable def centerHalfBraiding (v : V) (a : ForgetEnrichment V C) :
    a ⊗ F.obj v ≅ F.obj v ⊗ a :=
  @asIso _ _ _ _ (((biclosedAdjL hbi adj1 (ForgetEnrichment.to V a)).homEquiv v
      (F.obj v ⊗ a)).symm (bAdjRUnit adj1 (ForgetEnrichment.to V a) v))
    (hbi.isIso_halfBraiding F adj1 (ForgetEnrichment.to V a) v)

lemma centerHalfBraiding_hom_eq (v : V) (a : ForgetEnrichment V C) :
    (centerHalfBraiding hbi adj1 v a).hom =
      ((closedAdjL adj1 (ForgetEnrichment.to V a)
        (biclosedHL hbi (ForgetEnrichment.to V a))).homEquiv v (F.obj v ⊗ a)).symm
        (rUnit adj1 (ForgetEnrichment.to V a) v) := by
  rfl

lemma centerHalfBraiding_hom_mate (v : V) (a : ForgetEnrichment V C) :
    bAdjLUnit hbi adj1 (ForgetEnrichment.to V a) v ≫
      ePostComp (V := V) (ForgetEnrichment.to V a)
        (homToOf
          (a := VMonoidalCategory.vTensorObj V (ForgetEnrichment.to V a)
            (ForgetEnrichment.to V (F.obj v)))
          (b := VMonoidalCategory.vTensorObj V (ForgetEnrichment.to V (F.obj v))
            (ForgetEnrichment.to V a))
          (centerHalfBraiding hbi adj1 v a).hom) =
      bAdjRUnit adj1 (ForgetEnrichment.to V a) v := by
  have h := (biclosedAdjL hbi adj1 (ForgetEnrichment.to V a)).homEquiv_unit v
    (F.obj v ⊗ a) (centerHalfBraiding hbi adj1 v a).hom
  exact h.symm.trans (Equiv.apply_symm_apply _ _)

/-- Naturality of `e_{a, F(v)}` in `v`. -/
lemma centerHalfBraiding_naturality_left {u v : V} (f : u ⟶ v) (a : ForgetEnrichment V C) :
    (a ◁ F.map f) ≫ (centerHalfBraiding hbi adj1 v a).hom =
      (centerHalfBraiding hbi adj1 u a).hom ≫ (F.map f ▷ a) := by
  let a' := ForgetEnrichment.to V a
  apply ((biclosedAdjL hbi adj1 a').homEquiv u (F.obj v ⊗ a)).injective
  have hl := (biclosedAdjL hbi adj1 a').homEquiv_naturality_left f
    (centerHalfBraiding hbi adj1 v a).hom
  change ((biclosedAdjL hbi adj1 a').homEquiv u (F.obj v ⊗ a))
    ((a ◁ F.map f) ≫ (centerHalfBraiding hbi adj1 v a).hom) = _ at hl
  rw [hl, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp]
  change f ≫ (bAdjLUnit hbi adj1 a' v ≫ ePostComp (V := V) a'
      (homToOf (centerHalfBraiding hbi adj1 v a).hom)) =
    bAdjLUnit hbi adj1 a' u ≫ (ePostComp (V := V) a'
      (homToOf (centerHalfBraiding hbi adj1 u a).hom) ≫
      ePostComp (V := V) a' (homToOf (F.map f ▷ a)))
  rw [centerHalfBraiding_hom_mate, ← Category.assoc (bAdjLUnit hbi adj1 a' u),
    centerHalfBraiding_hom_mate]
  change f ≫ rUnit adj1 a' v = rUnit adj1 a' u ≫
    ePostComp (V := V) a' (homToOf (F.map f ▷ ForgetEnrichment.of V a'))
  rw [rUnit_comp_whiskerRight adj1 a' (F.map f)]
  change f ≫ rUnit adj1 a' v = adj1Mate adj1 (F.map f) ≫ _
  rw [adj1Mate_map]
  exact (Category.assoc _ _ _).symm

lemma centerHalfBraiding_naturality (v : V) {a b : ForgetEnrichment V C} (f : a ⟶ b) :
    (f ▷ F.obj v) ≫ (centerHalfBraiding hbi adj1 v b).hom =
      (centerHalfBraiding hbi adj1 v a).hom ≫ (F.obj v ◁ f) := by
  let a' := ForgetEnrichment.to V a
  let b' := ForgetEnrichment.to V b
  let fv := ForgetEnrichment.to V (F.obj v)
  let f' : ForgetEnrichment.of V a' ⟶ ForgetEnrichment.of V b' := f
  let fw : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a' fv) ⟶
      ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V b' fv) := f' ▷ F.obj v
  let wf : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V fv a') ⟶
      ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V fv b') := F.obj v ◁ f'
  let ea : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a' fv) ⟶
      ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V fv a') :=
    (centerHalfBraiding hbi adj1 v a).hom
  let eb : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V b' fv) ⟶
      ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V fv b') :=
    (centerHalfBraiding hbi adj1 v b).hom
  apply ((biclosedAdjL hbi adj1 a').homEquiv v (F.obj v ⊗ b)).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  -- Unfold closed-adjunction `adjLUnit`/`adjRUnit` data.
  change bAdjLUnit hbi adj1 a' v ≫ ePostComp (V := V) a' (homToOf (fw ≫ eb)) =
    bAdjLUnit hbi adj1 a' v ≫ ePostComp (V := V) a' (homToOf (ea ≫ wf))
  rw [← ePostComp_homToOf_comp, ← ePostComp_homToOf_comp,
    ← Category.assoc (bAdjLUnit hbi adj1 a' v)]
  have hLnat : bAdjLUnit hbi adj1 a' v ≫ ePostComp (V := V) a' (homToOf fw) =
      bAdjLUnit hbi adj1 b' v ≫ ePreComp (V := V) (homToOf f')
        (VMonoidalCategory.vTensorObj V b' fv) :=
    closed_adjL_unit_comp_whiskerRight adj1 (biclosedHL hbi a') (biclosedHL hbi b') f' v
  have hRnat : bAdjRUnit adj1 a' v ≫ ePostComp (V := V) a' (homToOf wf) =
      bAdjRUnit adj1 b' v ≫ ePreComp (V := V) (homToOf f')
        (VMonoidalCategory.vTensorObj V fv b') :=
    rUnit_comp_whiskerLeft adj1 f' v
  rw [hLnat, Category.assoc, ePreComp_ePostComp, ← Category.assoc (bAdjLUnit hbi adj1 b' v),
    centerHalfBraiding_hom_mate hbi adj1 v b,
    ← Category.assoc (bAdjLUnit hbi adj1 a' v),
    centerHalfBraiding_hom_mate hbi adj1 v a]
  exact hRnat.symm

lemma centerHalfBraiding_monoidal (v : V) (a b : ForgetEnrichment V C) :
    (centerHalfBraiding hbi adj1 v (a ⊗ b)).hom =
      (α_ a b (F.obj v)).hom ≫ (a ◁ (centerHalfBraiding hbi adj1 v b).hom) ≫
        (α_ a (F.obj v) b).inv ≫ ((centerHalfBraiding hbi adj1 v a).hom ▷ b) ≫
        (α_ (F.obj v) a b).hom := by
  let a' := ForgetEnrichment.to V a
  let b' := ForgetEnrichment.to V b
  let ab' := VMonoidalCategory.vTensorObj V a' b'
  let fv := ForgetEnrichment.to V (F.obj v)
  let ea : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a' fv) ⟶
      ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V fv a') :=
    (centerHalfBraiding hbi adj1 v a).hom
  let eb : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V b' fv) ⟶
      ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V fv b') :=
    (centerHalfBraiding hbi adj1 v b).hom
  let aeb : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a'
        (VMonoidalCategory.vTensorObj V b' fv)) ⟶
      ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a'
        (VMonoidalCategory.vTensorObj V fv b')) :=
    ForgetEnrichment.of V a' ◁ eb
  let eab : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V
        (VMonoidalCategory.vTensorObj V a' fv) b') ⟶
      ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V
        (VMonoidalCategory.vTensorObj V fv a') b') :=
    ea ▷ ForgetEnrichment.of V b'
  apply ((biclosedAdjL hbi adj1 ab').homEquiv v (F.obj v ⊗ (a ⊗ b))).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  change bAdjLUnit hbi adj1 ab' v ≫ -- unfold closed-adjunction unit
      ePostComp (V := V) ab'
        (homToOf (a := VMonoidalCategory.vTensorObj V ab' fv)
          (b := VMonoidalCategory.vTensorObj V fv ab')
          (centerHalfBraiding hbi adj1 v (a ⊗ b)).hom) =
    bAdjLUnit hbi adj1 ab' v ≫
      ePostComp (V := V) ab'
        (homToOf ((VMonoidalCategory.vAssociator (V := V) a' b' fv).hom ≫ aeb ≫
          (VMonoidalCategory.vAssociator (V := V) a' fv b').inv ≫ eab ≫
          (VMonoidalCategory.vAssociator (V := V) fv a' b').hom))
  have hmab : bAdjLUnit hbi adj1 ab' v ≫
      ePostComp (V := V) ab'
        (homToOf (a := VMonoidalCategory.vTensorObj V ab' fv)
          (b := VMonoidalCategory.vTensorObj V fv ab')
          (centerHalfBraiding hbi adj1 v (a ⊗ b)).hom) =
      bAdjRUnit adj1 ab' v :=
    centerHalfBraiding_hom_mate hbi adj1 v (a ⊗ b)
  rw [hmab, ← ePostComp_homToOf_comp, ← ePostComp_homToOf_comp, ← ePostComp_homToOf_comp,
    ← ePostComp_homToOf_comp]
  symm
  have hstep1 : vTensorLeftMap a' b' (VMonoidalCategory.vTensorObj V b' fv) ≫
      ePostComp (V := V) ab' (homToOf aeb) =
      ePostComp (V := V) b' (homToOf eb) ≫
        vTensorLeftMap a' b' (VMonoidalCategory.vTensorObj V fv b') := by
    rw [homToOf_whiskerLeft a' eb]
    have h0 := enrichedFunctor_ePostComp_map (vTensorLeft V a') (a := b') eb
    have h1 := homTo_enrichedFunctor_forget_map (vTensorLeft V a') eb
    rw [h1] at h0
    exact h0.symm
  have hstep2 : vTensorRightMap b' a' (VMonoidalCategory.vTensorObj V a' fv) ≫
      ePostComp (V := V) ab' (homToOf eab) =
      ePostComp (V := V) a' (homToOf ea) ≫
        vTensorRightMap b' a' (VMonoidalCategory.vTensorObj V fv a') := by
    rw [homToOf_whiskerRight ea b']
    have h0 := enrichedFunctor_ePostComp_map (vTensorRight V b') (a := a') ea
    have h1 := homTo_enrichedFunctor_forget_map (vTensorRight V b') ea
    rw [h1] at h0
    exact h0.symm
  calc bAdjLUnit hbi adj1 ab' v ≫
        ePostComp (V := V) ab' (homToOf (VMonoidalCategory.vAssociator (V := V) a' b' fv).hom) ≫
        ePostComp (V := V) ab' (homToOf aeb) ≫
        ePostComp (V := V) ab' (homToOf (VMonoidalCategory.vAssociator (V := V) a' fv b').inv) ≫
        ePostComp (V := V) ab' (homToOf eab) ≫
        ePostComp (V := V) ab' (homToOf (VMonoidalCategory.vAssociator (V := V) fv a' b').hom)
      = bAdjLUnit hbi adj1 b' v ≫
        vTensorLeftMap a' b' (VMonoidalCategory.vTensorObj V b' fv) ≫
        ePostComp (V := V) ab' (homToOf aeb) ≫
        ePostComp (V := V) ab' (homToOf (VMonoidalCategory.vAssociator (V := V) a' fv b').inv) ≫
        ePostComp (V := V) ab' (homToOf eab) ≫
        ePostComp (V := V) ab' (homToOf (VMonoidalCategory.vAssociator (V := V) fv a' b').hom) := by
        rw [← Category.assoc (bAdjLUnit _ _ _ _)]
        have h1 : bAdjLUnit hbi adj1 ab' v ≫
            ePostComp (V := V) ab' (homToOf (VMonoidalCategory.vAssociator (V := V) a' b' fv).hom) =
            bAdjLUnit hbi adj1 b' v ≫
              vTensorLeftMap a' b' (VMonoidalCategory.vTensorObj V b' fv) :=
          closed_adjL_unit_tensor adj1 a' b' (biclosedHL hbi ab') (biclosedHL hbi b') v
        rw [h1]
        simp only [Category.assoc]
    _ = bAdjRUnit adj1 b' v ≫
        vTensorLeftMap a' b' (VMonoidalCategory.vTensorObj V fv b') ≫
        ePostComp (V := V) ab' (homToOf (VMonoidalCategory.vAssociator (V := V) a' fv b').inv) ≫
        ePostComp (V := V) ab' (homToOf eab) ≫
        ePostComp (V := V) ab' (homToOf (VMonoidalCategory.vAssociator (V := V) fv a' b').hom) := by
        rw [reassoc_of% hstep1, ← Category.assoc (bAdjLUnit _ _ _ _),
          centerHalfBraiding_hom_mate hbi adj1 v b]
    _ = bAdjLUnit hbi adj1 a' v ≫
        vTensorRightMap b' a' (VMonoidalCategory.vTensorObj V a' fv) ≫
        ePostComp (V := V) ab' (homToOf eab) ≫
        ePostComp (V := V) ab' (homToOf (VMonoidalCategory.vAssociator (V := V) fv a' b').hom) := by
        have h2 : bAdjRUnit adj1 b' v ≫
            vTensorLeftMap a' b' (VMonoidalCategory.vTensorObj V fv b') ≫
            ePostComp (V := V) ab' (homToOf (VMonoidalCategory.vAssociator (V := V) a' fv b').inv) =
            bAdjLUnit hbi adj1 a' v ≫
              vTensorRightMap b' a' (VMonoidalCategory.vTensorObj V a' fv) :=
          rUnit_to_closed_adjL_middle adj1 a' b' (biclosedHL hbi a') v
        rw [reassoc_of% h2]
    _ = bAdjRUnit adj1 a' v ≫
        vTensorRightMap b' a' (VMonoidalCategory.vTensorObj V fv a') ≫
        ePostComp (V := V) ab' (homToOf (VMonoidalCategory.vAssociator (V := V) fv a' b').hom) := by
        rw [reassoc_of% hstep2, ← Category.assoc (bAdjLUnit _ _ _ _),
          centerHalfBraiding_hom_mate hbi adj1 v a]
    _ = bAdjRUnit adj1 ab' v :=
        rUnit_tensor adj1 a' b' v

/-- The lifted functor `F^Z : V ⥤ DrinfeldCenter (ForgetEnrichment V C)`. -/
@[expose]
noncomputable def centerLiftFunctor : V ⥤ DrinfeldCenter (ForgetEnrichment V C) where
  obj v :=
    DrinfeldCenter.ofRightHalfBraiding (F.obj v) (centerHalfBraiding hbi adj1 v)
      (centerHalfBraiding_monoidal hbi adj1 v) (centerHalfBraiding_naturality hbi adj1 v)
  map f :=
    DrinfeldCenter.homOfRightHalfBraiding (F.map f) (fun a => by
      exact centerHalfBraiding_naturality_left hbi adj1 f a)
  map_id v := DrinfeldCenter.hom_ext_f (F.map_id v)
  map_comp f g := DrinfeldCenter.hom_ext_f (F.map_comp f g)

/-- The composite `centerLiftFunctor ⋙ DrinfeldCenter.forget` equals `F` on the nose. -/
noncomputable def centerLiftFunctorCompForget :
    centerLiftFunctor hbi adj1 ⋙ DrinfeldCenter.forget (ForgetEnrichment V C) ≅ F :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
    change F.map _ ≫ 𝟙 _ = 𝟙 _ ≫ F.map _ -- unfold definitional equality
    rw [Category.comp_id, Category.id_comp])

/-- Underlying counit isomorphism `F(1_V) ≅ 1_C` in `C^V`. -/
noncomputable def centerLiftEtaIso :
    F.obj (𝟙_ V) ≅ 𝟙_ (ForgetEnrichment V C) where
  hom := (adj1.homEquiv (𝟙_ V) (𝟙_ (ForgetEnrichment V C))).symm
    (eId V (VMonoidalCategory.vUnit V))
  inv := ForgetEnrichment.homOf V (adj1Unit adj1 (𝟙_ V))
  hom_inv_id := by
    let c1 := VMonoidalCategory.vUnit (V := V) (C := C)
    let f1 := ForgetEnrichment.to V (F.obj (𝟙_ V))
    let eH : ForgetEnrichment.of V f1 ⟶ ForgetEnrichment.of V c1 :=
      (adj1.homEquiv (𝟙_ V) (𝟙_ (ForgetEnrichment V C))).symm (eId V c1)
    let eI : ForgetEnrichment.of V c1 ⟶ ForgetEnrichment.of V f1 :=
      ForgetEnrichment.homOf V (adj1Unit adj1 (𝟙_ V))
    apply (adj1.homEquiv (𝟙_ V) (F.obj (𝟙_ V))).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    -- Unfold `adj1Unit`/`adj1Mate` adjunction definition.
    change adj1Unit adj1 (𝟙_ V) ≫ ePostComp (V := V) c1 (homToOf (eH ≫ eI)) =
      adj1Unit adj1 (𝟙_ V) ≫ ePostComp (V := V) c1 (homToOf (𝟙 (ForgetEnrichment.of V f1)))
    rw [ePostComp_homToOf_id, Category.comp_id, ← ePostComp_homToOf_comp, ← Category.assoc]
    have h1 : adj1Unit adj1 (𝟙_ V) ≫ ePostComp (V := V) c1 (homToOf eH) = eId V c1 := by
      have hm := Equiv.apply_symm_apply
        (adj1.homEquiv (𝟙_ V) (𝟙_ (ForgetEnrichment V C))) (eId V c1)
      rw [Adjunction.homEquiv_unit] at hm
      exact hm
    have h2 : homToOf eI = adj1Unit adj1 (𝟙_ V) := ForgetEnrichment.homTo_homOf V _
    rw [h1, h2, eId_comp_ePostComp]
  inv_hom_id := by
    let c1 := VMonoidalCategory.vUnit (V := V) (C := C)
    let f1 := ForgetEnrichment.to V (F.obj (𝟙_ V))
    let eH : ForgetEnrichment.of V f1 ⟶ ForgetEnrichment.of V c1 :=
      (adj1.homEquiv (𝟙_ V) (𝟙_ (ForgetEnrichment V C))).symm (eId V c1)
    let eI : ForgetEnrichment.of V c1 ⟶ ForgetEnrichment.of V f1 :=
      ForgetEnrichment.homOf V (adj1Unit adj1 (𝟙_ V))
    apply forgetEnrichment_hom_ext (V := V)
    -- Unfold `ForgetEnrichment` morphism definition.
    change homToOf (eI ≫ eH) = homToOf (𝟙 (ForgetEnrichment.of V c1))
    rw [homToOf_id, homToOf_comp]
    have h2 : homToOf eI = adj1Unit adj1 (𝟙_ V) := ForgetEnrichment.homTo_homOf V _
    have hlu : (λ_ (𝟙_ V)).inv = (ρ_ (𝟙_ V)).inv := by monoidal
    rw [h2, hlu, tensorHom_def, Category.assoc, ← Category.assoc (ρ_ (𝟙_ V)).inv,
      ← rightUnitor_inv_naturality, Category.assoc]
    have h1 : adj1Unit adj1 (𝟙_ V) ≫ ePostComp (V := V) c1 (homToOf eH) = eId V c1 := by
      have hm := Equiv.apply_symm_apply
        (adj1.homEquiv (𝟙_ V) (𝟙_ (ForgetEnrichment V C))) (eId V c1)
      rw [Adjunction.homEquiv_unit] at hm
      exact hm
    exact h1

lemma centerLift_etaIso_hom_mate :
    adj1Mate adj1 (centerLiftEtaIso adj1).hom = eId V (VMonoidalCategory.vUnit V) :=
  Equiv.apply_symm_apply _ _

/-- Underlying oplax comultiplication `δ_{u, v} : F(u ⊗ v) ⟶ F(u) ⊗ F(v)` in `C^V`. -/
noncomputable def centerLiftDeltaHom (u v : V) : F.obj (u ⊗ v) ⟶ F.obj u ⊗ F.obj v :=
  (adj1.homEquiv (u ⊗ v) (F.obj u ⊗ F.obj v)).symm
    ((adj1Unit adj1 u ⊗ₘ adj1Unit adj1 v) ≫
      VMonoidalCategory.vTensorHom (VMonoidalCategory.vUnit V) (ForgetEnrichment.to V (F.obj u))
        (VMonoidalCategory.vUnit V) (ForgetEnrichment.to V (F.obj v)) ≫
      ePreComp (V := V)
        (homToOf (VMonoidalCategory.vLeftUnitor (V := V) (VMonoidalCategory.vUnit V)).inv)
        (VMonoidalCategory.vTensorObj V (ForgetEnrichment.to V (F.obj u))
          (ForgetEnrichment.to V (F.obj v))))

lemma centerLift_deltaHom_mate (u v : V) :
    adj1Mate adj1 (centerLiftDeltaHom adj1 u v) =
      (adj1Unit adj1 u ⊗ₘ adj1Unit adj1 v) ≫
        VMonoidalCategory.vTensorHom (VMonoidalCategory.vUnit V) (ForgetEnrichment.to V (F.obj u))
          (VMonoidalCategory.vUnit V) (ForgetEnrichment.to V (F.obj v)) ≫
        ePreComp (V := V)
          (homToOf (VMonoidalCategory.vLeftUnitor (V := V) (VMonoidalCategory.vUnit V)).inv)
          (VMonoidalCategory.vTensorObj V (ForgetEnrichment.to V (F.obj u))
            (ForgetEnrichment.to V (F.obj v))) :=
  Equiv.apply_symm_apply _ _

/-- Remark 6.13 (`rem:OtherMateOfMuForVMonoidal`, `a = 1_C` form):
`adj1Mate (δ u v) = (η_u ⊗ η^L_{F u, v}) ≫ eComp`. -/
lemma centerLift_deltaHom_mate_eq_comp (u v : V) :
    adj1Mate adj1 (centerLiftDeltaHom adj1 u v) =
      (adj1Unit adj1 u ⊗ₘ bAdjLUnit hbi adj1 (ForgetEnrichment.to V (F.obj u)) v) ≫
        eComp V (VMonoidalCategory.vUnit V) (ForgetEnrichment.to V (F.obj u))
          (VMonoidalCategory.vTensorObj V (ForgetEnrichment.to V (F.obj u))
            (ForgetEnrichment.to V (F.obj v))) := by
  let fu := ForgetEnrichment.to V (F.obj u)
  let fv := ForgetEnrichment.to V (F.obj v)
  let c1 := VMonoidalCategory.vUnit (V := V) (C := C)
  rw [centerLift_deltaHom_mate adj1 u v]
  have hunit : bAdjLUnit hbi adj1 fu v =
      (λ_ v).inv ≫ (eId V fu ⊗ₘ adj1Unit adj1 v) ≫
        VMonoidalCategory.vTensorHom fu fu c1 fv ≫
        ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) fu).inv)
          (VMonoidalCategory.vTensorObj V fu fv) :=
    closed_adjL_unit_tensor_eq adj1 fu (biclosedHL hbi fu) v
  rw [hunit]
  have hr : adj1Unit adj1 u ≫
      ePostComp (V := V) c1 (homToOf (VMonoidalCategory.vRightUnitor (V := V) fu).inv) =
      (ρ_ u).inv ≫ (adj1Unit adj1 u ⊗ₘ eId V c1) ≫
        VMonoidalCategory.vTensorHom c1 fu c1 c1 ≫
        ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) c1).inv)
          (VMonoidalCategory.vTensorObj V fu c1) := by
    rw [← vRightUnitor_naturality_inv c1 fu, rightUnitor_inv_naturality_assoc,
      ← tensorHom_def_assoc]
  symm
  rw [← Category.assoc (eId V fu ⊗ₘ adj1Unit adj1 v), ← Category.assoc (λ_ v).inv,
    tensorHom_ePreComp_eComp, hr]
  have hpull : (((ρ_ u).inv ≫ (adj1Unit adj1 u ⊗ₘ eId V c1) ≫
          VMonoidalCategory.vTensorHom c1 fu c1 c1 ≫
          ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) c1).inv)
            (VMonoidalCategory.vTensorObj V fu c1)) ⊗ₘ
        ((λ_ v).inv ≫ (eId V fu ⊗ₘ adj1Unit adj1 v) ≫
          VMonoidalCategory.vTensorHom fu fu c1 fv)) ≫
        eComp V c1 (VMonoidalCategory.vTensorObj V fu c1)
          (VMonoidalCategory.vTensorObj V fu fv) =
      (((ρ_ u).inv ≫ (adj1Unit adj1 u ⊗ₘ eId V c1) ≫
          VMonoidalCategory.vTensorHom c1 fu c1 c1) ⊗ₘ
        ((λ_ v).inv ≫ (eId V fu ⊗ₘ adj1Unit adj1 v) ≫
          VMonoidalCategory.vTensorHom fu fu c1 fv)) ≫
        eComp V (VMonoidalCategory.vTensorObj V c1 c1) (VMonoidalCategory.vTensorObj V fu c1)
          (VMonoidalCategory.vTensorObj V fu fv) ≫
        ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) c1).inv)
          (VMonoidalCategory.vTensorObj V fu fv) := by
    rw [← Category.assoc (adj1Unit adj1 u ⊗ₘ eId V c1), ← Category.assoc (ρ_ u).inv,
      ← Category.comp_id ((λ_ v).inv ≫ _), ← tensorHom_comp_tensorHom_assoc, tensorHom_id,
      ← eComp_ePreComp_eq_whiskerRight]
    simp only [Category.comp_id]
    rfl
  rw [hpull, reassoc_of% (vTensorHom_unit_comp_swap (adj1Unit adj1 u) (adj1Unit adj1 v))]
  have hlr : (VMonoidalCategory.vRightUnitor (V := V) c1).inv =
      (VMonoidalCategory.vLeftUnitor (V := V) c1).inv := by
    -- Unfold definitional equality for rewriting.
    change (ρ_ (𝟙_ (ForgetEnrichment V C))).inv = (λ_ (𝟙_ (ForgetEnrichment V C))).inv
    monoidal
  rw [hlr]

/-- Remark 6.13 (`rem:OtherMateOfMuForVMonoidal`): for every `a : C` and `u, v : V`, the mate of
`(a ◁ δ u v) ≫ (α_ a (F u) (F v)).inv` under `biclosedAdjL a` is
`(bAdjLUnit a u ⊗ₘ bAdjLUnit (a ⊗ F u) v) ≫ eComp`, matching the oplax right `V`-module
associator `oplaxAssoc a u v` of Section 3.1. -/
theorem vMonoidal_oplaxAssoc_eq_whiskerLeft_delta (a : C) (u v : V) :
    (biclosedAdjL hbi adj1 a).homEquiv (u ⊗ v)
        ((ForgetEnrichment.of V a ⊗ F.obj u) ⊗ F.obj v)
        ((ForgetEnrichment.of V a ◁ centerLiftDeltaHom adj1 u v) ≫
          (α_ (ForgetEnrichment.of V a) (F.obj u) (F.obj v)).inv) =
      (bAdjLUnit hbi adj1 a u ⊗ₘ
        bAdjLUnit hbi adj1 (VMonoidalCategory.vTensorObj V a (ForgetEnrichment.to V (F.obj u))) v) ≫
        eComp V a (VMonoidalCategory.vTensorObj V a (ForgetEnrichment.to V (F.obj u)))
          (VMonoidalCategory.vTensorObj V
            (VMonoidalCategory.vTensorObj V a (ForgetEnrichment.to V (F.obj u)))
            (ForgetEnrichment.to V (F.obj v))) := by
  let fu := ForgetEnrichment.to V (F.obj u)
  let fv := ForgetEnrichment.to V (F.obj v)
  let afu := VMonoidalCategory.vTensorObj V a fu
  let c1 := VMonoidalCategory.vUnit (V := V) (C := C)
  let aδ : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a
        (ForgetEnrichment.to V (F.obj (u ⊗ v)))) ⟶
      ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a
        (VMonoidalCategory.vTensorObj V fu fv)) :=
    ForgetEnrichment.of V a ◁ centerLiftDeltaHom adj1 u v
  rw [Adjunction.homEquiv_unit]
  change bAdjLUnit hbi adj1 a (u ⊗ v) ≫ -- unfold closed-adjunction unit
      ePostComp (V := V) a
        (homToOf (aδ ≫ (VMonoidalCategory.vAssociator (V := V) a fu fv).inv)) = _
  rw [← ePostComp_homToOf_comp, ← Category.assoc]
  have h1 : bAdjLUnit hbi adj1 a (u ⊗ v) ≫ ePostComp (V := V) a (homToOf aδ) =
      adj1Mate adj1 (centerLiftDeltaHom adj1 u v) ≫
        vTensorLeftMap a c1 (VMonoidalCategory.vTensorObj V fu fv) ≫
        ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) a).inv)
          (VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vTensorObj V fu fv)) := by
    have hm := closed_adjL_homEquiv_whiskerLeft adj1 a (biclosedHL hbi a)
      (centerLiftDeltaHom adj1 u v)
    rw [Adjunction.homEquiv_unit] at hm
    exact hm
  rw [h1, centerLift_deltaHom_mate_eq_comp hbi adj1 u v]
  simp only [Category.assoc]
  rw [ePreComp_ePostComp]
  have hmc : eComp V c1 fu (VMonoidalCategory.vTensorObj V fu fv) ≫
      vTensorLeftMap a c1 (VMonoidalCategory.vTensorObj V fu fv) =
      (vTensorLeftMap a c1 fu ⊗ₘ vTensorLeftMap a fu (VMonoidalCategory.vTensorObj V fu fv)) ≫
        eComp V (VMonoidalCategory.vTensorObj V a c1) afu
          (VMonoidalCategory.vTensorObj V a (VMonoidalCategory.vTensorObj V fu fv)) :=
    (vTensorLeft V a).map_comp c1 fu (VMonoidalCategory.vTensorObj V fu fv)
  rw [reassoc_of% hmc, reassoc_of% eComp_ePostComp_eq_whiskerLeft, eComp_ePreComp_eq_whiskerRight,
    ← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    Category.comp_id, Category.comp_id]
  congr 1
  congr 1
  · rw [Category.assoc]
    exact (closed_adjL_unit_eq adj1 a (biclosedHL hbi a) u).symm
  · have hten := closed_adjL_unit_tensor adj1 a fu (biclosedHL hbi afu) (biclosedHL hbi fu) v
    have h2 := congrArg (· ≫ ePostComp (V := V) afu
      (homToOf (VMonoidalCategory.vAssociator (V := V) a fu fv).inv)) hten
    simp only [Category.assoc] at h2
    rw [ePostComp_homToOf_comp, Iso.hom_inv_id, ePostComp_homToOf_id, Category.comp_id] at h2
    rw [Category.assoc]
    exact h2.symm

/-- `centerLiftEtaIso.hom` is a morphism in `DrinfeldCenter (ForgetEnrichment V C)`. -/
@[expose]
noncomputable def centerLiftEta :
    (centerLiftFunctor hbi adj1).obj (𝟙_ V) ⟶ 𝟙_ (DrinfeldCenter (ForgetEnrichment V C)) :=
  DrinfeldCenter.homOfRightHalfBraiding (centerLiftEtaIso adj1).hom (fun a => by
    let a' := ForgetEnrichment.to V a
    let c1 := VMonoidalCategory.vUnit (V := V) (C := C)
    let f1 := ForgetEnrichment.to V (F.obj (𝟙_ V))
    let aη : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a' f1) ⟶
        ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a' c1) :=
      ForgetEnrichment.of V a' ◁ (centerLiftEtaIso adj1).hom
    let ηa : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V f1 a') ⟶
        ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V c1 a') :=
      (centerLiftEtaIso adj1).hom ▷ ForgetEnrichment.of V a'
    let ea : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a' f1) ⟶
        ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V f1 a') :=
      (centerHalfBraiding hbi adj1 (𝟙_ V) a).hom
    -- Unfold `centerLiftFunctor` oplax monoidal data.
    change (a ◁ (centerLiftEtaIso adj1).hom) ≫ (ρ_ a).hom ≫ (λ_ a).inv =
      (centerHalfBraiding hbi adj1 (𝟙_ V) a).hom ≫ ((centerLiftEtaIso adj1).hom ▷ a)
    apply ((biclosedAdjL hbi adj1 a').homEquiv (𝟙_ V) (𝟙_ (ForgetEnrichment V C) ⊗ a)).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    change bAdjLUnit hbi adj1 a' (𝟙_ V) ≫ -- unfold closed-adjunction unit
        ePostComp (V := V) a'
          (homToOf (aη ≫ (VMonoidalCategory.vRightUnitor (V := V) a').hom ≫
            (VMonoidalCategory.vLeftUnitor (V := V) a').inv)) =
      bAdjLUnit hbi adj1 a' (𝟙_ V) ≫ ePostComp (V := V) a' (homToOf (ea ≫ ηa))
    rw [← ePostComp_homToOf_comp aη, ← ePostComp_homToOf_comp ea, ← Category.assoc]
    have hL : bAdjLUnit hbi adj1 a' (𝟙_ V) ≫ ePostComp (V := V) a' (homToOf aη) =
        eId V (VMonoidalCategory.vTensorObj V a' c1) ≫
          ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) a').inv)
            (VMonoidalCategory.vTensorObj V a' c1) := by
      have hm0 := closed_adjL_homEquiv_whiskerLeft adj1 a' (biclosedHL hbi a')
        (centerLiftEtaIso adj1).hom
      rw [Adjunction.homEquiv_unit] at hm0
      have hm : bAdjLUnit hbi adj1 a' (𝟙_ V) ≫ ePostComp (V := V) a' (homToOf aη) =
          adj1Mate adj1 (centerLiftEtaIso adj1).hom ≫
            vTensorLeftMap a' c1 c1 ≫
            ePreComp (V := V) (homToOf (VMonoidalCategory.vRightUnitor (V := V) a').inv)
              (VMonoidalCategory.vTensorObj V a' c1) := hm0
      rw [hm, centerLift_etaIso_hom_mate adj1, ← Category.assoc]
      exact congrArg (· ≫ _) ((vTensorLeft V a').map_id c1)
    have hR : bAdjLUnit hbi adj1 a' (𝟙_ V) ≫ ePostComp (V := V) a' (homToOf ea) ≫
        ePostComp (V := V) a' (homToOf ηa) =
        eId V (VMonoidalCategory.vTensorObj V c1 a') ≫
          ePreComp (V := V) (homToOf (VMonoidalCategory.vLeftUnitor (V := V) a').inv)
            (VMonoidalCategory.vTensorObj V c1 a') := by
      rw [← Category.assoc, centerHalfBraiding_hom_mate hbi adj1 (𝟙_ V) a]
      have hm0 := rUnit_comp_whiskerRight adj1 a' (centerLiftEtaIso adj1).hom
      have hm : bAdjRUnit adj1 a' (𝟙_ V) ≫ ePostComp (V := V) a' (homToOf ηa) =
          adj1Mate adj1 (centerLiftEtaIso adj1).hom ≫
            vTensorRightMap a' c1 c1 ≫
            ePreComp (V := V) (homToOf (VMonoidalCategory.vLeftUnitor (V := V) a').inv)
              (VMonoidalCategory.vTensorObj V c1 a') := hm0
      rw [hm, centerLift_etaIso_hom_mate adj1, ← Category.assoc]
      exact congrArg (· ≫ _) ((vTensorRight V a').map_id c1)
    rw [hL, hR, eId_comp_ePreComp, eId_comp_ePreComp]
    have h1 : homToOf (VMonoidalCategory.vRightUnitor (V := V) a').inv ≫
        ePostComp (V := V) a' (homToOf ((VMonoidalCategory.vRightUnitor (V := V) a').hom ≫
          (VMonoidalCategory.vLeftUnitor (V := V) a').inv)) =
        homToOf ((VMonoidalCategory.vRightUnitor (V := V) a').inv ≫
          (VMonoidalCategory.vRightUnitor (V := V) a').hom ≫
          (VMonoidalCategory.vLeftUnitor (V := V) a').inv) := by
      rw [← eId_comp_ePostComp (homToOf (VMonoidalCategory.vRightUnitor (V := V) a').inv),
        Category.assoc, ePostComp_homToOf_comp, eId_comp_ePostComp]
    rw [h1, Iso.inv_hom_id_assoc])

instance centerLift_eta_isIso : IsIso (centerLiftEta hbi adj1) := by
  have h : IsIso (centerLiftEta hbi adj1).toCenterHom.f := by
    change IsIso (centerLiftEtaIso adj1).hom -- unfold `centerLiftFunctor` data
    infer_instance
  exact (DrinfeldCenter.isoMk (centerLiftEta hbi adj1)).isIso_hom

/-- `centerLiftDeltaHom u v` is a morphism in `DrinfeldCenter (ForgetEnrichment V C)`. -/
@[expose]
noncomputable def centerLiftDelta (u v : V) :
    (centerLiftFunctor hbi adj1).obj (u ⊗ v) ⟶
      (centerLiftFunctor hbi adj1).obj u ⊗ (centerLiftFunctor hbi adj1).obj v :=
  DrinfeldCenter.homOfRightHalfBraiding (centerLiftDeltaHom adj1 u v) (fun a => by
    let a' := ForgetEnrichment.to V a
    let fu := ForgetEnrichment.to V (F.obj u)
    let fv := ForgetEnrichment.to V (F.obj v)
    let fuv := ForgetEnrichment.to V (F.obj (u ⊗ v))
    let afu := VMonoidalCategory.vTensorObj V a' fu
    let fua := VMonoidalCategory.vTensorObj V fu a'
    let fufv := VMonoidalCategory.vTensorObj V fu fv
    let c1 := VMonoidalCategory.vUnit (V := V) (C := C)
    let aδ : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a' fuv) ⟶
        ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a' fufv) :=
      ForgetEnrichment.of V a' ◁ centerLiftDeltaHom adj1 u v
    let δa : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V fuv a') ⟶
        ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V fufv a') :=
      centerLiftDeltaHom adj1 u v ▷ ForgetEnrichment.of V a'
    let eau : ForgetEnrichment.of V afu ⟶ ForgetEnrichment.of V fua :=
      (centerHalfBraiding hbi adj1 u a).hom
    let eav : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a' fv) ⟶
        ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V fv a') :=
      (centerHalfBraiding hbi adj1 v a).hom
    let eauv : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V a' fuv) ⟶
        ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V fuv a') :=
      (centerHalfBraiding hbi adj1 (u ⊗ v) a).hom
    let eau_fv : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V afu fv) ⟶
        ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V fua fv) := eau ▷ F.obj v
    let fu_eav : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V fu
          (VMonoidalCategory.vTensorObj V a' fv)) ⟶
        ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V fu
          (VMonoidalCategory.vTensorObj V fv a')) := F.obj u ◁ eav
    rw [DrinfeldCenter.tensorObj_halfBraiding_hom]
    change (a ◁ centerLiftDeltaHom adj1 u v) ≫ -- unfold `centerLiftFunctor` data
        (α_ a (F.obj u) (F.obj v)).inv ≫
        ((centerHalfBraiding hbi adj1 u a).hom ▷ F.obj v) ≫
        (α_ (F.obj u) a (F.obj v)).hom ≫
        (F.obj u ◁ (centerHalfBraiding hbi adj1 v a).hom) ≫
        (α_ (F.obj u) (F.obj v) a).inv =
      (centerHalfBraiding hbi adj1 (u ⊗ v) a).hom ≫ (centerLiftDeltaHom adj1 u v ▷ a)
    rw [← Category.assoc (a ◁ centerLiftDeltaHom adj1 u v)]
    apply ((biclosedAdjL hbi adj1 a').homEquiv (u ⊗ v) ((F.obj u ⊗ F.obj v) ⊗ a)).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    change bAdjLUnit hbi adj1 a' (u ⊗ v) ≫ -- unfold closed-adjunction unit
        ePostComp (V := V) a'
          (homToOf ((aδ ≫ (VMonoidalCategory.vAssociator (V := V) a' fu fv).inv) ≫
            eau_fv ≫ (VMonoidalCategory.vAssociator (V := V) fu a' fv).hom ≫
            fu_eav ≫ (VMonoidalCategory.vAssociator (V := V) fu fv a').inv)) =
      bAdjLUnit hbi adj1 a' (u ⊗ v) ≫ ePostComp (V := V) a' (homToOf (eauv ≫ δa))
    have hR : bAdjLUnit hbi adj1 a' (u ⊗ v) ≫ ePostComp (V := V) a' (homToOf (eauv ≫ δa)) =
        (bAdjRUnit adj1 a' u ⊗ₘ
          (bAdjLUnit hbi adj1 fu v ≫ vTensorRightMap a' fu fufv)) ≫
          eComp V a' fua (VMonoidalCategory.vTensorObj V fufv a') := by
      rw [← ePostComp_homToOf_comp, ← Category.assoc,
        centerHalfBraiding_hom_mate hbi adj1 (u ⊗ v) a]
      have hm : bAdjRUnit adj1 a' (u ⊗ v) ≫ ePostComp (V := V) a' (homToOf δa) =
          adj1Mate adj1 (centerLiftDeltaHom adj1 u v) ≫
            vTensorRightMap a' c1 fufv ≫
            ePreComp (V := V) (homToOf (VMonoidalCategory.vLeftUnitor (V := V) a').inv)
              (VMonoidalCategory.vTensorObj V fufv a') := by
        have hm0 := rUnit_comp_whiskerRight adj1 a' (centerLiftDeltaHom adj1 u v)
        exact hm0
      rw [hm, centerLift_deltaHom_mate_eq_comp hbi adj1 u v]
      have hmc : eComp V c1 fu fufv ≫ vTensorRightMap a' c1 fufv =
          (vTensorRightMap a' c1 fu ⊗ₘ vTensorRightMap a' fu fufv) ≫
            eComp V (VMonoidalCategory.vTensorObj V c1 a') fua
              (VMonoidalCategory.vTensorObj V fufv a') :=
        (vTensorRight V a').map_comp c1 fu fufv
      simp only [Category.assoc]
      rw [reassoc_of% hmc, eComp_ePreComp_eq_whiskerRight, ← tensorHom_id,
        tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id]
      congr 1; congr 1
      rw [Category.assoc]
      rfl
    rw [hR]
    rw [← ePostComp_homToOf_comp (aδ ≫ (VMonoidalCategory.vAssociator (V := V) a' fu fv).inv),
      ← Category.assoc]
    have hstep0 : bAdjLUnit hbi adj1 a' (u ⊗ v) ≫
        ePostComp (V := V) a'
          (homToOf (aδ ≫ (VMonoidalCategory.vAssociator (V := V) a' fu fv).inv)) =
        (bAdjLUnit hbi adj1 a' u ⊗ₘ bAdjLUnit hbi adj1 afu v) ≫
          eComp V a' afu (VMonoidalCategory.vTensorObj V afu fv) := by
      have hm := vMonoidal_oplaxAssoc_eq_whiskerLeft_delta hbi adj1 a' u v
      rw [Adjunction.homEquiv_unit] at hm
      exact hm
    rw [hstep0, ← ePostComp_homToOf_comp eau_fv,
      ← ePostComp_homToOf_comp (VMonoidalCategory.vAssociator (V := V) fu a' fv).hom,
      ← ePostComp_homToOf_comp fu_eav]
    simp only [Category.assoc]
    -- Step 1: `e_{a, F u} ▷ F v`
    rw [reassoc_of% eComp_ePostComp_eq_whiskerLeft, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.comp_id]
    have hstep1 : bAdjLUnit hbi adj1 afu v ≫ ePostComp (V := V) afu (homToOf eau_fv) =
        bAdjLUnit hbi adj1 fua v ≫
          ePreComp (V := V) (homToOf eau) (VMonoidalCategory.vTensorObj V fua fv) :=
      closed_adjL_unit_comp_whiskerRight adj1 (biclosedHL hbi afu) (biclosedHL hbi fua) eau v
    rw [hstep1, ← Category.assoc _ (eComp V a' afu _), tensorHom_ePreComp_eComp,
      centerHalfBraiding_hom_mate hbi adj1 u a, Category.assoc]
    -- Step 2: `(α_ (F u) a (F v)).hom`
    rw [reassoc_of% eComp_ePostComp_eq_whiskerLeft, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.comp_id]
    have hstep2 : bAdjLUnit hbi adj1 fua v ≫
        ePostComp (V := V) fua (homToOf (VMonoidalCategory.vAssociator (V := V) fu a' fv).hom) =
        bAdjLUnit hbi adj1 a' v ≫ vTensorLeftMap fu a' (VMonoidalCategory.vTensorObj V a' fv) :=
      closed_adjL_unit_tensor adj1 fu a' (biclosedHL hbi fua) (biclosedHL hbi a') v
    rw [hstep2]
    -- Step 3: `F u ◁ e_{a, F v}`
    rw [reassoc_of% eComp_ePostComp_eq_whiskerLeft, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.comp_id]
    have hstep3 : bAdjLUnit hbi adj1 a' v ≫
        vTensorLeftMap fu a' (VMonoidalCategory.vTensorObj V a' fv) ≫
        ePostComp (V := V) fua (homToOf fu_eav) =
        bAdjRUnit adj1 a' v ≫
          vTensorLeftMap fu a' (VMonoidalCategory.vTensorObj V fv a') := by
      have hfu : homToOf fu_eav = homToOf (ForgetEnrichment.of V fu ◁ eav) := rfl
      rw [hfu, homToOf_whiskerLeft fu eav]
      have h0 := enrichedFunctor_ePostComp_map (vTensorLeft V fu) (a := a') eav
      have h1 := homTo_enrichedFunctor_forget_map (vTensorLeft V fu) eav
      rw [h1] at h0
      have h0' : vTensorLeftMap fu a' (VMonoidalCategory.vTensorObj V a' fv) ≫
          ePostComp (V := V) fua (homToOf eav ≫
            vTensorLeftMap fu (VMonoidalCategory.vTensorObj V a' fv)
              (VMonoidalCategory.vTensorObj V fv a')) =
          ePostComp (V := V) a' (homToOf eav) ≫
            vTensorLeftMap fu a' (VMonoidalCategory.vTensorObj V fv a') := h0.symm
      rw [h0', ← Category.assoc, centerHalfBraiding_hom_mate hbi adj1 v a]
    rw [Category.assoc (bAdjLUnit hbi adj1 a' v), hstep3]
    -- Step 4: `(α_ (F u) (F v) a).inv`
    rw [eComp_ePostComp_eq_whiskerLeft, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      Category.comp_id, Category.assoc (bAdjRUnit adj1 a' v)]
    have hstep4 : bAdjRUnit adj1 a' v ≫
        vTensorLeftMap fu a' (VMonoidalCategory.vTensorObj V fv a') ≫
        ePostComp (V := V) fua (homToOf (VMonoidalCategory.vAssociator (V := V) fu fv a').inv) =
        bAdjLUnit hbi adj1 fu v ≫ vTensorRightMap a' fu fufv :=
      rUnit_to_closed_adjL_middle adj1 fu a' (biclosedHL hbi fu) v
    rw [hstep4])

/-- Helper: `adj1Mate (δ u v ≫ (h₁ ⊗ₘ h₂)) = (adj1Mate h₁ ⊗ₘ adj1Mate h₂) ≫
vTensorHom ≫ ePreComp (λ_{1_C}⁻¹)`. -/
private lemma centerLift_deltaHom_comp_tensorHom_mate {u v : V} {b₁ b₂ : ForgetEnrichment V C}
    (h₁ : F.obj u ⟶ b₁) (h₂ : F.obj v ⟶ b₂) :
    adj1Mate adj1 (centerLiftDeltaHom adj1 u v ≫ (h₁ ⊗ₘ h₂)) =
      (adj1Mate adj1 h₁ ⊗ₘ adj1Mate adj1 h₂) ≫
      VMonoidalCategory.vTensorHom (VMonoidalCategory.vUnit V) (ForgetEnrichment.to V b₁)
        (VMonoidalCategory.vUnit V) (ForgetEnrichment.to V b₂) ≫
      ePreComp (V := V)
        (homToOf (VMonoidalCategory.vLeftUnitor (V := V) (VMonoidalCategory.vUnit V)).inv)
        (VMonoidalCategory.vTensorObj V (ForgetEnrichment.to V b₁) (ForgetEnrichment.to V b₂)) := by
  let c1 := VMonoidalCategory.vUnit (V := V) (C := C)
  let fu := ForgetEnrichment.to V (F.obj u)
  let fv := ForgetEnrichment.to V (F.obj v)
  let b₁' := ForgetEnrichment.to V b₁
  let b₂' := ForgetEnrichment.to V b₂
  let h₁' : ForgetEnrichment.of V fu ⟶ ForgetEnrichment.of V b₁' := h₁
  let h₂' : ForgetEnrichment.of V fv ⟶ ForgetEnrichment.of V b₂' := h₂
  have hnat : adj1Mate adj1 (centerLiftDeltaHom adj1 u v ≫ (h₁ ⊗ₘ h₂)) =
      adj1Mate adj1 (centerLiftDeltaHom adj1 u v) ≫
        ePostComp (V := V) c1
          (homToOf (a := VMonoidalCategory.vTensorObj V fu fv)
            (b := VMonoidalCategory.vTensorObj V b₁' b₂') (h₁' ⊗ₘ h₂')) :=
    Adjunction.homEquiv_naturality_right adj1 (centerLiftDeltaHom adj1 u v) (h₁ ⊗ₘ h₂)
  rw [hnat, centerLift_deltaHom_mate adj1 u v]
  simp only [Category.assoc]
  rw [ePreComp_ePostComp, homToOf_tensorHom h₁' h₂', vTensorHom_ePostComp_tensorHom_assoc]
  rfl

private lemma drinfeldCenter_leftUnitor_inv_f {T : Type*} [Category T] [MonoidalCategory T]
    (X : DrinfeldCenter T) :
    (λ_ X).inv.toCenterHom.f = (λ_ X.toCenter.fst).inv := by
  have h : (λ_ X).inv.toCenterHom.f ≫ (λ_ X.toCenter.fst).hom = 𝟙 X.toCenter.fst :=
    congrArg (fun k => k.toCenterHom.f) (λ_ X).inv_hom_id
  exact (cancel_mono (λ_ X.toCenter.fst).hom).mp (h.trans (λ_ X.toCenter.fst).inv_hom_id.symm)

private lemma drinfeldCenter_rightUnitor_inv_f {T : Type*} [Category T] [MonoidalCategory T]
    (X : DrinfeldCenter T) :
    (ρ_ X).inv.toCenterHom.f = (ρ_ X.toCenter.fst).inv := by
  have h : (ρ_ X).inv.toCenterHom.f ≫ (ρ_ X.toCenter.fst).hom = 𝟙 X.toCenter.fst :=
    congrArg (fun k => k.toCenterHom.f) (ρ_ X).inv_hom_id
  exact (cancel_mono (ρ_ X.toCenter.fst).hom).mp (h.trans (ρ_ X.toCenter.fst).inv_hom_id.symm)

/-- Oplax monoidal structure on `centerLiftFunctor : V ⥤ DrinfeldCenter (ForgetEnrichment V C)`. -/
noncomputable instance centerLiftFunctorOplaxMonoidal :
    (centerLiftFunctor hbi adj1).OplaxMonoidal where
  η := centerLiftEta hbi adj1
  δ := centerLiftDelta hbi adj1
  δ_natural_left {u₁ u₂} f v := DrinfeldCenter.hom_ext_f (by
    change centerLiftDeltaHom adj1 u₁ v ≫ (F.map f ▷ F.obj v) = -- unfold `centerLiftFunctor` data
      F.map (f ▷ v) ≫ centerLiftDeltaHom adj1 u₂ v
    apply (adj1.homEquiv (u₁ ⊗ v) (F.obj u₂ ⊗ F.obj v)).injective
    -- Unfold `centerLiftFunctor` oplax monoidal data.
    change adj1Mate adj1 (centerLiftDeltaHom adj1 u₁ v ≫ (F.map f ▷ F.obj v)) =
      adj1Mate adj1 (F.map (f ▷ v) ≫ centerLiftDeltaHom adj1 u₂ v)
    rw [← tensorHom_id, centerLift_deltaHom_comp_tensorHom_mate adj1 (F.map f) (𝟙 (F.obj v))]
    have hnatL : adj1Mate adj1 (F.map (f ▷ v) ≫ centerLiftDeltaHom adj1 u₂ v) =
        (f ▷ v) ≫ adj1Mate adj1 (centerLiftDeltaHom adj1 u₂ v) :=
      Adjunction.homEquiv_naturality_left adj1 (f ▷ v) (centerLiftDeltaHom adj1 u₂ v)
    rw [hnatL, centerLift_deltaHom_mate adj1 u₂ v, adj1Mate_map adj1 f, adj1Mate_id adj1 v,
      ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp])
  δ_natural_right {v₁ v₂} u g := DrinfeldCenter.hom_ext_f (by
    change centerLiftDeltaHom adj1 u v₁ ≫ (F.obj u ◁ F.map g) = -- unfold `centerLiftFunctor` data
      F.map (u ◁ g) ≫ centerLiftDeltaHom adj1 u v₂
    apply (adj1.homEquiv (u ⊗ v₁) (F.obj u ⊗ F.obj v₂)).injective
    -- Unfold `centerLiftFunctor` oplax monoidal data.
    change adj1Mate adj1 (centerLiftDeltaHom adj1 u v₁ ≫ (F.obj u ◁ F.map g)) =
      adj1Mate adj1 (F.map (u ◁ g) ≫ centerLiftDeltaHom adj1 u v₂)
    rw [← id_tensorHom, centerLift_deltaHom_comp_tensorHom_mate adj1 (𝟙 (F.obj u)) (F.map g)]
    have hnatL : adj1Mate adj1 (F.map (u ◁ g) ≫ centerLiftDeltaHom adj1 u v₂) =
        (u ◁ g) ≫ adj1Mate adj1 (centerLiftDeltaHom adj1 u v₂) :=
      Adjunction.homEquiv_naturality_left adj1 (u ◁ g) (centerLiftDeltaHom adj1 u v₂)
    rw [hnatL, centerLift_deltaHom_mate adj1 u v₂, adj1Mate_id adj1 u, adj1Mate_map adj1 g,
      ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp])
  oplax_associativity u v w := DrinfeldCenter.hom_ext_f (by
    let c1 := VMonoidalCategory.vUnit (V := V) (C := C)
    let fu := ForgetEnrichment.to V (F.obj u)
    let fv := ForgetEnrichment.to V (F.obj v)
    let fw := ForgetEnrichment.to V (F.obj w)
    let wL : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V c1 c1) ⟶
        ForgetEnrichment.of V
          (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V c1 c1) c1) :=
      (VMonoidalCategory.vLeftUnitor (V := V) c1).inv ▷ ForgetEnrichment.of V c1
    let wR : ForgetEnrichment.of V (VMonoidalCategory.vTensorObj V c1 c1) ⟶
        ForgetEnrichment.of V
          (VMonoidalCategory.vTensorObj V c1 (VMonoidalCategory.vTensorObj V c1 c1)) :=
      ForgetEnrichment.of V c1 ◁ (VMonoidalCategory.vLeftUnitor (V := V) c1).inv
    change centerLiftDeltaHom adj1 (u ⊗ v) w ≫ -- unfold `centerLiftFunctor` data
        (centerLiftDeltaHom adj1 u v ▷ F.obj w) ≫ (α_ (F.obj u) (F.obj v) (F.obj w)).hom =
      F.map (α_ u v w).hom ≫ centerLiftDeltaHom adj1 u (v ⊗ w) ≫
        (F.obj u ◁ centerLiftDeltaHom adj1 v w)
    rw [← Category.assoc]
    apply (adj1.homEquiv ((u ⊗ v) ⊗ w) (F.obj u ⊗ (F.obj v ⊗ F.obj w))).injective
    change adj1Mate adj1 ((centerLiftDeltaHom adj1 (u ⊗ v) w ≫ -- unfold `centerLiftFunctor` data
        (centerLiftDeltaHom adj1 u v ▷ F.obj w)) ≫ (α_ (F.obj u) (F.obj v) (F.obj w)).hom) =
      adj1Mate adj1 (F.map (α_ u v w).hom ≫ centerLiftDeltaHom adj1 u (v ⊗ w) ≫
        (F.obj u ◁ centerLiftDeltaHom adj1 v w))
    have hnatR : adj1Mate adj1 ((centerLiftDeltaHom adj1 (u ⊗ v) w ≫
          (centerLiftDeltaHom adj1 u v ▷ F.obj w)) ≫ (α_ (F.obj u) (F.obj v) (F.obj w)).hom) =
        adj1Mate adj1 (centerLiftDeltaHom adj1 (u ⊗ v) w ≫
            (centerLiftDeltaHom adj1 u v ▷ F.obj w)) ≫
          ePostComp (V := V) c1 (homToOf (VMonoidalCategory.vAssociator (V := V) fu fv fw).hom) :=
      Adjunction.homEquiv_naturality_right adj1 _ _
    have hnatL : adj1Mate adj1 (F.map (α_ u v w).hom ≫ centerLiftDeltaHom adj1 u (v ⊗ w) ≫
          (F.obj u ◁ centerLiftDeltaHom adj1 v w)) =
        (α_ u v w).hom ≫ adj1Mate adj1 (centerLiftDeltaHom adj1 u (v ⊗ w) ≫
          (F.obj u ◁ centerLiftDeltaHom adj1 v w)) :=
      Adjunction.homEquiv_naturality_left adj1 _ _
    rw [hnatR, hnatL, ← tensorHom_id,
      centerLift_deltaHom_comp_tensorHom_mate adj1 (centerLiftDeltaHom adj1 u v) (𝟙 (F.obj w)),
      centerLift_deltaHom_mate adj1 u v, ← id_tensorHom,
      centerLift_deltaHom_comp_tensorHom_mate adj1 (𝟙 (F.obj u)) (centerLiftDeltaHom adj1 v w),
      centerLift_deltaHom_mate adj1 v w, adj1Mate_id adj1 w, adj1Mate_id adj1 u]
    have hLpre : (((adj1Unit adj1 u ⊗ₘ adj1Unit adj1 v) ≫ VMonoidalCategory.vTensorHom c1 fu c1 fv ≫
            ePreComp (V := V) (homToOf (VMonoidalCategory.vLeftUnitor (V := V) c1).inv)
              (VMonoidalCategory.vTensorObj V fu fv)) ⊗ₘ adj1Unit adj1 w) ≫
          VMonoidalCategory.vTensorHom c1 (VMonoidalCategory.vTensorObj V fu fv) c1 fw =
        (((adj1Unit adj1 u ⊗ₘ adj1Unit adj1 v) ≫ VMonoidalCategory.vTensorHom c1 fu c1 fv) ⊗ₘ
            adj1Unit adj1 w) ≫
          VMonoidalCategory.vTensorHom (VMonoidalCategory.vTensorObj V c1 c1)
            (VMonoidalCategory.vTensorObj V fu fv) c1 fw ≫
          ePreComp (V := V) (homToOf wL)
            (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V fu fv) fw) := by
      have hpr : homToOf wL =
          (λ_ (𝟙_ V)).inv ≫
            (homToOf (VMonoidalCategory.vLeftUnitor (V := V) c1).inv ⊗ₘ eId V c1) ≫
            VMonoidalCategory.vTensorHom c1 (VMonoidalCategory.vTensorObj V c1 c1) c1 c1 := by
        rw [← homToOf_id c1]
        exact homToOf_tensorHom (VMonoidalCategory.vLeftUnitor (V := V) c1).inv
          (𝟙 (ForgetEnrichment.of V c1))
      rw [hpr, vTensorHom_ePreComp_tensorHom, ePreComp_eId, Category.comp_id]
      simp only [Category.assoc]
      rfl
    have hRpre : (adj1Unit adj1 u ⊗ₘ
            ((adj1Unit adj1 v ⊗ₘ adj1Unit adj1 w) ≫ VMonoidalCategory.vTensorHom c1 fv c1 fw ≫
            ePreComp (V := V) (homToOf (VMonoidalCategory.vLeftUnitor (V := V) c1).inv)
              (VMonoidalCategory.vTensorObj V fv fw))) ≫
          VMonoidalCategory.vTensorHom c1 fu c1 (VMonoidalCategory.vTensorObj V fv fw) =
        (adj1Unit adj1 u ⊗ₘ
            ((adj1Unit adj1 v ⊗ₘ adj1Unit adj1 w) ≫ VMonoidalCategory.vTensorHom c1 fv c1 fw)) ≫
          VMonoidalCategory.vTensorHom c1 fu (VMonoidalCategory.vTensorObj V c1 c1)
            (VMonoidalCategory.vTensorObj V fv fw) ≫
          ePreComp (V := V) (homToOf wR)
            (VMonoidalCategory.vTensorObj V fu (VMonoidalCategory.vTensorObj V fv fw)) := by
      have hpr : homToOf wR =
          (λ_ (𝟙_ V)).inv ≫
            (eId V c1 ⊗ₘ homToOf (VMonoidalCategory.vLeftUnitor (V := V) c1).inv) ≫
            VMonoidalCategory.vTensorHom c1 c1 c1 (VMonoidalCategory.vTensorObj V c1 c1) := by
        rw [← homToOf_id c1]
        exact homToOf_tensorHom (𝟙 (ForgetEnrichment.of V c1))
          (VMonoidalCategory.vLeftUnitor (V := V) c1).inv
      rw [hpr, vTensorHom_ePreComp_tensorHom, ePreComp_eId, Category.comp_id]
      simp only [Category.assoc]
      rfl
    simp only [Category.assoc]
    change (((adj1Unit adj1 u ⊗ₘ adj1Unit adj1 v) ≫ -- unfold `adj1` unit/mate
            VMonoidalCategory.vTensorHom c1 fu c1 fv ≫
          ePreComp (V := V) (homToOf (VMonoidalCategory.vLeftUnitor (V := V) c1).inv)
            (VMonoidalCategory.vTensorObj V fu fv)) ⊗ₘ adj1Unit adj1 w) ≫
        VMonoidalCategory.vTensorHom c1 (VMonoidalCategory.vTensorObj V fu fv) c1 fw ≫
        ePreComp (V := V) (homToOf (VMonoidalCategory.vLeftUnitor (V := V) c1).inv)
          (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V fu fv) fw) ≫
        ePostComp (V := V) c1 (homToOf (VMonoidalCategory.vAssociator (V := V) fu fv fw).hom) =
      (α_ u v w).hom ≫
        (adj1Unit adj1 u ⊗ₘ
          ((adj1Unit adj1 v ⊗ₘ adj1Unit adj1 w) ≫
            VMonoidalCategory.vTensorHom c1 fv c1 fw ≫
            ePreComp (V := V) (homToOf (VMonoidalCategory.vLeftUnitor (V := V) c1).inv)
              (VMonoidalCategory.vTensorObj V fv fw))) ≫
        VMonoidalCategory.vTensorHom c1 fu c1 (VMonoidalCategory.vTensorObj V fv fw) ≫
        ePreComp (V := V) (homToOf (VMonoidalCategory.vLeftUnitor (V := V) c1).inv)
          (VMonoidalCategory.vTensorObj V fu (VMonoidalCategory.vTensorObj V fv fw))
    rw [reassoc_of% hLpre, reassoc_of% hRpre, ePreComp_ePostComp, ePreComp_ePostComp_assoc]
    have hassoc : (VMonoidalCategory.vTensorHom c1 fu c1 fv ▷ (c1 ⟶[V] fw)) ≫
        VMonoidalCategory.vTensorHom (VMonoidalCategory.vTensorObj V c1 c1)
          (VMonoidalCategory.vTensorObj V fu fv) c1 fw ≫
        ePostComp (V := V)
          (VMonoidalCategory.vTensorObj V (VMonoidalCategory.vTensorObj V c1 c1) c1)
          (homToOf (VMonoidalCategory.vAssociator (V := V) fu fv fw).hom) =
        (α_ (c1 ⟶[V] fu) (c1 ⟶[V] fv) (c1 ⟶[V] fw)).hom ≫
        ((c1 ⟶[V] fu) ◁ VMonoidalCategory.vTensorHom c1 fv c1 fw) ≫
        VMonoidalCategory.vTensorHom c1 fu (VMonoidalCategory.vTensorObj V c1 c1)
          (VMonoidalCategory.vTensorObj V fv fw) ≫
        ePreComp (V := V) (homToOf (VMonoidalCategory.vAssociator (V := V) c1 c1 c1).hom)
          (VMonoidalCategory.vTensorObj V fu (VMonoidalCategory.vTensorObj V fv fw)) :=
      VMonoidalCategory.vAssociator_naturality (V := V) c1 c1 c1 fu fv fw
    rw [← Category.comp_id (adj1Unit adj1 w), ← tensorHom_comp_tensorHom_assoc, tensorHom_id,
      reassoc_of% hassoc, associator_naturality_assoc]
    rw [← Category.comp_id (adj1Unit adj1 u), ← tensorHom_comp_tensorHom_assoc, id_tensorHom]
    rw [ePreComp_homToOf_comp, ePreComp_homToOf_comp, ePreComp_homToOf_comp]
    have htri : (VMonoidalCategory.vLeftUnitor (V := V) c1).inv ≫
        wL ≫ (VMonoidalCategory.vAssociator (V := V) c1 c1 c1).hom =
        (VMonoidalCategory.vLeftUnitor (V := V) c1).inv ≫ wR := by
      change (λ_ (𝟙_ (ForgetEnrichment V C))).inv ≫ -- unfold definitional equality
          ((λ_ (𝟙_ (ForgetEnrichment V C))).inv ▷ 𝟙_ (ForgetEnrichment V C)) ≫
          (α_ (𝟙_ (ForgetEnrichment V C)) (𝟙_ (ForgetEnrichment V C))
            (𝟙_ (ForgetEnrichment V C))).hom =
        (λ_ (𝟙_ (ForgetEnrichment V C))).inv ≫
          (𝟙_ (ForgetEnrichment V C) ◁ (λ_ (𝟙_ (ForgetEnrichment V C))).inv)
      monoidal
    rw [Category.assoc (VMonoidalCategory.vLeftUnitor (V := V) c1).inv, htri,
      Category.comp_id, Category.comp_id])
  oplax_left_unitality v := DrinfeldCenter.hom_ext_f (by
    let c1 := VMonoidalCategory.vUnit (V := V) (C := C)
    let fv := ForgetEnrichment.to V (F.obj v)
    rw [drinfeldCenter_leftUnitor_inv_f ((centerLiftFunctor hbi adj1).obj v)]
    change (λ_ (F.obj v)).inv = -- unfold `centerLiftFunctor` data
      F.map (λ_ v).inv ≫ centerLiftDeltaHom adj1 (𝟙_ V) v ≫
        ((centerLiftEtaIso adj1).hom ▷ F.obj v)
    apply (adj1.homEquiv v (𝟙_ (ForgetEnrichment V C) ⊗ F.obj v)).injective
    change adj1Mate adj1 (λ_ (F.obj v)).inv = -- unfold `centerLiftFunctor` data
      adj1Mate adj1 (F.map (λ_ v).inv ≫ centerLiftDeltaHom adj1 (𝟙_ V) v ≫
        ((centerLiftEtaIso adj1).hom ▷ F.obj v))
    have hnatL : adj1Mate adj1 (F.map (λ_ v).inv ≫ centerLiftDeltaHom adj1 (𝟙_ V) v ≫
          ((centerLiftEtaIso adj1).hom ▷ F.obj v)) =
        (λ_ v).inv ≫ adj1Mate adj1 (centerLiftDeltaHom adj1 (𝟙_ V) v ≫
          ((centerLiftEtaIso adj1).hom ▷ F.obj v)) :=
      Adjunction.homEquiv_naturality_left adj1 _ _
    rw [hnatL, ← tensorHom_id,
      centerLift_deltaHom_comp_tensorHom_mate adj1 (centerLiftEtaIso adj1).hom (𝟙 (F.obj v)),
      centerLift_etaIso_hom_mate adj1, adj1Mate_id adj1 v]
    have hL : adj1Mate adj1 (λ_ (F.obj v)).inv =
        adj1Unit adj1 v ≫
          ePostComp (V := V) c1 (homToOf (VMonoidalCategory.vLeftUnitor (V := V) fv).inv) :=
      Adjunction.homEquiv_unit adj1 (X := v) (Y := 𝟙_ (ForgetEnrichment V C) ⊗ F.obj v)
        (λ_ (F.obj v)).inv
    rw [hL, ← vLeftUnitor_naturality_inv c1 fv, leftUnitor_inv_naturality_assoc,
      ← tensorHom_def'_assoc]
    rfl)
  oplax_right_unitality u := DrinfeldCenter.hom_ext_f (by
    let c1 := VMonoidalCategory.vUnit (V := V) (C := C)
    let fu := ForgetEnrichment.to V (F.obj u)
    rw [drinfeldCenter_rightUnitor_inv_f ((centerLiftFunctor hbi adj1).obj u)]
    change (ρ_ (F.obj u)).inv = -- unfold `centerLiftFunctor` data
      F.map (ρ_ u).inv ≫ centerLiftDeltaHom adj1 u (𝟙_ V) ≫
        (F.obj u ◁ (centerLiftEtaIso adj1).hom)
    apply (adj1.homEquiv u (F.obj u ⊗ 𝟙_ (ForgetEnrichment V C))).injective
    change adj1Mate adj1 (ρ_ (F.obj u)).inv = -- unfold `centerLiftFunctor` data
      adj1Mate adj1 (F.map (ρ_ u).inv ≫ centerLiftDeltaHom adj1 u (𝟙_ V) ≫
        (F.obj u ◁ (centerLiftEtaIso adj1).hom))
    have hnatL : adj1Mate adj1 (F.map (ρ_ u).inv ≫ centerLiftDeltaHom adj1 u (𝟙_ V) ≫
          (F.obj u ◁ (centerLiftEtaIso adj1).hom)) =
        (ρ_ u).inv ≫ adj1Mate adj1 (centerLiftDeltaHom adj1 u (𝟙_ V) ≫
          (F.obj u ◁ (centerLiftEtaIso adj1).hom)) :=
      Adjunction.homEquiv_naturality_left adj1 _ _
    rw [hnatL, ← id_tensorHom,
      centerLift_deltaHom_comp_tensorHom_mate adj1 (𝟙 (F.obj u)) (centerLiftEtaIso adj1).hom,
      centerLift_etaIso_hom_mate adj1, adj1Mate_id adj1 u]
    have hlr : (VMonoidalCategory.vRightUnitor (V := V) c1).inv =
        (VMonoidalCategory.vLeftUnitor (V := V) c1).inv := by
      -- Unfold definitional equality for rewriting.
      change (ρ_ (𝟙_ (ForgetEnrichment V C))).inv = (λ_ (𝟙_ (ForgetEnrichment V C))).inv
      monoidal
    have hL : adj1Mate adj1 (ρ_ (F.obj u)).inv =
        adj1Unit adj1 u ≫
          ePostComp (V := V) c1 (homToOf (VMonoidalCategory.vRightUnitor (V := V) fu).inv) :=
      Adjunction.homEquiv_unit adj1 (X := u) (Y := F.obj u ⊗ 𝟙_ (ForgetEnrichment V C))
        (ρ_ (F.obj u)).inv
    rw [hL, ← vRightUnitor_naturality_inv c1 fu, hlr, rightUnitor_inv_naturality_assoc,
      ← tensorHom_def_assoc]
    rfl)

/-- `centerLiftFunctor` is strongly unital (`IsIso (η F^Z)`). -/
instance centerLiftFunctor_isIso_eta :
    IsIso (η (centerLiftFunctor hbi adj1)) :=
  centerLift_eta_isIso hbi adj1

/-- `centerLiftFunctor` is oplax braided (`Functor.OplaxBraided`). -/
instance centerLiftFunctor_oplaxBraided :
    (centerLiftFunctor hbi adj1).OplaxBraided where
  braided u v := DrinfeldCenter.hom_ext_f (by
    let c1 := VMonoidalCategory.vUnit (V := V) (C := C)
    let fu := ForgetEnrichment.to V (F.obj u)
    let fv := ForgetEnrichment.to V (F.obj v)
    change F.map (β_ u v).hom ≫ centerLiftDeltaHom adj1 v u = -- unfold `centerLiftFunctor` data
      centerLiftDeltaHom adj1 u v ≫
        (β_ ((centerLiftFunctor hbi adj1).obj u)
          ((centerLiftFunctor hbi adj1).obj v)).hom.toCenterHom.f
    rw [DrinfeldCenter.braiding_hom_f]
    change F.map (β_ u v).hom ≫ centerLiftDeltaHom adj1 v u = -- unfold `centerLiftFunctor` data
      centerLiftDeltaHom adj1 u v ≫ (centerHalfBraiding hbi adj1 v (F.obj u)).hom
    apply (adj1.homEquiv (u ⊗ v) (F.obj v ⊗ F.obj u)).injective
    -- Unfold `centerLiftFunctor` oplax monoidal data.
    change adj1Mate adj1 (F.map (β_ u v).hom ≫ centerLiftDeltaHom adj1 v u) =
      adj1Mate adj1 (centerLiftDeltaHom adj1 u v ≫ (centerHalfBraiding hbi adj1 v (F.obj u)).hom)
    have hnatL : adj1Mate adj1 (F.map (β_ u v).hom ≫ centerLiftDeltaHom adj1 v u) =
        (β_ u v).hom ≫ adj1Mate adj1 (centerLiftDeltaHom adj1 v u) :=
      Adjunction.homEquiv_naturality_left adj1 _ _
    have hnatR : adj1Mate adj1 (centerLiftDeltaHom adj1 u v ≫
          (centerHalfBraiding hbi adj1 v (F.obj u)).hom) =
        adj1Mate adj1 (centerLiftDeltaHom adj1 u v) ≫
          ePostComp (V := V) c1
            (homToOf (a := VMonoidalCategory.vTensorObj V fu fv)
              (b := VMonoidalCategory.vTensorObj V fv fu)
              (centerHalfBraiding hbi adj1 v (F.obj u)).hom) :=
      Adjunction.homEquiv_naturality_right adj1 _ _
    rw [hnatL, centerLift_deltaHom_mate adj1 v u, hnatR,
      centerLift_deltaHom_mate_eq_comp hbi adj1 u v]
    rw [Category.assoc, eComp_ePostComp_eq_whiskerLeft, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.comp_id,
      centerHalfBraiding_hom_mate hbi adj1 v (F.obj u)]
    have hrUnit : bAdjRUnit adj1 fu v =
        (ρ_ v).inv ≫ (adj1Unit adj1 v ⊗ₘ eId V fu) ≫
          VMonoidalCategory.vTensorHom c1 fv fu fu ≫
          ePreComp (V := V) (homToOf (VMonoidalCategory.vLeftUnitor (V := V) fu).inv)
            (VMonoidalCategory.vTensorObj V fv fu) :=
      rUnit_tensor_eq adj1 fu v
    rw [hrUnit, ← Category.assoc (adj1Unit adj1 v ⊗ₘ eId V fu), ← Category.assoc (ρ_ v).inv,
      tensorHom_ePreComp_eComp]
    have hl : adj1Unit adj1 u ≫
        ePostComp (V := V) c1 (homToOf (VMonoidalCategory.vLeftUnitor (V := V) fu).inv) =
        (λ_ u).inv ≫ (eId V c1 ⊗ₘ adj1Unit adj1 u) ≫
          VMonoidalCategory.vTensorHom c1 c1 c1 fu ≫
          ePreComp (V := V) (homToOf (VMonoidalCategory.vLeftUnitor (V := V) c1).inv)
            (VMonoidalCategory.vTensorObj V c1 fu) := by
      rw [← vLeftUnitor_naturality_inv c1 fu, leftUnitor_inv_naturality_assoc,
        ← tensorHom_def'_assoc]
    rw [hl]
    symm
    calc (((λ_ u).inv ≫ (eId V c1 ⊗ₘ adj1Unit adj1 u) ≫
            VMonoidalCategory.vTensorHom c1 c1 c1 fu ≫
            ePreComp (V := V) (homToOf (VMonoidalCategory.vLeftUnitor (V := V) c1).inv)
              (VMonoidalCategory.vTensorObj V c1 fu)) ⊗ₘ
          ((ρ_ v).inv ≫ (adj1Unit adj1 v ⊗ₘ eId V fu) ≫
            VMonoidalCategory.vTensorHom c1 fv fu fu)) ≫
          eComp V c1 (VMonoidalCategory.vTensorObj V c1 fu) (VMonoidalCategory.vTensorObj V fv fu)
        = (((λ_ u).inv ≫ (eId V c1 ⊗ₘ adj1Unit adj1 u) ≫
            VMonoidalCategory.vTensorHom c1 c1 c1 fu) ⊗ₘ
          ((ρ_ v).inv ≫ (adj1Unit adj1 v ⊗ₘ eId V fu) ≫
            VMonoidalCategory.vTensorHom c1 fv fu fu)) ≫
          eComp V (VMonoidalCategory.vTensorObj V c1 c1) (VMonoidalCategory.vTensorObj V c1 fu)
            (VMonoidalCategory.vTensorObj V fv fu) ≫
          ePreComp (V := V) (homToOf (VMonoidalCategory.vLeftUnitor (V := V) c1).inv)
            (VMonoidalCategory.vTensorObj V fv fu) := by
          rw [← Category.assoc (eId V c1 ⊗ₘ adj1Unit adj1 u), ← Category.assoc (λ_ u).inv,
            ← Category.comp_id ((ρ_ v).inv ≫ _),
            ← tensorHom_comp_tensorHom_assoc, tensorHom_id, ← eComp_ePreComp_eq_whiskerRight]
          simp only [Category.comp_id]
          rfl
      _ = (β_ u v).hom ≫ (adj1Unit adj1 v ⊗ₘ adj1Unit adj1 u) ≫
            VMonoidalCategory.vTensorHom c1 fv c1 fu ≫
            ePreComp (V := V) (homToOf (VMonoidalCategory.vLeftUnitor (V := V) c1).inv)
              (VMonoidalCategory.vTensorObj V fv fu) := by
          rw [reassoc_of% (vTensorHom_braid_swap (adj1Unit adj1 u) (adj1Unit adj1 v))])

end CenterLift

end Papers.arxiv_1809_09782
