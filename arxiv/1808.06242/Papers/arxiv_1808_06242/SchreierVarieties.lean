module

public import PaperLib.Algebra.Universal.InfinitaryAlgebra.Variety
public import Papers.arxiv_1808_06242.AbstractIso

/-!
# Generalization to Schreier Primitive Classes

Formalization of the concluding remark and footnote in Walter D. Neumann, *Non-isomorphism of
categories of algebras* (`arXiv:1808.06242v1`, Section 2, lines 163–171): two Schreier primitive
classes (varieties whose subalgebras of free algebras are free) whose free algebras of rank `1`
are not isomorphic to free algebras of any other rank are abstractly isomorphic (or equivalent) as
categories only if they are strictly concretely isomorphic (rationally equivalent).

## Main declarations

- `Papers.arxiv_1808_06242.HasUniqueRankOneFree`,
  `Papers.arxiv_1808_06242.IsRegularRankOneFree`,
  `Papers.arxiv_1808_06242.PrimitiveClass.nonempty_natIso_forget_of_equivalence`,
  `Papers.arxiv_1808_06242.PrimitiveClass.exists_concreteIso_of_catIso`,
  `Papers.arxiv_1808_06242.PrimitiveClass.nonempty_overForgetIso_of_catIso`.

## Source correspondence

- Source file: `main.tex` (`arXiv:1808.06242v1`).
- Section 2, Concluding Remark and Footnote, lines 163–171 (*two Schreier primitive classes whose
  free algebras of rank 1 are not isomorphic to any of higher rank are abstractly isomorphic as
  categories if and only if they are rationally equivalent*): `HasUniqueRankOneFree`,
  `IsRegularRankOneFree`, `PrimitiveClass.nonempty_natIso_forget_of_equivalence`,
  `PrimitiveClass.exists_concreteIso_of_catIso`, `PrimitiveClass.nonempty_overForgetIso_of_catIso`.
-/

@[expose] public section

namespace Papers.arxiv_1808_06242

open PaperLib.UniversalAlgebra CategoryTheory CategoryTheory.Limits Cardinal Opposite

section SchreierVarieties
universe u v

/-- A primitive class `V` has *unique rank-1 free algebra* if `V.FreeAlg PUnit.{u + 1}` is not
isomorphic in `V.ModelCat` to `V.FreeAlg Y` for any generator type `Y` of cardinality `≠ 1`. -/
def HasUniqueRankOneFree {Δ : OpSignature.{u, u}} (V : PrimitiveClass Δ) : Prop :=
  ∀ Y : Type u, Nonempty (V.FreeAlg PUnit.{u + 1} ≅ V.FreeAlg Y) → Nonempty (PUnit.{u + 1} ≃ Y)

/-- A regular-projective object `P` in `C` is *regularly rank-1 free* if `P` is regular-projective,
not initial, and in any binary coproduct decomposition `P ≅ Q₁ ⨿ Q₂` with `Q₁, Q₂`
regular-projective, at least one of `Q₁, Q₂` is initial. -/
def IsRegularRankOneFree {C : Type u} [Category.{v} C] (P : C) : Prop :=
  IsRegularProjective P ∧ ¬ Nonempty (IsInitial P) ∧
    ∀ (Q₁ Q₂ : C) (inl : Q₁ ⟶ P) (inr : Q₂ ⟶ P),
      Nonempty (IsColimit (BinaryCofan.mk inl inr)) →
      IsRegularProjective Q₁ → IsRegularProjective Q₂ →
      Nonempty (IsInitial Q₁) ∨ Nonempty (IsInitial Q₂)

private noncomputable def varietyIsInitialOfEquivalence {C D : Type*} [Category* C] [Category* D]
    (E : C ≌ D) {X : C} (hX : IsInitial X) : IsInitial (E.functor.obj X) :=
  (IsInitial.isInitialIffObj E.functor X) hX

private noncomputable def varietyFreeAlgIsoOfEquiv {Δ : OpSignature.{u, u}}
    (V : PrimitiveClass Δ) {X Y : Type u} (e : X ≃ Y) : V.FreeAlg X ≅ V.FreeAlg Y where
  hom := V.freeHomEquiv.symm (V.iot Y ∘ e)
  inv := V.freeHomEquiv.symm (V.iot X ∘ e.symm)
  hom_inv_id := V.freeAlg_hom_ext fun x ↦ by
    change V.freeHomEquiv.symm (V.iot X ∘ e.symm) (V.iot Y (e x)) = V.iot X x
    exact congrArg (V.iot X) (e.symm_apply_apply x)
  inv_hom_id := V.freeAlg_hom_ext fun y ↦ by
    change V.freeHomEquiv.symm (V.iot Y ∘ e) (V.iot X (e.symm y)) = V.iot Y y
    exact congrArg (V.iot Y) (e.apply_symm_apply y)

private noncomputable def varietyFreeAlgSumIsColimit {Δ : OpSignature.{u, u}}
    (V : PrimitiveClass Δ) (X₁ X₂ : Type u) :
    IsColimit (BinaryCofan.mk
      (V.freeHomEquiv.symm (V.iot (X₁ ⊕ X₂) ∘ Sum.inl) : V.FreeAlg X₁ ⟶ V.FreeAlg (X₁ ⊕ X₂))
      (V.freeHomEquiv.symm (V.iot (X₁ ⊕ X₂) ∘ Sum.inr) : V.FreeAlg X₂ ⟶ V.FreeAlg (X₁ ⊕ X₂))) :=
  BinaryCofan.isColimitMk
    (fun s ↦ V.freeHomEquiv.symm (Sum.elim (fun x₁ ↦ s.inl (V.iot X₁ x₁))
      (fun x₂ ↦ s.inr (V.iot X₂ x₂))))
    (fun _ ↦ V.freeAlg_hom_ext fun _ ↦ rfl)
    (fun _ ↦ V.freeAlg_hom_ext fun _ ↦ rfl)
    (fun _ m hml hmr ↦ V.freeAlg_hom_ext fun z ↦ by
      cases z with
      | inl x₁ => exact ConcreteCategory.congr_hom hml (V.iot X₁ x₁)
      | inr x₂ => exact ConcreteCategory.congr_hom hmr (V.iot X₂ x₂))

private theorem isRegularRankOneFree_freeUnit {Δ : OpSignature.{u, u}} {V : PrimitiveClass Δ}
    (hV : V.IsSchreier) (hRank1 : HasUniqueRankOneFree V) :
    IsRegularRankOneFree (V.FreeAlg PUnit.{u + 1}) := by
  refine ⟨V.isRegularProjective_freeAlg PUnit.{u + 1}, ?_, ?_⟩
  · rintro ⟨hInit⟩
    have e10 : V.FreeAlg PUnit.{u + 1} ≅ V.FreeAlg PEmpty.{u + 1} :=
      hInit.uniqueUpToIso V.isInitialFreeEmpty
    obtain ⟨eq10⟩ := hRank1 PEmpty.{u + 1} ⟨e10⟩
    exact PEmpty.elim (eq10 PUnit.unit)
  · intro Q₁ Q₂ inl inr ⟨hc⟩ hQ₁ hQ₂
    obtain ⟨Y₁, ⟨e₁⟩⟩ := hV.exists_iso_freeAlg_of_isRegularProjective hQ₁
    obtain ⟨Y₂, ⟨e₂⟩⟩ := hV.exists_iso_freeAlg_of_isRegularProjective hQ₂
    let hc' : IsColimit (BinaryCofan.mk (e₁.inv ≫ inl) (e₂.inv ≫ inr)) :=
      BinaryCofan.isColimitMk
        (fun s ↦ hc.desc (BinaryCofan.mk (e₁.hom ≫ s.inl) (e₂.hom ≫ s.inr)))
        (fun s ↦ by
          rw [Category.assoc]
          have hfac : inl ≫ hc.desc (BinaryCofan.mk (e₁.hom ≫ s.inl) (e₂.hom ≫ s.inr)) =
              e₁.hom ≫ s.inl := hc.fac (BinaryCofan.mk _ _) ⟨WalkingPair.left⟩
          rw [hfac, Iso.inv_hom_id_assoc])
        (fun s ↦ by
          rw [Category.assoc]
          have hfac : inr ≫ hc.desc (BinaryCofan.mk (e₁.hom ≫ s.inl) (e₂.hom ≫ s.inr)) =
              e₂.hom ≫ s.inr := hc.fac (BinaryCofan.mk _ _) ⟨WalkingPair.right⟩
          rw [hfac, Iso.inv_hom_id_assoc])
        (fun s m hml hmr ↦ hc.hom_ext fun j ↦ by
          rcases j with ⟨_ | _⟩
          · rw [hc.fac]
            change inl ≫ m = e₁.hom ≫ s.inl
            rw [← Iso.inv_comp_eq, ← Category.assoc]
            exact hml
          · rw [hc.fac]
            change inr ≫ m = e₂.hom ≫ s.inr
            rw [← Iso.inv_comp_eq, ← Category.assoc]
            exact hmr)
    let eSum : V.FreeAlg PUnit.{u + 1} ≅ V.FreeAlg (Y₁ ⊕ Y₂) :=
      hc'.coconePointUniqueUpToIso (varietyFreeAlgSumIsColimit V Y₁ Y₂)
    obtain ⟨eqSum⟩ := hRank1 (Y₁ ⊕ Y₂) ⟨eSum⟩
    cases h0 : eqSum PUnit.unit with
    | inl y₁ =>
      have hY₂ : IsEmpty Y₂ := ⟨fun y₂ ↦ by
        have hsym := eqSum.apply_symm_apply (Sum.inr y₂)
        rw [Subsingleton.elim (eqSum.symm (Sum.inr y₂)) PUnit.unit, h0] at hsym
        cases hsym⟩
      have e₂0 : Q₂ ≅ V.FreeAlg PEmpty.{u + 1} :=
        e₂ ≪≫ varietyFreeAlgIsoOfEquiv V (Equiv.equivOfIsEmpty Y₂ PEmpty.{u + 1})
      exact Or.inr ⟨V.isInitialFreeEmpty.ofIso e₂0.symm⟩
    | inr y₂ =>
      have hY₁ : IsEmpty Y₁ := ⟨fun y₁ ↦ by
        have hsym := eqSum.apply_symm_apply (Sum.inl y₁)
        rw [Subsingleton.elim (eqSum.symm (Sum.inl y₁)) PUnit.unit, h0] at hsym
        cases hsym⟩
      have e₁0 : Q₁ ≅ V.FreeAlg PEmpty.{u + 1} :=
        e₁ ≪≫ varietyFreeAlgIsoOfEquiv V (Equiv.equivOfIsEmpty Y₁ PEmpty.{u + 1})
      exact Or.inl ⟨V.isInitialFreeEmpty.ofIso e₁0.symm⟩

private theorem nonempty_iso_freeUnit_of_isRegularRankOneFree {Δ : OpSignature.{u, u}}
    {V : PrimitiveClass Δ} (hV : V.IsSchreier) (hRank1 : HasUniqueRankOneFree V)
    {P : V.ModelCat} (hP : IsRegularRankOneFree P) :
    Nonempty (P ≅ V.FreeAlg PUnit.{u + 1}) := by
  obtain ⟨X, ⟨eX⟩⟩ := hV.exists_iso_freeAlg_of_isRegularProjective hP.1
  have hXne : Nonempty X := by
    by_contra hXe
    have : IsEmpty X := not_nonempty_iff.mp hXe
    have e0 : P ≅ V.FreeAlg PEmpty.{u + 1} :=
      eX ≪≫ varietyFreeAlgIsoOfEquiv V (Equiv.equivOfIsEmpty X PEmpty.{u + 1})
    exact hP.2.1 ⟨V.isInitialFreeEmpty.ofIso e0.symm⟩
  have hXsub : Subsingleton X := by
    classical
    refine ⟨fun x₁ x₂ ↦ ?_⟩
    by_contra hne
    let Y := { x : X // x ≠ x₁ }
    have hYne : Nonempty Y := ⟨⟨x₂, Ne.symm hne⟩⟩
    let eqSum : X ≃ PUnit.{u + 1} ⊕ Y :=
      { toFun := fun x ↦ if hx : x = x₁ then Sum.inl PUnit.unit else Sum.inr ⟨x, hx⟩
        invFun := Sum.elim (fun _ ↦ x₁) Subtype.val
        left_inv := fun x ↦ by dsimp only; split_ifs with hx <;> simp [hx]
        right_inv := fun z ↦ by
          cases z with
          | inl u => simp
          | inr y =>
            dsimp only
            split_ifs with h
            · exact (y.2 h).elim
            · rfl }
    let eSum : P ≅ V.FreeAlg (PUnit.{u + 1} ⊕ Y) := eX ≪≫ varietyFreeAlgIsoOfEquiv V eqSum
    let inl : V.FreeAlg PUnit.{u + 1} ⟶ P :=
      V.freeHomEquiv.symm (V.iot (PUnit.{u + 1} ⊕ Y) ∘ Sum.inl) ≫ eSum.inv
    let inr : V.FreeAlg Y ⟶ P :=
      V.freeHomEquiv.symm (V.iot (PUnit.{u + 1} ⊕ Y) ∘ Sum.inr) ≫ eSum.inv
    let hc : IsColimit (BinaryCofan.mk inl inr) :=
      BinaryCofan.isColimitMk
        (fun s ↦ eSum.hom ≫ (varietyFreeAlgSumIsColimit V PUnit.{u + 1} Y).desc s)
        (fun s ↦ by
          dsimp only [inl]
          rw [Category.assoc, Iso.inv_hom_id_assoc]
          exact (varietyFreeAlgSumIsColimit V PUnit.{u + 1} Y).fac s ⟨WalkingPair.left⟩)
        (fun s ↦ by
          dsimp only [inr]
          rw [Category.assoc, Iso.inv_hom_id_assoc]
          exact (varietyFreeAlgSumIsColimit V PUnit.{u + 1} Y).fac s ⟨WalkingPair.right⟩)
        (fun s m hml hmr ↦ by
          rw [← Iso.inv_comp_eq]
          refine (varietyFreeAlgSumIsColimit V PUnit.{u + 1} Y).hom_ext fun j ↦ ?_
          rcases j with ⟨_ | _⟩
          · rw [(varietyFreeAlgSumIsColimit V PUnit.{u + 1} Y).fac]
            change V.freeHomEquiv.symm (V.iot (PUnit.{u + 1} ⊕ Y) ∘ Sum.inl) ≫ eSum.inv ≫ m = s.inl
            rw [← Category.assoc]; exact hml
          · rw [(varietyFreeAlgSumIsColimit V PUnit.{u + 1} Y).fac]
            change V.freeHomEquiv.symm (V.iot (PUnit.{u + 1} ⊕ Y) ∘ Sum.inr) ≫ eSum.inv ≫ m = s.inr
            rw [← Category.assoc]; exact hmr)
    rcases hP.2.2 (V.FreeAlg PUnit.{u + 1}) (V.FreeAlg Y) inl inr ⟨hc⟩
      (V.isRegularProjective_freeAlg _) (V.isRegularProjective_freeAlg _) with ⟨⟨h1⟩⟩ | ⟨⟨h2⟩⟩
    · have e10 : V.FreeAlg PUnit.{u + 1} ≅ V.FreeAlg PEmpty.{u + 1} :=
        h1.uniqueUpToIso V.isInitialFreeEmpty
      obtain ⟨eq10⟩ := hRank1 PEmpty.{u + 1} ⟨e10⟩
      exact PEmpty.elim (eq10 PUnit.unit)
    · have e20 : V.FreeAlg Y ≅ V.FreeAlg PEmpty.{u + 1} :=
        h2.uniqueUpToIso V.isInitialFreeEmpty
      obtain ⟨y₀⟩ := hYne
      let yInit : IsInitial (V.FreeAlg Y) := V.isInitialFreeEmpty.ofIso e20.symm
      have e1y : V.FreeAlg PUnit.{u + 1} ≅ V.FreeAlg Y :=
        { hom := V.freeHomEquiv.symm (fun _ ↦ V.iot Y y₀)
          inv := yInit.to (V.FreeAlg PUnit.{u + 1})
          hom_inv_id := V.freeAlg_hom_ext fun ⟨⟩ ↦ by
            have hto : yInit.to (V.FreeAlg PUnit.{u + 1}) =
                V.freeHomEquiv.symm (fun _ ↦ V.iot PUnit.{u + 1} PUnit.unit) :=
              yInit.hom_ext _ _
            exact ConcreteCategory.congr_hom hto (V.iot Y y₀)
          inv_hom_id := yInit.hom_ext _ _ }
      have e10 : V.FreeAlg PUnit.{u + 1} ≅ V.FreeAlg PEmpty.{u + 1} := e1y ≪≫ e20
      obtain ⟨eq10⟩ := hRank1 PEmpty.{u + 1} ⟨e10⟩
      exact PEmpty.elim (eq10 PUnit.unit)
  obtain ⟨x₀⟩ := hXne
  let _ : Unique X := ⟨⟨x₀⟩, fun x ↦ Subsingleton.elim x x₀⟩
  exact ⟨eX ≪≫ varietyFreeAlgIsoOfEquiv V (Equiv.equivPUnit X)⟩

private theorem isRegularRankOneFree_of_equivalence {C D : Type*} [Category* C] [Category* D]
    (E : C ≌ D) {P : C} (hP : IsRegularRankOneFree P) :
    IsRegularRankOneFree (E.functor.obj P) := by
  refine ⟨hP.1.of_equivalence E, ?_, ?_⟩
  · rintro ⟨hInit⟩
    exact hP.2.1 ⟨(varietyIsInitialOfEquivalence E.symm hInit).ofIso (E.unitIso.app P).symm⟩
  · intro Q₁ Q₂ inl inr ⟨hc⟩ hQ₁ hQ₂
    let _ : PreservesColimitsOfSize.{0, 0} E.inverse :=
      E.symm.toAdjunction.leftAdjoint_preservesColimits
    have hcInv : IsColimit (E.inverse.mapCocone (BinaryCofan.mk inl inr)) :=
      isColimitOfPreserves E.inverse hc
    let mkCocone : ∀ (s : BinaryCofan (E.inverse.obj Q₁) (E.inverse.obj Q₂)),
        Cocone (pair Q₁ Q₂ ⋙ E.inverse) := fun s ↦
      { pt := E.inverse.obj (E.functor.obj s.pt)
        ι :=
          { app := fun j ↦ by
              rcases j with ⟨_ | _⟩
              · exact s.inl ≫ E.unitIso.hom.app s.pt
              · exact s.inr ≫ E.unitIso.hom.app s.pt
            naturality := fun j₁ j₂ f ↦ by
              rcases j₁ with ⟨_ | _⟩ <;> rcases j₂ with ⟨_ | _⟩ <;> rcases f with ⟨⟨⟩⟩ <;> simp } }
    let hc' : IsColimit (BinaryCofan.mk
        (E.inverse.map inl ≫ E.unitIso.inv.app P)
        (E.inverse.map inr ≫ E.unitIso.inv.app P)) :=
      BinaryCofan.isColimitMk
        (fun s ↦ E.unitIso.hom.app P ≫ hcInv.desc (mkCocone s) ≫ E.unitIso.inv.app s.pt)
        (fun s ↦ by
          rw [Category.assoc, Iso.inv_hom_id_app_assoc, ← Category.assoc]
          calc (E.inverse.map inl ≫ hcInv.desc (mkCocone s)) ≫ E.unitIso.inv.app s.pt
              = ((E.inverse.mapCocone (BinaryCofan.mk inl inr)).ι.app ⟨WalkingPair.left⟩ ≫
                  hcInv.desc (mkCocone s)) ≫ E.unitIso.inv.app s.pt := rfl
            _ = (s.inl ≫ E.unitIso.hom.app s.pt) ≫ E.unitIso.inv.app s.pt := by
                  rw [hcInv.fac (mkCocone s) ⟨WalkingPair.left⟩]
            _ = s.inl := by simp)
        (fun s ↦ by
          rw [Category.assoc, Iso.inv_hom_id_app_assoc, ← Category.assoc]
          calc (E.inverse.map inr ≫ hcInv.desc (mkCocone s)) ≫ E.unitIso.inv.app s.pt
              = ((E.inverse.mapCocone (BinaryCofan.mk inl inr)).ι.app ⟨WalkingPair.right⟩ ≫
                  hcInv.desc (mkCocone s)) ≫ E.unitIso.inv.app s.pt := rfl
            _ = (s.inr ≫ E.unitIso.hom.app s.pt) ≫ E.unitIso.inv.app s.pt := by
                  rw [hcInv.fac (mkCocone s) ⟨WalkingPair.right⟩]
            _ = s.inr := by simp)
        (fun s m hml hmr ↦ by
          have hm' : E.unitIso.inv.app P ≫ m ≫ E.unitIso.hom.app s.pt =
              hcInv.desc (mkCocone s) := by
            refine hcInv.hom_ext fun j ↦ ?_
            rcases j with ⟨_ | _⟩
            · rw [hcInv.fac (mkCocone s) ⟨WalkingPair.left⟩]
              change E.inverse.map inl ≫ E.unitIso.inv.app P ≫ m ≫ E.unitIso.hom.app s.pt =
                s.inl ≫ E.unitIso.hom.app s.pt
              rw [← Category.assoc, ← Category.assoc]
              exact congrArg (· ≫ E.unitIso.hom.app s.pt) hml
            · rw [hcInv.fac (mkCocone s) ⟨WalkingPair.right⟩]
              change E.inverse.map inr ≫ E.unitIso.inv.app P ≫ m ≫ E.unitIso.hom.app s.pt =
                s.inr ≫ E.unitIso.hom.app s.pt
              rw [← Category.assoc, ← Category.assoc]
              exact congrArg (· ≫ E.unitIso.hom.app s.pt) hmr
          calc m = E.unitIso.hom.app P ≫ (E.unitIso.inv.app P ≫ m ≫ E.unitIso.hom.app s.pt) ≫
                  E.unitIso.inv.app s.pt := by simp
            _ = E.unitIso.hom.app P ≫ hcInv.desc (mkCocone s) ≫
                  E.unitIso.inv.app s.pt := by rw [hm'])
    rcases hP.2.2 (E.inverse.obj Q₁) (E.inverse.obj Q₂)
      (E.inverse.map inl ≫ E.unitIso.inv.app P) (E.inverse.map inr ≫ E.unitIso.inv.app P)
      ⟨hc'⟩ (hQ₁.of_equivalence E.symm) (hQ₂.of_equivalence E.symm) with ⟨⟨h1⟩⟩ | ⟨⟨h2⟩⟩
    · exact Or.inl ⟨(varietyIsInitialOfEquivalence E h1).ofIso (E.counitIso.app Q₁)⟩
    · exact Or.inr ⟨(varietyIsInitialOfEquivalence E h2).ofIso (E.counitIso.app Q₂)⟩

private def varietyCoyonedaEquivIso {C D : Type u} [Category.{v} C] [Category.{v} D]
    (E : C ≌ D) (P : C) :
    coyoneda.obj (op P) ≅ E.functor ⋙ coyoneda.obj (op (E.functor.obj P)) :=
  NatIso.ofComponents
    (fun _ ↦ Equiv.toIso
      { toFun := fun f ↦ E.functor.map f
        invFun := fun g ↦ E.fullyFaithfulFunctor.preimage g
        left_inv := fun f ↦ E.fullyFaithfulFunctor.preimage_map f
        right_inv := fun g ↦ E.fullyFaithfulFunctor.map_preimage g })
    (fun h ↦ by
      ext f
      exact E.functor.map_comp f h)

/-- **Schreier Primitive Class Generalization (Equivalence Form)**: if `V` and `V'` are Schreier
primitive classes whose rank-1 free algebras are not isomorphic to free algebras of any other rank,
then any categorical equivalence `E : V.ModelCat ≌ V'.ModelCat` admits a natural isomorphism
`forget V.ModelCat ≅ E.functor ⋙ forget V'.ModelCat`. -/
theorem PrimitiveClass.nonempty_natIso_forget_of_equivalence
    {Δ Δ' : OpSignature.{u, u}} {V : PrimitiveClass Δ} {V' : PrimitiveClass Δ'}
    (hV : V.IsSchreier) (hV' : V'.IsSchreier)
    (hRank1 : HasUniqueRankOneFree V) (hRank1' : HasUniqueRankOneFree V')
    (E : V.ModelCat ≌ V'.ModelCat) :
    Nonempty (forget V.ModelCat ≅ E.functor ⋙ forget V'.ModelCat) := by
  have h1 : IsRegularRankOneFree (E.functor.obj (V.FreeAlg PUnit.{u + 1})) :=
    isRegularRankOneFree_of_equivalence E (isRegularRankOneFree_freeUnit hV hRank1)
  obtain ⟨ψ⟩ := nonempty_iso_freeUnit_of_isRegularRankOneFree hV' hRank1' h1
  refine ⟨V.forgetIsoCoyonedaFreeUnit ≪≫
    varietyCoyonedaEquivIso E (V.FreeAlg PUnit.{u + 1}) ≪≫
    Functor.isoWhiskerLeft E.functor (coyoneda.mapIso ψ.symm.op) ≪≫
    Functor.isoWhiskerLeft E.functor V'.forgetIsoCoyonedaFreeUnit.symm⟩

/-- **Schreier Primitive Class Generalization (Isomorphism Form)**: two Schreier primitive classes
whose rank-1 free algebras are not isomorphic to free algebras of any other rank are abstractly
isomorphic as categories only if they are strictly concretely isomorphic (rationally equivalent). -/
theorem PrimitiveClass.exists_concreteIso_of_catIso
    {Δ Δ' : OpSignature.{u, u}} {V : PrimitiveClass Δ} {V' : PrimitiveClass Δ'}
    (hV : V.IsSchreier) (hV' : V'.IsSchreier)
    (hRank1 : HasUniqueRankOneFree V) (hRank1' : HasUniqueRankOneFree V')
    (e : Cat.of V.ModelCat ≅ Cat.of V'.ModelCat) :
    ∃ e' : Cat.of V.ModelCat ≅ Cat.of V'.ModelCat,
      e'.hom.toFunctor ⋙ forget V'.ModelCat = forget V.ModelCat := by
  obtain ⟨η⟩ := PrimitiveClass.nonempty_natIso_forget_of_equivalence hV hV' hRank1 hRank1'
    (Cat.equivOfIso e)
  exact PrimitiveClass.ModelCat.exists_strictConcreteIso_of_natIso e η

/-- **Schreier Primitive Class Generalization (Slice Form)**: under the hypotheses of
`PrimitiveClass.exists_concreteIso_of_catIso`, an isomorphism
`Cat.of V.ModelCat ≅ Cat.of V'.ModelCat` upgrades to an isomorphism in `Over (Cat.of (Type u))`. -/
theorem PrimitiveClass.nonempty_overForgetIso_of_catIso
    {Δ Δ' : OpSignature.{u, u}} {V : PrimitiveClass Δ} {V' : PrimitiveClass Δ'}
    (hV : V.IsSchreier) (hV' : V'.IsSchreier)
    (hRank1 : HasUniqueRankOneFree V) (hRank1' : HasUniqueRankOneFree V')
    (e : Cat.of V.ModelCat ≅ Cat.of V'.ModelCat) :
    Nonempty (Over.mk (forget V.ModelCat).toCatHom ≅ Over.mk (forget V'.ModelCat).toCatHom) :=
  let ⟨e', he'⟩ := PrimitiveClass.exists_concreteIso_of_catIso hV hV' hRank1 hRank1' e
  ⟨Over.isoMk e' (Cat.ext he')⟩

end SchreierVarieties

end Papers.arxiv_1808_06242
