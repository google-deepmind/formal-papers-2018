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

/-!
# A Centrally Closed `V`-Monoidal Category that is not Biclosed

The corrected Theorem 1.1 of Morrison–Penneys–Plavnik (`arXiv:1809.09782v1`) assumes
`IsCentralClosedVMonoidal V C`: `C` is closed, and the canonical morphisms
`e_{a, F(v)} : a ⊗ F(v) → F(v) ⊗ a` are invertible for a left adjoint `F ⊣ R_{1_C}`. Biclosed
`V`-monoidal categories satisfy this hypothesis (`IsBiclosedVMonoidal.isCentralClosed`). This
module shows that the converse fails, so the hypothesis is strictly weaker than biclosedness.

Take `V = BoolPoset` and `C = Diamond`, the 4-element poset `⊥ < u, z < ⊤` with `u` and `z`
incomparable. The monoidal product has unit `u`, makes `⊥` absorbing on both sides, and is the
left-zero band on `{z, ⊤}` (`x ⊗ y = x` for `x, y ∈ {z, ⊤}`). Then:

- `Diamond` is left-closed (`diamond_isClosedVMonoidal`) and tensored (`diamond_isTensored`);
- `Diamond` is not right-closed (`diamond_not_isRightClosedVMonoidal`): `- ⊗ z` sends
  `u ↦ z`, `z ↦ z` and `⊤ = u ∨ z ↦ ⊤ ≠ z ∨ z`, so it does not preserve joins; hence `Diamond`
  is not biclosed (`diamond_not_isBiclosedVMonoidal`);
- `Diamond` is centrally closed (`diamond_isCentralClosedVMonoidal`): the left adjoint `F` of
  `R_{1_C}` sends `false ↦ ⊥` and `true ↦ u`, and both `⊥` and `u` commute with every object, so
  each `e_{a, F(v)}` is a morphism between equal objects of a poset.

A computer search over all monotone, associative, unital products on posets with at most three
elements finds no centrally closed example that fails to be right-closed, so `Diamond` is a
smallest such example.
-/

namespace Papers.arxiv_1809_09782

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.EnrichedCategory

public section

section CentralClosedExample

/-- The 4-element poset `⊥ < u, z < ⊤` with `u` and `z` incomparable. -/
inductive Diamond : Type
  | bot
  | u
  | z
  | top
deriving DecidableEq

/-- The partial order on `Diamond` as a Boolean-valued relation. -/
@[expose]
def Diamond.leBool : Diamond → Diamond → Bool
  | .bot, _ => true
  | .u, .u => true
  | .z, .z => true
  | _, .top => true
  | _, _ => false

/-- The product on `Diamond`: unit `u`, absorbing `⊥`, and `x ⊗ y = x` on `{z, ⊤}`. -/
@[expose]
def Diamond.mul : Diamond → Diamond → Diamond
  | .bot, _ => .bot
  | _, .bot => .bot
  | .u, y => y
  | x, .u => x
  | .z, _ => .z
  | .top, _ => .top

/-- `Diamond` enriched over `BoolPoset` via `a ⟶[BoolPoset] b := ⟨a.leBool b⟩`. -/
instance instEnrichedCategoryDiamond : EnrichedCategory BoolPoset Diamond where
  Hom a b := ⟨a.leBool b⟩
  id a := ⟨by cases a <;> decide⟩
  comp a b c := ⟨by cases a <;> cases b <;> cases c <;> decide⟩
  id_comp _ _ := boolPoset_hom_ext _ _
  comp_id _ _ := boolPoset_hom_ext _ _
  assoc _ _ _ _ := boolPoset_hom_ext _ _

/-- Strict `BoolPoset`-monoidal structure on `Diamond` with product `Diamond.mul`, unit `u`. -/
instance instVMonoidalCategoryDiamond : VMonoidalCategory BoolPoset Diamond where
  vTensorObj a b := a.mul b
  vTensorHom a₁ a₂ b₁ b₂ := ⟨by
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> decide⟩
  vTensorHom_id _ _ := boolPoset_hom_ext _ _
  vTensorHom_comp _ _ _ _ _ _ := boolPoset_hom_ext _ _
  vUnit := .u
  vAssociator a b c :=
    { hom := ForgetEnrichment.homOf BoolPoset ⟨by cases a <;> cases b <;> cases c <;> decide⟩
      inv := ForgetEnrichment.homOf BoolPoset ⟨by cases a <;> cases b <;> cases c <;> decide⟩
      hom_inv_id := by
        apply forgetEnrichment_hom_ext (V := BoolPoset); exact boolPoset_hom_ext _ _
      inv_hom_id := by
        apply forgetEnrichment_hom_ext (V := BoolPoset); exact boolPoset_hom_ext _ _ }
  vLeftUnitor a :=
    { hom := ForgetEnrichment.homOf BoolPoset ⟨by cases a <;> decide⟩
      inv := ForgetEnrichment.homOf BoolPoset ⟨by cases a <;> decide⟩
      hom_inv_id := by
        apply forgetEnrichment_hom_ext (V := BoolPoset); exact boolPoset_hom_ext _ _
      inv_hom_id := by
        apply forgetEnrichment_hom_ext (V := BoolPoset); exact boolPoset_hom_ext _ _ }
  vRightUnitor a :=
    { hom := ForgetEnrichment.homOf BoolPoset ⟨by cases a <;> decide⟩
      inv := ForgetEnrichment.homOf BoolPoset ⟨by cases a <;> decide⟩
      hom_inv_id := by
        apply forgetEnrichment_hom_ext (V := BoolPoset); exact boolPoset_hom_ext _ _
      inv_hom_id := by
        apply forgetEnrichment_hom_ext (V := BoolPoset); exact boolPoset_hom_ext _ _ }
  vAssociator_naturality _ _ _ _ _ _ := boolPoset_hom_ext _ _
  vLeftUnitor_naturality _ _ := boolPoset_hom_ext _ _
  vRightUnitor_naturality _ _ := boolPoset_hom_ext _ _
  vPentagon _ _ _ _ := by
    apply forgetEnrichment_hom_ext (V := BoolPoset); exact boolPoset_hom_ext _ _
  vTriangle _ _ := by
    apply forgetEnrichment_hom_ext (V := BoolPoset); exact boolPoset_hom_ext _ _

/-- Right `BoolPoset`-adjoint `[a, -]` to `a ⊗ -` on `Diamond`. -/
@[expose]
def diamondLeftIhomObj : Diamond → Diamond → Diamond
  | .bot, _ => .top
  | .u, c => c
  | .z, .z => .top
  | .z, .top => .top
  | .z, _ => .bot
  | .top, .top => .top
  | .top, _ => .bot

/-- `Diamond` is **left-closed**: every `a ⊗ -` admits a right `BoolPoset`-adjoint. -/
theorem diamond_isClosedVMonoidal : IsClosedVMonoidal BoolPoset Diamond := fun a => by
  refine ⟨{
    obj := diamondLeftIhomObj a
    map := fun b c => ⟨by cases a <;> cases b <;> cases c <;> decide⟩
    map_id := fun _ => boolPoset_hom_ext _ _
    map_comp := fun _ _ _ => boolPoset_hom_ext _ _ }, ⟨{
    homIso := fun b c =>
      { hom := ⟨by cases a <;> cases b <;> cases c <;> decide⟩
        inv := ⟨by cases a <;> cases b <;> cases c <;> decide⟩
        hom_inv_id := boolPoset_hom_ext _ _
        inv_hom_id := boolPoset_hom_ext _ _ }
    naturality_left := fun _ _ _ => boolPoset_hom_ext _ _
    naturality_right := fun _ _ _ => boolPoset_hom_ext _ _ }⟩⟩

attribute [local instance] MonoidalClosed.enrichedCategorySelf

/-- `Diamond` is **tensored** over `BoolPoset` (`a ◁ false = ⊥`, `a ◁ true = a`). -/
theorem diamond_isTensored : IsTensored BoolPoset Diamond := fun a => by
  refine ⟨{
    obj := fun v => if v.val then a else .bot
    map := fun u v => ⟨by
      cases u with | mk bu => cases v with | mk bv =>
      cases bu <;> cases bv <;> cases a <;> decide⟩
    map_id := fun _ => boolPoset_hom_ext _ _
    map_comp := fun _ _ _ => boolPoset_hom_ext _ _ }, ⟨{
    homIso := fun v b =>
      { hom := ⟨by cases v with | mk bv => cases bv <;> cases a <;> cases b <;> decide⟩
        inv := ⟨by cases v with | mk bv => cases bv <;> cases a <;> cases b <;> decide⟩
        hom_inv_id := boolPoset_hom_ext _ _
        inv_hom_id := boolPoset_hom_ext _ _ }
    naturality_left := fun _ _ _ => boolPoset_hom_ext _ _
    naturality_right := fun _ _ _ => boolPoset_hom_ext _ _ }⟩⟩

/-- `Diamond` is **not** right-closed: a right adjoint `R` of `- ⊗ z` would satisfy
`u, z ≤ R z` (as `u ⊗ z = z ⊗ z = z`), hence `⊤ ≤ R z`, hence `⊤ = ⊤ ⊗ z ≤ z`. -/
theorem diamond_not_isRightClosedVMonoidal : ¬ IsRightClosedVMonoidal BoolPoset Diamond := by
  intro h
  obtain ⟨R, ⟨vadj⟩⟩ := h .z
  have h1 := (vadj.homIso .u .z).hom.down
  have h2 := (vadj.homIso .z .z).hom.down
  have h3 := (vadj.homIso .top .z).inv.down
  -- Unfold Boolean-enriched hom/tensor definitions.
  change Diamond.leBool .z .z ≤ Diamond.leBool .u (R.obj .z) at h1
  change Diamond.leBool .z .z ≤ Diamond.leBool .z (R.obj .z) at h2
  change Diamond.leBool .top (R.obj .z) ≤ Diamond.leBool .top .z at h3
  revert h1 h2 h3
  cases R.obj Diamond.z <;> decide

/-- Hence `Diamond` is not biclosed. -/
theorem diamond_not_isBiclosedVMonoidal : ¬ IsBiclosedVMonoidal BoolPoset Diamond :=
  fun h => diamond_not_isRightClosedVMonoidal h.right

/-- Explicit left `BoolPoset`-adjoint `L₁ : BoolPoset → Diamond` to `R^{1_C}` (`false ↦ ⊥`,
`true ↦ u`). -/
@[expose]
def diamondUnitLeftVFun : EnrichedFunctor BoolPoset BoolPoset Diamond where
  obj v := if v.val then .u else .bot
  map u v := ⟨by cases u with | mk bu => cases v with | mk bv => cases bu <;> cases bv <;> decide⟩
  map_id _ := boolPoset_hom_ext _ _
  map_comp _ _ _ := boolPoset_hom_ext _ _

/-- `V`-adjunction `L₁ ⊣_V R^{1_C}` for `Diamond`. -/
@[expose]
def diamondUnitLeftVAdj :
    VAdjunction diamondUnitLeftVFun
      (vRepFunctor BoolPoset Diamond (VMonoidalCategory.vUnit BoolPoset)) where
  homIso v a :=
    { hom := ⟨by cases v with | mk bv => cases bv <;> cases a <;> decide⟩
      inv := ⟨by cases v with | mk bv => cases bv <;> cases a <;> decide⟩
      hom_inv_id := boolPoset_hom_ext _ _
      inv_hom_id := boolPoset_hom_ext _ _ }
  naturality_left _ _ _ := boolPoset_hom_ext _ _
  naturality_right _ _ _ := boolPoset_hom_ext _ _

/-- In the thin category `Diamond^V`, a morphism `X ⟶ Y` is invertible as soon as `Y ≤ X`. -/
private lemma diamond_isIso_of_le {X Y : ForgetEnrichment BoolPoset Diamond} (f : X ⟶ Y)
    (h : (ForgetEnrichment.to BoolPoset Y).leBool (ForgetEnrichment.to BoolPoset X) = true) :
    IsIso f :=
  ⟨ForgetEnrichment.homOf BoolPoset ⟨fun _ => h⟩,
    forgetEnrichment_hom_ext (V := BoolPoset) (boolPoset_hom_ext _ _),
    forgetEnrichment_hom_ext (V := BoolPoset) (boolPoset_hom_ext _ _)⟩

/-- **The hypothesis of the corrected Theorem 1.1 is strictly weaker than biclosedness**:
`Diamond` is centrally closed, although it is not right-closed
(`diamond_not_isRightClosedVMonoidal`). -/
theorem diamond_isCentralClosedVMonoidal : IsCentralClosedVMonoidal BoolPoset Diamond :=
  IsCentralClosedVMonoidal.of_adj diamond_isClosedVMonoidal
    (underlyingAdjOfVRepVAdj diamondUnitLeftVAdj) fun a v => by
      apply diamond_isIso_of_le
      cases v with | mk bv => cases bv <;> cases a <;> rfl

end CentralClosedExample

end

end Papers.arxiv_1809_09782
