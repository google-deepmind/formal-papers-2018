module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatsuji Kawai, Giovanni Sambin, "The
   principle of pointfree continuity", arXiv:1802.04512 (v4), https://arxiv.org/abs/1802.04512,
   DOI: https://doi.org/10.23638/LMCS-15(1:22)2019. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1802_04512.PositiveTopologies

/-!
# Ideal Points, Continuous Maps, and the Principle of Pointfree Continuity

This module formalizes Section 2.3 and the first part of Section 2.4 (up to Example 2.21(1)) of
Tatsuji Kawai and Giovanni Sambin, *The principle of pointfree continuity* (`arXiv:1802.04512v4`,
LMCS 2019), under standard Lean axioms (with all proofs in this module constructive and free of
`Classical.choice`):

1. **Ideal points and continuous maps (`IdealPoint`, `idealPointSpace`, `IsContinuousMap`)**:
   ideal points of positive topologies, the concrete space `Ip(𝒮)` of ideal points, continuous
   maps `(g, s)` and pointwise continuity, and the Continuity Theorem (`continuity_theorem`).
2. **Pointfree continuity and bi-spatiality**: the positive topology `𝒮_Ip` associated with
   `Ip(𝒮)`, the canonical formal map `ε_𝒮`, the four-part characterization of formal maps out of
   `𝒮_Ip`, spatiality / reducibility / bi-spatiality (`IsSpatial`, `IsReducible`, `IsBiSpatial`),
   bi-spatiality of representable topologies, the principle of pointfree continuity
   `PointfreeContinuity`, and non-spatial counterexamples (`emptyPosUnitTopology` and the general
   pointless counterexample criterion).

## Main declarations

- `IsIdealPoint`, `IdealPoint`, `idealExt`, `idealPointSpace`, `idealPointPositiveTopology`
- `IsContinuousMap`, `IsPointwiseContinuous`, `MapsIdealPoints`, `continuity_theorem`
- `isFormalMap_eps`, `fundLemma_fm1_iff`, `fundLemma_fm2_iff`, `fundLemma_fm3_iff`,
  `fundLemma_fm4_iff`, `equiContOp_iff`, `IsFormalMap.mapsIdealPoints`
- `IsSpatial`, `IsReducible`, `IsBiSpatial`, `isBiSpatial_iff_isIso_eps`,
  `IsRepresentable.isBiSpatial`, `IsBiSpatial.isFormalMap_iff_mapsIdealPoints`
- `PointfreeContinuity`, `emptyPosUnitTopology`,
  `not_pointfreeContinuity_emptyPosUnitTopology`, `not_pointfreeContinuity_of_isEmpty_idealPoint`

## Source correspondence

- `ContMF_lmcs_arXiv_20190219.tex` (`arXiv:1802.04512v4`):
  - Definition 2.10 (lines 666--695): `IsIdealPoint`, `IdealPoint`, `idealExt`, `idealPointSpace`.
  - Definition 2.11 (`def:ContMap`, lines 708--740): `IsContinuousMap`, `IsPointwiseContinuous`,
    `IsContinuousMap.isPointwiseContinuous`.
  - Theorem 2.12 (`thm:PWCont`, lines 768--778): `MapsIdealPoints`,
    `MapsIdealPoints.isContinuousMap`, `IsContinuousMap.mapsIdealPoints`, `continuity_theorem`.
  - Section 2.4 (`ε_𝒮`, lines 797--811): `idealPointPositiveTopology`, `isFormalMap_eps`.
  - Lemma 2.13 (`lem:FundLemma`, lines 813--883): `fundLemma_fm1_iff`, `fundLemma_fm2_iff`,
    `fundLemma_fm3_iff`, `fundLemma_fm4_iff`.
  - Proposition 2.14 (`prop:EquiContOp`, lines 885--908): `equiContOp_iff`.
  - Corollary 2.15 (`cor:FMapImpCont`, lines 910--921): `IsFormalMap.mapsIdealPoints`,
    `IsFormalMap.isContinuousMap`.
  - Definition 2.16 (`def:bi-spatialty`, lines 930--941): `IsSpatial`, `IsReducible`,
    `IsBiSpatial`, `isBiSpatial_iff_isIso_eps`.
  - Proposition 2.17 (`prop:RepBiSpatial`, lines 945--952): `IsRepresentable.isBiSpatial`.
  - Theorem 2.18 (`thm:biSpatImpCont`, lines 956--962):
    `IsBiSpatial.isFormalMap_iff_mapsIdealPoints`.
  - Definition 2.19 (`def:Cont`, lines 966--979): `PointfreeContinuity`,
    `IsBiSpatial.pointfreeContinuity`, `IsRepresentable.pointfreeContinuity`.
  - Example 2.21(1) (lines 1000--1013): `emptyPosUnitTopology`,
    `not_pointfreeContinuity_emptyPosUnitTopology`,
    `not_pointfreeContinuity_of_isEmpty_idealPoint`.
-/

public section

universe u v

namespace Papers.arxiv_1802_04512

open CategoryTheory FormalTopology

/-! ### Section 2.3: Ideal points, `Ip(𝒮)`, and the Continuity Theorem -/

section IdealPointsAndContinuity

/-- An ideal point `α ⊆ S` of a positive topology `𝒮` is inhabited, filtering, splits `◁`, and
enters `⋉`. -/
def IsIdealPoint (𝒮 : PositiveTopology.{u}) (α : Set 𝒮) : Prop :=
  SetOverlaps α α ∧
    (∀ a ∈ α, ∀ b ∈ α, SetOverlaps α (coverDown 𝒮.cov {a} {b})) ∧
    (∀ a ∈ α, ∀ U : Set 𝒮, 𝒮.cov a U → SetOverlaps α U) ∧
    ∀ a ∈ α, ∀ V : Set 𝒮, α ⊆ V → 𝒮.pos a V

theorem isIdealPoint_def (𝒮 : PositiveTopology.{u}) (α : Set 𝒮) :
    IsIdealPoint 𝒮 α ↔
      SetOverlaps α α ∧
        (∀ a ∈ α, ∀ b ∈ α, SetOverlaps α (coverDown 𝒮.cov {a} {b})) ∧
        (∀ a ∈ α, ∀ U : Set 𝒮, 𝒮.cov a U → SetOverlaps α U) ∧
        ∀ a ∈ α, ∀ V : Set 𝒮, α ⊆ V → 𝒮.pos a V := Iff.rfl

theorem IsIdealPoint.overlaps_self {𝒮 : PositiveTopology.{u}} {α : Set 𝒮}
    (h : IsIdealPoint 𝒮 α) : SetOverlaps α α := h.1

theorem IsIdealPoint.nonempty {𝒮 : PositiveTopology.{u}} {α : Set 𝒮}
    (h : IsIdealPoint 𝒮 α) : α.Nonempty := by
  obtain ⟨a, ha, _⟩ := h.1; exact ⟨a, ha⟩

theorem IsIdealPoint.filtering {𝒮 : PositiveTopology.{u}} {α : Set 𝒮}
    (h : IsIdealPoint 𝒮 α) {a b : 𝒮} (ha : a ∈ α) (hb : b ∈ α) :
    SetOverlaps α (coverDown 𝒮.cov {a} {b}) := h.2.1 a ha b hb

theorem IsIdealPoint.splits {𝒮 : PositiveTopology.{u}} {α : Set 𝒮}
    (h : IsIdealPoint 𝒮 α) {a : 𝒮} (ha : a ∈ α) {U : Set 𝒮} (hU : 𝒮.cov a U) :
    SetOverlaps α U := h.2.2.1 a ha U hU

theorem IsIdealPoint.enters {𝒮 : PositiveTopology.{u}} {α : Set 𝒮}
    (h : IsIdealPoint 𝒮 α) {a : 𝒮} (ha : a ∈ α) {V : Set 𝒮} (hV : α ⊆ V) :
    𝒮.pos a V := h.2.2.2 a ha V hV

/-- `IsIdealPoint 𝒮 α` is equivalent to `IsFormalPoint 𝒮.toConvergentCover α` together with the
positivity-entering condition. -/
theorem isIdealPoint_iff_isFormalPoint_and_enters (𝒮 : PositiveTopology.{u}) (α : Set 𝒮) :
    IsIdealPoint 𝒮 α ↔
      IsFormalPoint 𝒮.toConvergentCover α ∧ ∀ a ∈ α, ∀ V : Set 𝒮, α ⊆ V → 𝒮.pos a V := by
  rw [isIdealPoint_def, isFormalPoint_def]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨?_, fun a ha b hb ↦ ?_, fun a ha U hU ↦ ?_⟩, h4⟩,
    fun ⟨⟨⟨a₀, ha₀⟩, h2, h3⟩, h4⟩ ↦ ⟨⟨a₀, ha₀, ha₀⟩, fun a ha b hb ↦ ?_, fun a ha U hU ↦ ?_, h4⟩⟩
  · obtain ⟨a₀, ha₀, _⟩ := h1; exact ⟨a₀, ha₀⟩
  · obtain ⟨c, hcα, a', ha', b', hb', hca, hcb⟩ := h2 a ha b hb
    exact ⟨c, hcα, Set.mem_singleton_iff.mp ha' ▸ hca, Set.mem_singleton_iff.mp hb' ▸ hcb⟩
  · obtain ⟨u, huα, huU⟩ := h3 a ha U hU; exact ⟨u, huU, huα⟩
  · obtain ⟨c, hcα, hca, hcb⟩ := h2 a ha b hb
    exact ⟨c, hcα, a, rfl, b, rfl, hca, hcb⟩
  · obtain ⟨u, huU, huα⟩ := h3 a ha U hU; exact ⟨u, huα, huU⟩

/-- When `𝒮` has greatest compatible positivity, ideal points coincide with formal points. -/
theorem isIdealPoint_iff_isFormalPoint_of_hasMaxPositivity {𝒮 : PositiveTopology.{u}}
    (hmax : HasMaxPositivity 𝒮) (α : Set 𝒮) :
    IsIdealPoint 𝒮 α ↔ IsFormalPoint 𝒮.toConvergentCover α := by
  rw [isIdealPoint_iff_isFormalPoint_and_enters]
  exact ⟨fun h ↦ h.1, fun h ↦
    ⟨h, fun a ha V hV ↦ (hasMaxPositivity_def 𝒮).mp hmax a V ⟨α, hV, h.isSplittingSubset, ha⟩⟩⟩

/-- Bundled ideal point `α : IPt(𝒮)` of a positive topology `𝒮`. -/
@[ext] structure IdealPoint (𝒮 : PositiveTopology.{u}) : Type u where
  /-- Underlying subset of basic neighbourhoods belonging to the ideal point. -/
  carrier : Set 𝒮
  /-- Proof that `carrier` satisfies the four ideal-point axioms. -/
  isIdealPoint : IsIdealPoint 𝒮 carrier

namespace IdealPoint

variable {𝒮 : PositiveTopology.{u}}

/-- Underlying `FormalPoint` of an `IdealPoint`. -/
def toFormalPoint (α : IdealPoint 𝒮) : FormalPoint 𝒮.toConvergentCover :=
  ⟨α.carrier, ((isIdealPoint_iff_isFormalPoint_and_enters 𝒮 α.carrier).mp α.isIdealPoint).1⟩

@[simp] theorem toFormalPoint_carrier (α : IdealPoint 𝒮) :
    α.toFormalPoint.carrier = α.carrier := by rfl

theorem nonempty (α : IdealPoint 𝒮) : α.carrier.Nonempty := α.isIdealPoint.nonempty

theorem mem_of_cov_singleton (α : IdealPoint 𝒮) {a b : 𝒮} (ha : a ∈ α.carrier)
    (hab : 𝒮.cov a {b}) : b ∈ α.carrier := by
  obtain ⟨u, huα, hub⟩ := α.isIdealPoint.splits ha hab
  exact Set.mem_singleton_iff.mp hub ▸ huα

end IdealPoint

/-- Basic open subcollection `Ext(a) = {α : IPt(𝒮) | a ∈ α}` of ideal points. -/
def idealExt (𝒮 : PositiveTopology.{u}) (a : 𝒮) : Set (IdealPoint 𝒮) :=
  {α | a ∈ α.carrier}

@[simp, grind =] theorem mem_idealExt_iff {𝒮 : PositiveTopology.{u}} {a : 𝒮} {α : IdealPoint 𝒮} :
    α ∈ idealExt 𝒮 a ↔ a ∈ α.carrier := Iff.rfl

/-- Reverse membership relation `α ∍ a ↔ a ∈ α` on `IdealPoint 𝒮`. -/
@[expose] def backElm (𝒮 : PositiveTopology.{u}) (α : IdealPoint 𝒮) (a : 𝒮) : Prop :=
  a ∈ α.carrier

/-- `backElm 𝒮` satisfies the concrete-space neighbourhood-base axioms on `IdealPoint 𝒮`. -/
theorem isConcreteSpace_backElm (𝒮 : PositiveTopology.{u}) :
    IsConcreteSpace (backElm 𝒮) := by
  rw [isConcreteSpace_def]
  refine ⟨fun a b ↦ Set.Subset.antisymm (fun α ⟨ha, hb⟩ ↦ ?_) ?_, ?_⟩
  · obtain ⟨c, hcα, a', ha', b', hb', hca, hcb⟩ := α.isIdealPoint.filtering ha hb
    have hca' : 𝒮.cov c {a} := Set.mem_singleton_iff.mp ha' ▸ hca
    have hcb' : 𝒮.cov c {b} := Set.mem_singleton_iff.mp hb' ▸ hcb
    exact ⟨c, ⟨fun β hβc ↦ β.mem_of_cov_singleton hβc hca',
      fun β hβc ↦ β.mem_of_cov_singleton hβc hcb'⟩, hcα⟩
  · rintro α ⟨c, ⟨hca, hcb⟩, hcα⟩; exact ⟨hca hcα, hcb hcα⟩
  · ext α; simp only [Set.mem_univ, mem_cspaExtSet_iff, true_iff, true_and]
    exact α.nonempty

/-- The concrete space `Ip(𝒮) = (IPt(𝒮), ∍, S)` of ideal points of a positive topology `𝒮`. -/
@[expose] def idealPointSpace (𝒮 : PositiveTopology.{u}) : ConcreteSpace.{u} where
  X := IdealPoint 𝒮
  S := 𝒮
  rlz := backElm 𝒮
  isConcreteSpace := isConcreteSpace_backElm 𝒮

@[simp] theorem idealPointSpace_diamond (𝒮 : PositiveTopology.{u}) (α : IdealPoint 𝒮) :
    (idealPointSpace 𝒮).diamond α = α.carrier := rfl

/-- A continuous map `(g, s)` from `Ip(𝒮)` to `Ip(𝒯)` makes the membership-forcing square commute:
`b ∈ g(α) ↔ ∃ a ∈ α, s a b` for all `α : IdealPoint 𝒮` and `b : 𝒯`. -/
def IsContinuousMap (𝒮 : PositiveTopology.{u}) (𝒯 : PositiveTopology.{v})
    (g : IdealPoint 𝒮 → IdealPoint 𝒯) (s : 𝒮 → 𝒯 → Prop) : Prop :=
  relComp (backElm 𝒯) (fun α β ↦ g α = β) = relComp s (backElm 𝒮)

theorem isContinuousMap_def (𝒮 : PositiveTopology.{u}) (𝒯 : PositiveTopology.{v})
    (g : IdealPoint 𝒮 → IdealPoint 𝒯) (s : 𝒮 → 𝒯 → Prop) :
    IsContinuousMap 𝒮 𝒯 g s ↔
      relComp (backElm 𝒯) (fun α β ↦ g α = β) = relComp s (backElm 𝒮) := Iff.rfl

/-- Pointwise element characterization `b ∈ g(α) ↔ ∃ a ∈ α, s a b` of `IsContinuousMap`. -/
@[simp, grind =] theorem isContinuousMap_iff_forall {𝒮 : PositiveTopology.{u}}
    {𝒯 : PositiveTopology.{v}} {g : IdealPoint 𝒮 → IdealPoint 𝒯} {s : 𝒮 → 𝒯 → Prop} :
    IsContinuousMap 𝒮 𝒯 g s ↔
      ∀ (α : IdealPoint 𝒮) (b : 𝒯), b ∈ (g α).carrier ↔ ∃ a ∈ α.carrier, s a b := by
  rw [isContinuousMap_def]
  constructor
  · intro h α b
    have hαb := propext_iff.mp (congr_fun (congr_fun h α) b)
    exact ⟨fun hb ↦ hαb.mp ⟨g α, rfl, hb⟩,
      fun ⟨a, ha, hsab⟩ ↦ let ⟨β, hβ, hb⟩ := hαb.mpr ⟨a, ha, hsab⟩; hβ ▸ hb⟩
  · intro h; funext α b
    refine propext ⟨fun ⟨β, hβ, hb⟩ ↦ ?_, fun ⟨a, ha, hsab⟩ ↦ ⟨g α, rfl, (h α b).mpr ⟨a, ha, hsab⟩⟩⟩
    subst hβ; exact (h α b).mp hb

theorem isContinuousMap_iff_carrier_eq {𝒮 : PositiveTopology.{u}} {𝒯 : PositiveTopology.{v}}
    {g : IdealPoint 𝒮 → IdealPoint 𝒯} {s : 𝒮 → 𝒯 → Prop} :
    IsContinuousMap 𝒮 𝒯 g s ↔ ∀ α : IdealPoint 𝒮, (g α).carrier = relImage s α.carrier := by
  rw [isContinuousMap_iff_forall]
  exact ⟨fun h α ↦ Set.ext fun b ↦ h α b, fun h α b ↦ by rw [h α]; rfl⟩

/-- Pointwise continuity of an operation `g : IdealPoint 𝒮 → IdealPoint 𝒯` with respect to basic
open subcollections `Ext(a)`. -/
def IsPointwiseContinuous {𝒮 : PositiveTopology.{u}} {𝒯 : PositiveTopology.{v}}
    (g : IdealPoint 𝒮 → IdealPoint 𝒯) : Prop :=
  ∀ (α : IdealPoint 𝒮) (b : 𝒯), b ∈ (g α).carrier →
    ∃ a ∈ α.carrier, ∀ β : IdealPoint 𝒮, a ∈ β.carrier → b ∈ (g β).carrier

theorem isPointwiseContinuous_def {𝒮 : PositiveTopology.{u}} {𝒯 : PositiveTopology.{v}}
    (g : IdealPoint 𝒮 → IdealPoint 𝒯) :
    IsPointwiseContinuous g ↔
      ∀ (α : IdealPoint 𝒮) (b : 𝒯), b ∈ (g α).carrier →
        ∃ a ∈ α.carrier, ∀ β : IdealPoint 𝒮, a ∈ β.carrier → b ∈ (g β).carrier := Iff.rfl

/-- Every continuous map `(g, s)` from `Ip(𝒮)` to `Ip(𝒯)` is pointwise continuous, with `s`
acting as a modulus of continuity. -/
theorem IsContinuousMap.isPointwiseContinuous {𝒮 : PositiveTopology.{u}}
    {𝒯 : PositiveTopology.{v}} {g : IdealPoint 𝒮 → IdealPoint 𝒯} {s : 𝒮 → 𝒯 → Prop}
    (hg : IsContinuousMap 𝒮 𝒯 g s) : IsPointwiseContinuous g := fun α b hb ↦ by
  obtain ⟨a, haα, hsab⟩ := (isContinuousMap_iff_forall.mp hg α b).mp hb
  exact ⟨a, haα, fun β haβ ↦ (isContinuousMap_iff_forall.mp hg β b).mpr ⟨a, haβ, hsab⟩⟩

/-- Predicate asserting that the relational image `s_*` carries ideal points of `𝒮` to ideal
points of `𝒯`. -/
def MapsIdealPoints (𝒮 : PositiveTopology.{u}) (𝒯 : PositiveTopology.{v})
    (s : 𝒮 → 𝒯 → Prop) : Prop :=
  ∀ α : IdealPoint 𝒮, IsIdealPoint 𝒯 (relImage s α.carrier)

theorem mapsIdealPoints_def (𝒮 : PositiveTopology.{u}) (𝒯 : PositiveTopology.{v})
    (s : 𝒮 → 𝒯 → Prop) :
    MapsIdealPoints 𝒮 𝒯 s ↔ ∀ α : IdealPoint 𝒮, IsIdealPoint 𝒯 (relImage s α.carrier) := Iff.rfl

/-- Operation `IPt(𝒮) → IPt(𝒯)` induced by a relation `s` satisfying `MapsIdealPoints`. -/
def MapsIdealPoints.mapPoint {𝒮 : PositiveTopology.{u}} {𝒯 : PositiveTopology.{v}}
    {s : 𝒮 → 𝒯 → Prop} (hs : MapsIdealPoints 𝒮 𝒯 s) (α : IdealPoint 𝒮) : IdealPoint 𝒯 :=
  ⟨relImage s α.carrier, hs α⟩

@[simp] theorem MapsIdealPoints.mapPoint_carrier {𝒮 : PositiveTopology.{u}}
    {𝒯 : PositiveTopology.{v}} {s : 𝒮 → 𝒯 → Prop} (hs : MapsIdealPoints 𝒮 𝒯 s)
    (α : IdealPoint 𝒮) : (hs.mapPoint α).carrier = relImage s α.carrier := by rfl

theorem MapsIdealPoints.isContinuousMap {𝒮 : PositiveTopology.{u}} {𝒯 : PositiveTopology.{v}}
    {s : 𝒮 → 𝒯 → Prop} (hs : MapsIdealPoints 𝒮 𝒯 s) :
    IsContinuousMap 𝒮 𝒯 hs.mapPoint s :=
  isContinuousMap_iff_carrier_eq.mpr fun _ ↦ rfl

theorem IsContinuousMap.mapsIdealPoints {𝒮 : PositiveTopology.{u}} {𝒯 : PositiveTopology.{v}}
    {g : IdealPoint 𝒮 → IdealPoint 𝒯} {s : 𝒮 → 𝒯 → Prop} (hg : IsContinuousMap 𝒮 𝒯 g s) :
    MapsIdealPoints 𝒮 𝒯 s := fun α ↦ by
  rw [← isContinuousMap_iff_carrier_eq.mp hg α]; exact (g α).isIdealPoint

theorem IsContinuousMap.eq_mapPoint {𝒮 : PositiveTopology.{u}} {𝒯 : PositiveTopology.{v}}
    {g : IdealPoint 𝒮 → IdealPoint 𝒯} {s : 𝒮 → 𝒯 → Prop} (hg : IsContinuousMap 𝒮 𝒯 g s) :
    g = hg.mapsIdealPoints.mapPoint :=
  funext fun α ↦ IdealPoint.ext (isContinuousMap_iff_carrier_eq.mp hg α)

/-- Continuity theorem: if `s_*` maps `IPt(𝒮)` into `IPt(𝒯)` then `(s_*, s)` is a continuous map
from `Ip(𝒮)` to `Ip(𝒯)`, and conversely every continuous map `(g, s)` from `Ip(𝒮)` to `Ip(𝒯)` is
induced by `s_*` in this way. -/
theorem continuity_theorem (𝒮 : PositiveTopology.{u}) (𝒯 : PositiveTopology.{v}) :
    (∀ s : 𝒮 → 𝒯 → Prop, ∀ hs : MapsIdealPoints 𝒮 𝒯 s,
      IsContinuousMap 𝒮 𝒯 hs.mapPoint s) ∧
    ∀ (g : IdealPoint 𝒮 → IdealPoint 𝒯) (s : 𝒮 → 𝒯 → Prop), IsContinuousMap 𝒮 𝒯 g s →
      ∃ hs : MapsIdealPoints 𝒮 𝒯 s, g = hs.mapPoint :=
  ⟨fun _ hs ↦ hs.isContinuousMap, fun _ _ hg ↦ ⟨hg.mapsIdealPoints, hg.eq_mapPoint⟩⟩

end IdealPointsAndContinuity

/-! ### Section 2.4: `𝒮_Ip`, bi-spatiality, `PointfreeContinuity`, and counterexamples -/

section PointfreeContinuityPrinciple

/-- The positive topology `𝒮_Ip = (S, ◁_Ip, ⋉_Ip)` associated with the concrete space `Ip(𝒮)`. -/
@[expose] def idealPointPositiveTopology (𝒮 : PositiveTopology.{u}) : PositiveTopology.{u} :=
  (idealPointSpace 𝒮).toPositiveTopology

@[simp] theorem idealPointPositiveTopology_carrier (𝒮 : PositiveTopology.{u}) :
    (idealPointPositiveTopology 𝒮 : Type u) = 𝒮 := rfl

@[simp, grind =] theorem idealPointPositiveTopology_cov {𝒮 : PositiveTopology.{u}}
    (a : 𝒮) (U : Set 𝒮) :
    (idealPointPositiveTopology 𝒮).cov a U ↔
      ∀ α : IdealPoint 𝒮, a ∈ α.carrier → SetOverlaps α.carrier U := by
  change (idealPointSpace 𝒮).ext a ⊆ (idealPointSpace 𝒮).extSet U ↔ _
  exact ⟨fun h α ha ↦ let ⟨u, huU, huα⟩ := h ha; ⟨u, huα, huU⟩,
    fun h α ha ↦ let ⟨u, huα, huU⟩ := h α ha; ⟨u, huU, huα⟩⟩

@[simp, grind =] theorem idealPointPositiveTopology_pos {𝒮 : PositiveTopology.{u}}
    (a : 𝒮) (U : Set 𝒮) :
    (idealPointPositiveTopology 𝒮).pos a U ↔
      ∃ α : IdealPoint 𝒮, a ∈ α.carrier ∧ α.carrier ⊆ U := Iff.rfl

theorem cov_idealPointPositiveTopology_of_cov {𝒮 : PositiveTopology.{u}} {a : 𝒮} {U : Set 𝒮}
    (h : 𝒮.cov a U) : (idealPointPositiveTopology 𝒮).cov a U :=
  (idealPointPositiveTopology_cov a U).mpr fun α ha ↦ α.isIdealPoint.splits ha h

theorem pos_of_pos_idealPointPositiveTopology {𝒮 : PositiveTopology.{u}} {a : 𝒮} {U : Set 𝒮}
    (h : (idealPointPositiveTopology 𝒮).pos a U) : 𝒮.pos a U := by
  obtain ⟨α, ha, hU⟩ := h; exact α.isIdealPoint.enters ha hU

/-- The identity relation on `S` is a canonical formal map `ε_𝒮 : 𝒮_Ip → 𝒮`. -/
theorem isFormalMap_eps (𝒮 : PositiveTopology.{u}) :
    IsFormalMap (idealPointPositiveTopology 𝒮) 𝒮 (relId 𝒮) := by
  refine (isFormalMap_def (idealPointPositiveTopology 𝒮) 𝒮 (relId 𝒮)).mpr
    ⟨fun a _ ↦ ?_, fun b c a ha ↦ ?_, fun b V hbV a ha ↦ ?_, fun b V hp ↦ ?_⟩
  · exact (idealPointPositiveTopology 𝒮).mem
      (mem_relPreimage.mpr ⟨a, Set.mem_univ a, relId_apply.mpr rfl⟩)
  · rcases ha with ⟨b', hb', c', hc', hab', hac'⟩
    obtain ⟨w₁, hw₁, hbw₁⟩ := mem_relPreimage.mp hb'
    obtain ⟨w₂, hw₂, hcw₂⟩ := mem_relPreimage.mp hc'
    have hbeq : b' = b := (relId_apply.mp hbw₁).trans (Set.mem_singleton_iff.mp hw₁)
    have hceq : c' = c := (relId_apply.mp hcw₂).trans (Set.mem_singleton_iff.mp hw₂)
    refine (idealPointPositiveTopology_cov (𝒮 := 𝒮) a _).mpr fun α haα ↦ ?_
    obtain ⟨u₁, hu₁α, hu₁⟩ := (idealPointPositiveTopology_cov (𝒮 := 𝒮) a {b'}).mp hab' α haα
    obtain ⟨u₂, hu₂α, hu₂⟩ := (idealPointPositiveTopology_cov (𝒮 := 𝒮) a {c'}).mp hac' α haα
    have hbα : b ∈ α.carrier := hbeq ▸ Set.mem_singleton_iff.mp hu₁ ▸ hu₁α
    have hcα : c ∈ α.carrier := hceq ▸ Set.mem_singleton_iff.mp hu₂ ▸ hu₂α
    obtain ⟨d, hdα, hd⟩ := α.isIdealPoint.filtering hbα hcα
    exact ⟨d, hdα, mem_relPreimage.mpr ⟨d, hd, relId_apply.mpr rfl⟩⟩
  · obtain ⟨w, hw, haw⟩ := mem_relPreimage.mp ha
    have hab : a = b := (relId_apply.mp haw).trans (Set.mem_singleton_iff.mp hw)
    refine (idealPointPositiveTopology 𝒮).mono
      (fun v hv ↦ mem_relPreimage.mpr ⟨v, hv, relId_apply.mpr rfl⟩) ?_
    exact hab ▸ cov_idealPointPositiveTopology_of_cov hbV
  · obtain ⟨a, hab, hpos⟩ := subsetPos_iff.mp hp
    obtain ⟨w, hw, haw⟩ := mem_relPreimage.mp hab
    have haeq : a = b := (relId_apply.mp haw).trans (Set.mem_singleton_iff.mp hw)
    have hpos' : (idealPointPositiveTopology 𝒮).pos a V :=
      (idealPointPositiveTopology 𝒮).isPositivity.mono
        (fun x hx ↦ mem_relUniversalPreimage.mp hx x (relId_apply.mpr rfl)) hpos
    exact haeq ▸ pos_of_pos_idealPointPositiveTopology hpos'

/-- First equivalence of the fundamental lemma: `S ◁_{𝒮_Ip} s⁻ T` iff `s_*(α)` is inhabited for
every ideal point `α` of `𝒮`. -/
theorem fundLemma_fm1_iff (𝒮 : PositiveTopology.{u}) (𝒯 : PositiveTopology.{v})
    (s : 𝒮 → 𝒯 → Prop) :
    SubsetCovers (idealPointPositiveTopology 𝒮).cov Set.univ (relPreimage s Set.univ) ↔
      ∀ α : IdealPoint 𝒮, SetOverlaps (relImage s α.carrier) (relImage s α.carrier) := by
  constructor
  · intro h α
    obtain ⟨a, haα⟩ := α.nonempty
    obtain ⟨a', ha'α, b, _, hs⟩ :=
      (idealPointPositiveTopology_cov (𝒮 := 𝒮) a _).mp (h a trivial) α haα
    exact ⟨b, ⟨a', ha'α, hs⟩, ⟨a', ha'α, hs⟩⟩
  · intro h a _
    refine (idealPointPositiveTopology_cov (𝒮 := 𝒮) a (relPreimage s Set.univ)).mpr fun α _ ↦ ?_
    obtain ⟨b, ⟨a', ha'α, hs⟩, _⟩ := h α
    exact ⟨a', ha'α, b, trivial, hs⟩

/-- Second equivalence of the fundamental lemma: binary refinement preservation out of `𝒮_Ip` iff
`s_*(α)` is filtering for every ideal point `α` of `𝒮`. -/
theorem fundLemma_fm2_iff (𝒮 : PositiveTopology.{u}) (𝒯 : PositiveTopology.{v})
    (s : 𝒮 → 𝒯 → Prop) :
    (∀ b c : 𝒯, SubsetCovers (idealPointPositiveTopology 𝒮).cov
      (coverDown (idealPointPositiveTopology 𝒮).cov (relPreimage s {b}) (relPreimage s {c}))
      (relPreimage s (coverDown 𝒯.cov {b} {c}))) ↔
      ∀ α : IdealPoint 𝒮, ∀ b ∈ relImage s α.carrier, ∀ c ∈ relImage s α.carrier,
        SetOverlaps (relImage s α.carrier) (coverDown 𝒯.cov {b} {c}) := by
  constructor
  · intro h α b ⟨a₁, ha₁α, hsb⟩ c ⟨a₂, ha₂α, hsc⟩
    obtain ⟨d, hdα, a₁', ha₁', a₂', ha₂', hda₁, hda₂⟩ := α.isIdealPoint.filtering ha₁α ha₂α
    have hd1 : (idealPointPositiveTopology 𝒮).cov d {a₁} :=
      cov_idealPointPositiveTopology_of_cov (Set.mem_singleton_iff.mp ha₁' ▸ hda₁)
    have hd2 : (idealPointPositiveTopology 𝒮).cov d {a₂} :=
      cov_idealPointPositiveTopology_of_cov (Set.mem_singleton_iff.mp ha₂' ▸ hda₂)
    have hdmem : d ∈ coverDown (idealPointPositiveTopology 𝒮).cov
        (relPreimage s {b}) (relPreimage s {c}) :=
      ⟨a₁, ⟨b, rfl, hsb⟩, a₂, ⟨c, rfl, hsc⟩, hd1, hd2⟩
    obtain ⟨e, heα, w, hw, hsew⟩ :=
      (idealPointPositiveTopology_cov (𝒮 := 𝒮) d _).mp (h b c d hdmem) α hdα
    exact ⟨w, ⟨e, heα, hsew⟩, hw⟩
  · intro h b c d ⟨a₁, ⟨b', hb', hsb⟩, a₂, ⟨c', hc', hsc⟩, hda₁, hda₂⟩
    refine (idealPointPositiveTopology_cov (𝒮 := 𝒮) d
      (relPreimage s (coverDown 𝒯.cov {b} {c}))).mpr fun α hdα ↦ ?_
    obtain ⟨u₁, hu₁α, hu₁eq⟩ := (idealPointPositiveTopology_cov (𝒮 := 𝒮) d {a₁}).mp hda₁ α hdα
    obtain ⟨u₂, hu₂α, hu₂eq⟩ := (idealPointPositiveTopology_cov (𝒮 := 𝒮) d {a₂}).mp hda₂ α hdα
    have hsb' : b ∈ relImage s α.carrier :=
      ⟨a₁, Set.mem_singleton_iff.mp hu₁eq ▸ hu₁α, Set.mem_singleton_iff.mp hb' ▸ hsb⟩
    have hsc' : c ∈ relImage s α.carrier :=
      ⟨a₂, Set.mem_singleton_iff.mp hu₂eq ▸ hu₂α, Set.mem_singleton_iff.mp hc' ▸ hsc⟩
    obtain ⟨w, ⟨e, heα, hsew⟩, hw⟩ := h α b hsb' c hsc'
    exact ⟨e, heα, w, hw, hsew⟩

/-- Third equivalence of the fundamental lemma: cover preservation out of `𝒮_Ip` iff `s_*(α)`
splits `◁_𝒯` for every ideal point `α` of `𝒮`. -/
theorem fundLemma_fm3_iff (𝒮 : PositiveTopology.{u}) (𝒯 : PositiveTopology.{v})
    (s : 𝒮 → 𝒯 → Prop) :
    (∀ (b : 𝒯) (V : Set 𝒯), 𝒯.cov b V →
      SubsetCovers (idealPointPositiveTopology 𝒮).cov (relPreimage s {b}) (relPreimage s V)) ↔
      ∀ α : IdealPoint 𝒮, ∀ b ∈ relImage s α.carrier, ∀ V : Set 𝒯, 𝒯.cov b V →
        SetOverlaps (relImage s α.carrier) V := by
  constructor
  · intro h α b ⟨a, haα, hsab⟩ V hbV
    obtain ⟨a', ha'α, v, hvV, hsv⟩ :=
      (idealPointPositiveTopology_cov (𝒮 := 𝒮) a _).mp (h b V hbV a ⟨b, rfl, hsab⟩) α haα
    exact ⟨v, ⟨a', ha'α, hsv⟩, hvV⟩
  · intro h b V hbV a ⟨b', hb', hsab⟩
    refine (idealPointPositiveTopology_cov (𝒮 := 𝒮) a (relPreimage s V)).mpr fun α haα ↦ ?_
    have hbα : b ∈ relImage s α.carrier := ⟨a, haα, Set.mem_singleton_iff.mp hb' ▸ hsab⟩
    obtain ⟨v, ⟨a', ha'α, hsv⟩, hvV⟩ := h α b hbα V hbV
    exact ⟨a', ha'α, v, hvV, hsv⟩

/-- Fourth equivalence of the fundamental lemma: positivity reflection out of `𝒮_Ip` iff `s_*(α)`
enters `⋉_𝒯` for every ideal point `α` of `𝒮`. -/
theorem fundLemma_fm4_iff (𝒮 : PositiveTopology.{u}) (𝒯 : PositiveTopology.{v})
    (s : 𝒮 → 𝒯 → Prop) :
    (∀ (b : 𝒯) (V : Set 𝒯),
      SubsetPos (idealPointPositiveTopology 𝒮).pos (relPreimage s {b})
        (relUniversalPreimage s V) → 𝒯.pos b V) ↔
      ∀ α : IdealPoint 𝒮, ∀ b ∈ relImage s α.carrier, ∀ V : Set 𝒯,
        relImage s α.carrier ⊆ V → 𝒯.pos b V := by
  constructor
  · intro h α b ⟨a, haα, hsab⟩ V hsub
    refine h b V (subsetPos_iff.mpr
      ⟨a, ⟨b, rfl, hsab⟩, α, haα, fun c hcα d hscd ↦ hsub ⟨c, hcα, hscd⟩⟩)
  · intro h b V hp
    obtain ⟨a, ⟨b', hb', hsab⟩, α, haα, hsub⟩ := subsetPos_iff.mp hp
    refine h α b ⟨a, haα, Set.mem_singleton_iff.mp hb' ▸ hsab⟩ V ?_
    rintro d ⟨c, hcα, hscd⟩; exact hsub hcα d hscd

/-- Equivalence of `MapsIdealPoints 𝒮 𝒯 s`, existence of a continuous map `(g, s)` induced by `s`,
and `IsFormalMap (idealPointPositiveTopology 𝒮) 𝒯 s`. -/
theorem equiContOp_iff (𝒮 : PositiveTopology.{u}) (𝒯 : PositiveTopology.{v})
    (s : 𝒮 → 𝒯 → Prop) :
    (MapsIdealPoints 𝒮 𝒯 s ↔ ∃ g : IdealPoint 𝒮 → IdealPoint 𝒯, IsContinuousMap 𝒮 𝒯 g s) ∧
      (MapsIdealPoints 𝒮 𝒯 s ↔ IsFormalMap (idealPointPositiveTopology 𝒮) 𝒯 s) := by
  refine ⟨⟨fun hs ↦ ⟨hs.mapPoint, hs.isContinuousMap⟩, fun ⟨_, hg⟩ ↦ hg.mapsIdealPoints⟩, ?_⟩
  rw [isFormalMap_def (idealPointPositiveTopology 𝒮) 𝒯 s,
    fundLemma_fm1_iff, fundLemma_fm2_iff, fundLemma_fm3_iff, fundLemma_fm4_iff, mapsIdealPoints_def]
  exact ⟨fun h ↦ ⟨fun α ↦ (h α).1, fun α ↦ (h α).2.1, fun α ↦ (h α).2.2.1, fun α ↦ (h α).2.2.2⟩,
    fun ⟨h1, h2, h3, h4⟩ α ↦ ⟨h1 α, h2 α, h3 α, h4 α⟩⟩

/-- Every formal map `s : 𝒮 → 𝒯` induces a mapping `s_* : IPt(𝒮) → IPt(𝒯)` between ideal points. -/
theorem IsFormalMap.mapsIdealPoints {𝒮 : PositiveTopology.{u}} {𝒯 : PositiveTopology.{v}}
    {s : 𝒮 → 𝒯 → Prop} (hs : IsFormalMap 𝒮 𝒯 s) : MapsIdealPoints 𝒮 𝒯 s := by
  have hcomp : IsFormalMap (idealPointPositiveTopology 𝒮) 𝒯 (relComp s (relId 𝒮)) :=
    isFormalMap_relComp (isFormalMap_eps 𝒮) hs
  have hcomp' : IsFormalMap (idealPointPositiveTopology 𝒮) 𝒯 s := (relComp_id_right s) ▸ hcomp
  exact (equiContOp_iff 𝒮 𝒯 s).2.mpr hcomp'

/-- Every formal map `s : 𝒮 → 𝒯` induces a continuous map `(s_*, s) : Ip(𝒮) → Ip(𝒯)`. -/
theorem IsFormalMap.isContinuousMap {𝒮 : PositiveTopology.{u}} {𝒯 : PositiveTopology.{v}}
    {s : 𝒮 → 𝒯 → Prop} (hs : IsFormalMap 𝒮 𝒯 s) :
    IsContinuousMap 𝒮 𝒯 hs.mapsIdealPoints.mapPoint s :=
  hs.mapsIdealPoints.isContinuousMap

/-- A positive topology `𝒮` is spatial if `a ◁_Ip U → a ◁ U` for all `a ∈ S` and `U ⊆ S`. -/
def IsSpatial (𝒮 : PositiveTopology.{u}) : Prop :=
  ∀ (a : 𝒮) (U : Set 𝒮), (idealPointPositiveTopology 𝒮).cov a U → 𝒮.cov a U

theorem isSpatial_def (𝒮 : PositiveTopology.{u}) :
    IsSpatial 𝒮 ↔ ∀ (a : 𝒮) (U : Set 𝒮), (idealPointPositiveTopology 𝒮).cov a U → 𝒮.cov a U :=
  Iff.rfl

/-- A positive topology `𝒮` is reducible if `a ⋉ U → a ⋉_Ip U` for all `a ∈ S` and `U ⊆ S`. -/
def IsReducible (𝒮 : PositiveTopology.{u}) : Prop :=
  ∀ (a : 𝒮) (U : Set 𝒮), 𝒮.pos a U → (idealPointPositiveTopology 𝒮).pos a U

theorem isReducible_def (𝒮 : PositiveTopology.{u}) :
    IsReducible 𝒮 ↔ ∀ (a : 𝒮) (U : Set 𝒮), 𝒮.pos a U → (idealPointPositiveTopology 𝒮).pos a U :=
  Iff.rfl

/-- A positive topology `𝒮` is bi-spatial if it is both spatial and reducible. -/
def IsBiSpatial (𝒮 : PositiveTopology.{u}) : Prop :=
  IsSpatial 𝒮 ∧ IsReducible 𝒮

theorem isBiSpatial_def (𝒮 : PositiveTopology.{u}) :
    IsBiSpatial 𝒮 ↔ IsSpatial 𝒮 ∧ IsReducible 𝒮 := Iff.rfl

/-- `𝒮` is bi-spatial iff the canonical morphism `ε_𝒮 : 𝒮_Ip ⟶ 𝒮` is an isomorphism in `PTop`. -/
theorem isBiSpatial_iff_isIso_eps (𝒮 : PositiveTopology.{u}) :
    IsBiSpatial 𝒮 ↔
      IsIso (PTop.mkHom (𝒮 := idealPointPositiveTopology 𝒮) (𝒯 := 𝒮)
        (relId 𝒮) (isFormalMap_eps 𝒮)) := by
  constructor
  · rintro ⟨hsp, hred⟩
    have hinv : IsFormalMap 𝒮 (idealPointPositiveTopology 𝒮) (relId 𝒮) := by
      refine (isFormalMap_def 𝒮 (idealPointPositiveTopology 𝒮) (relId 𝒮)).mpr
        ⟨fun a _ ↦ ?_, fun b c a ha ↦ ?_, fun b V hbV a ha ↦ ?_, fun b V hp ↦ ?_⟩
      · exact 𝒮.mem (mem_relPreimage.mpr ⟨a, Set.mem_univ a, relId_apply.mpr rfl⟩)
      · rcases ha with ⟨b', hb', c', hc', hab', hac'⟩
        obtain ⟨w₁, hw₁, hbw₁⟩ := mem_relPreimage.mp hb'
        obtain ⟨w₂, hw₂, hcw₂⟩ := mem_relPreimage.mp hc'
        have hbeq : b' = b := (relId_apply.mp hbw₁).trans (Set.mem_singleton_iff.mp hw₁)
        have hceq : c' = c := (relId_apply.mp hcw₂).trans (Set.mem_singleton_iff.mp hw₂)
        have hab : 𝒮.cov a {b} := hbeq ▸ hab'
        have hac : 𝒮.cov a {c} := hceq ▸ hac'
        refine 𝒮.mono (fun x hx ↦ ?_) (𝒮.isConvergentCover.convergent hab hac)
        rcases mem_coverDown_iff.mp hx with ⟨u, hu, v, hv, hxu, hxv⟩
        refine mem_relPreimage.mpr ⟨x, mem_coverDown_iff.mpr ⟨b, rfl, c, rfl,
          cov_idealPointPositiveTopology_of_cov (Set.mem_singleton_iff.mp hu ▸ hxu),
          cov_idealPointPositiveTopology_of_cov (Set.mem_singleton_iff.mp hv ▸ hxv)⟩,
          relId_apply.mpr rfl⟩
      · obtain ⟨w, hw, haw⟩ := mem_relPreimage.mp ha
        have hab : a = b := (relId_apply.mp haw).trans (Set.mem_singleton_iff.mp hw)
        refine 𝒮.mono (fun v hv ↦ mem_relPreimage.mpr ⟨v, hv, relId_apply.mpr rfl⟩) ?_
        exact hab ▸ hsp b V hbV
      · obtain ⟨a, ha, hp'⟩ := subsetPos_iff.mp hp
        obtain ⟨w, hw, haw⟩ := mem_relPreimage.mp ha
        have haeq : a = b := (relId_apply.mp haw).trans (Set.mem_singleton_iff.mp hw)
        have hpV : 𝒮.pos a V := 𝒮.isPositivity.mono
          (fun x hx ↦ mem_relUniversalPreimage.mp hx x (relId_apply.mpr rfl)) hp'
        exact hred b V (haeq ▸ hpV)
    refine ⟨⟨PTop.mkHom (relId 𝒮) hinv, ?_, ?_⟩⟩
    · refine (PTop.hom_eq_iff (isFormalMap_relComp (isFormalMap_eps 𝒮) hinv) _).mpr ?_
      refine (formalMapEquiv_def (idealPointPositiveTopology 𝒮) (idealPointPositiveTopology 𝒮)
        _ _).mpr fun a b ↦ ?_
      refine ⟨(idealPointPositiveTopology 𝒮).mono fun x hx ↦ ?_,
        (idealPointPositiveTopology 𝒮).mono fun x hx ↦ ?_⟩
      · obtain ⟨y, hby, z, hxz, hzy⟩ := mem_relPreimage.mp hx
        exact mem_relPreimage.mpr
          ⟨y, hby, relId_apply.mpr ((relId_apply.mp hxz).trans (relId_apply.mp hzy))⟩
      · obtain ⟨y, hby, hxy⟩ := mem_relPreimage.mp hx
        exact mem_relPreimage.mpr ⟨y, hby, y, hxy, relId_apply.mpr rfl⟩
    · refine (PTop.hom_eq_iff (isFormalMap_relComp hinv (isFormalMap_eps 𝒮)) _).mpr ?_
      refine (formalMapEquiv_def 𝒮 𝒮 _ _).mpr fun a b ↦ ?_
      refine ⟨𝒮.mono fun x hx ↦ ?_, 𝒮.mono fun x hx ↦ ?_⟩
      · obtain ⟨y, hby, z, hxz, hzy⟩ := mem_relPreimage.mp hx
        exact mem_relPreimage.mpr
          ⟨y, hby, relId_apply.mpr ((relId_apply.mp hxz).trans (relId_apply.mp hzy))⟩
      · obtain ⟨y, hby, hxy⟩ := mem_relPreimage.mp hx
        exact mem_relPreimage.mpr ⟨y, hby, y, hxy, relId_apply.mpr rfl⟩
  · rintro ⟨⟨inv, _, hright⟩⟩
    obtain ⟨⟨t, ht⟩, rfl⟩ := Quotient.exists_rep inv
    have heqS' : FormalMapEquiv 𝒮 𝒮 (relComp (relId 𝒮) t) (relId 𝒮) :=
      (PTop.hom_eq_iff (isFormalMap_relComp ht (isFormalMap_eps 𝒮)) (isFormalMap_relId 𝒮)).mp hright
    have heqS : FormalMapEquiv 𝒮 𝒮 t (relId 𝒮) := (relComp_id_left t) ▸ heqS'
    have heq : ∀ a b : 𝒮, 𝒮.cov a (relPreimage t {b}) ↔ 𝒮.cov a (relPreimage (relId 𝒮) {b}) :=
      (formalMapEquiv_def 𝒮 𝒮 t (relId 𝒮)).mp heqS
    refine ⟨fun a U haU ↦ ?_, fun a U haU ↦ ?_⟩
    · have hat : 𝒮.cov a (relPreimage t {a}) := by
        have h := (heq a a).mpr (by rw [relPreimage_relId]; exact 𝒮.refl a); exact h
      have hsub : SubsetCovers 𝒮.cov (relPreimage t U) U := fun c ⟨u, huU, htcu⟩ ↦ by
        have hcu : 𝒮.cov c {u} := by
          have h := (heq c u).mp (𝒮.mem ⟨u, rfl, htcu⟩); rwa [relPreimage_relId] at h
        exact 𝒮.mono (Set.singleton_subset_iff.mpr huU) hcu
      exact 𝒮.trans (𝒮.trans hat (ht.fm3 haU)) hsub
    · have hat : 𝒮.cov a (relPreimage t {a}) :=
        (heq a a).mpr (by rw [relPreimage_relId]; exact 𝒮.refl a)
      have hposRest : 𝒮.pos a (relUniversalPreimage t U) := by
        refine 𝒮.isPositivity.cotrans haU fun c hcU d htcd ↦ ?_
        have hcd : 𝒮.cov c {d} := by
          have h := (heq c d).mp (𝒮.mem ⟨d, rfl, htcd⟩); rwa [relPreimage_relId] at h
        obtain ⟨u, hud, huU⟩ := 𝒮.compatible c {d} U hcU hcd
        exact 𝒮.isPositivity.corefl (Set.mem_singleton_iff.mp hud ▸ huU)
      obtain ⟨c, hca, hcpos⟩ := 𝒮.compatible a (relPreimage t {a}) _ hposRest hat
      exact ht.fm4 (subsetPos_iff.mpr ⟨c, hca, hcpos⟩)

/-- In any concrete space `𝒳`, `♢ x` is an ideal point of `𝒳.toPositiveTopology`. -/
def ConcreteSpace.diamondIdealPoint (𝒳 : ConcreteSpace.{u}) (x : 𝒳.X) :
    IdealPoint 𝒳.toPositiveTopology where
  carrier := 𝒳.diamond x
  isIdealPoint := by
    obtain ⟨a₀, hxa₀⟩ := 𝒳.exists_rlz x
    refine ⟨⟨a₀, hxa₀, hxa₀⟩, fun a ha b hb ↦ ?_, fun a ha U haU ↦ ?_,
      fun a ha V hV ↦ ⟨x, ha, hV⟩⟩
    · have hx : x ∈ 𝒳.extSet (𝒳.downElem a b) := 𝒳.ext_inter_eq_downElem a b ▸ ⟨ha, hb⟩
      obtain ⟨c, hc, hxc⟩ := hx
      have hc' : c ∈ coverDown 𝒳.toPositiveTopology.cov {a} {b} :=
        (𝒳.downElem_eq_coverDown_singleton a b) ▸ hc
      exact ⟨c, hxc, hc'⟩
    · obtain ⟨u, huU, hxu⟩ := haU ha; exact ⟨u, hxu, huU⟩

/-- Every representable positive topology is bi-spatial. -/
theorem IsRepresentable.isBiSpatial {𝒮 : PositiveTopology.{u}} (h : IsRepresentable 𝒮) :
    IsBiSpatial 𝒮 := by
  obtain ⟨𝒳, rfl⟩ := (isRepresentable_def 𝒮).mp h
  refine ⟨fun a U haU x hxa ↦ ?_, fun a U ⟨x, hxa, hxU⟩ ↦ ⟨𝒳.diamondIdealPoint x, hxa, hxU⟩⟩
  obtain ⟨u, hu, huU⟩ :=
    (idealPointPositiveTopology_cov a U).mp haU (𝒳.diamondIdealPoint x) hxa
  exact ⟨u, huU, hu⟩

/-- Second continuity theorem: when `𝒮` is bi-spatial, a relation `s : 𝒮 → 𝒯 → Prop` is a formal
map iff `s_*` maps `IPt(𝒮)` into `IPt(𝒯)`. -/
theorem IsBiSpatial.isFormalMap_iff_mapsIdealPoints {𝒮 : PositiveTopology.{u}}
    {𝒯 : PositiveTopology.{v}} (hS : IsBiSpatial 𝒮) (s : 𝒮 → 𝒯 → Prop) :
    IsFormalMap 𝒮 𝒯 s ↔ MapsIdealPoints 𝒮 𝒯 s := by
  refine ⟨fun hs ↦ hs.mapsIdealPoints, fun hm ↦ ?_⟩
  have hIp : IsFormalMap (idealPointPositiveTopology 𝒮) 𝒯 s := (equiContOp_iff 𝒮 𝒯 s).2.mp hm
  have hcovEq : ∀ (a : 𝒮) (W : Set 𝒮), (idealPointPositiveTopology 𝒮).cov a W ↔ 𝒮.cov a W :=
    fun a W ↦ ⟨hS.1 a W, cov_idealPointPositiveTopology_of_cov⟩
  have hdownSub : ∀ U V : Set 𝒮,
      coverDown 𝒮.cov U V ⊆ coverDown (idealPointPositiveTopology 𝒮).cov U V :=
    fun U V _ ⟨a₁, ha₁, a₂, ha₂, h₁, h₂⟩ ↦
      ⟨a₁, ha₁, a₂, ha₂, cov_idealPointPositiveTopology_of_cov h₁,
        cov_idealPointPositiveTopology_of_cov h₂⟩
  refine (isFormalMap_def 𝒮 𝒯 s).mpr
    ⟨fun a ha ↦ (hcovEq a _).mp (hIp.fm1 a ha),
     fun b c a ha ↦ (hcovEq a _).mp (hIp.fm2 b c a (hdownSub _ _ ha)),
     fun b V hbV a ha ↦ (hcovEq a _).mp (hIp.fm3 hbV a ha),
     fun b V hp ↦ ?_⟩
  obtain ⟨a, ha, hp'⟩ := subsetPos_iff.mp hp
  exact hIp.fm4 (subsetPos_iff.mpr ⟨a, ha, hS.2 a _ hp'⟩)

/-- The principle of pointfree continuity `PoPC_{𝒮, 𝒯}`: every relation `s : 𝒮 → 𝒯 → Prop` whose
image operation `s_*` maps `IPt(𝒮)` into `IPt(𝒯)` is a formal map `s : 𝒮 → 𝒯`. -/
def PointfreeContinuity (𝒮 : PositiveTopology.{u}) (𝒯 : PositiveTopology.{v}) : Prop :=
  ∀ s : 𝒮 → 𝒯 → Prop, MapsIdealPoints 𝒮 𝒯 s → IsFormalMap 𝒮 𝒯 s

theorem pointfreeContinuity_def (𝒮 : PositiveTopology.{u}) (𝒯 : PositiveTopology.{v}) :
    PointfreeContinuity 𝒮 𝒯 ↔
      ∀ s : 𝒮 → 𝒯 → Prop, MapsIdealPoints 𝒮 𝒯 s → IsFormalMap 𝒮 𝒯 s := Iff.rfl

theorem IsBiSpatial.pointfreeContinuity {𝒮 : PositiveTopology.{u}} (hS : IsBiSpatial 𝒮)
    (𝒯 : PositiveTopology.{v}) : PointfreeContinuity 𝒮 𝒯 :=
  fun s hm ↦ (hS.isFormalMap_iff_mapsIdealPoints s).mpr hm

theorem IsRepresentable.pointfreeContinuity {𝒮 : PositiveTopology.{u}} (hS : IsRepresentable 𝒮)
    (𝒯 : PositiveTopology.{v}) : PointfreeContinuity 𝒮 𝒯 :=
  hS.isBiSpatial.pointfreeContinuity 𝒯

/-! ### Example 2.21(1): Non-spatial counterexamples to `PointfreeContinuity` -/

/-- Positive topology on `PUnit` with discrete cover `a ◁ U ↔ a ∈ U` and empty positivity `⊥`. -/
def emptyPosUnitTopology : PositiveTopology.{0} where
  carrier := PUnit
  cov a U := a ∈ U
  isBasicCover := ⟨fun _ _ h ↦ h, fun _ _ _ ha hUV ↦ hUV _ ha⟩
  convergent a _ _ haU haV := ⟨a, haU, a, haV, rfl, rfl⟩
  pos _ _ := False
  isPositivity := ⟨fun _ _ h ↦ False.elim h, fun _ _ _ h _ ↦ False.elim h⟩
  compatible _ _ _ h _ := False.elim h

/-- `emptyPosUnitTopology` has no ideal points. -/
theorem isEmpty_idealPoint_emptyPosUnitTopology : IsEmpty (IdealPoint emptyPosUnitTopology) :=
  ⟨fun α ↦ let ⟨_, ha⟩ := α.nonempty; α.isIdealPoint.enters ha (fun _ h ↦ h)⟩

/-- `PoPC_{𝒮, 𝒯}` fails for `emptyPosUnitTopology` and every positive topology `𝒯`. -/
theorem not_pointfreeContinuity_emptyPosUnitTopology (𝒯 : PositiveTopology.{v}) :
    ¬ PointfreeContinuity emptyPosUnitTopology 𝒯 := by
  intro hcont
  have hm : MapsIdealPoints emptyPosUnitTopology 𝒯 (fun _ _ ↦ False) :=
    fun α ↦ isEmpty_idealPoint_emptyPosUnitTopology.false α |>.elim
  have hfm := hcont (fun _ _ ↦ False) hm
  have hcov : emptyPosUnitTopology.cov PUnit.unit (relPreimage (fun _ _ ↦ False) Set.univ) :=
    hfm.fm1 PUnit.unit trivial
  obtain ⟨_, _, hfalse⟩ := hcov
  exact hfalse

/-- General pointless counterexample criterion: if `𝒮` has no ideal points yet admits `a : 𝒮`
with `a ⋉ S`, then `PoPC_{𝒮, 𝒯}` fails for every positive topology `𝒯`. -/
theorem not_pointfreeContinuity_of_isEmpty_idealPoint {𝒮 : PositiveTopology.{u}}
    (hemp : IsEmpty (IdealPoint 𝒮)) (hpos : ∃ a : 𝒮, 𝒮.pos a Set.univ)
    (𝒯 : PositiveTopology.{v}) : ¬ PointfreeContinuity 𝒮 𝒯 := by
  intro hcont
  obtain ⟨a, haPos⟩ := hpos
  have hm : MapsIdealPoints 𝒮 𝒯 (fun _ _ ↦ False) := fun α ↦ (hemp.false α).elim
  have hfm := hcont (fun _ _ ↦ False) hm
  have hcov := hfm.fm1 a trivial
  obtain ⟨u, ⟨_, _, hfalse⟩, _⟩ := 𝒮.compatible a _ Set.univ haPos hcov
  exact hfalse

end PointfreeContinuityPrinciple

end Papers.arxiv_1802_04512
