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

public import PaperLib.Order.FormalTopology.PositiveTopology
public import Mathlib.CategoryTheory.Category.Basic

/-!
# Concrete Spaces and the Category `CSpa`

This module formalizes Section 2.1 (together with the concrete-to-pointfree positive-topology
assignment from Section 2.2) of Tatsuji Kawai and Giovanni Sambin, *The principle of pointfree
continuity* (`arXiv:1802.04512v4`, LMCS 2019), under standard Lean axioms (with all proofs in this
module constructive and free of `Classical.choice`):

1. **Concrete spaces (`ConcreteSpace`, `CSpa`)**: concrete spaces `(X, ⊩, S)` equipped with basic
   extensions `cspaExt`, `cspaExtSet`, downward refinement `cspaDownElem`, `cspaDownSet`, and
   the induced positive topology `ConcreteSpace.toPositiveTopology`.
2. **Morphisms of concrete spaces**: relation pairs `IsRelationPair`, convergent relation pairs
   `IsConvergentRelPair`, equivalence `RelPairEquiv`, and the category `CSpa`.

## Main declarations

- `cspaExt`, `cspaExtSet`, `cspaCovSingleton`, `cspaDownElem`, `cspaDownSet`
- `IsConcreteSpace`, `ConcreteSpace`, `CSpa`, `isConcreteSpace_iff_isNeighborhoodPresentation`
- `ConcreteSpace.diamond`, `ConcreteSpace.rest`, `ConcreteSpace.toPositiveTopology`
- `IsRelationPair`, `IsConvergentRelPair`, `RelPairEquiv`, `CSpa.instCategory`

## Source correspondence

- `ContMF_lmcs_arXiv_20190219.tex` (`arXiv:1802.04512v4`):
  - Definition 2.1 (`def:ConcreteSpace`, lines 358--388): `cspaExt`, `cspaExtSet`,
    `cspaCovSingleton`, `cspaDownElem`, `cspaDownSet`, `IsConcreteSpace`, `ConcreteSpace`,
    `isConcreteSpace_iff_isNeighborhoodPresentation`.
  - Definition 2.2 (`eq:EqualityCSpa`, lines 393--421): `IsRelationPair`, `IsConvergentRelPair`,
    `RelPairEquiv`, `CSpa`, `CSpa.instCategory`.
  - Section 2.2 equations (`eq:Representable`, `def:Diamond`, lines 574--605):
    `ConcreteSpace.diamond`, `ConcreteSpace.rest`, `ConcreteSpace.toPositiveTopology`.
-/

public section

universe u v

namespace Papers.arxiv_1802_04512

open CategoryTheory FormalTopology

/-! ### Section 2.1: Concrete spaces and the category `CSpa` -/

section ConcreteSpaceDefs

variable {X : Type u} {S : Type v}

/-- Extension `ext(a) = {x | x ⊩ a}` of a basic neighbourhood index `a : S`. -/
@[expose] def cspaExt (rlz : X → S → Prop) (a : S) : Set X := extOfRel rlz a

theorem cspaExt_def (rlz : X → S → Prop) (a : S) : cspaExt rlz a = {x | rlz x a} := by rfl

@[simp, grind =] theorem mem_cspaExt_iff {rlz : X → S → Prop} {a : S} {x : X} :
    x ∈ cspaExt rlz a ↔ rlz x a := by rfl

/-- Extension `ext(U) = ⋃_{a ∈ U} ext(a)` of a subset `U : Set S`. -/
@[expose] def cspaExtSet (rlz : X → S → Prop) (U : Set S) : Set X := {x | ∃ a ∈ U, rlz x a}

theorem cspaExtSet_def (rlz : X → S → Prop) (U : Set S) :
    cspaExtSet rlz U = {x | ∃ a ∈ U, rlz x a} := by rfl

@[simp, grind =] theorem mem_cspaExtSet_iff {rlz : X → S → Prop} {U : Set S} {x : X} :
    x ∈ cspaExtSet rlz U ↔ ∃ a ∈ U, rlz x a := by rfl

theorem cspaExtSet_eq_relPreimage (rlz : X → S → Prop) (U : Set S) :
    cspaExtSet rlz U = relPreimage rlz U := by rfl

@[simp] theorem cspaExtSet_singleton (rlz : X → S → Prop) (a : S) :
    cspaExtSet rlz {a} = cspaExt rlz a := by
  ext x; simp

@[simp] theorem cspaExtSet_empty (rlz : X → S → Prop) : cspaExtSet rlz ∅ = ∅ := by
  ext x; simp

@[simp] theorem cspaExtSet_union (rlz : X → S → Prop) (U V : Set S) :
    cspaExtSet rlz (U ∪ V) = cspaExtSet rlz U ∪ cspaExtSet rlz V := by
  ext x; simp [or_and_right, exists_or]

theorem cspaExtSet_mono (rlz : X → S → Prop) {U V : Set S} (h : U ⊆ V) :
    cspaExtSet rlz U ⊆ cspaExtSet rlz V :=
  fun _ ⟨a, haU, hxa⟩ ↦ ⟨a, h haU, hxa⟩

/-- Concrete singleton cover `a ◁_𝒳 {b} ↔ ext(a) ⊆ ext(b)`. -/
@[expose] def cspaCovSingleton (rlz : X → S → Prop) (a b : S) : Prop :=
  cspaExt rlz a ⊆ cspaExt rlz b

theorem cspaCovSingleton_def (rlz : X → S → Prop) (a b : S) :
    cspaCovSingleton rlz a b ↔ cspaExt rlz a ⊆ cspaExt rlz b := by rfl

@[simp, grind =] theorem cspaCovSingleton_iff {rlz : X → S → Prop} {a b : S} :
    cspaCovSingleton rlz a b ↔ cspaExt rlz a ⊆ cspaExt rlz b := by rfl

/-- Common refinement `a ↓ b = {c | c ◁_𝒳 {a} ∧ c ◁_𝒳 {b}}` in a concrete space. -/
@[expose] def cspaDownElem (rlz : X → S → Prop) (a b : S) : Set S :=
  {c | cspaCovSingleton rlz c a ∧ cspaCovSingleton rlz c b}

theorem cspaDownElem_def (rlz : X → S → Prop) (a b : S) :
    cspaDownElem rlz a b = {c | cspaCovSingleton rlz c a ∧ cspaCovSingleton rlz c b} := by rfl

@[simp, grind =] theorem mem_cspaDownElem_iff {rlz : X → S → Prop} {a b c : S} :
    c ∈ cspaDownElem rlz a b ↔ cspaExt rlz c ⊆ cspaExt rlz a ∧ cspaExt rlz c ⊆ cspaExt rlz b := by
  rfl

theorem cspaDownElem_eq_nbhdDown (rlz : X → S → Prop) (a b : S) :
    cspaDownElem rlz a b = nbhdDown (extOfRel rlz) a b := by rfl

/-- Subset-level common refinement `U ↓ V = ⋃_{a ∈ U, b ∈ V} (a ↓ b)` in a concrete space. -/
@[expose] def cspaDownSet (rlz : X → S → Prop) (U V : Set S) : Set S :=
  {c | ∃ a ∈ U, ∃ b ∈ V, c ∈ cspaDownElem rlz a b}

theorem cspaDownSet_def (rlz : X → S → Prop) (U V : Set S) :
    cspaDownSet rlz U V = {c | ∃ a ∈ U, ∃ b ∈ V, c ∈ cspaDownElem rlz a b} := by rfl

@[simp, grind =] theorem mem_cspaDownSet_iff {rlz : X → S → Prop} {U V : Set S} {c : S} :
    c ∈ cspaDownSet rlz U V ↔
      ∃ a ∈ U, ∃ b ∈ V, cspaExt rlz c ⊆ cspaExt rlz a ∧ cspaExt rlz c ⊆ cspaExt rlz b := by rfl

@[simp] theorem cspaDownSet_singleton (rlz : X → S → Prop) (a b : S) :
    cspaDownSet rlz {a} {b} = cspaDownElem rlz a b := by
  ext c; simp

/-- Concrete-space axioms asserting `ext(a) ∩ ext(b) = ext(a ↓ b)` and `X = ext(S)`. -/
def IsConcreteSpace (rlz : X → S → Prop) : Prop :=
  (∀ a b : S, cspaExt rlz a ∩ cspaExt rlz b = cspaExtSet rlz (cspaDownElem rlz a b)) ∧
    (Set.univ : Set X) = cspaExtSet rlz Set.univ

theorem isConcreteSpace_def (rlz : X → S → Prop) :
    IsConcreteSpace rlz ↔
      (∀ a b : S, cspaExt rlz a ∩ cspaExt rlz b = cspaExtSet rlz (cspaDownElem rlz a b)) ∧
        (Set.univ : Set X) = cspaExtSet rlz Set.univ := by rfl

/-- `IsConcreteSpace rlz` agrees with `FormalTopology.IsNeighborhoodPresentation (extOfRel rlz)`. -/
theorem isConcreteSpace_iff_isNeighborhoodPresentation (rlz : X → S → Prop) :
    IsConcreteSpace rlz ↔ IsNeighborhoodPresentation (extOfRel rlz) := by
  rw [isConcreteSpace_def, isNeighborhoodPresentation_def]
  refine ⟨fun ⟨hb1, hb2⟩ ↦ ⟨fun x ↦ ?_, fun a b x hx ↦ ?_⟩,
    fun ⟨hc, hi⟩ ↦ ⟨fun a b ↦ Set.Subset.antisymm (fun x hx ↦ ?_) ?_, ?_⟩⟩
  · have hx : x ∈ cspaExtSet rlz Set.univ := hb2 ▸ Set.mem_univ x
    obtain ⟨a, _, hxa⟩ := hx; exact ⟨a, hxa⟩
  · have hx' : x ∈ cspaExtSet rlz (cspaDownElem rlz a b) := (hb1 a b) ▸ hx
    obtain ⟨c, ⟨hca, hcb⟩, hxc⟩ := hx'
    exact ⟨c, hxc, fun y hy ↦ ⟨hca hy, hcb hy⟩⟩
  · obtain ⟨c, hxc, hcab⟩ := hi a b x hx
    exact ⟨c, ⟨fun y hy ↦ (hcab hy).1, fun y hy ↦ (hcab hy).2⟩, hxc⟩
  · rintro x ⟨c, ⟨hca, hcb⟩, hxc⟩; exact ⟨hca hxc, hcb hxc⟩
  · ext x; simp only [Set.mem_univ, mem_cspaExtSet_iff, true_iff, true_and]; exact hc x

end ConcreteSpaceDefs

/-- A bundled concrete space `𝒳 = (X, ⊩, S)` whose basic extensions form a neighbourhood base. -/
structure ConcreteSpace : Type (u + 1) where
  /-- Underlying type of points. -/
  X : Type u
  /-- Underlying index set of basic neighbourhoods. -/
  S : Type u
  /-- Forcing / neighbourhood-membership relation `⊩` from `X` to `S`. -/
  rlz : X → S → Prop
  /-- Proof that `rlz` satisfies the concrete-space neighbourhood-base axioms. -/
  isConcreteSpace : IsConcreteSpace rlz

/-- Category-level alias `CSpa` for `ConcreteSpace`. -/
abbrev CSpa : Type (u + 1) := ConcreteSpace.{u}

namespace ConcreteSpace

variable (𝒳 : ConcreteSpace.{u})

/-- Extension `ext(a)` of `a : 𝒳.S` in `𝒳`. -/
@[expose] def ext (a : 𝒳.S) : Set 𝒳.X := cspaExt 𝒳.rlz a

/-- Extension `ext(U)` of `U : Set 𝒳.S` in `𝒳`. -/
@[expose] def extSet (U : Set 𝒳.S) : Set 𝒳.X := cspaExtSet 𝒳.rlz U

/-- Common-refinement set `a ↓ b` in `𝒳`. -/
@[expose] def downElem (a b : 𝒳.S) : Set 𝒳.S := cspaDownElem 𝒳.rlz a b

/-- Subset-level common refinement `U ↓ V` in `𝒳`. -/
@[expose] def downSet (U V : Set 𝒳.S) : Set 𝒳.S := cspaDownSet 𝒳.rlz U V

/-- Basic open neighbourhoods `♢ x = {a ∈ S | x ⊩ a}` of `x : 𝒳.X`. -/
@[expose] def diamond (x : 𝒳.X) : Set 𝒳.S := {a | 𝒳.rlz x a}

/-- Closed-subset operator `rest(U) = {x ∈ X | ♢ x ⊆ U}` of `U : Set 𝒳.S`. -/
@[expose] def rest (U : Set 𝒳.S) : Set 𝒳.X := {x | 𝒳.diamond x ⊆ U}

/-- Concrete cover `a ◁_𝒳 U ↔ ext(a) ⊆ ext(U)`. -/
@[expose] def cov (a : 𝒳.S) (U : Set 𝒳.S) : Prop := 𝒳.ext a ⊆ 𝒳.extSet U

/-- Concrete positivity `a ⋉_𝒳 U ↔ ext(a) ≬ rest(U)`. -/
@[expose] def pos (a : 𝒳.S) (U : Set 𝒳.S) : Prop := SetOverlaps (𝒳.ext a) (𝒳.rest U)

@[simp, grind =] theorem mem_ext_iff {a : 𝒳.S} {x : 𝒳.X} : x ∈ 𝒳.ext a ↔ 𝒳.rlz x a := Iff.rfl

@[simp, grind =] theorem mem_extSet_iff {U : Set 𝒳.S} {x : 𝒳.X} :
    x ∈ 𝒳.extSet U ↔ ∃ a ∈ U, 𝒳.rlz x a := Iff.rfl

@[simp] theorem extSet_singleton (a : 𝒳.S) : 𝒳.extSet {a} = 𝒳.ext a :=
  cspaExtSet_singleton 𝒳.rlz a

@[simp] theorem downSet_singleton (a b : 𝒳.S) : 𝒳.downSet {a} {b} = 𝒳.downElem a b :=
  cspaDownSet_singleton 𝒳.rlz a b

theorem extSet_mono {U V : Set 𝒳.S} (h : U ⊆ V) : 𝒳.extSet U ⊆ 𝒳.extSet V :=
  cspaExtSet_mono 𝒳.rlz h

@[simp, grind =] theorem mem_diamond_iff {x : 𝒳.X} {a : 𝒳.S} :
    a ∈ 𝒳.diamond x ↔ 𝒳.rlz x a := Iff.rfl

@[simp, grind =] theorem mem_rest_iff {U : Set 𝒳.S} {x : 𝒳.X} :
    x ∈ 𝒳.rest U ↔ 𝒳.diamond x ⊆ U := Iff.rfl

@[simp, grind =] theorem cov_iff {a : 𝒳.S} {U : Set 𝒳.S} :
    𝒳.cov a U ↔ 𝒳.ext a ⊆ 𝒳.extSet U := Iff.rfl

@[simp, grind =] theorem pos_iff {a : 𝒳.S} {U : Set 𝒳.S} :
    𝒳.pos a U ↔ ∃ x : 𝒳.X, 𝒳.rlz x a ∧ 𝒳.diamond x ⊆ U := Iff.rfl

theorem ext_inter_eq_downElem (a b : 𝒳.S) :
    𝒳.ext a ∩ 𝒳.ext b = 𝒳.extSet (𝒳.downElem a b) := 𝒳.isConcreteSpace.1 a b

theorem univ_eq_extSet_univ : (Set.univ : Set 𝒳.X) = 𝒳.extSet Set.univ := 𝒳.isConcreteSpace.2

theorem exists_rlz (x : 𝒳.X) : ∃ a : 𝒳.S, 𝒳.rlz x a := by
  have hx : x ∈ 𝒳.extSet Set.univ := 𝒳.univ_eq_extSet_univ ▸ Set.mem_univ x
  obtain ⟨a, _, hxa⟩ := hx; exact ⟨a, hxa⟩

theorem extSet_inter_eq_downSet (U V : Set 𝒳.S) :
    𝒳.extSet U ∩ 𝒳.extSet V = 𝒳.extSet (𝒳.downSet U V) := by
  ext x; constructor
  · rintro ⟨⟨a, haU, hxa⟩, ⟨b, hbV, hxb⟩⟩
    have hxab : x ∈ 𝒳.extSet (𝒳.downElem a b) :=
      𝒳.ext_inter_eq_downElem a b ▸ ⟨hxa, hxb⟩
    obtain ⟨c, hc, hxc⟩ := hxab
    exact ⟨c, ⟨a, haU, b, hbV, hc⟩, hxc⟩
  · rintro ⟨c, ⟨a, haU, b, hbV, hca, hcb⟩, hxc⟩
    exact ⟨⟨a, haU, hca hxc⟩, ⟨b, hbV, hcb hxc⟩⟩

theorem downSet_eq_coverDown (U V : Set 𝒳.S) : 𝒳.downSet U V = coverDown 𝒳.cov U V := by
  ext c; simp only [downSet, mem_cspaDownSet_iff, mem_coverDown_iff, cov_iff, extSet_singleton]; rfl

theorem downElem_eq_coverDown_singleton (a b : 𝒳.S) :
    𝒳.downElem a b = coverDown 𝒳.cov {a} {b} := by
  rw [← 𝒳.downSet_eq_coverDown, 𝒳.downSet_singleton]

/-- `𝒳.cov` is a convergent cover on `𝒳.S`. -/
theorem isConvergentCover_cov : IsConvergentCover 𝒳.cov := by
  refine ⟨⟨fun a U ha x hxa ↦ ⟨a, ha, hxa⟩, fun a U V haU hUV x hxa ↦ ?_⟩,
    fun a U V haU haV x hxa ↦ ?_⟩
  · obtain ⟨u, huU, hxu⟩ := haU hxa; exact hUV u huU hxu
  · rw [← 𝒳.downSet_eq_coverDown, ← 𝒳.extSet_inter_eq_downSet]
    exact ⟨haU hxa, haV hxa⟩

/-- `𝒳.pos` is a positivity relation compatible with `𝒳.cov`. -/
theorem isPositivityRel_pos : IsPositivityRel 𝒳.pos :=
  ⟨fun _ _ ⟨_, hxa, hxV⟩ ↦ hxV hxa,
   fun _ _ _ ⟨x, hxa, hxV⟩ hVW ↦ ⟨x, hxa, fun b hxb ↦ hVW b ⟨x, hxb, hxV⟩⟩⟩

theorem isCompatiblePositivity_pos : IsCompatiblePositivity 𝒳.cov 𝒳.pos :=
  fun _ _ _ ⟨x, hxa, hxV⟩ haU ↦ let ⟨u, huU, hxu⟩ := haU hxa; ⟨u, huU, x, hxu, hxV⟩

/-- The positive topology `𝒮_𝒳 = (S, ◁_𝒳, ⋉_𝒳)` determined by a concrete space `𝒳`. -/
@[expose] def toPositiveTopology : PositiveTopology.{u} where
  carrier := 𝒳.S
  cov := 𝒳.cov
  isBasicCover := 𝒳.isConvergentCover_cov.1
  convergent := 𝒳.isConvergentCover_cov.2
  pos := 𝒳.pos
  isPositivity := 𝒳.isPositivityRel_pos
  compatible := 𝒳.isCompatiblePositivity_pos

@[simp] theorem toPositiveTopology_carrier : (𝒳.toPositiveTopology : Type u) = 𝒳.S := rfl

@[simp, grind =] theorem toPositiveTopology_cov (a : 𝒳.S) (U : Set 𝒳.S) :
    𝒳.toPositiveTopology.cov a U ↔ 𝒳.ext a ⊆ 𝒳.extSet U := Iff.rfl

@[simp, grind =] theorem toPositiveTopology_pos (a : 𝒳.S) (U : Set 𝒳.S) :
    𝒳.toPositiveTopology.pos a U ↔ ∃ x : 𝒳.X, 𝒳.rlz x a ∧ 𝒳.diamond x ⊆ U := Iff.rfl

end ConcreteSpace

section CSpaMorphisms

/-- A relation pair `(r, s)` from `𝒳` to `𝒴` satisfies `⊩' ∘ r = s ∘ ⊩`. -/
def IsRelationPair (𝒳 𝒴 : ConcreteSpace.{u}) (r : 𝒳.X → 𝒴.X → Prop)
    (s : 𝒳.S → 𝒴.S → Prop) : Prop :=
  relComp 𝒴.rlz r = relComp s 𝒳.rlz

theorem isRelationPair_def (𝒳 𝒴 : ConcreteSpace.{u}) (r : 𝒳.X → 𝒴.X → Prop)
    (s : 𝒳.S → 𝒴.S → Prop) :
    IsRelationPair 𝒳 𝒴 r s ↔ relComp 𝒴.rlz r = relComp s 𝒳.rlz := Iff.rfl

theorem IsRelationPair.iff_forall {𝒳 𝒴 : ConcreteSpace.{u}} {r : 𝒳.X → 𝒴.X → Prop}
    {s : 𝒳.S → 𝒴.S → Prop} :
    IsRelationPair 𝒳 𝒴 r s ↔
      ∀ (x : 𝒳.X) (b : 𝒴.S), (∃ y : 𝒴.X, r x y ∧ 𝒴.rlz y b) ↔ ∃ a : 𝒳.S, 𝒳.rlz x a ∧ s a b :=
  ⟨fun h x b ↦ by simpa [relComp_def] using congr_fun (congr_fun h x) b,
   fun h ↦ funext fun x ↦ funext fun b ↦ propext (h x b)⟩

theorem IsRelationPair.mem_extSet_relPreimage {𝒳 𝒴 : ConcreteSpace.{u}} {r : 𝒳.X → 𝒴.X → Prop}
    {s : 𝒳.S → 𝒴.S → Prop} (hrs : IsRelationPair 𝒳 𝒴 r s) (W : Set 𝒴.S) (x : 𝒳.X) :
    x ∈ 𝒳.extSet (relPreimage s W) ↔ ∃ y : 𝒴.X, r x y ∧ y ∈ 𝒴.extSet W := by
  have hiff := IsRelationPair.iff_forall.mp hrs
  constructor
  · rintro ⟨a, ⟨b, hbW, hsab⟩, hxa⟩
    obtain ⟨y, hrxy, hyb⟩ := (hiff x b).mpr ⟨a, hxa, hsab⟩
    exact ⟨y, hrxy, b, hbW, hyb⟩
  · rintro ⟨y, hrxy, b, hbW, hyb⟩
    obtain ⟨a, hxa, hsab⟩ := (hiff x b).mp ⟨y, hrxy, hyb⟩
    exact ⟨a, ⟨b, hbW, hsab⟩, hxa⟩

/-- A relation pair `(r, s) : 𝒳 → 𝒴` is convergent if preimages under `s` commute with binary
common refinements and cover `𝒳` in extension. -/
def IsConvergentRelPair (𝒳 𝒴 : ConcreteSpace.{u}) (r : 𝒳.X → 𝒴.X → Prop)
    (s : 𝒳.S → 𝒴.S → Prop) : Prop :=
  IsRelationPair 𝒳 𝒴 r s ∧
    (∀ a b : 𝒴.S,
      𝒳.extSet (𝒳.downSet (relPreimage s {a}) (relPreimage s {b})) =
        𝒳.extSet (relPreimage s (𝒴.downElem a b))) ∧
    𝒳.extSet Set.univ = 𝒳.extSet (relPreimage s Set.univ)

theorem isConvergentRelPair_def (𝒳 𝒴 : ConcreteSpace.{u}) (r : 𝒳.X → 𝒴.X → Prop)
    (s : 𝒳.S → 𝒴.S → Prop) :
    IsConvergentRelPair 𝒳 𝒴 r s ↔
      IsRelationPair 𝒳 𝒴 r s ∧
        (∀ a b : 𝒴.S,
          𝒳.extSet (𝒳.downSet (relPreimage s {a}) (relPreimage s {b})) =
            𝒳.extSet (relPreimage s (𝒴.downElem a b))) ∧
        𝒳.extSet Set.univ = 𝒳.extSet (relPreimage s Set.univ) := Iff.rfl

theorem IsConvergentRelPair.isRelationPair {𝒳 𝒴 : ConcreteSpace.{u}}
    {r : 𝒳.X → 𝒴.X → Prop} {s : 𝒳.S → 𝒴.S → Prop} (h : IsConvergentRelPair 𝒳 𝒴 r s) :
    IsRelationPair 𝒳 𝒴 r s := h.1

theorem IsConvergentRelPair.down_eq {𝒳 𝒴 : ConcreteSpace.{u}}
    {r : 𝒳.X → 𝒴.X → Prop} {s : 𝒳.S → 𝒴.S → Prop} (h : IsConvergentRelPair 𝒳 𝒴 r s)
    (a b : 𝒴.S) :
    𝒳.extSet (𝒳.downSet (relPreimage s {a}) (relPreimage s {b})) =
      𝒳.extSet (relPreimage s (𝒴.downElem a b)) := h.2.1 a b

theorem IsConvergentRelPair.univ_eq {𝒳 𝒴 : ConcreteSpace.{u}}
    {r : 𝒳.X → 𝒴.X → Prop} {s : 𝒳.S → 𝒴.S → Prop} (h : IsConvergentRelPair 𝒳 𝒴 r s) :
    𝒳.extSet Set.univ = 𝒳.extSet (relPreimage s Set.univ) := h.2.2

/-- Equality `(⊩' ∘ r = ⊩' ∘ r')` of convergent relation pairs in `CSpa`. -/
def RelPairEquiv (𝒳 𝒴 : ConcreteSpace.{u})
    (p q : (𝒳.X → 𝒴.X → Prop) × (𝒳.S → 𝒴.S → Prop)) : Prop :=
  relComp 𝒴.rlz p.1 = relComp 𝒴.rlz q.1

theorem relPairEquiv_def (𝒳 𝒴 : ConcreteSpace.{u})
    (p q : (𝒳.X → 𝒴.X → Prop) × (𝒳.S → 𝒴.S → Prop)) :
    RelPairEquiv 𝒳 𝒴 p q ↔ relComp 𝒴.rlz p.1 = relComp 𝒴.rlz q.1 := Iff.rfl

theorem isConvergentRelPair_id (𝒳 : ConcreteSpace.{u}) :
    IsConvergentRelPair 𝒳 𝒳 (relId 𝒳.X) (relId 𝒳.S) := by
  refine ⟨by rw [isRelationPair_def, relComp_id_right, relComp_id_left], fun a b ↦ ?_, ?_⟩
  · simp only [relPreimage_relId, 𝒳.downSet_singleton]
  · simp only [relPreimage_relId]

theorem isConvergentRelPair_comp {𝒳 𝒴 𝒵 : ConcreteSpace.{u}}
    {r₁ : 𝒳.X → 𝒴.X → Prop} {s₁ : 𝒳.S → 𝒴.S → Prop}
    {r₂ : 𝒴.X → 𝒵.X → Prop} {s₂ : 𝒴.S → 𝒵.S → Prop}
    (h₁ : IsConvergentRelPair 𝒳 𝒴 r₁ s₁) (h₂ : IsConvergentRelPair 𝒴 𝒵 r₂ s₂) :
    IsConvergentRelPair 𝒳 𝒵 (relComp r₂ r₁) (relComp s₂ s₁) := by
  have hr₁ := h₁.1
  have hr₂ := h₂.1
  have hr : IsRelationPair 𝒳 𝒵 (relComp r₂ r₁) (relComp s₂ s₁) := by
    rw [isRelationPair_def] at hr₁ hr₂ ⊢
    rw [relComp_assoc, hr₂, ← relComp_assoc, hr₁, relComp_assoc]
  have hsub : ∀ {U V : Set 𝒴.S}, 𝒴.extSet U = 𝒴.extSet V →
      𝒳.extSet (relPreimage s₁ U) = 𝒳.extSet (relPreimage s₁ V) := fun hUV ↦ by
    ext x; rw [h₁.1.mem_extSet_relPreimage, h₁.1.mem_extSet_relPreimage, hUV]
  refine ⟨hr, fun a b ↦ ?_, ?_⟩
  · rw [relPreimage_relComp, relPreimage_relComp, relPreimage_relComp, ← 𝒳.extSet_inter_eq_downSet]
    have hpull : 𝒳.extSet (relPreimage s₁ (relPreimage s₂ {a})) ∩
        𝒳.extSet (relPreimage s₁ (relPreimage s₂ {b})) =
        𝒳.extSet (relPreimage s₁ (𝒴.downSet (relPreimage s₂ {a}) (relPreimage s₂ {b}))) := by
      ext x; constructor
      · rintro ⟨⟨a₁, ⟨u, hu, hs₁a⟩, hx₁⟩, ⟨a₂, ⟨v, hv, hs₁b⟩, hx₂⟩⟩
        have hmem : x ∈ 𝒳.extSet (𝒳.downSet (relPreimage s₁ {u}) (relPreimage s₁ {v})) := by
          rw [← 𝒳.extSet_inter_eq_downSet]
          exact ⟨⟨a₁, ⟨u, rfl, hs₁a⟩, hx₁⟩, ⟨a₂, ⟨v, rfl, hs₁b⟩, hx₂⟩⟩
        rw [h₁.2.1 u v] at hmem
        refine 𝒳.extSet_mono (relPreimage_mono s₁ ?_) hmem
        intro w hw; exact ⟨u, hu, v, hv, hw⟩
      · intro hx
        obtain ⟨y, hy, hyuv⟩ := (h₁.1.mem_extSet_relPreimage _ x).mp hx
        rw [← 𝒴.extSet_inter_eq_downSet] at hyuv
        exact ⟨(h₁.1.mem_extSet_relPreimage _ x).mpr ⟨y, hy, hyuv.1⟩,
          (h₁.1.mem_extSet_relPreimage _ x).mpr ⟨y, hy, hyuv.2⟩⟩
    rw [hpull, hsub (h₂.2.1 a b)]
  · rw [relPreimage_relComp, h₁.2.2, hsub h₂.2.2]

namespace CSpa

theorem relPairEquiv_comp {𝒳 𝒴 𝒵 : CSpa.{u}}
    {p₁ q₁ : {p : (𝒳.X → 𝒴.X → Prop) × (𝒳.S → 𝒴.S → Prop) // IsConvergentRelPair 𝒳 𝒴 p.1 p.2}}
    {p₂ q₂ : {p : (𝒴.X → 𝒵.X → Prop) × (𝒴.S → 𝒵.S → Prop) // IsConvergentRelPair 𝒴 𝒵 p.1 p.2}}
    (h₁ : RelPairEquiv 𝒳 𝒴 p₁.1 q₁.1) (h₂ : RelPairEquiv 𝒴 𝒵 p₂.1 q₂.1) :
    RelPairEquiv 𝒳 𝒵 (relComp p₂.1.1 p₁.1.1, relComp p₂.1.2 p₁.1.2)
      (relComp q₂.1.1 q₁.1.1, relComp q₂.1.2 q₁.1.2) := by
  rw [relPairEquiv_def] at h₁ h₂ ⊢
  have hq₂ : relComp 𝒵.rlz q₂.1.1 = relComp q₂.1.2 𝒴.rlz := q₂.2.1
  rw [relComp_assoc, h₂, hq₂, ← relComp_assoc, h₁, relComp_assoc, ← hq₂, ← relComp_assoc]

/-- Setoid of convergent relation pairs from `𝒳` to `𝒴` modulo `RelPairEquiv`. -/
@[expose] def homSetoid (𝒳 𝒴 : CSpa.{u}) :
    Setoid {p : (𝒳.X → 𝒴.X → Prop) × (𝒳.S → 𝒴.S → Prop) // IsConvergentRelPair 𝒳 𝒴 p.1 p.2} where
  r p q := RelPairEquiv 𝒳 𝒴 p.1 q.1
  iseqv := ⟨fun p ↦ (relPairEquiv_def 𝒳 𝒴 p.1 p.1).mpr rfl,
    fun {p q} h ↦ (relPairEquiv_def 𝒳 𝒴 q.1 p.1).mpr ((relPairEquiv_def 𝒳 𝒴 p.1 q.1).mp h).symm,
    fun {p q w} h₁ h₂ ↦ (relPairEquiv_def 𝒳 𝒴 p.1 w.1).mpr
      (((relPairEquiv_def 𝒳 𝒴 p.1 q.1).mp h₁).trans ((relPairEquiv_def 𝒳 𝒴 q.1 w.1).mp h₂))⟩

/-- Morphisms in `CSpa`: equivalence classes of convergent relation pairs. -/
@[expose] def Hom (𝒳 𝒴 : CSpa.{u}) : Type u := Quotient (homSetoid 𝒳 𝒴)

/-- Composition of morphisms in `CSpa`. -/
@[expose] def homComp {𝒳 𝒴 𝒵 : CSpa.{u}} (f : Hom 𝒳 𝒴) (g : Hom 𝒴 𝒵) : Hom 𝒳 𝒵 :=
  Quotient.lift₂
    (fun (p₁ : {p : (𝒳.X → 𝒴.X → Prop) × (𝒳.S → 𝒴.S → Prop) // IsConvergentRelPair 𝒳 𝒴 p.1 p.2})
         (p₂ : {p : (𝒴.X → 𝒵.X → Prop) × (𝒴.S → 𝒵.S → Prop) // IsConvergentRelPair 𝒴 𝒵 p.1 p.2}) ↦
      (Quotient.mk (homSetoid 𝒳 𝒵)
        ⟨(relComp p₂.1.1 p₁.1.1, relComp p₂.1.2 p₁.1.2),
         isConvergentRelPair_comp p₁.2 p₂.2⟩ : Hom 𝒳 𝒵))
    (fun _ _ _ _ (h₁ : RelPairEquiv 𝒳 𝒴 _ _) (h₂ : RelPairEquiv 𝒴 𝒵 _ _) ↦
      Quotient.sound (s := homSetoid 𝒳 𝒵) (relPairEquiv_comp h₁ h₂)) f g

theorem hom_id_comp {𝒳 𝒴 : CSpa.{u}} (f : Hom 𝒳 𝒴) :
    homComp (Quotient.mk (homSetoid 𝒳 𝒳) ⟨(relId 𝒳.X, relId 𝒳.S), isConvergentRelPair_id 𝒳⟩) f =
      f := by
  obtain ⟨⟨⟨r, s⟩, h⟩, rfl⟩ := Quotient.exists_rep f
  refine Quotient.sound (s := homSetoid 𝒳 𝒴) ((relPairEquiv_def 𝒳 𝒴 _ _).mpr ?_)
  dsimp only; rw [relComp_id_right]

theorem hom_comp_id {𝒳 𝒴 : CSpa.{u}} (f : Hom 𝒳 𝒴) :
    homComp f (Quotient.mk (homSetoid 𝒴 𝒴) ⟨(relId 𝒴.X, relId 𝒴.S), isConvergentRelPair_id 𝒴⟩) =
      f := by
  obtain ⟨⟨⟨r, s⟩, h⟩, rfl⟩ := Quotient.exists_rep f
  refine Quotient.sound (s := homSetoid 𝒳 𝒴) ((relPairEquiv_def 𝒳 𝒴 _ _).mpr ?_)
  dsimp only; rw [relComp_id_left]

theorem hom_assoc {𝒳 𝒴 𝒵 𝒲 : CSpa.{u}} (f : Hom 𝒳 𝒴) (g : Hom 𝒴 𝒵) (h : Hom 𝒵 𝒲) :
    homComp (homComp f g) h = homComp f (homComp g h) := by
  obtain ⟨p₁, rfl⟩ := Quotient.exists_rep f
  obtain ⟨p₂, rfl⟩ := Quotient.exists_rep g
  obtain ⟨p₃, rfl⟩ := Quotient.exists_rep h
  refine Quotient.sound (s := homSetoid 𝒳 𝒲) ((relPairEquiv_def 𝒳 𝒲 _ _).mpr ?_)
  dsimp only; simp only [relComp_assoc]

/-- Category instance on `CSpa`. -/
instance instCategory : Category.{u} CSpa.{u} where
  Hom := Hom
  id 𝒳 := Quotient.mk (homSetoid 𝒳 𝒳) ⟨(relId 𝒳.X, relId 𝒳.S), isConvergentRelPair_id 𝒳⟩
  comp := homComp
  id_comp := hom_id_comp
  comp_id := hom_comp_id
  assoc := hom_assoc

/-- Construct a morphism in `CSpa` from a convergent relation pair `(r, s)`. -/
@[expose] def mkHom {𝒳 𝒴 : CSpa.{u}} (r : 𝒳.X → 𝒴.X → Prop) (s : 𝒳.S → 𝒴.S → Prop)
    (h : IsConvergentRelPair 𝒳 𝒴 r s) : 𝒳 ⟶ 𝒴 :=
  Quotient.mk (homSetoid 𝒳 𝒴) ⟨(r, s), h⟩

/-- Quotient induction principle for morphisms in `CSpa`. -/
theorem homInductionOn {𝒳 𝒴 : CSpa.{u}} {motive : (𝒳 ⟶ 𝒴) → Prop} (f : 𝒳 ⟶ 𝒴)
    (h : ∀ r s (hrs : IsConvergentRelPair 𝒳 𝒴 r s), motive (mkHom r s hrs)) : motive f :=
  Quotient.inductionOn (s := homSetoid 𝒳 𝒴) f fun ⟨⟨r, s⟩, hrs⟩ ↦ h r s hrs

theorem hom_eq_iff {𝒳 𝒴 : CSpa.{u}} {r r' : 𝒳.X → 𝒴.X → Prop} {s s' : 𝒳.S → 𝒴.S → Prop}
    (h : IsConvergentRelPair 𝒳 𝒴 r s) (h' : IsConvergentRelPair 𝒳 𝒴 r' s') :
    mkHom r s h = mkHom r' s' h' ↔ relComp 𝒴.rlz r = relComp 𝒴.rlz r' := by
  change Quotient.mk (homSetoid 𝒳 𝒴) ⟨(r, s), h⟩ = Quotient.mk (homSetoid 𝒳 𝒴) ⟨(r', s'), h'⟩ ↔ _
  rw [Quotient.eq]; rfl

end CSpa

end CSpaMorphisms

end Papers.arxiv_1802_04512
