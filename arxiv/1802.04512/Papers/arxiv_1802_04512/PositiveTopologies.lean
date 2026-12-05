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

public import Papers.arxiv_1802_04512.ConcreteSpaces
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Positive Topologies, Formal Maps, and the Embedding Functor

This module formalizes Section 2.2 of Tatsuji Kawai and Giovanni Sambin, *The principle of
pointfree continuity* (`arXiv:1802.04512v4`, LMCS 2019), under standard Lean axioms (with all
proofs in this module constructive and free of `Classical.choice`):

1. **Positive topologies (`PTop`)**: subset-level positivity `SubsetPos`, maximal positivity
   predicate `HasMaxPositivity`, formal maps `IsFormalMap`, formal-map equality `FormalMapEquiv`,
   and the category `PTop` built on `PaperLib.FormalTopology.PositiveTopology`.
2. **Representable positive topologies and the full and faithful functor `Fs`**: representability
   `IsRepresentable`, lifting formal maps along `pointRelOfFormalMap`, and the full and faithful
   functor `fsFunctor : CSpa ⥤ PTop`.

## Main declarations

- `SubsetPos`, `HasMaxPositivity`, `IsFormalMap`, `FormalMapEquiv`, `PTop`, `PTop.instCategory`
- `IsRepresentable`, `isFormalMap_of_isConvergentRelPair`, `pointRelOfFormalMap`,
  `isConvergentRelPair_pointRelOfFormalMap`
- `fsFunctor`, `fsFullyFaithful`, `instFullFsFunctor`, `instFaithfulFsFunctor`

## Source correspondence

- `ContMF_lmcs_arXiv_20190219.tex` (`arXiv:1802.04512v4`):
  - Definition 2.3 (`def:PositiveTop`, lines 453--507):
    `PaperLib.FormalTopology.PositiveTopology` (reused from
    `PaperLib.Order.FormalTopology.PositiveTopology`), `SubsetPos`.
  - Definition 2.6 (`def:FormalMap`, `eq:EqualityPTop`, lines 538--572): `IsFormalMap`,
    `FormalMapEquiv`, `PTop`, `PTop.instCategory`.
  - Definition 2.7 (lines 606--610): `IsRepresentable`.
  - Theorem 2.8 (`thm:FundThm`, lines 622--640): `isFormalMap_of_isConvergentRelPair`,
    `fsFunctor`, `fsFullyFaithful`, `instFullFsFunctor`, `instFaithfulFsFunctor`.
-/

public section

universe u v u₂

namespace Papers.arxiv_1802_04512

open CategoryTheory FormalTopology

/-! ### Section 2.2: Positive topologies, formal maps, `PTop`, and `Fs : CSpa ⥤ PTop` -/

section PositiveTopologiesAndPTop

/-- Existential extension `U ⋉ V ↔ ∃ a ∈ U, a ⋉ V` of a positivity relation to subsets. -/
def SubsetPos {S : Type*} (pos : S → Set S → Prop) (U V : Set S) : Prop :=
  ∃ a ∈ U, pos a V

theorem subsetPos_def {S : Type*} (pos : S → Set S → Prop) (U V : Set S) :
    SubsetPos pos U V ↔ ∃ a ∈ U, pos a V := by rfl

@[simp, grind =] theorem subsetPos_iff {S : Type*} {pos : S → Set S → Prop} {U V : Set S} :
    SubsetPos pos U V ↔ ∃ a ∈ U, pos a V := by rfl

theorem subsetPos_singleton_left {S : Type*} (pos : S → Set S → Prop) (a : S) (V : Set S) :
    SubsetPos pos {a} V ↔ pos a V := by simp

/-- Predicate asserting that `𝒯.pos` is the greatest positivity compatible with `𝒯.cov`. -/
def HasMaxPositivity (𝒯 : PositiveTopology.{u}) : Prop :=
  ∀ (a : 𝒯) (V : Set 𝒯), maxPositivityRel 𝒯.cov a V → 𝒯.pos a V

theorem hasMaxPositivity_def (𝒯 : PositiveTopology.{u}) :
    HasMaxPositivity 𝒯 ↔ ∀ (a : 𝒯) (V : Set 𝒯), maxPositivityRel 𝒯.cov a V → 𝒯.pos a V := by
  rfl

theorem hasMaxPositivity_iff_eq (𝒯 : PositiveTopology.{u}) :
    HasMaxPositivity 𝒯 ↔ 𝒯.pos = maxPositivityRel 𝒯.cov :=
  ⟨fun h ↦ funext fun a ↦ funext fun V ↦ propext
      ⟨le_maxPositivityRel 𝒯.isPositivity 𝒯.compatible, h a V⟩,
   fun h _ _ hm ↦ h ▸ hm⟩

theorem hasMaxPositivity_toMaxPositiveTopology (𝒮 : ConvergentCover.{u}) :
    HasMaxPositivity 𝒮.toMaxPositiveTopology := fun _ _ h ↦ h

/-- Formal map `s : 𝒮 → 𝒯` between positive topologies: a relation whose preimages cover `𝒮`,
preserve binary common refinements and covers, and reflect positivity along universal preimages. -/
def IsFormalMap (𝒮 : PositiveTopology.{u}) (𝒯 : PositiveTopology.{v})
    (s : 𝒮 → 𝒯 → Prop) : Prop :=
  SubsetCovers 𝒮.cov Set.univ (relPreimage s Set.univ) ∧
    (∀ b c : 𝒯, SubsetCovers 𝒮.cov
      (coverDown 𝒮.cov (relPreimage s {b}) (relPreimage s {c}))
      (relPreimage s (coverDown 𝒯.cov {b} {c}))) ∧
    (∀ (b : 𝒯) (V : Set 𝒯), 𝒯.cov b V → SubsetCovers 𝒮.cov (relPreimage s {b}) (relPreimage s V)) ∧
    ∀ (b : 𝒯) (V : Set 𝒯), SubsetPos 𝒮.pos (relPreimage s {b}) (relUniversalPreimage s V) →
      𝒯.pos b V

theorem isFormalMap_def (𝒮 : PositiveTopology.{u}) (𝒯 : PositiveTopology.{v})
    (s : 𝒮 → 𝒯 → Prop) :
    IsFormalMap 𝒮 𝒯 s ↔
      SubsetCovers 𝒮.cov Set.univ (relPreimage s Set.univ) ∧
        (∀ b c : 𝒯, SubsetCovers 𝒮.cov
          (coverDown 𝒮.cov (relPreimage s {b}) (relPreimage s {c}))
          (relPreimage s (coverDown 𝒯.cov {b} {c}))) ∧
        (∀ (b : 𝒯) (V : Set 𝒯), 𝒯.cov b V →
          SubsetCovers 𝒮.cov (relPreimage s {b}) (relPreimage s V)) ∧
        ∀ (b : 𝒯) (V : Set 𝒯), SubsetPos 𝒮.pos (relPreimage s {b}) (relUniversalPreimage s V) →
          𝒯.pos b V := by rfl

theorem IsFormalMap.fm1 {𝒮 : PositiveTopology.{u}} {𝒯 : PositiveTopology.{v}}
    {s : 𝒮 → 𝒯 → Prop} (hs : IsFormalMap 𝒮 𝒯 s) :
    SubsetCovers 𝒮.cov Set.univ (relPreimage s Set.univ) := hs.1

theorem IsFormalMap.fm2 {𝒮 : PositiveTopology.{u}} {𝒯 : PositiveTopology.{v}}
    {s : 𝒮 → 𝒯 → Prop} (hs : IsFormalMap 𝒮 𝒯 s) (b c : 𝒯) :
    SubsetCovers 𝒮.cov (coverDown 𝒮.cov (relPreimage s {b}) (relPreimage s {c}))
      (relPreimage s (coverDown 𝒯.cov {b} {c})) := hs.2.1 b c

theorem IsFormalMap.fm3 {𝒮 : PositiveTopology.{u}} {𝒯 : PositiveTopology.{v}}
    {s : 𝒮 → 𝒯 → Prop} (hs : IsFormalMap 𝒮 𝒯 s) {b : 𝒯} {V : Set 𝒯} (hbV : 𝒯.cov b V) :
    SubsetCovers 𝒮.cov (relPreimage s {b}) (relPreimage s V) := hs.2.2.1 b V hbV

theorem IsFormalMap.fm4 {𝒮 : PositiveTopology.{u}} {𝒯 : PositiveTopology.{v}}
    {s : 𝒮 → 𝒯 → Prop} (hs : IsFormalMap 𝒮 𝒯 s) {b : 𝒯} {V : Set 𝒯}
    (hb : SubsetPos 𝒮.pos (relPreimage s {b}) (relUniversalPreimage s V)) : 𝒯.pos b V :=
  hs.2.2.2 b V hb

theorem IsFormalMap.subsetCovers_preimage {𝒮 : PositiveTopology.{u}} {𝒯 : PositiveTopology.{v}}
    {s : 𝒮 → 𝒯 → Prop} (hs : IsFormalMap 𝒮 𝒯 s) {U V : Set 𝒯} (hUV : SubsetCovers 𝒯.cov U V) :
    SubsetCovers 𝒮.cov (relPreimage s U) (relPreimage s V) :=
  fun a ⟨b, hbU, hsab⟩ ↦ hs.fm3 (hUV b hbU) a ⟨b, rfl, hsab⟩

theorem IsFormalMap.coverDown_preimage {𝒮 : PositiveTopology.{u}} {𝒯 : PositiveTopology.{v}}
    {s : 𝒮 → 𝒯 → Prop} (hs : IsFormalMap 𝒮 𝒯 s) (U V : Set 𝒯) :
    SubsetCovers 𝒮.cov (coverDown 𝒮.cov (relPreimage s U) (relPreimage s V))
      (relPreimage s (coverDown 𝒯.cov U V)) := by
  rintro a ⟨a₁, ⟨b, hbU, hsab₁⟩, a₂, ⟨c, hcV, hsab₂⟩, haa₁, haa₂⟩
  have hmem : a ∈ coverDown 𝒮.cov (relPreimage s {b}) (relPreimage s {c}) :=
    ⟨a₁, ⟨b, rfl, hsab₁⟩, a₂, ⟨c, rfl, hsab₂⟩, haa₁, haa₂⟩
  refine 𝒮.mono (relPreimage_mono s ?_) (hs.fm2 b c a hmem)
  exact coverDown_mono (Set.singleton_subset_iff.mpr hbU) (Set.singleton_subset_iff.mpr hcV)

/-- Cover-wise equivalence `a ◁_𝒮 s⁻ {b} ↔ a ◁_𝒮 s'⁻ {b}` of formal maps. -/
def FormalMapEquiv (𝒮 : PositiveTopology.{u}) (𝒯 : PositiveTopology.{v})
    (s s' : 𝒮 → 𝒯 → Prop) : Prop :=
  ∀ (a : 𝒮) (b : 𝒯), 𝒮.cov a (relPreimage s {b}) ↔ 𝒮.cov a (relPreimage s' {b})

theorem formalMapEquiv_def (𝒮 : PositiveTopology.{u}) (𝒯 : PositiveTopology.{v})
    (s s' : 𝒮 → 𝒯 → Prop) :
    FormalMapEquiv 𝒮 𝒯 s s' ↔
      ∀ (a : 𝒮) (b : 𝒯), 𝒮.cov a (relPreimage s {b}) ↔ 𝒮.cov a (relPreimage s' {b}) := by rfl

theorem formalMapEquiv_iff_coverRelEquiv {𝒮 𝒯 : PositiveTopology.{u}} {s s' : 𝒮 → 𝒯 → Prop} :
    FormalMapEquiv 𝒮 𝒯 s s' ↔ CoverRelEquiv 𝒮.toBasicCover 𝒯.toBasicCover s s' := by
  rw [formalMapEquiv_def, coverRelEquiv_iff_forall_singleton]
  exact ⟨fun h b ↦ ⟨fun a ha ↦ (h a b).mp (𝒮.mem ha), fun a ha ↦ (h a b).mpr (𝒮.mem ha)⟩,
    fun h a b ↦ ⟨fun ha ↦ 𝒮.trans ha (h b).1, fun ha ↦ 𝒮.trans ha (h b).2⟩⟩

theorem formalMapEquiv_subsetEquiv {𝒮 : PositiveTopology.{u}} {𝒯 : PositiveTopology.{v}}
    {s s' : 𝒮 → 𝒯 → Prop} (h : FormalMapEquiv 𝒮 𝒯 s s') (W : Set 𝒯) :
    SubsetEquiv 𝒮.cov (relPreimage s W) (relPreimage s' W) :=
  ⟨fun a ⟨b, hbW, hsab⟩ ↦ 𝒮.mono (relPreimage_mono s' (Set.singleton_subset_iff.mpr hbW))
      ((h a b).mp (𝒮.mem ⟨b, rfl, hsab⟩)),
   fun a ⟨b, hbW, hsab⟩ ↦ 𝒮.mono (relPreimage_mono s (Set.singleton_subset_iff.mpr hbW))
      ((h a b).mpr (𝒮.mem ⟨b, rfl, hsab⟩))⟩

theorem isFormalMap_relId (𝒮 : PositiveTopology.{u}) : IsFormalMap 𝒮 𝒮 (relId 𝒮) := by
  refine ⟨fun a _ ↦ ?_, fun b c a ha ↦ ?_, fun b V hbV a ha ↦ ?_, fun b V ⟨a, ha, hpos⟩ ↦ ?_⟩
  · rw [relPreimage_relId]; exact 𝒮.mem (Set.mem_univ a)
  · simpa only [relPreimage_relId] using 𝒮.mem ha
  · rw [relPreimage_relId] at ha ⊢
    have hab : a = b := Set.mem_singleton_iff.mp ha
    exact hab ▸ hbV
  · rw [relPreimage_relId, Set.mem_singleton_iff] at ha
    rw [relUniversalPreimage_relId] at hpos
    exact ha ▸ hpos

theorem isFormalMap_relComp {𝒮 : PositiveTopology.{u}} {𝒯 : PositiveTopology.{v}}
    {𝒰 : PositiveTopology.{u₂}} {s : 𝒮 → 𝒯 → Prop} {t : 𝒯 → 𝒰 → Prop}
    (hs : IsFormalMap 𝒮 𝒯 s) (ht : IsFormalMap 𝒯 𝒰 t) :
    IsFormalMap 𝒮 𝒰 (relComp t s) := by
  refine ⟨fun a ha ↦ ?_, fun b c a ha ↦ ?_, fun b V hbV ↦ ?_, fun b V ⟨a, ha, hpos⟩ ↦ ?_⟩
  · rw [relPreimage_relComp]
    exact 𝒮.trans (hs.fm1 a ha) (hs.subsetCovers_preimage ht.fm1)
  · simp only [relPreimage_relComp] at ha ⊢
    exact 𝒮.trans (hs.coverDown_preimage _ _ a ha) (hs.subsetCovers_preimage (ht.fm2 b c))
  · simp only [relPreimage_relComp]
    exact hs.subsetCovers_preimage (ht.fm3 hbV)
  · rw [relPreimage_relComp] at ha
    rw [relUniversalPreimage_relComp] at hpos
    obtain ⟨d, hd, hsad⟩ := ha
    exact ht.fm4 ⟨d, hd, hs.fm4 ⟨a, ⟨d, rfl, hsad⟩, hpos⟩⟩

theorem formalMapEquiv_comp_congr {𝒮 : PositiveTopology.{u}} {𝒯 : PositiveTopology.{v}}
    {𝒰 : PositiveTopology.{u₂}} {s s' : 𝒮 → 𝒯 → Prop} {t t' : 𝒯 → 𝒰 → Prop}
    (hs : IsFormalMap 𝒮 𝒯 s) (hss' : FormalMapEquiv 𝒮 𝒯 s s') (htt' : FormalMapEquiv 𝒯 𝒰 t t') :
    FormalMapEquiv 𝒮 𝒰 (relComp t s) (relComp t' s') := fun a c ↦ by
  have htEq := formalMapEquiv_subsetEquiv htt' {c}
  have hsEq := formalMapEquiv_subsetEquiv hss' (relPreimage t' {c})
  rw [relPreimage_relComp, relPreimage_relComp]
  exact ⟨fun ha ↦ 𝒮.trans (𝒮.trans ha (hs.subsetCovers_preimage htEq.1)) hsEq.1,
    fun ha ↦ 𝒮.trans (𝒮.trans ha hsEq.2) (hs.subsetCovers_preimage htEq.2)⟩

/-- Category-level alias `PTop` for `FormalTopology.PositiveTopology`. -/
abbrev PTop : Type (u + 1) := PositiveTopology.{u}

namespace PTop

/-- Setoid of formal maps from `𝒮` to `𝒯` modulo `FormalMapEquiv`. -/
@[expose] def homSetoid (𝒮 𝒯 : PTop.{u}) :
    Setoid {s : 𝒮 → 𝒯 → Prop // IsFormalMap 𝒮 𝒯 s} where
  r x y := FormalMapEquiv 𝒮 𝒯 x.1 y.1
  iseqv := ⟨fun x ↦ (formalMapEquiv_def 𝒮 𝒯 x.1 x.1).mpr fun _ _ ↦ Iff.rfl,
    fun {x y} h ↦ (formalMapEquiv_def 𝒮 𝒯 y.1 x.1).mpr
      fun a b ↦ (((formalMapEquiv_def 𝒮 𝒯 x.1 y.1).mp h) a b).symm,
    fun {x y z} h₁ h₂ ↦ (formalMapEquiv_def 𝒮 𝒯 x.1 z.1).mpr fun a b ↦
      (((formalMapEquiv_def 𝒮 𝒯 x.1 y.1).mp h₁) a b).trans
        (((formalMapEquiv_def 𝒮 𝒯 y.1 z.1).mp h₂) a b)⟩

/-- Morphisms in `PTop`: equivalence classes of formal maps modulo `FormalMapEquiv`. -/
@[expose] def Hom (𝒮 𝒯 : PTop.{u}) : Type u := Quotient (homSetoid 𝒮 𝒯)

/-- Composition of morphisms in `PTop`. -/
@[expose] def homComp {𝒮 𝒯 𝒰 : PTop.{u}} (f : Hom 𝒮 𝒯) (g : Hom 𝒯 𝒰) : Hom 𝒮 𝒰 :=
  Quotient.lift₂
    (fun (x : {s : 𝒮 → 𝒯 → Prop // IsFormalMap 𝒮 𝒯 s})
         (y : {t : 𝒯 → 𝒰 → Prop // IsFormalMap 𝒯 𝒰 t}) ↦
      (Quotient.mk (homSetoid 𝒮 𝒰) ⟨relComp y.1 x.1, isFormalMap_relComp x.2 y.2⟩ : Hom 𝒮 𝒰))
    (fun x₁ _ _ _ (hx : FormalMapEquiv 𝒮 𝒯 _ _) (hy : FormalMapEquiv 𝒯 𝒰 _ _) ↦
      Quotient.sound (s := homSetoid 𝒮 𝒰) (formalMapEquiv_comp_congr x₁.2 hx hy)) f g

theorem hom_id_comp {𝒮 𝒯 : PTop.{u}} (f : Hom 𝒮 𝒯) :
    homComp (Quotient.mk (homSetoid 𝒮 𝒮) ⟨relId 𝒮, isFormalMap_relId 𝒮⟩) f = f := by
  obtain ⟨⟨s, _⟩, rfl⟩ := Quotient.exists_rep f
  refine Quotient.sound (s := homSetoid 𝒮 𝒯) ((formalMapEquiv_def 𝒮 𝒯 _ _).mpr fun a b ↦ ?_)
  dsimp only; rw [relComp_id_right]

theorem hom_comp_id {𝒮 𝒯 : PTop.{u}} (f : Hom 𝒮 𝒯) :
    homComp f (Quotient.mk (homSetoid 𝒯 𝒯) ⟨relId 𝒯, isFormalMap_relId 𝒯⟩) = f := by
  obtain ⟨⟨s, _⟩, rfl⟩ := Quotient.exists_rep f
  refine Quotient.sound (s := homSetoid 𝒮 𝒯) ((formalMapEquiv_def 𝒮 𝒯 _ _).mpr fun a b ↦ ?_)
  dsimp only; rw [relComp_id_left]

theorem hom_assoc {𝒮 𝒯 𝒰 𝒱 : PTop.{u}} (f : Hom 𝒮 𝒯) (g : Hom 𝒯 𝒰) (h : Hom 𝒰 𝒱) :
    homComp (homComp f g) h = homComp f (homComp g h) := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep f
  obtain ⟨y, rfl⟩ := Quotient.exists_rep g
  obtain ⟨z, rfl⟩ := Quotient.exists_rep h
  refine Quotient.sound (s := homSetoid 𝒮 𝒱) ((formalMapEquiv_def 𝒮 𝒱 _ _).mpr fun a d ↦ ?_)
  dsimp only; rw [relComp_assoc]

/-- Category instance on `PTop`. -/
instance instCategory : Category.{u} PTop.{u} where
  Hom := Hom
  id 𝒮 := Quotient.mk (homSetoid 𝒮 𝒮) ⟨relId 𝒮, isFormalMap_relId 𝒮⟩
  comp := homComp
  id_comp := hom_id_comp
  comp_id := hom_comp_id
  assoc := hom_assoc

/-- Construct a morphism in `PTop` from a formal map `s`. -/
@[expose] def mkHom {𝒮 𝒯 : PTop.{u}} (s : 𝒮 → 𝒯 → Prop) (hs : IsFormalMap 𝒮 𝒯 s) : 𝒮 ⟶ 𝒯 :=
  Quotient.mk (homSetoid 𝒮 𝒯) ⟨s, hs⟩

/-- Quotient induction principle for morphisms in `PTop`. -/
theorem homInductionOn {𝒮 𝒯 : PTop.{u}} {motive : (𝒮 ⟶ 𝒯) → Prop} (f : 𝒮 ⟶ 𝒯)
    (h : ∀ s (hs : IsFormalMap 𝒮 𝒯 s), motive (mkHom s hs)) : motive f :=
  Quotient.inductionOn (s := homSetoid 𝒮 𝒯) f fun ⟨s, hs⟩ ↦ h s hs

theorem hom_eq_iff {𝒮 𝒯 : PTop.{u}} {s s' : 𝒮 → 𝒯 → Prop}
    (hs : IsFormalMap 𝒮 𝒯 s) (hs' : IsFormalMap 𝒮 𝒯 s') :
    mkHom s hs = mkHom s' hs' ↔ FormalMapEquiv 𝒮 𝒯 s s' := by
  change Quotient.mk (homSetoid 𝒮 𝒯) ⟨s, hs⟩ = Quotient.mk (homSetoid 𝒮 𝒯) ⟨s', hs'⟩ ↔ _
  rw [Quotient.eq]; rfl

end PTop

/-- A positive topology `𝒮` is representable if `𝒮 = 𝒳.toPositiveTopology` for some concrete space
`𝒳`. -/
def IsRepresentable (𝒮 : PositiveTopology.{u}) : Prop :=
  ∃ 𝒳 : ConcreteSpace.{u}, 𝒳.toPositiveTopology = 𝒮

theorem isRepresentable_def (𝒮 : PositiveTopology.{u}) :
    IsRepresentable 𝒮 ↔ ∃ 𝒳 : ConcreteSpace.{u}, 𝒳.toPositiveTopology = 𝒮 := by rfl

theorem isRepresentable_toPositiveTopology (𝒳 : ConcreteSpace.{u}) :
    IsRepresentable 𝒳.toPositiveTopology := ⟨𝒳, rfl⟩

/-- If `(r, s) : 𝒳 → 𝒴` is a convergent relation pair, then `s` is a formal map from
`𝒳.toPositiveTopology` to `𝒴.toPositiveTopology`. -/
theorem isFormalMap_of_isConvergentRelPair {𝒳 𝒴 : ConcreteSpace.{u}}
    {r : 𝒳.X → 𝒴.X → Prop} {s : 𝒳.S → 𝒴.S → Prop} (hrs : IsConvergentRelPair 𝒳 𝒴 r s) :
    IsFormalMap 𝒳.toPositiveTopology 𝒴.toPositiveTopology s := by
  refine ⟨fun (a : 𝒳.S) _ x hxa ↦ ?_, fun (b c : 𝒴.S) (a : 𝒳.S) ha x hxa ↦ ?_,
    fun (b : 𝒴.S) (V : Set 𝒴.S) hbV (a : 𝒳.S) ha x hxa ↦ ?_,
    fun (b : 𝒴.S) (V : Set 𝒴.S) ⟨a, hab, x, hxa, hxV⟩ ↦ ?_⟩
  · have hmem : x ∈ 𝒳.extSet Set.univ := ⟨a, Set.mem_univ a, hxa⟩
    exact hrs.univ_eq ▸ hmem
  · have ha' : a ∈ 𝒳.downSet (relPreimage s {b}) (relPreimage s {c}) := by
      rw [𝒳.downSet_eq_coverDown]; exact ha
    have hmem : x ∈ 𝒳.extSet (relPreimage s (𝒴.downElem b c)) :=
      hrs.down_eq b c ▸ ⟨a, ha', hxa⟩
    rwa [𝒴.downElem_eq_coverDown_singleton] at hmem
  · have hxpre : x ∈ 𝒳.extSet (relPreimage s {b}) := ⟨a, ha, hxa⟩
    obtain ⟨y, hrxy, hyb⟩ := (hrs.isRelationPair.mem_extSet_relPreimage {b} x).mp hxpre
    have hyb' : y ∈ 𝒴.ext b := by rw [← 𝒴.extSet_singleton]; exact hyb
    exact (hrs.isRelationPair.mem_extSet_relPreimage V x).mpr ⟨y, hrxy, hbV hyb'⟩
  · obtain ⟨b', hb', hsab⟩ := hab
    rw [Set.mem_singleton_iff.mp hb'] at hsab
    obtain ⟨y, hrxy, hyb⟩ :=
      (IsRelationPair.iff_forall.mp hrs.isRelationPair x b).mpr ⟨a, hxa, hsab⟩
    refine ⟨y, hyb, fun d hyd ↦ ?_⟩
    obtain ⟨c, hxc, hscd⟩ :=
      (IsRelationPair.iff_forall.mp hrs.isRelationPair x d).mp ⟨y, hrxy, hyd⟩
    exact hxV hxc d hscd

/-- Equivalence of convergent relation pairs matches formal-map equivalence of their right parts. -/
theorem relPairEquiv_iff_formalMapEquiv {𝒳 𝒴 : ConcreteSpace.{u}}
    {r r' : 𝒳.X → 𝒴.X → Prop} {s s' : 𝒳.S → 𝒴.S → Prop}
    (h : IsRelationPair 𝒳 𝒴 r s) (h' : IsRelationPair 𝒳 𝒴 r' s') :
    relComp 𝒴.rlz r = relComp 𝒴.rlz r' ↔
      FormalMapEquiv 𝒳.toPositiveTopology 𝒴.toPositiveTopology s s' := by
  rw [isRelationPair_def] at h h'
  rw [h, h']
  constructor
  · intro heq (a : 𝒳.S) (b : 𝒴.S)
    have hset : 𝒳.extSet (relPreimage s {b}) = 𝒳.extSet (relPreimage s' {b}) := by
      ext x; constructor
      · rintro ⟨c, ⟨b', hb', hscb⟩, hxc⟩
        rw [Set.mem_singleton_iff.mp hb'] at hscb
        have hx : relComp s' 𝒳.rlz x b :=
          (propext_iff.mp (congr_fun (congr_fun heq x) b)).mp ⟨c, hxc, hscb⟩
        obtain ⟨c', hxc', hsc'⟩ := hx
        exact ⟨c', ⟨b, rfl, hsc'⟩, hxc'⟩
      · rintro ⟨c, ⟨b', hb', hscb⟩, hxc⟩
        rw [Set.mem_singleton_iff.mp hb'] at hscb
        have hx : relComp s 𝒳.rlz x b :=
          (propext_iff.mp (congr_fun (congr_fun heq x) b)).mpr ⟨c, hxc, hscb⟩
        obtain ⟨c', hxc', hsc'⟩ := hx
        exact ⟨c', ⟨b, rfl, hsc'⟩, hxc'⟩
    change (𝒳.ext a ⊆ 𝒳.extSet (relPreimage s {b})) ↔ 𝒳.ext a ⊆ 𝒳.extSet (relPreimage s' {b})
    rw [hset]
  · intro heq; funext x b; refine propext ⟨fun ⟨a, hxa, hsab⟩ ↦ ?_, fun ⟨a, hxa, hsab⟩ ↦ ?_⟩
    · obtain ⟨c, ⟨b', hb', hscb⟩, hxc⟩ :=
        (heq a b).mp (fun y hya ↦ ⟨a, ⟨b, rfl, hsab⟩, hya⟩) hxa
      exact ⟨c, hxc, Set.mem_singleton_iff.mp hb' ▸ hscb⟩
    · obtain ⟨c, ⟨b', hb', hscb⟩, hxc⟩ :=
        (heq a b).mpr (fun y hya ↦ ⟨a, ⟨b, rfl, hsab⟩, hya⟩) hxa
      exact ⟨c, hxc, Set.mem_singleton_iff.mp hb' ▸ hscb⟩

/-- Pointwise relation `r_s` reconstructed from a formal map `s : 𝒮_𝒳 → 𝒮_𝒴` via
`x r_s y ↔ ♢_𝒴 y ⊆ s_*(♢_𝒳 x)`. -/
def pointRelOfFormalMap (𝒳 𝒴 : ConcreteSpace.{u}) (s : 𝒳.S → 𝒴.S → Prop) : 𝒳.X → 𝒴.X → Prop :=
  fun x y ↦ 𝒴.diamond y ⊆ relImage s (𝒳.diamond x)

@[simp, grind =] theorem pointRelOfFormalMap_apply (𝒳 𝒴 : ConcreteSpace.{u})
    (s : 𝒳.S → 𝒴.S → Prop) (x : 𝒳.X) (y : 𝒴.X) :
    pointRelOfFormalMap 𝒳 𝒴 s x y ↔ 𝒴.diamond y ⊆ relImage s (𝒳.diamond x) := by rfl

/-- Every formal map `s : 𝒳.toPositiveTopology → 𝒴.toPositiveTopology` lifts via
`pointRelOfFormalMap` to a convergent relation pair `(r_s, s) : 𝒳 → 𝒴`. -/
theorem isConvergentRelPair_pointRelOfFormalMap {𝒳 𝒴 : ConcreteSpace.{u}}
    {s : 𝒳.S → 𝒴.S → Prop} (hs : IsFormalMap 𝒳.toPositiveTopology 𝒴.toPositiveTopology s) :
    IsConvergentRelPair 𝒳 𝒴 (pointRelOfFormalMap 𝒳 𝒴 s) s := by
  have hrp : IsRelationPair 𝒳 𝒴 (pointRelOfFormalMap 𝒳 𝒴 s) s := by
    rw [IsRelationPair.iff_forall]; intro x b; constructor
    · rintro ⟨y, hry, hyb⟩
      obtain ⟨a, hxa, hsab⟩ := hry hyb; exact ⟨a, hxa, hsab⟩
    · rintro ⟨a, hxa, hsab⟩
      have hpos : SubsetPos 𝒳.toPositiveTopology.pos (relPreimage s {b})
          (relUniversalPreimage s (relImage s (𝒳.diamond x))) :=
        ⟨a, ⟨b, rfl, hsab⟩, x, hxa, fun c hxc d hscd ↦ ⟨c, hxc, hscd⟩⟩
      obtain ⟨y, hyb, hyd⟩ := hs.fm4 hpos
      exact ⟨y, hyd, hyb⟩
  rw [isConvergentRelPair_def]
  refine ⟨hrp, fun b c ↦ Set.Subset.antisymm ?_ ?_, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    rw [𝒳.downSet_eq_coverDown] at hx
    obtain ⟨a, ha, hxa⟩ := hx
    rw [𝒴.downElem_eq_coverDown_singleton]
    exact hs.fm2 b c a ha hxa
  · intro x ⟨a, ⟨d, hd, hsad⟩, hxa⟩
    rw [← 𝒳.extSet_inter_eq_downSet]
    have hdb : 𝒴.toPositiveTopology.cov d {b} := fun y hyd' ↦ ⟨b, rfl, hd.1 hyd'⟩
    have hdc : 𝒴.toPositiveTopology.cov d {c} := fun y hyd' ↦ ⟨c, rfl, hd.2 hyd'⟩
    exact ⟨hs.fm3 hdb a ⟨d, rfl, hsad⟩ hxa, hs.fm3 hdc a ⟨d, rfl, hsad⟩ hxa⟩
  · intro x ⟨a, ha, hxa⟩; exact hs.fm1 a ha hxa
  · exact 𝒳.extSet_mono (Set.subset_univ _)

theorem fsFunctor_lift_proof {𝒳 𝒴 : CSpa.{u}}
    (p q : {p : (𝒳.X → 𝒴.X → Prop) × (𝒳.S → 𝒴.S → Prop) // IsConvergentRelPair 𝒳 𝒴 p.1 p.2})
    (h : RelPairEquiv 𝒳 𝒴 p.1 q.1) :
    PTop.mkHom p.1.2 (isFormalMap_of_isConvergentRelPair p.2) =
      PTop.mkHom q.1.2 (isFormalMap_of_isConvergentRelPair q.2) :=
  (PTop.hom_eq_iff _ _).mpr
    ((relPairEquiv_iff_formalMapEquiv p.2.isRelationPair q.2.isRelationPair).mp
      ((relPairEquiv_def 𝒳 𝒴 p.1 q.1).mp h))

/-- Action of `Fs` on morphisms `[r, s] ↦ [s]`. -/
@[expose] def fsMapHom {𝒳 𝒴 : CSpa.{u}} (f : 𝒳 ⟶ 𝒴) :
    𝒳.toPositiveTopology ⟶ 𝒴.toPositiveTopology :=
  Quotient.lift
    (fun (p : {p : (𝒳.X → 𝒴.X → Prop) × (𝒳.S → 𝒴.S → Prop) // IsConvergentRelPair 𝒳 𝒴 p.1 p.2}) ↦
      PTop.mkHom (𝒮 := 𝒳.toPositiveTopology) (𝒯 := 𝒴.toPositiveTopology) p.1.2
        (isFormalMap_of_isConvergentRelPair p.2))
    (fun p q (h : RelPairEquiv 𝒳 𝒴 p.1 q.1) ↦ fsFunctor_lift_proof p q h) f

theorem fsFunctor_map_comp {𝒳 𝒴 𝒵 : CSpa.{u}} (f : 𝒳 ⟶ 𝒴) (g : 𝒴 ⟶ 𝒵) :
    fsMapHom (f ≫ g) = fsMapHom f ≫ fsMapHom g := by
  obtain ⟨⟨⟨r₁, s₁⟩, h₁⟩, rfl⟩ := Quotient.exists_rep f
  obtain ⟨⟨⟨r₂, s₂⟩, h₂⟩, rfl⟩ := Quotient.exists_rep g
  rfl

/-- The functor `Fs : CSpa ⥤ PTop` sending `𝒳 ↦ 𝒮_𝒳` and `[r, s] ↦ [s]`. -/
@[expose] def fsFunctor : CSpa.{u} ⥤ PTop.{u} where
  obj 𝒳 := 𝒳.toPositiveTopology
  map := fsMapHom
  map_id _ := rfl
  map_comp f g := fsFunctor_map_comp f g

@[simp] theorem fsFunctor_obj (𝒳 : CSpa.{u}) : fsFunctor.obj 𝒳 = 𝒳.toPositiveTopology := rfl

@[simp] theorem fsFunctor_map_mkHom {𝒳 𝒴 : CSpa.{u}} (r : 𝒳.X → 𝒴.X → Prop)
    (s : 𝒳.S → 𝒴.S → Prop) (h : IsConvergentRelPair 𝒳 𝒴 r s) :
    fsFunctor.map (CSpa.mkHom r s h) = PTop.mkHom s (isFormalMap_of_isConvergentRelPair h) := rfl

/-- Bundled full and faithful structure on `Fs : CSpa ⥤ PTop`. -/
def fsFullyFaithful : fsFunctor.{u}.FullyFaithful where
  preimage {𝒳 𝒴} := Quotient.lift
    (fun (q : {s : 𝒳.S → 𝒴.S → Prop //
        IsFormalMap 𝒳.toPositiveTopology 𝒴.toPositiveTopology s}) ↦
      CSpa.mkHom (pointRelOfFormalMap 𝒳 𝒴 q.1) q.1
        (isConvergentRelPair_pointRelOfFormalMap q.2))
    (fun q₁ q₂ (h : FormalMapEquiv 𝒳.toPositiveTopology 𝒴.toPositiveTopology q₁.1 q₂.1) ↦
      (CSpa.hom_eq_iff _ _).mpr <|
        (relPairEquiv_iff_formalMapEquiv
          (isConvergentRelPair_pointRelOfFormalMap q₁.2).isRelationPair
          (isConvergentRelPair_pointRelOfFormalMap q₂.2).isRelationPair).mpr h)
  map_preimage {𝒳 𝒴} f := by
    obtain ⟨⟨s, hs⟩, rfl⟩ := Quotient.exists_rep f
    rfl
  preimage_map {𝒳 𝒴} f := by
    obtain ⟨⟨⟨r, s⟩, hrs⟩, rfl⟩ := Quotient.exists_rep f
    have hfm := isFormalMap_of_isConvergentRelPair hrs
    have hl := (isConvergentRelPair_pointRelOfFormalMap hfm).isRelationPair
    exact (CSpa.hom_eq_iff _ _).mpr
      ((relPairEquiv_iff_formalMapEquiv hl hrs.isRelationPair).mpr
        ((formalMapEquiv_def _ _ _ _).mpr fun _ _ ↦ Iff.rfl))

/-- `Fs : CSpa ⥤ PTop` is full. -/
instance instFullFsFunctor : fsFunctor.{u}.Full := fsFullyFaithful.full

/-- `Fs : CSpa ⥤ PTop` is faithful. -/
instance instFaithfulFsFunctor : fsFunctor.{u}.Faithful := fsFullyFaithful.faithful

end PositiveTopologiesAndPTop

end Papers.arxiv_1802_04512
