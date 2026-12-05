module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur J. Parzygnat, "Stinespring's
   construction as an adjunction", arXiv:1807.02533v2, https://arxiv.org/abs/1807.02533, DOI:
   https://doi.org/10.32408/compositionality-1-2. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Oplax

/-!
# 2-Categorical Preliminaries: Oplax-Natural Transformations, Modifications, and Adjunctions

Formalizes Appendix B of Arthur J. Parzygnat, *"Stinespring's construction as an adjunction"*
(`arXiv:1807.02533v2`, *Compositionality* 1, Issue 2 (2019)), expressing oplax-natural
transformations, modifications, vertical composition, the functor 2-category
$\mathbf{Fun}(\mathcal{C},\mathcal{D})$, universal properties of adjunctions in $\mathbf{Cat}$,
and the pointwise construction of adjunctions in functor 2-categories on Mathlib's canonical
`CategoryTheory.Bicategory`, `CategoryTheory.Oplax.OplaxTrans`, `CategoryTheory.Oplax.StrongTrans`,
`CategoryTheory.Oplax.OplaxTrans.Modification`, and `CategoryTheory.Bicategory.Adjunction`.

## Main declarations

- `universalPropertyAdjunction_left`, `universalPropertyAdjunction_right`,
  `adjunctionOfUniversalLeft`, `adjunction_iff_universalPropertyLeft`,
  `adjunctionOfUniversalRight`, `adjunction_iff_universalPropertyRight`: universal properties
  characterizing ordinary adjunctions in `Cat`.
- `strongTransInvLax`: vertical inverse of a pseudo-natural (`StrongTrans`) transformation is a
  lax-natural transformation (`LaxTrans`).
- `adjunctionPointwise`: forward direction of Proposition B.31 —
  an adjunction `σ ⊣ ρ` in `B ⥤ᵒᵖᴸ C` evaluates to `σ.app x ⊣ ρ.app x` at every object `x : B`.
- `pointwiseOplaxNaturality`, `oplaxTransOfPointwiseAdjunction`,
  `unitModificationOfPointwiseAdjunction`, `counitModificationOfPointwiseAdjunction`,
  `adjunctionOfPointwise`, `leftAdjointIsoOfAdjunction`: backward direction — given a strong
  transformation `ρ : G ⟶ F` and pointwise adjunctions `σ₀ x ⊣ ρ.app x`, `σ₀` extends to an
  oplax-natural transformation `σ : F ⟶ G` left adjoint to `ρ.toOplax`, uniquely up to canonical
  modification isomorphism.
- `adjunctionFunctorCatOfPointwise`: specialization to strict functors `F G : I ⥤ C` on a
  1-category `I` into a strict bicategory `C` (`Functor.toOplaxFunctor'`).

## Source correspondence

- *Compositionality* 1, Issue 2 (2019) (`arXiv:1807.02533v2`), Appendix B:
  - Definitions B.1, B.9, B.14, B.18, Notation B.21, Definition B.22: mapped onto Mathlib
    `CategoryTheory.Oplax.OplaxTrans`, `CategoryTheory.Oplax.StrongTrans`,
    `Oplax.OplaxTrans.Modification`, `Oplax.OplaxTrans.OplaxFunctor.bicategory`, and
    `Bicategory.Adjunction` (`strongTransInvLax` witnesses Remark B.8 on vertical inverses of
    pseudo-natural transformations).
  - Lemma B.28: `universalPropertyAdjunction_left`,
    `universalPropertyAdjunction_right`, `adjunctionOfUniversalLeft`,
    `adjunction_iff_universalPropertyLeft`, `adjunctionOfUniversalRight`,
    `adjunction_iff_universalPropertyRight`.
  - Proposition B.31: `adjunctionPointwise`,
    `oplaxTransOfPointwiseAdjunction`, `adjunctionOfPointwise`, `leftAdjointIsoOfAdjunction`,
    `adjunctionFunctorCatOfPointwise`.
-/

@[expose] public section

namespace Papers.arxiv_1807_02533

open CategoryTheory

section UniversalPropertyAdjunctions

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {F : C ⥤ D} {G : D ⥤ C}

/-- Part (i) of Lemma B.28: for an adjunction `adj : F ⊣ G`, every
morphism `g : c ⟶ G.obj d` factors uniquely as `adj.unit.app c ≫ G.map f = g`. -/
theorem universalPropertyAdjunction_left (adj : F ⊣ G) (c : C) (d : D) (g : c ⟶ G.obj d) :
    ∃! f : F.obj c ⟶ d, adj.unit.app c ≫ G.map f = g := by
  refine ⟨F.map g ≫ adj.counit.app d, ?_, fun f hf ↦ ?_⟩
  · dsimp only
    have hnat := adj.unit.naturality g
    dsimp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map] at hnat
    rw [Functor.map_comp, ← Category.assoc, ← hnat, Category.assoc,
      adj.right_triangle_components, Category.comp_id]
  · dsimp only at hf ⊢
    rw [← hf, Functor.map_comp, Category.assoc]
    have hnat := adj.counit.naturality f
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hnat
    rw [hnat, adj.left_triangle_components_assoc]

/-- Part (ii) of Lemma B.28: for an adjunction `adj : F ⊣ G`, every
morphism `f : F.obj c ⟶ d` factors uniquely as `F.map g ≫ adj.counit.app d = f`. -/
theorem universalPropertyAdjunction_right (adj : F ⊣ G) (c : C) (d : D) (f : F.obj c ⟶ d) :
    ∃! g : c ⟶ G.obj d, F.map g ≫ adj.counit.app d = f := by
  refine ⟨adj.unit.app c ≫ G.map f, ?_, fun g hg ↦ ?_⟩
  · dsimp only
    have hnat := adj.counit.naturality f
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hnat
    rw [Functor.map_comp, Category.assoc, hnat, ← Category.assoc,
      adj.left_triangle_components, Category.id_comp]
  · dsimp only at hg ⊢
    rw [← hg, Functor.map_comp]
    have hnat := adj.unit.naturality g
    dsimp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map] at hnat
    rw [← Category.assoc, ← hnat, Category.assoc, adj.right_triangle_components, Category.comp_id]

/-- Construct an adjunction `F ⊣ G` from a natural transformation `η : 𝟭 C ⟶ F ⋙ G` satisfying
universal property (i) of Lemma B.28. -/
noncomputable def adjunctionOfUniversalLeft (η : 𝟭 C ⟶ F ⋙ G)
    (hleft : ∀ c d (g : c ⟶ G.obj d), ∃! f : F.obj c ⟶ d, η.app c ≫ G.map f = g) :
    F ⊣ G := by
  classical
  let εApp (d : D) : F.obj (G.obj d) ⟶ d := (hleft (G.obj d) d (𝟙 (G.obj d))).choose
  have hεSpec (d : D) : η.app (G.obj d) ≫ G.map (εApp d) = 𝟙 (G.obj d) :=
    (hleft (G.obj d) d (𝟙 (G.obj d))).choose_spec.1
  let ε : G ⋙ F ⟶ 𝟭 D :=
    { app := εApp
      naturality := fun {d d'} k ↦ by
        have huniq := (hleft (G.obj d) d' (G.map k)).choose_spec.2
        have h₁ : η.app (G.obj d) ≫ G.map (F.map (G.map k) ≫ εApp d') = G.map k := by
          have hnat := η.naturality (G.map k)
          dsimp at hnat ⊢
          rw [Functor.map_comp, ← Category.assoc, ← hnat, Category.assoc, hεSpec d',
            Category.comp_id]
        have h₂ : η.app (G.obj d) ≫ G.map (εApp d ≫ k) = G.map k := by
          rw [Functor.map_comp, ← Category.assoc, hεSpec d]
          simp
        exact (huniq _ h₁).trans (huniq _ h₂).symm }
  refine {
    unit := η
    counit := ε
    left_triangle_components c := ?_
    right_triangle_components d := hεSpec d }
  have huniq := (hleft c (F.obj c) (η.app c)).choose_spec.2
  have h₁ : η.app c ≫ G.map (F.map (η.app c) ≫ εApp (F.obj c)) = η.app c := by
    have hnat := η.naturality (η.app c)
    dsimp at hnat ⊢
    rw [Functor.map_comp, ← Category.assoc, ← hnat, Category.assoc, hεSpec (F.obj c),
      Category.comp_id]
  have h₂ : η.app c ≫ G.map (𝟙 (F.obj c)) = η.app c := by simp
  exact (huniq _ h₁).trans (huniq _ h₂).symm

/-- Equivalent characterization of `Nonempty (F ⊣ G)` via universal property (i) of Lemma
B.28. -/
theorem adjunction_iff_universalPropertyLeft (F : C ⥤ D) (G : D ⥤ C) :
    Nonempty (F ⊣ G) ↔
      ∃ η : 𝟭 C ⟶ F ⋙ G,
        ∀ c d (g : c ⟶ G.obj d), ∃! f : F.obj c ⟶ d, η.app c ≫ G.map f = g :=
  ⟨fun ⟨adj⟩ ↦ ⟨adj.unit, universalPropertyAdjunction_left adj⟩,
    fun ⟨η, hleft⟩ ↦ ⟨adjunctionOfUniversalLeft η hleft⟩⟩

/-- Construct an adjunction `F ⊣ G` from a natural transformation `ε : G ⋙ F ⟶ 𝟭 D` satisfying
universal property (ii) of Lemma B.28. -/
noncomputable def adjunctionOfUniversalRight (ε : G ⋙ F ⟶ 𝟭 D)
    (hright : ∀ c d (f : F.obj c ⟶ d), ∃! g : c ⟶ G.obj d, F.map g ≫ ε.app d = f) :
    F ⊣ G := by
  classical
  let ηApp (c : C) : c ⟶ G.obj (F.obj c) := (hright c (F.obj c) (𝟙 (F.obj c))).choose
  have hηSpec (c : C) : F.map (ηApp c) ≫ ε.app (F.obj c) = 𝟙 (F.obj c) :=
    (hright c (F.obj c) (𝟙 (F.obj c))).choose_spec.1
  let η : 𝟭 C ⟶ F ⋙ G :=
    { app := ηApp
      naturality := fun {c c'} k ↦ by
        have huniq := (hright c (F.obj c') (F.map k)).choose_spec.2
        have h₁ : F.map (k ≫ ηApp c') ≫ ε.app (F.obj c') = F.map k := by
          rw [Functor.map_comp, Category.assoc, hηSpec c', Category.comp_id]
        have h₂ : F.map (ηApp c ≫ G.map (F.map k)) ≫ ε.app (F.obj c') = F.map k := by
          have hnat := ε.naturality (F.map k)
          dsimp at hnat ⊢
          rw [Functor.map_comp, Category.assoc, hnat, reassoc_of% (hηSpec c)]
        exact (huniq _ h₁).trans (huniq _ h₂).symm }
  refine {
    unit := η
    counit := ε
    left_triangle_components c := hηSpec c
    right_triangle_components d := ?_ }
  have huniq := (hright (G.obj d) d (ε.app d)).choose_spec.2
  have h₁ : F.map (ηApp (G.obj d) ≫ G.map (ε.app d)) ≫ ε.app d = ε.app d := by
    have hnat := ε.naturality (ε.app d)
    dsimp at hnat ⊢
    rw [Functor.map_comp, Category.assoc, hnat, reassoc_of% (hηSpec (G.obj d))]
  have h₂ : F.map (𝟙 (G.obj d)) ≫ ε.app d = ε.app d := by simp
  exact (huniq _ h₁).trans (huniq _ h₂).symm

/-- Equivalent characterization of `Nonempty (F ⊣ G)` via universal property (ii) of Lemma
B.28. -/
theorem adjunction_iff_universalPropertyRight (F : C ⥤ D) (G : D ⥤ C) :
    Nonempty (F ⊣ G) ↔
      ∃ ε : G ⋙ F ⟶ 𝟭 D,
        ∀ c d (f : F.obj c ⟶ d), ∃! g : c ⟶ G.obj d, F.map g ≫ ε.app d = f :=
  ⟨fun ⟨adj⟩ ↦ ⟨adj.counit, universalPropertyAdjunction_right adj⟩,
    fun ⟨ε, hright⟩ ↦ ⟨adjunctionOfUniversalRight ε hright⟩⟩

end UniversalPropertyAdjunctions

section StrictAndFunctorBicategory

open Bicategory CategoryTheory.Oplax
open scoped CategoryTheory.Bicategory CategoryTheory.Oplax.OplaxTrans
  CategoryTheory.Oplax.OplaxTrans.OplaxFunctor

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- The vertical inverse of a pseudo-natural (`Oplax.StrongTrans`) transformation is a
lax-natural transformation (`Oplax.LaxTrans`), witnessing the remark following
Definition B.1. -/
noncomputable def strongTransInvLax {F G : B ⥤ᵒᵖᴸ C} (ρ : Oplax.StrongTrans F G) :
    Oplax.LaxTrans F G where
  app := ρ.app
  naturality f := (ρ.naturality f).inv
  naturality_naturality {a b} {f g} θ := by
    rw [← cancel_epi (ρ.naturality f).hom, Iso.hom_inv_id_assoc,
      ← cancel_mono (ρ.naturality g).hom, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    exact ρ.naturality_naturality θ
  naturality_id a := by
    rw [← cancel_epi (ρ.naturality (𝟙 a)).hom, Iso.hom_inv_id_assoc]
    have hid := ρ.naturality_id a
    calc
      F.mapId a ▷ ρ.app a
        = (F.mapId a ▷ ρ.app a ≫ (λ_ (ρ.app a)).hom ≫ (ρ_ (ρ.app a)).inv) ≫
            (ρ_ (ρ.app a)).hom ≫ (λ_ (ρ.app a)).inv := by bicategory
      _ = ((ρ.naturality (𝟙 a)).hom ≫ ρ.app a ◁ G.mapId a) ≫
            (ρ_ (ρ.app a)).hom ≫ (λ_ (ρ.app a)).inv := by
          rw [← hid]
      _ = (ρ.naturality (𝟙 a)).hom ≫ ρ.app a ◁ G.mapId a ≫
            (ρ_ (ρ.app a)).hom ≫ (λ_ (ρ.app a)).inv := by
          simp only [Category.assoc]
  naturality_comp {a b c} f g := by
    rw [← cancel_epi (ρ.naturality (f ≫ g)).hom, Iso.hom_inv_id_assoc]
    have hcomp := ρ.naturality_comp f g
    calc
      F.mapComp f g ▷ ρ.app c
        = (F.mapComp f g ▷ ρ.app c ≫ (α_ _ _ _).hom ≫ F.map f ◁ (ρ.naturality g).hom ≫
            (α_ _ _ _).inv ≫ (ρ.naturality f).hom ▷ G.map g ≫ (α_ _ _ _).hom) ≫
            (α_ _ _ _).inv ≫ (ρ.naturality f).inv ▷ G.map g ≫ (α_ _ _ _).hom ≫
            F.map f ◁ (ρ.naturality g).inv ≫ (α_ _ _ _).inv := by
          simp [Category.assoc]
      _ = ((ρ.naturality (f ≫ g)).hom ≫ ρ.app a ◁ G.mapComp f g) ≫
            (α_ _ _ _).inv ≫ (ρ.naturality f).inv ▷ G.map g ≫ (α_ _ _ _).hom ≫
            F.map f ◁ (ρ.naturality g).inv ≫ (α_ _ _ _).inv := by
          rw [← hcomp]
      _ = _ := by simp only [Category.assoc]

/-- Forward direction of Proposition B.31: an adjunction
`adj : σ ⊣ ρ` in `B ⥤ᵒᵖᴸ C` evaluates at every object `x : B` to an adjunction
`σ.app x ⊣ ρ.app x` in `C`. -/
def adjunctionPointwise {F G : B ⥤ᵒᵖᴸ C} {σ : F ⟶ G} {ρ : G ⟶ F}
    (adj : Bicategory.Adjunction (B := B ⥤ᵒᵖᴸ C) σ ρ) (x : B) :
    σ.app x ⊣ ρ.app x where
  unit := adj.unit.as.app x
  counit := adj.counit.as.app x
  left_triangle := by
    have h := congrArg (fun m : (𝟙 F ≫ σ ⟶ σ ≫ 𝟙 G) ↦ m.as.app x) adj.left_triangle
    simp only [Bicategory.leftZigzag, bicategoricalComp] at h
    exact h
  right_triangle := by
    have h := congrArg (fun m : (ρ ≫ 𝟙 F ⟶ 𝟙 G ≫ ρ) ↦ m.as.app x) adj.right_triangle
    simp only [Bicategory.rightZigzag, bicategoricalComp] at h
    exact h

section BackwardPointwiseAdjunction

variable {F G : B ⥤ᵒᵖᴸ C}
variable (ρ : Oplax.StrongTrans G F)
variable (σ₀ : ∀ x : B, F.obj x ⟶ G.obj x)
variable (adj₀ : ∀ x : B, σ₀ x ⊣ ρ.app x)

/-- The oplax-naturality 2-morphism `σ_γ : F.map γ ≫ σ₀ b ⟶ σ₀ a ≫ G.map γ` constructed in
Proposition B.31 as the mate of `(ρ.naturality γ).inv`. -/
noncomputable def pointwiseOplaxNaturality {a b : B} (γ : a ⟶ b) :
    F.map γ ≫ σ₀ b ⟶ σ₀ a ≫ G.map γ :=
  (Bicategory.mateEquiv (adj₀ a) (adj₀ b)).symm (ρ.naturality γ).inv

theorem pointwiseOplaxNaturality_eq {a b : B} (γ : a ⟶ b) :
    pointwiseOplaxNaturality ρ σ₀ adj₀ γ =
      𝟙 _ ⊗≫ (adj₀ a).unit ▷ F.map γ ▷ σ₀ b ⊗≫
        σ₀ a ◁ (ρ.naturality γ).inv ▷ σ₀ b ⊗≫
        σ₀ a ◁ G.map γ ◁ (adj₀ b).counit ⊗≫ 𝟙 _ :=
  Bicategory.mateEquiv_symm_apply' (adj₀ a) (adj₀ b) (ρ.naturality γ).inv

private lemma strongTrans_inv_naturality {a b : B} {γ δ : a ⟶ b} (θ : γ ⟶ δ) :
    (ρ.naturality γ).inv ≫ G.map₂ θ ▷ ρ.app b =
      ρ.app a ◁ F.map₂ θ ≫ (ρ.naturality δ).inv := by
  have h := (strongTransInvLax ρ).naturality_naturality θ
  dsimp [strongTransInvLax] at h
  exact h

private lemma strongTrans_inv_id (a : B) :
    (ρ.naturality (𝟙 a)).inv ≫ G.mapId a ▷ ρ.app a =
      ρ.app a ◁ F.mapId a ≫ (ρ_ (ρ.app a)).hom ≫ (λ_ (ρ.app a)).inv :=
  (strongTransInvLax ρ).naturality_id a

private lemma strongTrans_inv_comp {a b c : B} (γ : a ⟶ b) (δ : b ⟶ c) :
    (ρ.naturality (γ ≫ δ)).inv ≫ G.mapComp γ δ ▷ ρ.app c =
      ρ.app a ◁ F.mapComp γ δ ≫
        Bicategory.rightAdjointSquare.vcomp (ρ.naturality γ).inv (ρ.naturality δ).inv := by
  have h := (strongTransInvLax ρ).naturality_comp γ δ
  dsimp only [strongTransInvLax] at h
  exact h

/-- Construction of the oplax-natural transformation `σ : F ⟶ G` in Proposition
B.31. -/
noncomputable def oplaxTransOfPointwiseAdjunction : F ⟶ G where
  app := σ₀
  naturality γ := pointwiseOplaxNaturality ρ σ₀ adj₀ γ
  naturality_naturality {a b} {γ δ} θ := by
    have hnat := strongTrans_inv_naturality ρ θ
    simp only [pointwiseOplaxNaturality_eq]
    calc
      F.map₂ θ ▷ σ₀ b ≫ (𝟙 _ ⊗≫ (adj₀ a).unit ▷ F.map δ ▷ σ₀ b ⊗≫
          σ₀ a ◁ (ρ.naturality δ).inv ▷ σ₀ b ⊗≫ σ₀ a ◁ G.map δ ◁ (adj₀ b).counit ⊗≫ 𝟙 _)
        = 𝟙 _ ⊗≫ (𝟙 (F.obj a) ◁ F.map₂ θ ≫ (adj₀ a).unit ▷ F.map δ) ▷ σ₀ b ⊗≫
            σ₀ a ◁ (ρ.naturality δ).inv ▷ σ₀ b ⊗≫ σ₀ a ◁ G.map δ ◁ (adj₀ b).counit ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ (adj₀ a).unit ▷ F.map γ ▷ σ₀ b ⊗≫
            σ₀ a ◁ (ρ.app a ◁ F.map₂ θ ≫ (ρ.naturality δ).inv) ▷ σ₀ b ⊗≫
            σ₀ a ◁ G.map δ ◁ (adj₀ b).counit ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
          bicategory
      _ = 𝟙 _ ⊗≫ (adj₀ a).unit ▷ F.map γ ▷ σ₀ b ⊗≫
            σ₀ a ◁ ((ρ.naturality γ).inv ≫ G.map₂ θ ▷ ρ.app b) ▷ σ₀ b ⊗≫
            σ₀ a ◁ G.map δ ◁ (adj₀ b).counit ⊗≫ 𝟙 _ := by
          rw [hnat]
      _ = 𝟙 _ ⊗≫ (adj₀ a).unit ▷ F.map γ ▷ σ₀ b ⊗≫
            σ₀ a ◁ (ρ.naturality γ).inv ▷ σ₀ b ⊗≫
            σ₀ a ◁ (G.map₂ θ ▷ (ρ.app b ≫ σ₀ b) ≫ G.map δ ◁ (adj₀ b).counit) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ (adj₀ a).unit ▷ F.map γ ▷ σ₀ b ⊗≫
            σ₀ a ◁ (ρ.naturality γ).inv ▷ σ₀ b ⊗≫
            σ₀ a ◁ (G.map γ ◁ (adj₀ b).counit ≫ G.map₂ θ ▷ 𝟙 (G.obj b)) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = _ := by
          bicategory
  naturality_id a := by
    have hid := strongTrans_inv_id ρ a
    simp only [pointwiseOplaxNaturality_eq]
    calc
      (𝟙 _ ⊗≫ (adj₀ a).unit ▷ F.map (𝟙 a) ▷ σ₀ a ⊗≫
          σ₀ a ◁ (ρ.naturality (𝟙 a)).inv ▷ σ₀ a ⊗≫
          σ₀ a ◁ G.map (𝟙 a) ◁ (adj₀ a).counit ⊗≫ 𝟙 _) ≫ σ₀ a ◁ G.mapId a
        = 𝟙 _ ⊗≫ (adj₀ a).unit ▷ F.map (𝟙 a) ▷ σ₀ a ⊗≫
            σ₀ a ◁ (ρ.naturality (𝟙 a)).inv ▷ σ₀ a ⊗≫
            σ₀ a ◁ ((G.map (𝟙 a) ◁ (adj₀ a).counit) ≫ G.mapId a ▷ 𝟙 (G.obj a)) ⊗≫ 𝟙 _ := by
          bicategory
      _ = 𝟙 _ ⊗≫ (adj₀ a).unit ▷ F.map (𝟙 a) ▷ σ₀ a ⊗≫
            σ₀ a ◁ ((ρ.naturality (𝟙 a)).inv ≫ G.mapId a ▷ ρ.app a) ▷ σ₀ a ⊗≫
            σ₀ a ◁ (adj₀ a).counit ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
          bicategory
      _ = 𝟙 _ ⊗≫ (adj₀ a).unit ▷ F.map (𝟙 a) ▷ σ₀ a ⊗≫
            σ₀ a ◁ (ρ.app a ◁ F.mapId a) ▷ σ₀ a ⊗≫
            σ₀ a ◁ (adj₀ a).counit ⊗≫ 𝟙 _ := by
          rw [hid]
          bicategory
      _ = 𝟙 _ ⊗≫ ((adj₀ a).unit ▷ F.map (𝟙 a) ≫ (σ₀ a ≫ ρ.app a) ◁ F.mapId a) ▷ σ₀ a ⊗≫
            σ₀ a ◁ (adj₀ a).counit ⊗≫ 𝟙 _ := by
          bicategory
      _ = F.mapId a ▷ σ₀ a ⊗≫ (adj₀ a).unit ▷ σ₀ a ⊗≫ σ₀ a ◁ (adj₀ a).counit ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
          bicategory
      _ = F.mapId a ▷ σ₀ a ≫ (λ_ (σ₀ a)).hom ≫ (ρ_ (σ₀ a)).inv := by
          have htri := (adj₀ a).left_triangle
          dsimp [Bicategory.leftZigzag] at htri
          calc
            F.mapId a ▷ σ₀ a ⊗≫ (adj₀ a).unit ▷ σ₀ a ⊗≫ σ₀ a ◁ (adj₀ a).counit ⊗≫ 𝟙 _
              = F.mapId a ▷ σ₀ a ≫ (adj₀ a).unit ▷ σ₀ a ⊗≫ σ₀ a ◁ (adj₀ a).counit := by
                bicategory
            _ = F.mapId a ▷ σ₀ a ≫ ((λ_ (σ₀ a)).hom ≫ (ρ_ (σ₀ a)).inv) := by
                rw [htri]
            _ = _ := by bicategory
  naturality_comp {a b c} γ δ := by
    have hcomp := strongTrans_inv_comp ρ γ δ
    have hvcomp :=
      (Bicategory.mateEquiv (adj₀ a) (adj₀ c)).symm_apply_eq.mpr
        ((Bicategory.mateEquiv_vcomp (adj₀ a) (adj₀ b) (adj₀ c)
          (pointwiseOplaxNaturality ρ σ₀ adj₀ γ)
          (pointwiseOplaxNaturality ρ σ₀ adj₀ δ)).trans (by
            rw [pointwiseOplaxNaturality, pointwiseOplaxNaturality,
              Equiv.apply_symm_apply, Equiv.apply_symm_apply])).symm
    change (Bicategory.mateEquiv (adj₀ a) (adj₀ c)).symm (ρ.naturality (γ ≫ δ)).inv ≫
        σ₀ a ◁ G.mapComp γ δ =
      F.mapComp γ δ ▷ σ₀ c ≫
        Bicategory.leftAdjointSquare.vcomp
          (pointwiseOplaxNaturality ρ σ₀ adj₀ γ) (pointwiseOplaxNaturality ρ σ₀ adj₀ δ)
    rw [← hvcomp]
    calc
      (Bicategory.mateEquiv (adj₀ a) (adj₀ c)).symm (ρ.naturality (γ ≫ δ)).inv ≫
          σ₀ a ◁ G.mapComp γ δ
        = 𝟙 _ ⊗≫ (adj₀ a).unit ▷ F.map (γ ≫ δ) ▷ σ₀ c ⊗≫
            σ₀ a ◁ ((ρ.naturality (γ ≫ δ)).inv ≫ G.mapComp γ δ ▷ ρ.app c) ▷ σ₀ c ⊗≫
            σ₀ a ◁ (G.map γ ≫ G.map δ) ◁ (adj₀ c).counit ⊗≫ 𝟙 _ := by
          rw [Bicategory.mateEquiv_symm_apply']
          calc
            (𝟙 _ ⊗≫ (adj₀ a).unit ▷ F.map (γ ≫ δ) ▷ σ₀ c ⊗≫
                σ₀ a ◁ (ρ.naturality (γ ≫ δ)).inv ▷ σ₀ c ⊗≫
                σ₀ a ◁ G.map (γ ≫ δ) ◁ (adj₀ c).counit ⊗≫ 𝟙 _) ≫ σ₀ a ◁ G.mapComp γ δ
              = 𝟙 _ ⊗≫ (adj₀ a).unit ▷ F.map (γ ≫ δ) ▷ σ₀ c ⊗≫
                  σ₀ a ◁ (ρ.naturality (γ ≫ δ)).inv ▷ σ₀ c ⊗≫
                  σ₀ a ◁ (G.map (γ ≫ δ) ◁ (adj₀ c).counit ≫
                    G.mapComp γ δ ▷ 𝟙 (G.obj c)) ⊗≫ 𝟙 _ := by
                bicategory
            _ = 𝟙 _ ⊗≫ (adj₀ a).unit ▷ F.map (γ ≫ δ) ▷ σ₀ c ⊗≫
                  σ₀ a ◁ ((ρ.naturality (γ ≫ δ)).inv ≫ G.mapComp γ δ ▷ ρ.app c) ▷ σ₀ c ⊗≫
                  σ₀ a ◁ (G.map γ ≫ G.map δ) ◁ (adj₀ c).counit ⊗≫ 𝟙 _ := by
                rw [whisker_exchange]
                bicategory
      _ = 𝟙 _ ⊗≫ (adj₀ a).unit ▷ F.map (γ ≫ δ) ▷ σ₀ c ⊗≫
            σ₀ a ◁ (ρ.app a ◁ F.mapComp γ δ ≫
              Bicategory.rightAdjointSquare.vcomp
                (ρ.naturality γ).inv (ρ.naturality δ).inv) ▷ σ₀ c ⊗≫
            σ₀ a ◁ (G.map γ ≫ G.map δ) ◁ (adj₀ c).counit ⊗≫ 𝟙 _ := by
          rw [hcomp]
      _ = 𝟙 _ ⊗≫ ((adj₀ a).unit ▷ F.map (γ ≫ δ) ≫
            (σ₀ a ≫ ρ.app a) ◁ F.mapComp γ δ) ▷ σ₀ c ⊗≫
            σ₀ a ◁ Bicategory.rightAdjointSquare.vcomp
              (ρ.naturality γ).inv (ρ.naturality δ).inv ▷ σ₀ c ⊗≫
            σ₀ a ◁ (G.map γ ≫ G.map δ) ◁ (adj₀ c).counit ⊗≫ 𝟙 _ := by
          bicategory
      _ = F.mapComp γ δ ▷ σ₀ c ≫
            (Bicategory.mateEquiv (adj₀ a) (adj₀ c)).symm
              (Bicategory.rightAdjointSquare.vcomp (ρ.naturality γ).inv (ρ.naturality δ).inv) := by
          rw [← whisker_exchange, Bicategory.mateEquiv_symm_apply']
          bicategory

/-- The unit modification `η : 𝟙 F ⟶ σ ≫ ρ.toOplax` induced by pointwise units `(adj₀ x).unit`. -/
noncomputable def unitModificationOfPointwiseAdjunction :
    𝟙 F ⟶ oplaxTransOfPointwiseAdjunction ρ σ₀ adj₀ ≫ ρ.toOplax where
  as := {
    app := fun x ↦ (adj₀ x).unit
    naturality := fun {a b} γ ↦ by
      simp only [OplaxTrans.categoryStruct_comp_naturality,
        OplaxTrans.categoryStruct_id_naturality, StrongTrans.toOplax_naturality]
      change F.map γ ◁ (adj₀ b).unit ≫ (α_ (F.map γ) (σ₀ b) (ρ.app b)).inv ≫
          pointwiseOplaxNaturality ρ σ₀ adj₀ γ ▷ ρ.app b ≫
          (α_ (σ₀ a) (G.map γ) (ρ.app b)).hom ≫ σ₀ a ◁ (ρ.naturality γ).hom ≫
          (α_ (σ₀ a) (ρ.app a) (F.map γ)).inv =
        ((ρ_ (F.map γ)).hom ≫ (λ_ (F.map γ)).inv) ≫ (adj₀ a).unit ▷ F.map γ
      rw [pointwiseOplaxNaturality_eq]
      calc
        F.map γ ◁ (adj₀ b).unit ≫
            (α_ (F.map γ) (σ₀ b) (ρ.app b)).inv ≫
              ((𝟙 _ ⊗≫ (adj₀ a).unit ▷ F.map γ ▷ σ₀ b ⊗≫
                σ₀ a ◁ (ρ.naturality γ).inv ▷ σ₀ b ⊗≫
                σ₀ a ◁ G.map γ ◁ (adj₀ b).counit ⊗≫ 𝟙 _) ▷ ρ.app b) ≫
              (α_ (σ₀ a) (G.map γ) (ρ.app b)).hom ≫
                σ₀ a ◁ (ρ.naturality γ).hom ≫ (α_ (σ₀ a) (ρ.app a) (F.map γ)).inv
          = 𝟙 _ ⊗≫ (𝟙 (F.obj a) ◁ (F.map γ ◁ (adj₀ b).unit) ≫
              (adj₀ a).unit ▷ (F.map γ ≫ σ₀ b ≫ ρ.app b)) ⊗≫
              σ₀ a ◁ (ρ.naturality γ).inv ▷ (σ₀ b ≫ ρ.app b) ⊗≫
              σ₀ a ◁ G.map γ ◁ (adj₀ b).counit ▷ ρ.app b ⊗≫
              σ₀ a ◁ (ρ.naturality γ).hom ⊗≫ 𝟙 _ := by
            bicategory
        _ = 𝟙 _ ⊗≫ (adj₀ a).unit ▷ F.map γ ⊗≫
              σ₀ a ◁ ((ρ.app a ≫ F.map γ) ◁ (adj₀ b).unit ≫
                (ρ.naturality γ).inv ▷ (σ₀ b ≫ ρ.app b)) ⊗≫
              σ₀ a ◁ G.map γ ◁ (adj₀ b).counit ▷ ρ.app b ⊗≫
              σ₀ a ◁ (ρ.naturality γ).hom ⊗≫ 𝟙 _ := by
            rw [whisker_exchange]
            bicategory
        _ = 𝟙 _ ⊗≫ (adj₀ a).unit ▷ F.map γ ⊗≫
              σ₀ a ◁ (ρ.naturality γ).inv ⊗≫
              σ₀ a ◁ (G.map γ ◁ (Bicategory.rightZigzag (adj₀ b).unit (adj₀ b).counit)) ⊗≫
              σ₀ a ◁ (ρ.naturality γ).hom ⊗≫ 𝟙 _ := by
            rw [whisker_exchange]
            dsimp [Bicategory.rightZigzag]
            bicategory
        _ = 𝟙 _ ⊗≫ (adj₀ a).unit ▷ F.map γ ⊗≫
              σ₀ a ◁ ((ρ.naturality γ).inv ≫ (ρ.naturality γ).hom) ⊗≫ 𝟙 _ := by
            rw [(adj₀ b).right_triangle]
            bicategory
        _ = ((ρ_ (F.map γ)).hom ≫ (λ_ (F.map γ)).inv) ≫
              (adj₀ a).unit ▷ F.map γ := by
            rw [Iso.inv_hom_id]
            bicategory }

/-- The counit modification `ε : ρ.toOplax ≫ σ ⟶ 𝟙 G` induced by pointwise counits
`(adj₀ x).counit`. -/
noncomputable def counitModificationOfPointwiseAdjunction :
    ρ.toOplax ≫ oplaxTransOfPointwiseAdjunction ρ σ₀ adj₀ ⟶ 𝟙 G where
  as := {
    app := fun x ↦ (adj₀ x).counit
    naturality := fun {a b} γ ↦ by
      simp only [OplaxTrans.categoryStruct_comp_naturality,
        OplaxTrans.categoryStruct_id_naturality, StrongTrans.toOplax_naturality]
      change G.map γ ◁ (adj₀ b).counit ≫ (ρ_ (G.map γ)).hom ≫ (λ_ (G.map γ)).inv =
        ((α_ (G.map γ) (ρ.app b) (σ₀ b)).inv ≫ (ρ.naturality γ).hom ▷ σ₀ b ≫
          (α_ (ρ.app a) (F.map γ) (σ₀ b)).hom ≫
          ρ.app a ◁ pointwiseOplaxNaturality ρ σ₀ adj₀ γ ≫
          (α_ (ρ.app a) (σ₀ a) (G.map γ)).inv) ≫ (adj₀ a).counit ▷ G.map γ
      rw [pointwiseOplaxNaturality_eq]
      symm
      calc
        ((α_ (G.map γ) (ρ.app b) (σ₀ b)).inv ≫
            (ρ.naturality γ).hom ▷ σ₀ b ≫
            (α_ (ρ.app a) (F.map γ) (σ₀ b)).hom ≫
            ρ.app a ◁ (𝟙 _ ⊗≫ (adj₀ a).unit ▷ F.map γ ▷ σ₀ b ⊗≫
              σ₀ a ◁ (ρ.naturality γ).inv ▷ σ₀ b ⊗≫
              σ₀ a ◁ G.map γ ◁ (adj₀ b).counit ⊗≫ 𝟙 _) ≫
            (α_ (ρ.app a) (σ₀ a) (G.map γ)).inv) ≫ (adj₀ a).counit ▷ G.map γ
          = 𝟙 _ ⊗≫ (ρ.naturality γ).hom ▷ σ₀ b ⊗≫
              ρ.app a ◁ (adj₀ a).unit ▷ (F.map γ ≫ σ₀ b) ⊗≫
              (ρ.app a ≫ σ₀ a) ◁ (ρ.naturality γ).inv ▷ σ₀ b ⊗≫
              ((ρ.app a ≫ σ₀ a) ◁ (G.map γ ◁ (adj₀ b).counit) ≫
                (adj₀ a).counit ▷ (G.map γ ≫ 𝟙 (G.obj b))) ⊗≫ 𝟙 _ := by
            bicategory
        _ = 𝟙 _ ⊗≫ (ρ.naturality γ).hom ▷ σ₀ b ⊗≫
              ρ.app a ◁ (adj₀ a).unit ▷ (F.map γ ≫ σ₀ b) ⊗≫
              ((ρ.app a ≫ σ₀ a) ◁ ((ρ.naturality γ).inv ▷ σ₀ b) ≫
                (adj₀ a).counit ▷ ((G.map γ ≫ ρ.app b) ≫ σ₀ b)) ⊗≫
              G.map γ ◁ (adj₀ b).counit ⊗≫ 𝟙 _ := by
            rw [whisker_exchange]
            bicategory
        _ = 𝟙 _ ⊗≫ (ρ.naturality γ).hom ▷ σ₀ b ⊗≫
              Bicategory.rightZigzag (adj₀ a).unit (adj₀ a).counit ▷ F.map γ ▷ σ₀ b ⊗≫
              (ρ.naturality γ).inv ▷ σ₀ b ⊗≫ G.map γ ◁ (adj₀ b).counit ⊗≫ 𝟙 _ := by
            rw [whisker_exchange]
            dsimp [Bicategory.rightZigzag]
            bicategory
        _ = 𝟙 _ ⊗≫ ((ρ.naturality γ).hom ≫ (ρ.naturality γ).inv) ▷ σ₀ b ⊗≫
              G.map γ ◁ (adj₀ b).counit ⊗≫ 𝟙 _ := by
            rw [(adj₀ a).right_triangle]
            bicategory
        _ = G.map γ ◁ (adj₀ b).counit ≫ (ρ_ (G.map γ)).hom ≫ (λ_ (G.map γ)).inv := by
            rw [Iso.hom_inv_id]
            bicategory }

/-- Backward direction of Proposition B.31: given a strong
transformation `ρ : G ⟶ F` and pointwise adjunctions `σ₀ x ⊣ ρ.app x`, the extension
`oplaxTransOfPointwiseAdjunction ρ σ₀ adj₀` is left adjoint to `ρ.toOplax` in `B ⥤ᵒᵖᴸ C`. -/
noncomputable def adjunctionOfPointwise :
    Bicategory.Adjunction (B := B ⥤ᵒᵖᴸ C)
      (oplaxTransOfPointwiseAdjunction ρ σ₀ adj₀) ρ.toOplax where
  unit := unitModificationOfPointwiseAdjunction ρ σ₀ adj₀
  counit := counitModificationOfPointwiseAdjunction ρ σ₀ adj₀
  left_triangle := by
    ext x
    have h := (adj₀ x).left_triangle
    dsimp [Bicategory.leftZigzag, bicategoricalComp] at h ⊢
    exact h
  right_triangle := by
    ext x
    have h := (adj₀ x).right_triangle
    dsimp [Bicategory.rightZigzag, bicategoricalComp] at h ⊢
    exact h

/-- Uniqueness of left adjoints in any bicategory up to canonical 2-isomorphism (used in
Proposition B.31 for uniqueness up to modification iso). -/
noncomputable def leftAdjointIsoOfAdjunction {D : Type u₁} [Bicategory.{w₁, v₁} D]
    {a b : D} {σ₁ σ₂ : a ⟶ b} {ρ' : b ⟶ a}
    (adj₁ : Bicategory.Adjunction σ₁ ρ') (adj₂ : Bicategory.Adjunction σ₂ ρ') :
    σ₁ ≅ σ₂ :=
  (Bicategory.conjugateIsoEquiv adj₂ adj₁).symm (Iso.refl ρ')

end BackwardPointwiseAdjunction

section StrictFunctorCatSpecialization

variable {I : Type u₁} [Category.{v₁} I] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  [Bicategory.Strict C]

/-- Promote a natural transformation between strict functors `G ⟶ F` (with strict equalities on
morphisms, e.g. `rest` in Section 4) into an `Oplax.StrongTrans` between
`G.toOplaxFunctor'` and `F.toOplaxFunctor'`. -/
noncomputable def strongTransOfStrictNatTrans {F G : I ⥤ C}
    (ρ₀ : ∀ x : I, G.obj x ⟶ F.obj x)
    (hnat : ∀ {a b : I} (γ : a ⟶ b), G.map γ ≫ ρ₀ b = ρ₀ a ≫ F.map γ) :
    Oplax.StrongTrans G.toOplaxFunctor' F.toOplaxFunctor' where
  app x := ρ₀ x.as
  naturality γ := eqToIso (hnat γ.as)
  naturality_naturality {a b} {f g} η := by
    obtain rfl := obj_ext_of_isDiscrete η
    have hη : η = 𝟙 f := Subsingleton.elim _ _
    subst hη
    simp only [PrelaxFunctor.map₂_id]
    bicategory
  naturality_id a := by
    obtain ⟨a⟩ := a
    have h1 : (λ_ (ρ₀ a)).hom = eqToHom (Bicategory.Strict.id_comp (ρ₀ a)) := by
      rw [Bicategory.Strict.leftUnitor_eqToIso]; rfl
    have h2 : (ρ_ (ρ₀ a)).inv = eqToHom (Bicategory.Strict.comp_id (ρ₀ a)).symm := by
      rw [Bicategory.Strict.rightUnitor_eqToIso]; rfl
    change eqToHom (hnat (𝟙 a)) ≫ ρ₀ a ◁ eqToHom (F.map_id a) =
      eqToHom (G.map_id a) ▷ ρ₀ a ≫ (λ_ (ρ₀ a)).hom ≫ (ρ_ (ρ₀ a)).inv
    rw [h1, h2]
    simp
  naturality_comp {a b c} f g := by
    obtain ⟨a⟩ := a; obtain ⟨b⟩ := b; obtain ⟨c⟩ := c
    obtain ⟨f⟩ := f; obtain ⟨g⟩ := g
    have ha1 : (α_ (G.map f) (G.map g) (ρ₀ c)).hom =
        eqToHom (Bicategory.Strict.assoc (G.map f) (G.map g) (ρ₀ c)) := by
      rw [Bicategory.Strict.associator_eqToIso]; rfl
    have ha2 : (α_ (G.map f) (ρ₀ b) (F.map g)).inv =
        eqToHom (Bicategory.Strict.assoc (G.map f) (ρ₀ b) (F.map g)).symm := by
      rw [Bicategory.Strict.associator_eqToIso]; rfl
    have ha3 : (α_ (ρ₀ a) (F.map f) (F.map g)).hom =
        eqToHom (Bicategory.Strict.assoc (ρ₀ a) (F.map f) (F.map g)) := by
      rw [Bicategory.Strict.associator_eqToIso]; rfl
    change eqToHom (hnat (f ≫ g)) ≫ ρ₀ a ◁ eqToHom (F.map_comp f g) =
      eqToHom (G.map_comp f g) ▷ ρ₀ c ≫ (α_ (G.map f) (G.map g) (ρ₀ c)).hom ≫
        G.map f ◁ eqToHom (hnat g) ≫ (α_ (G.map f) (ρ₀ b) (F.map g)).inv ≫
        eqToHom (hnat f) ▷ F.map g ≫ (α_ (ρ₀ a) (F.map f) (F.map g)).hom
    rw [ha1, ha2, ha3]
    simp

/-- Specialization of Proposition B.31 (Remark
B.40): given strict functors `F G : I ⥤ C` into a strict bicategory
`C`, a strict transformation `ρ : G ⟶ F` (`G.map γ ≫ ρ b = ρ a ≫ F.map γ`), and pointwise
adjunctions `σ₀ x ⊣ ρ x`, `σ₀` extends canonically to an oplax-natural transformation left adjoint
to `ρ` in `LocallyDiscrete I ⥤ᵒᵖᴸ C`. -/
noncomputable def adjunctionFunctorCatOfPointwise {F G : I ⥤ C}
    (ρ₀ : ∀ x : I, G.obj x ⟶ F.obj x)
    (hnat : ∀ {a b : I} (γ : a ⟶ b), G.map γ ≫ ρ₀ b = ρ₀ a ≫ F.map γ)
    (σ₀ : ∀ x : I, F.obj x ⟶ G.obj x)
    (adj₀ : ∀ x : I, σ₀ x ⊣ ρ₀ x) :
    Bicategory.Adjunction (B := LocallyDiscrete I ⥤ᵒᵖᴸ C)
      (oplaxTransOfPointwiseAdjunction (strongTransOfStrictNatTrans ρ₀ hnat)
        (fun x ↦ σ₀ x.as) (fun x ↦ adj₀ x.as))
      (strongTransOfStrictNatTrans ρ₀ hnat).toOplax :=
  adjunctionOfPointwise (strongTransOfStrictNatTrans ρ₀ hnat)
    (fun x ↦ σ₀ x.as) (fun x ↦ adj₀ x.as)

end StrictFunctorCatSpecialization

end StrictAndFunctorBicategory

end Papers.arxiv_1807_02533
