module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingying Zhang, "Reduction of wide
   subcategories and recollements", arXiv:1801.04410 (v3), https://arxiv.org/abs/1801.04410v3.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1801_04410.WideBijection

import Mathlib.CategoryTheory.Adjunction.Restrict

/-!
# Induced Recollements on Wide Subcategories (arXiv:1801.04410v3, Section 3 & Theorem 1.2)

This module formalizes Proposition 3.6, Lemma 3.7, Theorem 3.8, and Theorem 1.2 of Yingying Zhang's
*Reduction of wide subcategories and recollements* (`arXiv:1801.04410v3`).

## Main declarations

* `restrictAdjunction`, `restrictAdjunction_strictMap`, `restrictAdjunction_map`,
  `restrictLeftFromImageStrict`, `restrictRightToSubStrict`, `restrictAdjunctionDual_strictMap`,
  `restrictLeftFromImage`, `restrictRightToSub`, `restrictAdjunctionDual_map`: Proposition 3.6.
* `map_iStar_eq_top`, `map_iShriek_eq_top`, `lemma37`: Lemma 3.7.
* `restrictedIStar`, `restrictedILowerStar`, `restrictedIShriek`, `restrictedJShriek`,
  `restrictedJStar`, `restrictedJLowerStar`, `inducedRecollement`, `theorem12`: Theorem 3.8 and
  Theorem 1.2.

## Source correspondence

* `main.tex` (`arXiv:1801.04410v3`): Theorem 1.2 (`283-286`),
  Proposition 3.6 (`447-455`), Lemma 3.7 (`457-462`), Theorem 3.8 (`466-483`).
-/

public section

namespace Papers.arxiv_1801_04410

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits ZeroObject

universe v₁ v₂ v₃ u₁ u₂ u₃

/-! ### Proposition 3.6: Restricting an adjunction -/

section RestrictAdjunction

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]

/-- General restriction of an adjunction `F ⊣ G` along full subcategories `P` of `A` and `Q` of
`B` preserved by `F` and `G` respectively. -/
noncomputable def restrictAdjunction {F : A ⥤ B} {G : B ⥤ A} (adj : F ⊣ G)
    (P : ObjectProperty A) (Q : ObjectProperty B)
    (hF : ∀ X, P X → Q (F.obj X)) (hG : ∀ Y, Q Y → P (G.obj Y)) :
    Q.lift (P.ι ⋙ F) (fun X ↦ hF X.1 X.2) ⊣ P.lift (Q.ι ⋙ G) (fun Y ↦ hG Y.1 Y.2) :=
  adj.restrictFullyFaithful P.fullyFaithfulι Q.fullyFaithfulι (Iso.refl _) (Iso.refl _)

/-- Restricted left functor `F|_𝒞 : 𝒞 ⥤ F(𝒞)` into the strict image `(𝒞.strictMap F)`. -/
@[expose]
noncomputable def restrictFunctorStrict (F : A ⥤ B) (𝒞 : ObjectProperty A) :
    𝒞.FullSubcategory ⥤ (𝒞.strictMap F).FullSubcategory :=
  (𝒞.strictMap F).lift (𝒞.ι ⋙ F) (fun X ↦ 𝒞.strictMap_obj F X.2)

@[simp]
theorem restrictFunctorStrict_obj (F : A ⥤ B) (𝒞 : ObjectProperty A) (X : 𝒞.FullSubcategory) :
    (restrictFunctorStrict F 𝒞).obj X = ⟨F.obj X.obj, 𝒞.strictMap_obj F X.2⟩ := rfl

@[simp]
theorem restrictFunctorStrict_map (F : A ⥤ B) (𝒞 : ObjectProperty A)
    {X Y : 𝒞.FullSubcategory} (f : X ⟶ Y) :
    ((restrictFunctorStrict F 𝒞).map f).hom = F.map f.hom := rfl

/-- Restricted right functor `G|_{F(𝒞)} : F(𝒞) ⥤ 𝒞` on the strict image `(𝒞.strictMap F)`. -/
@[expose]
noncomputable def restrictRightFunctorStrict (F : A ⥤ B) (G : B ⥤ A) (𝒞 : ObjectProperty A)
    (hGF : ∀ X, 𝒞 X → 𝒞 (G.obj (F.obj X))) :
    (𝒞.strictMap F).FullSubcategory ⥤ 𝒞.FullSubcategory :=
  𝒞.lift ((𝒞.strictMap F).ι ⋙ G) (fun Y ↦ by
    obtain ⟨X, hX, hEq⟩ := (𝒞.strictMap_iff F Y.1).mp Y.2
    change 𝒞 (G.obj Y.1)
    rw [← hEq]
    exact hGF X hX)

@[simp]
theorem restrictRightFunctorStrict_obj (F : A ⥤ B) (G : B ⥤ A) (𝒞 : ObjectProperty A)
    (hGF : ∀ X, 𝒞 X → 𝒞 (G.obj (F.obj X))) (Y : (𝒞.strictMap F).FullSubcategory) :
    ((restrictRightFunctorStrict F G 𝒞 hGF).obj Y).obj = G.obj Y.obj := rfl

@[simp]
theorem restrictRightFunctorStrict_map (F : A ⥤ B) (G : B ⥤ A) (𝒞 : ObjectProperty A)
    (hGF : ∀ X, 𝒞 X → 𝒞 (G.obj (F.obj X))) {Y₁ Y₂ : (𝒞.strictMap F).FullSubcategory}
    (g : Y₁ ⟶ Y₂) :
    ((restrictRightFunctorStrict F G 𝒞 hGF).map g).hom = G.map g.hom := rfl

/-- **Proposition 3.6 (strict image)**: If `(F, G)` is an adjoint pair from `A` to `B` and `𝒞`
is any subcategory of `A` satisfying `G(F(𝒞)) ⊂ 𝒞`, then `(F|_𝒞, G|_{F(𝒞)})` is an adjoint pair
between `𝒞` and `F(𝒞)`. -/
noncomputable def restrictAdjunction_strictMap {F : A ⥤ B} {G : B ⥤ A} (adj : F ⊣ G)
    (𝒞 : ObjectProperty A) (hGF : ∀ X, 𝒞 X → 𝒞 (G.obj (F.obj X))) :
    restrictFunctorStrict F 𝒞 ⊣ restrictRightFunctorStrict F G 𝒞 hGF :=
  adj.restrictFullyFaithful 𝒞.fullyFaithfulι (𝒞.strictMap F).fullyFaithfulι
    (Iso.refl _) (Iso.refl _)

/-- Restricted left functor `F|_𝒞 : 𝒞 ⥤ F(𝒞)` into the replete essential image `(𝒞.map F)`. -/
@[expose]
noncomputable def restrictFunctor (F : A ⥤ B) (𝒞 : ObjectProperty A) :
    𝒞.FullSubcategory ⥤ (𝒞.map F).FullSubcategory :=
  (𝒞.map F).lift (𝒞.ι ⋙ F) (fun X ↦ 𝒞.prop_map_obj F X.2)

@[simp]
theorem restrictFunctor_obj (F : A ⥤ B) (𝒞 : ObjectProperty A) (X : 𝒞.FullSubcategory) :
    (restrictFunctor F 𝒞).obj X = ⟨F.obj X.obj, 𝒞.prop_map_obj F X.2⟩ := rfl

@[simp]
theorem restrictFunctor_map (F : A ⥤ B) (𝒞 : ObjectProperty A)
    {X Y : 𝒞.FullSubcategory} (f : X ⟶ Y) :
    ((restrictFunctor F 𝒞).map f).hom = F.map f.hom := rfl

/-- Restricted right functor `G|_{F(𝒞)} : F(𝒞) ⥤ 𝒞` on the replete essential image `(𝒞.map F)`.
-/
@[expose]
noncomputable def restrictRightFunctor (F : A ⥤ B) (G : B ⥤ A) (𝒞 : ObjectProperty A)
    [𝒞.IsClosedUnderIsomorphisms] (hGF : ∀ X, 𝒞 X → 𝒞 (G.obj (F.obj X))) :
    (𝒞.map F).FullSubcategory ⥤ 𝒞.FullSubcategory :=
  𝒞.lift ((𝒞.map F).ι ⋙ G) (fun Y ↦ by
    rcases Y.2 with ⟨X, hX, ⟨e⟩⟩
    exact 𝒞.prop_of_iso (G.mapIso e) (hGF X hX))

@[simp]
theorem restrictRightFunctor_obj (F : A ⥤ B) (G : B ⥤ A) (𝒞 : ObjectProperty A)
    [𝒞.IsClosedUnderIsomorphisms] (hGF : ∀ X, 𝒞 X → 𝒞 (G.obj (F.obj X)))
    (Y : (𝒞.map F).FullSubcategory) :
    ((restrictRightFunctor F G 𝒞 hGF).obj Y).obj = G.obj Y.obj := rfl

@[simp]
theorem restrictRightFunctor_map (F : A ⥤ B) (G : B ⥤ A) (𝒞 : ObjectProperty A)
    [𝒞.IsClosedUnderIsomorphisms] (hGF : ∀ X, 𝒞 X → 𝒞 (G.obj (F.obj X)))
    {Y₁ Y₂ : (𝒞.map F).FullSubcategory} (g : Y₁ ⟶ Y₂) :
    ((restrictRightFunctor F G 𝒞 hGF).map g).hom = G.map g.hom := rfl

/-- **Proposition 3.6 (essential image)**: When `𝒞` is closed under isomorphisms and
`G(F(𝒞)) ⊂ 𝒞`, the restricted functors between `𝒞.FullSubcategory` and `(𝒞.map F).FullSubcategory`
form an adjoint pair. -/
noncomputable def restrictAdjunction_map {F : A ⥤ B} {G : B ⥤ A} (adj : F ⊣ G)
    (𝒞 : ObjectProperty A) [𝒞.IsClosedUnderIsomorphisms]
    (hGF : ∀ X, 𝒞 X → 𝒞 (G.obj (F.obj X))) :
    restrictFunctor F 𝒞 ⊣ restrictRightFunctor F G 𝒞 hGF :=
  adj.restrictFullyFaithful 𝒞.fullyFaithfulι (𝒞.map F).fullyFaithfulι (Iso.refl _) (Iso.refl _)

/-- Restricted left functor `F|_{G(𝒟)} : G(𝒟) ⥤ 𝒟` on the strict image `(𝒟.strictMap G)`. -/
@[expose]
noncomputable def restrictLeftFromImageStrict (F : A ⥤ B) (G : B ⥤ A) (𝒟 : ObjectProperty B)
    (hFG : ∀ Y, 𝒟 Y → 𝒟 (F.obj (G.obj Y))) :
    (𝒟.strictMap G).FullSubcategory ⥤ 𝒟.FullSubcategory :=
  𝒟.lift ((𝒟.strictMap G).ι ⋙ F) (fun X ↦ by
    obtain ⟨Y, hY, hEq⟩ := (𝒟.strictMap_iff G X.1).mp X.2
    change 𝒟 (F.obj X.1)
    rw [← hEq]
    exact hFG Y hY)

@[simp]
theorem restrictLeftFromImageStrict_obj (F : A ⥤ B) (G : B ⥤ A) (𝒟 : ObjectProperty B)
    (hFG : ∀ Y, 𝒟 Y → 𝒟 (F.obj (G.obj Y))) (X : (𝒟.strictMap G).FullSubcategory) :
    ((restrictLeftFromImageStrict F G 𝒟 hFG).obj X).obj = F.obj X.obj := rfl

@[simp]
theorem restrictLeftFromImageStrict_map (F : A ⥤ B) (G : B ⥤ A) (𝒟 : ObjectProperty B)
    (hFG : ∀ Y, 𝒟 Y → 𝒟 (F.obj (G.obj Y))) {X₁ X₂ : (𝒟.strictMap G).FullSubcategory}
    (f : X₁ ⟶ X₂) :
    ((restrictLeftFromImageStrict F G 𝒟 hFG).map f).hom = F.map f.hom := rfl

/-- Restricted right functor `G|_𝒟 : 𝒟 ⥤ G(𝒟)` into the strict image `(𝒟.strictMap G)`. -/
@[expose]
noncomputable def restrictRightToSubStrict (G : B ⥤ A) (𝒟 : ObjectProperty B) :
    𝒟.FullSubcategory ⥤ (𝒟.strictMap G).FullSubcategory :=
  restrictFunctorStrict G 𝒟

@[simp]
theorem restrictRightToSubStrict_obj (G : B ⥤ A) (𝒟 : ObjectProperty B)
    (Y : 𝒟.FullSubcategory) :
    (restrictRightToSubStrict G 𝒟).obj Y = ⟨G.obj Y.obj, 𝒟.strictMap_obj G Y.2⟩ := rfl

@[simp]
theorem restrictRightToSubStrict_map (G : B ⥤ A) (𝒟 : ObjectProperty B)
    {Y₁ Y₂ : 𝒟.FullSubcategory} (g : Y₁ ⟶ Y₂) :
    ((restrictRightToSubStrict G 𝒟).map g).hom = G.map g.hom := rfl

/-- **Proposition 3.6 (dual, strict image)**: If `(F, G)` is an adjoint pair from `A` to `B` and
`𝒟` is any subcategory of `B` satisfying `F(G(𝒟)) ⊂ 𝒟`, then `(F|_{G(𝒟)}, G|_𝒟)` is an adjoint
pair from `G(𝒟)` to `𝒟`. -/
noncomputable def restrictAdjunctionDual_strictMap {F : A ⥤ B} {G : B ⥤ A} (adj : F ⊣ G)
    (𝒟 : ObjectProperty B) (hFG : ∀ Y, 𝒟 Y → 𝒟 (F.obj (G.obj Y))) :
    restrictLeftFromImageStrict F G 𝒟 hFG ⊣ restrictRightToSubStrict G 𝒟 :=
  adj.restrictFullyFaithful (𝒟.strictMap G).fullyFaithfulι 𝒟.fullyFaithfulι
    (Iso.refl _) (Iso.refl _)

/-- Restricted left functor `F|_{G(𝒟)} : G(𝒟) ⥤ 𝒟` on the replete essential image
`(𝒟.map G)`. -/
@[expose]
noncomputable def restrictLeftFromImage (F : A ⥤ B) (G : B ⥤ A) (𝒟 : ObjectProperty B)
    [𝒟.IsClosedUnderIsomorphisms] (hFG : ∀ Y, 𝒟 Y → 𝒟 (F.obj (G.obj Y))) :
    (𝒟.map G).FullSubcategory ⥤ 𝒟.FullSubcategory :=
  𝒟.lift ((𝒟.map G).ι ⋙ F) (fun X ↦ by
    rcases X.2 with ⟨Y, hY, ⟨e⟩⟩
    exact 𝒟.prop_of_iso (F.mapIso e) (hFG Y hY))

@[simp]
theorem restrictLeftFromImage_obj (F : A ⥤ B) (G : B ⥤ A) (𝒟 : ObjectProperty B)
    [𝒟.IsClosedUnderIsomorphisms] (hFG : ∀ Y, 𝒟 Y → 𝒟 (F.obj (G.obj Y)))
    (X : (𝒟.map G).FullSubcategory) :
    ((restrictLeftFromImage F G 𝒟 hFG).obj X).obj = F.obj X.obj := rfl

@[simp]
theorem restrictLeftFromImage_map (F : A ⥤ B) (G : B ⥤ A) (𝒟 : ObjectProperty B)
    [𝒟.IsClosedUnderIsomorphisms] (hFG : ∀ Y, 𝒟 Y → 𝒟 (F.obj (G.obj Y)))
    {X₁ X₂ : (𝒟.map G).FullSubcategory} (f : X₁ ⟶ X₂) :
    ((restrictLeftFromImage F G 𝒟 hFG).map f).hom = F.map f.hom := rfl

/-- Restricted right functor `G|_𝒟 : 𝒟 ⥤ G(𝒟)` into the replete essential image `(𝒟.map G)`.
-/
@[expose]
noncomputable def restrictRightToSub (G : B ⥤ A) (𝒟 : ObjectProperty B) :
    𝒟.FullSubcategory ⥤ (𝒟.map G).FullSubcategory :=
  restrictFunctor G 𝒟

@[simp]
theorem restrictRightToSub_obj (G : B ⥤ A) (𝒟 : ObjectProperty B)
    (Y : 𝒟.FullSubcategory) :
    (restrictRightToSub G 𝒟).obj Y = ⟨G.obj Y.obj, 𝒟.prop_map_obj G Y.2⟩ := rfl

@[simp]
theorem restrictRightToSub_map (G : B ⥤ A) (𝒟 : ObjectProperty B)
    {Y₁ Y₂ : 𝒟.FullSubcategory} (g : Y₁ ⟶ Y₂) :
    ((restrictRightToSub G 𝒟).map g).hom = G.map g.hom := rfl

/-- **Proposition 3.6 (dual, essential image)**: When `𝒟` is closed under isomorphisms and
`F(G(𝒟)) ⊂ 𝒟`, the restricted functors between `(𝒟.map G).FullSubcategory` and
`𝒟.FullSubcategory` form an adjoint pair. -/
noncomputable def restrictAdjunctionDual_map {F : A ⥤ B} {G : B ⥤ A} (adj : F ⊣ G)
    (𝒟 : ObjectProperty B) [𝒟.IsClosedUnderIsomorphisms]
    (hFG : ∀ Y, 𝒟 Y → 𝒟 (F.obj (G.obj Y))) :
    restrictLeftFromImage F G 𝒟 hFG ⊣ restrictRightToSub G 𝒟 :=
  adj.restrictFullyFaithful (𝒟.map G).fullyFaithfulι 𝒟.fullyFaithfulι (Iso.refl _) (Iso.refl _)

end RestrictAdjunction

/-! ### Lemma 3.7 and Theorem 3.8 / Theorem 1.2 -/

section InducedRecollement

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B]
  {C : Type u₃} [Category.{v₃} C] [Abelian C]
  (R : CategoryTheory.Abelian.Recollement A B C)

/-- **Lemma 3.7 (`i^*(𝒞) = A'`)**: If `i_*(A) ≤ 𝒞`, then `𝒞.map R.iStar = ⊤`. -/
theorem map_iStar_eq_top (𝒞 : ObjectProperty B)
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) :
    𝒞.map R.iStar = ⊤ := by
  ext A₀
  exact ⟨fun _ ↦ trivial,
    fun _ ↦ ⟨R.iLowerStar.obj A₀, prop_of_map_top_le h𝒜' A₀,
      ⟨R.iStarCompILowerStarIso.app A₀⟩⟩⟩

/-- **Lemma 3.7 (`i^!(𝒞) = A'`)**: If `i_*(A) ≤ 𝒞`, then `𝒞.map R.iShriek = ⊤`. -/
theorem map_iShriek_eq_top (𝒞 : ObjectProperty B)
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) :
    𝒞.map R.iShriek = ⊤ := by
  ext A₀
  exact ⟨fun _ ↦ trivial,
    fun _ ↦ ⟨R.iLowerStar.obj A₀, prop_of_map_top_le h𝒜' A₀,
      ⟨(R.idIsoILowerStarCompIShriek.app A₀).symm⟩⟩⟩

/-- **Lemma 3.7**: If `i_*(A') ⊂ 𝒞`, then `i^*(𝒞) = i^!(𝒞) = A'`. -/
theorem lemma37 (𝒞 : ObjectProperty B)
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) :
    𝒞.map R.iStar = ⊤ ∧ 𝒞.map R.iShriek = ⊤ :=
  ⟨map_iStar_eq_top R 𝒞 h𝒜', map_iShriek_eq_top R 𝒞 h𝒜'⟩

/-- Restricted closed pullback functor `overline{i^*} : 𝒞.FullSubcategory ⥤ A`. -/
@[expose]
noncomputable def restrictedIStar (𝒞 : ObjectProperty B) : 𝒞.FullSubcategory ⥤ A :=
  𝒞.ι ⋙ R.iStar

@[simp]
theorem restrictedIStar_obj (𝒞 : ObjectProperty B) (X : 𝒞.FullSubcategory) :
    (restrictedIStar R 𝒞).obj X = R.iStar.obj X.obj := rfl

@[simp]
theorem restrictedIStar_map (𝒞 : ObjectProperty B) {X Y : 𝒞.FullSubcategory} (f : X ⟶ Y) :
    (restrictedIStar R 𝒞).map f = R.iStar.map f.hom := rfl

/-- Restricted closed pushforward functor `overline{i_*} : A ⥤ 𝒞.FullSubcategory`. -/
@[expose]
noncomputable def restrictedILowerStar (𝒞 : ObjectProperty B)
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) : A ⥤ 𝒞.FullSubcategory :=
  𝒞.lift R.iLowerStar (prop_of_map_top_le h𝒜')

@[simp]
theorem restrictedILowerStar_obj_obj (𝒞 : ObjectProperty B)
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) (A₀ : A) :
    ((restrictedILowerStar R 𝒞 h𝒜').obj A₀).obj = R.iLowerStar.obj A₀ := rfl

@[simp]
theorem restrictedILowerStar_map_hom (𝒞 : ObjectProperty B)
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) {A₁ A₂ : A} (f : A₁ ⟶ A₂) :
    ((restrictedILowerStar R 𝒞 h𝒜').map f).hom = R.iLowerStar.map f := rfl

/-- Restricted closed exceptional pullback functor `overline{i^!} : 𝒞.FullSubcategory ⥤ A`. -/
@[expose]
noncomputable def restrictedIShriek (𝒞 : ObjectProperty B) : 𝒞.FullSubcategory ⥤ A :=
  𝒞.ι ⋙ R.iShriek

@[simp]
theorem restrictedIShriek_obj (𝒞 : ObjectProperty B) (X : 𝒞.FullSubcategory) :
    (restrictedIShriek R 𝒞).obj X = R.iShriek.obj X.obj := rfl

@[simp]
theorem restrictedIShriek_map (𝒞 : ObjectProperty B) {X Y : 𝒞.FullSubcategory} (f : X ⟶ Y) :
    (restrictedIShriek R 𝒞).map f = R.iShriek.map f.hom := rfl

/-- Restricted open extension-by-zero functor
`overline{j_!} : (𝒞.map R.jStar).FullSubcategory ⥤ 𝒞.FullSubcategory`. -/
@[expose]
noncomputable def restrictedJShriek (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass]
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) :
    (𝒞.map R.jStar).FullSubcategory ⥤ 𝒞.FullSubcategory :=
  restrictLeftFromImage R.jShriek R.jStar 𝒞
    (fun _ hX ↦ jShriek_jStar_mem_of_wide R 𝒞 h𝒜' hX)

@[simp]
theorem restrictedJShriek_obj_obj (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass]
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞)
    (Y : (𝒞.map R.jStar).FullSubcategory) :
    ((restrictedJShriek R 𝒞 h𝒜').obj Y).obj = R.jShriek.obj Y.obj := rfl

@[simp]
theorem restrictedJShriek_map_hom (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass]
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞)
    {Y₁ Y₂ : (𝒞.map R.jStar).FullSubcategory} (g : Y₁ ⟶ Y₂) :
    ((restrictedJShriek R 𝒞 h𝒜').map g).hom = R.jShriek.map g.hom := rfl

/-- Restricted open restriction functor
`overline{j^*} : 𝒞.FullSubcategory ⥤ (𝒞.map R.jStar).FullSubcategory`. -/
@[expose]
noncomputable def restrictedJStar (𝒞 : ObjectProperty B) :
    𝒞.FullSubcategory ⥤ (𝒞.map R.jStar).FullSubcategory :=
  restrictFunctor R.jStar 𝒞

@[simp]
theorem restrictedJStar_obj_obj (𝒞 : ObjectProperty B) (X : 𝒞.FullSubcategory) :
    ((restrictedJStar R 𝒞).obj X).obj = R.jStar.obj X.obj := rfl

@[simp]
theorem restrictedJStar_map_hom (𝒞 : ObjectProperty B) {X₁ X₂ : 𝒞.FullSubcategory}
    (f : X₁ ⟶ X₂) :
    ((restrictedJStar R 𝒞).map f).hom = R.jStar.map f.hom := rfl

/-- Restricted open pushforward functor
`overline{j_*} : (𝒞.map R.jStar).FullSubcategory ⥤ 𝒞.FullSubcategory`. -/
@[expose]
noncomputable def restrictedJLowerStar (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass]
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) :
    (𝒞.map R.jStar).FullSubcategory ⥤ 𝒞.FullSubcategory :=
  restrictRightFunctor R.jStar R.jLowerStar 𝒞
    (fun _ hX ↦ jLowerStar_jStar_mem_of_wide R 𝒞 h𝒜' hX)

@[simp]
theorem restrictedJLowerStar_obj_obj (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass]
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞)
    (Y : (𝒞.map R.jStar).FullSubcategory) :
    ((restrictedJLowerStar R 𝒞 h𝒜').obj Y).obj = R.jLowerStar.obj Y.obj := rfl

@[simp]
theorem restrictedJLowerStar_map_hom (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass]
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞)
    {Y₁ Y₂ : (𝒞.map R.jStar).FullSubcategory} (g : Y₁ ⟶ Y₂) :
    ((restrictedJLowerStar R 𝒞 h𝒜').map g).hom = R.jLowerStar.map g.hom := rfl

/-- Step 1(a) of Theorem 3.8 (via Prop 3.6 and Lemma 3.7):
`restrictedIStar R 𝒞 ⊣ restrictedILowerStar R 𝒞 h𝒜'`. -/
noncomputable def restrictedAdjIStarILowerStar (𝒞 : ObjectProperty B)
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) :
    restrictedIStar R 𝒞 ⊣ restrictedILowerStar R 𝒞 h𝒜' :=
  R.adjIStarILowerStar.restrictFullyFaithful 𝒞.fullyFaithfulι (Functor.FullyFaithful.id A)
    (Iso.refl _) (Iso.refl _)

/-- Step 1(b) of Theorem 3.8 (via Prop 3.6 and Lemma 3.7):
`restrictedILowerStar R 𝒞 h𝒜' ⊣ restrictedIShriek R 𝒞`. -/
noncomputable def restrictedAdjILowerStarIShriek (𝒞 : ObjectProperty B)
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) :
    restrictedILowerStar R 𝒞 h𝒜' ⊣ restrictedIShriek R 𝒞 :=
  R.adjILowerStarIShriek.restrictFullyFaithful (Functor.FullyFaithful.id A) 𝒞.fullyFaithfulι
    (Iso.refl _) (Iso.refl _)

/-- Step 1(c) of Theorem 3.8 (via Prop 3.6 and Lemma 3.1):
`restrictedJShriek R 𝒞 h𝒜' ⊣ restrictedJStar R 𝒞`. -/
noncomputable def restrictedAdjJShriekJStar (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass]
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) :
    restrictedJShriek R 𝒞 h𝒜' ⊣ restrictedJStar R 𝒞 :=
  restrictAdjunctionDual_map R.adjJShriekJStar 𝒞
    (fun _ hX ↦ jShriek_jStar_mem_of_wide R 𝒞 h𝒜' hX)

/-- Step 1(d) of Theorem 3.8 (via Prop 3.6 and Lemma 3.1):
`restrictedJStar R 𝒞 ⊣ restrictedJLowerStar R 𝒞 h𝒜'`. -/
noncomputable def restrictedAdjJStarJLowerStar (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass]
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) :
    restrictedJStar R 𝒞 ⊣ restrictedJLowerStar R 𝒞 h𝒜' :=
  restrictAdjunction_map R.adjJStarJLowerStar 𝒞
    (fun _ hX ↦ jLowerStar_jStar_mem_of_wide R 𝒞 h𝒜' hX)

/-- Step 2 of Theorem 3.8: `restrictedILowerStar` is fully faithful. -/
instance instFaithfulRestrictedILowerStar (𝒞 : ObjectProperty B)
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) :
    (restrictedILowerStar R 𝒞 h𝒜').Faithful :=
  Functor.Faithful.of_comp_iso (𝒞.liftCompιIso R.iLowerStar (prop_of_map_top_le h𝒜'))

instance instFullRestrictedILowerStar (𝒞 : ObjectProperty B)
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) :
    (restrictedILowerStar R 𝒞 h𝒜').Full :=
  Functor.Full.of_comp_faithful_iso (𝒞.liftCompιIso R.iLowerStar (prop_of_map_top_le h𝒜'))

/-- Step 2 of Theorem 3.8: `restrictedJShriek` is fully faithful. -/
instance instFaithfulRestrictedJShriek (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass]
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) :
    (restrictedJShriek R 𝒞 h𝒜').Faithful :=
  Functor.Faithful.of_comp_iso (𝒞.liftCompιIso ((𝒞.map R.jStar).ι ⋙ R.jShriek) _)

instance instFullRestrictedJShriek (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass]
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) :
    (restrictedJShriek R 𝒞 h𝒜').Full :=
  Functor.Full.of_comp_faithful_iso (𝒞.liftCompιIso ((𝒞.map R.jStar).ι ⋙ R.jShriek) _)

/-- Step 2 of Theorem 3.8: `restrictedJLowerStar` is fully faithful. -/
instance instFaithfulRestrictedJLowerStar (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass]
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) :
    (restrictedJLowerStar R 𝒞 h𝒜').Faithful :=
  Functor.Faithful.of_comp_iso (𝒞.liftCompιIso ((𝒞.map R.jStar).ι ⋙ R.jLowerStar) _)

instance instFullRestrictedJLowerStar (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass]
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) :
    (restrictedJLowerStar R 𝒞 h𝒜').Full :=
  Functor.Full.of_comp_faithful_iso (𝒞.liftCompιIso ((𝒞.map R.jStar).ι ⋙ R.jLowerStar) _)

/-- Step 3 of Theorem 3.8: `(restrictedILowerStar R 𝒞 h𝒜').essImage X` coincides with
`IsZero ((restrictedJStar R 𝒞).obj X)` for every `X : 𝒞.FullSubcategory`. -/
theorem restricted_essImage_iLowerStar_iff_isZero_jStar (𝒞 : ObjectProperty B)
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) (X : 𝒞.FullSubcategory) :
    (restrictedILowerStar R 𝒞 h𝒜').essImage X ↔ IsZero ((restrictedJStar R 𝒞).obj X) := by
  constructor
  · rintro ⟨A₀, ⟨e⟩⟩
    have hZ : IsZero (R.jStar.obj X.obj) :=
      (R.essImage_iLowerStar_iff_isZero_jStar X.obj).mp ⟨A₀, ⟨𝒞.ι.mapIso e⟩⟩
    rw [IsZero.iff_id_eq_zero] at hZ ⊢
    apply ObjectProperty.hom_ext
    exact hZ
  · intro hZ
    have hZ' : IsZero (R.jStar.obj X.obj) := by
      rw [IsZero.iff_id_eq_zero] at hZ ⊢
      exact (𝒞.map R.jStar).ι.congr_map hZ
    obtain ⟨A₀, ⟨e⟩⟩ := (R.essImage_iLowerStar_iff_isZero_jStar X.obj).mpr hZ'
    exact ⟨A₀, ⟨𝒞.isoMk e⟩⟩

/-- **Theorem 3.8**: If `𝒞` is a wide subcategory of `B` containing `i_*(A)`, then restricting the
six functors of `R` yields a new abelian recollement
`(A, 𝒞.FullSubcategory, (𝒞.map R.jStar).FullSubcategory)`. -/
@[expose]
noncomputable def inducedRecollement (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass]
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) :
    @CategoryTheory.Abelian.Recollement A _ _ 𝒞.FullSubcategory _ _
      (𝒞.map R.jStar).FullSubcategory _
      (@ObjectProperty.instAbelianFullSubcategoryOfIsWeakSerreClass C _ _ (𝒞.map R.jStar)
        (isWeakSerreClass_map_jStar R 𝒞 h𝒜')) :=
  @CategoryTheory.Abelian.Recollement.mk A _ _ 𝒞.FullSubcategory _ _
    (𝒞.map R.jStar).FullSubcategory _
    (@ObjectProperty.instAbelianFullSubcategoryOfIsWeakSerreClass C _ _ (𝒞.map R.jStar)
      (isWeakSerreClass_map_jStar R 𝒞 h𝒜'))
    (restrictedIStar R 𝒞)
    (restrictedILowerStar R 𝒞 h𝒜')
    (restrictedIShriek R 𝒞)
    (restrictedJShriek R 𝒞 h𝒜')
    (restrictedJStar R 𝒞)
    (restrictedJLowerStar R 𝒞 h𝒜')
    (restrictedAdjIStarILowerStar R 𝒞 h𝒜')
    (restrictedAdjILowerStarIShriek R 𝒞 h𝒜')
    (restrictedAdjJShriekJStar R 𝒞 h𝒜')
    (restrictedAdjJStarJLowerStar R 𝒞 h𝒜')
    (instFullRestrictedILowerStar R 𝒞 h𝒜')
    (instFaithfulRestrictedILowerStar R 𝒞 h𝒜')
    (instFullRestrictedJShriek R 𝒞 h𝒜')
    (instFaithfulRestrictedJShriek R 𝒞 h𝒜')
    (instFullRestrictedJLowerStar R 𝒞 h𝒜')
    (instFaithfulRestrictedJLowerStar R 𝒞 h𝒜')
    (restricted_essImage_iLowerStar_iff_isZero_jStar R 𝒞 h𝒜')

@[simp]
theorem inducedRecollement_iStar (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass]
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) :
    @CategoryTheory.Abelian.Recollement.iStar A _ _ 𝒞.FullSubcategory _ _
      (𝒞.map R.jStar).FullSubcategory _
      (@ObjectProperty.instAbelianFullSubcategoryOfIsWeakSerreClass C _ _ (𝒞.map R.jStar)
        (isWeakSerreClass_map_jStar R 𝒞 h𝒜'))
      (inducedRecollement R 𝒞 h𝒜') = restrictedIStar R 𝒞 := rfl

@[simp]
theorem inducedRecollement_iLowerStar (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass]
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) :
    @CategoryTheory.Abelian.Recollement.iLowerStar A _ _ 𝒞.FullSubcategory _ _
      (𝒞.map R.jStar).FullSubcategory _
      (@ObjectProperty.instAbelianFullSubcategoryOfIsWeakSerreClass C _ _ (𝒞.map R.jStar)
        (isWeakSerreClass_map_jStar R 𝒞 h𝒜'))
      (inducedRecollement R 𝒞 h𝒜') = restrictedILowerStar R 𝒞 h𝒜' := rfl

@[simp]
theorem inducedRecollement_iShriek (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass]
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) :
    @CategoryTheory.Abelian.Recollement.iShriek A _ _ 𝒞.FullSubcategory _ _
      (𝒞.map R.jStar).FullSubcategory _
      (@ObjectProperty.instAbelianFullSubcategoryOfIsWeakSerreClass C _ _ (𝒞.map R.jStar)
        (isWeakSerreClass_map_jStar R 𝒞 h𝒜'))
      (inducedRecollement R 𝒞 h𝒜') = restrictedIShriek R 𝒞 := rfl

@[simp]
theorem inducedRecollement_jShriek (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass]
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) :
    @CategoryTheory.Abelian.Recollement.jShriek A _ _ 𝒞.FullSubcategory _ _
      (𝒞.map R.jStar).FullSubcategory _
      (@ObjectProperty.instAbelianFullSubcategoryOfIsWeakSerreClass C _ _ (𝒞.map R.jStar)
        (isWeakSerreClass_map_jStar R 𝒞 h𝒜'))
      (inducedRecollement R 𝒞 h𝒜') = restrictedJShriek R 𝒞 h𝒜' := rfl

@[simp]
theorem inducedRecollement_jStar (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass]
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) :
    @CategoryTheory.Abelian.Recollement.jStar A _ _ 𝒞.FullSubcategory _ _
      (𝒞.map R.jStar).FullSubcategory _
      (@ObjectProperty.instAbelianFullSubcategoryOfIsWeakSerreClass C _ _ (𝒞.map R.jStar)
        (isWeakSerreClass_map_jStar R 𝒞 h𝒜'))
      (inducedRecollement R 𝒞 h𝒜') = restrictedJStar R 𝒞 := rfl

@[simp]
theorem inducedRecollement_jLowerStar (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass]
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) :
    @CategoryTheory.Abelian.Recollement.jLowerStar A _ _ 𝒞.FullSubcategory _ _
      (𝒞.map R.jStar).FullSubcategory _
      (@ObjectProperty.instAbelianFullSubcategoryOfIsWeakSerreClass C _ _ (𝒞.map R.jStar)
        (isWeakSerreClass_map_jStar R 𝒞 h𝒜'))
      (inducedRecollement R 𝒞 h𝒜') = restrictedJLowerStar R 𝒞 h𝒜' := rfl

/-- **Theorem 1.2**: If `𝒞` is a wide subcategory of `B` satisfying `i_*(A) ≤ 𝒞`, then `𝒞.map j^*`
is wide and there exists an induced abelian recollement on `(A, 𝒞.FullSubcategory,
(𝒞.map R.jStar).FullSubcategory)` whose six functors are the restrictions of `R`'s six functors. -/
theorem theorem12 (𝒞 : ObjectProperty B) [𝒞.IsWeakSerreClass]
    (h𝒜' : (⊤ : ObjectProperty A).map R.iLowerStar ≤ 𝒞) :
    ∃ hJ : (𝒞.map R.jStar).IsWeakSerreClass,
      let _ := hJ
      ∃ R' : CategoryTheory.Abelian.Recollement A 𝒞.FullSubcategory
          (𝒞.map R.jStar).FullSubcategory,
        R'.iStar = restrictedIStar R 𝒞 ∧
        R'.iLowerStar = restrictedILowerStar R 𝒞 h𝒜' ∧
        R'.iShriek = restrictedIShriek R 𝒞 ∧
        R'.jShriek = restrictedJShriek R 𝒞 h𝒜' ∧
        R'.jStar = restrictedJStar R 𝒞 ∧
        R'.jLowerStar = restrictedJLowerStar R 𝒞 h𝒜' := by
  let _ : (𝒞.map R.jStar).IsWeakSerreClass := isWeakSerreClass_map_jStar R 𝒞 h𝒜'
  exact ⟨‹_›, inducedRecollement R 𝒞 h𝒜', rfl, rfl, rfl, rfl, rfl, rfl⟩

end InducedRecollement

end Papers.arxiv_1801_04410
