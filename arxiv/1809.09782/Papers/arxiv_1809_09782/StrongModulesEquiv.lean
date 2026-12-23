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

public import Papers.arxiv_1809_09782.TensoredStrongEquiv

/-!
# Strong `V`-Modules and Tensored `V`-Categories (Sections 4.2–4.3 & Theorem 1.5)

This file formalizes Sections 4.2–4.3 and Theorem 1.5 of Morrison–Penneys–Plavnik
(`arXiv:1809.09782v1`):
- `underlyingAdjOfVRepVAdj`, `vhatLeftFunctor`, `vhatLeftAdj`, and Lemma 4.7
  (`vhatOplaxRightModuleEquiv`): the right `V`-module structure on `V̂^V ≌ V` is `u ◁ v = u ⊗ v`.
- Proposition 4.8 (`prop:AlphaIsInvertible`, `oplaxAssoc_comp_laxitor_leftVAdj`,
  `laxitor_leftVAdj_comp_oplaxAssoc`, `oplaxRightModuleOfAdj_isStrong_of_tensored`): for a tensored
  `V`-category `C`, `α_{a,u,v} = (μ^{L^a}_{u,v})⁻¹`, so `C^V` is a strong right `V`-module.
- Lemma 4.9 (`leftVFunctorOfStrong`, `leftVFunctorOfStrongForgetIso`): for a strong right
  `V`-module `M` with right adjoints `R_a`, each `L_a = a ◁ -` lifts to a `V`-functor
  `L^a : V̂ → EnrichedOfOplax V M`.
- Proposition 4.10 (`prop:LaTensored`, `laxitor_leftVFunctorOfStrong_eq_inv_oplaxAssoc`):
  `μ^{L^a}_{u,v} = α_{a,u,v}⁻¹`, so `L^a` is tensored.
- Corollary 4.11 (`cor:AlphaInvertibleImpliesCTensored`, `vAdjunctionOfStrong`,
  `enrichedOfOplax_isTensored_of_isStrong`): `L^a ⊣_V R^a`, so `EnrichedOfOplax V M` is tensored.
- Theorem 1.5 (`thm:StrongVMod`, `strongVModCorrespondence`): bijective correspondence between
  equivalence classes of tensored `V`-categories and equivalence classes of strong right
  `V`-modules whose action functors `m ◁ -` admit right adjoints.
-/

namespace Papers.arxiv_1809_09782

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.EnrichedCategory
open CategoryTheory.MonoidalClosed OplaxRightModule

universe vV uV uC uD uM

public section

/-! ### Part 1: Section 4.2 — `V`-adjunctions to strong `V`-modules -/

section Section42

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [MonoidalClosed V]

attribute [local instance] MonoidalClosed.enrichedCategorySelf

/-- Auxiliary lemma: `uncurry' (eId V x) = 𝟙 x`. -/
@[simp]
lemma uncurry'_eId (x : V) : uncurry' (eId V x) = 𝟙 x := by
  simp [MonoidalClosed.enrichedCategorySelf_id, MonoidalClosed.uncurry']

/-- Auxiliary lemma: `curry' (𝟙 x) = eId V x`. -/
lemma curry'_id_eq_eId (x : V) : curry' (𝟙 x) = eId V x := by
  rw [MonoidalClosed.enrichedCategorySelf_id, curry'_id]

/-- Auxiliary lemma: `uncurry (uncurry' f) = (α_ u v (𝟙_ V)).inv ≫ ...` simplified via `curry`. -/
lemma uncurry_uncurry' {u v w : V} (f : 𝟙_ V ⟶ (ihom v).obj ((ihom u).obj w)) :
    uncurry (uncurry' f) =
      u ◁ (ρ_ v).inv ≫ uncurry (uncurry f) := by
  simp only [MonoidalClosed.uncurry', uncurry_natural_left]

/-- Auxiliary lemma: `uncurry ((ihom.coev u).app v) = 𝟙 (u ⊗ v)`. -/
@[simp]
lemma uncurry_ihom_coev (u v : V) : uncurry ((ihom.coev u).app v) = 𝟙 (u ⊗ v) :=
  (ihom.adjunction u).left_triangle_components v

/-- Auxiliary lemma: `uncurry (f ≫ ePostComp u g) = uncurry f ≫ uncurry' g` in `V̂`. -/
lemma uncurry_comp_ePostComp_vhat {x u v w : V}
    (f : x ⟶ (ihom u).obj v) (g : 𝟙_ V ⟶ (ihom v).obj w) :
    uncurry (f ≫ ePostComp (V := V) u g) = uncurry f ≫ uncurry' g := by
  simp only [ePostComp, MonoidalClosed.enrichedCategorySelf_comp,
    MonoidalClosed.enrichedCategorySelf_hom]
  rw [rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc, uncurry_natural_left,
    uncurry_tensor_monoidalClosed_comp]
  rw [MonoidalClosed.uncurry']
  have h2 : u ◁ (ρ_ x).inv ≫ (α_ u x (𝟙_ V)).inv ≫ uncurry f ▷ 𝟙_ V ≫ (ρ_ v).hom = uncurry f := by
    rw [rightUnitor_naturality, ← Category.assoc, ← Category.assoc]
    have hcoh : u ◁ (ρ_ x).inv ≫ (α_ u x (𝟙_ V)).inv ≫ (ρ_ (u ⊗ x)).hom = 𝟙 (u ⊗ x) := by
      monoidal
    rw [Category.assoc, Category.assoc, reassoc_of% hcoh]
  calc u ◁ (ρ_ x).inv ≫ (α_ u x (𝟙_ V)).inv ≫ uncurry f ▷ 𝟙_ V ≫ uncurry g
      = (u ◁ (ρ_ x).inv ≫ (α_ u x (𝟙_ V)).inv ≫ uncurry f ▷ 𝟙_ V ≫ (ρ_ v).hom) ≫
          (ρ_ v).inv ≫ uncurry g := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = uncurry f ≫ (ρ_ v).inv ≫ uncurry g := by rw [h2]

/-- Auxiliary lemma: `uncurry (f ≫ ePreComp g w) = uncurry' g ▷ x ≫ uncurry f` in `V̂`. -/
lemma uncurry_comp_ePreComp_vhat {x u v w : V}
    (g : 𝟙_ V ⟶ (ihom u).obj v) (f : x ⟶ (ihom v).obj w) :
    uncurry (f ≫ ePreComp (V := V) g w) = uncurry' g ▷ x ≫ uncurry f := by
  simp only [ePreComp, MonoidalClosed.enrichedCategorySelf_comp,
    MonoidalClosed.enrichedCategorySelf_hom]
  rw [leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc, uncurry_natural_left,
    uncurry_tensor_monoidalClosed_comp]
  rw [MonoidalClosed.uncurry']
  have hcoh : u ◁ (λ_ x).inv ≫ (α_ u (𝟙_ V) x).inv = (ρ_ u).inv ▷ x := by monoidal
  rw [reassoc_of% hcoh, ← comp_whiskerRight_assoc]

/-- Direct construction of the underlying adjunction
`(vhatForgetEquiv V).inverse ⋙ L.forget ⊣ repFunctor V C a` from a `V`-adjunction
`vadj : VAdjunction L (vRepFunctor V C a)`. -/
@[expose]
def underlyingAdjOfVRepVAdj {C : Type uC} [EnrichedCategory V C] {a : C}
    {L : EnrichedFunctor V V C} (vadj : VAdjunction L (vRepFunctor V C a)) :
    (vhatForgetEquiv V).inverse ⋙ L.forget ⊣ repFunctor V C a :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun v b =>
        { toFun := fun f =>
            uncurry' (ForgetEnrichment.homTo V f ≫ (vadj.homIso v (ForgetEnrichment.to V b)).hom)
          invFun := fun g =>
            ForgetEnrichment.homOf V
              (curry' g ≫ (vadj.homIso v (ForgetEnrichment.to V b)).inv)
          left_inv := fun f => by
            apply forgetEnrichment_hom_ext (V := V)
            let f' : 𝟙_ V ⟶ (L.obj v ⟶[V] ForgetEnrichment.to V b) := ForgetEnrichment.homTo V f
            -- Unfold currying and `ForgetEnrichment` hom definition.
            change curry' (uncurry' (f' ≫ (vadj.homIso v (ForgetEnrichment.to V b)).hom)) ≫
              (vadj.homIso v (ForgetEnrichment.to V b)).inv = f'
            rw [curry'_uncurry', Category.assoc, Iso.hom_inv_id, Category.comp_id]
          right_inv := fun g => by
            let g' : 𝟙_ V ⟶ (ihom v).obj ((vRepFunctor V C a).obj (ForgetEnrichment.to V b)) :=
              curry' g
            -- Unfold currying and `ForgetEnrichment` hom definition.
            change uncurry' ((g' ≫ (vadj.homIso v (ForgetEnrichment.to V b)).inv) ≫
              (vadj.homIso v (ForgetEnrichment.to V b)).hom) = g
            rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
            exact uncurry'_curry' g }
      homEquiv_naturality_left_symm := fun {v₁ v₂ b} f g => by
        apply forgetEnrichment_hom_ext (V := V)
        let g' : v₂ ⟶ (vRepFunctor V C a).obj (ForgetEnrichment.to V b) := g
        -- Unfold currying and `ForgetEnrichment` hom definition.
        change curry' (f ≫ g') ≫ (vadj.homIso v₁ (ForgetEnrichment.to V b)).inv =
          ((λ_ (𝟙_ V)).inv ≫
            ((curry' f ≫ L.map v₁ v₂) ⊗ₘ
              (curry' g' ≫ (vadj.homIso v₂ (ForgetEnrichment.to V b)).inv))) ≫
            eComp V (L.obj v₁) (L.obj v₂) (ForgetEnrichment.to V b)
        rw [Category.assoc, ← tensorHom_comp_tensorHom_assoc,
          ← vadj.naturality_left v₁ v₂ (ForgetEnrichment.to V b)]
        rw [← Category.assoc, ← Category.assoc]
        congr 1
        rw [Category.assoc, MonoidalClosed.enrichedCategorySelf_comp, curry'_comp]
      homEquiv_naturality_right := fun {v b₁ b₂} f g => by
        let f' : 𝟙_ V ⟶ (L.obj v ⟶[V] ForgetEnrichment.to V b₁) := ForgetEnrichment.homTo V f
        let g' : 𝟙_ V ⟶ (ForgetEnrichment.to V b₁ ⟶[V] ForgetEnrichment.to V b₂) :=
          ForgetEnrichment.homTo V g
        let pg : (vRepFunctor V C a).obj (ForgetEnrichment.to V b₁) ⟶
            (vRepFunctor V C a).obj (ForgetEnrichment.to V b₂) := ePostComp (V := V) a g'
        have hcomp : (ForgetEnrichment.homTo V (f ≫ g) :
            𝟙_ V ⟶ (L.obj v ⟶[V] ForgetEnrichment.to V b₂)) =
            (λ_ (𝟙_ V)).inv ≫ (f' ⊗ₘ g') ≫
              eComp V (L.obj v) (ForgetEnrichment.to V b₁) (ForgetEnrichment.to V b₂) := by
          have hc := ForgetEnrichment.homTo_comp V f g
          exact hc.trans (Category.assoc _ _ _)
        change uncurry' ((ForgetEnrichment.homTo V (f ≫ g) : -- unfold currying/`ForgetEnrichment`
              𝟙_ V ⟶ (L.obj v ⟶[V] ForgetEnrichment.to V b₂)) ≫
            (vadj.homIso v (ForgetEnrichment.to V b₂)).hom) =
          uncurry' (f' ≫ (vadj.homIso v (ForgetEnrichment.to V b₁)).hom) ≫ pg
        rw [hcomp, Category.assoc, Category.assoc,
          vadj.naturality_right v (ForgetEnrichment.to V b₁) (ForgetEnrichment.to V b₂),
          tensorHom_comp_tensorHom_assoc]
        have hcur := curry'_comp
          (uncurry' (f' ≫ (vadj.homIso v (ForgetEnrichment.to V b₁)).hom)) pg
        have hg : curry' pg =
            g' ≫ (vRepFunctor V C a).map
              (ForgetEnrichment.to V b₁) (ForgetEnrichment.to V b₂) := by
          apply uncurry'_injective
          rw [uncurry'_curry']
          -- Unfold `ePostComp`/`ePreComp` enriched composition.
          change ePostComp (V := V) a g' = uncurry' (g' ≫ curry (eComp V a _ _))
          simp only [ePostComp, MonoidalClosed.uncurry', uncurry_natural_left, uncurry_curry]
        rw [curry'_uncurry', hg] at hcur
        rw [MonoidalClosed.enrichedCategorySelf_comp, ← hcur, uncurry'_curry'] }

/-- Explicit formula for the unit of `underlyingAdjOfVRepVAdj`:
`adjUnit (underlyingAdjOfVRepVAdj vadj) v = uncurry' (vadj.unitApp v)`. -/
lemma adjUnit_underlyingAdjOfVRepVAdj {C : Type uC} [EnrichedCategory V C] {a : C}
    {L : EnrichedFunctor V V C} (vadj : VAdjunction L (vRepFunctor V C a)) (v : V) :
    ((underlyingAdjOfVRepVAdj vadj).unit.app v : v ⟶ (a ⟶[V] L.obj v)) =
      uncurry' (vadj.unitApp v) := by
  -- Unfold currying and `ForgetEnrichment` hom definition.
  change uncurry' (ForgetEnrichment.homTo V (𝟙 (ForgetEnrichment.of V (L.obj v))) ≫
      (vadj.homIso v (L.obj v)).hom) = uncurry' (eId V (L.obj v) ≫ (vadj.homIso v (L.obj v)).hom)
  rw [ForgetEnrichment.homTo_id]; rfl

/-- Canonical left adjoint functor `v ↦ of (u ⊗ v)` for `V̂`. -/
@[expose]
def vhatLeftFunctor (V : Type uV) [Category.{vV} V] [MonoidalCategory V] [MonoidalClosed V]
    (u : V) : V ⥤ ForgetEnrichment V V :=
  (vhatForgetEquiv V).inverse ⋙ (tensorLeftVFunctor V u).forget

/-- Canonical left adjunction `vhatLeftFunctor V u ⊣ repFunctor V V u` on `V̂`. -/
@[expose]
def vhatLeftAdj (V : Type uV) [Category.{vV} V] [MonoidalCategory V] [MonoidalClosed V] (u : V) :
    vhatLeftFunctor V u ⊣ repFunctor V V u :=
  underlyingAdjOfVRepVAdj (tensorLeftVAdj V u)

/-- Explicit formula for the unit of `vhatLeftAdj`: `η^{V̂}_{u,v} = (ihom.coev u).app v`. -/
lemma adjUnit_vhatLeftAdj (u v : V) :
    adjUnit (vhatLeftAdj V) u v = (ihom.coev u).app v := by
  apply uncurry_injective
  -- Unfold `MonoidalClosed` self-enriched composition.
  change uncurry ((underlyingAdjOfVRepVAdj (tensorLeftVAdj V u)).unit.app v) =
    uncurry ((ihom.coev u).app v)
  rw [adjUnit_underlyingAdjOfVRepVAdj, VAdjunction.unitApp]
  change uncurry (uncurry' (MonoidalClosed.id (u ⊗ v) ≫ -- unfold `MonoidalClosed` self-enrichment
      curry (curry ((α_ u v _).inv ≫ (ihom.ev (u ⊗ v)).app (u ⊗ v))))) =
    uncurry ((ihom.coev u).app v)
  rw [uncurry_ihom_coev, uncurry_uncurry', uncurry_natural_left, uncurry_natural_left,
    uncurry_curry, uncurry_curry]
  rw [associator_inv_naturality_right_assoc, ← uncurry_eq, uncurry_monoidalClosed_id]
  monoidal

/-- Explicit formula for `adjMate (vhatLeftAdj V)`: `adjMate f = curry (uncurry' (homTo f))`. -/
lemma adjMate_vhatLeftAdj {u v : V} {w : ForgetEnrichment V V}
    (f : (vhatLeftFunctor V u).obj v ⟶ w) :
    adjMate (vhatLeftAdj V) (a := u) (b := w) f =
      curry (uncurry' (ForgetEnrichment.homTo V f)) := by
  let f' : ForgetEnrichment.of V (u ⊗ v) ⟶ w := f
  apply uncurry_injective
  have hf : adjMate (vhatLeftAdj V) (a := u) (b := w) f =
      adjUnit (vhatLeftAdj V) u v ≫ ePostComp (V := V) u (ForgetEnrichment.homTo V f') :=
    adjMate_eq (vhatLeftAdj V) f
  change uncurry (adjMate (vhatLeftAdj V) (a := u) (b := w) f) = -- unfold adjunction mate/unit
    uncurry (curry (uncurry' (ForgetEnrichment.homTo V f')))
  rw [hf, uncurry_curry, adjUnit_vhatLeftAdj]
  -- Unfold `ePostComp`/`ePreComp` enriched composition.
  change uncurry ((ihom.coev u).app v ≫ ePostComp (V := V) u (ForgetEnrichment.homTo V f')) = _
  rw [uncurry_comp_ePostComp_vhat, uncurry_ihom_coev]
  exact Category.id_comp _

/-- Explicit formula for `adjMateSymm (vhatLeftAdj V)`:
`uncurry' (homTo (adjMateSymm g)) = uncurry g`. -/
lemma uncurry'_homTo_adjMateSymm_vhatLeftAdj {u v : V} {w : ForgetEnrichment V V}
    (g : v ⟶ (ihom u).obj (ForgetEnrichment.to V w)) :
    uncurry' (X := u ⊗ v) (ForgetEnrichment.homTo V
        (adjMateSymm (vhatLeftAdj V) (a := u) (b := w) g)) =
      uncurry g := by
  apply curry_injective
  rw [curry_uncurry]
  let k : (vhatLeftFunctor V u).obj v ⟶ w := adjMateSymm (vhatLeftAdj V) (a := u) (b := w) g
  have h1 : adjMate (vhatLeftAdj V) (a := u) (b := w) k =
      curry (uncurry' (X := u ⊗ v) (ForgetEnrichment.homTo V k)) := adjMate_vhatLeftAdj k
  have h2 : adjMate (vhatLeftAdj V) (a := u) (b := w) k = g := adjMate_adjMateSymm (vhatLeftAdj V) g
  exact h1.symm.trans h2

/-- Lemma 4.7: Under the identification `V̂^V ≌ V` of Example 2.11, the right `V`-module structure
on `V̂^V` induced by `(u ⊗ -) ⊣_V V̂(u → -)` is equivalent to `selfOplaxRightModule V`
(`u ◁ v = u ⊗ v`). -/
def vhatOplaxRightModuleEquiv (V : Type uV) [Category.{vV} V] [MonoidalCategory V]
    [MonoidalClosed V] :
    @OplaxModuleEquivalence V _ _ (ForgetEnrichment V V) _
      (oplaxRightModuleOfAdj (vhatLeftFunctor V) (vhatLeftAdj V))
      V _ (selfOplaxRightModule V) := by
  letI instVhat := oplaxRightModuleOfAdj (vhatLeftFunctor V) (vhatLeftAdj V)
  letI instSelf := selfOplaxRightModule V
  refine
    { functor :=
        { toFunctor := (vhatForgetEquiv V).functor
          laxitor := fun _ _ => 𝟙 _
          laxitor_natural_left := ?_
          laxitor_natural_right := ?_
          laxitor_assoc := ?_
          laxitor_unit := ?_ }
      isStrong := fun _ _ => by change IsIso (𝟙 _); infer_instance
      isEquiv := (vhatForgetEquiv V).isEquivalence_functor }
  · intro m₁ m₂ f v
    let m₁' := ForgetEnrichment.to V m₁
    let m₂' := ForgetEnrichment.to V m₂
    have hm := uncurry'_homTo_adjMateSymm_vhatLeftAdj (u := m₁') (v := v)
      (w := (vhatLeftFunctor V m₂').obj v)
      (adjUnit (vhatLeftAdj V) m₂' v ≫
        ePreComp (V := V) (ForgetEnrichment.homTo V f) (m₂' ⊗ v))
    have hrhs : uncurry (adjUnit (vhatLeftAdj V) m₂' v ≫
        ePreComp (V := V) (ForgetEnrichment.homTo V f) (m₂' ⊗ v)) =
        uncurry' (ForgetEnrichment.homTo V f) ▷ v := by
      have hpre := uncurry_comp_ePreComp_vhat (ForgetEnrichment.homTo V f)
        (adjUnit (vhatLeftAdj V) m₂' v : v ⟶ (ihom m₂').obj (m₂' ⊗ v))
      have hu : uncurry (adjUnit (vhatLeftAdj V) m₂' v : v ⟶ (ihom m₂').obj (m₂' ⊗ v)) =
          𝟙 (m₂' ⊗ v) :=
        (congrArg uncurry (adjUnit_vhatLeftAdj m₂' v)).trans (uncurry_ihom_coev m₂' v)
      exact hpre.trans ((congrArg (uncurry' (ForgetEnrichment.homTo V f) ▷ v ≫ ·) hu).trans
        (Category.comp_id _))
    change uncurry' (ForgetEnrichment.homTo V f) ▷ v ≫ 𝟙 _ = -- unfold currying/`ForgetEnrichment`
      𝟙 _ ≫ uncurry' (X := m₁' ⊗ v) (ForgetEnrichment.homTo V
        (adjMateSymm (vhatLeftAdj V) (a := m₁') (b := (vhatLeftFunctor V m₂').obj v)
          (adjUnit (vhatLeftAdj V) m₂' v ≫
            ePreComp (V := V) (ForgetEnrichment.homTo V f) (m₂' ⊗ v))))
    exact (Category.comp_id _).trans
      ((hm.trans hrhs).symm.trans (Category.id_comp _).symm)
  · intro m v₁ v₂ g
    change ForgetEnrichment.to V m ◁ g ≫ 𝟙 _ = -- unfold currying/`ForgetEnrichment`
      𝟙 _ ≫ uncurry' (ForgetEnrichment.homTo V
        ((vhatLeftFunctor V (ForgetEnrichment.to V m)).map g))
    rw [Category.comp_id, Category.id_comp]
    change ForgetEnrichment.to V m ◁ g = -- unfold currying/`ForgetEnrichment`
      uncurry' (curry' g ≫ curry ((α_ (ForgetEnrichment.to V m) v₁ _).hom ≫
        ForgetEnrichment.to V m ◁ (ihom.ev v₁).app v₂))
    rw [MonoidalClosed.uncurry', uncurry_natural_left, uncurry_curry]
    rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, ← uncurry_eq,
      MonoidalClosed.curry', uncurry_curry]
    monoidal
  · intro m u v
    let m' := ForgetEnrichment.to V m
    have hm := uncurry'_homTo_adjMateSymm_vhatLeftAdj (u := m') (v := u ⊗ v)
      (w := ForgetEnrichment.of V ((m' ⊗ u) ⊗ v))
      (((adjUnit (vhatLeftAdj V) m' u : u ⟶ (ihom m').obj (m' ⊗ u)) ⊗ₘ
        (adjUnit (vhatLeftAdj V) (m' ⊗ u) v : v ⟶ (ihom (m' ⊗ u)).obj ((m' ⊗ u) ⊗ v))) ≫
        MonoidalClosed.comp m' (m' ⊗ u) ((m' ⊗ u) ⊗ v))
    have hlhs : uncurry (((adjUnit (vhatLeftAdj V) m' u : u ⟶ (ihom m').obj (m' ⊗ u)) ⊗ₘ
        (adjUnit (vhatLeftAdj V) (m' ⊗ u) v : v ⟶ (ihom (m' ⊗ u)).obj ((m' ⊗ u) ⊗ v))) ≫
        MonoidalClosed.comp m' (m' ⊗ u) ((m' ⊗ u) ⊗ v)) = (α_ m' u v).inv := by
      have hu : (adjUnit (vhatLeftAdj V) m' u : u ⟶ (ihom m').obj (m' ⊗ u)) =
          (ihom.coev m').app u := adjUnit_vhatLeftAdj m' u
      have hv : (adjUnit (vhatLeftAdj V) (m' ⊗ u) v :
          v ⟶ (ihom (m' ⊗ u)).obj ((m' ⊗ u) ⊗ v)) = (ihom.coev (m' ⊗ u)).app v :=
        adjUnit_vhatLeftAdj (m' ⊗ u) v
      have heq : (((adjUnit (vhatLeftAdj V) m' u : u ⟶ (ihom m').obj (m' ⊗ u)) ⊗ₘ
            (adjUnit (vhatLeftAdj V) (m' ⊗ u) v : v ⟶ (ihom (m' ⊗ u)).obj ((m' ⊗ u) ⊗ v))) ≫
            MonoidalClosed.comp m' (m' ⊗ u) ((m' ⊗ u) ⊗ v)) =
          ((((ihom.coev m').app u : u ⟶ (ihom m').obj (m' ⊗ u)) ⊗ₘ
            ((ihom.coev (m' ⊗ u)).app v : v ⟶ (ihom (m' ⊗ u)).obj ((m' ⊗ u) ⊗ v))) ≫
            MonoidalClosed.comp m' (m' ⊗ u) ((m' ⊗ u) ⊗ v)) := by
        rw [hu, hv]; rfl
      have hcomp : uncurry
            ((((ihom.coev m').app u : u ⟶ (ihom m').obj (m' ⊗ u)) ⊗ₘ
              ((ihom.coev (m' ⊗ u)).app v : v ⟶ (ihom (m' ⊗ u)).obj ((m' ⊗ u) ⊗ v))) ≫
              MonoidalClosed.comp m' (m' ⊗ u) ((m' ⊗ u) ⊗ v)) =
          (α_ m' u v).inv ≫ uncurry ((ihom.coev m').app u) ▷ v ≫
            uncurry ((ihom.coev (m' ⊗ u)).app v) :=
        uncurry_tensor_monoidalClosed_comp
          ((ihom.coev m').app u : u ⟶ (ihom m').obj (m' ⊗ u))
          ((ihom.coev (m' ⊗ u)).app v : v ⟶ (ihom (m' ⊗ u)).obj ((m' ⊗ u) ⊗ v))
      have h1 : uncurry ((ihom.coev m').app u : u ⟶ (ihom m').obj (m' ⊗ u)) = 𝟙 (m' ⊗ u) :=
        uncurry_ihom_coev m' u
      have h2 : uncurry ((ihom.coev (m' ⊗ u)).app v :
          v ⟶ (ihom (m' ⊗ u)).obj ((m' ⊗ u) ⊗ v)) = 𝟙 ((m' ⊗ u) ⊗ v) :=
        uncurry_ihom_coev (m' ⊗ u) v
      exact (congrArg uncurry heq).trans (hcomp.trans (by
        rw [h1, h2]
        -- Unfold definitional equality for rewriting.
        change (α_ m' u v).inv ≫ 𝟙 (m' ⊗ u) ▷ v ≫ 𝟙 ((m' ⊗ u) ⊗ v) = (α_ m' u v).inv
        rw [id_whiskerRight, Category.comp_id, Category.comp_id]))
    have hrhs : (α_ m' u v).inv ≫ 𝟙 (m' ⊗ u) ▷ v ≫ 𝟙 ((m' ⊗ u) ⊗ v) = (α_ m' u v).inv := by
      rw [id_whiskerRight, Category.comp_id, Category.comp_id]
    -- Unfold enriched adjunction mate/unit definition.
    change 𝟙 _ ≫ uncurry' (X := m' ⊗ (u ⊗ v)) (ForgetEnrichment.homTo V
        (adjMateSymm (vhatLeftAdj V) (a := m') (b := ForgetEnrichment.of V ((m' ⊗ u) ⊗ v))
          (((adjUnit (vhatLeftAdj V) m' u : u ⟶ (ihom m').obj (m' ⊗ u)) ⊗ₘ
            (adjUnit (vhatLeftAdj V) (m' ⊗ u) v : v ⟶ (ihom (m' ⊗ u)).obj ((m' ⊗ u) ⊗ v))) ≫
            MonoidalClosed.comp m' (m' ⊗ u) ((m' ⊗ u) ⊗ v)))) =
      (α_ m' u v).inv ≫ 𝟙 _ ▷ v ≫ 𝟙 _
    exact (Category.id_comp _).trans (hm.trans (hlhs.trans hrhs.symm))
  · intro m
    let m' := ForgetEnrichment.to V m
    have hm := uncurry'_homTo_adjMateSymm_vhatLeftAdj (u := m') (v := 𝟙_ V) (w := m)
      (MonoidalClosed.id m')
    change 𝟙 _ ≫ uncurry' (X := m' ⊗ 𝟙_ V) (ForgetEnrichment.homTo V -- unfold adjunction mate/unit
        (adjMateSymm (vhatLeftAdj V) (a := m') (b := m) (MonoidalClosed.id m'))) =
      (ρ_ m').hom
    exact (Category.id_comp _).trans (hm.trans (uncurry_monoidalClosed_id m'))

/-- Key helper for Proposition 4.8: for `vadj : VAdjunction L (vRepFunctor V C a)`,
`uncurry (f ≫ (vadj.homIso u b).hom) = ((underlyingAdjOfVRepVAdj vadj).unit.app u ⊗ₘ f) ≫ eComp`. -/
lemma uncurry_comp_vadj_hom {C : Type uC} [EnrichedCategory V C] {a : C}
    {L : EnrichedFunctor V V C} (vadj : VAdjunction L (vRepFunctor V C a))
    (u : V) (b : C) {v : V} (f : v ⟶ (L.obj u ⟶[V] b)) :
    uncurry (f ≫ (vadj.homIso u b).hom) =
      (((underlyingAdjOfVRepVAdj vadj).unit.app u : u ⟶ (a ⟶[V] L.obj u)) ⊗ₘ f) ≫
        eComp V a (L.obj u) b := by
  rw [vadj.homIso_hom_eq u b, ← Category.assoc]
  have hpre := uncurry_comp_ePreComp_vhat (vadj.unitApp u) (f ≫ curry (eComp V a (L.obj u) b))
  refine hpre.trans ?_
  have hcur : uncurry (f ≫ curry (eComp V a (L.obj u) b)) =
      (a ⟶[V] L.obj u) ◁ f ≫ eComp V a (L.obj u) b := by
    rw [uncurry_natural_left, uncurry_curry]
  have hten : ((uncurry' (vadj.unitApp u) : u ⟶ (a ⟶[V] L.obj u)) ▷ v) ≫
        (a ⟶[V] L.obj u) ◁ f =
      (uncurry' (vadj.unitApp u) : u ⟶ (a ⟶[V] L.obj u)) ⊗ₘ f :=
    (tensorHom_def _ _).symm
  have hu : (underlyingAdjOfVRepVAdj vadj).unit.app u =
      (uncurry' (vadj.unitApp u) : u ⟶ (a ⟶[V] L.obj u)) :=
    adjUnit_underlyingAdjOfVRepVAdj vadj u
  refine (congrArg (uncurry' (vadj.unitApp u) ▷ v ≫ ·) hcur).trans ?_
  change ((uncurry' (vadj.unitApp u) : u ⟶ (a ⟶[V] L.obj u)) ▷ v) ≫ -- unfold adjunction mate/unit
      (a ⟶[V] L.obj u) ◁ f ≫ eComp V a (L.obj u) b = _
  rw [← Category.assoc, hten, hu]; rfl

/-- Proposition 4.8 (`prop:AlphaIsInvertible`), part 1: For a tensored `V`-category `C` with
chosen left `V`-adjoints `L^a ⊣_V R^a` and induced underlying left adjoints `L_C a ⊣ R_a`,
`α_{a,u,v} ≫ μ^{L^a}_{u,v} = 𝟙`. -/
lemma oplaxAssoc_comp_laxitor_leftVAdj {C : Type uC} [EnrichedCategory V C]
    (LV : C → EnrichedFunctor V V C)
    (vadj : ∀ a : C, VAdjunction (LV a) (vRepFunctor V C a))
    (a : C) (u v : V) :
    let L_C := fun x : C => (vhatForgetEquiv V).inverse ⋙ (LV x).forget
    let adj_C := fun x : C => underlyingAdjOfVRepVAdj (vadj x)
    @oplaxAssoc V _ _ (ForgetEnrichment V C) _ (oplaxRightModuleOfAdj L_C adj_C)
        (ForgetEnrichment.of V a) u v ≫
      enrichedLaxitor (vhatLeftFunctor V) (vhatLeftAdj V) L_C adj_C (LV a)
        (ForgetEnrichment.of V u) v =
      𝟙 ((L_C a).obj (u ⊗ v)) := by
  let L_C := fun x : C => (vhatForgetEquiv V).inverse ⋙ (LV x).forget
  let adj_C := fun x : C => underlyingAdjOfVRepVAdj (vadj x)
  let eqv (b : ForgetEnrichment V C) :
      ((L_C ((LV a).obj u)).obj v ⟶ b) ≃ ((L_C a).obj (u ⊗ v) ⟶ b) :=
    { toFun := fun f =>
        adjMateSymm adj_C (a := a) (b := b) (v := u ⊗ v)
          (uncurry (adjMate adj_C (a := (LV a).obj u) (b := b) f ≫
            ((vadj a).homIso u (ForgetEnrichment.to V b)).hom))
      invFun := fun g =>
        adjMateSymm adj_C (a := (LV a).obj u) (b := b) (v := v)
          (curry (adjMate adj_C (a := a) (b := b) g) ≫
            ((vadj a).homIso u (ForgetEnrichment.to V b)).inv)
      left_inv := fun f => by
        apply adjMate_injective adj_C (a := (LV a).obj u)
        let m : v ⟶ ((LV a).obj u ⟶[V] ForgetEnrichment.to V b) :=
          adjMate adj_C (a := (LV a).obj u) (b := b) f
        rw [adjMate_adjMateSymm, adjMate_adjMateSymm]
        -- Unfold currying and `ForgetEnrichment` hom definition.
        change curry (uncurry (m ≫ ((vadj a).homIso u (ForgetEnrichment.to V b)).hom)) ≫
          ((vadj a).homIso u (ForgetEnrichment.to V b)).inv = m
        rw [curry_uncurry, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      right_inv := fun g => by
        apply adjMate_injective adj_C (a := a)
        let k : v ⟶ (ihom u).obj ((vRepFunctor V C a).obj (ForgetEnrichment.to V b)) :=
          curry (adjMate adj_C (a := a) (b := b) g)
        rw [adjMate_adjMateSymm, adjMate_adjMateSymm]
        -- Unfold enriched adjunction mate/unit definition.
        change uncurry ((k ≫ ((vadj a).homIso u (ForgetEnrichment.to V b)).inv) ≫
          ((vadj a).homIso u (ForgetEnrichment.to V b)).hom) = adjMate adj_C (a := a) (b := b) g
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        exact uncurry_curry (adjMate adj_C (a := a) (b := b) g) }
  have heqv_nat : ∀ {b₁ b₂ : ForgetEnrichment V C} (f : (L_C ((LV a).obj u)).obj v ⟶ b₁)
      (h : b₁ ⟶ b₂), eqv b₂ (f ≫ h) = eqv b₁ f ≫ h := by
    intro b₁ b₂ f h
    have hcomp : adjMate adj_C (a := (LV a).obj u) (b := b₂) (f ≫ h) =
        adjMate adj_C (a := (LV a).obj u) (b := b₁) f ≫
          ePostComp (V := V) ((LV a).obj u) (ForgetEnrichment.homTo V h) :=
      adjMate_comp_right adj_C f h
    apply adjMate_injective adj_C (a := a)
    -- Unfold enriched adjunction mate/unit definition.
    change adjMate adj_C (adjMateSymm adj_C (a := a) (b := b₂) (v := u ⊗ v)
        (uncurry (adjMate adj_C (a := (LV a).obj u) (b := b₂) (f ≫ h) ≫
          ((vadj a).homIso u (ForgetEnrichment.to V b₂)).hom))) =
      adjMate adj_C (adjMateSymm adj_C (a := a) (b := b₁) (v := u ⊗ v)
        (uncurry (adjMate adj_C (a := (LV a).obj u) (b := b₁) f ≫
          ((vadj a).homIso u (ForgetEnrichment.to V b₁)).hom)) ≫ h)
    rw [hcomp, adjMate_adjMateSymm, adjMate_comp_right, adjMate_adjMateSymm]
    have hnat : ePostComp (V := V) ((LV a).obj u) (ForgetEnrichment.homTo V h) ≫
          ((vadj a).homIso u (ForgetEnrichment.to V b₂)).hom =
        ((vadj a).homIso u (ForgetEnrichment.to V b₁)).hom ≫
          ePostComp (V := V) u (ForgetEnrichment.homTo V h ≫
            (vRepFunctor V C a).map (ForgetEnrichment.to V b₁) (ForgetEnrichment.to V b₂)) := by
      simp only [ePostComp, Category.assoc]
      rw [(vadj a).naturality_right u (ForgetEnrichment.to V b₁) (ForgetEnrichment.to V b₂)]
      rw [tensorHom_def, Category.assoc, whisker_exchange_assoc,
        ← rightUnitor_inv_naturality_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
    have hmid : (adjMate adj_C (a := (LV a).obj u) (b := b₁) f ≫
          ePostComp (V := V) ((LV a).obj u) (ForgetEnrichment.homTo V h)) ≫
          ((vadj a).homIso u (ForgetEnrichment.to V b₂)).hom =
        (adjMate adj_C (a := (LV a).obj u) (b := b₁) f ≫
          ((vadj a).homIso u (ForgetEnrichment.to V b₁)).hom) ≫
          ePostComp (V := V) u (ForgetEnrichment.homTo V h ≫
            (vRepFunctor V C a).map (ForgetEnrichment.to V b₁) (ForgetEnrichment.to V b₂)) := by
      rw [Category.assoc, hnat, ← Category.assoc]
    have hpost := uncurry_comp_ePostComp_vhat
      (adjMate adj_C (a := (LV a).obj u) (b := b₁) f ≫
        ((vadj a).homIso u (ForgetEnrichment.to V b₁)).hom)
      (ForgetEnrichment.homTo V h ≫
        (vRepFunctor V C a).map (ForgetEnrichment.to V b₁) (ForgetEnrichment.to V b₂))
    refine (congrArg uncurry hmid).trans (hpost.trans ?_)
    congr 1
    -- Unfold `ePostComp`/`ePreComp` enriched composition.
    change uncurry' (ForgetEnrichment.homTo V h ≫ curry (eComp V a _ _)) =
      ePostComp (V := V) a (ForgetEnrichment.homTo V h)
    simp only [ePostComp, MonoidalClosed.uncurry', uncurry_natural_left, uncurry_curry]
  have heqv_id : eqv ((L_C ((LV a).obj u)).obj v) (𝟙 ((L_C ((LV a).obj u)).obj v)) =
      @oplaxAssoc V _ _ (ForgetEnrichment V C) _ (oplaxRightModuleOfAdj L_C adj_C)
        (ForgetEnrichment.of V a) u v := by
    have hid : adjMate adj_C (a := (LV a).obj u) (b := (L_C ((LV a).obj u)).obj v)
        (𝟙 ((L_C ((LV a).obj u)).obj v)) = adjUnit adj_C ((LV a).obj u) v :=
      adjMate_id adj_C ((LV a).obj u) v
    -- Unfold enriched adjunction mate/unit definition.
    change adjMateSymm adj_C (a := a) (b := (L_C ((LV a).obj u)).obj v) (v := u ⊗ v)
        (uncurry (adjMate adj_C (a := (LV a).obj u) (b := (L_C ((LV a).obj u)).obj v)
            (𝟙 ((L_C ((LV a).obj u)).obj v)) ≫
          ((vadj a).homIso u ((LV ((LV a).obj u)).obj v)).hom)) =
      adjMateSymm adj_C ((adjUnit adj_C a u ⊗ₘ adjUnit adj_C ((LV a).obj u) v) ≫
        eComp V a ((LV a).obj u) ((LV ((LV a).obj u)).obj v))
    rw [hid]
    congr 1
    exact uncurry_comp_vadj_hom (vadj a) u ((LV ((LV a).obj u)).obj v)
      (adjUnit adj_C ((LV a).obj u) v)
  have hsymm_id : (eqv ((L_C a).obj (u ⊗ v))).symm (𝟙 ((L_C a).obj (u ⊗ v))) =
      enrichedLaxitor (vhatLeftFunctor V) (vhatLeftAdj V) L_C adj_C (LV a)
        (ForgetEnrichment.of V u) v := by
    have hid : adjMate adj_C (a := a) (b := (L_C a).obj (u ⊗ v))
        (𝟙 ((L_C a).obj (u ⊗ v))) = adjUnit adj_C a (u ⊗ v) :=
      adjMate_id adj_C a (u ⊗ v)
    -- Unfold enriched adjunction mate/unit definition.
    change adjMateSymm adj_C (a := (LV a).obj u) (b := (L_C a).obj (u ⊗ v)) (v := v)
        (curry (adjMate adj_C (a := a) (b := (L_C a).obj (u ⊗ v)) (𝟙 ((L_C a).obj (u ⊗ v)))) ≫
          ((vadj a).homIso u ((LV a).obj (u ⊗ v))).inv) =
      adjMateSymm adj_C (adjUnit (vhatLeftAdj V) u v ≫ (LV a).map u (u ⊗ v))
    rw [hid]
    congr 1
    rw [adjUnit_vhatLeftAdj]
    have hnatL := (vadj a).naturality_left u (u ⊗ v) ((LV a).obj (u ⊗ v))
    let uuv : u ⊗ v ⟶ (a ⟶[V] (LV a).obj (u ⊗ v)) :=
      (underlyingAdjOfVRepVAdj (vadj a)).unit.app (u ⊗ v)
    have hinv_id : curry' uuv ≫
        ((vadj a).homIso (u ⊗ v) ((LV a).obj (u ⊗ v))).inv = eId V ((LV a).obj (u ⊗ v)) := by
      have h : uuv = uncurry' ((vadj a).unitApp (u ⊗ v)) :=
        adjUnit_underlyingAdjOfVRepVAdj (vadj a) (u ⊗ v)
      have hcu : curry' uuv = (vadj a).unitApp (u ⊗ v) :=
        (congrArg curry' h).trans (curry'_uncurry' _)
      exact (congrArg (· ≫ ((vadj a).homIso (u ⊗ v) ((LV a).obj (u ⊗ v))).inv) hcu).trans (by
        rw [VAdjunction.unitApp, Category.assoc, Iso.hom_inv_id, Category.comp_id])
    let coev_uv : v ⟶ (ihom u).obj (u ⊗ v) := (ihom.coev u).app v
    have hstep := congrArg (fun k => (ρ_ v).inv ≫ (coev_uv ⊗ₘ curry' uuv) ≫ k) hnatL
    have hten : (coev_uv ⊗ₘ curry' uuv) ≫
          ((LV a).map u (u ⊗ v) ⊗ₘ ((vadj a).homIso (u ⊗ v) ((LV a).obj (u ⊗ v))).inv) =
        (coev_uv ≫ (LV a).map u (u ⊗ v)) ⊗ₘ
          (curry' uuv ≫ ((vadj a).homIso (u ⊗ v) ((LV a).obj (u ⊗ v))).inv) :=
      tensorHom_comp_tensorHom _ _ _ _
    have hstep2 : (ρ_ v).inv ≫ (coev_uv ⊗ₘ curry' uuv) ≫
          eComp V u (u ⊗ v) ((vRepFunctor V C a).obj ((LV a).obj (u ⊗ v))) ≫
          ((vadj a).homIso u ((LV a).obj (u ⊗ v))).inv =
        (ρ_ v).inv ≫ ((coev_uv ≫ (LV a).map u (u ⊗ v)) ⊗ₘ eId V ((LV a).obj (u ⊗ v))) ≫
          eComp V ((LV a).obj u) ((LV a).obj (u ⊗ v)) ((LV a).obj (u ⊗ v)) := by
      refine hstep.trans (congrArg ((ρ_ v).inv ≫ ·) ?_)
      have h1 : (coev_uv ⊗ₘ curry' uuv) ≫
            ((LV a).map u (u ⊗ v) ⊗ₘ ((vadj a).homIso (u ⊗ v) ((LV a).obj (u ⊗ v))).inv) ≫
            eComp V ((LV a).obj u) ((LV a).obj (u ⊗ v)) ((LV a).obj (u ⊗ v)) =
          ((coev_uv ⊗ₘ curry' uuv) ≫
            ((LV a).map u (u ⊗ v) ⊗ₘ ((vadj a).homIso (u ⊗ v) ((LV a).obj (u ⊗ v))).inv)) ≫
            eComp V ((LV a).obj u) ((LV a).obj (u ⊗ v)) ((LV a).obj (u ⊗ v)) :=
        (Category.assoc _ _ _).symm
      exact h1.trans ((congrArg (· ≫ eComp V ((LV a).obj u) ((LV a).obj (u ⊗ v))
        ((LV a).obj (u ⊗ v))) hten).trans (by rw [hinv_id]))
    have hrhs : (ρ_ v).inv ≫
          ((coev_uv ≫ (LV a).map u (u ⊗ v)) ⊗ₘ eId V ((LV a).obj (u ⊗ v))) ≫
          eComp V ((LV a).obj u) ((LV a).obj (u ⊗ v)) ((LV a).obj (u ⊗ v)) =
        coev_uv ≫ (LV a).map u (u ⊗ v) := by
      rw [tensorHom_def, Category.assoc, ← rightUnitor_inv_naturality_assoc, e_comp_id,
        Category.comp_id]
    have hstep3 := hstep2.trans hrhs
    have hstep3' : (((ρ_ v).inv ≫ (coev_uv ⊗ₘ curry' uuv)) ≫
          eComp V u (u ⊗ v) ((vRepFunctor V C a).obj ((LV a).obj (u ⊗ v)))) ≫
          ((vadj a).homIso u ((LV a).obj (u ⊗ v))).inv =
        coev_uv ≫ (LV a).map u (u ⊗ v) :=
      (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans hstep3)
    have hcur : curry uuv = ((ρ_ v).inv ≫ (coev_uv ⊗ₘ curry' uuv)) ≫
        MonoidalClosed.comp u (u ⊗ v) (a ⟶[V] (LV a).obj (u ⊗ v)) := by
      apply uncurry_injective
      rw [uncurry_curry, Category.assoc, uncurry_natural_left,
        uncurry_tensor_monoidalClosed_comp, uncurry_ihom_coev,
        id_whiskerRight, Category.id_comp, MonoidalClosed.curry', uncurry_curry]
      have hcoh : u ◁ (ρ_ v).inv ≫ (α_ u v (𝟙_ V)).inv ≫ (ρ_ (u ⊗ v)).hom = 𝟙 (u ⊗ v) := by
        monoidal
      rw [reassoc_of% hcoh]
    -- Unfold currying and `ForgetEnrichment` hom definition.
    change curry uuv ≫ ((vadj a).homIso u ((LV a).obj (u ⊗ v))).inv =
      coev_uv ≫ (LV a).map u (u ⊗ v)
    exact (congrArg (· ≫ ((vadj a).homIso u ((LV a).obj (u ⊗ v))).inv) hcur).trans hstep3'
  let μ : (L_C ((LV a).obj u)).obj v ⟶ (L_C a).obj (u ⊗ v) :=
    enrichedLaxitor (vhatLeftFunctor V) (vhatLeftAdj V) L_C adj_C (LV a)
      (ForgetEnrichment.of V u) v
  have hμ : (eqv ((L_C a).obj (u ⊗ v))).symm (𝟙 ((L_C a).obj (u ⊗ v))) = μ := hsymm_id
  exact (congrArg (· ≫ μ) heqv_id.symm).trans
    ((heqv_nat (𝟙 _) μ).symm.trans (by rw [Category.id_comp, ← hμ, Equiv.apply_symm_apply]))

/-- Proposition 4.8 (`prop:AlphaIsInvertible`), part 2: `μ^{L^a}_{u,v} ≫ α_{a,u,v} = 𝟙`. -/
lemma laxitor_leftVAdj_comp_oplaxAssoc {C : Type uC} [EnrichedCategory V C]
    (LV : C → EnrichedFunctor V V C)
    (vadj : ∀ a : C, VAdjunction (LV a) (vRepFunctor V C a))
    (a : C) (u v : V) :
    let L_C := fun x : C => (vhatForgetEquiv V).inverse ⋙ (LV x).forget
    let adj_C := fun x : C => underlyingAdjOfVRepVAdj (vadj x)
    enrichedLaxitor (vhatLeftFunctor V) (vhatLeftAdj V) L_C adj_C (LV a)
        (ForgetEnrichment.of V u) v ≫
      @oplaxAssoc V _ _ (ForgetEnrichment V C) _ (oplaxRightModuleOfAdj L_C adj_C)
        (ForgetEnrichment.of V a) u v =
      𝟙 ((L_C ((LV a).obj u)).obj v) := by
  let L_C := fun x : C => (vhatForgetEquiv V).inverse ⋙ (LV x).forget
  let adj_C := fun x : C => underlyingAdjOfVRepVAdj (vadj x)
  let μ : (L_C ((LV a).obj u)).obj v ⟶ (L_C a).obj (u ⊗ v) :=
    enrichedLaxitor (vhatLeftFunctor V) (vhatLeftAdj V) L_C adj_C (LV a)
      (ForgetEnrichment.of V u) v
  let α : (L_C a).obj (u ⊗ v) ⟶ (L_C ((LV a).obj u)).obj v :=
    @oplaxAssoc V _ _ (ForgetEnrichment V C) _ (oplaxRightModuleOfAdj L_C adj_C)
      (ForgetEnrichment.of V a) u v
  have h1 : α ≫ μ = 𝟙 ((L_C a).obj (u ⊗ v)) := oplaxAssoc_comp_laxitor_leftVAdj LV vadj a u v
  have hμ_iso : IsIso μ :=
    isTensoredVFunctor_of_vAdjunction (vhatLeftFunctor V) (vhatLeftAdj V) L_C adj_C (vadj a)
      (ForgetEnrichment.of V u) v
  have hα : α = inv μ := (@IsIso.eq_inv_of_inv_hom_id _ _ _ _ μ hμ_iso α h1).symm.symm
  change μ ≫ α = 𝟙 _ -- unfold `IsIso`/`IsEquivalence` goal
  rw [hα, IsIso.hom_inv_id]

/-- Proposition 4.8 (`prop:AlphaIsInvertible`): If `C` is a tensored `V`-category, then for ANY
choice of left adjoints `L a ⊣ repFunctor V C a`, the induced oplax right `V`-module
`oplaxRightModuleOfAdj L adj` on `ForgetEnrichment V C` is a strong right `V`-module. -/
lemma oplaxRightModuleOfAdj_isStrong_of_tensored {C : Type uC} [EnrichedCategory V C]
    (hT : IsTensored V C)
    (L : C → (V ⥤ ForgetEnrichment V C)) (adj : ∀ a : C, L a ⊣ repFunctor V C a) :
    @OplaxRightModule.IsStrong V _ _ (ForgetEnrichment V C) _ (oplaxRightModuleOfAdj L adj) := by
  let LV : C → EnrichedFunctor V V C := fun a => (hT a).choose
  let vadj : ∀ a : C, VAdjunction (LV a) (vRepFunctor V C a) := fun a => (hT a).choose_spec.some
  let L_C := fun x : C => (vhatForgetEquiv V).inverse ⋙ (LV x).forget
  let adj_C := fun x : C => underlyingAdjOfVRepVAdj (vadj x)
  have hSU : @OplaxRightModule.IsStronglyUnital V _ _ (ForgetEnrichment V C) _
      (oplaxRightModuleOfAdj L_C adj_C) := oplaxRightModuleOfAdj_isStronglyUnital L_C adj_C
  have hStrongC : @OplaxRightModule.IsStrong V _ _ (ForgetEnrichment V C) _
      (oplaxRightModuleOfAdj L_C adj_C) :=
    @OplaxRightModule.IsStrong.mk V _ _ (ForgetEnrichment V C) _ (oplaxRightModuleOfAdj L_C adj_C)
      hSU (fun m u v =>
        ⟨⟨enrichedLaxitor (vhatLeftFunctor V) (vhatLeftAdj V) L_C adj_C
            (LV (ForgetEnrichment.to V m)) (ForgetEnrichment.of V u) v,
          oplaxAssoc_comp_laxitor_leftVAdj LV vadj (ForgetEnrichment.to V m) u v,
          laxitor_leftVAdj_comp_oplaxAssoc LV vadj (ForgetEnrichment.to V m) u v⟩⟩)
  exact (@OplaxModuleEquivalence.isStrong_iff V _ _ (ForgetEnrichment V C) _
    (oplaxRightModuleOfAdj L_C adj_C) (ForgetEnrichment V C) _ (oplaxRightModuleOfAdj L adj)
    (oplaxRightModuleOfAdjEquiv L_C L adj_C adj)).mp hStrongC

end Section42

/-! ### Part 2: Section 4.3 — Strong `V`-modules to `V`-adjunctions -/

section Section43

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [MonoidalClosed V]
variable {M : Type uM} [Category.{vV} M] [OplaxRightModule V M] [OplaxRightModule.IsStrong V M]

attribute [local instance] MonoidalClosed.enrichedCategorySelf

/-- Lemma 4.9 (Eq. 4.9): Given a strong right `V`-module `M` with right adjoints `R a` to
`a ◁ -`, for each `a : M` the functor `a ◁ - : V ⥤ M` lifts to a `V`-functor
`L^a : V̂ → EnrichedOfOplax V M`. -/
@[expose]
noncomputable def leftVFunctorOfStrong (R : M → (M ⥤ V))
    (adj : ∀ a : M, actFunctor (V := V) a ⊣ R a) (a : M) :
    @EnrichedFunctor V _ _ V _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R adj) :=
  letI := enrichedOfOplaxRightModule R adj
  { obj := fun v => EnrichedOfOplax.of V (actObj (V := V) a v)
    map := fun u v =>
      modMate adj (a := actObj (V := V) a u) (b := actObj (V := V) a v)
        (v := (ihom u).obj v)
        (inv (oplaxAssoc (V := V) a u ((ihom u).obj v)) ≫
          actWhiskerLeft (V := V) a ((ihom.ev u).app v))
    map_id := fun u => by
      apply modMateSymm_injective adj
      change modMateSymm adj (MonoidalClosed.id u ≫ -- unfold oplax-module mate
          modMate adj (inv (oplaxAssoc (V := V) a u ((ihom u).obj u)) ≫
            actWhiskerLeft (V := V) a ((ihom.ev u).app u))) =
        modMateSymm adj (modMate adj (oplaxUnit (V := V) (actObj (V := V) a u)))
      rw [modMateSymm_comp_left, modMateSymm_modMate, modMateSymm_modMate]
      have hnat : actWhiskerLeft (V := V) (actObj (V := V) a u) (MonoidalClosed.id u) ≫
            inv (oplaxAssoc (V := V) a u ((ihom u).obj u)) =
          inv (oplaxAssoc (V := V) a u (𝟙_ V)) ≫
            actWhiskerLeft (V := V) a (u ◁ MonoidalClosed.id u) := by
        rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
        exact (oplaxAssoc_natural_right a u (MonoidalClosed.id u)).symm
      rw [← Category.assoc, hnat, Category.assoc, ← actWhiskerLeft_comp, ← uncurry_eq,
        uncurry_monoidalClosed_id]
      rw [IsIso.inv_comp_eq, oplax_right_unitality]
    map_comp := fun u v w => by
      apply modMateSymm_injective adj
      let uv := (ihom u).obj v
      let vw := (ihom v).obj w
      let uw := (ihom u).obj w
      change modMateSymm adj (MonoidalClosed.comp u v w ≫ -- unfold oplax-module mate
          modMate adj (inv (oplaxAssoc (V := V) a u uw) ≫
            actWhiskerLeft (V := V) a ((ihom.ev u).app w))) =
        modMateSymm adj
          ((modMate adj (inv (oplaxAssoc (V := V) a u uv) ≫
              actWhiskerLeft (V := V) a ((ihom.ev u).app v)) ⊗ₘ
            modMate adj (inv (oplaxAssoc (V := V) a v vw) ≫
              actWhiskerLeft (V := V) a ((ihom.ev v).app w))) ≫
            modMate adj (oplaxAssoc (V := V) (actObj (V := V) a u)
                ((R (actObj (V := V) a u)).obj (actObj (V := V) a v))
                ((R (actObj (V := V) a v)).obj (actObj (V := V) a w)) ≫
              actWhiskerRight (V := V)
                (modCounit adj (actObj (V := V) a u) (actObj (V := V) a v)) _ ≫
              modCounit adj (actObj (V := V) a v) (actObj (V := V) a w)))
      rw [modMateSymm_comp_left, modMateSymm_modMate, modMateSymm_comp_left, modMateSymm_modMate]
      have hLhs : actWhiskerLeft (V := V) (actObj (V := V) a u) (MonoidalClosed.comp u v w) ≫
            inv (oplaxAssoc (V := V) a u uw) ≫ actWhiskerLeft (V := V) a ((ihom.ev u).app w) =
          inv (oplaxAssoc (V := V) a u (uv ⊗ vw)) ≫
            actWhiskerLeft (V := V) a ((α_ u uv vw).inv ≫
              (ihom.ev u).app v ▷ vw ≫ (ihom.ev v).app w) := by
        have hnat : actWhiskerLeft (V := V) (actObj (V := V) a u) (MonoidalClosed.comp u v w) ≫
              inv (oplaxAssoc (V := V) a u uw) =
            inv (oplaxAssoc (V := V) a u (uv ⊗ vw)) ≫
              actWhiskerLeft (V := V) a (u ◁ MonoidalClosed.comp u v w) := by
          rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
          exact (oplaxAssoc_natural_right a u (MonoidalClosed.comp u v w)).symm
        rw [← Category.assoc, hnat, Category.assoc, ← actWhiskerLeft_comp, ← uncurry_eq,
          uncurry_monoidalClosed_comp]
      rw [hLhs, tensorHom_def, actWhiskerLeft_comp_assoc]
      dsimp only [Functor.id_obj]
      rw [oplaxAssoc_natural_right_assoc, oplaxAssoc_natural_mid_assoc,
        act_exchange_assoc, ← comp_actWhiskerRight_assoc]
      have h1 : actWhiskerLeft (V := V) (actObj (V := V) a u)
            (modMate adj (inv (oplaxAssoc (V := V) a u uv) ≫
              actWhiskerLeft (V := V) a ((ihom.ev u).app v))) ≫
            modCounit adj (actObj (V := V) a u) (actObj (V := V) a v) =
          inv (oplaxAssoc (V := V) a u uv) ≫ actWhiskerLeft (V := V) a ((ihom.ev u).app v) :=
        modMateSymm_modMate adj _
      have h2 : actWhiskerLeft (V := V) (actObj (V := V) a v)
            (modMate adj (inv (oplaxAssoc (V := V) a v vw) ≫
              actWhiskerLeft (V := V) a ((ihom.ev v).app w))) ≫
            modCounit adj (actObj (V := V) a v) (actObj (V := V) a w) =
          inv (oplaxAssoc (V := V) a v vw) ≫ actWhiskerLeft (V := V) a ((ihom.ev v).app w) :=
        modMateSymm_modMate adj _
      rw [h1, ← act_exchange_assoc, h2]
      have hnat_ev : actWhiskerRight (V := V) (actWhiskerLeft (V := V) a ((ihom.ev u).app v)) vw ≫
            inv (oplaxAssoc (V := V) a v vw) =
          inv (oplaxAssoc (V := V) a (u ⊗ uv) vw) ≫
            actWhiskerLeft (V := V) a ((ihom.ev u).app v ▷ vw) := by
        rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
        exact (oplaxAssoc_natural_mid a ((ihom.ev u).app v) vw).symm
      rw [comp_actWhiskerRight_assoc, reassoc_of% hnat_ev, ← actWhiskerLeft_comp,
        actWhiskerLeft_comp a (α_ u uv vw).inv, ← Category.assoc, ← Category.assoc,
        ← Category.assoc]
      congr 1
      have hinv : inv (oplaxAssoc (V := V) a u (uv ⊗ vw)) ≫
            actWhiskerLeft (V := V) a (α_ u uv vw).inv =
          oplaxAssoc (V := V) (actObj (V := V) a u) uv vw ≫
            actWhiskerRight (V := V) (inv (oplaxAssoc (V := V) a u uv)) vw ≫
            inv (oplaxAssoc (V := V) a (u ⊗ uv) vw) := by
        rw [IsIso.inv_comp_eq]
        have hpent2 := oplax_associativity a u uv vw
        have hpent3 : actWhiskerLeft (V := V) a (α_ u uv vw).inv ≫
              oplaxAssoc (V := V) a (u ⊗ uv) vw ≫
              actWhiskerRight (V := V) (oplaxAssoc (V := V) a u uv) vw =
            oplaxAssoc (V := V) a u (uv ⊗ vw) ≫
              oplaxAssoc (V := V) (actObj (V := V) a u) uv vw := by
          rw [← hpent2, ← actWhiskerLeft_comp_assoc, Iso.inv_hom_id, actWhiskerLeft_id,
            Category.id_comp]
        have h3 : oplaxAssoc (V := V) a u (uv ⊗ vw) ≫
              oplaxAssoc (V := V) (actObj (V := V) a u) uv vw ≫
              actWhiskerRight (V := V) (inv (oplaxAssoc (V := V) a u uv)) vw =
            actWhiskerLeft (V := V) a (α_ u uv vw).inv ≫ oplaxAssoc (V := V) a (u ⊗ uv) vw := by
          rw [← Category.assoc, ← hpent3, Category.assoc, Category.assoc,
            ← comp_actWhiskerRight, IsIso.hom_inv_id, id_actWhiskerRight, Category.comp_id]
        have h4 := congrArg (· ≫ inv (oplaxAssoc (V := V) a (u ⊗ uv) vw)) h3
        simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at h4
        exact h4.symm
      rw [hinv, Category.assoc] }

/-- Lemma 4.9 (underlying functor): Under `V̂^V ≌ V` and `(EnrichedOfOplax V M)^V ≌ M`, the
underlying functor of `leftVFunctorOfStrong R adj a` is naturally isomorphic to `a ◁ -`. -/
@[expose]
noncomputable def leftVFunctorOfStrongForgetIso (R : M → (M ⥤ V))
    (adj : ∀ a : M, actFunctor (V := V) a ⊣ R a) (a : M) :
    letI := enrichedOfOplaxRightModule R adj
    (vhatForgetEquiv V).inverse ⋙ (leftVFunctorOfStrong R adj a).forget ⋙
        (moduleToForgetEquiv R adj).inverse ≅
      actFunctor (V := V) a := by
  letI := enrichedOfOplaxRightModule R adj
  refine NatIso.ofComponents (fun v => Iso.refl (actObj (V := V) a v)) (fun {u v} f => ?_)
  change (inv (oplaxUnit (V := V) (actObj (V := V) a u)) ≫ -- unfold oplax-module mate
      modMateSymm adj (curry' f ≫ modMate adj (inv (oplaxAssoc (V := V) a u ((ihom u).obj v)) ≫
        actWhiskerLeft (V := V) a ((ihom.ev u).app v)))) ≫ 𝟙 _ =
    𝟙 _ ≫ actWhiskerLeft (V := V) a f
  rw [Category.comp_id, Category.id_comp, modMateSymm_comp_left, modMateSymm_modMate]
  have hnat : actWhiskerLeft (V := V) (actObj (V := V) a u) (curry' f) ≫
        inv (oplaxAssoc (V := V) a u ((ihom u).obj v)) =
      inv (oplaxAssoc (V := V) a u (𝟙_ V)) ≫
        actWhiskerLeft (V := V) a (u ◁ curry' f) := by
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
    exact (oplaxAssoc_natural_right a u (curry' f)).symm
  rw [reassoc_of% hnat, ← actWhiskerLeft_comp, ← uncurry_eq,
    MonoidalClosed.curry', uncurry_curry, actWhiskerLeft_comp]
  have hunit : inv (oplaxAssoc (V := V) a u (𝟙_ V)) ≫ actWhiskerLeft (V := V) a (ρ_ u).hom =
      oplaxUnit (V := V) (actObj (V := V) a u) := by
    rw [IsIso.inv_comp_eq, oplax_right_unitality]
  rw [reassoc_of% hunit, IsIso.inv_hom_id_assoc]

omit [MonoidalClosed V] in
/-- Helper: `adjUnit` of `enrichedOfOplaxLeftAdj R adj` equals `(adj a).unit.app v`. -/
lemma adjUnit_enrichedOfOplaxLeftAdj (R : M → (M ⥤ V))
    (adj : ∀ a : M, actFunctor (V := V) a ⊣ R a) (a : M) (v : V) :
    let _ := enrichedOfOplaxRightModule R adj
    @adjUnit V _ _ (EnrichedOfOplax V M) _
      (fun x => actFunctor (V := V) (EnrichedOfOplax.to V x) ⋙ (moduleToForgetEquiv R adj).functor)
      (enrichedOfOplaxLeftAdj R adj) (EnrichedOfOplax.of V a) v = (adj a).unit.app v := by
  simp only [adjUnit, enrichedOfOplaxLeftAdj, Adjunction.ofNatIsoRight_unit,
    Adjunction.comp_unit, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.rightUnitor_inv_app,
    CategoryTheory.Equivalence.toAdjunction_unit, CategoryTheory.Equivalence.unit,
    moduleToForgetEquiv, CategoryTheory.Functor.map_id, Category.comp_id]
  -- Unfold definitional equality for rewriting.
  change ((adj a).unit.app v ≫ 𝟙 _ ≫ (R a).map (𝟙 ((actFunctor (V := V) a).obj v)) ≫ 𝟙 _) ≫
      𝟙 _ = (adj a).unit.app v
  rw [Category.comp_id, Category.comp_id, Category.id_comp]
  exact (congrArg ((adj a).unit.app v ≫ ·) ((R a).map_id _)).trans (Category.comp_id _)

omit [MonoidalClosed V] in
/-- Helper: `adjMate` of `enrichedOfOplaxLeftAdj R adj` agrees with `modMate adj` via
`(moduleToForgetEquiv R adj).functor`. -/
lemma adjMate_enrichedOfOplaxLeftAdj (R : M → (M ⥤ V))
    (adj : ∀ a : M, actFunctor (V := V) a ⊣ R a) {a b : M} {v : V}
    (k : actObj (V := V) a v ⟶ b) :
    let _ := enrichedOfOplaxRightModule R adj
    @adjMate V _ _ (EnrichedOfOplax V M) _
      (fun x => actFunctor (V := V) (EnrichedOfOplax.to V x) ⋙ (moduleToForgetEquiv R adj).functor)
      (enrichedOfOplaxLeftAdj R adj) (EnrichedOfOplax.of V a) v
      ((moduleToForgetEquiv R adj).functor.obj b)
      ((moduleToForgetEquiv R adj).functor.map k) = modMate adj k := by
  let instC := enrichedOfOplaxRightModule R adj
  change @adjUnit V _ _ (EnrichedOfOplax V M) instC -- unfold adjunction mate/unit
      (fun x => actFunctor (V := V) (EnrichedOfOplax.to V x) ⋙ (moduleToForgetEquiv R adj).functor)
      (enrichedOfOplaxLeftAdj R adj) (EnrichedOfOplax.of V a) v ≫
      @ePostComp V _ _ (EnrichedOfOplax V M) instC (EnrichedOfOplax.of V a)
        (EnrichedOfOplax.of V (actObj (V := V) a v)) (EnrichedOfOplax.of V b)
        (oplaxHomToV R adj k) = _
  rw [adjUnit_enrichedOfOplaxLeftAdj, ePostComp_oplaxHomToV]
  rfl

/-- Proposition 4.10 (`prop:LaTensored`): For a strong right `V`-module `M` with right adjoints
`R`, the laxitor `μ^{L^a}_{u,v}` of `L^a : V̂ → EnrichedOfOplax V M` equals `α_{a,u,v}⁻¹`
(transported along `moduleToForgetEquiv R adj`). In particular, `L^a` is a tensored `V`-functor. -/
lemma laxitor_leftVFunctorOfStrong_eq_inv_oplaxAssoc (R : M → (M ⥤ V))
    (adj : ∀ a : M, actFunctor (V := V) a ⊣ R a) (a : M) (u v : V) :
    let _ := enrichedOfOplaxRightModule R adj
    let L_C := fun x : EnrichedOfOplax V M =>
      actFunctor (V := V) (EnrichedOfOplax.to V x) ⋙ (moduleToForgetEquiv R adj).functor
    let adj_C := enrichedOfOplaxLeftAdj R adj
    enrichedLaxitor (vhatLeftFunctor V) (vhatLeftAdj V) L_C adj_C
        (leftVFunctorOfStrong R adj a) (ForgetEnrichment.of V u) v =
      (moduleToForgetEquiv R adj).functor.map (inv (oplaxAssoc (V := V) a u v)) := by
  let instC := enrichedOfOplaxRightModule R adj
  let L_C := fun x : EnrichedOfOplax V M =>
    actFunctor (V := V) (EnrichedOfOplax.to V x) ⋙ (moduleToForgetEquiv R adj).functor
  let adj_C := enrichedOfOplaxLeftAdj R adj
  apply @adjMate_injective V _ _ (EnrichedOfOplax V M) instC L_C adj_C
    (EnrichedOfOplax.of V (actObj (V := V) a u))
  have h1 := @adjMate_enrichedLaxitor V _ _ V _ (EnrichedOfOplax V M) instC
    (vhatLeftFunctor V) (vhatLeftAdj V) L_C adj_C
    (leftVFunctorOfStrong R adj a) (ForgetEnrichment.of V u) v
  have h2 := adjMate_enrichedOfOplaxLeftAdj R adj (inv (oplaxAssoc (V := V) a u v))
  refine h1.trans (Eq.trans ?_ h2.symm)
  apply modMateSymm_injective adj
  change modMateSymm adj (adjUnit (vhatLeftAdj V) u v ≫ -- unfold oplax-module mate
      modMate adj (@inv _ _ _ _ (oplaxAssoc (V := V) (M := M) a u ((ihom u).obj (u ⊗ v)))
          (OplaxRightModule.IsStrong.isIso_oplaxAssoc a u _) ≫
        actWhiskerLeft (V := V) a ((ihom.ev u).app (u ⊗ v)))) =
    modMateSymm adj (modMate adj (@inv _ _ _ _ (oplaxAssoc (V := V) (M := M) a u v)
      (OplaxRightModule.IsStrong.isIso_oplaxAssoc a u _)))
  rw [modMateSymm_comp_left, modMateSymm_modMate, modMateSymm_modMate, adjUnit_vhatLeftAdj]
  have hnat : actWhiskerLeft (V := V) (actObj (V := V) a u) ((ihom.coev u).app v) ≫
        inv (oplaxAssoc (V := V) a u ((ihom u).obj (u ⊗ v))) =
      inv (oplaxAssoc (V := V) a u v) ≫
        actWhiskerLeft (V := V) a (u ◁ (ihom.coev u).app v) := by
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
    exact (oplaxAssoc_natural_right a u ((ihom.coev u).app v)).symm
  have hstep : (actWhiskerLeft (V := V) (actObj (V := V) a u) ((ihom.coev u).app v) ≫
        inv (oplaxAssoc (V := V) a u ((ihom u).obj (u ⊗ v)))) ≫
        actWhiskerLeft (V := V) a ((ihom.ev u).app (u ⊗ v)) =
      inv (oplaxAssoc (V := V) a u v) := by
    have htri : u ◁ (ihom.coev u).app v ≫ (ihom.ev u).app (u ⊗ v) = 𝟙 (u ⊗ v) :=
      (ihom.adjunction u).left_triangle_components v
    rw [hnat, Category.assoc, ← actWhiskerLeft_comp, htri, actWhiskerLeft_id, Category.comp_id]
  exact (Category.assoc _ _ _).symm.trans hstep

/-- Proposition 4.10 (`prop:LaTensored`): `L^a : V̂ → EnrichedOfOplax V M` is a tensored
`V`-functor. -/
lemma leftVFunctorOfStrong_isTensoredVFunctor (R : M → (M ⥤ V))
    (adj : ∀ a : M, actFunctor (V := V) a ⊣ R a) (a : M) :
    let _ := enrichedOfOplaxRightModule R adj
    let L_C := fun x : EnrichedOfOplax V M =>
      actFunctor (V := V) (EnrichedOfOplax.to V x) ⋙ (moduleToForgetEquiv R adj).functor
    let adj_C := enrichedOfOplaxLeftAdj R adj
    IsTensoredVFunctor (vhatLeftFunctor V) (vhatLeftAdj V) L_C adj_C
      (leftVFunctorOfStrong R adj a) := by
  let instC := enrichedOfOplaxRightModule R adj
  dsimp only
  intro u v
  have heq := laxitor_leftVFunctorOfStrong_eq_inv_oplaxAssoc R adj a (ForgetEnrichment.to V u) v
  change @IsIso _ (@categoryForgetEnrichment _ V _ _ instC) _ _ -- unfold `enrichedLaxitor`
    (@enrichedLaxitor V _ _ V _ (EnrichedOfOplax V M) instC
      (vhatLeftFunctor V) (vhatLeftAdj V) _ _ (leftVFunctorOfStrong R adj a)
      (ForgetEnrichment.of V (ForgetEnrichment.to V u)) v)
  rw [heq]
  exact (moduleToForgetEquiv R adj).functor.map_isIso (inv (oplaxAssoc (V := V) a _ v))

/-- Underlying adjunction `(L^a)^V ⊣ (R^a)^V` for `leftVFunctorOfStrong R adj a`. -/
@[expose]
noncomputable def underlyingAdjOfStrong (R : M → (M ⥤ V))
    (adj : ∀ a : M, actFunctor (V := V) a ⊣ R a) (a : M) :
    letI := enrichedOfOplaxRightModule R adj
    (leftVFunctorOfStrong R adj a).forget ⊣
      (vRepFunctor V (EnrichedOfOplax V M) (EnrichedOfOplax.of V a)).forget :=
  letI instE := enrichedOfOplaxRightModule R adj
  let eqvM := moduleToForgetEquiv R adj
  Adjunction.mkOfHomEquiv
    { homEquiv := fun u b =>
        { toFun := fun f =>
            ForgetEnrichment.homOf V
              (curry' (X := ForgetEnrichment.to V u) (modMate adj (eqvM.inverse.map f)))
          invFun := fun g =>
            eqvM.functor.map (modMateSymm adj
              (uncurry' (X := ForgetEnrichment.to V u) (ForgetEnrichment.homTo V g)))
          left_inv := fun f => by
            let k : actObj (V := V) a (ForgetEnrichment.to V u) ⟶
                EnrichedOfOplax.to V (ForgetEnrichment.to V b) := eqvM.inverse.map f
            change eqvM.functor.map (modMateSymm adj -- unfold oplax-module mate
              (uncurry' (X := ForgetEnrichment.to V u)
                (curry' (X := ForgetEnrichment.to V u) (modMate adj k)))) = f
            rw [uncurry'_curry', modMateSymm_modMate]
            apply forgetEnrichment_hom_ext (V := V)
            change oplaxHomToV R adj (inv (oplaxUnit (V := V) _) ≫ -- unfold oplax-module mate
              modMateSymm adj (ForgetEnrichment.homTo V f)) = ForgetEnrichment.homTo V f
            simp only [oplaxHomToV, IsIso.hom_inv_id_assoc, modMate_modMateSymm]
          right_inv := fun g => by
            apply forgetEnrichment_hom_ext (V := V)
            let ug : ForgetEnrichment.to V u ⟶
                (R a).obj (EnrichedOfOplax.to V (ForgetEnrichment.to V b)) :=
              uncurry' (X := ForgetEnrichment.to V u) (ForgetEnrichment.homTo V g)
            let k : actObj (V := V) a (ForgetEnrichment.to V u) ⟶
                EnrichedOfOplax.to V (ForgetEnrichment.to V b) := modMateSymm adj ug
            have hinv_k : eqvM.inverse.map (eqvM.functor.map k) = k := by
              -- Unfold oplax-module mate and `EnrichedOfOplax` structure.
              change inv (oplaxUnit (V := V) _) ≫ modMateSymm adj (oplaxHomToV R adj k) = k
              simp only [oplaxHomToV, modMateSymm_modMate, IsIso.inv_hom_id_assoc]
            change curry' (X := ForgetEnrichment.to V u) -- unfold oplax-module mate
              (modMate adj (eqvM.inverse.map (eqvM.functor.map k))) = ForgetEnrichment.homTo V g
            exact (congrArg (fun x => curry' (X := ForgetEnrichment.to V u) (modMate adj x))
              hinv_k).trans
              ((congrArg (curry' (X := ForgetEnrichment.to V u)) (modMate_modMateSymm adj ug)).trans
                (curry'_uncurry' _)) }
      homEquiv_naturality_left_symm := fun {u₁ u₂ b} f g => by
        have hfun_inv : ∀ {x y : ForgetEnrichment V (EnrichedOfOplax V M)} (h : x ⟶ y),
            eqvM.functor.map (eqvM.inverse.map h) = h := fun h => by
          apply forgetEnrichment_hom_ext (V := V)
          change oplaxHomToV R adj (inv (oplaxUnit (V := V) _) ≫ -- unfold oplax-module mate
            modMateSymm adj (ForgetEnrichment.homTo V h)) = ForgetEnrichment.homTo V h
          simp only [oplaxHomToV, IsIso.hom_inv_id_assoc, modMate_modMateSymm]
        have hf : eqvM.inverse.map ((leftVFunctorOfStrong R adj a).forget.map f) =
            actWhiskerLeft (V := V) a (uncurry' (ForgetEnrichment.homTo V f)) := by
          have hiso := (leftVFunctorOfStrongForgetIso R adj a).hom.naturality
            (uncurry' (ForgetEnrichment.homTo V f))
          have hfi :
              (vhatForgetEquiv V).inverse.map (uncurry' (ForgetEnrichment.homTo V f)) = f := by
            apply forgetEnrichment_hom_ext (V := V)
            -- Unfold currying and `ForgetEnrichment` hom definition.
            change curry' (uncurry' (ForgetEnrichment.homTo V f)) = ForgetEnrichment.homTo V f
            rw [curry'_uncurry']
          -- Unfold currying and `ForgetEnrichment` hom definition.
          change eqvM.inverse.map ((leftVFunctorOfStrong R adj a).forget.map
              ((vhatForgetEquiv V).inverse.map (uncurry' (ForgetEnrichment.homTo V f)))) ≫
              𝟙 _ = 𝟙 _ ≫ actWhiskerLeft (V := V) a (uncurry' (ForgetEnrichment.homTo V f)) at hiso
          rw [hfi, Category.comp_id, Category.id_comp] at hiso
          exact hiso
        have hcomp : eqvM.functor.map (actWhiskerLeft (V := V) a
              (uncurry' (ForgetEnrichment.homTo V f))) =
            (leftVFunctorOfStrong R adj a).forget.map f :=
          (congrArg eqvM.functor.map hf.symm).trans (hfun_inv _)
        have hfg : uncurry' (X := ForgetEnrichment.to V u₁) (ForgetEnrichment.homTo V (f ≫ g)) =
            uncurry' (X := ForgetEnrichment.to V u₁) (ForgetEnrichment.homTo V f) ≫
            uncurry' (X := ForgetEnrichment.to V u₂) (ForgetEnrichment.homTo V g) := by
          have hc := curry'_comp
            (uncurry' (X := ForgetEnrichment.to V u₁) (ForgetEnrichment.homTo V f))
            (uncurry' (X := ForgetEnrichment.to V u₂) (ForgetEnrichment.homTo V g))
          rw [curry'_uncurry', curry'_uncurry'] at hc
          have hhom : ForgetEnrichment.homTo V (f ≫ g) =
              (λ_ (𝟙_ V)).inv ≫ (ForgetEnrichment.homTo V f ⊗ₘ ForgetEnrichment.homTo V g) ≫
                MonoidalClosed.comp (ForgetEnrichment.to V u₁) (ForgetEnrichment.to V u₂)
                  ((R a).obj (EnrichedOfOplax.to V (ForgetEnrichment.to V b))) :=
            (ForgetEnrichment.homTo_comp V f g).trans (Category.assoc _ _ _)
          exact (congrArg (uncurry' (X := ForgetEnrichment.to V u₁)) (hhom.trans hc.symm)).trans
            (uncurry'_curry' _)
        have hm : modMateSymm adj (uncurry' (X := ForgetEnrichment.to V u₁)
              (ForgetEnrichment.homTo V (f ≫ g))) =
            actWhiskerLeft (V := V) a (uncurry' (ForgetEnrichment.homTo V f)) ≫
              modMateSymm adj (uncurry' (X := ForgetEnrichment.to V u₂)
                (ForgetEnrichment.homTo V g)) :=
          (congrArg (modMateSymm adj) hfg).trans (modMateSymm_comp_left adj _ _)
        change eqvM.functor.map (modMateSymm adj -- unfold oplax-module mate
            (uncurry' (X := ForgetEnrichment.to V u₁) (ForgetEnrichment.homTo V (f ≫ g)))) =
          (leftVFunctorOfStrong R adj a).forget.map f ≫
            eqvM.functor.map (modMateSymm adj
              (uncurry' (X := ForgetEnrichment.to V u₂) (ForgetEnrichment.homTo V g)))
        exact (congrArg eqvM.functor.map hm).trans
          ((eqvM.functor.map_comp _ _).trans (congrArg (· ≫ _) hcomp))
      homEquiv_naturality_right := fun {u b₁ b₂} f g => by
        apply forgetEnrichment_hom_ext (V := V)
        let f' : actObj (V := V) a (ForgetEnrichment.to V u) ⟶
            EnrichedOfOplax.to V (ForgetEnrichment.to V b₁) := eqvM.inverse.map f
        let g' : EnrichedOfOplax.to V (ForgetEnrichment.to V b₁) ⟶
            EnrichedOfOplax.to V (ForgetEnrichment.to V b₂) := eqvM.inverse.map g
        have hfg : eqvM.inverse.map (f ≫ g) = f' ≫ g' := eqvM.inverse.map_comp f g
        have hmod : modMate adj (f' ≫ g') = modMate adj f' ≫ (R a).map g' :=
          (adj a).homEquiv_naturality_right f' g'
        have hcomp := curry'_comp (modMate adj f') ((R a).map g')
        have hRg : curry' ((R a).map g') =
            ForgetEnrichment.homTo V g ≫
              (vRepFunctor V (EnrichedOfOplax V M) (EnrichedOfOplax.of V a)).map
                (ForgetEnrichment.to V b₁) (ForgetEnrichment.to V b₂) := by
          have hg : ForgetEnrichment.homTo V g = oplaxHomToV R adj g' := by
            simp [g', eqvM, moduleToForgetEquiv, oplaxHomToV]
          apply uncurry'_injective
          rw [uncurry'_curry']
          change (R a).map g' = -- unfold currying/`ForgetEnrichment`
            uncurry' (ForgetEnrichment.homTo V g ≫ curry (@eComp V _ _ (EnrichedOfOplax V M) instE
              (EnrichedOfOplax.of V a) (ForgetEnrichment.to V b₁) (ForgetEnrichment.to V b₂)))
          rw [MonoidalClosed.uncurry', uncurry_natural_left, uncurry_curry]
          change (R a).map g' = -- unfold `ePostComp`/`ePreComp`
            @ePostComp V _ _ (EnrichedOfOplax V M) instE (EnrichedOfOplax.of V a)
              (ForgetEnrichment.to V b₁) (ForgetEnrichment.to V b₂) (ForgetEnrichment.homTo V g)
          rw [hg]
          exact (ePostComp_oplaxHomToV R adj g').symm
        -- Unfold oplax-module mate and `EnrichedOfOplax` structure.
        change curry' (X := ForgetEnrichment.to V u) (modMate adj (eqvM.inverse.map (f ≫ g))) =
          ((λ_ (𝟙_ V)).inv ≫
            (curry' (X := ForgetEnrichment.to V u) (modMate adj f') ⊗ₘ
              (ForgetEnrichment.homTo V g ≫
                (vRepFunctor V (EnrichedOfOplax V M) (EnrichedOfOplax.of V a)).map
                  (ForgetEnrichment.to V b₁) (ForgetEnrichment.to V b₂)))) ≫
            MonoidalClosed.comp (ForgetEnrichment.to V u) _ _
        have hstep := congrArg (fun x => (λ_ (𝟙_ V)).inv ≫
          (curry' (X := ForgetEnrichment.to V u) (modMate adj f') ⊗ₘ x) ≫
            MonoidalClosed.comp (ForgetEnrichment.to V u) _ _) hRg
        exact (congrArg (fun x => curry' (X := ForgetEnrichment.to V u) (modMate adj x)) hfg).trans
          ((congrArg (curry' (X := ForgetEnrichment.to V u)) hmod).trans
            (hcomp.trans (hstep.trans (Category.assoc _ _ _).symm))) }

/-- Explicit unit of `underlyingAdjOfStrong`:
`homTo ((underlyingAdjOfStrong R adj a).unit.app (of u)) = curry' ((adj a).unit.app u)`. -/
lemma underlyingAdjOfStrong_unit_app (R : M → (M ⥤ V))
    (adj : ∀ a : M, actFunctor (V := V) a ⊣ R a) (a : M) (u : V) :
    letI := enrichedOfOplaxRightModule R adj
    ForgetEnrichment.homTo V ((underlyingAdjOfStrong R adj a).unit.app (ForgetEnrichment.of V u)) =
      curry' ((adj a).unit.app u) := by
  let instE := enrichedOfOplaxRightModule R adj
  have h1 := @CategoryTheory.Functor.map_id _ (@categoryForgetEnrichment _ V _ _ instE) _ _
    (moduleToForgetEquiv R adj).inverse
    ((moduleToForgetEquiv R adj).functor.obj (actObj (V := V) a u))
  have h2 : modMate adj (𝟙 (actObj (V := V) a u)) = (adj a).unit.app u :=
    ((adj a).homEquiv_unit (X := u) (Y := (actFunctor (V := V) a).obj u)
      (𝟙 ((actFunctor (V := V) a).obj u))).trans
      ((congrArg ((adj a).unit.app u ≫ ·)
        ((R a).map_id ((actFunctor (V := V) a).obj u))).trans (Category.comp_id _))
  exact (congrArg (fun k => curry' (modMate adj k)) h1).trans (congrArg curry' h2)

/-- `V`-naturality of the unit of `underlyingAdjOfStrong R adj a`. -/
@[expose]
noncomputable def underlyingAdjOfStrongUnitVNatTrans (R : M → (M ⥤ V))
    (adj : ∀ a : M, actFunctor (V := V) a ⊣ R a) (a : M) :
    letI := enrichedOfOplaxRightModule R adj
    VNatTrans (EnrichedFunctor.id V V)
      ((leftVFunctorOfStrong R adj a).comp V
        (vRepFunctor V (EnrichedOfOplax V M) (EnrichedOfOplax.of V a))) :=
  letI instE := enrichedOfOplaxRightModule R adj
  { app := fun u => curry' ((adj a).unit.app u)
    naturality := fun u v => by
      apply uncurry_injective
      let ηu : u ⟶ (R a).obj (actObj (V := V) a u) := (adj a).unit.app u
      let ηv : v ⟶ (R a).obj (actObj (V := V) a v) := (adj a).unit.app v
      let mapUV : (ihom u).obj v ⟶ (R (actObj (V := V) a u)).obj (actObj (V := V) a v) :=
        (leftVFunctorOfStrong R adj a).map u v
      let compM : ((R a).obj (actObj (V := V) a u) ⊗
            (R (actObj (V := V) a u)).obj (actObj (V := V) a v)) ⟶
          (R a).obj (actObj (V := V) a v) :=
        @eComp V _ _ (EnrichedOfOplax V M) instE (EnrichedOfOplax.of V a)
          (EnrichedOfOplax.of V (actObj (V := V) a u)) (EnrichedOfOplax.of V (actObj (V := V) a v))
      have hlhs : uncurry (𝟙 ((ihom u).obj v) ≫ ePostComp (V := V) u (curry' ηv)) =
          (ihom.ev u).app v ≫ ηv := by
        rw [uncurry_comp_ePostComp_vhat, uncurry'_curry', uncurry_eq, whiskerLeft_id,
          Category.id_comp]
      have hrhs : uncurry ((mapUV ≫ curry compM) ≫
            ePreComp (V := V) (curry' ηu) ((R a).obj (actObj (V := V) a v))) =
          (ηu ⊗ₘ mapUV) ≫ compM := by
        have hpre := uncurry_comp_ePreComp_vhat (curry' ηu) (mapUV ≫ curry compM)
        exact hpre.trans (by
          rw [uncurry'_curry', uncurry_natural_left, uncurry_curry, ← tensorHom_def_assoc])
      refine hlhs.trans (Eq.trans ?_ hrhs.symm)
      apply modMateSymm_injective adj
      rw [modMateSymm_comp_left, modMateSymm_comp_left]
      have htriR : modMateSymm adj ηv = 𝟙 (actObj (V := V) a v) :=
        (adj a).left_triangle_components v
      have htriL : actWhiskerLeft (V := V) a ηu ≫
          modCounit adj a (actObj (V := V) a u) = 𝟙 (actObj (V := V) a u) :=
        (adj a).left_triangle_components u
      -- Unfold oplax-module mate and `EnrichedOfOplax` structure.
      change actWhiskerLeft (V := V) a ((ihom.ev u).app v) ≫ modMateSymm adj ηv =
        actWhiskerLeft (V := V) a (ηu ⊗ₘ mapUV) ≫
          modMateSymm adj (modMate adj (oplaxAssoc (V := V) a ((R a).obj (actObj (V := V) a u))
              ((R (actObj (V := V) a u)).obj (actObj (V := V) a v)) ≫
            actWhiskerRight (V := V) (modCounit adj a (actObj (V := V) a u)) _ ≫
            modCounit adj (actObj (V := V) a u) (actObj (V := V) a v)))
      rw [htriR]
      dsimp only [Functor.id_obj]
      rw [Category.comp_id, modMateSymm_modMate]
      rw [tensorHom_def, actWhiskerLeft_comp_assoc, oplaxAssoc_natural_right_assoc,
        oplaxAssoc_natural_mid_assoc, act_exchange_assoc, ← comp_actWhiskerRight_assoc,
        htriL, id_actWhiskerRight, Category.id_comp]
      have hL : actWhiskerLeft (V := V) (actObj (V := V) a u) mapUV ≫
          modCounit adj (actObj (V := V) a u) (actObj (V := V) a v) =
          inv (oplaxAssoc (V := V) a u ((ihom u).obj v)) ≫
            actWhiskerLeft (V := V) a ((ihom.ev u).app v) :=
        modMateSymm_modMate adj _
      rw [hL, IsIso.hom_inv_id_assoc] }

/-- Corollary 4.11 (`cor:AlphaInvertibleImpliesCTensored`): For a strong right `V`-module `M` with
right adjoints `R`, `L^a` is a left `V`-adjoint to `R^a = (EnrichedOfOplax V M)(a → -)`. -/
noncomputable def vAdjunctionOfStrong (R : M → (M ⥤ V))
    (adj : ∀ a : M, actFunctor (V := V) a ⊣ R a) (a : M) :
    letI := enrichedOfOplaxRightModule R adj
    VAdjunction (leftVFunctorOfStrong R adj a)
      (vRepFunctor V (EnrichedOfOplax V M) (EnrichedOfOplax.of V a)) := by
  letI := enrichedOfOplaxRightModule R adj
  let L_C := fun x : EnrichedOfOplax V M =>
    actFunctor (V := V) (EnrichedOfOplax.to V x) ⋙ (moduleToForgetEquiv R adj).functor
  let adj_C := enrichedOfOplaxLeftAdj R adj
  exact vAdjunctionOfTensored (vhatLeftFunctor V) (vhatLeftAdj V) L_C adj_C
    (underlyingAdjOfStrong R adj a)
    (leftVFunctorOfStrong_isTensoredVFunctor R adj a)
    (underlyingAdjOfStrongUnitVNatTrans R adj a)
    (fun u => (underlyingAdjOfStrong_unit_app R adj a u).symm)

/-- Corollary 4.11 (`cor:AlphaInvertibleImpliesCTensored`): For any strong right `V`-module `M`
with right adjoints `R`, the enriched category `EnrichedOfOplax V M` is tensored. -/
lemma enrichedOfOplax_isTensored_of_isStrong (R : M → (M ⥤ V))
    (adj : ∀ a : M, actFunctor (V := V) a ⊣ R a) :
    @IsTensored V _ _ _ (EnrichedOfOplax V M) (enrichedOfOplaxRightModule R adj) := by
  intro a
  exact ⟨leftVFunctorOfStrong R adj (EnrichedOfOplax.to V a),
    ⟨vAdjunctionOfStrong R adj (EnrichedOfOplax.to V a)⟩⟩

end Section43

/-! ### Part 3: Theorem 1.5 — Bijection between tensored `V`-categories and strong `V`-modules -/

section Theorem15

/-- Bundled tensored `V`-category in universe `w`. -/
structure TensoredVCat.{w, u₁, v₁} (V : Type u₁) [Category.{v₁} V] [MonoidalCategory V]
    [MonoidalClosed V] where
  /-- Carrier type of objects. -/
  carrier : Type w
  /-- `V`-enriched category structure. -/
  enriched : EnrichedCategory V carrier
  /-- Existence of left `V`-adjoints to all `V`-representable functors `R^a`. -/
  isTensored : IsTensored V carrier

attribute [instance] TensoredVCat.enriched

/-- Equivalence relation (`V`-equivalence) on `TensoredVCat`. -/
def TensoredVCat.setoid.{w, u₁, v₁} (V : Type u₁) [Category.{v₁} V] [MonoidalCategory V]
    [MonoidalClosed V] : Setoid (TensoredVCat.{w, u₁, v₁} V) where
  r X Y := Nonempty (VEquivalence V X.carrier Y.carrier)
  iseqv :=
    { refl := fun X => ⟨VEquivalence.refl V X.carrier⟩
      symm := fun ⟨e⟩ => ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩ }

/-- Bundled strong right `V`-module with right adjoints in universe `w`. -/
structure StrongVMod.{w, u₁, v₁} (V : Type u₁) [Category.{v₁} V] [MonoidalCategory V] where
  /-- Carrier type of objects. -/
  carrier : Type w
  /-- Category structure with homs in `v₁`. -/
  cat : Category.{v₁} carrier
  /-- Oplax right `V`-module structure. -/
  mod : OplaxRightModule V carrier
  /-- Strong right `V`-module condition (`ρ` and `α` are isomorphisms). -/
  isStrong : OplaxRightModule.IsStrong V carrier
  /-- Every action functor `m ◁ -` admits a right adjoint. -/
  hasRightAdjoints : HasRightAdjoints V carrier

attribute [instance] StrongVMod.cat StrongVMod.mod StrongVMod.isStrong

/-- Equivalence relation (`OplaxModuleEquivalence`) on `StrongVMod`. -/
def StrongVMod.setoid.{w, u₁, v₁} (V : Type u₁) [Category.{v₁} V] [MonoidalCategory V] :
    Setoid (StrongVMod.{w, u₁, v₁} V) where
  r X Y := Nonempty (OplaxModuleEquivalence V X.carrier Y.carrier)
  iseqv :=
    { refl := fun X => ⟨OplaxModuleEquivalence.refl V X.carrier⟩
      symm := fun ⟨e⟩ => ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩ }

/-- Forward map on bundled structures for Theorem 1.5: `C ↦ C^V`. -/
@[expose]
noncomputable def tensoredToStrongMod.{w, u₁, v₁} {V : Type u₁} [Category.{v₁} V]
    [MonoidalCategory V] [MonoidalClosed V] (X : TensoredVCat.{w, u₁, v₁} V) :
    StrongVMod.{w, u₁, v₁} V :=
  { carrier := ForgetEnrichment V X.carrier
    cat := inferInstance
    mod := oplaxRightModuleOfAdj (chooseLeftAdj X.isTensored.isOplaxTensored).fst
      (chooseLeftAdj X.isTensored.isOplaxTensored).snd
    isStrong := oplaxRightModuleOfAdj_isStrong_of_tensored X.isTensored
      (chooseLeftAdj X.isTensored.isOplaxTensored).fst
      (chooseLeftAdj X.isTensored.isOplaxTensored).snd
    hasRightAdjoints := oplaxRightModuleOfAdj_hasRightAdjoints
      (chooseLeftAdj X.isTensored.isOplaxTensored).fst
      (chooseLeftAdj X.isTensored.isOplaxTensored).snd }

/-- Inverse map on bundled structures for Theorem 1.5: `M ↦ EnrichedOfOplax V M`. -/
@[expose]
noncomputable def strongModToTensored.{w, u₁, v₁} {V : Type u₁} [Category.{v₁} V]
    [MonoidalCategory V] [MonoidalClosed V] (Y : StrongVMod.{w, u₁, v₁} V) :
    TensoredVCat.{w, u₁, v₁} V :=
  { carrier := EnrichedOfOplax V Y.carrier
    enriched := enrichedOfOplaxRightModule (chooseRightAdj Y.hasRightAdjoints).fst
      (chooseRightAdj Y.hasRightAdjoints).snd
    isTensored := enrichedOfOplax_isTensored_of_isStrong
      (chooseRightAdj Y.hasRightAdjoints).fst (chooseRightAdj Y.hasRightAdjoints).snd }

/-- Theorem 1.5 (`thm:StrongVMod`): For any closed monoidal category `V`, there is a bijective
correspondence between equivalence classes of tensored `V`-categories and equivalence classes of
strong right `V`-modules whose action functors `m ◁ -` admit right adjoints. -/
noncomputable def strongVModCorrespondence (V : Type uV) [Category.{vV} V]
    [MonoidalCategory V] [MonoidalClosed V] :
    Quotient (TensoredVCat.setoid.{uC, uV, vV} V) ≃
      Quotient (StrongVMod.setoid.{uC, uV, vV} V) where
  toFun := Quotient.lift (fun X => Quotient.mk _ (tensoredToStrongMod X)) (fun X₁ X₂ ⟨e⟩ =>
    Quotient.sound ⟨oplaxEquivOfVEquiv
      (chooseLeftAdj X₁.isTensored.isOplaxTensored).fst
      (chooseLeftAdj X₁.isTensored.isOplaxTensored).snd
      (chooseLeftAdj X₂.isTensored.isOplaxTensored).fst
      (chooseLeftAdj X₂.isTensored.isOplaxTensored).snd e⟩)
  invFun := Quotient.lift (fun Y => Quotient.mk _ (strongModToTensored Y)) (fun Y₁ Y₂ ⟨e⟩ =>
    Quotient.sound ⟨vEquivOfOplaxEquiv
      (chooseRightAdj Y₁.hasRightAdjoints).fst (chooseRightAdj Y₁.hasRightAdjoints).snd
      (chooseRightAdj Y₂.hasRightAdjoints).fst (chooseRightAdj Y₂.hasRightAdjoints).snd e⟩)
  left_inv := by
    refine Quotient.ind (fun X => Quotient.sound ?_)
    let L := (chooseLeftAdj X.isTensored.isOplaxTensored).fst
    let adj := (chooseLeftAdj X.isTensored.isOplaxTensored).snd
    let R' := (chooseRightAdj (tensoredToStrongMod X).hasRightAdjoints).fst
    let adj' := (chooseRightAdj (tensoredToStrongMod X).hasRightAdjoints).snd
    exact ⟨@VEquivalence.symm V _ _ X.carrier X.enriched
      (EnrichedOfOplax V (ForgetEnrichment V X.carrier))
      (@enrichedOfOplaxRightModule V _ _ (ForgetEnrichment V X.carrier) _
        (oplaxRightModuleOfAdj L adj) R' adj')
      (roundTripEnriched L adj R' adj')⟩
  right_inv := by
    refine Quotient.ind (fun Y => Quotient.sound ?_)
    let R := (chooseRightAdj Y.hasRightAdjoints).fst
    let adj := (chooseRightAdj Y.hasRightAdjoints).snd
    let L' := (chooseLeftAdj (strongModToTensored Y).isTensored.isOplaxTensored).fst
    let adj' := (chooseLeftAdj (strongModToTensored Y).isTensored.isOplaxTensored).snd
    let hE := enrichedOfOplaxRightModule R adj
    exact ⟨@OplaxModuleEquivalence.symm V _ _ Y.carrier Y.cat Y.mod
      (ForgetEnrichment V (EnrichedOfOplax V Y.carrier))
      (@categoryForgetEnrichment _ V _ _ hE)
      (@oplaxRightModuleOfAdj V _ _ _ hE L' adj')
      (roundTripOplaxModule R adj L' adj')⟩

/-- `strongVModCorrespondence` on representatives is the forward construction. -/
@[simp]
theorem strongVModCorrespondence_mk (V : Type uV) [Category.{vV} V] [MonoidalCategory V]
    [MonoidalClosed V] (X : TensoredVCat.{uC, uV, vV} V) :
    strongVModCorrespondence V (Quotient.mk _ X) = Quotient.mk _ (tensoredToStrongMod X) := by
  rfl

/-- The inverse of `strongVModCorrespondence` on representatives is the reverse construction. -/
@[simp]
theorem strongVModCorrespondence_symm_mk (V : Type uV) [Category.{vV} V] [MonoidalCategory V]
    [MonoidalClosed V] (Y : StrongVMod.{uC, uV, vV} V) :
    (strongVModCorrespondence V).symm (Quotient.mk _ Y) =
      Quotient.mk _ (strongModToTensored Y) := by
  rfl

/-- Forget tensoredness to oplax tensoredness on `TensoredVCat`. -/
def TensoredVCat.toOplax {V : Type uV} [Category.{vV} V] [MonoidalCategory V]
    [MonoidalClosed V] (X : TensoredVCat.{uC, uV, vV} V) : OplaxTensoredVCat.{uC, uV, vV} V where
  carrier := X.carrier
  enriched := X.enriched
  isOplaxTensored := X.isTensored.isOplaxTensored

/-- Forget strength to strong unitality on `StrongVMod`. -/
def StrongVMod.toOplax {V : Type uV} [Category.{vV} V] [MonoidalCategory V]
    (Y : StrongVMod.{uC, uV, vV} V) : StronglyUnitalOplaxVMod.{uC, uV, vV} V where
  carrier := Y.carrier
  cat := Y.cat
  mod := Y.mod
  isStronglyUnital := inferInstance
  hasRightAdjoints := Y.hasRightAdjoints

/-- **Theorem 1.5 is Theorem 1.4 restricted** ("Under Theorem 1.4"): on tensored `V`-categories,
the bijection of Theorem 1.4 lands in the classes of strong right `V`-modules, and agrees there
with the bijection of Theorem 1.5. -/
theorem oplaxVModCorrespondence_toOplax (V : Type uV) [Category.{vV} V] [MonoidalCategory V]
    [MonoidalClosed V] (X : TensoredVCat.{uC, uV, vV} V) :
    oplaxVModCorrespondence V (Quotient.mk _ X.toOplax) =
      Quotient.mk _ (tensoredToStrongMod X).toOplax := by
  rw [oplaxVModCorrespondence_mk]
  rfl

end Theorem15

end

end Papers.arxiv_1809_09782
