module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, Aleks Kissinger, Fabio Zanasi,
   "Causal Inference by String Diagram Surgery", arXiv:1811.08338 (v2),
   https://arxiv.org/abs/1811.08338. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Monoidal.CopyDiscardUniform.FreeCDUUniqueness
public import Papers.arxiv_1811_08338.Defs

/-!
# Equivalence Between Finite Bayesian Networks and CDU Functors (`arXiv:1811.08338v2`, Section 3)

Formalization of Proposition 3.1 and the category `BN G` of Bayesian networks from Section 3 of
*Causal Inference by String Diagram Surgery* (`arXiv:1811.08338v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1811_08338.wordObjIso`: canonical strong monoidal isomorphism evaluating
  `wordFM l` under any strong monoidal functor out of `Syn G`.
- `Papers.arxiv_1811_08338.ofCDUFunctor`: extraction of a `FiniteBayesianNetwork G` from a
  CDU functor `F : BN G`.
- `Papers.arxiv_1811_08338.ofCDUFunctor_toCDUFunctorCat`: strict left-inverse property
  `ofCDUFunctor bn.toCDUFunctorCat = bn`.
- `Papers.arxiv_1811_08338.toCDUFunctorCat_ofCDUFunctor_iso`: monoidal natural isomorphism
  `(ofCDUFunctor F).toCDUFunctorCat ≅ F` in `BN G`.
- `Papers.arxiv_1811_08338.toCDUFunctorCat_ofCDUFunctor_eq_of_strict`,
  `Papers.arxiv_1811_08338.strictBNEquiv`: exact bijection between `FiniteBayesianNetwork G`
  and strict CDU functors in `BN G`.
- `Papers.arxiv_1811_08338.BN.hom_ext_of`: extensionality for morphisms in `BN G` on generating
  objects `FreeCDU.of v`.

## Source correspondence

`causal-strings.tex` (`arXiv:1811.08338v2`):
- Section 3, Proposition 3.1 (`lines 694-721`): `ofCDUFunctor`, `ofCDUFunctor_toCDUFunctorCat`,
  `toCDUFunctorCat_ofCDUFunctor_iso`, `toCDUFunctorCat_ofCDUFunctor_eq_of_strict`, `strictBNEquiv`.
- Section 3, category `BN G` (`lines 723-726`): `BN`, `BN.hom_ext_of`.
-/

public section

universe u w u' v'

namespace Papers.arxiv_1811_08338

open CategoryTheory PaperLib.CategoryTheory
open MonoidalCategory BraidedCategory ComonObj CopyDiscardCategory
open ProbabilityTheory

section PropImaps

variable {V : Type u} {G : OrderedDAG V}

private lemma eqToHom_tensorHom {C : Type u'} [Category.{v'} C] [MonoidalCategory.{v'} C]
    {X₁ Y₁ X₂ Y₂ : C} (h₁ : X₁ = Y₁) (h₂ : X₂ = Y₂) :
    eqToHom h₁ ⊗ₘ eqToHom h₂ = eqToHom (congrArg₂ (· ⊗ ·) h₁ h₂) := by
  subst h₁; subst h₂; simp

/-- Canonical isomorphism `wordEval (fun a ↦ F.obj (FreeCDU.of a)) l ≅
F.obj ((quotientFunctor (dagSig G)).obj ⟨wordFM l⟩)` for any strong monoidal functor `F` out of
`Syn G`. -/
@[expose] def wordObjIso {D : Type u'} [Category.{v'} D] [MonoidalCategory.{v'} D]
    (F : Syn G ⥤ D) [F.Monoidal] :
    ∀ l : List V,
      wordEval (fun a ↦ F.obj (FreeCDU.of (S := dagSig G) a)) l ≅
        F.obj ((FreeCDU.quotientFunctor (dagSig G)).obj ⟨wordFM l⟩)
  | [] => Functor.Monoidal.εIso F
  | [a] => Iso.refl (F.obj (FreeCDU.of (S := dagSig G) a))
  | a :: b :: t =>
    (Iso.refl (F.obj (FreeCDU.of (S := dagSig G) a)) ⊗ᵢ wordObjIso F (b :: t)) ≪≫
      Functor.Monoidal.μIso F (FreeCDU.of (S := dagSig G) a)
        ((FreeCDU.quotientFunctor (dagSig G)).obj ⟨wordFM (b :: t)⟩)

@[simp] theorem wordObjIso_nil_hom {D : Type u'} [Category.{v'} D] [MonoidalCategory.{v'} D]
    (F : Syn G ⥤ D) [F.Monoidal] :
    (wordObjIso (G := G) F []).hom = Functor.LaxMonoidal.ε F := rfl

@[simp] theorem wordObjIso_singleton_hom {D : Type u'} [Category.{v'} D] [MonoidalCategory.{v'} D]
    (F : Syn G ⥤ D) [F.Monoidal] (a : V) :
    (wordObjIso (G := G) F [a]).hom = 𝟙 (F.obj (FreeCDU.of (S := dagSig G) a)) := rfl

@[simp] theorem wordObjIso_cons_cons_hom {D : Type u'} [Category.{v'} D] [MonoidalCategory.{v'} D]
    (F : Syn G ⥤ D) [F.Monoidal] (a b : V) (t : List V) :
    (wordObjIso (G := G) F (a :: b :: t)).hom =
      (𝟙 (F.obj (FreeCDU.of (S := dagSig G) a)) ⊗ₘ (wordObjIso (G := G) F (b :: t)).hom) ≫
        Functor.LaxMonoidal.μ F (FreeCDU.of (S := dagSig G) a)
          ((FreeCDU.quotientFunctor (dagSig G)).obj ⟨wordFM (b :: t)⟩) := rfl

/-- Extract a concrete `FiniteBayesianNetwork G` from any CDU functor `F : BN G`. -/
@[expose] def ofCDUFunctor (F : BN.{u, w} G) : FiniteBayesianNetwork.{u, w} G where
  stateSpace v := F.obj (FreeCDU.of (S := dagSig G) v)
  cpt v := (wordObjIso F.toFunctor (G.parents v)).hom ≫ F.map (FreeCDU.coupon (S := dagSig G) v)

@[simp] theorem ofCDUFunctor_stateSpace (F : BN.{u, w} G) (v : V) :
    (ofCDUFunctor F).stateSpace v = F.obj (FreeCDU.of (S := dagSig G) v) := rfl

@[simp] theorem ofCDUFunctor_cpt (F : BN.{u, w} G) (v : V) :
    (ofCDUFunctor F).cpt v =
      (wordObjIso F.toFunctor (G.parents v)).hom ≫ F.map (FreeCDU.coupon (S := dagSig G) v) := rfl

private lemma wordObjIso_toCDUFunctor_hom (bn : FiniteBayesianNetwork.{u, w} G) (l : List V) :
    (wordObjIso bn.toCDUFunctor l).hom = eqToHom (projectObj_wordFM bn.stateSpace l).symm := by
  match l with
  | [] => exact (wordObjIso_nil_hom _).trans (bn.toCDUFunctor_ε.trans rfl)
  | [a] => exact (wordObjIso_singleton_hom _ a).trans rfl
  | a :: b :: t =>
    refine (wordObjIso_cons_cons_hom _ a b t).trans ?_
    refine (congrArg₂ (· ≫ ·)
      (congrArg (MonoidalCategory.tensorHom (𝟙 _)) (wordObjIso_toCDUFunctor_hom bn (b :: t)))
      (bn.toCDUFunctor_μ _ _)).trans ?_
    refine (Category.comp_id _).trans ?_
    exact (congrArg (MonoidalCategory.tensorHom ·
      (eqToHom (projectObj_wordFM bn.stateSpace (b :: t)).symm))
      (rfl : 𝟙 (bn.toCDUFunctor.obj (FreeCDU.of (S := dagSig G) a)) =
        eqToHom (bn.toCDUFunctor_obj_of a))).trans
      (eqToHom_tensorHom (bn.toCDUFunctor_obj_of a) (projectObj_wordFM bn.stateSpace (b :: t)).symm)

/-- Strict left-inverse property: extracting a `FiniteBayesianNetwork` from
`bn.toCDUFunctorCat` recovers `bn` strictly. -/
theorem ofCDUFunctor_toCDUFunctorCat (bn : FiniteBayesianNetwork.{u, w} G) :
    ofCDUFunctor bn.toCDUFunctorCat = bn := by
  refine FiniteBayesianNetwork.ext rfl (heq_of_eq (funext fun v ↦ ?_))
  refine (congrArg (· ≫ bn.toCDUFunctor.map (FreeCDU.coupon (S := dagSig G) v))
    (wordObjIso_toCDUFunctor_hom bn (G.parents v))).trans ?_
  refine (congrArg (eqToHom (projectObj_wordFM bn.stateSpace (G.parents v)).symm ≫ ·)
    (bn.toCDUFunctor_map_coupon v)).trans ?_
  refine (eqToHom_trans_assoc _ _ (bn.cpt v)).trans ?_
  exact (congrArg (· ≫ bn.cpt v) (rfl : eqToHom _ = 𝟙 _)).trans (Category.id_comp _)

private noncomputable def ofCDUObjIso (F : BN.{u, w} G) (a : (dagSig G).Obj) :
    (ofCDUFunctor F).toCDUFunctor.obj (FreeCDU.of a) ≅ F.toFunctor.obj (FreeCDU.of a) :=
  eqToIso rfl

private lemma wordIso_toCDUFunctor_hom (F : BN.{u, w} G) :
    ∀ l : List V,
      (FreeCDU.wordIso (ofCDUFunctor F).toCDUFunctor F.toFunctor (ofCDUObjIso F)
          (wordFM l)).hom =
        eqToHom (projectObj_wordFM (ofCDUFunctor F).stateSpace l) ≫ (wordObjIso F.toFunctor l).hom
  | [] =>
    (FreeCDU.wordIso_tensorUnit_hom _ _ _).trans
      ((congrArg (· ≫ Functor.LaxMonoidal.ε F.toFunctor)
        (ofCDUFunctor F).toCDUFunctor_η).trans
        ((Category.id_comp _).trans
          ((Category.id_comp _).symm.trans
            (congrArg (𝟙 _ ≫ ·) (wordObjIso_nil_hom F.toFunctor).symm))))
  | [a] => by
    have hw : (FreeCDU.wordIso _ _ (ofCDUObjIso F) (wordFM [a])).hom =
        𝟙 (F.obj (FreeCDU.of (S := dagSig G) a)) :=
      congrArg Iso.hom (FreeCDU.wordIso_of _ F.toFunctor (ofCDUObjIso F) (a : (dagSig G).Obj))
    exact hw.trans ((Category.comp_id _).symm.trans
      (congrArg₂ (· ≫ ·) rfl (wordObjIso_singleton_hom F.toFunctor a).symm))
  | a :: b :: t => by
    have ih := wordIso_toCDUFunctor_hom F (b :: t)
    have hw : (FreeCDU.wordIso _ _ (ofCDUObjIso F) (wordFM [a])).hom =
        𝟙 (F.obj (FreeCDU.of (S := dagSig G) a)) :=
      congrArg Iso.hom (FreeCDU.wordIso_of _ F.toFunctor (ofCDUObjIso F) (a : (dagSig G).Obj))
    refine (FreeCDU.wordIso_tensor_hom (ofCDUFunctor F).toCDUFunctor F.toFunctor (ofCDUObjIso F)
      (TauCeti.TensorSignature.FreeMonoidal.of (S := cduSig (dagSig G)) (a : (dagSig G).Obj))
      ⟨wordFM (b :: t)⟩).trans ?_
    refine (congrArg (· ≫ _) ((ofCDUFunctor F).toCDUFunctor_δ _ _)).trans ?_
    refine (Category.id_comp _).trans ?_
    refine (congrArg (· ≫ _)
      (congrArg₂ (MonoidalCategory.tensorHom (C := FinStoch.{w})) hw ih)).trans ?_
    have hcomp : 𝟙 (F.obj (FreeCDU.of (S := dagSig G) a)) ⊗ₘ
          (eqToHom (projectObj_wordFM (ofCDUFunctor F).stateSpace (b :: t)) ≫
            (wordObjIso F.toFunctor (b :: t)).hom) =
        (𝟙 (F.obj (FreeCDU.of (S := dagSig G) a)) ⊗ₘ
            eqToHom (projectObj_wordFM (ofCDUFunctor F).stateSpace (b :: t))) ≫
          (𝟙 (F.obj (FreeCDU.of (S := dagSig G) a)) ⊗ₘ (wordObjIso F.toFunctor (b :: t)).hom) :=
      (congrArg (MonoidalCategory.tensorHom · _) (Category.id_comp _).symm).trans
        (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).symm
    refine (congrArg (· ≫ _) hcomp).trans ((Category.assoc _ _ _).trans ?_)
    refine congrArg₂ (· ≫ ·) ?_ (wordObjIso_cons_cons_hom F.toFunctor a b t).symm
    exact (congrArg (MonoidalCategory.tensorHom ·
      (eqToHom (projectObj_wordFM (ofCDUFunctor F).stateSpace (b :: t))))
      (rfl : 𝟙 (F.obj (FreeCDU.of (S := dagSig G) a)) =
        eqToHom (rfl : (ofCDUFunctor F).stateSpace a = _))).trans
      (eqToHom_tensorHom (rfl : (ofCDUFunctor F).stateSpace a = _)
        (projectObj_wordFM (ofCDUFunctor F).stateSpace (b :: t)))

/-- Every CDU functor `F : BN G` is monoidally naturally isomorphic to
`(ofCDUFunctor F).toCDUFunctorCat` in `BN G`. -/
noncomputable def toCDUFunctorCat_ofCDUFunctor_iso (F : BN.{u, w} G) :
    (ofCDUFunctor F).toCDUFunctorCat ≅ F := by
  have he : ∀ v : (dagSig G).Coupon,
      (ofCDUFunctor F).toCDUFunctor.map (FreeCDU.coupon v) ≫
          (FreeCDU.wordIso _ F.toFunctor (ofCDUObjIso F) ((dagSig G).tgt v)).hom =
        (FreeCDU.wordIso _ F.toFunctor (ofCDUObjIso F) ((dagSig G).src v)).hom ≫
          F.toFunctor.map (FreeCDU.coupon v) := fun v ↦ by
    have htgt : (FreeCDU.wordIso _ F.toFunctor (ofCDUObjIso F) ((dagSig G).tgt v)).hom =
        𝟙 (F.obj (FreeCDU.of (S := dagSig G) v)) :=
      congrArg Iso.hom (FreeCDU.wordIso_of _ F.toFunctor (ofCDUObjIso F) v)
    refine (congrArg₂ (· ≫ ·) ((ofCDUFunctor F).toCDUFunctor_map_coupon v) htgt).trans ?_
    refine (Category.comp_id _).trans ?_
    refine (congrArg (eqToHom (projectObj_wordFM _ _) ≫ ·)
      (ofCDUFunctor_cpt F v).symm).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ F.toFunctor.map (FreeCDU.coupon v))
        (wordIso_toCDUFunctor_hom F (G.parents v)).symm)
  have hc : ∀ a : (dagSig G).Obj,
      Δ[(ofCDUFunctor F).toCDUFunctor.obj (FreeCDU.of a)] ≫
          ((ofCDUObjIso F a).hom ⊗ₘ (ofCDUObjIso F a).hom) =
        (ofCDUObjIso F a).hom ≫ Δ[F.toFunctor.obj (FreeCDU.of a)] := fun a ↦ by
    change Δ[F.toFunctor.obj (FreeCDU.of a)] ≫ (𝟙 _ ⊗ₘ 𝟙 _) = 𝟙 _ ≫ Δ[_]; simp
  have hd : ∀ a : (dagSig G).Obj,
      ε[(ofCDUFunctor F).toCDUFunctor.obj (FreeCDU.of a)] =
        (ofCDUObjIso F a).hom ≫ ε[F.toFunctor.obj (FreeCDU.of a)] := fun a ↦ by
    change ε[F.toFunctor.obj (FreeCDU.of a)] = 𝟙 _ ≫ ε[_]; simp
  have hu : ∀ a : (dagSig G).Obj,
      CDUCategory.uniform ((ofCDUFunctor F).toCDUFunctor.obj (FreeCDU.of a)) ≫
          (ofCDUObjIso F a).hom =
        CDUCategory.uniform (F.toFunctor.obj (FreeCDU.of a)) := fun a ↦ by
    change CDUCategory.uniform (F.toFunctor.obj (FreeCDU.of a)) ≫ 𝟙 _ = _; simp
  exact @CDUFunctorCat.isoMk _ _ _ _ _ _ _ _ (ofCDUFunctor F).toCDUFunctorCat F
    (FreeCDU.monoidalNatIso _ F.toFunctor (ofCDUObjIso F) he hc hd hu)
    (FreeCDU.instIsMonoidalMonoidalNatIso _ F.toFunctor (ofCDUObjIso F) he hc hd hu)

private lemma toCDUFunctorCat_ofCDUFunctor_iso_hom_app (F : BN.{u, w} G) (Z : Syn G) :
    (CDUFunctorCat.homNat (toCDUFunctorCat_ofCDUFunctor_iso F).hom).app Z =
      (FreeCDU.wordIso _ F.toFunctor (ofCDUObjIso F) Z.as.as).hom := by
  dsimp only [toCDUFunctorCat_ofCDUFunctor_iso, CDUFunctorCat.isoMk_hom_homNat]
  exact FreeCDU.monoidalNatIso_hom_app _ F.toFunctor (ofCDUObjIso F) _ _ _ _ Z

private lemma laxMonoidal_eq {C : Type u'} {D : Type*} [Category.{v'} C] [Category D]
    [MonoidalCategory.{v'} C] [MonoidalCategory D] (F : C ⥤ D) (l₁ l₂ : F.LaxMonoidal)
    (hε : l₁.ε = l₂.ε) (hμ : l₁.μ = l₂.μ) : l₁ = l₂ := by
  cases l₁; cases l₂; cases hε; cases hμ; rfl

private lemma oplaxMonoidal_eq {C : Type u'} {D : Type*} [Category.{v'} C] [Category D]
    [MonoidalCategory.{v'} C] [MonoidalCategory D] (F : C ⥤ D) (o₁ o₂ : F.OplaxMonoidal)
    (hη : o₁.η = o₂.η) (hδ : o₁.δ = o₂.δ) : o₁ = o₂ := by
  cases o₁; cases o₂; cases hη; cases hδ; rfl

private lemma monoidal_eq {C : Type u'} {D : Type*} [Category.{v'} C] [Category D]
    [MonoidalCategory.{v'} C] [MonoidalCategory D] (F : C ⥤ D) (m₁ m₂ : F.Monoidal)
    (hl : m₁.toLaxMonoidal = m₂.toLaxMonoidal)
    (ho : m₁.toOplaxMonoidal = m₂.toOplaxMonoidal) : m₁ = m₂ := by
  cases m₁; cases m₂; dsimp at hl ho; cases hl; cases ho; rfl

private lemma braided_eq {C : Type u'} {D : Type*} [Category.{v'} C] [Category D]
    [MonoidalCategory.{v'} C] [MonoidalCategory D]
    [BraidedCategory.{v'} C] [BraidedCategory D] (F : C ⥤ D) (b₁ b₂ : F.Braided)
    (hm : b₁.toMonoidal = b₂.toMonoidal) : b₁ = b₂ := by
  cases b₁; cases b₂; dsimp at hm; cases hm; rfl

private lemma cduFunctor_eq_of_strict {C : Type u'} {D : Type*} [Category.{v'} C] [Category D]
    [MonoidalCategory.{v'} C] [MonoidalCategory D] [CDUCategory.{v'} C] [CDUCategory D]
    (F : C ⥤ D) (c₁ c₂ : CDUFunctor F)
    (h₁ : @IsStrictMonoidal _ _ _ _ _ _ F c₁.toMonoidal)
    (h₂ : @IsStrictMonoidal _ _ _ _ _ _ F c₂.toMonoidal) : c₁ = c₂ := by
  have hl : c₁.toMonoidal.toLaxMonoidal = c₂.toMonoidal.toLaxMonoidal :=
    laxMonoidal_eq F _ _
      ((@IsStrictMonoidal.ε_eq _ _ _ _ _ _ F c₁.toMonoidal h₁).trans
        (@IsStrictMonoidal.ε_eq _ _ _ _ _ _ F c₂.toMonoidal h₂).symm)
      (funext fun X ↦ funext fun Y ↦
        (@IsStrictMonoidal.μ_eq _ _ _ _ _ _ F c₁.toMonoidal h₁ X Y).trans
          (@IsStrictMonoidal.μ_eq _ _ _ _ _ _ F c₂.toMonoidal h₂ X Y).symm)
  have ho : c₁.toMonoidal.toOplaxMonoidal = c₂.toMonoidal.toOplaxMonoidal :=
    oplaxMonoidal_eq F _ _
      ((@IsStrictMonoidal.η_eq _ _ _ _ _ _ F c₁.toMonoidal h₁).trans
        (@IsStrictMonoidal.η_eq _ _ _ _ _ _ F c₂.toMonoidal h₂).symm)
      (funext fun X ↦ funext fun Y ↦
        (@IsStrictMonoidal.δ_eq _ _ _ _ _ _ F c₁.toMonoidal h₁ X Y).trans
          (@IsStrictMonoidal.δ_eq _ _ _ _ _ _ F c₂.toMonoidal h₂ X Y).symm)
  have hm := monoidal_eq F c₁.toMonoidal c₂.toMonoidal hl ho
  have hb := braided_eq F c₁.toBraided c₂.toBraided hm
  cases c₁; cases c₂; dsimp at hb; cases hb; rfl

private lemma cduFunctorCat_ext {C : Type u'} {D : Type*} [Category.{v'} C] [Category D]
    [MonoidalCategory.{v'} C] [MonoidalCategory D] [CDUCategory.{v'} C] [CDUCategory D]
    {F G' : CDUFunctorCat C D} (hfun : F.toFunctor = G'.toFunctor)
    (h₁ : IsStrictMonoidal F.toFunctor) (h₂ : IsStrictMonoidal G'.toFunctor) : F = G' := by
  cases F with | mk Ffun Fcdu => cases G' with | mk Gfun Gcdu =>
  dsimp at hfun h₁ h₂; subst hfun
  exact congrArg _ (cduFunctor_eq_of_strict Ffun Fcdu Gcdu h₁ h₂)

private lemma wordIso_strict_eqToHom (F₁ F₂ : Syn G ⥤ FinStoch.{w})
    [F₁.Monoidal] [F₂.Monoidal] (h₁ : IsStrictMonoidal F₁) (h₂ : IsStrictMonoidal F₂)
    (hobj_of : ∀ a : V, F₁.obj (FreeCDU.of (S := dagSig G) a) =
      F₂.obj (FreeCDU.of (S := dagSig G) a)) :
    ∀ W : FreeMonoidalCategory V,
      ∃ hW : F₁.obj ((FreeCDU.quotientFunctor (dagSig G)).obj ⟨W⟩) =
          F₂.obj ((FreeCDU.quotientFunctor (dagSig G)).obj ⟨W⟩),
        (FreeCDU.wordIso F₁ F₂ (fun a ↦ eqToIso (hobj_of a)) W).hom = eqToHom hW
  | .unit => ⟨h₁.obj_unit.trans h₂.obj_unit.symm, by
    change (FreeCDU.wordIso F₁ F₂ _ (𝟙_ (cduSig (dagSig G)).FreeMonoidal).as).hom = _
    rw [FreeCDU.wordIso_tensorUnit_hom, h₁.η_eq, h₂.ε_eq, eqToHom_trans]; rfl⟩
  | .of a => ⟨hobj_of a,
    congrArg Iso.hom (FreeCDU.wordIso_of F₁ F₂ (fun x ↦ eqToIso (hobj_of x)) (a : (dagSig G).Obj))⟩
  | .tensor W₁ W₂ => by
    rcases wordIso_strict_eqToHom F₁ F₂ h₁ h₂ hobj_of W₁ with ⟨hW₁, ih₁⟩
    rcases wordIso_strict_eqToHom F₁ F₂ h₁ h₂ hobj_of W₂ with ⟨hW₂, ih₂⟩
    refine ⟨(h₁.obj_tensor _ _).trans ((congrArg₂ (· ⊗ ·) hW₁ hW₂).trans (h₂.obj_tensor _ _).symm),
      ?_⟩
    change (FreeCDU.wordIso F₁ F₂ _ (⟨W₁⟩ ⊗ ⟨W₂⟩ : (cduSig (dagSig G)).FreeMonoidal).as).hom = _
    rw [FreeCDU.wordIso_tensor_hom]
    simp_rw [h₁.δ_eq, h₂.μ_eq]
    rw [ih₁, ih₂, eqToHom_tensorHom, eqToHom_trans_assoc, eqToHom_trans]; rfl

/-- Strict right-inverse property: every strict CDU functor `F : BN G` is strictly equal to
`(ofCDUFunctor F).toCDUFunctorCat`. -/
theorem toCDUFunctorCat_ofCDUFunctor_eq_of_strict (F : BN.{u, w} G)
    (hF : IsStrictMonoidal F.toFunctor) : (ofCDUFunctor F).toCDUFunctorCat = F := by
  have h₁ : IsStrictMonoidal (ofCDUFunctor F).toCDUFunctor :=
    isStrictMonoidal_toCDUFunctor (ofCDUFunctor F)
  have hobj : ∀ X : Syn G, (ofCDUFunctor F).toCDUFunctor.obj X = F.toFunctor.obj X := fun X ↦
    (wordIso_strict_eqToHom (ofCDUFunctor F).toCDUFunctor F.toFunctor h₁ hF (fun _ ↦ rfl)
      X.as.as).1
  have hmap : ∀ (X Y : Syn G) (f : X ⟶ Y),
      (ofCDUFunctor F).toCDUFunctor.map f =
        eqToHom (hobj X) ≫ F.toFunctor.map f ≫ eqToHom (hobj Y).symm := fun X Y f ↦ by
    have hnat : (ofCDUFunctor F).toCDUFunctor.map f ≫
          (FreeCDU.wordIso (ofCDUFunctor F).toCDUFunctor F.toFunctor
            (ofCDUObjIso F) Y.as.as).hom =
        (FreeCDU.wordIso (ofCDUFunctor F).toCDUFunctor F.toFunctor
          (ofCDUObjIso F) X.as.as).hom ≫ F.toFunctor.map f := by
      have h := (CDUFunctorCat.homNat (toCDUFunctorCat_ofCDUFunctor_iso F).hom).naturality f
      rwa [toCDUFunctorCat_ofCDUFunctor_iso_hom_app,
        toCDUFunctorCat_ofCDUFunctor_iso_hom_app] at h
    have hX : (FreeCDU.wordIso (ofCDUFunctor F).toCDUFunctor F.toFunctor
          (ofCDUObjIso F) X.as.as).hom = eqToHom (hobj X) :=
      (congrArg (fun e ↦ (FreeCDU.wordIso _ F.toFunctor e X.as.as).hom)
        (funext fun _ ↦ Iso.ext rfl)).trans
        (wordIso_strict_eqToHom _ F.toFunctor h₁ hF (fun _ ↦ rfl) X.as.as).2
    have hY : (FreeCDU.wordIso (ofCDUFunctor F).toCDUFunctor F.toFunctor
          (ofCDUObjIso F) Y.as.as).hom = eqToHom (hobj Y) :=
      (congrArg (fun e ↦ (FreeCDU.wordIso _ F.toFunctor e Y.as.as).hom)
        (funext fun _ ↦ Iso.ext rfl)).trans
        (wordIso_strict_eqToHom _ F.toFunctor h₁ hF (fun _ ↦ rfl) Y.as.as).2
    rw [hX, hY] at hnat
    simpa [Category.assoc] using congrArg (· ≫ eqToHom (hobj Y).symm) hnat
  exact cduFunctorCat_ext (CategoryTheory.Functor.ext hobj hmap) h₁ hF

/-- Explicit bijection between `FiniteBayesianNetwork G` and strict CDU functors in `BN G`. -/
noncomputable def strictBNEquiv (G : OrderedDAG V) :
    FiniteBayesianNetwork.{u, w} G ≃ {F : BN.{u, w} G // IsStrictMonoidal F.toFunctor} where
  toFun bn := ⟨bn.toCDUFunctorCat, isStrictMonoidal_toCDUFunctor bn⟩
  invFun F := ofCDUFunctor F.1
  left_inv bn := ofCDUFunctor_toCDUFunctorCat bn
  right_inv F := Subtype.ext (toCDUFunctorCat_ofCDUFunctor_eq_of_strict F.1 F.2)

/-- Morphisms in `BN G` are uniquely determined by their components on generating objects
`FreeCDU.of v`. -/
theorem BN.hom_ext_of {F G' : BN.{u, w} G} {α β : F ⟶ G'}
    (h : ∀ v : V,
      (CDUFunctorCat.homNat α).app (FreeCDU.of (S := dagSig G) v) =
        (CDUFunctorCat.homNat β).app (FreeCDU.of (S := dagSig G) v)) : α = β :=
  CDUFunctorCat.hom_ext (FreeCDU.natTrans_ext h)

end PropImaps

end Papers.arxiv_1811_08338
