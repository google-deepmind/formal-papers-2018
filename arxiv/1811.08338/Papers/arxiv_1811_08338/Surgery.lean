module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, Aleks Kissinger, Fabio Zanasi,
   "Causal Inference by String Diagram Surgery", arXiv:1811.08338 (v1),
   https://arxiv.org/abs/1811.08338. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1811_08338.JointDiagram
public import Papers.arxiv_1811_08338.BayesianNetwork

/-!
# Diagram Surgery and Intervention Endofunctors (`arXiv:1811.08338v1`, Section 5)

Formalization of string diagram surgery (`synCut`), the induced idempotent intervention
endofunctor `cut` on `BN G`, concrete CPT surgery `FiniteBayesianNetwork.cut`, and the
mutilated-DAG truncated factorization bridge for interventional joint distributions, under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_1811_08338.synCut`: syntactic CDU surgery endofunctor `Syn G ⥤ Syn G` replacing
  generator `A` by discarding parent wires followed by the uniform state on `A`.
- `Papers.arxiv_1811_08338.wordCounit`, `Papers.arxiv_1811_08338.counit_wordEval`,
  `Papers.arxiv_1811_08338.synCut_map_couponEval_self_wirewise`: wire-by-wire counit equivalence
  matching the cut-channel diagram.
- `Papers.arxiv_1811_08338.avoidsCoupon_synCut`,
  `Papers.arxiv_1811_08338.synCut_map_eq_of_avoids`,
  `Papers.arxiv_1811_08338.synCut_comp_self`: coupon-avoidance preservation and strict
  idempotence of `synCut`.
- `Papers.arxiv_1811_08338.cut`, `Papers.arxiv_1811_08338.cut_obj_idem`,
  `Papers.arxiv_1811_08338.cut_idem_iso`, `Papers.arxiv_1811_08338.cut_comp_self`: idempotent
  intervention endofunctor `BN G ⥤ BN G`.
- `Papers.arxiv_1811_08338.FiniteBayesianNetwork.cut`,
  `Papers.arxiv_1811_08338.FiniteBayesianNetwork.cut_toCDUFunctorCat`,
  `Papers.arxiv_1811_08338.FiniteBayesianNetwork.cut_idem`: concrete Bayesian network surgery
  agreeing strictly with `cut`.
- `Papers.arxiv_1811_08338.jointState_cut`,
  `Papers.arxiv_1811_08338.jointDist_cut_apply`,
  `Papers.arxiv_1811_08338.hasBayesianFactorization_deleteInEdges_jointDist_cut`: interventional
  joint state, product formula, and truncated factorization over `G.digraph.deleteInEdges {A}`.

## Source correspondence

`causal-strings.tex` (`arXiv:1811.08338v1`):
- Section 5, Definition 5.1 (`lines 936-985`, `figures/channelCut.tikz`): `synCut`, `wordCounit`,
  `counit_wordEval`, `synCut_map_couponEval_self_wirewise`, `cut`, `cut_comp_self`,
  `FiniteBayesianNetwork.cut`, `FiniteBayesianNetwork.cut_toCDUFunctorCat`,
  `jointState_cut`, `jointDist_cut_apply`,
  `hasBayesianFactorization_deleteInEdges_jointDist_cut`.
-/

public section

universe u w u' v'

namespace Papers.arxiv_1811_08338

open CategoryTheory PaperLib.CategoryTheory
open MonoidalCategory BraidedCategory ComonObj CopyDiscardCategory
open ProbabilityTheory
open scoped NNReal BigOperators

/-! ### 1. Syntactic Surgery Endofunctor `synCut` -/

section SyntacticSurgery

variable {V : Type u}

/-- Syntactic diagram surgery endofunctor `Syn G ⥤ Syn G` at node `A`: fixes all objects,
replaces coupon `A` with discarding its parent wires followed by the uniform state on `A`, and
leaves every other coupon `g ≠ A` unchanged. -/
@[expose] def synCut [DecidableEq V] (G : OrderedDAG V) (A : V) : Syn G ⥤ Syn G :=
  FreeCDU.lift (S := dagSig G) (FreeCDU.of (S := dagSig G)) fun (g : V) ↦
    if g = A then
      eqToHom (FreeCDU.projectObj_of ((dagSig G).src g)) ≫
        ε[(FreeCDU.quotientFunctor (dagSig G)).obj ⟨(dagSig G).src g⟩] ≫
        CDUCategory.uniform (synOf G g)
    else
      eqToHom (FreeCDU.projectObj_of ((dagSig G).src g)) ≫ FreeCDU.coupon (S := dagSig G) g

section SynCutAPI

variable [DecidableEq V] (G : OrderedDAG V) (A : V)

/-- Definitional equation for `synCut G A`. -/
theorem synCut_def :
    synCut G A =
      FreeCDU.lift (S := dagSig G) (FreeCDU.of (S := dagSig G)) (fun (g : V) ↦
        if g = A then
          eqToHom (FreeCDU.projectObj_of ((dagSig G).src g)) ≫
            ε[(FreeCDU.quotientFunctor (dagSig G)).obj ⟨(dagSig G).src g⟩] ≫
            CDUCategory.uniform (synOf G g)
        else
          eqToHom (FreeCDU.projectObj_of ((dagSig G).src g)) ≫
            FreeCDU.coupon (S := dagSig G) g) :=
  rfl

/-- `synCut G A` is a CDU functor. -/
instance instCDUFunctorSynCut : CDUFunctor (synCut G A) :=
  FreeCDU.instCDUFunctorLift _ _

/-- `synCut G A` preserves the tensor unit comparison strictly. -/
@[simp] theorem synCut_ε : Functor.LaxMonoidal.ε (synCut G A) = 𝟙 _ := FreeCDU.lift_ε _ _

/-- `synCut G A` preserves the oplax tensor unit comparison strictly. -/
@[simp] theorem synCut_η : Functor.OplaxMonoidal.η (synCut G A) = 𝟙 _ := FreeCDU.lift_η _ _

/-- `synCut G A` preserves the tensorator comparison strictly. -/
@[simp] theorem synCut_μ (X Y : Syn G) : Functor.LaxMonoidal.μ (synCut G A) X Y = 𝟙 _ :=
  FreeCDU.lift_μ _ _ X Y

/-- `synCut G A` preserves the oplax tensorator comparison strictly. -/
@[simp] theorem synCut_δ (X Y : Syn G) : Functor.OplaxMonoidal.δ (synCut G A) X Y = 𝟙 _ :=
  FreeCDU.lift_δ _ _ X Y

/-- `synCut G A` fixes generating objects `FreeCDU.of v`. -/
@[simp] theorem synCut_obj_of (v : V) :
    (synCut G A).obj (FreeCDU.of (S := dagSig G) v) = FreeCDU.of (S := dagSig G) v := rfl

/-- `synCut G A` fixes `synOf G v`. -/
@[simp] theorem synCut_obj_synOf (v : V) : (synCut G A).obj (synOf G v) = synOf G v := rfl

/-- `synCut G A` preserves the tensor unit object strictly. -/
@[simp] theorem synCut_obj_tensorUnit : (synCut G A).obj (𝟙_ (Syn G)) = 𝟙_ (Syn G) := rfl

/-- `synCut G A` preserves tensor products of objects strictly. -/
@[simp] theorem synCut_obj_tensor (X Y : Syn G) :
    (synCut G A).obj (X ⊗ Y) = (synCut G A).obj X ⊗ (synCut G A).obj Y := rfl

/-- `synCut G A` fixes every object of `Syn G`. -/
@[simp] theorem synCut_obj (X : Syn G) : (synCut G A).obj X = X := FreeCDU.lift_obj_self _ X

/-- `synCut G A` fixes every tensor word `wordEval (synOf G) l`. -/
theorem synCut_obj_wordEval (l : List V) :
    (synCut G A).obj (wordEval (synOf G) l) = wordEval (synOf G) l :=
  synCut_obj G A _

/-- `synCut G A` is a strict monoidal endofunctor on `Syn G`. -/
theorem isStrictMonoidal_synCut : IsStrictMonoidal (synCut G A) where
  obj_unit := rfl
  obj_tensor _ _ := rfl
  ε_eq := (synCut_ε G A).trans rfl
  μ_eq X Y := (synCut_μ G A X Y).trans rfl

/-- `synCut G A` strictly preserves tensor products of morphisms. -/
theorem synCut_map_tensor {X₁ Y₁ X₂ Y₂ : Syn G} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (synCut G A).map (f ⊗ₘ g) = (synCut G A).map f ⊗ₘ (synCut G A).map g := by
  have h := Functor.Monoidal.map_tensor (synCut G A) f g
  simp only [synCut_δ, synCut_μ, synCut_obj_tensor, Category.id_comp, Category.comp_id] at h
  exact h

/-- `synCut G A` commutes with left whiskering. -/
theorem synCut_map_whiskerLeft (X : Syn G) {Y Z : Syn G} (f : Y ⟶ Z) :
    (synCut G A).map (X ◁ f) = (synCut G A).obj X ◁ (synCut G A).map f := by
  have h := Functor.Monoidal.map_whiskerLeft (synCut G A) X f
  simp only [synCut_δ, synCut_μ, synCut_obj_tensor, Category.id_comp, Category.comp_id] at h
  exact h

/-- `synCut G A` commutes with right whiskering. -/
theorem synCut_map_whiskerRight {X Y : Syn G} (f : X ⟶ Y) (Z : Syn G) :
    (synCut G A).map (f ▷ Z) = (synCut G A).map f ▷ (synCut G A).obj Z := by
  have h := Functor.Monoidal.map_whiskerRight (synCut G A) f Z
  simp only [synCut_δ, synCut_μ, synCut_obj_tensor, Category.id_comp, Category.comp_id] at h
  exact h

/-- `synCut G A` preserves copy morphisms. -/
theorem synCut_map_comul (X : Syn G) : (synCut G A).map Δ[X] = Δ[(synCut G A).obj X] := by
  have h := CDUFunctor.map_comul (F := synCut G A) X
  simp only [synCut_μ, synCut_obj_tensor, Category.comp_id] at h; exact h

/-- `synCut G A` preserves discard morphisms. -/
theorem synCut_map_counit (X : Syn G) : (synCut G A).map ε[X] = ε[(synCut G A).obj X] := by
  have h := CDUFunctor.map_counit (F := synCut G A) X
  simp only [synCut_ε, synCut_obj_tensorUnit, Category.comp_id] at h; exact h

/-- `synCut G A` preserves uniform states. -/
theorem synCut_map_uniform (X : Syn G) :
    (synCut G A).map (CDUCategory.uniform X) = CDUCategory.uniform ((synCut G A).obj X) := by
  have h := CDUFunctor.map_uniform (F := synCut G A) X
  simp only [synCut_η, synCut_obj_tensorUnit, Category.id_comp] at h; exact h

/-- `synCut G A` preserves associators strictly. -/
theorem synCut_map_associator (X Y Z : Syn G) :
    (synCut G A).map (α_ X Y Z).hom =
      (α_ ((synCut G A).obj X) ((synCut G A).obj Y) ((synCut G A).obj Z)).hom := by
  simpa [synCut_δ, synCut_μ] using Functor.Monoidal.map_associator (synCut G A) X Y Z

/-- `synCut G A` preserves left unitors strictly. -/
theorem synCut_map_leftUnitor (X : Syn G) :
    (synCut G A).map (λ_ X).hom = (λ_ ((synCut G A).obj X)).hom := by
  simpa [synCut_δ, synCut_η] using Functor.Monoidal.map_leftUnitor (synCut G A) X

/-- `synCut G A` preserves right unitors strictly. -/
theorem synCut_map_rightUnitor (X : Syn G) :
    (synCut G A).map (ρ_ X).hom = (ρ_ ((synCut G A).obj X)).hom := by
  simpa [synCut_δ, synCut_η] using Functor.Monoidal.map_rightUnitor (synCut G A) X

/-- `synCut G A` preserves braidings strictly. -/
theorem synCut_map_braiding (X Y : Syn G) :
    (synCut G A).map (β_ X Y).hom = (β_ ((synCut G A).obj X) ((synCut G A).obj Y)).hom := by
  simp

private lemma synCut_map_inv_of_hom {X Y : Syn G} (e : X ≅ Y)
    {e' : (synCut G A).obj X ≅ (synCut G A).obj Y}
    (hhom : (synCut G A).map e.hom = e'.hom) :
    (synCut G A).map e.inv = e'.inv := by
  rw [← Category.comp_id ((synCut G A).map e.inv), ← e'.hom_inv_id, ← hhom, ← Category.assoc,
    ← Functor.map_comp, e.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- Action of `synCut G A` on the cut coupon `A` itself (quotient-object counit form). -/
theorem synCut_map_coupon_self :
    (synCut G A).map (FreeCDU.coupon (S := dagSig G) A) =
      eqToHom (FreeCDU.projectObj_of ((dagSig G).src A)) ≫
        ε[(FreeCDU.quotientFunctor (dagSig G)).obj ⟨(dagSig G).src A⟩] ≫
        CDUCategory.uniform (synOf G A) := by
  refine (FreeCDU.lift_map_coupon (S := dagSig G) (FreeCDU.of (S := dagSig G)) _ A).trans ?_
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Action of `synCut G A` on the cut coupon `A` without intermediate `eqToHom`. -/
theorem synCut_map_coupon_self_counit :
    (synCut G A).map (FreeCDU.coupon (S := dagSig G) A) =
      ε[FreeMonoidalCategory.projectObj (FreeCDU.of (S := dagSig G)) ((dagSig G).src A)] ≫
        CDUCategory.uniform (synOf G A) := by
  refine (synCut_map_coupon_self G A).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact congrArg (· ≫ CDUCategory.uniform (synOf G A))
    (eqToHom_counit_eq (FreeCDU.projectObj_of ((dagSig G).src A)))

/-- Action of `synCut G A` on any uncut coupon `g ≠ A`. -/
theorem synCut_map_coupon_ne {g : V} (hg : g ≠ A) :
    (synCut G A).map (FreeCDU.coupon (S := dagSig G) g) =
      eqToHom (FreeCDU.projectObj_of ((dagSig G).src g)) ≫ FreeCDU.coupon (S := dagSig G) g := by
  refine (FreeCDU.lift_map_coupon (S := dagSig G) (FreeCDU.of (S := dagSig G)) _ g).trans ?_
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hg

/-- Simplified form of `synCut_map_couponEval_self` using the direct counit on the image
object. -/
theorem synCut_map_couponEval_self_counit :
    (synCut G A).map (couponEval G A) =
      ε[(synCut G A).obj (wordEval (synOf G) (G.parents A))] ≫
        CDUCategory.uniform (synOf G A) := by
  let h₀ : wordEval (synOf G) (G.parents A) =
      (FreeCDU.quotientFunctor (dagSig G)).obj ⟨(dagSig G).src A⟩ :=
    (projectObj_wordFM (synOf G) (G.parents A)).symm.trans
      (FreeCDU.projectObj_of ((dagSig G).src A))
  have h1 := congrArg₂ (· ≫ ·) (CategoryTheory.eqToHom_map (synCut G A) h₀)
    (synCut_map_coupon_self_counit G A)
  exact ((synCut G A).map_comp (eqToHom h₀) (FreeCDU.coupon (S := dagSig G) A)).trans
    (h1.trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ CDUCategory.uniform (synOf G A)) (eqToHom_counit_eq _))))

/-- Action of `synCut G A` on `couponEval G A`: discards all parent wires of `A` and replaces
`A` by the uniform state on `synOf G A`. -/
theorem synCut_map_couponEval_self :
    (synCut G A).map (couponEval G A) =
      eqToHom (synCut_obj G A (wordEval (synOf G) (G.parents A))) ≫
        ε[wordEval (synOf G) (G.parents A)] ≫ CDUCategory.uniform (synOf G A) ≫
        eqToHom (synCut_obj G A (synOf G A)).symm := by
  have hc := (eqToHom_counit_eq (synCut_obj G A (wordEval (synOf G) (G.parents A)))).symm
  have hu : (CDUCategory.uniform (synOf G A) : 𝟙_ (Syn G) ⟶ synOf G A) =
      CDUCategory.uniform (synOf G A) ≫ eqToHom (synCut_obj G A (synOf G A)).symm :=
    (Category.comp_id _).symm.trans
      (congrArg (CDUCategory.uniform (synOf G A) ≫ ·) (eqToHom_refl _ _).symm)
  exact (synCut_map_couponEval_self_counit G A).trans
    ((congrArg₂ (· ≫ ·) hc hu).trans (Category.assoc _ _ _))

/-- Every morphism in the image of `synCut G A` avoids coupon `A`. -/
theorem avoidsCoupon_synCut :
    ∀ {X Y : Syn G} (f : X ⟶ Y),
      FreeCDU.AvoidsCoupon (S := dagSig G) (· ≠ A) ((synCut G A).map f) := by
  intro X Y f
  let P : (dagSig G).Coupon → Prop := fun (g : V) ↦ g ≠ A
  change FreeCDU.AvoidsCoupon (S := dagSig G) P ((synCut G A).map f)
  induction f using FreeCDU.Hom.inductionOn with
  | id _ => rw [CategoryTheory.Functor.map_id]; exact FreeCDU.avoidsCoupon_id P _
  | α_hom _ _ _ => rw [synCut_map_associator]; exact FreeCDU.avoidsCoupon_α_hom P _ _ _
  | α_inv X Y Z =>
    rw [synCut_map_inv_of_hom G A (α_ X Y Z) (synCut_map_associator G A X Y Z)]
    exact FreeCDU.avoidsCoupon_α_inv P _ _ _
  | l_hom _ => rw [synCut_map_leftUnitor]; exact FreeCDU.avoidsCoupon_l_hom P _
  | l_inv X =>
    rw [synCut_map_inv_of_hom G A (λ_ X) (synCut_map_leftUnitor G A X)]
    exact FreeCDU.avoidsCoupon_l_inv P _
  | ρ_hom _ => rw [synCut_map_rightUnitor]; exact FreeCDU.avoidsCoupon_ρ_hom P _
  | ρ_inv X =>
    rw [synCut_map_inv_of_hom G A (ρ_ X) (synCut_map_rightUnitor G A X)]
    exact FreeCDU.avoidsCoupon_ρ_inv P _
  | braid _ _ => rw [synCut_map_braiding]; exact FreeCDU.avoidsCoupon_braid P _ _
  | comul _ => rw [synCut_map_comul]; exact FreeCDU.avoidsCoupon_comul P _
  | counit _ => rw [synCut_map_counit]; exact FreeCDU.avoidsCoupon_counit P _
  | uniform _ => rw [synCut_map_uniform]; exact FreeCDU.avoidsCoupon_uniform P _
  | coupon g =>
    by_cases hg : (g : V) = A
    · have hg' : g = A := hg
      subst hg'
      rw [synCut_map_coupon_self G g]
      exact FreeCDU.avoidsCoupon_comp (avoidsCoupon_eqToHom P _)
        (FreeCDU.avoidsCoupon_comp (FreeCDU.avoidsCoupon_counit P _)
          (FreeCDU.avoidsCoupon_uniform P _))
    · rw [synCut_map_coupon_ne G A (g := g) hg]
      exact FreeCDU.avoidsCoupon_comp (avoidsCoupon_eqToHom P _)
        (FreeCDU.avoidsCoupon_coupon (S := dagSig G) (P := P) hg)
  | comp _ _ ih₁ ih₂ => rw [Functor.map_comp]; exact FreeCDU.avoidsCoupon_comp ih₁ ih₂
  | whiskerLeft _ _ ih => rw [synCut_map_whiskerLeft]; exact FreeCDU.avoidsCoupon_whiskerLeft _ ih
  | whiskerRight _ _ ih =>
    rw [synCut_map_whiskerRight]; exact FreeCDU.avoidsCoupon_whiskerRight _ ih

private lemma synCut_coupon_ne_compat (g : V) (hg : g ≠ A) :
    (if g = A then
        eqToHom (FreeCDU.projectObj_of ((dagSig G).src g)) ≫
          ε[(FreeCDU.quotientFunctor (dagSig G)).obj ⟨(dagSig G).src g⟩] ≫
          CDUCategory.uniform (synOf G g)
      else eqToHom (FreeCDU.projectObj_of ((dagSig G).src g)) ≫
        FreeCDU.coupon (S := dagSig G) g) ≫
      eqToHom (FreeCDU.projectObj_of (S := dagSig G) ((dagSig G).tgt g)) =
    eqToHom (FreeCDU.projectObj_of (S := dagSig G) ((dagSig G).src g)) ≫
      FreeCDU.coupon (S := dagSig G) g := by
  split_ifs with h
  · exact absurd h hg
  · exact (congrArg (_ ≫ ·)
      ((congrArg eqToHom (Subsingleton.elim _ rfl)).trans (eqToHom_refl _ _))).trans
      (Category.comp_id _)

/-- Any morphism in `Syn G` avoiding coupon `A` is fixed by `synCut G A` up to `eqToHom`. -/
theorem synCut_map_eq_of_avoids {X Y : Syn G} {f : X ⟶ Y}
    (hf : FreeCDU.AvoidsCoupon (S := dagSig G) (· ≠ A) f) :
    (synCut G A).map f ≫ eqToHom (synCut_obj G A Y) = eqToHom (synCut_obj G A X) ≫ f :=
  FreeCDU.lift_map_eq_of_avoids _ (synCut_coupon_ne_compat G A) hf

/-- Any scalar morphism `𝟙_ (Syn G) ⟶ 𝟙_ (Syn G)` avoiding coupon `A` is fixed strictly by
`synCut G A`. -/
theorem synCut_map_eq_of_avoids_unit {f : 𝟙_ (Syn G) ⟶ 𝟙_ (Syn G)}
    (hf : FreeCDU.AvoidsCoupon (S := dagSig G) (· ≠ A) f) :
    (synCut G A).map f = f :=
  FreeCDU.lift_map_eq_of_avoids_unit _ (synCut_coupon_ne_compat G A) hf

/-- Action of `synCut G A` on `couponEval G g` for any uncut vertex `g ≠ A`. -/
theorem synCut_map_couponEval_ne {g : V} (hg : g ≠ A) :
    (synCut G A).map (couponEval G g) =
      eqToHom (synCut_obj G A (wordEval (synOf G) (G.parents g))) ≫
        couponEval G g ≫ eqToHom (synCut_obj G A (synOf G g)).symm := by
  have h := synCut_map_eq_of_avoids G A (avoidsCoupon_couponEval G (P := (· ≠ A)) hg)
  have h' := congrArg (· ≫ eqToHom (synCut_obj G A (synOf G g)).symm) h
  rwa [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, Category.assoc] at h'

/-- Applying `synCut G A` twice to any morphism `f` equals applying it once up to `eqToHom`. -/
theorem synCut_map_idem {X Y : Syn G} (f : X ⟶ Y) :
    (synCut G A).map ((synCut G A).map f) ≫
        eqToHom (synCut_obj G A ((synCut G A).obj Y)) =
      eqToHom (synCut_obj G A ((synCut G A).obj X)) ≫ (synCut G A).map f :=
  synCut_map_eq_of_avoids G A (avoidsCoupon_synCut G A f)

/-- Applying `synCut G A` twice to a scalar morphism `𝟙_ (Syn G) ⟶ 𝟙_ (Syn G)` equals applying
it once. -/
theorem synCut_map_idem_unit (f : 𝟙_ (Syn G) ⟶ 𝟙_ (Syn G)) :
    (synCut G A).map ((synCut G A).map f) = (synCut G A).map f :=
  synCut_map_eq_of_avoids_unit G A (avoidsCoupon_synCut G A f)

/-- Strict idempotence of syntactic surgery as an endofunctor: `synCut G A ⋙ synCut G A =
synCut G A`. -/
theorem synCut_comp_self : synCut G A ⋙ synCut G A = synCut G A := by
  refine CategoryTheory.Functor.ext (fun X ↦ synCut_obj G A ((synCut G A).obj X)) fun X Y f ↦ ?_
  simpa [Category.assoc] using
    congrArg (· ≫ eqToHom (synCut_obj G A ((synCut G A).obj Y)).symm) (synCut_map_idem G A f)

end SynCutAPI

section WordCounit

/-- Wire-by-wire counit morphism on `wordEval fo l` in any copy-discard category `D`,
corresponding to applying individual black-dot discards to each wire `B₁, ..., Bₖ`. -/
@[expose] def wordCounit {D : Type u'} [Category.{v'} D] [MonoidalCategory.{v'} D]
    [CopyDiscardCategory.{v'} D] (fo : V → D) : ∀ l : List V, wordEval fo l ⟶ 𝟙_ D
  | [] => 𝟙 (𝟙_ D)
  | [v] => ε[fo v]
  | v :: w :: t => (ε[fo v] ⊗ₘ wordCounit fo (w :: t)) ≫ (λ_ (𝟙_ D)).hom

/-- `wordCounit` on the empty list is the identity on the tensor unit. -/
@[simp] theorem wordCounit_nil {D : Type u'} [Category.{v'} D] [MonoidalCategory.{v'} D]
    [CopyDiscardCategory.{v'} D] (fo : V → D) : wordCounit fo ([] : List V) = 𝟙 (𝟙_ D) := rfl

/-- `wordCounit` on a singleton list `[v]` is the counit `ε[fo v]`. -/
@[simp] theorem wordCounit_singleton {D : Type u'} [Category.{v'} D] [MonoidalCategory.{v'} D]
    [CopyDiscardCategory.{v'} D] (fo : V → D) (v : V) : wordCounit fo [v] = ε[fo v] := rfl

/-- `wordCounit` on `v :: w :: t` splits off `ε[fo v]` in parallel with
`wordCounit fo (w :: t)`. -/
@[simp] theorem wordCounit_cons_cons {D : Type u'} [Category.{v'} D] [MonoidalCategory.{v'} D]
    [CopyDiscardCategory.{v'} D] (fo : V → D) (v w : V) (t : List V) :
    wordCounit fo (v :: w :: t) = (ε[fo v] ⊗ₘ wordCounit fo (w :: t)) ≫ (λ_ (𝟙_ D)).hom := rfl

/-- The counit `ε[wordEval fo l]` decomposes into wire-by-wire counits `wordCounit fo l` in any
copy-discard category `D`. -/
theorem counit_wordEval {D : Type u'} [Category.{v'} D] [MonoidalCategory.{v'} D]
    [CopyDiscardCategory.{v'} D] (fo : V → D) :
    ∀ l : List V, ε[wordEval fo l] = wordCounit fo l
  | [] => CopyDiscardCategory.discard_unit
  | [_] => rfl
  | v :: w :: t =>
    (CopyDiscardCategory.discard_tensor (fo v) (wordEval fo (w :: t))).trans
      ((congrArg (· ≫ (λ_ (𝟙_ D)).hom)
        (congrArg (ε[fo v] ⊗ₘ ·) (counit_wordEval fo (w :: t)))).trans
        (wordCounit_cons_cons fo v w t).symm)

/-- Wire-by-wire cut-channel equivalence: `(synCut G A).map (couponEval G A)` discards every
individual parent wire via `wordCounit` and outputs `CDUCategory.uniform (synOf G A)`. -/
theorem synCut_map_couponEval_self_wirewise [DecidableEq V] (G : OrderedDAG V) (A : V) :
    (synCut G A).map (couponEval G A) =
      eqToHom (synCut_obj G A (wordEval (synOf G) (G.parents A))) ≫
        wordCounit (synOf G) (G.parents A) ≫ CDUCategory.uniform (synOf G A) ≫
        eqToHom (synCut_obj G A (synOf G A)).symm := by
  rw [synCut_map_couponEval_self, counit_wordEval]

end WordCounit

end SyntacticSurgery

/-! ### 2. Intervention Endofunctor `cut` on `BN G` and Concrete Network Surgery -/

section CategoricalCut

variable {V : Type u}

/-- Intervention (surgery) endofunctor `cut G A : BN G ⥤ BN G` defined by precomposing CDU
functors `Syn G ⥤ FinStoch` with `synCut G A`. -/
@[expose] noncomputable def cut [DecidableEq V] (G : OrderedDAG V) (A : V) :
    BN.{u, w} G ⥤ BN.{u, w} G :=
  CDUFunctorCat.precompose (synCut G A)

section CutAPI

variable [DecidableEq V] (G : OrderedDAG V) (A : V)

/-- Definitional equation for `cut G A`. -/
theorem cut_def : cut.{u, w} G A = CDUFunctorCat.precompose (synCut G A) := rfl

/-- Underlying functor of `(cut G A).obj F` is `synCut G A ⋙ F.toFunctor`. -/
@[simp] theorem cut_obj_toFunctor (F : BN.{u, w} G) :
    ((cut G A).obj F).toFunctor = synCut G A ⋙ F.toFunctor := rfl

/-- Natural transformation action of `(cut G A).map α` is left whiskering by `synCut G A`. -/
@[simp] theorem cut_map_homNat {F₁ F₂ : BN.{u, w} G} (α : F₁ ⟶ F₂) :
    CDUFunctorCat.homNat ((cut G A).map α) =
      Functor.whiskerLeft (synCut G A) (CDUFunctorCat.homNat α) := rfl

private lemma cduFunctor_eq_of_fields {C : Type u'} {D : Type*} [Category.{v'} C] [Category D]
    [MonoidalCategory.{v'} C] [MonoidalCategory D] [CDUCategory.{v'} C] [CDUCategory D]
    (F : C ⥤ D) (c₁ c₂ : CDUFunctor F)
    (hε : c₁.toMonoidal.toLaxMonoidal.ε = c₂.toMonoidal.toLaxMonoidal.ε)
    (hμ : c₁.toMonoidal.toLaxMonoidal.μ = c₂.toMonoidal.toLaxMonoidal.μ)
    (hη : c₁.toMonoidal.toOplaxMonoidal.η = c₂.toMonoidal.toOplaxMonoidal.η)
    (hδ : c₁.toMonoidal.toOplaxMonoidal.δ = c₂.toMonoidal.toOplaxMonoidal.δ) : c₁ = c₂ := by
  have h1 : ∀ l₁ l₂ : F.LaxMonoidal, l₁.ε = l₂.ε → l₁.μ = l₂.μ → l₁ = l₂ :=
    fun l₁ l₂ a b ↦ by cases l₁; cases l₂; cases a; cases b; rfl
  have h2 : ∀ o₁ o₂ : F.OplaxMonoidal, o₁.η = o₂.η → o₁.δ = o₂.δ → o₁ = o₂ :=
    fun o₁ o₂ a b ↦ by cases o₁; cases o₂; cases a; cases b; rfl
  have h3 : ∀ m₁ m₂ : F.Monoidal, m₁.toLaxMonoidal = m₂.toLaxMonoidal →
      m₁.toOplaxMonoidal = m₂.toOplaxMonoidal → m₁ = m₂ :=
    fun m₁ m₂ a b ↦ by cases m₁; cases m₂; dsimp at a b; cases a; cases b; rfl
  have h4 : ∀ b₁ b₂ : F.Braided, b₁.toMonoidal = b₂.toMonoidal → b₁ = b₂ :=
    fun b₁ b₂ a ↦ by cases b₁; cases b₂; dsimp at a; cases a; rfl
  have h5 : ∀ x y : CDUFunctor F, x.toBraided = y.toBraided → x = y :=
    fun x y a ↦ by cases x; cases y; dsimp at a; cases a; rfl
  exact h5 _ _ (h4 _ _ (h3 _ _ (h1 _ _ hε hμ) (h2 _ _ hη hδ)))

private lemma cduFunctor_eq_of_strict' {C : Type u'} {D : Type*} [Category.{v'} C] [Category D]
    [MonoidalCategory.{v'} C] [MonoidalCategory D] [CDUCategory.{v'} C] [CDUCategory D]
    (F : C ⥤ D) (c₁ c₂ : CDUFunctor F)
    (h₁ : @IsStrictMonoidal _ _ _ _ _ _ F c₁.toMonoidal)
    (h₂ : @IsStrictMonoidal _ _ _ _ _ _ F c₂.toMonoidal) : c₁ = c₂ :=
  cduFunctor_eq_of_fields F c₁ c₂
    ((@IsStrictMonoidal.ε_eq _ _ _ _ _ _ F c₁.toMonoidal h₁).trans
      (@IsStrictMonoidal.ε_eq _ _ _ _ _ _ F c₂.toMonoidal h₂).symm)
    (funext fun X ↦ funext fun Y ↦
      (@IsStrictMonoidal.μ_eq _ _ _ _ _ _ F c₁.toMonoidal h₁ X Y).trans
        (@IsStrictMonoidal.μ_eq _ _ _ _ _ _ F c₂.toMonoidal h₂ X Y).symm)
    ((@IsStrictMonoidal.η_eq _ _ _ _ _ _ F c₁.toMonoidal h₁).trans
      (@IsStrictMonoidal.η_eq _ _ _ _ _ _ F c₂.toMonoidal h₂).symm)
    (funext fun X ↦ funext fun Y ↦
      (@IsStrictMonoidal.δ_eq _ _ _ _ _ _ F c₁.toMonoidal h₁ X Y).trans
        (@IsStrictMonoidal.δ_eq _ _ _ _ _ _ F c₂.toMonoidal h₂ X Y).symm)

private lemma isStrictMonoidal_synCut_comp : IsStrictMonoidal (synCut G A ⋙ synCut G A) where
  obj_unit := rfl
  obj_tensor _ _ := rfl
  ε_eq :=
    (Functor.LaxMonoidal.comp_ε (synCut G A) (synCut G A)).trans
      ((congrArg₂ (· ≫ (synCut G A).map ·) (synCut_ε G A) (synCut_ε G A)).trans
        ((congrArg (𝟙 _ ≫ ·) ((synCut G A).map_id _)).trans
          ((Category.id_comp _).trans (eqToHom_refl _ _).symm)))
  μ_eq X Y :=
    (Functor.LaxMonoidal.comp_μ (synCut G A) (synCut G A) X Y).trans
      ((congrArg₂ (· ≫ (synCut G A).map ·) (synCut_μ G A _ _) (synCut_μ G A X Y)).trans
        ((congrArg (𝟙 _ ≫ ·) ((synCut G A).map_id _)).trans
          ((Category.id_comp _).trans (eqToHom_refl _ _).symm)))

private lemma cduFunctorCat_synCut_comp_eq :
    CDUFunctorCat.of (synCut G A ⋙ synCut G A) = CDUFunctorCat.of (synCut G A) := by
  have hsub : ∀ {F₁ F₂ : Syn G ⥤ Syn G} (_hf : F₁ = F₂)
      (c₁ : CDUFunctor F₁) (c₂ : CDUFunctor F₂)
      (_hs₁ : @IsStrictMonoidal _ _ _ _ _ _ F₁ c₁.toMonoidal)
      (_hs₂ : @IsStrictMonoidal _ _ _ _ _ _ F₂ c₂.toMonoidal),
      ({ toFunctor := F₁, cduFunctor := c₁ } : CDUFunctorCat (Syn G) (Syn G)) =
      { toFunctor := F₂, cduFunctor := c₂ } := by
    rintro F₁ F₂ rfl c₁ c₂ hs₁ hs₂
    exact congrArg (fun c ↦ ({ toFunctor := _, cduFunctor := c } : CDUFunctorCat _ _))
      (cduFunctor_eq_of_strict' F₁ c₁ c₂ hs₁ hs₂)
  exact hsub (synCut_comp_self G A) inferInstance inferInstance
    (isStrictMonoidal_synCut_comp G A) (isStrictMonoidal_synCut G A)

private lemma precompose_comp_precompose {C₁ C₂ C₃ D : Type*}
    [Category C₁] [Category C₂] [Category C₃] [Category D]
    [MonoidalCategory C₁] [MonoidalCategory C₂] [MonoidalCategory C₃] [MonoidalCategory D]
    [CDUCategory C₁] [CDUCategory C₂] [CDUCategory C₃] [CDUCategory D]
    (H₁ : C₁ ⥤ C₂) (H₂ : C₂ ⥤ C₃) [CDUFunctor H₁] [CDUFunctor H₂] :
    CDUFunctorCat.precompose (D := D) H₂ ⋙ CDUFunctorCat.precompose (D := D) H₁ =
      CDUFunctorCat.precompose (D := D) (H₁ ⋙ H₂) := by
  have hobj : ∀ F : CDUFunctorCat C₃ D,
      (CDUFunctorCat.precompose (D := D) H₁).obj
          ((CDUFunctorCat.precompose (D := D) H₂).obj F) =
        (CDUFunctorCat.precompose (D := D) (H₁ ⋙ H₂)).obj F := fun F ↦ by
    let c₁ := CDUFunctor.comp H₁ (H₂ ⋙ F.toFunctor)
    let c₂ := CDUFunctor.comp (H₁ ⋙ H₂) F.toFunctor
    have hε : c₁.toMonoidal.toLaxMonoidal.ε = c₂.toMonoidal.toLaxMonoidal.ε := by
      change Functor.LaxMonoidal.ε (H₁ ⋙ H₂ ⋙ F.toFunctor) =
        Functor.LaxMonoidal.ε ((H₁ ⋙ H₂) ⋙ F.toFunctor)
      simp [Functor.LaxMonoidal.comp_ε, Category.assoc]
    have hμ : c₁.toMonoidal.toLaxMonoidal.μ = c₂.toMonoidal.toLaxMonoidal.μ :=
      funext₂ fun X Y ↦ by
        change Functor.LaxMonoidal.μ (H₁ ⋙ H₂ ⋙ F.toFunctor) X Y =
          Functor.LaxMonoidal.μ ((H₁ ⋙ H₂) ⋙ F.toFunctor) X Y
        simp [Functor.LaxMonoidal.comp_μ, Category.assoc]
    have hη : c₁.toMonoidal.toOplaxMonoidal.η = c₂.toMonoidal.toOplaxMonoidal.η := by
      change Functor.OplaxMonoidal.η (H₁ ⋙ H₂ ⋙ F.toFunctor) =
        Functor.OplaxMonoidal.η ((H₁ ⋙ H₂) ⋙ F.toFunctor)
      simp [Functor.OplaxMonoidal.comp_η, Category.assoc]
    have hδ : c₁.toMonoidal.toOplaxMonoidal.δ = c₂.toMonoidal.toOplaxMonoidal.δ :=
      funext₂ fun X Y ↦ by
        change Functor.OplaxMonoidal.δ (H₁ ⋙ H₂ ⋙ F.toFunctor) X Y =
          Functor.OplaxMonoidal.δ ((H₁ ⋙ H₂) ⋙ F.toFunctor) X Y
        simp [Functor.OplaxMonoidal.comp_δ, Category.assoc]
    exact congrArg (fun c ↦ ({ toFunctor := _, cduFunctor := c } : CDUFunctorCat C₁ D))
      (cduFunctor_eq_of_fields _ c₁ c₂ hε hμ hη hδ)
  refine CategoryTheory.Functor.ext hobj fun F₁ F₂ α ↦
    CDUFunctorCat.hom_ext (NatTrans.ext (funext fun X ↦ ?_))
  have heq : ∀ (A B : CDUFunctorCat C₁ D) (h : A = B),
      (CDUFunctorCat.homNat (eqToHom h)).app X =
        eqToHom (congrArg (fun K ↦ K.toFunctor.obj X) h) := by rintro A B rfl; rfl
  change (CDUFunctorCat.homNat α).app (H₂.obj (H₁.obj X)) =
    (CDUFunctorCat.homNat (eqToHom (hobj F₁))).app X ≫
      (CDUFunctorCat.homNat α).app (H₂.obj (H₁.obj X)) ≫
      (CDUFunctorCat.homNat (eqToHom (hobj F₂).symm)).app X
  exact ((congrArg₂ (· ≫ ·) (heq _ _ (hobj F₁))
    (congrArg ((CDUFunctorCat.homNat α).app (H₂.obj (H₁.obj X)) ≫ ·)
      (heq _ _ (hobj F₂).symm))).trans
    ((congrArg₂ (· ≫ ·) (eqToHom_refl _ _)
      (congrArg (_ ≫ ·) (eqToHom_refl _ _))).trans
      ((Category.id_comp _).trans (Category.comp_id _)))).symm

/-- Strict idempotence of the intervention endofunctor `cut G A : BN G ⥤ BN G`. -/
theorem cut_comp_self : cut.{u, w} G A ⋙ cut.{u, w} G A = cut.{u, w} G A := by
  refine (precompose_comp_precompose (synCut G A) (synCut G A)).trans ?_
  exact congrArg (fun K : CDUFunctorCat (Syn G) (Syn G) ↦
    let _ := K.cduFunctor; CDUFunctorCat.precompose (D := FinStoch.{w}) K.toFunctor)
    (cduFunctorCat_synCut_comp_eq G A)

/-- Objectwise strict idempotence of `cut G A`. -/
@[simp] theorem cut_obj_idem (F : BN.{u, w} G) :
    (cut G A).obj ((cut G A).obj F) = (cut G A).obj F :=
  congrArg (fun H : BN.{u, w} G ⥤ BN.{u, w} G ↦ H.obj F) (cut_comp_self G A)

/-- Natural isomorphism `(cut G A).obj ((cut G A).obj F) ≅ (cut G A).obj F` in `BN G`. -/
@[expose] noncomputable def cut_idem_iso (F : BN.{u, w} G) :
    (cut G A).obj ((cut G A).obj F) ≅ (cut G A).obj F :=
  eqToIso (cut_obj_idem G A F)

/-- Forward component of `cut_idem_iso`. -/
@[simp] theorem cut_idem_iso_hom (F : BN.{u, w} G) :
    (cut_idem_iso G A F).hom = eqToHom (cut_obj_idem G A F) := rfl

/-- Inverse component of `cut_idem_iso`. -/
@[simp] theorem cut_idem_iso_inv (F : BN.{u, w} G) :
    (cut_idem_iso G A F).inv = eqToHom (cut_obj_idem G A F).symm := rfl

end CutAPI

section ConcreteCut

variable {G : OrderedDAG V}

/-- Concrete finite Bayesian network obtained by cutting incoming arcs into vertex `A`: state
spaces are unchanged, while `A`'s CPT discards all parents and outputs the uniform state on
`bn.stateSpace A`. -/
@[expose, reducible] noncomputable def FiniteBayesianNetwork.cut [DecidableEq V]
    (bn : FiniteBayesianNetwork.{u, w} G) (A : V) : FiniteBayesianNetwork.{u, w} G where
  stateSpace := bn.stateSpace
  cpt v :=
    if v = A then
      ε[wordEval bn.stateSpace (G.parents v)] ≫ CDUCategory.uniform (bn.stateSpace v)
    else
      bn.cpt v

/-- State spaces are invariant under `FiniteBayesianNetwork.cut`. -/
@[simp] theorem FiniteBayesianNetwork.cut_stateSpace [DecidableEq V]
    (bn : FiniteBayesianNetwork.{u, w} G) (A : V) :
    (bn.cut A).stateSpace = bn.stateSpace := rfl

/-- Conditional probability table formula for `bn.cut A`. -/
theorem FiniteBayesianNetwork.cut_cpt [DecidableEq V]
    (bn : FiniteBayesianNetwork.{u, w} G) (A v : V) :
    (bn.cut A).cpt v =
      if v = A then
        ε[wordEval bn.stateSpace (G.parents v)] ≫ CDUCategory.uniform (bn.stateSpace v)
      else
        bn.cpt v := rfl

/-- At the intervened node `A`, `(bn.cut A).cpt A` discards all parents and outputs uniform. -/
theorem FiniteBayesianNetwork.cut_cpt_self [DecidableEq V]
    (bn : FiniteBayesianNetwork.{u, w} G) (A : V) :
    (bn.cut A).cpt A =
      ε[wordEval bn.stateSpace (G.parents A)] ≫ CDUCategory.uniform (bn.stateSpace A) := by
  simp

/-- At any non-intervened node `v ≠ A`, `(bn.cut A).cpt v` equals `bn.cpt v`. -/
theorem FiniteBayesianNetwork.cut_cpt_ne [DecidableEq V]
    (bn : FiniteBayesianNetwork.{u, w} G) {A v : V} (hv : v ≠ A) :
    (bn.cut A).cpt v = bn.cpt v := by
  simp [hv]

/-- Concrete surgery `bn.cut A` is strictly idempotent. -/
@[simp] theorem FiniteBayesianNetwork.cut_idem [DecidableEq V]
    (bn : FiniteBayesianNetwork.{u, w} G) (A : V) :
    (bn.cut A).cut A = bn.cut A := by
  refine FiniteBayesianNetwork.ext rfl (heq_of_eq (funext fun v ↦ ?_))
  by_cases hv : v = A
  · subst hv; rw [FiniteBayesianNetwork.cut_cpt_self, FiniteBayesianNetwork.cut_cpt_self]
  · rw [FiniteBayesianNetwork.cut_cpt_ne _ hv, FiniteBayesianNetwork.cut_cpt_ne _ hv]

private lemma isStrictMonoidal_cut_toCDUFunctor [DecidableEq V]
    (bn : FiniteBayesianNetwork.{u, w} G) (A : V) :
    IsStrictMonoidal ((Papers.arxiv_1811_08338.cut G A).obj bn.toCDUFunctorCat).toFunctor where
  obj_unit := rfl
  obj_tensor _ _ := rfl
  ε_eq := by
    change Functor.LaxMonoidal.ε (synCut G A ⋙ bn.toCDUFunctor) = _
    exact (Functor.LaxMonoidal.comp_ε (synCut G A) bn.toCDUFunctor).trans
      ((congrArg₂ (· ≫ bn.toCDUFunctor.map ·) bn.toCDUFunctor_ε (synCut_ε G A)).trans
        ((congrArg (𝟙 _ ≫ ·) (bn.toCDUFunctor.map_id _)).trans
          ((Category.id_comp _).trans (eqToHom_refl _ _).symm)))
  μ_eq X Y := by
    change Functor.LaxMonoidal.μ (synCut G A ⋙ bn.toCDUFunctor) X Y = _
    exact (Functor.LaxMonoidal.comp_μ (synCut G A) bn.toCDUFunctor X Y).trans
      ((congrArg₂ (· ≫ bn.toCDUFunctor.map ·) (bn.toCDUFunctor_μ _ _) (synCut_μ G A X Y)).trans
        ((congrArg (𝟙 _ ≫ ·) (bn.toCDUFunctor.map_id _)).trans
          ((Category.id_comp _).trans (eqToHom_refl _ _).symm)))

private lemma cut_toCDUFunctorCat_obj_quotient_wordFM [DecidableEq V]
    (bn : FiniteBayesianNetwork.{u, w} G) (A : V) (l : List V) :
    ((Papers.arxiv_1811_08338.cut G A).obj bn.toCDUFunctorCat).obj
        ((FreeCDU.quotientFunctor (dagSig G)).obj ⟨wordFM l⟩) =
      wordEval bn.stateSpace l :=
  (congrArg bn.toCDUFunctor.obj
      (synCut_obj G A ((FreeCDU.quotientFunctor (dagSig G)).obj ⟨wordFM l⟩))).trans
    (projectObj_wordFM bn.stateSpace l)

private lemma wordObjIso_strict_hom [DecidableEq V] (bn : FiniteBayesianNetwork.{u, w} G)
    (A : V) :
    ∀ l : List V,
      (wordObjIso
          ((Papers.arxiv_1811_08338.cut G A).obj bn.toCDUFunctorCat).toFunctor l).hom =
        eqToHom (cut_toCDUFunctorCat_obj_quotient_wordFM bn A l).symm
  | [] =>
    (wordObjIso_nil_hom _).trans
      ((isStrictMonoidal_cut_toCDUFunctor bn A).ε_eq.trans
        (congrArg eqToHom (Subsingleton.elim _ _)))
  | [a] => (wordObjIso_singleton_hom _ _).trans (eqToHom_refl _ _).symm
  | a :: b :: t => by
    refine (wordObjIso_cons_cons_hom _ a b t).trans ?_
    have hμ := (isStrictMonoidal_cut_toCDUFunctor bn A).μ_eq
      (FreeCDU.of (S := dagSig G) a)
      ((FreeCDU.quotientFunctor (dagSig G)).obj ⟨wordFM (b :: t)⟩)
    have h1 : 𝟙 (bn.stateSpace a) = eqToHom (rfl : bn.stateSpace a = bn.stateSpace a) := rfl
    refine (congrArg₂ (· ≫ ·)
      (congrArg (MonoidalCategory.tensorHom (𝟙 (bn.stateSpace a)))
        (wordObjIso_strict_hom bn A (b :: t)))
      (hμ.trans (eqToHom_refl _ _))).trans ?_
    refine (Category.comp_id _).trans ?_
    exact ((congrArg (fun x : bn.stateSpace a ⟶ bn.stateSpace a ↦
        MonoidalCategory.tensorHom x
          (eqToHom (cut_toCDUFunctorCat_obj_quotient_wordFM bn A (b :: t)).symm)) h1).trans
      (eqToHom_tensorHom_eq (rfl : bn.stateSpace a = bn.stateSpace a)
        (cut_toCDUFunctorCat_obj_quotient_wordFM bn A (b :: t)).symm)).trans
      (congrArg eqToHom (Subsingleton.elim _ _))

/-- Concrete surgery `bn.cut A` corresponds strictly to `(cut G A).obj bn.toCDUFunctorCat` in
`BN G`. -/
theorem FiniteBayesianNetwork.cut_toCDUFunctorCat [DecidableEq V]
    (bn : FiniteBayesianNetwork.{u, w} G) (A : V) :
    (bn.cut A).toCDUFunctorCat = (Papers.arxiv_1811_08338.cut G A).obj bn.toCDUFunctorCat := by
  let F : BN.{u, w} G := (Papers.arxiv_1811_08338.cut G A).obj bn.toCDUFunctorCat
  have hF : IsStrictMonoidal F.toFunctor := isStrictMonoidal_cut_toCDUFunctor bn A
  have hof : ofCDUFunctor F = bn.cut A := by
    refine FiniteBayesianNetwork.ext rfl (heq_of_eq (funext fun v ↦ ?_))
    refine (ofCDUFunctor_cpt F v).trans ?_
    refine (congrArg (· ≫ _) (wordObjIso_strict_hom bn A (G.parents v))).trans ?_
    by_cases hv : v = A
    · subst hv
      have hu : bn.toCDUFunctor.map (CDUCategory.uniform (synOf G v)) =
          CDUCategory.uniform (bn.stateSpace v) :=
        (CDUFunctor.map_uniform (F := bn.toCDUFunctor) _).trans
          ((congrArg (· ≫ _) bn.toCDUFunctor_η).trans (Category.id_comp _))
      have hlhs : bn.toCDUFunctor.map ((synCut G v).map (FreeCDU.coupon (S := dagSig G) v)) =
          eqToHom (congrArg bn.toCDUFunctor.obj (FreeCDU.projectObj_of ((dagSig G).src v))) ≫
            ε[bn.toCDUFunctor.obj
              ((FreeCDU.quotientFunctor (dagSig G)).obj ⟨(dagSig G).src v⟩)] ≫
            CDUCategory.uniform (bn.stateSpace v) :=
        (congrArg bn.toCDUFunctor.map (synCut_map_coupon_self G v)).trans
          ((bn.toCDUFunctor.map_comp _ _).trans (congrArg₂ (· ≫ ·)
            (CategoryTheory.eqToHom_map bn.toCDUFunctor _)
            ((bn.toCDUFunctor.map_comp _ _).trans
              (congrArg₂ (· ≫ ·) (toCDUFunctor_map_counit bn _) hu))))
      exact (congrArg (eqToHom _ ≫ ·) hlhs).trans
        ((eqToHom_trans_assoc _ _ _).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ CDUCategory.uniform (bn.stateSpace v)) (eqToHom_counit_eq _)).trans
              (FiniteBayesianNetwork.cut_cpt_self bn v).symm)))
    · have hlhs : bn.toCDUFunctor.map ((synCut G A).map (FreeCDU.coupon (S := dagSig G) v)) =
          eqToHom (congrArg bn.toCDUFunctor.obj (FreeCDU.projectObj_of ((dagSig G).src v))) ≫
            eqToHom (projectObj_wordFM bn.stateSpace (G.parents v)) ≫ bn.cpt v :=
        (congrArg bn.toCDUFunctor.map (synCut_map_coupon_ne G A hv)).trans
          ((bn.toCDUFunctor.map_comp _ _).trans (congrArg₂ (· ≫ ·)
            (CategoryTheory.eqToHom_map bn.toCDUFunctor _) (bn.toCDUFunctor_map_coupon v)))
      exact (congrArg (eqToHom _ ≫ ·) hlhs).trans
        ((eqToHom_trans_assoc _ _ _).trans
          ((eqToHom_trans_assoc _ _ (bn.cpt v)).trans
            ((congrArg (· ≫ bn.cpt v) (eqToHom_refl _ _)).trans
              ((Category.id_comp _).trans (FiniteBayesianNetwork.cut_cpt_ne bn hv).symm))))
  exact (congrArg FiniteBayesianNetwork.toCDUFunctorCat hof).symm.trans
    (toCDUFunctorCat_ofCDUFunctor_eq_of_strict F hF)

/-- Functorial equivalence `(bn.cut A).toCDUFunctor = synCut G A ⋙ bn.toCDUFunctor`. -/
theorem FiniteBayesianNetwork.cut_toCDUFunctor [DecidableEq V]
    (bn : FiniteBayesianNetwork.{u, w} G) (A : V) :
    (bn.cut A).toCDUFunctor = synCut G A ⋙ bn.toCDUFunctor :=
  congrArg CDUFunctorCat.toFunctor (bn.cut_toCDUFunctorCat A)

end ConcreteCut

end CategoricalCut

/-! ### 3. Interventional Joint Distribution and Graph Mutilation Bridge -/

section InterventionalDistribution

variable {V : Type u}

/-- Object-level agreement between `(bn.cut A).toCDUFunctor.obj Z` and `bn.toCDUFunctor.obj Z`. -/
theorem FiniteBayesianNetwork.cut_toCDUFunctor_obj [DecidableEq V] {G : OrderedDAG V}
    (bn : FiniteBayesianNetwork.{u, w} G) (A : V) (Z : Syn G) :
    (bn.cut A).toCDUFunctor.obj Z = bn.toCDUFunctor.obj Z :=
  (congrArg (fun F : Syn G ⥤ FinStoch.{w} ↦ F.obj Z) (bn.cut_toCDUFunctor A)).trans
    (congrArg bn.toCDUFunctor.obj (synCut_obj G A Z))

/-- Interventional joint state `jointState (bn.cut A) σ hord` equals applying `bn.toCDUFunctor` to
the surgically modified syntactic diagram `(synCut G A).map (jointDiagram G σ hord)`. -/
theorem jointState_cut [Fintype V] [DecidableEq V] {G : OrderedDAG V}
    (bn : FiniteBayesianNetwork.{u, w} G) (A : V) (σ : Fin (Fintype.card V) ≃ V)
    (hord : G.digraph.IsTopologicalOrdering σ) :
    jointState (bn.cut A) σ hord =
      bn.toCDUFunctor.map ((synCut G A).map (jointDiagram G σ hord)) ≫
        eqToHom ((congrArg bn.toCDUFunctor.obj (synCut_obj_wordEval G A (List.ofFn σ))).trans
          (bn.toCDUFunctor_obj_wordEval (List.ofFn σ))) := by
  rw [jointState_def]
  have hsub : ∀ (F : Syn G ⥤ FinStoch.{w})
      (h0 : 𝟙_ FinStoch.{w} = F.obj (𝟙_ (Syn G))) (hF : F = synCut G A ⋙ bn.toCDUFunctor)
      (h1 : F.obj (wordEval (synOf G) (List.ofFn σ)) = wordEval bn.stateSpace (List.ofFn σ)),
      eqToHom h0 ≫ F.map (jointDiagram G σ hord) ≫ eqToHom h1 =
        bn.toCDUFunctor.map ((synCut G A).map (jointDiagram G σ hord)) ≫
          eqToHom ((congrArg bn.toCDUFunctor.obj (synCut_obj_wordEval G A (List.ofFn σ))).trans
            (bn.toCDUFunctor_obj_wordEval (List.ofFn σ))) := by
    rintro F h0 rfl h1
    exact (congrArg₂ (· ≫ ·) (eqToHom_refl _ _)
      (congrArg (_ ≫ ·) (congrArg eqToHom (Subsingleton.elim _ _)))).trans
      (Category.id_comp _)
  exact (Category.id_comp _).symm.trans
    (hsub (bn.cut A).toCDUFunctor rfl (bn.cut_toCDUFunctor A)
      ((bn.cut A).toCDUFunctor_obj_wordEval (List.ofFn σ)))

/-- Evaluating `(bn.cut A).toCDUFunctor` on any morphism `f` avoiding coupon `A` agrees with
`bn.toCDUFunctor.map f` up to `eqToHom`. -/
theorem cut_toCDUFunctor_map_of_avoids [DecidableEq V] {G : OrderedDAG V}
    (bn : FiniteBayesianNetwork.{u, w} G) (A : V) {X Y : Syn G} {f : X ⟶ Y}
    (hf : FreeCDU.AvoidsCoupon (S := dagSig G) (· ≠ A) f) :
    (bn.cut A).toCDUFunctor.map f ≫ eqToHom (bn.cut_toCDUFunctor_obj A Y) =
      eqToHom (bn.cut_toCDUFunctor_obj A X) ≫ bn.toCDUFunctor.map f := by
  have hsub : ∀ (F : Syn G ⥤ FinStoch.{w}) (hF : F = synCut G A ⋙ bn.toCDUFunctor)
      (hX : F.obj X = bn.toCDUFunctor.obj X) (hY : F.obj Y = bn.toCDUFunctor.obj Y),
      F.map f ≫ eqToHom hY = eqToHom hX ≫ bn.toCDUFunctor.map f := by
    rintro F rfl hX hY
    have hX' := (congrArg eqToHom (Subsingleton.elim hX _)).trans
      (CategoryTheory.eqToHom_map bn.toCDUFunctor (synCut_obj G A X)).symm
    have hY' := (congrArg eqToHom (Subsingleton.elim hY _)).trans
      (CategoryTheory.eqToHom_map bn.toCDUFunctor (synCut_obj G A Y)).symm
    change bn.toCDUFunctor.map ((synCut G A).map f) ≫ eqToHom hY =
      eqToHom hX ≫ bn.toCDUFunctor.map f
    rw [hX', hY', ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg bn.toCDUFunctor.map (synCut_map_eq_of_avoids G A hf)
  exact hsub (bn.cut A).toCDUFunctor (bn.cut_toCDUFunctor A)
    (bn.cut_toCDUFunctor_obj A X) (bn.cut_toCDUFunctor_obj A Y)

/-- Evaluating `(bn.cut A).toCDUFunctor` on any scalar morphism `𝟙_ (Syn G) ⟶ 𝟙_ (Syn G)` avoiding
coupon `A` equals `bn.toCDUFunctor.map f` strictly. -/
theorem cut_toCDUFunctor_map_of_avoids_unit [DecidableEq V] {G : OrderedDAG V}
    (bn : FiniteBayesianNetwork.{u, w} G) (A : V) {f : 𝟙_ (Syn G) ⟶ 𝟙_ (Syn G)}
    (hf : FreeCDU.AvoidsCoupon (S := dagSig G) (· ≠ A) f) :
    (bn.cut A).toCDUFunctor.map f = bn.toCDUFunctor.map f := by
  have hsub : ∀ (F : Syn G ⥤ FinStoch.{w})
      (h0 : 𝟙_ FinStoch.{w} = F.obj (𝟙_ (Syn G))) (hF : F = synCut G A ⋙ bn.toCDUFunctor),
      eqToHom h0 ≫ F.map f ≫ eqToHom h0.symm = bn.toCDUFunctor.map f := by
    rintro F h0 rfl
    exact (congrArg₂ (· ≫ ·) (eqToHom_refl _ _)
      (congrArg (_ ≫ ·) (eqToHom_refl _ _))).trans
      ((Category.id_comp _).trans ((Category.comp_id _).trans
        (congrArg bn.toCDUFunctor.map (synCut_map_eq_of_avoids_unit G A hf))))
  exact ((Category.id_comp _).symm.trans (congrArg (𝟙 (𝟙_ FinStoch.{w}) ≫ ·)
    (Category.comp_id _).symm)).trans (hsub (bn.cut A).toCDUFunctor rfl (bn.cut_toCDUFunctor A))

/-- At the intervened node `A`, the extracted CPT of `bn.cut A` assigns uniform probability
`(Fintype.card (bn.stateSpace A) : ℝ)⁻¹` independently of the parent configuration. -/
@[simp] theorem FiniteBayesianNetwork.cut_toCPT_self [DecidableEq V] {G : OrderedDAG V}
    (bn : FiniteBayesianNetwork.{u, w} G) (A : V)
    (u : ∀ w : G.digraph.inNeighborSet A, (bn.stateSpace w.1).toType)
    (a : (bn.stateSpace A).toType) :
    (bn.cut A).toCPT A u a = (Fintype.card (bn.stateSpace A) : ℝ)⁻¹ := by
  rw [FiniteBayesianNetwork.toCPT_apply, FiniteBayesianNetwork.cut_cpt_self,
    FinStoch.comp_val, Fintype.sum_unique]
  have hc := (FinStoch.stoch_cdu_entries (bn.stateSpace A)).2.2 a default
  have hd := (FinStoch.stoch_cdu_entries (wordEval bn.stateSpace (G.parents A))).2.1
    (evalParentTuple G bn.stateSpace A u) default
  rw [hc, hd, mul_one]
  rfl

/-- At any non-intervened node `v ≠ A`, the extracted CPT of `bn.cut A` equals `bn.toCPT v`. -/
@[simp] theorem FiniteBayesianNetwork.cut_toCPT_ne [DecidableEq V] {G : OrderedDAG V}
    (bn : FiniteBayesianNetwork.{u, w} G) {A v : V} (hv : v ≠ A)
    (u : ∀ w : G.digraph.inNeighborSet v, (bn.stateSpace w.1).toType)
    (a : (bn.stateSpace v).toType) :
    (bn.cut A).toCPT v u a = bn.toCPT v u a := by
  rw [FiniteBayesianNetwork.toCPT_apply, FiniteBayesianNetwork.toCPT_apply,
    FiniteBayesianNetwork.cut_cpt_ne bn hv]

/-- Explicit interventional joint probability product formula for `jointDist (bn.cut A) σ hord`:
replaces the conditional probability factor at `A` with the uniform factor
`|bn.stateSpace A|⁻¹`. -/
theorem jointDist_cut_apply [Fintype V] [DecidableEq V] {G : OrderedDAG V}
    (bn : FiniteBayesianNetwork.{u, w} G) (A : V) (σ : Fin (Fintype.card V) ≃ V)
    (hord : G.digraph.IsTopologicalOrdering σ) (x : ∀ v : V, (bn.stateSpace v).toType) :
    jointDist (bn.cut A) σ hord x =
      (Fintype.card (bn.stateSpace A) : ℝ)⁻¹ *
        ∏ v ∈ Finset.univ.erase A, bn.toCPT v (fun w ↦ x w.1) (x v) := by
  rw [jointDist_eq_bayesianJointDist, bayesianJointDist_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ A),
    FiniteBayesianNetwork.cut_toCPT_self]
  refine congrArg ((Fintype.card (bn.stateSpace A) : ℝ)⁻¹ * ·) ?_
  exact Finset.prod_congr rfl fun v hv ↦
    FiniteBayesianNetwork.cut_toCPT_ne bn (Finset.ne_of_mem_erase hv) _ _

/-- Truncated Bayesian factorization of the interventional joint distribution over the mutilated
DAG `G.digraph.deleteInEdges {A}` (deleting all incoming arcs into `A`). -/
theorem hasBayesianFactorization_deleteInEdges_jointDist_cut [Fintype V] [DecidableEq V]
    {G : OrderedDAG V} (bn : FiniteBayesianNetwork.{u, w} G) (A : V)
    (σ : Fin (Fintype.card V) ≃ V) (hord : G.digraph.IsTopologicalOrdering σ) :
    HasBayesianFactorization (α := fun v ↦ (bn.stateSpace v).toType)
      (G.digraph.deleteInEdges {A}) (jointDist (bn.cut A) σ hord) := by
  classical
  let K : ∀ v : V,
      (∀ w : (G.digraph.deleteInEdges {A}).inNeighborSet v, (bn.stateSpace w.1).toType) →
      (bn.stateSpace v).toType → ℝ :=
    fun v u a ↦ if hv : v = A then (Fintype.card (bn.stateSpace A) : ℝ)⁻¹
      else bn.toCPT v (fun w ↦ u ⟨w.1, by simp [Digraph.mem_inNeighborSet_iff,
        Digraph.deleteInEdges_adj, hv, Digraph.mem_inNeighborSet_iff.mp w.2]⟩) a
  refine ⟨K, isCondProbTableFamily_iff.mpr fun v u ↦ ?_, funext fun x ↦ ?_⟩
  · dsimp only [K]
    split_ifs with hv
    · subst hv
      refine isProbDist_iff.mpr ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), ?_⟩
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ ((Nat.cast_ne_zero (R := ℝ)).mpr
        (Fintype.card_ne_zero (α := (bn.stateSpace v).toType)))
    · exact bn.toIsCondProbTableFamily v _
  · rw [jointDist_cut_apply bn A σ hord x, bayesianJointDist_apply,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ A)]
    have hA : K A (fun w ↦ x w.1) (x A) = (Fintype.card (bn.stateSpace A) : ℝ)⁻¹ := by simp [K]
    rw [hA]
    refine congrArg ((Fintype.card (bn.stateSpace A) : ℝ)⁻¹ * ·)
      (Finset.prod_congr rfl fun v hv ↦ ?_)
    simp [K, Finset.ne_of_mem_erase hv]

/-- The interventional joint distribution `jointDist (bn.cut A) σ hord` is a valid probability
distribution over vertex configurations. -/
theorem isProbDist_jointDist_cut [Fintype V] [DecidableEq V] {G : OrderedDAG V}
    (bn : FiniteBayesianNetwork.{u, w} G) (A : V) (σ : Fin (Fintype.card V) ≃ V)
    (hord : G.digraph.IsTopologicalOrdering σ) :
    IsProbDist (jointDist (bn.cut A) σ hord) :=
  (hasBayesianFactorization_deleteInEdges_jointDist_cut bn A σ hord).isProbDist
    (G.acyclic.deleteInEdges {A})

end InterventionalDistribution

end Papers.arxiv_1811_08338
