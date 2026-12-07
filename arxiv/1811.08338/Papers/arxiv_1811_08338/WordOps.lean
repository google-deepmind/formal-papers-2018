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
# Tensor Word Wire Operations and Strict Functor Naturality (`arXiv:1811.08338v2`, Section 3)

Supporting equational lemmas for `FinStoch` equivalences, strict CDU functor action on monoidal
structure morphisms, wire projections `projWire`, sublist fanout projections `extractWord`, and
right-append associator isomorphisms `wordAppendSingletonIso` used in constructing the global
observational string diagram of a DAG.

## Main declarations

- `Papers.arxiv_1811_08338.projWire`, `Papers.arxiv_1811_08338.extractWord`: wire
  projection and sublist extraction morphisms in any CDU category.
- `Papers.arxiv_1811_08338.avoidsCoupon_projWire`,
  `Papers.arxiv_1811_08338.avoidsCoupon_extractWord`: generator-avoidance preservation.
- `Papers.arxiv_1811_08338.projWire_wordTuple_val`,
  `Papers.arxiv_1811_08338.extractWord_wordTuple_val`: deterministic matrix entries on tuples.
- `Papers.arxiv_1811_08338.wordAppendSingletonIso`,
  `Papers.arxiv_1811_08338.wordAppendEquiv`: associator isomorphism and equivalence for
  appending a vertex to a right-nested tensor word.

## Source correspondence

`causal-strings.tex` (`arXiv:1811.08338v2`):
- Section 3 (`lines 618-697`): tensor-word wiring infrastructure for Bayesian-network joint
  diagrams.
-/

public section

universe u w u' v'

namespace Papers.arxiv_1811_08338

open CategoryTheory PaperLib.CategoryTheory
open MonoidalCategory BraidedCategory ComonObj CopyDiscardCategory
open ProbabilityTheory
open scoped NNReal BigOperators

section FinStochEquivHelpers

/-- Discarding the second factor of a pair in `FinStoch` yields the Kronecker delta on the first
factor. -/
theorem finStoch_discard_right_val {A B : FinStoch.{w}} (a' a : A) (b : B) :
    ((𝟙 A ⊗ₘ ε[B]) ≫ (ρ_ A).hom).toMat.val a' (a, b) = if a' = a then 1 else 0 := by
  rw [FinStoch.comp_toMat, MatNNReal.comp_val, FinStoch.tensorHom_toMat, FinStoch.id_toMat,
    FinStoch.counit_toMat, FinStoch.rightUnitor_hom_toMat]
  change ∑ p : ↥(A.toMatNNRealObj ⊗ 𝟙_ MatNNReal.{w}),
    ((ρ_ A.toMatNNRealObj).hom).val a' p *
      ((𝟙 A.toMatNNRealObj ⊗ₘ ε[B.toMatNNRealObj]).val p (a, b)) = _
  rw [MatNNReal.sum_tensor]; simp_rw [MatNNReal.sum_punit]
  simp [MatNNReal.rightUnitor_hom_val, MatNNReal.counit_val, eq_comm]

/-- Discarding the first factor while applying `f` to the second evaluates to `f`. -/
theorem finStoch_discard_left_val {A B C : FinStoch.{w}} (f : B ⟶ C)
    (c : C) (a : A) (b : B) :
    ((ε[A] ⊗ₘ f) ≫ (λ_ C).hom).toMat.val c (a, b) = f.toMat.val c b := by
  rw [FinStoch.comp_toMat, MatNNReal.comp_val, FinStoch.tensorHom_toMat, FinStoch.counit_toMat,
    FinStoch.leftUnitor_hom_toMat]
  change ∑ p : ↥(𝟙_ MatNNReal.{w} ⊗ C.toMatNNRealObj),
    ((λ_ C.toMatNNRealObj).hom).val c p * ((ε[A.toMatNNRealObj] ⊗ₘ f.toMat).val p (a, b)) = _
  rw [MatNNReal.sum_tensor, MatNNReal.sum_punit]
  simp [MatNNReal.leftUnitor_hom_val, MatNNReal.tensorHom_val, MatNNReal.counit_val]

/-- Entrywise formula for copying and applying `f ⊗ₘ g` in `FinStoch`. -/
theorem finStoch_comul_tensor_val {X Y₁ Y₂ : FinStoch.{w}} (f : X ⟶ Y₁) (g : X ⟶ Y₂)
    (y₁ : Y₁) (y₂ : Y₂) (x : X) :
    (Δ[X] ≫ (f ⊗ₘ g)).toMat.val (y₁, y₂) x = f.toMat.val y₁ x * g.toMat.val y₂ x := by
  rw [FinStoch.comp_toMat, MatNNReal.comp_val, FinStoch.comul_toMat, FinStoch.tensorHom_toMat]
  change ∑ p : ↥(X.toMatNNRealObj ⊗ X.toMatNNRealObj),
    (f.toMat ⊗ₘ g.toMat).val (y₁, y₂) p * Δ[X.toMatNNRealObj].val p x = _
  rw [MatNNReal.sum_tensor]
  simp [MatNNReal.tensorHom_val, MatNNReal.comul_val, ite_and, mul_ite]

/-- Composition of deterministic `FinStoch.ofEquiv` maps corresponds to equivalence composition. -/
theorem finStoch_ofEquiv_trans {X Y Z : FinStoch.{w}} (e₁ : X ≃ Y) (e₂ : Y ≃ Z) :
    FinStoch.ofEquiv e₁ ≫ FinStoch.ofEquiv e₂ = FinStoch.ofEquiv (e₁.trans e₂) := by
  apply FinStoch.toMat_injective
  rw [FinStoch.comp_toMat, FinStoch.ofEquiv_toMat, FinStoch.ofEquiv_toMat, FinStoch.ofEquiv_toMat]
  exact MatNNReal.ofEquiv_trans e₁ e₂

/-- Identity morphism in `FinStoch` equals `FinStoch.ofEquiv (Equiv.refl X)`. -/
theorem finStoch_id_eq_ofEquiv (X : FinStoch.{w}) :
    (𝟙 X : X ⟶ X) = FinStoch.ofEquiv (Equiv.refl X) := by
  apply FinStoch.toMat_injective; apply MatNNReal.hom_ext; intro y x
  simp [FinStoch.id_toMat, FinStoch.ofEquiv_toMat, MatNNReal.id_val]

/-- Tensor product of deterministic `FinStoch.ofEquiv` maps corresponds to `prodCongr`. -/
theorem finStoch_tensorHom_ofEquiv {X₁ Y₁ X₂ Y₂ : FinStoch.{w}}
    (e₁ : X₁ ≃ Y₁) (e₂ : X₂ ≃ Y₂) :
    FinStoch.ofEquiv e₁ ⊗ₘ FinStoch.ofEquiv e₂ = FinStoch.ofEquiv (e₁.prodCongr e₂) := by
  apply FinStoch.toMat_injective; apply MatNNReal.hom_ext; intro ⟨y₁, y₂⟩ ⟨x₁, x₂⟩
  simp only [FinStoch.tensorHom_toMat, FinStoch.ofEquiv_toMat, MatNNReal.tensorHom_val,
    MatNNReal.ofEquiv_val]
  change (if e₁ x₁ = y₁ then 1 else 0) * (if e₂ x₂ = y₂ then 1 else 0) =
    if (e₁ x₁, e₂ x₂) = (y₁, y₂) then 1 else 0
  by_cases h₁ : e₁ x₁ = y₁ <;> by_cases h₂ : e₂ x₂ = y₂ <;> simp [h₁, h₂]

/-- Left whiskering of `FinStoch.ofEquiv`. -/
theorem finStoch_whiskerLeft_ofEquiv (X : FinStoch.{w}) {Y₁ Y₂ : FinStoch.{w}}
    (e : Y₁ ≃ Y₂) :
    X ◁ FinStoch.ofEquiv e = FinStoch.ofEquiv ((Equiv.refl X).prodCongr e) := by
  apply FinStoch.toMat_injective
  rw [FinStoch.whiskerLeft_toMat, FinStoch.ofEquiv_toMat, FinStoch.ofEquiv_toMat]
  exact MatNNReal.whiskerLeft_ofEquiv X.toMatNNRealObj e

/-- Right whiskering of `FinStoch.ofEquiv`. -/
theorem finStoch_whiskerRight_ofEquiv {X₁ X₂ : FinStoch.{w}} (e : X₁ ≃ X₂)
    (Y : FinStoch.{w}) :
    FinStoch.ofEquiv e ▷ Y = FinStoch.ofEquiv (e.prodCongr (Equiv.refl Y)) := by
  apply FinStoch.toMat_injective
  rw [FinStoch.whiskerRight_toMat, FinStoch.ofEquiv_toMat, FinStoch.ofEquiv_toMat]
  exact MatNNReal.whiskerRight_ofEquiv e Y.toMatNNRealObj

/-- Left unitor in `FinStoch` equals `FinStoch.ofEquiv (Equiv.punitProd X)`. -/
theorem finStoch_leftUnitor_hom_eq_ofEquiv (X : FinStoch.{w}) :
    (λ_ X).hom = FinStoch.ofEquiv (Equiv.punitProd X) := by
  apply FinStoch.toMat_injective; apply MatNNReal.hom_ext; intro y ⟨⟨⟩, x⟩
  simp only [FinStoch.leftUnitor_hom_toMat, MatNNReal.leftUnitor_hom_val, FinStoch.ofEquiv_toMat,
    MatNNReal.ofEquiv_val]
  rfl

/-- Associator in `FinStoch` equals `FinStoch.ofEquiv (Equiv.prodAssoc X Y Z)`. -/
theorem finStoch_associator_hom_eq_ofEquiv (X Y Z : FinStoch.{w}) :
    (α_ X Y Z).hom = FinStoch.ofEquiv (Equiv.prodAssoc X Y Z) := by
  apply FinStoch.toMat_injective; apply MatNNReal.hom_ext; intro ⟨y₁, y₂, y₃⟩ ⟨⟨x₁, x₂⟩, x₃⟩
  have hiff : (x₁ = y₁ ∧ x₂ = y₂ ∧ x₃ = y₃) ↔
      (Equiv.prodAssoc X Y Z) ((x₁, x₂), x₃) = (y₁, (y₂, y₃)) := by
    constructor
    · rintro ⟨rfl, rfl, rfl⟩; rfl
    · intro h
      exact ⟨congrArg Prod.fst h, congrArg (fun p ↦ p.2.1) h, congrArg (fun p ↦ p.2.2) h⟩
  simp only [FinStoch.associator_hom_toMat, MatNNReal.associator_hom_val, FinStoch.ofEquiv_toMat,
    MatNNReal.ofEquiv_val, hiff]

/-- Inverse associator in `FinStoch` equals `FinStoch.ofEquiv (Equiv.prodAssoc X Y Z).symm`. -/
theorem finStoch_associator_inv_eq_ofEquiv (X Y Z : FinStoch.{w}) :
    (α_ X Y Z).inv = FinStoch.ofEquiv (Equiv.prodAssoc X Y Z).symm := by
  apply FinStoch.toMat_injective; apply MatNNReal.hom_ext; intro ⟨⟨y₁, y₂⟩, y₃⟩ ⟨x₁, x₂, x₃⟩
  have hiff : (x₁ = y₁ ∧ x₂ = y₂ ∧ x₃ = y₃) ↔
      (Equiv.prodAssoc X Y Z).symm (x₁, (x₂, x₃)) = ((y₁, y₂), y₃) := by
    constructor
    · rintro ⟨rfl, rfl, rfl⟩; rfl
    · intro h
      exact ⟨congrArg (fun p ↦ p.1.1) h, congrArg (fun p ↦ p.1.2) h, congrArg Prod.snd h⟩
  simp only [FinStoch.associator_inv_toMat, MatNNReal.associator_inv_val, FinStoch.ofEquiv_toMat,
    MatNNReal.ofEquiv_val, hiff]

/-- Braiding in `FinStoch` equals `FinStoch.ofEquiv (Equiv.prodComm X Y)`. -/
theorem finStoch_braiding_hom_eq_ofEquiv (X Y : FinStoch.{w}) :
    (β_ X Y).hom = FinStoch.ofEquiv (Equiv.prodComm X Y) := by
  apply FinStoch.toMat_injective; apply MatNNReal.hom_ext; intro ⟨y, x'⟩ ⟨x, y'⟩
  have hiff : (y' = y ∧ x = x') ↔ (Equiv.prodComm X Y) (x, y') = (y, x') := by
    constructor
    · rintro ⟨rfl, rfl⟩; rfl
    · intro h; exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  simp only [FinStoch.braiding_hom_toMat, MatNNReal.braiding_hom_val, FinStoch.ofEquiv_toMat,
    MatNNReal.ofEquiv_val, hiff]

/-- Evaluating a state after postcomposition with `FinStoch.ofEquiv e`. -/
theorem finStoch_comp_ofEquiv_state_val {X Y : FinStoch.{w}} (s : 𝟙_ FinStoch.{w} ⟶ X)
    (e : X ≃ Y) (x : X) :
    (s ≫ FinStoch.ofEquiv e).toMat.val (e x) PUnit.unit = s.toMat.val x PUnit.unit := by
  rw [FinStoch.comp_toMat, FinStoch.ofEquiv_toMat, MatNNReal.comp_ofEquiv_val,
    Equiv.symm_apply_apply]

lemma eqToHom_tensorHom_eq {C : Type u'} [Category.{v'} C] [MonoidalCategory.{v'} C]
    {X₁ Y₁ X₂ Y₂ : C} (h₁ : X₁ = Y₁) (h₂ : X₂ = Y₂) :
    eqToHom h₁ ⊗ₘ eqToHom h₂ = eqToHom (congrArg₂ (· ⊗ ·) h₁ h₂) := by
  subst h₁; subst h₂; simp

lemma eqToHom_counit_eq {C : Type u'} [Category.{v'} C] [MonoidalCategory.{v'} C]
    [CopyDiscardCategory.{v'} C] {A B : C} (h : A = B) : eqToHom h ≫ ε[B] = ε[A] := by
  subst h; simp

lemma eqToHom_comul_eq {C : Type u'} [Category.{v'} C] [MonoidalCategory.{v'} C]
    [CopyDiscardCategory.{v'} C] {A B : C} (h : A = B) :
    eqToHom h ≫ Δ[B] = Δ[A] ≫ (eqToHom h ⊗ₘ eqToHom h) := by
  subst h; simp

lemma eqToHom_associator_hom_eq {C : Type u'} [Category.{v'} C] [MonoidalCategory.{v'} C]
    {A₁ B₁ A₂ B₂ A₃ B₃ : C} (h₁ : A₁ = B₁) (h₂ : A₂ = B₂) (h₃ : A₃ = B₃) :
    ((eqToHom h₁ ⊗ₘ eqToHom h₂) ⊗ₘ eqToHom h₃) ≫ (α_ B₁ B₂ B₃).hom =
      (α_ A₁ A₂ A₃).hom ≫ (eqToHom h₁ ⊗ₘ (eqToHom h₂ ⊗ₘ eqToHom h₃)) := by
  subst h₁; subst h₂; subst h₃; simp

end FinStochEquivHelpers

section StrictFunctorHelpers

variable {V : Type u} {G : OrderedDAG V}

lemma toCDUFunctor_map_tensor (bn : FiniteBayesianNetwork.{u, w} G)
    {X₁ Y₁ X₂ Y₂ : Syn G} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    bn.toCDUFunctor.map (f ⊗ₘ g) = bn.toCDUFunctor.map f ⊗ₘ bn.toCDUFunctor.map g := by
  have h : bn.toCDUFunctor.map (f ⊗ₘ g) =
      𝟙 (bn.toCDUFunctor.obj X₁ ⊗ bn.toCDUFunctor.obj X₂) ≫
        (bn.toCDUFunctor.map f ⊗ₘ bn.toCDUFunctor.map g) ≫
        𝟙 (bn.toCDUFunctor.obj Y₁ ⊗ bn.toCDUFunctor.obj Y₂) := by
    have h' := Functor.Monoidal.map_tensor bn.toCDUFunctor f g
    rwa [bn.toCDUFunctor_δ, bn.toCDUFunctor_μ] at h'
  rwa [Category.id_comp, Category.comp_id] at h

lemma toCDUFunctor_map_comul (bn : FiniteBayesianNetwork.{u, w} G) (X : Syn G) :
    bn.toCDUFunctor.map Δ[X] = Δ[bn.toCDUFunctor.obj X] := by
  have h : bn.toCDUFunctor.map Δ[X] =
      Δ[bn.toCDUFunctor.obj X] ≫ 𝟙 (bn.toCDUFunctor.obj X ⊗ bn.toCDUFunctor.obj X) := by
    have h' := CDUFunctor.map_comul (F := bn.toCDUFunctor) X
    rwa [bn.toCDUFunctor_μ] at h'
  rwa [Category.comp_id] at h

lemma toCDUFunctor_map_counit (bn : FiniteBayesianNetwork.{u, w} G) (X : Syn G) :
    bn.toCDUFunctor.map ε[X] = ε[bn.toCDUFunctor.obj X] := by
  have h : bn.toCDUFunctor.map ε[X] = ε[bn.toCDUFunctor.obj X] ≫ 𝟙 (𝟙_ FinStoch.{w}) := by
    have h' := CDUFunctor.map_counit (F := bn.toCDUFunctor) X
    rwa [bn.toCDUFunctor_ε] at h'
  rwa [Category.comp_id] at h

lemma toCDUFunctor_map_leftUnitor (bn : FiniteBayesianNetwork.{u, w} G) (X : Syn G) :
    bn.toCDUFunctor.map (λ_ X).hom = (λ_ (bn.toCDUFunctor.obj X)).hom := by
  have h := Functor.Monoidal.map_leftUnitor bn.toCDUFunctor X
  rw [bn.toCDUFunctor_δ, bn.toCDUFunctor_η] at h
  exact h.trans ((Category.id_comp _).trans
    ((congrArg (· ≫ (λ_ (bn.toCDUFunctor.obj X)).hom)
      (id_whiskerRight (𝟙_ FinStoch.{w}) (bn.toCDUFunctor.obj X))).trans (Category.id_comp _)))

lemma toCDUFunctor_map_rightUnitor (bn : FiniteBayesianNetwork.{u, w} G) (X : Syn G) :
    bn.toCDUFunctor.map (ρ_ X).hom = (ρ_ (bn.toCDUFunctor.obj X)).hom := by
  have h := Functor.Monoidal.map_rightUnitor bn.toCDUFunctor X
  rw [bn.toCDUFunctor_δ, bn.toCDUFunctor_η] at h
  exact h.trans ((Category.id_comp _).trans
    ((congrArg (· ≫ (ρ_ (bn.toCDUFunctor.obj X)).hom)
      (whiskerLeft_id (bn.toCDUFunctor.obj X) (𝟙_ FinStoch.{w}))).trans (Category.id_comp _)))

lemma toCDUFunctor_map_associator (bn : FiniteBayesianNetwork.{u, w} G) (X Y Z : Syn G) :
    bn.toCDUFunctor.map (α_ X Y Z).hom =
      (α_ (bn.toCDUFunctor.obj X) (bn.toCDUFunctor.obj Y) (bn.toCDUFunctor.obj Z)).hom := by
  have h := Functor.Monoidal.map_associator bn.toCDUFunctor X Y Z
  rw [bn.toCDUFunctor_δ, bn.toCDUFunctor_δ, bn.toCDUFunctor_μ, bn.toCDUFunctor_μ] at h
  have h' :
      𝟙 ((bn.toCDUFunctor.obj X ⊗ bn.toCDUFunctor.obj Y) ⊗ bn.toCDUFunctor.obj Z) ≫
        (𝟙 (bn.toCDUFunctor.obj X ⊗ bn.toCDUFunctor.obj Y) ▷ bn.toCDUFunctor.obj Z) ≫
        (α_ (bn.toCDUFunctor.obj X) (bn.toCDUFunctor.obj Y) (bn.toCDUFunctor.obj Z)).hom ≫
        (bn.toCDUFunctor.obj X ◁ 𝟙 (bn.toCDUFunctor.obj Y ⊗ bn.toCDUFunctor.obj Z)) ≫
        𝟙 (bn.toCDUFunctor.obj X ⊗ (bn.toCDUFunctor.obj Y ⊗ bn.toCDUFunctor.obj Z)) =
      (α_ (bn.toCDUFunctor.obj X) (bn.toCDUFunctor.obj Y) (bn.toCDUFunctor.obj Z)).hom := by
    simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
  exact h.trans h'

lemma toCDUFunctor_map_braiding (bn : FiniteBayesianNetwork.{u, w} G) (X Y : Syn G) :
    bn.toCDUFunctor.map (β_ X Y).hom =
      (β_ (bn.toCDUFunctor.obj X) (bn.toCDUFunctor.obj Y)).hom := by
  have h' : 𝟙 (bn.toCDUFunctor.obj (X ⊗ Y)) ≫ bn.toCDUFunctor.map (β_ X Y).hom =
      (β_ (bn.toCDUFunctor.obj X) (bn.toCDUFunctor.obj Y)).hom ≫
        𝟙 (bn.toCDUFunctor.obj (Y ⊗ X)) := by
    have h := Functor.LaxBraided.braided (F := bn.toCDUFunctor) X Y
    rw [bn.toCDUFunctor_μ, bn.toCDUFunctor_μ] at h
    exact h
  exact (Category.id_comp _).symm.trans (h'.trans (Category.comp_id _))

end StrictFunctorHelpers

section Projections

variable {V : Type u}

lemma avoidsCoupon_eqToHom {G : OrderedDAG V} (P : (dagSig G).Coupon → Prop)
    {X Y : Syn G} (h : X = Y) : FreeCDU.AvoidsCoupon (S := dagSig G) P (eqToHom h) := by
  subst h; exact FreeCDU.avoidsCoupon_id P X

section WithDecidableEq
variable [DecidableEq V]

/-- Wire projection `wordEval fo L ⟶ fo w` for `w ∈ L` in any CDU category `D`. -/
@[expose] def projWire {D : Type u'} [Category.{v'} D] [MonoidalCategory.{v'} D]
    [CDUCategory.{v'} D] (fo : V → D) : ∀ (L : List V) (w : V), w ∈ L → (wordEval fo L ⟶ fo w)
  | [], _, hw => False.elim (List.not_mem_nil hw)
  | [_], _, hw => eqToHom (congrArg fo (List.mem_singleton.mp hw).symm)
  | v :: r :: t, w, hw =>
    if h : w = v then
      show fo v ⊗ wordEval fo (r :: t) ⟶ fo w from
        (𝟙 (fo v) ⊗ₘ ε[wordEval fo (r :: t)]) ≫ (ρ_ (fo v)).hom ≫ eqToHom (congrArg fo h.symm)
    else
      show fo v ⊗ wordEval fo (r :: t) ⟶ fo w from
        (ε[fo v] ⊗ₘ projWire fo (r :: t) w ((List.mem_cons.mp hw).resolve_left h)) ≫
          (λ_ (fo w)).hom

private lemma projWire_singleton {D : Type u'} [Category.{v'} D] [MonoidalCategory.{v'} D]
    [CDUCategory.{v'} D] (fo : V → D) (v w : V) (hw : w ∈ [v]) :
    projWire fo [v] w hw =
      eqToHom ((wordEval_singleton fo v).trans
        (congrArg fo (List.mem_singleton.mp hw).symm)) := by
  obtain rfl := List.mem_singleton.mp hw
  simp only [projWire]

/-- Sublist extraction morphism `wordEval fo L ⟶ wordEval fo M` for `M ⊆ L` in any CDU
category `D` (fanout-and-project). -/
@[expose] def extractWord {D : Type u'} [Category.{v'} D] [MonoidalCategory.{v'} D]
    [CDUCategory.{v'} D] (fo : V → D) (L : List V) :
    ∀ (M : List V), (∀ w : V, w ∈ M → w ∈ L) → (wordEval fo L ⟶ wordEval fo M)
  | [], _ => ε[wordEval fo L]
  | [w], hM => projWire fo L w (hM w (by simp))
  | w :: r :: t, hM =>
    show wordEval fo L ⟶ fo w ⊗ wordEval fo (r :: t) from
      Δ[wordEval fo L] ≫
        (projWire fo L w (hM w (by simp)) ⊗ₘ
          extractWord fo L (r :: t) (fun z hz ↦ hM z (by simp [hz])))

theorem avoidsCoupon_projWire (G : OrderedDAG V) (P : (dagSig G).Coupon → Prop) :
    ∀ (L : List V) (w : V) (hw : w ∈ L),
      FreeCDU.AvoidsCoupon (S := dagSig G) P (projWire (synOf G) L w hw)
  | [], _, hw => False.elim (List.not_mem_nil hw)
  | [_], w, hw => by obtain rfl := List.mem_singleton.mp hw; exact FreeCDU.avoidsCoupon_id P _
  | v :: r :: t, w, hw => by
    dsimp only [projWire]
    by_cases h : w = v
    · subst h
      simp only [↓reduceDIte]
      exact FreeCDU.avoidsCoupon_comp
        (FreeCDU.avoidsCoupon_tensorHom (FreeCDU.avoidsCoupon_id P _)
          (FreeCDU.avoidsCoupon_counit P _))
        (FreeCDU.avoidsCoupon_comp (FreeCDU.avoidsCoupon_ρ_hom P _) (avoidsCoupon_eqToHom P _))
    · simp only [h, ↓reduceDIte]
      exact FreeCDU.avoidsCoupon_comp
        (FreeCDU.avoidsCoupon_tensorHom (FreeCDU.avoidsCoupon_counit P _)
          (avoidsCoupon_projWire G P (r :: t) w _))
        (FreeCDU.avoidsCoupon_l_hom P _)

theorem avoidsCoupon_extractWord (G : OrderedDAG V) (P : (dagSig G).Coupon → Prop) (L : List V) :
    ∀ (M : List V) (hM : ∀ w : V, w ∈ M → w ∈ L),
      FreeCDU.AvoidsCoupon (S := dagSig G) P (extractWord (synOf G) L M hM)
  | [], _ => FreeCDU.avoidsCoupon_counit P _
  | [w], hM => avoidsCoupon_projWire G P L w (hM w (by simp))
  | w :: r :: t, hM =>
    FreeCDU.avoidsCoupon_comp (FreeCDU.avoidsCoupon_comul P _)
      (FreeCDU.avoidsCoupon_tensorHom (avoidsCoupon_projWire G P L w _)
        (avoidsCoupon_extractWord G P L (r :: t) _))

lemma toCDUFunctor_map_projWire {G : OrderedDAG V} (bn : FiniteBayesianNetwork.{u, w} G) :
    ∀ (L : List V) (w : V) (hw : w ∈ L),
      bn.toCDUFunctor.map (projWire (synOf G) L w hw) =
        eqToHom (bn.toCDUFunctor_obj_wordEval L) ≫ projWire bn.stateSpace L w hw
  | [], _, hw => False.elim (List.not_mem_nil hw)
  | [v], w, hw => by
    obtain rfl := List.mem_singleton.mp hw
    rw [projWire_singleton, projWire_singleton, CategoryTheory.eqToHom_map, eqToHom_trans]
    exact congrArg eqToHom (Subsingleton.elim _ _)
  | v :: r :: t, w, hw => by
    have htail := bn.toCDUFunctor_obj_wordEval (r :: t)
    dsimp only [projWire]
    by_cases h : w = v
    · subst h
      simp only [↓reduceDIte, wordEval_cons_cons]
      have hmap : bn.toCDUFunctor.map ((𝟙 (synOf G w) ⊗ₘ ε[wordEval (synOf G) (r :: t)]) ≫
            (ρ_ (synOf G w)).hom ≫ eqToHom (congrArg (synOf G) (Eq.refl w))) =
          (𝟙 (bn.stateSpace w) ⊗ₘ ε[bn.toCDUFunctor.obj (wordEval (synOf G) (r :: t))]) ≫
            (ρ_ (bn.stateSpace w)).hom :=
        (bn.toCDUFunctor.map_comp _ _).trans (congrArg₂ (· ≫ ·)
          ((toCDUFunctor_map_tensor bn _ _).trans
            (congrArg₂ MonoidalCategory.tensorHom
              (bn.toCDUFunctor.map_id _) (toCDUFunctor_map_counit bn _)))
          (((bn.toCDUFunctor.map_comp _ _).trans (congrArg₂ (· ≫ ·)
            (toCDUFunctor_map_rightUnitor bn _)
            ((CategoryTheory.eqToHom_map _ _).trans (eqToHom_refl _ _)))).trans
            (Category.comp_id _)))
      have h_eq : eqToHom (bn.toCDUFunctor_obj_wordEval (w :: r :: t)) =
          𝟙 (bn.stateSpace w) ⊗ₘ eqToHom htail :=
        (congrArg eqToHom (Subsingleton.elim _ _)).trans
          ((eqToHom_tensorHom_eq (rfl : bn.stateSpace w = bn.stateSpace w) htail).symm.trans
            (congrArg (· ⊗ₘ eqToHom htail) (eqToHom_refl _ _)))
      have htens :
          (𝟙 (bn.stateSpace w) ⊗ₘ eqToHom htail) ≫
            (𝟙 (bn.stateSpace w) ⊗ₘ ε[wordEval bn.stateSpace (r :: t)]) =
          𝟙 (bn.stateSpace w) ⊗ₘ ε[bn.toCDUFunctor.obj (wordEval (synOf G) (r :: t))] := by
        rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, eqToHom_counit_eq]
      have hrhs :
          (𝟙 (bn.stateSpace w) ⊗ₘ ε[bn.toCDUFunctor.obj (wordEval (synOf G) (r :: t))]) ≫
            (ρ_ (bn.stateSpace w)).hom =
          eqToHom (bn.toCDUFunctor_obj_wordEval (w :: r :: t)) ≫
            (𝟙 (bn.stateSpace w) ⊗ₘ ε[wordEval bn.stateSpace (r :: t)]) ≫
              (ρ_ (bn.stateSpace w)).hom ≫ eqToHom (congrArg bn.stateSpace (Eq.refl w)) := by
        refine (congrArg (· ≫ (ρ_ (bn.stateSpace w)).hom) htens.symm).trans ?_
        rw [Category.assoc, eqToHom_refl, Category.comp_id]
        exact congrArg (· ≫ _) h_eq.symm
      exact hmap.trans hrhs
    · simp only [h, ↓reduceDIte, wordEval_cons_cons]
      have ih := toCDUFunctor_map_projWire bn (r :: t) w ((List.mem_cons.mp hw).resolve_left h)
      have hmap : bn.toCDUFunctor.map ((ε[synOf G v] ⊗ₘ
            projWire (synOf G) (r :: t) w ((List.mem_cons.mp hw).resolve_left h)) ≫
            (λ_ (synOf G w)).hom) =
          (ε[bn.stateSpace v] ⊗ₘ
            (eqToHom htail ≫ projWire bn.stateSpace (r :: t) w
              ((List.mem_cons.mp hw).resolve_left h))) ≫ (λ_ (bn.stateSpace w)).hom :=
        (bn.toCDUFunctor.map_comp _ _).trans (congrArg₂ (· ≫ ·)
          ((toCDUFunctor_map_tensor bn _ _).trans
            (congrArg₂ MonoidalCategory.tensorHom (toCDUFunctor_map_counit bn _) ih))
          (toCDUFunctor_map_leftUnitor bn _))
      have h_eq : eqToHom (bn.toCDUFunctor_obj_wordEval (v :: r :: t)) =
          𝟙 (bn.stateSpace v) ⊗ₘ eqToHom htail :=
        (congrArg eqToHom (Subsingleton.elim _ _)).trans
          ((eqToHom_tensorHom_eq (rfl : bn.stateSpace v = bn.stateSpace v) htail).symm.trans
            (congrArg (· ⊗ₘ eqToHom htail) (eqToHom_refl _ _)))
      have htens :
          (𝟙 (bn.stateSpace v) ⊗ₘ eqToHom htail) ≫
            (ε[bn.stateSpace v] ⊗ₘ projWire bn.stateSpace (r :: t) w
              ((List.mem_cons.mp hw).resolve_left h)) =
          (ε[bn.stateSpace v] ⊗ₘ
            (eqToHom htail ≫ projWire bn.stateSpace (r :: t) w
              ((List.mem_cons.mp hw).resolve_left h))) := by
        rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
      have hrhs :
          (ε[bn.stateSpace v] ⊗ₘ
            (eqToHom htail ≫ projWire bn.stateSpace (r :: t) w
              ((List.mem_cons.mp hw).resolve_left h))) ≫ (λ_ (bn.stateSpace w)).hom =
          eqToHom (bn.toCDUFunctor_obj_wordEval (v :: r :: t)) ≫
            (ε[bn.stateSpace v] ⊗ₘ projWire bn.stateSpace (r :: t) w
              ((List.mem_cons.mp hw).resolve_left h)) ≫ (λ_ (bn.stateSpace w)).hom :=
        (congrArg (· ≫ (λ_ (bn.stateSpace w)).hom) htens.symm).trans
          ((Category.assoc _ _ _).trans
            (congrArg (· ≫ _ ≫ (λ_ (bn.stateSpace w)).hom) h_eq.symm))
      exact hmap.trans hrhs

lemma toCDUFunctor_map_extractWord {G : OrderedDAG V}
    (bn : FiniteBayesianNetwork.{u, w} G) (L : List V) :
    ∀ (M : List V) (hM : ∀ w : V, w ∈ M → w ∈ L),
      bn.toCDUFunctor.map (extractWord (synOf G) L M hM) ≫
          eqToHom (bn.toCDUFunctor_obj_wordEval M) =
        eqToHom (bn.toCDUFunctor_obj_wordEval L) ≫ extractWord bn.stateSpace L M hM
  | [], _ => by
    dsimp only [extractWord]
    simp only [wordEval_nil]
    refine (congrArg₂ (fun (a : bn.toCDUFunctor.obj (wordEval (synOf G) L) ⟶ 𝟙_ FinStoch.{w})
        (b : 𝟙_ FinStoch.{w} ⟶ 𝟙_ FinStoch.{w}) ↦ a ≫ b)
      (toCDUFunctor_map_counit bn _) (eqToHom_refl (𝟙_ FinStoch.{w}) _)).trans ?_
    exact (Category.comp_id _).trans (eqToHom_counit_eq _).symm
  | [w], hM => by
    dsimp only [extractWord]
    simp only [wordEval_singleton]
    exact (congrArg (bn.toCDUFunctor.map (projWire (synOf G) L w _) ≫ ·)
      (eqToHom_refl (bn.stateSpace w) _)).trans
      ((Category.comp_id _).trans (toCDUFunctor_map_projWire bn L w (hM w (by simp))))
  | w :: r :: t, hM => by
    have ih := toCDUFunctor_map_extractWord bn L (r :: t) (fun z hz ↦ hM z (by simp [hz]))
    have hL := bn.toCDUFunctor_obj_wordEval L
    have htail := bn.toCDUFunctor_obj_wordEval (r :: t)
    dsimp only [extractWord]
    simp only [wordEval_cons_cons]
    let p : wordEval bn.stateSpace L ⟶ bn.stateSpace w :=
      projWire bn.stateSpace L w (hM w (by simp))
    let e : wordEval bn.stateSpace L ⟶ wordEval bn.stateSpace (r :: t) :=
      extractWord bn.stateSpace L (r :: t) (fun z hz ↦ hM z (by simp [hz]))
    have hmap : bn.toCDUFunctor.map (Δ[wordEval (synOf G) L] ≫
          (projWire (synOf G) L w (hM w (by simp)) ⊗ₘ
            extractWord (synOf G) L (r :: t) (fun z hz ↦ hM z (by simp [hz])))) =
        Δ[bn.toCDUFunctor.obj (wordEval (synOf G) L)] ≫
          ((eqToHom hL ≫ p) ⊗ₘ
            bn.toCDUFunctor.map (extractWord (synOf G) L (r :: t)
              (fun z hz ↦ hM z (by simp [hz])))) :=
      (bn.toCDUFunctor.map_comp _ _).trans (congrArg₂ (· ≫ ·) (toCDUFunctor_map_comul bn _)
        ((toCDUFunctor_map_tensor bn _ _).trans
          (congrArg (MonoidalCategory.tensorHom · _)
            (toCDUFunctor_map_projWire bn L w (hM w (by simp))))))
    have hM_eq : eqToHom (bn.toCDUFunctor_obj_wordEval (w :: r :: t)) =
        𝟙 (bn.stateSpace w) ⊗ₘ eqToHom htail :=
      (congrArg eqToHom (Subsingleton.elim _ _)).trans
        ((eqToHom_tensorHom_eq (rfl : bn.stateSpace w = bn.stateSpace w) htail).symm.trans
          (congrArg (· ⊗ₘ eqToHom htail) (eqToHom_refl _ _)))
    have htens :
        ((eqToHom hL ≫ p) ⊗ₘ
            bn.toCDUFunctor.map
              (extractWord (synOf G) L (r :: t) (fun z hz ↦ hM z (by simp [hz])))) ≫
          (𝟙 (bn.stateSpace w) ⊗ₘ eqToHom htail) =
        (eqToHom hL ⊗ₘ eqToHom hL) ≫ (p ⊗ₘ e) := by
      rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, ih,
        ← MonoidalCategory.tensorHom_comp_tensorHom]
    have hrhs :
        (Δ[bn.toCDUFunctor.obj (wordEval (synOf G) L)] ≫
          ((eqToHom hL ≫ p) ⊗ₘ
            bn.toCDUFunctor.map
              (extractWord (synOf G) L (r :: t) (fun z hz ↦ hM z (by simp [hz]))))) ≫
          eqToHom (bn.toCDUFunctor_obj_wordEval (w :: r :: t)) =
        eqToHom hL ≫ Δ[wordEval bn.stateSpace L] ≫ (p ⊗ₘ e) :=
      (congrArg (_ ≫ ·) hM_eq).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (Δ[_] ≫ ·) htens).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ (p ⊗ₘ e)) (eqToHom_comul_eq hL).symm).trans
                (Category.assoc _ _ _)))))
    exact (congrArg (· ≫ _) hmap).trans hrhs

theorem projWire_wordTuple_val (fo : V → FinStoch.{w}) (x : ∀ v : V, fo v) :
    ∀ (L : List V) (w : V) (hw : w ∈ L) (a : fo w),
      (projWire fo L w hw).toMat.val a (wordTuple fo x L) = if a = x w then 1 else 0
  | [], _, hw, _ => False.elim (List.not_mem_nil hw)
  | [_], w, hw, a => by obtain rfl := List.mem_singleton.mp hw; simp [projWire]
  | v :: r :: t, w, hw, a => by
    dsimp only [projWire]
    by_cases h : w = v
    · subst h
      simp only [↓reduceDIte, eqToHom_refl, Category.comp_id, wordEval_cons_cons,
        wordTuple_cons_cons]
      exact finStoch_discard_right_val a (x w) (wordTuple fo x (r :: t))
    · simp only [h, ↓reduceDIte, wordEval_cons_cons, wordTuple_cons_cons]
      rw [finStoch_discard_left_val]
      exact projWire_wordTuple_val fo x (r :: t) w ((List.mem_cons.mp hw).resolve_left h) a

theorem extractWord_wordTuple_val (fo : V → FinStoch.{w}) (x : ∀ v : V, fo v) (L : List V) :
    ∀ (M : List V) (hM : ∀ w : V, w ∈ M → w ∈ L) (y : ↥(wordEval fo M)),
      (extractWord fo L M hM).toMat.val y (wordTuple fo x L) =
        if y = wordTuple fo x M then 1 else 0
  | [], _, y => by
    rcases y with ⟨⟩
    change (ε[wordEval fo L]).toMat.val PUnit.unit _ = _
    simp [FinStoch.counit_toMat, MatNNReal.counit_val]
  | [w], hM, y => projWire_wordTuple_val fo x L w (hM w (by simp)) y
  | w :: r :: t, hM, (y₁, y₂) => by
    dsimp only [extractWord]
    rw [finStoch_comul_tensor_val, projWire_wordTuple_val fo x L w (hM w (by simp)) y₁,
      extractWord_wordTuple_val fo x L (r :: t) (fun z hz ↦ hM z (by simp [hz])) y₂]
    simp only [wordTuple_cons_cons]
    split_ifs with h₁ h₂
    · simp [*]
    · exact absurd (Prod.ext h₁ h₂) ‹_›
    · exact absurd (congrArg Prod.snd (‹_› : (y₁, y₂) = (x w, wordTuple fo x (r :: t)))) h₂
    · rw [mul_zero]
      exact (ite_eq_right_iff.mpr fun h ↦ False.elim
        (h₂ (congrArg Prod.snd (show (y₁, y₂) = (x w, wordTuple fo x (r :: t)) from h)))).symm
    · exact absurd (congrArg Prod.fst (‹_› : (y₁, y₂) = (x w, wordTuple fo x (r :: t)))) h₁
    · rw [zero_mul]
      exact (ite_eq_right_iff.mpr fun h ↦ False.elim
        (h₁ (congrArg Prod.fst (show (y₁, y₂) = (x w, wordTuple fo x (r :: t)) from h)))).symm
    · exact absurd (congrArg Prod.fst (‹_› : (y₁, y₂) = (x w, wordTuple fo x (r :: t)))) h₁
    · rw [zero_mul]
      exact (ite_eq_right_iff.mpr fun h ↦ False.elim
        (h₁ (congrArg Prod.fst (show (y₁, y₂) = (x w, wordTuple fo x (r :: t)) from h)))).symm

end WithDecidableEq
end Projections

section AppendIso

variable {V : Type u}

/-- Canonical associativity/unitor isomorphism `wordEval fo l ⊗ fo v ≅ wordEval fo (l ++ [v])`. -/
@[expose] def wordAppendSingletonIso {D : Type u'} [Category.{v'} D] [MonoidalCategory.{v'} D]
    (fo : V → D) : ∀ (l : List V) (v : V), wordEval fo l ⊗ fo v ≅ wordEval fo (l ++ [v])
  | [], v => λ_ (fo v)
  | [a], v => Iso.refl (fo a ⊗ fo v)
  | a :: b :: t, v =>
    show (fo a ⊗ wordEval fo (b :: t)) ⊗ fo v ≅ fo a ⊗ wordEval fo ((b :: t) ++ [v]) from
      (α_ (fo a) (wordEval fo (b :: t)) (fo v)) ≪≫
        (Iso.refl (fo a) ⊗ᵢ wordAppendSingletonIso fo (b :: t) v)

@[simp] lemma wordAppendSingletonIso_nil_hom {D : Type u'} [Category.{v'} D]
    [MonoidalCategory.{v'} D] (fo : V → D) (v : V) :
    (wordAppendSingletonIso fo [] v).hom = (λ_ (fo v)).hom := rfl

@[simp] lemma wordAppendSingletonIso_singleton_hom {D : Type u'} [Category.{v'} D]
    [MonoidalCategory.{v'} D] (fo : V → D) (a v : V) :
    (wordAppendSingletonIso fo [a] v).hom = 𝟙 (fo a ⊗ fo v) := rfl

@[simp] lemma wordAppendSingletonIso_cons_cons_hom {D : Type u'} [Category.{v'} D]
    [MonoidalCategory.{v'} D] (fo : V → D) (a b : V) (t : List V) (v : V) :
    (wordAppendSingletonIso fo (a :: b :: t) v).hom =
      (α_ (fo a) (wordEval fo (b :: t)) (fo v)).hom ≫
        (𝟙 (fo a) ⊗ₘ (wordAppendSingletonIso fo (b :: t) v).hom) := rfl

theorem avoidsCoupon_wordAppendSingletonIso (G : OrderedDAG V) (P : (dagSig G).Coupon → Prop) :
    ∀ (l : List V) (v : V),
      FreeCDU.AvoidsCoupon (S := dagSig G) P (wordAppendSingletonIso (synOf G) l v).hom
  | [], v => FreeCDU.avoidsCoupon_l_hom P (synOf G v)
  | [_], _ => FreeCDU.avoidsCoupon_id P _
  | _ :: b :: t, v =>
    FreeCDU.avoidsCoupon_comp (FreeCDU.avoidsCoupon_α_hom P _ _ _)
      (FreeCDU.avoidsCoupon_tensorHom (FreeCDU.avoidsCoupon_id P _)
        (avoidsCoupon_wordAppendSingletonIso G P (b :: t) v))

lemma toCDUFunctor_map_wordAppendSingletonIso {G : OrderedDAG V}
    (bn : FiniteBayesianNetwork.{u, w} G) :
    ∀ (l : List V) (v : V),
      bn.toCDUFunctor.map (wordAppendSingletonIso (synOf G) l v).hom ≫
          eqToHom (bn.toCDUFunctor_obj_wordEval (l ++ [v])) =
        eqToHom (congrArg (· ⊗ bn.stateSpace v) (bn.toCDUFunctor_obj_wordEval l)) ≫
          (wordAppendSingletonIso bn.stateSpace l v).hom
  | [], v => by
    refine (congrArg (· ≫ _) (toCDUFunctor_map_leftUnitor bn (synOf G v))).trans ?_
    change (λ_ (bn.stateSpace v)).hom ≫ 𝟙 _ = 𝟙 _ ≫ (λ_ (bn.stateSpace v)).hom; simp
  | [a], v => by
    refine (congrArg (· ≫ _) (bn.toCDUFunctor.map_id (synOf G a ⊗ synOf G v))).trans ?_
    change 𝟙 (bn.stateSpace a ⊗ bn.stateSpace v) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _; simp
  | a :: b :: t, v => by
    have ih := toCDUFunctor_map_wordAppendSingletonIso bn (b :: t) v
    have hbt := bn.toCDUFunctor_obj_wordEval (b :: t)
    have hbtv := bn.toCDUFunctor_obj_wordEval ((b :: t) ++ [v])
    let f : bn.toCDUFunctor.obj (wordEval (synOf G) (b :: t)) ⊗ bn.stateSpace v ⟶
        bn.toCDUFunctor.obj (wordEval (synOf G) ((b :: t) ++ [v])) :=
      bn.toCDUFunctor.map (wordAppendSingletonIso (synOf G) (b :: t) v).hom
    have hf_eq : f ≫ eqToHom hbtv =
        eqToHom (congrArg (· ⊗ bn.stateSpace v) hbt) ≫
          (wordAppendSingletonIso bn.stateSpace (b :: t) v).hom := ih
    have hmap : bn.toCDUFunctor.map (wordAppendSingletonIso (synOf G) (a :: b :: t) v).hom =
        (α_ (bn.stateSpace a) (bn.toCDUFunctor.obj (wordEval (synOf G) (b :: t)))
          (bn.stateSpace v)).hom ≫ (𝟙 (bn.stateSpace a) ⊗ₘ f) :=
      (congrArg bn.toCDUFunctor.map
          (wordAppendSingletonIso_cons_cons_hom (synOf G) a b t v)).trans
        ((bn.toCDUFunctor.map_comp _ _).trans
          (congrArg₂ (· ≫ ·) (toCDUFunctor_map_associator bn _ _ _)
            ((toCDUFunctor_map_tensor bn _ _).trans
              (congrArg (MonoidalCategory.tensorHom · f) (bn.toCDUFunctor.map_id _)))))
    have hlhs : eqToHom (bn.toCDUFunctor_obj_wordEval ((a :: b :: t) ++ [v])) =
        𝟙 (bn.stateSpace a) ⊗ₘ eqToHom hbtv :=
      (congrArg eqToHom (Subsingleton.elim _ _)).trans
        ((eqToHom_tensorHom_eq (rfl : bn.stateSpace a = bn.stateSpace a) hbtv).symm.trans
          (congrArg (· ⊗ₘ eqToHom hbtv) (eqToHom_refl _ _)))
    have hrhs : eqToHom (congrArg (· ⊗ bn.stateSpace v)
          (bn.toCDUFunctor_obj_wordEval (a :: b :: t))) =
        (𝟙 (bn.stateSpace a) ⊗ₘ eqToHom hbt) ⊗ₘ 𝟙 (bn.stateSpace v) :=
      (congrArg eqToHom (Subsingleton.elim _ _)).trans
        ((eqToHom_tensorHom_eq (congrArg (bn.stateSpace a ⊗ ·) hbt)
            (rfl : bn.stateSpace v = bn.stateSpace v)).symm.trans
          (congrArg₂ MonoidalCategory.tensorHom
            ((eqToHom_tensorHom_eq (rfl : bn.stateSpace a = bn.stateSpace a) hbt).symm.trans
              (congrArg (· ⊗ₘ eqToHom hbt) (eqToHom_refl _ _)))
            (eqToHom_refl _ _)))
    have hstep :
        ((α_ (bn.stateSpace a) (bn.toCDUFunctor.obj (wordEval (synOf G) (b :: t)))
            (bn.stateSpace v)).hom ≫ (𝟙 (bn.stateSpace a) ⊗ₘ f)) ≫
          (𝟙 (bn.stateSpace a) ⊗ₘ eqToHom hbtv) =
        ((𝟙 (bn.stateSpace a) ⊗ₘ eqToHom hbt) ⊗ₘ 𝟙 (bn.stateSpace v)) ≫
          ((α_ (bn.stateSpace a) (wordEval bn.stateSpace (b :: t)) (bn.stateSpace v)).hom ≫
            (𝟙 (bn.stateSpace a) ⊗ₘ
              (wordAppendSingletonIso bn.stateSpace (b :: t) v).hom)) := by
      rw [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, hf_eq]
      have hmid : 𝟙 (bn.stateSpace a) ⊗ₘ
            (eqToHom (congrArg (· ⊗ bn.stateSpace v) hbt) ≫
              (wordAppendSingletonIso bn.stateSpace (b :: t) v).hom) =
          (𝟙 (bn.stateSpace a) ⊗ₘ eqToHom (congrArg (· ⊗ bn.stateSpace v) hbt)) ≫
            (𝟙 (bn.stateSpace a) ⊗ₘ (wordAppendSingletonIso bn.stateSpace (b :: t) v).hom) := by
        simp only [MonoidalCategory.id_tensorHom, MonoidalCategory.whiskerLeft_comp]
      have hassoc :
          ((𝟙 (bn.stateSpace a) ⊗ₘ eqToHom hbt) ⊗ₘ 𝟙 (bn.stateSpace v)) ≫
            (α_ (bn.stateSpace a) (wordEval bn.stateSpace (b :: t)) (bn.stateSpace v)).hom =
          (α_ (bn.stateSpace a) (bn.toCDUFunctor.obj (wordEval (synOf G) (b :: t)))
              (bn.stateSpace v)).hom ≫
            (𝟙 (bn.stateSpace a) ⊗ₘ
              eqToHom (congrArg (· ⊗ bn.stateSpace v) hbt)) := by
        have ha := eqToHom_associator_hom_eq
          (rfl : bn.stateSpace a = bn.stateSpace a) hbt
          (rfl : bn.stateSpace v = bn.stateSpace v)
        have h1 : eqToHom (rfl : bn.stateSpace a = bn.stateSpace a) = 𝟙 (bn.stateSpace a) :=
          eqToHom_refl _ _
        have h2 : eqToHom (rfl : bn.stateSpace v = bn.stateSpace v) = 𝟙 (bn.stateSpace v) :=
          eqToHom_refl _ _
        have h3 : eqToHom hbt ⊗ₘ 𝟙 (bn.stateSpace v) =
            eqToHom (congrArg (· ⊗ bn.stateSpace v) hbt) := by
          rw [← h2, eqToHom_tensorHom_eq]
        rwa [h1, h2, h3] at ha
      rw [hmid, ← Category.assoc, ← hassoc, Category.assoc]
    exact (congrArg₂ (· ≫ ·) hmap hlhs).trans
      (hstep.trans (congrArg₂ (· ≫ ·) hrhs.symm
        (wordAppendSingletonIso_cons_cons_hom bn.stateSpace a b t v).symm))

/-- Type-level equivalence corresponding to `wordAppendSingletonIso` in `FinStoch`. -/
@[expose] def wordAppendEquiv (fo : V → FinStoch.{w}) :
    ∀ (l : List V) (v : V), ↥(wordEval fo l ⊗ fo v) ≃ ↥(wordEval fo (l ++ [v]))
  | [], v => Equiv.punitProd (fo v)
  | [a], v => Equiv.refl ↥(fo a ⊗ fo v)
  | a :: b :: t, v =>
    (Equiv.prodAssoc ↥(fo a) ↥(wordEval fo (b :: t)) ↥(fo v)).trans
      ((Equiv.refl ↥(fo a)).prodCongr (wordAppendEquiv fo (b :: t) v))

lemma wordAppendSingletonIso_hom_eq_ofEquiv (fo : V → FinStoch.{w}) :
    ∀ (l : List V) (v : V),
      (wordAppendSingletonIso fo l v).hom = FinStoch.ofEquiv (wordAppendEquiv fo l v)
  | [], v => finStoch_leftUnitor_hom_eq_ofEquiv (fo v)
  | [a], v => (finStoch_id_eq_ofEquiv (fo a ⊗ fo v)).trans rfl
  | a :: b :: t, v => by
    rw [wordAppendSingletonIso_cons_cons_hom, wordAppendSingletonIso_hom_eq_ofEquiv fo (b :: t) v,
      finStoch_associator_hom_eq_ofEquiv, finStoch_id_eq_ofEquiv (fo a),
      finStoch_tensorHom_ofEquiv, finStoch_ofEquiv_trans]; rfl

lemma wordAppendEquiv_wordTuple (fo : V → FinStoch.{w}) (x : ∀ z : V, fo z) :
    ∀ (l : List V) (v : V),
      wordAppendEquiv fo l v (wordTuple fo x l, x v) = wordTuple fo x (l ++ [v])
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: _ :: [], _ => rfl
  | _ :: b :: c :: t, v => Prod.ext rfl (wordAppendEquiv_wordTuple fo x (b :: c :: t) v)

end AppendIso

end Papers.arxiv_1811_08338
