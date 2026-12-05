module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Spiwack, "Circuits via topoi",
   arXiv:1807.07159, https://arxiv.org/abs/1807.07159. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1807_07159.BoundedHeight
public import Papers.arxiv_1807_07159.TracedCategory

/-!
# Combinational Circuits as a Traced Category (Section 1.2)

This module formalizes Section 1.2 ("Traced category") of Arnaud Spiwack,
*Circuits via topoi* (`arXiv:1807.07159`, `main.tex:217-306`).

## Main definitions

- `localFix`: parameterized least fixed-point operator `μ(f) : A →o X` for `f : A × X →o X`
  (Lemma 2, `main.tex:229-239`).
- `BHDom`: the category of pointed bounded-height domains and monotone functions.
- `BHDom.liftedFlat`: lifted flat base-type wire domain `A_⊥` in `BHDom`.
- `porHom`: parallel OR combinational gate in `BHDom`.

## Main results

- `localFix_isLeast_fixedPoints`, `localFix_isLeast_preFixedPoints`: Lemma 2 (Local fixed-point
  property, `main.tex:229-239`).
- `localFix_natural_left`: Lemma 3 (Naturality in `A`, `main.tex:247-252`).
- `localFix_natural_right`: Lemma 4 (Naturality in `X`, `main.tex:256-269`).
- `localFix_bekic`: Lemma 5 (Bekič's lemma, `main.tex:273-306`).
- `BHDom.instConwayFixedPointCategory` and `BHDom.instTracedMonoidalCategory`: pointed
  bounded-height domains form a traced Cartesian monoidal category (`main.tex:221-243`).
- `porFeedbackTrace_apply`: concrete non-degenerate witness showing the traced feedback circuit
  built from parallel OR outputs `true` (`main.tex:179-185`).
-/

public section

namespace Papers.arxiv_1807_07159

open CategoryTheory MonoidalCategory CartesianMonoidalCategory BraidedCategory

universe u v w z

/-! ### Order-theoretic local fixed-point lemmas (Section 1.2) -/

private lemma iterate_localFix_mono {A : Type u} {X : Type v}
    [PartialOrder A] [PartialOrder X] [OrderBot X]
    (f : A × X →o X) {a₁ a₂ : A} (ha : a₁ ≤ a₂) :
    ∀ k : ℕ, (OrderHom.curry f a₁)^[k] ⊥ ≤ (OrderHom.curry f a₂)^[k] ⊥
  | 0 => le_rfl
  | k + 1 => by
    simp only [Function.iterate_succ_apply', OrderHom.curry_apply]
    exact f.monotone ⟨ha, iterate_localFix_mono f ha k⟩

/-- **Lemma 2 (Local fixed-point property, `main.tex:229-239`)**: Given a monotone map
`f : A × X →o X` where `X` has height bounded by `b` and a smallest element `⊥`, `localFix hb f`
is the monotone map `a ↦ (fun x ↦ f (a, x))^[b] ⊥` picking the least fixed point of `f(a, ·)`. -/
def localFix {A : Type u} {X : Type v} [PartialOrder A] [PartialOrder X] [OrderBot X]
    {b : ℕ} (_hb : HasHeightBound X b) (f : A × X →o X) : A →o X where
  toFun a := (OrderHom.curry f a)^[b] ⊥
  monotone' _ _ ha := iterate_localFix_mono f ha b

/-- Pointwise evaluation formula for `localFix` (`main.tex:234`). -/
theorem localFix_apply {A : Type u} {X : Type v} [PartialOrder A] [PartialOrder X] [OrderBot X]
    {b : ℕ} (hb : HasHeightBound X b) (f : A × X →o X) (a : A) :
    localFix hb f a = (OrderHom.curry f a)^[b] ⊥ := by rfl

/-- For every parameter `a`, `localFix hb f a` is the least fixed point of `x ↦ f (a, x)`
(Lemma 2, `main.tex:229-239`). -/
theorem localFix_isLeast_fixedPoints {A : Type u} {X : Type v}
    [PartialOrder A] [PartialOrder X] [OrderBot X] {b : ℕ}
    (hb : HasHeightBound X b) (f : A × X →o X) (a : A) :
    IsLeast (Function.fixedPoints (fun x ↦ f (a, x))) (localFix hb f a) :=
  isLeast_fixedPoints_iterate_heightBound hb (OrderHom.curry f a)

/-- For every parameter `a`, `localFix hb f a` is the least pre-fixed point of `x ↦ f (a, x)`
(`main.tex:131, 303`). -/
theorem localFix_isLeast_preFixedPoints {A : Type u} {X : Type v}
    [PartialOrder A] [PartialOrder X] [OrderBot X] {b : ℕ}
    (hb : HasHeightBound X b) (f : A × X →o X) (a : A) :
    IsLeast {x : X | f (a, x) ≤ x} (localFix hb f a) :=
  isLeast_preFixedPoints_iterate_heightBound hb (OrderHom.curry f a)

/-- Fixed-point equation for `localFix`. -/
theorem localFix_eq {A : Type u} {X : Type v}
    [PartialOrder A] [PartialOrder X] [OrderBot X] {b : ℕ}
    (hb : HasHeightBound X b) (f : A × X →o X) (a : A) :
    f (a, localFix hb f a) = localFix hb f a :=
  (localFix_isLeast_fixedPoints hb f a).1

/-- Least pre-fixed point inequality for `localFix`. -/
theorem localFix_le_of_le {A : Type u} {X : Type v}
    [PartialOrder A] [PartialOrder X] [OrderBot X] {b : ℕ}
    (hb : HasHeightBound X b) (f : A × X →o X) {a : A} {x : X} (hx : f (a, x) ≤ x) :
    localFix hb f a ≤ x :=
  (localFix_isLeast_preFixedPoints hb f a).2 hx

/-- `localFix` is independent of the choice of height bound `b`. -/
theorem localFix_eq_of_hasHeightBound {A : Type u} {X : Type v}
    [PartialOrder A] [PartialOrder X] [OrderBot X] {b₁ b₂ : ℕ}
    (hb₁ : HasHeightBound X b₁) (hb₂ : HasHeightBound X b₂) (f : A × X →o X) :
    localFix hb₁ f = localFix hb₂ f := by
  ext a
  exact iterate_heightBound_eq_of_hasHeightBound hb₁ hb₂ (OrderHom.curry f a)

/-- **Lemma 3 (Naturality in `A`, `main.tex:247-252`)**: For monotone `f : A × X →o X` and
`g : B →o A`, `μ_b x. f(g(b), x) = μ(f) ∘ g`. -/
theorem localFix_natural_left {A : Type u} {B : Type w} {X : Type v}
    [PartialOrder A] [PartialOrder B] [PartialOrder X] [OrderBot X] {b : ℕ}
    (hb : HasHeightBound X b) (f : A × X →o X) (g : B →o A) :
    localFix hb (f.comp (g.prodMap OrderHom.id)) = (localFix hb f).comp g := by
  ext a
  have h1 := localFix_isLeast_fixedPoints hb (f.comp (g.prodMap OrderHom.id)) a
  have h2 := localFix_isLeast_fixedPoints hb f (g a)
  exact le_antisymm (h1.2 h2.1) (h2.2 h1.1)

/-- **Lemma 4 (Naturality in `X`, `main.tex:256-269`)**: For monotone `f : A × X →o Y` and
`g : Y →o X`, `μ_a x. g(f(a, x)) = g ∘ (μ_a y. f(a, g(y)))`. -/
theorem localFix_natural_right {A : Type u} {X : Type v} {Y : Type w}
    [PartialOrder A] [PartialOrder X] [OrderBot X] [PartialOrder Y] [OrderBot Y]
    {bX bY : ℕ} (hbX : HasHeightBound X bX) (hbY : HasHeightBound Y bY)
    (f : A × X →o Y) (g : Y →o X) :
    localFix hbX (g.comp f) = g.comp (localFix hbY (f.comp (OrderHom.id.prodMap g))) := by
  ext a
  let x₀ : X := localFix hbX (g.comp f) a
  let y₀ : Y := localFix hbY (f.comp (OrderHom.id.prodMap g)) a
  have hx₀_fix : g (f (a, x₀)) = x₀ := localFix_eq hbX (g.comp f) a
  have hy₀_fix : f (a, g y₀) = y₀ := localFix_eq hbY (f.comp (OrderHom.id.prodMap g)) a
  have hle₁ : x₀ ≤ g y₀ := by
    apply localFix_le_of_le hbX (g.comp f)
    change g (f (a, g y₀)) ≤ g y₀
    rw [hy₀_fix]
  have hle₂ : g y₀ ≤ x₀ := by
    have hy_le : y₀ ≤ f (a, x₀) := by
      apply localFix_le_of_le hbY (f.comp (OrderHom.id.prodMap g))
      change f (a, g (f (a, x₀))) ≤ f (a, x₀)
      rw [hx₀_fix]
    calc g y₀ ≤ g (f (a, x₀)) := g.monotone hy_le
      _ = x₀ := hx₀_fix
  exact le_antisymm hle₁ hle₂

/-- **Lemma 5 (Bekič, `main.tex:273-306`)**: Simultaneous least fixed point on `X × Y` equals the
iterated fixed point `(h(a), μ(g)(a, h(a)))` where `h(a) = μ x. f(a, x, μ(g)(a, x))`. -/
theorem localFix_bekic {A : Type u} {X : Type v} {Y : Type w}
    [PartialOrder A] [PartialOrder X] [OrderBot X] [PartialOrder Y] [OrderBot Y]
    {bX bY : ℕ} (hbX : HasHeightBound X bX) (hbY : HasHeightBound Y bY)
    (f : (A × X) × Y →o X) (g : (A × X) × Y →o Y) :
    let h : A →o X := localFix hbX (f.comp (OrderHom.id.prod (localFix hbY g)))
    localFix (hasHeightBound_prod hbX hbY)
        ((f.prod g).comp (OrderIso.prodAssoc A X Y).symm.toOrderEmbedding.toOrderHom) =
      h.prod ((localFix hbY g).comp (OrderHom.id.prod h)) := by
  intro h
  ext a
  · -- First component: `(μ (x, y). (f, g)).1 = h a`
    let fg : A × (X × Y) →o X × Y :=
      (f.prod g).comp (OrderIso.prodAssoc A X Y).symm.toOrderEmbedding.toOrderHom
    let p : X × Y := localFix (hasHeightBound_prod hbX hbY) fg a
    have hp_fix : fg (a, p) = p := localFix_eq (hasHeightBound_prod hbX hbY) fg a
    have hp1 : f ((a, p.1), p.2) = p.1 := congrArg Prod.fst hp_fix
    have hp2 : g ((a, p.1), p.2) = p.2 := congrArg Prod.snd hp_fix
    have hrhs_fix : fg (a, (h a, localFix hbY g (a, h a))) = (h a, localFix hbY g (a, h a)) := by
      apply Prod.ext
      · exact localFix_eq hbX (f.comp (OrderHom.id.prod (localFix hbY g))) a
      · exact localFix_eq hbY g (a, h a)
    have hle₁ : p.1 ≤ h a :=
      (localFix_le_of_le (hasHeightBound_prod hbX hbY) fg (le_of_eq hrhs_fix)).1
    have hle₂ : h a ≤ p.1 := by
      have hg_le : localFix hbY g (a, p.1) ≤ p.2 := localFix_le_of_le hbY g (le_of_eq hp2)
      apply localFix_le_of_le hbX (f.comp (OrderHom.id.prod (localFix hbY g)))
      calc f ((a, p.1), localFix hbY g (a, p.1))
          ≤ f ((a, p.1), p.2) := f.monotone ⟨le_rfl, hg_le⟩
        _ = p.1 := hp1
    exact le_antisymm hle₁ hle₂
  · -- Second component: `(μ (x, y). (f, g)).2 = μ(g)(a, h a)`
    let fg : A × (X × Y) →o X × Y :=
      (f.prod g).comp (OrderIso.prodAssoc A X Y).symm.toOrderEmbedding.toOrderHom
    let p : X × Y := localFix (hasHeightBound_prod hbX hbY) fg a
    have hp_fix : fg (a, p) = p := localFix_eq (hasHeightBound_prod hbX hbY) fg a
    have hp1 : f ((a, p.1), p.2) = p.1 := congrArg Prod.fst hp_fix
    have hp2 : g ((a, p.1), p.2) = p.2 := congrArg Prod.snd hp_fix
    have hrhs_fix : fg (a, (h a, localFix hbY g (a, h a))) = (h a, localFix hbY g (a, h a)) := by
      apply Prod.ext
      · exact localFix_eq hbX (f.comp (OrderHom.id.prod (localFix hbY g))) a
      · exact localFix_eq hbY g (a, h a)
    have hle₁ : p.2 ≤ localFix hbY g (a, h a) :=
      (localFix_le_of_le (hasHeightBound_prod hbX hbY) fg (le_of_eq hrhs_fix)).2
    have hle₂ : localFix hbY g (a, h a) ≤ p.2 := by
      have hg_le : localFix hbY g (a, p.1) ≤ p.2 := localFix_le_of_le hbY g (le_of_eq hp2)
      have hh_le : h a ≤ p.1 := by
        apply localFix_le_of_le hbX (f.comp (OrderHom.id.prod (localFix hbY g)))
        calc f ((a, p.1), localFix hbY g (a, p.1))
            ≤ f ((a, p.1), p.2) := f.monotone ⟨le_rfl, hg_le⟩
          _ = p.1 := hp1
      exact le_trans
        ((localFix hbY g).monotone (show (a, h a) ≤ (a, p.1) from ⟨le_rfl, hh_le⟩)) hg_le
    exact le_antisymm hle₁ hle₂

/-! ### Category `BHDom` of pointed bounded-height domains -/

/-- A pointed bounded-height domain: a partially ordered set with a smallest element `⊥` and a
height bound `b : ℕ` (`main.tex:104-120, 229`). -/
structure BHDom : Type (u + 1) where
  /-- Underlying type of elements. -/
  carrier : Type u
  /-- Partial order on the carrier. -/
  partialOrder : PartialOrder carrier
  /-- Smallest element `⊥`. -/
  orderBot : OrderBot carrier
  /-- Upper bound on the height of chains. -/
  heightBound : ℕ
  /-- Proof that `heightBound` bounds the height of `carrier`. -/
  hasHeightBound : HasHeightBound carrier heightBound

instance BHDom.instCoeSort : CoeSort BHDom.{u} (Type u) := ⟨BHDom.carrier⟩

instance BHDom.instPartialOrder (X : BHDom.{u}) : PartialOrder X := X.partialOrder

instance BHDom.instOrderBot (X : BHDom.{u}) : OrderBot X := X.orderBot

/-- Construct a `BHDom` object from a pointed partial order and a height bound proof. -/
@[expose]
def BHDom.of (α : Type u) [PartialOrder α] [OrderBot α] (b : ℕ)
    (hb : HasHeightBound α b) : BHDom.{u} :=
  ⟨α, inferInstance, inferInstance, b, hb⟩

/-- The terminal one-element pointed bounded-height domain `PUnit`. -/
@[expose]
def BHDom.unit : BHDom.{u} :=
  BHDom.of PUnit.{u + 1} 1 hasHeightBound_punit

/-- Cartesian product of two pointed bounded-height domains (Lemma 1, `main.tex:200-209`). -/
@[expose]
def BHDom.prod (X Y : BHDom.{u}) : BHDom.{u} :=
  BHDom.of (X × Y) (X.heightBound * Y.heightBound)
    (hasHeightBound_prod X.hasHeightBound Y.hasHeightBound)

/-- Lifted flat domain `A_⊥` as an object of `BHDom` (`main.tex:153-155, 213`). -/
@[expose]
def BHDom.liftedFlat (A : Type u) : BHDom.{u} :=
  BHDom.of (WithBot (Flat A)) 2 (hasHeightBound_withBot_flat A)

/-- Morphisms in `BHDom`: monotone functions between pointed bounded-height domains. -/
@[ext]
structure BHDom.Hom (X Y : BHDom.{u}) : Type u where
  /-- Underlying monotone function. -/
  hom : X →o Y

instance BHDom.instCategory : Category.{u} BHDom.{u} where
  Hom := BHDom.Hom
  id _ := ⟨OrderHom.id⟩
  comp f g := ⟨g.hom.comp f.hom⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Construct a `BHDom` morphism from an `OrderHom`. -/
@[expose]
def BHDom.ofHom {X Y : BHDom.{u}} (f : X →o Y) : X ⟶ Y := ⟨f⟩

@[simp]
theorem BHDom.id_hom (X : BHDom.{u}) : (𝟙 X : X ⟶ X).hom = OrderHom.id := rfl

@[simp]
theorem BHDom.comp_hom {X Y Z : BHDom.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

@[simp]
theorem BHDom.ofHom_hom {X Y : BHDom.{u}} (f : X →o Y) : (BHDom.ofHom f).hom = f := rfl

/-- Extensionality for morphisms in `BHDom`. -/
@[ext]
theorem BHDom.hom_ext {X Y : BHDom.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f.hom x = g.hom x) :
    f = g := by
  cases f; cases g; congr; ext x; exact h x

instance BHDom.instMonoidalCategoryStruct : MonoidalCategoryStruct BHDom.{u} where
  tensorObj := BHDom.prod
  whiskerLeft _ _ _ f := ⟨OrderHom.id.prodMap f.hom⟩
  whiskerRight f _ := ⟨f.hom.prodMap OrderHom.id⟩
  tensorHom f g := ⟨f.hom.prodMap g.hom⟩
  tensorUnit := BHDom.unit
  associator X Y Z :=
    { hom := ⟨(OrderIso.prodAssoc X Y Z).toOrderEmbedding.toOrderHom⟩
      inv := ⟨(OrderIso.prodAssoc X Y Z).symm.toOrderEmbedding.toOrderHom⟩
      hom_inv_id := by ext x; rfl
      inv_hom_id := by ext x; rfl }
  leftUnitor X :=
    { hom := ⟨OrderHom.snd⟩
      inv := ⟨(OrderHom.const X PUnit.unit).prod OrderHom.id⟩
      hom_inv_id := by ext ⟨⟨⟩, _⟩; rfl
      inv_hom_id := by ext _; rfl }
  rightUnitor X :=
    { hom := ⟨OrderHom.fst⟩
      inv := ⟨OrderHom.id.prod (OrderHom.const X PUnit.unit)⟩
      hom_inv_id := by ext ⟨_, ⟨⟩⟩; rfl
      inv_hom_id := by ext _; rfl }

instance BHDom.instMonoidalCategory : MonoidalCategory BHDom.{u} where
  tensorHom_def _ _ := by ext _; rfl
  id_tensorHom_id _ _ := by ext _; rfl
  tensorHom_comp_tensorHom _ _ _ _ := by ext _; rfl
  whiskerLeft_id _ _ := by ext _; rfl
  id_whiskerRight _ _ := by ext _; rfl
  associator_naturality _ _ _ := by ext _; rfl
  leftUnitor_naturality _ := by ext _; rfl
  rightUnitor_naturality _ := by ext _; rfl
  pentagon _ _ _ _ := by ext _; rfl
  triangle _ _ := by ext _; rfl

instance BHDom.instSemiCartesianMonoidalCategory : SemiCartesianMonoidalCategory BHDom.{u} where
  isTerminalTensorUnit :=
    Limits.IsTerminal.ofUniqueHom (fun X ↦ ⟨OrderHom.const X PUnit.unit⟩) (fun _ _ ↦ by
      ext _; rfl)
  fst _ _ := ⟨OrderHom.fst⟩
  snd _ _ := ⟨OrderHom.snd⟩
  fst_def _ _ := by ext _; rfl
  snd_def _ _ := by ext _; rfl

instance BHDom.instCartesianMonoidalCategory : CartesianMonoidalCategory BHDom.{u} where
  tensorProductIsBinaryProduct X Y :=
    Limits.BinaryFan.IsLimit.mk _
      (fun f g ↦ ⟨f.hom.prod g.hom⟩)
      (fun _ _ ↦ by ext _; rfl)
      (fun _ _ ↦ by ext _; rfl)
      (fun _ _ _ hm₁ hm₂ ↦ by
        ext x
        apply Prod.ext
        · exact congrArg (fun k : _ ⟶ X ↦ k.hom x) hm₁
        · exact congrArg (fun k : _ ⟶ Y ↦ k.hom x) hm₂)

instance BHDom.instBraidedCategory : BraidedCategory BHDom.{u} :=
  BraidedCategory.ofCartesianMonoidalCategory

@[simp]
theorem BHDom.lift_hom_apply {T X Y : BHDom.{u}} (f : T ⟶ X) (g : T ⟶ Y) (t : T) :
    (lift f g).hom t = (f.hom t, g.hom t) := by
  have h1 := congrArg (fun k : T ⟶ X ↦ k.hom t) (lift_fst f g)
  have h2 := congrArg (fun k : T ⟶ Y ↦ k.hom t) (lift_snd f g)
  exact Prod.ext h1 h2

@[simp]
theorem BHDom.fst_hom_apply {X Y : BHDom.{u}} (p : (X ⊗ Y : BHDom.{u})) :
    (fst X Y).hom p = p.1 := by rfl

@[simp]
theorem BHDom.snd_hom_apply {X Y : BHDom.{u}} (p : (X ⊗ Y : BHDom.{u})) :
    (snd X Y).hom p = p.2 := by rfl

/-- Pointed bounded-height domains carry a Conway parameterized fixed-point operator
(Section 1.2, Lemmas 2–5, `main.tex:229-306`). -/
instance BHDom.instConwayFixedPointCategory : ConwayFixedPointCategory BHDom.{u} where
  fix {A X} f := ⟨localFix X.hasHeightBound f.hom⟩
  fix_eq {A X} f := by
    ext a
    exact (localFix_eq X.hasHeightBound f.hom a).symm
  fix_natural_left {A B X} f g := by
    ext b
    exact congrArg (fun k : B →o X ↦ k b)
      (localFix_natural_left X.hasHeightBound f.hom g.hom)
  fix_dinatural {A X Y} f g := by
    ext a
    exact congrArg (fun k : A →o X ↦ k a)
      (localFix_natural_right X.hasHeightBound Y.hasHeightBound f.hom g.hom)
  fix_bekic {A X Y} f g := by
    ext a
    let f' : (A.carrier × X.carrier) × Y.carrier →o X.carrier := f.hom
    let g' : (A.carrier × X.carrier) × Y.carrier →o Y.carrier := g.hom
    have hbek := congrArg (fun k : A.carrier →o X.carrier × Y.carrier ↦ k a)
      (localFix_bekic X.hasHeightBound Y.hasHeightBound f' g')
    have hfg_eq :
        ((α_ A X Y).inv ≫ lift f g).hom =
          (f'.prod g').comp (OrderIso.prodAssoc A X Y).symm.toOrderEmbedding.toOrderHom := by
      ext ⟨a₀, x₀, y₀⟩
      change (lift f g).hom ((a₀, x₀), y₀) = (f' ((a₀, x₀), y₀), g' ((a₀, x₀), y₀))
      exact BHDom.lift_hom_apply f g ((a₀, x₀), y₀)
    have hfcomp_eq :
        (lift (𝟙 (A ⊗ X)) ⟨localFix Y.hasHeightBound g.hom⟩ ≫ f).hom =
          f'.comp (OrderHom.id.prod (localFix Y.hasHeightBound g')) := by
      ext ⟨a₀, x₀⟩
      exact congrArg f.hom
        (BHDom.lift_hom_apply (𝟙 (A ⊗ X)) ⟨localFix Y.hasHeightBound g.hom⟩ (a₀, x₀))
    have hlhs :
        (⟨localFix (hasHeightBound_prod X.hasHeightBound Y.hasHeightBound)
            ((α_ A X Y).inv ≫ lift f g).hom⟩ : A ⟶ X ⊗ Y).hom a =
          localFix (hasHeightBound_prod X.hasHeightBound Y.hasHeightBound)
            ((f'.prod g').comp
              (OrderIso.prodAssoc A X Y).symm.toOrderEmbedding.toOrderHom) a := by
      change localFix (hasHeightBound_prod X.hasHeightBound Y.hasHeightBound)
          ((α_ A X Y).inv ≫ lift f g).hom a = _
      rw [hfg_eq]
    refine hlhs.trans (hbek.trans ?_)
    rw [BHDom.lift_hom_apply]
    have hfirst :
        localFix X.hasHeightBound (f'.comp (OrderHom.id.prod (localFix Y.hasHeightBound g'))) a =
          localFix X.hasHeightBound
            (lift (𝟙 (A ⊗ X)) ⟨localFix Y.hasHeightBound g.hom⟩ ≫ f).hom a := by
      rw [hfcomp_eq]
    apply Prod.ext
    · exact hfirst
    · change localFix Y.hasHeightBound g'
          (a, localFix X.hasHeightBound
            (f'.comp (OrderHom.id.prod (localFix Y.hasHeightBound g'))) a) =
        localFix Y.hasHeightBound g.hom
          ((lift (𝟙 A) ⟨localFix X.hasHeightBound
            (lift (𝟙 (A ⊗ X)) ⟨localFix Y.hasHeightBound g.hom⟩ ≫ f).hom⟩).hom a)
      rw [BHDom.lift_hom_apply, ← hfirst]
      rfl

/-- **Main Combinational Result (Section 1.2, `main.tex:221-243`)**: The category `BHDom` of
pointed bounded-height domains is a traced symmetric (Cartesian) monoidal category via Hasegawa's
theorem. -/
instance BHDom.instTracedMonoidalCategory : TracedMonoidalCategory BHDom.{u} :=
  TracedMonoidalCategory.ofConwayFixedPoint

/-! ### Concrete combinational circuit witness (Figure 1, `main.tex:167-185`) -/

/-- Parallel OR as a morphism in `BHDom`. -/
def porHom : BHDom.liftedFlat Bool ⊗ BHDom.liftedFlat Bool ⟶ BHDom.liftedFlat Bool :=
  ⟨por⟩

/-- Parallel OR feedback circuit `por(a, x)` duplicated to `(por(a, x), por(a, x))` so its second
output feeds back into `x` (`main.tex:179-185`). -/
def porFeedbackBody :
    BHDom.liftedFlat Bool ⊗ BHDom.liftedFlat Bool ⟶
      BHDom.liftedFlat Bool ⊗ BHDom.liftedFlat Bool :=
  lift porHom porHom

/-- Concrete non-degenerate witness for `TracedMonoidalCategory BHDom`: tracing the parallel OR
feedback loop with external input `true` evaluates to `true`, while with external input `false`
it evaluates to `⊥` (`main.tex:179-185`). -/
theorem porFeedbackTrace_witness :
    (TracedMonoidalCategory.trace porFeedbackBody).hom (WithBot.some (Flat.of true)) =
        WithBot.some (Flat.of true) ∧
      (TracedMonoidalCategory.trace porFeedbackBody).hom (WithBot.some (Flat.of false)) = ⊥ := by
  have hsnd : (porFeedbackBody ≫ snd (BHDom.liftedFlat Bool) (BHDom.liftedFlat Bool)).hom = por :=
    by ext p; simp [porFeedbackBody, porHom]
  have hfst : (porFeedbackBody ≫ fst (BHDom.liftedFlat Bool) (BHDom.liftedFlat Bool)).hom = por :=
    by ext p; simp [porFeedbackBody, porHom]
  have htrace_eval : ∀ x : BHDom.liftedFlat Bool,
      (TracedMonoidalCategory.trace porFeedbackBody).hom x =
        por (x, localFix (hasHeightBound_withBot_flat Bool) por x) := by
    intro x
    have htr := TracedMonoidalCategory.trace_ofConwayFixedPoint porFeedbackBody
    rw [htr]
    change (porFeedbackBody ≫ fst _ _).hom
        ((lift (𝟙 (BHDom.liftedFlat Bool))
            (ConwayFixedPointCategory.fix (porFeedbackBody ≫ snd _ _))).hom x) = _
    rw [BHDom.lift_hom_apply, hfst]
    have hfix : (ConwayFixedPointCategory.fix (porFeedbackBody ≫ snd _ _)).hom x =
        localFix (hasHeightBound_withBot_flat Bool) (porFeedbackBody ≫ snd _ _).hom x := rfl
    rw [hfix, hsnd]
    rfl
  constructor
  · exact (htrace_eval (WithBot.some (Flat.of true))).trans (por_true_left _)
  · refine (htrace_eval (WithBot.some (Flat.of false))).trans ?_
    rw [localFix_apply]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, OrderHom.curry_apply,
      por_false_bot]
    rfl

end Papers.arxiv_1807_07159

end
