module

public import PaperLib.Algebra.Universal.InfinitaryAlgebra.Basic

/-!
# Signature Reindexing and Forward Concrete / Abstract Isomorphisms

Formalization of the forward direction of Walter D. Neumann, *Non-isomorphism of categories of
algebras* (`arXiv:1808.06242v1`): equivalent operational signatures `Δ.Equiv Δ'` induce strict
concrete categorical isomorphisms between `(AlgCat.{u} Δ, forget)` and `(AlgCat.{u} Δ', forget)`
and hence abstract categorical isomorphisms `Cat.of (AlgCat.{u} Δ) ≅ Cat.of (AlgCat.{u} Δ')`.

## Main declarations

- `Papers.arxiv_1808_06242.reindex`, `Papers.arxiv_1808_06242.reindex_def`,
  `Papers.arxiv_1808_06242.reindex_op`.
- `Papers.arxiv_1808_06242.reindexFunctor`, `Papers.arxiv_1808_06242.reindexFunctor_obj_def`,
  `Papers.arxiv_1808_06242.coe_reindexFunctor_obj`,
  `Papers.arxiv_1808_06242.reindexFunctor_map_apply`,
  `Papers.arxiv_1808_06242.reindexFunctor_comp_forget`,
  `Papers.arxiv_1808_06242.reindexSymmArity`,
  `Papers.arxiv_1808_06242.reindexFunctor_comp_symm`,
  `Papers.arxiv_1808_06242.symm_comp_reindexFunctor`.
- `Papers.arxiv_1808_06242.reindexCatIso`,
  `Papers.arxiv_1808_06242.exists_concreteIso_of_equiv`,
  `Papers.arxiv_1808_06242.nonempty_overForgetIso_of_equiv`,
  `Papers.arxiv_1808_06242.nonempty_catIso_of_equiv`.

## Source correspondence

- Source file: `main.tex` (`arXiv:1808.06242v1`).
- Introduction, lines 30–32 (*equivalent types induce isomorphic categories of algebras*):
  `reindex`, `reindexFunctor`, `reindexCatIso`, `exists_concreteIso_of_equiv`,
  `nonempty_overForgetIso_of_equiv`, `nonempty_catIso_of_equiv`.
-/

@[expose] public section

namespace Papers.arxiv_1808_06242

open PaperLib.UniversalAlgebra CategoryTheory Cardinal

section Reindexing
universe w u₁ v₁ u₂ v₂

/-- Reindex a `Δ`-algebra structure on `A` into a `Δ'`-algebra structure along `φ : Δ.Idx ≃ Δ'.Idx`
and `eArity : ∀ j : Δ'.Idx, Δ.Arity (φ.symm j) ≃ Δ'.Arity j` via `op (φ.symm j) (α ∘ eArity j)`. -/
@[instance_reducible]
def reindex {Δ : OpSignature.{u₁, v₁}} {Δ' : OpSignature.{u₂, v₂}}
    (φ : Δ.Idx ≃ Δ'.Idx) (eArity : ∀ j : Δ'.Idx, Δ.Arity (φ.symm j) ≃ Δ'.Arity j)
    (A : Type w) [inst : InfinitaryAlgebra Δ A] : InfinitaryAlgebra Δ' A where
  op j α := @InfinitaryAlgebra.op Δ A inst (φ.symm j) (α ∘ eArity j)

/-- Definitional unfolding of `reindex`. -/
theorem reindex_def {Δ : OpSignature.{u₁, v₁}} {Δ' : OpSignature.{u₂, v₂}}
    (φ : Δ.Idx ≃ Δ'.Idx) (eArity : ∀ j : Δ'.Idx, Δ.Arity (φ.symm j) ≃ Δ'.Arity j)
    (A : Type w) [inst : InfinitaryAlgebra Δ A] :
    reindex φ eArity A =
      { op := fun j α ↦ @InfinitaryAlgebra.op Δ A inst (φ.symm j) (α ∘ eArity j) } := rfl

/-- Operation evaluation in `reindex φ eArity A`. -/
theorem reindex_op {Δ : OpSignature.{u₁, v₁}} {Δ' : OpSignature.{u₂, v₂}}
    (φ : Δ.Idx ≃ Δ'.Idx) (eArity : ∀ j : Δ'.Idx, Δ.Arity (φ.symm j) ≃ Δ'.Arity j)
    (A : Type w) [inst : InfinitaryAlgebra Δ A] (j : Δ'.Idx) (α : Δ'.Arity j → A) :
    @InfinitaryAlgebra.op Δ' A (reindex φ eArity A) j α =
      @InfinitaryAlgebra.op Δ A inst (φ.symm j) (α ∘ eArity j) := rfl

/-- Strict concrete functor `AlgCat.{w} Δ ⥤ AlgCat.{w} Δ'` reindexing operation symbols and arities
along `φ : Δ.Idx ≃ Δ'.Idx` and `eArity : ∀ j : Δ'.Idx, Δ.Arity (φ.symm j) ≃ Δ'.Arity j` while
leaving underlying carriers and homomorphism maps definitionally unchanged. -/
def reindexFunctor {Δ : OpSignature.{u₁, v₁}} {Δ' : OpSignature.{u₂, v₂}}
    (φ : Δ.Idx ≃ Δ'.Idx) (eArity : ∀ j : Δ'.Idx, Δ.Arity (φ.symm j) ≃ Δ'.Arity j) :
    AlgCat.{w} Δ ⥤ AlgCat.{w} Δ' where
  obj A := @AlgCat.of Δ' A.carrier (reindex φ eArity A.carrier)
  map {A B} f :=
    let _ : InfinitaryAlgebra Δ' A.carrier := reindex φ eArity A.carrier
    let _ : InfinitaryAlgebra Δ' B.carrier := reindex φ eArity B.carrier
    ConcreteCategory.ofHom ⟨f.hom, fun j α ↦ f.hom.map_op (φ.symm j) (α ∘ eArity j)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Definitional unfolding of `reindexFunctor` on objects. -/
theorem reindexFunctor_obj_def {Δ : OpSignature.{u₁, v₁}} {Δ' : OpSignature.{u₂, v₂}}
    (φ : Δ.Idx ≃ Δ'.Idx) (eArity : ∀ j : Δ'.Idx, Δ.Arity (φ.symm j) ≃ Δ'.Arity j)
    (A : AlgCat.{w} Δ) :
    (reindexFunctor φ eArity).obj A =
      @AlgCat.of Δ' A.carrier (reindex φ eArity A.carrier) := rfl

@[simp, grind =] theorem coe_reindexFunctor_obj {Δ : OpSignature.{u₁, v₁}}
    {Δ' : OpSignature.{u₂, v₂}} (φ : Δ.Idx ≃ Δ'.Idx)
    (eArity : ∀ j : Δ'.Idx, Δ.Arity (φ.symm j) ≃ Δ'.Arity j) (A : AlgCat.{w} Δ) :
    ((reindexFunctor φ eArity).obj A : Type w) = A.carrier := rfl

@[simp, grind =] theorem reindexFunctor_map_apply {Δ : OpSignature.{u₁, v₁}}
    {Δ' : OpSignature.{u₂, v₂}} (φ : Δ.Idx ≃ Δ'.Idx)
    (eArity : ∀ j : Δ'.Idx, Δ.Arity (φ.symm j) ≃ Δ'.Arity j)
    {A B : AlgCat.{w} Δ} (f : A ⟶ B) (x : A.carrier) :
    dsimp% ((reindexFunctor φ eArity).map f :
      (reindexFunctor φ eArity).obj A → (reindexFunctor φ eArity).obj B) x = f x := rfl

/-- `reindexFunctor φ eArity` strictly commutes with the canonical forgetful functors. -/
@[simp] theorem reindexFunctor_comp_forget {Δ : OpSignature.{u₁, v₁}} {Δ' : OpSignature.{u₂, v₂}}
    (φ : Δ.Idx ≃ Δ'.Idx) (eArity : ∀ j : Δ'.Idx, Δ.Arity (φ.symm j) ≃ Δ'.Arity j) :
    reindexFunctor.{w} φ eArity ⋙ forget (AlgCat.{w} Δ') = forget (AlgCat.{w} Δ) := rfl

/-- Inverse family of arity equivalences `∀ i : Δ.Idx, Δ'.Arity (φ.symm.symm i) ≃ Δ.Arity i`
associated to `φ : Δ.Idx ≃ Δ'.Idx` and `eArity : ∀ j : Δ'.Idx, Δ.Arity (φ.symm j) ≃ Δ'.Arity j`. -/
def reindexSymmArity {Δ : OpSignature.{u₁, v₁}} {Δ' : OpSignature.{u₂, v₂}}
    (φ : Δ.Idx ≃ Δ'.Idx) (eArity : ∀ j : Δ'.Idx, Δ.Arity (φ.symm j) ≃ Δ'.Arity j)
    (i : Δ.Idx) : Δ'.Arity (φ.symm.symm i) ≃ Δ.Arity i :=
  (eArity (φ i)).symm.trans (Equiv.cast (congrArg Δ.Arity (φ.symm_apply_apply i)))

/-- Definitional unfolding of `reindexSymmArity`. -/
theorem reindexSymmArity_def {Δ : OpSignature.{u₁, v₁}} {Δ' : OpSignature.{u₂, v₂}}
    (φ : Δ.Idx ≃ Δ'.Idx) (eArity : ∀ j : Δ'.Idx, Δ.Arity (φ.symm j) ≃ Δ'.Arity j) (i : Δ.Idx) :
    reindexSymmArity φ eArity i =
      (eArity (φ i)).symm.trans (Equiv.cast (congrArg Δ.Arity (φ.symm_apply_apply i))) := rfl

private lemma op_cast_arity {I : Type u₁} (P : I → Type v₁) {B : Type w}
    (op₁ : ∀ i : I, (P i → B) → B) {a b : I} (h : a = b) (β : P b → B) :
    op₁ a (fun x : P a ↦ β (cast (congrArg P h) x)) = op₁ b β := by subst h; rfl

private lemma apply_cast_symm_arity {I : Type u₁} {J : Type u₂}
    {Q : I → Type v₁} {P : J → Type v₂} (g : J → I) (e₁ : ∀ j : J, Q (g j) ≃ P j)
    {a b : J} (h : a = b) (h' : g a = g b) (l : P a) :
    e₁ b (cast (congrArg Q h') ((e₁ a).symm l)) = cast (congrArg P h) l := by
  subst h; exact (e₁ a).apply_symm_apply l

private lemma eqToHom_carrier_apply {Δ : OpSignature.{u₁, v₁}} {X Y : AlgCat.{w} Δ}
    (h : X = Y) (hcar : X.carrier = Y.carrier) (x : X.carrier) :
    (eqToHom h : X ⟶ Y) x = cast hcar x := by subst h; rfl

/-- Composing `reindexFunctor φ eArity` with `reindexFunctor φ.symm (reindexSymmArity φ eArity)`
yields the strict identity functor on `AlgCat.{w} Δ`. -/
theorem reindexFunctor_comp_symm {Δ : OpSignature.{u₁, v₁}} {Δ' : OpSignature.{u₂, v₂}}
    (φ : Δ.Idx ≃ Δ'.Idx) (eArity : ∀ j : Δ'.Idx, Δ.Arity (φ.symm j) ≃ Δ'.Arity j) :
    reindexFunctor.{w} φ eArity ⋙ reindexFunctor.{w} φ.symm (reindexSymmArity φ eArity) =
      𝟭 (AlgCat.{w} Δ) := by
  have hObj : ∀ A : AlgCat.{w} Δ,
      (reindexFunctor.{w} φ.symm (reindexSymmArity φ eArity)).obj
        ((reindexFunctor.{w} φ eArity).obj A) = A := fun A ↦ by
    cases A with | @mk X strA =>
    refine congrArg (@AlgCat.mk Δ X) (InfinitaryAlgebra.ext_of_op_eq fun i α ↦ ?_)
    change @InfinitaryAlgebra.op Δ X strA (φ.symm (φ i))
      (fun k ↦ α (cast (congrArg Δ.Arity (φ.symm_apply_apply i))
        ((eArity (φ i)).symm (eArity (φ i) k)))) =
      @InfinitaryAlgebra.op Δ X strA i α
    simp only [Equiv.symm_apply_apply]
    exact op_cast_arity Δ.Arity (@InfinitaryAlgebra.op Δ X strA) (φ.symm_apply_apply i) α
  refine CategoryTheory.Functor.ext hObj fun A₁ A₂ f ↦ AlgCat.ext fun x ↦ ?_
  have hx1 : (eqToHom (hObj A₁)) x = x := eqToHom_carrier_apply (hObj A₁) rfl x
  have hx2 : (eqToHom (hObj A₂).symm) (f x) = f x :=
    eqToHom_carrier_apply (hObj A₂).symm rfl (f x)
  change f x = (eqToHom (hObj A₂).symm) (f ((eqToHom (hObj A₁)) x))
  rw [hx1, hx2]

/-- Composing `reindexFunctor φ.symm (reindexSymmArity φ eArity)` with `reindexFunctor φ eArity`
yields the strict identity functor on `AlgCat.{w} Δ'`. -/
theorem symm_comp_reindexFunctor {Δ : OpSignature.{u₁, v₁}} {Δ' : OpSignature.{u₂, v₂}}
    (φ : Δ.Idx ≃ Δ'.Idx) (eArity : ∀ j : Δ'.Idx, Δ.Arity (φ.symm j) ≃ Δ'.Arity j) :
    reindexFunctor.{w} φ.symm (reindexSymmArity φ eArity) ⋙ reindexFunctor.{w} φ eArity =
      𝟭 (AlgCat.{w} Δ') := by
  have hObj : ∀ B : AlgCat.{w} Δ',
      (reindexFunctor.{w} φ eArity).obj
        ((reindexFunctor.{w} φ.symm (reindexSymmArity φ eArity)).obj B) = B := fun B ↦ by
    cases B with | @mk Y strB =>
    refine congrArg (@AlgCat.mk Δ' Y) (InfinitaryAlgebra.ext_of_op_eq fun j β ↦ ?_)
    change @InfinitaryAlgebra.op Δ' Y strB (φ (φ.symm j))
      (fun l ↦ β (eArity j (cast (congrArg Δ.Arity (φ.symm_apply_apply (φ.symm j)))
        ((eArity (φ (φ.symm j))).symm l)))) =
      @InfinitaryAlgebra.op Δ' Y strB j β
    have hfun : (fun l : Δ'.Arity (φ (φ.symm j)) ↦
        β (eArity j (cast (congrArg Δ.Arity (φ.symm_apply_apply (φ.symm j)))
          ((eArity (φ (φ.symm j))).symm l)))) =
        (fun l ↦ β (cast (congrArg Δ'.Arity (φ.apply_symm_apply j)) l)) := by
      ext l
      exact congrArg β (apply_cast_symm_arity φ.symm eArity
        (φ.apply_symm_apply j) (φ.symm_apply_apply (φ.symm j)) l)
    rw [hfun]
    exact op_cast_arity Δ'.Arity (@InfinitaryAlgebra.op Δ' Y strB) (φ.apply_symm_apply j) β
  refine CategoryTheory.Functor.ext hObj fun B₁ B₂ g ↦ AlgCat.ext fun y ↦ ?_
  have hy1 : (eqToHom (hObj B₁)) y = y := eqToHom_carrier_apply (hObj B₁) rfl y
  have hy2 : (eqToHom (hObj B₂).symm) (g y) = g y :=
    eqToHom_carrier_apply (hObj B₂).symm rfl (g y)
  change g y = (eqToHom (hObj B₂).symm) (g ((eqToHom (hObj B₁)) y))
  rw [hy1, hy2]

end Reindexing

section ForwardIso
universe u

/-- Strict categorical isomorphism `Cat.of (AlgCat.{u} Δ) ≅ Cat.of (AlgCat.{u} Δ')` induced by an
index equivalence `φ : Δ.Idx ≃ Δ'.Idx` and arity equivalences
`eArity : ∀ j : Δ'.Idx, Δ.Arity (φ.symm j) ≃ Δ'.Arity j`. -/
def reindexCatIso {Δ Δ' : OpSignature.{u, u}}
    (φ : Δ.Idx ≃ Δ'.Idx) (eArity : ∀ j : Δ'.Idx, Δ.Arity (φ.symm j) ≃ Δ'.Arity j) :
    Cat.of (AlgCat.{u} Δ) ≅ Cat.of (AlgCat.{u} Δ') where
  hom := (reindexFunctor.{u} φ eArity).toCatHom
  inv := (reindexFunctor.{u} φ.symm (reindexSymmArity φ eArity)).toCatHom
  hom_inv_id := Cat.ext (reindexFunctor_comp_symm φ eArity)
  inv_hom_id := Cat.ext (symm_comp_reindexFunctor φ eArity)

@[simp] theorem reindexCatIso_hom_toFunctor {Δ Δ' : OpSignature.{u, u}}
    (φ : Δ.Idx ≃ Δ'.Idx) (eArity : ∀ j : Δ'.Idx, Δ.Arity (φ.symm j) ≃ Δ'.Arity j) :
    (reindexCatIso φ eArity).hom.toFunctor = reindexFunctor.{u} φ eArity := rfl

@[simp] theorem reindexCatIso_inv_toFunctor {Δ Δ' : OpSignature.{u, u}}
    (φ : Δ.Idx ≃ Δ'.Idx) (eArity : ∀ j : Δ'.Idx, Δ.Arity (φ.symm j) ≃ Δ'.Arity j) :
    (reindexCatIso φ eArity).inv.toFunctor =
      reindexFunctor.{u} φ.symm (reindexSymmArity φ eArity) := rfl

/-- Equivalent operational signatures `Δ.Equiv Δ'` induce a strict concrete categorical isomorphism
between `AlgCat.{u} Δ` and `AlgCat.{u} Δ'` commuting on the nose with the canonical underlying-set
functors. -/
theorem exists_concreteIso_of_equiv {Δ Δ' : OpSignature.{u, u}} (h : Δ.Equiv Δ') :
    ∃ e : Cat.of (AlgCat.{u} Δ) ≅ Cat.of (AlgCat.{u} Δ'),
      e.hom.toFunctor ⋙ forget (AlgCat.{u} Δ') = forget (AlgCat.{u} Δ) := by
  obtain ⟨φ, hφ⟩ := h
  have hcard : ∀ j : Δ'.Idx, #(Δ.Arity (φ.symm j)) = #(Δ'.Arity j) := fun j ↦ by
    simpa only [φ.apply_symm_apply] using hφ (φ.symm j)
  let eArity : ∀ j : Δ'.Idx, Δ.Arity (φ.symm j) ≃ Δ'.Arity j :=
    fun j ↦ (Cardinal.eq.mp (hcard j)).some
  exact ⟨reindexCatIso φ eArity, rfl⟩

/-- Equivalent operational signatures `Δ.Equiv Δ'` induce an isomorphism between the bundled
concrete categories `(AlgCat.{u} Δ, forget)` and `(AlgCat.{u} Δ', forget)` in the slice category
`Over (Cat.of (Type u))`. -/
theorem nonempty_overForgetIso_of_equiv {Δ Δ' : OpSignature.{u, u}} (h : Δ.Equiv Δ') :
    Nonempty (Over.mk (forget (AlgCat.{u} Δ)).toCatHom ≅
      Over.mk (forget (AlgCat.{u} Δ')).toCatHom) :=
  let ⟨e, he⟩ := exists_concreteIso_of_equiv h
  ⟨Over.isoMk e (Cat.ext he)⟩

/-- Equivalent operational signatures `Δ.Equiv Δ'` induce an isomorphism of categories
`Cat.of (AlgCat.{u} Δ) ≅ Cat.of (AlgCat.{u} Δ')`. -/
theorem nonempty_catIso_of_equiv {Δ Δ' : OpSignature.{u, u}} (h : Δ.Equiv Δ') :
    Nonempty (Cat.of (AlgCat.{u} Δ) ≅ Cat.of (AlgCat.{u} Δ')) :=
  let ⟨e, _⟩ := exists_concreteIso_of_equiv h
  ⟨e⟩

end ForwardIso

end Papers.arxiv_1808_06242
