module

public import PaperLib.Algebra.Universal.InfinitaryAlgebra.Support
public import Papers.arxiv_1808_06242.Reindexing

/-!
# Free-Algebra Endomorphism Classes and Concrete Categorical Isomorphism (Lemma 1)

Formalization of Lemma 1 in Walter D. Neumann, *Non-isomorphism of categories of algebras*
(`arXiv:1808.06242v1`): recovering an arbitrary (possibly infinitary) operational signature `Δ`
up to equivalence from the concrete category `(AlgCat.{u} Δ, forget (AlgCat.{u} Δ))`.

Given a free algebra `F = FreeAlg Δ X` whose basis cardinality `#X` is at least the variety rank
`varietyRank Δ`, Neumann partitions the complement `nonBasisSet Δ X = F \ X` under the smallest
equivalence relation `endoEquivSetoid Δ X` containing the endomorphism reachability relation
`endoReachRel Δ X`. The resulting quotient `OpClassQuot Δ X` is in canonical bijection
`opIdxEquivClassQuot` with the operation symbol index type `Δ.Idx`, and the orbit generators
`IsClassEndoGenerator` of the class indexed by `i : Δ.Idx` induce `X`-ary algebraic operations on
`F` of essential rank `#(Δ.Arity i)`. Transporting free algebras, non-generator complements,
endomorphism reachability, and essential ranks across any concrete equivalence yields signature
equivalence `Δ.Equiv Δ'`.

## Main declarations

- `Papers.arxiv_1808_06242.nonBasisSet`, `Papers.arxiv_1808_06242.NonBasisElem`,
  `Papers.arxiv_1808_06242.nonBasisSet_eq_iUnion_range_app`,
  `Papers.arxiv_1808_06242.NonBasisElem.headIdx`,
  `Papers.arxiv_1808_06242.endoReachRel`, `Papers.arxiv_1808_06242.endoEquivSetoid`,
  `Papers.arxiv_1808_06242.OpClassQuot`, `Papers.arxiv_1808_06242.OpClassQuot.headIdx`.
- `Papers.arxiv_1808_06242.headIdx_eq_of_endoReachRel`,
  `Papers.arxiv_1808_06242.headIdx_eq_of_endoEquiv`,
  `Papers.arxiv_1808_06242.endoReachRel_app_var_of_injective`,
  `Papers.arxiv_1808_06242.endoEquiv_iff_headIdx_eq`,
  `Papers.arxiv_1808_06242.opIdxEquivClassQuot`.
- `Papers.arxiv_1808_06242.IsClassEndoGenerator`,
  `Papers.arxiv_1808_06242.isClassEndoGenerator_iff_exists_injective`,
  `Papers.arxiv_1808_06242.exists_isClassEndoGenerator`,
  `Papers.arxiv_1808_06242.essentialRank_of_isClassEndoGenerator`.
- `Papers.arxiv_1808_06242.equiv_of_concreteEquivalence`,
  `Papers.arxiv_1808_06242.equiv_of_concreteIso`,
  `Papers.arxiv_1808_06242.exists_concreteIso_iff_equiv`,
  `Papers.arxiv_1808_06242.equiv_of_overForgetIso`,
  `Papers.arxiv_1808_06242.nonempty_overForgetIso_iff_equiv`.
- `Papers.arxiv_1808_06242.not_nonempty_overForgetIso_unary_magma`,
  `Papers.arxiv_1808_06242.not_nonempty_overForgetIso_pointed_empty`,
  `Papers.arxiv_1808_06242.not_nonempty_overForgetIso_countableInfinitary_magma`.

## Source correspondence

- Source file: `main.tex` (`arXiv:1808.06242v1`).
- Section 2, Lemma 1 proof, lines 96–114 (*endomorphism reachability $R$, generated equivalence
  relation $S$ on $Y = F \setminus X$, and bijection $\phi : I \xrightarrow{\sim} J = Y / S$*):
  `nonBasisSet`, `NonBasisElem`, `nonBasisSet_eq_iUnion_range_app`, `NonBasisElem.headIdx`,
  `endoReachRel`, `endoEquivSetoid`, `OpClassQuot`, `headIdx_eq_of_endoReachRel`,
  `headIdx_eq_of_endoEquiv`, `endoReachRel_app_var_of_injective`, `endoEquiv_iff_headIdx_eq`,
  `opIdxEquivClassQuot`.
- Section 2, Lemma 1 proof, lines 116–127 (*orbit generators $y \in \phi(i)$ and recovery of
  $|K_i|$ as the essential rank of $\hat y^F$*): `IsClassEndoGenerator`,
  `isClassEndoGenerator_iff_exists_injective`, `exists_isClassEndoGenerator`,
  `essentialRank_of_isClassEndoGenerator`.
- Section 2, Lemma 1 statement and full proof, lines 80–127 (*concretely isomorphic categories
  $(\mathfrak{A}(\Delta), s)$ and $(\mathfrak{A}(\Delta'), s)$ have equivalent types*):
  `equiv_of_concreteEquivalence`, `equiv_of_concreteIso`, `exists_concreteIso_iff_equiv`,
  `equiv_of_overForgetIso`, `nonempty_overForgetIso_iff_equiv`.

## Formalization notes

- On line 47 of `main.tex` (`arXiv:1808.06242v1`), a $K$-ary operation on $F$ is printed as
  $f \colon F^K \to K$; lines 49–52 immediately use the intended codomain $f \colon F^K \to F$,
  modeled by `(K → F) → F` in `PaperLib.UniversalAlgebra.opSupport` and
  `PaperLib.UniversalAlgebra.essentialRank`.
-/

@[expose] public section

namespace Papers.arxiv_1808_06242

open PaperLib.UniversalAlgebra CategoryTheory Cardinal

/-! ### Neumann's Free-Algebra Endomorphism Decomposition -/

section EndoDecomposition
universe u

/-- Complement `Y = F \ X` of the variable generator set `Set.range Term.var` inside the free term
algebra `Term Δ X`. -/
def nonBasisSet (Δ : OpSignature.{u, u}) (X : Type u) : Set (Term Δ X) :=
  (Set.range (Term.var : X → Term Δ X))ᶜ

/-- Definitional unfolding of `nonBasisSet`. -/
theorem nonBasisSet_def (Δ : OpSignature.{u, u}) (X : Type u) :
    nonBasisSet Δ X = (Set.range (Term.var : X → Term Δ X))ᶜ := rfl

@[simp, grind =] theorem mem_nonBasisSet_iff {Δ : OpSignature.{u, u}} {X : Type u} {t : Term Δ X} :
    t ∈ nonBasisSet Δ X ↔ t ∉ Set.range (Term.var : X → Term Δ X) := Iff.rfl

/-- No variable generator `Term.var x` belongs to `nonBasisSet Δ X`. -/
theorem var_not_mem_nonBasisSet {Δ : OpSignature.{u, u}} {X : Type u} (x : X) :
    Term.var x ∉ nonBasisSet Δ X := fun h ↦ h ⟨x, rfl⟩

/-- Every composite operation term `Term.app i α` belongs to `nonBasisSet Δ X`. -/
@[grind .] theorem app_mem_nonBasisSet {Δ : OpSignature.{u, u}} {X : Type u} (i : Δ.Idx)
    (α : Δ.Arity i → Term Δ X) : Term.app i α ∈ nonBasisSet Δ X :=
  Term.not_mem_range_var_of_app i α

/-- Carrier subtype `↥(nonBasisSet Δ X)` of composite (non-generator) elements of `FreeAlg Δ X`. -/
abbrev NonBasisElem (Δ : OpSignature.{u, u}) (X : Type u) : Type u := ↥(nonBasisSet Δ X)

/-- The non-generator complement `nonBasisSet Δ X` coincides with the indexed union
`⋃ i : Δ.Idx, Set.range (Term.app i)` of all composite operation-application ranges. -/
theorem nonBasisSet_eq_iUnion_range_app (Δ : OpSignature.{u, u}) (X : Type u) :
    nonBasisSet Δ X = ⋃ i : Δ.Idx, Set.range (Term.app i) := by
  ext t; simp only [mem_nonBasisSet_iff, Set.mem_range, not_exists, Set.mem_iUnion]
  cases t with
  | var x => exact ⟨fun h ↦ (h x rfl).elim, fun ⟨i, α, h⟩ ↦ (Term.var_ne_app x i α h.symm).elim⟩
  | app i α => exact ⟨fun _ ↦ ⟨i, α, rfl⟩, fun _ x hx ↦ Term.var_ne_app x i α hx⟩

namespace NonBasisElem

/-- Outermost operation symbol `i : Δ.Idx` of a composite element `y : NonBasisElem Δ X`. -/
def headIdx {Δ : OpSignature.{u, u}} {X : Type u} : NonBasisElem Δ X → Δ.Idx
  | ⟨.var x, h⟩ => (h ⟨x, rfl⟩).elim
  | ⟨.app i _, _⟩ => i

@[simp, grind =] theorem headIdx_app {Δ : OpSignature.{u, u}} {X : Type u} (i : Δ.Idx)
    (α : Δ.Arity i → Term Δ X) (h : Term.app i α ∈ nonBasisSet Δ X) :
    headIdx ⟨Term.app i α, h⟩ = i := rfl

/-- Construct an element of `NonBasisElem Δ X` from an operation symbol `i : Δ.Idx` and argument
tuple `α : Δ.Arity i → Term Δ X`. -/
def mkApp {Δ : OpSignature.{u, u}} {X : Type u} (i : Δ.Idx) (α : Δ.Arity i → Term Δ X) :
    NonBasisElem Δ X := ⟨Term.app i α, app_mem_nonBasisSet i α⟩

/-- Definitional unfolding of `NonBasisElem.mkApp`. -/
theorem mkApp_def {Δ : OpSignature.{u, u}} {X : Type u} (i : Δ.Idx) (α : Δ.Arity i → Term Δ X) :
    mkApp i α = ⟨Term.app i α, app_mem_nonBasisSet i α⟩ := rfl

@[simp, grind =] theorem coe_mkApp {Δ : OpSignature.{u, u}} {X : Type u} (i : Δ.Idx)
    (α : Δ.Arity i → Term Δ X) : (mkApp i α).1 = Term.app i α := rfl

@[simp, grind =] theorem headIdx_mkApp {Δ : OpSignature.{u, u}} {X : Type u} (i : Δ.Idx)
    (α : Δ.Arity i → Term Δ X) : (mkApp i α).headIdx = i := rfl

/-- Every element `y : NonBasisElem Δ X` is equal to `NonBasisElem.mkApp y.headIdx α` for some
argument tuple `α : Δ.Arity y.headIdx → Term Δ X`. -/
theorem exists_eq_mkApp {Δ : OpSignature.{u, u}} {X : Type u} (y : NonBasisElem Δ X) :
    ∃ α : Δ.Arity y.headIdx → Term Δ X, y = mkApp y.headIdx α := by
  rcases y with ⟨t, ht⟩
  cases t with
  | var x => exact (ht ⟨x, rfl⟩).elim
  | app _ α => exact ⟨α, rfl⟩

end NonBasisElem

/-- Endomorphism reachability relation on `NonBasisElem Δ X`: `endoReachRel Δ X y₁ y₂` holds when
some endomorphism `ψ : FreeAlg Δ X ⟶ FreeAlg Δ X` maps `y₁.1` to `y₂.1`. -/
def endoReachRel (Δ : OpSignature.{u, u}) (X : Type u) (y₁ y₂ : NonBasisElem Δ X) : Prop :=
  ∃ ψ : FreeAlg Δ X ⟶ FreeAlg Δ X, ψ y₁.1 = y₂.1

/-- Definitional unfolding of `endoReachRel`. -/
theorem endoReachRel_def (Δ : OpSignature.{u, u}) (X : Type u) (y₁ y₂ : NonBasisElem Δ X) :
    endoReachRel Δ X y₁ y₂ = (∃ ψ : FreeAlg Δ X ⟶ FreeAlg Δ X, ψ y₁.1 = y₂.1) := rfl

@[grind =] theorem endoReachRel_iff {Δ : OpSignature.{u, u}} {X : Type u}
    {y₁ y₂ : NonBasisElem Δ X} :
    endoReachRel Δ X y₁ y₂ ↔ ∃ ψ : FreeAlg Δ X ⟶ FreeAlg Δ X, ψ y₁.1 = y₂.1 := Iff.rfl

/-- Reflexivity of `endoReachRel Δ X` via the identity endomorphism of `FreeAlg Δ X`. -/
@[refl] theorem endoReachRel_refl {Δ : OpSignature.{u, u}} {X : Type u} (y : NonBasisElem Δ X) :
    endoReachRel Δ X y y := ⟨𝟙 (FreeAlg Δ X), rfl⟩

/-- Transitivity of `endoReachRel Δ X` via composition of endomorphisms of `FreeAlg Δ X`. -/
theorem endoReachRel.trans {Δ : OpSignature.{u, u}} {X : Type u}
    {y₁ y₂ y₃ : NonBasisElem Δ X} (h₁₂ : endoReachRel Δ X y₁ y₂)
    (h₂₃ : endoReachRel Δ X y₂ y₃) : endoReachRel Δ X y₁ y₃ := by
  obtain ⟨ψ₁, h₁⟩ := h₁₂; obtain ⟨ψ₂, h₂⟩ := h₂₃
  refine ⟨ψ₁ ≫ ψ₂, ?_⟩; change ψ₂ (ψ₁ y₁.1) = y₃.1; rw [h₁, h₂]

/-- Smallest equivalence relation (`Setoid`) on `NonBasisElem Δ X` containing `endoReachRel Δ X`. -/
def endoEquivSetoid (Δ : OpSignature.{u, u}) (X : Type u) : Setoid (NonBasisElem Δ X) :=
  Relation.EqvGen.setoid (endoReachRel Δ X)

/-- Definitional unfolding of `endoEquivSetoid`. -/
theorem endoEquivSetoid_def (Δ : OpSignature.{u, u}) (X : Type u) :
    endoEquivSetoid Δ X = Relation.EqvGen.setoid (endoReachRel Δ X) := rfl

@[simp, grind =] theorem endoEquivSetoid_rel {Δ : OpSignature.{u, u}} {X : Type u}
    {y₁ y₂ : NonBasisElem Δ X} :
    (endoEquivSetoid Δ X).r y₁ y₂ ↔ Relation.EqvGen (endoReachRel Δ X) y₁ y₂ := Iff.rfl

/-- Quotient `OpClassQuot Δ X` of composite terms `NonBasisElem Δ X` by the equivalence relation
generated by endomorphism reachability. -/
def OpClassQuot (Δ : OpSignature.{u, u}) (X : Type u) : Type u :=
  Quotient (endoEquivSetoid Δ X)

/-- Definitional unfolding of `OpClassQuot`. -/
theorem OpClassQuot_def (Δ : OpSignature.{u, u}) (X : Type u) :
    OpClassQuot Δ X = Quotient (endoEquivSetoid Δ X) := rfl

/-- Endomorphisms of `FreeAlg Δ X` preserve the outermost operation symbol: if
`endoReachRel Δ X y₁ y₂`, then `y₁.headIdx = y₂.headIdx`. -/
theorem headIdx_eq_of_endoReachRel {Δ : OpSignature.{u, u}} {X : Type u}
    {y₁ y₂ : NonBasisElem Δ X} (h : endoReachRel Δ X y₁ y₂) : y₁.headIdx = y₂.headIdx := by
  rcases y₁ with ⟨t₁, h₁⟩; cases t₁ with
  | var x => exact (h₁ ⟨x, rfl⟩).elim
  | app i α =>
    rcases y₂ with ⟨t₂, h₂⟩; cases t₂ with
    | var x => exact (h₂ ⟨x, rfl⟩).elim
    | app j β =>
      obtain ⟨ψ, hψ⟩ := h
      exact Term.app_injective_left ((ψ.hom.map_op i α).symm.trans hψ)

/-- Equivalent elements under `endoEquivSetoid Δ X` have the same outermost operation symbol. -/
theorem headIdx_eq_of_endoEquiv {Δ : OpSignature.{u, u}} {X : Type u}
    {y₁ y₂ : NonBasisElem Δ X} (h : (endoEquivSetoid Δ X).r y₁ y₂) : y₁.headIdx = y₂.headIdx := by
  induction h with
  | rel _ _ hrel => exact headIdx_eq_of_endoReachRel hrel
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Well-defined head-operation index map `OpClassQuot Δ X → Δ.Idx` descending from
`NonBasisElem.headIdx`. -/
def OpClassQuot.headIdx {Δ : OpSignature.{u, u}} {X : Type u} : OpClassQuot Δ X → Δ.Idx :=
  Quotient.lift NonBasisElem.headIdx fun _ _ ↦ headIdx_eq_of_endoEquiv

@[simp, grind =] theorem OpClassQuot.headIdx_mk {Δ : OpSignature.{u, u}} {X : Type u}
    (y : NonBasisElem Δ X) :
    OpClassQuot.headIdx (Quotient.mk (endoEquivSetoid Δ X) y) = y.headIdx := rfl

/-- Whenever `u : Δ.Arity i → X` is injective, every composite term `Term.app i α` with head symbol
`i` is the image of `Term.app i (Term.var ∘ u)` under an endomorphism of `FreeAlg Δ X`. -/
theorem endoReachRel_app_var_of_injective {Δ : OpSignature.{u, u}} {X : Type u} {i : Δ.Idx}
    {u : Δ.Arity i → X} (hu : Function.Injective u) (α : Δ.Arity i → Term Δ X) :
    endoReachRel Δ X (NonBasisElem.mkApp i (Term.var ∘ u)) (NonBasisElem.mkApp i α) := by
  classical
  let v : X → Term Δ X := fun x ↦
    if h : ∃ k : Δ.Arity i, u k = x then α h.choose else Term.var x
  have hv : ∀ k : Δ.Arity i, v (u k) = α k := fun k ↦ by
    dsimp only [v]; split_ifs with hex
    · exact congrArg α (hu hex.choose_spec)
    · exact (hex ⟨k, rfl⟩).elim
  refine ⟨FreeAlg.homEquiv.symm v, ?_⟩
  change Term.evalHom v (Term.app i (Term.var ∘ u)) = Term.app i α
  rw [Term.evalHom_app]; exact congrArg (Term.app i) (funext hv)

/-- When `varietyRank Δ ≤ #X`, every arity type `Δ.Arity i` admits an injective map into `X`. -/
theorem exists_injective_arity_of_varietyRank_le {Δ : OpSignature.{u, u}} {X : Type u}
    (hX : varietyRank Δ ≤ #X) (i : Δ.Idx) : ∃ u : Δ.Arity i → X, Function.Injective u :=
  let ⟨f⟩ := (Cardinal.le_def (Δ.Arity i) X).mp ((card_arity_le_varietyRank Δ i).trans hX)
  ⟨f, f.injective⟩

/-- When `varietyRank Δ ≤ #X`, two composite terms in `NonBasisElem Δ X` lie in the same
`endoEquivSetoid Δ X`-class if and only if they have the same outermost operation symbol. -/
theorem endoEquiv_iff_headIdx_eq {Δ : OpSignature.{u, u}} {X : Type u}
    (hX : varietyRank Δ ≤ #X) {y₁ y₂ : NonBasisElem Δ X} :
    (endoEquivSetoid Δ X).r y₁ y₂ ↔ y₁.headIdx = y₂.headIdx := by
  refine ⟨headIdx_eq_of_endoEquiv, fun h ↦ ?_⟩
  rcases y₁ with ⟨t₁, h₁⟩; cases t₁ with
  | var x => exact (h₁ ⟨x, rfl⟩).elim
  | app i α₁ =>
    rcases y₂ with ⟨t₂, h₂⟩; cases t₂ with
    | var x => exact (h₂ ⟨x, rfl⟩).elim
    | app j α₂ =>
      change i = j at h; subst h
      obtain ⟨u, hu⟩ := exists_injective_arity_of_varietyRank_le hX i
      exact Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.symm _ _
          (Relation.EqvGen.rel _ _ (endoReachRel_app_var_of_injective hu α₁)))
        (Relation.EqvGen.rel _ _ (endoReachRel_app_var_of_injective hu α₂))

/-- Canonical bijection `Δ.Idx ≃ OpClassQuot Δ X` between operation symbols of `Δ` and
`endoEquivSetoid Δ X`-equivalence classes when `varietyRank Δ ≤ #X`. -/
noncomputable def opIdxEquivClassQuot {Δ : OpSignature.{u, u}} {X : Type u}
    (hX : varietyRank Δ ≤ #X) : Δ.Idx ≃ OpClassQuot Δ X where
  toFun i := Quotient.mk (endoEquivSetoid Δ X)
    (NonBasisElem.mkApp i (Term.var ∘ (exists_injective_arity_of_varietyRank_le hX i).choose))
  invFun := OpClassQuot.headIdx
  left_inv _ := rfl
  right_inv c := Quotient.inductionOn c fun _ ↦
    Quotient.sound ((endoEquiv_iff_headIdx_eq hX).mpr rfl)

@[simp, grind =] theorem opIdxEquivClassQuot_symm_apply {Δ : OpSignature.{u, u}} {X : Type u}
    (hX : varietyRank Δ ≤ #X) (c : OpClassQuot Δ X) :
    (opIdxEquivClassQuot hX).symm c = c.headIdx := rfl

@[simp, grind =] theorem headIdx_opIdxEquivClassQuot {Δ : OpSignature.{u, u}} {X : Type u}
    (hX : varietyRank Δ ≤ #X) (i : Δ.Idx) : (opIdxEquivClassQuot hX i).headIdx = i := rfl

/-- Under `varietyRank Δ ≤ #X`, a composite element `y : NonBasisElem Δ X` represents the class
`opIdxEquivClassQuot hX i` if and only if `y.headIdx = i`. -/
@[simp, grind =] theorem mk_eq_opIdxEquivClassQuot_iff {Δ : OpSignature.{u, u}} {X : Type u}
    (hX : varietyRank Δ ≤ #X) {y : NonBasisElem Δ X} {i : Δ.Idx} :
    (Quotient.mk (endoEquivSetoid Δ X) y : OpClassQuot Δ X) = opIdxEquivClassQuot hX i ↔
      y.headIdx = i :=
  (opIdxEquivClassQuot hX).symm.injective.eq_iff.symm

@[simp, grind =] theorem mk_mkApp_eq_opIdxEquivClassQuot {Δ : OpSignature.{u, u}} {X : Type u}
    (hX : varietyRank Δ ≤ #X) (i : Δ.Idx) (α : Δ.Arity i → Term Δ X) :
    (Quotient.mk (endoEquivSetoid Δ X) (NonBasisElem.mkApp i α) : OpClassQuot Δ X) =
      opIdxEquivClassQuot hX i :=
  (mk_eq_opIdxEquivClassQuot_iff hX).mpr rfl

/-- An element `y : NonBasisElem Δ X` is an endomorphism orbit generator of an equivalence class
`c : OpClassQuot Δ X` if `y` belongs to `c` and every element `z` of `c` is reachable from `y`
under an endomorphism of `FreeAlg Δ X`. -/
def IsClassEndoGenerator {Δ : OpSignature.{u, u}} {X : Type u}
    (c : OpClassQuot Δ X) (y : NonBasisElem Δ X) : Prop :=
  Quotient.mk (endoEquivSetoid Δ X) y = c ∧
    ∀ z : NonBasisElem Δ X, Quotient.mk (endoEquivSetoid Δ X) z = c → endoReachRel Δ X y z

/-- Definitional unfolding of `IsClassEndoGenerator`. -/
theorem isClassEndoGenerator_def {Δ : OpSignature.{u, u}} {X : Type u}
    (c : OpClassQuot Δ X) (y : NonBasisElem Δ X) :
    IsClassEndoGenerator c y =
      (Quotient.mk (endoEquivSetoid Δ X) y = c ∧
        ∀ z : NonBasisElem Δ X, Quotient.mk (endoEquivSetoid Δ X) z = c →
          endoReachRel Δ X y z) := rfl

@[grind =] theorem isClassEndoGenerator_iff {Δ : OpSignature.{u, u}} {X : Type u}
    {c : OpClassQuot Δ X} {y : NonBasisElem Δ X} :
    IsClassEndoGenerator c y ↔
      Quotient.mk (endoEquivSetoid Δ X) y = c ∧
        ∀ z : NonBasisElem Δ X, Quotient.mk (endoEquivSetoid Δ X) z = c →
          endoReachRel Δ X y z := Iff.rfl

/-- When `varietyRank Δ ≤ #X`, an element `y : NonBasisElem Δ X` is an endomorphism orbit generator
of `opIdxEquivClassQuot hX i` if and only if `y.1 = Term.app i (Term.var ∘ u)` for some injective
map `u : Δ.Arity i → X`. -/
theorem isClassEndoGenerator_iff_exists_injective {Δ : OpSignature.{u, u}} {X : Type u}
    (hX : varietyRank Δ ≤ #X) {i : Δ.Idx} {y : NonBasisElem Δ X} :
    IsClassEndoGenerator (opIdxEquivClassQuot hX i) y ↔
      ∃ u : Δ.Arity i → X, Function.Injective u ∧ y.1 = Term.app i (Term.var ∘ u) := by
  refine ⟨fun ⟨hy_cls, hy_gen⟩ ↦ ?_, fun ⟨u, hu, hy_eq⟩ ↦ ?_⟩
  · have hy_idx : y.headIdx = i := (mk_eq_opIdxEquivClassQuot_iff hX).mp hy_cls
    rcases y with ⟨ty, hy_mem⟩
    cases ty with
    | var x => exact (hy_mem ⟨x, rfl⟩).elim
    | app j β =>
      change j = i at hy_idx
      subst hy_idx
      obtain ⟨u₀, hu₀⟩ := exists_injective_arity_of_varietyRank_le hX j
      obtain ⟨ψ, hψ⟩ := hy_gen (NonBasisElem.mkApp j (Term.var ∘ u₀))
        (mk_mkApp_eq_opIdxEquivClassQuot hX j (Term.var ∘ u₀))
      have hmap : ψ (Term.app j β) = Term.app j (ψ.hom ∘ β) := ψ.hom.map_op j β
      have hψβ : ψ.hom ∘ β = Term.var ∘ u₀ := Term.app_injective_right (hmap.symm.trans hψ)
      have hmem : ∀ k : Δ.Arity j, β k ∈ Set.range (Term.var : X → Term Δ X) := fun k ↦ by
        refine Term.mem_range_var_of_hom_mem_range_var ψ.hom ?_
        have hk := congrFun hψβ k
        exact ⟨u₀ k, hk.symm⟩
      classical
      choose u hu using hmem
      have hβ : β = Term.var ∘ u := funext fun k ↦ (hu k).symm
      have hu_inj : Function.Injective u := fun k₁ k₂ huk ↦ by
        have hβk : β k₁ = β k₂ := by rw [hβ]; exact congrArg Term.var huk
        have hψk : (ψ.hom ∘ β) k₁ = (ψ.hom ∘ β) k₂ := congrArg ψ.hom hβk
        rw [hψβ] at hψk
        exact hu₀ (Term.var_injective hψk)
      exact ⟨u, hu_inj, congrArg (Term.app j) hβ⟩
  · have hy_mk : y = NonBasisElem.mkApp i (Term.var ∘ u) := Subtype.ext hy_eq
    rw [hy_mk]
    refine ⟨mk_mkApp_eq_opIdxEquivClassQuot hX i (Term.var ∘ u), fun z hz ↦ ?_⟩
    have hz_idx : z.headIdx = i := (mk_eq_opIdxEquivClassQuot_iff hX).mp hz
    rcases z with ⟨tz, hz_mem⟩
    cases tz with
    | var x => exact (hz_mem ⟨x, rfl⟩).elim
    | app j α =>
      change j = i at hz_idx
      subst hz_idx
      exact endoReachRel_app_var_of_injective hu α

/-- When `varietyRank Δ ≤ #X`, every equivalence class `c : OpClassQuot Δ X` admits an endomorphism
orbit generator `y : NonBasisElem Δ X`. -/
theorem exists_isClassEndoGenerator {Δ : OpSignature.{u, u}} {X : Type u}
    (hX : varietyRank Δ ≤ #X) (c : OpClassQuot Δ X) :
    ∃ y : NonBasisElem Δ X, IsClassEndoGenerator c y := by
  let i : Δ.Idx := (opIdxEquivClassQuot hX).symm c
  have hc : opIdxEquivClassQuot hX i = c := (opIdxEquivClassQuot hX).apply_symm_apply c
  obtain ⟨u, hu⟩ := exists_injective_arity_of_varietyRank_le hX i
  refine ⟨NonBasisElem.mkApp i (Term.var ∘ u), ?_⟩
  rw [← hc]
  exact (isClassEndoGenerator_iff_exists_injective hX).mpr ⟨u, hu, rfl⟩

/-- When `varietyRank Δ ≤ #X`, any endomorphism orbit generator `y` of `opIdxEquivClassQuot hX i`
induces an `X`-ary algebraic operation `Term.evalOp (Term Δ X) y.1` on `Term Δ X` of essential rank
`#(Δ.Arity i)`. -/
theorem essentialRank_of_isClassEndoGenerator {Δ : OpSignature.{u, u}} {X : Type u}
    (hX : varietyRank Δ ≤ #X) {i : Δ.Idx} {y : NonBasisElem Δ X}
    (hy : IsClassEndoGenerator (opIdxEquivClassQuot hX i) y) :
    essentialRank (Term.evalOp (Term Δ X) y.1) = #(Δ.Arity i) := by
  obtain ⟨u, hu, hy_eq⟩ := (isClassEndoGenerator_iff_exists_injective hX).mp hy
  rw [hy_eq, Term.essentialRank_evalOp_app_var hu]

end EndoDecomposition

/-! ### Recovery of Operational Signature from Concrete Equivalences and Concrete Isomorphisms -/

section ConcreteEquivalence
universe u

private lemma hom_ext_of_concreteEquivalence {Δ Δ' : OpSignature.{u, u}}
    (E : AlgCat.{u} Δ ≌ AlgCat.{u} Δ')
    (η : forget (AlgCat.{u} Δ) ≅ E.functor ⋙ forget (AlgCat.{u} Δ'))
    {X : Type u} {B : AlgCat.{u} Δ'} {h₁ h₂ : E.functor.obj (FreeAlg Δ X) ⟶ B}
    (h : ∀ x : X, h₁ (η.hom.app (FreeAlg Δ X) (Term.var x)) =
      h₂ (η.hom.app (FreeAlg Δ X) (Term.var x))) : h₁ = h₂ := by
  have heval : ∀ (f : E.functor.obj (FreeAlg Δ X) ⟶ B) (x : X),
      E.counitIso.hom.app B (η.hom.app (E.inverse.obj B)
        ((E.unitIso.hom.app (FreeAlg Δ X) ≫ E.inverse.map f) (Term.var x))) =
        f (η.hom.app (FreeAlg Δ X) (Term.var x)) := fun f x ↦ by
    have hnat : η.hom.app (E.inverse.obj B)
        ((E.unitIso.hom.app (FreeAlg Δ X) ≫ E.inverse.map f) (Term.var x)) =
        E.functor.map (E.unitIso.hom.app (FreeAlg Δ X) ≫ E.inverse.map f)
          (η.hom.app (FreeAlg Δ X) (Term.var x)) :=
      ConcreteCategory.congr_hom
        (η.hom.naturality (E.unitIso.hom.app (FreeAlg Δ X) ≫ E.inverse.map f))
        (FreeAlg.iot Δ X x)
    have hcounit_nat : E.functor.map (E.inverse.map f) ≫ E.counitIso.hom.app B =
        E.counitIso.hom.app (E.functor.obj (FreeAlg Δ X)) ≫ f := E.counitIso.hom.naturality f
    have hmor : E.functor.map (E.unitIso.hom.app (FreeAlg Δ X) ≫ E.inverse.map f) ≫
        E.counitIso.hom.app B = f := by
      rw [E.functor.map_comp, Category.assoc, hcounit_nat,
        ← Category.assoc, E.functor_unitIso_comp (FreeAlg Δ X)]
      exact Category.id_comp f
    rw [hnat]; exact ConcreteCategory.congr_hom hmor (η.hom.app (FreeAlg Δ X) (Term.var x))
  have hadj : E.unitIso.hom.app (FreeAlg Δ X) ≫ E.inverse.map h₁ =
      E.unitIso.hom.app (FreeAlg Δ X) ≫ E.inverse.map h₂ := by
    refine FreeAlg.hom_ext fun x ↦ ?_
    have hcounit : η.hom.app (E.inverse.obj B)
        ((E.unitIso.hom.app (FreeAlg Δ X) ≫ E.inverse.map h₁) (Term.var x)) =
        η.hom.app (E.inverse.obj B)
          ((E.unitIso.hom.app (FreeAlg Δ X) ≫ E.inverse.map h₂) (Term.var x)) := by
      apply (AlgCat.equivOfIso (E.counitIso.app B)).injective
      change E.counitIso.hom.app B _ = E.counitIso.hom.app B _
      rw [heval h₁ x, heval h₂ x, h x]
    exact (η.app (E.inverse.obj B)).toEquiv.injective hcounit
  exact E.inverse.map_injective ((cancel_epi (E.unitIso.hom.app (FreeAlg Δ X))).mp hadj)

private noncomputable def freeAlgIsoOfConcreteEquivalence {Δ Δ' : OpSignature.{u, u}}
    (E : AlgCat.{u} Δ ≌ AlgCat.{u} Δ')
    (η : forget (AlgCat.{u} Δ) ≅ E.functor ⋙ forget (AlgCat.{u} Δ')) (X : Type u) :
    FreeAlg Δ' X ≅ E.functor.obj (FreeAlg Δ X) := by
  let fwd : FreeAlg Δ' X ⟶ E.functor.obj (FreeAlg Δ X) :=
    FreeAlg.homEquiv.symm (fun x ↦ η.hom.app (FreeAlg Δ X) (Term.var x))
  let g : FreeAlg Δ X ⟶ E.inverse.obj (FreeAlg Δ' X) :=
    FreeAlg.homEquiv.symm (fun x ↦ η.inv.app (E.inverse.obj (FreeAlg Δ' X))
      (E.counitIso.inv.app (FreeAlg Δ' X) (Term.var x)))
  let bwd : E.functor.obj (FreeAlg Δ X) ⟶ FreeAlg Δ' X :=
    E.functor.map g ≫ E.counitIso.hom.app (FreeAlg Δ' X)
  have hbwd_var : ∀ x : X, bwd (η.hom.app (FreeAlg Δ X) (Term.var x)) = Term.var x := fun x ↦ by
    have hnat : η.hom.app (E.inverse.obj (FreeAlg Δ' X)) (g (Term.var x)) =
        E.functor.map g (η.hom.app (FreeAlg Δ X) (Term.var x)) :=
      ConcreteCategory.congr_hom (η.hom.naturality g) (FreeAlg.iot Δ X x)
    change E.counitIso.hom.app (FreeAlg Δ' X)
      (E.functor.map g (η.hom.app (FreeAlg Δ X) (Term.var x))) = Term.var x
    rw [← hnat]
    have hg : g (Term.var x) = η.inv.app (E.inverse.obj (FreeAlg Δ' X))
        (E.counitIso.inv.app (FreeAlg Δ' X) (Term.var x)) := rfl
    have hη : η.hom.app (E.inverse.obj (FreeAlg Δ' X))
        (η.inv.app (E.inverse.obj (FreeAlg Δ' X))
          (E.counitIso.inv.app (FreeAlg Δ' X) (Term.var x))) =
        E.counitIso.inv.app (FreeAlg Δ' X) (Term.var x) :=
      ConcreteCategory.congr_hom (C := Type u)
        (η.inv_hom_id_app (E.inverse.obj (FreeAlg Δ' X)))
        (E.counitIso.inv.app (FreeAlg Δ' X) (Term.var x))
    rw [hg, hη]
    exact ConcreteCategory.congr_hom (E.counitIso.inv_hom_id_app (FreeAlg Δ' X)) (Term.var x)
  refine ⟨fwd, bwd, FreeAlg.hom_ext hbwd_var, hom_ext_of_concreteEquivalence E η fun x ↦ ?_⟩
  change fwd (bwd (η.hom.app (FreeAlg Δ X) (Term.var x))) = η.hom.app (FreeAlg Δ X) (Term.var x)
  rw [hbwd_var x]; rfl

private lemma freeAlgIsoOfConcreteEquivalence_var {Δ Δ' : OpSignature.{u, u}}
    (E : AlgCat.{u} Δ ≌ AlgCat.{u} Δ')
    (η : forget (AlgCat.{u} Δ) ≅ E.functor ⋙ forget (AlgCat.{u} Δ')) (X : Type u) (x : X) :
    (freeAlgIsoOfConcreteEquivalence E η X).hom (Term.var x) =
      η.hom.app (FreeAlg Δ X) (Term.var x) := rfl

private def opClassQuotEquivOfReachEquiv {Δ Δ' : OpSignature.{u, u}} {X : Type u}
    (βY : NonBasisElem Δ' X ≃ NonBasisElem Δ X)
    (hreach : ∀ y₁' y₂' : NonBasisElem Δ' X,
      endoReachRel Δ' X y₁' y₂' ↔ endoReachRel Δ X (βY y₁') (βY y₂')) :
    OpClassQuot Δ' X ≃ OpClassQuot Δ X := by
  have heqv_fwd : ∀ y₁' y₂' : NonBasisElem Δ' X,
      (endoEquivSetoid Δ' X).r y₁' y₂' → (endoEquivSetoid Δ X).r (βY y₁') (βY y₂') := by
    intro _ _ h; induction h with
    | rel _ _ hr => exact Relation.EqvGen.rel _ _ ((hreach _ _).mp hr)
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  have heqv_bwd : ∀ y₁ y₂ : NonBasisElem Δ X,
      (endoEquivSetoid Δ X).r y₁ y₂ → (endoEquivSetoid Δ' X).r (βY.symm y₁) (βY.symm y₂) := by
    intro _ _ h; induction h with
    | rel a b hr =>
      refine Relation.EqvGen.rel _ _ ((hreach (βY.symm a) (βY.symm b)).mpr ?_)
      simpa only [Equiv.apply_symm_apply] using hr
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  exact
    { toFun := Quotient.lift
        (fun y' ↦ (Quotient.mk (endoEquivSetoid Δ X) (βY y') : OpClassQuot Δ X))
        fun _ _ h ↦ Quotient.sound (heqv_fwd _ _ h)
      invFun := Quotient.lift
        (fun y ↦ (Quotient.mk (endoEquivSetoid Δ' X) (βY.symm y) : OpClassQuot Δ' X))
        fun _ _ h ↦ Quotient.sound (heqv_bwd _ _ h)
      left_inv := fun c' ↦ Quotient.inductionOn c' fun y' ↦
        congrArg (Quotient.mk (endoEquivSetoid Δ' X)) (βY.symm_apply_apply y')
      right_inv := fun c ↦ Quotient.inductionOn c fun y ↦
        congrArg (Quotient.mk (endoEquivSetoid Δ X)) (βY.apply_symm_apply y) }

private lemma isClassEndoGenerator_of_reachEquiv {Δ Δ' : OpSignature.{u, u}} {X : Type u}
    (βY : NonBasisElem Δ' X ≃ NonBasisElem Δ X)
    (hreach : ∀ y₁' y₂' : NonBasisElem Δ' X,
      endoReachRel Δ' X y₁' y₂' ↔ endoReachRel Δ X (βY y₁') (βY y₂'))
    {c' : OpClassQuot Δ' X} {y' : NonBasisElem Δ' X} (hy' : IsClassEndoGenerator c' y') :
    IsClassEndoGenerator (opClassQuotEquivOfReachEquiv βY hreach c') (βY y') := by
  let βQ := opClassQuotEquivOfReachEquiv βY hreach
  have hmk : ∀ w' : NonBasisElem Δ' X,
      (Quotient.mk (endoEquivSetoid Δ X) (βY w') : OpClassQuot Δ X) =
        βQ (Quotient.mk (endoEquivSetoid Δ' X) w' : OpClassQuot Δ' X) := fun _ ↦ rfl
  refine ⟨(hmk y').trans (congrArg βQ hy'.1), fun z hz ↦ ?_⟩
  obtain ⟨z', rfl⟩ := βY.surjective z
  exact (hreach y' z').mp (hy'.2 z' (βQ.injective ((hmk z').symm.trans hz)))

/-- Any concrete categorical equivalence `(E, η)` between `(AlgCat.{u} Δ, forget)` and
`(AlgCat.{u} Δ', forget)` forces equivalence of operational signatures `Δ.Equiv Δ'`. -/
theorem equiv_of_concreteEquivalence {Δ Δ' : OpSignature.{u, u}}
    (E : AlgCat.{u} Δ ≌ AlgCat.{u} Δ')
    (η : forget (AlgCat.{u} Δ) ≅ E.functor ⋙ forget (AlgCat.{u} Δ')) : Δ.Equiv Δ' := by
  let κ : Cardinal.{u} := max (varietyRank Δ) (varietyRank Δ')
  let X : Type u := κ.out
  have hX : varietyRank Δ ≤ #X := (le_max_left _ _).trans_eq (Cardinal.mk_out κ).symm
  have hX' : varietyRank Δ' ≤ #X := (le_max_right _ _).trans_eq (Cardinal.mk_out κ).symm
  let θ : FreeAlg Δ' X ≅ E.functor.obj (FreeAlg Δ X) := freeAlgIsoOfConcreteEquivalence E η X
  let β : Term Δ' X ≃ Term Δ X :=
    (AlgCat.equivOfIso θ).toEquiv.trans (η.app (FreeAlg Δ X)).toEquiv.symm
  have hβ_apply : ∀ t' : Term Δ' X, β t' = η.inv.app (FreeAlg Δ X) (θ.hom t') := fun _ ↦ rfl
  have hβ_var : ∀ x : X, β (Term.var x) = Term.var x := fun x ↦ by
    rw [hβ_apply, freeAlgIsoOfConcreteEquivalence_var]
    exact ConcreteCategory.congr_hom (η.hom_inv_id_app (FreeAlg Δ X)) (FreeAlg.iot Δ X x)
  have hβ_symm_var : ∀ x : X, β.symm (Term.var x) = Term.var x := fun x ↦
    β.injective ((β.apply_symm_apply (Term.var x)).trans (hβ_var x).symm)
  have hβ_nonBasis : ∀ t' : Term Δ' X, β t' ∈ nonBasisSet Δ X ↔ t' ∈ nonBasisSet Δ' X :=
    fun t' ↦ by
      simp only [mem_nonBasisSet_iff, Set.mem_range, not_exists]
      refine ⟨fun h x hx ↦ h x (by rw [← hx, hβ_var]), fun h x hx ↦ h x ?_⟩
      exact ((hβ_symm_var x).symm.trans (congrArg β.symm hx)).trans (β.symm_apply_apply t')
  let βY : NonBasisElem Δ' X ≃ NonBasisElem Δ X :=
    { toFun := fun y' ↦ ⟨β y'.1, (hβ_nonBasis y'.1).mpr y'.2⟩
      invFun := fun y ↦ ⟨β.symm y.1, (hβ_nonBasis (β.symm y.1)).mp
        (by simpa only [Equiv.apply_symm_apply] using y.2)⟩
      left_inv := fun y' ↦ Subtype.ext (β.symm_apply_apply y'.1)
      right_inv := fun y ↦ Subtype.ext (β.apply_symm_apply y.1) }
  let endoEquiv : (FreeAlg Δ' X ⟶ FreeAlg Δ' X) ≃ (FreeAlg Δ X ⟶ FreeAlg Δ X) :=
    { toFun := fun ψ' ↦ E.fullyFaithfulFunctor.preimage (θ.inv ≫ ψ' ≫ θ.hom)
      invFun := fun ψ ↦ θ.hom ≫ E.functor.map ψ ≫ θ.inv
      left_inv := fun ψ' ↦ by simp
      right_inv := fun ψ ↦ E.functor.map_injective (by simp) }
  have hendo_conj : ∀ (ψ' : FreeAlg Δ' X ⟶ FreeAlg Δ' X) (t' : Term Δ' X),
      endoEquiv ψ' (β t') = β (ψ' t') := fun ψ' t' ↦ by
    have hmap : θ.hom ≫ E.functor.map (endoEquiv ψ') = ψ' ≫ θ.hom := by simp [endoEquiv]
    have hnat : (endoEquiv ψ' : FreeAlg Δ X ⟶ FreeAlg Δ X)
        (η.inv.app (FreeAlg Δ X) (θ.hom t')) =
        η.inv.app (FreeAlg Δ X) (E.functor.map (endoEquiv ψ') (θ.hom t')) :=
      (ConcreteCategory.congr_hom (C := Type u) (η.inv.naturality (endoEquiv ψ'))
        (θ.hom t')).symm
    have hmor : E.functor.map (endoEquiv ψ') (θ.hom t') = θ.hom (ψ' t') :=
      ConcreteCategory.congr_hom hmap t'
    rw [hβ_apply, hnat, hmor]; rfl
  have hreach : ∀ y₁' y₂' : NonBasisElem Δ' X,
      endoReachRel Δ' X y₁' y₂' ↔ endoReachRel Δ X (βY y₁') (βY y₂') := fun y₁' y₂' ↦
    ⟨fun ⟨ψ', hψ'⟩ ↦
       ⟨endoEquiv ψ', by change endoEquiv ψ' (β y₁'.1) = β y₂'.1; rw [hendo_conj, hψ']⟩,
     fun ⟨ψ, hψ⟩ ↦ ⟨endoEquiv.symm ψ,
       β.injective (by rw [← hendo_conj, endoEquiv.apply_symm_apply]; exact hψ)⟩⟩
  have hevalOp_conj : ∀ t' : Term Δ' X, Term.evalOp (Term Δ X) (β t') =
      fun α ↦ β (Term.evalOp (Term Δ' X) t' (fun x ↦ β.symm (α x))) := fun t' ↦ by
    ext α
    let ψ' : FreeAlg Δ' X ⟶ FreeAlg Δ' X := FreeAlg.homEquiv.symm (fun x ↦ β.symm (α x))
    have hψ : endoEquiv ψ' = FreeAlg.homEquiv.symm α := FreeAlg.hom_ext fun x ↦ by
      have hx := congrArg (endoEquiv ψ') (hβ_var x).symm
      have hψ'_var : ψ' (Term.var x) = β.symm (α x) := rfl
      rw [hx, hendo_conj, hψ'_var, β.apply_symm_apply]; rfl
    exact (congrArg (fun f : FreeAlg Δ X ⟶ FreeAlg Δ X ↦ f (β t')) hψ).symm.trans
      (hendo_conj ψ' t')
  have herank : ∀ t' : Term Δ' X,
      essentialRank (Term.evalOp (Term Δ X) (β t')) =
        essentialRank (Term.evalOp (Term Δ' X) t') := fun t' ↦ by
    rw [hevalOp_conj t']; exact essentialRank_conj_carrier β (Term.evalOp (Term Δ' X) t')
  let βQ : OpClassQuot Δ' X ≃ OpClassQuot Δ X := opClassQuotEquivOfReachEquiv βY hreach
  let φ : Δ.Idx ≃ Δ'.Idx :=
    (opIdxEquivClassQuot hX).trans (βQ.symm.trans (opIdxEquivClassQuot hX').symm)
  refine ⟨φ, fun i ↦ ?_⟩
  obtain ⟨y', hy'⟩ := exists_isClassEndoGenerator hX' (opIdxEquivClassQuot hX' (φ i))
  have hcls : βQ (opIdxEquivClassQuot hX' (φ i)) = opIdxEquivClassQuot hX i := by
    simp only [φ, Equiv.trans_apply, Equiv.apply_symm_apply]
  have hy : IsClassEndoGenerator (opIdxEquivClassQuot hX i) (βY y') :=
    hcls ▸ isClassEndoGenerator_of_reachEquiv βY hreach hy'
  exact (essentialRank_of_isClassEndoGenerator hX hy).symm.trans
    ((herank y'.1).trans (essentialRank_of_isClassEndoGenerator hX' hy'))

/-- If `AlgCat.{u} Δ` and `AlgCat.{u} Δ'` are concretely isomorphic by a categorical isomorphism
`e` commuting strictly with the canonical underlying-set functors, then `Δ.Equiv Δ'`. -/
theorem equiv_of_concreteIso {Δ Δ' : OpSignature.{u, u}}
    (e : Cat.of (AlgCat.{u} Δ) ≅ Cat.of (AlgCat.{u} Δ'))
    (he : e.hom.toFunctor ⋙ forget (AlgCat.{u} Δ') = forget (AlgCat.{u} Δ)) : Δ.Equiv Δ' :=
  equiv_of_concreteEquivalence (Cat.equivOfIso e) (eqToIso he.symm)

/-- Necessary and sufficient criterion for strict concrete categorical isomorphism between
`(AlgCat.{u} Δ, forget)` and `(AlgCat.{u} Δ', forget)`: such an isomorphism exists if and only if
`Δ.Equiv Δ'`. -/
theorem exists_concreteIso_iff_equiv {Δ Δ' : OpSignature.{u, u}} :
    (∃ e : Cat.of (AlgCat.{u} Δ) ≅ Cat.of (AlgCat.{u} Δ'),
      e.hom.toFunctor ⋙ forget (AlgCat.{u} Δ') = forget (AlgCat.{u} Δ)) ↔ Δ.Equiv Δ' :=
  ⟨fun ⟨e, he⟩ ↦ equiv_of_concreteIso e he, exists_concreteIso_of_equiv⟩

/-- Slice formulation of concrete signature recovery: if `Over.mk (forget (AlgCat.{u} Δ)).toCatHom`
and `Over.mk (forget (AlgCat.{u} Δ')).toCatHom` are isomorphic in `Over (Cat.of (Type u))`, then
`Δ.Equiv Δ'`. -/
theorem equiv_of_overForgetIso {Δ Δ' : OpSignature.{u, u}}
    (h : Nonempty (Over.mk (forget (AlgCat.{u} Δ)).toCatHom ≅
      Over.mk (forget (AlgCat.{u} Δ')).toCatHom)) : Δ.Equiv Δ' :=
  let ⟨iso⟩ := h
  equiv_of_concreteIso ((Over.forget _).mapIso iso) (congrArg Cat.Hom.toFunctor iso.hom.w)

/-- Complete characterization of concrete isomorphism in `Over (Cat.of (Type u))`: the concrete
categories `(AlgCat.{u} Δ, forget)` and `(AlgCat.{u} Δ', forget)` are isomorphic over `Type u` if
and only if `Δ.Equiv Δ'`. -/
theorem nonempty_overForgetIso_iff_equiv {Δ Δ' : OpSignature.{u, u}} :
    Nonempty (Over.mk (forget (AlgCat.{u} Δ)).toCatHom ≅
      Over.mk (forget (AlgCat.{u} Δ')).toCatHom) ↔ Δ.Equiv Δ' :=
  ⟨equiv_of_overForgetIso, nonempty_overForgetIso_of_equiv⟩

end ConcreteEquivalence

/-! ### Concrete Non-Isomorphism Witnesses -/

section ConcreteWitnesses
universe u

/-- The concrete category of unary algebras is not concretely isomorphic to the concrete category
of binary magmas. -/
theorem not_nonempty_overForgetIso_unary_magma :
    ¬ Nonempty (Over.mk (forget (AlgCat.{0} OpSignature.unary.{0, 0})).toCatHom ≅
      Over.mk (forget (AlgCat.{0} OpSignature.magma.{0})).toCatHom) :=
  fun h ↦ OpSignature.not_unary_equiv_magma (equiv_of_overForgetIso h)

/-- The concrete category of pointed sets (one nullary constant) is not concretely isomorphic to
the concrete category of bare sets (empty signature). -/
theorem not_nonempty_overForgetIso_pointed_empty :
    ¬ Nonempty (Over.mk (forget (AlgCat.{u} OpSignature.pointed.{u, u})).toCatHom ≅
      Over.mk (forget (AlgCat.{u} OpSignature.empty.{u, u})).toCatHom) :=
  fun h ↦ OpSignature.not_pointed_equiv_empty (equiv_of_overForgetIso h)

/-- The concrete category of algebras with one countably infinitary operation is not concretely
isomorphic to the concrete category of binary magmas. -/
theorem not_nonempty_overForgetIso_countableInfinitary_magma :
    ¬ Nonempty (Over.mk (forget (AlgCat.{0} OpSignature.countableInfinitary.{0, 0})).toCatHom ≅
      Over.mk (forget (AlgCat.{0} OpSignature.magma.{0})).toCatHom) :=
  fun h ↦ OpSignature.not_countableInfinitary_equiv_magma (equiv_of_overForgetIso h)

end ConcreteWitnesses

end Papers.arxiv_1808_06242
