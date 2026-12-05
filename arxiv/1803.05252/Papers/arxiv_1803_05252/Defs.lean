module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Martin-Maroto, Gonzalo G. de
   Polavieja, "Algebraic Machine Learning", arXiv:1803.05252 (v1),
   https://arxiv.org/abs/1803.05252. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Order.Defs.Lattice
public import Mathlib.Order.Ideal
public import PaperLib.Order.Category.FreeSemilattice

/-!
# Algebraic Machine Learning: Core Definitions

Core algebraic structures, atomized semilattice models, graph and dual-algebra systems, traces,
trace constraints, Stone ideal atomization, and pinning structures for `arXiv:1803.05252v1`
(*Algebraic Machine Learning* by Fernando Martin-Maroto and Gonzalo G. de Polavieja; pinned to
`main.tex`).

## Main declarations

- `OrderRel`, `RelSet`: positive and negative order relations over constants `C` using
  `FreeSemilatSup C`.
- `AtomizedModel`: semilattice over constants `C` atomized by atoms `A`, with `termAtoms`,
  `modelLe`, `discriminant` (`\mathbf{dis}`), `atomLarger`, and `IsFreer`.
- `idealAtomSet`, `idealAtomizedModel`: Stone-type embedding of any join-semilattice into
  sets of ideals (`Order.Ideal`).
- `AlgebraGraphSystem`: master and dual directed graph pair (`Digraph` + `Relation.ReflTransGen`),
  with lower/upper segments (`GL`, `GU`, `GLa`, `GLc`, `dualGLa`), `trace` (`\mathbf{Tr}`), and
  positive/negative trace constraints.
- `pinningTerm`, `pinningRelSet`: pinning terms $T_\phi$ and pinning relations $R_p(M)$.

## Source correspondence

- `main.tex` Sections 2.2--2.6, 2.9, 3.4, and Appendix A: elements of the algebra, graph and
  dual algebra, atomized models, trace and trace constraints, pinning terms, and algebraic
  freedom.

## Formalization notes

None in this core definitions module. See `README.md` for notes on Theorems 4--5 (Appendix B),
Algorithm 1 (Appendix C), and Section 3.4.
-/

public section

namespace Papers.arxiv_1803_05252

universe u v w

/-! ### Terms, order relations, and semilattice satisfaction -/

/-- An order relation pair `(lhs, rhs)` between terms over constants `C`, representing `lhs < rhs`
when placed in a positive relation set or `¬ (lhs < rhs)` when placed in a negative relation set. -/
abbrev OrderRel (C : Type u) : Type u := FreeSemilatSup C × FreeSemilatSup C

/-- A training or constraint relation set `R` consisting of positive relations `R⁺` and negative
relations `R⁻` between terms over constants `C`. -/
@[ext]
structure RelSet (C : Type u) : Type u where
  /-- Positive order relations `(a, b)` representing `a < b`. -/
  pos : Set (OrderRel C)
  /-- Negative order relations `(a, b)` representing `¬ (a < b)`. -/
  neg : Set (OrderRel C)

/-- The positive-only restriction `R⁺` of a relation set `R`. -/
def RelSet.posOnly {C : Type u} (R : RelSet C) : RelSet C :=
  ⟨R.pos, ∅⟩

lemma RelSet.posOnly_def {C : Type u} (R : RelSet C) : R.posOnly = ⟨R.pos, ∅⟩ := by
  unfold RelSet.posOnly
  rfl

@[simp, grind =]
lemma RelSet.pos_posOnly {C : Type u} (R : RelSet C) : R.posOnly.pos = R.pos := by
  rw [RelSet.posOnly_def]

@[simp, grind =]
lemma RelSet.neg_posOnly {C : Type u} (R : RelSet C) : R.posOnly.neg = ∅ := by
  rw [RelSet.posOnly_def]

/-- Evaluation of a term over constants `C` inside a bounded join-semilattice `S` via an
interpretation `eval : C → S`. -/
noncomputable def evalTerm {C : Type u} {S : Type v} [SemilatticeSup S] [OrderBot S]
    (eval : C → S) (t : FreeSemilatSup C) : S :=
  FreeSemilatSup.lift eval t

lemma evalTerm_def {C : Type u} {S : Type v} [SemilatticeSup S] [OrderBot S]
    (eval : C → S) (t : FreeSemilatSup C) :
    evalTerm eval t = FreeSemilatSup.lift eval t := by
  unfold evalTerm
  rfl

@[simp, grind =]
lemma evalTerm_bot {C : Type u} {S : Type v} [SemilatticeSup S] [OrderBot S]
    (eval : C → S) : evalTerm eval ⊥ = ⊥ := by
  rw [evalTerm_def, map_bot]

@[simp, grind =]
lemma evalTerm_singleton {C : Type u} {S : Type v} [SemilatticeSup S] [OrderBot S]
    (eval : C → S) (c : C) : evalTerm eval (FreeSemilatSup.singleton c) = eval c := by
  rw [evalTerm_def, FreeSemilatSup.lift_singleton]

@[simp, grind =]
lemma evalTerm_sup {C : Type u} {S : Type v} [SemilatticeSup S] [OrderBot S]
    (eval : C → S) (a b : FreeSemilatSup C) :
    evalTerm eval (a ⊔ b) = evalTerm eval a ⊔ evalTerm eval b := by
  rw [evalTerm_def, map_sup, evalTerm_def, evalTerm_def]

lemma evalTerm_mono {C : Type u} {S : Type v} [SemilatticeSup S] [OrderBot S]
    (eval : C → S) {a b : FreeSemilatSup C} (h : a ≤ b) :
    evalTerm eval a ≤ evalTerm eval b := by
  rw [evalTerm_def, evalTerm_def]
  exact OrderHomClass.mono (FreeSemilatSup.lift eval) h

/-- Evaluation of a nonempty term over constants `C` inside any join-semilattice `S` (without
requiring `OrderBot S`). -/
noncomputable def evalNonemptyTerm {C : Type u} {S : Type v} [SemilatticeSup S]
    (eval : C → S) (t : {t : FreeSemilatSup C // t ≠ ⊥}) : S :=
  t.1.toFinset.sup' (by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply t.2
    rw [← FreeSemilatSup.ofFinset_toFinset t.1, hne, FreeSemilatSup.ofFinset_empty]) eval

lemma evalNonemptyTerm_def {C : Type u} {S : Type v} [SemilatticeSup S]
    (eval : C → S) (t : {t : FreeSemilatSup C // t ≠ ⊥}) :
    evalNonemptyTerm eval t = t.1.toFinset.sup' (by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      apply t.2
      rw [← FreeSemilatSup.ofFinset_toFinset t.1, hne, FreeSemilatSup.ofFinset_empty]) eval := by
  unfold evalNonemptyTerm
  rfl

lemma evalNonemptyTerm_eq_evalTerm {C : Type u} {S : Type v} [SemilatticeSup S] [OrderBot S]
    (eval : C → S) (t : {t : FreeSemilatSup C // t ≠ ⊥}) :
    evalNonemptyTerm eval t = evalTerm eval t.1 := by
  rw [evalNonemptyTerm_def, evalTerm_def, FreeSemilatSup.lift_def]
  exact Finset.sup'_eq_sup _ eval

/-- Satisfaction of a positive order relation `r.1 ≤ r.2` in a bounded join-semilattice `S`. -/
def SatisfiesPos {C : Type u} {S : Type v} [SemilatticeSup S] [OrderBot S]
    (eval : C → S) (r : OrderRel C) : Prop :=
  evalTerm eval r.1 ≤ evalTerm eval r.2

lemma SatisfiesPos_def {C : Type u} {S : Type v} [SemilatticeSup S] [OrderBot S]
    (eval : C → S) (r : OrderRel C) :
    SatisfiesPos eval r = (evalTerm eval r.1 ≤ evalTerm eval r.2) := by
  unfold SatisfiesPos
  rfl

@[simp, grind =]
lemma satisfiesPos_iff {C : Type u} {S : Type v} [SemilatticeSup S] [OrderBot S]
    (eval : C → S) (r : OrderRel C) :
    SatisfiesPos eval r ↔ evalTerm eval r.1 ≤ evalTerm eval r.2 :=
  Iff.rfl

/-- Satisfaction of a negative order relation `¬ (r.1 ≤ r.2)` in a bounded join-semilattice `S`. -/
def SatisfiesNeg {C : Type u} {S : Type v} [SemilatticeSup S] [OrderBot S]
    (eval : C → S) (r : OrderRel C) : Prop :=
  ¬ (evalTerm eval r.1 ≤ evalTerm eval r.2)

lemma SatisfiesNeg_def {C : Type u} {S : Type v} [SemilatticeSup S] [OrderBot S]
    (eval : C → S) (r : OrderRel C) :
    SatisfiesNeg eval r = ¬ (evalTerm eval r.1 ≤ evalTerm eval r.2) := by
  unfold SatisfiesNeg
  rfl

@[simp, grind =]
lemma satisfiesNeg_iff {C : Type u} {S : Type v} [SemilatticeSup S] [OrderBot S]
    (eval : C → S) (r : OrderRel C) :
    SatisfiesNeg eval r ↔ ¬ (evalTerm eval r.1 ≤ evalTerm eval r.2) :=
  Iff.rfl

/-- Satisfaction of a relation set `R` by a bounded join-semilattice interpretation `(S, eval)`. -/
def SatisfiesRelSet {C : Type u} {S : Type v} [SemilatticeSup S] [OrderBot S]
    (eval : C → S) (R : RelSet C) : Prop :=
  (∀ r ∈ R.pos, SatisfiesPos eval r) ∧ (∀ r ∈ R.neg, SatisfiesNeg eval r)

lemma SatisfiesRelSet_def {C : Type u} {S : Type v} [SemilatticeSup S] [OrderBot S]
    (eval : C → S) (R : RelSet C) :
    SatisfiesRelSet eval R =
      ((∀ r ∈ R.pos, SatisfiesPos eval r) ∧ (∀ r ∈ R.neg, SatisfiesNeg eval r)) := by
  unfold SatisfiesRelSet
  rfl

@[simp, grind =]
lemma satisfiesRelSet_iff {C : Type u} {S : Type v} [SemilatticeSup S] [OrderBot S]
    (eval : C → S) (R : RelSet C) :
    SatisfiesRelSet eval R ↔
      (∀ r ∈ R.pos, SatisfiesPos eval r) ∧ (∀ r ∈ R.neg, SatisfiesNeg eval r) :=
  Iff.rfl

/-- Consistency (satisfiability) of a relation set `R`: existence of a bounded join-semilattice
model satisfying `R`. -/
def RelSet.Consistent {C : Type u} (R : RelSet C) : Prop :=
  ∃ (S : Type u) (_ : SemilatticeSup S) (_ : OrderBot S) (eval : C → S), SatisfiesRelSet eval R

lemma RelSet.consistent_def {C : Type u} (R : RelSet C) :
    R.Consistent = ∃ (S : Type u) (_ : SemilatticeSup S) (_ : OrderBot S) (eval : C → S),
      SatisfiesRelSet eval R := by
  unfold RelSet.Consistent
  rfl

/-- Semantic entailment of a positive relation `q` by a relation set `R` across bounded
join-semilattices. -/
def EntailsPos {C : Type u} (R : RelSet C) (q : OrderRel C) : Prop :=
  ∀ (S : Type u) [SemilatticeSup S] [OrderBot S] (eval : C → S),
    SatisfiesRelSet eval R → SatisfiesPos eval q

lemma EntailsPos_def {C : Type u} (R : RelSet C) (q : OrderRel C) :
    EntailsPos R q =
      (∀ (S : Type u) [SemilatticeSup S] [OrderBot S] (eval : C → S),
        SatisfiesRelSet eval R → SatisfiesPos eval q) := by
  unfold EntailsPos
  rfl

private def evalKer {C : Type u} {S : Type v} [SemilatticeSup S] [OrderBot S]
    (eval : C → S) : Setoid (FreeSemilatSup C) where
  r a b := evalTerm eval a = evalTerm eval b
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

private structure EvalQuot {C : Type u} {S : Type v} [SemilatticeSup S] [OrderBot S]
    (eval : C → S) : Type u where
  val : Quotient (evalKer eval)

private noncomputable instance instSemilatticeSupEvalQuot {C : Type u} {S : Type v}
    [SemilatticeSup S] [OrderBot S] (eval : C → S) : SemilatticeSup (EvalQuot eval) where
  sup x y := ⟨Quotient.map₂ (· ⊔ ·) (fun _ _ ha _ _ hb ↦ by
    change evalTerm eval _ = evalTerm eval _
    simp only [evalTerm_sup]
    change evalTerm eval _ = evalTerm eval _ at ha hb
    rw [ha, hb]) x.val y.val⟩
  le x y := Quotient.liftOn₂ x.val y.val (fun a b ↦ evalTerm eval a ≤ evalTerm eval b)
    fun _ _ _ _ ha hb ↦ propext (by
      change evalTerm eval _ = evalTerm eval _ at ha hb
      rw [ha, hb])
  le_refl x := by
    obtain ⟨q⟩ := x
    induction q using Quotient.ind with
    | _ a => exact le_rfl
  le_trans x y z := by
    obtain ⟨qx⟩ := x
    obtain ⟨qy⟩ := y
    obtain ⟨qz⟩ := z
    induction qx using Quotient.ind with
    | _ a =>
      induction qy using Quotient.ind with
      | _ b =>
        induction qz using Quotient.ind with
        | _ c => exact le_trans
  le_antisymm x y := by
    obtain ⟨qx⟩ := x
    obtain ⟨qy⟩ := y
    induction qx using Quotient.ind with
    | _ a =>
      induction qy using Quotient.ind with
      | _ b =>
        intro h₁ h₂
        congr 1
        apply Quotient.sound
        exact le_antisymm h₁ h₂
  le_sup_left x y := by
    obtain ⟨qx⟩ := x
    obtain ⟨qy⟩ := y
    induction qx using Quotient.ind with
    | _ a =>
      induction qy using Quotient.ind with
      | _ b =>
        change evalTerm eval a ≤ evalTerm eval (a ⊔ b)
        rw [evalTerm_sup]
        exact le_sup_left
  le_sup_right x y := by
    obtain ⟨qx⟩ := x
    obtain ⟨qy⟩ := y
    induction qx using Quotient.ind with
    | _ a =>
      induction qy using Quotient.ind with
      | _ b =>
        change evalTerm eval b ≤ evalTerm eval (a ⊔ b)
        rw [evalTerm_sup]
        exact le_sup_right
  sup_le x y z := by
    obtain ⟨qx⟩ := x
    obtain ⟨qy⟩ := y
    obtain ⟨qz⟩ := z
    induction qx using Quotient.ind with
    | _ a =>
      induction qy using Quotient.ind with
      | _ b =>
        induction qz using Quotient.ind with
        | _ c =>
          intro h₁ h₂
          change evalTerm eval (a ⊔ b) ≤ evalTerm eval c
          rw [evalTerm_sup]
          exact sup_le h₁ h₂

private noncomputable instance instOrderBotEvalQuot {C : Type u} {S : Type v}
    [SemilatticeSup S] [OrderBot S] (eval : C → S) : OrderBot (EvalQuot eval) where
  bot := ⟨Quotient.mk (evalKer eval) ⊥⟩
  bot_le x := by
    obtain ⟨qx⟩ := x
    induction qx using Quotient.ind with
    | _ a =>
      change evalTerm eval ⊥ ≤ evalTerm eval a
      rw [evalTerm_bot]
      exact bot_le

private def mkEvalQuot {C : Type u} {S : Type v} [SemilatticeSup S] [OrderBot S]
    (eval : C → S) (t : FreeSemilatSup C) : EvalQuot eval :=
  ⟨Quotient.mk (evalKer eval) t⟩

private lemma evalTerm_evalQuot {C : Type u} {S : Type v} [SemilatticeSup S] [OrderBot S]
    (eval : C → S) (t : FreeSemilatSup C) :
    evalTerm (fun c ↦ mkEvalQuot eval (FreeSemilatSup.singleton c)) t = mkEvalQuot eval t := by
  rw [← FreeSemilatSup.ofFinset_toFinset t]
  induction t.toFinset using Finset.cons_induction with
  | empty =>
    rw [FreeSemilatSup.ofFinset_empty, evalTerm_bot]
    rfl
  | cons c s hc ih =>
    rw [FreeSemilatSup.ofFinset_cons hc, evalTerm_sup, evalTerm_singleton, ih]
    rfl

private theorem satisfiesPos_evalQuot_iff {C : Type u} {S : Type v} [SemilatticeSup S] [OrderBot S]
    (eval : C → S) (r : OrderRel C) :
    SatisfiesPos (fun c ↦ mkEvalQuot eval (FreeSemilatSup.singleton c)) r ↔
      SatisfiesPos eval r := by
  simp only [satisfiesPos_iff, evalTerm_evalQuot]
  rfl

/-- Universe-polymorphic introduction for `RelSet.Consistent` from any bounded join-semilattice
model in an arbitrary universe `Type v`. -/
theorem RelSet.consistent_of_satisfies {C : Type u} {S : Type v} [SemilatticeSup S] [OrderBot S]
    {eval : C → S} {R : RelSet C} (hsat : SatisfiesRelSet eval R) : R.Consistent := by
  refine ⟨EvalQuot eval, inferInstance, inferInstance,
    fun c ↦ mkEvalQuot eval (FreeSemilatSup.singleton c), ?_⟩
  rw [satisfiesRelSet_iff] at hsat ⊢
  refine ⟨fun r hr ↦ (satisfiesPos_evalQuot_iff eval r).mpr (hsat.1 r hr), fun r hr ↦ ?_⟩
  rw [satisfiesNeg_iff, ← satisfiesPos_iff]
  intro hpos
  exact hsat.2 r hr ((satisfiesPos_evalQuot_iff eval r).mp hpos)

/-- Universe-polymorphic elimination of `EntailsPos` into any bounded join-semilattice model in
an arbitrary universe `Type v`. -/
theorem EntailsPos.elim {C : Type u} {S : Type v} [SemilatticeSup S] [OrderBot S]
    {R : RelSet C} {q : OrderRel C} (h : EntailsPos R q)
    (eval : C → S) (hsat : SatisfiesRelSet eval R) : SatisfiesPos eval q := by
  have hsatQ :
      SatisfiesRelSet (fun c ↦ mkEvalQuot eval (FreeSemilatSup.singleton c)) R := by
    rw [satisfiesRelSet_iff] at hsat ⊢
    refine ⟨fun r hr ↦ (satisfiesPos_evalQuot_iff eval r).mpr (hsat.1 r hr), fun r hr ↦ ?_⟩
    rw [satisfiesNeg_iff, ← satisfiesPos_iff]
    intro hpos
    exact hsat.2 r hr ((satisfiesPos_evalQuot_iff eval r).mp hpos)
  exact (satisfiesPos_evalQuot_iff eval q).mp
    (h (EvalQuot eval) (fun c ↦ mkEvalQuot eval (FreeSemilatSup.singleton c)) hsatQ)

/-! ### Atomized models and Stone ideal representation -/

/-- An atomized semilattice model over constants `C` and atoms `A`, assigning to each constant
`c : C` the set `constAtoms c` of atoms included in `c`. -/
@[ext]
structure AtomizedModel (C : Type u) (A : Type v) : Type (max u v) where
  /-- The set of atoms ${\bf GL}^a(c)$ contained in constant `c`. -/
  constAtoms : C → Set A

/-- A finite atomized semilattice model over constants `C` and atoms `A`, carrying a finite
atom universe `atoms : Finset A` and per-constant `Finset A` incidences. -/
@[ext]
structure FinAtomizedModel (C : Type u) (A : Type v) : Type (max u v) where
  /-- The finite set of atoms ${\bf A}(M)$ of the model. -/
  atoms : Finset A
  /-- The finite set of atoms contained in constant `c`. -/
  constAtoms : C → Finset A
  /-- Every atom in a constant belongs to `atoms`. -/
  subset_atoms : ∀ c, constAtoms c ⊆ atoms

/-- Coercion from a finite atomized model to `AtomizedModel`. -/
def FinAtomizedModel.toAtomizedModel {C : Type u} {A : Type v}
    (M : FinAtomizedModel C A) : AtomizedModel C A where
  constAtoms c := (M.constAtoms c : Set A)

@[simp, grind =]
lemma FinAtomizedModel.toAtomizedModel_constAtoms {C : Type u} {A : Type v}
    (M : FinAtomizedModel C A) (c : C) :
    M.toAtomizedModel.constAtoms c = (M.constAtoms c : Set A) := by
  unfold FinAtomizedModel.toAtomizedModel
  rfl

/-- The set of atoms ${\bf GL}^a(t)$ of a term `t : FreeSemilatSup C` in an atomized model `M`,
equal to the union of the atom sets of its component constants. -/
def AtomizedModel.termAtoms {C : Type u} {A : Type v} (M : AtomizedModel C A)
    (t : FreeSemilatSup C) : Set A :=
  ⋃ c ∈ t.toSet, M.constAtoms c

lemma AtomizedModel.termAtoms_def {C : Type u} {A : Type v} (M : AtomizedModel C A)
    (t : FreeSemilatSup C) :
    M.termAtoms t = ⋃ c ∈ t.toSet, M.constAtoms c := by
  unfold AtomizedModel.termAtoms
  rfl

@[simp, grind =]
lemma AtomizedModel.mem_termAtoms {C : Type u} {A : Type v} (M : AtomizedModel C A)
    {t : FreeSemilatSup C} {φ : A} :
    φ ∈ M.termAtoms t ↔ ∃ c ∈ t, φ ∈ M.constAtoms c := by
  simp [AtomizedModel.termAtoms_def]

@[simp, grind =]
lemma AtomizedModel.termAtoms_bot {C : Type u} {A : Type v} (M : AtomizedModel C A) :
    M.termAtoms ⊥ = ∅ := by
  ext φ
  simp

@[simp, grind =]
lemma AtomizedModel.termAtoms_singleton {C : Type u} {A : Type v} (M : AtomizedModel C A)
    (c : C) : M.termAtoms (FreeSemilatSup.singleton c) = M.constAtoms c := by
  ext φ
  simp

@[simp, grind =]
lemma AtomizedModel.termAtoms_sup {C : Type u} {A : Type v} (M : AtomizedModel C A)
    (a b : FreeSemilatSup C) :
    M.termAtoms (a ⊔ b) = M.termAtoms a ∪ M.termAtoms b := by
  ext φ
  simp only [mem_termAtoms, FreeSemilatSup.mem_sup, Set.mem_union]
  constructor
  · rintro ⟨c, hc | hc, hφ⟩
    · exact Or.inl ⟨c, hc, hφ⟩
    · exact Or.inr ⟨c, hc, hφ⟩
  · rintro (⟨c, hc, hφ⟩ | ⟨c, hc, hφ⟩)
    · exact ⟨c, Or.inl hc, hφ⟩
    · exact ⟨c, Or.inr hc, hφ⟩

lemma AtomizedModel.termAtoms_eq_evalTerm {C : Type u} {A : Type v} (M : AtomizedModel C A)
    (t : FreeSemilatSup C) :
    M.termAtoms t = evalTerm M.constAtoms t := by
  rw [← FreeSemilatSup.ofFinset_toFinset t]
  induction t.toFinset using Finset.cons_induction with
  | empty => simp
  | cons c s hc ih =>
    rw [FreeSemilatSup.ofFinset_cons hc, AtomizedModel.termAtoms_sup,
      AtomizedModel.termAtoms_singleton, evalTerm_sup, evalTerm_singleton, ih]

/-- The partial order inclusion $a < b$ induced by an atomized model `M`
(`termAtoms a ⊆ termAtoms b`). -/
def AtomizedModel.modelLe {C : Type u} {A : Type v} (M : AtomizedModel C A)
    (a b : FreeSemilatSup C) : Prop :=
  M.termAtoms a ⊆ M.termAtoms b

lemma AtomizedModel.modelLe_def {C : Type u} {A : Type v} (M : AtomizedModel C A)
    (a b : FreeSemilatSup C) :
    M.modelLe a b = (M.termAtoms a ⊆ M.termAtoms b) := by
  unfold AtomizedModel.modelLe
  rfl

@[simp, grind =]
lemma AtomizedModel.modelLe_iff {C : Type u} {A : Type v} (M : AtomizedModel C A)
    {a b : FreeSemilatSup C} :
    M.modelLe a b ↔ M.termAtoms a ⊆ M.termAtoms b :=
  Iff.rfl

lemma AtomizedModel.modelLe_iff_satisfiesPos {C : Type u} {A : Type v} (M : AtomizedModel C A)
    {a b : FreeSemilatSup C} :
    M.modelLe a b ↔ SatisfiesPos M.constAtoms (a, b) := by
  rw [modelLe_iff, SatisfiesPos_def, termAtoms_eq_evalTerm, termAtoms_eq_evalTerm]

/-- Satisfaction of a relation set `R` by an atomized model `M`. -/
def AtomizedModel.Models {C : Type u} {A : Type v} (M : AtomizedModel C A)
    (R : RelSet C) : Prop :=
  SatisfiesRelSet M.constAtoms R

lemma AtomizedModel.models_def {C : Type u} {A : Type v} (M : AtomizedModel C A)
    (R : RelSet C) :
    M.Models R = SatisfiesRelSet M.constAtoms R := by
  unfold AtomizedModel.Models
  rfl

@[simp, grind =]
lemma AtomizedModel.models_iff {C : Type u} {A : Type v} (M : AtomizedModel C A)
    {R : RelSet C} :
    M.Models R ↔ (∀ r ∈ R.pos, M.modelLe r.1 r.2) ∧ (∀ r ∈ R.neg, ¬ M.modelLe r.1 r.2) := by
  simp only [Models, satisfiesRelSet_iff, modelLe_iff_satisfiesPos, satisfiesPos_iff,
    satisfiesNeg_iff]

theorem AtomizedModel.models_implies_consistent {C : Type u} {A : Type v}
    (M : AtomizedModel C A) {R : RelSet C} (hM : M.Models R) : R.Consistent :=
  RelSet.consistent_of_satisfies ((models_def M R) ▸ hM)

/-- The discriminant ${\bf dis}_M(a, b) = {\bf GL}^a(a) \setminus {\bf GL}^a(b)$. -/
def AtomizedModel.discriminant {C : Type u} {A : Type v} (M : AtomizedModel C A)
    (a b : FreeSemilatSup C) : Set A :=
  M.termAtoms a \ M.termAtoms b

lemma AtomizedModel.discriminant_def {C : Type u} {A : Type v} (M : AtomizedModel C A)
    (a b : FreeSemilatSup C) :
    M.discriminant a b = M.termAtoms a \ M.termAtoms b := by
  unfold AtomizedModel.discriminant
  rfl

@[simp, grind =]
lemma AtomizedModel.mem_discriminant {C : Type u} {A : Type v} (M : AtomizedModel C A)
    {a b : FreeSemilatSup C} {φ : A} :
    φ ∈ M.discriminant a b ↔ φ ∈ M.termAtoms a ∧ φ ∉ M.termAtoms b :=
  Iff.rfl

theorem AtomizedModel.modelLe_iff_discriminant_eq_empty {C : Type u} {A : Type v}
    (M : AtomizedModel C A) (a b : FreeSemilatSup C) :
    M.modelLe a b ↔ M.discriminant a b = ∅ := by
  rw [modelLe_iff, discriminant_def, Set.sdiff_eq_empty]

theorem AtomizedModel.not_modelLe_iff_discriminant_nonempty {C : Type u} {A : Type v}
    (M : AtomizedModel C A) (a b : FreeSemilatSup C) :
    ¬ M.modelLe a b ↔ (M.discriminant a b).Nonempty := by
  rw [modelLe_iff_discriminant_eq_empty, Set.nonempty_iff_ne_empty]

/-- Atom size preorder (`main.tex` Appendix A): atom `φ` is at least as large
as atom `η` if every constant containing `η` also contains `φ`. -/
def AtomizedModel.AtomLarger {C : Type u} {A : Type v} (M : AtomizedModel C A)
    (φ η : A) : Prop :=
  ∀ c : C, η ∈ M.constAtoms c → φ ∈ M.constAtoms c

lemma AtomizedModel.atomLarger_def {C : Type u} {A : Type v} (M : AtomizedModel C A)
    (φ η : A) :
    M.AtomLarger φ η = ∀ c : C, η ∈ M.constAtoms c → φ ∈ M.constAtoms c := by
  unfold AtomizedModel.AtomLarger
  rfl

@[simp, grind =]
lemma AtomizedModel.atomLarger_iff {C : Type u} {A : Type v} (M : AtomizedModel C A)
    {φ η : A} :
    M.AtomLarger φ η ↔ ∀ c : C, η ∈ M.constAtoms c → φ ∈ M.constAtoms c :=
  Iff.rfl

/-- Algebraic freedom preorder (`main.tex` Section 3.4): model
`N` is as free or freer than model `M` if every negative relation in `M` holds in `N`
(equivalently, every positive relation in `N` holds in `M`). -/
def IsFreer {C : Type u} {S₁ : Type v} {S₂ : Type w}
    [SemilatticeSup S₁] [OrderBot S₁] [SemilatticeSup S₂] [OrderBot S₂]
    (eval₁ : C → S₁) (eval₂ : C → S₂) : Prop :=
  ∀ a b : FreeSemilatSup C, SatisfiesNeg eval₂ (a, b) → SatisfiesNeg eval₁ (a, b)

lemma IsFreer_def {C : Type u} {S₁ : Type v} {S₂ : Type w}
    [SemilatticeSup S₁] [OrderBot S₁] [SemilatticeSup S₂] [OrderBot S₂]
    (eval₁ : C → S₁) (eval₂ : C → S₂) :
    IsFreer eval₁ eval₂ =
      ∀ a b : FreeSemilatSup C, SatisfiesNeg eval₂ (a, b) → SatisfiesNeg eval₁ (a, b) := by
  unfold IsFreer
  rfl

lemma isFreer_iff_pos {C : Type u} {S₁ : Type v} {S₂ : Type w}
    [SemilatticeSup S₁] [OrderBot S₁] [SemilatticeSup S₂] [OrderBot S₂]
    (eval₁ : C → S₁) (eval₂ : C → S₂) :
    IsFreer eval₁ eval₂ ↔
      ∀ a b : FreeSemilatSup C, SatisfiesPos eval₁ (a, b) → SatisfiesPos eval₂ (a, b) := by
  simp only [IsFreer_def, satisfiesNeg_iff, satisfiesPos_iff]
  constructor
  · intro h a b hab
    by_contra hnot
    exact h a b hnot hab
  · intro h a b hnot hab
    exact hnot (h a b hab)

/-- Strict algebraic freedom (`N` is strictly freer than `M`): `N` is freer than `M` and there
exists a pair `(d, e)` distinguished by `N` (`N ⊨ ¬(d < e)`) that collapses in `M` (`M ⊨ d < e`).
-/
def IsStrictlyFreer {C : Type u} {S₁ : Type v} {S₂ : Type w}
    [SemilatticeSup S₁] [OrderBot S₁] [SemilatticeSup S₂] [OrderBot S₂]
    (eval₁ : C → S₁) (eval₂ : C → S₂) : Prop :=
  IsFreer eval₁ eval₂ ∧
    ∃ d e : FreeSemilatSup C, SatisfiesNeg eval₁ (d, e) ∧ SatisfiesPos eval₂ (d, e)

lemma IsStrictlyFreer_def {C : Type u} {S₁ : Type v} {S₂ : Type w}
    [SemilatticeSup S₁] [OrderBot S₁] [SemilatticeSup S₂] [OrderBot S₂]
    (eval₁ : C → S₁) (eval₂ : C → S₂) :
    IsStrictlyFreer eval₁ eval₂ =
      (IsFreer eval₁ eval₂ ∧
        ∃ d e : FreeSemilatSup C, SatisfiesNeg eval₁ (d, e) ∧ SatisfiesPos eval₂ (d, e)) := by
  unfold IsStrictlyFreer
  rfl

/-! ### Stone ideal atomization of an arbitrary join-semilattice -/

/-- Stone-type atomization map for an arbitrary join-semilattice `S`: sends `x : S` to the set of
ideals `I : Order.Ideal S` not containing `x`. This embeds `(S, ≤, ⊔)` into `(Set (Order.Ideal S),
⊆, ∪)` (used in `main.tex` Section 2.4). -/
def idealAtomSet {S : Type u} [SemilatticeSup S] (x : S) : Set (Order.Ideal S) :=
  {I : Order.Ideal S | x ∉ I}

lemma idealAtomSet_def {S : Type u} [SemilatticeSup S] (x : S) :
    idealAtomSet x = {I : Order.Ideal S | x ∉ I} := by
  unfold idealAtomSet
  rfl

@[simp, grind =]
lemma mem_idealAtomSet {S : Type u} [SemilatticeSup S] {x : S} {I : Order.Ideal S} :
    I ∈ idealAtomSet x ↔ x ∉ I :=
  Iff.rfl

theorem idealAtomSet_sup {S : Type u} [SemilatticeSup S] (x y : S) :
    idealAtomSet (x ⊔ y) = idealAtomSet x ∪ idealAtomSet y := by
  ext I
  simp only [mem_idealAtomSet, Set.mem_union]
  constructor
  · intro h
    by_contra hnot
    rw [not_or, not_not, not_not] at hnot
    exact h (I.sup_mem hnot.1 hnot.2)
  · rintro (hx | hy) hxy
    · exact hx (I.lower le_sup_left hxy)
    · exact hy (I.lower le_sup_right hxy)

theorem idealAtomSet_subset_iff {S : Type u} [SemilatticeSup S] (x y : S) :
    idealAtomSet x ⊆ idealAtomSet y ↔ x ≤ y := by
  constructor
  · intro h
    by_contra hnot
    have hI : Order.Ideal.principal y ∈ idealAtomSet x := by
      rw [mem_idealAtomSet, Order.Ideal.mem_principal]
      exact hnot
    exact (h hI) (Order.Ideal.mem_principal.mpr le_rfl)
  · intro hxy I hx hIy
    exact hx (I.lower hxy hIy)

/-- Every bounded join-semilattice interpretation `(S, eval)` produces an atomized model over the
type `Order.Ideal S` of ideals (where `⊥` maps to `{I | ⊥ ∉ I} = ∅`), satisfying the exact same
positive and negative order relations over `C`. -/
def idealAtomizedModel {C : Type u} {S : Type v} [SemilatticeSup S] (eval : C → S) :
    AtomizedModel C (Order.Ideal S) where
  constAtoms c := idealAtomSet (eval c)

@[simp, grind =]
lemma idealAtomizedModel_constAtoms {C : Type u} {S : Type v} [SemilatticeSup S]
    (eval : C → S) (c : C) :
    (idealAtomizedModel eval).constAtoms c = idealAtomSet (eval c) := by
  unfold idealAtomizedModel
  rfl

theorem idealAtomizedModel_termAtoms {C : Type u} {S : Type v} [SemilatticeSup S] [OrderBot S]
    (eval : C → S) (t : FreeSemilatSup C) :
    (idealAtomizedModel eval).termAtoms t = idealAtomSet (evalTerm eval t) := by
  rw [← FreeSemilatSup.ofFinset_toFinset t]
  induction t.toFinset using Finset.cons_induction with
  | empty =>
    simp only [FreeSemilatSup.ofFinset_empty, AtomizedModel.termAtoms_bot, evalTerm_bot]
    ext I
    simp only [Set.mem_empty_iff_false, mem_idealAtomSet, false_iff, not_not]
    exact I.bot_mem
  | cons c s hc ih =>
    rw [FreeSemilatSup.ofFinset_cons hc, AtomizedModel.termAtoms_sup,
      AtomizedModel.termAtoms_singleton, idealAtomizedModel_constAtoms, evalTerm_sup,
      evalTerm_singleton, idealAtomSet_sup, ih]

theorem idealAtomizedModel_satisfiesRelSet_iff {C : Type u} {S : Type v} [SemilatticeSup S]
    [OrderBot S] (eval : C → S) (R : RelSet C) :
    (idealAtomizedModel eval).Models R ↔ SatisfiesRelSet eval R := by
  simp only [AtomizedModel.models_iff, AtomizedModel.modelLe_iff,
    idealAtomizedModel_termAtoms, idealAtomSet_subset_iff, satisfiesRelSet_iff,
    satisfiesPos_iff, satisfiesNeg_iff]

/-- Every consistent relation set `R` admits an `AtomizedModel C (Order.Ideal S)` (in fact, over
the same universe `u` as `C` by `RelSet.Consistent`). -/
theorem RelSet.consistent_iff_exists_atomizedModel {C : Type u} (R : RelSet C) :
    R.Consistent ↔ ∃ (A : Type u) (M : AtomizedModel C A), M.Models R := by
  constructor
  · rintro ⟨S, hlat, hbot, eval, hsat⟩
    refine ⟨Order.Ideal S, idealAtomizedModel eval, ?_⟩
    exact (idealAtomizedModel_satisfiesRelSet_iff eval R).mpr hsat
  · rintro ⟨A, M, hM⟩
    exact ⟨Set A, inferInstance, inferInstance, M.constAtoms, hM⟩

/-! ### Pinning terms and pinning relations (`main.tex` Section 2.9) -/

/-- The pinning term $T_\phi = \bigodot \{ c \in C \mid \phi \notin {\bf GL}^a(c) \}$ for an
atom `φ` in a finite-constant atomized model `M`. When every constant contains `φ`, `T_φ = ⊥`. -/
def pinningTerm {C : Type u} {A : Type v} [Finite C]
    (M : AtomizedModel C A) (φ : A) : FreeSemilatSup C :=
  ⟨{c : C | φ ∉ M.constAtoms c}, Set.toFinite _⟩

lemma pinningTerm_def {C : Type u} {A : Type v} [Finite C]
    (M : AtomizedModel C A) (φ : A) :
    pinningTerm M φ = ⟨{c : C | φ ∉ M.constAtoms c}, Set.toFinite _⟩ := by
  unfold pinningTerm
  rfl

@[simp, grind =]
lemma mem_pinningTerm_iff {C : Type u} {A : Type v} [Finite C]
    {M : AtomizedModel C A} {φ : A} {c : C} :
    c ∈ pinningTerm M φ ↔ φ ∉ M.constAtoms c := by
  rw [pinningTerm_def, FreeSemilatSup.mem_def]
  rfl

theorem not_mem_termAtoms_pinningTerm {C : Type u} {A : Type v} [Finite C]
    (M : AtomizedModel C A) (φ : A) :
    φ ∉ M.termAtoms (pinningTerm M φ) := by
  rw [AtomizedModel.mem_termAtoms]
  rintro ⟨c, hc, hφ⟩
  exact (mem_pinningTerm_iff.mp hc) hφ

theorem le_pinningTerm_of_not_mem_termAtoms {C : Type u} {A : Type v} [Finite C]
    {M : AtomizedModel C A} {φ : A} {v : FreeSemilatSup C} (hφ : φ ∉ M.termAtoms v) :
    v ≤ pinningTerm M φ := by
  intro c hc
  rw [FreeSemilatSup.mem_toSet, mem_pinningTerm_iff]
  intro hφc
  exact hφ ((AtomizedModel.mem_termAtoms M).mpr ⟨c, hc, hφc⟩)

/-- The set of pinning relations $R_p(M)$ generated by an atomized model `M` over finite
constants `C` and atom set `atoms : Set A`: all negative relations `(singleton c, T_φ)` where
`φ ∈ atoms` and `φ ∈ constAtoms c`. -/
def pinningRelSet {C : Type u} {A : Type v} [Finite C]
    (M : AtomizedModel C A) (atoms : Set A) : RelSet C where
  pos := ∅
  neg := { r | ∃ φ ∈ atoms, ∃ c : C, φ ∈ M.constAtoms c ∧
    r = (FreeSemilatSup.singleton c, pinningTerm M φ) }

lemma pinningRelSet_def {C : Type u} {A : Type v} [Finite C]
    (M : AtomizedModel C A) (atoms : Set A) :
    pinningRelSet M atoms =
      ⟨∅, { r | ∃ φ ∈ atoms, ∃ c : C, φ ∈ M.constAtoms c ∧
        r = (FreeSemilatSup.singleton c, pinningTerm M φ) }⟩ := by
  unfold pinningRelSet
  rfl

@[simp, grind =]
lemma pinningRelSet_pos {C : Type u} {A : Type v} [Finite C]
    (M : AtomizedModel C A) (atoms : Set A) :
    (pinningRelSet M atoms).pos = ∅ := by
  rw [pinningRelSet_def]

@[simp, grind =]
lemma mem_pinningRelSet_neg {C : Type u} {A : Type v} [Finite C]
    {M : AtomizedModel C A} {atoms : Set A} {r : OrderRel C} :
    r ∈ (pinningRelSet M atoms).neg ↔
      ∃ φ ∈ atoms, ∃ c : C, φ ∈ M.constAtoms c ∧
        r = (FreeSemilatSup.singleton c, pinningTerm M φ) :=
  Iff.rfl

/-! ### Graph of the algebra, dual algebra, and trace (`main.tex` Sections 2.3--2.6) -/

/-- Vertices of the master algebra graph $G_M$: terms (including singleton constants) and atoms. -/
inductive MasterVertex (C : Type u) (A : Type v) : Type (max u v) where
  /-- A term or constant of the master algebra `M`. -/
  | term : FreeSemilatSup C → MasterVertex C A
  /-- An atom of the master algebra `M`. -/
  | atom : A → MasterVertex C A

/-- A constant embedded as a master vertex. -/
def MasterVertex.const {C : Type u} {A : Type v} (c : C) : MasterVertex C A :=
  .term (FreeSemilatSup.singleton c)

lemma MasterVertex.const_def {C : Type u} {A : Type v} (c : C) :
    MasterVertex.const (A := A) c = .term (FreeSemilatSup.singleton c) := by
  unfold MasterVertex.const
  rfl

/-- Vertices of the dual algebra graph $G_{M^*}$: duals `[x]` of master elements (constants/terms
and dual-of-atoms) together with dual atoms `ζ : B`. -/
inductive DualVertex (C : Type u) (A : Type v) (B : Type w) : Type (max u v w) where
  /-- The dual image `[x]` of an element `x` of the master algebra. -/
  | dual : MasterVertex C A → DualVertex C A B
  /-- An atom `ζ` of the dual algebra $M^*$. -/
  | atom : B → DualVertex C A B

/-- Extended graph system $S = (G_M, G_{M^*})$ pairing the master graph `masterGraph` and the
dual graph `dualGraph` (`main.tex` Sections 2.3, 2.5, 2.6, Appendix A). -/
@[ext]
structure AlgebraGraphSystem (C : Type u) (A : Type v) (B : Type w) :
    Type (max u v w) where
  /-- Directed edges `a → b` of the master algebra graph $G_M$. -/
  masterGraph : Digraph (MasterVertex C A)
  /-- Directed edges `u → v` of the dual algebra graph $G_{M^*}$. -/
  dualGraph : Digraph (DualVertex C A B)

/-- Transitive-reflexive reachability in the master graph `G_M`. -/
def AlgebraGraphSystem.mReach {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (x y : MasterVertex C A) : Prop :=
  Relation.ReflTransGen S.masterGraph.Adj x y

/-- Transitive-reflexive reachability in the dual graph `G_{M^*}`. -/
def AlgebraGraphSystem.dReach {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (u v : DualVertex C A B) : Prop :=
  Relation.ReflTransGen S.dualGraph.Adj u v

lemma AlgebraGraphSystem.mReach_def {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (x y : MasterVertex C A) :
    S.mReach x y = Relation.ReflTransGen S.masterGraph.Adj x y := by
  unfold AlgebraGraphSystem.mReach
  rfl

lemma AlgebraGraphSystem.dReach_def {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (u v : DualVertex C A B) :
    S.dReach u v = Relation.ReflTransGen S.dualGraph.Adj u v := by
  unfold AlgebraGraphSystem.dReach
  rfl

/-- Graph lower segment ${\bf GL}(x) = \{y \mid y \to^* x\}$ in $M$. -/
def AlgebraGraphSystem.GL {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (x : MasterVertex C A) : Set (MasterVertex C A) :=
  {y | S.mReach y x}

/-- Graph upper segment ${\bf GU}(x) = \{y \mid x \to^* y\}$ in $M$. -/
def AlgebraGraphSystem.GU {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (x : MasterVertex C A) : Set (MasterVertex C A) :=
  {y | S.mReach x y}

/-- Atom lower segment ${\bf GL}^a(x) = \{\phi \in A \mid \phi \to^* x\}$ in $M$. -/
def AlgebraGraphSystem.GLa {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (x : MasterVertex C A) : Set A :=
  {φ | S.mReach (.atom φ) x}

/-- Constant lower segment ${\bf GL}^c(x) = \{c \in C \mid c \to^* x\}$ in $M$. -/
def AlgebraGraphSystem.GLc {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (x : MasterVertex C A) : Set C :=
  {c | S.mReach (.const c) x}

/-- Dual atom lower segment ${\bf GL}^a(u) = \{\zeta \in B \mid \zeta \to^* u\}$ in $M^*$. -/
def AlgebraGraphSystem.dualGLa {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (u : DualVertex C A B) : Set B :=
  {ζ | S.dReach (.atom ζ) u}

/-- Dual graph upper segment ${\bf GU}(u) = \{v \mid u \to^* v\}$ in $M^*$. -/
def AlgebraGraphSystem.dualGU {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (u : DualVertex C A B) : Set (DualVertex C A B) :=
  {v | S.dReach u v}

@[simp, grind =]
lemma AlgebraGraphSystem.mem_GLa {C : Type u} {A : Type v} {B : Type w}
    {S : AlgebraGraphSystem C A B} {x : MasterVertex C A} {φ : A} :
    φ ∈ S.GLa x ↔ S.mReach (.atom φ) x :=
  Iff.rfl

@[simp, grind =]
lemma AlgebraGraphSystem.mem_GLc {C : Type u} {A : Type v} {B : Type w}
    {S : AlgebraGraphSystem C A B} {x : MasterVertex C A} {c : C} :
    c ∈ S.GLc x ↔ S.mReach (.const c) x :=
  Iff.rfl

@[simp, grind =]
lemma AlgebraGraphSystem.mem_dualGLa {C : Type u} {A : Type v} {B : Type w}
    {S : AlgebraGraphSystem C A B} {u : DualVertex C A B} {ζ : B} :
    ζ ∈ S.dualGLa u ↔ S.dReach (.atom ζ) u :=
  Iff.rfl

@[simp, grind =]
lemma AlgebraGraphSystem.mem_dualGU {C : Type u} {A : Type v} {B : Type w}
    {S : AlgebraGraphSystem C A B} {u v : DualVertex C A B} :
    v ∈ S.dualGU u ↔ S.dReach u v :=
  Iff.rfl

/-- Consistency axioms for an `AlgebraGraphSystem`:
(1) definitional edges `c → t` for `c ∈ t`;
(2) term atoms are the union of component-constant atoms;
(3) reversal axiom `x →_M y ⇒ [y] →^*_{M^*} [x]` (`main.tex` Eqs. (2)--(3) and (5)). -/
structure AlgebraGraphSystem.IsValid {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) : Prop where
  /-- Component constants reach their containing terms in `G_M`. -/
  const_to_term : ∀ c (t : FreeSemilatSup C), c ∈ t → S.mReach (.const c) (.term t)
  /-- Atoms reaching a term `t` are those reaching some component constant of `t`. -/
  atom_to_term_iff : ∀ (φ : A) (t : FreeSemilatSup C),
    S.mReach (.atom φ) (.term t) ↔ ∃ c ∈ t, S.mReach (.atom φ) (.const c)
  /-- Master edges reverse to reachability in `G_{M^*}`. -/
  reverse_edge : ∀ x y : MasterVertex C A,
    S.masterGraph.Adj x y → S.dReach (.dual y) (.dual x)

theorem AlgebraGraphSystem.mReach_dual {C : Type u} {A : Type v} {B : Type w}
    {S : AlgebraGraphSystem C A B} (hS : S.IsValid) {x y : MasterVertex C A}
    (hxy : S.mReach x y) : S.dReach (.dual y) (.dual x) := by
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.trans (hS.reverse_edge _ _ hstep) ih

/-- The atomized model over constants `C` induced by the master graph of `S`. -/
def AlgebraGraphSystem.toAtomizedModel {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) : AtomizedModel C A where
  constAtoms c := S.GLa (.const c)

@[simp, grind =]
lemma AlgebraGraphSystem.toAtomizedModel_constAtoms {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (c : C) :
    S.toAtomizedModel.constAtoms c = S.GLa (.const c) := by
  unfold AlgebraGraphSystem.toAtomizedModel
  rfl

theorem AlgebraGraphSystem.toAtomizedModel_termAtoms {C : Type u} {A : Type v} {B : Type w}
    {S : AlgebraGraphSystem C A B} (hS : S.IsValid) (t : FreeSemilatSup C) :
    S.toAtomizedModel.termAtoms t = S.GLa (.term t) := by
  ext φ
  simp [hS.atom_to_term_iff]

/-- The trace ${\bf Tr}(x) = \bigcap_{\phi \in {\bf GL}^a(x)} {\bf GL}^a([\phi])$ of a master
element `x` (`main.tex` Eq. (10)). -/
def AlgebraGraphSystem.trace {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (x : MasterVertex C A) : Set B :=
  ⋂ φ ∈ S.GLa x, S.dualGLa (.dual (.atom φ))

lemma AlgebraGraphSystem.trace_def {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (x : MasterVertex C A) :
    S.trace x = ⋂ φ ∈ S.GLa x, S.dualGLa (.dual (.atom φ)) := by
  unfold AlgebraGraphSystem.trace
  rfl

@[simp, grind =]
lemma AlgebraGraphSystem.mem_trace {C : Type u} {A : Type v} {B : Type w}
    {S : AlgebraGraphSystem C A B} {x : MasterVertex C A} {ζ : B} :
    ζ ∈ S.trace x ↔ ∀ φ ∈ S.GLa x, ζ ∈ S.dualGLa (.dual (.atom φ)) := by
  simp [trace_def]

theorem AlgebraGraphSystem.trace_atom_of_no_pred {C : Type u} {A : Type v} {B : Type w}
    {S : AlgebraGraphSystem C A B} (φ : A)
    (hmin : ∀ ψ : A, S.mReach (.atom ψ) (.atom φ) → ψ = φ) :
    S.trace (.atom φ) = S.dualGLa (.dual (.atom φ)) := by
  ext ζ
  simp only [mem_trace, mem_GLa]
  constructor
  · intro h
    exact h φ Relation.ReflTransGen.refl
  · intro h ψ hψ
    rw [hmin ψ hψ]
    exact h

/-- Trace linearity (`main.tex` Eq. (11)): ${\bf Tr}(a \odot b) = {\bf Tr}(a) \cap {\bf Tr}(b)$.
-/
theorem AlgebraGraphSystem.trace_sup {C : Type u} {A : Type v} {B : Type w}
    {S : AlgebraGraphSystem C A B} (hS : S.IsValid) (a b : FreeSemilatSup C) :
    S.trace (.term (a ⊔ b)) = S.trace (.term a) ∩ S.trace (.term b) := by
  ext ζ
  simp only [mem_trace, mem_GLa, hS.atom_to_term_iff, FreeSemilatSup.mem_sup, Set.mem_inter_iff]
  constructor
  · intro h
    refine ⟨fun φ ⟨c, hc, hφ⟩ ↦ h φ ⟨c, Or.inl hc, hφ⟩,
      fun φ ⟨c, hc, hφ⟩ ↦ h φ ⟨c, Or.inr hc, hφ⟩⟩
  · rintro ⟨ha, hb⟩ φ ⟨c, hc | hc, hφ⟩
    · exact ha φ ⟨c, hc, hφ⟩
    · exact hb φ ⟨c, hc, hφ⟩

/-- Order-trace contravariance (`main.tex` Eq. (12)): $a < b \Rightarrow {\bf Tr}(b) \subseteq
{\bf Tr}(a)$. -/
theorem AlgebraGraphSystem.trace_antitone {C : Type u} {A : Type v} {B : Type w}
    {S : AlgebraGraphSystem C A B} {x y : MasterVertex C A} (hxy : S.GLa x ⊆ S.GLa y) :
    S.trace y ⊆ S.trace x := by
  intro ζ hζ
  rw [mem_trace] at hζ ⊢
  intro φ hφ
  exact hζ φ (hxy hφ)

/-- Dual lower segment is always contained in the trace (`main.tex` Appendix B, proof of Theorem 7):
${\bf GL}^a([x]) \subseteq {\bf Tr}(x)$. -/
theorem AlgebraGraphSystem.dualGLa_subset_trace {C : Type u} {A : Type v} {B : Type w}
    {S : AlgebraGraphSystem C A B} (hS : S.IsValid) (x : MasterVertex C A) :
    S.dualGLa (.dual x) ⊆ S.trace x := by
  intro ζ hζ
  rw [mem_dualGLa] at hζ
  rw [mem_trace]
  intro φ hφ
  rw [mem_dualGLa]
  exact Relation.ReflTransGen.trans hζ (S.mReach_dual hS hφ)

/-- Positive trace constraints for `R⁺`: for every `(d, e) ∈ R⁺`, `Tr e ⊆ Tr d`
(`main.tex` Eq. (13)). -/
def AlgebraGraphSystem.HasPosTraceConstraints {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (R : RelSet C) : Prop :=
  ∀ r ∈ R.pos, S.trace (.term r.2) ⊆ S.trace (.term r.1)

/-- Negative trace constraints for `R⁻`: for every `(a, b) ∈ R⁻`, `¬ (Tr b ⊆ Tr a)`
(`main.tex` Eq. (14)). -/
def AlgebraGraphSystem.HasNegTraceConstraints {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (R : RelSet C) : Prop :=
  ∀ r ∈ R.neg, ¬ (S.trace (.term r.2) ⊆ S.trace (.term r.1))

/-- Full trace constraints for `R`: both positive and negative trace constraints hold. -/
def AlgebraGraphSystem.HasTraceConstraints {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (R : RelSet C) : Prop :=
  S.HasPosTraceConstraints R ∧ S.HasNegTraceConstraints R

lemma AlgebraGraphSystem.hasPosTraceConstraints_def {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (R : RelSet C) :
    S.HasPosTraceConstraints R =
      ∀ r ∈ R.pos, S.trace (.term r.2) ⊆ S.trace (.term r.1) := by
  unfold AlgebraGraphSystem.HasPosTraceConstraints
  rfl

lemma AlgebraGraphSystem.hasNegTraceConstraints_def {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (R : RelSet C) :
    S.HasNegTraceConstraints R =
      ∀ r ∈ R.neg, ¬ (S.trace (.term r.2) ⊆ S.trace (.term r.1)) := by
  unfold AlgebraGraphSystem.HasNegTraceConstraints
  rfl

lemma AlgebraGraphSystem.hasTraceConstraints_def {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (R : RelSet C) :
    S.HasTraceConstraints R =
      (S.HasPosTraceConstraints R ∧ S.HasNegTraceConstraints R) := by
  unfold AlgebraGraphSystem.HasTraceConstraints
  rfl

/-- Negative trace constraints prevent any trace-preserving model from validating a negative
training relation (`main.tex` Section 2.6). -/
theorem AlgebraGraphSystem.neg_relation_protected_of_trace {C : Type u} {A : Type v} {B : Type w}
    {S : AlgebraGraphSystem C A B} (hS : S.IsValid) {R : RelSet C}
    (hneg : S.HasNegTraceConstraints R) {r : OrderRel C} (hr : r ∈ R.neg) :
    ¬ S.toAtomizedModel.modelLe r.1 r.2 := by
  intro hle
  rw [AtomizedModel.modelLe_iff, S.toAtomizedModel_termAtoms hS,
    S.toAtomizedModel_termAtoms hS] at hle
  exact hneg r hr (S.trace_antitone hle)

end Papers.arxiv_1803_05252
