module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meven Bertrand, Jurriaan Rot, "Coalgebraic
   Determinization of Alternating Automata", arXiv:1804.02546, https://arxiv.org/abs/1804.02546.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1804_02546.Defs
import Mathlib.Data.Set.Lattice.Indexed

/-!
# Coalgebras, Bialgebraic Semantics, and Generalized Determinization

This module formalizes Section 3 of Bertrand and Rot, *Coalgebraic Determinization of Alternating
Automata* (`arXiv:1804.02546`), covering coalgebras and final coalgebras (Section 3.1),
non-deterministic automata and subset determinization (Section 3.2), bialgebraic semantics via
Eilenberg–Moore algebras (Section 3.3), and determinization via distributive laws together with
the correspondence between both semantics (Section 3.4).

## Main definitions

- `finalStreamCoalg`, `finalMooreCoalg`, `finalDetCoalg`: final coalgebras for stream systems,
  Moore machines, and deterministic automata (Section 3.1).
- `NFA`, `nfaAccepts`, `determinizeNFA`: non-deterministic automata as `P`-automata, concrete
  acceptance, and subset determinization (Section 3.2).
- `pointwiseAlgebra`, `bialgebraicSemantics`: pointwise Eilenberg–Moore algebra on function spaces
  and bialgebraic semantics `beh₁` (Section 3.3).
- `powersetMaxAlgebra`, `powersetMinAlgebra`: existential and universal powerset algebras on `Bool`
  (Section 3.3).
- `determinizeCoalg`, `distributiveLawOfAlgebra`: generalized powerset determinization from a
  distributive law and the canonical distributive law induced by a `T`-algebra (Section 3.4).

## Main results

- `coalgebraCategory`: coalgebras and homomorphisms for an endofunctor form a category
  (Proposition, Section 3.1).
- `isTerminal_finalStreamCoalg`, `isTerminal_finalMooreCoalg`, `isTerminal_finalDetCoalg`:
  finality of the stream and language coalgebras (Examples, Section 3.1).
- `nfa_determinize_preserves_semantics`: preservation of NFA semantics under determinization
  (Theorem, Section 3.2).
- `existsUnique_bialgebraicSemantics`: existence and uniqueness of bialgebraic semantics `beh₁`
  (Theorem, Section 3.3).
- `determinizeCoalg_unit_comp`, `existsUnique_determinizeBeh`: generalized powerset construction
  and induced final-coalgebra semantics `beh₂` (Theorem and Corollary, Section 3.4).
- `determinizeCoalg_powersetMax_eq_determinizeNFA`: concrete determinization equals generalized
  powerset determinization for `(P, max)` (Example, Section 3.4).
- `determinizeBeh_comp_unit_eq_bialgebraicSemantics`: `beh₂ ∘ η_X = beh₁`
  (Theorem, Section 3.4).
-/

public section

namespace Papers.arxiv_1804_02546

open CategoryTheory

universe v u

section CoalgebrasAndFinality

/-- Proposition (Section 3.1): Coalgebras and coalgebra homomorphisms for an endofunctor `F` form
a category (direct witness from Mathlib's `Endofunctor.Coalgebra`). -/
@[expose, instance_reducible]
def coalgebraCategory {C : Type u} [Category.{v} C] (F : C ⥤ C) :
    Category (Endofunctor.Coalgebra F) :=
  inferInstance

/-- The final stream system `(ℕ → A, ⟨hd, tl⟩)` for `streamFunctor A`
(Example, Section 3.1). -/
@[expose]
def finalStreamCoalg (A : Type u) : Endofunctor.Coalgebra (streamFunctor A) where
  V := ℕ → A
  str := TypeCat.ofHom fun s ↦ (s 0, fun i ↦ s (i + 1))

/-- The unique coalgebra homomorphism from a stream system to `finalStreamCoalg A`. -/
@[expose]
def streamBeh {A : Type u} (c : Endofunctor.Coalgebra (streamFunctor A)) :
    c ⟶ finalStreamCoalg A where
  f := TypeCat.ofHom fun x n ↦ (c.str ((fun y ↦ (c.str y).2)^[n] x)).1
  h := ConcreteCategory.hom_ext (C := Type u) _ _ fun x ↦ Prod.ext rfl (funext fun n ↦ by
    change (c.str ((fun y ↦ (c.str y).2)^[n] (c.str x).2)).1 =
      (c.str ((fun y ↦ (c.str y).2)^[n + 1] x)).1
    rw [Function.iterate_succ_apply])

/-- Example (Final stream system, Section 3.1): `finalStreamCoalg A` is a final coalgebra for
`streamFunctor A`. -/
def isTerminal_finalStreamCoalg (A : Type u) : Limits.IsTerminal (finalStreamCoalg A) :=
  Limits.IsTerminal.ofUniqueHom (fun c ↦ streamBeh c) fun c m ↦ by
    apply Endofunctor.Coalgebra.ext
    refine ConcreteCategory.hom_ext (C := Type u) _ _ fun x ↦ funext fun n ↦ ?_
    induction n generalizing x with
    | zero =>
      exact (congrArg Prod.fst (ConcreteCategory.congr_hom m.h x)).symm
    | succ n ih =>
      have h1 := congrArg Prod.snd (ConcreteCategory.congr_hom m.h x)
      have h2 : (m.f ((c.str x).2) : ℕ → A) n = (m.f x : ℕ → A) (n + 1) := congrFun h1 n
      change (m.f x : ℕ → A) (n + 1) =
        (c.str ((fun y ↦ (c.str y).2)^[n + 1] x)).1
      rw [Function.iterate_succ_apply]
      exact h2.symm.trans (ih (c.str x).2)

/-- The final Moore coalgebra `(List A → B, ⟨O, D⟩)` for `mooreFunctor B A`, where
`O L = L []` and `D L a w = L (a :: w)` (Example, Section 3.1). -/
@[expose]
def finalMooreCoalg (B A : Type u) : Endofunctor.Coalgebra (mooreFunctor B A) where
  V := List A → B
  str := TypeCat.ofHom fun L ↦ (L [], fun a w ↦ L (a :: w))

/-- Evaluate a Moore coalgebra on a finite word `w : List A` starting from state `q`. -/
@[expose]
def mooreRun {B A : Type u} (c : Endofunctor.Coalgebra (mooreFunctor B A)) :
    List A → c.V → B
  | [], q => (c.str q).1
  | a :: w, q => mooreRun c w ((c.str q).2 a)

@[simp]
lemma mooreRun_nil {B A : Type u} (c : Endofunctor.Coalgebra (mooreFunctor B A)) (q : c.V) :
    mooreRun c [] q = (c.str q).1 :=
  rfl

@[simp]
lemma mooreRun_cons {B A : Type u} (c : Endofunctor.Coalgebra (mooreFunctor B A))
    (a : A) (w : List A) (q : c.V) :
    mooreRun c (a :: w) q = mooreRun c w ((c.str q).2 a) :=
  rfl

/-- The unique coalgebra homomorphism from a Moore coalgebra `c` to `finalMooreCoalg B A`. -/
@[expose]
def mooreBeh {B A : Type u} (c : Endofunctor.Coalgebra (mooreFunctor B A)) :
    c ⟶ finalMooreCoalg B A where
  f := TypeCat.ofHom fun q w ↦ mooreRun c w q
  h := rfl

@[simp]
lemma mooreBeh_apply {B A : Type u} (c : Endofunctor.Coalgebra (mooreFunctor B A))
    (q : c.V) (w : List A) :
    (mooreBeh c).f q w = mooreRun c w q :=
  rfl

/-- Example (Final deterministic automaton, Section 3.1, generalized to output alphabet `B`):
`finalMooreCoalg B A` is a final coalgebra for `mooreFunctor B A`. -/
def isTerminal_finalMooreCoalg (B A : Type u) : Limits.IsTerminal (finalMooreCoalg B A) :=
  Limits.IsTerminal.ofUniqueHom (fun c ↦ mooreBeh c) fun c m ↦ by
    apply Endofunctor.Coalgebra.ext
    refine ConcreteCategory.hom_ext (C := Type u) _ _ fun q ↦ funext fun w ↦ ?_
    induction w generalizing q with
    | nil =>
      exact (congrArg Prod.fst (ConcreteCategory.congr_hom m.h q)).symm
    | cons a w ih =>
      have h1 := congrArg Prod.snd (ConcreteCategory.congr_hom m.h q)
      have h2 := congrFun (congrFun h1 a) w
      exact h2.symm.trans (ih ((c.str q).2 a))

/-- The final deterministic automaton `(List A → Bool, ⟨O, D⟩)` (Example, Section 3.1). -/
abbrev finalDetCoalg (A : Type) : Endofunctor.Coalgebra (detFunctor A) :=
  finalMooreCoalg Bool A

/-- Example (Final deterministic automaton, Section 3.1): `finalDetCoalg A` is final for
`detFunctor A`. -/
def isTerminal_finalDetCoalg (A : Type) : Limits.IsTerminal (finalDetCoalg A) :=
  isTerminal_finalMooreCoalg Bool A

lemma detBeh_nil {A : Type} (c : Endofunctor.Coalgebra (detFunctor A)) (q : c.V) :
    (mooreBeh c).f q [] = (c.str q).1 :=
  rfl

lemma detBeh_cons {A : Type} (c : Endofunctor.Coalgebra (detFunctor A))
    (q : c.V) (a : A) (w : List A) :
    (mooreBeh c).f q (a :: w) = (mooreBeh c).f ((c.str q).2 a) w :=
  rfl

end CoalgebrasAndFinality

section NonDeterministicAutomata

/-- A non-deterministic automaton over alphabet `A`, modeled as a `powersetMonad`-automaton
(Section 3.2, Definition "Non-deterministic automaton"). -/
abbrev NFA (A : Type) : Type 1 :=
  Endofunctor.Coalgebra (powersetMonad.toFunctor ⋙ detFunctor A)

/-- The set of `a`-successors of state `q` in a non-deterministic automaton `aut`. -/
@[expose]
def NFA.trans {A : Type} (aut : NFA A) (q : aut.V) (a : A) : Set aut.V :=
  (aut.str q).2 a

/-- Concrete inductive acceptance of a word `w` from a state `q` of an NFA
(Section 3.2, Definition "Non-deterministic automaton"). -/
@[expose]
def nfaAccepts {A : Type} (aut : NFA A) : aut.V → List A → Prop
  | q, [] => (aut.str q).1 = true
  | q, a :: w => ∃ q' ∈ aut.trans q a, nfaAccepts aut q' w

@[simp]
lemma nfaAccepts_nil {A : Type} (aut : NFA A) (q : aut.V) :
    nfaAccepts aut q [] ↔ (aut.str q).1 = true :=
  Iff.rfl

@[simp]
lemma nfaAccepts_cons {A : Type} (aut : NFA A) (q : aut.V) (a : A) (w : List A) :
    nfaAccepts aut q (a :: w) ↔ ∃ q' ∈ aut.trans q a, nfaAccepts aut q' w :=
  Iff.rfl

/-- Concrete subset determinization of a non-deterministic automaton
(Section 3.2, Definition "Determinization of an automaton"). -/
@[expose]
noncomputable def determinizeNFA {A : Type} (aut : NFA A) :
    Endofunctor.Coalgebra (detFunctor A) where
  V := Set aut.V
  str := TypeCat.ofHom fun S ↦
    (@decide (∃ s ∈ S, (aut.str s).1 = true) (Classical.propDecidable _),
      fun a ↦ ⋃ q ∈ S, aut.trans q a)

/-- Semantics of a subset state `S` in `determinizeNFA aut`: `S` accepts `w` iff some `q ∈ S`
accepts `w` in `aut`. -/
lemma determinizeNFA_beh_eq_true_iff {A : Type} (aut : NFA A) (S : Set aut.V) (w : List A) :
    (mooreBeh (determinizeNFA aut)).f S w = true ↔ ∃ q ∈ S, nfaAccepts aut q w := by
  induction w generalizing S with
  | nil =>
    change @decide (∃ s ∈ S, (aut.str s).1 = true) (Classical.propDecidable _) = true ↔
      ∃ q ∈ S, (aut.str q).1 = true
    exact @decide_eq_true_iff _ (Classical.propDecidable _)
  | cons a w ih =>
    change (mooreBeh (determinizeNFA aut)).f (⋃ q ∈ S, aut.trans q a) w = true ↔
      ∃ q ∈ S, ∃ q' ∈ aut.trans q a, nfaAccepts aut q' w
    rw [ih]
    constructor
    · rintro ⟨q', hq', hacc⟩
      rcases Set.mem_iUnion₂.mp hq' with ⟨q, hqS, hqq'⟩
      exact ⟨q, hqS, q', hqq', hacc⟩
    · rintro ⟨q, hqS, q', hqq', hacc⟩
      exact ⟨q', Set.mem_iUnion₂.mpr ⟨q, hqS, hqq'⟩, hacc⟩

/-- Theorem (Preservation of the semantics, Section 3.2): a state `q` of a
non-deterministic automaton accepts a word `w` iff `{q}` accepts `w` in its determinization. -/
theorem nfa_determinize_preserves_semantics {A : Type} (aut : NFA A) (q : aut.V) (w : List A) :
    nfaAccepts aut q w ↔ (mooreBeh (determinizeNFA aut)).f ({q} : Set aut.V) w = true := by
  rw [determinizeNFA_beh_eq_true_iff]
  simp only [Set.mem_singleton_iff, exists_eq_left]

end NonDeterministicAutomata

section BialgebraicSemantics

/-- Proposition (Pointwise Eilenberg–Moore algebra, Section 3.3): given a `T`-algebra `(X, β)` in
`Type u` and a set `Y`, the function space `Y → X` carries a pointwise `T`-algebra structure
`β̂ f y = β (st f y)`. -/
@[expose]
def pointwiseAlgebra {T : Monad (Type u)} (alg : T.Algebra) (Y : Type u) : T.Algebra where
  A := Y → alg.A
  a := TypeCat.ofHom fun f y ↦ alg.a (strength T.toFunctor alg.A Y f y)
  unit := ConcreteCategory.hom_ext (C := Type u) _ _ fun g ↦ funext fun y ↦ by
    let ev : (Y → alg.A) ⟶ alg.A := TypeCat.ofHom fun h ↦ h y
    change alg.a (T.map ev (T.η.app (Y → alg.A) g)) = g y
    have hnat : T.map ev (T.η.app (Y → alg.A) g) = T.η.app alg.A (g y) :=
      (ConcreteCategory.congr_hom (T.η.naturality ev) g).symm
    have hunit : alg.a (T.η.app alg.A (g y)) = g y :=
      ConcreteCategory.congr_hom alg.unit (g y)
    exact (congrArg alg.a hnat).trans hunit
  assoc := ConcreteCategory.hom_ext (C := Type u) _ _ fun F ↦ funext fun y ↦ by
    let ev : (Y → alg.A) ⟶ alg.A := TypeCat.ofHom fun h ↦ h y
    let hat : T.obj (Y → alg.A) ⟶ (Y → alg.A) :=
      TypeCat.ofHom fun f y' ↦ alg.a (strength T.toFunctor alg.A Y f y')
    change alg.a (T.map ev (T.μ.app (Y → alg.A) F)) = alg.a (T.map ev (T.map hat F))
    have h1 : T.map ev (T.μ.app (Y → alg.A) F) = T.μ.app alg.A (T.map (T.map ev) F) :=
      (ConcreteCategory.congr_hom (T.μ.naturality ev) F).symm
    have h2 : alg.a (T.μ.app alg.A (T.map (T.map ev) F)) =
        alg.a (T.map alg.a (T.map (T.map ev) F)) :=
      ConcreteCategory.congr_hom alg.assoc (T.map (T.map ev) F)
    have h3 : T.map alg.a (T.map (T.map ev) F) = T.map (T.toFunctor.map ev ≫ alg.a) F :=
      (ConcreteCategory.congr_hom (T.map_comp (T.toFunctor.map ev) alg.a) F).symm
    have h4 : (T.toFunctor.map ev ≫ alg.a) = (hat ≫ ev) := rfl
    have h5 : T.map (hat ≫ ev) F = T.map ev (T.map hat F) :=
      ConcreteCategory.congr_hom (T.map_comp hat ev) F
    rw [h1, h2, h3, h4, h5]

@[simp]
lemma pointwiseAlgebra_a_apply {T : Monad (Type u)} (alg : T.Algebra) (Y : Type u)
    (f : T.obj (Y → alg.A)) (y : Y) :
    (pointwiseAlgebra alg Y).a f y = alg.a (strength T.toFunctor alg.A Y f y) :=
  rfl

/-- Recursive evaluation defining the bialgebraic semantics `beh₁` on a `T`-automaton. -/
@[expose]
def bialgebraicRun {T : Monad (Type u)} (alg : T.Algebra) (A : Type u)
    (c : Endofunctor.Coalgebra (T.toFunctor ⋙ mooreFunctor alg.A A)) :
    List A → c.V → alg.A
  | [], q => (c.str q).1
  | a :: w, q => alg.a (T.map (TypeCat.ofHom (bialgebraicRun alg A c w)) ((c.str q).2 a))

/-- The bialgebraic semantics morphism `beh₁ : X ⟶ (List A → B)` of a `T`-automaton
(Theorem "Bialgebraic semantics", Section 3.3). -/
@[expose]
def bialgebraicSemantics {T : Monad (Type u)} (alg : T.Algebra) (A : Type u)
    (c : Endofunctor.Coalgebra (T.toFunctor ⋙ mooreFunctor alg.A A)) :
    c.V ⟶ (List A → alg.A) :=
  TypeCat.ofHom fun q w ↦ bialgebraicRun alg A c w q

@[simp]
lemma bialgebraicSemantics_nil {T : Monad (Type u)} (alg : T.Algebra) (A : Type u)
    (c : Endofunctor.Coalgebra (T.toFunctor ⋙ mooreFunctor alg.A A)) (q : c.V) :
    bialgebraicSemantics alg A c q [] = (c.str q).1 :=
  rfl

@[simp]
lemma bialgebraicSemantics_cons {T : Monad (Type u)} (alg : T.Algebra) (A : Type u)
    (c : Endofunctor.Coalgebra (T.toFunctor ⋙ mooreFunctor alg.A A))
    (q : c.V) (a : A) (w : List A) :
    bialgebraicSemantics alg A c q (a :: w) =
      alg.a (T.map (TypeCat.ofHom fun x ↦ bialgebraicSemantics alg A c x w) ((c.str q).2 a)) :=
  rfl

/-- The bialgebraic semantics morphism makes the bialgebraic diagram of Section 3.3 commute. -/
theorem bialgebraicSemantics_comm {T : Monad (Type u)} (alg : T.Algebra) (A : Type u)
    (c : Endofunctor.Coalgebra (T.toFunctor ⋙ mooreFunctor alg.A A)) :
    c.str ≫ (mooreFunctor alg.A A).map (T.map (bialgebraicSemantics alg A c)) ≫
        (mooreFunctor alg.A A).map (pointwiseAlgebra alg (List A)).a =
      bialgebraicSemantics alg A c ≫ (finalMooreCoalg alg.A A).str := by
  refine ConcreteCategory.hom_ext (C := Type u) _ _ fun q ↦
    Prod.ext rfl (funext fun a ↦ funext fun w ↦ ?_)
  change alg.a (T.map (TypeCat.ofHom fun h : List A → alg.A ↦ h w)
      (T.map (bialgebraicSemantics alg A c) ((c.str q).2 a))) =
    alg.a (T.map (TypeCat.ofHom (bialgebraicRun alg A c w)) ((c.str q).2 a))
  have hcomp := ConcreteCategory.congr_hom
    (T.map_comp (bialgebraicSemantics alg A c)
      (TypeCat.ofHom fun h : List A → alg.A ↦ h w)) ((c.str q).2 a)
  exact congrArg alg.a hcomp.symm

/-- Theorem (Bialgebraic semantics, Section 3.3): given a monad `T` on `Type u`, an
Eilenberg–Moore algebra `(B, β)` (in particular `B = Bool`), and a `T`-automaton `(X, f)`, there
exists a unique map `beh₁ : X ⟶ (List A → B)` making the bialgebraic diagram commute. -/
theorem existsUnique_bialgebraicSemantics {T : Monad (Type u)} (alg : T.Algebra) (A : Type u)
    (c : Endofunctor.Coalgebra (T.toFunctor ⋙ mooreFunctor alg.A A)) :
    ∃! beh₁ : c.V ⟶ (List A → alg.A),
      c.str ≫ (mooreFunctor alg.A A).map (T.map beh₁) ≫
          (mooreFunctor alg.A A).map (pointwiseAlgebra alg (List A)).a =
        beh₁ ≫ (finalMooreCoalg alg.A A).str := by
  refine ⟨bialgebraicSemantics alg A c, bialgebraicSemantics_comm alg A c, ?_⟩
  intro g hg
  refine ConcreteCategory.hom_ext (C := Type u) _ _ fun q ↦ funext fun w ↦ ?_
  induction w generalizing q with
  | nil =>
    exact (congrArg Prod.fst (ConcreteCategory.congr_hom hg q)).symm
  | cons a w ih =>
    have h1 := congrArg Prod.snd (ConcreteCategory.congr_hom hg q)
    have h2 := congrFun (congrFun h1 a) w
    have hcomp := ConcreteCategory.congr_hom
      (T.map_comp g (TypeCat.ofHom fun h : List A → alg.A ↦ h w)) ((c.str q).2 a)
    have hfn : (g ≫ TypeCat.ofHom fun h : List A → alg.A ↦ h w) =
        TypeCat.ofHom (bialgebraicRun alg A c w) :=
      ConcreteCategory.hom_ext (C := Type u) _ _ fun x ↦ ih x
    change g q (a :: w) = alg.a (T.map (TypeCat.ofHom (bialgebraicRun alg A c w)) ((c.str q).2 a))
    calc
      g q (a :: w)
        = alg.a (T.map (TypeCat.ofHom fun h : List A → alg.A ↦ h w)
            (T.map g ((c.str q).2 a))) := h2.symm
      _ = alg.a (T.map (g ≫ TypeCat.ofHom fun h : List A → alg.A ↦ h w)
            ((c.str q).2 a)) := congrArg alg.a hcomp.symm
      _ = alg.a (T.map (TypeCat.ofHom (bialgebraicRun alg A c w)) ((c.str q).2 a)) := by
          rw [hfn]

/-- Example (Existential NFA algebra, Section 3.3): `β_max : Set Bool → Bool`, returning `true`
iff `true ∈ S`. -/
@[expose]
noncomputable def powersetMaxAlgebra : powersetMonad.Algebra where
  A := Bool
  a := TypeCat.ofHom fun (S : Set Bool) ↦ @decide (true ∈ S) (Classical.propDecidable _)
  unit := ConcreteCategory.hom_ext (C := Type) _ _ fun b ↦ by
    change @decide (true ∈ ({b} : Set Bool)) (Classical.propDecidable _) = b
    cases b <;> simp
  assoc := ConcreteCategory.hom_ext (C := Type) _ _ fun (SS : Set (Set Bool)) ↦ by
    change @decide (true ∈ ⋃₀ SS) (Classical.propDecidable _) =
      @decide (true ∈ (fun S : Set Bool ↦
        @decide (true ∈ S) (Classical.propDecidable _)) '' SS) (Classical.propDecidable _)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_iff, Set.mem_sUnion, Set.mem_image]

/-- Example (Universal NFA algebra, Section 3.3): `β_min : Set Bool → Bool`, returning `true` iff
every element of `S` is `true`. -/
@[expose]
noncomputable def powersetMinAlgebra : powersetMonad.Algebra where
  A := Bool
  a := TypeCat.ofHom fun (S : Set Bool) ↦
    @decide (∀ b ∈ S, b = true) (Classical.propDecidable _)
  unit := ConcreteCategory.hom_ext (C := Type) _ _ fun b ↦ by
    change @decide (∀ x ∈ ({b} : Set Bool), x = true) (Classical.propDecidable _) = b
    cases b <;> simp
  assoc := ConcreteCategory.hom_ext (C := Type) _ _ fun (SS : Set (Set Bool)) ↦ by
    change @decide (∀ b ∈ ⋃₀ SS, b = true) (Classical.propDecidable _) =
      @decide (∀ b ∈ (fun S : Set Bool ↦
        @decide (∀ x ∈ S, x = true) (Classical.propDecidable _)) '' SS, b = true)
        (Classical.propDecidable _)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_iff, Set.mem_sUnion, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    exact ⟨fun h S hS x hx ↦ h x S hS hx, fun h x S hS hx ↦ h S hS x hx⟩

end BialgebraicSemantics

section SemanticsViaDeterminization

/-- Theorem (Determinization via a distributive law, Section 3.4): given a distributive law
`λ : T G ⟹ G T` and a `G T`-coalgebra `(X, f)`, construct the determinized `G`-coalgebra
`(T X, T f ≫ λ_{T X} ≫ G μ_X)`. -/
@[expose]
def determinizeCoalg {C : Type u} [Category.{v} C] {T : Monad C} {G : C ⥤ C}
    (d : DistributiveLaw T G) (c : Endofunctor.Coalgebra (T.toFunctor ⋙ G)) :
    Endofunctor.Coalgebra G where
  V := T.obj c.V
  str := T.map c.str ≫ d.natTrans.app (T.obj c.V) ≫ G.map (T.μ.app c.V)

/-- Theorem (Determinization via a distributive law, commutative triangle, Section 3.4):
`η_X ≫ F_EM(f) = f`. -/
theorem determinizeCoalg_unit_comp {C : Type u} [Category.{v} C] {T : Monad C} {G : C ⥤ C}
    (d : DistributiveLaw T G) (c : Endofunctor.Coalgebra (T.toFunctor ⋙ G)) :
    T.η.app c.V ≫ (determinizeCoalg d c).str = c.str := by
  change T.η.app c.V ≫ T.map c.str ≫ d.natTrans.app (T.obj c.V) ≫
      G.map (T.μ.app c.V) = c.str
  rw [← Category.assoc, ← T.η.naturality c.str]
  dsimp only [Functor.id_map, Functor.comp_obj]
  rw [Category.assoc, d.unit_assoc (T.obj c.V), ← G.map_comp, T.left_unit, G.map_id]
  exact Category.comp_id c.str

/-- Corollary (Section 3.4): when `G` has a final coalgebra `(Z, ξ)`, there is a unique
`G`-coalgebra homomorphism `beh₂ : determinizeCoalg d c ⟶ Z` making the determinization
semantics diagram commute. -/
theorem existsUnique_determinizeBeh {C : Type u} [Category.{v} C] {T : Monad C} {G : C ⥤ C}
    (d : DistributiveLaw T G) (c : Endofunctor.Coalgebra (T.toFunctor ⋙ G))
    {Z : Endofunctor.Coalgebra G} (hZ : Limits.IsTerminal Z) :
    ∃! beh₂ : T.obj c.V ⟶ Z.V,
      (determinizeCoalg d c).str ≫ G.map beh₂ = beh₂ ≫ Z.str := by
  refine ⟨(hZ.from (determinizeCoalg d c)).f, (hZ.from (determinizeCoalg d c)).h, ?_⟩
  intro g hg
  let m : determinizeCoalg d c ⟶ Z := ⟨g, hg⟩
  have hm : m = hZ.from (determinizeCoalg d c) := hZ.hom_ext m _
  exact congrArg Endofunctor.Coalgebra.Hom.f hm

/-- The outer rectangle of the Corollary in Section 3.4:
`f ≫ G beh₂ = η_X ≫ beh₂ ≫ ξ`. -/
theorem determinizeBeh_outer_comm {C : Type u} [Category.{v} C] {T : Monad C} {G : C ⥤ C}
    (d : DistributiveLaw T G) (c : Endofunctor.Coalgebra (T.toFunctor ⋙ G))
    {Z : Endofunctor.Coalgebra G} (hZ : Limits.IsTerminal Z) :
    c.str ≫ G.map (hZ.from (determinizeCoalg d c)).f =
      T.η.app c.V ≫ (hZ.from (determinizeCoalg d c)).f ≫ Z.str := by
  let fEM : T.obj c.V ⟶ G.obj (T.obj c.V) := (determinizeCoalg d c).str
  let beh₂ : T.obj c.V ⟶ Z.V := (hZ.from (determinizeCoalg d c)).f
  have h1 : T.η.app c.V ≫ fEM = c.str := determinizeCoalg_unit_comp d c
  have h2 : fEM ≫ G.map beh₂ = beh₂ ≫ Z.str := (hZ.from (determinizeCoalg d c)).h
  change c.str ≫ G.map beh₂ = T.η.app c.V ≫ beh₂ ≫ Z.str
  rw [← h1, Category.assoc, h2]

/-- Proposition (Distributive law arising from an algebra, Section 3.4): given a monad `T` on
`Type u` and a `T`-algebra `(B, β)` (in particular `B = Bool`), the map
`⟨T π₁, T π₂⟩ ≫ (β × st)` is a distributive law of `T` over `mooreFunctor B A`. -/
@[expose]
def distributiveLawOfAlgebra {T : Monad (Type u)} (alg : T.Algebra) (A : Type u) :
    DistributiveLaw T (mooreFunctor alg.A A) where
  natTrans :=
    { app X := TypeCat.ofHom fun t ↦
        (alg.a (T.map (TypeCat.ofHom Prod.fst) t),
          strength T.toFunctor X A (T.map (TypeCat.ofHom Prod.snd) t))
      naturality X Y f := ConcreteCategory.hom_ext (C := Type u) _ _ fun t ↦ Prod.ext
        (by
          change alg.a (T.map (TypeCat.ofHom Prod.fst)
              (T.map ((mooreFunctor alg.A A).map f) t)) =
            alg.a (T.map (TypeCat.ofHom Prod.fst) t)
          have hcomp : T.map (TypeCat.ofHom Prod.fst) (T.map ((mooreFunctor alg.A A).map f) t) =
              T.map (((mooreFunctor alg.A A).map f) ≫ TypeCat.ofHom Prod.fst) t :=
            (ConcreteCategory.congr_hom
              (T.map_comp ((mooreFunctor alg.A A).map f) (TypeCat.ofHom Prod.fst)) t).symm
          exact congrArg alg.a hcomp)
        (funext fun a ↦ by
          let evY : (A → Y) ⟶ Y := TypeCat.ofHom fun h ↦ h a
          let evX : (A → X) ⟶ X := TypeCat.ofHom fun h ↦ h a
          let sndY : alg.A × (A → Y) ⟶ (A → Y) := TypeCat.ofHom Prod.snd
          let sndX : alg.A × (A → X) ⟶ (A → X) := TypeCat.ofHom Prod.snd
          change T.map evY (T.map sndY (T.map ((mooreFunctor alg.A A).map f) t)) =
            T.map f (T.map evX (T.map sndX t))
          have h1 : T.map sndY (T.map ((mooreFunctor alg.A A).map f) t) =
              T.map (((mooreFunctor alg.A A).map f) ≫ sndY) t :=
            (ConcreteCategory.congr_hom (T.map_comp ((mooreFunctor alg.A A).map f) sndY) t).symm
          have h2 : T.map evY (T.map (((mooreFunctor alg.A A).map f) ≫ sndY) t) =
              T.map ((((mooreFunctor alg.A A).map f) ≫ sndY) ≫ evY) t :=
            (ConcreteCategory.congr_hom
              (T.map_comp (((mooreFunctor alg.A A).map f) ≫ sndY) evY) t).symm
          have h3 : T.map evX (T.map sndX t) = T.map (sndX ≫ evX) t :=
            (ConcreteCategory.congr_hom (T.map_comp sndX evX) t).symm
          have h4 : T.map f (T.map (sndX ≫ evX) t) = T.map ((sndX ≫ evX) ≫ f) t :=
            (ConcreteCategory.congr_hom (T.map_comp (sndX ≫ evX) f) t).symm
          rw [h1, h2, h3, h4]
          rfl) }
  unit X := ConcreteCategory.hom_ext (C := Type u) _ _ fun p ↦ Prod.ext
    (by
      let fstX : alg.A × (A → X) ⟶ alg.A := TypeCat.ofHom Prod.fst
      change alg.a (T.map fstX (T.η.app (alg.A × (A → X)) p)) = p.1
      have hnat : T.map fstX (T.η.app (alg.A × (A → X)) p) = T.η.app alg.A p.1 :=
        (ConcreteCategory.congr_hom (T.η.naturality fstX) p).symm
      have hunit : alg.a (T.η.app alg.A p.1) = p.1 := ConcreteCategory.congr_hom alg.unit p.1
      exact (congrArg alg.a hnat).trans hunit)
    (funext fun a ↦ by
      let sndX : alg.A × (A → X) ⟶ (A → X) := TypeCat.ofHom Prod.snd
      let evX : (A → X) ⟶ X := TypeCat.ofHom fun h ↦ h a
      change T.map evX (T.map sndX (T.η.app (alg.A × (A → X)) p)) = T.η.app X (p.2 a)
      have h1 : T.map sndX (T.η.app (alg.A × (A → X)) p) = T.η.app (A → X) p.2 :=
        (ConcreteCategory.congr_hom (T.η.naturality sndX) p).symm
      have h2 : T.map evX (T.η.app (A → X) p.2) = T.η.app X (p.2 a) :=
        (ConcreteCategory.congr_hom (T.η.naturality evX) p.2).symm
      rw [h1, h2])
  mul X := ConcreteCategory.hom_ext (C := Type u) _ _ fun U ↦ Prod.ext
    (by
      let fstX : alg.A × (A → X) ⟶ alg.A := TypeCat.ofHom Prod.fst
      let fstTX : alg.A × (A → T.obj X) ⟶ alg.A := TypeCat.ofHom Prod.fst
      let lamX : T.obj (alg.A × (A → X)) ⟶ alg.A × (A → T.obj X) :=
        TypeCat.ofHom fun t ↦ (alg.a (T.map fstX t),
          strength T.toFunctor X A (T.map (TypeCat.ofHom Prod.snd) t))
      change alg.a (T.map fstX (T.μ.app (alg.A × (A → X)) U)) =
        alg.a (T.map fstTX (T.map lamX U))
      have hnat : T.map fstX (T.μ.app (alg.A × (A → X)) U) =
          T.μ.app alg.A (T.map (T.map fstX) U) :=
        (ConcreteCategory.congr_hom (T.μ.naturality fstX) U).symm
      have hassoc : alg.a (T.μ.app alg.A (T.map (T.map fstX) U)) =
          alg.a (T.map alg.a (T.map (T.map fstX) U)) :=
        ConcreteCategory.congr_hom alg.assoc (T.map (T.map fstX) U)
      have hcomp1 : T.map alg.a (T.map (T.map fstX) U) = T.map (T.toFunctor.map fstX ≫ alg.a) U :=
        (ConcreteCategory.congr_hom (T.map_comp (T.toFunctor.map fstX) alg.a) U).symm
      have hcomp2 : T.map fstTX (T.map lamX U) = T.map (lamX ≫ fstTX) U :=
        (ConcreteCategory.congr_hom (T.map_comp lamX fstTX) U).symm
      rw [hnat, hassoc, hcomp1, hcomp2]
      rfl)
    (funext fun a ↦ by
      let sndX : alg.A × (A → X) ⟶ (A → X) := TypeCat.ofHom Prod.snd
      let sndTX : alg.A × (A → T.obj X) ⟶ (A → T.obj X) := TypeCat.ofHom Prod.snd
      let evX : (A → X) ⟶ X := TypeCat.ofHom fun h ↦ h a
      let evTX : (A → T.obj X) ⟶ T.obj X := TypeCat.ofHom fun h ↦ h a
      let lamX : T.obj (alg.A × (A → X)) ⟶ alg.A × (A → T.obj X) :=
        TypeCat.ofHom fun t ↦ (alg.a (T.map (TypeCat.ofHom Prod.fst) t),
          strength T.toFunctor X A (T.map sndX t))
      let proj : alg.A × (A → X) ⟶ X := sndX ≫ evX
      change T.map evX (T.map sndX (T.μ.app (alg.A × (A → X)) U)) =
        T.μ.app X (T.map evTX (T.map sndTX (T.map lamX U)))
      have hL1 : T.map evX (T.map sndX (T.μ.app (alg.A × (A → X)) U)) =
          T.map proj (T.μ.app (alg.A × (A → X)) U) :=
        (ConcreteCategory.congr_hom (T.map_comp sndX evX) (T.μ.app (alg.A × (A → X)) U)).symm
      have hL2 : T.map proj (T.μ.app (alg.A × (A → X)) U) =
          T.μ.app X (T.map (T.map proj) U) :=
        (ConcreteCategory.congr_hom (T.μ.naturality proj) U).symm
      have hR1 : T.map sndTX (T.map lamX U) = T.map (lamX ≫ sndTX) U :=
        (ConcreteCategory.congr_hom (T.map_comp lamX sndTX) U).symm
      have hR2 : T.map evTX (T.map (lamX ≫ sndTX) U) = T.map ((lamX ≫ sndTX) ≫ evTX) U :=
        (ConcreteCategory.congr_hom (T.map_comp (lamX ≫ sndTX) evTX) U).symm
      have hinner : ((lamX ≫ sndTX) ≫ evTX) = T.map proj :=
        ConcreteCategory.hom_ext (C := Type u) _ _ fun t ↦
          (ConcreteCategory.congr_hom (T.map_comp sndX evX) t).symm
      rw [hL1, hL2, hR1, hR2, hinner])

/-- Example (Correspondence with concrete determinization, Section 3.4): for the powerset monad
and `powersetMaxAlgebra`, generalized powerset determinization coincides with `determinizeNFA`. -/
theorem determinizeCoalg_powersetMax_eq_determinizeNFA {A : Type} (aut : NFA A) :
    determinizeCoalg (distributiveLawOfAlgebra powersetMaxAlgebra A) aut = determinizeNFA aut := by
  cases aut with
  | mk Q f =>
    change Endofunctor.Coalgebra.mk (Set Q) _ = Endofunctor.Coalgebra.mk (Set Q) _
    congr 1
    refine ConcreteCategory.hom_ext (C := Type) _ _ fun (S : Set Q) ↦
      Prod.ext ?_ (funext fun a ↦ ?_)
    · change @decide (true ∈ Prod.fst '' (f '' S)) (Classical.propDecidable _) =
        @decide (∃ s ∈ S, (f s).1 = true) (Classical.propDecidable _)
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_iff]
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, h⟩
        exact ⟨s, hs, h⟩
      · rintro ⟨s, hs, h⟩
        exact ⟨f s, ⟨s, hs, rfl⟩, h⟩
    · change ⋃₀ ((fun h : A → Set Q ↦ h a) '' (Prod.snd '' (f '' S))) =
        ⋃ q ∈ S, (f q).2 a
      ext q'
      constructor
      · rintro ⟨_, ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩, hq'⟩
        exact Set.mem_iUnion₂.mpr ⟨q, hq, hq'⟩
      · intro hq'
        rcases Set.mem_iUnion₂.mp hq' with ⟨q, hq, hq'⟩
        exact ⟨(f q).2 a, ⟨(f q).2, ⟨f q, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩, hq'⟩

private lemma determinizeCoalg_ofAlgebra_fst {T : Monad (Type u)} (alg : T.Algebra) (A : Type u)
    (c : Endofunctor.Coalgebra (T.toFunctor ⋙ mooreFunctor alg.A A)) (t : T.obj c.V) :
    ((determinizeCoalg (distributiveLawOfAlgebra alg A) c).str t).1 =
      alg.a (T.map (c.str ≫ TypeCat.ofHom Prod.fst) t) := by
  change alg.a (T.map (TypeCat.ofHom Prod.fst) (T.map c.str t)) =
    alg.a (T.map (c.str ≫ TypeCat.ofHom Prod.fst) t)
  exact congrArg alg.a
    (ConcreteCategory.congr_hom (T.map_comp c.str (TypeCat.ofHom Prod.fst)) t).symm

private lemma determinizeCoalg_ofAlgebra_snd {T : Monad (Type u)} (alg : T.Algebra) (A : Type u)
    (c : Endofunctor.Coalgebra (T.toFunctor ⋙ mooreFunctor alg.A A)) (t : T.obj c.V) (a : A) :
    ((determinizeCoalg (distributiveLawOfAlgebra alg A) c).str t).2 a =
      T.μ.app c.V (T.map (TypeCat.ofHom fun x : c.V ↦ (c.str x).2 a) t) := by
  let sndC : alg.A × (A → T.obj c.V) ⟶ (A → T.obj c.V) := TypeCat.ofHom Prod.snd
  let evA : (A → T.obj c.V) ⟶ T.obj c.V := TypeCat.ofHom fun h ↦ h a
  change T.μ.app c.V (T.map evA (T.map sndC (T.map c.str t))) =
    T.μ.app c.V (T.map (TypeCat.ofHom fun x : c.V ↦ (c.str x).2 a) t)
  have h1 : T.map sndC (T.map c.str t) = T.map (c.str ≫ sndC) t :=
    (ConcreteCategory.congr_hom (T.map_comp c.str sndC) t).symm
  have h2 : T.map evA (T.map (c.str ≫ sndC) t) = T.map ((c.str ≫ sndC) ≫ evA) t :=
    (ConcreteCategory.congr_hom (T.map_comp (c.str ≫ sndC) evA) t).symm
  rw [h1, h2]
  rfl

/-- The final-coalgebra semantics `beh₂` of the determinized coalgebra is a `T`-algebra
homomorphism from the free `T`-algebra `(T X, μ_X)` to `(List A → B, β̂)`. -/
theorem determinizeBeh_isAlgebraHom {T : Monad (Type u)} (alg : T.Algebra) (A : Type u)
    (c : Endofunctor.Coalgebra (T.toFunctor ⋙ mooreFunctor alg.A A)) :
    T.μ.app c.V ≫ (mooreBeh (determinizeCoalg (distributiveLawOfAlgebra alg A) c)).f =
      T.map (mooreBeh (determinizeCoalg (distributiveLawOfAlgebra alg A) c)).f ≫
        (pointwiseAlgebra alg (List A)).a := by
  let det := determinizeCoalg (distributiveLawOfAlgebra alg A) c
  let beh₂ : T.obj c.V ⟶ (List A → alg.A) := (mooreBeh det).f
  refine ConcreteCategory.hom_ext (C := Type u) _ _ fun U ↦ funext fun w ↦ ?_
  induction w generalizing U with
  | nil =>
    let fstC : c.V ⟶ alg.A := c.str ≫ TypeCat.ofHom Prod.fst
    let evNil : (List A → alg.A) ⟶ alg.A := TypeCat.ofHom fun h ↦ h []
    change (det.str (T.μ.app c.V U)).1 = alg.a (T.map evNil (T.map beh₂ U))
    rw [determinizeCoalg_ofAlgebra_fst]
    have hnat : T.map fstC (T.μ.app c.V U) = T.μ.app alg.A (T.map (T.map fstC) U) :=
      (ConcreteCategory.congr_hom (T.μ.naturality fstC) U).symm
    have hassoc : alg.a (T.μ.app alg.A (T.map (T.map fstC) U)) =
        alg.a (T.map alg.a (T.map (T.map fstC) U)) :=
      ConcreteCategory.congr_hom alg.assoc (T.map (T.map fstC) U)
    have hcompL : T.map alg.a (T.map (T.map fstC) U) = T.map (T.toFunctor.map fstC ≫ alg.a) U :=
      (ConcreteCategory.congr_hom (T.map_comp (T.toFunctor.map fstC) alg.a) U).symm
    have hcompR : T.map evNil (T.map beh₂ U) = T.map (beh₂ ≫ evNil) U :=
      (ConcreteCategory.congr_hom (T.map_comp beh₂ evNil) U).symm
    have hfn : (T.toFunctor.map fstC ≫ alg.a) = (beh₂ ≫ evNil) :=
      ConcreteCategory.hom_ext (C := Type u) _ _ fun t ↦
        (determinizeCoalg_ofAlgebra_fst alg A c t).symm
    rw [hnat, hassoc, hcompL, hcompR, hfn]
  | cons a w ih =>
    let step : c.V ⟶ T.obj c.V := TypeCat.ofHom fun x ↦ (c.str x).2 a
    let detStep : T.obj c.V ⟶ T.obj c.V := TypeCat.ofHom fun t ↦ (det.str t).2 a
    let evW : (List A → alg.A) ⟶ alg.A := TypeCat.ofHom fun h ↦ h w
    let evAW : (List A → alg.A) ⟶ alg.A := TypeCat.ofHom fun h ↦ h (a :: w)
    change beh₂ ((det.str (T.μ.app c.V U)).2 a) w = alg.a (T.map evAW (T.map beh₂ U))
    rw [determinizeCoalg_ofAlgebra_snd]
    have hnat : T.map step (T.μ.app c.V U) = T.μ.app (T.obj c.V) (T.map (T.map step) U) :=
      (ConcreteCategory.congr_hom (T.μ.naturality step) U).symm
    have hassoc : T.μ.app c.V (T.μ.app (T.obj c.V) (T.map (T.map step) U)) =
        T.μ.app c.V (T.map (T.μ.app c.V) (T.map (T.map step) U)) :=
      (ConcreteCategory.congr_hom (T.assoc c.V) (T.map (T.map step) U)).symm
    have hcomp1 : T.map (T.μ.app c.V) (T.map (T.map step) U) =
        T.map (T.toFunctor.map step ≫ T.μ.app c.V) U :=
      (ConcreteCategory.congr_hom (T.map_comp (T.toFunctor.map step) (T.μ.app c.V)) U).symm
    have hstep_eq : (T.toFunctor.map step ≫ T.μ.app c.V) = detStep :=
      ConcreteCategory.hom_ext (C := Type u) _ _ fun t ↦
        (determinizeCoalg_ofAlgebra_snd alg A c t a).symm
    have hmu : T.μ.app c.V (T.map step (T.μ.app c.V U)) = T.μ.app c.V (T.map detStep U) := by
      rw [hnat, hassoc, hcomp1, hstep_eq]
    rw [hmu]
    have hih : beh₂ (T.μ.app c.V (T.map detStep U)) w =
        alg.a (T.map evW (T.map beh₂ (T.map detStep U))) :=
      ih (T.map detStep U)
    rw [hih]
    have hcompL1 : T.map beh₂ (T.map detStep U) = T.map (detStep ≫ beh₂) U :=
      (ConcreteCategory.congr_hom (T.map_comp detStep beh₂) U).symm
    have hcompL2 : T.map evW (T.map (detStep ≫ beh₂) U) =
        T.map ((detStep ≫ beh₂) ≫ evW) U :=
      (ConcreteCategory.congr_hom (T.map_comp (detStep ≫ beh₂) evW) U).symm
    have hcompR : T.map evAW (T.map beh₂ U) = T.map (beh₂ ≫ evAW) U :=
      (ConcreteCategory.congr_hom (T.map_comp beh₂ evAW) U).symm
    rw [hcompL1, hcompL2, hcompR]
    rfl

/-- Theorem (Correspondence of the two semantics, Section 3.4): given a monad `T` on `Type u`,
a `T`-algebra `(B, β)` (in particular `B = Bool`), and a `T`-automaton `(X, f)`, the semantics via
determinization precomposed with the unit coincides with the bialgebraic semantics:
`beh₂ ∘ η_X = beh₁`. -/
theorem determinizeBeh_comp_unit_eq_bialgebraicSemantics {T : Monad (Type u)}
    (alg : T.Algebra) (A : Type u)
    (c : Endofunctor.Coalgebra (T.toFunctor ⋙ mooreFunctor alg.A A)) :
    T.η.app c.V ≫ (mooreBeh (determinizeCoalg (distributiveLawOfAlgebra alg A) c)).f =
      bialgebraicSemantics alg A c := by
  let det := determinizeCoalg (distributiveLawOfAlgebra alg A) c
  let detStr : T.obj c.V ⟶ (mooreFunctor alg.A A).obj (T.obj c.V) := det.str
  let beh₂ : T.obj c.V ⟶ (List A → alg.A) := (mooreBeh det).f
  let betaHat : T.obj (List A → alg.A) ⟶ (List A → alg.A) := (pointwiseAlgebra alg (List A)).a
  let strZ : (List A → alg.A) ⟶ (mooreFunctor alg.A A).obj (List A → alg.A) :=
    (finalMooreCoalg alg.A A).str
  refine (existsUnique_bialgebraicSemantics alg A c).unique
    (y₁ := T.η.app c.V ≫ beh₂) (y₂ := bialgebraicSemantics alg A c) ?_
    (bialgebraicSemantics_comm alg A c)
  have hunit : T.η.app c.V ≫ detStr = c.str :=
    determinizeCoalg_unit_comp (distributiveLawOfAlgebra alg A) c
  have hhom : T.μ.app c.V ≫ beh₂ = T.map beh₂ ≫ betaHat :=
    determinizeBeh_isAlgebraHom alg A c
  have hright : T.map (T.η.app c.V) ≫ T.map beh₂ ≫ betaHat = beh₂ := by
    rw [← hhom, ← Category.assoc]
    have hru : T.map (T.η.app c.V) ≫ T.μ.app c.V = 𝟙 (T.obj c.V) := T.right_unit c.V
    rw [hru]
    exact Category.id_comp beh₂
  have hbeh : detStr ≫ (mooreFunctor alg.A A).map beh₂ = beh₂ ≫ strZ :=
    (mooreBeh det).h
  change c.str ≫ (mooreFunctor alg.A A).map (T.map (T.η.app c.V ≫ beh₂)) ≫
      (mooreFunctor alg.A A).map betaHat = (T.η.app c.V ≫ beh₂) ≫ strZ
  calc
    c.str ≫ (mooreFunctor alg.A A).map (T.map (T.η.app c.V ≫ beh₂)) ≫
        (mooreFunctor alg.A A).map betaHat
      = c.str ≫ (mooreFunctor alg.A A).map
          (T.map (T.η.app c.V) ≫ T.map beh₂ ≫ betaHat) := by
        rw [T.map_comp, ← (mooreFunctor alg.A A).map_comp, Category.assoc]
    _ = c.str ≫ (mooreFunctor alg.A A).map beh₂ := by
        rw [hright]
    _ = (T.η.app c.V ≫ detStr) ≫ (mooreFunctor alg.A A).map beh₂ := by
        rw [← hunit]
    _ = T.η.app c.V ≫ detStr ≫ (mooreFunctor alg.A A).map beh₂ := Category.assoc _ _ _
    _ = T.η.app c.V ≫ beh₂ ≫ strZ := by
        rw [hbeh]
    _ = (T.η.app c.V ≫ beh₂) ≫ strZ := (Category.assoc _ _ _).symm

end SemanticsViaDeterminization

end Papers.arxiv_1804_02546
