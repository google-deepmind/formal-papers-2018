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

public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.Data.Set.Card
public import Papers.arxiv_1804_02546.Determinization
public import Papers.arxiv_1804_02546.OrderMonads

/-!
# Alternating Automata, the `Alt` Monad, and Soundness of Determinization

This module formalizes Section 4.1, the end of Section 4.2, Section 4.3, and Appendix A.4 of
Bertrand and Rot, *Coalgebraic Determinization of Alternating Automata* (`arXiv:1804.02546`),
together with concrete non-degenerate witnesses including the paper's 5-state alternating
automaton (Example, Section 4.1).

## Main definitions

- `monadOfAdjunction`, `adjunctionOfMonad`, `compAdjunction`: classical monad–adjunction
  constructions recalled directly from Mathlib (Appendix A.4).
- `altFunctor`, `altAdjunction`, `altMonad`: the alternating-branching functor
  `Alt = U ∘ Up ∘ Dn ∘ O ≅ UUp ∘ P` and its monad structure constructed via the composite
  adjunction `O ⋙ F ⊣ U' ⋙ U` (Section 4.2, Appendix A.4).
- `PrelimAlternatingAutomaton`, `prelimAltAccepts`, `AlternatingAutomaton`, `altAccepts`:
  preliminary `P P`-coalgebra and final `Alt`-coalgebra models of alternating automata with
  concrete inductive acceptance (Section 4.1–4.2).
- `altBoolAlgebra`: the Eilenberg–Moore algebra `(2, β)` for `Alt` (Proposition, Section 4.3).
- `exampleAltAutomaton`: the 5-state alternating automaton from Section 4.1.

## Main results

- `altMonad_η_app`, `altMonad_μ_app`: explicit unit and multiplication diagrams of `altMonad`
  (Theorem "Monad structure for `Alt`", Section 4.2).
- `mem_altMonad_η_iff`, `mem_altMonad_μ_iff`: explicit set-theoretic characterizations of the unit
  and multiplication of `altMonad` (Section 4.2).
- `altBoolAlgebraIsoFreeEmpty`: isomorphism `(2, β) ≅ (Alt ∅, μ_∅)` (Section 4.3).
- `pointwise_altBoolAlgebra_eq_true_iff`, `altBialgebraicSemantics_eq_true_iff_altAccepts`,
  `altDeterminize_preserves_semantics`: coincidence of concrete alternating acceptance,
  bialgebraic semantics `beh₁`, and coalgebraic determinization semantics `beh₂ ∘ η_X`
  (Section 4.3).
- `exampleAltAutomaton_determinize_accepts_iff`, `exampleAltAutomaton_concrete_words`: concrete
  language characterization and positive/negative witnesses on the paper's 5-state alternating
  automaton.
-/

public section

namespace Papers.arxiv_1804_02546

open CategoryTheory

universe v₁ v₂ v₃ u₁ u₂ u₃ u

section AdjunctionMonadRecalls

/-- Theorem (Monad arising from an adjunction, Appendix A.4): an adjunction
`F ⊣ G` induces a monad on `C` with underlying functor `F ⋙ G` and unit `adj.unit`
(recalled directly from Mathlib's `Adjunction.toMonad`). -/
abbrev monadOfAdjunction {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) : Monad C :=
  adj.toMonad

/-- The unit of `monadOfAdjunction adj` is the unit of `adj` (`\label{MonAdj}`, Appendix A.4). -/
lemma monadOfAdjunction_η {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) :
    (monadOfAdjunction adj).η = adj.unit :=
  rfl

/-- Proposition (Adjoints arising from a monad, Appendix A.4): every monad `T`
on `C` arises from the Eilenberg–Moore adjunction `T.free ⊣ T.forget`
(recalled directly from Mathlib's `Monad.adj`). -/
abbrev adjunctionOfMonad {C : Type u₁} [Category.{v₁} C] (T : Monad C) : T.free ⊣ T.forget :=
  T.adj

/-- The monad induced by `adjunctionOfMonad T` is canonically isomorphic to `T`
(`\label{AdjMon}`, Appendix A.4; recalled from Mathlib's `Adjunction.adjToMonadIso`). -/
abbrev adjunctionOfMonad_toMonadIso {C : Type u₁} [Category.{v₁} C] (T : Monad C) :
    (monadOfAdjunction (adjunctionOfMonad T)) ≅ T :=
  Adjunction.adjToMonadIso T

/-- Proposition (Composition of adjoints, Appendix A.4): if `F ⊣ G` and
`F' ⊣ G'`, then `F ⋙ F' ⊣ G' ⋙ G` (recalled directly from Mathlib's `Adjunction.comp`). -/
abbrev compAdjunction {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] {F : C ⥤ D} {G : D ⥤ C} {F' : D ⥤ E} {G' : E ⥤ D}
    (adj₁ : F ⊣ G) (adj₂ : F' ⊣ G') : F ⋙ F' ⊣ G' ⋙ G :=
  adj₁.comp adj₂

/-- Component formula for the unit of a composite adjunction (`\label{CompAdj}`, Appendix A.4). -/
lemma compAdjunction_unit_app {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] {F : C ⥤ D} {G : D ⥤ C} {F' : D ⥤ E} {G' : E ⥤ D}
    (adj₁ : F ⊣ G) (adj₂ : F' ⊣ G') (X : C) :
    (compAdjunction adj₁ adj₂).unit.app X =
      adj₁.unit.app X ≫ G.map (adj₂.unit.app (F.obj X)) :=
  Adjunction.comp_unit_app adj₁ adj₂ X

/-- Component formula for the counit of a composite adjunction (`\label{CompAdj}`, Appendix A.4).
-/
lemma compAdjunction_counit_app {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] {F : C ⥤ D} {G : D ⥤ C} {F' : D ⥤ E} {G' : E ⥤ D}
    (adj₁ : F ⊣ G) (adj₂ : F' ⊣ G') (X : E) :
    (compAdjunction adj₁ adj₂).counit.app X =
      F'.map (adj₁.counit.app (G'.obj X)) ≫ adj₂.counit.app X :=
  Adjunction.comp_counit_app adj₁ adj₂ X

end AdjunctionMonadRecalls

section AltMonad

/-- The alternating-branching functor `Alt = U ∘ Up ∘ Dn ∘ O : Type u ⥤ Type u` (Section 4.2). -/
@[expose]
def altFunctor : Type u ⥤ Type u :=
  discreteOrderFunctor.{u} ⋙ upDnMonad.{u}.toFunctor ⋙ forget PartOrd.{u}

/-- Natural isomorphism `Alt ≅ UUp ∘ P` witnessing that `U ∘ Up ∘ Dn ∘ O` agrees with the
definition `UUp ∘ P` of alternating automata (Section 4.2). -/
@[expose]
def altFunctorIsoUUpPowerset :
    altFunctor.{u} ≅ powersetPosetFunctor.{u} ⋙ upsetFunctor.{u} ⋙ forget PartOrd.{u} :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight discreteCompDownsetIsoPowerset.{u} upsetFunctor.{u})
      (forget PartOrd.{u}) ≪≫
    Functor.associator _ _ _

/-- The composite adjunction `O ⋙ F ⊣ U' ⋙ U` between `Type u` and `EM(Up Dn)` constructed in
Steps 1–2 of Appendix A.4. -/
@[expose]
def altAdjunction :
    discreteOrderFunctor.{u} ⋙ upDnMonad.{u}.free ⊣
      upDnMonad.{u}.forget ⋙ forget PartOrd.{u} :=
  compAdjunction discreteForgetAdj.{u} (adjunctionOfMonad upDnMonad.{u})

/-- Theorem (Monad structure for `Alt`, Section 4.2 and Appendix A.4): the monad on `Type u`
arising from the composite adjunction `altAdjunction`. Its carrier at `X` is
`UpperSet (LowerSet (discreteOrderFunctor.obj X))`. -/
@[expose]
def altMonad : Monad (Type u) :=
  monadOfAdjunction altAdjunction.{u}

/-- Explicit carrier type of `altMonad.obj X`: upper sets of lower sets of the discrete poset
`O X`. -/
abbrev AltObj (X : Type u) : Type u :=
  UpperSet (LowerSet (discreteOrderFunctor.obj X))

/-- View a value in `altMonad.obj X` explicitly as an `AltObj X` (`UpperSet (LowerSet (O X))`). -/
@[expose]
def altVal {X : Type u} (S : altMonad.obj X) : AltObj X :=
  S

/-- The underlying subset `Set X` of a fork `T : LowerSet (discreteOrderFunctor.obj X)`. -/
@[expose]
def forkSet {X : Type u} (T : LowerSet (discreteOrderFunctor.obj X)) : Set X :=
  T.carrier

/-- Construct a fork in `LowerSet (discreteOrderFunctor.obj X)` from any subset `s : Set X`. -/
@[expose]
def mkFork {X : Type u} (s : Set X) : LowerSet (discreteOrderFunctor.obj X) :=
  ⟨s, isLowerSet_discreteOrder s⟩

@[simp]
lemma forkSet_mkFork {X : Type u} (s : Set X) : forkSet (mkFork s) = s :=
  rfl

@[simp]
lemma mkFork_forkSet {X : Type u} (T : LowerSet (discreteOrderFunctor.obj X)) :
    mkFork (forkSet T) = T :=
  rfl

/-- Theorem (Monad structure for `Alt`, unit formula, Section 4.2):
`η_X = η²_X ≫ U (η¹_{O X})`. -/
theorem altMonad_η_app (X : Type u) :
    altMonad.η.app X =
      discreteForgetAdj.unit.app X ≫
        (forget PartOrd.{u}).map (upDnMonad.η.app (discreteOrderFunctor.obj X)) :=
  compAdjunction_unit_app discreteForgetAdj.{u} upDnMonad.{u}.adj X

/-- Theorem (Monad structure for `Alt`, multiplication formula, Section 4.2):
`μ_X = U (Up Dn ε²_{Up Dn O X}) ≫ U (μ¹_{O X})`. -/
theorem altMonad_μ_app (X : Type u) :
    altMonad.μ.app X =
      (forget PartOrd.{u}).map
        (upDnMonad.map (discreteForgetAdj.counit.app
            (upDnMonad.obj (discreteOrderFunctor.obj X))) ≫
          upDnMonad.μ.app (discreteOrderFunctor.obj X)) := by
  change (upDnMonad.{u}.forget ⋙ forget PartOrd.{u}).map
      ((compAdjunction discreteForgetAdj.{u} (adjunctionOfMonad upDnMonad.{u})).counit.app
        (upDnMonad.free.obj (discreteOrderFunctor.obj X))) = _
  rw [compAdjunction_counit_app]
  simp only [Functor.comp_map, Functor.map_comp]
  have hc : upDnMonad.{u}.forget.map
      (upDnMonad.{u}.adj.counit.app (upDnMonad.{u}.free.obj (discreteOrderFunctor.obj X))) =
      upDnMonad.{u}.μ.app (discreteOrderFunctor.obj X) := by
    change upDnMonad.{u}.map (𝟙 _) ≫ upDnMonad.{u}.μ.app (discreteOrderFunctor.obj X) = _
    rw [upDnMonad.{u}.map_id, Category.id_comp]
  exact congrArg (forget PartOrd.{u}).map (congrArg _ hc)

/-- Explicit membership formula for the functor action `Alt f` on `UpperSet (LowerSet (O X))`. -/
lemma mem_altMonad_map_iff {X Y : Type u} (f : X ⟶ Y) (S : altMonad.obj X)
    (T : LowerSet (discreteOrderFunctor.obj Y)) :
    T ∈ altVal (altMonad.map f S) ↔ ∃ s ∈ altVal S, f '' forkSet s ⊆ forkSet T := by
  let DY : PartOrd.{u} := discreteOrderFunctor.obj Y
  let f' : X → DY := f
  change T ∈ upperClosure ((fun s : LowerSet (discreteOrderFunctor.obj X) ↦
      lowerClosure (f' '' forkSet s)) '' (altVal S : Set (LowerSet (discreteOrderFunctor.obj X)))) ↔
    ∃ s ∈ altVal S, f '' forkSet s ⊆ forkSet T
  constructor
  · intro hT
    rcases mem_upperClosure.mp hT with ⟨_, ⟨s, hs, rfl⟩, hle⟩
    refine ⟨s, hs, fun y hy ↦ ?_⟩
    exact (LowerSet.coe_subset_coe.mpr hle) (subset_lowerClosure hy)
  · rintro ⟨s, hs, hsub⟩
    refine mem_upperClosure.mpr ⟨lowerClosure (f' '' forkSet s), ⟨s, hs, rfl⟩, ?_⟩
    exact lowerClosure_le.mpr hsub

/-- Explicit set-theoretic formula for the unit of `Alt` (Section 4.2):
`T ∈ η_X x ↔ x ∈ T`. -/
theorem mem_altMonad_η_iff {X : Type u} (x : X) (T : LowerSet (discreteOrderFunctor.obj X)) :
    T ∈ altVal (altMonad.η.app X x) ↔ x ∈ forkSet T := by
  let DX : PartOrd.{u} := discreteOrderFunctor.obj X
  let x' : DX := x
  have hη : altVal (altMonad.η.app X x) = UpperSet.Ici (LowerSet.Iic x') := by
    rw [altVal, altMonad_η_app]
    rfl
  rw [hη]
  change LowerSet.Iic x' ≤ T ↔ x ∈ forkSet T
  constructor
  · intro h
    exact (LowerSet.coe_subset_coe.mpr h) (LowerSet.mem_Iic_iff.mpr le_rfl)
  · intro hx y hy
    have heq : y = x' := hy
    exact heq ▸ hx

/-- Explicit set-theoretic formula for the multiplication of `Alt` (Section 4.2):
`T ∈ μ_X S ↔ ∃ s ∈ S, ∀ t ∈ s, ∃ u ∈ t, ∀ v ∈ u, v ∈ T`. -/
theorem mem_altMonad_μ_iff {X : Type u} (S : altMonad.obj (altMonad.obj X))
    (T : LowerSet (discreteOrderFunctor.obj X)) :
    T ∈ altVal (altMonad.μ.app X S) ↔
      ∃ s ∈ altVal S, ∀ t ∈ forkSet s, ∃ u ∈ altVal t, ∀ v ∈ forkSet u, v ∈ forkSet T := by
  let DX : PartOrd.{u} := discreteOrderFunctor.obj X
  let M : PartOrd.{u} := upDnMonad.obj DX
  let eps : discreteOrderFunctor.obj (altMonad.obj X) ⟶ M := discreteForgetAdj.counit.app M
  have hμ : altVal (altMonad.μ.app X S) =
      (upDnMonad.μ.app DX) ((upDnMonad.map eps) (altVal S)) := by
    rw [altVal, altMonad_μ_app]
    rfl
  rw [hμ]
  change T ∈ upperClosure ((fun W : LowerSet (LowerSet DX) ↦ sSup (W : Set (LowerSet DX))) ''
    (↑(sInf (↑(upperClosure ((dnUpDistLawApp (PartOrd.of (LowerSet DX))) ''
      (↑(upperClosure ((fun s : LowerSet (discreteOrderFunctor.obj (altMonad.obj X)) ↦
        @lowerClosure M M.str.toPreorder (eps '' forkSet s)) ''
        (altVal S : Set (LowerSet (discreteOrderFunctor.obj (altMonad.obj X)))))) :
        Set (LowerSet M)))) : Set (UpperSet (LowerSet (LowerSet DX))))) :
      Set (LowerSet (LowerSet DX)))) ↔
    ∃ s ∈ altVal S, ∀ t ∈ forkSet s, ∃ u ∈ altVal t, ∀ v ∈ forkSet u, v ∈ forkSet T
  constructor
  · intro hT
    rcases mem_upperClosure.mp hT with ⟨_, ⟨W, hW, rfl⟩, hWT⟩
    rcases UpperSet.mem_sInf_iff.mp hW with ⟨U, hU, hWU⟩
    rcases mem_upperClosure.mp hU with ⟨_, ⟨A, hA, rfl⟩, hUA⟩
    have hWA : W ∈ dnUpDistLawApp (PartOrd.of (LowerSet DX)) A :=
      (UpperSet.coe_subset_coe.mpr hUA) hWU
    rcases mem_upperClosure.mp hA with ⟨_, ⟨s, hsS, rfl⟩, hsA⟩
    refine ⟨s, hsS, fun t ht ↦ ?_⟩
    have ht_in : altVal t ∈ A :=
      (LowerSet.coe_subset_coe.mpr hsA) (subset_lowerClosure ⟨t, ht, rfl⟩)
    rcases hWA (altVal t) ht_in with ⟨u, hut, huW⟩
    refine ⟨u, hut, fun v hv ↦ ?_⟩
    let v' : DX := v
    have hv_sup : v' ∈ sSup (W : Set (LowerSet DX)) := LowerSet.mem_sSup_iff.mpr ⟨u, huW, hv⟩
    exact (LowerSet.coe_subset_coe.mpr hWT) hv_sup
  · rintro ⟨s, hsS, hst⟩
    let A : LowerSet M := @lowerClosure M M.str.toPreorder (eps '' forkSet s)
    let W : LowerSet (LowerSet DX) := LowerSet.Iic T
    have hA_mem : A ∈ upperClosure ((fun s' : LowerSet (discreteOrderFunctor.obj (altMonad.obj X)) ↦
        @lowerClosure M M.str.toPreorder (eps '' forkSet s')) ''
        (altVal S : Set (LowerSet (discreteOrderFunctor.obj (altMonad.obj X))))) :=
      subset_upperClosure ⟨s, hsS, rfl⟩
    have hW_in_lam : W ∈ dnUpDistLawApp (PartOrd.of (LowerSet DX)) A := by
      intro t' ht'
      rcases mem_lowerClosure.mp ht' with ⟨_, ⟨t, hts, rfl⟩, ht't⟩
      rcases hst t hts with ⟨u, hut, huT⟩
      have hu_t' : u ∈ t' := (UpperSet.coe_subset_coe.mpr ht't) hut
      have hu_W : u ∈ W := LowerSet.mem_Iic_iff.mpr (fun v hv ↦ huT v hv)
      exact ⟨u, hu_t', hu_W⟩
    have hW_mem : W ∈ sInf (↑(upperClosure ((dnUpDistLawApp (PartOrd.of (LowerSet DX))) ''
        (↑(upperClosure ((fun s' : LowerSet (discreteOrderFunctor.obj (altMonad.obj X)) ↦
          @lowerClosure M M.str.toPreorder (eps '' forkSet s')) ''
          (altVal S : Set (LowerSet (discreteOrderFunctor.obj (altMonad.obj X)))))) :
          Set (LowerSet M)))) : Set (UpperSet (LowerSet (LowerSet DX)))) :=
      UpperSet.mem_sInf_iff.mpr ⟨dnUpDistLawApp (PartOrd.of (LowerSet DX)) A,
        subset_upperClosure ⟨A, hA_mem, rfl⟩, hW_in_lam⟩
    have hW_le : sSup (W : Set (LowerSet DX)) ≤ T := by
      intro v hv
      rcases LowerSet.mem_sSup_iff.mp hv with ⟨u, huW, hvu⟩
      exact (LowerSet.coe_subset_coe.mpr (LowerSet.mem_Iic_iff.mp huW)) hvu
    exact mem_upperClosure.mpr ⟨sSup (W : Set (LowerSet DX)), ⟨W, hW_mem, rfl⟩, hW_le⟩

end AltMonad

section AlternatingAutomataAndSemantics

/-- Preliminary model of an alternating automaton as a coalgebra for `D ∘ P ∘ P`
(Section 4.1, Definition "Alternating automata (preliminary)"). -/
abbrev PrelimAlternatingAutomaton (A : Type) : Type 1 :=
  Endofunctor.Coalgebra (powersetMonad.toFunctor ⋙ powersetMonad.toFunctor ⋙ detFunctor A)

/-- The set of forks assigned to state `q` and input letter `a` in a preliminary alternating
automaton. -/
@[expose]
def PrelimAlternatingAutomaton.forks {A : Type} (aut : PrelimAlternatingAutomaton A)
    (q : aut.V) (a : A) : Set (Set aut.V) :=
  (aut.str q).2 a

/-- Concrete inductive acceptance of a word `w` by a state `q` in a preliminary alternating
automaton (Section 4.1). -/
@[expose]
def prelimAltAccepts {A : Type} (aut : PrelimAlternatingAutomaton A) : aut.V → List A → Prop
  | q, [] => (aut.str q).1 = true
  | q, a :: w => ∃ F ∈ aut.forks q a, ∀ q' ∈ F, prelimAltAccepts aut q' w

/-- An alternating automaton over alphabet `A`, modeled as an `Alt`-automaton, i.e., a coalgebra
for `Alt ⋙ D` (Section 4.2, Definition "Alternating automata"). -/
abbrev AlternatingAutomaton (A : Type) : Type 1 :=
  Endofunctor.Coalgebra (altMonad.toFunctor ⋙ detFunctor A)

/-- The upward-closed set of forks assigned to state `q` and letter `a` in an alternating
automaton. -/
@[expose]
def AlternatingAutomaton.forks {A : Type} (aut : AlternatingAutomaton A)
    (q : aut.V) (a : A) : AltObj aut.V :=
  (aut.str q).2 a

/-- Concrete inductive acceptance of a word `w` from a state `q` of an alternating automaton
(Section 4.1–4.3): `q` accepts `[]` iff `o q = true`, and accepts `a :: w` iff there is a fork
`F ∈ δ q a` such that every `q' ∈ F` accepts `w`. -/
@[expose]
def altAccepts {A : Type} (aut : AlternatingAutomaton A) : aut.V → List A → Prop
  | q, [] => (aut.str q).1 = true
  | q, a :: w => ∃ F ∈ aut.forks q a, ∀ q' ∈ forkSet F, altAccepts aut q' w

@[simp]
lemma altAccepts_nil {A : Type} (aut : AlternatingAutomaton A) (q : aut.V) :
    altAccepts aut q [] ↔ (aut.str q).1 = true :=
  Iff.rfl

@[simp]
lemma altAccepts_cons {A : Type} (aut : AlternatingAutomaton A) (q : aut.V) (a : A) (w : List A) :
    altAccepts aut q (a :: w) ↔ ∃ F ∈ aut.forks q a, ∀ q' ∈ forkSet F, altAccepts aut q' w :=
  Iff.rfl

/-- Convert a preliminary `P P`-alternating automaton to an `Alt`-automaton by taking the upward
closure of each set of forks with respect to inclusion (Section 4.2). -/
@[expose]
def PrelimAlternatingAutomaton.toAlternatingAutomaton {A : Type}
    (aut : PrelimAlternatingAutomaton A) : AlternatingAutomaton A where
  V := aut.V
  str := TypeCat.ofHom fun q ↦
    ((aut.str q).1, fun a ↦ upperClosure (mkFork '' aut.forks q a))

/-- Closing the set of forks upwards preserves concrete alternating acceptance (Section 4.2). -/
theorem prelimAltAccepts_iff_toAlternatingAutomaton {A : Type}
    (aut : PrelimAlternatingAutomaton A) (q : aut.V) (w : List A) :
    prelimAltAccepts aut q w ↔ altAccepts aut.toAlternatingAutomaton q w := by
  induction w generalizing q with
  | nil => exact Iff.rfl
  | cons a w ih =>
    constructor
    · rintro ⟨F, hF, hacc⟩
      refine ⟨mkFork F, subset_upperClosure ⟨F, hF, rfl⟩, fun q' hq' ↦ ?_⟩
      exact (ih q').mp (hacc q' hq')
    · rintro ⟨G, hG, hacc⟩
      rcases mem_upperClosure.mp hG with ⟨_, ⟨F, hF, rfl⟩, hFG⟩
      refine ⟨F, hF, fun q' hq' ↦ ?_⟩
      exact (ih q').mpr (hacc q' ((LowerSet.coe_subset_coe.mpr hFG) hq'))

/-- The singleton downset `{true}` in `LowerSet (O Bool)`. -/
@[expose]
def singletonTrueLower : LowerSet (discreteOrderFunctor.obj Bool) :=
  mkFork {true}

/-- Proposition (Algebra for `Alt`, Section 4.3): `(Bool, β)` where `β S = true` iff `{true} ∈ S`
is an Eilenberg–Moore algebra for `altMonad`. -/
@[expose]
noncomputable def altBoolAlgebra : altMonad.Algebra where
  A := Bool
  a := TypeCat.ofHom fun (S : AltObj Bool) ↦
    @decide (singletonTrueLower ∈ S) (Classical.propDecidable _)
  unit := ConcreteCategory.hom_ext (C := Type) _ _ fun b ↦ by
    change @decide (singletonTrueLower ∈ altVal (altMonad.η.app Bool b))
      (Classical.propDecidable _) = b
    rw [mem_altMonad_η_iff]
    cases b with
    | false =>
      exact (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr
        (fun h ↦ Bool.false_ne_true (Set.mem_singleton_iff.mp h))
    | true =>
      exact (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr (Set.mem_singleton_iff.mpr rfl)
  assoc := ConcreteCategory.hom_ext (C := Type) _ _
    fun (S : altMonad.obj (altMonad.obj Bool)) ↦ by
    let β : altMonad.obj Bool ⟶ Bool := TypeCat.ofHom fun T ↦
      @decide (singletonTrueLower ∈ altVal T) (Classical.propDecidable _)
    change @decide (singletonTrueLower ∈ altVal (altMonad.μ.app Bool S))
        (Classical.propDecidable _) =
      @decide (singletonTrueLower ∈ altVal (altMonad.map β S))
        (Classical.propDecidable _)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_iff, mem_altMonad_μ_iff, mem_altMonad_map_iff]
    constructor
    · rintro ⟨s, hsS, hst⟩
      refine ⟨s, hsS, ?_⟩
      rintro _ ⟨t, hts, rfl⟩
      rcases hst t hts with ⟨u, hut, hu_sub⟩
      have hu_le : u ≤ singletonTrueLower := fun v hv ↦ hu_sub v hv
      have ht_mem : singletonTrueLower ∈ altVal t := (altVal t).upper hu_le hut
      exact Set.mem_singleton_iff.mpr ((@decide_eq_true_iff _ (Classical.propDecidable _)).mpr
        ht_mem)
    · rintro ⟨s, hsS, hsub⟩
      refine ⟨s, hsS, fun t hts ↦ ?_⟩
      have hβt : β t = true := Set.mem_singleton_iff.mp (hsub ⟨t, hts, rfl⟩)
      have ht_mem : singletonTrueLower ∈ altVal t :=
        (@decide_eq_true_iff _ (Classical.propDecidable _)).mp hβt
      exact ⟨singletonTrueLower, ht_mem, fun _ hv ↦ hv⟩

/-- Side note (Section 4.3): the `Alt`-algebra `(2, β)` is isomorphic to the free `Alt`-algebra
`(Alt ∅, μ_∅)` on the empty type. -/
noncomputable def altBoolAlgebraIsoFreeEmpty :
    altBoolAlgebra ≅ altMonad.free.obj Empty :=
  Monad.Algebra.isoMk
    { hom := TypeCat.ofHom fun (b : Bool) ↦ if b then (⊥ : AltObj Empty) else (⊤ : AltObj Empty)
      inv := TypeCat.ofHom fun (S : AltObj Empty) ↦
        @decide (mkFork (∅ : Set Empty) ∈ S) (Classical.propDecidable _)
      hom_inv_id := ConcreteCategory.hom_ext (C := Type) _ _ fun (b : Bool) ↦ by
        cases b with
        | false =>
          change @decide (mkFork (∅ : Set Empty) ∈ (⊤ : AltObj Empty))
            (Classical.propDecidable _) = false
          exact (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr UpperSet.notMem_top
        | true =>
          change @decide (mkFork (∅ : Set Empty) ∈ (⊥ : AltObj Empty))
            (Classical.propDecidable _) = true
          exact (@decide_eq_true_iff _ (Classical.propDecidable _)).mpr UpperSet.mem_bot
      inv_hom_id := ConcreteCategory.hom_ext (C := Type) _ _ fun (S : AltObj Empty) ↦ by
        have huniq : ∀ T : LowerSet (discreteOrderFunctor.obj Empty),
            T = mkFork (∅ : Set Empty) := fun T ↦ by
          apply LowerSet.ext
          ext x
          exact Empty.elim x
        by_cases h : mkFork (∅ : Set Empty) ∈ S
        · change (if @decide (mkFork (∅ : Set Empty) ∈ S) (Classical.propDecidable _)
            then (⊥ : AltObj Empty) else ⊤) = S
          rw [(@decide_eq_true_iff _ (Classical.propDecidable _)).mpr h]
          apply UpperSet.ext
          ext T
          rw [huniq T]
          simp [h]
        · change (if @decide (mkFork (∅ : Set Empty) ∈ S) (Classical.propDecidable _)
            then (⊥ : AltObj Empty) else ⊤) = S
          rw [(@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr h]
          apply UpperSet.ext
          ext T
          rw [huniq T]
          simp [h] }
    (ConcreteCategory.hom_ext (C := Type) _ _ fun (S : altMonad.obj Bool) ↦ by
      let e : Bool ⟶ altMonad.obj Empty :=
        TypeCat.ofHom fun b ↦ if b then (⊥ : AltObj Empty) else (⊤ : AltObj Empty)
      let emp : LowerSet (discreteOrderFunctor.obj Empty) := mkFork ∅
      have huniq : ∀ T : LowerSet (discreteOrderFunctor.obj Empty), T = emp := fun T ↦ by
        apply LowerSet.ext
        ext x
        exact Empty.elim x
      apply UpperSet.ext
      ext T
      rw [huniq T]
      change emp ∈ altVal (altMonad.μ.app Empty (altMonad.map e S)) ↔
        emp ∈ (if @decide (singletonTrueLower ∈ altVal S) (Classical.propDecidable _)
          then (⊥ : AltObj Empty) else (⊤ : AltObj Empty))
      rw [mem_altMonad_μ_iff]
      by_cases hS : singletonTrueLower ∈ altVal S
      · rw [(@decide_eq_true_iff _ (Classical.propDecidable _)).mpr hS]
        simp only [ite_true, UpperSet.mem_bot, iff_true]
        refine ⟨mkFork (e '' forkSet singletonTrueLower), ?_, ?_⟩
        · exact (mem_altMonad_map_iff e S _).mpr ⟨singletonTrueLower, hS, subset_rfl⟩
        · rintro _ ⟨b, hb, rfl⟩
          have hb' : b = true := Set.mem_singleton_iff.mp hb
          subst hb'
          exact ⟨emp, UpperSet.mem_bot, fun v hv ↦ hv⟩
      · rw [(@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr hS]
        simp only [Bool.false_eq_true, ite_false, UpperSet.notMem_top, iff_false, not_exists,
          not_and]
        intro s hs hst
        rcases (mem_altMonad_map_iff e S s).mp hs with ⟨u, huS, hu_sub⟩
        have hu_le : u ≤ singletonTrueLower := by
          intro b hbu
          have heb : e b ∈ forkSet s := hu_sub ⟨b, hbu, rfl⟩
          rcases hst (e b) heb with ⟨w, hw, _⟩
          cases b with
          | false => exact False.elim (UpperSet.notMem_top hw)
          | true => exact Set.mem_singleton_iff.mpr rfl
        exact hS ((altVal S).upper hu_le huS))

/-- Concrete characterization of the pointwise algebra `β̂` for `altBoolAlgebra` (Section 4.3):
`β̂ S w = true ↔ ∃ s ∈ S, ∀ L ∈ s, L w = true`. -/
theorem pointwise_altBoolAlgebra_eq_true_iff (Y : Type) (S : AltObj (Y → Bool)) (w : Y) :
    (pointwiseAlgebra altBoolAlgebra Y).a S w = true ↔ ∃ s ∈ S, ∀ L ∈ forkSet s, L w = true := by
  let S' : altMonad.obj (Y → Bool) := S
  let ev : (Y → Bool) ⟶ Bool := TypeCat.ofHom fun L ↦ L w
  change @decide (singletonTrueLower ∈ altVal (altMonad.map ev S'))
      (Classical.propDecidable _) = true ↔
    ∃ s ∈ altVal S', ∀ L ∈ forkSet s, L w = true
  rw [@decide_eq_true_iff _ (Classical.propDecidable _), mem_altMonad_map_iff]
  constructor
  · rintro ⟨s, hs, hsub⟩
    exact ⟨s, hs, fun L hL ↦ Set.mem_singleton_iff.mp (hsub ⟨L, hL, rfl⟩)⟩
  · rintro ⟨s, hs, hL⟩
    refine ⟨s, hs, ?_⟩
    rintro _ ⟨L, hLs, rfl⟩
    exact Set.mem_singleton_iff.mpr (hL L hLs)

/-- Empty-word condition for `beh₁` on an alternating automaton (Section 4.3):
`beh₁ q [] = o q`. -/
theorem altBialgebraicSemantics_nil {A : Type} (aut : AlternatingAutomaton A) (q : aut.V) :
    bialgebraicSemantics altBoolAlgebra A aut q [] = (aut.str q).1 :=
  rfl

/-- Step condition for `beh₁` on an alternating automaton (Section 4.3):
`beh₁ q (a :: w) = true ↔ ∃ F ∈ δ q a, ∀ q' ∈ F, beh₁ q' w = true`. -/
theorem altBialgebraicSemantics_cons {A : Type} (aut : AlternatingAutomaton A)
    (q : aut.V) (a : A) (w : List A) :
    bialgebraicSemantics altBoolAlgebra A aut q (a :: w) = true ↔
      ∃ F ∈ aut.forks q a,
        ∀ q' ∈ forkSet F, bialgebraicSemantics altBoolAlgebra A aut q' w = true := by
  let g : aut.V ⟶ Bool := TypeCat.ofHom fun x ↦ bialgebraicSemantics altBoolAlgebra A aut x w
  let fa : altMonad.obj aut.V := (aut.str q).2 a
  change @decide (singletonTrueLower ∈ altVal (altMonad.map g fa))
      (Classical.propDecidable _) = true ↔
    ∃ F ∈ altVal fa, ∀ q' ∈ forkSet F, g q' = true
  rw [@decide_eq_true_iff _ (Classical.propDecidable _), mem_altMonad_map_iff]
  constructor
  · rintro ⟨F, hF, hsub⟩
    exact ⟨F, hF, fun q' hq' ↦ Set.mem_singleton_iff.mp (hsub ⟨q', hq', rfl⟩)⟩
  · rintro ⟨F, hF, hq⟩
    refine ⟨F, hF, ?_⟩
    rintro _ ⟨q', hq'F, rfl⟩
    exact Set.mem_singleton_iff.mpr (hq q' hq'F)

/-- Soundness of bialgebraic semantics for alternating automata (Section 4.3): `beh₁` coincides with
the concrete inductive acceptance predicate `altAccepts`. -/
theorem altBialgebraicSemantics_eq_true_iff_altAccepts {A : Type} (aut : AlternatingAutomaton A)
    (q : aut.V) (w : List A) :
    bialgebraicSemantics altBoolAlgebra A aut q w = true ↔ altAccepts aut q w := by
  induction w generalizing q with
  | nil => exact Iff.rfl
  | cons a w ih =>
    rw [altBialgebraicSemantics_cons, altAccepts_cons]
    exact ⟨fun ⟨F, hF, hq⟩ ↦ ⟨F, hF, fun q' hq' ↦ (ih q').mp (hq q' hq')⟩,
      fun ⟨F, hF, hq⟩ ↦ ⟨F, hF, fun q' hq' ↦ (ih q').mpr (hq q' hq')⟩⟩

/-- Main soundness theorem (Sections 3.4 & 4.3): coalgebraic determinization of an alternating
automaton via `altMonad` and `altBoolAlgebra` yields a deterministic automaton whose final
coalgebra semantics `beh₂`, precomposed with `η_X`, coincides with concrete alternating acceptance.
-/
theorem altDeterminize_preserves_semantics {A : Type} (aut : AlternatingAutomaton A)
    (q : aut.V) (w : List A) :
    (mooreBeh (determinizeCoalg (distributiveLawOfAlgebra altBoolAlgebra A) aut)).f
      (altMonad.η.app aut.V q) w = true ↔ altAccepts aut q w := by
  have hcorr := ConcreteCategory.congr_hom
    (determinizeBeh_comp_unit_eq_bialgebraicSemantics altBoolAlgebra A aut) q
  have hw := congrFun hcorr w
  exact (iff_of_eq (congrArg (· = true) hw)).trans
    (altBialgebraicSemantics_eq_true_iff_altAccepts aut q w)

end AlternatingAutomataAndSemantics

section ConcreteWitnesses

/-- The 5-state alternating automaton from Example "Example of alternating automata" (Section 4.1)
over alphabet `Bool` (`false` = `a`, `true` = `b`), with states `0..4` representing `q₀..q₄`,
accepting states `{q₂, q₃}`, and non-trivial 2-element forks `{q₁, q₃}` and `{q₂, q₄}` from `q₀`.
-/
@[expose]
def exampleAltAutomaton : AlternatingAutomaton Bool where
  V := Fin 5
  str := TypeCat.ofHom fun q ↦
    match q with
    | ⟨0, _⟩ => (false, fun _ ↦ upperClosure
        { mkFork ({⟨1, by omega⟩, ⟨3, by omega⟩} : Set (Fin 5)),
          mkFork ({⟨2, by omega⟩, ⟨4, by omega⟩} : Set (Fin 5)) })
    | ⟨1, _⟩ => (false, fun c ↦ upperClosure
        { mkFork ({if c then ⟨2, by omega⟩ else ⟨1, by omega⟩} : Set (Fin 5)) })
    | ⟨2, _⟩ => (true, fun c ↦ upperClosure
        { mkFork ({if c then ⟨1, by omega⟩ else ⟨2, by omega⟩} : Set (Fin 5)) })
    | ⟨3, _⟩ => (true, fun c ↦ upperClosure
        { mkFork ({if c then ⟨3, by omega⟩ else ⟨4, by omega⟩} : Set (Fin 5)) })
    | ⟨4, _⟩ => (false, fun c ↦ upperClosure
        { mkFork ({if c then ⟨4, by omega⟩ else ⟨3, by omega⟩} : Set (Fin 5)) })

private lemma altAccepts_singleton_fork {A : Type} (aut : AlternatingAutomaton A)
    (q q' : aut.V) (a : A) (w : List A)
    (hfork : aut.forks q a = upperClosure {mkFork ({q'} : Set aut.V)}) :
    altAccepts aut q (a :: w) ↔ altAccepts aut q' w := by
  rw [altAccepts_cons, hfork]
  constructor
  · rintro ⟨F, hF, hq⟩
    rcases mem_upperClosure.mp hF with ⟨_, hmem, hle⟩
    rw [Set.mem_singleton_iff] at hmem
    subst hmem
    exact hq q' ((LowerSet.coe_subset_coe.mpr hle) (Set.mem_singleton _))
  · intro h
    refine ⟨mkFork {q'}, subset_upperClosure (Set.mem_singleton _), fun x hx ↦ ?_⟩
    exact (Set.mem_singleton_iff.mp hx).symm ▸ h

private lemma exampleAlt_q1_q2_accepts_iff (w : List Bool) :
    (altAccepts exampleAltAutomaton ⟨1, by omega⟩ w ↔ w.count true % 2 = 1) ∧
    (altAccepts exampleAltAutomaton ⟨2, by omega⟩ w ↔ w.count true % 2 = 0) := by
  induction w with
  | nil =>
    change (false = true ↔ 0 = 1) ∧ (true = true ↔ 0 = 0)
    decide
  | cons c w ih =>
    cases c with
    | false =>
      have h1 : altAccepts exampleAltAutomaton ⟨1, by omega⟩ (false :: w) ↔
          altAccepts exampleAltAutomaton ⟨1, by omega⟩ w :=
        altAccepts_singleton_fork exampleAltAutomaton ⟨1, by omega⟩ ⟨1, by omega⟩ false w rfl
      have h2 : altAccepts exampleAltAutomaton ⟨2, by omega⟩ (false :: w) ↔
          altAccepts exampleAltAutomaton ⟨2, by omega⟩ w :=
        altAccepts_singleton_fork exampleAltAutomaton ⟨2, by omega⟩ ⟨2, by omega⟩ false w rfl
      rw [h1, h2, List.count_cons_of_ne Bool.false_ne_true]
      exact ih
    | true =>
      have h1 : altAccepts exampleAltAutomaton ⟨1, by omega⟩ (true :: w) ↔
          altAccepts exampleAltAutomaton ⟨2, by omega⟩ w :=
        altAccepts_singleton_fork exampleAltAutomaton ⟨1, by omega⟩ ⟨2, by omega⟩ true w rfl
      have h2 : altAccepts exampleAltAutomaton ⟨2, by omega⟩ (true :: w) ↔
          altAccepts exampleAltAutomaton ⟨1, by omega⟩ w :=
        altAccepts_singleton_fork exampleAltAutomaton ⟨2, by omega⟩ ⟨1, by omega⟩ true w rfl
      rw [h1, h2, List.count_cons_self, ih.1, ih.2]
      constructor <;> omega

private lemma exampleAlt_q3_q4_accepts_iff (w : List Bool) :
    (altAccepts exampleAltAutomaton ⟨3, by omega⟩ w ↔ w.count false % 2 = 0) ∧
    (altAccepts exampleAltAutomaton ⟨4, by omega⟩ w ↔ w.count false % 2 = 1) := by
  induction w with
  | nil =>
    change (true = true ↔ 0 = 0) ∧ (false = true ↔ 0 = 1)
    decide
  | cons c w ih =>
    cases c with
    | false =>
      have h3 : altAccepts exampleAltAutomaton ⟨3, by omega⟩ (false :: w) ↔
          altAccepts exampleAltAutomaton ⟨4, by omega⟩ w :=
        altAccepts_singleton_fork exampleAltAutomaton ⟨3, by omega⟩ ⟨4, by omega⟩ false w rfl
      have h4 : altAccepts exampleAltAutomaton ⟨4, by omega⟩ (false :: w) ↔
          altAccepts exampleAltAutomaton ⟨3, by omega⟩ w :=
        altAccepts_singleton_fork exampleAltAutomaton ⟨4, by omega⟩ ⟨3, by omega⟩ false w rfl
      rw [h3, h4, List.count_cons_self, ih.1, ih.2]
      constructor <;> omega
    | true =>
      have h3 : altAccepts exampleAltAutomaton ⟨3, by omega⟩ (true :: w) ↔
          altAccepts exampleAltAutomaton ⟨3, by omega⟩ w :=
        altAccepts_singleton_fork exampleAltAutomaton ⟨3, by omega⟩ ⟨3, by omega⟩ true w rfl
      have h4 : altAccepts exampleAltAutomaton ⟨4, by omega⟩ (true :: w) ↔
          altAccepts exampleAltAutomaton ⟨4, by omega⟩ w :=
        altAccepts_singleton_fork exampleAltAutomaton ⟨4, by omega⟩ ⟨4, by omega⟩ true w rfl
      rw [h3, h4, List.count_cons_of_ne Bool.false_ne_true.symm]
      exact ih

/-- Concrete language characterization and non-degenerate witness for `exampleAltAutomaton`
(Example, Section 4.1) via `altDeterminize_preserves_semantics`: the determinized coalgebra
accepts a word `w` from `η_X q₀` iff `w` is nonempty and has the same parity of `a` (`false`) and
`b` (`true`). -/
theorem exampleAltAutomaton_determinize_accepts_iff (w : List Bool) :
    (mooreBeh (determinizeCoalg (distributiveLawOfAlgebra altBoolAlgebra Bool)
      exampleAltAutomaton)).f (altMonad.η.app (Fin 5) ⟨0, by omega⟩) w = true ↔
      w ≠ [] ∧ w.count false % 2 = w.count true % 2 := by
  refine (altDeterminize_preserves_semantics exampleAltAutomaton ⟨0, by omega⟩ w).trans ?_
  cases w with
  | nil =>
    change false = true ↔ ([] : List Bool) ≠ [] ∧ 0 = 0
    decide
  | cons c w =>
    change (∃ F ∈ exampleAltAutomaton.forks ⟨0, by omega⟩ c,
        ∀ q' ∈ forkSet F, altAccepts exampleAltAutomaton q' w) ↔
      c :: w ≠ [] ∧ (c :: w).count false % 2 = (c :: w).count true % 2
    have hfork : (∃ F ∈ exampleAltAutomaton.forks ⟨0, by omega⟩ c,
        ∀ q' ∈ forkSet F, altAccepts exampleAltAutomaton q' w) ↔
      (altAccepts exampleAltAutomaton ⟨1, by omega⟩ w ∧
          altAccepts exampleAltAutomaton ⟨3, by omega⟩ w) ∨
        (altAccepts exampleAltAutomaton ⟨2, by omega⟩ w ∧
          altAccepts exampleAltAutomaton ⟨4, by omega⟩ w) := by
      constructor
      · rintro ⟨F, hF, hq⟩
        rcases mem_upperClosure.mp hF with ⟨G, hG, hGF⟩
        rcases hG with rfl | hG
        · left
          exact ⟨hq ⟨1, by omega⟩ ((LowerSet.coe_subset_coe.mpr hGF) (Or.inl rfl)),
            hq ⟨3, by omega⟩ ((LowerSet.coe_subset_coe.mpr hGF) (Or.inr rfl))⟩
        · have hG' : G = mkFork ({⟨2, by omega⟩, ⟨4, by omega⟩} : Set (Fin 5)) := hG
          subst hG'
          right
          exact ⟨hq ⟨2, by omega⟩ ((LowerSet.coe_subset_coe.mpr hGF) (Or.inl rfl)),
            hq ⟨4, by omega⟩ ((LowerSet.coe_subset_coe.mpr hGF) (Or.inr rfl))⟩
      · rintro (⟨h1, h3⟩ | ⟨h2, h4⟩)
        · refine ⟨mkFork {⟨1, by omega⟩, ⟨3, by omega⟩},
            subset_upperClosure (Set.mem_insert _ _), ?_⟩
          rintro q' (rfl | rfl)
          · exact h1
          · exact h3
        · refine ⟨mkFork {⟨2, by omega⟩, ⟨4, by omega⟩},
            subset_upperClosure (Set.mem_insert_of_mem _ (Set.mem_singleton _)), ?_⟩
          rintro q' (rfl | rfl)
          · exact h2
          · exact h4
    rw [hfork, (exampleAlt_q1_q2_accepts_iff w).1, (exampleAlt_q1_q2_accepts_iff w).2,
      (exampleAlt_q3_q4_accepts_iff w).1, (exampleAlt_q3_q4_accepts_iff w).2]
    cases c with
    | false =>
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and, List.count_cons_self,
        List.count_cons_of_ne Bool.false_ne_true]
      omega
    | true =>
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and, List.count_cons_self,
        List.count_cons_of_ne Bool.false_ne_true.symm]
      omega

/-- Concrete positive and negative word witnesses on the determinized 5-state alternating
automaton: `"aa"` (`[false, false]`) and `"ab"` (`[false, true]`) are accepted, while `"a"`
(`[false]`) and `""` (`[]`) are rejected. -/
theorem exampleAltAutomaton_concrete_words :
    let beh := (mooreBeh (determinizeCoalg (distributiveLawOfAlgebra altBoolAlgebra Bool)
      exampleAltAutomaton)).f (altMonad.η.app (Fin 5) ⟨0, by omega⟩)
    beh [false, false] = true ∧ beh [false, true] = true ∧
      beh [false] = false ∧ beh [] = false := by
  intro beh
  have hiff := exampleAltAutomaton_determinize_accepts_iff
  refine ⟨(hiff [false, false]).mpr (by decide), (hiff [false, true]).mpr (by decide), ?_, ?_⟩
  · cases h : beh [false]
    · rfl
    · exact absurd ((hiff [false]).mp h) (by decide)
  · cases h : beh []
    · rfl
    · exact absurd ((hiff []).mp h) (by decide)

/-- Non-naturality of the naive cardinality-1 DNF-to-CNF transformation on `P P`
(Section 4.2): the family `S ↦ {V ⊆ ⋃₀ S | ∀ U ∈ S, (V ∩ U).ncard = 1}` fails naturality on
`f : Fin 3 → Fin 2` mapping `0 ↦ 0, 1 ↦ 0, 2 ↦ 1`. -/
theorem naive_card_one_not_natural :
    let naive (X : Type) (S : Set (Set X)) : Set (Set X) :=
      {V : Set X | V ⊆ ⋃₀ S ∧ ∀ U ∈ S, (V ∩ U).ncard = 1}
    let f : Fin 3 → Fin 2 := fun i ↦ if i.val = 2 then 1 else 0
    ∃ S : Set (Set (Fin 3)),
      (Set.image f) '' naive (Fin 3) S ≠ naive (Fin 2) ((Set.image f) '' S) := by
  intro naive f
  let S : Set (Set (Fin 3)) := {{0, 2}, {1}}
  refine ⟨S, fun heq ↦ ?_⟩
  have hmemL : ({0, 1} : Set (Fin 2)) ∈ (Set.image f) '' naive (Fin 3) S := by
    refine ⟨{1, 2}, ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      rcases hx with rfl | rfl
      · exact ⟨{1}, Set.mem_insert_of_mem _ (Set.mem_singleton _), Set.mem_singleton _⟩
      · exact ⟨{0, 2}, Set.mem_insert _ _, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩
    · intro U hU
      rcases hU with rfl | rfl
      · have hinter : ({1, 2} : Set (Fin 3)) ∩ {0, 2} = {2} := by
          ext ⟨x, hx⟩
          match x with
          | 0 | 1 | 2 => simp
          | n + 3 => omega
        rw [hinter, Set.ncard_singleton]
      · have hinter : ({1, 2} : Set (Fin 3)) ∩ {1} = {1} := by
          ext ⟨x, hx⟩
          match x with
          | 0 | 1 | 2 => simp
          | n + 3 => omega
        rw [hinter, Set.ncard_singleton]
    · ext ⟨y, hy⟩
      match y with
      | 0 =>
        simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, f]
        exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨1, Or.inl rfl, rfl⟩⟩
      | 1 =>
        simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, f]
        exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨2, Or.inr rfl, rfl⟩⟩
      | n + 2 => omega
  have hmemR : ({0, 1} : Set (Fin 2)) ∈ naive (Fin 2) ((Set.image f) '' S) := heq ▸ hmemL
  have hU : ({0, 1} : Set (Fin 2)) ∈ (Set.image f) '' S := by
    refine ⟨{0, 2}, Set.mem_insert _ _, ?_⟩
    ext ⟨y, hy⟩
    match y with
    | 0 =>
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, f]
      exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨0, Or.inl rfl, rfl⟩⟩
    | 1 =>
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, f]
      exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨2, Or.inr rfl, rfl⟩⟩
    | n + 2 => omega
  have hcard : (({0, 1} : Set (Fin 2)) ∩ {0, 1}).ncard = 1 := hmemR.2 {0, 1} hU
  have htwo : (({0, 1} : Set (Fin 2)) ∩ {0, 1}).ncard = 2 := by
    rw [Set.inter_self, Set.ncard_pair (by decide : (0 : Fin 2) ≠ 1)]
  omega

/-- Non-degenerate intended-domain witness for `dnUpDistributiveLaw` on the non-discrete poset
`Bool` (`false < true`): `λ_Bool` maps a nontrivial downset of upsets to a nontrivial upset of
downsets. -/
theorem dnUpDistLawApp_bool_nontrivial :
    let S : LowerSet (UpperSet Bool) := LowerSet.Iic (UpperSet.Ici true)
    LowerSet.Iic true ∈ dnUpDistLawApp (PartOrd.of Bool) S ∧
      LowerSet.Iic false ∉ dnUpDistLawApp (PartOrd.of Bool) S := by
  intro S
  constructor
  · intro s hs
    have htrue : true ∈ s := (UpperSet.coe_subset_coe.mpr (LowerSet.mem_Iic_iff.mp hs))
      (UpperSet.mem_Ici_iff.mpr le_rfl)
    exact ⟨true, htrue, LowerSet.mem_Iic_iff.mpr le_rfl⟩
  · intro h
    rcases h (UpperSet.Ici true) (LowerSet.mem_Iic_iff.mpr le_rfl) with ⟨b, hb1, hb2⟩
    have h1 : true ≤ b := UpperSet.mem_Ici_iff.mp hb1
    have h2 : b ≤ false := LowerSet.mem_Iic_iff.mp hb2
    exact absurd (h1.trans h2) (by decide)

end ConcreteWitnesses

end Papers.arxiv_1804_02546
