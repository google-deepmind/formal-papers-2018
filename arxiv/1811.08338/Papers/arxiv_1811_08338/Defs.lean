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

public import PaperLib.CategoryTheory.Monoidal.CopyDiscardUniform.FreeCDU
public import PaperLib.Probability.Kernel.FiniteStoch.Basic
public import PaperLib.Probability.GraphicalModel.BayesianNetwork

/-!
# Core Definitions for Functorial Bayesian Networks (`arXiv:1811.08338v1`, Sections 2–3)

Foundational definitions and Section 2–3 recap bridges for Bart Jacobs, Aleks Kissinger, and
Fabio Zanasi, *"Causal Inference by String Diagram Surgery"* (`arXiv:1811.08338v1`), formalized on
`PaperLib`'s canonical `CDUCategory`, `FreeCDU`, `FinStoch`, and `IsCondProbTableFamily`
infrastructure under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1811_08338.FinStoch.eq_counit_of_to_unit`,
  `Papers.arxiv_1811_08338.FinStoch.stoch_cdu_entries`,
  `Papers.arxiv_1811_08338.FinStoch.stoch_is_cdu`: `FinStoch` CDU entrywise formulas and CDU
  category axioms.
- `Papers.arxiv_1811_08338.OrderedDAG`, `Papers.arxiv_1811_08338.OrderedDAG.ofLinearOrder`:
  directed acyclic graphs with duplicate-free ordered parent lists matching `digraph.Adj · v`.
- `Papers.arxiv_1811_08338.wordFM`, `Papers.arxiv_1811_08338.wordEval`,
  `Papers.arxiv_1811_08338.wordTuple`, `Papers.arxiv_1811_08338.evalParentTuple`,
  `Papers.arxiv_1811_08338.parentTupleEquiv`: tensor words and parent configuration tuples.
- `Papers.arxiv_1811_08338.dagSig`, `Papers.arxiv_1811_08338.Syn`,
  `Papers.arxiv_1811_08338.synOf`, `Papers.arxiv_1811_08338.BN`: tensor signature, free CDU
  syntactic category, and Bayesian network functor category.
- `Papers.arxiv_1811_08338.FiniteBayesianNetwork`,
  `Papers.arxiv_1811_08338.FiniteBayesianNetwork.toCPT`,
  `Papers.arxiv_1811_08338.FiniteBayesianNetwork.toIsCondProbTableFamily`,
  `Papers.arxiv_1811_08338.FiniteBayesianNetwork.toCDUFunctor`,
  `Papers.arxiv_1811_08338.FiniteBayesianNetwork.toCDUFunctorCat`,
  `Papers.arxiv_1811_08338.IsStrictMonoidal`: concrete Bayesian networks, CPT bridge, strict
  CDU interpretation functor, and strict monoidal characterization.

## Source correspondence

`causal-strings.tex` (`arXiv:1811.08338v1`):
- Section 2 (Eqs. (1)–(3), Definition 2.1, Lemma 2.2): `FinStoch.stoch_cdu_entries`,
  `FinStoch.stoch_is_cdu`, `FinStoch.eq_counit_of_to_unit`, `FinStoch.tensor_state_val`,
  `FinStoch.comp_state_val`, `FinStoch.state_copy_tensor_val`.
- Section 3: `OrderedDAG`, `dagSig`, `Syn`, `BN`, `FiniteBayesianNetwork`,
  `FiniteBayesianNetwork.toCDUFunctorCat`, `IsStrictMonoidal`.
-/

public section

universe u w u' v'

namespace Papers.arxiv_1811_08338

open CategoryTheory MonoidalCategory BraidedCategory ComonObj CopyDiscardCategory
open ProbabilityTheory
open scoped NNReal BigOperators

/-! ### 1. Section 2 Recap Bridges for `FinStoch` -/

section StochRecap

/-- The tensor unit `𝟙_ FinStoch` is terminal: every morphism `X ⟶ 𝟙_ FinStoch` equals the
discard morphism `ε[X]`. -/
theorem FinStoch.eq_counit_of_to_unit {X : FinStoch.{w}} (f : X ⟶ 𝟙_ FinStoch.{w}) :
    f = ε[X] := by
  have h := MarkovCategory.discard_natural f
  rwa [CopyDiscardCategory.discard_unit, Category.comp_id] at h

/-- Explicit matrix entries of the copy, discard, and uniform morphisms in `FinStoch`:
`(Δ[A])_i^{jk} = δ_i^j δ_i^k`, `(ε[A])_i = 1`, and `(uniform A)^i = 1 / |A|`. -/
theorem FinStoch.stoch_cdu_entries (A : FinStoch.{w}) :
    (∀ (j k i : A),
      (Δ[A] : A ⟶ A ⊗ A).toMat.val (j, k) i = (if i = j then 1 else 0) * (if i = k then 1 else 0)) ∧
    (∀ (i : A) (u : ↥(𝟙_ FinStoch.{w})),
      (ε[A] : A ⟶ 𝟙_ FinStoch.{w}).toMat.val u i = 1) ∧
    (∀ (i : A) (u : ↥(𝟙_ FinStoch.{w})),
      (CDUCategory.uniform A : 𝟙_ FinStoch.{w} ⟶ A).toMat.val i u = (Fintype.card A : ℝ≥0)⁻¹) := by
  refine ⟨fun j k i ↦ ?_, fun i u ↦ ?_, fun i u ↦ ?_⟩
  · rw [FinStoch.comul_toMat, MatNNReal.comul_val]
    by_cases hij : i = j <;> by_cases hik : i = k <;> simp [hij, hik]
  · rw [FinStoch.counit_toMat, MatNNReal.counit_val]
  · rw [FinStoch.uniform_toMat, MatNNReal.uniform_val]

/-- `FinStoch` satisfies all CDU category axioms (coassociativity, counit, cocommutativity, and
causal unit) under its canonical copy, discard, and uniform structure. -/
theorem FinStoch.stoch_is_cdu (A : FinStoch.{w}) :
    (Δ[A] ≫ (Δ[A] ▷ A) ≫ (α_ A A A).hom = Δ[A] ≫ (A ◁ Δ[A])) ∧
    (Δ[A] ≫ (A ◁ ε[A]) = (ρ_ A).inv) ∧
    (Δ[A] ≫ (β_ A A).hom = Δ[A]) ∧
    (CDUCategory.uniform A ≫ ε[A] = 𝟙 (𝟙_ FinStoch.{w})) :=
  ⟨(ComonObj.comul_assoc A).symm, ComonObj.comul_counit A, IsCommComonObj.comul_comm A,
    CDUCategory.uniform_discard A⟩

/-- Entrywise formula for a product state `p ⊗ₘ q` in `FinStoch` (reusing `λ_`). -/
theorem FinStoch.tensor_state_val {A B : FinStoch.{w}} (p : 𝟙_ FinStoch.{w} ⟶ A)
    (q : 𝟙_ FinStoch.{w} ⟶ B) (a : A) (b : B) :
    ((λ_ (𝟙_ FinStoch.{w})).inv ≫ (p ⊗ₘ q)).toMat.val (a, b) PUnit.unit =
      p.toMat.val a PUnit.unit * q.toMat.val b PUnit.unit := by
  rw [FinStoch.comp_toMat, MatNNReal.comp_val, FinStoch.tensorHom_toMat,
    FinStoch.leftUnitor_inv_toMat]
  change ∑ j : ↥(𝟙_ MatNNReal.{w} ⊗ 𝟙_ MatNNReal.{w}),
    (p.toMat ⊗ₘ q.toMat).val (a, b) j *
      ((λ_ (𝟙_ MatNNReal.{w})).inv).val j PUnit.unit = _
  rw [MatNNReal.sum_tensor, MatNNReal.sum_punit, MatNNReal.sum_punit]
  simp

/-- Entrywise formula for sequential composition of a state `p : 𝟙_ FinStoch ⟶ A` with a channel
`f : A ⟶ B` in `FinStoch` (marginalization over `A`). -/
theorem FinStoch.comp_state_val {A B : FinStoch.{w}} (p : 𝟙_ FinStoch.{w} ⟶ A)
    (f : A ⟶ B) (b : B) :
    (p ≫ f).toMat.val b PUnit.unit = ∑ a : A, f.toMat.val b a * p.toMat.val a PUnit.unit :=
  FinStoch.comp_val p f b PUnit.unit

/-- Entrywise formula for a copy-then-channel state `q ≫ Δ[A] ≫ (𝟙 A ⊗ₘ c)` in `FinStoch`. -/
theorem FinStoch.state_copy_tensor_val {A B : FinStoch.{w}} (q : 𝟙_ FinStoch.{w} ⟶ A)
    (c : A ⟶ B) (a : A) (b : B) :
    (q ≫ Δ[A] ≫ (𝟙 A ⊗ₘ c)).toMat.val (a, b) PUnit.unit =
      q.toMat.val a PUnit.unit * c.toMat.val b a := by
  have hc : ∀ a' : A, (Δ[A] ≫ (𝟙 A ⊗ₘ c)).toMat.val (a, b) a' =
      if a' = a then c.toMat.val b a else 0 := by
    intro a'
    rw [FinStoch.comp_toMat, FinStoch.comul_toMat, FinStoch.tensorHom_toMat, FinStoch.id_toMat,
      MatNNReal.comp_val]
    change ∑ p : ↥(A.toMatNNRealObj ⊗ A.toMatNNRealObj),
      (𝟙 A.toMatNNRealObj ⊗ₘ c.toMat).val (a, b) p * Δ[A.toMatNNRealObj].val p a' = _
    rw [MatNNReal.sum_tensor]
    simp [ite_and, mul_ite, eq_comm]
    by_cases h : a = a' <;> simp [h]
  rw [FinStoch.comp_val]
  have hsum : ∀ a' : A, (Δ[A] ≫ (𝟙 A ⊗ₘ c)).toMat.val (a, b) a' * q.toMat.val a' PUnit.unit =
      (if a' = a then c.toMat.val b a else 0) * q.toMat.val a' PUnit.unit :=
    fun a' ↦ congrArg (· * q.toMat.val a' PUnit.unit) (hc a')
  simp_rw [hsum]
  simp [mul_comm]

end StochRecap

/-! ### 2. Ordered DAGs and Tensor Words -/

/-- A directed acyclic graph on vertex type `V` equipped with duplicate-free ordered parent lists
`parents v` matching incoming edges `digraph.Adj w v`. -/
structure OrderedDAG (V : Type u) : Type u where
  /-- Underlying directed graph. -/
  digraph : Digraph V
  /-- Acyclicity of the underlying directed graph. -/
  acyclic : digraph.IsAcyclic
  /-- Ordered list of parents of each vertex. -/
  parents : V → List V
  /-- Parent lists contain no duplicate vertices. -/
  parents_nodup : ∀ v : V, (parents v).Nodup
  /-- Membership in `parents v` characterizes incoming arcs `w → v`. -/
  mem_parents_iff : ∀ v w : V, w ∈ parents v ↔ digraph.Adj w v

namespace OrderedDAG

variable {V : Type u}

/-- Membership in `G.parents v` is equivalent to membership in `G.digraph.inNeighborSet v`. -/
theorem mem_parents_iff_mem_inNeighborSet (G : OrderedDAG V) (v w : V) :
    w ∈ G.parents v ↔ w ∈ G.digraph.inNeighborSet v :=
  (G.mem_parents_iff v w).trans Digraph.mem_inNeighborSet_iff.symm

/-- No vertex belongs to its own parent list in an `OrderedDAG`. -/
theorem not_mem_parents_self (G : OrderedDAG V) (v : V) : v ∉ G.parents v := by
  rw [G.mem_parents_iff]
  exact G.acyclic.isLoopless.not_adj_self v

/-- Construct an `OrderedDAG` from a finite acyclic digraph by sorting each vertex's parent set
according to a given linear order on `V`. -/
noncomputable def ofLinearOrder [Fintype V] [LinearOrder V]
    (D : Digraph V) (hD : D.IsAcyclic) : OrderedDAG V := by
  classical
  exact
    { digraph := D
      acyclic := hD
      parents := fun v ↦ (Finset.univ.filter fun w ↦ D.Adj w v).sort (· ≤ ·)
      parents_nodup := fun v ↦ Finset.sort_nodup _ _
      mem_parents_iff := fun v w ↦ by simp [Finset.mem_sort] }

@[simp]
theorem ofLinearOrder_digraph [Fintype V] [LinearOrder V]
    (D : Digraph V) (hD : D.IsAcyclic) :
    (ofLinearOrder D hD).digraph = D := by
  classical
  rfl

end OrderedDAG

section Words

variable {V : Type u}

/-- Formal right-nested tensor word in `FreeMonoidalCategory V` associated to a list of vertices,
avoiding trailing units on singletons (`[v] ↦ .of v`). -/
@[expose] def wordFM : List V → FreeMonoidalCategory V
  | [] => .unit
  | [v] => .of v
  | v :: w :: l => .tensor (.of v) (wordFM (w :: l))

@[simp] theorem wordFM_nil : wordFM ([] : List V) = .unit := rfl
@[simp] theorem wordFM_singleton (v : V) : wordFM [v] = .of v := rfl
@[simp] theorem wordFM_cons_cons (v w : V) (l : List V) :
    wordFM (v :: w :: l) = .tensor (.of v) (wordFM (w :: l)) := rfl

/-- Right-nested tensor product of object images `fo : V → D` along a list of vertices in any
monoidal category `D`, avoiding trailing units on singletons. -/
@[expose] def wordEval {D : Type u'} [Category.{v'} D] [MonoidalCategory.{v'} D]
    (fo : V → D) : List V → D
  | [] => 𝟙_ D
  | [v] => fo v
  | v :: w :: l => fo v ⊗ wordEval fo (w :: l)

@[simp] theorem wordEval_nil {D : Type u'} [Category.{v'} D] [MonoidalCategory.{v'} D]
    (fo : V → D) : wordEval fo ([] : List V) = 𝟙_ D := rfl

@[simp] theorem wordEval_singleton {D : Type u'} [Category.{v'} D] [MonoidalCategory.{v'} D]
    (fo : V → D) (v : V) : wordEval fo [v] = fo v := rfl

@[simp] theorem wordEval_cons_cons {D : Type u'} [Category.{v'} D] [MonoidalCategory.{v'} D]
    (fo : V → D) (v w : V) (l : List V) :
    wordEval fo (v :: w :: l) = fo v ⊗ wordEval fo (w :: l) := rfl

/-- Projecting `wordFM l` along `fo` in `FreeMonoidalCategory` agrees with `wordEval fo l`. -/
theorem projectObj_wordFM {D : Type u'} [Category.{v'} D] [MonoidalCategory.{v'} D]
    (fo : V → D) (l : List V) :
    FreeMonoidalCategory.projectObj fo (wordFM l) = wordEval fo l := by
  match l with
  | [] => rfl
  | [v] => rfl
  | v :: w :: t => exact congrArg (fo v ⊗ ·) (projectObj_wordFM fo (w :: t))

/-- The `FinStoch` object associated to a vertex list `l` under object assignment `fo`. -/
abbrev wordFinStochObj (fo : V → FinStoch.{w}) (l : List V) : FinStoch.{w} :=
  wordEval fo l

/-- Assemble an element of `wordEval fo l` from values assigned to each member of `l`. -/
@[expose] def wordTupleOfMem (fo : V → FinStoch.{w}) :
    ∀ l : List V, (∀ w : V, w ∈ l → fo w) → ↥(wordEval fo l)
  | [], _ => PUnit.unit
  | [v], u => u v (by simp)
  | v :: r :: t, u =>
    (u v (by simp), wordTupleOfMem fo (r :: t) (fun w hw ↦ u w (by simp [hw])))

@[simp] lemma wordTupleOfMem_nil (fo : V → FinStoch.{w}) (u : ∀ w : V, w ∈ ([] : List V) → fo w) :
    wordTupleOfMem fo [] u = PUnit.unit := rfl

@[simp] lemma wordTupleOfMem_singleton (fo : V → FinStoch.{w}) (v : V)
    (u : ∀ w : V, w ∈ [v] → fo w) : wordTupleOfMem fo [v] u = u v (by simp) := rfl

@[simp] lemma wordTupleOfMem_cons_cons (fo : V → FinStoch.{w}) (v r : V) (t : List V)
    (u : ∀ w : V, w ∈ v :: r :: t → fo w) :
    wordTupleOfMem fo (v :: r :: t) u =
      (u v (by simp), wordTupleOfMem fo (r :: t) (fun w hw ↦ u w (by simp [hw]))) := rfl

/-- Assemble an element of `wordEval fo l` from a full vertex configuration `x : ∀ v, fo v`. -/
@[expose] def wordTuple (fo : V → FinStoch.{w}) (x : ∀ v : V, fo v) (l : List V) :
    ↥(wordEval fo l) :=
  wordTupleOfMem fo l (fun w _ ↦ x w)

lemma wordTuple_def (fo : V → FinStoch.{w}) (x : ∀ v : V, fo v) (l : List V) :
    wordTuple fo x l = wordTupleOfMem fo l (fun w _ ↦ x w) := rfl

@[simp] lemma wordTuple_nil (fo : V → FinStoch.{w}) (x : ∀ v : V, fo v) :
    wordTuple fo x [] = PUnit.unit := rfl

@[simp] lemma wordTuple_singleton (fo : V → FinStoch.{w}) (x : ∀ v : V, fo v) (v : V) :
    wordTuple fo x [v] = x v := rfl

@[simp] lemma wordTuple_cons_cons (fo : V → FinStoch.{w}) (x : ∀ v : V, fo v)
    (v r : V) (t : List V) :
    wordTuple fo x (v :: r :: t) = (x v, wordTuple fo x (r :: t)) := rfl

/-- Convert an assignment on `G.digraph.inNeighborSet v` into a tuple in
`wordEval fo (G.parents v)`. -/
@[expose] def evalParentTuple (G : OrderedDAG V) (fo : V → FinStoch.{w}) (v : V)
    (u : ∀ w : G.digraph.inNeighborSet v, fo w.1) : ↥(wordEval fo (G.parents v)) :=
  wordTupleOfMem fo (G.parents v)
    (fun w hw ↦ u ⟨w, (G.mem_parents_iff_mem_inNeighborSet v w).mp hw⟩)

lemma evalParentTuple_def (G : OrderedDAG V) (fo : V → FinStoch.{w}) (v : V)
    (u : ∀ w : G.digraph.inNeighborSet v, fo w.1) :
    evalParentTuple G fo v u =
      wordTupleOfMem fo (G.parents v)
        (fun w hw ↦ u ⟨w, (G.mem_parents_iff_mem_inNeighborSet v w).mp hw⟩) := rfl

@[simp] theorem evalParentTuple_restrict (G : OrderedDAG V) (fo : V → FinStoch.{w}) (v : V)
    (x : ∀ w : V, fo w) :
    evalParentTuple G fo v (fun w ↦ x w.1) = wordTuple fo x (G.parents v) := rfl

/-- Look up the coordinate corresponding to `w ∈ l` from an element of `wordEval fo l`. -/
noncomputable def wordFinStochLookup (fo : V → FinStoch.{w}) :
    ∀ l : List V, ↥(wordEval fo l) → ∀ w : {w : V // w ∈ l}, fo w.1
  | [], _, ⟨_, hw⟩ => absurd hw List.not_mem_nil
  | [v], x, ⟨w, hw⟩ => by
    obtain rfl : w = v := by simpa using hw
    exact x
  | v :: r :: t, x, ⟨w, hw⟩ => by
    classical
    exact if h : w = v then h ▸ x.1
      else wordFinStochLookup fo (r :: t) x.2 ⟨w, (List.mem_cons.mp hw).resolve_left h⟩

theorem wordFinStochLookup_wordTupleOfMem (fo : V → FinStoch.{w}) :
    ∀ (l : List V) (_hnd : l.Nodup) (u : ∀ w : V, w ∈ l → fo w) (w : {w : V // w ∈ l}),
      wordFinStochLookup fo l (wordTupleOfMem fo l u) w = u w.1 w.2
  | [], _, _, ⟨_, hw⟩ => absurd hw List.not_mem_nil
  | [v], _, u, ⟨w, hw⟩ => by
    simp only [List.mem_singleton] at hw
    subst hw
    rfl
  | v :: r :: t, hnd, u, ⟨w, hw⟩ => by
    classical
    rw [List.nodup_cons] at hnd
    simp only [wordTupleOfMem_cons_cons, wordFinStochLookup]
    split_ifs with h
    · subst h; rfl
    · exact wordFinStochLookup_wordTupleOfMem fo (r :: t) hnd.2
        (fun z hz ↦ u z (by simp [hz])) ⟨w, (List.mem_cons.mp hw).resolve_left h⟩

theorem wordTupleOfMem_wordFinStochLookup (fo : V → FinStoch.{w}) :
    ∀ (l : List V) (_hnd : l.Nodup) (x : ↥(wordEval fo l)),
      wordTupleOfMem fo l (fun w hw ↦ wordFinStochLookup fo l x ⟨w, hw⟩) = x
  | [], _, x => by
    rcases x with ⟨⟩
    rfl
  | [v], _, x => rfl
  | v :: r :: t, hnd, (x₁, x₂) => by
    classical
    rw [List.nodup_cons] at hnd
    simp only [wordTupleOfMem_cons_cons]
    refine Prod.ext (by simp [wordFinStochLookup]) ?_
    have hfun :
        (fun w hw ↦
          wordFinStochLookup fo (v :: r :: t) (x₁, x₂) ⟨w, List.mem_cons_of_mem v hw⟩) =
        (fun w hw ↦ wordFinStochLookup fo (r :: t) x₂ ⟨w, hw⟩) := by
      funext w hw
      have hne : w ≠ v := fun heq ↦ hnd.1 (heq ▸ hw)
      simp [wordFinStochLookup, hne]
    exact (congrArg (wordTupleOfMem fo (r :: t)) hfun).trans
      (wordTupleOfMem_wordFinStochLookup fo (r :: t) hnd.2 x₂)

/-- For a duplicate-free vertex list `l`, `wordEval fo l` is canonically equivalent to dependent
tuples indexed by `{w // w ∈ l}`. -/
@[expose] noncomputable def wordFinStochEquiv (fo : V → FinStoch.{w}) (l : List V)
    (hnd : l.Nodup) : ↥(wordEval fo l) ≃ (∀ w : {w : V // w ∈ l}, fo w.1) where
  toFun := wordFinStochLookup fo l
  invFun u := wordTupleOfMem fo l (fun w hw ↦ u ⟨w, hw⟩)
  left_inv := wordTupleOfMem_wordFinStochLookup fo l hnd
  right_inv u := funext (wordFinStochLookup_wordTupleOfMem fo l hnd (fun w hw ↦ u ⟨w, hw⟩))

/-- Canonical equivalence between `↥(wordEval fo (G.parents v))` and parent configurations
`∀ w : G.digraph.inNeighborSet v, fo w.1`. -/
@[expose] noncomputable def parentTupleEquiv (G : OrderedDAG V) (fo : V → FinStoch.{w})
    (v : V) : ↥(wordEval fo (G.parents v)) ≃ (∀ w : G.digraph.inNeighborSet v, fo w.1) :=
  (wordFinStochEquiv fo (G.parents v) (G.parents_nodup v)).trans
    { toFun := fun u w ↦ u ⟨w.1, (G.mem_parents_iff_mem_inNeighborSet v w.1).mpr w.2⟩
      invFun := fun u w ↦ u ⟨w.1, (G.mem_parents_iff_mem_inNeighborSet v w.1).mp w.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

@[simp] theorem parentTupleEquiv_symm_apply (G : OrderedDAG V) (fo : V → FinStoch.{w}) (v : V)
    (u : ∀ w : G.digraph.inNeighborSet v, fo w.1) :
    (parentTupleEquiv G fo v).symm u = evalParentTuple G fo v u := rfl

end Words

/-! ### 3. Syntactic Category `Syn G`, `FiniteBayesianNetwork`, and Strictness -/

section CategoricalBN

variable {V : Type u}

/-- The tensor signature associated to an ordered DAG `G`: generating objects are vertices `V`,
and each vertex `v` labels a generating morphism `wordFM (G.parents v) ⟶ .of v`. -/
@[expose] def dagSig (G : OrderedDAG V) : TauCeti.TensorSignature.{u, u} where
  Obj := V
  Coupon := V
  src v := wordFM (G.parents v)
  tgt v := FreeMonoidalCategory.of v

/-- The syntactic free CDU category `Syn G := FreeCDU (dagSig G)` of an ordered DAG `G`. -/
abbrev Syn (G : OrderedDAG V) : Type u := FreeCDU (dagSig G)

/-- Vertex inclusion `V → Syn G` typed directly over `V`. -/
@[expose] def synOf (G : OrderedDAG V) (v : V) : Syn G :=
  FreeCDU.of (S := dagSig G) v

lemma synOf_def (G : OrderedDAG V) : synOf G = fun v : V ↦ FreeCDU.of (S := dagSig G) v := rfl

lemma synOf_apply (G : OrderedDAG V) (v : V) : synOf G v = FreeCDU.of (S := dagSig G) v := rfl

/-- The category `BN G := CDUFunctorCat (Syn G) FinStoch` of `G`-based Bayesian networks. -/
abbrev BN (G : OrderedDAG V) : Type (max u (w + 1)) :=
  CDUFunctorCat (Syn G) FinStoch.{w}

/-- A concrete finite Bayesian network over an ordered DAG `G` consists of a finite nonempty
state space `stateSpace v` in `FinStoch` and a stochastic matrix (CPT)
`cpt v : wordEval stateSpace (G.parents v) ⟶ stateSpace v` for every vertex `v : V`. -/
@[ext]
structure FiniteBayesianNetwork (G : OrderedDAG V) : Type (max u (w + 1)) where
  /-- State space assigned to each node `v : V`. -/
  stateSpace : V → FinStoch.{w}
  /-- Conditional probability table `P(v | Pa(v))` for each node `v : V`. -/
  cpt : ∀ v : V, wordEval stateSpace (G.parents v) ⟶ stateSpace v

namespace FiniteBayesianNetwork

variable {G : OrderedDAG V}

/-- Real-valued conditional probability table family extracted from a `FiniteBayesianNetwork`. -/
@[expose] def toCPT (bn : FiniteBayesianNetwork.{u, w} G) :
    ∀ v : V, (∀ w : G.digraph.inNeighborSet v, (bn.stateSpace w.1).toType) →
      (bn.stateSpace v).toType → ℝ :=
  fun v u a ↦ ((bn.cpt v).toMat.val a (evalParentTuple G bn.stateSpace v u) : ℝ)

lemma toCPT_apply (bn : FiniteBayesianNetwork.{u, w} G) (v : V)
    (u : ∀ w : G.digraph.inNeighborSet v, (bn.stateSpace w.1).toType)
    (a : (bn.stateSpace v).toType) :
    bn.toCPT v u a = ((bn.cpt v).toMat.val a (evalParentTuple G bn.stateSpace v u) : ℝ) := rfl

/-- Every `FiniteBayesianNetwork G` gives a valid `ProbabilityTheory.IsCondProbTableFamily` on
`G.digraph`. -/
theorem toIsCondProbTableFamily (bn : FiniteBayesianNetwork.{u, w} G) :
    IsCondProbTableFamily (α := fun v ↦ (bn.stateSpace v).toType) G.digraph bn.toCPT := by
  intro v u
  refine isProbDist_iff.mpr ⟨fun a ↦ NNReal.coe_nonneg _, ?_⟩
  have hsum : ∑ a : bn.stateSpace v,
      ((bn.cpt v).toMat.val a (evalParentTuple G bn.stateSpace v u) : ℝ) =
      (((∑ a : bn.stateSpace v,
        (bn.cpt v).toMat.val a (evalParentTuple G bn.stateSpace v u)) : ℝ≥0) : ℝ) := by
    norm_cast
  simpa [toCPT_apply] using hsum.trans (congrArg ((↑) : ℝ≥0 → ℝ)
    ((bn.cpt v).colSum_eq_one (evalParentTuple G bn.stateSpace v u)))

/-- The strict CDU functor `Syn G ⥤ FinStoch` induced by a `FiniteBayesianNetwork G`. -/
@[expose] noncomputable def toCDUFunctor (bn : FiniteBayesianNetwork.{u, w} G) :
    Syn G ⥤ FinStoch.{w} :=
  FreeCDU.lift (S := dagSig G) bn.stateSpace
    fun v ↦ eqToHom (projectObj_wordFM bn.stateSpace (G.parents v)) ≫ bn.cpt v

noncomputable instance instCDUFunctorToCDUFunctor (bn : FiniteBayesianNetwork.{u, w} G) :
    CDUFunctor bn.toCDUFunctor :=
  FreeCDU.instCDUFunctorLift _ _

/-- Bundled object in `BN G` associated to a `FiniteBayesianNetwork G`. -/
@[expose] noncomputable def toCDUFunctorCat (bn : FiniteBayesianNetwork.{u, w} G) :
    BN.{u, w} G :=
  CDUFunctorCat.of bn.toCDUFunctor

@[simp] theorem toCDUFunctor_obj_of (bn : FiniteBayesianNetwork.{u, w} G) (v : V) :
    bn.toCDUFunctor.obj (FreeCDU.of (S := dagSig G) v) = bn.stateSpace v := rfl

@[simp] theorem toCDUFunctor_obj_synOf (bn : FiniteBayesianNetwork.{u, w} G) (v : V) :
    bn.toCDUFunctor.obj (synOf G v) = bn.stateSpace v := rfl

@[simp] theorem toCDUFunctorCat_obj_of (bn : FiniteBayesianNetwork.{u, w} G) (v : V) :
    bn.toCDUFunctorCat.obj (FreeCDU.of (S := dagSig G) v) = bn.stateSpace v := rfl

/-- Evaluation of `bn.toCDUFunctor` on `wordEval (synOf G) l` equals `wordEval bn.stateSpace l`. -/
theorem toCDUFunctor_obj_wordEval (bn : FiniteBayesianNetwork.{u, w} G) (l : List V) :
    bn.toCDUFunctor.obj (wordEval (synOf G) l) = wordEval bn.stateSpace l := by
  match l with
  | [] => rfl
  | [_] => rfl
  | v :: r :: t =>
    exact congrArg (bn.stateSpace v ⊗ ·) (toCDUFunctor_obj_wordEval bn (r :: t))

@[simp] theorem toCDUFunctor_map_coupon (bn : FiniteBayesianNetwork.{u, w} G) (v : V) :
    bn.toCDUFunctor.map (FreeCDU.coupon (S := dagSig G) v) =
      eqToHom (projectObj_wordFM bn.stateSpace (G.parents v)) ≫ bn.cpt v :=
  FreeCDU.lift_map_coupon (S := dagSig G) bn.stateSpace
    (fun w ↦ eqToHom (projectObj_wordFM bn.stateSpace (G.parents w)) ≫ bn.cpt w) v

@[simp] lemma toCDUFunctor_ε (bn : FiniteBayesianNetwork.{u, w} G) :
    Functor.LaxMonoidal.ε bn.toCDUFunctor = 𝟙 _ := FreeCDU.lift_ε (S := dagSig G) bn.stateSpace _

@[simp] lemma toCDUFunctor_η (bn : FiniteBayesianNetwork.{u, w} G) :
    Functor.OplaxMonoidal.η bn.toCDUFunctor = 𝟙 _ := FreeCDU.lift_η (S := dagSig G) bn.stateSpace _

@[simp] lemma toCDUFunctor_μ (bn : FiniteBayesianNetwork.{u, w} G) (X Y : Syn G) :
    Functor.LaxMonoidal.μ bn.toCDUFunctor X Y = 𝟙 _ :=
  FreeCDU.lift_μ (S := dagSig G) bn.stateSpace _ X Y

@[simp] lemma toCDUFunctor_δ (bn : FiniteBayesianNetwork.{u, w} G) (X Y : Syn G) :
    Functor.OplaxMonoidal.δ bn.toCDUFunctor X Y = 𝟙 _ :=
  FreeCDU.lift_δ (S := dagSig G) bn.stateSpace _ X Y

end FiniteBayesianNetwork

/-- Predicate characterizing strict monoidal functors (preserving `𝟙_` and `⊗` strictly on
objects and with `ε`/`μ` equal to `eqToHom`). -/
structure IsStrictMonoidal {C : Type u'} {D : Type*} [Category.{v'} C] [Category D]
    [MonoidalCategory.{v'} C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] : Prop where
  /-- Strict preservation of the tensor unit. -/
  obj_unit : F.obj (𝟙_ C) = 𝟙_ D
  /-- Strict preservation of tensor products of objects. -/
  obj_tensor (X Y : C) : F.obj (X ⊗ Y) = F.obj X ⊗ F.obj Y
  /-- Unit comparison equals `eqToHom`. -/
  ε_eq : Functor.LaxMonoidal.ε F = eqToHom obj_unit.symm
  /-- Tensorator equals `eqToHom`. -/
  μ_eq (X Y : C) : Functor.LaxMonoidal.μ F X Y = eqToHom (obj_tensor X Y).symm

theorem IsStrictMonoidal.η_eq {C : Type u'} {D : Type*} [Category.{v'} C] [Category D]
    [MonoidalCategory.{v'} C] [MonoidalCategory D] {F : C ⥤ D} [F.Monoidal]
    (hF : IsStrictMonoidal F) : Functor.OplaxMonoidal.η F = eqToHom hF.obj_unit := by
  have h := Functor.Monoidal.ε_η F
  rw [hF.ε_eq] at h
  simpa [Category.assoc] using congrArg (eqToHom hF.obj_unit ≫ ·) h

theorem IsStrictMonoidal.δ_eq {C : Type u'} {D : Type*} [Category.{v'} C] [Category D]
    [MonoidalCategory.{v'} C] [MonoidalCategory D] {F : C ⥤ D} [F.Monoidal]
    (hF : IsStrictMonoidal F) (X Y : C) :
    Functor.OplaxMonoidal.δ F X Y = eqToHom (hF.obj_tensor X Y) := by
  have h := Functor.Monoidal.μ_δ F X Y
  rw [hF.μ_eq X Y] at h
  simpa [Category.assoc] using congrArg (eqToHom (hF.obj_tensor X Y) ≫ ·) h

theorem isStrictMonoidal_toCDUFunctor {G : OrderedDAG V}
    (bn : FiniteBayesianNetwork.{u, w} G) :
    IsStrictMonoidal bn.toCDUFunctor where
  obj_unit := rfl
  obj_tensor _ _ := rfl
  ε_eq := bn.toCDUFunctor_ε.trans rfl
  μ_eq X Y := (bn.toCDUFunctor_μ X Y).trans rfl

end CategoricalBN

end Papers.arxiv_1811_08338
