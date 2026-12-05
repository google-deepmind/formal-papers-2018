module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victoriia Korchemna, "Examples of defining
   groups by finite automata", arXiv:1811.02115v1, https://arxiv.org/abs/1811.02115v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTreeAut
public import PaperLib.GroupTheory.GroupAction.RootedTree.Basic
public import PaperLib.GroupTheory.GroupAction.RootedTree.Boundary
public import PaperLib.GroupTheory.GroupAction.RootedTree.SelfSimilar
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# Section 1: Rooted Word Trees, Restrictions, Automata, and Wreath Recursion

This module formalizes Section 1 ("Introduction and definitions") of Victoriia Korchemna,
*Examples of defining groups by finite automata* (`arXiv:1811.02115v1`), in Lean with standard
axioms on top of `PaperLib.GroupTheory.GroupAction.RootedTree`,
`PaperLib.Combinatorics.SimpleGraph.RootedTreeAut`, and
`TauCeti.GroupTheory.Perm.WreathProduct.Basic`:

1. **Rooted tree of finite words and its morphisms (`wordTreeGraph`, `isTree_wordTreeGraph`,
   `IsWordTreeEndo`, `wordTreeRootedAutMulEquiv`)**:
   The simple graph on finite words `List X` where `u` and `v` are adjacent iff one extends the
   other by a single right letter, proof that `wordTreeGraph X` is a tree with root `[]`, rooted
   word-tree endomorphisms preserving the root and parent-to-child edges, automatic root-fixing
   for bijective maps satisfying the literal edge-extension condition, equivalence with
   `IsTreeAutPerm`, and the canonical group isomorphism
   `SimpleGraph.RootedTreeAut (isTree_wordTreeGraph X) [] ≃* TreeAut X`.
2. **Vertex restrictions of endomorphisms (`endoRestrict`)**:
   Unique vertex restrictions `endoRestrict g v : List X → List X` characterized by
   `g (v ++ w) = g v ++ endoRestrict g v w`, closure of `IsWordTreeEndo` under restriction,
   iterated restriction along word concatenation, functional and diagrammatic composition cocycle
   identities, and agreement with `TreeAut.restrict` on automorphisms.
3. **Synchronous word automata, active states, and the adding machine (`WordAutomaton`,
   `IsTrivialState`, `IsActiveState`, `activeStateSet`, `addingMachineAutomaton`, `wordToNat`)**:
   Not-necessarily-invertible synchronous automata over `(Q, X)` with finite- and infinite-word
   transition and output extensions, characterization of statewise bijectivity via output
   bijectivity and canonical equivalence with `TreeAut.MealyAutomaton Q X`, invariance of the
   generated automaton group when restricting to active states, and the explicit 2-state binary
   adding machine realizing `TreeAut.Fin2.odometer`, generating an infinite cyclic group
   isomorphic to `Multiplicative ℤ`, and adding `1` modulo `2 ^ w.length` in little-endian binary.
4. **Indexed permutational wreath products and wreath recursion (`idxAction`,
   `diagrammaticPermWreathMk`, `wreathRecursionIso`, `diagrammaticWreathIso`,
   `wreathRecursionSystemEquivMealy`)**:
   Indexed multiplication rules on `TauCeti.PermutationWreathProduct` in both functional and
   diagrammatic (`MulOpposite`) conventions, the explicit indexed wreath recursion isomorphisms
   `TreeAut X ≃* TauCeti.WreathProduct (TreeAut X) (Fin d)` and its diagrammatic counterpart, and
   the bijection between `n`-state wreath recursion systems and `TreeAut.MealyAutomaton (Fin n) X`
   together with unique existence of the induced `TreeAut X` state tuple.

## Main declarations

- `Papers.arxiv_1811_02115.wordTreeGraph`, `Papers.arxiv_1811_02115.isTree_wordTreeGraph`,
  `Papers.arxiv_1811_02115.IsWordTreeEndo`, `Papers.arxiv_1811_02115.IsEdgeExtensionMap`,
  `Papers.arxiv_1811_02115.Bijective.isWordTreeEndo_iff_isEdgeExtensionMap`,
  `Papers.arxiv_1811_02115.isWordTreeEndo_perm_iff_isTreeAutPerm`,
  `Papers.arxiv_1811_02115.wordTreeRootedHomEquiv`,
  `Papers.arxiv_1811_02115.wordTreeRootedAutMulEquiv`
- `Papers.arxiv_1811_02115.endoRestrict`,
  `Papers.arxiv_1811_02115.IsWordTreeEndo.apply_append`,
  `Papers.arxiv_1811_02115.IsWordTreeEndo.eq_endoRestrict_iff`,
  `Papers.arxiv_1811_02115.IsWordTreeEndo.endoRestrict_append`,
  `Papers.arxiv_1811_02115.IsWordTreeEndo.endoRestrict_comp`,
  `Papers.arxiv_1811_02115.IsWordTreeEndo.endoRestrict_diagrammaticComp`,
  `Papers.arxiv_1811_02115.endoRestrict_coe_treeAut`
- `Papers.arxiv_1811_02115.WordAutomaton`,
  `Papers.arxiv_1811_02115.WordAutomaton.forall_bijective_evalWord_iff`,
  `Papers.arxiv_1811_02115.invertibleWordAutomatonEquiv`,
  `Papers.arxiv_1811_02115.IsTrivialState`, `Papers.arxiv_1811_02115.IsActiveState`,
  `Papers.arxiv_1811_02115.activeStateSet`,
  `Papers.arxiv_1811_02115.closure_image_activeStateSet`,
  `Papers.arxiv_1811_02115.addingMachineAutomaton`,
  `Papers.arxiv_1811_02115.addingMachineAutomatonGroupMulEquivInt`,
  `Papers.arxiv_1811_02115.wordToNat`, `Papers.arxiv_1811_02115.wordToNatVectorEquiv`,
  `Papers.arxiv_1811_02115.wordToNat_odometer`, `Papers.arxiv_1811_02115.odometer_eq_wreathMk`
- `Papers.arxiv_1811_02115.idxAction`, `Papers.arxiv_1811_02115.indexedPermWreathMk`,
  `Papers.arxiv_1811_02115.diagrammaticPermWreathMk`,
  `Papers.arxiv_1811_02115.diagrammaticPermWreathMk_mul`,
  `Papers.arxiv_1811_02115.indexedWreathMk`, `Papers.arxiv_1811_02115.wreathRecursionIso`,
  `Papers.arxiv_1811_02115.diagrammaticTreeWreathMk`,
  `Papers.arxiv_1811_02115.diagrammaticWreathIso`,
  `Papers.arxiv_1811_02115.WreathRecursionSystem`,
  `Papers.arxiv_1811_02115.wreathRecursionSystemEquivMealy`,
  `Papers.arxiv_1811_02115.existsUnique_treeAut_of_wreathRecursionSystem`

## Source correspondence

- Section 1.1 ("Rooted tree of words and it's isomorphisms", lines 23–28):
  `wordTreeGraph`, `isTree_wordTreeGraph`, `wordTreeGraph_dist_nil`, `wordTreeGraph_isChild_iff`,
  `IsWordTreeEndo`, `IsEdgeExtensionMap`, `Bijective.isWordTreeEndo_iff_isEdgeExtensionMap`,
  `isWordTreeEndo_perm_iff_isTreeAutPerm`, `wordTreeRootedHomEquiv`, `wordTreeRootedAutMulEquiv`.
- Section 1.2 ("Restrictions", lines 29–35):
  `endoRestrict`, `IsWordTreeEndo.apply_append`, `IsWordTreeEndo.eq_endoRestrict_iff`,
  `IsWordTreeEndo.isWordTreeEndo_endoRestrict`, `IsWordTreeEndo.endoRestrict_append`,
  `IsWordTreeEndo.endoRestrict_comp`, `IsWordTreeEndo.endoRestrict_diagrammaticComp`,
  `endoRestrict_coe_treeAut`.
- Section 1.3 ("Automata", lines 36–61, and adding machine wreath recursion, lines 80–82):
  `WordAutomaton`, `WordAutomaton.stepWord`, `WordAutomaton.evalWord`,
  `WordAutomaton.stepInfWord`, `WordAutomaton.evalInfWord`,
  `WordAutomaton.forall_bijective_evalWord_iff`, `invertibleWordAutomatonEquiv`,
  `IsTrivialState`, `IsActiveState`, `activeStateSet`, `closure_image_activeStateSet`,
  `addingMachineAutomaton`, `toTreeAut_addingMachineAutomaton_false`,
  `toTreeAut_addingMachineAutomaton_true`, `activeStateSet_addingMachineAutomaton`,
  `automatonGroup_addingMachineAutomaton`, `addingMachineAutomatonGroupMulEquivInt`,
  `wordToNat`, `wordToNat_lt_two_pow_length`, `wordToNatVectorEquiv`, `wordToNat_odometer`,
  `odometer_eq_wreathMk`.
- Section 1.4 ("Permutational wreath products", lines 62–68):
  `idxAction`, `indexedPermWreathMk`, `indexedPermWreathMk_mul`, `diagrammaticPermWreathMk`,
  `diagrammaticPermWreathMk_mul`.
- Section 1.5 ("Wreath recursion", Proposition 1 and finite-state systems, lines 69–91):
  `indexedWreathMk`, `wreathRecursionIso`, `diagrammaticTreeWreathMk`, `diagrammaticWreathIso`,
  `WreathRecursionSystem`, `wreathRecursionSystemEquivMealy`,
  `existsUnique_treeAut_of_wreathRecursionSystem`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1811_02115

/-! ### 1. Rooted Tree of Finite Words and Its Isomorphisms -/

section WordTree

variable {X : Type*}

private theorem append_singleton_inj {u₁ u₂ : List X} {x₁ x₂ : X}
    (h : u₁ ++ [x₁] = u₂ ++ [x₂]) : u₁ = u₂ ∧ x₁ = x₂ := by
  have hl : u₁.length = u₂.length := by simpa using congrArg List.length h
  obtain ⟨hu, hx⟩ := List.append_inj h hl
  exact ⟨hu, List.singleton_inj.mp hx⟩

/-- Simple graph on finite words `List X` in which two words are adjacent iff one is obtained from
the other by appending a single letter on the right. -/
def wordTreeGraph (X : Type*) : SimpleGraph (List X) where
  Adj u v := (∃ x : X, v = u ++ [x]) ∨ (∃ x : X, u = v ++ [x])
  symm := ⟨by intro _ _ h; exact h.symm⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨x, hx⟩ | ⟨x, hx⟩ <;>
      { have hlen := congrArg List.length hx
        simp only [List.length_append, List.length_singleton] at hlen
        omega }⟩

/-- Definitional unfolding of adjacency in `wordTreeGraph X`. -/
theorem wordTreeGraph_adj_def (u v : List X) :
    (wordTreeGraph X).Adj u v = ((∃ x : X, v = u ++ [x]) ∨ (∃ x : X, u = v ++ [x])) := rfl

/-- Two words `u, v : List X` are adjacent in `wordTreeGraph X` iff `v = u ++ [x]` or
`u = v ++ [x]` for some letter `x : X`. -/
@[simp, grind =] theorem wordTreeGraph_adj_iff {u v : List X} :
    (wordTreeGraph X).Adj u v ↔ (∃ x : X, v = u ++ [x]) ∨ (∃ x : X, u = v ++ [x]) := Iff.rfl

/-- Every word `v : List X` is adjacent to `v ++ [x]` in `wordTreeGraph X`. -/
theorem wordTreeGraph_adj_append_singleton (v : List X) (x : X) :
    (wordTreeGraph X).Adj v (v ++ [x]) := Or.inl ⟨x, rfl⟩

/-- Every extended word `v ++ [x]` is adjacent to `v` in `wordTreeGraph X`. -/
theorem wordTreeGraph_adj_append_singleton_symm (v : List X) (x : X) :
    (wordTreeGraph X).Adj (v ++ [x]) v := Or.inr ⟨x, rfl⟩

private theorem exists_root_walk (v : List X) :
    ∃ p : (wordTreeGraph X).Walk [] v, p.length = v.length := by
  induction v using List.reverseRecOn with
  | nil => exact ⟨.nil, rfl⟩
  | append_singleton u x ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨p.concat (wordTreeGraph_adj_append_singleton u x), by
      rw [SimpleGraph.Walk.length_concat, hp, List.length_append, List.length_singleton]⟩

private theorem length_le_add_walk_length {u v : List X} (p : (wordTreeGraph X).Walk u v) :
    v.length ≤ u.length + p.length := by
  induction p with
  | nil => simp
  | @cons a b c h q ih =>
    have hab : b.length ≤ a.length + 1 := by
      rcases h with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
        simp only [List.length_append, List.length_singleton] <;> omega
    rw [SimpleGraph.Walk.length_cons]; omega

private theorem upward_trail_prefix {a c b : List X}
    (h : (wordTreeGraph X).Adj a c) (q : (wordTreeGraph X).Walk c b)
    (ht : (SimpleGraph.Walk.cons h q).IsTrail) (hup : ∃ x : X, c = a ++ [x]) :
    c <+: b := by
  induction q generalizing a with
  | nil => exact List.prefix_refl _
  | @cons c' d _ h₂ q' ih =>
    rw [SimpleGraph.Walk.isTrail_cons] at ht
    obtain ⟨ht', hnotmem⟩ := ht
    have hda : d ≠ a := by
      rintro rfl
      apply hnotmem
      simp [SimpleGraph.Walk.edges_cons, Sym2.eq_swap]
    rcases wordTreeGraph_adj_iff.mp h₂ with ⟨y, hd⟩ | ⟨y, hc⟩
    · exact (hd ▸ List.prefix_append c' [y]).trans (ih h₂ ht' ⟨y, hd⟩)
    · obtain ⟨x, hx⟩ := hup
      obtain ⟨rfl, -⟩ := append_singleton_inj (hc.symm.trans hx)
      exact (hda rfl).elim

private theorem trail_wordTreeGraph_cases {a b : List X} (p : (wordTreeGraph X).Walk a b)
    (ht : p.IsTrail) :
    (b <+: a ∧ b.length + p.length = a.length) ∨
      (∃ x : X, ¬ p.Nil ∧ p.snd = a ++ [x] ∧ a ++ [x] <+: b) ∨
      (∃ (m : List X) (x y : X), x ≠ y ∧ m ++ [x] <+: a ∧ m ++ [y] <+: b) := by
  induction p with
  | nil => exact Or.inl ⟨List.prefix_refl _, by simp⟩
  | @cons u c w h q ih =>
    have ht' := ht
    rw [SimpleGraph.Walk.isTrail_cons] at ht'
    obtain ⟨htq, hnotmem⟩ := ht'
    rcases wordTreeGraph_adj_iff.mp h with ⟨y, hc⟩ | ⟨x, hu⟩
    · exact Or.inr (Or.inl ⟨y, SimpleGraph.Walk.not_nil_cons,
        (SimpleGraph.Walk.snd_cons q h).trans hc, hc ▸ upward_trail_prefix h q ht ⟨y, hc⟩⟩)
    · rcases ih htq with ⟨hbc, hlen⟩ | ⟨y, hqnil, hqsnd, hyw⟩ | ⟨m, x', y', hne, hmc, hmw⟩
      · refine Or.inl ⟨hu ▸ hbc.trans (List.prefix_append c [x]), ?_⟩
        rw [SimpleGraph.Walk.length_cons, hu, List.length_append, List.length_singleton]; omega
      · refine Or.inr (Or.inr ⟨c, x, y, ?_, hu ▸ List.prefix_refl (c ++ [x]), hyw⟩)
        rintro rfl
        cases q with
        | nil => exact hqnil SimpleGraph.Walk.Nil.nil
        | @cons _ v' _ h₂ q' =>
          rw [SimpleGraph.Walk.snd_cons] at hqsnd
          have hedge : s(u, c) = s(c, v') := by rw [hu, hqsnd, Sym2.eq_swap]
          exact hnotmem (hedge ▸ by simp [SimpleGraph.Walk.edges_cons])
      · exact Or.inr (Or.inr ⟨m, x', y', hne, hu ▸ hmc.trans (List.prefix_append c [x]), hmw⟩)

/-- For every alphabet `X`, the word graph `wordTreeGraph X` is a tree. -/
theorem isTree_wordTreeGraph (X : Type*) : (wordTreeGraph X).IsTree := by
  refine ⟨(wordTreeGraph X).connected_iff_exists_forall_reachable.mpr
    ⟨[], fun v ↦ ⟨(exists_root_walk v).choose⟩⟩, fun v c hc ↦ ?_⟩
  rcases trail_wordTreeGraph_cases c hc.isTrail with ⟨-, hlen⟩ | ⟨x, -, -, hpref⟩ |
      ⟨m, x, y, hne, hxv, hyv⟩
  · have hpos : 0 < c.length := SimpleGraph.Walk.not_nil_iff_lt_length.mp hc.not_nil
    omega
  · have hle := hpref.length_le
    simp only [List.length_append, List.length_singleton] at hle; omega
  · rw [List.prefix_iff_eq_take] at hxv hyv
    have hlen_eq : (m ++ [x]).length = (m ++ [y]).length := by simp
    exact hne (append_singleton_inj (hxv.trans (hlen_eq ▸ hyv.symm))).2

/-- Graph distance from the root `[]` to `v` in `wordTreeGraph X` equals `v.length`. -/
@[simp, grind =] theorem wordTreeGraph_dist_nil (v : List X) :
    (wordTreeGraph X).dist [] v = v.length := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := exists_root_walk v
    rw [← hp]
    exact SimpleGraph.dist_le p
  · obtain ⟨p, hp⟩ := (isTree_wordTreeGraph X).connected.exists_walk_length_eq_dist [] v
    have hle := length_le_add_walk_length p
    rw [List.length_nil, zero_add, hp] at hle
    exact hle

/-- Rooted vertex length of `v` from `[]` in `wordTreeGraph X` equals `v.length`. -/
@[simp, grind =] theorem wordTreeGraph_vertexLength_nil (v : List X) :
    (wordTreeGraph X).vertexLength [] v = v.length := by
  rw [SimpleGraph.vertexLength_def, wordTreeGraph_dist_nil]

/-- In `(wordTreeGraph X, [])`, `v` is a child of `u` iff `v = u ++ [x]` for some `x : X`. -/
@[simp, grind =] theorem wordTreeGraph_isChild_iff {u v : List X} :
    (isTree_wordTreeGraph X).IsChild [] u v ↔ ∃ x : X, v = u ++ [x] := by
  rw [(isTree_wordTreeGraph X).isChild_iff_adj_and_dist_eq, wordTreeGraph_dist_nil,
    wordTreeGraph_dist_nil, wordTreeGraph_adj_iff]
  refine ⟨fun ⟨hadj, hlen⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ⟨Or.inl ⟨x, hx⟩, by simp [hx]⟩⟩
  rcases hadj with hx | ⟨x, rfl⟩
  · exact hx
  · simp only [List.length_append, List.length_singleton] at hlen; omega

/-- Rooted endomorphism of the word tree `X^*`: a map `f : List X → List X` fixing `[]` and
mapping every child `v ++ [x]` of `v` to a child `f v ++ [y]` of `f v`. -/
def IsWordTreeEndo (f : List X → List X) : Prop :=
  f [] = [] ∧ ∀ (v : List X) (x : X), ∃ y : X, f (v ++ [x]) = f v ++ [y]

/-- Definitional unfolding of `IsWordTreeEndo f`. -/
theorem isWordTreeEndo_def (f : List X → List X) :
    IsWordTreeEndo f =
      (f [] = [] ∧ ∀ (v : List X) (x : X), ∃ y : X, f (v ++ [x]) = f v ++ [y]) := rfl

/-- `IsWordTreeEndo f` holds iff `f [] = []` and `f` sends `v ++ [x]` to `f v ++ [y]`. -/
@[grind =] theorem isWordTreeEndo_iff {f : List X → List X} :
    IsWordTreeEndo f ↔
      f [] = [] ∧ ∀ (v : List X) (x : X), ∃ y : X, f (v ++ [x]) = f v ++ [y] := Iff.rfl

namespace IsWordTreeEndo

/-- Every rooted word-tree endomorphism fixes the empty word `[]`. -/
theorem map_nil {f : List X → List X} (hf : IsWordTreeEndo f) : f [] = [] := hf.1

/-- Every rooted word-tree endomorphism maps `v ++ [x]` to `f v ++ [y]` for some `y : X`. -/
theorem exists_apply_append_singleton {f : List X → List X} (hf : IsWordTreeEndo f)
    (v : List X) (x : X) : ∃ y : X, f (v ++ [x]) = f v ++ [y] := hf.2 v x

/-- Every rooted word-tree endomorphism preserves word length. -/
theorem length_apply {f : List X → List X} (hf : IsWordTreeEndo f) (v : List X) :
    (f v).length = v.length := by
  induction v using List.reverseRecOn with
  | nil => simp [hf.map_nil]
  | append_singleton u x ih =>
    obtain ⟨y, hy⟩ := hf.exists_apply_append_singleton u x
    rw [hy, List.length_append, List.length_singleton, ih, List.length_append,
      List.length_singleton]

/-- Every rooted word-tree endomorphism preserves the prefix relation on words. -/
theorem isPrefix_apply {f : List X → List X} (hf : IsWordTreeEndo f) {u v : List X}
    (h : u <+: v) : f u <+: f v := by
  obtain ⟨w, rfl⟩ := h
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w x ih =>
    rw [← List.append_assoc]
    obtain ⟨y, hy⟩ := hf.exists_apply_append_singleton (u ++ w) x
    rw [hy]
    exact ih.trans (List.prefix_append _ [y])

/-- Every rooted word-tree endomorphism preserves adjacency in `wordTreeGraph X`. -/
theorem map_adj {f : List X → List X} (hf : IsWordTreeEndo f) {u v : List X}
    (hadj : (wordTreeGraph X).Adj u v) : (wordTreeGraph X).Adj (f u) (f v) := by
  rcases hadj with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · obtain ⟨y, hy⟩ := hf.exists_apply_append_singleton u x
    exact Or.inl ⟨y, hy⟩
  · obtain ⟨y, hy⟩ := hf.exists_apply_append_singleton v x
    exact Or.inr ⟨y, hy⟩

/-- Composition of two rooted word-tree endomorphisms is a rooted word-tree endomorphism. -/
theorem comp {g f : List X → List X} (hg : IsWordTreeEndo g) (hf : IsWordTreeEndo f) :
    IsWordTreeEndo (g ∘ f) := by
  refine ⟨by simp [hf.map_nil, hg.map_nil], fun v x ↦ ?_⟩
  obtain ⟨y, hy⟩ := hf.exists_apply_append_singleton v x
  obtain ⟨z, hz⟩ := hg.exists_apply_append_singleton (f v) y
  exact ⟨z, by simp [Function.comp_apply, hy, hz]⟩

end IsWordTreeEndo

/-- The identity map on `List X` is a rooted word-tree endomorphism. -/
@[simp] theorem isWordTreeEndo_id : IsWordTreeEndo (id : List X → List X) :=
  ⟨rfl, fun _ x ↦ ⟨x, rfl⟩⟩

/-- Literal unrooted edge-extension condition: for every `v` and `x`, there exist `u` and `y` with
`f v = u` and `f (v ++ [x]) = u ++ [y]`. -/
def IsEdgeExtensionMap (f : List X → List X) : Prop :=
  ∀ (v : List X) (x : X), ∃ (u : List X) (y : X), f v = u ∧ f (v ++ [x]) = u ++ [y]

/-- Definitional unfolding of `IsEdgeExtensionMap f`. -/
theorem isEdgeExtensionMap_def (f : List X → List X) :
    IsEdgeExtensionMap f =
      ∀ (v : List X) (x : X), ∃ (u : List X) (y : X), f v = u ∧ f (v ++ [x]) = u ++ [y] := rfl

/-- `IsEdgeExtensionMap f` holds iff every right-letter extension maps to a right-letter
extension of `f v`. -/
@[grind =] theorem isEdgeExtensionMap_iff {f : List X → List X} :
    IsEdgeExtensionMap f ↔
      ∀ (v : List X) (x : X), ∃ (u : List X) (y : X), f v = u ∧ f (v ++ [x]) = u ++ [y] :=
  Iff.rfl

/-- Any map satisfying `IsEdgeExtensionMap` shifts word lengths by `(f []).length`. -/
theorem IsEdgeExtensionMap.length_apply {f : List X → List X} (hf : IsEdgeExtensionMap f)
    (w : List X) : (f w).length = (f []).length + w.length := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton v x ih =>
    obtain ⟨u, y, rfl, hvx⟩ := hf v x
    rw [hvx, List.length_append, List.length_singleton, ih, List.length_append,
      List.length_singleton, Nat.add_assoc]

/-- Any surjective map satisfying `IsEdgeExtensionMap` automatically fixes the root `[]`. -/
theorem Surjective.map_nil_of_isEdgeExtensionMap {f : List X → List X}
    (hsurj : Function.Surjective f) (hf : IsEdgeExtensionMap f) : f [] = [] := by
  obtain ⟨w, hw⟩ := hsurj []
  have hlen := hf.length_apply w
  rw [hw, List.length_nil] at hlen
  exact List.length_eq_zero_iff.mp (by omega)

/-- Any bijective map satisfying `IsEdgeExtensionMap` automatically fixes the root `[]`. -/
theorem Bijective.map_nil_of_isEdgeExtensionMap {f : List X → List X}
    (hbij : Function.Bijective f) (hf : IsEdgeExtensionMap f) : f [] = [] :=
  Surjective.map_nil_of_isEdgeExtensionMap hbij.2 hf

/-- For a bijective map `f : List X → List X`, `IsWordTreeEndo f` is equivalent to the literal
edge-extension condition `IsEdgeExtensionMap f`. -/
theorem Bijective.isWordTreeEndo_iff_isEdgeExtensionMap {f : List X → List X}
    (hbij : Function.Bijective f) : IsWordTreeEndo f ↔ IsEdgeExtensionMap f := by
  refine ⟨fun hf v x ↦ ?_, fun hf ↦ ⟨Bijective.map_nil_of_isEdgeExtensionMap hbij hf, fun v x ↦ ?_⟩⟩
  · obtain ⟨y, hy⟩ := hf.exists_apply_append_singleton v x
    exact ⟨f v, y, rfl, hy⟩
  · obtain ⟨u, y, rfl, hy⟩ := hf v x
    exact ⟨y, hy⟩

/-- Every rooted tree automorphism `g : TreeAut X` is a rooted word-tree endomorphism. -/
theorem isWordTreeEndo_treeAut (g : TreeAut X) : IsWordTreeEndo (⇑g) :=
  ⟨TreeAut.apply_nil g, fun v x ↦
    ⟨(g.restrict v).firstLevelPerm x, by rw [TreeAut.apply_append, TreeAut.apply_singleton]⟩⟩

/-- For a permutation `g : Equiv.Perm (List X)`, being a word-tree endomorphism is equivalent to
`IsTreeAutPerm g`. -/
theorem isWordTreeEndo_perm_iff_isTreeAutPerm (g : Equiv.Perm (List X)) :
    IsWordTreeEndo (⇑g) ↔ IsTreeAutPerm g := by
  refine ⟨fun hg ↦ isTreeAutPerm_iff.mpr ⟨hg.length_apply, fun _ _ h ↦ hg.isPrefix_apply h⟩,
    fun hg ↦ isWordTreeEndo_treeAut ⟨g, hg⟩⟩

/-- Canonical bijection between graph-theoretic rooted tree endomorphisms of
`(wordTreeGraph X, [])` and functions satisfying `IsWordTreeEndo`. -/
def wordTreeRootedHomEquiv (X : Type*) :
    SimpleGraph.RootedTreeHom (isTree_wordTreeGraph X) [] (isTree_wordTreeGraph X) [] ≃
      {f : List X → List X // IsWordTreeEndo f} where
  toFun φ := ⟨⇑φ, by
    refine ⟨φ.map_root, fun v x ↦ ?_⟩
    exact wordTreeGraph_isChild_iff.mp
      (φ.map_isChild (wordTreeGraph_isChild_iff.mpr ⟨x, rfl⟩))⟩
  invFun f := ⟨f.1, f.2.map_nil, by
    intro u v huv
    obtain ⟨x, rfl⟩ := wordTreeGraph_isChild_iff.mp huv
    exact wordTreeGraph_isChild_iff.mpr (f.2.exists_apply_append_singleton u x)⟩
  left_inv := by intro _; exact SimpleGraph.RootedTreeHom.ext fun _ ↦ rfl
  right_inv := by intro _; exact Subtype.ext rfl

/-- Evaluation of `wordTreeRootedHomEquiv X` at `φ` and `v` equals `φ v`. -/
@[simp, grind =] theorem wordTreeRootedHomEquiv_apply
    (φ : SimpleGraph.RootedTreeHom (isTree_wordTreeGraph X) [] (isTree_wordTreeGraph X) [])
    (v : List X) : (wordTreeRootedHomEquiv X φ).1 v = φ v := rfl

/-- Evaluation of `(wordTreeRootedHomEquiv X).symm` at `f` and `v` equals `f.1 v`. -/
@[simp, grind =] theorem wordTreeRootedHomEquiv_symm_apply
    (f : {f : List X → List X // IsWordTreeEndo f}) (v : List X) :
    (wordTreeRootedHomEquiv X).symm f v = f.1 v := rfl

/-- Canonical group isomorphism between graph-theoretic rooted tree automorphisms of
`(wordTreeGraph X, [])` and `TreeAut X`. -/
def wordTreeRootedAutMulEquiv (X : Type*) :
    SimpleGraph.RootedTreeAut (isTree_wordTreeGraph X) [] ≃* TreeAut X where
  toFun e := ⟨e.toIso.toEquiv, by
    rw [mem_treeAutSubgroup_iff, ← isWordTreeEndo_perm_iff_isTreeAutPerm]
    refine ⟨e.map_root, fun v x ↦ ?_⟩
    exact wordTreeGraph_isChild_iff.mp
      (e.map_isChild_iff.mpr (wordTreeGraph_isChild_iff.mpr ⟨x, rfl⟩))⟩
  invFun g := ⟨⟨TreeAut.toPerm g, by
    intro u v
    exact ⟨fun h ↦ by simpa using (isWordTreeEndo_treeAut g⁻¹).map_adj h,
      fun h ↦ (isWordTreeEndo_treeAut g).map_adj h⟩⟩,
    TreeAut.apply_nil g⟩
  left_inv := by intro _; exact SimpleGraph.TreeRootedIso.ext fun _ ↦ rfl
  right_inv := by intro _; exact TreeAut.ext fun _ ↦ rfl
  map_mul' := by intro _ _; exact TreeAut.ext fun _ ↦ rfl

/-- Evaluating `wordTreeRootedAutMulEquiv X e` on `v : List X` equals `e v`. -/
@[simp, grind =] theorem wordTreeRootedAutMulEquiv_apply
    (e : SimpleGraph.RootedTreeAut (isTree_wordTreeGraph X) []) (v : List X) :
    wordTreeRootedAutMulEquiv X e v = e v := rfl

/-- Evaluating `(wordTreeRootedAutMulEquiv X).symm g` on `v : List X` equals `g v`. -/
@[simp, grind =] theorem wordTreeRootedAutMulEquiv_symm_apply (g : TreeAut X) (v : List X) :
    (wordTreeRootedAutMulEquiv X).symm g v = g v := rfl

end WordTree

/-! ### 2. Restrictions of Word-Tree Endomorphisms -/

section Restrictions

variable {X : Type*}

/-- Restriction `g|_v : List X → List X` of a word map `g` at vertex `v`, obtained by dropping
`(g v).length` letters from `g (v ++ w)`. -/
def endoRestrict (g : List X → List X) (v : List X) : List X → List X :=
  fun w ↦ (g (v ++ w)).drop (g v).length

/-- Definitional unfolding of `endoRestrict g v`. -/
theorem endoRestrict_def (g : List X → List X) (v : List X) :
    endoRestrict g v = fun w ↦ (g (v ++ w)).drop (g v).length := rfl

/-- Pointwise evaluation of `endoRestrict g v` at `w`. -/
@[simp, grind =] theorem endoRestrict_apply (g : List X → List X) (v w : List X) :
    endoRestrict g v w = (g (v ++ w)).drop (g v).length := rfl

/-- Restriction of the identity map on `List X` at any word `v` is the identity map. -/
@[simp, grind =] theorem endoRestrict_id (v : List X) :
    endoRestrict (id : List X → List X) v = id := by
  funext w; simp [endoRestrict]

namespace IsWordTreeEndo

/-- Prefix-restriction identity `g (v ++ w) = g v ++ endoRestrict g v w` for a rooted word-tree
endomorphism `g`. -/
theorem apply_append {g : List X → List X} (hg : IsWordTreeEndo g) (v w : List X) :
    g (v ++ w) = g v ++ endoRestrict g v w := by
  have hpref : g v <+: g (v ++ w) := hg.isPrefix_apply (List.prefix_append v w)
  rw [List.prefix_iff_eq_take] at hpref
  conv_lhs => rw [← List.take_append_drop (g v).length (g (v ++ w)), ← hpref]
  rfl

/-- Uniqueness of the restriction `endoRestrict g v`: a map `h : List X → List X` equals
`endoRestrict g v` iff `g (v ++ w) = g v ++ h w` for every `w : List X`. -/
theorem eq_endoRestrict_iff {g : List X → List X} (hg : IsWordTreeEndo g) (v : List X)
    {h : List X → List X} :
    h = endoRestrict g v ↔ ∀ w : List X, g (v ++ w) = g v ++ h w := by
  refine ⟨fun hh w ↦ hh ▸ hg.apply_append v w, fun hh ↦ funext fun w ↦ ?_⟩
  exact List.append_cancel_left ((hh w).symm.trans (hg.apply_append v w))

/-- For any rooted word-tree endomorphism `g`, `endoRestrict g v w` drops `v.length` letters from
`g (v ++ w)`. -/
theorem endoRestrict_apply_drop_length {g : List X → List X} (hg : IsWordTreeEndo g)
    (v w : List X) : endoRestrict g v w = (g (v ++ w)).drop v.length := by
  rw [endoRestrict_apply, hg.length_apply]

/-- Every vertex restriction `endoRestrict g v` of a rooted word-tree endomorphism `g` is itself
a rooted word-tree endomorphism. -/
theorem isWordTreeEndo_endoRestrict {g : List X → List X} (hg : IsWordTreeEndo g) (v : List X) :
    IsWordTreeEndo (endoRestrict g v) := by
  refine ⟨?_, fun w x ↦ ?_⟩
  · apply List.append_cancel_left (as := g v)
    rw [← hg.apply_append v [], List.append_nil, List.append_nil]
  · obtain ⟨y, hy⟩ := hg.exists_apply_append_singleton (v ++ w) x
    refine ⟨y, List.append_cancel_left (as := g v) ?_⟩
    rw [← hg.apply_append v (w ++ [x]), ← List.append_assoc, hy, hg.apply_append v w,
      List.append_assoc]

/-- Restricting a rooted word-tree endomorphism `g` at the root `[]` returns `g`. -/
theorem endoRestrict_nil {g : List X → List X} (hg : IsWordTreeEndo g) :
    endoRestrict g [] = g := by
  funext w
  rw [endoRestrict_apply, hg.map_nil, List.nil_append, List.length_nil, List.drop_zero]

/-- Iterated restriction along concatenated words:
`endoRestrict g (v₁ ++ v₂) = endoRestrict (endoRestrict g v₁) v₂`. -/
theorem endoRestrict_append {g : List X → List X} (hg : IsWordTreeEndo g) (v₁ v₂ : List X) :
    endoRestrict g (v₁ ++ v₂) = endoRestrict (endoRestrict g v₁) v₂ := by
  rw [(hg.isWordTreeEndo_endoRestrict v₁).eq_endoRestrict_iff v₂]
  intro w
  apply List.append_cancel_left (as := g v₁)
  rw [← hg.apply_append v₁ (v₂ ++ w), ← List.append_assoc, hg.apply_append (v₁ ++ v₂) w,
    hg.apply_append v₁ v₂, List.append_assoc]

/-- Cocycle rule for restrictions under functional composition:
`endoRestrict (g₁ ∘ g₂) v = endoRestrict g₁ (g₂ v) ∘ endoRestrict g₂ v`. -/
theorem endoRestrict_comp {g₁ g₂ : List X → List X}
    (hg₁ : IsWordTreeEndo g₁) (hg₂ : IsWordTreeEndo g₂) (v : List X) :
    endoRestrict (g₁ ∘ g₂) v = endoRestrict g₁ (g₂ v) ∘ endoRestrict g₂ v := by
  symm
  rw [(hg₁.comp hg₂).eq_endoRestrict_iff v]
  intro w
  simp only [Function.comp_apply, hg₂.apply_append v w, hg₁.apply_append (g₂ v)]

/-- Cocycle rule for restrictions under diagrammatic composition `(g₁ · g₂)(w) = g₂(g₁(w))`:
`(g₁ · g₂)|_v = (g₁|_v) · (g₂|_{g₁(v)})`. -/
theorem endoRestrict_diagrammaticComp {g₁ g₂ : List X → List X}
    (hg₁ : IsWordTreeEndo g₁) (hg₂ : IsWordTreeEndo g₂) (v : List X) :
    endoRestrict (fun w ↦ g₂ (g₁ w)) v =
      fun w ↦ endoRestrict g₂ (g₁ v) (endoRestrict g₁ v w) :=
  hg₂.endoRestrict_comp hg₁ v

end IsWordTreeEndo

/-- On any rooted tree automorphism `g : TreeAut X`, `endoRestrict (⇑g) v` agrees with
`⇑(g.restrict v)`. -/
@[simp, grind =] theorem endoRestrict_coe_treeAut (g : TreeAut X) (v : List X) :
    endoRestrict (⇑g) v = ⇑(g.restrict v) :=
  (((isWordTreeEndo_treeAut g).eq_endoRestrict_iff v).mpr fun w ↦ TreeAut.apply_append g v w).symm

end Restrictions

/-! ### 3. Synchronous Word Automata, Active States, and the Adding Machine -/

section AutomataAndAddingMachine

/-- General (not necessarily invertible) synchronous word automaton over state type `Q` and
alphabet `X`, equipped with state transition map `step : Q → X → Q` and letter output map
`output : Q → X → X`. -/
@[ext]
structure WordAutomaton (Q X : Type*) where
  /-- Single-letter state transition function `π : Q → X → Q`. -/
  step : Q → X → Q
  /-- Single-letter output function `λ : Q → X → X`. -/
  output : Q → X → X

namespace WordAutomaton

variable {Q X : Type*}

/-- Recurrent extension of `step` to finite input words `List X`. -/
def stepWord (A : WordAutomaton Q X) : Q → List X → Q
  | q, [] => q
  | q, x :: w => A.stepWord (A.step q x) w

/-- Transitioning on the empty word `[]` leaves the automaton state unchanged. -/
@[simp, grind =] theorem stepWord_nil (A : WordAutomaton Q X) (q : Q) : A.stepWord q [] = q := rfl

/-- Transitioning on `x :: w` steps through `x` and continues along `w`. -/
@[simp, grind =] theorem stepWord_cons (A : WordAutomaton Q X) (q : Q) (x : X) (w : List X) :
    A.stepWord q (x :: w) = A.stepWord (A.step q x) w := rfl

/-- Transitioning on a single-letter word `[x]` equals `A.step q x`. -/
@[simp, grind =] theorem stepWord_singleton (A : WordAutomaton Q X) (q : Q) (x : X) :
    A.stepWord q [x] = A.step q x := rfl

/-- Multi-letter state transition along concatenated words `u ++ v`. -/
@[simp, grind =] theorem stepWord_append (A : WordAutomaton Q X) (q : Q) (u v : List X) :
    A.stepWord q (u ++ v) = A.stepWord (A.stepWord q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons x u ih => exact ih (A.step q x)

/-- Recurrent extension of `output` to finite input words `List X`. -/
def evalWord (A : WordAutomaton Q X) : Q → List X → List X
  | _, [] => []
  | q, x :: w => A.output q x :: A.evalWord (A.step q x) w

/-- Evaluating `A.evalWord q` on `[]` returns `[]`. -/
@[simp, grind =] theorem evalWord_nil (A : WordAutomaton Q X) (q : Q) : A.evalWord q [] = [] := rfl

/-- Evaluating `A.evalWord q` on `x :: w` emits `A.output q x` followed by
`A.evalWord (A.step q x) w`. -/
@[simp, grind =] theorem evalWord_cons (A : WordAutomaton Q X) (q : Q) (x : X) (w : List X) :
    A.evalWord q (x :: w) = A.output q x :: A.evalWord (A.step q x) w := rfl

/-- Evaluating `A.evalWord q` on `[x]` returns `[A.output q x]`. -/
@[simp, grind =] theorem evalWord_singleton (A : WordAutomaton Q X) (q : Q) (x : X) :
    A.evalWord q [x] = [A.output q x] := rfl

/-- Evaluating `A.evalWord q` on `u ++ v` splits as `A.evalWord q u` followed by
`A.evalWord (A.stepWord q u) v`. -/
@[simp, grind =] theorem evalWord_append (A : WordAutomaton Q X) (q : Q) (u v : List X) :
    A.evalWord q (u ++ v) = A.evalWord q u ++ A.evalWord (A.stepWord q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons x u ih => simp [ih]

/-- `A.evalWord q` preserves finite word lengths. -/
@[simp, grind =] theorem length_evalWord (A : WordAutomaton Q X) (q : Q) (w : List X) :
    (A.evalWord q w).length = w.length := by
  induction w generalizing q with
  | nil => rfl
  | cons x w ih => simp [ih]

/-- Every initial automaton `(A, q)` induces a rooted word-tree endomorphism `A.evalWord q`. -/
theorem isWordTreeEndo_evalWord (A : WordAutomaton Q X) (q : Q) :
    IsWordTreeEndo (A.evalWord q) :=
  ⟨rfl, fun v x ↦ ⟨A.output (A.stepWord q v) x, by simp⟩⟩

/-- Restricting `A.evalWord q` to vertex `v` yields `A.evalWord (A.stepWord q v)`. -/
@[simp, grind =] theorem endoRestrict_evalWord (A : WordAutomaton Q X) (q : Q) (v : List X) :
    endoRestrict (A.evalWord q) v = A.evalWord (A.stepWord q v) :=
  (((A.isWordTreeEndo_evalWord q).eq_endoRestrict_iff v).mpr
    fun w ↦ A.evalWord_append q v w).symm

/-- Infinite-word state run `n ↦ A.stepWord q (TreeAut.wordPrefix w n)` from initial state `q`. -/
def stepInfWord (A : WordAutomaton Q X) (q : Q) (w : ℕ → X) : ℕ → Q :=
  fun n ↦ A.stepWord q (TreeAut.wordPrefix w n)

/-- Definitional unfolding of `A.stepInfWord q w`. -/
theorem stepInfWord_def (A : WordAutomaton Q X) (q : Q) (w : ℕ → X) :
    A.stepInfWord q w = fun n ↦ A.stepWord q (TreeAut.wordPrefix w n) := rfl

/-- Coordinatewise evaluation of `A.stepInfWord q w` at `n`. -/
theorem stepInfWord_apply (A : WordAutomaton Q X) (q : Q) (w : ℕ → X) (n : ℕ) :
    A.stepInfWord q w n = A.stepWord q (TreeAut.wordPrefix w n) := rfl

/-- At position `0`, `A.stepInfWord q w` starts at `q`. -/
@[simp, grind =] theorem stepInfWord_zero (A : WordAutomaton Q X) (q : Q) (w : ℕ → X) :
    A.stepInfWord q w 0 = q := rfl

/-- At position `n + 1`, `A.stepInfWord q w` steps from `A.stepInfWord q w n` via `w n`. -/
@[simp, grind =] theorem stepInfWord_succ (A : WordAutomaton Q X) (q : Q) (w : ℕ → X) (n : ℕ) :
    A.stepInfWord q w (n + 1) = A.step (A.stepInfWord q w n) (w n) := by
  rw [stepInfWord_apply, stepInfWord_apply, TreeAut.wordPrefix_succ, stepWord_append,
    stepWord_singleton]

/-- Infinite-word transduction `A.evalInfWord q w : ℕ → X` from initial state `q`. -/
def evalInfWord (A : WordAutomaton Q X) (q : Q) (w : ℕ → X) : ℕ → X :=
  fun n ↦ A.output (A.stepInfWord q w n) (w n)

/-- Definitional unfolding of `A.evalInfWord q w`. -/
theorem evalInfWord_def (A : WordAutomaton Q X) (q : Q) (w : ℕ → X) :
    A.evalInfWord q w = fun n ↦ A.output (A.stepInfWord q w n) (w n) := rfl

/-- Coordinatewise evaluation of `A.evalInfWord q w` at `n`. -/
@[simp, grind =] theorem evalInfWord_apply (A : WordAutomaton Q X) (q : Q) (w : ℕ → X) (n : ℕ) :
    A.evalInfWord q w n = A.output (A.stepInfWord q w n) (w n) := rfl

/-- Finite prefixes of `A.evalInfWord q w` agree with `A.evalWord q` on finite prefixes of `w`. -/
@[simp, grind =] theorem wordPrefix_evalInfWord (A : WordAutomaton Q X) (q : Q) (w : ℕ → X)
    (n : ℕ) :
    TreeAut.wordPrefix (A.evalInfWord q w) n = A.evalWord q (TreeAut.wordPrefix w n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [TreeAut.wordPrefix_succ, TreeAut.wordPrefix_succ, ih, evalWord_append, evalWord_singleton,
      evalInfWord_apply, stepInfWord_apply]

/-- Underlying `WordAutomaton Q X` of an invertible `TreeAut.MealyAutomaton Q X`. -/
def ofMealy (M : TreeAut.MealyAutomaton Q X) : WordAutomaton Q X where
  step := M.step
  output q x := M.output q x

/-- Definitional unfolding of `WordAutomaton.ofMealy M`. -/
theorem ofMealy_def (M : TreeAut.MealyAutomaton Q X) :
    ofMealy M = ⟨M.step, fun q x ↦ M.output q x⟩ := rfl

/-- `stepWord` of `ofMealy M` coincides with `M.stepWord`. -/
@[simp, grind =] theorem stepWord_ofMealy (M : TreeAut.MealyAutomaton Q X) (q : Q) (w : List X) :
    (ofMealy M).stepWord q w = M.stepWord q w := by
  induction w generalizing q with
  | nil => rfl
  | cons x w ih => exact ih (M.step q x)

/-- `evalWord` of `ofMealy M` coincides with `M.toTreeAut q`. -/
@[simp, grind =] theorem evalWord_ofMealy (M : TreeAut.MealyAutomaton Q X) (q : Q) (w : List X) :
    (ofMealy M).evalWord q w = M.toTreeAut q w := by
  induction w generalizing q with
  | nil => exact (TreeAut.apply_nil (M.toTreeAut q)).symm
  | cons x w ih =>
    rw [evalWord_cons, TreeAut.MealyAutomaton.toTreeAut_cons, ih]; rfl

/-- `stepInfWord` of `ofMealy M` coincides with `M.stepInf`. -/
@[simp, grind =] theorem stepInfWord_ofMealy (M : TreeAut.MealyAutomaton Q X) (q : Q)
    (w : ℕ → X) : (ofMealy M).stepInfWord q w = M.stepInf q w := by
  funext n
  change (ofMealy M).stepWord q (TreeAut.wordPrefix w n) = M.stepWord q (TreeAut.wordPrefix w n)
  exact stepWord_ofMealy M q (TreeAut.wordPrefix w n)

/-- `evalInfWord` of `ofMealy M` coincides with `M.evalInf`. -/
@[simp, grind =] theorem evalInfWord_ofMealy (M : TreeAut.MealyAutomaton Q X) (q : Q)
    (w : ℕ → X) : (ofMealy M).evalInfWord q w = M.evalInf q w := by
  funext n
  rw [evalInfWord_apply, TreeAut.MealyAutomaton.evalInf_apply, stepInfWord_ofMealy]; rfl

/-- Every state of `A : WordAutomaton Q X` induces a bijective map on finite words `List X` if and
only if every single-letter output map `A.output q : X → X` is bijective. -/
theorem forall_bijective_evalWord_iff (A : WordAutomaton Q X) :
    (∀ q : Q, Function.Bijective (A.evalWord q)) ↔
      (∀ q : Q, Function.Bijective (A.output q)) := by
  refine ⟨fun hbij q ↦ ⟨fun x₁ x₂ hx ↦ ?_, fun y ↦ ?_⟩, fun hout q ↦ ?_⟩
  · have heval : A.evalWord q [x₁] = A.evalWord q [x₂] := by simp [hx]
    exact List.singleton_inj.mp ((hbij q).1 heval)
  · obtain ⟨w, hw⟩ := (hbij q).2 [y]
    have hlen : w.length = 1 := by simpa using congrArg List.length hw
    rcases w with _ | ⟨x, _ | _⟩
    · simp at hlen
    · exact ⟨x, List.singleton_inj.mp hw⟩
    · simp at hlen
  · let M : TreeAut.MealyAutomaton Q X := ⟨fun s ↦ Equiv.ofBijective (A.output s) (hout s), A.step⟩
    have heq : A.evalWord q = ⇑(M.toTreeAut q) := by
      funext w
      have hM : A = ofMealy M := by ext s x <;> simp [M, ofMealy]
      rw [hM, evalWord_ofMealy]
    rw [heq]
    exact TreeAut.bijective (M.toTreeAut q)

end WordAutomaton

/-- Canonical equivalence between word automata with statewise bijective single-letter output maps
and invertible Mealy automata `TreeAut.MealyAutomaton Q X`. -/
noncomputable def invertibleWordAutomatonEquiv (Q X : Type*) :
    {A : WordAutomaton Q X // ∀ q : Q, Function.Bijective (A.output q)} ≃
      TreeAut.MealyAutomaton Q X where
  toFun A := ⟨fun q ↦ Equiv.ofBijective (A.1.output q) (A.2 q), A.1.step⟩
  invFun M := ⟨WordAutomaton.ofMealy M, fun q ↦ (M.output q).bijective⟩
  left_inv A := by apply Subtype.ext; ext q x <;> rfl
  right_inv M := by ext q x <;> rfl

/-- Evaluating the output of `invertibleWordAutomatonEquiv Q X A` at `q` and `x` gives
`A.1.output q x`. -/
@[simp, grind =] theorem invertibleWordAutomatonEquiv_output_apply {Q X : Type*}
    (A : {A : WordAutomaton Q X // ∀ q : Q, Function.Bijective (A.output q)}) (q : Q) (x : X) :
    (invertibleWordAutomatonEquiv Q X A).output q x = A.1.output q x := rfl

/-- Transition map of `invertibleWordAutomatonEquiv Q X A` equals `A.1.step`. -/
@[simp, grind =] theorem invertibleWordAutomatonEquiv_step {Q X : Type*}
    (A : {A : WordAutomaton Q X // ∀ q : Q, Function.Bijective (A.output q)}) :
    (invertibleWordAutomatonEquiv Q X A).step = A.1.step := rfl

/-- Underlying `WordAutomaton` of `(invertibleWordAutomatonEquiv Q X).symm M` is
`WordAutomaton.ofMealy M`. -/
@[simp, grind =] theorem invertibleWordAutomatonEquiv_symm_coe {Q X : Type*}
    (M : TreeAut.MealyAutomaton Q X) :
    ((invertibleWordAutomatonEquiv Q X).symm M).1 = WordAutomaton.ofMealy M := rfl

/-- State `q` of an invertible Mealy automaton `M` is trivial if it induces `1 : TreeAut X`. -/
def IsTrivialState {Q X : Type*} (M : TreeAut.MealyAutomaton Q X) (q : Q) : Prop :=
  M.toTreeAut q = 1

/-- Definitional unfolding of `IsTrivialState M q`. -/
theorem isTrivialState_def {Q X : Type*} (M : TreeAut.MealyAutomaton Q X) (q : Q) :
    IsTrivialState M q = (M.toTreeAut q = 1) := rfl

/-- `IsTrivialState M q` holds iff `M.toTreeAut q = 1`. -/
@[simp, grind =] theorem isTrivialState_iff {Q X : Type*} {M : TreeAut.MealyAutomaton Q X}
    {q : Q} : IsTrivialState M q ↔ M.toTreeAut q = 1 := Iff.rfl

/-- State `q` of an invertible Mealy automaton `M` is active if `M.toTreeAut q ≠ 1`. -/
def IsActiveState {Q X : Type*} (M : TreeAut.MealyAutomaton Q X) (q : Q) : Prop :=
  M.toTreeAut q ≠ 1

/-- Definitional unfolding of `IsActiveState M q`. -/
theorem isActiveState_def {Q X : Type*} (M : TreeAut.MealyAutomaton Q X) (q : Q) :
    IsActiveState M q = (M.toTreeAut q ≠ 1) := rfl

/-- `IsActiveState M q` holds iff `M.toTreeAut q ≠ 1`. -/
@[simp, grind =] theorem isActiveState_iff {Q X : Type*} {M : TreeAut.MealyAutomaton Q X}
    {q : Q} : IsActiveState M q ↔ M.toTreeAut q ≠ 1 := Iff.rfl

/-- Set `{q : Q | IsActiveState M q}` of active states of an invertible Mealy automaton `M`. -/
def activeStateSet {Q X : Type*} (M : TreeAut.MealyAutomaton Q X) : Set Q :=
  {q : Q | IsActiveState M q}

/-- Definitional unfolding of `activeStateSet M`. -/
theorem activeStateSet_def {Q X : Type*} (M : TreeAut.MealyAutomaton Q X) :
    activeStateSet M = {q : Q | IsActiveState M q} := rfl

/-- Membership in `activeStateSet M` holds iff `M.toTreeAut q ≠ 1`. -/
@[simp, grind =] theorem mem_activeStateSet_iff {Q X : Type*} {M : TreeAut.MealyAutomaton Q X}
    {q : Q} : q ∈ activeStateSet M ↔ M.toTreeAut q ≠ 1 := Iff.rfl

/-- Omitting trivial states does not change the generated automaton group: the subgroup generated
by the active states equals `M.automatonGroup`. -/
theorem closure_image_activeStateSet {Q X : Type*} (M : TreeAut.MealyAutomaton Q X) :
    Subgroup.closure (M.toTreeAut '' activeStateSet M) = M.automatonGroup := by
  rw [M.automatonGroup_def, M.stateSet_def]
  refine le_antisymm (Subgroup.closure_mono (Set.image_subset_range _ _))
    ((Subgroup.closure_le _).mpr ?_)
  rintro g ⟨q, rfl⟩
  by_cases hq : M.toTreeAut q = 1
  · rw [hq]; exact Subgroup.one_mem _
  · exact Subgroup.subset_closure ⟨q, hq, rfl⟩

/-- Explicit 2-state finite Mealy automaton over `Fin 2` defining the binary adding machine, with
trivial state `false` (`e`) and active state `true` (`q`). -/
def addingMachineAutomaton : TreeAut.MealyAutomaton Bool (Fin 2) where
  output b := if b then Equiv.swap 0 1 else 1
  step b x := b && decide (x = 1)

/-- Definitional unfolding of `addingMachineAutomaton`. -/
theorem addingMachineAutomaton_def :
    addingMachineAutomaton =
      ⟨fun b : Bool ↦ if b then Equiv.swap 0 1 else 1, fun b x ↦ b && decide (x = 1)⟩ := rfl

/-- Output permutation of `addingMachineAutomaton` at state `false` is `1`. -/
@[simp, grind =] theorem output_addingMachineAutomaton_false :
    addingMachineAutomaton.output false = 1 := rfl

/-- Output permutation of `addingMachineAutomaton` at state `true` is `Equiv.swap 0 1`. -/
@[simp, grind =] theorem output_addingMachineAutomaton_true :
    addingMachineAutomaton.output true = Equiv.swap 0 1 := rfl

/-- Transition from state `false` in `addingMachineAutomaton` stays at `false`. -/
@[simp, grind =] theorem step_addingMachineAutomaton_false (x : Fin 2) :
    addingMachineAutomaton.step false x = false := rfl

/-- Transition from state `true` on letter `0` in `addingMachineAutomaton` goes to `false`. -/
@[simp, grind =] theorem step_addingMachineAutomaton_true_zero :
    addingMachineAutomaton.step true 0 = false := rfl

/-- Transition from state `true` on letter `1` in `addingMachineAutomaton` stays at `true`. -/
@[simp, grind =] theorem step_addingMachineAutomaton_true_one :
    addingMachineAutomaton.step true 1 = true := rfl

/-- Wreath recursion formula `odometer = wreathMk (Equiv.swap 0 1) ![1, odometer]` for the binary
adding machine transformation. -/
theorem odometer_eq_wreathMk :
    TreeAut.Fin2.odometer =
      TreeAut.wreathMk (Equiv.swap 0 1) ![1, TreeAut.Fin2.odometer] := by
  conv_lhs => rw [← TreeAut.wreathMk_firstLevelPerm_restrictLetter TreeAut.Fin2.odometer]
  rw [TreeAut.Fin2.firstLevelPerm_odometer]
  congr 1
  funext x
  fin_cases x <;> simp

private theorem addingMachineAutomaton_state_eq (b : Bool) :
    (if b then TreeAut.Fin2.odometer else 1) = addingMachineAutomaton.toTreeAut b := by
  refine addingMachineAutomaton.eq_toTreeAut_of_wreathMk
    (g := fun s ↦ if s then TreeAut.Fin2.odometer else 1) (fun s ↦ ?_) b
  cases s with
  | false =>
    change (1 : TreeAut (Fin 2)) = TreeAut.wreathMk 1 1
    exact TreeAut.wreathMk_one.symm
  | true =>
    change TreeAut.Fin2.odometer =
      TreeAut.wreathMk (Equiv.swap 0 1) fun x ↦
        if addingMachineAutomaton.step true x then TreeAut.Fin2.odometer else 1
    conv_lhs => rw [odometer_eq_wreathMk]
    congr 1
    funext x
    fin_cases x <;> rfl

/-- State `false` (`e`) of `addingMachineAutomaton` induces the trivial automorphism `1`. -/
@[simp, grind =] theorem toTreeAut_addingMachineAutomaton_false :
    addingMachineAutomaton.toTreeAut false = 1 :=
  (addingMachineAutomaton_state_eq false).symm

/-- State `true` (`q`) of `addingMachineAutomaton` induces `TreeAut.Fin2.odometer`. -/
@[simp, grind =] theorem toTreeAut_addingMachineAutomaton_true :
    addingMachineAutomaton.toTreeAut true = TreeAut.Fin2.odometer :=
  (addingMachineAutomaton_state_eq true).symm

/-- The active state set of `addingMachineAutomaton` is the singleton `{true}`. -/
@[simp, grind =] theorem activeStateSet_addingMachineAutomaton :
    activeStateSet addingMachineAutomaton = {true} := by
  ext b; cases b <;> simp [TreeAut.Fin2.odometer_ne_one]

/-- The group generated by `addingMachineAutomaton` equals `Subgroup.zpowers TreeAut.Fin2.odometer`.
-/
@[simp] theorem automatonGroup_addingMachineAutomaton :
    addingMachineAutomaton.automatonGroup = Subgroup.zpowers TreeAut.Fin2.odometer := by
  rw [← closure_image_activeStateSet, activeStateSet_addingMachineAutomaton, Set.image_singleton,
    toTreeAut_addingMachineAutomaton_true, Subgroup.zpowers_eq_closure]

/-- Canonical homomorphism `Multiplicative ℤ →* addingMachineAutomaton.automatonGroup` sending
`Multiplicative.ofAdd k` to `TreeAut.Fin2.odometer ^ k`. -/
def addingMachineIntHom : Multiplicative ℤ →* addingMachineAutomaton.automatonGroup where
  toFun k := ⟨TreeAut.Fin2.odometer ^ k.toAdd, by
    rw [automatonGroup_addingMachineAutomaton]
    exact Subgroup.zpow_mem_zpowers _ _⟩
  map_one' := by exact Subtype.ext (by simp)
  map_mul' := by intro x y; exact Subtype.ext (by simp [toAdd_mul, zpow_add])

/-- Evaluation of `addingMachineIntHom` at `Multiplicative.ofAdd k` yields `odometer ^ k`. -/
@[simp, grind =] theorem coe_addingMachineIntHom_ofAdd (k : ℤ) :
    (addingMachineIntHom (Multiplicative.ofAdd k) : TreeAut (Fin 2)) =
      TreeAut.Fin2.odometer ^ k := rfl

/-- Canonical group isomorphism `addingMachineAutomaton.automatonGroup ≃* Multiplicative ℤ` sending
the generator `TreeAut.Fin2.odometer` to `Multiplicative.ofAdd 1`. -/
noncomputable def addingMachineAutomatonGroupMulEquivInt :
    addingMachineAutomaton.automatonGroup ≃* Multiplicative ℤ :=
  (MulEquiv.ofBijective addingMachineIntHom <| by
    refine ⟨fun x y hxy ↦ Multiplicative.toAdd.injective ?_, fun ⟨g, hg⟩ ↦ ?_⟩
    · exact (injective_zpow_iff_not_isOfFinOrder.mpr TreeAut.Fin2.not_isOfFinOrder_odometer)
        (congrArg Subtype.val hxy)
    · rw [automatonGroup_addingMachineAutomaton] at hg
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
      exact ⟨Multiplicative.ofAdd k, rfl⟩).symm

/-- Inverse of `addingMachineAutomatonGroupMulEquivInt` sends `Multiplicative.ofAdd k` to
`odometer ^ k`. -/
@[simp, grind =] theorem addingMachineAutomatonGroupMulEquivInt_symm_apply (k : ℤ) :
    (addingMachineAutomatonGroupMulEquivInt.symm (Multiplicative.ofAdd k) : TreeAut (Fin 2)) =
      TreeAut.Fin2.odometer ^ k := by
  simp [addingMachineAutomatonGroupMulEquivInt]

/-- Little-endian binary natural-number value of a word `w : List (Fin 2)` with lower digits on the
left (`[] ↦ 0`, `x :: w ↦ x.val + 2 * wordToNat w`). -/
def wordToNat : List (Fin 2) → ℕ
  | [] => 0
  | x :: w => x.val + 2 * wordToNat w

/-- `wordToNat` maps the empty word `[]` to `0`. -/
@[simp, grind =] theorem wordToNat_nil : wordToNat [] = 0 := rfl

/-- `wordToNat` maps `x :: w` to `x.val + 2 * wordToNat w`. -/
@[simp, grind =] theorem wordToNat_cons (x : Fin 2) (w : List (Fin 2)) :
    wordToNat (x :: w) = x.val + 2 * wordToNat w := rfl

/-- `wordToNat` on concatenated words `u ++ v` satisfies
`wordToNat (u ++ v) = wordToNat u + 2 ^ u.length * wordToNat v`. -/
theorem wordToNat_append (u v : List (Fin 2)) :
    wordToNat (u ++ v) = wordToNat u + 2 ^ u.length * wordToNat v := by
  induction u with
  | nil => simp
  | cons x u ih =>
    rw [List.cons_append, wordToNat_cons, wordToNat_cons, ih, List.length_cons, Nat.pow_succ',
      Nat.left_distrib, ← Nat.mul_assoc, ← Nat.add_assoc]

/-- For every binary word `w : List (Fin 2)`, `wordToNat w < 2 ^ w.length`. -/
theorem wordToNat_lt_two_pow_length (w : List (Fin 2)) : wordToNat w < 2 ^ w.length := by
  induction w with
  | nil => simp
  | cons x w ih =>
    have hx : x.val < 2 := x.isLt
    rw [wordToNat_cons, List.length_cons, Nat.pow_succ']; omega

/-- Length-`l` little-endian binary word `List.Vector (Fin 2) l` representing `n : Fin (2 ^ l)`. -/
def natToWordVector : (l : ℕ) → Fin (2 ^ l) → List.Vector (Fin 2) l
  | 0, _ => List.Vector.nil
  | l + 1, n =>
    List.Vector.cons ⟨n.val % 2, by exact Nat.mod_lt _ (by omega)⟩
      (natToWordVector l ⟨n.val / 2, by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        simpa [Nat.pow_succ] using n.isLt⟩)

private theorem natToWordVector_wordToNat :
    ∀ {l : ℕ} (v : List.Vector (Fin 2) l),
      natToWordVector l
        ⟨wordToNat v.toList,
          (wordToNat_lt_two_pow_length v.toList).trans_eq (congrArg (2 ^ ·) v.toList_length)⟩ = v
  | 0, v => List.Vector.eq_of_length_zero rfl _ _
  | l + 1, v => by
    obtain ⟨x, u, rfl⟩ := List.Vector.exists_eq_cons v
    have hx : x.val < 2 := x.isLt
    have hmod : (x.val + 2 * wordToNat u.toList) % 2 = x.val := by omega
    have hdiv : (x.val + 2 * wordToNat u.toList) / 2 = wordToNat u.toList := by omega
    dsimp [natToWordVector]
    congr 1
    · exact Fin.ext hmod
    · convert natToWordVector_wordToNat u using 2
      exact Fin.ext hdiv

private theorem wordToNat_natToWordVector :
    ∀ (l : ℕ) (n : Fin (2 ^ l)), wordToNat (natToWordVector l n).toList = n.val
  | 0, n => by
    have hn : n.val < 1 := n.isLt
    change 0 = n.val; omega
  | l + 1, n => by
    dsimp [natToWordVector]
    rw [List.Vector.toList_cons, wordToNat_cons, wordToNat_natToWordVector l]
    exact Nat.mod_add_div n.val 2

/-- Canonical little-endian binary bijection `List.Vector (Fin 2) l ≃ Fin (2 ^ l)` induced by
`wordToNat`. -/
def wordToNatVectorEquiv (l : ℕ) : List.Vector (Fin 2) l ≃ Fin (2 ^ l) where
  toFun v :=
    ⟨wordToNat v.toList, by
      exact (wordToNat_lt_two_pow_length v.toList).trans_eq (congrArg (2 ^ ·) v.toList_length)⟩
  invFun := natToWordVector l
  left_inv := by intro v; exact natToWordVector_wordToNat v
  right_inv := by intro n; exact Fin.ext (wordToNat_natToWordVector l n)

/-- Underlying natural value of `wordToNatVectorEquiv l v` equals `wordToNat v.toList`. -/
@[simp, grind =] theorem wordToNatVectorEquiv_apply_val (l : ℕ) (v : List.Vector (Fin 2) l) :
    (wordToNatVectorEquiv l v).val = wordToNat v.toList := rfl

/-- Exact modular addition law for the binary odometer: on any binary word `w` of length `l`,
`TreeAut.Fin2.odometer` adds `1` modulo `2 ^ w.length` in little-endian binary. -/
theorem wordToNat_odometer (w : List (Fin 2)) :
    wordToNat (TreeAut.Fin2.odometer w) = (wordToNat w + 1) % (2 ^ w.length) := by
  induction w with
  | nil => simp
  | cons x u ih =>
    fin_cases x
    · change wordToNat (TreeAut.Fin2.odometer (0 :: u)) =
        (wordToNat (0 :: u) + 1) % (2 ^ (0 :: u).length)
      rw [TreeAut.Fin2.odometer_zero_cons, wordToNat_cons, wordToNat_cons, List.length_cons,
        Nat.pow_succ']
      have hlt : wordToNat u < 2 ^ u.length := wordToNat_lt_two_pow_length u
      have hsum_lt : (0 : Fin 2).val + 2 * wordToNat u + 1 < 2 * 2 ^ u.length := by
        change 0 + 2 * wordToNat u + 1 < 2 * 2 ^ u.length; omega
      rw [Nat.mod_eq_of_lt hsum_lt]
      change 1 + 2 * wordToNat u = 0 + 2 * wordToNat u + 1; omega
    · change wordToNat (TreeAut.Fin2.odometer (1 :: u)) =
        (wordToNat (1 :: u) + 1) % (2 ^ (1 :: u).length)
      rw [TreeAut.Fin2.odometer_one_cons, wordToNat_cons, wordToNat_cons, ih, List.length_cons,
        Nat.pow_succ']
      have hrew : (1 : Fin 2).val + 2 * wordToNat u + 1 = 2 * (wordToNat u + 1) := by
        change 1 + 2 * wordToNat u + 1 = 2 * (wordToNat u + 1); omega
      rw [hrew, Nat.mul_mod_mul_left]; simp

/-- Active state `true` (`q`) of `addingMachineAutomaton` adds `1` modulo `2 ^ w.length` to the
little-endian binary value of `w`. -/
theorem wordToNat_addingMachineAutomaton_true (w : List (Fin 2)) :
    wordToNat (addingMachineAutomaton.toTreeAut true w) = (wordToNat w + 1) % (2 ^ w.length) := by
  rw [toTreeAut_addingMachineAutomaton_true, wordToNat_odometer]

end AutomataAndAddingMachine

/-! ### 4. Indexed Permutational Wreath Products and Wreath Recursion (Proposition 1) -/

section WreathRecursion

/-- Index action of `h : H` on `Fin d` induced by a left action `[MulAction H X]` and an indexing
`idx : Fin d ≃ X`, characterized by `idx (idxAction idx h i) = h • idx i`. -/
def idxAction {d : ℕ} {H X : Type*} [Monoid H] [MulAction H X] (idx : Fin d ≃ X) (h : H)
    (i : Fin d) : Fin d :=
  idx.symm (h • idx i)

/-- Definitional unfolding of `idxAction idx h i`. -/
theorem idxAction_def {d : ℕ} {H X : Type*} [Monoid H] [MulAction H X] (idx : Fin d ≃ X) (h : H)
    (i : Fin d) : idxAction idx h i = idx.symm (h • idx i) := rfl

/-- Characterizing equation `idx (idxAction idx h i) = h • idx i` for the indexed action. -/
@[simp, grind =] theorem idx_idxAction {d : ℕ} {H X : Type*} [Monoid H] [MulAction H X]
    (idx : Fin d ≃ X) (h : H) (i : Fin d) : idx (idxAction idx h i) = h • idx i :=
  idx.apply_symm_apply _

/-- Indexed constructor for `TauCeti.PermutationWreathProduct G H X` from a top element `α : H`
and an indexed tuple `g : Fin d → G` along `idx : Fin d ≃ X`. -/
def indexedPermWreathMk {d : ℕ} {G H X : Type*} [Group G] [Group H] [MulAction H X]
    (idx : Fin d ≃ X) (α : H) (g : Fin d → G) : TauCeti.PermutationWreathProduct G H X :=
  ⟨fun x ↦ g (idx.symm x), α⟩

/-- Definitional unfolding of `indexedPermWreathMk idx α g`. -/
theorem indexedPermWreathMk_def {d : ℕ} {G H X : Type*} [Group G] [Group H] [MulAction H X]
    (idx : Fin d ≃ X) (α : H) (g : Fin d → G) :
    indexedPermWreathMk idx α g = ⟨fun x ↦ g (idx.symm x), α⟩ := rfl

/-- Base coordinate of `indexedPermWreathMk idx α g` at `idx i` is `g i`. -/
@[simp, grind =] theorem indexedPermWreathMk_left_idx {d : ℕ} {G H X : Type*} [Group G] [Group H]
    [MulAction H X] (idx : Fin d ≃ X) (α : H) (g : Fin d → G) (i : Fin d) :
    (indexedPermWreathMk idx α g).left (idx i) = g i := by
  simp [indexedPermWreathMk]

/-- Top coordinate of `indexedPermWreathMk idx α g` is `α`. -/
@[simp, grind =] theorem indexedPermWreathMk_right {d : ℕ} {G H X : Type*} [Group G] [Group H]
    [MulAction H X] (idx : Fin d ≃ X) (α : H) (g : Fin d → G) :
    (indexedPermWreathMk idx α g).right = α := rfl

/-- Indexed multiplication rule in `TauCeti.PermutationWreathProduct G H X` under the left-action
semidirect convention. -/
@[simp, grind =] theorem indexedPermWreathMk_mul {d : ℕ} {G H X : Type*} [Group G] [Group H]
    [MulAction H X] (idx : Fin d ≃ X) (α β : H) (g f : Fin d → G) :
    indexedPermWreathMk idx α g * indexedPermWreathMk idx β f =
      indexedPermWreathMk idx (α * β) (fun i ↦ g i * f (idxAction idx α⁻¹ i)) := by
  apply SemidirectProduct.ext
  · funext x
    obtain ⟨i, rfl⟩ := idx.surjective x
    simp [indexedPermWreathMk, idxAction]
  · rfl

/-- Diagrammatic indexed constructor in `(TauCeti.PermutationWreathProduct G H X)ᵐᵒᵖ` for
`α : Hᵐᵒᵖ` and `g : Fin d → Gᵐᵒᵖ`, matching the right-composition convention
`α(g₁, …, g_d) · β(f₁, …, f_d) = αβ(g₁ f_{α(1)}, …, g_d f_{α(d)})`. -/
def diagrammaticPermWreathMk {d : ℕ} {G H X : Type*} [Group G] [Group H] [MulAction H X]
    (idx : Fin d ≃ X) (α : Hᵐᵒᵖ) (g : Fin d → Gᵐᵒᵖ) :
    (TauCeti.PermutationWreathProduct G H X)ᵐᵒᵖ :=
  MulOpposite.op ⟨fun x ↦ (g (idx.symm (α.unop⁻¹ • x))).unop, α.unop⟩

/-- Definitional unfolding of `diagrammaticPermWreathMk idx α g`. -/
theorem diagrammaticPermWreathMk_def {d : ℕ} {G H X : Type*} [Group G] [Group H] [MulAction H X]
    (idx : Fin d ≃ X) (α : Hᵐᵒᵖ) (g : Fin d → Gᵐᵒᵖ) :
    diagrammaticPermWreathMk idx α g =
      MulOpposite.op ⟨fun x ↦ (g (idx.symm (α.unop⁻¹ • x))).unop, α.unop⟩ := rfl

/-- Exact diagrammatic multiplication law
`α(g₁, …, g_d) * β(f₁, …, f_d) = (α * β)(g₁ * f_{α(1)}, …, g_d * f_{α(d)})`
in `(TauCeti.PermutationWreathProduct G H X)ᵐᵒᵖ`. -/
@[simp, grind =] theorem diagrammaticPermWreathMk_mul {d : ℕ} {G H X : Type*} [Group G] [Group H]
    [MulAction H X] (idx : Fin d ≃ X) (α β : Hᵐᵒᵖ) (g f : Fin d → Gᵐᵒᵖ) :
    diagrammaticPermWreathMk idx α g * diagrammaticPermWreathMk idx β f =
      diagrammaticPermWreathMk idx (α * β)
        (fun i ↦ g i * f (idxAction idx α.unop i)) := by
  rw [diagrammaticPermWreathMk_def, diagrammaticPermWreathMk_def, diagrammaticPermWreathMk_def,
    ← MulOpposite.op_mul]
  congr 1
  apply SemidirectProduct.ext
  · funext x
    simp [TauCeti.PermutationWreathProduct.mul_left, idxAction, mul_smul]
  · rfl

/-- Tree automorphism `α(f₁, …, f_d) : TreeAut X` assembled along an indexing `idx : Fin d ≃ X`
from `α : Equiv.Perm (Fin d)` and sections `f : Fin d → TreeAut X`. -/
def indexedWreathMk {d : ℕ} {X : Type*} (idx : Fin d ≃ X) (α : Equiv.Perm (Fin d))
    (f : Fin d → TreeAut X) : TreeAut X :=
  TreeAut.wreathMk (idx.permCongr α) (fun x ↦ f (idx.symm x))

/-- Definitional unfolding of `indexedWreathMk idx α f`. -/
theorem indexedWreathMk_def {d : ℕ} {X : Type*} (idx : Fin d ≃ X) (α : Equiv.Perm (Fin d))
    (f : Fin d → TreeAut X) :
    indexedWreathMk idx α f = TreeAut.wreathMk (idx.permCongr α) (fun x ↦ f (idx.symm x)) := rfl

/-- `indexedWreathMk idx α f` acts on `idx i :: w` as `idx (α i) :: f i w`. -/
@[grind =] theorem indexedWreathMk_cons_idx {d : ℕ} {X : Type*} (idx : Fin d ≃ X)
    (α : Equiv.Perm (Fin d)) (f : Fin d → TreeAut X) (i : Fin d) (w : List X) :
    indexedWreathMk idx α f (idx i :: w) = idx (α i) :: f i w := by
  simp [indexedWreathMk]

/-- First-level permutation of `indexedWreathMk idx α f` equals `idx.permCongr α`. -/
@[simp, grind =] theorem firstLevelPerm_indexedWreathMk {d : ℕ} {X : Type*} (idx : Fin d ≃ X)
    (α : Equiv.Perm (Fin d)) (f : Fin d → TreeAut X) :
    (indexedWreathMk idx α f).firstLevelPerm = idx.permCongr α := by
  simp [indexedWreathMk]

/-- Single-letter section of `indexedWreathMk idx α f` at `idx i` is `f i`. -/
@[simp, grind =] theorem restrictLetter_indexedWreathMk_idx {d : ℕ} {X : Type*} (idx : Fin d ≃ X)
    (α : Equiv.Perm (Fin d)) (f : Fin d → TreeAut X) (i : Fin d) :
    (indexedWreathMk idx α f).restrictLetter (idx i) = f i := by
  simp [indexedWreathMk]

/-- Product formula for `indexedWreathMk` in `TreeAut X`. -/
@[simp, grind =] theorem indexedWreathMk_mul {d : ℕ} {X : Type*} (idx : Fin d ≃ X)
    (α β : Equiv.Perm (Fin d)) (f g : Fin d → TreeAut X) :
    indexedWreathMk idx α f * indexedWreathMk idx β g =
      indexedWreathMk idx (α * β) (fun i ↦ f (β i) * g i) := by
  rw [indexedWreathMk_def, indexedWreathMk_def, indexedWreathMk_def, TreeAut.wreathMk_mul]
  congr 1
  · ext x; simp [Equiv.permCongr_apply]
  · funext x; simp [Equiv.permCongr_apply]

/-- Indexed wreath recursion isomorphism
`TreeAut X ≃* TauCeti.WreathProduct (TreeAut X) (Fin d)` associated to an indexing
`idx : Fin d ≃ X`. -/
def wreathRecursionIso {d : ℕ} {X : Type*} (idx : Fin d ≃ X) :
    TreeAut X ≃* TauCeti.WreathProduct (TreeAut X) (Fin d) :=
  TreeAut.wreathMulEquiv.trans (TauCeti.WreathProduct.congr idx.symm)

/-- Definitional unfolding of `wreathRecursionIso idx`. -/
theorem wreathRecursionIso_def {d : ℕ} {X : Type*} (idx : Fin d ≃ X) :
    wreathRecursionIso idx =
      TreeAut.wreathMulEquiv.trans (TauCeti.WreathProduct.congr idx.symm) := rfl

/-- Permutation component `(wreathRecursionIso idx g).right` conjugates `g.firstLevelPerm` via
`idx.symm`. -/
@[simp, grind =] theorem wreathRecursionIso_apply_right {d : ℕ} {X : Type*} (idx : Fin d ≃ X)
    (g : TreeAut X) :
    (wreathRecursionIso idx g).right = idx.symm.permCongr g.firstLevelPerm := by
  simp [wreathRecursionIso]

/-- Action of `(wreathRecursionIso idx g).right` on index `i : Fin d`. -/
@[grind =] theorem wreathRecursionIso_apply_right_apply {d : ℕ} {X : Type*}
    (idx : Fin d ≃ X) (g : TreeAut X) (i : Fin d) :
    (wreathRecursionIso idx g).right i = idx.symm (g.firstLevelPerm (idx i)) := by
  simp [Equiv.permCongr_apply]

/-- Left wreath coordinate `(wreathRecursionIso idx g).left j` equals
`g.restrictLetter (g.firstLevelPerm⁻¹ (idx j))`. -/
@[simp, grind =] theorem wreathRecursionIso_apply_left {d : ℕ} {X : Type*} (idx : Fin d ≃ X)
    (g : TreeAut X) (j : Fin d) :
    (wreathRecursionIso idx g).left j = g.restrictLetter (g.firstLevelPerm⁻¹ (idx j)) := by
  simp [wreathRecursionIso]

/-- Evaluating the section coordinate of `wreathRecursionIso idx g` at `(wreathRecursionIso idx
g).right i` recovers the `i`-th first-level section `g.restrict [idx i]`. -/
@[grind =] theorem wreathRecursionIso_section_at {d : ℕ} {X : Type*} (idx : Fin d ≃ X)
    (g : TreeAut X) (i : Fin d) :
    (wreathRecursionIso idx g).left ((wreathRecursionIso idx g).right i) =
      g.restrict [idx i] := by
  simp [Equiv.Perm.inv_def]

/-- Inverse of `wreathRecursionIso idx` reconstructs `indexedWreathMk idx w.right (fun i ↦ w.left
(w.right i))`. -/
theorem wreathRecursionIso_symm_apply {d : ℕ} {X : Type*} (idx : Fin d ≃ X)
    (w : TauCeti.WreathProduct (TreeAut X) (Fin d)) :
    (wreathRecursionIso idx).symm w = indexedWreathMk idx w.right (fun i ↦ w.left (w.right i)) := by
  rw [MulEquiv.symm_apply_eq]
  apply SemidirectProduct.ext
  · funext j
    obtain ⟨i, rfl⟩ := w.right.surjective j
    simp [Equiv.permCongr_def, Equiv.Perm.inv_def]
  · ext i
    simp

/-- Diagrammatic indexed wreath constructor in `(TreeAut X)ᵐᵒᵖ`. -/
def diagrammaticTreeWreathMk {d : ℕ} {X : Type*} (idx : Fin d ≃ X)
    (α : (Equiv.Perm (Fin d))ᵐᵒᵖ) (f : Fin d → (TreeAut X)ᵐᵒᵖ) : (TreeAut X)ᵐᵒᵖ :=
  MulOpposite.op (indexedWreathMk idx α.unop (fun i ↦ (f i).unop))

/-- Definitional unfolding of `diagrammaticTreeWreathMk idx α f`. -/
theorem diagrammaticTreeWreathMk_def {d : ℕ} {X : Type*} (idx : Fin d ≃ X)
    (α : (Equiv.Perm (Fin d))ᵐᵒᵖ) (f : Fin d → (TreeAut X)ᵐᵒᵖ) :
    diagrammaticTreeWreathMk idx α f =
      MulOpposite.op (indexedWreathMk idx α.unop (fun i ↦ (f i).unop)) := rfl

/-- Diagrammatic wreath product rule in `(TreeAut X)ᵐᵒᵖ`:
`α(g₁, …, g_d) * β(f₁, …, f_d) = (α * β)(g₁ * f_{α(1)}, …, g_d * f_{α(d)})`. -/
@[simp, grind =] theorem diagrammaticTreeWreathMk_mul {d : ℕ} {X : Type*} (idx : Fin d ≃ X)
    (α β : (Equiv.Perm (Fin d))ᵐᵒᵖ) (g f : Fin d → (TreeAut X)ᵐᵒᵖ) :
    diagrammaticTreeWreathMk idx α g * diagrammaticTreeWreathMk idx β f =
      diagrammaticTreeWreathMk idx (α * β) (fun i ↦ g i * f (α.unop i)) := by
  rw [diagrammaticTreeWreathMk_def, diagrammaticTreeWreathMk_def, diagrammaticTreeWreathMk_def,
    ← MulOpposite.op_mul, indexedWreathMk_mul]; rfl

/-- Diagrammatic indexed wreath recursion group isomorphism
`(TreeAut X)ᵐᵒᵖ ≃* (TauCeti.WreathProduct (TreeAut X) (Fin d))ᵐᵒᵖ`. -/
def diagrammaticWreathIso {d : ℕ} {X : Type*} (idx : Fin d ≃ X) :
    (TreeAut X)ᵐᵒᵖ ≃* (TauCeti.WreathProduct (TreeAut X) (Fin d))ᵐᵒᵖ :=
  (wreathRecursionIso idx).op

/-- Definitional unfolding of `diagrammaticWreathIso idx`. -/
theorem diagrammaticWreathIso_def {d : ℕ} {X : Type*} (idx : Fin d ≃ X) :
    diagrammaticWreathIso idx = (wreathRecursionIso idx).op := rfl

/-- `diagrammaticWreathIso idx` maps `MulOpposite.op g` to
`diagrammaticPermWreathMk (Equiv.refl (Fin d))` with top permutation `idx.symm.permCongr
g.firstLevelPerm` and `i`-th section `g.restrict [idx i]`. -/
@[simp, grind =] theorem diagrammaticWreathIso_op_eq {d : ℕ} {X : Type*} (idx : Fin d ≃ X)
    (g : TreeAut X) :
    diagrammaticWreathIso idx (MulOpposite.op g) =
      diagrammaticPermWreathMk (Equiv.refl (Fin d))
        (MulOpposite.op (idx.symm.permCongr g.firstLevelPerm))
        (fun i ↦ MulOpposite.op (g.restrict [idx i])) := by
  change MulOpposite.op (wreathRecursionIso idx g) = _
  rw [diagrammaticPermWreathMk_def]
  congr 1
  apply SemidirectProduct.ext
  · funext j; simp [Equiv.permCongr_def, Equiv.Perm.inv_def]
  · simp

/-- `diagrammaticWreathIso idx` intertwines `diagrammaticTreeWreathMk` with
`diagrammaticPermWreathMk`. -/
@[simp, grind =] theorem diagrammaticWreathIso_treeWreathMk {d : ℕ} {X : Type*} (idx : Fin d ≃ X)
    (α : (Equiv.Perm (Fin d))ᵐᵒᵖ) (f : Fin d → (TreeAut X)ᵐᵒᵖ) :
    diagrammaticWreathIso idx (diagrammaticTreeWreathMk idx α f) =
      diagrammaticPermWreathMk (Equiv.refl (Fin d)) α f := by
  induction α using MulOpposite.rec' with | h α =>
  rw [diagrammaticTreeWreathMk_def, diagrammaticWreathIso_op_eq]
  congr 1
  · congr 1; ext i; simp [Equiv.permCongr_apply]
  · funext i; simp

/-- System of `n` formal wreath recursion equations over an alphabet of size `d`: each state
`i : Fin n` specifies a root permutation `τ_i : Equiv.Perm (Fin d)` and a `d`-tuple of successor
state indices `Fin d → Fin n`. -/
abbrev WreathRecursionSystem (n d : ℕ) : Type :=
  Fin n → Equiv.Perm (Fin d) × (Fin d → Fin n)

/-- Canonical bijection between `n`-state wreath recursion systems over `Fin d` and invertible
Mealy automata `TreeAut.MealyAutomaton (Fin n) X` along an alphabet indexing `idx : Fin d ≃ X`. -/
def wreathRecursionSystemEquivMealy {n d : ℕ} {X : Type*} (idx : Fin d ≃ X) :
    WreathRecursionSystem n d ≃ TreeAut.MealyAutomaton (Fin n) X where
  toFun sys :=
    { output := fun i ↦ idx.permCongr (sys i).1
      step := fun i x ↦ (sys i).2 (idx.symm x) }
  invFun M i := (idx.symm.permCongr (M.output i), fun j ↦ M.step i (idx j))
  left_inv := by
    intro sys
    funext i
    refine Prod.ext ?_ (funext fun j ↦ by simp)
    ext j; simp [Equiv.permCongr_apply]
  right_inv := by
    intro M
    ext i x
    · simp [Equiv.permCongr_apply]
    · simp

/-- Output permutation of `wreathRecursionSystemEquivMealy idx sys` at state `i` is
`idx.permCongr (sys i).1`. -/
@[simp, grind =] theorem output_wreathRecursionSystemEquivMealy {n d : ℕ} {X : Type*}
    (idx : Fin d ≃ X) (sys : WreathRecursionSystem n d) (i : Fin n) :
    (wreathRecursionSystemEquivMealy idx sys).output i = idx.permCongr (sys i).1 := rfl

/-- Transition of `wreathRecursionSystemEquivMealy idx sys` from state `i` on `idx j` is
`(sys i).2 j`. -/
@[simp, grind =] theorem step_wreathRecursionSystemEquivMealy_idx {n d : ℕ} {X : Type*}
    (idx : Fin d ≃ X) (sys : WreathRecursionSystem n d) (i : Fin n) (j : Fin d) :
    (wreathRecursionSystemEquivMealy idx sys).step i (idx j) = (sys i).2 j := by
  simp [wreathRecursionSystemEquivMealy]

/-- Inverse of `wreathRecursionSystemEquivMealy idx` extracts the indexed permutation and section
state indices of `M`. -/
@[simp, grind =] theorem wreathRecursionSystemEquivMealy_symm_apply {n d : ℕ} {X : Type*}
    (idx : Fin d ≃ X) (M : TreeAut.MealyAutomaton (Fin n) X) (i : Fin n) :
    (wreathRecursionSystemEquivMealy idx).symm M i =
      (idx.symm.permCongr (M.output i), fun j ↦ M.step i (idx j)) := rfl

/-- The state automorphisms `(wreathRecursionSystemEquivMealy idx sys).toTreeAut` satisfy the
recurrent wreath equations `g_i = τ_i(g_{h_{i,1}}, …, g_{h_{i,d}})`. -/
theorem toTreeAut_wreathRecursionSystemEquivMealy_eq {n d : ℕ} {X : Type*} (idx : Fin d ≃ X)
    (sys : WreathRecursionSystem n d) (i : Fin n) :
    (wreathRecursionSystemEquivMealy idx sys).toTreeAut i =
      indexedWreathMk idx (sys i).1
        (fun j ↦ (wreathRecursionSystemEquivMealy idx sys).toTreeAut ((sys i).2 j)) := by
  rw [(wreathRecursionSystemEquivMealy idx sys).toTreeAut_eq_wreathMk i, indexedWreathMk_def]; rfl

/-- Every `n`-state wreath recursion system `sys` over `idx : Fin d ≃ X` admits a unique tuple of
tree automorphisms `g : Fin n → TreeAut X` satisfying the system's recurrent wreath equations,
namely `(wreathRecursionSystemEquivMealy idx sys).toTreeAut`. -/
theorem existsUnique_treeAut_of_wreathRecursionSystem {n d : ℕ} {X : Type*} (idx : Fin d ≃ X)
    (sys : WreathRecursionSystem n d) :
    ∃! g : Fin n → TreeAut X,
      ∀ i : Fin n, g i = indexedWreathMk idx (sys i).1 (fun j ↦ g ((sys i).2 j)) := by
  let M := wreathRecursionSystemEquivMealy idx sys
  refine ⟨M.toTreeAut, toTreeAut_wreathRecursionSystemEquivMealy_eq idx sys, fun g hg ↦ ?_⟩
  funext i
  exact M.eq_toTreeAut_of_wreathMk (fun k ↦ by rw [hg k, indexedWreathMk_def]; rfl) i

end WreathRecursion

end Papers.arxiv_1811_02115
