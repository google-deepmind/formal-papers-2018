module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Dagnino, "Coaxioms: flexible
   coinductive definitions by inference systems", arXiv:1808.02943v4,
   https://arxiv.org/abs/1808.02943v4, DOI: https://doi.org/10.23638/LMCS-15(1:26)2019. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.SetTheory.Descriptive.Tree
public import TauCeti.SetTheory.Descriptive.Tree

import Mathlib.Data.List.Chain
import Mathlib.Data.Nat.Find

/-!
# Trees, Graphs, and Limits of Tree Sequences

This module formalizes Section 4.1 (trees, children-injective trees, graphs, and canonical path
expansions) and the tree-order / approximation / limit-of-sequences part of Section 4.3 from
Francesco Dagnino's paper *Coaxioms: flexible coinductive definitions by inference systems*
(`arXiv:1808.02943v4`, DOI `10.23638/LMCS-15(1:26)2019`), under standard Lean axioms.

## Main declarations

* `TreeLanguage`: nonempty prefix-closed subsets of `List A`, with `SetLike`, `PartialOrder`,
  `subAt`, and prefix-chain well-foundedness.
* `AlphabetTree`: labelled trees on an alphabet `A` with labels in `Lbl`, supporting subtrees,
  direct subtrees, branching bounds `IsBranchingLe`, alphabet equivalence `Equiv`, and
  `IsChildrenInjective`.
* `CITree`: canonical children-injective trees represented by a root label and a `TreeLanguage Lbl`,
  with canonical translation `canonicalOfCI` and path-label bijection `labelPathEquiv`.
* `Digraph.IsGraphPath`, `Digraph.pathTree`, `Digraph.directSubtrees_pathTree`, and
  `Digraph.eq_pathTree_of_directSubtrees`: canonical path expansion of a directed graph.
* Courcelle's partial order `≤`, approximations `ApproxLe n` and `ApproxEq n`, and limit
  construction `limSeq` on both `AlphabetTree` and `CITree`, plus `nonCauchyTreeSeq`.

## Source correspondence

* Section 4.1 (`trees-graphs.tex`):
  * Definition 4.1 (`trees-graphs.tex:21-25`): `TreeLanguage`, `AlphabetTree`,
    `AlphabetTree.root`, `CITree`.
  * Definition 4.2 (`trees-graphs.tex:47-50`): `Digraph.ofAdjSet`, `Digraph.adjSet` (wrapping
    Mathlib's `_root_.Digraph`).
  * Theorem 4.3 (`trees-graphs.tex:137-145`): `Digraph.pathTree`, `Digraph.directSubtrees_pathTree`,
    `Digraph.directSubtrees_comp_pathTree`, `Digraph.eq_pathTree_of_directSubtrees`,
    `Digraph.existsUnique_pathTree`.
* Section 4.3 (`proof-trees.tex`): partial order on trees, `ApproxLe`, `ApproxEq`, Theorem 4.13
  (`proof-trees.tex:234-238`, `limSeq` and `existsUnique_limSeq_approxLe`), Corollary 4.14
  (`proof-trees.tex:261-265`, `isLUB_limSeq`), Theorem 4.15 (`proof-trees.tex:297-301`,
  `existsUnique_limSeq_approxEq`), and `nonCauchyTreeSeq`.
-/

public section

namespace Papers.arxiv_1808_02943

open Cardinal Descriptive Function Set

universe u v w

/-! ### Prefix order and tree languages -/

/-- A descriptive tree `L` is a **tree language** when it contains `[]`. -/
def IsTreeLanguage {A : Type*} (L : Descriptive.tree A) : Prop := ([] : List A) ∈ L

/-- Unfolding lemma for `IsTreeLanguage`. -/
@[grind =] theorem isTreeLanguage_def {A : Type*} {L : Descriptive.tree A} :
    IsTreeLanguage L ↔ ([] : List A) ∈ L := Iff.rfl

/-- Containing `[]` is equivalent to nonemptiness for a prefix-closed `Descriptive.tree`. -/
theorem isTreeLanguage_iff_nonempty {A : Type*} {L : Descriptive.tree A} :
    IsTreeLanguage L ↔ (L : Set (List A)).Nonempty :=
  ⟨fun h => ⟨[], h⟩, fun ⟨α, hα⟩ => Descriptive.Tree.mem_of_prefix α.nil_prefix hα⟩

/-- A descriptive tree is a tree language iff it is not `⊥`. -/
theorem isTreeLanguage_iff_ne_bot {A : Type*} {L : Descriptive.tree A} :
    IsTreeLanguage L ↔ L ≠ ⊥ := by
  rw [isTreeLanguage_def, ne_eq, Descriptive.Tree.tree_eq_bot, not_not]

/-- **Definition 4.1** (`trees-graphs.tex:17-25`): a **tree language** on `A`, i.e., a nonempty
prefix-closed set of finite strings. -/
structure TreeLanguage (A : Type u) : Type u where
  /-- The underlying descriptive tree. -/
  toTree : Descriptive.tree A
  /-- A tree language contains `[]`. -/
  root_mem' : ([] : List A) ∈ toTree

namespace TreeLanguage

variable {A : Type u}

instance : SetLike (TreeLanguage A) (List A) where
  coe L := (L.toTree : Set (List A))
  coe_injective L₁ L₂ h := by cases L₁; cases L₂; congr 1; exact SetLike.coe_injective h

instance : PartialOrder (TreeLanguage A) := .ofSetLike (TreeLanguage A)

/-- Membership in `L.toTree` agrees with `SetLike` membership. -/
@[simp, grind =] theorem mem_toTree {L : TreeLanguage A} {α : List A} :
    α ∈ L.toTree ↔ α ∈ L := Iff.rfl

/-- Extensionality for tree languages. -/
@[ext] theorem ext {L₁ L₂ : TreeLanguage A} (h : ∀ α, α ∈ L₁ ↔ α ∈ L₂) : L₁ = L₂ := SetLike.ext h

/-- The empty string `[]` belongs to every tree language. -/
@[simp] theorem root_mem (L : TreeLanguage A) : ([] : List A) ∈ L := L.root_mem'

/-- Order characterization for tree languages via set inclusion. -/
theorem le_def {L₁ L₂ : TreeLanguage A} : L₁ ≤ L₂ ↔ (L₁ : Set (List A)) ⊆ L₂ := Iff.rfl

/-- Prefix closure with respect to list concatenation. -/
theorem mem_of_append {L : TreeLanguage A} {α β : List A} (h : α ++ β ∈ L) : α ∈ L :=
  Descriptive.Tree.mem_of_append h

/-- Prefix closure with respect to `List.IsPrefix`. -/
theorem mem_of_prefix {L : TreeLanguage A} {α β : List A} (hp : α <+: β) (h : β ∈ L) : α ∈ L :=
  Descriptive.Tree.mem_of_prefix hp h

/-- Constructing a `TreeLanguage` from any nonempty `Descriptive.tree`. -/
def ofNonempty {L : Descriptive.tree A} (h : (L : Set (List A)).Nonempty) : TreeLanguage A where
  toTree := L
  root_mem' := isTreeLanguage_iff_nonempty.mpr h

/-- Membership in `TreeLanguage.ofNonempty`. -/
@[simp, grind =] theorem mem_ofNonempty {L : Descriptive.tree A}
    (h : (L : Set (List A)).Nonempty) {α : List A} : α ∈ ofNonempty h ↔ α ∈ L := Iff.rfl

instance : Inhabited (TreeLanguage A) :=
  ⟨{ toTree := ⟨{[]}, fun _ _ h => by simp at h⟩, root_mem' := rfl }⟩

/-- The residual tree language obtained by rooting `L` at a node `α ∈ L`. -/
@[expose] def subAt (L : TreeLanguage A) (α : List A) (hα : α ∈ L) : TreeLanguage A where
  toTree := Descriptive.Tree.subAt L.toTree α
  root_mem' := by simpa using hα

/-- Membership in `L.subAt α hα`. -/
@[simp, grind =] theorem mem_subAt {L : TreeLanguage A} {α : List A} (hα : α ∈ L) {β : List A} :
    β ∈ L.subAt α hα ↔ α ++ β ∈ L := Iff.rfl

/-- Rooting at `[]` returns the original tree language. -/
@[simp] theorem subAt_nil (L : TreeLanguage A) : L.subAt [] L.root_mem = L := by
  cases L; ext α; simp

/-- Iterated `subAt` corresponds to string concatenation. -/
theorem subAt_append (L : TreeLanguage A) {α β : List A} (hα : α ∈ L) (hβ : β ∈ L.subAt α hα) :
    (L.subAt α hα).subAt β hβ = L.subAt (α ++ β) (by simpa using hβ) := by
  cases L; ext γ; simp [List.append_assoc]

/-- A tree language is **well-founded** when its underlying descriptive tree is well-founded. -/
def IsWellFounded (L : TreeLanguage A) : Prop := Descriptive.Tree.IsWellFounded L.toTree

/-- Unfolding lemma for `TreeLanguage.IsWellFounded`. -/
theorem isWellFounded_def {L : TreeLanguage A} :
    L.IsWellFounded ↔ Descriptive.Tree.IsWellFounded L.toTree := Iff.rfl

/-- Every residual tree language of a well-founded tree language is well-founded. -/
theorem IsWellFounded.subAt {L : TreeLanguage A} (hL : L.IsWellFounded) (α : List A)
    (hα : α ∈ L) : (L.subAt α hα).IsWellFounded := Descriptive.Tree.IsWellFounded.subAt hL α

/-- Infinite-branch characterization of well-foundedness for tree languages. -/
theorem isWellFounded_iff_forall_exists_notMem {L : TreeLanguage A} :
    L.IsWellFounded ↔ ∀ f : ℕ → A, ∃ n, List.ofFn (fun i : Fin n => f i) ∉ L :=
  Descriptive.Tree.isWellFounded_iff_forall_exists_notMem

private theorem ofFn_prefix_of_le (f : ℕ → A) {n m : ℕ} (h : n ≤ m) :
    List.ofFn (fun i : Fin n => f i) <+: List.ofFn (fun i : Fin m => f i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h; clear h
  induction k with
  | zero => simp
  | succ k ih =>
    refine ih.trans ?_; rw [← Nat.add_assoc, List.ofFn_succ', List.concat_eq_append]
    exact List.prefix_append _ _

/-- Equivalence between `Descriptive.Tree.IsWellFounded` and finiteness of every prefix-chain
contained in `L`. -/
theorem isWellFounded_iff_prefixChain_finite {L : TreeLanguage A} :
    L.IsWellFounded ↔
      ∀ C : Set (List A), C ⊆ (L : Set (List A)) →
        (∀ x ∈ C, ∀ y ∈ C, x <+: y ∨ y <+: x) → C.Finite := by
  classical
  constructor
  · intro hL C hCL hchain; by_contra hinf
    have hinj : Set.InjOn (List.length : List A → ℕ) C := fun x hx y hy hlen =>
      (hchain x hx y hy).elim (fun hp => hp.eq_of_length hlen)
        fun hp => (hp.eq_of_length hlen.symm).symm
    have hmem_ge : ∀ n : ℕ, ∃ x ∈ C, n ≤ x.length := fun n => by
      by_contra! hlt
      have hsub : (List.length '' C) ⊆ (Finset.range n : Set ℕ) := by
        rintro _ ⟨x, hx, rfl⟩; exact Finset.mem_coe.mpr (Finset.mem_range.mpr (hlt x hx))
      exact hinf (((Finset.finite_toSet _).subset hsub).of_finite_image hinj)
    let w : ℕ → List A := fun n => Classical.choose (hmem_ge n)
    have hw_mem (n : ℕ) : w n ∈ C := (Classical.choose_spec (hmem_ge n)).1
    have hw_len (n : ℕ) : n ≤ (w n).length := (Classical.choose_spec (hmem_ge n)).2
    let f : ℕ → A := fun n => (w (n + 1))[n]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (hw_len _))
    have hbranch (n : ℕ) : List.ofFn (fun i : Fin n => f i) ∈ L := by
      obtain ⟨y, hyC, hylen⟩ := hmem_ge n
      have htake : List.ofFn (fun i : Fin n => f i) = y.take n := by
        refine List.ext_getElem (by simp [hylen]) fun i hi _ => ?_
        have h1 : i < (w (i + 1)).length := lt_of_lt_of_le (Nat.lt_succ_self i) (hw_len (i + 1))
        have h2 : i < y.length := lt_of_lt_of_le (by simpa using hi) hylen
        have hget : (w (i + 1))[i]'h1 = y[i]'h2 :=
          (hchain (w (i + 1)) (hw_mem (i + 1)) y hyC).elim
            (fun hp => hp.getElem h1) fun hp => (hp.getElem h2).symm
        simp [f, List.getElem_take, hget]
      rw [htake]; exact mem_of_prefix (y.take_prefix n) (hCL hyC)
    exact (isWellFounded_iff_forall_exists_notMem.mp hL f).elim fun n hn => hn (hbranch n)
  · intro hchain; rw [isWellFounded_iff_forall_exists_notMem]; by_contra! hbranch
    let g : ℕ → List A := fun n => List.ofFn (fun i : Fin n => hbranch.choose i)
    have hginj : Injective g := fun m n hmn => by simpa [g] using congrArg List.length hmn
    have hsub : Set.range g ⊆ (L : Set (List A)) := by
      rintro _ ⟨n, rfl⟩; exact hbranch.choose_spec n
    have hcomp : ∀ x ∈ Set.range g, ∀ y ∈ Set.range g, x <+: y ∨ y <+: x := by
      rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
      exact (le_total m n).elim (fun h => Or.inl (ofFn_prefix_of_le hbranch.choose h))
        fun h => Or.inr (ofFn_prefix_of_le hbranch.choose h)
    exact (Set.infinite_range_of_injective hginj) (hchain (Set.range g) hsub hcomp)

end TreeLanguage

/-! ### General labelled trees on an alphabet -/

/-- **Definition 4.1** (`trees-graphs.tex:21-25`): a general **tree** over alphabet `A` labelled in
`Lbl` is a function `dom → Lbl` on a tree language `dom : TreeLanguage A`. -/
structure AlphabetTree (A : Type u) (Lbl : Type v) : Type (max u v) where
  /-- The domain of the tree, as a tree language on `A`. -/
  dom : TreeLanguage A
  /-- The labelling function on nodes of `dom`. -/
  label : dom → Lbl

namespace AlphabetTree

variable {A : Type u} {A' : Type w} {Lbl : Type v}

/-- Extensionality for `AlphabetTree` without heterogeneous equality casts. -/
@[ext] theorem ext {t₁ t₂ : AlphabetTree A Lbl} (hdom : t₁.dom = t₂.dom)
    (hlabel : ∀ α (h₁ : α ∈ t₁.dom) (h₂ : α ∈ t₂.dom),
      t₁.label ⟨α, h₁⟩ = t₂.label ⟨α, h₂⟩) : t₁ = t₂ := by
  cases t₁; cases t₂; dsimp at hdom hlabel; subst hdom
  congr 1; funext ⟨α, h⟩; exact hlabel α h h

/-- **Definition 4.1** (`trees-graphs.tex:21-25`): the root label `t([])` of `t`. -/
@[expose] def root (t : AlphabetTree A Lbl) : Lbl := t.label ⟨[], t.dom.root_mem⟩

/-- Unfolding lemma for `AlphabetTree.root`. -/
theorem root_def (t : AlphabetTree A Lbl) : t.root = t.label ⟨[], t.dom.root_mem⟩ := by rfl

/-- Totalized optional label lookup at a candidate path `α : List A`. -/
noncomputable def label? (t : AlphabetTree A Lbl) (α : List A) : Option Lbl := by
  classical
  exact if h : α ∈ t.dom then some (t.label ⟨α, h⟩) else none

/-- On `α ∈ t.dom`, `t.label? α` is `some (t.label ⟨α, h⟩)`. -/
theorem label?_of_mem {t : AlphabetTree A Lbl} {α : List A} (h : α ∈ t.dom) :
    t.label? α = some (t.label ⟨α, h⟩) := by
  unfold label?; classical
  split_ifs; rfl

/-- Outside `t.dom`, `t.label? α` is `none`. -/
theorem label?_of_notMem {t : AlphabetTree A Lbl} {α : List A} (h : α ∉ t.dom) :
    t.label? α = none := by
  unfold label?; classical
  split_ifs; rfl

/-- `t.label? α` is `some` iff `α ∈ t.dom`. -/
@[simp, grind =] theorem label?_isSome {t : AlphabetTree A Lbl} {α : List A} :
    (t.label? α).isSome ↔ α ∈ t.dom := by
  by_cases h : α ∈ t.dom <;> simp [label?_of_mem, label?_of_notMem, h]

/-- `t.label? α = none` iff `α ∉ t.dom`. -/
@[simp, grind =] theorem label?_eq_none {t : AlphabetTree A Lbl} {α : List A} :
    t.label? α = none ↔ α ∉ t.dom := by
  by_cases h : α ∈ t.dom <;> simp [label?_of_mem, label?_of_notMem, h]

/-- Two `AlphabetTree`s are equal iff their optional label maps coincide everywhere. -/
theorem ext_iff_label? {t₁ t₂ : AlphabetTree A Lbl} :
    t₁ = t₂ ↔ ∀ α : List A, t₁.label? α = t₂.label? α := by
  refine ⟨fun h α => h ▸ rfl, fun h => ?_⟩
  have hdom : t₁.dom = t₂.dom := by
    ext α; rw [← label?_isSome (t := t₁), ← label?_isSome (t := t₂), h α]
  exact ext hdom fun α h₁ h₂ =>
    Option.some.inj (by rw [← label?_of_mem h₁, ← label?_of_mem h₂, h α])

/-- The subtree of `t` rooted at `α ∈ t.dom`. -/
@[expose] def subtree (t : AlphabetTree A Lbl) (α : List A) (hα : α ∈ t.dom) :
    AlphabetTree A Lbl where
  dom := t.dom.subAt α hα
  label β := t.label ⟨α ++ β.1, β.2⟩

/-- Domain of `t.subtree α hα`. -/
@[simp, grind =] theorem dom_subtree (t : AlphabetTree A Lbl) (α : List A) (hα : α ∈ t.dom) :
    (t.subtree α hα).dom = t.dom.subAt α hα := by rfl

/-- Label at a node in `t.subtree α hα`. -/
@[simp, grind =] theorem label_subtree (t : AlphabetTree A Lbl) {α : List A} (hα : α ∈ t.dom)
    {β : List A} (hβ : β ∈ (t.subtree α hα).dom) :
    (t.subtree α hα).label ⟨β, hβ⟩ = t.label ⟨α ++ β, hβ⟩ := by rfl

/-- Root label of `t.subtree α hα`. -/
@[simp, grind =] theorem root_subtree (t : AlphabetTree A Lbl) {α : List A} (hα : α ∈ t.dom) :
    (t.subtree α hα).root = t.label ⟨α, hα⟩ := by simp [root, subtree]

/-- The subtree rooted at `[]` is `t` itself. -/
@[simp] theorem subtree_nil (t : AlphabetTree A Lbl) : t.subtree [] t.dom.root_mem = t := by
  ext α h₁ h₂
  · simp
  · exact congrArg t.label (Subtype.ext (List.nil_append α))

/-- Iterated subtrees correspond to path concatenation. -/
theorem subtree_append (t : AlphabetTree A Lbl) {α β : List A} (hα : α ∈ t.dom)
    (hβ : β ∈ (t.subtree α hα).dom) :
    (t.subtree α hα).subtree β hβ = t.subtree (α ++ β) (by simpa using hβ) := by
  ext γ h₁ h₂
  · simp [List.append_assoc]
  · dsimp [subtree]; exact congrArg t.label (Subtype.ext (List.append_assoc α β γ).symm)

/-- The set of children of `α` in `t`, i.e., one-symbol extensions `α ++ [a] ∈ t.dom`. -/
def children (t : AlphabetTree A Lbl) (α : List A) : Set (List A) :=
  { β ∈ t.dom | ∃ a : A, β = α ++ [a] }

/-- Membership in `t.children α`. -/
@[simp, grind =] theorem mem_children {t : AlphabetTree A Lbl} {α β : List A} :
    β ∈ t.children α ↔ β ∈ t.dom ∧ ∃ a : A, β = α ++ [a] := Iff.rfl

/-- A string outside `t.dom` has no children in `t`. -/
theorem children_eq_empty_of_notMem {t : AlphabetTree A Lbl} {α : List A} (hα : α ∉ t.dom) :
    t.children α = ∅ := by
  ext β; simp only [mem_children, Set.mem_empty_iff_false, iff_false, not_and]
  rintro hβ ⟨a, rfl⟩; exact hα (t.dom.mem_of_append hβ)

/-- The set of direct subtrees of `t`, i.e., subtrees rooted at paths of length `1`. -/
def directSubtrees (t : AlphabetTree A Lbl) : Set (AlphabetTree A Lbl) :=
  { s | ∃ (α : List A) (hα : α ∈ t.dom), α.length = 1 ∧ s = t.subtree α hα }

/-- Characterization of `t.directSubtrees` via one-symbol paths `[a]`. -/
theorem mem_directSubtrees_iff {t s : AlphabetTree A Lbl} :
    s ∈ t.directSubtrees ↔ ∃ (a : A) (ha : [a] ∈ t.dom), s = t.subtree [a] ha :=
  ⟨fun ⟨_, hα, hl, hs⟩ => by obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl; exact ⟨a, hα, hs⟩,
   fun ⟨a, ha, hs⟩ => ⟨[a], ha, rfl, hs⟩⟩

/-- The depth of a node `α` is its length. -/
def nodeDepth (α : List A) : ℕ := α.length

/-- Truncated domain of `t` at depth `≤ n`. -/
@[expose] def domTrunc (t : AlphabetTree A Lbl) (n : ℕ) : Set (List A) :=
  { α ∈ t.dom | α.length ≤ n }

/-- Membership in `AlphabetTree.domTrunc`. -/
@[simp, grind =] theorem mem_domTrunc {t : AlphabetTree A Lbl} {n : ℕ} {α : List A} :
    α ∈ t.domTrunc n ↔ α ∈ t.dom ∧ α.length ≤ n := Iff.rfl

/-- The root belongs to `t.domTrunc n` for every `n`. -/
theorem nil_mem_domTrunc (t : AlphabetTree A Lbl) (n : ℕ) : [] ∈ t.domTrunc n :=
  ⟨t.dom.root_mem, Nat.zero_le n⟩

/-- `t.domTrunc` is monotone in `n`. -/
theorem domTrunc_mono_level {t : AlphabetTree A Lbl} {k n : ℕ} (h : k ≤ n) :
    t.domTrunc k ⊆ t.domTrunc n := fun _ ⟨hm, hl⟩ => ⟨hm, hl.trans h⟩

/-- `t.dom` is the union of all finite-depth truncations `t.domTrunc n`. -/
theorem iUnion_domTrunc (t : AlphabetTree A Lbl) :
    (⋃ n : ℕ, t.domTrunc n) = (t.dom : Set (List A)) := by
  ext α; simp only [Set.mem_iUnion, mem_domTrunc, SetLike.mem_coe]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨α.length, h, le_rfl⟩⟩

/-- A tree is **well-founded** when its domain tree language is well-founded. -/
def IsWellFounded (t : AlphabetTree A Lbl) : Prop := t.dom.IsWellFounded

/-- Unfolding lemma for `AlphabetTree.IsWellFounded`. -/
theorem isWellFounded_def {t : AlphabetTree A Lbl} :
    t.IsWellFounded ↔ t.dom.IsWellFounded := Iff.rfl

/-- Every subtree of a well-founded tree is well-founded. -/
theorem IsWellFounded.subtree {t : AlphabetTree A Lbl} (ht : t.IsWellFounded) (α : List A)
    (hα : α ∈ t.dom) : (t.subtree α hα).IsWellFounded := TreeLanguage.IsWellFounded.subAt ht α hα

/-- A tree has **branching at most `κ`** when every node has at most `κ` children. -/
def IsBranchingLe (t : AlphabetTree A Lbl) (κ : Cardinal.{u}) : Prop :=
  ∀ α ∈ t.dom, #(t.children α) ≤ κ

/-- Unfolding lemma for `AlphabetTree.IsBranchingLe`. -/
theorem isBranchingLe_def {t : AlphabetTree A Lbl} {κ : Cardinal.{u}} :
    t.IsBranchingLe κ ↔ ∀ α ∈ t.dom, #(t.children α) ≤ κ := Iff.rfl

/-- Bounding children on all strings `α : List A` is equivalent to `IsBranchingLe`. -/
theorem isBranchingLe_iff_forall {t : AlphabetTree A Lbl} {κ : Cardinal.{u}} :
    t.IsBranchingLe κ ↔ ∀ α : List A, #(t.children α) ≤ κ := by
  refine ⟨fun ht α => ?_, fun h α _ => h α⟩
  by_cases hα : α ∈ t.dom
  · exact ht α hα
  · simp [children_eq_empty_of_notMem hα]

/-- Every tree over alphabet `A` has branching bounded by `#A`. -/
theorem isBranchingLe_cardinalMk (t : AlphabetTree A Lbl) : t.IsBranchingLe #A := by
  intro α _
  refine Cardinal.mk_le_of_injective (f := fun β : t.children α =>
    β.1.getLast (by rintro hnil; obtain ⟨_, a, ha⟩ := β.2; simp [hnil] at ha)) ?_
  rintro ⟨β₁, h₁, a₁, rfl⟩ ⟨β₂, h₂, a₂, rfl⟩ heq
  simp only [List.getLast_concat] at heq; subst heq; rfl

/-- Monotonicity of `IsBranchingLe` in the cardinal bound. -/
theorem IsBranchingLe.mono {t : AlphabetTree A Lbl} {κ₁ κ₂ : Cardinal.{u}}
    (ht : t.IsBranchingLe κ₁) (h : κ₁ ≤ κ₂) : t.IsBranchingLe κ₂ := fun α hα => (ht α hα).trans h

/-- If `#A ≤ κ`, every tree over `A` is `κ`-branching. -/
theorem isBranchingLe_of_le_cardinalMk (t : AlphabetTree A Lbl) {κ : Cardinal.{u}}
    (h : #A ≤ κ) : t.IsBranchingLe κ := t.isBranchingLe_cardinalMk.mono h

/-- Relabel the alphabet of a tree along an equivalence `b : A ≃ A'`. -/
@[expose] def mapAlphabet (b : A ≃ A') (t : AlphabetTree A Lbl) : AlphabetTree A' Lbl where
  dom :=
    { toTree :=
        ⟨(List.map b.symm) ⁻¹' t.dom.toTree, fun x a hx => by
          change (x ++ [a]).map b.symm ∈ (t.dom.toTree : Set (List A)) at hx
          rw [List.map_append, List.map_singleton] at hx; exact t.dom.toTree.prop hx⟩
      root_mem' := by
        change ([] : List A').map b.symm ∈ (t.dom.toTree : Set (List A))
        rw [List.map_nil]; exact t.dom.root_mem' }
  label β := t.label ⟨β.1.map b.symm, β.2⟩

/-- Domain membership under `mapAlphabet`. -/
@[simp, grind =] theorem mem_dom_mapAlphabet {b : A ≃ A'} {t : AlphabetTree A Lbl} {β : List A'} :
    β ∈ (t.mapAlphabet b).dom ↔ β.map b.symm ∈ t.dom := Iff.rfl

/-- Mapping a string along `b` sends `t.dom` into `(t.mapAlphabet b).dom`. -/
theorem map_mem_dom_mapAlphabet {b : A ≃ A'} {t : AlphabetTree A Lbl} {α : List A} :
    α.map b ∈ (t.mapAlphabet b).dom ↔ α ∈ t.dom := by simp [List.map_map, Function.comp_def]

/-- Label evaluation under `mapAlphabet`. -/
@[simp] theorem label_mapAlphabet {b : A ≃ A'} {t : AlphabetTree A Lbl} {β : List A'}
    (hβ : β ∈ (t.mapAlphabet b).dom) :
    (t.mapAlphabet b).label ⟨β, hβ⟩ = t.label ⟨β.map b.symm, mem_dom_mapAlphabet.mp hβ⟩ := by rfl

/-- Mapping along `_root_.Equiv.refl A` is the identity. -/
@[simp] theorem mapAlphabet_refl (t : AlphabetTree A Lbl) :
    t.mapAlphabet (_root_.Equiv.refl A) = t := by cases t; ext α h₁ h₂ <;> simp

/-- Composition of `mapAlphabet` along `Equiv.trans`. -/
theorem mapAlphabet_trans {A'' : Type*} (b₁ : A ≃ A') (b₂ : A' ≃ A'') (t : AlphabetTree A Lbl) :
    (t.mapAlphabet b₁).mapAlphabet b₂ = t.mapAlphabet (b₁.trans b₂) := by
  ext γ h₁ h₂ <;> simp [List.map_map, Function.comp_def]

/-- Equivalence of trees up to a bijection between their alphabets. -/
@[expose] def Equiv (t₁ : AlphabetTree A Lbl) (t₂ : AlphabetTree A' Lbl) : Prop :=
  ∃ b : A ≃ A', t₂ = t₁.mapAlphabet b

/-- Reflexivity of `AlphabetTree.Equiv`. -/
theorem Equiv.refl (t : AlphabetTree A Lbl) : t.Equiv t :=
  ⟨_root_.Equiv.refl A, t.mapAlphabet_refl.symm⟩

/-- Symmetry of `AlphabetTree.Equiv`. -/
theorem Equiv.symm {t₁ : AlphabetTree A Lbl} {t₂ : AlphabetTree A' Lbl} (h : t₁.Equiv t₂) :
    t₂.Equiv t₁ := by
  obtain ⟨b, rfl⟩ := h
  exact ⟨b.symm, by rw [mapAlphabet_trans, _root_.Equiv.self_trans_symm, mapAlphabet_refl]⟩

/-- Transitivity of `AlphabetTree.Equiv`. -/
theorem Equiv.trans {A'' : Type*} {t₁ : AlphabetTree A Lbl} {t₂ : AlphabetTree A' Lbl}
    {t₃ : AlphabetTree A'' Lbl} (h₁ : t₁.Equiv t₂) (h₂ : t₂.Equiv t₃) : t₁.Equiv t₃ := by
  obtain ⟨b₁, rfl⟩ := h₁; obtain ⟨b₂, rfl⟩ := h₂; exact ⟨b₁.trans b₂, mapAlphabet_trans b₁ b₂ t₁⟩

/-- Explicit characterization of `AlphabetTree.Equiv`. -/
theorem equiv_iff_exists_equiv {t₁ : AlphabetTree A Lbl} {t₂ : AlphabetTree A' Lbl} :
    t₁.Equiv t₂ ↔
      ∃ b : A ≃ A', (∀ α, α ∈ t₁.dom ↔ α.map b ∈ t₂.dom) ∧
        ∀ α (h₁ : α ∈ t₁.dom) (h₂ : α.map b ∈ t₂.dom),
          t₁.label ⟨α, h₁⟩ = t₂.label ⟨α.map b, h₂⟩ := by
  refine ⟨?_, fun ⟨b, hdom, hlbl⟩ => ⟨b, ?_⟩⟩
  · rintro ⟨b, rfl⟩
    exact ⟨b, fun α => (map_mem_dom_mapAlphabet (b := b)).symm, fun α h₁ h₂ => by
      simp [List.map_map, Function.comp_def]⟩
  · ext β h₂ h₁
    · simpa [List.map_map, Function.comp_def] using (hdom (β.map b.symm)).symm
    · have hβ : β.map b.symm ∈ t₁.dom := mem_dom_mapAlphabet.mp h₁
      have hmap : (β.map b.symm).map b = β := by simp [List.map_map, Function.comp_def]
      simpa [hmap] using (hlbl (β.map b.symm) hβ (by simpa [hmap] using h₂)).symm

/-! ### Children-injective trees and label-path maps -/

/-- A tree `t` is **children injective** if distinct children of any node `α ∈ t.dom` carry
distinct labels. -/
@[expose] def IsChildrenInjective (t : AlphabetTree A Lbl) : Prop :=
  ∀ α, α ∈ t.dom → ∀ (a b : A) (ha : α ++ [a] ∈ t.dom) (hb : α ++ [b] ∈ t.dom),
    t.label ⟨α ++ [a], ha⟩ = t.label ⟨α ++ [b], hb⟩ → a = b

/-- Unfolding lemma for `AlphabetTree.IsChildrenInjective`. -/
theorem isChildrenInjective_def {t : AlphabetTree A Lbl} :
    t.IsChildrenInjective ↔
      ∀ α, α ∈ t.dom → ∀ (a b : A) (ha : α ++ [a] ∈ t.dom) (hb : α ++ [b] ∈ t.dom),
        t.label ⟨α ++ [a], ha⟩ = t.label ⟨α ++ [b], hb⟩ → a = b := Iff.rfl

/-- Every subtree of a children-injective tree is children-injective. -/
theorem IsChildrenInjective.subtree {t : AlphabetTree A Lbl} (ht : t.IsChildrenInjective)
    (α : List A) (hα : α ∈ t.dom) : (t.subtree α hα).IsChildrenInjective := by
  intro β hβ a b ha hb heq
  have ha' : (α ++ β) ++ [a] ∈ t.dom := by simpa [List.append_assoc] using ha
  have hb' : (α ++ β) ++ [b] ∈ t.dom := by simpa [List.append_assoc] using hb
  refine ht (α ++ β) hβ a b ha' hb' ?_
  rw [show (⟨(α ++ β) ++ [a], ha'⟩ : t.dom) = ⟨α ++ (β ++ [a]), ha⟩ from
      Subtype.ext (List.append_assoc α β [a]),
    show (⟨(α ++ β) ++ [b], hb'⟩ : t.dom) = ⟨α ++ (β ++ [b]), hb⟩ from
      Subtype.ext (List.append_assoc α β [b])]
  exact heq

/-- In a children-injective tree, the cardinality of children at any node is bounded by `#Lbl`. -/
theorem IsChildrenInjective.cardinalMk_children_le {t : AlphabetTree A Lbl}
    (ht : t.IsChildrenInjective) (α : List A) :
    Cardinal.lift.{v} #(t.children α) ≤ Cardinal.lift.{u} #Lbl := by
  by_cases hα : α ∈ t.dom
  · rw [Cardinal.lift_mk_le']; refine ⟨⟨fun β => t.label ⟨β.1, β.2.1⟩, ?_⟩⟩
    rintro ⟨β₁, h₁, a₁, rfl⟩ ⟨β₂, h₂, a₂, rfl⟩ heq
    have hab := ht α hα a₁ a₂ h₁ h₂ heq; subst hab; rfl
  · simp [children_eq_empty_of_notMem hα]

/-- In the same universe, a children-injective tree has branching bounded by `#Lbl`. -/
theorem IsChildrenInjective.isBranchingLe_cardinalMk {A Lbl : Type u} {t : AlphabetTree A Lbl}
    (ht : t.IsChildrenInjective) : t.IsBranchingLe #Lbl := fun α _ => by
  simpa using ht.cardinalMk_children_le α

/-- The path of node labels encountered after the root along `α : List A`. -/
noncomputable def labelPath (t : AlphabetTree A Lbl) (α : List A) : List Lbl :=
  (List.range α.length).filterMap fun i => t.label? (α.take (i + 1))

/-- `labelPath` sends `[]` to `[]`. -/
@[simp] theorem labelPath_nil (t : AlphabetTree A Lbl) : t.labelPath [] = [] := by rfl

/-- Recursive step for `labelPath` on `α ++ [a] ∈ t.dom`. -/
theorem labelPath_append_singleton (t : AlphabetTree A Lbl) {α : List A} {a : A}
    (h : α ++ [a] ∈ t.dom) :
    t.labelPath (α ++ [a]) = t.labelPath α ++ [t.label ⟨α ++ [a], h⟩] := by
  unfold labelPath
  rw [List.length_append, List.length_singleton, List.range_succ, List.filterMap_append]
  have h1 : (List.range α.length).filterMap (fun i => t.label? ((α ++ [a]).take (i + 1))) =
      (List.range α.length).filterMap (fun i => t.label? (α.take (i + 1))) :=
    List.filterMap_congr fun i hi => by
      rw [List.take_append_of_le_length (Nat.succ_le_of_lt (List.mem_range.mp hi))]
  have htake : (α ++ [a]).take (α.length + 1) = α ++ [a] := List.take_of_length_le (by simp)
  rw [h1]; simp [htake, label?_of_mem h]

/-- `labelPath` respects concatenation inside `t.dom`. -/
theorem labelPath_append (t : AlphabetTree A Lbl) {α β : List A} (hα : α ∈ t.dom)
    (hαβ : α ++ β ∈ t.dom) :
    t.labelPath (α ++ β) = t.labelPath α ++ (t.subtree α hα).labelPath β := by
  induction β using List.reverseRecOn with
  | nil => simp
  | append_singleton β b ih =>
    rw [← List.append_assoc] at hαβ ⊢
    have hαβ' : α ++ β ∈ t.dom := t.dom.mem_of_append hαβ
    have hβb : β ++ [b] ∈ (t.subtree α hα).dom := by simpa [List.append_assoc] using hαβ
    rw [t.labelPath_append_singleton hαβ, ih hαβ',
      (t.subtree α hα).labelPath_append_singleton hβb, List.append_assoc]
    simp only [List.append_cancel_left_eq, List.cons.injEq, and_true]
    rw [label_subtree]; exact congrArg t.label (Subtype.ext (List.append_assoc α β [b]))

/-- `labelPath` preserves string length on `t.dom`. -/
theorem labelPath_length (t : AlphabetTree A Lbl) {α : List A} (hα : α ∈ t.dom) :
    (t.labelPath α).length = α.length := by
  induction α using List.reverseRecOn with
  | nil => simp
  | append_singleton α a ih =>
    rw [t.labelPath_append_singleton hα, List.length_append, ih (t.dom.mem_of_append hα),
      List.length_singleton, List.length_append, List.length_singleton]

/-- On a children-injective tree, `labelPath` is injective on `t.dom`. -/
theorem labelPath_injOn {t : AlphabetTree A Lbl} (ht : t.IsChildrenInjective) :
    Set.InjOn t.labelPath t.dom := by
  have aux : ∀ n : ℕ, ∀ α ∈ t.dom, ∀ β ∈ t.dom,
      α.length = n → β.length = n → t.labelPath α = t.labelPath β → α = β := by
    intro n; induction n with
    | zero =>
      intro α _ β _ ha hb _; rw [List.length_eq_zero_iff.mp ha, List.length_eq_zero_iff.mp hb]
    | succ n ih =>
      intro α hα β hβ ha hb heq
      obtain ⟨α', a, rfl⟩ := List.eq_nil_or_concat α |>.resolve_left (by rintro rfl; simp at ha)
      obtain ⟨β', b, rfl⟩ := List.eq_nil_or_concat β |>.resolve_left (by rintro rfl; simp at hb)
      simp_rw [List.concat_eq_append] at hα hβ ha hb heq ⊢
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at ha hb
      rw [t.labelPath_append_singleton hα, t.labelPath_append_singleton hβ] at heq
      have hα' := t.dom.mem_of_append hα; have hβ' := t.dom.mem_of_append hβ
      have h1 : (t.labelPath α').length = (t.labelPath β').length := by
        rw [t.labelPath_length hα', t.labelPath_length hβ', ha, hb]
      have hpref_eq := ih α' hα' β' hβ' ha hb (List.append_inj heq h1).1
      subst hpref_eq
      have hab := ht α' hα' a b hα hβ (List.singleton_injective (List.append_inj heq h1).2)
      subst hab; rfl
  intro α hα β hβ heq
  exact aux α.length α hα β hβ rfl
    (by rw [← t.labelPath_length hα, ← t.labelPath_length hβ, heq]) heq

/-- On a children-injective tree, `labelPath` reflects and preserves prefix order on `t.dom`. -/
theorem labelPath_prefix_iff {t : AlphabetTree A Lbl} (ht : t.IsChildrenInjective)
    {α β : List A} (hα : α ∈ t.dom) (hβ : β ∈ t.dom) :
    α <+: β ↔ t.labelPath α <+: t.labelPath β := by
  constructor
  · rintro ⟨γ, rfl⟩; rw [t.labelPath_append hα hβ]; exact List.prefix_append _ _
  · intro hp
    have hlen : α.length ≤ β.length := by
      simpa [t.labelPath_length hα, t.labelPath_length hβ] using hp.length_le
    have htake_mem : β.take α.length ∈ t.dom := t.dom.mem_of_prefix (β.take_prefix α.length) hβ
    have hp_take : t.labelPath (β.take α.length) <+: t.labelPath β := by
      obtain ⟨γ, hγ⟩ := β.take_prefix α.length
      have hp' : t.labelPath (β.take α.length) <+: t.labelPath (β.take α.length ++ γ) := by
        rw [t.labelPath_append htake_mem (by rw [hγ]; exact hβ)]; exact List.prefix_append _ _
      rwa [hγ] at hp'
    have hlen_eq : (t.labelPath α).length = (t.labelPath (β.take α.length)).length := by
      rw [t.labelPath_length hα, t.labelPath_length htake_mem, List.length_take_of_le hlen]
    have hlp_eq : t.labelPath α = t.labelPath (β.take α.length) := by
      obtain ⟨u, hu⟩ := hp; obtain ⟨v, hv⟩ := hp_take
      have h1 : (t.labelPath β).take (t.labelPath α).length = t.labelPath α := by
        rw [← hu, List.take_left]
      have h2 : (t.labelPath β).take (t.labelPath (β.take α.length)).length =
          t.labelPath (β.take α.length) := by rw [← hv, List.take_left]
      rw [← h1, hlen_eq, h2]
    rw [t.labelPath_injOn ht hα htake_mem hlp_eq]; exact β.take_prefix α.length

/-- The image of `t.dom` under `labelPath` forms a `TreeLanguage Lbl`. -/
@[expose] noncomputable def labelPathLanguage (t : AlphabetTree A Lbl) : TreeLanguage Lbl where
  toTree :=
    ⟨{ γ : List Lbl | ∃ α ∈ t.dom, t.labelPath α = γ }, by
      rintro γ l ⟨α, hα, heq⟩
      have hne : α ≠ [] := by rintro rfl; simp at heq
      obtain ⟨α', a, hαeq⟩ := List.eq_nil_or_concat α |>.resolve_left hne
      rw [List.concat_eq_append] at hαeq; subst hαeq
      have hα' : α' ∈ t.dom := t.dom.mem_of_append hα
      rw [t.labelPath_append_singleton hα] at heq
      have hlen : (t.labelPath α').length = γ.length := by simpa using congrArg List.length heq
      exact ⟨α', hα', (List.append_inj heq.symm hlen.symm).1.symm⟩⟩
  root_mem' := ⟨[], t.dom.root_mem, t.labelPath_nil⟩

/-- Membership in `t.labelPathLanguage`. -/
@[simp, grind =] theorem mem_labelPathLanguage {t : AlphabetTree A Lbl} {γ : List Lbl} :
    γ ∈ t.labelPathLanguage ↔ ∃ α ∈ t.dom, t.labelPath α = γ := Iff.rfl

end AlphabetTree

/-! ### Canonical children-injective trees (`CITree`) -/

/-- **Definition 4.1** (`trees-graphs.tex:21-25, 91-114`): canonical representation of a
**children-injective tree** labelled in `Lbl` as a root label and a path tree language. -/
@[ext]
structure CITree (Lbl : Type u) : Type u where
  /-- The label of the root node `[]`. -/
  root : Lbl
  /-- The tree language of non-root label paths in the tree. -/
  paths : TreeLanguage Lbl

namespace CITree

variable {Lbl : Type u}

/-- Domain tree language of a `CITree`. -/
def dom (t : CITree Lbl) : TreeLanguage Lbl := t.paths

/-- Unfolding lemma for `CITree.dom`. -/
@[grind =] theorem dom_def (t : CITree Lbl) : t.dom = t.paths := by rfl

/-- Canonical node label on `α : List Lbl`: `t.root` on `[]`, last element otherwise. -/
@[expose] def nodeLabel (t : CITree Lbl) (α : List Lbl) : Lbl := α.getLast?.getD t.root

/-- `nodeLabel` at `[]` is `t.root`. -/
@[simp, grind =] theorem nodeLabel_nil (t : CITree Lbl) : t.nodeLabel [] = t.root := by rfl

/-- `nodeLabel` at `α ++ [a]` is `a`. -/
@[simp, grind =] theorem nodeLabel_append_singleton (t : CITree Lbl) (α : List Lbl) (a : Lbl) :
    t.nodeLabel (α ++ [a]) = a := by simp [nodeLabel]

/-- `nodeLabel` at singleton `[a]` is `a`. -/
@[simp, grind =] theorem nodeLabel_singleton (t : CITree Lbl) (a : Lbl) :
    t.nodeLabel [a] = a := by simp [nodeLabel]

/-- Convert a `CITree Lbl` into an `AlphabetTree Lbl Lbl`. -/
@[expose] def toAlphabetTree (t : CITree Lbl) : AlphabetTree Lbl Lbl where
  dom := t.paths
  label α := t.nodeLabel α.1

/-- The root of `t.toAlphabetTree` is `t.root`. -/
@[simp] theorem root_toAlphabetTree (t : CITree Lbl) : t.toAlphabetTree.root = t.root := by rfl

/-- `toAlphabetTree` is injective. -/
theorem toAlphabetTree_inj : Injective (toAlphabetTree : CITree Lbl → AlphabetTree Lbl Lbl) := by
  intro t₁ t₂ h; ext1; exacts [congrArg AlphabetTree.root h, congrArg AlphabetTree.dom h]

/-- Every `CITree` realizes a children-injective `AlphabetTree`. -/
theorem toAlphabetTree_isChildrenInjective (t : CITree Lbl) :
    t.toAlphabetTree.IsChildrenInjective := by
  cases t; exact fun _ _ _ _ _ _ heq => by simpa [toAlphabetTree] using heq

/-- Every `CITree` has branching bounded by `#Lbl`. -/
theorem toAlphabetTree_isBranchingLe (t : CITree Lbl) : t.toAlphabetTree.IsBranchingLe #Lbl :=
  t.toAlphabetTree.isBranchingLe_cardinalMk

/-- `labelPath` on `t.toAlphabetTree` is the identity on `t.paths`. -/
@[simp] theorem labelPath_toAlphabetTree (t : CITree Lbl) {α : List Lbl} (hα : α ∈ t.paths) :
    t.toAlphabetTree.labelPath α = α := by
  induction α using List.reverseRecOn with
  | nil => simp
  | append_singleton α a ih =>
    rw [t.toAlphabetTree.labelPath_append_singleton hα, ih (t.paths.mem_of_append hα)]
    simp [toAlphabetTree]

/-- Subtree of a `CITree` rooted at `α ∈ t.paths`. -/
@[expose] def subtree (t : CITree Lbl) (α : List Lbl) (hα : α ∈ t.paths) : CITree Lbl where
  root := t.nodeLabel α
  paths := t.paths.subAt α hα

/-- Root of `t.subtree α hα`. -/
@[simp, grind =] theorem root_subtree (t : CITree Lbl) {α : List Lbl} (hα : α ∈ t.paths) :
    (t.subtree α hα).root = t.nodeLabel α := by rfl

/-- Paths of `t.subtree α hα`. -/
@[simp, grind =] theorem paths_subtree (t : CITree Lbl) {α : List Lbl} (hα : α ∈ t.paths) :
    (t.subtree α hα).paths = t.paths.subAt α hα := by rfl

/-- Subtree at `[]` is `t`. -/
@[simp] theorem subtree_nil (t : CITree Lbl) : t.subtree [] t.paths.root_mem = t := by
  cases t; ext <;> simp

/-- Iterated subtrees of a `CITree` correspond to path concatenation. -/
theorem subtree_append (t : CITree Lbl) {α β : List Lbl} (hα : α ∈ t.paths)
    (hβ : β ∈ (t.subtree α hα).paths) :
    (t.subtree α hα).subtree β hβ = t.subtree (α ++ β) (by simpa using hβ) := by
  ext
  · cases β using List.reverseRecOn with
    | nil => simp | append_singleton β b => simp [← List.append_assoc]
  · simp [List.append_assoc]

/-- `toAlphabetTree` commutes with `subtree`. -/
theorem toAlphabetTree_subtree (t : CITree Lbl) {α : List Lbl} (hα : α ∈ t.paths) :
    (t.subtree α hα).toAlphabetTree = t.toAlphabetTree.subtree α hα := by
  ext β h₁ h₂
  · rfl
  · dsimp [toAlphabetTree, AlphabetTree.subtree]; cases β using List.reverseRecOn with
    | nil => simp | append_singleton β b => simp [← List.append_assoc]

/-- Child labels of node `α` in a `CITree`. -/
@[expose] def children (t : CITree Lbl) (α : List Lbl) : Set Lbl := { a | α ++ [a] ∈ t.paths }

/-- Membership in `CITree.children`. -/
@[simp, grind =] theorem mem_children {t : CITree Lbl} {α : List Lbl} {a : Lbl} :
    a ∈ t.children α ↔ α ++ [a] ∈ t.paths := Iff.rfl

/-- The set of direct subtrees of a `CITree`. -/
@[expose] def directSubtrees (t : CITree Lbl) : Set (CITree Lbl) :=
  { s | ∃ (a : Lbl) (ha : [a] ∈ t.paths), s = t.subtree [a] ha }

/-- Unfolding lemma for `CITree.directSubtrees`. -/
theorem directSubtrees_def (t : CITree Lbl) :
    t.directSubtrees = { s | ∃ (a : Lbl) (ha : [a] ∈ t.paths), s = t.subtree [a] ha } := by rfl

/-- Characterization of `CITree.directSubtrees` via `t.children []`. -/
theorem directSubtrees_iff {t s : CITree Lbl} :
    s ∈ t.directSubtrees ↔ ∃ (a : Lbl) (ha : a ∈ t.children []), s = t.subtree [a] ha := by
  simp [directSubtrees]

/-- Direct subtrees of `t` match direct subtrees of `t.toAlphabetTree`. -/
theorem toAlphabetTree_mem_directSubtrees_iff {t s : CITree Lbl} :
    s ∈ t.directSubtrees ↔ s.toAlphabetTree ∈ t.toAlphabetTree.directSubtrees := by
  rw [directSubtrees_iff, AlphabetTree.mem_directSubtrees_iff]
  exact ⟨fun ⟨a, ha, hs⟩ => ⟨a, ha, hs ▸ toAlphabetTree_subtree t ha⟩,
    fun ⟨a, ha, hs⟩ => ⟨a, ha, toAlphabetTree_inj (by rw [hs, toAlphabetTree_subtree t ha])⟩⟩

/-- A `CITree` is well-founded iff its path tree language is well-founded. -/
def IsWellFounded (t : CITree Lbl) : Prop := t.paths.IsWellFounded

/-- Unfolding lemma for `CITree.IsWellFounded`. -/
theorem isWellFounded_def {t : CITree Lbl} : t.IsWellFounded ↔ t.paths.IsWellFounded := Iff.rfl

/-- Every subtree of a well-founded `CITree` is well-founded. -/
theorem IsWellFounded.subtree {t : CITree Lbl} (ht : t.IsWellFounded) (α : List Lbl)
    (hα : α ∈ t.paths) : (t.subtree α hα).IsWellFounded := TreeLanguage.IsWellFounded.subAt ht α hα

/-- Depth of a node in a `CITree`. -/
def nodeDepth (α : List Lbl) : ℕ := α.length

/-- Truncation of `t.paths` to nodes of depth `≤ n`. -/
@[expose] def domTrunc (t : CITree Lbl) (n : ℕ) : Set (List Lbl) := { α ∈ t.paths | α.length ≤ n }

/-- Membership in `CITree.domTrunc`. -/
@[simp, grind =] theorem mem_domTrunc {t : CITree Lbl} {n : ℕ} {α : List Lbl} :
    α ∈ t.domTrunc n ↔ α ∈ t.paths ∧ α.length ≤ n := Iff.rfl

/-- The root `[]` belongs to `t.domTrunc n` for every `n`. -/
theorem nil_mem_domTrunc (t : CITree Lbl) (n : ℕ) : [] ∈ t.domTrunc n :=
  ⟨t.paths.root_mem, Nat.zero_le n⟩

/-- `t.domTrunc` is monotone in `n`. -/
theorem domTrunc_mono_level {t : CITree Lbl} {k n : ℕ} (h : k ≤ n) :
    t.domTrunc k ⊆ t.domTrunc n := fun _ ⟨hm, hl⟩ => ⟨hm, hl.trans h⟩

/-- `t.paths` is the union of `t.domTrunc n` over all `n`. -/
theorem iUnion_domTrunc (t : CITree Lbl) :
    (⋃ n : ℕ, t.domTrunc n) = (t.paths : Set (List Lbl)) := by
  ext α; simp only [Set.mem_iUnion, mem_domTrunc, SetLike.mem_coe]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨α.length, h, le_rfl⟩⟩

end CITree

namespace AlphabetTree

variable {A : Type u} {Lbl : Type v}

/-- Canonical `CITree` representation `t_ℒ` of an `AlphabetTree` via `labelPath`. -/
@[expose] noncomputable def canonicalOfCI (t : AlphabetTree A Lbl) : CITree Lbl where
  root := t.root
  paths := t.labelPathLanguage

/-- Root of `canonicalOfCI`. -/
@[simp] theorem root_canonicalOfCI (t : AlphabetTree A Lbl) :
    (t.canonicalOfCI).root = t.root := by rfl

/-- Membership in the paths of `canonicalOfCI`. -/
@[simp, grind =] theorem mem_paths_canonicalOfCI (t : AlphabetTree A Lbl) {γ : List Lbl} :
    γ ∈ (t.canonicalOfCI).paths ↔ ∃ α ∈ t.dom, t.labelPath α = γ := Iff.rfl

/-- Canonical branching bound `#Lbl` for `(t.canonicalOfCI).toAlphabetTree`. -/
theorem canonicalOfCI_isBranchingLe (t : AlphabetTree A Lbl) :
    (t.canonicalOfCI).toAlphabetTree.IsBranchingLe #Lbl :=
  (t.canonicalOfCI).toAlphabetTree_isBranchingLe

/-- Canonical `Equiv` between node sets `t.dom` and `(t.canonicalOfCI).toAlphabetTree.dom`
for a children-injective tree `t`. -/
noncomputable def labelPathEquiv (t : AlphabetTree A Lbl) (ht : t.IsChildrenInjective) :
    t.dom ≃ (t.canonicalOfCI).toAlphabetTree.dom :=
  _root_.Equiv.ofBijective
    (fun α => ⟨t.labelPath α.1, ⟨α.1, α.2, rfl⟩⟩)
    ⟨fun α β heq => Subtype.ext (t.labelPath_injOn ht α.2 β.2 (congrArg Subtype.val heq)),
     fun ⟨_, α, hα, heq⟩ => ⟨⟨α, hα⟩, Subtype.ext heq⟩⟩

/-- `labelPathEquiv` preserves all node labels: `t(α) = t_ℒ(f_t(α))`. -/
@[simp] theorem label_labelPathEquiv (t : AlphabetTree A Lbl) (ht : t.IsChildrenInjective)
    (α : t.dom) :
    (t.canonicalOfCI).toAlphabetTree.label (t.labelPathEquiv ht α) = t.label α := by
  obtain ⟨α, hα⟩ := α; cases α using List.reverseRecOn with
  | nil => rfl
  | append_singleton α a =>
    change (t.canonicalOfCI).nodeLabel (t.labelPath (α ++ [a])) = t.label ⟨α ++ [a], hα⟩
    rw [t.labelPath_append_singleton hα, CITree.nodeLabel_append_singleton]

/-- Subtrees commute with `canonicalOfCI` for children-injective trees. -/
theorem subtree_canonicalOfCI (t : AlphabetTree A Lbl) (ht : t.IsChildrenInjective)
    {α : List A} (hα : α ∈ t.dom) :
    (t.canonicalOfCI).subtree (t.labelPath α) ⟨α, hα, rfl⟩ = (t.subtree α hα).canonicalOfCI := by
  ext γ
  · cases α using List.reverseRecOn with | nil => simp | append_singleton α a =>
      simp only [root_canonicalOfCI, root_subtree]
      change t.canonicalOfCI.nodeLabel (t.labelPath (α ++ [a])) = t.label ⟨α ++ [a], hα⟩
      rw [t.labelPath_append_singleton hα, CITree.nodeLabel_append_singleton]
  · simp only [TreeLanguage.mem_subAt, mem_paths_canonicalOfCI, dom_subtree]
    constructor
    · rintro ⟨β, hβ, hlp⟩
      have hlp' : t.labelPath α ++ γ = t.labelPath β := hlp.symm
      obtain ⟨δ, rfl⟩ := (t.labelPath_prefix_iff ht hα hβ).mpr ⟨γ, hlp'⟩
      rw [t.labelPath_append hα hβ] at hlp'
      exact ⟨δ, hβ, (List.append_cancel_left hlp').symm⟩
    · rintro ⟨δ, hδ, rfl⟩; exact ⟨α ++ δ, hδ, t.labelPath_append hα hδ⟩

/-- `canonicalOfCI` is left-inverse to `CITree.toAlphabetTree`. -/
@[simp] theorem canonicalOfCI_toAlphabetTree (t : CITree Lbl) :
    t.toAlphabetTree.canonicalOfCI = t := by
  ext α
  · rfl
  · simp only [mem_paths_canonicalOfCI]
    refine ⟨fun ⟨β, hβ, h⟩ => ?_, fun h => ⟨α, h, t.labelPath_toAlphabetTree h⟩⟩
    rw [t.labelPath_toAlphabetTree hβ] at h; exact h ▸ hβ

end AlphabetTree

/-! ### Graphs, paths, and canonical path expansions -/

/-- **Definition 4.2** (`trees-graphs.tex:47-50`): construct a graph `_root_.Digraph V` from a
set-valued adjacency function `adj : V → Set V`. -/
def Digraph.ofAdjSet {V : Type u} (adj : V → Set V) : _root_.Digraph V where Adj v u := u ∈ adj v

/-- **Definition 4.2** (`trees-graphs.tex:47-50`): set-valued adjacency function `adj : V → Set V`
of a graph `_root_.Digraph V`. -/
@[expose] def Digraph.adjSet {V : Type u} (G : _root_.Digraph V) (v : V) : Set V :=
  { u | G.Adj v u }

/-- Membership in `Digraph.adjSet G v`. -/
@[simp, grind =] theorem Digraph.mem_adjSet {V : Type u} {G : _root_.Digraph V} {v u : V} :
    u ∈ Digraph.adjSet G v ↔ G.Adj v u := Iff.rfl

/-- Adjacency in `Digraph.ofAdjSet adj`. -/
@[simp, grind =] theorem Digraph.adj_ofAdjSet {V : Type u} {adj : V → Set V} {v u : V} :
    (Digraph.ofAdjSet adj).Adj v u ↔ u ∈ adj v := Iff.rfl

/-- Round-trip `adjSet (ofAdjSet adj) = adj`. -/
@[simp] theorem Digraph.adjSet_ofAdjSet {V : Type u} {adj : V → Set V} (v : V) :
    Digraph.adjSet (Digraph.ofAdjSet adj) v = adj v := by rfl

/-- Round-trip `ofAdjSet (adjSet G) = G`. -/
@[simp] theorem Digraph.ofAdjSet_adjSet {V : Type u} (G : _root_.Digraph V) :
    Digraph.ofAdjSet (Digraph.adjSet G) = G := by rfl

/-- Graph structure on the domain of an `AlphabetTree` with adjacency given by `children`. -/
def AlphabetTree.toDigraph {A : Type u} {Lbl : Type v} (t : AlphabetTree A Lbl) :
    _root_.Digraph t.dom where Adj α β := β.1 ∈ t.children α.1

/-- Graph structure on `CITree Lbl` with adjacency given by `directSubtrees`. -/
def CITree.directSubtreesDigraph (Lbl : Type u) : _root_.Digraph (CITree Lbl) where
  Adj t s := s ∈ t.directSubtrees

/-- A finite path in a digraph `G` is a nonempty list of vertices forming an `Adj`-chain. -/
@[expose] def Digraph.IsGraphPath {V : Type u} (G : _root_.Digraph V) (p : List V) : Prop :=
  p ≠ [] ∧ p.IsChain G.Adj

namespace Digraph

variable {V : Type u}

/-- Unfolding lemma for `Digraph.IsGraphPath`. -/
theorem isGraphPath_def {G : _root_.Digraph V} {p : List V} :
    IsGraphPath G p ↔ p ≠ [] ∧ p.IsChain G.Adj := Iff.rfl

/-- Any single vertex forms a trivial path of length `1`. -/
@[simp] theorem isGraphPath_singleton (G : _root_.Digraph V) (v : V) : IsGraphPath G [v] :=
  ⟨List.cons_ne_nil v [], List.isChain_singleton v⟩

/-- Step characterization for paths of length at least `2`. -/
@[simp, grind =] theorem isGraphPath_cons_cons {G : _root_.Digraph V} {v u : V} {α : List V} :
    IsGraphPath G (v :: u :: α) ↔ G.Adj v u ∧ IsGraphPath G (u :: α) := by simp [IsGraphPath]

/-- Nonempty prefixes of paths are paths. -/
theorem isGraphPath_prefix {G : _root_.Digraph V} {p q : List V} (hp : p ≠ []) (hpq : p <+: q)
    (hq : IsGraphPath G q) : IsGraphPath G p := ⟨hp, hq.2.prefix hpq⟩

/-- Nonempty left part of a concatenated path is a path. -/
theorem isGraphPath_append_left {G : _root_.Digraph V} {p q : List V} (hp : p ≠ [])
    (hpq : IsGraphPath G (p ++ q)) : IsGraphPath G p := ⟨hp, hpq.2.left_of_append⟩

/-- Nonempty right part of a concatenated path is a path. -/
theorem isGraphPath_append_right {G : _root_.Digraph V} {p q : List V} (hq : q ≠ [])
    (hpq : IsGraphPath G (p ++ q)) : IsGraphPath G q := ⟨hq, hpq.2.right_of_append⟩

/-- **Theorem 4.3** (`trees-graphs.tex:137-159`): canonical **path expansion tree** `P(v)` of a
digraph `G` rooted at `v : V`. -/
@[expose] def pathTree (G : _root_.Digraph V) (v : V) : CITree V where
  root := v
  paths :=
    { toTree :=
        ⟨{ α : List V | IsGraphPath G (v :: α) }, fun α a h =>
          isGraphPath_prefix (List.cons_ne_nil v α)
            (by rw [← List.cons_append]; exact List.prefix_append _ _) h⟩
      root_mem' := isGraphPath_singleton G v }

/-- Root of `Digraph.pathTree G v`. -/
@[simp, grind =] theorem root_pathTree (G : _root_.Digraph V) (v : V) :
    (pathTree G v).root = v := by rfl

/-- Path membership in `Digraph.pathTree G v`. -/
@[simp, grind =] theorem mem_paths_pathTree (G : _root_.Digraph V) (v : V) (α : List V) :
    α ∈ (pathTree G v).paths ↔ IsGraphPath G (v :: α) := Iff.rfl

/-- Subtree of `pathTree G v` at an adjacent child `[u]` equals `pathTree G u`. -/
theorem subtree_pathTree_singleton (G : _root_.Digraph V) {v u : V}
    (hu : [u] ∈ (pathTree G v).paths) : (pathTree G v).subtree [u] hu = pathTree G u := by
  have hadj : G.Adj v u := (isGraphPath_cons_cons.mp hu).1
  ext α <;> simp [isGraphPath_cons_cons, hadj]

/-- Direct subtrees of `pathTree G v` are precisely `pathTree G u` for `G.Adj v u`. -/
theorem mem_directSubtrees_pathTree {G : _root_.Digraph V} {v : V} {t : CITree V} :
    t ∈ (pathTree G v).directSubtrees ↔ ∃ u, G.Adj v u ∧ t = pathTree G u := by
  rw [CITree.directSubtrees_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨u, (isGraphPath_cons_cons.mp hu).1, subtree_pathTree_singleton G hu⟩
  · rintro ⟨u, hadj, rfl⟩
    have hu : [u] ∈ (pathTree G v).paths :=
      isGraphPath_cons_cons.mpr ⟨hadj, isGraphPath_singleton G u⟩
    exact ⟨u, hu, (subtree_pathTree_singleton G hu).symm⟩

/-- **Theorem 4.3** (`trees-graphs.tex:137-145`): diagrammatic form `dsub (P v) = P '' adjSet G v`
of the graph-to-tree theorem. -/
theorem directSubtrees_pathTree (G : _root_.Digraph V) (v : V) :
    (pathTree G v).directSubtrees = pathTree G '' adjSet G v := by
  ext t; simp [mem_directSubtrees_pathTree, eq_comm]

/-- **Theorem 4.3** (`trees-graphs.tex:137-145`): function-level commuting diagram
`dsub ∘ pathTree G = image (pathTree G) ∘ adjSet G`. -/
theorem directSubtrees_comp_pathTree (G : _root_.Digraph V) :
    CITree.directSubtrees ∘ pathTree G = (fun s => pathTree G '' s) ∘ adjSet G := by
  funext v; exact directSubtrees_pathTree G v

/-- **Theorem 4.3** (`trees-graphs.tex:137-145, 160`): uniqueness of the canonical path
expansion. -/
theorem eq_pathTree_of_directSubtrees (G : _root_.Digraph V) (P : V → CITree V)
    (hroot : ∀ v, (P v).root = v)
    (hsub : ∀ v, (P v).directSubtrees = P '' adjSet G v) : P = pathTree G := by
  funext v
  have hpaths : ∀ (α : List V) (v : V), α ∈ (P v).paths ↔ α ∈ (pathTree G v).paths := by
    intro α; induction α with
    | nil => intro v; simp
    | cons u β ih =>
      intro v; constructor
      · intro hmem
        have hu : [u] ∈ (P v).paths := (P v).paths.mem_of_append (β := β) (by simpa using hmem)
        have hsub_mem : (P v).subtree [u] hu ∈ (P v).directSubtrees := by
          rw [CITree.directSubtrees_iff]; exact ⟨u, hu, rfl⟩
        rw [hsub v] at hsub_mem; obtain ⟨w, hvw, hw_eq⟩ := hsub_mem
        have hw_u : w = u := by simpa [hroot w] using congrArg CITree.root hw_eq
        subst hw_u
        exact isGraphPath_cons_cons.mpr ⟨hvw, (ih w).mp (by rw [hw_eq]; simpa using hmem)⟩
      · intro hmem
        obtain ⟨hvw, hβ⟩ := isGraphPath_cons_cons.mp hmem
        have hβ' : β ∈ (P u).paths := (ih u).mpr hβ
        have hsub_mem : P u ∈ (P v).directSubtrees := by rw [hsub v]; exact ⟨u, hvw, rfl⟩
        rw [CITree.directSubtrees_iff] at hsub_mem; obtain ⟨u', hu', hu_eq⟩ := hsub_mem
        change [u'] ∈ (P v).paths at hu'
        have hu_u' : u = u' := by simpa [hroot u] using congrArg CITree.root hu_eq
        subst hu_u'
        rw [hu_eq, CITree.paths_subtree, TreeLanguage.mem_subAt] at hβ'; simpa using hβ'
  ext α
  · exact hroot v
  · exact hpaths α v

/-- **Theorem 4.3** (`trees-graphs.tex:137-145, 160`): existence and uniqueness of the canonical
graph-to-tree map `P : V → CITree V` making the `adjSet`/`directSubtrees` diagram commute. -/
theorem existsUnique_pathTree (G : _root_.Digraph V) :
    ∃! P : V → CITree V,
      (∀ v, (P v).root = v) ∧ ∀ v, (P v).directSubtrees = P '' adjSet G v :=
  ⟨pathTree G, ⟨fun _ => rfl, directSubtrees_pathTree G⟩,
    fun P ⟨hr, hs⟩ => eq_pathTree_of_directSubtrees G P hr hs⟩

end Digraph

/-! ### Partial order, approximations, and limits on `AlphabetTree` and `CITree` -/

namespace AlphabetTree

variable {A : Type u} {Lbl : Type v}

/-- Courcelle's partial order `t₁ ◁ t₂` on `AlphabetTree A Lbl`. -/
instance : PartialOrder (AlphabetTree A Lbl) where
  le t₁ t₂ :=
    (t₁.dom : Set (List A)) ⊆ t₂.dom ∧
      ∀ α (h₁ : α ∈ t₁.dom) (h₂ : α ∈ t₂.dom), t₁.label ⟨α, h₁⟩ = t₂.label ⟨α, h₂⟩
  le_refl _ := ⟨Subset.rfl, fun _ _ _ => rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ :=
    ⟨h₁₂.1.trans h₂₃.1, fun α h₁ h₃ => (h₁₂.2 α h₁ (h₁₂.1 h₁)).trans (h₂₃.2 α (h₁₂.1 h₁) h₃)⟩
  le_antisymm _ _ h₁₂ h₂₁ :=
    AlphabetTree.ext (SetLike.coe_injective (Subset.antisymm h₁₂.1 h₂₁.1)) h₁₂.2

/-- Unfolding lemma for `≤` on `AlphabetTree`. -/
theorem le_def {t₁ t₂ : AlphabetTree A Lbl} :
    t₁ ≤ t₂ ↔ (t₁.dom : Set (List A)) ⊆ t₂.dom ∧
      ∀ α (h₁ : α ∈ t₁.dom) (h₂ : α ∈ t₂.dom), t₁.label ⟨α, h₁⟩ = t₂.label ⟨α, h₂⟩ := Iff.rfl

/-- `n`-th approximation `t₁ ◁_n t₂` of Courcelle's order on `AlphabetTree`. -/
def ApproxLe (n : ℕ) (t₁ t₂ : AlphabetTree A Lbl) : Prop :=
  t₁.domTrunc n ⊆ t₂.domTrunc n ∧
    ∀ α (h₁ : α ∈ t₁.domTrunc n) (h₂ : α ∈ t₂.domTrunc n), t₁.label ⟨α, h₁.1⟩ = t₂.label ⟨α, h₂.1⟩

/-- Unfolding lemma for `AlphabetTree.ApproxLe`. -/
theorem approxLe_def {n : ℕ} {t₁ t₂ : AlphabetTree A Lbl} :
    t₁.ApproxLe n t₂ ↔ t₁.domTrunc n ⊆ t₂.domTrunc n ∧
      ∀ α (h₁ : α ∈ t₁.domTrunc n) (h₂ : α ∈ t₂.domTrunc n),
        t₁.label ⟨α, h₁.1⟩ = t₂.label ⟨α, h₂.1⟩ := Iff.rfl

/-- Reflexivity of `AlphabetTree.ApproxLe`. -/
theorem ApproxLe.refl (n : ℕ) (t : AlphabetTree A Lbl) : t.ApproxLe n t :=
  ⟨Subset.rfl, fun _ _ _ => rfl⟩

/-- Transitivity of `AlphabetTree.ApproxLe`. -/
theorem ApproxLe.trans {n : ℕ} {t₁ t₂ t₃ : AlphabetTree A Lbl}
    (h₁₂ : t₁.ApproxLe n t₂) (h₂₃ : t₂.ApproxLe n t₃) : t₁.ApproxLe n t₃ :=
  ⟨h₁₂.1.trans h₂₃.1, fun α h₁ h₃ => (h₁₂.2 α h₁ (h₁₂.1 h₁)).trans (h₂₃.2 α (h₁₂.1 h₁) h₃)⟩

/-- Downward monotonicity of `AlphabetTree.ApproxLe` in `n`. -/
theorem ApproxLe.mono {k n : ℕ} {t₁ t₂ : AlphabetTree A Lbl} (hk : k ≤ n)
    (h : t₁.ApproxLe n t₂) : t₁.ApproxLe k t₂ :=
  ⟨fun _ hα => ⟨(h.1 ⟨hα.1, hα.2.trans hk⟩).1, hα.2⟩,
   fun α h₁ h₂ => h.2 α ⟨h₁.1, h₁.2.trans hk⟩ ⟨h₂.1, h₂.2.trans hk⟩⟩

/-- `t₁ ≤ t₂` iff `t₁.ApproxLe n t₂` holds for all `n`. -/
theorem le_iff_forall_approxLe {t₁ t₂ : AlphabetTree A Lbl} :
    t₁ ≤ t₂ ↔ ∀ n : ℕ, t₁.ApproxLe n t₂ :=
  ⟨fun h _ => ⟨fun _ ⟨hm, hl⟩ => ⟨h.1 hm, hl⟩, fun α h₁ h₂ => h.2 α h₁.1 h₂.1⟩,
   fun h => ⟨fun α hm => ((h α.length).1 ⟨hm, le_rfl⟩).1,
     fun α h₁ h₂ => (h α.length).2 α ⟨h₁, le_rfl⟩ ⟨h₂, le_rfl⟩⟩⟩

/-- `n`-th equivalence approximation `t₁ ⋈_n t₂` on `AlphabetTree`. -/
def ApproxEq (n : ℕ) (t₁ t₂ : AlphabetTree A Lbl) : Prop := t₁.ApproxLe n t₂ ∧ t₂.ApproxLe n t₁

/-- Unfolding lemma for `AlphabetTree.ApproxEq`. -/
theorem approxEq_def {n : ℕ} {t₁ t₂ : AlphabetTree A Lbl} :
    t₁.ApproxEq n t₂ ↔ t₁.ApproxLe n t₂ ∧ t₂.ApproxLe n t₁ := Iff.rfl

/-- Explicit characterization of `AlphabetTree.ApproxEq`. -/
theorem approxEq_iff_domTrunc_eq {n : ℕ} {t₁ t₂ : AlphabetTree A Lbl} :
    t₁.ApproxEq n t₂ ↔ t₁.domTrunc n = t₂.domTrunc n ∧
      ∀ α (h₁ : α ∈ t₁.domTrunc n) (h₂ : α ∈ t₂.domTrunc n),
        t₁.label ⟨α, h₁.1⟩ = t₂.label ⟨α, h₂.1⟩ :=
  ⟨fun ⟨h₁₂, h₂₁⟩ => ⟨Subset.antisymm h₁₂.1 h₂₁.1, h₁₂.2⟩,
   fun ⟨hdom, hlbl⟩ =>
     ⟨⟨hdom.subset, hlbl⟩, ⟨hdom.symm.subset, fun α h₂ h₁ => (hlbl α h₁ h₂).symm⟩⟩⟩

/-- Reflexivity of `AlphabetTree.ApproxEq`. -/
theorem ApproxEq.refl (n : ℕ) (t : AlphabetTree A Lbl) : t.ApproxEq n t :=
  ⟨ApproxLe.refl n t, ApproxLe.refl n t⟩

/-- Symmetry of `AlphabetTree.ApproxEq`. -/
theorem ApproxEq.symm {n : ℕ} {t₁ t₂ : AlphabetTree A Lbl} (h : t₁.ApproxEq n t₂) :
    t₂.ApproxEq n t₁ := ⟨h.2, h.1⟩

/-- Transitivity of `AlphabetTree.ApproxEq`. -/
theorem ApproxEq.trans {n : ℕ} {t₁ t₂ t₃ : AlphabetTree A Lbl}
    (h₁₂ : t₁.ApproxEq n t₂) (h₂₃ : t₂.ApproxEq n t₃) : t₁.ApproxEq n t₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

/-- Downward monotonicity of `AlphabetTree.ApproxEq` in `n`. -/
theorem ApproxEq.mono {k n : ℕ} {t₁ t₂ : AlphabetTree A Lbl} (hk : k ≤ n)
    (h : t₁.ApproxEq n t₂) : t₁.ApproxEq k t₂ := ⟨h.1.mono hk, h.2.mono hk⟩

/-- Equality on `AlphabetTree` iff `t₁.ApproxEq n t₂` for all `n`. -/
theorem eq_iff_forall_approxEq {t₁ t₂ : AlphabetTree A Lbl} :
    t₁ = t₂ ↔ ∀ n : ℕ, t₁.ApproxEq n t₂ := by
  rw [le_antisymm_iff, le_iff_forall_approxLe, le_iff_forall_approxLe]
  exact ⟨fun ⟨h₁, h₂⟩ n => ⟨h₁ n, h₂ n⟩, fun h => ⟨fun n => (h n).1, fun n => (h n).2⟩⟩

private theorem approxLe_of_le_index {t : ℕ → AlphabetTree A Lbl}
    (ht : ∀ n, (t n).ApproxLe n (t (n + 1))) {m k : ℕ} (hmk : m ≤ k) : (t m).ApproxLe m (t k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk; clear hmk
  induction d with
  | zero => exact ApproxLe.refl m (t m)
  | succ d ih => rw [← Nat.add_assoc]; exact ih.trans ((ht (m + d)).mono (Nat.le_add_right m d))

/-- **Theorem 4.13** (`proof-trees.tex:234-238`): the limit `⋁_{n ∈ ℕ} t_n` of a sequence of
`AlphabetTree`s. -/
noncomputable def limSeq (t : ℕ → AlphabetTree A Lbl) : AlphabetTree A Lbl where
  dom :=
    { toTree :=
        ⟨⋃ n : ℕ, (t n).domTrunc n, fun α a hmem => by
          obtain ⟨S, ⟨n, rfl⟩, hn⟩ := hmem
          exact Set.mem_iUnion.mpr ⟨n, (t n).dom.mem_of_append hn.1, Nat.le_trans (by simp) hn.2⟩⟩
      root_mem' := Set.mem_iUnion.mpr ⟨0, (t 0).nil_mem_domTrunc 0⟩ }
  label α := by
    classical
    have hex : ∃ n : ℕ, α.1 ∈ (t n).domTrunc n := Set.mem_iUnion.mp α.2
    exact (t (Nat.find hex)).label ⟨α.1, (Nat.find_spec hex).1⟩

/-- Domain membership in `AlphabetTree.limSeq t`. -/
@[simp, grind =] theorem mem_dom_limSeq {t : ℕ → AlphabetTree A Lbl} {α : List A} :
    α ∈ (limSeq t).dom ↔ ∃ n : ℕ, α ∈ (t n).domTrunc n := Set.mem_iUnion

/-- Every stage `t n` approximates `limSeq t` at level `n`. -/
theorem approxLe_limSeq {t : ℕ → AlphabetTree A Lbl}
    (ht : ∀ n, (t n).ApproxLe n (t (n + 1))) (n : ℕ) : (t n).ApproxLe n (limSeq t) := by
  classical
  refine ⟨fun α hα => ⟨Set.mem_iUnion.mpr ⟨n, hα⟩, hα.2⟩, fun α h₁ h₂ => ?_⟩
  have hex : ∃ m : ℕ, α ∈ (t m).domTrunc m := Set.mem_iUnion.mp h₂.1
  have happ := approxLe_of_le_index ht (Nat.find_min' hex h₁)
  exact (happ.2 α (Nat.find_spec hex) (happ.1 (Nat.find_spec hex))).symm

/-- `limSeq t` is the least tree approximating every `t n` at level `n`. -/
theorem limSeq_le_of_forall_approxLe {t : ℕ → AlphabetTree A Lbl} {t' : AlphabetTree A Lbl}
    (h : ∀ n, (t n).ApproxLe n t') : limSeq t ≤ t' := by
  classical
  refine ⟨fun α hα => ?_, fun α h₁ _ => ?_⟩
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hα; exact ((h n).1 hn).1
  · have hex : ∃ n : ℕ, α ∈ (t n).domTrunc n := Set.mem_iUnion.mp h₁
    exact (h (Nat.find hex)).2 α (Nat.find_spec hex) ((h (Nat.find hex)).1 (Nat.find_spec hex))

/-- **Theorem 4.13** (`proof-trees.tex:234-238`): existence and uniqueness of the limit of an
approximating sequence of `AlphabetTree`s. -/
theorem existsUnique_limSeq_approxLe {t : ℕ → AlphabetTree A Lbl}
    (ht : ∀ n, (t n).ApproxLe n (t (n + 1))) :
    ∃! tlim : AlphabetTree A Lbl,
      (∀ n, (t n).ApproxLe n tlim) ∧ ∀ t', (∀ n, (t n).ApproxLe n t') → tlim ≤ t' :=
  ⟨limSeq t, ⟨approxLe_limSeq ht, fun _ h => limSeq_le_of_forall_approxLe h⟩,
    fun _ ⟨ht', hl⟩ => le_antisymm (hl (limSeq t) (approxLe_limSeq ht))
      (limSeq_le_of_forall_approxLe ht')⟩

/-- **Corollary 4.14** (`proof-trees.tex:261-265`): for a `≤`-ascending chain of `AlphabetTree`s,
`limSeq t` is the least upper bound. -/
theorem isLUB_limSeq {t : ℕ → AlphabetTree A Lbl} (ht : ∀ n, t n ≤ t (n + 1)) :
    IsLUB (Set.range t) (limSeq t) := by
  have happ : ∀ n, (t n).ApproxLe n (t (n + 1)) := fun n => (le_iff_forall_approxLe.mp (ht n)) n
  refine ⟨?_, fun _ ht' => limSeq_le_of_forall_approxLe fun n =>
    (le_iff_forall_approxLe.mp (ht' ⟨n, rfl⟩)) n⟩
  rintro _ ⟨n, rfl⟩; rw [le_iff_forall_approxLe]; intro k
  rcases le_total k n with hkn | hnk
  · exact (approxLe_limSeq happ n).mono hkn
  · exact ((le_iff_forall_approxLe.mp (monotone_nat_of_le_succ ht hnk)) k).trans
      (approxLe_limSeq happ k)

/-- If `∀ n, (t n).ApproxEq n (t (n + 1))`, then `(t n).ApproxEq n (limSeq t)` for all `n`. -/
theorem approxEq_limSeq {t : ℕ → AlphabetTree A Lbl}
    (ht : ∀ n, (t n).ApproxEq n (t (n + 1))) (n : ℕ) : (t n).ApproxEq n (limSeq t) := by
  classical
  have hle : ∀ m, (t m).ApproxLe m (t (m + 1)) := fun m => (ht m).1
  have hrev : ∀ d : ℕ, (t (n + d)).ApproxLe n (t n) := fun d => by
    induction d with
    | zero => exact ApproxLe.refl n (t n)
    | succ d ih =>
      rw [← Nat.add_assoc]; exact ((ht (n + d)).2.mono (Nat.le_add_right n d)).trans ih
  refine ⟨approxLe_limSeq hle n, ⟨fun α hα => ?_, fun α h₁ h₂ => ?_⟩⟩
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hα.1
    rcases le_total k n with hkn | hnk
    · exact ⟨((approxLe_of_le_index hle hkn).1 hk).1, hα.2⟩
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnk; exact (hrev d).1 ⟨hk.1, hα.2⟩
  · have hex : ∃ m : ℕ, α ∈ (t m).domTrunc m := Set.mem_iUnion.mp h₁.1
    let m := Nat.find hex; have hm_mem := Nat.find_spec hex
    rcases le_total m n with hmn | hnm
    · have hm_le := approxLe_of_le_index hle hmn; exact hm_le.2 α hm_mem (hm_le.1 hm_mem)
    · have hn_le := approxLe_of_le_index hle hnm; exact (hn_le.2 α h₂ ⟨hm_mem.1, h₁.2⟩).symm

/-- **Theorem 4.15** (`proof-trees.tex:297-301`): existence and uniqueness of the limit for an
`ApproxEq`-approximating sequence of `AlphabetTree`s. -/
theorem existsUnique_limSeq_approxEq {t : ℕ → AlphabetTree A Lbl}
    (ht : ∀ n, (t n).ApproxEq n (t (n + 1))) :
    ∃! tlim : AlphabetTree A Lbl, ∀ n, (t n).ApproxEq n tlim :=
  ⟨limSeq t, approxEq_limSeq ht, fun _ ht' =>
    eq_iff_forall_approxEq.mpr fun n => (ht' n).symm.trans (approxEq_limSeq ht n)⟩

end AlphabetTree

namespace CITree

variable {Lbl : Type v}

/-- Courcelle's partial order `t₁ ◁ t₂` on `CITree Lbl`: equal roots and inclusion of path sets. -/
instance : PartialOrder (CITree Lbl) where
  le t₁ t₂ := t₁.root = t₂.root ∧ (t₁.paths : Set (List Lbl)) ⊆ t₂.paths
  le_refl _ := ⟨rfl, Subset.rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩
  le_antisymm _ _ h₁₂ h₂₁ := CITree.ext h₁₂.1 (SetLike.coe_injective (Subset.antisymm h₁₂.2 h₂₁.2))

/-- Unfolding lemma for `≤` on `CITree`. -/
theorem le_def {t₁ t₂ : CITree Lbl} :
    t₁ ≤ t₂ ↔ t₁.root = t₂.root ∧ (t₁.paths : Set (List Lbl)) ⊆ t₂.paths := Iff.rfl

/-- `CITree` order matches Courcelle's order on `toAlphabetTree`. -/
theorem le_iff_toAlphabetTree_le {t₁ t₂ : CITree Lbl} :
    t₁ ≤ t₂ ↔ t₁.toAlphabetTree ≤ t₂.toAlphabetTree := by
  constructor
  · rintro ⟨hroot, hsub⟩; refine ⟨hsub, fun α _ _ => ?_⟩
    cases α using List.reverseRecOn with
    | nil => simpa [toAlphabetTree] using hroot | append_singleton _ _ => simp [toAlphabetTree]
  · intro h
    exact ⟨by simpa [toAlphabetTree] using h.2 [] t₁.paths.root_mem t₂.paths.root_mem, h.1⟩

/-- `n`-th approximation `t₁ ◁_n t₂` on `CITree Lbl`. -/
@[expose] def ApproxLe (n : ℕ) (t₁ t₂ : CITree Lbl) : Prop :=
  t₁.root = t₂.root ∧ t₁.domTrunc n ⊆ t₂.domTrunc n

/-- Unfolding lemma for `CITree.ApproxLe`. -/
theorem approxLe_def {n : ℕ} {t₁ t₂ : CITree Lbl} :
    t₁.ApproxLe n t₂ ↔ t₁.root = t₂.root ∧ t₁.domTrunc n ⊆ t₂.domTrunc n := Iff.rfl

/-- Characterization of `CITree.ApproxLe` via `nodeLabel` agreement on `domTrunc n`. -/
theorem approxLe_iff_nodeLabel {n : ℕ} {t₁ t₂ : CITree Lbl} :
    t₁.ApproxLe n t₂ ↔
      t₁.domTrunc n ⊆ t₂.domTrunc n ∧ ∀ α ∈ t₁.domTrunc n, t₁.nodeLabel α = t₂.nodeLabel α := by
  constructor
  · rintro ⟨hroot, hsub⟩; refine ⟨hsub, fun α _ => ?_⟩
    cases α using List.reverseRecOn with
    | nil => simpa using hroot | append_singleton _ _ => simp
  · rintro ⟨hsub, hlbl⟩; exact ⟨by simpa using hlbl [] (t₁.nil_mem_domTrunc n), hsub⟩

/-- `CITree.ApproxLe` matches `AlphabetTree.ApproxLe` under `toAlphabetTree`. -/
theorem approxLe_iff_toAlphabetTree {n : ℕ} {t₁ t₂ : CITree Lbl} :
    t₁.ApproxLe n t₂ ↔ t₁.toAlphabetTree.ApproxLe n t₂.toAlphabetTree := by
  constructor
  · rintro ⟨hroot, hsub⟩; refine ⟨hsub, fun α _ _ => ?_⟩
    cases α using List.reverseRecOn with
    | nil => simpa [toAlphabetTree] using hroot | append_singleton _ _ => simp [toAlphabetTree]
  · intro h
    have hroot : t₁.root = t₂.root := by
      simpa [toAlphabetTree] using h.2 [] (t₁.nil_mem_domTrunc n) (t₂.nil_mem_domTrunc n)
    exact ⟨hroot, h.1⟩

/-- Reflexivity of `CITree.ApproxLe`. -/
theorem ApproxLe.refl (n : ℕ) (t : CITree Lbl) : t.ApproxLe n t := ⟨rfl, Subset.rfl⟩

/-- Transitivity of `CITree.ApproxLe`. -/
theorem ApproxLe.trans {n : ℕ} {t₁ t₂ t₃ : CITree Lbl}
    (h₁₂ : t₁.ApproxLe n t₂) (h₂₃ : t₂.ApproxLe n t₃) : t₁.ApproxLe n t₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩

/-- Downward monotonicity of `CITree.ApproxLe` in `n`. -/
theorem ApproxLe.mono {k n : ℕ} {t₁ t₂ : CITree Lbl} (hk : k ≤ n) (h : t₁.ApproxLe n t₂) :
    t₁.ApproxLe k t₂ := ⟨h.1, fun _ hα => ⟨(h.2 ⟨hα.1, hα.2.trans hk⟩).1, hα.2⟩⟩

/-- `t₁ ≤ t₂` iff `t₁.ApproxLe n t₂` for all `n`. -/
theorem le_iff_forall_approxLe {t₁ t₂ : CITree Lbl} : t₁ ≤ t₂ ↔ ∀ n : ℕ, t₁.ApproxLe n t₂ := by
  rw [le_iff_toAlphabetTree_le, AlphabetTree.le_iff_forall_approxLe]
  simp_rw [approxLe_iff_toAlphabetTree]

/-- `n`-th equivalence approximation `t₁ ⋈_n t₂` on `CITree Lbl`. -/
@[expose] def ApproxEq (n : ℕ) (t₁ t₂ : CITree Lbl) : Prop := t₁.ApproxLe n t₂ ∧ t₂.ApproxLe n t₁

/-- Unfolding lemma for `CITree.ApproxEq`. -/
theorem approxEq_def {n : ℕ} {t₁ t₂ : CITree Lbl} :
    t₁.ApproxEq n t₂ ↔ t₁.ApproxLe n t₂ ∧ t₂.ApproxLe n t₁ := Iff.rfl

/-- Characterization of `CITree.ApproxEq` via equality of roots and `domTrunc n`. -/
theorem approxEq_iff_domTrunc_eq {n : ℕ} {t₁ t₂ : CITree Lbl} :
    t₁.ApproxEq n t₂ ↔ t₁.root = t₂.root ∧ t₁.domTrunc n = t₂.domTrunc n :=
  ⟨fun ⟨⟨hr, h₁₂⟩, ⟨_, h₂₁⟩⟩ => ⟨hr, Subset.antisymm h₁₂ h₂₁⟩,
   fun ⟨hr, hdom⟩ => ⟨⟨hr, hdom.subset⟩, ⟨hr.symm, hdom.symm.subset⟩⟩⟩

/-- `CITree.ApproxEq` matches `AlphabetTree.ApproxEq` under `toAlphabetTree`. -/
theorem approxEq_iff_toAlphabetTree {n : ℕ} {t₁ t₂ : CITree Lbl} :
    t₁.ApproxEq n t₂ ↔ t₁.toAlphabetTree.ApproxEq n t₂.toAlphabetTree := by
  simp [ApproxEq, AlphabetTree.ApproxEq, approxLe_iff_toAlphabetTree]

/-- Reflexivity of `CITree.ApproxEq`. -/
theorem ApproxEq.refl (n : ℕ) (t : CITree Lbl) : t.ApproxEq n t :=
  ⟨ApproxLe.refl n t, ApproxLe.refl n t⟩

/-- Symmetry of `CITree.ApproxEq`. -/
theorem ApproxEq.symm {n : ℕ} {t₁ t₂ : CITree Lbl} (h : t₁.ApproxEq n t₂) :
    t₂.ApproxEq n t₁ := ⟨h.2, h.1⟩

/-- Transitivity of `CITree.ApproxEq`. -/
theorem ApproxEq.trans {n : ℕ} {t₁ t₂ t₃ : CITree Lbl}
    (h₁₂ : t₁.ApproxEq n t₂) (h₂₃ : t₂.ApproxEq n t₃) : t₁.ApproxEq n t₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

/-- Downward monotonicity of `CITree.ApproxEq` in `n`. -/
theorem ApproxEq.mono {k n : ℕ} {t₁ t₂ : CITree Lbl} (hk : k ≤ n) (h : t₁.ApproxEq n t₂) :
    t₁.ApproxEq k t₂ := ⟨h.1.mono hk, h.2.mono hk⟩

/-- Equality on `CITree` iff `t₁.ApproxEq n t₂` for all `n`. -/
theorem eq_iff_forall_approxEq {t₁ t₂ : CITree Lbl} : t₁ = t₂ ↔ ∀ n : ℕ, t₁.ApproxEq n t₂ := by
  rw [le_antisymm_iff, le_iff_forall_approxLe, le_iff_forall_approxLe]
  exact ⟨fun ⟨h₁, h₂⟩ n => ⟨h₁ n, h₂ n⟩, fun h => ⟨fun n => (h n).1, fun n => (h n).2⟩⟩

/-- **Theorem 4.13** (`proof-trees.tex:234-238`): the limit `⋁_{n ∈ ℕ} t_n` of a sequence of
`CITree`s. -/
@[expose] def limSeq (t : ℕ → CITree Lbl) : CITree Lbl where
  root := (t 0).root
  paths :=
    { toTree :=
        ⟨⋃ n : ℕ, (t n).domTrunc n, fun α a hmem => by
          obtain ⟨S, ⟨n, rfl⟩, hn⟩ := hmem
          exact Set.mem_iUnion.mpr ⟨n, (t n).paths.mem_of_append hn.1, Nat.le_trans (by simp) hn.2⟩⟩
      root_mem' := Set.mem_iUnion.mpr ⟨0, (t 0).nil_mem_domTrunc 0⟩ }

/-- Root of `CITree.limSeq t`. -/
@[simp, grind =] theorem root_limSeq (t : ℕ → CITree Lbl) : (limSeq t).root = (t 0).root := by rfl

/-- Path membership in `CITree.limSeq t`. -/
@[simp, grind =] theorem mem_paths_limSeq (t : ℕ → CITree Lbl) (α : List Lbl) :
    α ∈ (limSeq t).paths ↔ ∃ n : ℕ, α ∈ (t n).domTrunc n := Set.mem_iUnion

private theorem root_eq_zero_of_approxLe {t : ℕ → CITree Lbl}
    (ht : ∀ n, (t n).ApproxLe n (t (n + 1))) (n : ℕ) : (t n).root = (t 0).root := by
  induction n with | zero => rfl | succ n ih => exact ((ht n).1.symm).trans ih

/-- Every stage `t n` approximates `CITree.limSeq t` at level `n`. -/
theorem approxLe_limSeq {t : ℕ → CITree Lbl} (ht : ∀ n, (t n).ApproxLe n (t (n + 1))) (n : ℕ) :
    (t n).ApproxLe n (limSeq t) :=
  ⟨root_eq_zero_of_approxLe ht n, fun _ hα => ⟨Set.mem_iUnion.mpr ⟨n, hα⟩, hα.2⟩⟩

/-- `CITree.limSeq t` is below every tree `t'` that `t n` approximates at level `n`. -/
theorem limSeq_le_of_forall_approxLe {t : ℕ → CITree Lbl} {t' : CITree Lbl}
    (h : ∀ n, (t n).ApproxLe n t') : limSeq t ≤ t' :=
  ⟨(h 0).1, fun _ hα => by obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hα; exact ((h n).2 hn).1⟩

/-- **Theorem 4.13** (`proof-trees.tex:234-238`): existence and uniqueness of the limit of an
approximating sequence of `CITree`s. -/
theorem existsUnique_limSeq_approxLe {t : ℕ → CITree Lbl}
    (ht : ∀ n, (t n).ApproxLe n (t (n + 1))) :
    ∃! tlim : CITree Lbl,
      (∀ n, (t n).ApproxLe n tlim) ∧ ∀ t', (∀ n, (t n).ApproxLe n t') → tlim ≤ t' :=
  ⟨limSeq t, ⟨approxLe_limSeq ht, fun _ h => limSeq_le_of_forall_approxLe h⟩,
    fun _ ⟨ha, hl⟩ => le_antisymm (hl (limSeq t) (approxLe_limSeq ht))
      (limSeq_le_of_forall_approxLe ha)⟩

/-- **Corollary 4.14** (`proof-trees.tex:261-265`): for a `≤`-ascending chain of `CITree`s,
`CITree.limSeq t` is its least upper bound. -/
theorem isLUB_limSeq {t : ℕ → CITree Lbl} (ht : ∀ n, t n ≤ t (n + 1)) :
    IsLUB (Set.range t) (limSeq t) := by
  have happ : ∀ n, (t n).ApproxLe n (t (n + 1)) := fun n => (le_iff_forall_approxLe.mp (ht n)) n
  refine ⟨?_, fun _ ht' => limSeq_le_of_forall_approxLe fun n =>
    (le_iff_forall_approxLe.mp (ht' ⟨n, rfl⟩)) n⟩
  rintro _ ⟨n, rfl⟩; rw [le_iff_forall_approxLe]; intro k
  rcases le_total k n with hkn | hnk
  · exact (approxLe_limSeq happ n).mono hkn
  · exact ((le_iff_forall_approxLe.mp (monotone_nat_of_le_succ ht hnk)) k).trans
      (approxLe_limSeq happ k)

private theorem approxLe_of_le_index {t : ℕ → CITree Lbl}
    (ht : ∀ n, (t n).ApproxLe n (t (n + 1))) {m k : ℕ} (hmk : m ≤ k) : (t m).ApproxLe m (t k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk; clear hmk
  induction d with
  | zero => exact ApproxLe.refl m (t m)
  | succ d ih => rw [← Nat.add_assoc]; exact ih.trans ((ht (m + d)).mono (Nat.le_add_right m d))

/-- If `∀ n, (t n).ApproxEq n (t (n + 1))`, then `(t n).ApproxEq n (limSeq t)` for all `n`. -/
theorem approxEq_limSeq {t : ℕ → CITree Lbl} (ht : ∀ n, (t n).ApproxEq n (t (n + 1))) (n : ℕ) :
    (t n).ApproxEq n (limSeq t) := by
  have hle : ∀ m, (t m).ApproxLe m (t (m + 1)) := fun m => (ht m).1
  have hrev : ∀ d : ℕ, (t (n + d)).ApproxLe n (t n) := fun d => by
    induction d with
    | zero => exact ApproxLe.refl n (t n)
    | succ d ih =>
      rw [← Nat.add_assoc]; exact ((ht (n + d)).2.mono (Nat.le_add_right n d)).trans ih
  refine ⟨approxLe_limSeq hle n, (root_eq_zero_of_approxLe hle n).symm, fun α hα => ?_⟩
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hα.1
  rcases le_total k n with hkn | hnk
  · exact ⟨((approxLe_of_le_index hle hkn).2 hk).1, hα.2⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnk; exact (hrev d).2 ⟨hk.1, hα.2⟩

/-- Uniqueness of the `ApproxEq`-limit of a sequence `t`. -/
theorem eq_limSeq_of_forall_approxEq {t : ℕ → CITree Lbl}
    (ht : ∀ n, (t n).ApproxEq n (t (n + 1))) {tlim : CITree Lbl}
    (hlim : ∀ n, (t n).ApproxEq n tlim) : tlim = limSeq t :=
  eq_iff_forall_approxEq.mpr fun n => (hlim n).symm.trans (approxEq_limSeq ht n)

/-- **Theorem 4.15** (`proof-trees.tex:297-301`): existence and uniqueness of the limit of a
sequence of `CITree`s with `∀ n, (t n).ApproxEq n (t (n + 1))`. -/
theorem existsUnique_limSeq_approxEq {t : ℕ → CITree Lbl}
    (ht : ∀ n, (t n).ApproxEq n (t (n + 1))) :
    ∃! tlim : CITree Lbl, ∀ n, (t n).ApproxEq n tlim :=
  ⟨limSeq t, approxEq_limSeq ht, fun _ h => eq_limSeq_of_forall_approxEq ht h⟩

/-! ### Non-Cauchy convergent sequence example -/

/-- The sequence of `CITree ℕ` trees rooted at `0` with `dom(t_0) = {[]}` and
`dom(t_{n+1}) = dom(t_n) ∪ {[n]}`, converging to `limSeq` while failing Cauchyness at level `1`. -/
def nonCauchyTreeSeq (n : ℕ) : CITree ℕ where
  root := 0
  paths :=
    { toTree :=
        ⟨{ α : List ℕ | α = [] ∨ ∃ k < n, α = [k] }, fun α a h => by
          rcases h with hnil | ⟨k, _, heq⟩
          · exact absurd hnil (List.append_ne_nil_of_right_ne_nil α (List.cons_ne_nil a []))
          · have hlen : α.length + 1 = 1 := by simpa using congrArg List.length heq
            exact Or.inl (List.length_eq_zero_iff.mp (Nat.add_right_cancel hlen))⟩
      root_mem' := Or.inl rfl }

/-- Root of `nonCauchyTreeSeq n` is `0`. -/
@[simp] theorem root_nonCauchyTreeSeq (n : ℕ) : (nonCauchyTreeSeq n).root = 0 := by rfl

/-- Domain membership in `nonCauchyTreeSeq n`. -/
@[simp, grind =] theorem mem_paths_nonCauchyTreeSeq (n : ℕ) (α : List ℕ) :
    α ∈ (nonCauchyTreeSeq n).paths ↔ α = [] ∨ ∃ k < n, α = [k] := Iff.rfl

/-- At `n = 0`, the domain of `nonCauchyTreeSeq 0` is `{[]}`. -/
theorem nonCauchyTreeSeq_zero : ((nonCauchyTreeSeq 0).paths : Set (List ℕ)) = {[]} := by ext α; simp

/-- At `n + 1`, the domain of `nonCauchyTreeSeq (n + 1)` is `dom(t_n) ∪ {[n]}`. -/
theorem nonCauchyTreeSeq_succ (n : ℕ) :
    ((nonCauchyTreeSeq (n + 1)).paths : Set (List ℕ)) =
      ((nonCauchyTreeSeq n).paths : Set (List ℕ)) ∪ {[n]} := by
  ext α
  simp only [SetLike.mem_coe, mem_paths_nonCauchyTreeSeq, Set.mem_union, Set.mem_singleton_iff,
    Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or, exists_eq_left, or_assoc]

/-- `nonCauchyTreeSeq` is monotone in Courcelle's order `≤`. -/
theorem nonCauchyTreeSeq_mono (n : ℕ) : nonCauchyTreeSeq n ≤ nonCauchyTreeSeq (n + 1) :=
  ⟨rfl, fun _ hα => by rw [nonCauchyTreeSeq_succ]; exact Or.inl hα⟩

/-- Every step satisfies `t_n ◁_n t_{n+1}`. -/
theorem nonCauchyTreeSeq_approxLe (n : ℕ) :
    (nonCauchyTreeSeq n).ApproxLe n (nonCauchyTreeSeq (n + 1)) :=
  (le_iff_forall_approxLe.mp (nonCauchyTreeSeq_mono n)) n

/-- Every step agrees at level `0`. -/
theorem nonCauchyTreeSeq_approxEq_zero (n : ℕ) :
    (nonCauchyTreeSeq n).ApproxEq 0 (nonCauchyTreeSeq (n + 1)) := by
  rw [approxEq_iff_domTrunc_eq]; refine ⟨rfl, ?_⟩
  ext α; simp only [mem_domTrunc, Nat.le_zero, List.length_eq_zero_iff, mem_paths_nonCauchyTreeSeq]
  constructor <;> rintro ⟨_, rfl⟩ <;> exact ⟨Or.inl rfl, rfl⟩

/-- Consecutive terms of `nonCauchyTreeSeq` always fail `ApproxEq 1`. -/
theorem nonCauchyTreeSeq_not_approxEq_one (n : ℕ) :
    ¬ (nonCauchyTreeSeq n).ApproxEq 1 (nonCauchyTreeSeq (n + 1)) := by
  intro h; rw [approxEq_iff_domTrunc_eq] at h
  have hm : [n] ∈ (nonCauchyTreeSeq (n + 1)).domTrunc 1 :=
    ⟨Or.inr ⟨n, Nat.lt_succ_self n, rfl⟩, le_rfl⟩
  rw [← h.2] at hm
  obtain ⟨k, hkn, heq⟩ := hm.1.resolve_left (by simp)
  exact Nat.lt_irrefl n ((List.singleton_injective heq) ▸ hkn)

/-- Every term `nonCauchyTreeSeq n` fails `ApproxEq 1` with `limSeq nonCauchyTreeSeq`. -/
theorem nonCauchyTreeSeq_not_approxEq_one_limSeq (n : ℕ) :
    ¬ (nonCauchyTreeSeq n).ApproxEq 1 (limSeq nonCauchyTreeSeq) := by
  intro h; rw [approxEq_iff_domTrunc_eq] at h
  have hm : [n] ∈ (limSeq nonCauchyTreeSeq).domTrunc 1 :=
    ⟨(mem_paths_limSeq _ _).mpr ⟨n + 1, Or.inr ⟨n, Nat.lt_succ_self n, rfl⟩, by simp⟩, le_rfl⟩
  rw [← h.2] at hm
  obtain ⟨k, hkn, heq⟩ := hm.1.resolve_left (by simp)
  exact Nat.lt_irrefl n ((List.singleton_injective heq) ▸ hkn)

end CITree

end Papers.arxiv_1808_02943
