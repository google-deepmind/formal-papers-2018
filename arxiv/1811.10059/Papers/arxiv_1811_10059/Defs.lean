module

public import PaperLib.GroupTheory.Amenable.Coamenable
public import PaperLib.GroupTheory.GroupAction.RootedTree.SelfSimilar
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Rooted Word Trees, Adding Machines, and Coin-Counting Non-Paradoxicality

Foundational definitions and combinatorial obstructions for `arXiv:1811.10059v1` (*Non-paradoxical
action of automata groups on infinite words* by Victoriia Korchemna), formalized in Lean with
standard axioms:

1. **Rooted tree of finite words and its endomorphisms/automorphisms**:
   The simple graph `wordTreeGraph X` on finite words `List X` with parent-child edges between `v`
   and `v ++ [x]`, proof that `wordTreeGraph X` is a tree (`isTree_wordTreeGraph`),
   child-edge-preserving maps (`PreservesChildEdge`) and rooted word-tree endomorphisms
   (`IsWordTreeEnd`), equivalence with `TreeAut.IsTreeAutPerm` for permutations of `List X`, and
   the canonical group isomorphism `wordTreeAutMulEquiv`.
2. **Trivial Mealy states and `m`-ary / binary adding machines**:
   Trivial states `Mealy.IsTrivialState` of invertible Mealy automata, least significant digit
   first base-`m` valuation `lsbDigitVal` and bijection `lsbDigitEquiv`, the general `m`-ary adding
   machine `finOdometerAutomaton` and `finOdometer` with modular increment law
   `lsbDigitVal_finOdometer` and spherical transitivity `isSphericallyTransitive_finOdometer`,
   specialization to the binary odometer `lsbDigitVal_odometer`, and transport `alphabetOdometer`
   to any finite nonempty alphabet.
3. **Paradoxical covers, two-coin partitions, and coin-counting non-paradoxicality**:
   Cover-based paradoxicality `HasParadoxicalCover` and its equivalence with `TauCeti.Paradoxical`,
   the two-coin partition characterization `HasTwoCoinPartition`
   (`hasTwoCoinPartition_iff_paradoxical_univ`), and the superset and direct finite-escape
   coin-counting obstruction lemmas (`not_paradoxical_univ_of_forall_superset_escape`,
   `not_paradoxical_univ_of_forall_escape`, and `isAmenable_of_forall_escape`).

## Main declarations

* `Papers.arxiv_1811_10059.wordTreeGraph`, `Papers.arxiv_1811_10059.isTree_wordTreeGraph`,
  `Papers.arxiv_1811_10059.PreservesChildEdge`, `Papers.arxiv_1811_10059.IsWordTreeEnd`,
  `Papers.arxiv_1811_10059.preservesChildEdge_iff_isWordTreeEnd`,
  `Papers.arxiv_1811_10059.isWordTreeEnd_iff_isTreeAutPerm`,
  `Papers.arxiv_1811_10059.preservesChildEdge_iff_isTreeAutPerm`,
  `Papers.arxiv_1811_10059.wordTreeAutMulEquiv`
* `Papers.arxiv_1811_10059.Mealy.IsTrivialState`, `Papers.arxiv_1811_10059.lsbDigitVal`,
  `Papers.arxiv_1811_10059.lsbDigitEquiv`, `Papers.arxiv_1811_10059.finOdometerAutomaton`,
  `Papers.arxiv_1811_10059.finOdometer`, `Papers.arxiv_1811_10059.lsbDigitVal_finOdometer`,
  `Papers.arxiv_1811_10059.isSphericallyTransitive_finOdometer`,
  `Papers.arxiv_1811_10059.lsbDigitVal_odometer`, `Papers.arxiv_1811_10059.congr`,
  `Papers.arxiv_1811_10059.alphabetOdometer`,
  `Papers.arxiv_1811_10059.isSphericallyTransitive_alphabetOdometer`
* `Papers.arxiv_1811_10059.HasParadoxicalCover`,
  `Papers.arxiv_1811_10059.hasParadoxicalCover_iff_same_arity`,
  `Papers.arxiv_1811_10059.hasParadoxicalCover_iff_paradoxical`,
  `Papers.arxiv_1811_10059.HasTwoCoinPartition`,
  `Papers.arxiv_1811_10059.hasTwoCoinPartition_iff_paradoxical_univ`,
  `Papers.arxiv_1811_10059.not_paradoxical_univ_of_forall_superset_escape`,
  `Papers.arxiv_1811_10059.not_paradoxical_univ_of_forall_escape`,
  `Papers.arxiv_1811_10059.isAmenable_of_forall_escape`

## Source correspondence

* `ActionOfAutomataGroups.tex` (`arXiv:1811.10059v1`):
  * Section 1.1 (lines 26–33): `wordTreeGraph`, `isTree_wordTreeGraph`, `PreservesChildEdge`,
    `IsWordTreeEnd`, `preservesChildEdge_iff_isTreeAutPerm`, `wordTreeAutMulEquiv`.
  * Sections 1.2–1.3 (lines 49–62): `Mealy.IsTrivialState`, `lsbDigitVal`, `lsbDigitEquiv`,
    `lsbDigitVal_odometer`, `finOdometerAutomaton`, `finOdometer`, `lsbDigitVal_finOdometer`,
    `isSphericallyTransitive_finOdometer`, `alphabetOdometer`.
  * Section 1.5 & Sections 2–3 coin-counting arguments (lines 76–78, 112–120, 207–217):
    `HasParadoxicalCover`, `hasParadoxicalCover_iff_same_arity`,
    `hasParadoxicalCover_iff_paradoxical`, `HasTwoCoinPartition`,
    `hasTwoCoinPartition_iff_paradoxical_univ`, `not_paradoxical_univ_of_forall_superset_escape`,
    `not_paradoxical_univ_of_forall_escape`, `isAmenable_of_forall_escape`.
-/

public section

open Function Set TreeAut
open scoped Pointwise

/-! ### 1. Rooted tree of finite words and its endomorphisms/automorphisms -/

namespace Papers.arxiv_1811_10059

section WordTree

/-- Simple graph on finite words `List X` in which two words are adjacent if and only if one is
obtained from the other by appending a single letter `x : X` on the right. -/
@[expose] def wordTreeGraph (X : Type*) : SimpleGraph (List X) where
  Adj u v := (∃ x : X, v = u ++ [x]) ∨ (∃ x : X, u = v ++ [x])
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨x, hx⟩ | ⟨x, hx⟩ <;>
    · have hlen := congrArg List.length hx
      simp at hlen⟩

/-- Adjacency in `wordTreeGraph X` holds iff one word extends the other by one letter on the
right. -/
@[simp, grind =]
theorem wordTreeGraph_adj_iff {X : Type*} {u v : List X} :
    (wordTreeGraph X).Adj u v ↔ (∃ x : X, v = u ++ [x]) ∨ (∃ x : X, u = v ++ [x]) := Iff.rfl

/-- Every word `u` is adjacent to `u ++ [x]` in `wordTreeGraph X`. -/
theorem wordTreeGraph_adj_append_singleton {X : Type*} (u : List X) (x : X) :
    (wordTreeGraph X).Adj u (u ++ [x]) := Or.inl ⟨x, rfl⟩

/-- Every extended word `u ++ [x]` is adjacent to its parent `u` in `wordTreeGraph X`. -/
theorem wordTreeGraph_adj_append_singleton_left {X : Type*} (u : List X) (x : X) :
    (wordTreeGraph X).Adj (u ++ [x]) u := Or.inr ⟨x, rfl⟩

private theorem eq_dropLast_of_wordTreeGraph_adj_of_length_le {X : Type*} {u w : List X}
    (hadj : (wordTreeGraph X).Adj u w) (hle : w.length ≤ u.length) : w = u.dropLast := by
  rcases hadj with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · simp at hle
  · simp

/-- The word graph `wordTreeGraph X` is connected, with every word reachable from the root `[]`. -/
theorem connected_wordTreeGraph (X : Type*) : (wordTreeGraph X).Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have hroot : ∀ w : List X, (wordTreeGraph X).Reachable [] w := fun w ↦ by
    induction w using List.reverseRecOn with
    | nil => exact SimpleGraph.Reachable.refl []
    | append_singleton p x ih =>
      exact ih.trans (wordTreeGraph_adj_append_singleton p x).reachable
  exact (hroot u).symm.trans (hroot v)

/-- The word graph `wordTreeGraph X` is acyclic. -/
theorem isAcyclic_wordTreeGraph (X : Type*) : (wordTreeGraph X).IsAcyclic := by
  classical
  intro v c hc
  obtain ⟨u, hu_mem, hu_max⟩ := Finset.exists_max_image c.support.toFinset List.length
    ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  have hu : u ∈ c.support := List.mem_toFinset.mp hu_mem
  let c' := c.rotate u hu
  have hc' : c'.IsCycle := hc.rotate hu
  have hsnd_mem : c'.snd ∈ c.support := by
    rw [← c.mem_support_rotate_iff u hu]
    exact c'.getVert_mem_support 1
  have hpen_mem : c'.penultimate ∈ c.support := by
    rw [← c.mem_support_rotate_iff u hu]
    exact c'.getVert_mem_support (c'.length - 1)
  have hsnd_eq : c'.snd = u.dropLast :=
    eq_dropLast_of_wordTreeGraph_adj_of_length_le (c'.adj_snd hc'.not_nil)
      (hu_max c'.snd (List.mem_toFinset.mpr hsnd_mem))
  have hpen_eq : c'.penultimate = u.dropLast :=
    eq_dropLast_of_wordTreeGraph_adj_of_length_le (c'.adj_penultimate hc'.not_nil).symm
      (hu_max c'.penultimate (List.mem_toFinset.mpr hpen_mem))
  exact hc'.snd_ne_penultimate (hsnd_eq.trans hpen_eq.symm)

/-- For any alphabet `X`, the graph `wordTreeGraph X` of finite words over `X` is a tree. -/
theorem isTree_wordTreeGraph (X : Type*) : (wordTreeGraph X).IsTree :=
  ⟨connected_wordTreeGraph X, isAcyclic_wordTreeGraph X⟩

/-- A map `f : List X → List X` preserves directed parent-to-child edges if for every word `v`
and letter `x`, `f (v ++ [x])` extends `f v` by a single letter on the right. -/
@[expose] def PreservesChildEdge {X : Type*} (f : List X → List X) : Prop :=
  ∀ (v : List X) (x : X), ∃ y : X, f (v ++ [x]) = f v ++ [y]

/-- Definitional unfolding of `PreservesChildEdge`. -/
theorem preservesChildEdge_def {X : Type*} (f : List X → List X) :
    PreservesChildEdge f = ∀ (v : List X) (x : X), ∃ y : X, f (v ++ [x]) = f v ++ [y] := rfl

/-- Equivalence characterization of `PreservesChildEdge`. -/
@[simp, grind =]
theorem preservesChildEdge_iff {X : Type*} {f : List X → List X} :
    PreservesChildEdge f ↔ ∀ (v : List X) (x : X), ∃ y : X, f (v ++ [x]) = f v ++ [y] := Iff.rfl

/-- Any map satisfying `PreservesChildEdge` preserves adjacency in `wordTreeGraph X`. -/
theorem PreservesChildEdge.adj_wordTreeGraph {X : Type*} {f : List X → List X}
    (hf : PreservesChildEdge f) {u v : List X} (h : (wordTreeGraph X).Adj u v) :
    (wordTreeGraph X).Adj (f u) (f v) := by
  rcases h with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · obtain ⟨y, hy⟩ := hf u x
    exact hy ▸ wordTreeGraph_adj_append_singleton (f u) y
  · obtain ⟨y, hy⟩ := hf v x
    exact hy ▸ wordTreeGraph_adj_append_singleton_left (f v) y

/-- A map `f : List X → List X` is a rooted word-tree endomorphism if it fixes the empty word `[]`
and preserves directed parent-to-child edges. -/
@[expose] def IsWordTreeEnd {X : Type*} (f : List X → List X) : Prop :=
  f [] = [] ∧ PreservesChildEdge f

/-- Definitional unfolding of `IsWordTreeEnd`. -/
theorem isWordTreeEnd_def {X : Type*} (f : List X → List X) :
    IsWordTreeEnd f = (f [] = [] ∧ PreservesChildEdge f) := rfl

/-- Equivalence characterization of `IsWordTreeEnd`. -/
@[simp, grind =]
theorem isWordTreeEnd_iff {X : Type*} {f : List X → List X} :
    IsWordTreeEnd f ↔ f [] = [] ∧ PreservesChildEdge f := Iff.rfl

/-- A map `f : List X → List X` is a rooted word-tree endomorphism if and only if it preserves word
lengths and the prefix relation `List.IsPrefix`. -/
theorem isWordTreeEnd_iff_length_and_prefix {X : Type*} {f : List X → List X} :
    IsWordTreeEnd f ↔
      (∀ v : List X, (f v).length = v.length) ∧ ∀ ⦃v w : List X⦄, v <+: w → f v <+: f w := by
  refine ⟨fun ⟨hf0, hfe⟩ ↦ ⟨fun v ↦ ?_, fun v w hvw ↦ ?_⟩, fun ⟨hlen, hpref⟩ ↦ ⟨?_, fun v x ↦ ?_⟩⟩
  · induction v using List.reverseRecOn with
    | nil => simp [hf0]
    | append_singleton u x ih =>
      obtain ⟨y, hy⟩ := hfe u x
      simp [hy, ih]
  · obtain ⟨u, rfl⟩ := hvw
    induction u using List.reverseRecOn with
    | nil => simp
    | append_singleton u' x ih =>
      rw [← List.append_assoc]
      obtain ⟨y, hy⟩ := hfe (v ++ u') x
      exact ih.trans (hy ▸ List.prefix_append (f (v ++ u')) [y])
  · rw [← List.length_eq_zero_iff, hlen [], List.length_nil]
  · obtain ⟨u, hu⟩ := hpref (List.prefix_append v [x])
    have hlen_u : u.length = 1 := by
      have h1 := congrArg List.length hu
      rw [List.length_append, hlen (v ++ [x]), hlen v, List.length_append,
        List.length_singleton] at h1
      omega
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hlen_u
    exact ⟨y, hu.symm⟩

/-- For a permutation `g` of `List X`, preserving directed parent-to-child edges is equivalent to
being a rooted word-tree endomorphism, since surjectivity forces `g [] = []`. -/
theorem preservesChildEdge_iff_isWordTreeEnd {X : Type*} {g : Equiv.Perm (List X)} :
    PreservesChildEdge g ↔ IsWordTreeEnd g := by
  refine ⟨fun hg ↦ ⟨?_, hg⟩, And.right⟩
  obtain ⟨w, hw⟩ := g.surjective []
  induction w using List.reverseRecOn with
  | nil => exact hw
  | append_singleton v x _ =>
    obtain ⟨y, hy⟩ := hg v x
    rw [hy] at hw
    simp at hw

/-- For a permutation `g` of `List X`, `IsWordTreeEnd g` is equivalent to `IsTreeAutPerm g`. -/
theorem isWordTreeEnd_iff_isTreeAutPerm {X : Type*} {g : Equiv.Perm (List X)} :
    IsWordTreeEnd g ↔ IsTreeAutPerm g := by
  rw [isWordTreeEnd_iff_length_and_prefix, isTreeAutPerm_iff]

/-- For a permutation `g` of `List X`, preserving directed parent-to-child edges is equivalent to
`IsTreeAutPerm g`. -/
theorem preservesChildEdge_iff_isTreeAutPerm {X : Type*} {g : Equiv.Perm (List X)} :
    PreservesChildEdge g ↔ IsTreeAutPerm g :=
  preservesChildEdge_iff_isWordTreeEnd.trans isWordTreeEnd_iff_isTreeAutPerm

/-- Subgroup of `Equiv.Perm (List X)` consisting of permutations that preserve parent-to-child
edges. -/
@[expose] def wordTreeAutSubgroup (X : Type*) : Subgroup (Equiv.Perm (List X)) where
  carrier := {g | PreservesChildEdge g}
  one_mem' v x := ⟨x, rfl⟩
  mul_mem' {g₁ g₂} hg₁ hg₂ v x := by
    obtain ⟨y, hy⟩ := hg₂ v x
    obtain ⟨z, hz⟩ := hg₁ (g₂ v) y
    exact ⟨z, by simp [Equiv.Perm.mul_apply, hy, hz]⟩
  inv_mem' {g} hg :=
    preservesChildEdge_iff_isTreeAutPerm.mpr
      (mem_treeAutSubgroup_iff.mp
        ((treeAutSubgroup X).inv_mem
          (mem_treeAutSubgroup_iff.mpr (preservesChildEdge_iff_isTreeAutPerm.mp hg))))

/-- Group structure on `{g : Equiv.Perm (List X) // PreservesChildEdge g}` inherited from
`Equiv.Perm (List X)`. -/
instance instGroupSubtypePreservesChildEdge (X : Type*) :
    Group {g : Equiv.Perm (List X) // PreservesChildEdge g} :=
  Subgroup.toGroup (wordTreeAutSubgroup X)

/-- Canonical group isomorphism between permutations of `List X` preserving child edges and the
rooted tree automorphism group `TreeAut X`. -/
@[expose] def wordTreeAutMulEquiv (X : Type*) :
    {g : Equiv.Perm (List X) // PreservesChildEdge g} ≃* TreeAut X where
  toFun g := ⟨g.1, mem_treeAutSubgroup_iff.mpr (preservesChildEdge_iff_isTreeAutPerm.mp g.2)⟩
  invFun g := ⟨g.toPerm,
    preservesChildEdge_iff_isTreeAutPerm.mpr (mem_treeAutSubgroup_iff.mp g.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := by ext1 _; rfl

/-- Applying `wordTreeAutMulEquiv X g` to a word `v` evaluates `g.1 v`. -/
@[simp, grind =]
theorem wordTreeAutMulEquiv_apply {X : Type*}
    (g : {g : Equiv.Perm (List X) // PreservesChildEdge g}) (v : List X) :
    wordTreeAutMulEquiv X g v = g.1 v := rfl

/-- Underlying permutation of `(wordTreeAutMulEquiv X).symm g` equals `g.toPerm`. -/
@[simp, grind =]
theorem wordTreeAutMulEquiv_symm_apply {X : Type*} (g : TreeAut X) :
    ((wordTreeAutMulEquiv X).symm g).1 = g.toPerm := rfl

end WordTree

/-! ### 2. Trivial automaton states and `m`-ary / binary adding machines -/

namespace Mealy

/-- A state `q` of an invertible Mealy automaton `M` is trivial if it induces the identity rooted
tree automorphism `1 : TreeAut X`. -/
@[expose] def IsTrivialState {Q X : Type*} (M : MealyAutomaton Q X) (q : Q) : Prop :=
  M.toTreeAut q = 1

/-- Definitional unfolding of `Mealy.IsTrivialState`. -/
theorem isTrivialState_def {Q X : Type*} (M : MealyAutomaton Q X) (q : Q) :
    IsTrivialState M q = (M.toTreeAut q = 1) := rfl

/-- Equivalence characterization of `Mealy.IsTrivialState`. -/
@[simp, grind =]
theorem isTrivialState_iff {Q X : Type*} {M : MealyAutomaton Q X} {q : Q} :
    IsTrivialState M q ↔ M.toTreeAut q = 1 := Iff.rfl

/-- Reaching a trivial state after reading `v` is equivalent to the section `(M.toTreeAut q)|_v`
being trivial. -/
theorem isTrivialState_stepWord_iff {Q X : Type*} (M : MealyAutomaton Q X) (q : Q) (v : List X) :
    IsTrivialState M (M.stepWord q v) ↔ (M.toTreeAut q).restrict v = 1 := by
  rw [isTrivialState_iff, M.restrict_toTreeAut]

end Mealy

section AddingMachine

/-- Evaluation of `levelHom (l + 1) g` on a `cons`-vector `x ::ᵥ v`. -/
@[simp, grind =]
theorem levelHom_cons {X : Type*} (l : ℕ) (g : TreeAut X) (x : X) (v : List.Vector X l) :
    levelHom (l + 1) g (x ::ᵥ v) = g.firstLevelPerm x ::ᵥ levelHom l (g.restrictLetter x) v :=
  Subtype.ext (g.apply_cons x v.1)

/-- Least-significant-digit-first base-`m` valuation of a length-`l` word over `Fin m`. -/
@[expose] def lsbDigitVal {m l : ℕ} (v : List.Vector (Fin m) l) : ℕ :=
  ∑ i : Fin l, (v.get i).val * m ^ (i : ℕ)

/-- Definitional unfolding of `lsbDigitVal`. -/
theorem lsbDigitVal_def {m l : ℕ} (v : List.Vector (Fin m) l) :
    lsbDigitVal v = ∑ i : Fin l, (v.get i).val * m ^ (i : ℕ) := rfl

/-- The empty word `List.Vector.nil` has base-`m` valuation `0`. -/
@[simp, grind =]
theorem lsbDigitVal_nil {m : ℕ} :
    lsbDigitVal (List.Vector.nil : List.Vector (Fin m) 0) = 0 := by
  simp [lsbDigitVal]

/-- Every length-`0` vector has `lsbDigitVal` equal to `0`. -/
theorem lsbDigitVal_zero {m : ℕ} (v : List.Vector (Fin m) 0) : lsbDigitVal v = 0 := by
  rw [Subsingleton.elim v List.Vector.nil, lsbDigitVal_nil]

/-- Least-significant-digit-first recurrence `lsbDigitVal (x ::ᵥ v) = x + m * lsbDigitVal v`. -/
@[simp, grind =]
theorem lsbDigitVal_cons {m l : ℕ} (x : Fin m) (v : List.Vector (Fin m) l) :
    lsbDigitVal (x ::ᵥ v) = x.val + m * lsbDigitVal v := by
  rw [lsbDigitVal, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one, List.Vector.get_cons_zero, Fin.val_succ,
    List.Vector.get_cons_succ, lsbDigitVal, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_succ']
  ring

/-- The base-`m` valuation of any word of length `l` over `Fin m` is strictly less than
`m ^ l`. -/
theorem lsbDigitVal_lt {m l : ℕ} (v : List.Vector (Fin m) l) :
    lsbDigitVal v < m ^ l := by
  induction l with
  | zero =>
    rw [lsbDigitVal_zero v, pow_zero]
    exact Nat.zero_lt_one
  | succ l ih =>
    obtain ⟨x, u, rfl⟩ := List.Vector.exists_eq_cons v
    have hx : x.val < m := x.isLt
    have hu : lsbDigitVal u + 1 ≤ m ^ l := ih u
    calc lsbDigitVal (x ::ᵥ u)
        = x.val + m * lsbDigitVal u := lsbDigitVal_cons x u
      _ < m + m * lsbDigitVal u := Nat.add_lt_add_right hx _
      _ = m * (lsbDigitVal u + 1) := by ring
      _ ≤ m * m ^ l := Nat.mul_le_mul_left m hu
      _ = m ^ (l + 1) := (pow_succ' m l).symm

/-- Inverse of `lsbDigitVal`, reconstructing a length-`l` word over `Fin m` from its base-`m`
value in `Fin (m ^ l)`. -/
@[expose] def lsbDigitOfFin (m : ℕ) [NeZero m] : (l : ℕ) → Fin (m ^ l) → List.Vector (Fin m) l
  | 0, _ => List.Vector.nil
  | l + 1, k =>
    ⟨k.val % m, Nat.mod_lt _ (NeZero.pos m)⟩ ::ᵥ
      lsbDigitOfFin m l ⟨k.val / m, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact k.isLt)⟩

/-- Canonical bijection between length-`l` words over `Fin m` and `Fin (m ^ l)` given by
least-significant-digit-first base-`m` valuation. -/
@[expose] def lsbDigitEquiv (m l : ℕ) [NeZero m] : List.Vector (Fin m) l ≃ Fin (m ^ l) where
  toFun v := ⟨lsbDigitVal v, lsbDigitVal_lt v⟩
  invFun := lsbDigitOfFin m l
  left_inv v := by
    induction l with
    | zero => exact Subsingleton.elim _ _
    | succ l ih =>
      obtain ⟨x, u, rfl⟩ := List.Vector.exists_eq_cons v
      have hm : 0 < m := NeZero.pos m
      have hval : lsbDigitVal (x ::ᵥ u) = x.val + m * lsbDigitVal u := lsbDigitVal_cons x u
      have hmod : (x.val + m * lsbDigitVal u) % m = x.val := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.isLt]
      have hdiv : (x.val + m * lsbDigitVal u) / m = lsbDigitVal u := by
        rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt x.isLt, zero_add]
      dsimp only [lsbDigitOfFin]
      congr 1
      · exact Fin.ext (by dsimp only; rw [hval, hmod])
      · convert ih u using 2
        exact Fin.ext (by dsimp only; rw [hval, hdiv])
  right_inv k := by
    induction l with
    | zero =>
      apply Fin.ext
      dsimp only [lsbDigitOfFin]
      rw [lsbDigitVal_nil]
      exact (Nat.lt_one_iff.mp k.isLt).symm
    | succ l ih =>
      apply Fin.ext
      dsimp only [lsbDigitOfFin]
      rw [lsbDigitVal_cons]
      have hk := congrArg Fin.val (ih ⟨k.val / m,
        Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact k.isLt)⟩)
      dsimp only at hk
      rw [hk, Nat.mod_add_div]

/-- Underlying natural-number value of `lsbDigitEquiv m l v` is `lsbDigitVal v`. -/
@[simp, grind =]
theorem val_lsbDigitEquiv_apply {m l : ℕ} [NeZero m] (v : List.Vector (Fin m) l) :
    (lsbDigitEquiv m l v).val = lsbDigitVal v := rfl

/-- Cyclic increment permutation `x ↦ (x + 1) mod m` on `Fin m`. -/
@[expose] def finSuccPerm (m : ℕ) [NeZero m] : Equiv.Perm (Fin m) where
  toFun x := ⟨(x.val + 1) % m, Nat.mod_lt _ (NeZero.pos m)⟩
  invFun y :=
    if hy : y.val = 0 then ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩
    else ⟨y.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) y.isLt⟩
  left_inv x := by
    ext
    have hx := x.isLt
    by_cases hcarry : x.val + 1 = m
    · simp [hcarry]
      omega
    · have hlt : x.val + 1 < m := by omega
      have hmod : (x.val + 1) % m = x.val + 1 := Nat.mod_eq_of_lt hlt
      simp [hmod]
  right_inv y := by
    ext
    have hm : 0 < m := NeZero.pos m
    have hy_lt := y.isLt
    by_cases hy : y.val = 0
    · simp [hy, Nat.sub_add_cancel hm]
    · have hpos : 1 ≤ y.val := Nat.pos_of_ne_zero hy
      simp [hy, Nat.sub_add_cancel hpos, Nat.mod_eq_of_lt hy_lt]

/-- Underlying natural-number value of `finSuccPerm m x` is `(x.val + 1) % m`. -/
@[simp, grind =]
theorem val_finSuccPerm_apply {m : ℕ} [NeZero m] (x : Fin m) :
    (finSuccPerm m x).val = (x.val + 1) % m := rfl

/-- Two-state invertible Mealy automaton over `Fin m` realizing the `m`-ary adding machine:
state `false` is the identity state and state `true` adds `1` with carry. -/
@[expose] def finOdometerAutomaton (m : ℕ) [NeZero m] : MealyAutomaton Bool (Fin m) where
  output b := if b then finSuccPerm m else 1
  step b x := b && decide (x.val + 1 = m)

/-- The `false` state of `finOdometerAutomaton m` is trivial. -/
theorem isTrivialState_finOdometerAutomaton_false (m : ℕ) [NeZero m] :
    Mealy.IsTrivialState (finOdometerAutomaton m) false := by
  rw [Mealy.isTrivialState_iff]
  ext1 w
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [MealyAutomaton.toTreeAut_cons, one_apply]
    exact congrArg (x :: ·) ih

/-- General `m`-ary adding machine (odometer) in `TreeAut (Fin m)`. -/
@[expose] def finOdometer (m : ℕ) [NeZero m] : TreeAut (Fin m) :=
  (finOdometerAutomaton m).toTreeAut true

/-- First-level permutation of `finOdometer m` is `finSuccPerm m`. -/
@[simp, grind =]
theorem firstLevelPerm_finOdometer (m : ℕ) [NeZero m] :
    (finOdometer m).firstLevelPerm = finSuccPerm m := by
  simp [finOdometer, finOdometerAutomaton]

/-- Single-letter section of `finOdometer m` at `x` carries `finOdometer m` when `x + 1 = m` and
is `1` otherwise. -/
@[simp, grind =]
theorem restrictLetter_finOdometer (m : ℕ) [NeZero m] (x : Fin m) :
    (finOdometer m).restrictLetter x = if x.val + 1 = m then finOdometer m else 1 := by
  rw [finOdometer, MealyAutomaton.restrictLetter_toTreeAut]
  change (finOdometerAutomaton m).toTreeAut (decide (x.val + 1 = m)) = _
  have hfalse : (finOdometerAutomaton m).toTreeAut false = 1 :=
    Mealy.isTrivialState_iff.mp (isTrivialState_finOdometerAutomaton_false m)
  by_cases h : x.val + 1 = m
  · simp [h]
  · simp [h, hfalse]

/-- Modular addition law for the `m`-ary adding machine: on length-`l` words over `Fin m`,
`finOdometer m` increments the base-`m` valuation by `1` modulo `m ^ l`. -/
theorem lsbDigitVal_finOdometer (m l : ℕ) [NeZero m] (v : List.Vector (Fin m) l) :
    lsbDigitVal (levelHom l (finOdometer m) v) = (lsbDigitVal v + 1) % m ^ l := by
  induction l with
  | zero =>
    rw [lsbDigitVal_zero, lsbDigitVal_zero, pow_zero, Nat.mod_one]
  | succ l ih =>
    obtain ⟨x, u, rfl⟩ := List.Vector.exists_eq_cons v
    rw [levelHom_cons, lsbDigitVal_cons, firstLevelPerm_finOdometer, val_finSuccPerm_apply,
      restrictLetter_finOdometer, lsbDigitVal_cons]
    by_cases hx : x.val + 1 = m
    · simp only [hx, ↓reduceIte, Nat.mod_self, zero_add]
      rw [ih]
      have hsum : x.val + m * lsbDigitVal u + 1 = m * (lsbDigitVal u + 1) := by
        calc x.val + m * lsbDigitVal u + 1
            = (x.val + 1) + m * lsbDigitVal u := by ring
          _ = m + m * lsbDigitVal u := by rw [hx]
          _ = m * (lsbDigitVal u + 1) := by ring
      rw [hsum, pow_succ', Nat.mul_mod_mul_left]
    · have hx_lt : x.val + 1 < m := by
        have h := x.isLt
        omega
      simp only [hx, ↓reduceIte, map_one, Equiv.Perm.one_apply]
      rw [Nat.mod_eq_of_lt hx_lt]
      have hsum : x.val + m * lsbDigitVal u + 1 = (x.val + 1) + m * lsbDigitVal u := by ring
      have hlt : (x.val + 1) + m * lsbDigitVal u < m ^ (l + 1) := by
        have hu : lsbDigitVal u + 1 ≤ m ^ l := lsbDigitVal_lt u
        calc (x.val + 1) + m * lsbDigitVal u
            < m + m * lsbDigitVal u := Nat.add_lt_add_right hx_lt _
          _ = m * (lsbDigitVal u + 1) := by ring
          _ ≤ m * m ^ l := Nat.mul_le_mul_left m hu
          _ = m ^ (l + 1) := (pow_succ' m l).symm
      rw [hsum, Nat.mod_eq_of_lt hlt]

private theorem lsbDigitVal_finOdometer_pow (m l k : ℕ) [NeZero m] (v : List.Vector (Fin m) l) :
    lsbDigitVal ((levelHom l (finOdometer m) ^ k) v) = (lsbDigitVal v + k) % m ^ l := by
  induction k with
  | zero =>
    simp [Nat.mod_eq_of_lt (lsbDigitVal_lt v)]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, lsbDigitVal_finOdometer, ih, Nat.mod_add_mod, add_assoc]

/-- The `m`-ary adding machine `finOdometer m` is spherically transitive for every nonzero `m`. -/
theorem isSphericallyTransitive_finOdometer (m : ℕ) [NeZero m] :
    (finOdometer m).IsSphericallyTransitive := by
  rw [isSphericallyTransitive_iff]
  intro l
  let u₀ : List.Vector (Fin m) l := (lsbDigitEquiv m l).symm ⟨0, Nat.pow_pos (NeZero.pos m)⟩
  have hu₀ : lsbDigitVal u₀ = 0 :=
    congrArg Fin.val ((lsbDigitEquiv m l).apply_symm_apply ⟨0, Nat.pow_pos (NeZero.pos m)⟩)
  have hreach : ∀ w : List.Vector (Fin m) l,
      (finOdometer m ^ (lsbDigitVal w : ℤ)) • u₀ = w := fun w ↦ by
    apply (lsbDigitEquiv m l).injective
    ext
    change lsbDigitVal (levelHom l (finOdometer m ^ (lsbDigitVal w : ℤ)) u₀) = lsbDigitVal w
    rw [zpow_natCast, map_pow, lsbDigitVal_finOdometer_pow, hu₀, zero_add,
      Nat.mod_eq_of_lt (lsbDigitVal_lt w)]
  refine ⟨fun u v ↦ ?_⟩
  let ku : ℤ := lsbDigitVal u
  let kv : ℤ := lsbDigitVal v
  have hu : (finOdometer m ^ ku) • u₀ = u := hreach u
  have hv : (finOdometer m ^ kv) • u₀ = v := hreach v
  refine ⟨⟨finOdometer m ^ (kv - ku), kv - ku, rfl⟩, ?_⟩
  change (finOdometer m ^ (kv - ku)) • u = v
  rw [← hu, ← mul_smul, ← zpow_add, sub_add_cancel, hv]

/-- For `m = 2`, `finOdometer 2` coincides with `Fin2.odometer`. -/
theorem finOdometer_two : finOdometer 2 = Fin2.odometer := by
  ext1 w
  induction w with
  | nil => simp
  | cons x w ih =>
    fin_cases x
    · change finOdometer 2 (0 :: w) = Fin2.odometer (0 :: w)
      rw [apply_cons, firstLevelPerm_finOdometer, restrictLetter_finOdometer,
        Fin2.odometer_zero_cons]
      simp [finSuccPerm]
    · change finOdometer 2 (1 :: w) = Fin2.odometer (1 :: w)
      rw [apply_cons, firstLevelPerm_finOdometer, restrictLetter_finOdometer,
        Fin2.odometer_one_cons]
      simp [finSuccPerm, ih]

/-- Binary adding-machine law: on length-`l` binary words, `Fin2.odometer` adds `1` modulo `2 ^ l`
to the least-significant-bit-first binary valuation. -/
theorem lsbDigitVal_odometer (l : ℕ) (v : List.Vector (Fin 2) l) :
    lsbDigitVal (levelHom l Fin2.odometer v) = (lsbDigitVal v + 1) % 2 ^ l := by
  rw [← finOdometer_two, lsbDigitVal_finOdometer]

/-- Bijection `List X ≃ List Y` induced by mapping an alphabet bijection `e : X ≃ Y` letterwise. -/
@[expose] def listMapEquiv {X Y : Type*} (e : X ≃ Y) : List X ≃ List Y where
  toFun := List.map e
  invFun := List.map e.symm
  left_inv w := by simp [List.map_map]
  right_inv w := by simp [List.map_map]

/-- Group isomorphism `TreeAut X ≃* TreeAut Y` induced by an alphabet bijection `e : X ≃ Y`. -/
@[expose] def congr {X Y : Type*} (e : X ≃ Y) : TreeAut X ≃* TreeAut Y where
  toFun g := ⟨(listMapEquiv e).permCongr g.toPerm, mem_treeAutSubgroup_iff.mpr
    ⟨fun v ↦ by simp [listMapEquiv],
     fun {_ _} hvw ↦ List.IsPrefix.map e (g.isPrefix_apply (List.IsPrefix.map e.symm hvw))⟩⟩
  invFun g := ⟨(listMapEquiv e.symm).permCongr g.toPerm, mem_treeAutSubgroup_iff.mpr
    ⟨fun v ↦ by simp [listMapEquiv],
     fun {_ _} hvw ↦ List.IsPrefix.map e.symm (g.isPrefix_apply (List.IsPrefix.map e hvw))⟩⟩
  left_inv g := by
    ext1 v
    change List.map e.symm (List.map e (g (List.map e.symm (List.map e v)))) = g v
    simp [List.map_map]
  right_inv g := by
    ext1 v
    change List.map e (List.map e.symm (g (List.map e (List.map e.symm v)))) = g v
    simp [List.map_map]
  map_mul' g h := by
    ext1 v
    change List.map e (g (h (List.map e.symm v))) =
      List.map e (g (List.map e.symm (List.map e (h (List.map e.symm v)))))
    simp [List.map_map]

/-- Evaluation of `congr e g` at a word `v : List Y`. -/
@[simp, grind =]
theorem congr_apply {X Y : Type*} (e : X ≃ Y) (g : TreeAut X) (v : List Y) :
    congr e g v = List.map e (g (List.map e.symm v)) := rfl

/-- Evaluation of `(congr e).symm g` at a word `v : List X`. -/
@[simp, grind =]
theorem congr_symm_apply {X Y : Type*} (e : X ≃ Y) (g : TreeAut Y) (v : List X) :
    (congr e).symm g v = List.map e.symm (g (List.map e v)) := rfl

/-- Spherical transitivity is preserved under alphabet bijections `congr e`. -/
theorem isSphericallyTransitive_congr {X Y : Type*} (e : X ≃ Y) {g : TreeAut X}
    (hg : g.IsSphericallyTransitive) : (congr e g).IsSphericallyTransitive := by
  rw [isSphericallyTransitive_iff] at hg ⊢
  intro n
  refine ⟨fun u v ↦ ?_⟩
  rcases u with ⟨ul, hul⟩
  rcases v with ⟨vl, hvl⟩
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (hg n).exists_smul_eq
    (List.Vector.map e.symm ⟨ul, hul⟩) (List.Vector.map e.symm ⟨vl, hvl⟩)
  refine ⟨⟨congr e g ^ k, k, rfl⟩, Subtype.ext ?_⟩
  have hk_list : (g ^ k) (List.map e.symm ul) = List.map e.symm vl :=
    congrArg Subtype.val hk
  change (congr e g ^ k) ul = vl
  rw [← map_zpow, congr_apply, hk_list, List.map_map]
  simp

/-- Canonical adding-machine automorphism on any finite nonempty alphabet `X`, transported from
`finOdometer (Nat.card X)` along `Finite.equivFin X`. -/
@[expose] noncomputable def alphabetOdometer (X : Type*) [Finite X] [Nonempty X] : TreeAut X :=
  have : NeZero (Nat.card X) := ⟨Nat.pos_iff_ne_zero.mp Nat.card_pos⟩
  congr (Finite.equivFin X).symm (finOdometer (Nat.card X))

/-- On any finite nonempty alphabet `X`, `alphabetOdometer X` is spherically transitive. -/
theorem isSphericallyTransitive_alphabetOdometer (X : Type*) [Finite X] [Nonempty X] :
    (alphabetOdometer X).IsSphericallyTransitive := by
  have : NeZero (Nat.card X) := ⟨Nat.pos_iff_ne_zero.mp Nat.card_pos⟩
  exact isSphericallyTransitive_congr (Finite.equivFin X).symm
    (isSphericallyTransitive_finOdometer (Nat.card X))

end AddingMachine

/-! ### 3. Paradoxical covers, two-coin partitions, and coin-counting obstructions -/

section ParadoxicalCovers

/-- Cover-based paradoxicality of a subset `E ⊆ α` under an action of `G`: there exist positive
integers `m, n`, pairwise disjoint subsets `A₁, ..., Aₘ, B₁, ..., Bₙ ⊆ E`, and group elements
`g₁, ..., gₘ, h₁, ..., hₙ ∈ G` such that `⋃ i, gᵢ • Aᵢ = E` and `⋃ j, hⱼ • Bⱼ = E`. -/
@[expose] def HasParadoxicalCover (G : Type*) {α : Type*} [SMul G α] (E : Set α) : Prop :=
  ∃ (m n : ℕ), 0 < m ∧ 0 < n ∧
    ∃ (A : Fin m → Set α) (B : Fin n → Set α) (g : Fin m → G) (h : Fin n → G),
      (∀ i, A i ⊆ E) ∧ (∀ j, B j ⊆ E) ∧
      Pairwise (Disjoint on Sum.elim A B) ∧
      (⋃ i, g i • A i) = E ∧ (⋃ j, h j • B j) = E

/-- Definitional unfolding of `HasParadoxicalCover`. -/
theorem hasParadoxicalCover_def (G : Type*) {α : Type*} [SMul G α] (E : Set α) :
    HasParadoxicalCover G E =
      (∃ (m n : ℕ), 0 < m ∧ 0 < n ∧
        ∃ (A : Fin m → Set α) (B : Fin n → Set α) (g : Fin m → G) (h : Fin n → G),
          (∀ i, A i ⊆ E) ∧ (∀ j, B j ⊆ E) ∧
          Pairwise (Disjoint on Sum.elim A B) ∧
          (⋃ i, g i • A i) = E ∧ (⋃ j, h j • B j) = E) := rfl

/-- Equivalence characterization of `HasParadoxicalCover`. -/
@[simp, grind =]
theorem hasParadoxicalCover_iff {G α : Type*} [SMul G α] {E : Set α} :
    HasParadoxicalCover G E ↔
      ∃ (m n : ℕ), 0 < m ∧ 0 < n ∧
        ∃ (A : Fin m → Set α) (B : Fin n → Set α) (g : Fin m → G) (h : Fin n → G),
          (∀ i, A i ⊆ E) ∧ (∀ j, B j ⊆ E) ∧
          Pairwise (Disjoint on Sum.elim A B) ∧
          (⋃ i, g i • A i) = E ∧ (⋃ j, h j • B j) = E := Iff.rfl

/-- `HasParadoxicalCover G E` is equivalent to the symmetric `m = n` cover formulation obtained by
padding the shorter family with empty sets. -/
theorem hasParadoxicalCover_iff_same_arity {G α : Type*} [SMul G α] {E : Set α} :
    HasParadoxicalCover G E ↔
      ∃ (n : ℕ), 0 < n ∧
        ∃ (A B : Fin n → Set α) (g h : Fin n → G),
          (∀ i, A i ⊆ E) ∧ (∀ j, B j ⊆ E) ∧
          Pairwise (Disjoint on Sum.elim A B) ∧
          (⋃ i, g i • A i) = E ∧ (⋃ j, h j • B j) = E := by
  refine ⟨?_, fun ⟨n, hn, A, B, g, h, hAE, hBE, hdisj, hcovA, hcovB⟩ ↦
    ⟨n, n, hn, hn, A, B, g, h, hAE, hBE, hdisj, hcovA, hcovB⟩⟩
  rintro ⟨m, n, hm, hn, A, B, g, h, hAE, hBE, hdisj, hcovA, hcovB⟩
  let k := max m n
  have hk : 0 < k := lt_max_of_lt_left hm
  let A' : Fin k → Set α := fun i ↦ if hi : i.val < m then A ⟨i.val, hi⟩ else ∅
  let B' : Fin k → Set α := fun j ↦ if hj : j.val < n then B ⟨j.val, hj⟩ else ∅
  let g' : Fin k → G := fun i ↦ if hi : i.val < m then g ⟨i.val, hi⟩ else g ⟨0, hm⟩
  let h' : Fin k → G := fun j ↦ if hj : j.val < n then h ⟨j.val, hj⟩ else h ⟨0, hn⟩
  refine ⟨k, hk, A', B', g', h', ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i.val < m <;> simp [A', hi, hAE]
  · intro j
    by_cases hj : j.val < n <;> simp [B', hj, hBE]
  · intro u v huv
    rcases u with i | j <;> rcases v with i' | j'
    · change Disjoint (A' i) (A' i')
      by_cases hi : i.val < m
      · by_cases hi' : i'.val < m
        · simp only [A', hi, hi', ↓reduceDIte]
          refine @hdisj (Sum.inl ⟨i.val, hi⟩) (Sum.inl ⟨i'.val, hi'⟩) fun heq ↦ huv ?_
          exact congrArg Sum.inl (Fin.ext (Fin.mk.inj (Sum.inl.inj heq)))
        · simp [A', hi']
      · simp [A', hi]
    · change Disjoint (A' i) (B' j')
      by_cases hi : i.val < m
      · by_cases hj' : j'.val < n
        · simp only [A', B', hi, hj', ↓reduceDIte]
          exact @hdisj (Sum.inl ⟨i.val, hi⟩) (Sum.inr ⟨j'.val, hj'⟩) Sum.inl_ne_inr
        · simp [B', hj']
      · simp [A', hi]
    · change Disjoint (B' j) (A' i')
      by_cases hj : j.val < n
      · by_cases hi' : i'.val < m
        · simp only [A', B', hj, hi', ↓reduceDIte]
          exact @hdisj (Sum.inr ⟨j.val, hj⟩) (Sum.inl ⟨i'.val, hi'⟩) Sum.inr_ne_inl
        · simp [A', hi']
      · simp [B', hj]
    · change Disjoint (B' j) (B' j')
      by_cases hj : j.val < n
      · by_cases hj' : j'.val < n
        · simp only [B', hj, hj', ↓reduceDIte]
          refine @hdisj (Sum.inr ⟨j.val, hj⟩) (Sum.inr ⟨j'.val, hj'⟩) fun heq ↦ huv ?_
          exact congrArg Sum.inr (Fin.ext (Fin.mk.inj (Sum.inr.inj heq)))
        · simp [B', hj']
      · simp [B', hj]
  · ext x
    simp only [mem_iUnion]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨i, hx⟩
      by_cases hi : i.val < m
      · simp only [A', g', hi, ↓reduceDIte] at hx
        rw [← hcovA]
        exact mem_iUnion.mpr ⟨⟨i.val, hi⟩, hx⟩
      · simp [A', hi] at hx
    · rw [← hcovA, mem_iUnion] at hx
      obtain ⟨i, hx⟩ := hx
      refine ⟨⟨i.val, lt_of_lt_of_le i.isLt (le_max_left m n)⟩, ?_⟩
      simpa [A', g', i.isLt] using hx
  · ext x
    simp only [mem_iUnion]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨j, hx⟩
      by_cases hj : j.val < n
      · simp only [B', h', hj, ↓reduceDIte] at hx
        rw [← hcovB]
        exact mem_iUnion.mpr ⟨⟨j.val, hj⟩, hx⟩
      · simp [B', hj] at hx
    · rw [← hcovB, mem_iUnion] at hx
      obtain ⟨j, hx⟩ := hx
      refine ⟨⟨j.val, lt_of_lt_of_le j.isLt (le_max_right m n)⟩, ?_⟩
      simpa [B', h', j.isLt] using hx

private theorem exists_fin_partition_of_equidecomposable {G α : Type*} [Group G] [MulAction G α]
    {U E : Set α} (hE : E.Nonempty) (hUE : TauCeti.Equidecomposable G U E) :
    ∃ (m : ℕ), 0 < m ∧ ∃ (A : Fin m → Set α) (g : Fin m → G),
      Pairwise (Disjoint on A) ∧ (⋃ i, A i) = U ∧ (⋃ i, g i • A i) = E := by
  classical
  have hU : U.Nonempty := hUE.nonempty_iff.mpr hE
  obtain ⟨f, rfl, rfl⟩ := TauCeti.equidecomposable_iff.mp hUE
  obtain ⟨u₀, hu₀⟩ := hU
  obtain ⟨g₀, hg₀, -⟩ := f.isDecompOn u₀ hu₀
  have hm : 0 < Finset.card f.witness := Finset.card_pos.mpr ⟨g₀, hg₀⟩
  let e : Fin (Finset.card f.witness) ≃ f.witness := f.witness.equivFin.symm
  let g : Fin (Finset.card f.witness) → G := fun i ↦ (e i).1
  have hex : ∀ u (hu : u ∈ f.source), ∃ i : Fin (Finset.card f.witness), f u = g i • u :=
    fun u hu ↦ by
      obtain ⟨k, hk, hku⟩ := f.isDecompOn u hu
      exact ⟨e.symm ⟨k, hk⟩, by simpa [g] using hku⟩
  let A : Fin (Finset.card f.witness) → Set α :=
    fun i ↦ {u : α | ∃ hu : u ∈ f.source, (hex u hu).choose = i}
  refine ⟨Finset.card f.witness, hm, A, g, ?_, ?_, ?_⟩
  · intro i j hij
    refine Set.disjoint_left.mpr fun u ⟨hu, hi⟩ ⟨_, hj⟩ ↦ hij (hi.symm.trans hj)
  · ext u
    simp only [mem_iUnion, A, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hu, _⟩ ↦ hu, fun hu ↦ ⟨(hex u hu).choose, hu, rfl⟩⟩
  · ext y
    simp only [mem_iUnion]
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨i, u, ⟨hu, rfl⟩, rfl⟩
      dsimp only
      have hfu : f u = g (hex u hu).choose • u := (hex u hu).choose_spec
      rw [← hfu]
      exact f.apply_mem_target hu
    · rw [← f.image_source_eq_target] at hy
      obtain ⟨u, hu, rfl⟩ := hy
      exact ⟨(hex u hu).choose, u, ⟨hu, rfl⟩, ((hex u hu).choose_spec).symm⟩

private theorem equidecomposable_of_fin_cover {G α : Type*} [Group G] [MulAction G α]
    {m : ℕ} {A : Fin m → Set α} {g : Fin m → G} {E : Set α}
    (hA : Pairwise (Disjoint on A)) (hcov : (⋃ i, g i • A i) = E) :
    ∃ U ⊆ ⋃ i, A i, TauCeti.Equidecomposable G U E := by
  classical
  let T : Fin m → Set α := fun i ↦ (g i • A i) \ (⋃ k ∈ Finset.univ.filter (· < i), g k • A k)
  have hT_sub : ∀ i, T i ⊆ g i • A i := fun i ↦ sdiff_subset
  have hT_disj : Pairwise (Disjoint on T) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine Set.disjoint_left.mpr fun x hxi hxj ↦ hxj.2 ?_
      exact mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩) (hT_sub i hxi)
    · refine Set.disjoint_left.mpr fun x hxi hxj ↦ hxi.2 ?_
      exact mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgt⟩) (hT_sub j hxj)
  have hT_union : (⋃ i, T i) = E := by
    refine Subset.antisymm (iUnion_subset fun i ↦ (hT_sub i).trans ?_) fun x hx ↦ ?_
    · rw [← hcov]
      exact subset_iUnion (fun k ↦ g k • A k) i
    · rw [← hcov, mem_iUnion] at hx
      let S : Finset (Fin m) := Finset.univ.filter fun i ↦ x ∈ g i • A i
      obtain ⟨i₀, hi₀⟩ := hx
      have hSne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
      let i_min := S.min' hSne
      have hi_mem : x ∈ g i_min • A i_min := (Finset.mem_filter.mp (S.min'_mem hSne)).2
      refine mem_iUnion.mpr ⟨i_min, hi_mem, ?_⟩
      rw [mem_iUnion₂]
      rintro ⟨k, hk, hxk⟩
      have hk_lt : k < i_min := (Finset.mem_filter.mp hk).2
      have hk_le : i_min ≤ k := S.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hxk⟩)
      exact not_lt_of_ge hk_le hk_lt
  let A' : Fin m → Set α := fun i ↦ (g i)⁻¹ • T i
  have hA'_sub : ∀ i, A' i ⊆ A i := fun i x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨z, hz, rfl⟩ := hT_sub i hy
    simpa using hz
  have hA'_smul : ∀ i, g i • A' i = T i := fun i ↦ smul_inv_smul (g i) (T i)
  let univFin : Finset (Fin m) := Finset.univ
  have hA'_disj : (univFin : Set (Fin m)).PairwiseDisjoint A' := fun i _ j _ hij ↦
    (hA hij).mono (hA'_sub i) (hA'_sub j)
  have hT_pdisj : (univFin : Set (Fin m)).PairwiseDisjoint (fun i ↦ g i • A' i) :=
    fun i _ j _ hij ↦ by
      dsimp only [Function.onFun]
      rw [hA'_smul, hA'_smul]
      exact hT_disj hij
  have heq : TauCeti.Equidecomposable G (⋃ i ∈ univFin, A' i) (⋃ i ∈ univFin, g i • A' i) :=
    TauCeti.Equidecomposable.biUnion_finset
      (fun i _ ↦ TauCeti.equidecomposable_smul_set (g i) (A' i)) hA'_disj hT_pdisj
  simp only [univFin, Finset.mem_univ, iUnion_true, hA'_smul, hT_union] at heq
  exact ⟨⋃ i, A' i, iUnion_mono hA'_sub, heq⟩

/-- On any nonempty subset `E ⊆ α`, cover-based paradoxicality `HasParadoxicalCover G E` is
equivalent to `TauCeti.Paradoxical G E`. -/
theorem hasParadoxicalCover_iff_paradoxical {G α : Type*} [Group G] [MulAction G α]
    {E : Set α} (hE : E.Nonempty) :
    HasParadoxicalCover G E ↔ TauCeti.Paradoxical G E := by
  refine ⟨?_, ?_⟩
  · rintro ⟨m, n, -, -, A, B, g, h, hAE, hBE, hdisj, hcovA, hcovB⟩
    have hA_disj : Pairwise (Disjoint on A) := fun i i' hii' ↦
      @hdisj (Sum.inl i) (Sum.inl i') (fun heq ↦ hii' (Sum.inl.inj heq))
    have hB_disj : Pairwise (Disjoint on B) := fun j j' hjj' ↦
      @hdisj (Sum.inr j) (Sum.inr j') (fun heq ↦ hjj' (Sum.inr.inj heq))
    obtain ⟨U, hU_sub, hUE⟩ := equidecomposable_of_fin_cover hA_disj hcovA
    obtain ⟨V, hV_sub, hVE⟩ := equidecomposable_of_fin_cover hB_disj hcovB
    have hUV_disj : Disjoint U V := by
      refine Disjoint.mono hU_sub hV_sub ?_
      rw [disjoint_iUnion_left]
      intro i
      rw [disjoint_iUnion_right]
      intro j
      exact @hdisj (Sum.inl i) (Sum.inr j) Sum.inl_ne_inr
    exact TauCeti.paradoxical_iff_exists_subset.mpr
      ⟨hE, U, hU_sub.trans (iUnion_subset hAE), V, hV_sub.trans (iUnion_subset hBE),
        hUV_disj, hUE, hVE⟩
  · intro hP
    obtain ⟨-, U, V, hUV, rfl, hU, hV⟩ := TauCeti.paradoxical_iff.mp hP
    obtain ⟨m, hm, A, g, hA_disj, hA_union, hA_cov⟩ :=
      exists_fin_partition_of_equidecomposable hE hU
    obtain ⟨n, hn, B, h, hB_disj, hB_union, hB_cov⟩ :=
      exists_fin_partition_of_equidecomposable hE hV
    refine ⟨m, n, hm, hn, A, B, g, h, ?_, ?_, ?_, hA_cov, hB_cov⟩
    · intro i
      exact (subset_iUnion A i).trans (hA_union.subset.trans subset_union_left)
    · intro j
      exact (subset_iUnion B j).trans (hB_union.subset.trans subset_union_right)
    · intro u v huv
      rcases u with i | j <;> rcases v with i' | j'
      · exact hA_disj fun heq ↦ huv (congrArg Sum.inl heq)
      · exact hUV.mono ((subset_iUnion A i).trans hA_union.subset)
          ((subset_iUnion B j').trans hB_union.subset)
      · exact hUV.symm.mono ((subset_iUnion B j).trans hB_union.subset)
          ((subset_iUnion A i').trans hA_union.subset)
      · exact hB_disj fun heq ↦ huv (congrArg Sum.inr heq)

/-- Two-coin partition property for a left action of `G` on `α`: `α` is nonempty and admits a
finite partition `α = A₁ ⊔ ⋯ ⊔ A_d` together with `h₁, ..., h_d ∈ G` such that every element
`x : α` belongs to at least two distinct translates `hᵢ • Aᵢ` and `hⱼ • Aⱼ` (`i ≠ j`). -/
@[expose] def HasTwoCoinPartition (G α : Type*) [SMul G α] : Prop :=
  Nonempty α ∧ ∃ (d : ℕ) (h : Fin d → G) (A : Fin d → Set α),
    Pairwise (Disjoint on A) ∧ (⋃ i, A i) = Set.univ ∧
    ∀ x : α, ∃ i j : Fin d, i ≠ j ∧ x ∈ h i • A i ∧ x ∈ h j • A j

/-- Definitional unfolding of `HasTwoCoinPartition`. -/
theorem hasTwoCoinPartition_def (G α : Type*) [SMul G α] :
    HasTwoCoinPartition G α =
      (Nonempty α ∧ ∃ (d : ℕ) (h : Fin d → G) (A : Fin d → Set α),
        Pairwise (Disjoint on A) ∧ (⋃ i, A i) = Set.univ ∧
        ∀ x : α, ∃ i j : Fin d, i ≠ j ∧ x ∈ h i • A i ∧ x ∈ h j • A j) := rfl

/-- Equivalence characterization of `HasTwoCoinPartition`. -/
@[simp, grind =]
theorem hasTwoCoinPartition_iff {G α : Type*} [SMul G α] :
    HasTwoCoinPartition G α ↔
      Nonempty α ∧ ∃ (d : ℕ) (h : Fin d → G) (A : Fin d → Set α),
        Pairwise (Disjoint on A) ∧ (⋃ i, A i) = Set.univ ∧
        ∀ x : α, ∃ i j : Fin d, i ≠ j ∧ x ∈ h i • A i ∧ x ∈ h j • A j := Iff.rfl

/-- For any group action of `G` on `α`, `HasTwoCoinPartition G α` holds if and only if
`Set.univ : Set α` is `G`-paradoxical. -/
theorem hasTwoCoinPartition_iff_paradoxical_univ {G α : Type*} [Group G] [MulAction G α] :
    HasTwoCoinPartition G α ↔ TauCeti.Paradoxical G (Set.univ : Set α) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨hα, d, h, A, hA_disj, -, hcoins⟩
    let i₁ : α → Fin d := fun x ↦ (hcoins x).choose
    let i₂ : α → Fin d := fun x ↦ (hcoins x).choose_spec.choose
    have hspec : ∀ x : α, i₁ x ≠ i₂ x ∧ x ∈ h (i₁ x) • A (i₁ x) ∧ x ∈ h (i₂ x) • A (i₂ x) :=
      fun x ↦ (hcoins x).choose_spec.choose_spec
    let φ₁ : α → α := fun x ↦ (h (i₁ x))⁻¹ • x
    let φ₂ : α → α := fun x ↦ (h (i₂ x))⁻¹ • x
    have hmem₁ : ∀ x : α, φ₁ x ∈ A (i₁ x) := fun x ↦
      (Set.mem_smul_set_iff_inv_smul_mem).mp (hspec x).2.1
    have hmem₂ : ∀ x : α, φ₂ x ∈ A (i₂ x) := fun x ↦
      (Set.mem_smul_set_iff_inv_smul_mem).mp (hspec x).2.2
    have hinj₁ : Injective φ₁ := fun x y hxy ↦ by
      have hi : i₁ x = i₁ y := by
        by_contra hne
        exact Set.disjoint_left.mp (hA_disj hne) (hmem₁ x) (hxy ▸ hmem₁ y)
      exact MulAction.injective (h (i₁ x))⁻¹ (by simpa [φ₁, hi] using hxy)
    have hinj₂ : Injective φ₂ := fun x y hxy ↦ by
      have hi : i₂ x = i₂ y := by
        by_contra hne
        exact Set.disjoint_left.mp (hA_disj hne) (hmem₂ x) (hxy ▸ hmem₂ y)
      exact MulAction.injective (h (i₂ x))⁻¹ (by simpa [φ₂, hi] using hxy)
    have hdisj : Disjoint (Set.range φ₁) (Set.range φ₂) := by
      refine Set.disjoint_range_iff.mpr fun x y hxy ↦ ?_
      have hi : i₁ x = i₂ y := by
        by_contra hne
        exact Set.disjoint_left.mp (hA_disj hne) (hmem₁ x) (hxy ▸ hmem₂ y)
      have hx_eq_y : x = y :=
        MulAction.injective (h (i₁ x))⁻¹ (by simpa [φ₁, φ₂, hi] using hxy)
      exact (hspec x).1 (hx_eq_y ▸ hi)
    let S : Finset G := Finset.univ.image fun i : Fin d ↦ (h i)⁻¹
    have hcopy₁ : TauCeti.Equidecomposable G (Set.range φ₁) Set.univ := by
      rw [← Set.image_univ]
      exact (Equidecomp.IsDecompOn.equidecomposable_image (S := S)
        (fun x _ ↦ ⟨(h (i₁ x))⁻¹, Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl⟩)
        hinj₁.injOn).symm
    have hcopy₂ : TauCeti.Equidecomposable G (Set.range φ₂) Set.univ := by
      rw [← Set.image_univ]
      exact (Equidecomp.IsDecompOn.equidecomposable_image (S := S)
        (fun x _ ↦ ⟨(h (i₂ x))⁻¹, Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl⟩)
        hinj₂.injOn).symm
    exact TauCeti.paradoxical_iff_exists_subset.mpr
      ⟨Set.univ_nonempty, Set.range φ₁, Set.subset_univ _, Set.range φ₂, Set.subset_univ _,
        hdisj, hcopy₁, hcopy₂⟩
  · intro hP
    have hα : Nonempty α := Set.nonempty_iff_univ_nonempty.mpr hP.nonempty
    obtain ⟨hE, U, V, hUV, hUV_univ, hU, hV⟩ := TauCeti.paradoxical_iff.mp hP
    obtain ⟨m, -, A₁, g₁, hA₁_disj, hA₁_union, hA₁_cov⟩ :=
      exists_fin_partition_of_equidecomposable hE hU
    obtain ⟨n, -, A₂, g₂, hA₂_disj, hA₂_union, hA₂_cov⟩ :=
      exists_fin_partition_of_equidecomposable hE hV
    let e := finSumFinEquiv (m := m) (n := n)
    let h : Fin (m + n) → G := Sum.elim g₁ g₂ ∘ e.symm
    let A : Fin (m + n) → Set α := Sum.elim A₁ A₂ ∘ e.symm
    refine ⟨hα, m + n, h, A, ?_, ?_, fun x ↦ ?_⟩
    · intro k₁ k₂ hk
      have hne : e.symm k₁ ≠ e.symm k₂ := e.symm.injective.ne hk
      change Disjoint (Sum.elim A₁ A₂ (e.symm k₁)) (Sum.elim A₁ A₂ (e.symm k₂))
      rcases h1 : e.symm k₁ with i | j <;> rcases h2 : e.symm k₂ with i' | j' <;>
        rw [h2] at hne <;> dsimp only [Sum.elim_inl, Sum.elim_inr]
      · exact hA₁_disj fun heq ↦ hne (h1.trans (congrArg Sum.inl heq))
      · exact hUV.mono ((subset_iUnion A₁ i).trans hA₁_union.subset)
          ((subset_iUnion A₂ j').trans hA₂_union.subset)
      · exact hUV.symm.mono ((subset_iUnion A₂ j).trans hA₂_union.subset)
          ((subset_iUnion A₁ i').trans hA₁_union.subset)
      · exact hA₂_disj fun heq ↦ hne (h1.trans (congrArg Sum.inr heq))
    · refine Set.eq_univ_iff_forall.mpr fun x ↦ mem_iUnion.mpr ?_
      have hx : x ∈ U ∪ V := hUV_univ.symm ▸ Set.mem_univ x
      rcases hx with hxU | hxV
      · rw [← hA₁_union, mem_iUnion] at hxU
        obtain ⟨i, hi⟩ := hxU
        exact ⟨e (Sum.inl i), by simpa [A] using hi⟩
      · rw [← hA₂_union, mem_iUnion] at hxV
        obtain ⟨j, hj⟩ := hxV
        exact ⟨e (Sum.inr j), by simpa [A] using hj⟩
    · have hx₁ : x ∈ ⋃ i, g₁ i • A₁ i := hA₁_cov.symm ▸ Set.mem_univ x
      have hx₂ : x ∈ ⋃ j, g₂ j • A₂ j := hA₂_cov.symm ▸ Set.mem_univ x
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx₁
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx₂
      refine ⟨e (Sum.inl i), e (Sum.inr j), e.injective.ne Sum.inl_ne_inr, ?_, ?_⟩
      · simpa [h, A] using hi
      · simpa [h, A] using hj

/-- Superset coin-counting obstruction to paradoxicality: if for every finite tuple
`h : Fin d → G` there exist finite subsets `F ⊆ F'` of `α` with `F` nonempty such that
`|F'| + ∑ i, |{x ∈ F | hᵢ⁻¹ • x ∉ F'}| < 2 |F|`, then `α` is not `G`-paradoxical. -/
theorem not_paradoxical_univ_of_forall_superset_escape {G α : Type*} [Group G] [MulAction G α]
    (hex : ∀ (d : ℕ) (h : Fin d → G),
      ∃ F F' : Set α, F.Finite ∧ F'.Finite ∧ F.Nonempty ∧ F ⊆ F' ∧
        Nat.card F' + ∑ i : Fin d, Nat.card {x : α | x ∈ F ∧ (h i)⁻¹ • x ∉ F'} < 2 * Nat.card F) :
    ¬ TauCeti.Paradoxical G (Set.univ : Set α) := by
  classical
  intro hP
  obtain ⟨-, d, h, A, hA_disj, -, hcoins⟩ := hasTwoCoinPartition_iff_paradoxical_univ.mpr hP
  obtain ⟨F, F', hF_fin, hF'_fin, -, -, hlt⟩ := hex d h
  let sF : Finset α := hF_fin.toFinset
  let sF' : Finset α := hF'_fin.toFinset
  have hcardF : Nat.card F = sF.card := by
    rw [← hF_fin.coe_toFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hcardF' : Nat.card F' = sF'.card := by
    rw [← hF'_fin.coe_toFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  let E : Fin d → Finset α := fun i ↦ sF.filter fun x ↦ (h i)⁻¹ • x ∉ F'
  have hcardE : ∀ i : Fin d, Nat.card {x : α | x ∈ F ∧ (h i)⁻¹ • x ∉ F'} = (E i).card := fun i ↦ by
    have hcoe : ((E i : Finset α) : Set α) = {x : α | x ∈ F ∧ (h i)⁻¹ • x ∉ F'} := by
      ext x
      simp [E, sF]
    rw [← hcoe, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  let C : Finset (Fin d × α) := (Finset.univ ×ˢ sF).filter fun p ↦ p.2 ∈ h p.1 • A p.1
  have hlow : 2 * sF.card ≤ C.card := by
    have hsum : C.card = ∑ x ∈ sF, (Finset.univ.filter fun i : Fin d ↦ x ∈ h i • A i).card := by
      rw [Finset.card_filter, Finset.sum_product_right]
      exact Finset.sum_congr rfl fun x _ ↦ (Finset.card_filter _ _).symm
    have h2 : 2 * sF.card = ∑ _x ∈ sF, 2 := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hsum, h2]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    obtain ⟨i, j, hij, hxi, hxj⟩ := hcoins x
    have hpair : ({i, j} : Finset (Fin d)) ⊆
        Finset.univ.filter (fun k : Fin d ↦ x ∈ h k • A k) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> simp [hxi, hxj]
    calc 2 = ({i, j} : Finset (Fin d)).card := (Finset.card_pair hij).symm
      _ ≤ (Finset.univ.filter fun k : Fin d ↦ x ∈ h k • A k).card := Finset.card_le_card hpair
  let Cin : Finset (Fin d × α) := C.filter fun p ↦ (h p.1)⁻¹ • p.2 ∈ F'
  let Cout : Finset (Fin d × α) := C.filter fun p ↦ (h p.1)⁻¹ • p.2 ∉ F'
  have hsplit : C.card = Cin.card + Cout.card :=
    (Finset.card_filter_add_card_filter_not (s := C)
      (p := fun p : Fin d × α ↦ (h p.1)⁻¹ • p.2 ∈ F')).symm
  have hCin_le : Cin.card ≤ sF'.card := by
    refine Finset.card_le_card_of_injOn (fun p : Fin d × α ↦ (h p.1)⁻¹ • p.2)
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    · have hp' : p ∈ Cin := Finset.mem_coe.mp hp
      exact Finset.mem_coe.mpr (hF'_fin.mem_toFinset.mpr (Finset.mem_filter.mp hp').2)
    · have hp₁C : p₁ ∈ C := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).1
      have hp₂C : p₂ ∈ C := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).1
      have hm₁ : (h p₁.1)⁻¹ • p₁.2 ∈ A p₁.1 :=
        Set.mem_smul_set_iff_inv_smul_mem.mp (Finset.mem_filter.mp hp₁C).2
      have hm₂ : (h p₂.1)⁻¹ • p₂.2 ∈ A p₂.1 :=
        Set.mem_smul_set_iff_inv_smul_mem.mp (Finset.mem_filter.mp hp₂C).2
      dsimp only at heq
      have hi : p₁.1 = p₂.1 := by
        by_contra hne
        exact Set.disjoint_left.mp (hA_disj hne) hm₁ (heq ▸ hm₂)
      have hx : p₁.2 = p₂.2 :=
        MulAction.injective (h p₁.1)⁻¹ (by simpa [hi] using heq)
      exact Prod.ext hi hx
  have hCout_le : Cout.card ≤ ∑ i : Fin d, (E i).card := by
    have hCout_eq : Cout = (Finset.univ ×ˢ sF).filter
        (fun p : Fin d × α ↦ p.2 ∈ h p.1 • A p.1 ∧ (h p.1)⁻¹ • p.2 ∉ F') :=
      Finset.filter_filter _ _ _
    rw [hCout_eq, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.card_filter]
    refine Finset.card_le_card fun x hx ↦ ?_
    simp only [Finset.mem_filter] at hx
    exact Finset.mem_filter.mpr ⟨hx.1, hx.2.2⟩
  rw [hcardF, hcardF', Finset.sum_congr rfl fun i _ ↦ hcardE i] at hlt
  omega

/-- Direct coin-counting obstruction to paradoxicality: if for every finite tuple `h : Fin d → G`
there exists a finite nonempty subset `F ⊆ α` such that
`∑ i, |{x ∈ F | hᵢ⁻¹ • x ∉ F}| < |F|`, then `α` is not `G`-paradoxical. -/
theorem not_paradoxical_univ_of_forall_escape {G α : Type*} [Group G] [MulAction G α]
    (hex : ∀ (d : ℕ) (h : Fin d → G),
      ∃ F : Set α, F.Finite ∧ F.Nonempty ∧
        ∑ i : Fin d, Nat.card {x : α | x ∈ F ∧ (h i)⁻¹ • x ∉ F} < Nat.card F) :
    ¬ TauCeti.Paradoxical G (Set.univ : Set α) := by
  refine not_paradoxical_univ_of_forall_superset_escape fun d h ↦ ?_
  obtain ⟨F, hF_fin, hF_ne, hlt⟩ := hex d h
  exact ⟨F, F, hF_fin, hF_fin, hF_ne, Subset.rfl, by omega⟩

/-- On a nonempty carrier `α`, the superset coin-counting escape condition implies that the left
action of `G` on `α` is amenable. -/
theorem isAmenable_of_forall_superset_escape {G α : Type*} [Group G] [MulAction G α] [Nonempty α]
    (hex : ∀ (d : ℕ) (h : Fin d → G),
      ∃ F F' : Set α, F.Finite ∧ F'.Finite ∧ F.Nonempty ∧ F ⊆ F' ∧
        Nat.card F' + ∑ i : Fin d, Nat.card {x : α | x ∈ F ∧ (h i)⁻¹ • x ∉ F'} < 2 * Nat.card F) :
    MulAction.IsAmenable G α :=
  MulAction.isAmenable_iff_not_paradoxical.mpr
    (not_paradoxical_univ_of_forall_superset_escape hex)

/-- On a nonempty carrier `α`, if for every finite tuple `h : Fin d → G` there exists a finite
nonempty subset `F ⊆ α` with `∑ i, |{x ∈ F | hᵢ⁻¹ • x ∉ F}| < |F|`, then `G` acts amenably on
`α`. -/
theorem isAmenable_of_forall_escape {G α : Type*} [Group G] [MulAction G α] [Nonempty α]
    (hex : ∀ (d : ℕ) (h : Fin d → G),
      ∃ F : Set α, F.Finite ∧ F.Nonempty ∧
        ∑ i : Fin d, Nat.card {x : α | x ∈ F ∧ (h i)⁻¹ • x ∉ F} < Nat.card F) :
    MulAction.IsAmenable G α :=
  MulAction.isAmenable_iff_not_paradoxical.mpr (not_paradoxical_univ_of_forall_escape hex)

end ParadoxicalCovers

end Papers.arxiv_1811_10059
