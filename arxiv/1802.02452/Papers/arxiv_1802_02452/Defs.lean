module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunice G Mphako-Banda, Johan Kok, Sudev
   Naduvath, "Some Properties of Fibonacci-Sum Set-Graphs", arXiv:1802.02452 (v1),
   https://arxiv.org/abs/1802.02452. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Fib.Basic
public import PaperLib.Combinatorics.Graph.Degree
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Fibonacci-Sum Set-Graphs

This module formalizes the foundational graph constructions from Mphako-Banda, Kok, and
Naduvath (*Some Properties of Fibonacci-Sum Set-Graphs*, `arXiv:1802.02452v1`):

* `IsFib`: membership in the Fibonacci sequence $\mathcal{F} = \{f_n\}_{n \ge 0}$.
* `FibVertex`: non-empty subsets of $A^{(n)} = \{1, \dots, n\}$, corresponding canonically to
  the vertices $v_{s,i} \mapsto A^{(n)}_{s,i}$ of set-graphs.
* `fibonacciSumGraph`: the Fibonacci-sum graph $G^F_n$ on $\{1, \dots, n\}$.
* `setGraph`: the set-graph $G_{A^{(n)}}$ (Definition 2.1, `Defn-2.1`).
* `fibonacciSumSetGraph`: the Fibonacci-sum multigraph $G^F_{A^{(n)}}$ with loops and
  parallel edges (Definition 2.2, `Defn-2.2`), whose popped graph
  $G^{F^\backepsilon}_{A^{(n)}}$ (Definition 2.4, `Defn-2.3`) is
  `(fibonacciSumSetGraph n).toSimpleGraph`.
* `loopSequence`: the loop-count sequence along a vertex listing (Definition 2.3).
* `IsEaredClique` and `earedCliqueNum`: eared cliques and $\omega_e(G)$ (Section 3).
* `graphSetGraph`: the set-graph $G_{V(G)}$ of a base graph (Section 3).

## Source correspondence

* Section 1 (`main.tex:118`): Fibonacci sequence $\mathcal{F}$ and Fibonacci-sum graph $G^F_n$.
* Definition 2.1 (`Defn-2.1`, `main.tex:126-128`): `setGraph`.
* Definition 2.2 (`Defn-2.2`, `main.tex:170-172`): `fibonacciSumSetGraph`.
* Definition 2.3 (`main.tex:294-296`): `loopSequence`.
* Definition 2.4 (`Defn-2.3`, `main.tex:331-333`): popped graph `Graph.toSimpleGraph`,
  `poppedFibonacciSumSetGraph_adj_iff`.
* Section 3 (`main.tex:392`, `408`): `IsEaredClique`, `earedCliqueNum`, `graphSetGraph`.

## Formalization Notes

None in this module; see `README.md` (`## Formalization Notes`) for statement notes on
Theorem 2.5 and Proposition 2.9.
-/

public section

namespace Papers.arxiv_1802_02452

open Finset Graph

/-- A natural number belongs to the Fibonacci sequence $\mathcal{F} = \{f_k\}_{k \ge 0}$. -/
def IsFib (m : ℕ) : Prop :=
  m ∈ Set.range Nat.fib

/-- Unfolding lemma for `IsFib`. -/
@[simp]
theorem isFib_iff {m : ℕ} : IsFib m ↔ ∃ k : ℕ, Nat.fib k = m := by
  rfl

private lemma id_le_fib_of_five_le : ∀ k : ℕ, 5 ≤ k → k ≤ Nat.fib k
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, hk => by omega
  | 3, hk => by omega
  | 4, hk => by omega
  | 5, _ => by decide
  | 6, _ => by decide
  | k + 7, _ => by
    have h1 : k + 5 ≤ Nat.fib (k + 5) := id_le_fib_of_five_le (k + 5) (by omega)
    have h2 : k + 6 ≤ Nat.fib (k + 5 + 1) := id_le_fib_of_five_le (k + 6) (by omega)
    rw [Nat.fib_add_two]
    omega

/-- Bounded search characterization of Fibonacci numbers. -/
theorem isFib_iff_exists_le (m : ℕ) :
    IsFib m ↔ ∃ k ∈ Finset.range (m + 5), Nat.fib k = m := by
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨k, Finset.mem_range.mpr ?_, rfl⟩
    by_cases hk : k < 5
    · omega
    · have := id_le_fib_of_five_le k (by omega)
      omega
  · rintro ⟨k, _, rfl⟩
    exact ⟨k, rfl⟩

/-- Decidability of Fibonacci membership via bounded search. -/
instance instDecidablePredIsFib : DecidablePred IsFib := fun m ↦
  decidable_of_iff (∃ k ∈ Finset.range (m + 5), Nat.fib k = m) (isFib_iff_exists_le m).symm

/-- Non-empty subsets of $A^{(n)} = \{1, \dots, n\}$, indexing the vertices $v_{s,i}$
of set-graphs on $A^{(n)}$. -/
abbrev FibVertex (n : ℕ) : Type :=
  {S : Finset ℕ // S ⊆ Finset.Icc 1 n ∧ S.Nonempty}

/-- Finite type instance for `FibVertex n` via non-empty elements of `(Finset.Icc 1 n).powerset`. -/
scoped instance instFintypeFibVertex (n : ℕ) : Fintype (FibVertex n) :=
  Fintype.ofEquiv {S : (Finset.Icc 1 n).powerset // S.1.Nonempty}
    { toFun := fun S ↦ ⟨S.1.1, Finset.mem_powerset.mp S.1.2, S.2⟩
      invFun := fun S ↦ ⟨⟨S.1, Finset.mem_powerset.mpr S.2.1⟩, S.2.2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }

/-- The ambient set $A^{(n)} = \{1, \dots, n\}$. -/
def baseSet (n : ℕ) : Finset ℕ :=
  Finset.Icc 1 n

/-- Defining equation for `baseSet`. -/
theorem baseSet_def (n : ℕ) : baseSet n = Finset.Icc 1 n := by
  rfl

/-- Membership in `baseSet n`. -/
@[simp]
theorem mem_baseSet {n i : ℕ} : i ∈ baseSet n ↔ 1 ≤ i ∧ i ≤ n := by
  simp [baseSet_def]

/-- Cardinality of `baseSet n`. -/
@[simp]
theorem card_baseSet (n : ℕ) : (baseSet n).card = n := by
  simp [baseSet_def]

/-- The number of vertices in $G_{A^{(n)}}$ and $G^F_{A^{(n)}}$ is $2^n - 1$. -/
theorem card_fibVertex (n : ℕ) : Fintype.card (FibVertex n) = 2 ^ n - 1 := by
  have h1 : Fintype.card (FibVertex n) = ((Finset.Icc 1 n).powerset.erase ∅).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun S ↦ ⟨S.1, Finset.mem_erase.mpr
          ⟨Finset.nonempty_iff_ne_empty.mp S.2.2, Finset.mem_powerset.mpr S.2.1⟩⟩
        invFun := fun S ↦
          ⟨S.1, Finset.mem_powerset.mp (Finset.mem_erase.mp S.2).2,
            Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp S.2).1⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext rfl }
  rw [h1, Finset.card_erase_of_mem (Finset.empty_mem_powerset _)]
  simp

/-- The top vertex $v_{2^n-1, 1}$ corresponding to the full set $A^{(n)} = \{1, \dots, n\}$
for $n \ge 1$. -/
def topFibVertex (n : ℕ) (hn : 1 ≤ n) : FibVertex n :=
  ⟨Finset.Icc 1 n, Finset.Subset.refl _, ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩⟩

/-- Underlying finset of `topFibVertex`. -/
@[simp]
theorem topFibVertex_val (n : ℕ) (hn : 1 ≤ n) : (topFibVertex n hn).1 = Finset.Icc 1 n := by
  rfl

/-- The initial-segment vertex $v_{m, 1}$ corresponding to $\{1, \dots, m\} \subseteq A^{(n)}$
for $1 \le m \le n$. -/
def initFibVertex (n m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n) : FibVertex n :=
  ⟨Finset.Icc 1 m, Finset.Icc_subset_Icc_right hmn, ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm1⟩⟩⟩

/-- Underlying finset of `initFibVertex`. -/
@[simp]
theorem initFibVertex_val (n m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    (initFibVertex n m hm1 hmn).1 = Finset.Icc 1 m := by
  rfl

/-- Every positive integer $m \ge 1$ lies in a unique half-open Fibonacci interval
$[f_k, f_{k+1})$ with $k \ge 2$. -/
theorem exists_fib_interval {m : ℕ} (hm : 1 ≤ m) :
    ∃ k : ℕ, 2 ≤ k ∧ Nat.fib k ≤ m ∧ m < Nat.fib (k + 1) := by
  have hex : ∃ k : ℕ, m < Nat.fib (k + 1) := by
    refine ⟨m + 5, ?_⟩
    have hle : m + 6 ≤ Nat.fib (m + 6) := id_le_fib_of_five_le (m + 6) (by omega)
    have heq : (m + 5) + 1 = m + 6 := by omega
    rw [heq]
    omega
  let k := Nat.find hex
  have hk_lt : m < Nat.fib (k + 1) := Nat.find_spec hex
  have hk_ge : 2 ≤ k := by
    rcases k with _ | _ | k
    · simp at hk_lt; omega
    · simp at hk_lt; omega
    · omega
  refine ⟨k, hk_ge, ?_, hk_lt⟩
  have hpred : ¬ m < Nat.fib ((k - 1) + 1) := Nat.find_min hex (by omega)
  have heq : (k - 1) + 1 = k := by omega
  rw [heq] at hpred
  omega

/-- Every element $i \in \{1, \dots, n\}$ for $n \ge 2$ has a distinct Fibonacci partner
$j \in \{1, \dots, n\}$ such that $i + j \in \mathcal{F}$. -/
theorem fibPartner_exists {n i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ i ≠ j ∧ IsFib (i + j) := by
  by_cases hi1_eq : i = 1
  · exact ⟨2, by omega, hn, by omega, ⟨4, by subst hi1_eq; rfl⟩⟩
  by_cases hi2_eq : i = 2
  · exact ⟨1, by omega, by omega, by omega, ⟨4, by subst hi2_eq; rfl⟩⟩
  obtain ⟨k, hk2, hfk, hfk1⟩ := exists_fib_interval hi1
  have hk3 : 3 ≤ k := by
    by_contra hlt
    have hk_eq : k = 2 := by omega
    subst hk_eq
    have hf3 : Nat.fib (2 + 1) = 2 := by decide
    omega
  by_cases heq : i = Nat.fib k
  · refine ⟨Nat.fib (k - 1), Nat.fib_pos.mpr (by omega), ?_, ?_, ⟨k + 1, ?_⟩⟩
    · have : Nat.fib (k - 1) ≤ Nat.fib k := Nat.fib_mono (by omega)
      omega
    · have hlt : Nat.fib (k - 1) < Nat.fib ((k - 1) + 1) :=
        Nat.fib_lt_fib_succ (n := k - 1) (by omega)
      have h1 : (k - 1) + 1 = k := by omega
      rw [h1] at hlt
      omega
    · have hrec : Nat.fib ((k - 1) + 2) = Nat.fib (k - 1) + Nat.fib ((k - 1) + 1) :=
        Nat.fib_add_two
      have h1 : (k - 1) + 2 = k + 1 := by omega
      have h2 : (k - 1) + 1 = k := by omega
      rw [h1, h2] at hrec
      omega
  · have hrec : Nat.fib (k + 1) = Nat.fib k + Nat.fib (k - 1) := by
      have := @Nat.fib_add_two (k - 1)
      have h1 : (k - 1) + 2 = k + 1 := by omega
      have h2 : (k - 1) + 1 = k := by omega
      rw [h1, h2] at this
      omega
    have hmono : Nat.fib (k - 1) < Nat.fib ((k - 1) + 1) :=
      Nat.fib_lt_fib_succ (n := k - 1) (by omega)
    have h1 : (k - 1) + 1 = k := by omega
    rw [h1] at hmono
    exact ⟨Nat.fib (k + 1) - i, by omega, by omega, by omega, ⟨k + 1, by omega⟩⟩

/-- The Fibonacci-sum graph $G^F_n$ on $\{1, \dots, n\}$, where distinct integers $i \neq j$
are adjacent iff $i + j \in \mathcal{F}$. -/
def fibonacciSumGraph (n : ℕ) : SimpleGraph (Finset.Icc 1 n) where
  Adj i j := i ≠ j ∧ IsFib (i.1 + j.1)
  symm := ⟨fun _ _ ⟨hne, hfib⟩ ↦ ⟨hne.symm, by rwa [Nat.add_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `fibonacciSumGraph`. -/
@[simp]
theorem fibonacciSumGraph_adj {n : ℕ} {i j : Finset.Icc 1 n} :
    (fibonacciSumGraph n).Adj i j ↔ i ≠ j ∧ IsFib (i.1 + j.1) := by
  rfl

/-- Number of edges $\varepsilon(G^F_n)$ of the Fibonacci-sum graph $G^F_n$, counted as
ordered pairs $(i, j) \in \{1, \dots, n\}^2$ with $i < j$ and $i + j \in \mathcal{F}$. -/
def fibSumGraphEdgeCount (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p ↦ p.1 < p.2 ∧ IsFib (p.1 + p.2))).card

/-- Defining equation for `fibSumGraphEdgeCount`. -/
theorem fibSumGraphEdgeCount_def (n : ℕ) :
    fibSumGraphEdgeCount n =
      ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p ↦ p.1 < p.2 ∧ IsFib (p.1 + p.2))).card := by
  rfl

/-- The set-graph $G_{A}$ (Definition 2.1, `Defn-2.1`) whose vertices are non-empty subsets
of $A$ and where distinct subsets are adjacent iff they intersect. -/
def setGraph {α : Type*} (A : Finset α) :
    SimpleGraph {S : Finset α // S ⊆ A ∧ S.Nonempty} where
  Adj S T := S ≠ T ∧ ¬ Disjoint S.1 T.1
  symm := ⟨fun _ _ ⟨hne, hdisj⟩ ↦ ⟨hne.symm, fun h ↦ hdisj h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `setGraph`. -/
@[simp]
theorem setGraph_adj {α : Type*} {A : Finset α}
    {S T : {S : Finset α // S ⊆ A ∧ S.Nonempty}} :
    (setGraph A).Adj S T ↔ S ≠ T ∧ ¬ Disjoint S.1 T.1 := by
  rfl

/-- Edge carrier type for the Fibonacci-sum set-graph $G^F_{A^{(n)}}$. An edge between
subsets $U$ and $W$ is recorded as an unordered pair $s((U, i), (W, j))$ with
$i \in U$, $j \in W$, $i \neq j$, and $i + j \in \mathcal{F}$. -/
abbrev FibSetEdge (n : ℕ) : Type :=
  Sym2 (FibVertex n × ℕ)

/-- The Fibonacci-sum set-graph $G^F_{A^{(n)}}$ (Definition 2.2, `Defn-2.2`), a finite
multigraph with loops and parallel edges on the $2^n - 1$ non-empty subsets of
$\{1, \dots, n\}$. -/
def fibonacciSumSetGraph (n : ℕ) : Graph (FibVertex n) (FibSetEdge n) where
  vertexSet := Set.univ
  IsLink e U W :=
    ∃ (i j : ℕ), i ∈ U.1 ∧ j ∈ W.1 ∧ i ≠ j ∧ IsFib (i + j) ∧ e = s((U, i), (W, j))
  isLink_symm _ _ := ⟨fun _ _ ⟨i, j, hi, hj, hne, hfib, he⟩ ↦
    ⟨j, i, hj, hi, hne.symm, by rwa [Nat.add_comm], by rw [he, Sym2.eq_swap]⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w ⟨i, j, _, _, _, _, rfl⟩ ⟨i', j', _, _, _, _, he'⟩
    rw [Sym2.eq_iff] at he'
    rcases he' with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl (congrArg Prod.fst h1)
    · exact Or.inr (congrArg Prod.fst h1)
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- Vertex set of `fibonacciSumSetGraph n`. -/
@[simp]
theorem vertexSet_fibonacciSumSetGraph (n : ℕ) :
    V(fibonacciSumSetGraph n) = Set.univ := by
  rfl

/-- Finite type instance for the vertex subtype $V(G^F_{A^{(n)}})$. -/
scoped instance instFintypeVertexSetFibSetGraph (n : ℕ) :
    Fintype V(fibonacciSumSetGraph n) :=
  Fintype.ofEquiv (FibVertex n)
    { toFun := fun S ↦ ⟨S, by rw [vertexSet_fibonacciSumSetGraph]; exact Set.mem_univ _⟩
      invFun := fun S ↦ S.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl }

/-- Link characterization for `fibonacciSumSetGraph n`. -/
@[simp]
theorem fibonacciSumSetGraph_isLink {n : ℕ} {e : FibSetEdge n} {U W : FibVertex n} :
    (fibonacciSumSetGraph n).IsLink e U W ↔
      ∃ (i j : ℕ), i ∈ U.1 ∧ j ∈ W.1 ∧ i ≠ j ∧ IsFib (i + j) ∧ e = s((U, i), (W, j)) := by
  rfl

/-- Adjacency characterization for `fibonacciSumSetGraph n`. -/
theorem fibonacciSumSetGraph_adj_iff {n : ℕ} {U W : FibVertex n} :
    (fibonacciSumSetGraph n).Adj U W ↔
      ∃ i ∈ U.1, ∃ j ∈ W.1, i ≠ j ∧ IsFib (i + j) := by
  constructor
  · rintro ⟨e, i, j, hi, hj, hne, hfib, _⟩
    exact ⟨i, hi, j, hj, hne, hfib⟩
  · rintro ⟨i, hi, j, hj, hne, hfib⟩
    exact ⟨s((U, i), (W, j)), i, j, hi, hj, hne, hfib, rfl⟩

/-- Adjacency characterization for the popped graph $G^{F^\backepsilon}_{A^{(n)}}$
(Definition 2.4, `Defn-2.3`), realized as `(fibonacciSumSetGraph n).toSimpleGraph`. -/
theorem poppedFibonacciSumSetGraph_adj_iff {n : ℕ} {U W : V(fibonacciSumSetGraph n)} :
    (fibonacciSumSetGraph n).toSimpleGraph.Adj U W ↔
      U ≠ W ∧ ∃ i ∈ U.1.1, ∃ j ∈ W.1.1, i ≠ j ∧ IsFib (i + j) := by
  rw [Graph.toSimpleGraph_adj]
  exact and_congr_right fun _ ↦ fibonacciSumSetGraph_adj_iff

/-- Finiteness of the edge set of `fibonacciSumSetGraph n`. -/
instance instFiniteEdgeSetFibonacciSumSetGraph (n : ℕ) :
    Finite E(fibonacciSumSetGraph n) := by
  have hsub : E(fibonacciSumSetGraph n) ⊆
      (((Finset.univ : Finset (FibVertex n)) ×ˢ Finset.Icc 1 n).sym2 : Set (FibSetEdge n)) := by
    rintro e ⟨U, W, i, j, hi, hj, _, _, rfl⟩
    rw [Finset.mem_coe, Finset.mem_sym2_iff]
    intro p hp
    rw [Sym2.mem_iff] at hp
    rcases hp with rfl | rfl
    · exact Finset.mem_product.mpr ⟨Finset.mem_univ U, U.2.1 hi⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_univ W, W.2.1 hj⟩
  exact Set.Finite.subset (Finset.finite_toSet _) hsub

/-- Loop characterization in `fibonacciSumSetGraph n`. -/
theorem fibonacciSumSetGraph_isLoopAt_iff {n : ℕ} {e : FibSetEdge n} {U : FibVertex n} :
    (fibonacciSumSetGraph n).IsLoopAt e U ↔
      ∃ (i j : ℕ), i ∈ U.1 ∧ j ∈ U.1 ∧ i ≠ j ∧ IsFib (i + j) ∧ e = s((U, i), (U, j)) := by
  rfl

/-- Number of loops at vertex $U$ in `fibonacciSumSetGraph n`. -/
noncomputable def fibLoopCount (n : ℕ) (U : FibVertex n) : ℕ :=
  ((fibonacciSumSetGraph n).loopSet U).ncard

/-- Defining equation for `fibLoopCount`. -/
theorem fibLoopCount_def (n : ℕ) (U : FibVertex n) :
    fibLoopCount n U = ((fibonacciSumSetGraph n).loopSet U).ncard := by
  rfl

/-- Combinatorial formula for `fibLoopCount n U` as ordered pairs $(i, j) \in U^2$ with
$i < j$ and $i + j \in \mathcal{F}$. -/
theorem fibLoopCount_eq_card (n : ℕ) (U : FibVertex n) :
    fibLoopCount n U =
      ((U.1 ×ˢ U.1).filter (fun p ↦ p.1 < p.2 ∧ IsFib (p.1 + p.2))).card := by
  rw [fibLoopCount_def]
  let S : Finset (FibSetEdge n) :=
    ((U.1 ×ˢ U.1).filter (fun p ↦ p.1 < p.2 ∧ IsFib (p.1 + p.2))).image
      (fun p ↦ s((U, p.1), (U, p.2)))
  have hset : (fibonacciSumSetGraph n).loopSet U = (S : Set (FibSetEdge n)) := by
    ext e
    simp only [Graph.mem_loopSet, fibonacciSumSetGraph_isLoopAt_iff, S, Finset.coe_image,
      Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨i, j, hi, hj, hne, hfib, rfl⟩
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact ⟨(i, j), ⟨⟨hi, hj⟩, hlt, hfib⟩, rfl⟩
      · exact (hne rfl).elim
      · exact ⟨(j, i), ⟨⟨hj, hi⟩, hgt, by rwa [Nat.add_comm]⟩, Sym2.eq_swap⟩
    · rintro ⟨⟨i, j⟩, ⟨⟨hi, hj⟩, hlt, hfib⟩, rfl⟩
      exact ⟨i, j, hi, hj, Nat.ne_of_lt hlt, hfib, rfl⟩
  rw [hset, Set.ncard_coe_finset]
  refine Finset.card_image_of_injOn ?_
  rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h₁ h₂
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
  · exact Prod.ext (Prod.mk.inj hp1).2 (Prod.mk.inj hp2).2
  · have hi : i₁ = j₂ := (Prod.mk.inj hp1).2
    have hj : j₁ = i₂ := (Prod.mk.inj hp2).2
    omega

/-- Every vertex $U$ in $G^F_{A^{(n)}}$ has at most $\varepsilon(G^F_n)$ loops. -/
theorem fibLoopCount_le_fibSumGraphEdgeCount (n : ℕ) (U : FibVertex n) :
    fibLoopCount n U ≤ fibSumGraphEdgeCount n := by
  rw [fibLoopCount_eq_card, fibSumGraphEdgeCount_def]
  refine Finset.card_le_card ?_
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
  exact ⟨⟨U.2.1 hp.1.1, U.2.1 hp.1.2⟩, hp.2⟩

/-- The top vertex $v_{2^n-1, 1} = A^{(n)}$ has exactly $\varepsilon(G^F_n)$ loops. -/
theorem fibLoopCount_topFibVertex (n : ℕ) (hn : 1 ≤ n) :
    fibLoopCount n (topFibVertex n hn) = fibSumGraphEdgeCount n := by
  rw [fibLoopCount_eq_card, fibSumGraphEdgeCount_def, topFibVertex_val]

/-- The initial-segment vertex $v_{m, 1} = \{1, \dots, m\}$ in $G^F_{A^{(n)}}$ has
$\varepsilon(G^F_m)$ loops. -/
theorem fibLoopCount_initFibVertex (n m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    fibLoopCount n (initFibVertex n m hm1 hmn) = fibSumGraphEdgeCount m := by
  rw [fibLoopCount_eq_card, fibSumGraphEdgeCount_def, initFibVertex_val]

/-- The loop sequence of a multigraph $G$ along a vertex listing `vs` (Definition 2.3). -/
noncomputable def loopSequence {α β : Type*} (G : Graph α β) (vs : List α) : List ℕ :=
  vs.map fun v ↦ (G.loopSet v).ncard

/-- Defining equation for `loopSequence`. -/
theorem loopSequence_def {α β : Type*} (G : Graph α β) (vs : List α) :
    loopSequence G vs = vs.map fun v ↦ (G.loopSet v).ncard := by
  rfl

/-- For a loopless multigraph, every entry of the loop sequence is `0`. -/
theorem loopSequence_eq_replicate_zero {α β : Type*} (G : Graph α β) [G.Loopless]
    (vs : List α) : loopSequence G vs = List.replicate vs.length 0 := by
  induction vs with
  | nil => rfl
  | cons v vs _ =>
    simp [loopSequence_def, List.replicate_succ]

/-- An eared clique in a multigraph $G$ (Section 3, `main.tex:392`) is a subset $K$ of
vertices whose induced multigraph $G[K]$ (retaining all vertex loops and parallel edges of $G$)
is complete: every pair of distinct vertices in $G[K]$ is adjacent in $G[K]$. -/
def IsEaredClique {α β : Type*} (G : Graph α β) (K : Set V(G)) : Prop :=
  ∀ ⦃u⦄, u ∈ V(G.induce (Subtype.val '' K)) →
    ∀ ⦃v⦄, v ∈ V(G.induce (Subtype.val '' K)) → u ≠ v →
      (G.induce (Subtype.val '' K)).Adj u v

/-- An eared clique in $G$ is equivalently a clique in the popped simple graph
$G^\backepsilon$ (`main.tex:392`). -/
@[simp]
theorem isEaredClique_iff {α β : Type*} {G : Graph α β} {K : Set V(G)} :
    IsEaredClique G K ↔ G.toSimpleGraph.IsClique K := by
  constructor
  · intro h u hu v hv huv
    rw [Graph.toSimpleGraph_adj]
    refine ⟨huv, ?_⟩
    have hu' : (u : α) ∈ V(G.induce (Subtype.val '' K)) := ⟨u, hu, rfl⟩
    have hv' : (v : α) ∈ V(G.induce (Subtype.val '' K)) := ⟨v, hv, rfl⟩
    have hne : (u : α) ≠ (v : α) := fun heq ↦ huv (Subtype.ext heq)
    obtain ⟨e, he⟩ := h hu' hv' hne
    exact ⟨e, he.1⟩
  · intro h u hu v hv huv
    rcases hu with ⟨u', hu', rfl⟩
    rcases hv with ⟨v', hv', rfl⟩
    have hne : u' ≠ v' := fun heq ↦ huv (congrArg Subtype.val heq)
    obtain ⟨_, e, he⟩ := (Graph.toSimpleGraph_adj G u' v').mp (h hu' hv' hne)
    exact ⟨e, he, ⟨u', hu', rfl⟩, ⟨v', hv', rfl⟩⟩

/-- The eared clique number $\omega_e(G)$ of a multigraph $G$ (Section 3), defined as the
maximum order of an eared clique in $G$. -/
noncomputable def earedCliqueNum {α β : Type*} (G : Graph α β) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset V(G), IsEaredClique G (S : Set V(G)) ∧ S.card = k}

/-- Defining equation for `earedCliqueNum`. -/
theorem earedCliqueNum_def {α β : Type*} (G : Graph α β) :
    earedCliqueNum G =
      sSup {k : ℕ | ∃ S : Finset V(G), IsEaredClique G (S : Set V(G)) ∧ S.card = k} := by
  rfl

/-- The set-graph $G_{V(G)}$ of a finite graph on vertex set $A$ with adjacency $R$
(Section 3): vertices are non-empty subsets of $A$, and edges correspond to pairs of
distinct elements $u \in S, w \in T$ with $R\ u\ w$. -/
def graphSetGraph {α : Type*} (A : Finset α) (R : α → α → Prop)
    [Std.Symm R] :
    Graph {S : Finset α // S ⊆ A ∧ S.Nonempty}
      (Sym2 ({S : Finset α // S ⊆ A ∧ S.Nonempty} × α)) where
  vertexSet := Set.univ
  IsLink e U W :=
    ∃ (u w : α), u ∈ U.1 ∧ w ∈ W.1 ∧ u ≠ w ∧ R u w ∧ e = s((U, u), (W, w))
  isLink_symm _ _ := ⟨fun _ _ ⟨u, w, hu, hw, hne, hR, he⟩ ↦
    ⟨w, u, hw, hu, hne.symm, symm hR, by rw [he, Sym2.eq_swap]⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w ⟨u, z, _, _, _, _, rfl⟩ ⟨u', z', _, _, _, _, he'⟩
    rw [Sym2.eq_iff] at he'
    rcases he' with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl (congrArg Prod.fst h1)
    · exact Or.inr (congrArg Prod.fst h1)
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- Link characterization for `graphSetGraph`. -/
@[simp]
theorem graphSetGraph_isLink {α : Type*} {A : Finset α} {R : α → α → Prop}
    [Std.Symm R] {e : Sym2 ({S : Finset α // S ⊆ A ∧ S.Nonempty} × α)}
    {U W : {S : Finset α // S ⊆ A ∧ S.Nonempty}} :
    (graphSetGraph A R).IsLink e U W ↔
      ∃ (u w : α), u ∈ U.1 ∧ w ∈ W.1 ∧ u ≠ w ∧ R u w ∧ e = s((U, u), (W, w)) := by
  rfl

/-- Adjacency characterization for `graphSetGraph`. -/
theorem graphSetGraph_adj_iff {α : Type*} {A : Finset α} {R : α → α → Prop}
    [Std.Symm R] {U W : {S : Finset α // S ⊆ A ∧ S.Nonempty}} :
    (graphSetGraph A R).Adj U W ↔ ∃ u ∈ U.1, ∃ w ∈ W.1, u ≠ w ∧ R u w := by
  constructor
  · rintro ⟨e, u, w, hu, hw, hne, hR, _⟩
    exact ⟨u, hu, w, hw, hne, hR⟩
  · rintro ⟨u, hu, w, hw, hne, hR⟩
    exact ⟨s((U, u), (W, w)), u, w, hu, hw, hne, hR, rfl⟩

end Papers.arxiv_1802_02452
