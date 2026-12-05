module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Paredes, L. Duenas-Osorio, K. S. Meel,
   M. Y. Vardi, "Principled Network Reliability Approximation: A Counting-Based Approach",
   arXiv:1806.00917, https://arxiv.org/abs/1806.00917, DOI:
   https://doi.org/10.1016/j.ress.2019.04.025. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1806_00917.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Series-Parallel Chain Graph for Arbitrary Dyadic Edge Probabilities

Formalization of Section 2.4 and Lemma 2 (`lm:chaingraph`, `main.tex:352-361`) of Paredes,
Duenas-Osorio, Meel, and Vardi (`arXiv:1806.00917`):

* `dyadicValue`: the binary fraction $q = 0.b_1 \cdots b_m = \sum_{k=1}^{m} b_k / 2^k$.
* `zeroCount` ($z_k$) and `oneCount` ($\bar{z}_k$): prefix zero and one counts of the bit vector.
* `chainLeft`, `chainRight`, `chainGraph`, `chainTerminals`: the reliability-preserving
  series-parallel multigraph $G = (V, E, \mathcal{K})$ with $V = \{v_0, \dots, v_{z_m + 1}\}$,
  $E = \{\eta(1), \dots, \eta(m)\}$, and $\mathcal{K} = \{v_0, v_{z_m + 1}\}$.
* `chainGraph_reliability_half`: $r_G(P_{1/2}) = q$ (Lemma 2, part 1).
* `chainGraph_card_vertices_add_edges`: $|V| + |E| = z_m + 2 + m$ (Lemma 2, part 2).
* Worked examples for Figure 1(b) ($q = 5/8 = 0.101_2$) and parallel-edge gadgets
  ($q = 3/4 = 0.11_2$).
-/

public section

namespace Papers.arxiv_1806_00917

open scoped Graph

section BinaryExpansion

/-- Value of a finite binary fraction $0.b_1 \cdots b_m = \sum_{k=1}^{m} b_k / 2^k$
(`main.tex:353`). -/
noncomputable def dyadicValue {m : ℕ} (b : Fin m → Bool) : ℝ :=
  ∑ k : Fin m, (if b k then (1 : ℝ) else 0) / (2 : ℝ) ^ (k.1 + 1)

/-- Sum expansion of `dyadicValue` (`main.tex:353`). -/
theorem dyadicValue_eq_sum {m : ℕ} (b : Fin m → Bool) :
    dyadicValue b = ∑ k : Fin m, (if b k then (1 : ℝ) else 0) / (2 : ℝ) ^ (k.1 + 1) := by
  rfl

/-- Number of zero (`false`) bits among the first `k` bits of `b`, denoted $z_k$
(`main.tex:353`). -/
def zeroCount {m : ℕ} (b : Fin m → Bool) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin m ↦ i.1 < k ∧ b i = false)).card

/-- Number of one (`true`) bits among the first `k` bits of `b`, denoted $\bar{z}_k$
(`main.tex:353`). -/
def oneCount {m : ℕ} (b : Fin m → Bool) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin m ↦ i.1 < k ∧ b i = true)).card

/-- `zeroCount b 0 = 0`. -/
@[simp]
theorem zeroCount_zero {m : ℕ} (b : Fin m → Bool) : zeroCount b 0 = 0 := by
  simp [zeroCount]

/-- `zeroCount b` is monotone in the prefix length `k`. -/
theorem zeroCount_mono {m : ℕ} (b : Fin m → Bool) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    zeroCount b k₁ ≤ zeroCount b k₂ := by
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨lt_of_lt_of_le hi.1 h, hi.2⟩

/-- `zeroCount b k ≤ zeroCount b m` for every `k : ℕ`. -/
theorem zeroCount_le_total {m : ℕ} (b : Fin m → Bool) (k : ℕ) :
    zeroCount b k ≤ zeroCount b m := by
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨i.2, hi.2⟩

/-- Step formula for `zeroCount` at a bit position `i : Fin m`. -/
theorem zeroCount_succ {m : ℕ} (b : Fin m → Bool) (i : Fin m) :
    zeroCount b (i.1 + 1) = zeroCount b i.1 + if b i = false then 1 else 0 := by
  cases hbi : b i
  · have hsplit :
        Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1 + 1 ∧ b j = false) =
          insert i (Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1 ∧ b j = false)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro ⟨hj, hbj⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | heq
        · exact Or.inr ⟨hlt, hbj⟩
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | ⟨hlt, hbj⟩)
        · exact ⟨Nat.lt_succ_self _, hbi⟩
        · exact ⟨Nat.lt_succ_of_lt hlt, hbj⟩
    rw [zeroCount, zeroCount, hsplit, Finset.card_insert_of_notMem]
    · simp
    · simp
  · have hEq :
        Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1 + 1 ∧ b j = false) =
          Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1 ∧ b j = false) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hj, hbj⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | heq
        · exact ⟨hlt, hbj⟩
        · have : b i = false := Fin.ext heq ▸ hbj
          rw [hbi] at this
          exact False.elim (Bool.false_ne_true this.symm)
      · intro ⟨hlt, hbj⟩
        exact ⟨Nat.lt_succ_of_lt hlt, hbj⟩
    rw [zeroCount, zeroCount, hEq]
    simp

/-- `zeroCount b k + oneCount b k = k` for all `k ≤ m` (`main.tex:353`). -/
theorem zeroCount_add_oneCount {m : ℕ} (b : Fin m → Bool) {k : ℕ} (hk : k ≤ m) :
    zeroCount b k + oneCount b k = k := by
  rw [zeroCount, oneCount, ← Finset.card_union_of_disjoint]
  · have hunion :
        Finset.univ.filter (fun i : Fin m ↦ i.1 < k ∧ b i = false) ∪
          Finset.univ.filter (fun i : Fin m ↦ i.1 < k ∧ b i = true) =
        Finset.univ.filter (fun i : Fin m ↦ i.1 < k) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases b i <;> simp
    rw [hunion]
    have hbij :
        (Finset.univ.filter (fun i : Fin m ↦ i.1 < k)).card =
          (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij
        (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin k)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a₁ _ a₂ _ h
        exact Fin.ext (congrArg (fun x : Fin k ↦ x.1) h)
      · intro j _
        exact ⟨⟨j.1, lt_of_lt_of_le j.2 hk⟩, by simp [j.2], Fin.ext rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    rw [hi₁.2] at hi₂
    exact Bool.false_ne_true hi₂.2

/-- Tail of a nonempty bit vector. -/
private def tailBits {m : ℕ} (b : Fin (m + 1) → Bool) : Fin m → Bool :=
  fun i ↦ b i.succ

private lemma dyadicValue_zero (b : Fin 0 → Bool) : dyadicValue b = 0 := by
  simp [dyadicValue]

private lemma dyadicValue_succ {m : ℕ} (b : Fin (m + 1) → Bool) :
    dyadicValue b = ((if b 0 then (1 : ℝ) else 0) + dyadicValue (tailBits b)) / 2 := by
  rw [dyadicValue, Fin.sum_univ_succ, dyadicValue]
  have htail :
      ∑ i : Fin m, (if b i.succ then (1 : ℝ) else 0) / (2 : ℝ) ^ (i.succ.1 + 1) =
        (∑ i : Fin m, (if tailBits b i then (1 : ℝ) else 0) / (2 : ℝ) ^ (i.1 + 1)) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [tailBits, Fin.val_succ, pow_succ, div_div]
    rfl
  rw [htail]
  simp only [Fin.val_zero, zero_add, pow_one]
  ring

private lemma zeroCount_succ_tail {m : ℕ} (b : Fin (m + 1) → Bool) (k : ℕ) :
    zeroCount b (k + 1) = (if b 0 = false then 1 else 0) + zeroCount (tailBits b) k := by
  have hbij :
      (Finset.univ.filter (fun i : Fin (m + 1) ↦ (0 < i.1 ∧ i.1 < k + 1) ∧ b i = false)).card =
        zeroCount (tailBits b) k := by
    rw [zeroCount]
    refine Finset.card_bij
      (fun i hi ↦ (⟨i.1 - 1, by
        have hpos := (Finset.mem_filter.mp hi).2.1.1
        omega⟩ : Fin m)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      refine ⟨by omega, ?_⟩
      have heq : (⟨i.1 - 1, by omega⟩ : Fin m).succ = i := by
        ext; simp; omega
      simpa [tailBits, heq] using hi.2
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := (Finset.mem_filter.mp hi₁).2.1.1
      have h2 := (Finset.mem_filter.mp hi₂).2.1.1
      have hv : i₁.1 - 1 = i₂.1 - 1 := congrArg (fun x : Fin m ↦ x.1) heq
      exact Fin.ext (by omega)
    · intro j hj
      rw [Finset.mem_filter] at hj
      refine ⟨j.succ, ?_, by ext; simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]
      exact ⟨⟨Nat.succ_pos _, Nat.succ_lt_succ hj.2.1⟩, hj.2.2⟩
  cases h0 : b 0
  · have hpart :
        Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < k + 1 ∧ b i = false) =
          insert 0 (Finset.univ.filter
            (fun i : Fin (m + 1) ↦ (0 < i.1 ∧ i.1 < k + 1) ∧ b i = false)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro ⟨hlt, hbi⟩
        rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
        · exact Or.inl (Fin.ext hi0)
        · exact Or.inr ⟨⟨hipos, hlt⟩, hbi⟩
      · rintro (rfl | ⟨⟨_, hlt⟩, hbi⟩)
        · exact ⟨Nat.succ_pos _, h0⟩
        · exact ⟨hlt, hbi⟩
    rw [zeroCount, hpart, Finset.card_insert_of_notMem, hbij]
    · simp; omega
    · simp
  · have hpart :
        Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 < k + 1 ∧ b i = false) =
          Finset.univ.filter
            (fun i : Fin (m + 1) ↦ (0 < i.1 ∧ i.1 < k + 1) ∧ b i = false) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hlt, hbi⟩
        have hne : i ≠ 0 := by
          intro hi
          subst hi
          rw [h0] at hbi
          exact Bool.false_ne_true hbi.symm
        have hipos : 0 < i.1 := Nat.pos_of_ne_zero (fun h ↦ hne (Fin.ext h))
        exact ⟨⟨hipos, hlt⟩, hbi⟩
      · intro ⟨⟨_, hlt⟩, hbi⟩
        exact ⟨hlt, hbi⟩
    rw [zeroCount, hpart, hbij]
    simp

/-- `dyadicValue b` lies in `[0, 1)`. -/
theorem dyadicValue_mem_Ico {m : ℕ} (b : Fin m → Bool) :
    dyadicValue b ∈ Set.Ico (0 : ℝ) 1 := by
  induction m with
  | zero =>
    rw [dyadicValue_zero]
    exact ⟨le_rfl, zero_lt_one⟩
  | succ m ih =>
    rw [dyadicValue_succ]
    have htail := ih (tailBits b)
    cases b 0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      constructor <;> linarith [htail.1, htail.2]

end BinaryExpansion

/-! ### Series-Parallel Chain Graph Construction -/

section ChainGraph

/-- First endpoint $v_{z_{k-1}}$ of edge $\eta(k)$ in the chain graph (`main.tex:353`). -/
def chainLeft {m : ℕ} (b : Fin m → Bool) (k : Fin m) : Fin (zeroCount b m + 2) :=
  ⟨zeroCount b k.1, by have := zeroCount_le_total b k.1; omega⟩

/-- Second endpoint of edge $\eta(k)$: $v_{z_k}$ if $b_k = 0$, and $v_{z_m + 1}$ if $b_k = 1$
(`main.tex:353`). -/
def chainRight {m : ℕ} (b : Fin m → Bool) (k : Fin m) : Fin (zeroCount b m + 2) :=
  if b k = false then
    ⟨zeroCount b (k.1 + 1), by have := zeroCount_le_total b (k.1 + 1); omega⟩
  else
    Fin.last (zeroCount b m + 1)

/-- The series-parallel multigraph $G = (V, E)$ associated with the binary representation
$0.b_1 \cdots b_m$ (`main.tex:353`, `lm:chaingraph`). Parallel edges are natively represented as
distinct edge indices `k : Fin m` sharing endpoints. -/
def chainGraph {m : ℕ} (b : Fin m → Bool) : Graph (Fin (zeroCount b m + 2)) (Fin m) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink k u v :=
    (u = chainLeft b k ∧ v = chainRight b k) ∨ (u = chainRight b k ∧ v = chainLeft b k)
  isLink_symm _ _ :=
    ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro k x y v w h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp
  edge_mem_iff_exists_isLink k := by
    simp only [Set.mem_univ, true_iff]
    exact ⟨chainLeft b k, chainRight b k, Or.inl ⟨rfl, rfl⟩⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- Terminal pair $\mathcal{K} = \{v_0, v_{z_m + 1}\}$ of `chainGraph b` (`main.tex:353`). -/
def chainTerminals {m : ℕ} (b : Fin m → Bool) : Set (Fin (zeroCount b m + 2)) :=
  {0, Fin.last (zeroCount b m + 1)}

/-- Vertex set of `chainGraph b` is `Set.univ`. -/
@[simp]
theorem vertexSet_chainGraph {m : ℕ} (b : Fin m → Bool) :
    V(chainGraph b) = Set.univ := by
  rfl

/-- Edge set of `chainGraph b` is `Set.univ`. -/
@[simp]
theorem edgeSet_chainGraph {m : ℕ} (b : Fin m → Bool) :
    E(chainGraph b) = Set.univ := by
  rfl

/-- `Fintype` instance on the vertex set `V(chainGraph b)`. -/
instance instFintypeVertexSetChainGraph {m : ℕ} (b : Fin m → Bool) :
    Fintype V(chainGraph b) :=
  Fintype.ofEquiv (Fin (zeroCount b m + 2))
    { toFun := fun v ↦ ⟨v, by rw [vertexSet_chainGraph]; exact Set.mem_univ v⟩
      invFun := fun v ↦ v.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- `Fintype` instance on the edge set `E(chainGraph b)`. -/
instance instFintypeEdgeSetChainGraph {m : ℕ} (b : Fin m → Bool) :
    Fintype E(chainGraph b) :=
  Fintype.ofEquiv (Fin m)
    { toFun := fun e ↦ ⟨e, by rw [edgeSet_chainGraph]; exact Set.mem_univ e⟩
      invFun := fun e ↦ e.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Incidence characterization for `chainGraph b`. -/
theorem chainGraph_isLink_iff {m : ℕ} (b : Fin m → Bool) (k : Fin m)
    (u v : Fin (zeroCount b m + 2)) :
    (chainGraph b).IsLink k u v ↔
      (u = chainLeft b k ∧ v = chainRight b k) ∨ (u = chainRight b k ∧ v = chainLeft b k) := by
  exact Iff.rfl

/-- `chainTerminals b` is a subset of `V(chainGraph b)`. -/
theorem chainTerminals_subset {m : ℕ} (b : Fin m → Bool) :
    chainTerminals b ⊆ V(chainGraph b) := by
  intro _ _
  rw [vertexSet_chainGraph]
  exact Set.mem_univ _

private lemma mem_vertexSet_openSubgraph_chainGraph {m : ℕ} (b : Fin m → Bool)
    (X : E(chainGraph b) → Bool) (w : Fin (zeroCount b m + 2)) :
    w ∈ V(openSubgraph (chainGraph b) X) := by
  rw [vertexSet_openSubgraph, vertexSet_chainGraph]
  exact Set.mem_univ _

/-- `K`-connectivity of an open subgraph of `chainGraph b` is equivalent to reachability from
`0` to `Fin.last (zeroCount b m + 1)`. -/
theorem chainGraph_isKConnected_iff {m : ℕ} (b : Fin m → Bool)
    (X : E(chainGraph b) → Bool) :
    IsKConnected (openSubgraph (chainGraph b) X) (chainTerminals b) ↔
      (openSubgraph (chainGraph b) X).Reachable 0 (Fin.last (zeroCount b m + 1)) := by
  rw [isKConnected_iff, chainTerminals]
  constructor
  · intro h
    exact h (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · intro h u v hu hv
    rcases Set.mem_insert_iff.mp hu with rfl | hu' <;>
      rcases Set.mem_insert_iff.mp hv with rfl | hv'
    · exact Graph.Reachable.refl (mem_vertexSet_openSubgraph_chainGraph b X _)
    · rw [Set.mem_singleton_iff] at hv'; subst hv'; exact h
    · rw [Set.mem_singleton_iff] at hu'; subst hu'; exact h.symm
    · rw [Set.mem_singleton_iff] at hu' hv'; subst hu'; subst hv'
      exact Graph.Reachable.refl (mem_vertexSet_openSubgraph_chainGraph b X _)

/-- Vertex count of `chainGraph b`: $|V| = z_m + 2$. -/
theorem chainGraph_card_vertices {m : ℕ} (b : Fin m → Bool) [Fintype V(chainGraph b)] :
    Fintype.card V(chainGraph b) = zeroCount b m + 2 := by
  have heq : V(chainGraph b) ≃ Fin (zeroCount b m + 2) :=
    { toFun := fun v ↦ v.1
      invFun := fun v ↦ ⟨v, by rw [vertexSet_chainGraph]; exact Set.mem_univ v⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr heq, Fintype.card_fin]

/-- Edge count of `chainGraph b`: $|E| = m$. -/
theorem chainGraph_card_edges {m : ℕ} (b : Fin m → Bool) [Fintype E(chainGraph b)] :
    Fintype.card E(chainGraph b) = m := by
  have heq : E(chainGraph b) ≃ Fin m :=
    { toFun := fun e ↦ e.1
      invFun := fun e ↦ ⟨e, by rw [edgeSet_chainGraph]; exact Set.mem_univ e⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr heq, Fintype.card_fin]

/-- **Lemma 2 (`lm:chaingraph`, size bound, `main.tex:356-358`)**:
$|V| + |E| = z_m + 2 + m$. -/
theorem chainGraph_card_vertices_add_edges {m : ℕ} (b : Fin m → Bool)
    [Fintype V(chainGraph b)] [Fintype E(chainGraph b)] :
    Fintype.card V(chainGraph b) + Fintype.card E(chainGraph b) = zeroCount b m + 2 + m := by
  rw [chainGraph_card_vertices, chainGraph_card_edges]

/-! ### Series-Parallel Inductive Decomposition for Lemma 2 -/

private def headEdge {m : ℕ} (b : Fin (m + 1) → Bool) : E(chainGraph b) :=
  ⟨0, Set.mem_univ _⟩

private def tailConfig {m : ℕ} (b : Fin (m + 1) → Bool) (X : E(chainGraph b) → Bool) :
    E(chainGraph (tailBits b)) → Bool :=
  fun e ↦ X ⟨e.1.succ, Set.mem_univ _⟩

private def splitConfigEquiv {m : ℕ} (b : Fin (m + 1) → Bool) :
    (E(chainGraph b) → Bool) ≃ Bool × (E(chainGraph (tailBits b)) → Bool) where
  toFun X := (X (headEdge b), tailConfig b X)
  invFun p e :=
    Fin.cases p.1 (fun j ↦ p.2 ⟨j, Set.mem_univ _⟩) e.1
  left_inv X := by
    ext ⟨e, he⟩
    refine Fin.cases ?_ ?_ e
    · rfl
    · intro j; rfl
  right_inv p := by
    rcases p with ⟨x₀, X'⟩
    ext
    · rfl
    · rfl

/-- Case `b 0 = false` (series step): vertex embedding `v_u ↦ v_{u+1}` from
`chainGraph (tailBits b)` into `chainGraph b`. -/
private def seriesMap {m : ℕ} {b : Fin (m + 1) → Bool} (hb0 : b 0 = false)
    (u : Fin (zeroCount (tailBits b) m + 2)) : Fin (zeroCount b (m + 1) + 2) :=
  ⟨u.1 + 1, by
    have hz := zeroCount_succ_tail b m
    simp only [hb0, ↓reduceIte] at hz
    omega⟩

private lemma seriesMap_injective {m : ℕ} {b : Fin (m + 1) → Bool} (hb0 : b 0 = false) :
    Function.Injective (seriesMap hb0) := by
  intro u v h
  exact Fin.ext (by have := congrArg Fin.val h; simp only [seriesMap] at this; omega)

private lemma seriesMap_ne_zero {m : ℕ} {b : Fin (m + 1) → Bool} (hb0 : b 0 = false)
    (u : Fin (zeroCount (tailBits b) m + 2)) : seriesMap hb0 u ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp [seriesMap] at this

private lemma seriesMap_last {m : ℕ} {b : Fin (m + 1) → Bool} (hb0 : b 0 = false) :
    seriesMap hb0 (Fin.last (zeroCount (tailBits b) m + 1)) =
      Fin.last (zeroCount b (m + 1) + 1) := by
  ext
  have hz := zeroCount_succ_tail b m
  simp only [hb0, ↓reduceIte] at hz
  simp only [seriesMap, Fin.val_last]
  omega

private lemma series_chainLeft_zero {m : ℕ} {b : Fin (m + 1) → Bool} :
    chainLeft b 0 = 0 := by
  ext; simp [chainLeft]

private lemma series_chainRight_zero {m : ℕ} {b : Fin (m + 1) → Bool} (hb0 : b 0 = false) :
    chainRight b 0 = seriesMap hb0 0 := by
  ext
  have hz := zeroCount_succ b 0
  simp only [hb0, ↓reduceIte, Fin.val_zero, zeroCount_zero, zero_add] at hz
  simp only [chainRight, hb0, ↓reduceIte, Fin.val_zero, zero_add, seriesMap, hz]

private lemma series_chainLeft_succ {m : ℕ} {b : Fin (m + 1) → Bool} (hb0 : b 0 = false)
    (j : Fin m) :
    chainLeft b j.succ = seriesMap hb0 (chainLeft (tailBits b) j) := by
  ext
  have hz := zeroCount_succ_tail b j.1
  simp only [hb0, ↓reduceIte] at hz
  simp only [chainLeft, Fin.val_succ, seriesMap, hz]
  omega

private lemma series_chainRight_succ {m : ℕ} {b : Fin (m + 1) → Bool} (hb0 : b 0 = false)
    (j : Fin m) :
    chainRight b j.succ = seriesMap hb0 (chainRight (tailBits b) j) := by
  cases hbj : b j.succ
  · ext
    have hbj' : tailBits b j = false := hbj
    have hz := zeroCount_succ_tail b (j.1 + 1)
    simp only [hb0, ↓reduceIte] at hz
    simp only [chainRight, hbj, hbj', ↓reduceIte, Fin.val_succ, seriesMap, hz]
    omega
  · have hbj' : tailBits b j = true := hbj
    simp only [chainRight, hbj, hbj', Bool.true_eq_false, ↓reduceIte, seriesMap_last hb0]

private lemma series_reachable_iff {m : ℕ} {b : Fin (m + 1) → Bool} (hb0 : b 0 = false)
    (X : E(chainGraph b) → Bool) :
    (openSubgraph (chainGraph b) X).Reachable 0 (Fin.last (zeroCount b (m + 1) + 1)) ↔
      X (headEdge b) = true ∧
        (openSubgraph (chainGraph (tailBits b)) (tailConfig b X)).Reachable
          0 (Fin.last (zeroCount (tailBits b) m + 1)) := by
  set G := openSubgraph (chainGraph b) X
  set G' := openSubgraph (chainGraph (tailBits b)) (tailConfig b X)
  have hwalk_lift :
      ∀ {u v : Fin (zeroCount (tailBits b) m + 2)},
        G'.Walk u v → G.Reachable (seriesMap hb0 u) (seriesMap hb0 v) := by
    intro u v w
    induction w with
    | nil => exact Graph.Reachable.refl (mem_vertexSet_openSubgraph_chainGraph b X _)
    | @cons x y z j hlink _ ih =>
      rw [openSubgraph_isLink_iff, chainGraph_isLink_iff] at hlink
      rcases hlink with ⟨hxy, _, hjX⟩
      have hGlink : G.IsLink j.succ (seriesMap hb0 x) (seriesMap hb0 y) := by
        rw [openSubgraph_isLink_iff, chainGraph_isLink_iff]
        refine ⟨?_, Set.mem_univ _, hjX⟩
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨(series_chainLeft_succ hb0 j).symm, (series_chainRight_succ hb0 j).symm⟩
        · exact Or.inr ⟨(series_chainRight_succ hb0 j).symm, (series_chainLeft_succ hb0 j).symm⟩
      exact hGlink.reachable.trans ih
  constructor
  · intro hreach
    have haux :
        ∀ {a c : Fin (zeroCount b (m + 1) + 2)},
          G.Walk a c → c = Fin.last (zeroCount b (m + 1) + 1) →
          (a = 0 → X (headEdge b) = true ∧
            G'.Reachable 0 (Fin.last (zeroCount (tailBits b) m + 1))) ∧
          (∀ u, a = seriesMap hb0 u →
            G'.Reachable u (Fin.last (zeroCount (tailBits b) m + 1)) ∨
              G'.Reachable 0 (Fin.last (zeroCount (tailBits b) m + 1))) := by
      intro a c w hc
      induction w with
      | nil =>
        subst hc
        constructor
        · intro h0
          have hne : (0 : Fin (zeroCount b (m + 1) + 2)) ≠ Fin.last (zeroCount b (m + 1) + 1) := by
            intro h; have := congrArg Fin.val h; simp at this
          exact absurd h0.symm hne
        · intro u hu
          have hu' : u = Fin.last (zeroCount (tailBits b) m + 1) :=
            seriesMap_injective hb0 (hu.symm.trans (seriesMap_last hb0).symm)
          subst hu'
          exact Or.inl (Graph.Reachable.refl
            (mem_vertexSet_openSubgraph_chainGraph (tailBits b) (tailConfig b X) _))
      | @cons x y z e hlink p ih =>
        obtain ⟨ih0, ihs⟩ := ih hc
        rw [openSubgraph_isLink_iff, chainGraph_isLink_iff] at hlink
        rcases hlink with ⟨hxy, _, heX⟩
        cases e using Fin.cases with
        | zero =>
          have hx0 : X (headEdge b) = true := heX
          rw [series_chainLeft_zero, series_chainRight_zero hb0] at hxy
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · constructor
            · intro _
              have hr := ihs 0 rfl
              exact ⟨hx0, hr.elim id id⟩
            · intro u hu
              exact absurd hu.symm (seriesMap_ne_zero hb0 u)
          · constructor
            · intro h0
              exact absurd h0 (seriesMap_ne_zero hb0 0)
            · intro u _
              exact Or.inr (ih0 rfl).2
        | succ j =>
          rw [series_chainLeft_succ hb0 j, series_chainRight_succ hb0 j] at hxy
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · constructor
            · intro h0
              exact absurd h0 (seriesMap_ne_zero hb0 _)
            · intro u hu
              have hu' : u = chainLeft (tailBits b) j := seriesMap_injective hb0 hu.symm
              subst hu'
              have hG'link :
                  G'.IsLink j (chainLeft (tailBits b) j) (chainRight (tailBits b) j) := by
                rw [openSubgraph_isLink_iff, chainGraph_isLink_iff]
                exact ⟨Or.inl ⟨rfl, rfl⟩, Set.mem_univ _, heX⟩
              rcases ihs (chainRight (tailBits b) j) rfl with hr | hr0
              · exact Or.inl (hG'link.reachable.trans hr)
              · exact Or.inr hr0
          · constructor
            · intro h0
              exact absurd h0 (seriesMap_ne_zero hb0 _)
            · intro u hu
              have hu' : u = chainRight (tailBits b) j := seriesMap_injective hb0 hu.symm
              subst hu'
              have hG'link :
                  G'.IsLink j (chainRight (tailBits b) j) (chainLeft (tailBits b) j) := by
                rw [openSubgraph_isLink_iff, chainGraph_isLink_iff]
                exact ⟨Or.inr ⟨rfl, rfl⟩, Set.mem_univ _, heX⟩
              rcases ihs (chainLeft (tailBits b) j) rfl with hr | hr0
              · exact Or.inl (hG'link.reachable.trans hr)
              · exact Or.inr hr0
    exact hreach.elim fun w ↦ (haux w rfl).1 rfl
  · rintro ⟨hx0, hreach'⟩
    have hlink0 : G.IsLink 0 0 (seriesMap hb0 0) := by
      rw [openSubgraph_isLink_iff, chainGraph_isLink_iff, series_chainLeft_zero,
        series_chainRight_zero hb0]
      exact ⟨Or.inl ⟨rfl, rfl⟩, Set.mem_univ _, hx0⟩
    refine hreach'.elim fun w' ↦ ?_
    have h2 : G.Reachable (seriesMap hb0 0) (Fin.last (zeroCount b (m + 1) + 1)) := by
      rw [← seriesMap_last hb0]
      exact hwalk_lift w'
    exact hlink0.reachable.trans h2

/-- Case `b 0 = true` (parallel step): vertex bijection `Fin (z_m + 2) ≃ Fin (z_{m+1} + 2)`. -/
private def parallelCast {m : ℕ} {b : Fin (m + 1) → Bool} (hb0 : b 0 = true)
    (u : Fin (zeroCount (tailBits b) m + 2)) : Fin (zeroCount b (m + 1) + 2) :=
  Fin.cast (by
    have hz := zeroCount_succ_tail b m
    simp only [hb0, Bool.true_eq_false, ↓reduceIte, zero_add] at hz
    omega) u

private lemma parallelCast_zero {m : ℕ} {b : Fin (m + 1) → Bool} (hb0 : b 0 = true) :
    parallelCast hb0 0 = 0 := by
  ext; rfl

private lemma parallelCast_last {m : ℕ} {b : Fin (m + 1) → Bool} (hb0 : b 0 = true) :
    parallelCast hb0 (Fin.last (zeroCount (tailBits b) m + 1)) =
      Fin.last (zeroCount b (m + 1) + 1) := by
  ext
  have hz := zeroCount_succ_tail b m
  simp only [hb0, Bool.true_eq_false, ↓reduceIte, zero_add] at hz
  simp only [parallelCast, Fin.val_cast, Fin.val_last]
  omega

private lemma parallel_chainRight_zero {m : ℕ} {b : Fin (m + 1) → Bool} (hb0 : b 0 = true) :
    chainRight b 0 = Fin.last (zeroCount b (m + 1) + 1) := by
  simp [chainRight, hb0]

private lemma parallel_chainLeft_succ {m : ℕ} {b : Fin (m + 1) → Bool} (hb0 : b 0 = true)
    (j : Fin m) :
    chainLeft b j.succ = parallelCast hb0 (chainLeft (tailBits b) j) := by
  ext
  have hz := zeroCount_succ_tail b j.1
  simp only [hb0, Bool.true_eq_false, ↓reduceIte, zero_add] at hz
  simp only [chainLeft, Fin.val_succ, parallelCast, Fin.val_cast, hz]

private lemma parallel_chainRight_succ {m : ℕ} {b : Fin (m + 1) → Bool} (hb0 : b 0 = true)
    (j : Fin m) :
    chainRight b j.succ = parallelCast hb0 (chainRight (tailBits b) j) := by
  cases hbj : b j.succ
  · ext
    have hbj' : tailBits b j = false := hbj
    have hz := zeroCount_succ_tail b (j.1 + 1)
    simp only [hb0, Bool.true_eq_false, ↓reduceIte, zero_add] at hz
    simp only [chainRight, hbj, hbj', ↓reduceIte, Fin.val_succ, parallelCast, Fin.val_cast, hz]
  · have hbj' : tailBits b j = true := hbj
    simp only [chainRight, hbj, hbj', Bool.true_eq_false, ↓reduceIte, parallelCast_last hb0]

private lemma parallel_reachable_iff {m : ℕ} {b : Fin (m + 1) → Bool} (hb0 : b 0 = true)
    (X : E(chainGraph b) → Bool) :
    (openSubgraph (chainGraph b) X).Reachable 0 (Fin.last (zeroCount b (m + 1) + 1)) ↔
      X (headEdge b) = true ∨
        (openSubgraph (chainGraph (tailBits b)) (tailConfig b X)).Reachable
          0 (Fin.last (zeroCount (tailBits b) m + 1)) := by
  set G := openSubgraph (chainGraph b) X
  set G' := openSubgraph (chainGraph (tailBits b)) (tailConfig b X)
  have hcast_inj : Function.Injective (parallelCast hb0) := by
    intro u v h
    exact Fin.ext (by simpa [parallelCast] using congrArg Fin.val h)
  constructor
  · intro hreach
    by_cases hx0 : X (headEdge b) = true
    · exact Or.inl hx0
    · right
      have hwalk_drop :
          ∀ {a c : Fin (zeroCount b (m + 1) + 2)},
            G.Walk a c →
            ∀ {u v : Fin (zeroCount (tailBits b) m + 2)},
              a = parallelCast hb0 u → c = parallelCast hb0 v → G'.Reachable u v := by
        intro a c w
        induction w with
        | nil =>
          intro u v hu hv
          have huv : u = v := hcast_inj (hu.symm.trans hv)
          subst huv
          exact Graph.Reachable.refl
            (mem_vertexSet_openSubgraph_chainGraph (tailBits b) (tailConfig b X) _)
        | @cons x y z e hlink p ih =>
          intro u v hu hv
          rw [openSubgraph_isLink_iff, chainGraph_isLink_iff] at hlink
          rcases hlink with ⟨hxy, _, heX⟩
          cases e using Fin.cases with
          | zero => exact absurd heX hx0
          | succ j =>
            rw [parallel_chainLeft_succ hb0 j, parallel_chainRight_succ hb0 j] at hxy
            rcases hxy with ⟨hxl, hyr⟩ | ⟨hxr, hyl⟩
            · have hu' : u = chainLeft (tailBits b) j := hcast_inj (hu.symm.trans hxl)
              subst hu'
              have hG'link :
                  G'.IsLink j (chainLeft (tailBits b) j) (chainRight (tailBits b) j) := by
                rw [openSubgraph_isLink_iff, chainGraph_isLink_iff]
                exact ⟨Or.inl ⟨rfl, rfl⟩, Set.mem_univ _, heX⟩
              exact hG'link.reachable.trans (ih hyr hv)
            · have hu' : u = chainRight (tailBits b) j := hcast_inj (hu.symm.trans hxr)
              subst hu'
              have hG'link :
                  G'.IsLink j (chainRight (tailBits b) j) (chainLeft (tailBits b) j) := by
                rw [openSubgraph_isLink_iff, chainGraph_isLink_iff]
                exact ⟨Or.inr ⟨rfl, rfl⟩, Set.mem_univ _, heX⟩
              exact hG'link.reachable.trans (ih hyl hv)
      exact hreach.elim fun w ↦
        hwalk_drop w (parallelCast_zero hb0).symm (parallelCast_last hb0).symm
  · rintro (hx0 | hreach')
    · have hlink0 : G.IsLink 0 0 (Fin.last (zeroCount b (m + 1) + 1)) := by
        rw [openSubgraph_isLink_iff, chainGraph_isLink_iff, series_chainLeft_zero,
          parallel_chainRight_zero hb0]
        exact ⟨Or.inl ⟨rfl, rfl⟩, Set.mem_univ _, hx0⟩
      exact hlink0.reachable
    · have hwalk_lift :
          ∀ {u v : Fin (zeroCount (tailBits b) m + 2)},
            G'.Walk u v → G.Reachable (parallelCast hb0 u) (parallelCast hb0 v) := by
        intro u v w
        induction w with
        | nil => exact Graph.Reachable.refl (mem_vertexSet_openSubgraph_chainGraph b X _)
        | @cons x y z j hlink _ ih =>
          rw [openSubgraph_isLink_iff, chainGraph_isLink_iff] at hlink
          rcases hlink with ⟨hxy, _, hjX⟩
          have hGlink : G.IsLink j.succ (parallelCast hb0 x) (parallelCast hb0 y) := by
            rw [openSubgraph_isLink_iff, chainGraph_isLink_iff]
            refine ⟨?_, Set.mem_univ _, hjX⟩
            rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨(parallel_chainLeft_succ hb0 j).symm,
                (parallel_chainRight_succ hb0 j).symm⟩
            · exact Or.inr ⟨(parallel_chainRight_succ hb0 j).symm,
                (parallel_chainLeft_succ hb0 j).symm⟩
          exact hGlink.reachable.trans ih
      refine hreach'.elim fun w' ↦ ?_
      rw [← parallelCast_zero hb0, ← parallelCast_last hb0]
      exact hwalk_lift w'

/-- **Lemma 2 (`lm:chaingraph`, `main.tex:356-358`)**: under uniform edge failure probability
$P_{1/2} = (1/2)_{e \in E}$, the two-terminal reliability of `chainGraph b` equals the binary
fraction $q = 0.b_1 \cdots b_m$. -/
theorem chainGraph_reliability_half {m : ℕ} (b : Fin m → Bool)
    [Fintype E(chainGraph b)] :
    reliability (chainGraph b) (chainTerminals b) (fun _ ↦ (1 / 2 : ℝ)) = dyadicValue b := by
  classical
  induction m with
  | zero =>
    rw [dyadicValue_zero, reliability_half_eq_card_div]
    have hempty : safeDomainFinset (chainGraph b) (chainTerminals b) = ∅ := by
      ext X
      simp only [mem_safeDomainFinset_iff, mem_safeDomain_iff, chainGraph_isKConnected_iff,
        Finset.notMem_empty, iff_false]
      intro hreach
      refine hreach.elim fun w ↦ ?_
      cases w with
      | cons e _ _ => exact Fin.elim0 e
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
  | succ m ih =>
    let b' := tailBits b
    have hcard_b : Fintype.card E(chainGraph b) = m + 1 := chainGraph_card_edges b
    have hcard_b' : Fintype.card E(chainGraph b') = m := chainGraph_card_edges b'
    rw [reliability_half_eq_card_div, hcard_b, dyadicValue_succ]
    have ih' := ih b'
    rw [reliability_half_eq_card_div, hcard_b'] at ih'
    cases hb0 : b 0
    · -- b 0 = false: series step
      have hcard_eq :
          (safeDomainFinset (chainGraph b) (chainTerminals b)).card =
            (safeDomainFinset (chainGraph b') (chainTerminals b')).card := by
        refine Finset.card_bij
          (fun X _ ↦ tailConfig b X) ?_ ?_ ?_
        · intro X hX
          rw [mem_safeDomainFinset_iff, mem_safeDomain_iff, chainGraph_isKConnected_iff] at hX ⊢
          exact ((series_reachable_iff hb0 X).mp hX).2
        · intro X₁ hX₁ X₂ hX₂ htail
          rw [mem_safeDomainFinset_iff, mem_safeDomain_iff, chainGraph_isKConnected_iff] at hX₁ hX₂
          have h1 := ((series_reachable_iff hb0 X₁).mp hX₁).1
          have h2 := ((series_reachable_iff hb0 X₂).mp hX₂).1
          apply (splitConfigEquiv b).injective
          exact Prod.ext (h1.trans h2.symm) htail
        · intro X' hX'
          refine ⟨(splitConfigEquiv b).symm (true, X'), ?_, ?_⟩
          · rw [mem_safeDomainFinset_iff, mem_safeDomain_iff, chainGraph_isKConnected_iff] at hX' ⊢
            rw [series_reachable_iff hb0]
            exact ⟨rfl, hX'⟩
          · rfl
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [hcard_eq, pow_succ, ← div_div, ih']
    · -- b 0 = true: parallel step
      have hcard_eq :
          (safeDomainFinset (chainGraph b) (chainTerminals b)).card =
            2 ^ m + (safeDomainFinset (chainGraph b') (chainTerminals b')).card := by
        have hsplit := Finset.card_filter_add_card_filter_not
          (s := safeDomainFinset (chainGraph b) (chainTerminals b))
          (p := fun X ↦ X (headEdge b) = true)
        have htrue :
            ((safeDomainFinset (chainGraph b) (chainTerminals b)).filter
              (fun X ↦ X (headEdge b) = true)).card = 2 ^ m := by
          have hbij :
              ((safeDomainFinset (chainGraph b) (chainTerminals b)).filter
                (fun X ↦ X (headEdge b) = true)).card =
              (Finset.univ : Finset (E(chainGraph b') → Bool)).card := by
            refine Finset.card_bij (fun X _ ↦ tailConfig b X) ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro X₁ hX₁ X₂ hX₂ htail
              have h1 := (Finset.mem_filter.mp hX₁).2
              have h2 := (Finset.mem_filter.mp hX₂).2
              apply (splitConfigEquiv b).injective
              exact Prod.ext (h1.trans h2.symm) htail
            · intro X' _
              refine ⟨(splitConfigEquiv b).symm (true, X'), ?_, rfl⟩
              rw [Finset.mem_filter, mem_safeDomainFinset_iff, mem_safeDomain_iff,
                chainGraph_isKConnected_iff, parallel_reachable_iff hb0]
              exact ⟨Or.inl rfl, rfl⟩
          rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, hcard_b']
        have hfalse :
            ((safeDomainFinset (chainGraph b) (chainTerminals b)).filter
              (fun X ↦ ¬ X (headEdge b) = true)).card =
            (safeDomainFinset (chainGraph b') (chainTerminals b')).card := by
          refine Finset.card_bij (fun X _ ↦ tailConfig b X) ?_ ?_ ?_
          · intro X hX
            rcases Finset.mem_filter.mp hX with ⟨hXs, hX0⟩
            rw [mem_safeDomainFinset_iff, mem_safeDomain_iff, chainGraph_isKConnected_iff] at hXs ⊢
            exact ((parallel_reachable_iff hb0 X).mp hXs).resolve_left hX0
          · intro X₁ hX₁ X₂ hX₂ htail
            have h1 : X₁ (headEdge b) = false :=
              Bool.eq_false_iff.mpr (Finset.mem_filter.mp hX₁).2
            have h2 : X₂ (headEdge b) = false :=
              Bool.eq_false_iff.mpr (Finset.mem_filter.mp hX₂).2
            apply (splitConfigEquiv b).injective
            exact Prod.ext (h1.trans h2.symm) htail
          · intro X' hX'
            refine ⟨(splitConfigEquiv b).symm (false, X'), ?_, rfl⟩
            rw [Finset.mem_filter, mem_safeDomainFinset_iff, mem_safeDomain_iff,
              chainGraph_isKConnected_iff, parallel_reachable_iff hb0]
            rw [mem_safeDomainFinset_iff, mem_safeDomain_iff, chainGraph_isKConnected_iff] at hX'
            exact ⟨Or.inr hX', Bool.false_ne_true⟩
        omega
      simp only [↓reduceIte]
      rw [hcard_eq, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, pow_succ, add_div]
      have hpow : (2 : ℝ) ^ m ≠ 0 := by positivity
      have h1 : (2 : ℝ) ^ m / ((2 : ℝ) ^ m * 2) = 1 / 2 := by field_simp
      rw [h1, ← div_div, ih']
      ring

/-- Unreliability form of Lemma 2: $u_G(P_{1/2}) = 1 - q$. -/
theorem chainGraph_unreliability_half {m : ℕ} (b : Fin m → Bool)
    [Fintype E(chainGraph b)] :
    unreliability (chainGraph b) (chainTerminals b) (fun _ ↦ (1 / 2 : ℝ)) = 1 - dyadicValue b := by
  rw [unreliability_eq_one_sub_reliability, chainGraph_reliability_half]

/-! ### Worked Examples (Figure 1(b) and Parallel-Edge Gadget) -/

/-- Figure 1(b) worked example (`main.tex:355`): for $1 - p_{e_2} = 5/8 = 0.101_2$,
the chain graph $G^{e_2}$ has $r_{G^{e_2}}(P_{1/2}) = 5/8$, $u_{G^{e_2}}(P_{1/2}) = 3/8$,
$|V| = 3$, $|E| = 3$, and $|V| + |E| = 6$. -/
theorem fig1_chainGraph_five_eighths :
    let b : Fin 3 → Bool := ![true, false, true]
    reliability (chainGraph b) (chainTerminals b) (fun _ ↦ (1 / 2 : ℝ)) = 5 / 8 ∧
      unreliability (chainGraph b) (chainTerminals b) (fun _ ↦ (1 / 2 : ℝ)) = 3 / 8 ∧
      Fintype.card V(chainGraph b) + Fintype.card E(chainGraph b) = 6 := by
  intro b
  have hdyad : dyadicValue b = 5 / 8 := by
    simp only [dyadicValue, b, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num
  have hz : zeroCount b 3 = 1 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [chainGraph_reliability_half, hdyad]
  · rw [chainGraph_unreliability_half, hdyad]; norm_num
  · rw [chainGraph_card_vertices_add_edges, hz]

/-- Parallel-edge witness for Lemma 2: for $q = 3/4 = 0.11_2$, the two edges $\eta(1)$ and
$\eta(2)$ are parallel between $v_0$ and $v_1$, giving $r_G(P_{1/2}) = 3/4$ and $|V| + |E| = 4$. -/
theorem chainGraph_parallel_three_quarters :
    let b : Fin 2 → Bool := ![true, true]
    reliability (chainGraph b) (chainTerminals b) (fun _ ↦ (1 / 2 : ℝ)) = 3 / 4 ∧
      Fintype.card V(chainGraph b) + Fintype.card E(chainGraph b) = 4 := by
  intro b
  have hdyad : dyadicValue b = 3 / 4 := by
    simp only [dyadicValue, b, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hz : zeroCount b 2 = 0 := by decide
  exact ⟨by rw [chainGraph_reliability_half, hdyad],
    by rw [chainGraph_card_vertices_add_edges, hz]⟩

end ChainGraph

end Papers.arxiv_1806_00917
