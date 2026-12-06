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

public import Papers.arxiv_1802_02452.Defs
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import TauCeti.Combinatorics.Graph.Connectivity.Component
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structural Connectivity, Hamiltonicity, and Non-2-Colorability of Fibonacci-Sum Set-Graphs

This module formalizes the structural results of Sections 2 and 3 of Mphako-Banda, Kok, and
Naduvath (*Some Properties of Fibonacci-Sum Set-Graphs*, `arXiv:1802.02452v1`) under standard
Lean axioms:

* `topFibVertex_adj_of_ne`: for $n \ge 2$, the top vertex $v_{2^n-1, 1} = A^{(n)}$ is adjacent
  in $G^F_{A^{(n)}}$ to every other vertex.
* `two_le_degree_fibonacciSumSetGraph` and `no_pendant_vertices` (Theorem 2.1, `Thm-2.1`):
  for $n \ge 2$, every vertex of $G^F_{A^{(n)}}$ has degree at least $2$, and for all
  $n \in \mathbb{N}$ no vertex of $G^F_{A^{(n)}}$ is a pendant vertex (degree $1$).
* `fibonacciSumSetGraph_connected` (Corollary 2.2, `Cor-2.2`): for $n \ge 1$, the
  Fibonacci-sum set-graph $G^F_{A^{(n)}}$ is connected.
* `poppedFibonacciSumSetGraph_isHamiltonian` (Corollary 2.3, `Cor-2.3`): for $n \ge 1$,
  the popped Fibonacci-sum set-graph $G^{F^\backepsilon}_{A^{(n)}}$ is Hamiltonian.
* `poppedFibonacciSumSetGraph_not_colorable_two` (Section 3, `main.tex:390`): for $n \ge 2$,
  $G^{F^\backepsilon}_{A^{(n)}}$ is not $2$-colorable.

## Source correspondence

* Theorem 2.1 (`Thm-2.1`, `main.tex:238-253`): `two_le_degree_fibonacciSumSetGraph`,
  `no_pendant_vertices`.
* Corollary 2.2 (`Cor-2.2`, `main.tex:257-259`): `fibonacciSumSetGraph_connected`.
* Corollary 2.3 (`Cor-2.3`, `main.tex:261-263`):
  `poppedFibonacciSumSetGraph_isHamiltonian`.
* Section 3 (`main.tex:390`): `poppedFibonacciSumSetGraph_not_colorable_two`.
-/

public section

namespace Papers.arxiv_1802_02452

open Finset Graph

/-- For $n \ge 2$, the full set $A^{(n)} = \{1, \dots, n\}$ is adjacent in $G^F_{A^{(n)}}$
to every other vertex. -/
theorem topFibVertex_adj_of_ne {n : ℕ} (hn : 2 ≤ n) {U : FibVertex n}
    (hne : U ≠ topFibVertex n (by omega)) :
    (fibonacciSumSetGraph n).Adj (topFibVertex n (by omega)) U := by
  have _ := hne
  obtain ⟨i, hiU⟩ := U.2.2
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp (U.2.1 hiU)).1
  have hin : i ≤ n := (Finset.mem_Icc.mp (U.2.1 hiU)).2
  obtain ⟨j, hj1, hjn, hij, hfib⟩ := fibPartner_exists hn hi1 hin
  rw [fibonacciSumSetGraph_adj_iff]
  refine ⟨j, ?_, i, hiU, hij.symm, by rwa [Nat.add_comm]⟩
  rw [topFibVertex_val]
  exact Finset.mem_Icc.mpr ⟨hj1, hjn⟩

private def singletonFibVertex {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) : FibVertex n :=
  ⟨{i}, Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨hi1, hin⟩),
    Finset.singleton_nonempty i⟩

@[simp]
private lemma singletonFibVertex_val {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    (singletonFibVertex hi1 hin).1 = {i} :=
  rfl

private lemma singletonFibVertex_ne_singletonFibVertex {n i j : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n)
    (hj1 : 1 ≤ j) (hjn : j ≤ n) (hij : i ≠ j) :
    singletonFibVertex hi1 hin ≠ singletonFibVertex hj1 hjn := by
  intro h
  have hmem : i ∈ (singletonFibVertex hj1 hjn).1 := h ▸ Finset.mem_singleton_self i
  exact hij (Finset.mem_singleton.mp hmem)

private lemma two_le_degree_of_two_adj {n : ℕ} {U W₁ W₂ : FibVertex n}
    (h1 : W₁ ≠ U) (h2 : W₂ ≠ U) (h12 : W₁ ≠ W₂)
    (hadj1 : (fibonacciSumSetGraph n).Adj U W₁)
    (hadj2 : (fibonacciSumSetGraph n).Adj U W₂) :
    2 ≤ (fibonacciSumSetGraph n).degree U := by
  have _ := h1
  obtain ⟨e₁, he₁⟩ := hadj1
  obtain ⟨e₂, he₂⟩ := hadj2
  have he_ne : e₁ ≠ e₂ := by
    intro heq
    rw [fibonacciSumSetGraph_isLink] at he₁ he₂
    obtain ⟨i₁, j₁, _, _, _, _, rfl⟩ := he₁
    obtain ⟨i₂, j₂, _, _, _, _, hlink⟩ := he₂
    rw [← heq, Sym2.eq_iff] at hlink
    rcases hlink with ⟨_, hp2⟩ | ⟨hp1, _⟩
    · exact h12 (congrArg Prod.fst hp2)
    · exact h2.symm (congrArg Prod.fst hp1)
  have hsub : ({e₁, e₂} : Set (FibSetEdge n)) ⊆ (fibonacciSumSetGraph n).incidenceSet U := by
    intro e he
    rcases Set.mem_insert_iff.mp he with rfl | hmem
    · exact he₁.inc_left
    · rw [Set.mem_singleton_iff.mp hmem]
      exact he₂.inc_left
  have hfin : ((fibonacciSumSetGraph n).incidenceSet U).Finite :=
    (Set.toFinite E(fibonacciSumSetGraph n)).subset
      ((fibonacciSumSetGraph n).incidenceSet_subset_edgeSet U)
  have hcard : ({e₁, e₂} : Set (FibSetEdge n)).ncard ≤
      ((fibonacciSumSetGraph n).incidenceSet U).ncard :=
    Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_pair he_ne] at hcard
  rw [Graph.degree_eq_ncard_add_ncard_of_finite (G := fibonacciSumSetGraph n) U]
  exact hcard.trans (Nat.le_add_right _ _)

private lemma two_le_degree_two (U : FibVertex 2) :
    2 ≤ (fibonacciSumSetGraph 2).degree U := by
  let v1 : FibVertex 2 := singletonFibVertex (i := 1) (by decide) (by decide)
  let v2 : FibVertex 2 := singletonFibVertex (i := 2) (by decide) (by decide)
  let v12 : FibVertex 2 := topFibVertex 2 (by decide)
  have hv12_ne1 : v1 ≠ v12 := by
    intro h
    have h2 : 2 ∈ v12.1 := by
      dsimp [v12]; rw [topFibVertex_val]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← h] at h2
    dsimp [v1] at h2
    rw [Finset.mem_singleton] at h2
    omega
  have hv12_ne2 : v2 ≠ v12 := by
    intro h
    have h1 : 1 ∈ v12.1 := by
      dsimp [v12]; rw [topFibVertex_val]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← h] at h1
    dsimp [v2] at h1
    rw [Finset.mem_singleton] at h1
    omega
  have hv1_ne2 : v1 ≠ v2 := singletonFibVertex_ne_singletonFibVertex _ _ _ _ (by omega)
  have hadj12 : (fibonacciSumSetGraph 2).Adj v1 v2 := by
    rw [fibonacciSumSetGraph_adj_iff]
    refine ⟨1, ?_, 2, ?_, by omega, isFib_iff.mpr ⟨4, rfl⟩⟩
    · dsimp [v1]; exact Finset.mem_singleton_self 1
    · dsimp [v2]; exact Finset.mem_singleton_self 2
  have hadj1_top : (fibonacciSumSetGraph 2).Adj v1 v12 :=
    (topFibVertex_adj_of_ne (by omega) hv12_ne1).symm
  have hadj2_top : (fibonacciSumSetGraph 2).Adj v2 v12 :=
    (topFibVertex_adj_of_ne (by omega) hv12_ne2).symm
  by_cases h1 : 1 ∈ U.1
  · by_cases h2 : 2 ∈ U.1
    · have hU : U = v12 := by
        apply Subtype.ext
        ext x
        rw [topFibVertex_val, Finset.mem_Icc]
        constructor
        · intro hx
          exact Finset.mem_Icc.mp (U.2.1 hx)
        · rintro ⟨hx1, hx2⟩
          interval_cases x
          · exact h1
          · exact h2
      subst hU
      exact two_le_degree_of_two_adj hv12_ne1 hv12_ne2 hv1_ne2 hadj1_top.symm hadj2_top.symm
    · have hU : U = v1 := by
        apply Subtype.ext
        ext x
        rw [singletonFibVertex_val, Finset.mem_singleton]
        constructor
        · intro hx
          rcases Finset.mem_Icc.mp (U.2.1 hx) with ⟨hx1, hx2⟩
          interval_cases x
          · rfl
          · exact (h2 hx).elim
        · rintro rfl
          exact h1
      subst hU
      exact two_le_degree_of_two_adj hv1_ne2.symm hv12_ne1.symm hv12_ne2 hadj12 hadj1_top
  · obtain ⟨x, hx⟩ := U.2.2
    rcases Finset.mem_Icc.mp (U.2.1 hx) with ⟨hx1, hx2⟩
    have h2 : 2 ∈ U.1 := by
      interval_cases x
      · exact (h1 hx).elim
      · exact hx
    have hU : U = v2 := by
      apply Subtype.ext
      ext y
      rw [singletonFibVertex_val, Finset.mem_singleton]
      constructor
      · intro hy
        rcases Finset.mem_Icc.mp (U.2.1 hy) with ⟨hy1, hy2⟩
        interval_cases y
        · exact (h1 hy).elim
        · rfl
      · rintro rfl
        exact h2
    subst hU
    exact two_le_degree_of_two_adj hv1_ne2 hv12_ne2.symm hv12_ne1 hadj12.symm hadj2_top

/-- For every $n \ge 2$ and every vertex $U \in V(G^F_{A^{(n)}})$, the degree of $U$ is at
least $2$. -/
theorem two_le_degree_fibonacciSumSetGraph {n : ℕ} (hn : 2 ≤ n) (U : FibVertex n) :
    2 ≤ (fibonacciSumSetGraph n).degree U := by
  by_cases hn2 : n = 2
  · subst hn2
    exact two_le_degree_two U
  have hn3 : 3 ≤ n := by omega
  let T : FibVertex n := topFibVertex n (by omega)
  by_cases hUT : U = T
  · subst hUT
    let s1 : FibVertex n := singletonFibVertex (i := 1) (by decide) (by omega)
    let s2 : FibVertex n := singletonFibVertex (i := 2) (by decide) (by omega)
    have hs1_ne : s1 ≠ T := by
      intro h
      have h3 : 3 ∈ T.1 := by
        dsimp [T]; rw [topFibVertex_val]; exact Finset.mem_Icc.mpr ⟨by omega, hn3⟩
      rw [← h] at h3
      dsimp [s1] at h3
      rw [Finset.mem_singleton] at h3
      omega
    have hs2_ne : s2 ≠ T := by
      intro h
      have h3 : 3 ∈ T.1 := by
        dsimp [T]; rw [topFibVertex_val]; exact Finset.mem_Icc.mpr ⟨by omega, hn3⟩
      rw [← h] at h3
      dsimp [s2] at h3
      rw [Finset.mem_singleton] at h3
      omega
    have hs12 : s1 ≠ s2 := singletonFibVertex_ne_singletonFibVertex _ _ _ _ (by omega)
    exact two_le_degree_of_two_adj hs1_ne hs2_ne hs12
      (topFibVertex_adj_of_ne hn hs1_ne) (topFibVertex_adj_of_ne hn hs2_ne)
  · obtain ⟨i, hiU⟩ := U.2.2
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp (U.2.1 hiU)).1
    have hin : i ≤ n := (Finset.mem_Icc.mp (U.2.1 hiU)).2
    obtain ⟨j, hj1, hjn, hij, hfib⟩ := fibPartner_exists hn hi1 hin
    let sj : FibVertex n := singletonFibVertex hj1 hjn
    have hsj_ne_U : sj ≠ U := by
      intro h
      have hi_mem : i ∈ sj.1 := h ▸ hiU
      exact hij (Finset.mem_singleton.mp hi_mem)
    have hT_ne_sj : T ≠ sj := by
      intro h
      have hcard : T.1.card = sj.1.card := congrArg Finset.card (congrArg Subtype.val h)
      simp only [T, sj, topFibVertex_val, singletonFibVertex_val, Nat.card_Icc,
        Finset.card_singleton] at hcard
      omega
    have hadj_sj : (fibonacciSumSetGraph n).Adj U sj :=
      fibonacciSumSetGraph_adj_iff.mpr
        ⟨i, hiU, j, Finset.mem_singleton_self j, hij, hfib⟩
    exact two_le_degree_of_two_adj (Ne.symm hUT) hsj_ne_U hT_ne_sj
      (topFibVertex_adj_of_ne hn hUT).symm hadj_sj

/-- Theorem 2.1 (`Thm-2.1`): For all $n \in \mathbb{N}$, the Fibonacci-sum set-graph
$G^F_{A^{(n)}}$ has no pendant vertices (no vertex has degree $1$). -/
theorem no_pendant_vertices (n : ℕ) (U : FibVertex n) :
    (fibonacciSumSetGraph n).degree U ≠ 1 := by
  rcases n with _ | _ | n
  · obtain ⟨i, hi⟩ := U.2.2
    have hIcc := Finset.mem_Icc.mp (U.2.1 hi)
    omega
  · have hfin : ((fibonacciSumSetGraph 1).incidenceSet U).Finite :=
      (Set.toFinite E(fibonacciSumSetGraph 1)).subset
        ((fibonacciSumSetGraph 1).incidenceSet_subset_edgeSet U)
    have hemp : (fibonacciSumSetGraph 1).incidenceSet U = ∅ := by
      ext e
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨W, hlink⟩
      rw [fibonacciSumSetGraph_isLink] at hlink
      obtain ⟨i, j, hi, hj, hij, _, _⟩ := hlink
      have hi1 := Finset.mem_Icc.mp (U.2.1 hi)
      have hj1 := Finset.mem_Icc.mp (W.2.1 hj)
      omega
    have hdeg0 : (fibonacciSumSetGraph 1).degree U = 0 :=
      (Graph.degree_eq_zero_iff hfin).mpr hemp
    exact ne_of_eq_of_ne hdeg0 (by decide)
  · have hge := two_le_degree_fibonacciSumSetGraph (n := n + 2) (by omega) U
    exact Nat.ne_of_gt (lt_of_lt_of_le (by decide : 1 < 2) hge)

/-- Corollary 2.2 (`Cor-2.2`): For $n \ge 1$, the Fibonacci-sum set-graph
$G^F_{A^{(n)}}$ is connected. -/
theorem fibonacciSumSetGraph_connected {n : ℕ} (hn : 1 ≤ n) :
    (fibonacciSumSetGraph n).Connected := by
  by_cases hn1 : n = 1
  · subst hn1
    refine Graph.connected_of_vertexSet_eq_singleton (x := topFibVertex 1 hn) ?_
    ext U
    simp only [vertexSet_fibonacciSumSetGraph, Set.mem_univ, Set.mem_singleton_iff, true_iff]
    apply Subtype.ext
    ext x
    rw [topFibVertex_val, Finset.mem_Icc]
    constructor
    · intro hx
      exact Finset.mem_Icc.mp (U.2.1 hx)
    · rintro ⟨hx1, hx2⟩
      have hx_eq : x = 1 := by omega
      subst hx_eq
      obtain ⟨y, hy⟩ := U.2.2
      have hy1 := Finset.mem_Icc.mp (U.2.1 hy)
      have hy_eq : y = 1 := by omega
      rwa [hy_eq] at hy
  · refine Graph.connected_iff_forall_reachable.mpr
      ⟨⟨topFibVertex n hn, vertexSet_fibonacciSumSetGraph n ▸ Set.mem_univ _⟩, ?_⟩
    have hreach : ∀ X : FibVertex n, (fibonacciSumSetGraph n).Reachable (topFibVertex n hn) X := by
      intro X
      by_cases hXT : X = topFibVertex n hn
      · subst hXT
        exact Graph.Reachable.refl (vertexSet_fibonacciSumSetGraph n ▸ Set.mem_univ _)
      · obtain ⟨e, he⟩ := topFibVertex_adj_of_ne (by omega) hXT
        exact he.reachable
    intro U W _ _
    exact (hreach U).symm.trans (hreach W)

private def vsetEquiv (k : ℕ) : V(fibonacciSumSetGraph k) ≃ FibVertex k where
  toFun U := U.1
  invFun U := ⟨U, vertexSet_fibonacciSumSetGraph k ▸ Set.mem_univ U⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

private lemma card_vset_fib (k : ℕ) :
    Fintype.card V(fibonacciSumSetGraph k) = 2 ^ k - 1 := by
  rw [Fintype.card_congr (vsetEquiv k), card_fibVertex]

private lemma fst_mem_support_of_mem_edges {V : Type*} {G : SimpleGraph V} :
    ∀ {x y : V} (r : G.Walk x y) {a b : V}, s(a, b) ∈ r.edges → a ∈ r.support
  | _, _, SimpleGraph.Walk.nil, _, _, h => by simp at h
  | _, _, SimpleGraph.Walk.cons _ r, _, _, h => by
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, Sym2.eq_iff] at h
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hmem
    · exact Or.inl rfl
    · exact Or.inr (SimpleGraph.Walk.start_mem_support r)
    · exact Or.inr (fst_mem_support_of_mem_edges r hmem)

private lemma isCycle_cons_of_nodup_of_two_le_length {V : Type*} {G : SimpleGraph V}
    {u v : V} (hadj : G.Adj u v) (q : G.Walk v u)
    (hnodup : q.support.Nodup) (hlen : 2 ≤ q.length) :
    (SimpleGraph.Walk.cons hadj q).IsCycle := by
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  refine ⟨SimpleGraph.Walk.IsPath.mk' hnodup, ?_⟩
  rcases q with _ | ⟨hadj1, _ | ⟨hadj2, q'⟩⟩
  · simp at hlen
  · simp at hlen
  · simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnodup
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, Sym2.eq_iff]
    rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨_, h2⟩) | hmem)
    · exact hadj.ne h1
    · exact hnodup.2.1 (h1 ▸ SimpleGraph.Walk.end_mem_support q')
    · exact hnodup.2.1 (h1 ▸ SimpleGraph.Walk.end_mem_support q')
    · exact hnodup.1.1 h2
    · exact hnodup.1.2 (fst_mem_support_of_mem_edges q' (by rwa [Sym2.eq_swap] at hmem))

private def walkOfChain {V : Type*} {G : SimpleGraph V} (h : ℕ → V) :
    ∀ (s L : ℕ), (∀ r < L, G.Adj (h (s + r)) (h (s + r + 1))) →
      G.Walk (h s) (h (s + L))
  | _, 0, _ => SimpleGraph.Walk.nil
  | s, L + 1, hadj =>
    have h0 : G.Adj (h s) (h (s + 1)) := by
      simpa using hadj 0 (Nat.zero_lt_succ L)
    have hrest : ∀ r < L, G.Adj (h ((s + 1) + r)) (h ((s + 1) + r + 1)) := by
      intro r hr
      have := hadj (r + 1) (Nat.succ_lt_succ hr)
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using this
    SimpleGraph.Walk.cons h0
      ((walkOfChain h (s + 1) L hrest).copy rfl (by congr 1; omega))

private lemma length_walkOfChain {V : Type*} {G : SimpleGraph V} (h : ℕ → V) :
    ∀ (s L : ℕ) (hadj : ∀ r < L, G.Adj (h (s + r)) (h (s + r + 1))),
      (walkOfChain h s L hadj).length = L
  | _, 0, _ => rfl
  | s, L + 1, hadj => by
    simp only [walkOfChain, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_copy]
    rw [length_walkOfChain]

private lemma support_walkOfChain {V : Type*} {G : SimpleGraph V} (h : ℕ → V) :
    ∀ (s L : ℕ) (hadj : ∀ r < L, G.Adj (h (s + r)) (h (s + r + 1))),
      (walkOfChain h s L hadj).support = (List.range (L + 1)).map (fun r ↦ h (s + r))
  | s, 0, _ => by simp [walkOfChain]
  | s, L + 1, hadj => by
    simp only [walkOfChain, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_copy]
    rw [support_walkOfChain]
    conv_rhs => rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Nat.add_zero]
    congr 1
    refine List.map_congr_left fun r _ ↦ ?_
    simp [Nat.add_left_comm, Nat.add_comm]

private def liftLower {k : ℕ} (U : V(fibonacciSumSetGraph k)) :
    V(fibonacciSumSetGraph (k + 1)) :=
  ⟨⟨U.1.1, Finset.Subset.trans U.1.2.1 (Finset.Icc_subset_Icc_right (Nat.le_succ k)),
    U.1.2.2⟩, vertexSet_fibonacciSumSetGraph (k + 1) ▸ Set.mem_univ _⟩

private def liftUpper {k : ℕ} (U : V(fibonacciSumSetGraph k)) :
    V(fibonacciSumSetGraph (k + 1)) :=
  ⟨⟨insert (k + 1) U.1.1,
    Finset.insert_subset
      (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      (Finset.Subset.trans U.1.2.1 (Finset.Icc_subset_Icc_right (Nat.le_succ k))),
    Finset.insert_nonempty (k + 1) U.1.1⟩,
    vertexSet_fibonacciSumSetGraph (k + 1) ▸ Set.mem_univ _⟩

private def topSingleton (k : ℕ) : V(fibonacciSumSetGraph (k + 1)) :=
  ⟨⟨{k + 1},
    Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩),
    Finset.singleton_nonempty (k + 1)⟩,
    vertexSet_fibonacciSumSetGraph (k + 1) ▸ Set.mem_univ _⟩

private lemma notMem_vset {k : ℕ} (U : V(fibonacciSumSetGraph k)) :
    k + 1 ∉ U.1.1 := by
  intro h
  have hk := (Finset.mem_Icc.mp (U.1.2.1 h)).2
  omega

private lemma mem_liftUpper {k : ℕ} (U : V(fibonacciSumSetGraph k)) :
    k + 1 ∈ (liftUpper U).1.1 :=
  Finset.mem_insert_self (k + 1) U.1.1

private lemma mem_topSingleton (k : ℕ) :
    k + 1 ∈ (topSingleton k).1.1 :=
  Finset.mem_singleton_self (k + 1)

private lemma liftLower_injective {k : ℕ} : Function.Injective (@liftLower k) := by
  intro U W h
  exact Subtype.ext (Subtype.ext (congrArg (fun X ↦ X.1.1) h))

private lemma liftUpper_injective {k : ℕ} : Function.Injective (@liftUpper k) := by
  intro U W h
  have hset : insert (k + 1) U.1.1 = insert (k + 1) W.1.1 := congrArg (fun X ↦ X.1.1) h
  have herase := congrArg (fun S ↦ S.erase (k + 1)) hset
  rw [Finset.erase_insert (notMem_vset U), Finset.erase_insert (notMem_vset W)] at herase
  exact Subtype.ext (Subtype.ext herase)

private lemma liftLower_ne_liftUpper {k : ℕ} (U W : V(fibonacciSumSetGraph k)) :
    liftLower U ≠ liftUpper W := by
  intro h
  exact notMem_vset U (congrArg (fun X ↦ X.1.1) h ▸ mem_liftUpper W)

private lemma liftLower_ne_topSingleton {k : ℕ} (U : V(fibonacciSumSetGraph k)) :
    liftLower U ≠ topSingleton k := by
  intro h
  exact notMem_vset U (congrArg (fun X ↦ X.1.1) h ▸ mem_topSingleton k)

private lemma liftUpper_ne_topSingleton {k : ℕ} (U : V(fibonacciSumSetGraph k)) :
    liftUpper U ≠ topSingleton k := by
  intro h
  have hcard : (liftUpper U).1.1.card = (topSingleton k).1.1.card :=
    congrArg (fun X ↦ X.1.1.card) h
  have h1 : (liftUpper U).1.1.card = U.1.1.card + 1 :=
    Finset.card_insert_of_notMem (notMem_vset U)
  have h2 : (topSingleton k).1.1.card = 1 := Finset.card_singleton (k + 1)
  have h3 : 1 ≤ U.1.1.card := Finset.card_pos.mpr U.1.2.2
  omega

private lemma liftLower_adj {k : ℕ} {U W : V(fibonacciSumSetGraph k)}
    (hadj : (fibonacciSumSetGraph k).toSimpleGraph.Adj U W) :
    (fibonacciSumSetGraph (k + 1)).toSimpleGraph.Adj (liftLower U) (liftLower W) := by
  rw [poppedFibonacciSumSetGraph_adj_iff] at hadj ⊢
  exact ⟨fun h ↦ hadj.1 (liftLower_injective h), hadj.2⟩

private lemma liftUpper_adj {k : ℕ} {U W : V(fibonacciSumSetGraph k)}
    (hadj : (fibonacciSumSetGraph k).toSimpleGraph.Adj U W) :
    (fibonacciSumSetGraph (k + 1)).toSimpleGraph.Adj (liftUpper U) (liftUpper W) := by
  rw [poppedFibonacciSumSetGraph_adj_iff] at hadj ⊢
  refine ⟨fun h ↦ hadj.1 (liftUpper_injective h), ?_⟩
  obtain ⟨i, hi, j, hj, hij, hfib⟩ := hadj.2
  exact ⟨i, Finset.mem_insert_of_mem hi, j, Finset.mem_insert_of_mem hj, hij, hfib⟩

private lemma liftUpper_adj_topSingleton {k p : ℕ} (hp : p ≤ k) (hfib : IsFib ((k + 1) + p))
    {U : V(fibonacciSumSetGraph k)} (hpU : p ∈ U.1.1) :
    (fibonacciSumSetGraph (k + 1)).toSimpleGraph.Adj (liftUpper U) (topSingleton k) := by
  rw [poppedFibonacciSumSetGraph_adj_iff]
  exact ⟨liftUpper_ne_topSingleton U, p, Finset.mem_insert_of_mem hpU, k + 1,
    mem_topSingleton k, by omega, by rwa [Nat.add_comm]⟩

private lemma liftLower_adj_topSingleton {k p : ℕ} (hp : p ≤ k) (hfib : IsFib ((k + 1) + p))
    {U : V(fibonacciSumSetGraph k)} (hpU : p ∈ U.1.1) :
    (fibonacciSumSetGraph (k + 1)).toSimpleGraph.Adj (liftLower U) (topSingleton k) := by
  rw [poppedFibonacciSumSetGraph_adj_iff]
  exact ⟨liftLower_ne_topSingleton U, p, hpU, k + 1,
    mem_topSingleton k, by omega, by rwa [Nat.add_comm]⟩

private lemma liftUpper_adj_liftLower_of_mem {k p : ℕ} (hp : p ≤ k) (hfib : IsFib ((k + 1) + p))
    {U : V(fibonacciSumSetGraph k)} (hpU : p ∈ U.1.1) :
    (fibonacciSumSetGraph (k + 1)).toSimpleGraph.Adj (liftUpper U) (liftLower U) := by
  rw [poppedFibonacciSumSetGraph_adj_iff]
  exact ⟨(liftLower_ne_liftUpper U U).symm, k + 1, mem_liftUpper U, p, hpU, by omega, hfib⟩

private lemma card_filter_mem_fibVertex {k p : ℕ} (hp1 : 1 ≤ p) (hpk : p ≤ k) :
    (Finset.univ.filter (fun v : V(fibonacciSumSetGraph k) ↦ p ∈ v.1.1)).card =
      2 ^ (k - 1) := by
  have hpIcc : p ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hp1, hpk⟩
  have hbij : (Finset.univ.filter (fun v : V(fibonacciSumSetGraph k) ↦ p ∈ v.1.1)).card =
      ((Finset.Icc 1 k).erase p).powerset.card := by
    refine Finset.card_bij (fun v _ ↦ v.1.1.erase p) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [Finset.mem_powerset]
      exact Finset.erase_subset_erase p v.1.2.1
    · intro v₁ hv₁ v₂ hv₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      have h1 := congrArg (insert p) heq
      rw [Finset.insert_erase hv₁, Finset.insert_erase hv₂] at h1
      exact Subtype.ext (Subtype.ext h1)
    · intro T hT
      rw [Finset.mem_powerset] at hT
      have hpT : p ∉ T := fun h ↦ (Finset.mem_erase.mp (hT h)).1 rfl
      refine ⟨⟨⟨insert p T, Finset.insert_subset hpIcc
          (Finset.Subset.trans hT (Finset.erase_subset _ _)),
        Finset.insert_nonempty p T⟩, vertexSet_fibonacciSumSetGraph k ▸ Set.mem_univ _⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Finset.mem_insert_self p T
      · exact Finset.erase_insert hpT
  rw [hbij, Finset.card_powerset, Finset.card_erase_of_mem hpIcc, Nat.card_Icc]
  congr 1

private lemma exists_adjacent_pair_mem_cycle {k p : ℕ} (hk : 2 ≤ k) (hp1 : 1 ≤ p) (hpk : p ≤ k)
    (hham : (fibonacciSumSetGraph k).toSimpleGraph.IsHamiltonian) :
    ∃ g : ℕ → V(fibonacciSumSetGraph k),
      (∀ r, (fibonacciSumSetGraph k).toSimpleGraph.Adj (g r) (g (r + 1))) ∧
      (∀ r, g (r + (2 ^ k - 1)) = g r) ∧
      (∀ r₁ r₂, r₁ < 2 ^ k - 1 → r₂ < 2 ^ k - 1 → g r₁ = g r₂ → r₁ = r₂) ∧
      p ∈ (g 0).1.1 ∧ p ∈ (g 1).1.1 := by
  let N := 2 ^ k - 1
  have hpow4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have hN3 : 3 ≤ N := by omega
  have hcard : Fintype.card V(fibonacciSumSetGraph k) = N := card_vset_fib k
  have hnt : Nontrivial V(fibonacciSumSetGraph k) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let v₀ : V(fibonacciSumSetGraph k) :=
    ⟨topFibVertex k (by omega), vertexSet_fibonacciSumSetGraph k ▸ Set.mem_univ _⟩
  obtain ⟨C, hC⟩ := hham.exists_isHamiltonianCycle v₀
  have hClen : C.length = N := hC.length_eq.trans hcard
  rcases C with _ | ⟨hw, q⟩
  · simp at hClen
    omega
  have hq_len : q.length = N - 1 := by
    simp only [SimpleGraph.Walk.length_cons] at hClen
    omega
  let h_tail : Fin N → V(fibonacciSumSetGraph k) := fun i ↦ q.getVert i.1
  have h_tail_inj : Function.Injective h_tail := by
    intro i j hij
    have hC_cyc := hC.isCycle
    rw [SimpleGraph.Walk.cons_isCycle_iff] at hC_cyc
    have hnodup : q.support.Nodup := hC_cyc.1.support_nodup
    have hi_le : i.1 ≤ q.length := by omega
    have hj_le : j.1 ≤ q.length := by omega
    have hi_lt : i.1 < q.support.length := by
      rw [SimpleGraph.Walk.length_support]; omega
    have hj_lt : j.1 < q.support.length := by
      rw [SimpleGraph.Walk.length_support]; omega
    have hget : q.support[i.1]'hi_lt = q.support[j.1]'hj_lt := by
      rw [← SimpleGraph.Walk.getVert_eq_support_getElem q hi_le,
        ← SimpleGraph.Walk.getVert_eq_support_getElem q hj_le]
      exact hij
    have hfin : (⟨i.1, hi_lt⟩ : Fin q.support.length) = ⟨j.1, hj_lt⟩ :=
      List.nodup_iff_injective_getElem.mp hnodup hget
    exact Fin.ext (Fin.mk.inj hfin)
  let predPerm : Fin N ≃ Fin N :=
    { toFun := fun i ↦ if h0 : i.1 = 0 then ⟨N - 1, by omega⟩ else ⟨i.1 - 1, by omega⟩
      invFun := fun i ↦ if hlast : i.1 = N - 1 then ⟨0, by omega⟩ else ⟨i.1 + 1, by omega⟩
      left_inv := fun i ↦ by
        have hi := i.2
        ext
        dsimp only
        by_cases h0 : i.1 = 0
        · simp [h0]
        · have hne : i.1 - 1 ≠ N - 1 := by omega
          simp [h0, hne]; omega
      right_inv := fun i ↦ by
        have hi := i.2
        ext
        dsimp only
        by_cases hlast : i.1 = N - 1
        · simp [hlast]
        · simp [hlast] }
  let f : Fin N → V(fibonacciSumSetGraph k) := fun i ↦ (SimpleGraph.Walk.cons hw q).getVert i.1
  have hf_eq : f = h_tail ∘ predPerm := by
    funext i
    dsimp [f, h_tail, predPerm]
    rcases i with ⟨_ | r, hr⟩
    · simp only [SimpleGraph.Walk.getVert_zero]
      have hq_end : q.getVert q.length = v₀ := SimpleGraph.Walk.getVert_length q
      rw [hq_len] at hq_end
      exact hq_end.symm
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
        Nat.add_sub_cancel, SimpleGraph.Walk.getVert_cons_succ]
  have hf_inj : Function.Injective f := hf_eq ▸ h_tail_inj.comp predPerm.injective
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by rw [Fintype.card_fin, hcard]⟩
  let σ : Fin N ≃ Fin N :=
    { toFun := fun i ↦ if hlast : i.1 + 1 < N then ⟨i.1 + 1, hlast⟩ else ⟨0, by omega⟩
      invFun := fun i ↦ if h0 : i.1 = 0 then ⟨N - 1, by omega⟩ else ⟨i.1 - 1, by omega⟩
      left_inv := fun i ↦ by
        have hi := i.2
        ext
        dsimp only
        by_cases hlast : i.1 + 1 < N
        · simp [hlast]
        · simp [hlast]; omega
      right_inv := fun i ↦ by
        have hi := i.2
        ext
        dsimp only
        by_cases h0 : i.1 = 0
        · have hnot : ¬ (N - 1 + 1 < N) := by omega
          simp [h0, hnot]
        · have hlt : i.1 - 1 + 1 < N := by omega
          simp [h0, hlt]; omega }
  have hf_adj : ∀ i : Fin N, (fibonacciSumSetGraph k).toSimpleGraph.Adj (f i) (f (σ i)) := by
    intro i
    dsimp [f, σ]
    split_ifs with hlast
    · exact (SimpleGraph.Walk.cons hw q).adj_getVert_succ (by rw [hClen]; omega)
    · have hi_eq : i.1 + 1 = N := by omega
      have h1 := (SimpleGraph.Walk.cons hw q).adj_getVert_succ (i := i.1) (by rw [hClen]; omega)
      have h2 : (SimpleGraph.Walk.cons hw q).getVert (i.1 + 1) =
          (SimpleGraph.Walk.cons hw q).getVert 0 := by
        rw [hi_eq, ← hClen, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
      simpa [h2] using h1
  let S : Finset V(fibonacciSumSetGraph k) :=
    Finset.univ.filter (fun v ↦ p ∈ v.1.1)
  let A : Finset (Fin N) := Finset.univ.filter (fun i ↦ f i ∈ S)
  have hA_card : A.card = 2 ^ (k - 1) := by
    have heq : A.card = S.card := by
      refine Finset.card_bij (fun i _ ↦ f i) ?_ (fun _ _ _ _ h ↦ hf_inj h) ?_
      · intro i hi
        exact (Finset.mem_filter.mp hi).2
      · intro v hv
        obtain ⟨i, rfl⟩ := hf_bij.2 v
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hv⟩, rfl⟩
    rw [heq, card_filter_mem_fibVertex hp1 hpk]
  have hex_idx : ∃ i : Fin N, f i ∈ S ∧ f (σ i) ∈ S := by
    by_contra hnone
    push Not at hnone
    have hdisj : Disjoint A (A.map σ.toEmbedding) := by
      rw [Finset.disjoint_left]
      intro j hjA hjMap
      rw [Finset.mem_map] at hjMap
      obtain ⟨i, hiA, rfl⟩ := hjMap
      exact hnone i (Finset.mem_filter.mp hiA).2 (Finset.mem_filter.mp hjA).2
    have hunion_le : (A ∪ A.map σ.toEmbedding).card ≤ (Finset.univ : Finset (Fin N)).card :=
      Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, hA_card, Finset.card_univ,
      Fintype.card_fin] at hunion_le
    have hpow_succ : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
      have hk_eq : (k - 1) + 1 = k := by omega
      conv_lhs => rw [← hk_eq, Nat.pow_succ]
      omega
    omega
  obtain ⟨i₀, hi₀, hi₀_next⟩ := hex_idx
  let g : ℕ → V(fibonacciSumSetGraph k) :=
    fun r ↦ f ⟨(i₀.1 + r) % N, Nat.mod_lt _ (by omega)⟩
  have hg_step : ∀ r, (⟨(i₀.1 + (r + 1)) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
      σ ⟨(i₀.1 + r) % N, Nat.mod_lt _ (by omega)⟩ := by
    intro r
    ext
    dsimp [σ]
    have hrem : (i₀.1 + r) % N < N := Nat.mod_lt _ (by omega)
    have hmod : (i₀.1 + (r + 1)) % N = (((i₀.1 + r) % N) + 1) % N := by
      rw [← Nat.add_assoc, Nat.add_mod (i₀.1 + r) 1 N, Nat.mod_eq_of_lt (by omega : 1 < N)]
    rw [hmod]
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have heqN : (i₀.1 + r) % N + 1 = N := by omega
      rw [heqN, Nat.mod_self]
  refine ⟨g, fun r ↦ ?_, fun r ↦ ?_, fun r₁ r₂ hr₁ hr₂ heq ↦ ?_, ?_, ?_⟩
  · dsimp [g]
    rw [hg_step r]
    exact hf_adj _
  · dsimp [g]
    congr 1
    ext
    dsimp [N]
    rw [← Nat.add_assoc]
    exact Nat.add_mod_right (i₀.1 + r) (2 ^ k - 1)
  · have hfin_eq : (⟨(i₀.1 + r₁) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) =
        ⟨(i₀.1 + r₂) % N, Nat.mod_lt _ (by omega)⟩ := hf_inj heq
    have hmod_eq : (i₀.1 + r₁) % N = (i₀.1 + r₂) % N := congrArg Fin.val hfin_eq
    have h1 := Nat.div_add_mod (i₀.1 + r₁) N
    have h2 := Nat.div_add_mod (i₀.1 + r₂) N
    have hi₀_lt : i₀.1 < N := i₀.2
    by_cases hq : (i₀.1 + r₁) / N = (i₀.1 + r₂) / N
    · rw [hq] at h1
      omega
    · rcases Nat.lt_or_gt_of_ne hq with hlt | hgt
      · have : N * ((i₀.1 + r₁) / N + 1) ≤ N * ((i₀.1 + r₂) / N) :=
          Nat.mul_le_mul_left N hlt
        nlinarith
      · have : N * ((i₀.1 + r₂) / N + 1) ≤ N * ((i₀.1 + r₁) / N) :=
          Nat.mul_le_mul_left N hgt
        nlinarith
  · simpa [g, S, Nat.mod_eq_of_lt i₀.2] using hi₀
  · have h1 : (⟨(i₀.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = σ i₀ := by
      simpa [Nat.mod_eq_of_lt i₀.2] using hg_step 0
    dsimp [g]
    rw [h1]
    exact (Finset.mem_filter.mp hi₀_next).2

private lemma poppedFibonacciSumSetGraph_isHamiltonian_two :
    (fibonacciSumSetGraph 2).toSimpleGraph.IsHamiltonian := by
  let v1 : V(fibonacciSumSetGraph 2) :=
    ⟨singletonFibVertex (i := 1) (by decide) (by decide),
      vertexSet_fibonacciSumSetGraph 2 ▸ Set.mem_univ _⟩
  let v2 : V(fibonacciSumSetGraph 2) :=
    ⟨singletonFibVertex (i := 2) (by decide) (by decide),
      vertexSet_fibonacciSumSetGraph 2 ▸ Set.mem_univ _⟩
  let v12 : V(fibonacciSumSetGraph 2) :=
    ⟨topFibVertex 2 (by decide),
      vertexSet_fibonacciSumSetGraph 2 ▸ Set.mem_univ _⟩
  have hv1_ne2 : v1 ≠ v2 := by
    intro h
    exact singletonFibVertex_ne_singletonFibVertex (i := 1) (j := 2) (by decide) (by decide)
      (by decide) (by decide) (by omega) (congrArg Subtype.val h)
  have hv2_ne12 : v2 ≠ v12 := by
    intro h
    have h1 : 1 ∈ v2.1.1 := by
      rw [h]
      dsimp [v12]
      rw [topFibVertex_val]
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    dsimp [v2] at h1
    rw [Finset.mem_singleton] at h1
    omega
  have hv12_ne1 : v12 ≠ v1 := by
    intro h
    have h2 : 2 ∈ v1.1.1 := by
      rw [← h]
      dsimp [v12]
      rw [topFibVertex_val]
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    dsimp [v1] at h2
    rw [Finset.mem_singleton] at h2
    omega
  have h12 : (fibonacciSumSetGraph 2).toSimpleGraph.Adj v1 v2 := by
    rw [poppedFibonacciSumSetGraph_adj_iff]
    refine ⟨hv1_ne2, 1, ?_, 2, ?_, by omega, isFib_iff.mpr ⟨4, rfl⟩⟩
    · dsimp [v1]; exact Finset.mem_singleton_self 1
    · dsimp [v2]; exact Finset.mem_singleton_self 2
  have h23 : (fibonacciSumSetGraph 2).toSimpleGraph.Adj v2 v12 := by
    rw [poppedFibonacciSumSetGraph_adj_iff]
    refine ⟨hv2_ne12, 2, ?_, 1, ?_, by omega, isFib_iff.mpr ⟨4, rfl⟩⟩
    · dsimp [v2]; exact Finset.mem_singleton_self 2
    · dsimp [v12]; rw [topFibVertex_val]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h31 : (fibonacciSumSetGraph 2).toSimpleGraph.Adj v12 v1 := by
    rw [poppedFibonacciSumSetGraph_adj_iff]
    refine ⟨hv12_ne1, 2, ?_, 1, ?_, by omega, isFib_iff.mpr ⟨4, rfl⟩⟩
    · dsimp [v12]; rw [topFibVertex_val]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · dsimp [v1]; exact Finset.mem_singleton_self 1
  let q : (fibonacciSumSetGraph 2).toSimpleGraph.Walk v2 v1 :=
    SimpleGraph.Walk.cons h23 (SimpleGraph.Walk.cons h31 SimpleGraph.Walk.nil)
  let c : (fibonacciSumSetGraph 2).toSimpleGraph.Walk v1 v1 :=
    SimpleGraph.Walk.cons h12 q
  have hq_nodup : q.support.Nodup := by
    simp [q, hv2_ne12, hv12_ne1, hv1_ne2.symm]
  have hc_cyc : c.IsCycle :=
    isCycle_cons_of_nodup_of_two_le_length h12 q hq_nodup (by simp [q])
  have hc_len : c.length = Fintype.card V(fibonacciSumSetGraph 2) := by
    rw [card_vset_fib 2]
    simp [c, q]
  exact (SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
    ⟨hc_cyc, hc_len⟩).isHamiltonian

private lemma poppedFibonacciSumSetGraph_isHamiltonian_succ {k : ℕ} (hk : 2 ≤ k)
    (IH : (fibonacciSumSetGraph k).toSimpleGraph.IsHamiltonian) :
    (fibonacciSumSetGraph (k + 1)).toSimpleGraph.IsHamiltonian := by
  obtain ⟨p, hp1, hpk1, hpne, hfib⟩ :=
    fibPartner_exists (by omega : 2 ≤ k + 1) (by omega : 1 ≤ k + 1) le_rfl
  have hpk : p ≤ k := by omega
  obtain ⟨N, hN_def⟩ : ∃ N, N = 2 ^ k - 1 := ⟨2 ^ k - 1, rfl⟩
  obtain ⟨g, hg_adj, hg_per, hg_inj, hpg0, hpg1⟩ :=
    exists_adjacent_pair_mem_cycle hk hp1 hpk IH
  rw [← hN_def] at hg_per hg_inj
  have hpow4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have hN3 : 3 ≤ N := by omega
  have hgN0 : g N = g 0 := by simpa using hg_per 0
  let γ : ℕ → V(fibonacciSumSetGraph (k + 1)) := fun r ↦
    if r < N then liftUpper (g (N - r))
    else if r < 2 * N then liftLower (g (r - N + 1))
    else if r = 2 * N then topSingleton k
    else liftUpper (g 0)
  have hγ_ltN : ∀ x, x < N → γ x = liftUpper (g (N - x)) := by
    intro x hx
    simp only [γ]
    rw [ite_eq_left hx]
  have hγ_lt2N : ∀ x, N ≤ x → x < 2 * N → γ x = liftLower (g (x - N + 1)) := by
    intro x h1 h2
    simp only [γ]
    rw [ite_eq_right (fun h ↦ absurd h (by omega)), ite_eq_left h2]
  have hγ_eq2N : γ (2 * N) = topSingleton k := by
    simp only [γ]
    rw [ite_eq_right (fun h ↦ absurd h (by omega)),
      ite_eq_right (fun h ↦ absurd h (by omega)), ite_true]
  have hγ_end : γ (2 * N + 1) = liftUpper (g 0) := by
    simp only [γ]
    rw [ite_eq_right (fun h ↦ absurd h (by omega)),
      ite_eq_right (fun h ↦ absurd h (by omega)),
      ite_eq_right (fun h ↦ absurd h (by omega))]
  have hγ_adj : ∀ r < 2 * N + 1,
      (fibonacciSumSetGraph (k + 1)).toSimpleGraph.Adj (γ (0 + r)) (γ (0 + r + 1)) := by
    intro r hr
    simp only [Nat.zero_add]
    by_cases hr1 : r + 1 < N
    · rw [hγ_ltN r (by omega), hγ_ltN (r + 1) hr1]
      have hidx : N - r = (N - (r + 1)) + 1 := by omega
      rw [hidx]
      exact liftUpper_adj (hg_adj (N - (r + 1))).symm
    · by_cases hrN : r + 1 = N
      · rw [hγ_ltN r (by omega), hγ_lt2N (r + 1) (by omega) (by omega)]
        have hsub1 : N - r = 1 := by omega
        have hsub2 : r + 1 - N + 1 = 1 := by omega
        rw [hsub1, hsub2]
        exact liftUpper_adj_liftLower_of_mem hpk hfib hpg1
      · by_cases hr2 : r + 1 < 2 * N
        · rw [hγ_lt2N r (by omega) (by omega), hγ_lt2N (r + 1) (by omega) hr2]
          have hidx : r + 1 - N + 1 = (r - N + 1) + 1 := by omega
          rw [hidx]
          exact liftLower_adj (hg_adj (r - N + 1))
        · by_cases hr2N : r + 1 = 2 * N
          · rw [hγ_lt2N r (by omega) (by omega), hr2N, hγ_eq2N]
            have hidx : r - N + 1 = N := by omega
            rw [hidx, hgN0]
            exact liftLower_adj_topSingleton hpk hfib hpg0
          · have hr_eq : r = 2 * N := by omega
            rw [hr_eq, hγ_eq2N, hγ_end]
            exact (liftUpper_adj_topSingleton hpk hfib hpg0).symm
  let w0 := walkOfChain γ 0 (2 * N + 1) hγ_adj
  have hend : γ (0 + (2 * N + 1)) = γ 0 := by
    rw [Nat.zero_add, hγ_end, hγ_ltN 0 (by omega), Nat.sub_zero, hgN0]
  obtain ⟨c, hc_len_eq, hc_supp_eq⟩ :
      ∃ c : (fibonacciSumSetGraph (k + 1)).toSimpleGraph.Walk (γ 0) (γ 0),
        c.length = 2 * N + 1 ∧ c.support = (List.range (2 * N + 2)).map γ := by
    refine ⟨w0.copy rfl hend, ?_, ?_⟩
    · rw [SimpleGraph.Walk.length_copy, length_walkOfChain]
    · rw [SimpleGraph.Walk.support_copy, support_walkOfChain]
      simp only [Nat.zero_add]
  have hc_len : c.length = Fintype.card V(fibonacciSumSetGraph (k + 1)) := by
    rw [hc_len_eq, card_vset_fib (k + 1)]
    have hpow_succ : 2 ^ (k + 1) = 2 * 2 ^ k := by
      rw [Nat.pow_succ]
      omega
    omega
  rcases c with _ | ⟨hv1, q⟩
  · simp at hc_len_eq
  have hq_supp : q.support = (List.range (2 * N + 1)).map (fun r ↦ γ (r + 1)) := by
    have htail := congrArg List.tail hc_supp_eq
    rw [SimpleGraph.Walk.support_cons, List.tail_cons, List.range_succ_eq_map,
      List.map_cons, List.tail_cons, List.map_map] at htail
    simpa [Function.comp_def, Nat.add_comm] using htail
  have hq_nodup : q.support.Nodup := by
    rw [hq_supp, List.nodup_map_iff_inj_on List.nodup_range]
    intro r₁ hr₁ r₂ hr₂ heq
    rw [List.mem_range] at hr₁ hr₂
    have hr₁_ge : 1 ≤ r₁ + 1 := by omega
    have hr₂_ge : 1 ≤ r₂ + 1 := by omega
    have hr₁_le : r₁ + 1 ≤ 2 * N + 1 := by omega
    have hr₂_le : r₂ + 1 ≤ 2 * N + 1 := by omega
    have hg_mod : ∀ u, u ≤ N → g u = g (u % N) := by
      intro u hu
      rcases Nat.lt_or_eq_of_le hu with hlt | rfl
      · rw [Nat.mod_eq_of_lt hlt]
      · rw [Nat.mod_self, hgN0]
    have hmod_inj : ∀ u v, 1 ≤ u → u ≤ N → 1 ≤ v → v ≤ N → u % N = v % N → u = v := by
      intro u v hu1 huN hv1 hvN hmod
      rcases Nat.lt_or_eq_of_le huN with hult | rfl <;>
        rcases Nat.lt_or_eq_of_le hvN with hvlt | rfl
      · rw [Nat.mod_eq_of_lt hult, Nat.mod_eq_of_lt hvlt] at hmod; exact hmod
      · rw [Nat.mod_eq_of_lt hult, Nat.mod_self] at hmod; omega
      · rw [Nat.mod_self, Nat.mod_eq_of_lt hvlt] at hmod; omega
      · rfl
    have hstep : ∀ a b, 1 ≤ a → a ≤ 2 * N + 1 → 1 ≤ b → b ≤ 2 * N + 1 → γ a = γ b → a = b := by
      intro a b ha0 ha hb0 hb hab
      by_cases ha1 : a < N
      · rw [hγ_ltN a ha1] at hab
        by_cases hb1 : b < N
        · rw [hγ_ltN b hb1] at hab
          have hsub : N - a = N - b :=
            hg_inj (N - a) (N - b) (by omega) (by omega) (liftUpper_injective hab)
          omega
        · by_cases hb2 : b < 2 * N
          · rw [hγ_lt2N b (by omega) hb2] at hab
            exact (liftLower_ne_liftUpper _ _ hab.symm).elim
          · by_cases hb2N : b = 2 * N
            · rw [hb2N, hγ_eq2N] at hab
              exact (liftUpper_ne_topSingleton _ hab).elim
            · have hb_end : b = 2 * N + 1 := by omega
              rw [hb_end, hγ_end] at hab
              have hsub : N - a = 0 :=
                hg_inj (N - a) 0 (by omega) (by omega) (liftUpper_injective hab)
              omega
      · by_cases ha2 : a < 2 * N
        · rw [hγ_lt2N a (by omega) ha2] at hab
          by_cases hb1 : b < N
          · rw [hγ_ltN b hb1] at hab
            exact (liftLower_ne_liftUpper _ _ hab).elim
          · by_cases hb2 : b < 2 * N
            · rw [hγ_lt2N b (by omega) hb2] at hab
              have hg_eq : g ((a - N + 1) % N) = g ((b - N + 1) % N) := by
                rw [← hg_mod (a - N + 1) (by omega), ← hg_mod (b - N + 1) (by omega)]
                exact liftLower_injective hab
              have hmod_eq : (a - N + 1) % N = (b - N + 1) % N :=
                hg_inj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hg_eq
              have hidx := hmod_inj (a - N + 1) (b - N + 1)
                (by omega) (by omega) (by omega) (by omega) hmod_eq
              omega
            · by_cases hb2N : b = 2 * N
              · rw [hb2N, hγ_eq2N] at hab
                exact (liftLower_ne_topSingleton _ hab).elim
              · have hb_end : b = 2 * N + 1 := by omega
                rw [hb_end, hγ_end] at hab
                exact (liftLower_ne_liftUpper _ _ hab).elim
        · by_cases ha2N : a = 2 * N
          · rw [ha2N, hγ_eq2N] at hab
            by_cases hb1 : b < N
            · rw [hγ_ltN b hb1] at hab
              exact (liftUpper_ne_topSingleton _ hab.symm).elim
            · by_cases hb2 : b < 2 * N
              · rw [hγ_lt2N b (by omega) hb2] at hab
                exact (liftLower_ne_topSingleton _ hab.symm).elim
              · by_cases hb2N : b = 2 * N
                · omega
                · have hb_end : b = 2 * N + 1 := by omega
                  rw [hb_end, hγ_end] at hab
                  exact (liftUpper_ne_topSingleton _ hab.symm).elim
          · have ha_end : a = 2 * N + 1 := by omega
            rw [ha_end, hγ_end] at hab
            by_cases hb1 : b < N
            · rw [hγ_ltN b hb1] at hab
              have hsub : 0 = N - b :=
                hg_inj 0 (N - b) (by omega) (by omega) (liftUpper_injective hab)
              omega
            · by_cases hb2 : b < 2 * N
              · rw [hγ_lt2N b (by omega) hb2] at hab
                exact (liftLower_ne_liftUpper _ _ hab.symm).elim
              · by_cases hb2N : b = 2 * N
                · rw [hb2N, hγ_eq2N] at hab
                  exact (liftUpper_ne_topSingleton _ hab).elim
                · omega
    have := hstep (r₁ + 1) (r₂ + 1) hr₁_ge hr₁_le hr₂_ge hr₂_le heq
    omega
  have hq_len : 2 ≤ q.length := by
    simp only [SimpleGraph.Walk.length_cons] at hc_len_eq
    omega
  have hc_cyc : (SimpleGraph.Walk.cons hv1 q).IsCycle :=
    isCycle_cons_of_nodup_of_two_le_length hv1 q hq_nodup hq_len
  exact (SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
    ⟨hc_cyc, hc_len⟩).isHamiltonian

/-- Corollary 2.3 (`Cor-2.3`): For $n \ge 1$, the popped Fibonacci-sum set-graph
$G^{F^\backepsilon}_{A^{(n)}}$ is Hamiltonian. -/
theorem poppedFibonacciSumSetGraph_isHamiltonian {n : ℕ} (hn : 1 ≤ n) :
    (fibonacciSumSetGraph n).toSimpleGraph.IsHamiltonian := by
  by_cases hn1 : n = 1
  · subst hn1
    exact SimpleGraph.IsHamiltonian.of_card_eq_one (card_vset_fib 1)
  · have hn2 : 2 ≤ n := by omega
    clear hn1
    induction n, hn2 using Nat.le_induction with
    | base => exact poppedFibonacciSumSetGraph_isHamiltonian_two
    | succ k hk ih => exact poppedFibonacciSumSetGraph_isHamiltonian_succ hk (ih (by omega))

private lemma coloring_fin2_walk_iff_even {V : Type*} {G : SimpleGraph V}
    (C : G.Coloring (Fin 2)) :
    ∀ {u w : V} (q : G.Walk u w), (C u = C w) ↔ Even q.length
  | _, _, SimpleGraph.Walk.nil => by simp
  | u, w, SimpleGraph.Walk.cons (v := v) hadj q => by
    have ih := coloring_fin2_walk_iff_even C q
    have hne : C u ≠ C v := C.valid hadj
    have hu : (C u).1 < 2 := (C u).2
    have hv : (C v).1 < 2 := (C v).2
    have hw : (C w).1 < 2 := (C w).2
    simp only [SimpleGraph.Walk.length_cons, Nat.even_add_one]
    constructor
    · intro heq
      have hne' : C v ≠ C w := fun h ↦ hne (heq.trans h.symm)
      exact fun hev ↦ hne' (ih.mpr hev)
    · intro hnot
      have hne2 : C v ≠ C w := fun h ↦ hnot (ih.mp h)
      ext
      have h1 : (C u).1 ≠ (C v).1 := fun h ↦ hne (Fin.ext h)
      have h2 : (C v).1 ≠ (C w).1 := fun h ↦ hne2 (Fin.ext h)
      omega

/-- Section 3 (`main.tex:390`): For $n \ge 2$, the popped Fibonacci-sum set-graph
$G^{F^\backepsilon}_{A^{(n)}}$ is not $2$-colorable. -/
theorem poppedFibonacciSumSetGraph_not_colorable_two {n : ℕ} (hn : 2 ≤ n) :
    ¬ (fibonacciSumSetGraph n).toSimpleGraph.Colorable 2 := by
  rintro ⟨C⟩
  have hpow4 : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  have hcard : Fintype.card V(fibonacciSumSetGraph n) = 2 ^ n - 1 := card_vset_fib n
  have hnt : Nontrivial V(fibonacciSumSetGraph n) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let v₀ : V(fibonacciSumSetGraph n) :=
    ⟨topFibVertex n (by omega), vertexSet_fibonacciSumSetGraph n ▸ Set.mem_univ _⟩
  obtain ⟨p, hp⟩ :=
    (poppedFibonacciSumSetGraph_isHamiltonian (by omega : 1 ≤ n)).exists_isHamiltonianCycle v₀
  have heven : Even p.length := (coloring_fin2_walk_iff_even C p).mp rfl
  have hlen : p.length = 2 ^ n - 1 := hp.length_eq.trans hcard
  have hpow_succ : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have hn_eq : (n - 1) + 1 = n := by omega
    conv_lhs => rw [← hn_eq, Nat.pow_succ]
    omega
  rw [hlen, hpow_succ] at heven
  obtain ⟨m, hm⟩ := heven
  have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
  omega

end Papers.arxiv_1802_02452
