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
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Popped Fibonacci-Sum Set-Graphs, Proposition 2.9, and Section 3 Invariants

This module formalizes the vertex- and edge-count comparisons, Proposition 2.9 and its
counterexample at $n = 4$ with the general $\binom{2^n - 1}{2}$ upper bound, the $2$-colorability of
the Fibonacci-sum graph $G^F_n$, and the eared clique number identity
$\omega_e(G) = \omega(G^\backepsilon)$ from Mphako-Banda, Kok, and Naduvath (*Some Properties of
Fibonacci-Sum Set-Graphs*, `arXiv:1802.02452v1`).

## Source correspondence

* Section 2 (`main.tex:174`): `card_Icc_le_card_fibVertex`, `card_Icc_eq_card_fibVertex_iff`,
  `fibSumGraphEdgeCount_le_setGraph_edgeCount`, `fibSumGraphEdgeCount_le_popped_edgeCount`,
  `edgeCount_comparison_small`, `setGraph_edgeCount_le_popped_edgeCount_of_le_four`,
  `fibonacciSumSetGraph_edgeCount_eq`, `setGraph_edgeCount_le_fibonacciSumSetGraph_edgeCount`,
  `edgeCount_comparison_eq_iff`.
* Proposition 2.9 (`Prop-2.9`, `main.tex:373-384`): `topVertexNonloopIncidentCount`,
  `topVertexNonloopIncidentCount_eq`, `prop2_9_small_cases`, `prop2_9_counterexample_four`,
  `poppedFibonacciSumSetGraph_edgeCount_le`.
* Section 3 (`main.tex:390`): `fibGreedyColor`, `fibGreedyColor_ne_of_isFib`,
  `fibonacciSumGraph_colorable_two`, `fibonacciSumGraph_chromaticNumber`.
* Section 3 (`main.tex:392`): `earedCliqueNum_eq_cliqueNum`.

## Formalization Notes

Proposition 2.9 (`Prop-2.9`, `main.tex:373-384`) states that
$\varepsilon(G^{F^\backepsilon}_{A^{(n)}}) \le (2^n - 2) + \sum_{u \in N(v_{2^n-1, 1})}
\epsilon(v_{2^n-1, 1}, u)$ for all $n \ge 1$. For $n = 4$, the popped graph has $92$ edges while
the right-hand side equals $14 + 42 = 56$ (`prop2_9_counterexample_four`); the general upper
bound on a simple graph of order $2^n - 1$ is $\binom{2^n - 1}{2}$
(`poppedFibonacciSumSetGraph_edgeCount_le`). See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1802_02452

open Finset Graph

/-- Decidable adjacency for the set-graph $G_{A^{(n)}}$. -/
scoped instance instDecidableRelSetGraphIccAdj (n : ℕ) :
    DecidableRel (setGraph (Finset.Icc 1 n)).Adj := fun _ _ ↦
  decidable_of_iff' _ setGraph_adj

/-- Decidable adjacency for the popped Fibonacci-sum set-graph $G^{F^\backepsilon}_{A^{(n)}}$. -/
scoped instance instDecidableRelPoppedFibSetGraphAdj (n : ℕ) :
    DecidableRel (fibonacciSumSetGraph n).toSimpleGraph.Adj := fun _ _ ↦
  decidable_of_iff' _ poppedFibonacciSumSetGraph_adj_iff

/-! ### Section 2: Vertex and Edge Count Comparisons -/

private lemma nat_lt_two_pow_of_two_le : ∀ n : ℕ, 2 ≤ n → n + 1 < 2 ^ n
  | 0, hn => by omega
  | 1, hn => by omega
  | 2, _ => by decide
  | k + 3, _ => by
    have ih : (k + 2) + 1 < 2 ^ (k + 2) := nat_lt_two_pow_of_two_le (k + 2) (by omega)
    have hpow : 2 ^ (k + 3) = 2 ^ (k + 2) + 2 ^ (k + 2) := by ring
    omega

/-- The order of $G^F_n$ is at most the order of $G_{A^{(n)}}$ and $G^F_{A^{(n)}}$:
$n \le 2^n - 1$. -/
theorem card_Icc_le_card_fibVertex (n : ℕ) :
    Fintype.card (Finset.Icc 1 n) ≤ Fintype.card (FibVertex n) := by
  rw [Fintype.card_coe, Nat.card_Icc, card_fibVertex]
  simp only [add_tsub_cancel_right]
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  omega

/-- For $n \ge 1$, the orders of $G^F_n$ and $G_{A^{(n)}}$ coincide if and only if $n = 1$. -/
theorem card_Icc_eq_card_fibVertex_iff {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (Finset.Icc 1 n) = Fintype.card (FibVertex n) ↔ n = 1 := by
  rw [Fintype.card_coe, Nat.card_Icc, card_fibVertex]
  simp only [add_tsub_cancel_right]
  constructor
  · intro heq
    by_contra hne
    have hlt := nat_lt_two_pow_of_two_le n (by omega)
    omega
  · rintro rfl
    decide

private def singletonFibVertex (n i : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n) : FibVertex n :=
  ⟨{i}, Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨hi1, hin⟩),
    Finset.singleton_nonempty i⟩

private def pairFibVertex (n i j : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n)
    (hj1 : 1 ≤ j) (hjn : j ≤ n) : FibVertex n :=
  ⟨{i, j}, Finset.insert_subset (Finset.mem_Icc.mpr ⟨hi1, hin⟩)
    (Finset.singleton_subset_iff.mpr (Finset.mem_Icc.mpr ⟨hj1, hjn⟩)),
    Finset.insert_nonempty i {j}⟩

/-- Every edge $\{i, j\}$ of $G^F_n$ embeds injectively as the intersecting-subset edge
$\{\{i\}, \{i, j\}\}$ of $G_{A^{(n)}}$, yielding
$\varepsilon(G^F_n) \le \varepsilon(G_{A^{(n)}})$. -/
theorem fibSumGraphEdgeCount_le_setGraph_edgeCount (n : ℕ) :
    fibSumGraphEdgeCount n ≤ (setGraph (Finset.Icc 1 n)).edgeFinset.card := by
  rw [fibSumGraphEdgeCount_def]
  let E_F := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p ↦ p.1 < p.2 ∧ IsFib (p.1 + p.2))
  let f : {p : ℕ × ℕ // p ∈ E_F} → Sym2 (FibVertex n) := fun p ↦
    have hp := Finset.mem_filter.mp p.2
    have hp1 := Finset.mem_Icc.mp (Finset.mem_product.mp hp.1).1
    have hp2 := Finset.mem_Icc.mp (Finset.mem_product.mp hp.1).2
    s(singletonFibVertex n p.1.1 hp1.1 hp1.2,
      pairFibVertex n p.1.1 p.1.2 hp1.1 hp1.2 hp2.1 hp2.2)
  have hmaps : Set.MapsTo f (E_F.attach : Set {p : ℕ × ℕ // p ∈ E_F})
      ((setGraph (Finset.Icc 1 n)).edgeFinset : Set _) := by
    intro p _
    have hp := Finset.mem_filter.mp p.2
    rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset]
    change (setGraph (Finset.Icc 1 n)).Adj _ _
    rw [setGraph_adj]
    refine ⟨?_, ?_⟩
    · intro heq
      have hval : ({p.1.1} : Finset ℕ) = {p.1.1, p.1.2} := congrArg Subtype.val heq
      have hmem : p.1.2 ∈ ({p.1.1} : Finset ℕ) := by
        rw [hval]
        simp
      simp only [Finset.mem_singleton] at hmem
      omega
    · rw [Finset.not_disjoint_iff]
      exact ⟨p.1.1, Finset.mem_singleton_self p.1.1, Finset.mem_insert_self p.1.1 {p.1.2}⟩
  have hinj : Set.InjOn f (E_F.attach : Set {p : ℕ × ℕ // p ∈ E_F}) := by
    intro p₁ _ p₂ _ heq
    have hp₁ := Finset.mem_filter.mp p₁.2
    have hp₂ := Finset.mem_filter.mp p₂.2
    dsimp only [f] at heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨ha, hb⟩ | ⟨ha, _⟩
    · have hp1_eq : p₁.1.1 = p₂.1.1 :=
        Finset.singleton_injective (congrArg Subtype.val ha)
      have hpair : ({p₁.1.1, p₁.1.2} : Finset ℕ) = {p₂.1.1, p₂.1.2} := congrArg Subtype.val hb
      have hmem : p₁.1.2 ∈ ({p₂.1.1, p₂.1.2} : Finset ℕ) := by
        rw [← hpair]
        simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      have hp2_eq : p₁.1.2 = p₂.1.2 := by omega
      exact Subtype.ext (Prod.ext hp1_eq hp2_eq)
    · exfalso
      have hcard := congrArg (fun S : FibVertex n ↦ S.1.card) ha
      simp only [singletonFibVertex, pairFibVertex, Finset.card_singleton] at hcard
      rw [Finset.card_pair (by omega)] at hcard
      omega
  calc
    E_F.card = E_F.attach.card := (Finset.card_attach).symm
    _ ≤ (setGraph (Finset.Icc 1 n)).edgeFinset.card := Finset.card_le_card_of_injOn f hmaps hinj

/-- Every edge $\{i, j\}$ of $G^F_n$ embeds injectively as the singleton edge $\{\{i\}, \{j\}\}$
in the popped Fibonacci-sum set-graph $G^{F^\backepsilon}_{A^{(n)}}$. -/
theorem fibSumGraphEdgeCount_le_popped_edgeCount (n : ℕ) :
    fibSumGraphEdgeCount n ≤ (fibonacciSumSetGraph n).toSimpleGraph.edgeFinset.card := by
  rw [fibSumGraphEdgeCount_def]
  let E_F := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p ↦ p.1 < p.2 ∧ IsFib (p.1 + p.2))
  let f : {p : ℕ × ℕ // p ∈ E_F} → Sym2 V(fibonacciSumSetGraph n) := fun p ↦
    have hp := Finset.mem_filter.mp p.2
    have hp1 := Finset.mem_Icc.mp (Finset.mem_product.mp hp.1).1
    have hp2 := Finset.mem_Icc.mp (Finset.mem_product.mp hp.1).2
    s(⟨singletonFibVertex n p.1.1 hp1.1 hp1.2,
        by rw [vertexSet_fibonacciSumSetGraph]; exact Set.mem_univ _⟩,
      ⟨singletonFibVertex n p.1.2 hp2.1 hp2.2,
        by rw [vertexSet_fibonacciSumSetGraph]; exact Set.mem_univ _⟩)
  have hmaps : Set.MapsTo f (E_F.attach : Set {p : ℕ × ℕ // p ∈ E_F})
      ((fibonacciSumSetGraph n).toSimpleGraph.edgeFinset : Set _) := by
    intro p _
    have hp := Finset.mem_filter.mp p.2
    rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset]
    change (fibonacciSumSetGraph n).toSimpleGraph.Adj _ _
    rw [poppedFibonacciSumSetGraph_adj_iff]
    refine ⟨?_, p.1.1, Finset.mem_singleton_self p.1.1, p.1.2, Finset.mem_singleton_self p.1.2,
      by omega, hp.2.2⟩
    intro heq
    have hval : ({p.1.1} : Finset ℕ) = {p.1.2} :=
      congrArg (fun x : V(fibonacciSumSetGraph n) ↦ x.1.1) heq
    have h12 : p.1.1 = p.1.2 := Finset.singleton_injective hval
    omega
  have hinj : Set.InjOn f (E_F.attach : Set {p : ℕ × ℕ // p ∈ E_F}) := by
    intro p₁ _ p₂ _ heq
    have hp₁ := Finset.mem_filter.mp p₁.2
    have hp₂ := Finset.mem_filter.mp p₂.2
    dsimp only [f] at heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hp1_eq : p₁.1.1 = p₂.1.1 :=
        Finset.singleton_injective (congrArg (fun x : V(fibonacciSumSetGraph n) ↦ x.1.1) ha)
      have hp2_eq : p₁.1.2 = p₂.1.2 :=
        Finset.singleton_injective (congrArg (fun x : V(fibonacciSumSetGraph n) ↦ x.1.1) hb)
      exact Subtype.ext (Prod.ext hp1_eq hp2_eq)
    · exfalso
      have hp1_eq : p₁.1.1 = p₂.1.2 :=
        Finset.singleton_injective (congrArg (fun x : V(fibonacciSumSetGraph n) ↦ x.1.1) ha)
      have hp2_eq : p₁.1.2 = p₂.1.1 :=
        Finset.singleton_injective (congrArg (fun x : V(fibonacciSumSetGraph n) ↦ x.1.1) hb)
      omega
  calc
    E_F.card = E_F.attach.card := (Finset.card_attach).symm
    _ ≤ (fibonacciSumSetGraph n).toSimpleGraph.edgeFinset.card :=
      Finset.card_le_card_of_injOn f hmaps hinj

private lemma two_mul_card_edgeFinset_eq_sum_card_filter {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (P : V → V → Bool)
    (hP : ∀ u v : V, G.Adj u v ↔ P u v = true) :
    2 * G.edgeFinset.card =
      ∑ u : V, (Finset.univ.filter (fun v : V ↦ P u v)).card := by
  classical
  let S := (Finset.univ ×ˢ Finset.univ : Finset (V × V)).filter (fun p ↦ P p.1 p.2)
  have hprod : S.card = ∑ u : V, (Finset.univ.filter (fun v : V ↦ P u v)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.card_filter]
  rw [← hprod]
  have hmaps : Set.MapsTo (fun p : V × V ↦ s(p.1, p.2)) (S : Set (V × V))
      (G.edgeFinset : Set (Sym2 V)) := by
    intro p hp
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and] at hp
    simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, hP] using hp
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ e ∈ G.edgeFinset,
      (S.filter (fun p : V × V ↦ s(p.1, p.2) = e)).card = 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      have huv : u ≠ v := G.ne_of_adj he
      have heq_set : S.filter (fun p : V × V ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext p
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Sym2.eq_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨(hP u v).mp he, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨(hP v u).mp he.symm, Or.inr ⟨rfl, rfl⟩⟩
      rw [heq_set, Finset.card_pair]
      intro hpair
      exact huv (Prod.mk.inj hpair).1
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

private def isFibSmall (m : ℕ) : Bool :=
  m == 1 || m == 2 || m == 3 || m == 5 || m == 8

private lemma isFib_iff_isFibSmall {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ 8) :
    IsFib m ↔ isFibSmall m = true := by
  rw [isFib_iff]
  simp only [isFibSmall, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨k, rfl⟩
    rcases k with _ | _ | _ | _ | _ | _ | _ | k
    · simp at hm1
    · exact Or.inl (Or.inl (Or.inl (Or.inl (by decide))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (by decide))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (by decide))))
    · exact Or.inl (Or.inl (Or.inr (by decide)))
    · exact Or.inl (Or.inr (by decide))
    · exact Or.inr (by decide)
    · exfalso
      have hk7 : k + 1 + 1 + 1 + 1 + 1 + 1 + 1 = k + 7 := by omega
      rw [hk7] at hm
      have h7 : Nat.fib 7 = 13 := by decide
      have hmono : Nat.fib 7 ≤ Nat.fib (k + 7) := Nat.fib_mono (by omega)
      omega
  · rintro ((((rfl | rfl) | rfl) | rfl) | rfl)
    · exact ⟨1, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨5, by decide⟩
    · exact ⟨6, by decide⟩

private def maskToFinset (n m : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun i ↦ m.testBit (i - 1))

private lemma maskToFinset_subset (n m : ℕ) : maskToFinset n m ⊆ Finset.Icc 1 n :=
  Finset.filter_subset _ _

private lemma maskToFinset_nonempty {n m : ℕ} (hm0 : 0 < m) (hmn : m < 2 ^ n) :
    (maskToFinset n m).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hzero : m = 0 := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.zero_testBit]
    by_cases hk : k < n
    · have hmem : k + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hnot : k + 1 ∉ maskToFinset n m := by rw [hemp]; simp
      simp only [maskToFinset, Finset.mem_filter, hmem, true_and] at hnot
      cases htb : m.testBit k
      · rfl
      · exfalso
        apply hnot
        simpa using htb
    · have hpow : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : n ≤ k)
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hmn hpow)
  omega

private lemma maskToFinset_injOn (n : ℕ) :
    Set.InjOn (maskToFinset n) (Finset.Ioo 0 (2 ^ n) : Set ℕ) := by
  intro m₁ hm₁ m₂ hm₂ heq
  simp only [Finset.mem_coe, Finset.mem_Ioo] at hm₁ hm₂
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · have hmem : k + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hiff : k + 1 ∈ maskToFinset n m₁ ↔ k + 1 ∈ maskToFinset n m₂ := by rw [heq]
    simp only [maskToFinset, Finset.mem_filter, hmem, true_and] at hiff
    cases h1 : m₁.testBit k <;> cases h2 : m₂.testBit k <;> simp_all
  · have hpow : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : n ≤ k)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm₁.2 hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm₂.2 hpow)]

private def maskToFibVertex (n : ℕ) (x : {m : ℕ // m ∈ Finset.Ioo 0 (2 ^ n)}) : FibVertex n :=
  ⟨maskToFinset n x.1, maskToFinset_subset n x.1,
    maskToFinset_nonempty (Finset.mem_Ioo.mp x.2).1 (Finset.mem_Ioo.mp x.2).2⟩

private lemma maskToFibVertex_injective (n : ℕ) : Function.Injective (maskToFibVertex n) := by
  intro x₁ x₂ heq
  apply Subtype.ext
  exact maskToFinset_injOn n x₁.2 x₂.2 (congrArg Subtype.val heq)

private lemma image_maskToFibVertex_eq_univ (n : ℕ) :
    (Finset.Ioo 0 (2 ^ n)).attach.image (maskToFibVertex n) = Finset.univ := by
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_image_of_injective _ (maskToFibVertex_injective n), Finset.card_attach,
    Nat.card_Ioo, Finset.card_univ, card_fibVertex]
  have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

private def setGraphAdjBool {n : ℕ} (U W : FibVertex n) : Bool :=
  decide (U ≠ W) && !Disjoint U.1 W.1

private def poppedAdjBoolSmall {n : ℕ} (U W : FibVertex n) : Bool :=
  decide (U ≠ W) && decide (∃ i ∈ U.1, ∃ j ∈ W.1, i ≠ j ∧ isFibSmall (i + j) = true)

private lemma setGraph_adj_iff_bool {n : ℕ} (U W : FibVertex n) :
    (setGraph (Finset.Icc 1 n)).Adj U W ↔ setGraphAdjBool U W = true := by
  simp [setGraph_adj, setGraphAdjBool]

private lemma popped_adj_iff_bool_small {n : ℕ} (hn : n ≤ 4) (U W : V(fibonacciSumSetGraph n)) :
    (fibonacciSumSetGraph n).toSimpleGraph.Adj U W ↔ poppedAdjBoolSmall U.1 W.1 = true := by
  rw [poppedFibonacciSumSetGraph_adj_iff]
  simp only [poppedAdjBoolSmall, Bool.and_eq_true, decide_eq_true_eq, ne_eq, Subtype.ext_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨i, hi, j, hj, hne, hfib⟩
    have hi_bounds := Finset.mem_Icc.mp (U.1.2.1 hi)
    have hj_bounds := Finset.mem_Icc.mp (W.1.2.1 hj)
    exact ⟨i, hi, j, hj, hne, (isFib_iff_isFibSmall (by omega) (by omega)).mp hfib⟩
  · rintro ⟨i, hi, j, hj, hne, hfib⟩
    have hi_bounds := Finset.mem_Icc.mp (U.1.2.1 hi)
    have hj_bounds := Finset.mem_Icc.mp (W.1.2.1 hj)
    exact ⟨i, hi, j, hj, hne, (isFib_iff_isFibSmall (by omega) (by omega)).mpr hfib⟩

private def setGraphMaskDoubleCount (n : ℕ) : ℕ :=
  ∑ m₁ ∈ Finset.Ioo 0 (2 ^ n),
    ((Finset.Ioo 0 (2 ^ n)).filter
      (fun m₂ ↦ decide (m₁ ≠ m₂) &&
        decide (∃ i ∈ Finset.Icc 1 n, m₁.testBit (i - 1) ∧ m₂.testBit (i - 1)))).card

private def poppedMaskDoubleCountSmall (n : ℕ) : ℕ :=
  ∑ m₁ ∈ Finset.Ioo 0 (2 ^ n),
    ((Finset.Ioo 0 (2 ^ n)).filter
      (fun m₂ ↦ decide (m₁ ≠ m₂) &&
        decide (∃ i ∈ Finset.Icc 1 n, ∃ j ∈ Finset.Icc 1 n,
          m₁.testBit (i - 1) ∧ m₂.testBit (j - 1) ∧ i ≠ j ∧ isFibSmall (i + j) = true))).card

private lemma sum_univ_fibVertex_eq_sum_Ioo {n : ℕ} {f : FibVertex n → ℕ} :
    ∑ U : FibVertex n, f U = ∑ m ∈ Finset.Ioo 0 (2 ^ n),
      if h : m ∈ Finset.Ioo 0 (2 ^ n) then f (maskToFibVertex n ⟨m, h⟩) else 0 := by
  have huniv : (Finset.univ : Finset (FibVertex n)) =
      (Finset.Ioo 0 (2 ^ n)).attach.image (maskToFibVertex n) :=
    (image_maskToFibVertex_eq_univ n).symm
  rw [huniv, Finset.sum_image (fun x₁ _ x₂ _ h ↦ maskToFibVertex_injective n h)]
  rw [← Finset.sum_attach (Finset.Ioo 0 (2 ^ n))
    (fun m ↦ if h : m ∈ Finset.Ioo 0 (2 ^ n) then f (maskToFibVertex n ⟨m, h⟩) else 0)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [x.2]

private lemma two_mul_setGraph_edgeCount (n : ℕ) :
    2 * (setGraph (Finset.Icc 1 n)).edgeFinset.card = setGraphMaskDoubleCount n := by
  classical
  rw [two_mul_card_edgeFinset_eq_sum_card_filter (setGraph (Finset.Icc 1 n)) setGraphAdjBool
    setGraph_adj_iff_bool, sum_univ_fibVertex_eq_sum_Ioo]
  simp only [setGraphMaskDoubleCount]
  refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
  simp only [hm₁, ↓reduceDIte]
  refine (Finset.card_bij (fun m₂ hm₂ ↦ maskToFibVertex n ⟨m₂, (Finset.mem_filter.mp hm₂).1⟩)
    ?_ ?_ ?_).symm
  · intro m₂ hm₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← setGraph_adj_iff_bool,
      setGraph_adj, Bool.and_eq_true, decide_eq_true_eq] at hm₂ ⊢
    refine ⟨fun heq ↦ hm₂.2.1 (maskToFinset_injOn n hm₁ hm₂.1 (congrArg Subtype.val heq)), ?_⟩
    rw [Finset.not_disjoint_iff]
    obtain ⟨i, hi, h1, h2⟩ := hm₂.2.2
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, h1⟩, Finset.mem_filter.mpr ⟨hi, h2⟩⟩
  · intro m₂ _ m₃ _ heq
    exact congrArg Subtype.val (maskToFibVertex_injective n heq)
  · intro W hW
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← setGraph_adj_iff_bool,
      setGraph_adj, Finset.not_disjoint_iff] at hW
    have hW_mem : W ∈ (Finset.Ioo 0 (2 ^ n)).attach.image (maskToFibVertex n) := by
      rw [image_maskToFibVertex_eq_univ]; exact Finset.mem_univ _
    obtain ⟨x₂, _, hx2⟩ := Finset.mem_image.mp hW_mem
    refine ⟨x₂.1, ?_, hx2⟩
    simp only [Finset.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨x₂.2, fun heq ↦ hW.1 (by rw [← hx2]; congr 1; exact Subtype.ext heq), ?_⟩
    obtain ⟨i, hi1, hi2⟩ := hW.2
    dsimp only [maskToFibVertex, maskToFinset] at hi1
    rw [Finset.mem_filter] at hi1
    rw [← hx2] at hi2
    dsimp only [maskToFibVertex, maskToFinset] at hi2
    rw [Finset.mem_filter] at hi2
    exact ⟨i, hi1.1, hi1.2, hi2.2⟩

private lemma two_mul_popped_edgeCount_small {n : ℕ} (hn : n ≤ 4) :
    2 * (fibonacciSumSetGraph n).toSimpleGraph.edgeFinset.card = poppedMaskDoubleCountSmall n := by
  rw [two_mul_card_edgeFinset_eq_sum_card_filter _ (fun U W ↦ poppedAdjBoolSmall U.1 W.1)
    (popped_adj_iff_bool_small hn)]
  have heq_sum : ∑ U : V(fibonacciSumSetGraph n),
      (Finset.univ.filter (fun W : V(fibonacciSumSetGraph n) ↦ poppedAdjBoolSmall U.1 W.1)).card =
      ∑ U : FibVertex n,
        (Finset.univ.filter (fun W : FibVertex n ↦ poppedAdjBoolSmall U W)).card := by
    refine Finset.sum_bij (fun U _ ↦ U.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun U _ ↦ ⟨⟨U, by rw [vertexSet_fibonacciSumSetGraph]; exact Set.mem_univ _⟩,
        Finset.mem_univ _, rfl⟩)
      fun U _ ↦ ?_
    refine Finset.card_bij (fun W _ ↦ W.1)
      (fun W hW ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW ⊢
        exact hW)
      (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    intro W hW
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW
    exact ⟨⟨W, by rw [vertexSet_fibonacciSumSetGraph]; exact Set.mem_univ _⟩,
      by simp [hW], rfl⟩
  rw [heq_sum, sum_univ_fibVertex_eq_sum_Ioo]
  simp only [poppedMaskDoubleCountSmall]
  refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
  simp only [hm₁, ↓reduceDIte]
  refine (Finset.card_bij (fun m₂ hm₂ ↦ maskToFibVertex n ⟨m₂, (Finset.mem_filter.mp hm₂).1⟩)
    ?_ ?_ ?_).symm
  · intro m₂ hm₂
    simp only [Finset.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Finset.mem_univ,
      true_and] at hm₂ ⊢
    let U₁ : V(fibonacciSumSetGraph n) :=
      ⟨maskToFibVertex n ⟨m₁, hm₁⟩, by rw [vertexSet_fibonacciSumSetGraph]; exact Set.mem_univ _⟩
    let U₂ : V(fibonacciSumSetGraph n) :=
      ⟨maskToFibVertex n ⟨m₂, hm₂.1⟩, by rw [vertexSet_fibonacciSumSetGraph]; exact Set.mem_univ _⟩
    change poppedAdjBoolSmall U₁.1 U₂.1 = true
    rw [← popped_adj_iff_bool_small hn U₁ U₂, poppedFibonacciSumSetGraph_adj_iff]
    refine ⟨fun heq ↦ hm₂.2.1 (maskToFinset_injOn n hm₁ hm₂.1
      (congrArg (fun x : V(fibonacciSumSetGraph n) ↦ x.1.1) heq)), ?_⟩
    obtain ⟨i, hi, j, hj, h1, h2, hne, hfib⟩ := hm₂.2.2
    have hi_bounds := Finset.mem_Icc.mp hi
    have hj_bounds := Finset.mem_Icc.mp hj
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, h1⟩, j, Finset.mem_filter.mpr ⟨hj, h2⟩, hne,
      (isFib_iff_isFibSmall (by omega) (by omega)).mpr hfib⟩
  · intro m₂ _ m₃ _ heq
    exact congrArg Subtype.val (maskToFibVertex_injective n heq)
  · intro W hW
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW
    let U₁ : V(fibonacciSumSetGraph n) :=
      ⟨maskToFibVertex n ⟨m₁, hm₁⟩, by rw [vertexSet_fibonacciSumSetGraph]; exact Set.mem_univ _⟩
    let U₂ : V(fibonacciSumSetGraph n) :=
      ⟨W, by rw [vertexSet_fibonacciSumSetGraph]; exact Set.mem_univ _⟩
    have hadj : (fibonacciSumSetGraph n).toSimpleGraph.Adj U₁ U₂ :=
      (popped_adj_iff_bool_small hn U₁ U₂).mpr hW
    rw [poppedFibonacciSumSetGraph_adj_iff] at hadj
    have hW_mem : W ∈ (Finset.Ioo 0 (2 ^ n)).attach.image (maskToFibVertex n) := by
      rw [image_maskToFibVertex_eq_univ]; exact Finset.mem_univ _
    obtain ⟨x₂, _, hx2⟩ := Finset.mem_image.mp hW_mem
    refine ⟨x₂.1, ?_, hx2⟩
    simp only [Finset.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨x₂.2, fun heq ↦ hadj.1 (Subtype.ext (by
      dsimp only [U₁, U₂]; rw [← hx2]; congr 1; exact Subtype.ext heq)), ?_⟩
    obtain ⟨i, hi, j, hj, hne, hfib⟩ := hadj.2
    dsimp only [U₁, maskToFibVertex, maskToFinset] at hi
    rw [Finset.mem_filter] at hi
    dsimp only [U₂] at hj
    rw [← hx2] at hj
    dsimp only [maskToFibVertex, maskToFinset] at hj
    rw [Finset.mem_filter] at hj
    have hi_bounds := Finset.mem_Icc.mp hi.1
    have hj_bounds := Finset.mem_Icc.mp hj.1
    exact ⟨i, hi.1, j, hj.1, hi.2, hj.2, hne,
      (isFib_iff_isFibSmall (by omega) (by omega)).mp hfib⟩

/-- Exact edge counts of $G^F_n$, $G_{A^{(n)}}$, and $G^{F^\backepsilon}_{A^{(n)}}$ for
$n = 1, 2, 3$ (`main.tex:174`), confirming equality throughout at $n = 1$ ($0 = 0 = 0$) and
strict inequalities $1 < 2 < 3$ at $n = 2$ and $2 < 15 < 18$ at $n = 3$. -/
theorem edgeCount_comparison_small :
    fibSumGraphEdgeCount 1 = 0 ∧
    (setGraph (Finset.Icc 1 1)).edgeFinset.card = 0 ∧
    (fibonacciSumSetGraph 1).toSimpleGraph.edgeFinset.card = 0 ∧
    fibSumGraphEdgeCount 2 = 1 ∧
    (setGraph (Finset.Icc 1 2)).edgeFinset.card = 2 ∧
    (fibonacciSumSetGraph 2).toSimpleGraph.edgeFinset.card = 3 ∧
    fibSumGraphEdgeCount 3 = 2 ∧
    (setGraph (Finset.Icc 1 3)).edgeFinset.card = 15 ∧
    (fibonacciSumSetGraph 3).toSimpleGraph.edgeFinset.card = 18 := by
  have hf1 : fibSumGraphEdgeCount 1 = 0 := by rw [fibSumGraphEdgeCount_def]; decide
  have hf2 : fibSumGraphEdgeCount 2 = 1 := by rw [fibSumGraphEdgeCount_def]; decide
  have hf3 : fibSumGraphEdgeCount 3 = 2 := by rw [fibSumGraphEdgeCount_def]; decide
  have hs1 := two_mul_setGraph_edgeCount 1
  have hs2 := two_mul_setGraph_edgeCount 2
  have hs3 := two_mul_setGraph_edgeCount 3
  have hp1 := two_mul_popped_edgeCount_small (by omega : 1 ≤ 4)
  have hp2 := two_mul_popped_edgeCount_small (by omega : 2 ≤ 4)
  have hp3 := two_mul_popped_edgeCount_small (by omega : 3 ≤ 4)
  have hsd1 : setGraphMaskDoubleCount 1 = 0 := by decide
  have hsd2 : setGraphMaskDoubleCount 2 = 4 := by decide
  have hsd3 : setGraphMaskDoubleCount 3 = 30 := by decide
  have hpd1 : poppedMaskDoubleCountSmall 1 = 0 := by decide
  have hpd2 : poppedMaskDoubleCountSmall 2 = 6 := by decide
  have hpd3 : poppedMaskDoubleCountSmall 3 = 36 := by decide
  omega

/-- For $n \le 4$, $\varepsilon(G_{A^{(n)}}) \le \varepsilon(G^{F^\backepsilon}_{A^{(n)}})$
($0 \le 0$, $0 \le 0$, $2 \le 3$, $15 \le 18$, $80 \le 92$). -/
theorem setGraph_edgeCount_le_popped_edgeCount_of_le_four {n : ℕ} (hn : n ≤ 4) :
    (setGraph (Finset.Icc 1 n)).edgeFinset.card ≤
      (fibonacciSumSetGraph n).toSimpleGraph.edgeFinset.card := by
  have hs := two_mul_setGraph_edgeCount n
  have hp := two_mul_popped_edgeCount_small hn
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) with rfl | rfl | rfl | rfl | rfl
  · have hsd : setGraphMaskDoubleCount 0 = 0 := by decide
    have hpd : poppedMaskDoubleCountSmall 0 = 0 := by decide
    omega
  · have hsd : setGraphMaskDoubleCount 1 = 0 := by decide
    have hpd : poppedMaskDoubleCountSmall 1 = 0 := by decide
    omega
  · have hsd : setGraphMaskDoubleCount 2 = 4 := by decide
    have hpd : poppedMaskDoubleCountSmall 2 = 6 := by decide
    omega
  · have hsd : setGraphMaskDoubleCount 3 = 30 := by decide
    have hpd : poppedMaskDoubleCountSmall 3 = 36 := by decide
    omega
  · have hsd : setGraphMaskDoubleCount 4 = 160 := by decide
    have hpd : poppedMaskDoubleCountSmall 4 = 184 := by decide
    omega

private lemma card_powerset_mem {n j : ℕ} (hj : j ∈ Finset.Icc 1 n) :
    ((Finset.Icc 1 n).powerset.filter (fun S ↦ j ∈ S)).card = 2 ^ (n - 1) := by
  have hbij : ((Finset.Icc 1 n).powerset.filter (fun S ↦ j ∈ S)).card =
      ((Finset.Icc 1 n).erase j).powerset.card := by
    refine (Finset.card_bij (fun S _ ↦ S.erase j) ?_ ?_ ?_).symm.symm
    · intro S hS
      rw [Finset.mem_powerset]
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      exact Finset.erase_subset_erase j hS.1
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [Finset.mem_filter] at hS₁ hS₂
      have h1 : insert j (S₁.erase j) = S₁ := Finset.insert_erase hS₁.2
      have h2 : insert j (S₂.erase j) = S₂ := Finset.insert_erase hS₂.2
      rw [← h1, ← h2, heq]
    · intro T hT
      rw [Finset.mem_powerset, Finset.subset_erase] at hT
      refine ⟨insert j T, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hj hT.1),
         Finset.mem_insert_self j T⟩, Finset.erase_insert hT.2⟩
  rw [hbij, Finset.card_powerset, Finset.card_erase_of_mem hj, Nat.card_Icc]
  congr 1

/-- Exact multigraph edge count of $G^F_{A^{(n)}}$ (`main.tex:174`): for $n \ge 1$,
$\varepsilon(G^F_{A^{(n)}}) = \varepsilon(G^F_n) \cdot 4^{n-1}$. -/
theorem fibonacciSumSetGraph_edgeCount_eq {n : ℕ} (hn : 1 ≤ n) :
    E(fibonacciSumSetGraph n).ncard = fibSumGraphEdgeCount n * 4 ^ (n - 1) := by
  classical
  let P := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p ↦ p.1 < p.2 ∧ IsFib (p.1 + p.2))
  let Sub (j : ℕ) := (Finset.Icc 1 n).powerset.filter (fun S ↦ j ∈ S)
  let T := P.biUnion (fun p ↦ (Sub p.1 ×ˢ Sub p.2).image (fun UW ↦ (p, UW)))
  let φ : (ℕ × ℕ) × (Finset ℕ × Finset ℕ) → FibSetEdge n := fun x ↦
    if h : (x.2.1 ⊆ Finset.Icc 1 n ∧ x.2.1.Nonempty) ∧
        (x.2.2 ⊆ Finset.Icc 1 n ∧ x.2.2.Nonempty) then
      s((⟨x.2.1, h.1⟩, x.1.1), (⟨x.2.2, h.2⟩, x.1.2))
    else
      s((topFibVertex n hn, 1), (topFibVertex n hn, 1))
  have hset : E(fibonacciSumSetGraph n) = ((T.image φ : Finset (FibSetEdge n)) : Set _) := by
    ext e
    simp only [Finset.mem_coe, Finset.mem_image, T, Finset.mem_biUnion, P, Sub,
      Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
    constructor
    · intro he
      obtain ⟨U, W, hlink⟩ := Graph.exists_isLink_of_mem_edgeSet he
      rw [fibonacciSumSetGraph_isLink] at hlink
      obtain ⟨i, j, hiU, hjW, hne, hfib, rfl⟩ := hlink
      rcases lt_or_gt_of_ne hne with hij | hji
      · refine ⟨((i, j), (U.1, W.1)), ⟨(i, j), ⟨⟨U.2.1 hiU, W.2.1 hjW⟩, hij, hfib⟩,
          (U.1, W.1), ⟨⟨U.2.1, hiU⟩, ⟨W.2.1, hjW⟩⟩, rfl⟩, ?_⟩
        dsimp only [φ]
        exact dite_eq_left_of_eq_true (eq_true ⟨U.2, W.2⟩)
      · refine ⟨((j, i), (W.1, U.1)), ⟨(j, i), ⟨⟨W.2.1 hjW, U.2.1 hiU⟩, hji,
          by rwa [Nat.add_comm]⟩, (W.1, U.1), ⟨⟨W.2.1, hjW⟩, ⟨U.2.1, hiU⟩⟩, rfl⟩, ?_⟩
        dsimp only [φ]
        rw [dite_eq_left_of_eq_true (eq_true ⟨W.2, U.2⟩), Sym2.eq_swap]
    · rintro ⟨_, ⟨p, hp, ⟨S₁, S₂⟩, hUW, rfl⟩, rfl⟩
      have hS₁ : S₁ ⊆ Finset.Icc 1 n ∧ S₁.Nonempty := ⟨hUW.1.1, ⟨p.1, hUW.1.2⟩⟩
      have hS₂ : S₂ ⊆ Finset.Icc 1 n ∧ S₂.Nonempty := ⟨hUW.2.1, ⟨p.2, hUW.2.2⟩⟩
      dsimp only [φ]
      rw [dite_eq_left_of_eq_true (eq_true ⟨hS₁, hS₂⟩), Graph.edgeSet_eq_setOfPred_exists_isLink]
      refine ⟨⟨S₁, hS₁⟩, ⟨S₂, hS₂⟩, ?_⟩
      rw [fibonacciSumSetGraph_isLink]
      exact ⟨p.1, p.2, hUW.1.2, hUW.2.2, Nat.ne_of_lt hp.2.1, hp.2.2, rfl⟩
  rw [hset, Set.ncard_coe_finset]
  have hinj : Set.InjOn φ (T : Set ((ℕ × ℕ) × (Finset ℕ × Finset ℕ))) := by
    rintro ⟨p₁, UW₁⟩ h₁ ⟨p₂, UW₂⟩ h₂ heq
    simp only [T, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image, P, Sub,
      Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at h₁ h₂
    obtain ⟨q₁, hq1, UW₁', hUW1, heq1⟩ := h₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq1
    obtain ⟨q₂, hq2, UW₂', hUW2, heq2⟩ := h₂
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq2
    have hb1 : (UW₁'.1 ⊆ Finset.Icc 1 n ∧ UW₁'.1.Nonempty) ∧
        (UW₁'.2 ⊆ Finset.Icc 1 n ∧ UW₁'.2.Nonempty) :=
      ⟨⟨hUW1.1.1, ⟨q₁.1, hUW1.1.2⟩⟩, ⟨hUW1.2.1, ⟨q₁.2, hUW1.2.2⟩⟩⟩
    have hb2 : (UW₂'.1 ⊆ Finset.Icc 1 n ∧ UW₂'.1.Nonempty) ∧
        (UW₂'.2 ⊆ Finset.Icc 1 n ∧ UW₂'.2.Nonempty) :=
      ⟨⟨hUW2.1.1, ⟨q₂.1, hUW2.1.2⟩⟩, ⟨hUW2.2.1, ⟨q₂.2, hUW2.2.2⟩⟩⟩
    dsimp only [φ] at heq
    rw [dite_eq_left_of_eq_true (eq_true hb1),
      dite_eq_left_of_eq_true (eq_true hb2), Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hp_eq : q₁ = q₂ := Prod.ext (Prod.mk.inj h1).2 (Prod.mk.inj h2).2
      have hU_eq : UW₁'.1 = UW₂'.1 := congrArg Subtype.val (Prod.mk.inj h1).1
      have hW_eq : UW₁'.2 = UW₂'.2 := congrArg Subtype.val (Prod.mk.inj h2).1
      exact Prod.ext hp_eq (Prod.ext hU_eq hW_eq)
    · exfalso
      have hi12 : q₁.1 = q₂.2 := (Prod.mk.inj h1).2
      have hj12 : q₁.2 = q₂.1 := (Prod.mk.inj h2).2
      omega
  rw [Finset.card_image_of_injOn hinj, Finset.card_biUnion]
  · have hterm : ∀ p ∈ P, ((Sub p.1 ×ˢ Sub p.2).image (fun UW ↦ (p, UW))).card =
        4 ^ (n - 1) := by
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_product] at hp
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
        Finset.card_product, card_powerset_mem hp.1.1, card_powerset_mem hp.1.2]
      have h4 : (2 : ℕ) ^ (n - 1) * 2 ^ (n - 1) = 4 ^ (n - 1) := by
        rw [← mul_pow]
        norm_num
      exact h4
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, fibSumGraphEdgeCount_def]
  · intro p₁ _ p₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_image] at hx1 hx2
    obtain ⟨_, _, rfl⟩ := hx1
    obtain ⟨_, _, heq⟩ := hx2
    exact hne (Prod.mk.inj heq).1.symm

private lemma fibSumGraphEdgeCount_mono {m n : ℕ} (hmn : m ≤ n) :
    fibSumGraphEdgeCount m ≤ fibSumGraphEdgeCount n := by
  rw [fibSumGraphEdgeCount_def, fibSumGraphEdgeCount_def]
  refine Finset.card_le_card ?_
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
  exact ⟨⟨⟨hp.1.1.1, hp.1.1.2.trans hmn⟩, ⟨hp.1.2.1, hp.1.2.2.trans hmn⟩⟩, hp.2⟩

/-- For every $n \in \mathbb{N}$, $\varepsilon(G_{A^{(n)}}) \le \varepsilon(G^F_{A^{(n)}})$,
with strict inequality for all $n \ge 2$ (`main.tex:174`). -/
theorem setGraph_edgeCount_le_fibonacciSumSetGraph_edgeCount (n : ℕ) :
    (setGraph (Finset.Icc 1 n)).edgeFinset.card ≤ E(fibonacciSumSetGraph n).ncard := by
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | rfl | hn3
  · have hle : (setGraph (Finset.Icc 1 0)).edgeFinset.card ≤
        (Fintype.card {S : Finset ℕ // S ⊆ Finset.Icc 1 0 ∧ S.Nonempty}).choose 2 :=
      SimpleGraph.card_edgeFinset_le_card_choose_two
    have hcard : Fintype.card {S : Finset ℕ // S ⊆ Finset.Icc 1 0 ∧ S.Nonempty} = 2 ^ 0 - 1 :=
      card_fibVertex 0
    have h0 : (2 ^ 0 - 1).choose 2 = 0 := by decide
    rw [hcard, h0] at hle
    omega
  · have hcomp := edgeCount_comparison_small
    omega
  · have hcomp := edgeCount_comparison_small
    rw [fibonacciSumSetGraph_edgeCount_eq (n := 2) (by omega)]
    omega
  · have hle_choose : (setGraph (Finset.Icc 1 n)).edgeFinset.card ≤ (2 ^ n - 1).choose 2 := by
      have hcard : Fintype.card {S : Finset ℕ // S ⊆ Finset.Icc 1 n ∧ S.Nonempty} = 2 ^ n - 1 :=
        card_fibVertex n
      exact SimpleGraph.card_edgeFinset_le_card_choose_two.trans (by rw [hcard])
    have hpow_split : 2 ^ n = 2 * 2 ^ (n - 1) := by
      have hn_eq : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn_eq, pow_succ']
    have h4_eq : 4 ^ (n - 1) = 2 ^ (n - 1) * 2 ^ (n - 1) := by
      rw [← mul_pow]
      norm_num
    have hchoose_lt : (2 ^ n - 1).choose 2 < 2 * 4 ^ (n - 1) := by
      rw [Nat.choose_two_right, h4_eq]
      have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
      have hm1 : 2 ^ n - 1 < 2 * 2 ^ (n - 1) := by omega
      have hm2 : 2 ^ n - 1 - 1 < 2 * 2 ^ (n - 1) := by omega
      have hmul : (2 ^ n - 1) * (2 ^ n - 1 - 1) < 2 * (2 * (2 ^ (n - 1) * 2 ^ (n - 1))) := by
        calc
          (2 ^ n - 1) * (2 ^ n - 1 - 1)
              < (2 * 2 ^ (n - 1)) * (2 * 2 ^ (n - 1)) := Nat.mul_lt_mul'' hm1 hm2
          _ = 2 * (2 * (2 ^ (n - 1) * 2 ^ (n - 1))) := by ring
      exact Nat.div_lt_of_lt_mul hmul
    have hf3 : fibSumGraphEdgeCount 3 = 2 := edgeCount_comparison_small.2.2.2.2.2.2.1
    have hmono : 2 ≤ fibSumGraphEdgeCount n := hf3 ▸ fibSumGraphEdgeCount_mono hn3
    have hrhs : 2 * 4 ^ (n - 1) ≤ E(fibonacciSumSetGraph n).ncard := by
      rw [fibonacciSumSetGraph_edgeCount_eq (by omega)]
      exact Nat.mul_le_mul_right _ hmono
    omega

/-- For $n \ge 1$, the edge counts $\varepsilon(G^F_n) \le \varepsilon(G_{A^{(n)}}) \le
\varepsilon(G^F_{A^{(n)}})$ satisfy equality throughout if and only if $n = 1$
(`main.tex:174`). -/
theorem edgeCount_comparison_eq_iff {n : ℕ} (hn : 1 ≤ n) :
    (fibSumGraphEdgeCount n = (setGraph (Finset.Icc 1 n)).edgeFinset.card ∧
      (setGraph (Finset.Icc 1 n)).edgeFinset.card = E(fibonacciSumSetGraph n).ncard) ↔
        n = 1 := by
  constructor
  · rintro ⟨_, heq⟩
    by_contra hne1
    have hn2 : 2 ≤ n := by omega
    rcases (show n = 2 ∨ 3 ≤ n by omega) with rfl | hn3
    · have hcomp := edgeCount_comparison_small
      rw [fibonacciSumSetGraph_edgeCount_eq (n := 2) (by omega)] at heq
      omega
    · have hle_choose : (setGraph (Finset.Icc 1 n)).edgeFinset.card ≤ (2 ^ n - 1).choose 2 := by
        have hcard : Fintype.card {S : Finset ℕ // S ⊆ Finset.Icc 1 n ∧ S.Nonempty} =
            2 ^ n - 1 := card_fibVertex n
        exact SimpleGraph.card_edgeFinset_le_card_choose_two.trans (by rw [hcard])
      have hpow_split : 2 ^ n = 2 * 2 ^ (n - 1) := by
        have hn_eq : n = (n - 1) + 1 := by omega
        conv_lhs => rw [hn_eq, pow_succ']
      have h4_eq : 4 ^ (n - 1) = 2 ^ (n - 1) * 2 ^ (n - 1) := by
        rw [← mul_pow]
        norm_num
      have hchoose_lt : (2 ^ n - 1).choose 2 < 2 * 4 ^ (n - 1) := by
        rw [Nat.choose_two_right, h4_eq]
        have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
        have hm1 : 2 ^ n - 1 < 2 * 2 ^ (n - 1) := by omega
        have hm2 : 2 ^ n - 1 - 1 < 2 * 2 ^ (n - 1) := by omega
        have hmul : (2 ^ n - 1) * (2 ^ n - 1 - 1) <
            2 * (2 * (2 ^ (n - 1) * 2 ^ (n - 1))) := by
          calc
            (2 ^ n - 1) * (2 ^ n - 1 - 1)
                < (2 * 2 ^ (n - 1)) * (2 * 2 ^ (n - 1)) := Nat.mul_lt_mul'' hm1 hm2
            _ = 2 * (2 * (2 ^ (n - 1) * 2 ^ (n - 1))) := by ring
        exact Nat.div_lt_of_lt_mul hmul
      have hf3 : fibSumGraphEdgeCount 3 = 2 := edgeCount_comparison_small.2.2.2.2.2.2.1
      have hmono : 2 ≤ fibSumGraphEdgeCount n := hf3 ▸ fibSumGraphEdgeCount_mono hn3
      have hrhs : 2 * 4 ^ (n - 1) ≤ E(fibonacciSumSetGraph n).ncard := by
        rw [fibonacciSumSetGraph_edgeCount_eq (by omega)]
        exact Nat.mul_le_mul_right _ hmono
      omega
  · rintro rfl
    have hcomp := edgeCount_comparison_small
    rw [fibonacciSumSetGraph_edgeCount_eq (n := 1) (by omega)]
    omega

/-! ### Section 2: Proposition 2.9, Counterexample at $n = 4$, and Repaired Upper Bound -/

/-- Number of non-loop edges incident to the top vertex $v_{2^n-1, 1} = A^{(n)}$ in
$G^F_{A^{(n)}}$, equal to $\sum_{u \in N(v_{2^n-1, 1})} \epsilon(v_{2^n-1, 1}, u)$. -/
noncomputable def topVertexNonloopIncidentCount (n : ℕ) (hn : 1 ≤ n) : ℕ :=
  ((fibonacciSumSetGraph n).incidenceSet (topFibVertex n hn) \
    (fibonacciSumSetGraph n).loopSet (topFibVertex n hn)).ncard

/-- Defining equation for `topVertexNonloopIncidentCount`. -/
theorem topVertexNonloopIncidentCount_def (n : ℕ) (hn : 1 ≤ n) :
    topVertexNonloopIncidentCount n hn =
      ((fibonacciSumSetGraph n).incidenceSet (topFibVertex n hn) \
        (fibonacciSumSetGraph n).loopSet (topFibVertex n hn)).ncard := by
  rfl

private lemma card_double_fibPairs (n : ℕ) :
    ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p ↦ p.1 ≠ p.2 ∧ IsFib (p.1 + p.2))).card =
      2 * fibSumGraphEdgeCount n := by
  rw [fibSumGraphEdgeCount_def]
  let P := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p ↦ p.1 ≠ p.2 ∧ IsFib (p.1 + p.2))
  let Plt := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p ↦ p.1 < p.2 ∧ IsFib (p.1 + p.2))
  have hunion : P = P.filter (fun p ↦ p.1 < p.2) ∪ P.filter (fun p ↦ ¬ p.1 < p.2) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint (P.filter (fun p ↦ p.1 < p.2)) (P.filter (fun p ↦ ¬ p.1 < p.2)) :=
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 ↦ h2 h1)
  have hsplit : P.card = (P.filter (fun p ↦ p.1 < p.2)).card +
      (P.filter (fun p ↦ ¬ p.1 < p.2)).card := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hunion]
  have hlt_eq : P.filter (fun p ↦ p.1 < p.2) = Plt := by
    ext p
    simp only [P, Plt, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨hmem, _, hfib⟩, hlt⟩
      exact ⟨hmem, hlt, hfib⟩
    · rintro ⟨hmem, hlt, hfib⟩
      exact ⟨⟨hmem, by omega, hfib⟩, hlt⟩
  have hgt_eq : (P.filter (fun p ↦ ¬ p.1 < p.2)).card = Plt.card := by
    refine Finset.card_bij (fun p _ ↦ p.swap) ?_ ?_ ?_
    · intro p hp
      simp only [P, Plt, Finset.mem_filter, Finset.mem_product] at hp ⊢
      dsimp only [Prod.swap]
      refine ⟨⟨hp.1.1.2, hp.1.1.1⟩, by omega, ?_⟩
      rw [Nat.add_comm]
      exact hp.1.2.2
    · intro p₁ _ p₂ _ heq
      exact Prod.swap_injective heq
    · intro p hp
      simp only [P, Plt, Finset.mem_filter, Finset.mem_product] at hp ⊢
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      dsimp only [Prod.swap]
      refine ⟨⟨⟨hp.1.2, hp.1.1⟩, by omega, ?_⟩, by omega⟩
      rw [Nat.add_comm]
      exact hp.2.2
  rw [hsplit, hlt_eq, hgt_eq, two_mul]

private lemma card_proper_supersets_mem {n j : ℕ} (hj : j ∈ Finset.Icc 1 n) :
    ((Finset.Icc 1 n).powerset.filter (fun S ↦ j ∈ S ∧ S ≠ Finset.Icc 1 n)).card =
      2 ^ (n - 1) - 1 := by
  let I := Finset.Icc 1 n
  let E := I.erase j
  let Dom := E.powerset.erase E
  let Cod := I.powerset.filter (fun S ↦ j ∈ S ∧ S ≠ I)
  have hbij : Dom.card = Cod.card := by
    refine Finset.card_bij (fun R _ ↦ insert j R) ?_ ?_ ?_
    · intro R hR
      simp only [Dom, Cod, Finset.mem_erase, Finset.mem_powerset, Finset.mem_filter] at hR ⊢
      refine ⟨Finset.insert_subset hj (hR.2.trans (Finset.erase_subset j I)),
        Finset.mem_insert_self j R, ?_⟩
      intro hins
      apply hR.1
      have hjR : j ∉ R := fun h ↦ (Finset.notMem_erase j I) (hR.2 h)
      have her := congrArg (fun S : Finset ℕ ↦ S.erase j) hins
      simpa [E, hjR] using her
    · intro R₁ hR₁ R₂ hR₂ heq
      simp only [Dom, Finset.mem_erase, Finset.mem_powerset] at hR₁ hR₂
      have hj1 : j ∉ R₁ := fun h ↦ (Finset.notMem_erase j I) (hR₁.2 h)
      have hj2 : j ∉ R₂ := fun h ↦ (Finset.notMem_erase j I) (hR₂.2 h)
      have her := congrArg (fun S : Finset ℕ ↦ S.erase j) heq
      simpa [hj1, hj2] using her
    · intro S hS
      simp only [Dom, Cod, Finset.mem_filter, Finset.mem_powerset, Finset.mem_erase] at hS ⊢
      refine ⟨S.erase j, ⟨?_, Finset.erase_subset_erase j hS.1⟩, Finset.insert_erase hS.2.1⟩
      intro her
      apply hS.2.2
      rw [← Finset.insert_erase hS.2.1, her, Finset.insert_erase hj]
  rw [← hbij]
  have hE_mem : E ∈ E.powerset := Finset.mem_powerset_self E
  rw [Finset.card_erase_of_mem hE_mem, Finset.card_powerset]
  have hE_card : E.card = n - 1 := by
    rw [Finset.card_erase_of_mem hj, Nat.card_Icc]
    omega
  rw [hE_card]

/-- Exact formula for the number of non-loop edges incident to $v_{2^n-1, 1}$ in $G^F_{A^{(n)}}$
(Proposition 2.9, `Prop-2.9`, `main.tex:373-384`):
$\sum_{u \in N(v_{2^n-1, 1})} \epsilon(v_{2^n-1, 1}, u) = 2\,\varepsilon(G^F_n)\,(2^{n-1} - 1)$. -/
theorem topVertexNonloopIncidentCount_eq (n : ℕ) (hn : 1 ≤ n) :
    topVertexNonloopIncidentCount n hn = 2 * fibSumGraphEdgeCount n * (2 ^ (n - 1) - 1) := by
  classical
  rw [topVertexNonloopIncidentCount_def]
  let A := topFibVertex n hn
  let P := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p ↦ p.1 ≠ p.2 ∧ IsFib (p.1 + p.2))
  let Sub (j : ℕ) := (Finset.Icc 1 n).powerset.filter (fun S ↦ j ∈ S ∧ S ≠ Finset.Icc 1 n)
  let T := P.biUnion (fun p ↦ (Sub p.2).image (fun S ↦ (p, S)))
  let φ : (ℕ × ℕ) × Finset ℕ → FibSetEdge n := fun x ↦
    if h : x.2 ⊆ Finset.Icc 1 n ∧ x.2.Nonempty then
      s((A, x.1.1), (⟨x.2, h⟩, x.1.2))
    else
      s((A, x.1.1), (A, x.1.2))
  have hset : (fibonacciSumSetGraph n).incidenceSet A \ (fibonacciSumSetGraph n).loopSet A =
      ((T.image φ : Finset (FibSetEdge n)) : Set (FibSetEdge n)) := by
    ext e
    simp only [Set.mem_sdiff, Graph.mem_incidenceSet, Graph.mem_loopSet,
      Finset.mem_coe, Finset.mem_image, T, Finset.mem_biUnion,
      P, Sub, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨W, hlink⟩, hnloop⟩
      rw [fibonacciSumSetGraph_isLink] at hlink
      obtain ⟨i, j, hiA, hjW, hne, hfib, rfl⟩ := hlink
      have hiA' : i ∈ Finset.Icc 1 n := by
        simpa [A, topFibVertex_val] using hiA
      have hWA : W ≠ A := by
        intro hWA
        apply hnloop
        rw [fibonacciSumSetGraph_isLoopAt_iff]
        have hjA : j ∈ A.1 := by
          rw [topFibVertex_val]
          exact W.2.1 hjW
        exact ⟨i, j, hiA, hjA, hne, hfib, by rw [hWA]⟩
      have hS_ne : W.1 ≠ Finset.Icc 1 n := by
        intro hS
        apply hWA
        apply Subtype.ext
        rw [hS, topFibVertex_val]
      have hb : W.1 ⊆ Finset.Icc 1 n ∧ W.1.Nonempty := W.2
      refine ⟨((i, j), W.1), ⟨(i, j), ⟨⟨hiA', W.2.1 hjW⟩, hne, hfib⟩,
        W.1, ⟨W.2.1, hjW, hS_ne⟩, rfl⟩, ?_⟩
      dsimp only [φ]
      exact dite_eq_left_of_eq_true (eq_true hb)
    · rintro ⟨⟨⟨i, j⟩, S⟩, ⟨p, hp, S', hS', heq_ps⟩, rfl⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq_ps
      have hb : S' ⊆ Finset.Icc 1 n ∧ S'.Nonempty := ⟨hS'.1, ⟨j, hS'.2.1⟩⟩
      dsimp only [φ]
      rw [dite_eq_left_of_eq_true (eq_true hb)]
      let W : FibVertex n := ⟨S', hb⟩
      have hp1A : i ∈ A.1 := by
        simpa [A, topFibVertex_val] using hp.1.1
      refine ⟨⟨W, ?_⟩, ?_⟩
      · rw [fibonacciSumSetGraph_isLink]
        exact ⟨i, j, hp1A, hS'.2.1, hp.2.1, hp.2.2, rfl⟩
      · intro hloop
        rw [fibonacciSumSetGraph_isLoopAt_iff] at hloop
        obtain ⟨i', j', _, _, _, _, heq_s⟩ := hloop
        rw [Sym2.eq_iff] at heq_s
        rcases heq_s with ⟨_, h2⟩ | ⟨_, h2⟩
        · have hW_eq : S' = A.1 := congrArg (fun q : FibVertex n × ℕ ↦ q.1.1) h2
          rw [topFibVertex_val] at hW_eq
          exact hS'.2.2 hW_eq
        · have hW_eq : S' = A.1 := congrArg (fun q : FibVertex n × ℕ ↦ q.1.1) h2
          rw [topFibVertex_val] at hW_eq
          exact hS'.2.2 hW_eq
  rw [hset, Set.ncard_coe_finset]
  have hinj : Set.InjOn φ (T : Set ((ℕ × ℕ) × Finset ℕ)) := by
    rintro ⟨p₁, S₁⟩ h₁ ⟨p₂, S₂⟩ h₂ heq
    simp only [T, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image, P, Sub,
      Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at h₁ h₂
    obtain ⟨q₁, hq1, T₁, hT1, heq1⟩ := h₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq1
    obtain ⟨q₂, hq2, T₂, hT2, heq2⟩ := h₂
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq2
    have hb1 : T₁ ⊆ Finset.Icc 1 n ∧ T₁.Nonempty := ⟨hT1.1, ⟨q₁.2, hT1.2.1⟩⟩
    have hb2 : T₂ ⊆ Finset.Icc 1 n ∧ T₂.Nonempty := ⟨hT2.1, ⟨q₂.2, hT2.2.1⟩⟩
    dsimp only [φ] at heq
    rw [dite_eq_left_of_eq_true (eq_true hb1),
      dite_eq_left_of_eq_true (eq_true hb2), Sym2.eq_iff] at heq
    rcases heq with ⟨ha, hw⟩ | ⟨ha, _⟩
    · have hp_eq : q₁ = q₂ := Prod.ext (Prod.mk.inj ha).2 (Prod.mk.inj hw).2
      have hS_eq : T₁ = T₂ := congrArg Subtype.val (Prod.mk.inj hw).1
      exact Prod.ext hp_eq hS_eq
    · exfalso
      have hA_eq : A.1 = T₂ := congrArg Subtype.val (Prod.mk.inj ha).1
      rw [topFibVertex_val] at hA_eq
      exact hT2.2.2 hA_eq.symm
  rw [Finset.card_image_of_injOn hinj, Finset.card_biUnion]
  · have hterm : ∀ p ∈ P, ((Sub p.2).image (fun S ↦ (p, S))).card = 2 ^ (n - 1) - 1 := by
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_product] at hp
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
      exact card_proper_supersets_mem hp.1.2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, card_double_fibPairs]
  · intro p₁ _ p₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_image] at hx1 hx2
    obtain ⟨S₁, _, rfl⟩ := hx1
    obtain ⟨S₂, _, heq⟩ := hx2
    exact hne (Prod.mk.inj heq).1.symm

/-- Exact values of both sides of Proposition 2.9 (`Prop-2.9`, `main.tex:373-384`) for
$n = 1, 2, 3$: $0 \le 0$ at $n = 1$, $3 \le 4$ at $n = 2$, and $18 \le 18$ at $n = 3$. -/
theorem prop2_9_small_cases :
    (fibonacciSumSetGraph 1).toSimpleGraph.edgeFinset.card = 0 ∧
    (2 ^ 1 - 2) + topVertexNonloopIncidentCount 1 (by omega) = 0 ∧
    (fibonacciSumSetGraph 2).toSimpleGraph.edgeFinset.card = 3 ∧
    (2 ^ 2 - 2) + topVertexNonloopIncidentCount 2 (by omega) = 4 ∧
    (fibonacciSumSetGraph 3).toSimpleGraph.edgeFinset.card = 18 ∧
    (2 ^ 3 - 2) + topVertexNonloopIncidentCount 3 (by omega) = 18 := by
  have hcomp := edgeCount_comparison_small
  rw [topVertexNonloopIncidentCount_eq 1 (by omega),
      topVertexNonloopIncidentCount_eq 2 (by omega),
      topVertexNonloopIncidentCount_eq 3 (by omega)]
  omega

/-- Counterexample to Proposition 2.9 (`Prop-2.9`, `main.tex:373-384`) at $n = 4$: the
popped graph $G^{F^\backepsilon}_{A^{(4)}}$ has $92$ edges whereas the proposed upper bound
$(2^4 - 2) + \sum_{u \in N(v_{15, 1})} \epsilon(v_{15, 1}, u)$ evaluates to $14 + 42 = 56$. -/
theorem prop2_9_counterexample_four :
    (fibonacciSumSetGraph 4).toSimpleGraph.edgeFinset.card = 92 ∧
    (2 ^ 4 - 2) + topVertexNonloopIncidentCount 4 (by omega) = 56 ∧
    ¬ ((fibonacciSumSetGraph 4).toSimpleGraph.edgeFinset.card ≤
        (2 ^ 4 - 2) + topVertexNonloopIncidentCount 4 (by omega)) := by
  have hp4 := two_mul_popped_edgeCount_small (by omega : 4 ≤ 4)
  have hpd4 : poppedMaskDoubleCountSmall 4 = 184 := by decide
  have hf4 : fibSumGraphEdgeCount 4 = 3 := by rw [fibSumGraphEdgeCount_def]; decide
  rw [topVertexNonloopIncidentCount_eq 4 (by omega), hf4]
  omega

/-- Repaired upper bound for Proposition 2.9 (`Prop-2.9`, `main.tex:373-384`): for every
$n \ge 0$, the popped Fibonacci-sum set-graph $G^{F^\backepsilon}_{A^{(n)}}$ has order $2^n - 1$
and therefore at most $\binom{2^n - 1}{2}$ edges. -/
theorem poppedFibonacciSumSetGraph_edgeCount_le (n : ℕ) :
    (fibonacciSumSetGraph n).toSimpleGraph.edgeFinset.card ≤ (2 ^ n - 1).choose 2 := by
  have hcard : Fintype.card V(fibonacciSumSetGraph n) = 2 ^ n - 1 := by
    rw [Fintype.card_congr
      { toFun := fun S : V(fibonacciSumSetGraph n) ↦ S.1
        invFun := fun S ↦ ⟨S, by rw [vertexSet_fibonacciSumSetGraph]; exact Set.mem_univ _⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ rfl }, card_fibVertex]
  exact (SimpleGraph.card_edgeFinset_le_card_choose_two).trans (by rw [hcard])

/-! ### Section 3: Bipartiteness and Chromatic Number of $G^F_n$ -/

private lemma fib_sub_lt_self {m k : ℕ} (hk : 3 ≤ k) (hlo : Nat.fib k ≤ m)
    (hhi : m < Nat.fib (k + 1)) : Nat.fib (k + 1) - m < m := by
  have hrec : Nat.fib (k + 1) = Nat.fib k + Nat.fib (k - 1) := by
    have h := @Nat.fib_add_two (k - 1)
    have h1 : (k - 1) + 2 = k + 1 := by omega
    have h2 : (k - 1) + 1 = k := by omega
    rw [h1, h2] at h
    omega
  have hlt : Nat.fib (k - 1) < Nat.fib ((k - 1) + 1) :=
    Nat.fib_lt_fib_succ (n := k - 1) (by omega)
  have h2 : (k - 1) + 1 = k := by omega
  rw [h2] at hlt
  omega

/-- Canonical $2$-coloring of $\mathbb{N}$ for Fibonacci-sum graphs: `fibGreedyColor 0 = false`,
`fibGreedyColor 1 = false`, and for $m \ge 2$ in the unique Fibonacci interval $[f_k, f_{k+1})$
($k \ge 3$), `fibGreedyColor m = ! fibGreedyColor (f_{k+1} - m)`. -/
noncomputable def fibGreedyColor (m : ℕ) : Bool :=
  if hm : m < 2 then
    false
  else
    let ex := exists_fib_interval (by omega : 1 ≤ m)
    let k := Classical.choose ex
    have hk_spec : 2 ≤ k ∧ Nat.fib k ≤ m ∧ m < Nat.fib (k + 1) := Classical.choose_spec ex
    have hk3 : 3 ≤ k := by
      by_contra hlt
      have hk2 : k = 2 := by omega
      have hf3 : Nat.fib (2 + 1) = 2 := by decide
      have hhi := hk_spec.2.2
      rw [hk2, hf3] at hhi
      omega
    have _hterm : Nat.fib (k + 1) - m < m :=
      fib_sub_lt_self hk3 hk_spec.2.1 hk_spec.2.2
    ! fibGreedyColor (Nat.fib (k + 1) - m)
termination_by m

/-- Base value `fibGreedyColor 0 = false`. -/
@[simp]
theorem fibGreedyColor_zero : fibGreedyColor 0 = false := by
  unfold fibGreedyColor
  simp

/-- Base value `fibGreedyColor 1 = false`. -/
@[simp]
theorem fibGreedyColor_one : fibGreedyColor 1 = false := by
  unfold fibGreedyColor
  simp

private lemma fib_interval_unique {m k₁ k₂ : ℕ}
    (hlo₁ : Nat.fib k₁ ≤ m) (hhi₁ : m < Nat.fib (k₁ + 1))
    (hlo₂ : Nat.fib k₂ ≤ m) (hhi₂ : m < Nat.fib (k₂ + 1)) : k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : Nat.fib (k₁ + 1) ≤ Nat.fib k₂ := Nat.fib_mono (by omega)
    omega
  · have hle : Nat.fib (k₂ + 1) ≤ Nat.fib k₁ := Nat.fib_mono (by omega)
    omega

/-- Recurrence equation for `fibGreedyColor` on the interval $[f_k, f_{k+1})$ ($k \ge 3$). -/
theorem fibGreedyColor_eq_not {m k : ℕ} (hk : 3 ≤ k) (hlo : Nat.fib k ≤ m)
    (hhi : m < Nat.fib (k + 1)) :
    fibGreedyColor m = ! fibGreedyColor (Nat.fib (k + 1) - m) := by
  have hf3 : Nat.fib 3 = 2 := by decide
  have hf3_le : Nat.fib 3 ≤ Nat.fib k := Nat.fib_mono hk
  conv_lhs => unfold fibGreedyColor
  split_ifs with hm
  · omega
  · dsimp only
    set k₀ := Classical.choose (exists_fib_interval (by omega : 1 ≤ m))
    have hk₀ := Classical.choose_spec (exists_fib_interval (by omega : 1 ≤ m))
    have heq : k₀ = k := fib_interval_unique hk₀.2.1 hk₀.2.2 hlo hhi
    rw [heq]

private lemma fibGreedyColor_ne_of_lt {i m : ℕ} (hi : 1 ≤ i) (him : i < m)
    (hfib : IsFib (i + m)) : fibGreedyColor i ≠ fibGreedyColor m := by
  induction m using Nat.strong_induction_on generalizing i with
  | ind m ih =>
    obtain ⟨k, _, hlo, hhi⟩ := exists_fib_interval (by omega : 1 ≤ m)
    have hk3 : 3 ≤ k := by
      by_contra hlt
      have hk2_eq : k = 2 := by omega
      have hf3 : Nat.fib (2 + 1) = 2 := by decide
      rw [hk2_eq] at hlo hhi
      omega
    rw [isFib_iff] at hfib
    obtain ⟨r, hr⟩ := hfib
    have hr_gt : k < r := by
      by_contra hle
      have hmono : Nat.fib r ≤ Nat.fib k := Nat.fib_mono (by omega)
      omega
    have hr_lt : r < k + 3 := by
      by_contra hge
      have hmono : Nat.fib (k + 3) ≤ Nat.fib r := Nat.fib_mono (by omega)
      have hrec1 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) :=
        Nat.fib_add_two (n := k + 1)
      have hrec2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) :=
        Nat.fib_add_two (n := k)
      have hpos : 0 < Nat.fib k := Nat.fib_pos.mpr (by omega)
      omega
    rcases (by omega : r = k + 1 ∨ r = k + 2) with rfl | rfl
    · have hi_eq : i = Nat.fib (k + 1) - m := by omega
      rw [fibGreedyColor_eq_not hk3 hlo hhi, ← hi_eq]
      cases fibGreedyColor i <;> decide
    · have hrec_k2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) :=
        Nat.fib_add_two (n := k)
      have hrec_k1 : Nat.fib (k + 1) = Nat.fib k + Nat.fib (k - 1) := by
        have h := @Nat.fib_add_two (k - 1)
        have h1 : (k - 1) + 2 = k + 1 := by omega
        have h2 : (k - 1) + 1 = k := by omega
        rw [h1, h2] at h
        omega
      have hlt_k : Nat.fib (k - 1) < Nat.fib k := by
        have h := Nat.fib_lt_fib_succ (n := k - 1) (by omega)
        have h1 : (k - 1) + 1 = k := by omega
        rwa [h1] at h
      have hlo_i : Nat.fib k ≤ i := by omega
      have hhi_i : i < Nat.fib (k + 1) := by omega
      let a := Nat.fib (k + 1) - m
      let b := m - Nat.fib k
      have ha1 : 1 ≤ a := by omega
      have hb1 : 1 ≤ b := by omega
      have ha_lt : a < m := by omega
      have hb_lt : b < m := by omega
      have hab_ne : a ≠ b := by omega
      have hab_fib : IsFib (a + b) := isFib_iff.mpr ⟨k - 1, by omega⟩
      have hih : fibGreedyColor a ≠ fibGreedyColor b := by
        rcases lt_or_gt_of_ne hab_ne with hlt_ab | hgt_ab
        · exact ih b hb_lt ha1 hlt_ab hab_fib
        · exact (ih a ha_lt hb1 hgt_ab (by rwa [Nat.add_comm])).symm
      have hi_sub : Nat.fib (k + 1) - i = b := by omega
      rw [fibGreedyColor_eq_not hk3 hlo_i hhi_i, hi_sub, fibGreedyColor_eq_not hk3 hlo hhi]
      change (! fibGreedyColor b) ≠ (! fibGreedyColor a)
      cases hca : fibGreedyColor a <;> cases hcb : fibGreedyColor b <;> simp_all

/-- Any two distinct positive integers whose sum is a Fibonacci number receive opposite colors
under `fibGreedyColor`. -/
theorem fibGreedyColor_ne_of_isFib {i m : ℕ} (hi : 1 ≤ i) (hm : 1 ≤ m) (hne : i ≠ m)
    (hfib : IsFib (i + m)) : fibGreedyColor i ≠ fibGreedyColor m := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact fibGreedyColor_ne_of_lt hi hlt hfib
  · exact (fibGreedyColor_ne_of_lt hm hgt (by rwa [Nat.add_comm])).symm

/-- Every Fibonacci-sum graph $G^F_n$ is bipartite ($2$-colorable) (`main.tex:390`, citing
`[AGL]`). -/
theorem fibonacciSumGraph_colorable_two (n : ℕ) : (fibonacciSumGraph n).Colorable 2 := by
  refine ⟨SimpleGraph.Coloring.mk
    (fun v : Finset.Icc 1 n ↦ if fibGreedyColor v.1 then (1 : Fin 2) else 0) ?_⟩
  intro u v hadj
  rw [fibonacciSumGraph_adj] at hadj
  have hu : 1 ≤ u.1 := (Finset.mem_Icc.mp u.2).1
  have hv : 1 ≤ v.1 := (Finset.mem_Icc.mp v.2).1
  have hne : u.1 ≠ v.1 := fun h ↦ hadj.1 (Subtype.ext h)
  have hc := fibGreedyColor_ne_of_isFib hu hv hne hadj.2
  cases hcu : fibGreedyColor u.1 <;> cases hcv : fibGreedyColor v.1 <;> simp_all

/-- For every $n \ge 2$, the chromatic number of $G^F_n$ is $\chi(G^F_n) = 2$ (`main.tex:390`). -/
theorem fibonacciSumGraph_chromaticNumber {n : ℕ} (hn : 2 ≤ n) :
    (fibonacciSumGraph n).chromaticNumber = 2 := by
  have hiff := (SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable
    (G := fibonacciSumGraph n) (n := 1)).mpr
  refine hiff ⟨fibonacciSumGraph_colorable_two n, ?_⟩
  rintro ⟨c⟩
  let v₁ : Finset.Icc 1 n := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  let v₂ : Finset.Icc 1 n := ⟨2, Finset.mem_Icc.mpr ⟨by omega, hn⟩⟩
  have hadj : (fibonacciSumGraph n).Adj v₁ v₂ := by
    rw [fibonacciSumGraph_adj]
    refine ⟨fun h ↦ ?_, isFib_iff.mpr ⟨4, by dsimp [v₁, v₂]; decide⟩⟩
    have h12 : (1 : ℕ) = 2 := congrArg Subtype.val h
    omega
  exact c.valid hadj (Subsingleton.elim (c v₁) (c v₂))

/-! ### Section 3: Eared Clique Number Identity -/

/-- For every multigraph $G$, the eared clique number $\omega_e(G)$ equals the clique number
$\omega(G^\backepsilon)$ of its popped graph (`main.tex:392`). -/
theorem earedCliqueNum_eq_cliqueNum {α β : Type*} (G : Graph α β) :
    earedCliqueNum G = G.toSimpleGraph.cliqueNum := by
  rw [earedCliqueNum_def, SimpleGraph.cliqueNum]
  congr 1
  ext k
  simp [isEaredClique_iff, SimpleGraph.isNClique_iff]

end Papers.arxiv_1802_02452
