module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András Gyárfás,
   "The Turán number of Berge-K_4 in triple systems", arXiv:1807.11211 (v1, 2018),
   https://arxiv.org/abs/1807.11211v1. Source dedicated to the public domain under CC0 1.0
   Universal (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_1807_11211.BaseEight

import Mathlib.Tactic.Linarith

/-!
# Main Extremal Theorems for Berge-$K_4$ in Triple Systems (`arXiv:1807.11211v1`)

Completes the $3$-step strong induction `n → n - 3` across all $n \ge 6$ (`main.tex:129–141,
405–410`) and proves:
- **Theorem 1 (`main.tex:129–136`)**:
  $\mathrm{ex}_3(n, \mathcal{B}(K_4)) = \lfloor n / 3 \rfloor \lfloor (n + 1) / 3 \rfloor
  \lfloor (n + 2) / 3 \rfloor$ for all $n \ge 6$, together with explicit residue-class formulas
  $k^3$, $k^3 + k^2$, and $k^3 + 2k^2 + k$ for $n = 3k, 3k + 1, 3k + 2$ ($k \ge 2$) and the full
  small-$n$ spectrum $n \in \{0, 1, 2, 3, 4, 5\}$.
- **Corollary 2 (`main.tex:139–141`)**:
  $\mathrm{ex}_3(n, \mathcal{B}(K_4) \setminus \{B^*\}) = \mathrm{ex}_3(n, \mathcal{B}(K_4)) = f(n)$
  for all $n \ge 6$, together with the strict separation witness `bergeK4Expansion` ($B^*$) on $10$
  vertices (`IsFree bergeK4WithoutExpansion` yet not `IsBergeFree completeGraphFour`).
- **Concrete Joint-Hypothesis Extremal Witnesses**: explicit balanced $3$-partite triple systems at
  $n = 6, 7, 8, 10$ simultaneously satisfying all hypotheses and attaining the exact Turán numbers
  with $8, 12, 18, 36$ hyperedges.
-/

@[expose] public section

namespace Papers.arxiv_1807_11211

open Finset
open TauCeti
open TauCeti.UniformHypergraph

/-! ### 1. Master $3$-step strong induction for $n \ge 6$ (`main.tex:405–410`) -/

/-- **Master Upper Bound (`main.tex:139–141, 405–410`)**: for every $n \ge 6$ and every $3$-uniform
hypergraph `H` on an $n$-element vertex type `V` containing no Berge-$K_4$ copy on at most $9$
vertices, `#H.edges ≤ balancedPartiteCount n`. -/
theorem card_edges_le_balancedPartiteCount_of_ge_six :
    ∀ n : ℕ, 6 ≤ n →
      ∀ {V : Type*} [Fintype V] [DecidableEq V] {H : UniformHypergraph 3 V},
        Fintype.card V = n → ¬ ContainsBoundedBergeK4 H 9 →
        #H.edges ≤ balancedPartiteCount n := by
  intro n
  refine Nat.strongRecOn n fun m ih hm V _ _ H hcard hfree ↦ ?_
  classical
  by_cases hm8 : m ≤ 8
  · have hcases : m = 6 ∨ m = 7 ∨ m = 8 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact card_edges_le_eight_of_card_eq_six hcard hfree
    · exact card_edges_le_twelve_of_card_eq_seven hcard hfree
    · exact card_edges_le_eighteen_of_card_eq_eight hcard hfree
  · by_contra hgt
    have hge : balancedPartiteCount (Fintype.card V) + 1 ≤ #H.edges := by rw [hcard]; omega
    rcases exists_base_traceEdges_le_traceBound (by omega) hge hfree with ⟨A, hA, htr⟩
    have hc_rem : Fintype.card ↥(univ \ A) = m - 3 := by
      rw [Fintype.card_coe, card_sdiff_of_subset (subset_univ A), card_univ, hcard,
        H.edge_card A hA]
    have hind_le := ih (m - 3) (by omega) (by omega) hc_rem
      (fun hb ↦ hfree (containsBoundedBergeK4_of_restrictToFinset hb))
    rw [card_edges_restrictToFinset] at hind_le
    have hpart := card_edges_eq_one_add_traceEdges_of_mem hA
    have hadd := balancedPartiteCount_add_three (m - 3)
    have hm3 : m - 3 + 3 = m := by omega
    rw [hm3] at hadd
    rw [hcard] at htr
    omega

/-- General-carrier Corollary 2 upper bound: on any finite vertex type `V` with
`6 ≤ Fintype.card V`, every `(ℬ \ {B*})`-free triple system `H` satisfies
`#H.edges ≤ balancedPartiteCount (Fintype.card V)`. -/
theorem card_edges_le_balancedPartiteCount_of_isFree_bergeK4WithoutExpansion
    {V : Type*} [Fintype V] [DecidableEq V] {H : UniformHypergraph 3 V}
    (hn : 6 ≤ Fintype.card V) (hfree : H.IsFree bergeK4WithoutExpansion) :
    #H.edges ≤ balancedPartiteCount (Fintype.card V) :=
  card_edges_le_balancedPartiteCount_of_ge_six (Fintype.card V) hn rfl
    (isFree_bergeK4WithoutExpansion_iff.mp hfree)

/-- General-carrier Theorem 1 upper bound: on any finite vertex type `V` with
`6 ≤ Fintype.card V`, every Berge-$K_4$-free triple system `H` satisfies
`#H.edges ≤ balancedPartiteCount (Fintype.card V)`. -/
theorem card_edges_le_balancedPartiteCount_of_isBergeFree
    {V : Type*} [Fintype V] {H : UniformHypergraph 3 V}
    (hn : 6 ≤ Fintype.card V) (hfree : H.IsBergeFree completeGraphFour) :
    #H.edges ≤ balancedPartiteCount (Fintype.card V) := by
  classical
  exact card_edges_le_balancedPartiteCount_of_ge_six (Fintype.card V) hn rfl
    (fun hb ↦ (isBergeFree_iff.mp hfree) hb.containsBerge)

/-! ### 2. Theorem 1 (`main.tex:129–136`) and Corollary 2 (`main.tex:139–141`) -/

/-- **Corollary 2 (`main.tex:139–141`)**: for every $n \ge 6$, the Turán number of the
reduced family $\mathcal{B}(K_4) \setminus \{B^*\}$ equals `balancedPartiteCount n`. -/
theorem corollary_two_turanNumber_bergeK4WithoutExpansion {n : ℕ} (hn : 6 ≤ n) :
    turanNumber 3 bergeK4WithoutExpansion n = balancedPartiteCount n := by
  apply le_antisymm
  · have hempty : (empty 3 (Fin n)).IsFree bergeK4WithoutExpansion :=
      isFree_bergeK4WithoutExpansion_iff.mpr
        (not_containsBoundedBergeK4_of_card_edges_lt_six (by simp))
    rcases exists_isFree_card_edges_eq_turanNumber hempty with ⟨H, hH, hEq⟩
    rw [← hEq]
    have hc : Fintype.card (Fin n) = n := Fintype.card_fin n
    simpa [hc] using card_edges_le_balancedPartiteCount_of_isFree_bergeK4WithoutExpansion
      (hc.symm ▸ hn) hH
  · exact (balancedPartiteCount_le_bergeExtremalNumber n).trans
      (bergeExtremalNumber_le_turanNumber_bergeK4WithoutExpansion n)

/-- **Theorem 1 (`main.tex:129–136`)**: for every $n \ge 6$, the Berge-$K_4$ extremal
number in $3$-uniform hypergraphs equals
$f(n) = \lfloor n / 3 \rfloor \lfloor (n + 1) / 3 \rfloor \lfloor (n + 2) / 3 \rfloor$. -/
theorem theorem_one_bergeExtremalNumber_completeGraphFour {n : ℕ} (hn : 6 ≤ n) :
    bergeExtremalNumber 3 n completeGraphFour = balancedPartiteCount n := by
  apply le_antisymm
  · exact (bergeExtremalNumber_le_turanNumber_bergeK4WithoutExpansion n).trans_eq
      (corollary_two_turanNumber_bergeK4WithoutExpansion hn)
  · exact balancedPartiteCount_le_bergeExtremalNumber n

/-- Family-Turán formulation of **Theorem 1 (`main.tex:133–135`)**: for every $n \ge 6$,
`turanNumber 3 bergeK4Family n = balancedPartiteCount n`. -/
theorem theorem_one_turanNumber_bergeK4Family {n : ℕ} (hn : 6 ≤ n) :
    turanNumber 3 bergeK4Family n = balancedPartiteCount n := by
  rw [turanNumber_bergeK4Family_eq_bergeExtremalNumber]
  exact theorem_one_bergeExtremalNumber_completeGraphFour hn

/-- Explicit piecewise residue-class formulas of **Theorem 1 (`main.tex:131–135`)**
for all $k \ge 2$:
- $\mathrm{ex}_3(3k, \mathcal{B}(K_4)) = k^3$,
- $\mathrm{ex}_3(3k + 1, \mathcal{B}(K_4)) = k^3 + k^2$,
- $\mathrm{ex}_3(3k + 2, \mathcal{B}(K_4)) = k^3 + 2k^2 + k$. -/
theorem theorem_one_residue_forms {k : ℕ} (hk : 2 ≤ k) :
    bergeExtremalNumber 3 (3 * k) completeGraphFour = k ^ 3 ∧
      bergeExtremalNumber 3 (3 * k + 1) completeGraphFour = k ^ 3 + k ^ 2 ∧
      bergeExtremalNumber 3 (3 * k + 2) completeGraphFour = k ^ 3 + 2 * k ^ 2 + k := by
  refine ⟨?_, ?_, ?_⟩
  · rw [theorem_one_bergeExtremalNumber_completeGraphFour (by omega),
      balancedPartiteCount_three_mul]
  · rw [theorem_one_bergeExtremalNumber_completeGraphFour (by omega),
      balancedPartiteCount_three_mul_add_one]
  · rw [theorem_one_bergeExtremalNumber_completeGraphFour (by omega),
      balancedPartiteCount_three_mul_add_two]

/-- Complete determination of $\mathrm{ex}_3(n, \mathcal{B}(K_4))$ across all $n \in \mathbb{N}$
(`Abstract`, `Theorem 1`, and `Theorem 10`): `0, 0, 0, 1, 4, 5` for $n = 0, 1, 2, 3, 4, 5$, and
`balancedPartiteCount n` for all $n \ge 6$. -/
theorem bergeExtremalNumber_completeGraphFour_complete_spectrum :
    bergeExtremalNumber 3 0 completeGraphFour = 0 ∧
      bergeExtremalNumber 3 1 completeGraphFour = 0 ∧
      bergeExtremalNumber 3 2 completeGraphFour = 0 ∧
      bergeExtremalNumber 3 3 completeGraphFour = 1 ∧
      bergeExtremalNumber 3 4 completeGraphFour = 4 ∧
      bergeExtremalNumber 3 5 completeGraphFour = 5 ∧
      ∀ n, 6 ≤ n → bergeExtremalNumber 3 n completeGraphFour = balancedPartiteCount n := by
  have hlt3 : ∀ n, n < 3 → bergeExtremalNumber 3 n completeGraphFour = 0 := by
    intro n hn3
    apply Nat.eq_zero_of_le_zero
    rw [bergeExtremalNumber_def]
    refine csSup_le ⟨0, empty 3 (Fin n),
      isBergeFree_empty_of_ne_bot completeGraphFour_ne_bot, by simp⟩ ?_
    rintro m ⟨H, _, rfl⟩
    suffices hemp : H.edges = ∅ by simp [hemp]
    rw [eq_empty_iff_forall_notMem]
    intro e he
    have hc3 := H.edge_card e he
    have hle_n : #e ≤ n := (card_le_univ e).trans_eq (Fintype.card_fin n)
    omega
  exact ⟨hlt3 0 (by decide), hlt3 1 (by decide), hlt3 2 (by decide),
    bergeExtremalNumber_three_three, bergeExtremalNumber_three_four,
    theorem_ten_bergeExtremalNumber_five_and_six.1,
    fun _ hn ↦ theorem_one_bergeExtremalNumber_completeGraphFour hn⟩

/-! ### 3. Strict separation of $\mathcal{B} \setminus \{B^*\}$ (`main.tex:128, 139`) -/

/-- The $10$-vertex $3$-uniform expansion $B^*$ (`bergeK4Expansion`) is $(\mathcal{B} \setminus
\{B^*\})$-free yet NOT Berge-$K_4$-free, proving that Corollary 2 strictly strengthens Theorem 1 for
all $n \ge 10$. -/
theorem bergeK4Expansion_separates_families :
    bergeK4Expansion.IsFree bergeK4WithoutExpansion ∧
      ¬ bergeK4Expansion.IsBergeFree completeGraphFour := by
  rcases bergeK4Expansion_cards with ⟨hcard10, hedges6, hexact⟩
  refine ⟨isFree_bergeK4WithoutExpansion_iff.mpr ?_, ?_⟩
  · rintro ⟨b, hb9⟩
    have hbij : Function.Bijective b.toEdge :=
      (Fintype.bijective_iff_injective_and_card b.toEdge).mpr
        ⟨b.toEdge.injective, by rw [card_edgeSet_completeGraphFour, Fintype.card_coe, hedges6]⟩
    set U := (univ : Finset completeGraphFour.edgeSet).biUnion (fun e ↦ (b.toEdge e).1)
    have huniv_sub : (univ : Finset (Fin 4 ⊕ (↥completeGraphFour.edgeFinset × Fin (3 - 2)))) ⊆
        U := by
      intro v _
      rcases v with i | ⟨eFin, idx⟩
      · let j : Fin 4 := if i = 0 then 1 else 0
        have hij : i ≠ j := by fin_cases i <;> decide
        let eFin : ↥completeGraphFour.edgeFinset :=
          ⟨s(i, j), completeGraphFour.mem_edgeFinset.mpr (completeGraphFour.mem_edgeSet.mpr hij)⟩
        let e_exp : Finset (Fin 4 ⊕ (↥completeGraphFour.edgeFinset × Fin (3 - 2))) :=
          eFin.1.toFinset.image Sum.inl ∪
            (univ : Finset (Fin (3 - 2))).image (fun r ↦ Sum.inr (eFin, r))
        have he_mem : e_exp ∈ bergeK4Expansion.edges := by
          rw [SimpleGraph.mem_edges_uniformExpansion_iff]
          exact ⟨by decide, eFin, rfl⟩
        rcases hbij.2 ⟨e_exp, he_mem⟩ with ⟨eG, heG⟩
        have hv_in : Sum.inl i ∈ (b.toEdge eG).1 := by
          have hval : (b.toEdge eG).1 = e_exp := congrArg Subtype.val heG
          rw [hval]
          exact mem_union_left _
            (mem_image.mpr ⟨i, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left i j), rfl⟩)
        exact mem_biUnion.mpr ⟨eG, mem_univ eG, hv_in⟩
      · let e_exp : Finset (Fin 4 ⊕ (↥completeGraphFour.edgeFinset × Fin (3 - 2))) :=
          eFin.1.toFinset.image Sum.inl ∪
            (univ : Finset (Fin (3 - 2))).image (fun r ↦ Sum.inr (eFin, r))
        have he_mem : e_exp ∈ bergeK4Expansion.edges := by
          rw [SimpleGraph.mem_edges_uniformExpansion_iff]
          exact ⟨by decide, eFin, rfl⟩
        rcases hbij.2 ⟨e_exp, he_mem⟩ with ⟨eG, heG⟩
        have hv_in : Sum.inr (eFin, idx) ∈ (b.toEdge eG).1 := by
          have hval : (b.toEdge eG).1 = e_exp := congrArg Subtype.val heG
          rw [hval]
          exact mem_union_right _ (mem_image.mpr ⟨idx, mem_univ idx, rfl⟩)
        exact mem_biUnion.mpr ⟨eG, mem_univ eG, hv_in⟩
    have h10_le : 10 ≤ #U := by
      calc 10 = #(univ : Finset (Fin 4 ⊕ (↥completeGraphFour.edgeFinset × Fin (3 - 2)))) := by
            rw [card_univ, hcard10]
        _ ≤ #U := card_le_card huniv_sub
    omega
  · intro hbf
    rcases isExactBerge_iff.mp hexact with ⟨b, _⟩
    exact (isBergeFree_iff.mp hbf) (containsBerge_iff.mpr ⟨b⟩)

/-! ### 4. Concrete joint-hypothesis extremal witnesses -/

/-- Concrete joint-hypothesis extremal witnesses across all three residue classes ($n = 6, 7, 8$)
and at $n = 10$ (where the $10$-vertex expansion $B^*$ lives), simultaneously instantiating
`balancedThreePartite n`, verifying non-trivial hyperedge counts ($8, 12, 18, 36$), confirming both
`IsBergeFree completeGraphFour` and `IsFree bergeK4WithoutExpansion`, and attaining equality in both
Theorem 1 and Corollary 2. -/
theorem concrete_extremal_witnesses_joint :
    ((balancedThreePartite 6).IsBergeFree completeGraphFour ∧
      (balancedThreePartite 6).IsFree bergeK4WithoutExpansion ∧
      #(balancedThreePartite 6).edges = 8 ∧
      bergeExtremalNumber 3 6 completeGraphFour = 8 ∧
      turanNumber 3 bergeK4WithoutExpansion 6 = 8) ∧
    ((balancedThreePartite 7).IsBergeFree completeGraphFour ∧
      (balancedThreePartite 7).IsFree bergeK4WithoutExpansion ∧
      #(balancedThreePartite 7).edges = 12 ∧
      bergeExtremalNumber 3 7 completeGraphFour = 12 ∧
      turanNumber 3 bergeK4WithoutExpansion 7 = 12) ∧
    ((balancedThreePartite 8).IsBergeFree completeGraphFour ∧
      (balancedThreePartite 8).IsFree bergeK4WithoutExpansion ∧
      #(balancedThreePartite 8).edges = 18 ∧
      bergeExtremalNumber 3 8 completeGraphFour = 18 ∧
      turanNumber 3 bergeK4WithoutExpansion 8 = 18) ∧
    ((balancedThreePartite 10).IsBergeFree completeGraphFour ∧
      (balancedThreePartite 10).IsFree bergeK4WithoutExpansion ∧
      #(balancedThreePartite 10).edges = 36 ∧
      bergeExtremalNumber 3 10 completeGraphFour = 36 ∧
      turanNumber 3 bergeK4WithoutExpansion 10 = 36) := by
  have mk_wit : ∀ n m : ℕ, 6 ≤ n → balancedPartiteCount n = m →
      (balancedThreePartite n).IsBergeFree completeGraphFour ∧
        (balancedThreePartite n).IsFree bergeK4WithoutExpansion ∧
        #(balancedThreePartite n).edges = m ∧
        bergeExtremalNumber 3 n completeGraphFour = m ∧
        turanNumber 3 bergeK4WithoutExpansion n = m := by
    intro n m hn hm
    have hbf := isBergeFree_balancedThreePartite n
    have hfw : (balancedThreePartite n).IsFree bergeK4WithoutExpansion :=
      isFree_bergeK4WithoutExpansion_iff.mpr fun hb ↦ (isBergeFree_iff.mp hbf) hb.containsBerge
    refine ⟨hbf, hfw, ?_, ?_, ?_⟩
    · rw [card_edges_balancedThreePartite, hm]
    · rw [theorem_one_bergeExtremalNumber_completeGraphFour hn, hm]
    · rw [corollary_two_turanNumber_bergeK4WithoutExpansion hn, hm]
  exact ⟨mk_wit 6 8 (by decide) (by decide),
    mk_wit 7 12 (by decide) (by decide),
    mk_wit 8 18 (by decide) (by decide),
    mk_wit 10 36 (by decide) (by decide)⟩

end Papers.arxiv_1807_11211
