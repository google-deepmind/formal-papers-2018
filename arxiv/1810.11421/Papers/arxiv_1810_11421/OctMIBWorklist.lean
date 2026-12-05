module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyle Kloster, Blair D. Sullivan, Andrew van
   der Poel, "Mining Maximal Induced Bicliques using Odd Cycle Transversals", arXiv:1810.11421,
   https://arxiv.org/abs/1810.11421. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_11421.OctMIBDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `OCT-MIB`: Subproblem Cardinality Bounds and Worklist Analysis

This module proves the `2 * mibCount G` cardinality bounds for all `OCT-MIB` subproblems (Rounds
1–3, bipartite phase, and OCT-internal MCB) together with soundness, peak-blueprint space bound
(`≤ 2 * mibCount G`), and expansion-budget bound (`≤ 2 * mibCount G * |S|`) for `octWorklist`.
Headline `OCT-MIB` theorems are proved in `Papers.arxiv_1810_11421.OctMIB`.

## Main results

- `Papers.arxiv_1810_11421.card_le_two_mul_edgeFinset_of_hasNoIsolates`,
  `Papers.arxiv_1810_11421.one_le_mibCount_of_hasNoIsolates`: isolate-free graph bounds.
- `Papers.arxiv_1810_11421.card_mis_neighbor_le_two_mul_mibCount`,
  `Papers.arxiv_1810_11421.mcbCount_round2_le_two_mul_mibCount`,
  `Papers.arxiv_1810_11421.mcbCount_round3_le_two_mul_mibCount`,
  `Papers.arxiv_1810_11421.mcbCount_bipartite_le_two_mul_mibCount`,
  `Papers.arxiv_1810_11421.mcbCount_octInternal_le_two_mul_mibCount`:
  injective bounds into `orientedMibFinset G`.
- `Papers.arxiv_1810_11421.octWorklist_run_spec`: soundness, `≤ 2 * mibCount G` peak blueprints,
  and `≤ 2 * mibCount G * xs.length` total expansions for `octWorklist`.
-/

public section

namespace Papers.arxiv_1810_11421

open SimpleGraph Cslib.Algorithms.Lean

section GraphHelperBounds

variable {V : Type*} [Fintype V]

/-- In a graph with no isolated vertices, `|V| ≤ 2 * |E|`. -/
theorem card_le_two_mul_edgeFinset_of_hasNoIsolates {G : SimpleGraph V} [DecidableRel G.Adj]
    (hnoIso : HasNoIsolates G) :
    Fintype.card V ≤ 2 * G.edgeFinset.card := by
  classical
  have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  rw [← hsum]
  calc Fintype.card V = ∑ _v : V, 1 := by simp
    _ ≤ ∑ v : V, G.degree v := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      obtain ⟨w, hvw⟩ := hasNoIsolates_iff.mp hnoIso v
      exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset v w).mpr hvw⟩

/-- A nonempty graph with no isolated vertices has at least one maximal induced biclique. -/
theorem one_le_mibCount_of_hasNoIsolates [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hnoIso : HasNoIsolates G) (hpos : 0 < Fintype.card V) :
    1 ≤ mibCount G := by
  have hneV : Nonempty V := Fintype.card_pos_iff.mp hpos
  obtain ⟨v⟩ := hneV
  obtain ⟨w, hvw⟩ := hasNoIsolates_iff.mp hnoIso v
  have hbic : IsInducedBiclique G {v} {w} := {
    left_nonempty := Finset.singleton_nonempty v
    right_nonempty := Finset.singleton_nonempty w
    left_indep := by
      intro a ha b hb hab _
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
      exact hab (ha.trans hb.symm)
    right_indep := by
      intro a ha b hb hab _
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
      exact hab (ha.trans hb.symm)
    complete := fun a ha b hb ↦ by
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; exact hvw
  }
  obtain ⟨A, B, _, _, hM⟩ := exists_isMaximalInducedBiclique_superset G hbic
  rw [mibCount_eq_card]
  exact Finset.card_pos.mpr ⟨s(A, B), mem_mibSet.mpr hM⟩

end GraphHelperBounds

section SubproblemBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every nonempty neighborhood `N(v)` has at most `2 * mibCount G` maximal independent sets. -/
theorem card_mis_neighbor_le_two_mul_mibCount {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} (hne : (G.neighborFinset v).Nonempty) :
    (maximalIndepFinsetsIn G (G.neighborFinset v)).card ≤ 2 * mibCount G := by
  rw [← card_orientedMibFinset_eq_two_mul_mibCount]
  let f : Finset V → Finset V × Finset V := fun I ↦
    if h : ({v} : Finset V) ⊆ commonNeigh G I ∧ G.IsIndepSet (({v} : Finset V) : Set V) then
      ((exists_isMaximalIndepIn_superset G h.1 h.2).choose, I)
    else ({v}, I)
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro I hI
    have hImis := (mem_maximalIndepFinsetsIn (G := G)).mp (Finset.mem_coe.mp hI)
    have hIne : I.Nonempty := isMaximalIndepIn_nonempty_of_nonempty hne hImis
    have hvSub : ({v} : Finset V) ⊆ commonNeigh G I := fun a ha ↦ by
      rw [Finset.mem_singleton.mp ha]
      exact mem_commonNeigh.mpr fun b hb ↦ (G.mem_neighborFinset v b).mp (hImis.subset hb)
    have hvInd : G.IsIndepSet (({v} : Finset V) : Set V) := fun a ha b hb hab _ ↦ by
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
      exact hab (ha.trans hb.symm)
    have hcond : ({v} : Finset V) ⊆ commonNeigh G I ∧ G.IsIndepSet (({v} : Finset V) : Set V) :=
      ⟨hvSub, hvInd⟩
    have hfI : f I = ((exists_isMaximalIndepIn_superset G hcond.1 hcond.2).choose, I) := by
      simp only [f, hcond, and_self, ↓reduceDIte]
    rw [Finset.mem_coe, hfI, mem_orientedMibFinset, isMaximalInducedBiclique_iff]
    set A := (exists_isMaximalIndepIn_superset G hcond.1 hcond.2).choose
    have hAspec := (exists_isMaximalIndepIn_superset G hcond.1 hcond.2).choose_spec
    have hvA : v ∈ A := hAspec.1 (Finset.mem_singleton_self v)
    refine ⟨⟨⟨v, hvA⟩, hIne, hAspec.2.isIndep, hImis.isIndep, fun a ha b hb ↦
      mem_commonNeigh.mp (hAspec.2.subset ha) b hb⟩,
      fun u huNot huInd huCN ↦ ?_, fun u huNot huInd huCN ↦ ?_⟩
    · obtain ⟨a, haA, hadj⟩ := hAspec.2.exists_adj u huCN huNot
      exact mem_indepFrom.mp huInd a haA hadj
    · have huv : u ∈ G.neighborFinset v :=
        (G.mem_neighborFinset v u).mpr (mem_commonNeigh.mp huCN v hvA).symm
      obtain ⟨b, hbI, hadj⟩ := hImis.exists_adj u huv huNot
      exact mem_indepFrom.mp huInd b hbI hadj
  · intro I₁ _ I₂ _ heq
    have h1 : (f I₁).2 = I₁ := by dsimp [f]; split_ifs <;> rfl
    have h2 : (f I₂).2 = I₂ := by dsimp [f]; split_ifs <;> rfl
    rw [← h1, ← h2, heq]

/-- Round 2 MCB count bound: for any `v ∈ O`, the MCB subproblem `(N̄_L(v), N(v) \ L)` has at most
`2 * mibCount G` maximal crossing bicliques. -/
theorem mcbCount_round2_le_two_mul_mibCount {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : OctDecomposition G) (v : V) :
    mcbCount G (D.L \ G.neighborFinset v) (G.neighborFinset v \ D.L) ≤ 2 * mibCount G := by
  have hXind : G.IsIndepSet ((D.L \ G.neighborFinset v : Finset V) : Set V) :=
    D.indep_L.mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  rw [mcbCount_eq_card, ← card_orientedMibFinset_eq_two_mul_mibCount]
  let f : Finset V × Finset V → Finset V × Finset V := fun p ↦
    if h : insert v p.1 ⊆ commonNeigh G p.2 ∧ G.IsIndepSet ((insert v p.1 : Finset V) : Set V) then
      ((exists_isMaximalIndepIn_superset G h.1 h.2).choose, p.2)
    else p
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro p hp
    have hM := (mem_mcbFinset hXind).mp (Finset.mem_coe.mp hp)
    obtain ⟨hAne, hBne, _, hBmis⟩ := (isMaximalCrossingBiclique_iff hXind).mp hM
    have hsub : insert v p.1 ⊆ commonNeigh G p.2 := fun a ha ↦ by
      rcases Finset.mem_insert.mp ha with haeq | ha1
      · rw [haeq]
        exact mem_commonNeigh.mpr fun b hb ↦
          (G.mem_neighborFinset v b).mp (Finset.mem_sdiff.mp (hM.crossing.right_subset hb)).1
      · exact mem_commonNeigh.mpr fun b hb ↦ hM.crossing.biclique.complete a ha1 b hb
    have hind : G.IsIndepSet ((insert v p.1 : Finset V) : Set V) := by
      intro a ha b hb hab hadj
      rw [Finset.mem_coe, Finset.mem_insert] at ha hb
      rcases ha with haeq | ha1 <;> rcases hb with hbeq | hb1
      · exact hab (haeq.trans hbeq.symm)
      · rw [haeq] at hadj
        exact (Finset.mem_sdiff.mp (hM.crossing.left_subset hb1)).2
          ((G.mem_neighborFinset v b).mpr hadj)
      · rw [hbeq] at hadj
        exact (Finset.mem_sdiff.mp (hM.crossing.left_subset ha1)).2
          ((G.mem_neighborFinset v a).mpr hadj.symm)
      · exact hM.crossing.biclique.left_indep ha1 hb1 hab hadj
    have hcond : insert v p.1 ⊆ commonNeigh G p.2 ∧
        G.IsIndepSet ((insert v p.1 : Finset V) : Set V) := ⟨hsub, hind⟩
    have hfp : f p = ((exists_isMaximalIndepIn_superset G hcond.1 hcond.2).choose, p.2) := by
      simp only [f, hcond, and_self, ↓reduceDIte]
    rw [Finset.mem_coe, hfp, mem_orientedMibFinset, isMaximalInducedBiclique_iff]
    set A := (exists_isMaximalIndepIn_superset G hcond.1 hcond.2).choose
    have hAspec := (exists_isMaximalIndepIn_superset G hcond.1 hcond.2).choose_spec
    have hvA : v ∈ A := hAspec.1 (Finset.mem_insert_self v p.1)
    have hp1A : p.1 ⊆ A := (Finset.subset_insert v p.1).trans hAspec.1
    refine ⟨⟨⟨v, hvA⟩, hBne, hAspec.2.isIndep, hBmis.isIndep, fun a ha b hb ↦
      mem_commonNeigh.mp (hAspec.2.subset ha) b hb⟩,
      fun u huNot huInd huCN ↦ ?_, fun u huNot huInd huCN ↦ ?_⟩
    · obtain ⟨a, haA, hadj⟩ := hAspec.2.exists_adj u huCN huNot
      exact mem_indepFrom.mp huInd a haA hadj
    · have huv : u ∈ G.neighborFinset v :=
        (G.mem_neighborFinset v u).mpr (mem_commonNeigh.mp huCN v hvA).symm
      have huNotL : u ∉ D.L := by
        intro huL
        obtain ⟨a, ha1⟩ := hAne
        have haL : a ∈ D.L := (Finset.mem_sdiff.mp (hM.crossing.left_subset ha1)).1
        have hadj : G.Adj u a := mem_commonNeigh.mp huCN a (hp1A ha1)
        exact D.indep_L huL haL (G.ne_of_adj hadj) hadj
      have huU : u ∈ (G.neighborFinset v \ D.L) ∩ commonNeigh G p.1 :=
        Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨huv, huNotL⟩,
          commonNeigh_anti hp1A huCN⟩
      obtain ⟨b, hb2, hadj⟩ := hBmis.exists_adj u huU huNot
      exact mem_indepFrom.mp huInd b hb2 hadj
  · intro p₁ hp₁ p₂ hp₂ heq
    have hM₁ := (mem_mcbFinset hXind).mp (Finset.mem_coe.mp hp₁)
    have hM₂ := (mem_mcbFinset hXind).mp (Finset.mem_coe.mp hp₂)
    have hsnd : ∀ p, (f p).2 = p.2 := fun p ↦ by dsimp [f]; split_ifs <;> rfl
    have h2eq : p₁.2 = p₂.2 := by rw [← hsnd p₁, ← hsnd p₂, heq]
    have hA1 := ((isMaximalCrossingBiclique_iff hXind).mp hM₁).2.2.1
    have hA2 := ((isMaximalCrossingBiclique_iff hXind).mp hM₂).2.2.1
    have h1eq : p₁.1 = p₂.1 := by rw [hA1, hA2, h2eq]
    exact Prod.ext h1eq h2eq

/-- Round 3 MCB count bound: for any `v`, the MCB subproblem `(N̄_R(v), N(v) \ R)` has at most
`2 * mibCount G` maximal crossing bicliques. -/
theorem mcbCount_round3_le_two_mul_mibCount {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : OctDecomposition G) (v : V) :
    mcbCount G (D.R \ G.neighborFinset v) (G.neighborFinset v \ D.R) ≤ 2 * mibCount G := by
  let D' : OctDecomposition G := {
    L := D.R
    R := D.L
    O := D.O
    indep_L := D.indep_R
    indep_R := D.indep_L
    disjoint_LR := D.disjoint_LR.symm
    disjoint_LO := D.disjoint_RO
    disjoint_RO := D.disjoint_LO
    union_eq_univ := by rw [← D.union_eq_univ]; ext x; simp; tauto
  }
  exact mcbCount_round2_le_two_mul_mibCount D' v

/-- Bipartite-phase MCB count bound: `mcbCount G D.L D.R ≤ 2 * mibCount G`. -/
theorem mcbCount_bipartite_le_two_mul_mibCount {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : OctDecomposition G) :
    mcbCount G D.L D.R ≤ 2 * mibCount G := by
  rw [mcbCount_eq_card, ← card_orientedMibFinset_eq_two_mul_mibCount]
  let f : Finset V × Finset V → Finset V × Finset V := fun p ↦
    if h : IsInducedBiclique G p.1 p.2 then
      let A := (exists_isMaximalInducedBiclique_superset G h).choose
      let B := (exists_isMaximalInducedBiclique_superset G h).choose_spec.choose
      (A, B)
    else p
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro p hp
    have hM := (mem_mcbFinset D.indep_L).mp (Finset.mem_coe.mp hp)
    have hbic := hM.crossing.biclique
    have hspec := (exists_isMaximalInducedBiclique_superset G hbic).choose_spec.choose_spec
    have hfp : f p = ((exists_isMaximalInducedBiclique_superset G hbic).choose,
        (exists_isMaximalInducedBiclique_superset G hbic).choose_spec.choose) := by
      simp only [f, hbic, ↓reduceDIte]
    rw [Finset.mem_coe, hfp, mem_orientedMibFinset]
    exact hspec.2.2
  · intro p₁ hp₁ p₂ hp₂ heq
    have hM₁ := (mem_mcbFinset D.indep_L).mp (Finset.mem_coe.mp hp₁)
    have hM₂ := (mem_mcbFinset D.indep_L).mp (Finset.mem_coe.mp hp₂)
    have hrec : ∀ p, IsMaximalCrossingBiclique G D.L D.R p.1 p.2 →
        (f p).1 ∩ D.L = p.1 ∧ (f p).2 ∩ D.R = p.2 := by
      intro p hM
      have hbic := hM.crossing.biclique
      have hfp : f p = ((exists_isMaximalInducedBiclique_superset G hbic).choose,
          (exists_isMaximalInducedBiclique_superset G hbic).choose_spec.choose) := by
        simp only [f, hbic, ↓reduceDIte]
      rw [hfp]
      set A := (exists_isMaximalInducedBiclique_superset G hbic).choose
      set B := (exists_isMaximalInducedBiclique_superset G hbic).choose_spec.choose
      have hsp := (exists_isMaximalInducedBiclique_superset G hbic).choose_spec.choose_spec
      obtain ⟨_, _, hAeq, hBmis⟩ := (isMaximalCrossingBiclique_iff D.indep_L).mp hM
      constructor
      · apply Finset.Subset.antisymm
        · intro a ha
          obtain ⟨haA, haL⟩ := Finset.mem_inter.mp ha
          rw [hAeq]
          exact Finset.mem_inter.mpr ⟨haL, mem_commonNeigh.mpr fun b hb ↦
            hsp.2.2.biclique.complete a haA b (hsp.2.1 hb)⟩
        · exact Finset.subset_inter hsp.1 hM.crossing.left_subset
      · have hinter := inter_eq_of_isMaximalIndepIn hBmis hsp.2.2.biclique.right_indep hsp.2.1
        dsimp only
        calc B ∩ D.R = B ∩ (D.R ∩ commonNeigh G p.1) := by
              ext b
              simp only [Finset.mem_inter]
              exact ⟨fun ⟨hbB, hbR⟩ ↦ ⟨hbB, hbR, mem_commonNeigh.mpr fun a ha ↦
                (hsp.2.2.biclique.complete a (hsp.1 ha) b hbB).symm⟩,
                fun ⟨hbB, hbR, _⟩ ↦ ⟨hbB, hbR⟩⟩
          _ = p.2 := hinter
    have h1 := hrec p₁ hM₁
    have h2 := hrec p₂ hM₂
    exact Prod.ext (by rw [← h1.1, ← h2.1, heq]) (by rw [← h1.2, ← h2.2, heq])

/-- OCT-internal MCB count bound (used by `octmibRepaired`): for any independent set `S ⊆ D.O`,
`mcbCount G S (D.O \ S) ≤ 2 * mibCount G`. -/
theorem mcbCount_octInternal_le_two_mul_mibCount {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : OctDecomposition G) {S : Finset V} (hSind : G.IsIndepSet (S : Set V)) :
    mcbCount G S (D.O \ S) ≤ 2 * mibCount G := by
  rw [mcbCount_eq_card, ← card_orientedMibFinset_eq_two_mul_mibCount]
  let f : Finset V × Finset V → Finset V × Finset V := fun p ↦
    if h : IsInducedBiclique G p.1 p.2 then
      let A := (exists_isMaximalInducedBiclique_superset G h).choose
      let B := (exists_isMaximalInducedBiclique_superset G h).choose_spec.choose
      (A, B)
    else p
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro p hp
    have hM := (mem_mcbFinset hSind).mp (Finset.mem_coe.mp hp)
    have hbic := hM.crossing.biclique
    have hspec := (exists_isMaximalInducedBiclique_superset G hbic).choose_spec.choose_spec
    have hfp : f p = ((exists_isMaximalInducedBiclique_superset G hbic).choose,
        (exists_isMaximalInducedBiclique_superset G hbic).choose_spec.choose) := by
      simp only [f, hbic, ↓reduceDIte]
    rw [Finset.mem_coe, hfp, mem_orientedMibFinset]
    exact hspec.2.2
  · intro p₁ hp₁ p₂ hp₂ heq
    have hM₁ := (mem_mcbFinset hSind).mp (Finset.mem_coe.mp hp₁)
    have hM₂ := (mem_mcbFinset hSind).mp (Finset.mem_coe.mp hp₂)
    have hrec : ∀ p, IsMaximalCrossingBiclique G S (D.O \ S) p.1 p.2 →
        (f p).1 ∩ S = p.1 ∧ (f p).2 ∩ (D.O \ S) = p.2 := by
      intro p hM
      have hbic := hM.crossing.biclique
      have hfp : f p = ((exists_isMaximalInducedBiclique_superset G hbic).choose,
          (exists_isMaximalInducedBiclique_superset G hbic).choose_spec.choose) := by
        simp only [f, hbic, ↓reduceDIte]
      rw [hfp]
      set A := (exists_isMaximalInducedBiclique_superset G hbic).choose
      set B := (exists_isMaximalInducedBiclique_superset G hbic).choose_spec.choose
      have hsp := (exists_isMaximalInducedBiclique_superset G hbic).choose_spec.choose_spec
      obtain ⟨_, _, hAeq, hBmis⟩ := (isMaximalCrossingBiclique_iff hSind).mp hM
      constructor
      · apply Finset.Subset.antisymm
        · intro a ha
          obtain ⟨haA, haS⟩ := Finset.mem_inter.mp ha
          rw [hAeq]
          exact Finset.mem_inter.mpr ⟨haS, mem_commonNeigh.mpr fun b hb ↦
            hsp.2.2.biclique.complete a haA b (hsp.2.1 hb)⟩
        · exact Finset.subset_inter hsp.1 hM.crossing.left_subset
      · have hinter := inter_eq_of_isMaximalIndepIn hBmis hsp.2.2.biclique.right_indep hsp.2.1
        dsimp only
        calc B ∩ (D.O \ S) = B ∩ ((D.O \ S) ∩ commonNeigh G p.1) := by
              ext b
              simp only [Finset.mem_inter]
              exact ⟨fun ⟨hbB, hbOS⟩ ↦ ⟨hbB, hbOS, mem_commonNeigh.mpr fun a ha ↦
                (hsp.2.2.biclique.complete a (hsp.1 ha) b hbB).symm⟩,
                fun ⟨hbB, hbOS, _⟩ ↦ ⟨hbB, hbOS⟩⟩
          _ = p.2 := hinter
    have h1 := hrec p₁ hM₁
    have h2 := hrec p₂ hM₂
    exact Prod.ext (by rw [← h1.1, ← h2.1, heq]) (by rw [← h1.2, ← h2.2, heq])

end SubproblemBounds

section OctWorklistProofs

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem octPrefixAntichain_push_children {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : OctDecomposition G} {xs : List V} (hxs : xs.Nodup)
    (hSind : G.IsIndepSet (xs.toFinset : Set V))
    {H : OctBag V} {Trest : List (OctBag V)} (hH : SoundOctBag G D xs H)
    (hanti : OctPrefixAntichain (H :: Trest)) (costExp : ℕ) :
    OctPrefixAntichain
      ((octExpandBagAux G costExp H.sI H.bps H.oIF H.sW 0 H.sP).ret.1 ++ Trest) := by
  have hbag := octExpandBagAux_spec costExp hxs hSind hH 0 (Nat.zero_le _)
  simp only [List.drop_zero, List.take_zero, List.toFinset_nil, Finset.union_empty] at hbag
  have hanti_split := octPrefixAntichain_cons.mp hanti
  rw [octPrefixAntichain_append]
  refine ⟨hbag.2.1, hanti_split.2, fun C hC K hK ↦ ?_⟩
  obtain ⟨_, j, hj, _, hCsI, _⟩ := hbag.1 C hC
  have hHK := hanti_split.1 K hK
  rw [hCsI]
  constructor
  · intro hp; exact hHK.1 ((List.prefix_append H.sI [H.sW[j]'hj]).trans hp)
  · intro hp
    rcases prefix_append_singleton_iff.mp hp with h1 | h2
    · exact hHK.2 h1
    · exact hHK.1 (h2 ▸ List.prefix_append H.sI [H.sW[j]'hj])

private lemma octBagIdx_child_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : OctDecomposition G} {xs : List V} (hxs : xs.Nodup) {H K : OctBag V}
    (hVH : SoundOctBag G D xs H) (hVK : SoundOctBag G D xs K)
    {j : ℕ} (hj : j < H.sW.length) (hKsI : K.sI = H.sI ++ [H.sW[j]'hj]) :
    octBagIdx xs K = octBagIdx xs H + 1 + j := by
  have hidxj : octBagIdx xs H + 1 + j < xs.length := by
    rw [hVH.sW_eq, List.length_drop] at hj; omega
  have hw_eq : H.sW[j]'hj = xs[octBagIdx xs H + 1 + j]'hidxj := by
    simp only [hVH.sW_eq, List.getElem_drop]
  have hm : xs[octBagIdx xs K]'hVK.idx_lt ∈ H.sI ++ [H.sW[j]'hj] :=
    hKsI ▸ hVK.last_mem hVK.idx_lt
  rcases List.mem_append.mp hm with h1 | h2
  · exfalso
    have hsub := hVH.sI_sub (List.mem_toFinset.mpr h1)
    have hlt : octBagIdx xs K < octBagIdx xs H + 1 := by
      obtain ⟨t, ht, heq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hsub)
      have htlt : t < octBagIdx xs H + 1 := by rw [List.length_take] at ht; omega
      have hget : (xs.take (octBagIdx xs H + 1))[t] = xs[t]'(by omega) := List.getElem_take
      rw [hget] at heq
      have := (List.Nodup.getElem_inj_iff hxs).mp heq
      omega
    have hw_in : H.sW[j]'hj ∈ (xs.take (octBagIdx xs K + 1)).toFinset :=
      hVK.sI_sub (List.mem_toFinset.mpr (hKsI ▸ List.mem_append_right _ List.mem_cons_self))
    rw [hw_eq] at hw_in
    obtain ⟨t, ht, heq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hw_in)
    have htlt : t < octBagIdx xs K + 1 := by rw [List.length_take] at ht; omega
    have hget : (xs.take (octBagIdx xs K + 1))[t] = xs[t]'(by omega) := List.getElem_take
    rw [hget] at heq
    have := (List.Nodup.getElem_inj_iff hxs).mp heq
    omega
  · have hlast := List.mem_singleton.mp h2
    rw [hw_eq] at hlast
    exact (List.Nodup.getElem_inj_iff hxs).mp hlast

/-- Remaining expansion budget potential for `octWorklist`: pairs `(q, w) ∈ orientedMibFinset ×ˢ S`
still covered by some bag `H ∈ T`. -/
private def octBudget (G : SimpleGraph V) [DecidableRel G.Adj] (xs : List V)
    (T : List (OctBag V)) : Finset ((Finset V × Finset V) × V) :=
  (orientedMibFinset G ×ˢ xs.toFinset).filter fun q ↦
    ∃ H ∈ T, H.sI <+: xs.filter (fun u ↦ decide (u ∈ q.1.1)) ∧ q.2 ∈ H.sW

/-- Total blueprints stored in any sound prefix-antichain `OCT-MIB` worklist `T` is at most
`2 * mibCount G`. -/
private theorem octSum_bps_le_two_mul_mibCount {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : OctDecomposition G} {xs : List V} (hxs : xs.Nodup)
    (hSind : G.IsIndepSet (xs.toFinset : Set V))
    {T : List (OctBag V)} (hvalid : ∀ H ∈ T, SoundOctBag G D xs H)
    (hanti : OctPrefixAntichain T) :
    (T.map fun b ↦ b.bps.length).sum ≤ 2 * mibCount G := by
  let allPairs : List (OctBag V × OctBlueprint V) := T.flatMap fun H ↦ H.bps.map (H, ·)
  have hlen : allPairs.length = (T.map fun b ↦ b.bps.length).sum := by
    have haux : ∀ L : List (OctBag V),
        (L.flatMap fun H ↦ H.bps.map (H, ·)).length = (L.map fun b ↦ b.bps.length).sum := by
      intro L
      induction L with
      | nil => simp
      | cons H Ts ih => simp [ih]
    exact haux T
  let f : OctBag V × OctBlueprint V → Finset V × Finset V :=
    fun q ↦ octCanonMIB G xs.toFinset q.2.ifI q.2.ccI
  have hmap_nodup : (allPairs.map f).Nodup := by
    have haux : ∀ L : List (OctBag V), (∀ H ∈ L, SoundOctBag G D xs H) → OctPrefixAntichain L →
        ((L.flatMap fun H ↦ H.bps.map (H, ·)).map f).Nodup := by
      intro L
      induction L with
      | nil => intro _ _; simp
      | cons H Ts ih =>
        intro hV hA
        have hVH := hV H List.mem_cons_self
        have hAs := List.pairwise_cons.mp hA
        simp only [List.flatMap_cons, List.map_append, List.nodup_append]
        refine ⟨?_, ih (fun K hK ↦ hV K (List.mem_cons_of_mem H hK)) hAs.2, ?_⟩
        · have hnd := hVH.bps_nodup
          have hauxB : ∀ bps : List (OctBlueprint V), (∀ P ∈ bps, P ∈ H.bps) →
              (bps.map fun P ↦ (P.ccI, P.ifI)).Nodup →
              ((bps.map (H, ·)).map f).Nodup := by
            intro bps
            induction bps with
            | nil => intro _ _; simp
            | cons P Ps ihb =>
              intro hsub hndP
              obtain ⟨hnot, hndPs⟩ := List.nodup_cons.mp hndP
              simp only [List.map_cons, List.nodup_cons]
              refine ⟨?_, ihb (fun Q hQ ↦ hsub Q (List.mem_cons_of_mem P hQ)) hndPs⟩
              intro hm
              obtain ⟨⟨_, Q⟩, hQ1, hfEq⟩ := List.mem_map.mp hm
              obtain ⟨Q', hQ'Ps, heqQ⟩ := List.mem_map.mp hQ1
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj heqQ
              have hcanP := soundOctBag_bp_canonical hxs hSind hVH
                (hsub P List.mem_cons_self)
              have hcanQ := soundOctBag_bp_canonical hxs hSind hVH
                (hsub Q' (List.mem_cons_of_mem P hQ'Ps))
              have hcc : Q'.ccI = P.ccI := by
                rw [← hcanQ.2.1, ← hcanP.2.1]; exact congrArg Prod.snd hfEq
              have hif : Q'.ifI = P.ifI := by
                rw [← hcanQ.2.2.1, ← hcanP.2.2.1, congrArg Prod.fst hfEq]
              exact hnot (List.mem_map.mpr ⟨Q', hQ'Ps, Prod.ext hcc hif⟩)
          exact hauxB H.bps (fun _ h ↦ h) hnd
        · intro x hx y hy hxy
          subst hxy
          rw [List.mem_map] at hx hy
          obtain ⟨⟨H₁, P₁⟩, h1, hf1⟩ := hx
          obtain ⟨⟨H₂, P₂⟩, h2, hf2⟩ := hy
          obtain ⟨P₁', hP₁', heq1⟩ := List.mem_map.mp h1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq1
          obtain ⟨K, hK, h2'⟩ := List.mem_flatMap.mp h2
          obtain ⟨P₂', hP₂', heq2⟩ := List.mem_map.mp h2'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq2
          have hVK := hV K (List.mem_cons_of_mem H hK)
          have hcan1 := soundOctBag_bp_canonical hxs hSind hVH hP₁'
          have hcan2 := soundOctBag_bp_canonical hxs hSind hVK hP₂'
          have hqEq : octCanonMIB G xs.toFinset P₁'.ifI P₁'.ccI =
              octCanonMIB G xs.toFinset P₂'.ifI P₂'.ccI := hf1.trans hf2.symm
          have hpref1 : H.sI <+: xs.filter
              (fun u ↦ decide (u ∈ (octCanonMIB G xs.toFinset P₂'.ifI P₂'.ccI).1)) :=
            hqEq ▸ hcan1.2.2.2.2.1
          rcases prefix_or_prefix_of_prefix_same hpref1 hcan2.2.2.2.2.1 with h12 | h21
          · exact (hAs.1 K hK).1 h12
          · exact (hAs.1 K hK).2 h21
    exact haux T hvalid hanti
  have hsub : (allPairs.map f).toFinset ⊆ orientedMibFinset G := by
    intro q hq
    obtain ⟨⟨H, P⟩, hHP, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    obtain ⟨H', hH', hmem'⟩ := List.mem_flatMap.mp hHP
    obtain ⟨P', hP', heq⟩ := List.mem_map.mp hmem'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact mem_orientedMibFinset.mpr
      (soundOctBag_bp_canonical hxs hSind (hvalid H' hH') hP').1
  rw [← hlen, ← List.length_map f, ← List.toFinset_card_of_nodup hmap_nodup,
    ← card_orientedMibFinset_eq_two_mul_mibCount]
  exact Finset.card_le_card hsub

/-- Master worklist theorem for `octWorklist`: soundness, `peakBlueprints ≤ 2 * mibCount G`, and
`totalExpansions ≤ #(octBudget G xs T)`. -/
private theorem octWorklist_spec {G : SimpleGraph V} [DecidableRel G.Adj] (costExp : ℕ)
    {D : OctDecomposition G} {xs : List V} (hxs : xs.Nodup)
    (hSind : G.IsIndepSet (xs.toFinset : Set V)) :
    ∀ (W : ℕ) (T : List (OctBag V)), (T.map fun b ↦ 2 ^ b.sW.length).sum ≤ W →
      (∀ H ∈ T, SoundOctBag G D xs H) →
      OctPrefixAntichain T →
      let res := (octWorklist G costExp T).ret
      (∀ p ∈ res.mibs, IsMaximalInducedBiclique G p.1 p.2) ∧
      res.peakBlueprints ≤ 2 * mibCount G ∧
      res.totalExpansions ≤ (octBudget G xs T).card := by
  intro W
  induction W with
  | zero =>
    intro T hW _ _
    cases T with
    | nil => rw [octWorklist_nil]; simp
    | cons H Trest =>
      exfalso
      simp only [List.map_cons, List.sum_cons] at hW
      have hpos : 0 < 2 ^ H.sW.length := Nat.pos_of_ne_zero (by positivity)
      omega
  | succ W ih =>
    intro T hW hvalid hanti
    cases T with
    | nil => rw [octWorklist_nil]; simp
    | cons H Trest =>
      have hVH := hvalid H List.mem_cons_self
      have hVTrest : ∀ K ∈ Trest, SoundOctBag G D xs K := fun K hK ↦
        hvalid K (List.mem_cons_of_mem H hK)
      have hpartH := soundOctBag_partition hxs hVH
      have hbag := octExpandBagAux_spec costExp hxs hSind hVH 0 (Nat.zero_le _)
      simp only [List.drop_zero, List.take_zero, List.toFinset_nil, Finset.union_empty] at hbag
      set expRes := (octExpandBagAux G costExp H.sI H.bps H.oIF H.sW 0 H.sP).ret
      set T' := expRes.1 ++ Trest
      have hW' : (T'.map fun b ↦ 2 ^ b.sW.length).sum ≤ W := by
        have hlt : (expRes.1.map fun b ↦ 2 ^ b.sW.length).sum < 2 ^ H.sW.length :=
          octExpandBagAux_weight_lt G costExp H.sI H.bps H.oIF H.sW 0 H.sP
        simp only [T', List.map_append, List.sum_append]
        simp only [List.map_cons, List.sum_cons] at hW
        omega
      have hVT' : ∀ K ∈ T', SoundOctBag G D xs K := fun K hK ↦
        (List.mem_append.mp hK).elim (fun h1 ↦ (hbag.1 K h1).1) (hVTrest K)
      have hanti' : OctPrefixAntichain T' :=
        octPrefixAntichain_push_children hxs hSind hVH hanti costExp
      have hrec := ih T' hW' hVT' hanti'
      have hstep : (octWorklist G costExp (H :: Trest)).ret =
          ⟨expRes.2.1 ++ (octWorklist G costExp T').ret.mibs,
           max (((H :: Trest).map fun b ↦ b.bps.length).sum)
             (octWorklist G costExp T').ret.peakBlueprints,
           expRes.2.2 + (octWorklist G costExp T').ret.totalExpansions⟩ := by
        rw [octWorklist_cons]
      dsimp only
      rw [hstep]
      have hanti_split := List.pairwise_cons.mp hanti
      refine ⟨fun p hp ↦ (List.mem_append.mp hp).elim (hbag.2.2.2.1 p) (hrec.1 p),
        max_le (octSum_bps_le_two_mul_mibCount hxs hSind hvalid hanti) hrec.2.1, ?_⟩
      -- Expansion budget potential step
      let spent : Finset ((Finset V × Finset V) × V) :=
        (Finset.range H.sW.length).biUnion fun j ↦
          if hj : j < H.sW.length then
            ((H.bps.filter fun P ↦
              match P.nextIdx with | none => true | some j₀ => decide (j ≤ j₀)).toFinset).image
              fun P ↦ (octCanonMIB G xs.toFinset P.ifI P.ccI, H.sW[j]'hj)
          else ∅
      have hspent_card : spent.card = expRes.2.2 := by
        rw [hbag.2.2.2.2, Nat.Ico_zero_eq_range, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjlt : j < H.sW.length := Finset.mem_range.mp hj
          simp only [hjlt, ↓reduceDIte]
          rw [Finset.card_image_of_injOn]
          · exact List.toFinset_card_of_nodup ((hVH.bps_nodup.of_map _).filter _)
          · intro P₁ hP₁f P₂ hP₂f heq
            have hqEq : octCanonMIB G xs.toFinset P₁.ifI P₁.ccI =
                octCanonMIB G xs.toFinset P₂.ifI P₂.ccI := congrArg Prod.fst heq
            have hP₁ : P₁ ∈ H.bps := (List.mem_filter.mp (List.mem_toFinset.mp hP₁f)).1
            have hP₂ : P₂ ∈ H.bps := (List.mem_filter.mp (List.mem_toFinset.mp hP₂f)).1
            have hcan1 := soundOctBag_bp_canonical hxs hSind hVH hP₁
            have hcan2 := soundOctBag_bp_canonical hxs hSind hVH hP₂
            have hcc : P₁.ccI = P₂.ccI := by
              rw [← hcan1.2.1, ← hcan2.2.1, hqEq]
            have hif : P₁.ifI = P₂.ifI := by
              rw [← hcan1.2.2.1, ← hcan2.2.2.1, hqEq]
            have hs1 := hVH.bps_sound P₁ hP₁
            have hs2 := hVH.bps_sound P₂ hP₂
            ext <;> simp [hif, hcc, hs1.2.2.1, hs2.2.2.1, hs1.2.2.2.2.1, hs2.2.2.2.2.1,
              hs1.2.2.2.2.2.2.2, hs2.2.2.2.2.2.2.2]
        · intro j₁ hj₁ j₂ hj₂ hne
          have h1lt : j₁ < H.sW.length := Finset.mem_range.mp hj₁
          have h2lt : j₂ < H.sW.length := Finset.mem_range.mp hj₂
          simp only [h1lt, h2lt, ↓reduceDIte, Finset.disjoint_left, Finset.mem_image]
          rintro q ⟨P₁, _, rfl⟩ ⟨P₂, _, heq⟩
          have hwEq : H.sW[j₂]'h2lt = H.sW[j₁]'h1lt := congrArg Prod.snd heq
          exact hne ((List.Nodup.getElem_inj_iff hpartH.2.2.2.2.2.2.2).mp hwEq).symm
      have hspent_sub : spent ⊆ octBudget G xs (H :: Trest) := by
        intro q hq
        obtain ⟨j, hj, hq'⟩ := Finset.mem_biUnion.mp hq
        have hjlt : j < H.sW.length := Finset.mem_range.mp hj
        simp only [hjlt, ↓reduceDIte, Finset.mem_image, List.mem_toFinset, List.mem_filter] at hq'
        obtain ⟨P, ⟨hP, _⟩, rfl⟩ := hq'
        have hcan := soundOctBag_bp_canonical hxs hSind hVH hP
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_orientedMibFinset.mpr hcan.1,
          hpartH.2.1 (List.mem_toFinset.mpr (List.getElem_mem hjlt))⟩,
          H, List.mem_cons_self, hcan.2.2.2.2.1, List.getElem_mem hjlt⟩
      have hT'_sub : octBudget G xs T' ⊆ octBudget G xs (H :: Trest) := by
        intro q hq
        obtain ⟨hprod, K, hKT', hprefK, hqW⟩ := Finset.mem_filter.mp hq
        refine Finset.mem_filter.mpr ⟨hprod, ?_⟩
        rcases List.mem_append.mp hKT' with hKC | hKTr
        · obtain ⟨hVK, j, hj, _, hKsI, _⟩ := hbag.1 K hKC
          have hprefH : H.sI <+: xs.filter (fun u ↦ decide (u ∈ q.1.1)) :=
            (hbag.2.2.1 K hKC).1.trans hprefK
          have hKidx := octBagIdx_child_eq hxs hVH hVK hj hKsI
          have hWsub : K.sW ⊆ H.sW := by
            rw [hVK.sW_eq, hKidx, hVH.sW_eq]
            intro u hu
            obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hu
            rw [List.getElem_drop]
            have hlen : (j + 1) + t < (xs.drop (octBagIdx xs H + 1)).length := by
              rw [List.length_drop] at ht ⊢; omega
            have hget : (xs.drop (octBagIdx xs H + 1))[(j + 1) + t]'hlen =
                xs[octBagIdx xs H + 1 + j + 1 + t]'(by rw [List.length_drop] at ht; omega) := by
              rw [List.getElem_drop]; congr 1; omega
            exact hget ▸ List.getElem_mem hlen
          exact ⟨H, List.mem_cons_self, hprefH, hWsub hqW⟩
        · exact ⟨K, List.mem_cons_of_mem H hKTr, hprefK, hqW⟩
      have hdisj_sp : Disjoint spent (octBudget G xs T') := by
        rw [Finset.disjoint_left]
        intro q hqS hqT'
        obtain ⟨j, hj, hq'⟩ := Finset.mem_biUnion.mp hqS
        have hjlt : j < H.sW.length := Finset.mem_range.mp hj
        simp only [hjlt, ↓reduceDIte, Finset.mem_image, List.mem_toFinset, List.mem_filter] at hq'
        obtain ⟨P, ⟨hP, hnoskip⟩, rfl⟩ := hq'
        obtain ⟨_, K, hKT', hprefK, hwK⟩ := Finset.mem_filter.mp hqT'
        have hcan := soundOctBag_bp_canonical hxs hSind hVH hP
        rcases List.mem_append.mp hKT' with hKC | hKTr
        · obtain ⟨hVK, j', hj', _, hKsI, _⟩ := hbag.1 K hKC
          cases hnx : P.nextIdx with
          | none =>
            have hnil := hcan.2.2.2.2.2.1 hnx
            have hfilt_eq :
                xs.filter (fun u ↦ decide (u ∈ (octCanonMIB G xs.toFinset P.ifI P.ccI).1)) =
                  H.sI := by
              rw [hcan.2.2.2.1, hnil, List.append_nil]
            rw [hfilt_eq, hKsI] at hprefK
            have := hprefK.length_le
            simp at this
          | some j₀ =>
            rw [hnx] at hnoskip
            have hj_le_j₀ : j ≤ j₀ := of_decide_eq_true hnoskip
            obtain ⟨hj₀, hcons⟩ := hcan.2.2.2.2.2.2 j₀ hnx
            rw [hcons, hKsI] at hprefK
            have hhead : [H.sW[j']'hj'] <+: H.sW[j₀]'hj₀ ::
                (H.sW.drop (j₀ + 1)).filter
                  (fun u ↦ decide (u ∈ (octCanonMIB G xs.toFinset P.ifI P.ccI).1)) :=
              (List.prefix_append_right_inj H.sI).mp hprefK
            obtain ⟨t, ht⟩ := hhead
            simp only [List.singleton_append, List.cons.injEq] at ht
            have hj'eq : j' = j₀ := (List.Nodup.getElem_inj_iff hpartH.2.2.2.2.2.2.2).mp ht.1
            have hKidx := octBagIdx_child_eq hxs hVH hVK hj' hKsI
            have hKw : K.sW = H.sW.drop (j₀ + 1) := by
              rw [hVK.sW_eq, hKidx, hj'eq, hVH.sW_eq, List.drop_drop]; congr 1
            rw [hKw] at hwK
            obtain ⟨t, ht, heq⟩ := List.mem_iff_getElem.mp hwK
            rw [List.getElem_drop] at heq
            have := (List.Nodup.getElem_inj_iff hpartH.2.2.2.2.2.2.2).mp heq
            omega
        · rcases prefix_or_prefix_of_prefix_same hcan.2.2.2.2.1 hprefK with h1 | h2
          · exact (hanti_split.1 K hKTr).1 h1
          · exact (hanti_split.1 K hKTr).2 h2
      have hsum_le :
          spent.card + (octBudget G xs T').card ≤ (octBudget G xs (H :: Trest)).card := by
        rw [← Finset.card_union_of_disjoint hdisj_sp]
        exact Finset.card_le_card (Finset.union_subset hspent_sub hT'_sub)
      have hrec_exp := hrec.2.2
      dsimp only
      omega


/-- Soundness, peak-blueprint bound (`≤ 2 * mibCount G`), and total-expansion bound
(`≤ 2 * mibCount G * xs.length`) for `octWorklist` starting from any sound prefix-antichain
worklist `T`. -/
theorem octWorklist_run_spec {G : SimpleGraph V} [DecidableRel G.Adj] (costExp : ℕ)
    {D : OctDecomposition G} {xs : List V} (hxs : xs.Nodup)
    (hSind : G.IsIndepSet (xs.toFinset : Set V)) {T : List (OctBag V)}
    (hvalid : ∀ H ∈ T, SoundOctBag G D xs H) (hanti : OctPrefixAntichain T) :
    let res := (octWorklist G costExp T).ret
    (∀ p ∈ res.mibs, IsMaximalInducedBiclique G p.1 p.2) ∧
    res.peakBlueprints ≤ 2 * mibCount G ∧
    res.totalExpansions ≤ 2 * mibCount G * xs.length := by
  have hwork := octWorklist_spec costExp hxs hSind _ T le_rfl hvalid hanti
  have hbud : (octBudget G xs T).card ≤ 2 * mibCount G * xs.length := by
    calc (octBudget G xs T).card
        ≤ (orientedMibFinset G ×ˢ xs.toFinset).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = 2 * mibCount G * xs.length := by
          rw [Finset.card_product, card_orientedMibFinset_eq_two_mul_mibCount,
            List.toFinset_card_of_nodup hxs]
  exact ⟨hwork.1, hwork.2.1, hwork.2.2.trans hbud⟩

end OctWorklistProofs

end Papers.arxiv_1810_11421
