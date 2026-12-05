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

public import Papers.arxiv_1810_11421.OctMIBWorklist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `OCT-MIB`: Soundness, Partial Completeness, and Theorem `thm:octmibcomplexity`

This module proves soundness, partial completeness, and Theorem `thm:octmibcomplexity`
(Section 5 and Appendix B, `main.tex:507-511, 946-965`) of Kloster, Sullivan, and van der Poel
(`arXiv:1810.11421`) for the literal `OCT-MIB` algorithm defined in
`Papers.arxiv_1810_11421.OctMIBDefs`.

Counterexamples refuting full completeness (`thm:octmibcorrect`) for literal `OCT-MIB` and the
complexity-preserving repair `octmibRepaired` are proved in
`Papers.arxiv_1810_11421.OctMIBCounterexample`.

## Main results

- `Papers.arxiv_1810_11421.card_mis_neighbor_le_two_mul_mibCount`,
  `Papers.arxiv_1810_11421.mcbCount_round2_le_two_mul_mibCount`,
  `Papers.arxiv_1810_11421.mcbCount_round3_le_two_mul_mibCount`,
  `Papers.arxiv_1810_11421.mcbCount_bipartite_le_two_mul_mibCount`,
  `Papers.arxiv_1810_11421.mcbCount_octInternal_le_two_mul_mibCount`:
  injections bounding the MIS and MCB counts of every subproblem by `2 * mibCount G`.
- `Papers.arxiv_1810_11421.octmib_sound`: every biclique emitted by `octmib` is a genuine MIB.
- `Papers.arxiv_1810_11421.octmib_complete_bipartite`: every MIB contained in `L ∪ R` is found
  in the bipartite phase.
- `Papers.arxiv_1810_11421.octmib_complete_of_oct_singleton`: every MIB with a side intersecting
  `O` in a single vertex (and non-OCT part contained in `L` or `R`) is found during initialization.
- `Papers.arxiv_1810_11421.octmib_space_bound`: at most `2 * mibCount G` blueprints are stored
  simultaneously (`O(M * n)` space, `thm:octmibcomplexity`).
- `Papers.arxiv_1810_11421.octmib_time_bound`: `O(M * m * n * n_O^2 * I_O)` runtime bound
  (`thm:octmibcomplexity`) together with `I_O ≤ 3 ^ (n_O / 3)`.
- `Papers.arxiv_1810_11421.octmib_nonvacuity_witness`: non-degenerate joint non-vacuity witness.
-/

public section

namespace Papers.arxiv_1810_11421

open SimpleGraph Cslib.Algorithms.Lean

section OctInitAndMainProofs

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem octInitAux_spec {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : OctDecomposition G) (costStep costExp : ℕ)
    {ls rs os xs : List V} (hls : ls.Nodup) (hrs : rs.Nodup) (hos : os.Nodup) (hxs : xs.Nodup)
    (hlsEq : ls.toFinset = D.L) (hrsEq : rs.toFinset = D.R) (hosEq : os.toFinset = D.O)
    (hSsub : xs.toFinset ⊆ D.O) (hSind : G.IsIndepSet (xs.toFinset : Set V)) :
    ∀ (k : ℕ), k ≤ xs.length →
      let out :=
        octInitAux G D costStep costExp ls rs os xs.toFinset (xs.drop k) (xs.take k).toFinset
      (∀ H ∈ out.ret.1, SoundOctBag G D xs H ∧
        ∃ i, ∃ hi : i < xs.length, k ≤ i ∧ H.sI = [xs[i]'hi] ∧ H.bps ≠ []) ∧
      OctPrefixAntichain out.ret.1 ∧
      (∀ p ∈ out.ret.2.1, IsMaximalInducedBiclique G p.1 p.2) ∧
      out.ret.2.2 ≤ 2 * mibCount G ∧
      out.time ≤ (xs.length - k) *
        (Fintype.card V * (costStep + 1) * (2 * mibCount G) +
          2 * (Fintype.card V * Fintype.card V +
            2 * mibCount G * Fintype.card V * (D.O.card * (costStep + 1) + costExp))) ∧
      (∀ (i : ℕ) (hi : i < xs.length), k ≤ i → ∀ A B : Finset V,
        IsMaximalInducedBiclique G A B → A ∩ D.O = {xs[i]'hi} →
        (A \ D.O ⊆ D.L ∨ A \ D.O ⊆ D.R) → (A, B) ∈ out.ret.2.1) := by
  have hall_nd : (ls ++ rs ++ os).Nodup := by
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hls, hrs, fun a ha b hb hab ↦ ?_⟩, hos, fun a ha b hb hab ↦ ?_⟩
    · subst hab
      exact Finset.disjoint_left.mp D.disjoint_LR (hlsEq ▸ List.mem_toFinset.mpr ha)
        (hrsEq ▸ List.mem_toFinset.mpr hb)
    · subst hab
      rcases List.mem_append.mp ha with haL | haR
      · exact Finset.disjoint_left.mp D.disjoint_LO (hlsEq ▸ List.mem_toFinset.mpr haL)
          (hosEq ▸ List.mem_toFinset.mpr hb)
      · exact Finset.disjoint_left.mp D.disjoint_RO (hrsEq ▸ List.mem_toFinset.mpr haR)
          (hosEq ▸ List.mem_toFinset.mpr hb)
  have hall_fin : (ls ++ rs ++ os).toFinset = Finset.univ := by
    rw [List.toFinset_append, List.toFinset_append, hlsEq, hrsEq, hosEq, D.union_eq_univ]
  have hls_len : ls.length ≤ Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hls]; exact Finset.card_le_univ _
  have hrs_len : rs.length ≤ Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hrs]; exact Finset.card_le_univ _
  have hos_len : os.length = D.O.card := by
    rw [← List.toFinset_card_of_nodup hos, hosEq]
  intro k hk
  have haux : ∀ d : ℕ, ∀ k : ℕ, xs.length - k = d → k ≤ xs.length →
      let out :=
        octInitAux G D costStep costExp ls rs os xs.toFinset (xs.drop k) (xs.take k).toFinset
      (∀ H ∈ out.ret.1, SoundOctBag G D xs H ∧
        ∃ i, ∃ hi : i < xs.length, k ≤ i ∧ H.sI = [xs[i]'hi] ∧ H.bps ≠ []) ∧
      OctPrefixAntichain out.ret.1 ∧
      (∀ p ∈ out.ret.2.1, IsMaximalInducedBiclique G p.1 p.2) ∧
      out.ret.2.2 ≤ 2 * mibCount G ∧
      out.time ≤ (xs.length - k) *
        (Fintype.card V * (costStep + 1) * (2 * mibCount G) +
          2 * (Fintype.card V * Fintype.card V +
            2 * mibCount G * Fintype.card V * (D.O.card * (costStep + 1) + costExp))) ∧
      (∀ (i : ℕ) (hi : i < xs.length), k ≤ i → ∀ A B : Finset V,
        IsMaximalInducedBiclique G A B → A ∩ D.O = {xs[i]'hi} →
        (A \ D.O ⊆ D.L ∨ A \ D.O ⊆ D.R) → (A, B) ∈ out.ret.2.1) := by
    intro d
    induction d with
    | zero =>
      intro k hd hk
      have hkeq : k = xs.length := by omega
      subst hkeq
      dsimp only
      rw [List.drop_length, octInitAux_nil]
      simp only [TimeM.ret_pure, TimeM.time_pure, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, octPrefixAntichain_nil, Nat.zero_le, true_and]
      intro i hi hge; omega
    | succ d ih =>
      intro k hd hk
      have hklt : k < xs.length := by omega
      set v := xs[k]'hklt
      set vs := xs.drop (k + 1)
      set sPcur := (xs.take k).toFinset
      have hvS : v ∈ xs.toFinset := List.mem_toFinset.mpr (List.getElem_mem hklt)
      have hvO : v ∈ D.O := hSsub hvS
      have hdrop : xs.drop k = v :: vs := List.drop_eq_getElem_cons hklt
      have hins : insert v sPcur = (xs.take (k + 1)).toFinset := by
        ext x
        simp only [sPcur, List.mem_toFinset, Finset.mem_insert, List.take_add_one,
          List.getElem?_eq_getElem hklt, Option.toList_some, List.mem_append, List.mem_singleton]
        tauto
      have hrec := ih (k + 1) (by omega) (by omega)
      set oIF := (D.O \ xs.toFinset).filter fun u ↦ ¬ G.Adj v u
      set lrNonNeigh := (D.L ∪ D.R) \ G.neighborFinset v
      set nV := (ls ++ rs ++ os).filter fun u ↦ decide (G.Adj v u)
      set r1Run := tsukiyamaMIS G costStep nV
      set cands1 : List (Finset V × Finset V) :=
        (r1Run.ret.filter fun I ↦ decide (I.Nonempty ∧ ∀ u ∈ lrNonNeigh, u ∉ commonNeigh G I)).map
          fun I ↦ (∅, I)
      set x2 := ls.filter fun u ↦ decide (¬ G.Adj v u)
      set y2 := (rs.filter fun u ↦ decide (G.Adj v u)) ++ (os.filter fun u ↦ decide (G.Adj v u))
      set r2Run := mcbRun G costStep costExp x2 y2
      set cands2 : List (Finset V × Finset V) :=
        r2Run.ret.mcbs.map fun p ↦
          let nRplus := (D.R \ G.neighborFinset v).filter fun r ↦
            r ∈ indepFrom G p.1 ∧ r ∈ commonNeigh G p.2
          (p.1 ∪ nRplus, p.2)
      set x3 := rs.filter fun u ↦ decide (¬ G.Adj v u)
      set y3 := (ls.filter fun u ↦ decide (G.Adj v u)) ++ (os.filter fun u ↦ decide (G.Adj v u))
      set r3Run := mcbRun G costStep costExp x3 y3
      set cands3 : List (Finset V × Finset V) :=
        r3Run.ret.mcbs.filter fun p ↦
          decide (∀ l ∈ D.L \ G.neighborFinset v, ¬ (l ∈ indepFrom G p.1 ∧ l ∈ commonNeigh G p.2))
      set fRes := octFilterInit G v vs sPcur oIF (G.neighborFinset v) lrNonNeigh
        (cands1 ++ cands2 ++ cands3) ∅
      set recOut := octInitAux G D costStep costExp ls rs os xs.toFinset
        (xs.drop (k + 1)) (xs.take (k + 1)).toFinset
      set H0 : OctBag V := ⟨[v], vs, sPcur, oIF, fRes.1⟩
      -- Nodup & Finset characterizations for Rounds 1, 2, 3
      have hnV_nd : nV.Nodup := hall_nd.filter _
      have hnV_fin : nV.toFinset = G.neighborFinset v := by
        ext u
        simp only [nV, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
          G.mem_neighborFinset]
        have huAll : u ∈ ls ++ rs ++ os := List.mem_toFinset.mp (hall_fin ▸ Finset.mem_univ u)
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨huAll, h⟩⟩
      have hx2_nd : x2.Nodup := hls.filter _
      have hx2_fin : x2.toFinset = D.L \ G.neighborFinset v := by
        ext u
        simp only [x2, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_sdiff,
          G.mem_neighborFinset, ← hlsEq]
      have hx2_ind : G.IsIndepSet (x2.toFinset : Set V) :=
        D.indep_L.mono (Finset.coe_subset.mpr (hx2_fin ▸ Finset.sdiff_subset))
      have hy2_nd : y2.Nodup := by
        rw [List.nodup_append]
        refine ⟨hrs.filter _, hos.filter _, fun a ha b hb hab ↦ ?_⟩
        subst hab
        exact Finset.disjoint_left.mp D.disjoint_RO
          (hrsEq ▸ List.mem_toFinset.mpr (List.mem_filter.mp ha).1)
          (hosEq ▸ List.mem_toFinset.mpr (List.mem_filter.mp hb).1)
      have hy2_fin : y2.toFinset = G.neighborFinset v \ D.L := by
        ext u
        simp only [y2, List.toFinset_append, Finset.mem_union, List.mem_toFinset,
          List.mem_filter, decide_eq_true_eq, Finset.mem_sdiff, G.mem_neighborFinset]
        constructor
        · rintro (⟨huR, hvu⟩ | ⟨huO, hvu⟩)
          · exact ⟨hvu, Finset.disjoint_right.mp D.disjoint_LR (hrsEq ▸ List.mem_toFinset.mpr huR)⟩
          · exact ⟨hvu, Finset.disjoint_right.mp D.disjoint_LO (hosEq ▸ List.mem_toFinset.mpr huO)⟩
        · rintro ⟨hvu, huNotL⟩
          have hcov : u ∈ D.L ∪ D.R ∪ D.O := by rw [D.union_eq_univ]; exact Finset.mem_univ u
          rcases Finset.mem_union.mp hcov with huLR | huO
          · rcases Finset.mem_union.mp huLR with huL | huR
            · exact absurd huL huNotL
            · exact Or.inl ⟨List.mem_toFinset.mp (hrsEq.symm ▸ huR), hvu⟩
          · exact Or.inr ⟨List.mem_toFinset.mp (hosEq.symm ▸ huO), hvu⟩
      have hx3_nd : x3.Nodup := hrs.filter _
      have hx3_fin : x3.toFinset = D.R \ G.neighborFinset v := by
        ext u
        simp only [x3, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_sdiff,
          G.mem_neighborFinset, ← hrsEq]
      have hx3_ind : G.IsIndepSet (x3.toFinset : Set V) :=
        D.indep_R.mono (Finset.coe_subset.mpr (hx3_fin ▸ Finset.sdiff_subset))
      have hy3_nd : y3.Nodup := by
        rw [List.nodup_append]
        refine ⟨hls.filter _, hos.filter _, fun a ha b hb hab ↦ ?_⟩
        subst hab
        exact Finset.disjoint_left.mp D.disjoint_LO
          (hlsEq ▸ List.mem_toFinset.mpr (List.mem_filter.mp ha).1)
          (hosEq ▸ List.mem_toFinset.mpr (List.mem_filter.mp hb).1)
      have hy3_fin : y3.toFinset = G.neighborFinset v \ D.R := by
        ext u
        simp only [y3, List.toFinset_append, Finset.mem_union, List.mem_toFinset,
          List.mem_filter, decide_eq_true_eq, Finset.mem_sdiff, G.mem_neighborFinset]
        constructor
        · rintro (⟨huL, hvu⟩ | ⟨huO, hvu⟩)
          · exact ⟨hvu, Finset.disjoint_left.mp D.disjoint_LR (hlsEq ▸ List.mem_toFinset.mpr huL)⟩
          · exact ⟨hvu, Finset.disjoint_right.mp D.disjoint_RO (hosEq ▸ List.mem_toFinset.mpr huO)⟩
        · rintro ⟨hvu, huNotR⟩
          have hcov : u ∈ D.L ∪ D.R ∪ D.O := by rw [D.union_eq_univ]; exact Finset.mem_univ u
          rcases Finset.mem_union.mp hcov with huLR | huO
          · rcases Finset.mem_union.mp huLR with huL | huR
            · exact Or.inl ⟨List.mem_toFinset.mp (hlsEq.symm ▸ huL), hvu⟩
            · exact absurd huR huNotR
          · exact Or.inr ⟨List.mem_toFinset.mp (hosEq.symm ▸ huO), hvu⟩
      -- Every candidate (ifI, ccI) in cands1 ++ cands2 ++ cands3 is a sound induced biclique
      have hcands_sound : ∀ q ∈ cands1 ++ cands2 ++ cands3,
          q.2 ⊆ G.neighborFinset v ∧ q.1 ⊆ lrNonNeigh ∧ IsInducedBiclique G (insert v q.1) q.2 := by
        intro q hq
        rcases List.mem_append.mp hq with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · obtain ⟨I, hIf, rfl⟩ := List.mem_map.mp h1
            obtain ⟨hImem, hIcond⟩ := List.mem_filter.mp hIf
            have hImis : IsMaximalIndepIn G (G.neighborFinset v) I :=
              hnV_fin ▸ (tsukiyamaMIS_mem_iff G costStep hnV_nd I).mp hImem
            have hIne : I.Nonempty := (of_decide_eq_true hIcond).1
            refine ⟨hImis.subset, Finset.empty_subset _, ⟨⟨v, Finset.mem_insert_self v ∅⟩, hIne,
              ?_, hImis.isIndep, fun a ha b hb ↦ ?_⟩⟩
            · intro a ha b hb hab _
              simp only [Finset.mem_coe, Finset.mem_insert, Finset.notMem_empty, or_false] at ha hb
              exact hab (ha.trans hb.symm)
            · simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at ha
              rw [ha]; exact (G.mem_neighborFinset v b).mp (hImis.subset hb)
          · obtain ⟨p, hpM, rfl⟩ := List.mem_map.mp h2
            have hM := (mcbRun_mem_iff costStep costExp hx2_nd hy2_nd hx2_ind p).mp hpM
            rw [hx2_fin, hy2_fin] at hM
            set nRplus := (D.R \ G.neighborFinset v).filter fun r ↦
              r ∈ indepFrom G p.1 ∧ r ∈ commonNeigh G p.2
            refine ⟨hM.crossing.right_subset.trans Finset.sdiff_subset, ?_, ?_⟩
            · refine Finset.union_subset ?_ ?_
              · exact Finset.sdiff_subset_sdiff Finset.subset_union_left Finset.Subset.rfl
                  |>.trans' hM.crossing.left_subset
              · exact (Finset.filter_subset _ _).trans
                  (Finset.sdiff_subset_sdiff Finset.subset_union_right Finset.Subset.rfl)
            · refine ⟨⟨v, Finset.mem_insert_self _ _⟩, hM.crossing.biclique.right_nonempty,
                ?_, hM.crossing.biclique.right_indep, ?_⟩
              · intro a ha b hb hab hadj
                rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_union] at ha hb
                have hnoV : ∀ x ∈ p.1 ∪ nRplus, ¬ G.Adj v x := fun x hx hvx ↦ by
                  rcases Finset.mem_union.mp hx with hx1 | hx2
                  · exact (Finset.mem_sdiff.mp (hM.crossing.left_subset hx1)).2
                      ((G.mem_neighborFinset v x).mpr hvx)
                  · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx2).1).2
                      ((G.mem_neighborFinset v x).mpr hvx)
                rcases ha with rfl | (ha1 | ha2) <;> rcases hb with rfl | (hb1 | hb2)
                · exact hab rfl
                · exact hnoV b (Finset.mem_union_left _ hb1) hadj
                · exact hnoV b (Finset.mem_union_right _ hb2) hadj
                · exact hnoV a (Finset.mem_union_left _ ha1) hadj.symm
                · exact hM.crossing.biclique.left_indep ha1 hb1 hab hadj
                · exact mem_indepFrom.mp (Finset.mem_filter.mp hb2).2.1 a ha1 hadj.symm
                · exact hnoV a (Finset.mem_union_right _ ha2) hadj.symm
                · exact mem_indepFrom.mp (Finset.mem_filter.mp ha2).2.1 b hb1 hadj
                · exact D.indep_R (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha2).1).1
                    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb2).1).1 hab hadj
              · intro a ha b hb
                rw [Finset.mem_insert, Finset.mem_union] at ha
                rcases ha with rfl | (ha1 | ha2)
                · exact (G.mem_neighborFinset v b).mp
                    (Finset.mem_sdiff.mp (hM.crossing.right_subset hb)).1
                · exact hM.crossing.biclique.complete a ha1 b hb
                · exact mem_commonNeigh.mp (Finset.mem_filter.mp ha2).2.2 b hb
        · obtain ⟨hpM, _⟩ := List.mem_filter.mp h3
          have hM := (mcbRun_mem_iff costStep costExp hx3_nd hy3_nd hx3_ind q).mp hpM
          rw [hx3_fin, hy3_fin] at hM
          refine ⟨hM.crossing.right_subset.trans Finset.sdiff_subset,
            hM.crossing.left_subset.trans
              (Finset.sdiff_subset_sdiff Finset.subset_union_right Finset.Subset.rfl),
            ⟨⟨v, Finset.mem_insert_self _ _⟩, hM.crossing.biclique.right_nonempty,
              ?_, hM.crossing.biclique.right_indep, ?_⟩⟩
          · intro a ha b hb hab hadj
            rw [Finset.mem_coe, Finset.mem_insert] at ha hb
            rcases ha with rfl | ha1 <;> rcases hb with rfl | hb1
            · exact hab rfl
            · exact (Finset.mem_sdiff.mp (hM.crossing.left_subset hb1)).2
                ((G.mem_neighborFinset v b).mpr hadj)
            · exact (Finset.mem_sdiff.mp (hM.crossing.left_subset ha1)).2
                ((G.mem_neighborFinset v a).mpr hadj.symm)
            · exact hM.crossing.biclique.left_indep ha1 hb1 hab hadj
          · intro a ha b hb
            rcases Finset.mem_insert.mp ha with rfl | ha1
            · exact (G.mem_neighborFinset v b).mp
                (Finset.mem_sdiff.mp (hM.crossing.right_subset hb)).1
            · exact hM.crossing.biclique.complete a ha1 b hb
      -- Filter specification and H0 soundness
      have hfSpec := octFilterInit_spec (G := G) v vs sPcur oIF (G.neighborFinset v) lrNonNeigh
        (cands1 ++ cands2 ++ cands3) ∅
      have hH0_idx : octBagIdx xs H0 = k := octBagIdx_eq_of_sW_drop hklt rfl
      have hlr_eq : lrNonNeigh = (D.L ∪ D.R) ∩ indepFrom G {v} := by
        ext u
        simp only [lrNonNeigh, Finset.mem_sdiff, Finset.mem_inter, G.mem_neighborFinset,
          mem_indepFrom, Finset.mem_singleton]
        exact ⟨fun ⟨hLR, hna⟩ ↦ ⟨hLR, fun a ha hadj ↦ hna (ha ▸ hadj).symm⟩,
          fun ⟨hLR, hind⟩ ↦ ⟨hLR, fun hvu ↦ hind v rfl hvu.symm⟩⟩
      have hoIF_eq : oIF = (D.O \ xs.toFinset) ∩ indepFrom G {v} := by
        ext u
        simp only [oIF, Finset.mem_filter, Finset.mem_inter, mem_indepFrom, Finset.mem_singleton]
        exact ⟨fun ⟨hOS, hna⟩ ↦ ⟨hOS, fun a ha hadj ↦ hna (ha ▸ hadj).symm⟩,
          fun ⟨hOS, hind⟩ ↦ ⟨hOS, fun hvu ↦ hind v rfl hvu.symm⟩⟩
      have hH0_sI_fin : H0.sI.toFinset = {v} := by ext x; simp [H0]
      have hSH0 : fRes.1 ≠ [] → SoundOctBag G D xs H0 := by
        intro _
        have hv_not_tk : v ∉ (xs.take k).toFinset := by
          intro hm
          obtain ⟨t, ht, heq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hm)
          have htlt : t < k := by rw [List.length_take] at ht; omega
          have hget : (xs.take k)[t] = xs[t]'(htlt.trans hklt) := List.getElem_take
          rw [hget] at heq
          have := (List.Nodup.getElem_inj_iff hxs).mp heq
          omega
        refine {
          sI_ne := List.cons_ne_nil v []
          sW_lt := by dsimp [H0, vs]; rw [List.length_drop]; omega
          sW_eq := by rw [hH0_idx]
          sI_sub := by
            rw [hH0_idx, ← hins, hH0_sI_fin]
            intro x hx; rw [Finset.mem_singleton.mp hx]; exact Finset.mem_insert_self v sPcur
          last_mem := fun hlt ↦ by
            have heq : xs[octBagIdx xs H0]'hlt = v := by congr 1
            rw [heq]; exact List.mem_cons_self
          sI_eq_filter := by
            rw [hH0_idx]
            have htk : xs.take (k + 1) = xs.take k ++ [v] := by
              rw [List.take_add_one, List.getElem?_eq_getElem hklt, Option.toList_some]
            rw [htk, List.filter_append]
            have h1 : (xs.take k).filter (fun u ↦ decide (u ∈ ([v] : List V).toFinset)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro u hu
              rw [decide_eq_true_eq]
              simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
                Finset.notMem_empty, or_false]
              exact fun h ↦ hv_not_tk (h ▸ List.mem_toFinset.mpr hu)
            rw [h1, List.nil_append]; simp [H0]
          sP_eq := by
            rw [hH0_idx, ← hins, hH0_sI_fin]
            ext x
            simp only [H0, sPcur, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun hx ↦ ⟨Or.inr hx, fun h ↦ hv_not_tk (h ▸ hx)⟩,
              fun ⟨h1, h2⟩ ↦ h1.resolve_left h2⟩
          oIF_eq := by rw [hH0_sI_fin]; exact hoIF_eq
          bps_nodup := hfSpec.2.1
          bps_sound := fun P hP ↦ by
            obtain ⟨_, hmemC, hneC, hfmC, hifOC, hccOC, hnxC⟩ := hfSpec.1 P hP
            obtain ⟨hccSub, hifSub, hbic⟩ := hcands_sound (P.ifI, P.ccI) hmemC
            rw [hH0_sI_fin, commonNeigh_singleton, ← hlr_eq]
            refine ⟨hneC, hccSub, hccOC, hifSub, hifOC, ?_, hfmC, hnxC⟩
            simpa [Finset.singleton_union] using hbic
        }
      -- Peak blueprint bounds for Round 2 and Round 3
      have hr2_peak : r2Run.ret.peakBlueprints ≤ 2 * mibCount G := by
        have h1 := mcbRun_peakBlueprints_le costStep costExp hx2_nd hy2_nd hx2_ind
        rw [hx2_fin, hy2_fin] at h1
        exact h1.trans (mcbCount_round2_le_two_mul_mibCount D v)
      have hr3_peak : r3Run.ret.peakBlueprints ≤ 2 * mibCount G := by
        have h1 := mcbRun_peakBlueprints_le costStep costExp hx3_nd hy3_nd hx3_ind
        rw [hx3_fin, hy3_fin] at h1
        exact h1.trans (mcbCount_round3_le_two_mul_mibCount D v)
      -- Time bounds for Rounds 1, 2, 3
      have hr1_time : r1Run.time ≤ Fintype.card V * (costStep + 1) * (2 * mibCount G) := by
        by_cases hne : nV = []
        · have ht : r1Run.time ≤ nV.length * (costStep + 1) *
              (maximalIndepFinsetsIn G nV.toFinset).card :=
            tsukiyamaMIS_time_le G costStep hnV_nd
          rw [hne] at ht; simp only [List.length_nil, zero_mul] at ht; omega
        · have hneF : (G.neighborFinset v).Nonempty := by
            rw [← hnV_fin]
            obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil nV hne
            exact ⟨y, List.mem_toFinset.mpr hy⟩
          have ht : r1Run.time ≤ nV.length * (costStep + 1) *
              (maximalIndepFinsetsIn G nV.toFinset).card :=
            tsukiyamaMIS_time_le G costStep hnV_nd
          rw [hnV_fin] at ht
          have hlen : nV.length ≤ Fintype.card V := by
            rw [← List.toFinset_card_of_nodup hnV_nd]; exact Finset.card_le_univ _
          exact ht.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ hlen)
            (card_mis_neighbor_le_two_mul_mibCount hneF))
      have hr2_time : r2Run.time ≤ Fintype.card V * Fintype.card V +
          2 * mibCount G * Fintype.card V * (D.O.card * (costStep + 1) + costExp) := by
        set p2 := (rs.filter fun u ↦ decide (G.Adj v u)).length
        have hp2_le : p2 ≤ y2.length := by dsimp [y2, p2]; rw [List.length_append]; omega
        have hp2_ind : G.IsIndepSet ((y2.take p2).toFinset : Set V) := by
          have htk : y2.take p2 = rs.filter fun u ↦ decide (G.Adj v u) := List.take_left
          rw [htk]
          exact D.indep_R.mono (Finset.coe_subset.mpr fun u hu ↦
            hrsEq ▸ List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hu)).1)
        have ht : r2Run.time ≤ x2.length * p2 + mcbCount G x2.toFinset y2.toFinset * x2.length *
            ((y2.length - p2) * (costStep + 1) + costExp) :=
          mcbRun_time_le_indepPrefix costStep costExp hx2_nd hy2_nd hx2_ind hp2_le hp2_ind
        rw [hx2_fin, hy2_fin] at ht
        have hx2_le : x2.length ≤ Fintype.card V := (List.length_filter_le _ _).trans hls_len
        have hp2_le_n : p2 ≤ Fintype.card V := (List.length_filter_le _ _).trans hrs_len
        have htail_le : y2.length - p2 ≤ D.O.card := by
          dsimp [y2, p2]; rw [List.length_append, Nat.add_sub_cancel_left]
          exact (List.length_filter_le _ _).trans (le_of_eq hos_len)
        have hM2 := mcbCount_round2_le_two_mul_mibCount D v
        exact ht.trans (Nat.add_le_add (Nat.mul_le_mul hx2_le hp2_le_n)
          (Nat.mul_le_mul (Nat.mul_le_mul hM2 hx2_le)
            (Nat.add_le_add_right (Nat.mul_le_mul_right _ htail_le) _)))
      have hr3_time : r3Run.time ≤ Fintype.card V * Fintype.card V +
          2 * mibCount G * Fintype.card V * (D.O.card * (costStep + 1) + costExp) := by
        set p3 := (ls.filter fun u ↦ decide (G.Adj v u)).length
        have hp3_le : p3 ≤ y3.length := by dsimp [y3, p3]; rw [List.length_append]; omega
        have hp3_ind : G.IsIndepSet ((y3.take p3).toFinset : Set V) := by
          have htk : y3.take p3 = ls.filter fun u ↦ decide (G.Adj v u) := List.take_left
          rw [htk]
          exact D.indep_L.mono (Finset.coe_subset.mpr fun u hu ↦
            hlsEq ▸ List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hu)).1)
        have ht : r3Run.time ≤ x3.length * p3 + mcbCount G x3.toFinset y3.toFinset * x3.length *
            ((y3.length - p3) * (costStep + 1) + costExp) :=
          mcbRun_time_le_indepPrefix costStep costExp hx3_nd hy3_nd hx3_ind hp3_le hp3_ind
        rw [hx3_fin, hy3_fin] at ht
        have hx3_le : x3.length ≤ Fintype.card V := (List.length_filter_le _ _).trans hrs_len
        have hp3_le_n : p3 ≤ Fintype.card V := (List.length_filter_le _ _).trans hls_len
        have htail_le : y3.length - p3 ≤ D.O.card := by
          dsimp [y3, p3]; rw [List.length_append, Nat.add_sub_cancel_left]
          exact (List.length_filter_le _ _).trans (le_of_eq hos_len)
        have hM3 := mcbCount_round3_le_two_mul_mibCount D v
        exact ht.trans (Nat.add_le_add (Nat.mul_le_mul hx3_le hp3_le_n)
          (Nat.mul_le_mul (Nat.mul_le_mul hM3 hx3_le)
            (Nat.add_le_add_right (Nat.mul_le_mul_right _ htail_le) _)))
      -- Single-OCT-vertex completeness at step v = xs[k]
      have hsing_complete : ∀ A B : Finset V, IsMaximalInducedBiclique G A B →
          A ∩ D.O = {v} → (A \ D.O ⊆ D.L ∨ A \ D.O ⊆ D.R) → (A, B) ∈ fRes.2 := by
        intro A B hM hAO hALR
        have hMleft := (isMaximalInducedBiclique_iff.mp hM).2.1
        have hMright := (isMaximalInducedBiclique_iff.mp hM).2.2
        have hvA : v ∈ A := (Finset.mem_inter.mp (hAO.symm ▸ Finset.mem_singleton_self v)).1
        set ifI := A \ D.O
        have hAeq : A = insert v ifI := by
          ext u
          simp only [ifI, Finset.mem_insert, Finset.mem_sdiff]
          constructor
          · intro huA
            by_cases huO : u ∈ D.O
            · exact Or.inl (Finset.mem_singleton.mp (hAO ▸ Finset.mem_inter.mpr ⟨huA, huO⟩))
            · exact Or.inr ⟨huA, huO⟩
          · rintro (rfl | ⟨huA, _⟩)
            · exact hvA
            · exact huA
        have hBsubN : B ⊆ G.neighborFinset v := fun b hb ↦
          (G.mem_neighborFinset v b).mpr (hM.biclique.complete v hvA b hb)
        have hifSub : ifI ⊆ lrNonNeigh := fun u hu ↦ by
          obtain ⟨huA, _⟩ := Finset.mem_sdiff.mp hu
          refine Finset.mem_sdiff.mpr ⟨?_, fun hvu ↦ ?_⟩
          · rcases hALR with hL | hR
            · exact Finset.mem_union_left _ (hL hu)
            · exact Finset.mem_union_right _ (hR hu)
          · have hadj := (G.mem_neighborFinset v u).mp hvu
            exact hM.biclique.left_indep hvA huA (G.ne_of_adj hadj) hadj
        have hfm :
            octFutureMax G sPcur ifI B (lrNonNeigh \ ifI) (G.neighborFinset v \ B) = true := by
          rw [octFutureMax_eq_true_iff]
          refine ⟨fun x hx ⟨hCN, hInd⟩ ↦ ?_, fun y hy ⟨hInd, hCN⟩ ↦ ?_,
            fun z hz ⟨hInd, hCN⟩ ↦ ?_⟩
          · have hxS : x ∈ xs.toFinset :=
              List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx))
            have hxNotA : x ∉ A := by
              intro hxA
              have hxEq : x = v :=
                Finset.mem_singleton.mp (hAO ▸ Finset.mem_inter.mpr ⟨hxA, hSsub hxS⟩)
              subst hxEq
              obtain ⟨t, ht, heq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
              have htlt : t < k := by rw [List.length_take] at ht; omega
              have hget : (xs.take k)[t] = xs[t]'(htlt.trans hklt) := List.getElem_take
              rw [hget] at heq
              have := (List.Nodup.getElem_inj_iff hxs).mp heq
              omega
            have hxIndA : x ∈ indepFrom G A := mem_indepFrom.mpr fun a ha hadj ↦ by
              rw [hAeq, Finset.mem_insert] at ha
              rcases ha with rfl | haIf
              · exact hSind hxS hvS (G.ne_of_adj hadj) hadj
              · exact mem_indepFrom.mp hInd a haIf hadj
            exact hMleft x hxNotA hxIndA hCN
          · obtain ⟨hyN, hyNotB⟩ := Finset.mem_sdiff.mp hy
            have hyCNA : y ∈ commonNeigh G A := mem_commonNeigh.mpr fun a ha ↦ by
              rw [hAeq, Finset.mem_insert] at ha
              rcases ha with rfl | haIf
              · exact ((G.mem_neighborFinset v y).mp hyN).symm
              · exact mem_commonNeigh.mp hCN a haIf
            exact hMright y hyNotB hInd hyCNA
          · obtain ⟨hzLR, hzNotIf⟩ := Finset.mem_sdiff.mp hz
            have hzNotA : z ∉ A := by
              intro hzA
              have hzNotO : z ∉ D.O := by
                rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hzLR).1 with hzL | hzR
                · exact Finset.disjoint_left.mp D.disjoint_LO hzL
                · exact Finset.disjoint_left.mp D.disjoint_RO hzR
              exact hzNotIf (Finset.mem_sdiff.mpr ⟨hzA, hzNotO⟩)
            have hzIndA : z ∈ indepFrom G A := mem_indepFrom.mpr fun a ha hadj ↦ by
              rw [hAeq, Finset.mem_insert] at ha
              rcases ha with rfl | haIf
              · exact (Finset.mem_sdiff.mp hzLR).2 ((G.mem_neighborFinset v z).mpr hadj.symm)
              · exact mem_indepFrom.mp hInd a haIf hadj
            exact hMleft z hzNotA hzIndA hCN
        have hmx : octIsMaximal G vs oIF ifI B = true := by
          rw [octIsMaximal_eq_true_iff, octNextIdx_eq_none_iff]
          refine ⟨fun w hw ⟨hCN, hInd⟩ ↦ ?_, fun o ho ⟨hCN, hInd⟩ ↦ ?_⟩
          · have hwS : w ∈ xs.toFinset :=
              List.mem_toFinset.mpr (List.mem_of_mem_drop hw)
            have hwNotA : w ∉ A := by
              intro hwA
              have hwEq : w = v :=
                Finset.mem_singleton.mp (hAO ▸ Finset.mem_inter.mpr ⟨hwA, hSsub hwS⟩)
              subst hwEq
              obtain ⟨t, ht, heq⟩ := List.mem_iff_getElem.mp hw
              rw [List.getElem_drop] at heq
              have := (List.Nodup.getElem_inj_iff hxs).mp heq
              omega
            have hwIndA : w ∈ indepFrom G A := mem_indepFrom.mpr fun a ha hadj ↦ by
              rw [hAeq, Finset.mem_insert] at ha
              rcases ha with rfl | haIf
              · exact hSind hwS hvS (G.ne_of_adj hadj) hadj
              · exact mem_indepFrom.mp hInd a haIf hadj
            exact hMleft w hwNotA hwIndA hCN
          · obtain ⟨hoOS, hoNotAdj⟩ := Finset.mem_filter.mp ho
            have hoNotA : o ∉ A := fun hoA ↦ by
              have hoEq : o = v := Finset.mem_singleton.mp
                (hAO ▸ Finset.mem_inter.mpr ⟨hoA, (Finset.mem_sdiff.mp hoOS).1⟩)
              exact (Finset.mem_sdiff.mp hoOS).2 (hoEq ▸ hvS)
            have hoIndA : o ∈ indepFrom G A := mem_indepFrom.mpr fun a ha hadj ↦ by
              rw [hAeq, Finset.mem_insert] at ha
              rcases ha with rfl | haIf
              · exact hoNotAdj hadj.symm
              · exact mem_indepFrom.mp hInd a haIf hadj
            exact hMleft o hoNotA hoIndA hCN
        have hcand : (ifI, B) ∈ cands1 ++ cands2 ++ cands3 := by
          by_cases hifE : ifI = ∅
          · refine List.mem_append_left _
              (List.mem_append_left _ (List.mem_map.mpr ⟨B, ?_, by rw [hifE]⟩))
            refine List.mem_filter.mpr ⟨(tsukiyamaMIS_mem_iff G costStep hnV_nd B).mpr ?_,
              decide_eq_true ⟨hM.biclique.right_nonempty, fun u hu hCN ↦ ?_⟩⟩
            · rw [hnV_fin]
              refine ⟨hBsubN, hM.biclique.right_indep, fun y hy hyB ↦ ?_⟩
              by_contra hno
              push Not at hno
              have hyInd : y ∈ indepFrom G B := mem_indepFrom.mpr fun b hb hadj ↦ hno b hb hadj
              have hyCN : y ∈ commonNeigh G A := mem_commonNeigh.mpr fun a ha ↦ by
                rw [hAeq, hifE, Finset.mem_insert] at ha
                rcases ha with rfl | ha'
                · exact ((G.mem_neighborFinset v y).mp hy).symm
                · exact absurd ha' (Finset.notMem_empty a)
              exact hMright y hyB hyInd hyCN
            · have huNotA : u ∉ A := by
                rw [hAeq, hifE, Finset.mem_insert]
                rintro (rfl | hu')
                · rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hu).1 with hvL | hvR
                  · exact Finset.disjoint_left.mp D.disjoint_LO hvL hvO
                  · exact Finset.disjoint_left.mp D.disjoint_RO hvR hvO
                · exact Finset.notMem_empty u hu'
              have huInd : u ∈ indepFrom G A := mem_indepFrom.mpr fun a ha hadj ↦ by
                rw [hAeq, hifE, Finset.mem_insert] at ha
                rcases ha with rfl | ha'
                · exact (Finset.mem_sdiff.mp hu).2 ((G.mem_neighborFinset v u).mpr hadj.symm)
                · exact Finset.notMem_empty a ha'
              exact hMleft u huNotA huInd hCN
          · have hifNe : ifI.Nonempty := Finset.nonempty_iff_ne_empty.mpr hifE
            rcases hALR with hL | hR
            · have hM2 : IsMaximalCrossingBiclique G (D.L \ G.neighborFinset v)
                  (G.neighborFinset v \ D.L) ifI B := by
                rw [isMaximalCrossingBiclique_iff
                  (D.indep_L.mono (Finset.coe_subset.mpr Finset.sdiff_subset))]
                refine ⟨hifNe, hM.biclique.right_nonempty, ?_, ?_, hM.biclique.right_indep, ?_⟩
                · apply Finset.Subset.antisymm
                  · intro a ha
                    exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hL ha,
                      (Finset.mem_sdiff.mp (hifSub ha)).2⟩,
                      mem_commonNeigh.mpr fun b hb ↦
                        hM.biclique.complete a (Finset.mem_sdiff.mp ha).1 b hb⟩
                  · intro a ha
                    obtain ⟨haLN, haCN⟩ := Finset.mem_inter.mp ha
                    obtain ⟨haL, haNotN⟩ := Finset.mem_sdiff.mp haLN
                    have haNotO : a ∉ D.O := Finset.disjoint_left.mp D.disjoint_LO haL
                    by_contra haNotIf
                    have haNotA : a ∉ A := fun haA ↦ haNotIf (Finset.mem_sdiff.mpr ⟨haA, haNotO⟩)
                    have haIndA : a ∈ indepFrom G A := mem_indepFrom.mpr fun x hx hadj ↦ by
                      rw [hAeq, Finset.mem_insert] at hx
                      rcases hx with rfl | hxIf
                      · exact haNotN ((G.mem_neighborFinset v a).mpr hadj.symm)
                      · exact D.indep_L haL (hL hxIf) (G.ne_of_adj hadj) hadj
                    exact hMleft a haNotA haIndA haCN
                · intro b hb
                  refine Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hBsubN hb, fun hbL ↦ ?_⟩,
                    mem_commonNeigh.mpr fun a ha ↦
                      (hM.biclique.complete a (Finset.mem_sdiff.mp ha).1 b hb).symm⟩
                  obtain ⟨a, haIf⟩ := hifNe
                  have hadj := hM.biclique.complete a (Finset.mem_sdiff.mp haIf).1 b hb
                  exact D.indep_L (hL haIf) hbL (G.ne_of_adj hadj) hadj
                · intro y hy hyB
                  by_contra hno; push Not at hno
                  have hyInd : y ∈ indepFrom G B := mem_indepFrom.mpr fun b hb hadj ↦ hno b hb hadj
                  have hyCN : y ∈ commonNeigh G A := mem_commonNeigh.mpr fun a ha ↦ by
                    rw [hAeq, Finset.mem_insert] at ha
                    rcases ha with rfl | haIf
                    · have hyN := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy).1).1
                      exact ((G.mem_neighborFinset v y).mp hyN).symm
                    · exact mem_commonNeigh.mp (Finset.mem_inter.mp hy).2 a haIf
                  exact hMright y hyB hyInd hyCN
              have hp2mem : (ifI, B) ∈ r2Run.ret.mcbs :=
                (mcbRun_mem_iff costStep costExp hx2_nd hy2_nd hx2_ind (ifI, B)).mpr
                  (by rw [hx2_fin, hy2_fin]; exact hM2)
              have hnRempty : ((D.R \ G.neighborFinset v).filter fun r ↦
                  r ∈ indepFrom G ifI ∧ r ∈ commonNeigh G B) = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]
                intro r hr
                obtain ⟨hrRN, hrInd, hrCN⟩ := Finset.mem_filter.mp hr
                obtain ⟨hrR, hrNotN⟩ := Finset.mem_sdiff.mp hrRN
                have hrNotA : r ∉ A := by
                  intro hrA
                  have hrNotO : r ∉ D.O := Finset.disjoint_left.mp D.disjoint_RO hrR
                  have hrL := hL (Finset.mem_sdiff.mpr ⟨hrA, hrNotO⟩)
                  exact Finset.disjoint_left.mp D.disjoint_LR hrL hrR
                have hrIndA : r ∈ indepFrom G A := mem_indepFrom.mpr fun a ha hadj ↦ by
                  rw [hAeq, Finset.mem_insert] at ha
                  rcases ha with rfl | haIf
                  · exact hrNotN ((G.mem_neighborFinset v r).mpr hadj.symm)
                  · exact mem_indepFrom.mp hrInd a haIf hadj
                exact hMleft r hrNotA hrIndA hrCN
              refine List.mem_append_left _
                (List.mem_append_right _ (List.mem_map.mpr ⟨(ifI, B), hp2mem, ?_⟩))
              simp only [hnRempty, Finset.union_empty]
            · have hM3 : IsMaximalCrossingBiclique G (D.R \ G.neighborFinset v)
                  (G.neighborFinset v \ D.R) ifI B := by
                rw [isMaximalCrossingBiclique_iff
                  (D.indep_R.mono (Finset.coe_subset.mpr Finset.sdiff_subset))]
                refine ⟨hifNe, hM.biclique.right_nonempty, ?_, ?_, hM.biclique.right_indep, ?_⟩
                · apply Finset.Subset.antisymm
                  · intro a ha
                    exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hR ha,
                      (Finset.mem_sdiff.mp (hifSub ha)).2⟩,
                      mem_commonNeigh.mpr fun b hb ↦
                        hM.biclique.complete a (Finset.mem_sdiff.mp ha).1 b hb⟩
                  · intro a ha
                    obtain ⟨haRN, haCN⟩ := Finset.mem_inter.mp ha
                    obtain ⟨haR, haNotN⟩ := Finset.mem_sdiff.mp haRN
                    have haNotO : a ∉ D.O := Finset.disjoint_left.mp D.disjoint_RO haR
                    by_contra haNotIf
                    have haNotA : a ∉ A := fun haA ↦ haNotIf (Finset.mem_sdiff.mpr ⟨haA, haNotO⟩)
                    have haIndA : a ∈ indepFrom G A := mem_indepFrom.mpr fun x hx hadj ↦ by
                      rw [hAeq, Finset.mem_insert] at hx
                      rcases hx with rfl | hxIf
                      · exact haNotN ((G.mem_neighborFinset v a).mpr hadj.symm)
                      · exact D.indep_R haR (hR hxIf) (G.ne_of_adj hadj) hadj
                    exact hMleft a haNotA haIndA haCN
                · intro b hb
                  refine Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hBsubN hb, fun hbR ↦ ?_⟩,
                    mem_commonNeigh.mpr fun a ha ↦
                      (hM.biclique.complete a (Finset.mem_sdiff.mp ha).1 b hb).symm⟩
                  obtain ⟨a, haIf⟩ := hifNe
                  have hadj := hM.biclique.complete a (Finset.mem_sdiff.mp haIf).1 b hb
                  exact D.indep_R (hR haIf) hbR (G.ne_of_adj hadj) hadj
                · intro y hy hyB
                  by_contra hno; push Not at hno
                  have hyInd : y ∈ indepFrom G B := mem_indepFrom.mpr fun b hb hadj ↦ hno b hb hadj
                  have hyCN : y ∈ commonNeigh G A := mem_commonNeigh.mpr fun a ha ↦ by
                    rw [hAeq, Finset.mem_insert] at ha
                    rcases ha with rfl | haIf
                    · have hyN := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy).1).1
                      exact ((G.mem_neighborFinset v y).mp hyN).symm
                    · exact mem_commonNeigh.mp (Finset.mem_inter.mp hy).2 a haIf
                  exact hMright y hyB hyInd hyCN
              have hp3mem : (ifI, B) ∈ r3Run.ret.mcbs :=
                (mcbRun_mem_iff costStep costExp hx3_nd hy3_nd hx3_ind (ifI, B)).mpr
                  (by rw [hx3_fin, hy3_fin]; exact hM3)
              refine List.mem_append_right _
                (List.mem_filter.mpr ⟨hp3mem, decide_eq_true fun l hl ⟨hlInd, hlCN⟩ ↦ ?_⟩)
              obtain ⟨hlL, hlNotN⟩ := Finset.mem_sdiff.mp hl
              have hlNotA : l ∉ A := by
                intro hlA
                have hlNotO : l ∉ D.O := Finset.disjoint_left.mp D.disjoint_LO hlL
                have hlR := hR (Finset.mem_sdiff.mpr ⟨hlA, hlNotO⟩)
                exact Finset.disjoint_left.mp D.disjoint_LR hlL hlR
              have hlIndA : l ∈ indepFrom G A := mem_indepFrom.mpr fun a ha hadj ↦ by
                rw [hAeq, Finset.mem_insert] at ha
                rcases ha with rfl | haIf
                · exact hlNotN ((G.mem_neighborFinset v l).mpr hadj.symm)
                · exact mem_indepFrom.mp hlInd a haIf hadj
              exact hMleft l hlNotA hlIndA hlCN
        obtain ⟨P, hP, hPif, hPcc⟩ :=
          hfSpec.2.2.1 (ifI, B) hcand hM.biclique.right_nonempty hfm (Finset.notMem_empty _)
        exact (hfSpec.2.2.2 (A, B)).mpr ⟨P, hP, by rw [hPif, hPcc]; exact hmx,
          Prod.ext (by rw [hPif, hAeq]) hPcc.symm⟩
      -- Assemble step return & time equalities
      have hstep_ret : (octInitAux G D costStep costExp ls rs os xs.toFinset
          (xs.drop k) (xs.take k).toFinset).ret =
          (if fRes.1.isEmpty then recOut.ret.1 else H0 :: recOut.ret.1,
           fRes.2 ++ recOut.ret.2.1,
           max (max r2Run.ret.peakBlueprints r3Run.ret.peakBlueprints) recOut.ret.2.2) := by
        rw [hdrop, octInitAux_cons, hins]
        simp only [TimeM.ret_bind, TimeM.ret_pure, r1Run, r2Run, r3Run, cands1, cands2, cands3,
          fRes, H0, recOut, nV, x2, y2, x3, y3, oIF, lrNonNeigh, vs, sPcur]
      have hstep_time : (octInitAux G D costStep costExp ls rs os xs.toFinset
          (xs.drop k) (xs.take k).toFinset).time =
          r1Run.time + r2Run.time + r3Run.time + recOut.time := by
        rw [hdrop, octInitAux_cons, hins]
        simp only [TimeM.time_bind, TimeM.time_pure, add_zero, r1Run, r2Run, r3Run, recOut,
          nV, x2, y2, x3, y3, vs]
        omega
      dsimp only
      rw [hstep_ret, hstep_time]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro H hH
        by_cases hemp : fRes.1.isEmpty = true
        · simp only [hemp, ↓reduceIte] at hH
          obtain ⟨hS, i, hi, hle, hsI, hne⟩ := hrec.1 H hH
          exact ⟨hS, i, hi, by omega, hsI, hne⟩
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hH
          have hfne : fRes.1 ≠ [] := fun h ↦ by simp [h] at hemp
          rcases hH with rfl | hH2
          · exact ⟨hSH0 hfne, k, hklt, le_rfl, rfl, hfne⟩
          · obtain ⟨hS, i, hi, hle, hsI, hne⟩ := hrec.1 H hH2
            exact ⟨hS, i, hi, by omega, hsI, hne⟩
      · by_cases hemp : fRes.1.isEmpty = true
        · simp only [hemp, ↓reduceIte]; exact hrec.2.1
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte, octPrefixAntichain_cons]
          refine ⟨fun K hK ↦ ?_, hrec.2.1⟩
          obtain ⟨_, i, hi, hle, hKsI, _⟩ := hrec.1 K hK
          have hne : v ≠ xs[i]'hi := fun h ↦ by
            have := (List.Nodup.getElem_inj_iff hxs).mp h; omega
          rw [hKsI]
          constructor
          · rintro ⟨t, ht⟩; simp only [H0, List.singleton_append, List.cons.injEq] at ht
            exact hne ht.1
          · rintro ⟨t, ht⟩; simp only [H0, List.singleton_append, List.cons.injEq] at ht
            exact hne ht.1.symm
      · intro p hp
        rcases List.mem_append.mp hp with hp1 | hp2
        · obtain ⟨P, hP, hmx, rfl⟩ := (hfSpec.2.2.2 p).mp hp1
          have hS0 := hSH0 (List.ne_nil_of_mem hP)
          have hMIB := soundOctBag_bp_isMIB_of_isMaximal hxs hS0 hP hmx
          rw [hH0_sI_fin, Finset.singleton_union] at hMIB
          exact hMIB
        · exact hrec.2.2.1 p hp2
      · exact max_le (max_le hr2_peak hr3_peak) hrec.2.2.2.1
      · have hsub : xs.length - k = 1 + (xs.length - (k + 1)) := by omega
        rw [hsub, Nat.add_mul, one_mul]
        have hstep_le : r1Run.time + r2Run.time + r3Run.time ≤
            Fintype.card V * (costStep + 1) * (2 * mibCount G) +
              2 * (Fintype.card V * Fintype.card V +
                2 * mibCount G * Fintype.card V * (D.O.card * (costStep + 1) + costExp)) := by
          omega
        exact Nat.add_le_add hstep_le hrec.2.2.2.2.1
      · intro i hi hle A B hM hAO hALR
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact List.mem_append_left _ (hsing_complete A B hM hAO hALR)
        · exact List.mem_append_right _ (hrec.2.2.2.2.2 i hi hlt A B hM hAO hALR)
  exact haux (xs.length - k) k rfl hk

/-- Specification of `octRunForMIS`: soundness, peak blueprint bound, total expansion bound,
running time bound, and singleton-`O` completeness for a single independent set `xs`. -/
theorem octRunForMIS_spec {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : OctDecomposition G) (costStep costExp : ℕ)
    {ls rs os xs : List V} (hls : ls.Nodup) (hrs : rs.Nodup) (hos : os.Nodup) (hxs : xs.Nodup)
    (hlsEq : ls.toFinset = D.L) (hrsEq : rs.toFinset = D.R) (hosEq : os.toFinset = D.O)
    (hSsub : xs.toFinset ⊆ D.O) (hSind : G.IsIndepSet (xs.toFinset : Set V)) :
    let out := octRunForMIS G D costStep costExp ls rs os xs
    (∀ p ∈ out.ret.mibs, IsMaximalInducedBiclique G p.1 p.2) ∧
    out.ret.peakBlueprints ≤ 2 * mibCount G ∧
    out.ret.totalExpansions ≤ 2 * mibCount G * xs.length ∧
    out.time ≤ xs.length *
      (Fintype.card V * (costStep + 1) * (2 * mibCount G) +
        2 * (Fintype.card V * Fintype.card V +
          2 * mibCount G * Fintype.card V * (D.O.card * (costStep + 1) + costExp)) +
        2 * mibCount G * costExp) ∧
    (∀ A B : Finset V, IsMaximalInducedBiclique G A B →
      (∃ v ∈ xs.toFinset, A ∩ D.O = {v}) → (A \ D.O ⊆ D.L ∨ A \ D.O ⊆ D.R) →
      (A, B) ∈ out.ret.mibs) := by
  have hinit := octInitAux_spec D costStep costExp hls hrs hos hxs hlsEq hrsEq hosEq hSsub hSind
    0 (Nat.zero_le _)
  simp only [List.drop_zero, List.take_zero, List.toFinset_nil, Nat.sub_zero, Nat.zero_le,
    true_and] at hinit
  set initOut := octInitAux G D costStep costExp ls rs os xs.toFinset xs ∅
  have hwork := octWorklist_run_spec costExp hxs hSind (fun H hH ↦ (hinit.1 H hH).1) hinit.2.1
  have hwork_time := octWorklist_time_eq G costExp _ initOut.ret.1 le_rfl
  have hexp_le : (octWorklist G costExp initOut.ret.1).ret.totalExpansions ≤
      2 * mibCount G * xs.length := hwork.2.2
  dsimp only
  rw [octRunForMIS_ret, octRunForMIS_time]
  refine ⟨fun p hp ↦ (List.mem_append.mp hp).elim (hinit.2.2.1 p) (hwork.1 p),
    max_le hinit.2.2.2.1 hwork.2.1, hexp_le, ?_, ?_⟩
  · rw [hwork_time]
    have ht1 := hinit.2.2.2.2.1
    have ht2 := Nat.mul_le_mul_right costExp hexp_le
    calc initOut.time + (octWorklist G costExp initOut.ret.1).ret.totalExpansions * costExp
        ≤ xs.length * (Fintype.card V * (costStep + 1) * (2 * mibCount G) +
            2 * (Fintype.card V * Fintype.card V +
              2 * mibCount G * Fintype.card V * (D.O.card * (costStep + 1) + costExp))) +
            2 * mibCount G * xs.length * costExp := Nat.add_le_add ht1 ht2
      _ = xs.length * (Fintype.card V * (costStep + 1) * (2 * mibCount G) +
            2 * (Fintype.card V * Fintype.card V +
              2 * mibCount G * Fintype.card V * (D.O.card * (costStep + 1) + costExp)) +
            2 * mibCount G * costExp) := by ring
  · intro A B hM ⟨v, hvS, hAO⟩ hALR
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hvS)
    exact List.mem_append_left _ (hinit.2.2.2.2.2 i hi trivial A B hM hAO hALR)

private theorem octFilterBipartite_spec {G : SimpleGraph V} [DecidableRel G.Adj]
    (O : Finset V) (costCheck : ℕ) (L : List (Finset V × Finset V)) :
    (∀ p, p ∈ (octFilterBipartite G O costCheck L).ret ↔ p ∈ L ∧
      (∀ o ∈ O, ¬ (o ∈ commonNeigh G p.2 ∧ o ∈ indepFrom G p.1)) ∧
      (∀ o ∈ O, ¬ (o ∈ commonNeigh G p.1 ∧ o ∈ indepFrom G p.2))) ∧
    (octFilterBipartite G O costCheck L).time = L.length * costCheck := by
  induction L with
  | nil => rw [octFilterBipartite_nil]; simp
  | cons q qs ih =>
    rcases q with ⟨A, B⟩
    rw [octFilterBipartite_cons]
    by_cases hgood : (∀ o ∈ O, ¬ (o ∈ commonNeigh G B ∧ o ∈ indepFrom G A)) ∧
        (∀ o ∈ O, ¬ (o ∈ commonNeigh G A ∧ o ∈ indepFrom G B))
    · simp only [eq_true hgood, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
        TimeM.time_pure, TimeM.time_tick, add_zero, List.length_cons]
      refine ⟨fun p ↦ ?_, by rw [ih.2]; ring⟩
      rw [List.mem_cons, List.mem_cons, ih.1 p]
      constructor
      · rintro (rfl | ⟨hp, h1, h2⟩)
        · exact ⟨Or.inl rfl, hgood.1, hgood.2⟩
        · exact ⟨Or.inr hp, h1, h2⟩
      · rintro ⟨rfl | hp, h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hp, h1, h2⟩
    · simp only [hgood, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
        TimeM.time_pure, TimeM.time_tick, add_zero, List.length_cons]
      refine ⟨fun p ↦ ?_, by rw [ih.2]; ring⟩
      rw [ih.1 p, List.mem_cons]
      constructor
      · rintro ⟨hp, h1, h2⟩; exact ⟨Or.inr hp, h1, h2⟩
      · rintro ⟨rfl | hp, h1, h2⟩
        · exact absurd ⟨h1, h2⟩ hgood
        · exact ⟨hp, h1, h2⟩

/-- Specification of the bipartite phase `octBipartitePhase`: exact MIB characterization on
`L × R`, peak blueprint bound `≤ 2 * mibCount G`, and time bound. -/
theorem octBipartitePhase_spec {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : OctDecomposition G) (costStep costExp costCheck : ℕ)
    {ls rs : List V} (hls : ls.Nodup) (hrs : rs.Nodup)
    (hlsEq : ls.toFinset = D.L) (hrsEq : rs.toFinset = D.R) :
    let bip := octBipartitePhase G D costStep costExp costCheck ls rs
    (∀ p, p ∈ bip.ret.mibs ↔ IsMaximalInducedBiclique G p.1 p.2 ∧ p.1 ⊆ D.L ∧ p.2 ⊆ D.R) ∧
    bip.ret.peakBlueprints ≤ 2 * mibCount G ∧
    bip.time ≤ ls.length * rs.length + 2 * mibCount G * ls.length * costExp +
      2 * mibCount G * costCheck := by
  have hLind : G.IsIndepSet (ls.toFinset : Set V) := hlsEq ▸ D.indep_L
  have hRind : G.IsIndepSet ((rs.take rs.length).toFinset : Set V) := by
    rw [List.take_length, hrsEq]; exact D.indep_R
  have hmcb_mem := mcbRun_mem_iff costStep costExp hls hrs hLind
  have hmcb_len := mcbRun_length costStep costExp hls hrs hLind
  have hmcb_peak := mcbRun_peakBlueprints_le costStep costExp hls hrs hLind
  have hmcb_time := mcbRun_time_le_indepPrefix costStep costExp hls hrs hLind le_rfl hRind
  have hmcb_cnt := mcbCount_bipartite_le_two_mul_mibCount D
  rw [hlsEq, hrsEq] at hmcb_len hmcb_peak hmcb_time
  simp only [Nat.sub_self, zero_mul, zero_add] at hmcb_time
  have hfilt := octFilterBipartite_spec (G := G) D.O costCheck
    (mcbRun G costStep costExp ls rs).ret.mcbs
  dsimp only
  rw [octBipartitePhase_ret, octBipartitePhase_time]
  refine ⟨fun ⟨A, B⟩ ↦ ?_, hmcb_peak.trans hmcb_cnt, ?_⟩
  · rw [hfilt.1, hmcb_mem, hlsEq, hrsEq]
    constructor
    · rintro ⟨hM, hnoA, hnoB⟩
      refine ⟨isMaximalInducedBiclique_iff.mpr
        ⟨hM.crossing.biclique, fun v hvNot hvInd hvCN ↦ ?_, fun v hvNot hvInd hvCN ↦ ?_⟩,
        hM.crossing.left_subset, hM.crossing.right_subset⟩
      · have hcov : v ∈ D.L ∪ D.R ∪ D.O := by rw [D.union_eq_univ]; exact Finset.mem_univ v
        rcases Finset.mem_union.mp hcov with hvLR | hvO
        · rcases Finset.mem_union.mp hvLR with hvL | hvR
          · have hAeq := ((isMaximalCrossingBiclique_iff D.indep_L).mp hM).2.2.1
            exact hvNot (hAeq.symm ▸ Finset.mem_inter.mpr ⟨hvL, hvCN⟩)
          · obtain ⟨b, hb⟩ := hM.crossing.biclique.right_nonempty
            have hadj := mem_commonNeigh.mp hvCN b hb
            exact D.indep_R hvR (hM.crossing.right_subset hb) (G.ne_of_adj hadj) hadj
        · exact hnoA v hvO ⟨hvCN, hvInd⟩
      · have hcov : v ∈ D.L ∪ D.R ∪ D.O := by rw [D.union_eq_univ]; exact Finset.mem_univ v
        rcases Finset.mem_union.mp hcov with hvLR | hvO
        · rcases Finset.mem_union.mp hvLR with hvL | hvR
          · obtain ⟨a, ha⟩ := hM.crossing.biclique.left_nonempty
            have hadj := mem_commonNeigh.mp hvCN a ha
            exact D.indep_L hvL (hM.crossing.left_subset ha) (G.ne_of_adj hadj) hadj
          · have hBmis := ((isMaximalCrossingBiclique_iff D.indep_L).mp hM).2.2.2
            obtain ⟨b, hbB, hadj⟩ :=
              hBmis.exists_adj v (Finset.mem_inter.mpr ⟨hvR, hvCN⟩) hvNot
            exact mem_indepFrom.mp hvInd b hbB hadj
        · exact hnoB v hvO ⟨hvCN, hvInd⟩
    · rintro ⟨hMIB, hAL, hBR⟩
      have hMleft := (isMaximalInducedBiclique_iff.mp hMIB).2.1
      have hMright := (isMaximalInducedBiclique_iff.mp hMIB).2.2
      refine ⟨⟨⟨hMIB.biclique, hAL, hBR⟩, fun A' B' hcr' hAA' hBB' ↦ ?_⟩,
        fun o hoO ⟨hCN, hInd⟩ ↦ ?_, fun o hoO ⟨hCN, hInd⟩ ↦ ?_⟩
      · have heqU := hMIB.maximal A' B' hcr'.biclique (Finset.union_subset_union hAA' hBB')
        have hdisj : Disjoint A' B' := hcr'.biclique.disjoint
        constructor
        · apply Finset.Subset.antisymm (fun a ha ↦ ?_) hAA'
          have hm : a ∈ A ∪ B := heqU ▸ Finset.mem_union_left B' ha
          rcases Finset.mem_union.mp hm with haA | haB
          · exact haA
          · exact absurd (hBB' haB) (Finset.disjoint_left.mp hdisj ha)
        · apply Finset.Subset.antisymm (fun b hb ↦ ?_) hBB'
          have hm : b ∈ A ∪ B := heqU ▸ Finset.mem_union_right A' hb
          rcases Finset.mem_union.mp hm with hbA | hbB
          · exact absurd (hAA' hbA) (Finset.disjoint_right.mp hdisj hb)
          · exact hbB
      · have hoNotA : o ∉ A := fun hoA ↦ Finset.disjoint_left.mp D.disjoint_LO (hAL hoA) hoO
        exact hMleft o hoNotA hInd hCN
      · have hoNotB : o ∉ B := fun hoB ↦ Finset.disjoint_left.mp D.disjoint_RO (hBR hoB) hoO
        exact hMright o hoNotB hInd hCN
  · rw [hfilt.2, hmcb_len]
    have h1 := Nat.mul_le_mul_right costExp (Nat.mul_le_mul_right ls.length hmcb_cnt)
    have h2 := Nat.mul_le_mul_right costCheck hmcb_cnt
    omega

/-- Specification of `octRunAllMIS`: aggregates soundness, peak blueprint bound, time bound, and
singleton-`O` completeness across a list of maximal independent sets of `O`. -/
theorem octRunAllMIS_spec {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : OctDecomposition G) (costStep costExp : ℕ)
    {ls rs os : List V} (hls : ls.Nodup) (hrs : rs.Nodup) (hos : os.Nodup)
    (hlsEq : ls.toFinset = D.L) (hrsEq : rs.toFinset = D.R) (hosEq : os.toFinset = D.O)
    (ordS : Finset V → List V)
    (hord : ∀ S, IsMaximalIndepIn G D.O S → (ordS S).Nodup ∧ (ordS S).toFinset = S) :
    ∀ misList : List (Finset V), (∀ S ∈ misList, IsMaximalIndepIn G D.O S) →
      let res := octRunAllMIS G D costStep costExp ls rs os ordS misList
      (∀ p ∈ res.ret.mibs, IsMaximalInducedBiclique G p.1 p.2) ∧
      res.ret.peakBlueprints ≤ 2 * mibCount G ∧
      res.time ≤ misList.length * (D.O.card *
        (Fintype.card V * (costStep + 1) * (2 * mibCount G) +
          2 * (Fintype.card V * Fintype.card V +
            2 * mibCount G * Fintype.card V * (D.O.card * (costStep + 1) + costExp)) +
          2 * mibCount G * costExp)) ∧
      (∀ S ∈ misList, ∀ A B : Finset V, IsMaximalInducedBiclique G A B →
        (∃ v ∈ S, A ∩ D.O = {v}) → (A \ D.O ⊆ D.L ∨ A \ D.O ⊆ D.R) → (A, B) ∈ res.ret.mibs) := by
  intro misList
  induction misList with
  | nil => intro _; rw [octRunAllMIS_nil]; simp
  | cons S Ss ih =>
    intro hmis
    have hSmis := hmis S List.mem_cons_self
    obtain ⟨hSnd, hSfin⟩ := hord S hSmis
    have hSsub : (ordS S).toFinset ⊆ D.O := by rw [hSfin]; exact hSmis.subset
    have hSind : G.IsIndepSet ((ordS S).toFinset : Set V) := by rw [hSfin]; exact hSmis.isIndep
    have hSlen : (ordS S).length ≤ D.O.card := by
      rw [← List.toFinset_card_of_nodup hSnd, hSfin]; exact Finset.card_le_card hSmis.subset
    have hr1 := octRunForMIS_spec D costStep costExp hls hrs hos hSnd hlsEq hrsEq hosEq hSsub hSind
    have hr2 := ih fun S' hS' ↦ hmis S' (List.mem_cons_of_mem S hS')
    dsimp only
    rw [octRunAllMIS_cons_ret, octRunAllMIS_cons_time]
    refine ⟨fun p hp ↦ (List.mem_append.mp hp).elim (hr1.1 p) (hr2.1 p),
      max_le hr1.2.1 hr2.2.1, ?_, fun S' hS' A B hM hv hALR ↦ ?_⟩
    · rw [List.length_cons, Nat.add_mul, one_mul, add_comm]
      have h1 : (octRunForMIS G D costStep costExp ls rs os (ordS S)).time ≤ D.O.card *
          (Fintype.card V * (costStep + 1) * (2 * mibCount G) +
            2 * (Fintype.card V * Fintype.card V +
              2 * mibCount G * Fintype.card V * (D.O.card * (costStep + 1) + costExp)) +
            2 * mibCount G * costExp) :=
        hr1.2.2.2.1.trans (Nat.mul_le_mul_right _ hSlen)
      exact Nat.add_le_add hr2.2.2.1 h1
    · rcases List.mem_cons.mp hS' with rfl | hS'r
      · exact List.mem_append_left _ (hr1.2.2.2.2 A B hM (by rw [hSfin]; exact hv) hALR)
      · exact List.mem_append_right _ (hr2.2.2.2 S' hS'r A B hM hv hALR)

/-! ### Headline theorems for literal `OCT-MIB` -/

/-- Soundness of literal `OCT-MIB`: every biclique emitted by `octmib` is a genuine maximal
induced biclique of `G`. -/
theorem octmib_sound {G : SimpleGraph V} [DecidableRel G.Adj] (D : OctDecomposition G)
    (costStep costExp costCheck : ℕ)
    {ls rs os : List V} (hls : ls.Nodup) (hrs : rs.Nodup) (hos : os.Nodup)
    (hlsEq : ls.toFinset = D.L) (hrsEq : rs.toFinset = D.R) (hosEq : os.toFinset = D.O)
    (ordS : Finset V → List V)
    (hord : ∀ S, IsMaximalIndepIn G D.O S → (ordS S).Nodup ∧ (ordS S).toFinset = S) :
    ∀ p ∈ (octmib G D costStep costExp costCheck ls rs os ordS).ret.mibs,
      IsMaximalInducedBiclique G p.1 p.2 := by
  have hbip := octBipartitePhase_spec D costStep costExp costCheck hls hrs hlsEq hrsEq
  have hmis_mem := tsukiyamaMIS_mem_iff G costStep hos
  have hall := octRunAllMIS_spec D costStep costExp hls hrs hos hlsEq hrsEq hosEq ordS hord
    (tsukiyamaMIS G costStep os).ret (fun S hS ↦ hosEq ▸ (hmis_mem S).mp hS)
  rw [octmib_ret]
  intro p hp
  rcases List.mem_append.mp hp with hp1 | hp2
  · exact ((hbip.1 p).mp hp1).1
  · exact hall.1 p hp2

/-- Bipartite completeness of literal `OCT-MIB`: every MIB contained entirely in `L ∪ R` is found
by the bipartite phase (up to side orientation `s(A, B)`). -/
theorem octmib_complete_bipartite {G : SimpleGraph V} [DecidableRel G.Adj] (D : OctDecomposition G)
    (costStep costExp costCheck : ℕ)
    {ls rs os : List V} (hls : ls.Nodup) (hrs : rs.Nodup)
    (hlsEq : ls.toFinset = D.L) (hrsEq : rs.toFinset = D.R)
    (ordS : Finset V → List V)
    {A B : Finset V} (hM : IsMaximalInducedBiclique G A B)
    (hA : A ⊆ D.L ∪ D.R) (hB : B ⊆ D.L ∪ D.R) :
    ∃ p ∈ (octmib G D costStep costExp costCheck ls rs os ordS).ret.mibs,
      s(p.1, p.2) = s(A, B) := by
  have hbip := octBipartitePhase_spec D costStep costExp costCheck hls hrs hlsEq hrsEq
  obtain ⟨a₀, ha₀⟩ := hM.biclique.left_nonempty
  obtain ⟨b₀, hb₀⟩ := hM.biclique.right_nonempty
  have hab₀ := hM.biclique.complete a₀ ha₀ b₀ hb₀
  rw [octmib_ret]
  rcases Finset.mem_union.mp (hA ha₀) with ha₀L | ha₀R
  · have hBR : B ⊆ D.R := fun b hb ↦ (Finset.mem_union.mp (hB hb)).resolve_left fun hbL ↦
      D.indep_L ha₀L hbL (G.ne_of_adj (hM.biclique.complete a₀ ha₀ b hb))
        (hM.biclique.complete a₀ ha₀ b hb)
    have hAL : A ⊆ D.L := fun a ha ↦ (Finset.mem_union.mp (hA ha)).resolve_right fun haR ↦
      D.indep_R haR (hBR hb₀) (G.ne_of_adj (hM.biclique.complete a ha b₀ hb₀))
        (hM.biclique.complete a ha b₀ hb₀)
    exact ⟨(A, B), List.mem_append_left _ ((hbip.1 (A, B)).mpr ⟨hM, hAL, hBR⟩), rfl⟩
  · have hBL : B ⊆ D.L := fun b hb ↦ (Finset.mem_union.mp (hB hb)).resolve_right fun hbR ↦
      D.indep_R ha₀R hbR (G.ne_of_adj (hM.biclique.complete a₀ ha₀ b hb))
        (hM.biclique.complete a₀ ha₀ b hb)
    have hAR : A ⊆ D.R := fun a ha ↦ (Finset.mem_union.mp (hA ha)).resolve_left fun haL ↦
      D.indep_L haL (hBL hb₀) (G.ne_of_adj (hM.biclique.complete a ha b₀ hb₀))
        (hM.biclique.complete a ha b₀ hb₀)
    exact ⟨(B, A), List.mem_append_left _ ((hbip.1 (B, A)).mpr ⟨hM.symm, hBL, hAR⟩), Sym2.eq_swap⟩

/-- Partial completeness of literal `OCT-MIB`: every MIB `(A, B)` whose left side intersects `O`
in a single vertex and whose non-OCT part lies in `L` or `R` is emitted during initialization. -/
theorem octmib_complete_of_oct_singleton {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : OctDecomposition G) (costStep costExp costCheck : ℕ)
    {ls rs os : List V} (hls : ls.Nodup) (hrs : rs.Nodup) (hos : os.Nodup)
    (hlsEq : ls.toFinset = D.L) (hrsEq : rs.toFinset = D.R) (hosEq : os.toFinset = D.O)
    (ordS : Finset V → List V)
    (hord : ∀ S, IsMaximalIndepIn G D.O S → (ordS S).Nodup ∧ (ordS S).toFinset = S)
    {A B : Finset V} (hM : IsMaximalInducedBiclique G A B)
    {v : V} (hAO : A ∩ D.O = {v}) (hALR : A \ D.O ⊆ D.L ∨ A \ D.O ⊆ D.R) :
    (A, B) ∈ (octmib G D costStep costExp costCheck ls rs os ordS).ret.mibs := by
  have hmis_mem := tsukiyamaMIS_mem_iff G costStep hos
  have hall := octRunAllMIS_spec D costStep costExp hls hrs hos hlsEq hrsEq hosEq ordS hord
    (tsukiyamaMIS G costStep os).ret (fun S hS ↦ hosEq ▸ (hmis_mem S).mp hS)
  have hvO : v ∈ D.O := (Finset.mem_inter.mp (hAO.symm ▸ Finset.mem_singleton_self v)).2
  have hvSub : ({v} : Finset V) ⊆ D.O := Finset.singleton_subset_iff.mpr hvO
  have hvInd : G.IsIndepSet (({v} : Finset V) : Set V) := fun a ha b hb hab _ ↦ by
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
    exact hab (ha.trans hb.symm)
  obtain ⟨S, hvS, hSmis⟩ := exists_isMaximalIndepIn_superset G hvSub hvInd
  have hSmem : S ∈ (tsukiyamaMIS G costStep os).ret := (hmis_mem S).mpr (hosEq ▸ hSmis)
  rw [octmib_ret]
  exact List.mem_append_right _
    (hall.2.2.2 S hSmem A B hM ⟨v, hvS (Finset.mem_singleton_self v), hAO⟩ hALR)

/-- Space complexity of `OCT-MIB` (`thm:octmibcomplexity`, `main.tex:510, 963`): at every point in
execution, at most `2 * mibCount G` blueprints are simultaneously stored across all bags
(`O(M * n)` space). -/
theorem octmib_space_bound {G : SimpleGraph V} [DecidableRel G.Adj] (D : OctDecomposition G)
    (costStep costExp costCheck : ℕ)
    {ls rs os : List V} (hls : ls.Nodup) (hrs : rs.Nodup) (hos : os.Nodup)
    (hlsEq : ls.toFinset = D.L) (hrsEq : rs.toFinset = D.R) (hosEq : os.toFinset = D.O)
    (ordS : Finset V → List V)
    (hord : ∀ S, IsMaximalIndepIn G D.O S → (ordS S).Nodup ∧ (ordS S).toFinset = S) :
    (octmib G D costStep costExp costCheck ls rs os ordS).ret.peakBlueprints ≤ 2 * mibCount G := by
  have hbip := octBipartitePhase_spec D costStep costExp costCheck hls hrs hlsEq hrsEq
  have hmis_mem := tsukiyamaMIS_mem_iff G costStep hos
  have hall := octRunAllMIS_spec D costStep costExp hls hrs hos hlsEq hrsEq hosEq ordS hord
    (tsukiyamaMIS G costStep os).ret (fun S hS ↦ hosEq ▸ (hmis_mem S).mp hS)
  rw [octmib_ret]
  exact max_le hbip.2.1 hall.2.1

/-- Time complexity of `OCT-MIB` (`thm:octmibcomplexity`, `main.tex:507-511, 946-961`):
on any graph `G` without isolated vertices, setting Tsukiyama step, blueprint expansion, and
maximality check costs to `m = |E|`, `OCT-MIB` runs in
`≤ 22 * M * m * n * (n_O + 1)^2 * I_O` time (hence `O(M * m * n * n_O^2 * I_O)`), where
`I_O = (maximalIndepFinsetsIn G D.O).card ≤ 3 ^ (n_O / 3)`. -/
theorem octmib_time_bound {G : SimpleGraph V} [DecidableRel G.Adj] (D : OctDecomposition G)
    (hnoIso : HasNoIsolates G)
    {ls rs os : List V} (hls : ls.Nodup) (hrs : rs.Nodup) (hos : os.Nodup)
    (hlsEq : ls.toFinset = D.L) (hrsEq : rs.toFinset = D.R) (hosEq : os.toFinset = D.O)
    (ordS : Finset V → List V)
    (hord : ∀ S, IsMaximalIndepIn G D.O S → (ordS S).Nodup ∧ (ordS S).toFinset = S) :
    let m := G.edgeFinset.card
    let n := Fintype.card V
    let nO := D.O.card
    let M := mibCount G
    let IO := (maximalIndepFinsetsIn G D.O).card
    (octmib G D m m m ls rs os ordS).time ≤ 22 * M * m * n * (nO + 1) ^ 2 * IO ∧
    (IO : ℝ) ≤ (3 : ℝ) ^ ((nO : ℝ) / 3) := by
  refine ⟨?_, card_maximalIndepFinsetsIn_le_rpow G D.O⟩
  set m := G.edgeFinset.card
  set n := Fintype.card V
  set nO := D.O.card
  set M := mibCount G
  set IO := (maximalIndepFinsetsIn G D.O).card
  have hbip := octBipartitePhase_spec D m m m hls hrs hlsEq hrsEq
  have hmis_mem := tsukiyamaMIS_mem_iff G m hos
  have hmis_len := tsukiyamaMIS_length G m hos
  have hmis_time := tsukiyamaMIS_time_le G m hos
  rw [hosEq] at hmis_len hmis_time
  have hall := octRunAllMIS_spec D m m hls hrs hos hlsEq hrsEq hosEq ordS hord
    (tsukiyamaMIS G m os).ret (fun S hS ↦ hosEq ▸ (hmis_mem S).mp hS)
  rw [hmis_len] at hall
  have hls_le : ls.length ≤ n := by
    rw [← List.toFinset_card_of_nodup hls]; exact Finset.card_le_univ _
  have hrs_le : rs.length ≤ n := by
    rw [← List.toFinset_card_of_nodup hrs]; exact Finset.card_le_univ _
  have hos_eq : os.length = nO := by
    rw [← List.toFinset_card_of_nodup hos, hosEq]
  have hnO_le_n : nO ≤ n := Finset.card_le_univ D.O
  rw [octmib_time]
  by_cases hn0 : n = 0
  · have hls0 : ls.length = 0 := by omega
    have hrs0 : rs.length = 0 := by omega
    have hos0 : os.length = 0 := by omega
    have hnO0 : D.O.card = 0 := by omega
    have hM0 : mibCount G = 0 := by
      have hEmpty : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
      rw [mibCount_eq_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ A B =>
        obtain ⟨a, _⟩ := (mem_mibSet.mp he).biclique.left_nonempty
        exact hEmpty.false a
    have hb0 : (octBipartitePhase G D m m m ls rs).time = 0 := by
      have := hbip.2.2; rw [hls0, hrs0, hM0] at this; simp at this; omega
    have hm0 : (tsukiyamaMIS G m os).time = 0 := by
      rw [hos0] at hmis_time; simp at hmis_time; omega
    have ha0 : (octRunAllMIS G D m m ls rs os ordS (tsukiyamaMIS G m os).ret).time = 0 := by
      have := hall.2.2.1; rw [hnO0] at this; simp at this; omega
    rw [hb0, hm0, ha0]; simp
  · have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hn_le_2m : n ≤ 2 * m := card_le_two_mul_edgeFinset_of_hasNoIsolates hnoIso
    have hm_pos : 1 ≤ m := by omega
    have hM_pos : 1 ≤ M := one_le_mibCount_of_hasNoIsolates hnoIso hn_pos
    have hIO_pos : 1 ≤ IO := Finset.card_pos.mpr (maximalIndepFinsetsIn_nonempty G D.O)
    have h1_le_sq : 1 ≤ (nO + 1) ^ 2 := by nlinarith
    have hnn : n * n ≤ 2 * M * m * n :=
      calc n * n ≤ (2 * m) * n := Nat.mul_le_mul_right n hn_le_2m
        _ = 2 * 1 * m * n := by ring
        _ ≤ 2 * M * m * n :=
          Nat.mul_le_mul_right n (Nat.mul_le_mul_right m (Nat.mul_le_mul_left 2 hM_pos))
    have h2Mm : 2 * M * m ≤ 2 * M * m * n :=
      calc 2 * M * m = 2 * M * m * 1 := by ring
        _ ≤ 2 * M * m * n := Nat.mul_le_mul_left (2 * M * m) hn_pos
    have hbip_le : (octBipartitePhase G D m m m ls rs).time ≤
        6 * M * m * n * (nO + 1) ^ 2 * IO := by
      have hbase : ls.length * rs.length + 2 * M * ls.length * m + 2 * M * m ≤ 6 * M * m * n := by
        have h1 : ls.length * rs.length ≤ n * n := Nat.mul_le_mul hls_le hrs_le
        have h2 : 2 * M * ls.length * m ≤ 2 * M * n * m :=
          Nat.mul_le_mul_right m (Nat.mul_le_mul_left (2 * M) hls_le)
        have h2' : 2 * M * n * m = 2 * M * m * n := by ring
        linarith
      have hstep : 6 * M * m * n ≤ 6 * M * m * n * (nO + 1) ^ 2 * IO :=
        calc 6 * M * m * n = 6 * M * m * n * 1 * 1 := by ring
          _ ≤ 6 * M * m * n * (nO + 1) ^ 2 * IO :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h1_le_sq) hIO_pos
      exact hbip.2.2.trans (hbase.trans hstep)
    have hmis_le : (tsukiyamaMIS G m os).time ≤ 2 * M * m * n * (nO + 1) ^ 2 * IO := by
      rw [hos_eq] at hmis_time
      have h1 : nO * (m + 1) * IO ≤ n * (2 * m) * IO :=
        Nat.mul_le_mul_right IO (Nat.mul_le_mul hnO_le_n (by omega))
      have h2 : n * (2 * m) * IO ≤ 2 * M * m * n * (nO + 1) ^ 2 * IO :=
        calc n * (2 * m) * IO = 2 * 1 * m * n * 1 * IO := by ring
          _ ≤ 2 * M * m * n * (nO + 1) ^ 2 * IO :=
            Nat.mul_le_mul_right IO
              (Nat.mul_le_mul
                (Nat.mul_le_mul_right n (Nat.mul_le_mul_right m (Nat.mul_le_mul_left 2 hM_pos)))
                h1_le_sq)
      exact hmis_time.trans (h1.trans h2)
    have hall_le : (octRunAllMIS G D m m ls rs os ordS (tsukiyamaMIS G m os).ret).time ≤
        14 * M * m * n * (nO + 1) ^ 2 * IO := by
      have hm1 : m + 1 ≤ 2 * m := by omega
      have ht1 : n * (m + 1) * (2 * M) ≤ 4 * (M * m * n) :=
        calc n * (m + 1) * (2 * M) ≤ n * (2 * m) * (2 * M) :=
              Nat.mul_le_mul_right (2 * M) (Nat.mul_le_mul_left n hm1)
          _ = 4 * (M * m * n) := by ring
      have ht2 : 2 * (2 * M * n * (nO * (m + 1) + m)) ≤ (8 * nO + 4) * (M * m * n) :=
        calc 2 * (2 * M * n * (nO * (m + 1) + m))
            ≤ 2 * (2 * M * n * (nO * (2 * m) + m)) :=
              Nat.mul_le_mul_left 2
                (Nat.mul_le_mul_left (2 * M * n)
                  (Nat.add_le_add_right (Nat.mul_le_mul_left nO hm1) m))
          _ = (8 * nO + 4) * (M * m * n) := by ring
      have hinner : n * (m + 1) * (2 * M) +
          2 * (n * n + 2 * M * n * (nO * (m + 1) + m)) + 2 * M * m ≤
          (8 * nO + 14) * (M * m * n) := by
        have hnn' : 2 * (n * n) ≤ 4 * (M * m * n) := by linarith
        have h2Mm' : 2 * M * m ≤ 2 * (M * m * n) := by linarith
        linarith
      have hperMIS : nO * (n * (m + 1) * (2 * M) +
          2 * (n * n + 2 * M * n * (nO * (m + 1) + m)) + 2 * M * m) ≤
          14 * M * m * n * (nO + 1) ^ 2 := by
        have h1 := Nat.mul_le_mul_left nO hinner
        have h2 : nO * ((8 * nO + 14) * (M * m * n)) ≤ 14 * M * m * n * (nO + 1) ^ 2 := by
          have hpoly : nO * (8 * nO + 14) ≤ 14 * (nO + 1) ^ 2 := by nlinarith
          calc nO * ((8 * nO + 14) * (M * m * n)) = (nO * (8 * nO + 14)) * (M * m * n) := by ring
            _ ≤ (14 * (nO + 1) ^ 2) * (M * m * n) := Nat.mul_le_mul_right _ hpoly
            _ = 14 * M * m * n * (nO + 1) ^ 2 := by ring
        exact h1.trans h2
      have htot := Nat.mul_le_mul_left IO hperMIS
      have hcomm : IO * (14 * M * m * n * (nO + 1) ^ 2) = 14 * M * m * n * (nO + 1) ^ 2 * IO := by
        ring
      exact hall.2.2.1.trans (hcomm ▸ htot)
    linarith

/-- Non-vacuity witness for `OCT-MIB` on a non-degenerate connected non-bipartite 5-vertex graph
with `HasNoIsolates` and nonempty `L`, `R`, `O`. -/
private def octWitnessAdj (u v : Fin 5) : Bool :=
  match u.1, v.1 with
  | 0, 2 | 2, 0 | 0, 3 | 3, 0 | 1, 2 | 2, 1 | 1, 4 | 4, 1 | 3, 4 | 4, 3 | 0, 4 | 4, 0 => true
  | _, _ => false

private def octWitnessGraph : SimpleGraph (Fin 5) where
  Adj u v := octWitnessAdj u v = true
  symm := ⟨fun u v h ↦ by revert h; fin_cases u <;> fin_cases v <;> decide⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> decide⟩

private local instance instDecidableRelOctWitnessGraph : DecidableRel octWitnessGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (octWitnessAdj u v = true))

/-- Joint non-vacuity witness for `octmib_sound`, `octmib_space_bound`, and `octmib_time_bound`
on a connected non-bipartite 5-vertex graph with no isolated vertices and nonempty `L, R, O`. -/
theorem octmib_nonvacuity_witness :
    ∃ (G : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj) (D : OctDecomposition G)
      (ls rs os : List (Fin 5)) (ordS : Finset (Fin 5) → List (Fin 5)),
      HasNoIsolates G ∧ D.L.Nonempty ∧ D.R.Nonempty ∧ D.O.Nonempty ∧
      ls.Nodup ∧ rs.Nodup ∧ os.Nodup ∧
      ls.toFinset = D.L ∧ rs.toFinset = D.R ∧ os.toFinset = D.O ∧
      (∀ S, IsMaximalIndepIn G D.O S → (ordS S).Nodup ∧ (ordS S).toFinset = S) ∧
      (octmib G D G.edgeFinset.card G.edgeFinset.card G.edgeFinset.card ls rs os ordS).ret.mibs
        ≠ [] := by
  let D : OctDecomposition octWitnessGraph := {
    L := {0, 1}
    R := {2, 3}
    O := {4}
    indep_L := by
      intro a ha b hb _ hadj
      have ha' : a = 0 ∨ a = 1 := by simpa using ha
      have hb' : b = 0 ∨ b = 1 := by simpa using hb
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> exact absurd hadj (by decide)
    indep_R := by
      intro a ha b hb _ hadj
      have ha' : a = 2 ∨ a = 3 := by simpa using ha
      have hb' : b = 2 ∨ b = 3 := by simpa using hb
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> exact absurd hadj (by decide)
    disjoint_LR := by decide
    disjoint_LO := by decide
    disjoint_RO := by decide
    union_eq_univ := by decide
  }
  have hnoIso : HasNoIsolates octWitnessGraph := by
    rw [hasNoIsolates_iff]
    intro v
    fin_cases v
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
  let ls : List (Fin 5) := [0, 1]
  let rs : List (Fin 5) := [2, 3]
  let os : List (Fin 5) := [4]
  let ordS : Finset (Fin 5) → List (Fin 5) := fun S ↦ (Finset.univ.toList).filter (· ∈ S)
  have hord : ∀ S, IsMaximalIndepIn octWitnessGraph D.O S →
      (ordS S).Nodup ∧ (ordS S).toFinset = S := fun S _ ↦
    ⟨(Finset.nodup_toList Finset.univ).filter _, by ext x; simp [ordS]⟩
  have hM : IsMaximalInducedBiclique octWitnessGraph {0} {2, 3} := by
    rw [isMaximalInducedBiclique_iff]; decide
  have hfound := octmib_complete_bipartite D octWitnessGraph.edgeFinset.card
    octWitnessGraph.edgeFinset.card octWitnessGraph.edgeFinset.card (os := os)
    (by decide : ls.Nodup) (by decide : rs.Nodup) (by decide : ls.toFinset = D.L)
    (by decide : rs.toFinset = D.R) ordS hM (by decide) (by decide)
  obtain ⟨p, hp, _⟩ := hfound
  exact ⟨octWitnessGraph, inferInstance, D, ls, rs, os, ordS, hnoIso, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, hord,
    List.ne_nil_of_mem hp⟩

end OctInitAndMainProofs

end Papers.arxiv_1810_11421
