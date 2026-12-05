module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Chimani, Ivo Hedtke, Tilo Wiedera,
   "Exact Algorithms for the Maximum Planar Subgraph Problem: New Models and Experiments",
   arXiv:1804.07143, https://arxiv.org/abs/1804.07143. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Papers.arxiv_1804_07143.Counterexamples
public import Papers.arxiv_1804_07143.Defs
public import Papers.arxiv_1804_07143.FacialWalks
public import Papers.arxiv_1804_07143.FacialWalksDeg3
public import Papers.arxiv_1804_07143.LeftRightTreeILP
public import Papers.arxiv_1804_07143.SchnyderILP

import Mathlib.Data.Fintype.Card
import Papers.arxiv_1804_07143.LeftRightILP
import Papers.arxiv_1804_07143.LeftRightReduction
import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Unconditional Non-Degenerate Joint-Hypothesis Witnesses

This module proves unconditional non-degenerate joint-hypothesis witnesses for the main
characterizations and ILP formulations of `arXiv:1804.07143`:

* `witness_K5_core_and_mps`: `K_5` satisfies `IsNonPlanarCore`, `maxPlanarSubgraphWeight = 9`,
  `skewness = 1`, and admits an optimal edge selector jointly satisfying all four MPS ILP models
  via `mps_models_equivalent`.
* `witness_K33_core_and_mps`: `K_{3,3}` (`k33Fin6`) satisfies `IsNonPlanarCore`,
  `maxPlanarSubgraphWeight = 8`, and `skewness = 1`.
* `witness_K4_deg3`: `K_4` jointly witnesses `FacialWalksCore` and the degree-3 reduction
  `FacialWalksDeg3At` via `facialWalks_deg3_iff`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_1804_07143

/-- `K_5` is a `IsNonPlanarCore` graph with `maxPlanarSubgraphWeight = 9` and `skewness = 1`,
jointly witnessing `mps_models_equivalent`. -/
theorem witness_K5_core_and_mps :
    IsNonPlanarCore (completeGraph (Fin 5)) ∧
    maxPlanarSubgraphWeight (completeGraph (Fin 5)) (fun _ ↦ 1) = 9 ∧
    skewness (completeGraph (Fin 5)) = 1 ∧
    (∃ s : (completeGraph (Fin 5)).edgeSet → ℤ,
      edgeWeightSum (completeGraph (Fin 5)) (fun _ ↦ 1) s = 9 ∧
      KuratowskiILPFeasible (completeGraph (Fin 5)) s ∧
      (∃ x c p, FacialWalksCore (completeGraph (Fin 5)) 6 s x c p ∧
        (subgraphOf (completeGraph (Fin 5)) s).Connected ∧ FacialWalksFacesDesc x) ∧
      (∃ t a, SchnyderILPCore (completeGraph (Fin 5)) s t a ∧ SchnyderILPIntersect t) ∧
      (∃ t ℓ rCol, LRCTreeCore (completeGraph (Fin 5)) s t ℓ ∧
        LRCRootInDeg (completeGraph (Fin 5)) 0 t ∧
        LRCColoringConstraints (completeGraph (Fin 5)) s t ℓ rCol ∧
        LRCBlueSymBreak (completeGraph (Fin 5)) s t rCol ∧
        LRCDFS (completeGraph (Fin 5)) s t ℓ (fun _ a b ↦ a < b))) := by
  classical
  have hcore : IsNonPlanarCore (completeGraph (Fin 5)) := by
    refine (isNonPlanarCore_iff _).mpr ⟨?_, not_isTopologicallyPlanar_K5, ?_⟩
    · rw [SimpleGraph.isVertexConnected_top_iff, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      decide
    · intro v
      have hcard : ((completeGraph (Fin 5)).neighborSet v).ncard = 4 := by
        have hne : (completeGraph (Fin 5)).neighborSet v = ({v}ᶜ : Set (Fin 5)) := by
          ext w; simp [completeGraph]
        rw [hne, Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin]
      omega
  have hE5 : (completeGraph (Fin 5)).edgeSet.ncard = 10 := by
    have h1 : (completeGraph (Fin 5)).edgeSet.ncard = (completeGraph (Fin 5)).edgeFinset.card := by
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    rw [h1, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; decide
  -- `K_5 - {0, 1}` has 9 edges and is planar (5 vertices < 6, 9 edges < 10).
  let H9 : SimpleGraph (Fin 5) :=
    { Adj := fun u v ↦ u ≠ v ∧ s(u, v) ≠ s((0 : Fin 5), (1 : Fin 5))
      symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
  have hH9_le : H9 ≤ completeGraph (Fin 5) := fun _ _ h ↦ h.1
  have hH9_edges : H9.edgeSet.ncard = 9 := by
    have hdiff : H9.edgeSet =
        (completeGraph (Fin 5)).edgeSet \ {s((0 : Fin 5), (1 : Fin 5))} := by
      ext e; induction e using Sym2.ind with
      | _ u v =>
        simp only [Set.mem_sdiff, Set.mem_singleton_iff, SimpleGraph.mem_edgeSet, H9, completeGraph]
        rfl
    rw [hdiff, Set.ncard_sdiff (Set.singleton_subset_iff.mpr (by decide)), Set.ncard_singleton, hE5]
  have hH9_pl : H9.IsTopologicallyPlanar := by
    rw [kuratowski_theorem]
    constructor
    · intro hm
      have hle := ncard_edgeSet_le_of_isTopologicalMinor hm
      omega
    · intro hm
      have hle := ncard_le_of_isTopologicalMinor hm
      simp [Nat.card_eq_fintype_card] at hle
  have hmax : maxPlanarSubgraphWeight (completeGraph (Fin 5)) (fun _ ↦ 1) = 9 := by
    apply le_antisymm
    · obtain ⟨P, hPG, hPpl, hPopt⟩ :=
        exists_planar_subgraph_eq_maxPlanarSubgraphWeight (completeGraph (Fin 5)) (fun _ ↦ 1)
      rw [← hPopt, subgraphWeight_ones _ hPG]
      have hlt : P.edgeSet.ncard < (completeGraph (Fin 5)).edgeSet.ncard := by
        refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
          ⟨SimpleGraph.edgeSet_mono hPG, fun hEq ↦ ?_⟩) (Set.toFinite _)
        have hPeq : P = completeGraph (Fin 5) := by
          ext u v
          rw [← SimpleGraph.mem_edgeSet, hEq, SimpleGraph.mem_edgeSet]
        exact not_isTopologicallyPlanar_K5 (hPeq ▸ hPpl)
      omega
    · have hle := subgraphWeight_le_maxPlanarSubgraphWeight (G := completeGraph (Fin 5))
        (fun _ ↦ 1) hH9_le hH9_pl
      rw [subgraphWeight_ones _ hH9_le, hH9_edges] at hle
      exact hle
  have hskew : skewness (completeGraph (Fin 5)) = 1 := by
    have hadd := skewness_add_maxPlanarEdges (completeGraph (Fin 5))
    omega
  have hconn5 : (completeGraph (Fin 5)).Connected := by
    refine @Connected.mk _ _ (fun a b ↦ ?_) ⟨0⟩
    by_cases h : a = b
    · rw [h]
    · exact (show (completeGraph (Fin 5)).Adj a b from h).reachable
  have hmps := mps_models_equivalent (completeGraph (Fin 5)) (fun _ ↦ 1) hconn5
    (by simp [Nat.card_eq_fintype_card]) (fun _ ↦ le_rfl) 0 6 (by simp [Nat.card_eq_fintype_card])
    (fun a b : Fin 5 ↦ a < b)
  obtain ⟨s, hs_w, hs_k, hs_fw, hs_sch, hs_lrc⟩ := hmps.2.2.2.2
  rw [hmax] at hs_w
  exact ⟨hcore, hmax, hskew, ⟨s, hs_w, hs_k, hs_fw, hs_sch, hs_lrc⟩⟩

/-- `K_{3,3}` (`k33Fin6`) is a `IsNonPlanarCore` graph with `maxPlanarSubgraphWeight = 8` and
`skewness = 1`. -/
theorem witness_K33_core_and_mps :
    IsNonPlanarCore k33Fin6 ∧
    maxPlanarSubgraphWeight k33Fin6 (fun _ ↦ 1) = 8 ∧
    skewness k33Fin6 = 1 := by
  classical
  have hE33 : k33Fin6.edgeSet.ncard = 9 := k33Fin6_edgeSet_ncard
  let H8 : SimpleGraph (Fin 6) :=
    { Adj := fun u v ↦ k33Fin6.Adj u v ∧ s(u, v) ≠ s((0 : Fin 6), (3 : Fin 6))
      symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun u ⟨h, _⟩ ↦ k33Fin6.loopless.irrefl u h⟩ }
  have hH8_le : H8 ≤ k33Fin6 := fun _ _ h ↦ h.1
  have hH8_edges : H8.edgeSet.ncard = 8 := by
    have hdiff : H8.edgeSet = k33Fin6.edgeSet \ {s((0 : Fin 6), (3 : Fin 6))} := by
      ext e; induction e using Sym2.ind with
      | _ u v =>
        simp only [Set.mem_sdiff, Set.mem_singleton_iff, SimpleGraph.mem_edgeSet, H8]
    have h03 : s((0 : Fin 6), (3 : Fin 6)) ∈ k33Fin6.edgeSet :=
      (k33Fin6_adj_iff 0 3).mpr (Or.inl ⟨by decide, by decide⟩)
    rw [hdiff, Set.ncard_sdiff (Set.singleton_subset_iff.mpr h03), Set.ncard_singleton, hE33]
  have hE_K5 : (completeGraph (Fin 5)).edgeSet.ncard = 10 := by
    have h1 : (completeGraph (Fin 5)).edgeSet.ncard = (completeGraph (Fin 5)).edgeFinset.card := by
      rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    rw [h1, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; decide
  have hE_K33 : (completeBipartiteGraph (Fin 3) (Fin 3)).edgeSet.ncard = 9 :=
    completeBipartiteGraph_fin3_edgeSet_ncard
  have hH8_pl : H8.IsTopologicallyPlanar := by
    rw [kuratowski_theorem]
    constructor
    · intro hm; have := ncard_edgeSet_le_of_isTopologicalMinor hm; omega
    · intro hm; have := ncard_edgeSet_le_of_isTopologicalMinor hm; omega
  have hmax : maxPlanarSubgraphWeight k33Fin6 (fun _ ↦ 1) = 8 := by
    apply le_antisymm
    · obtain ⟨P, hPG, hPpl, hPopt⟩ :=
        exists_planar_subgraph_eq_maxPlanarSubgraphWeight k33Fin6 (fun _ ↦ 1)
      rw [← hPopt, subgraphWeight_ones _ hPG]
      have hlt : P.edgeSet.ncard < k33Fin6.edgeSet.ncard := by
        refine Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
          ⟨SimpleGraph.edgeSet_mono hPG, fun hEq ↦ ?_⟩) (Set.toFinite _)
        have hPeq : P = k33Fin6 := by
          ext u v
          rw [← SimpleGraph.mem_edgeSet, hEq, SimpleGraph.mem_edgeSet]
        exact not_isTopologicallyPlanar_k33Fin6 (hPeq ▸ hPpl)
      omega
    · have hle := subgraphWeight_le_maxPlanarSubgraphWeight (G := k33Fin6)
        (fun _ ↦ 1) hH8_le hH8_pl
      rw [subgraphWeight_ones _ hH8_le, hH8_edges] at hle
      exact hle
  have hskew : skewness k33Fin6 = 1 := by
    have hadd := skewness_add_maxPlanarEdges k33Fin6
    omega
  exact ⟨isNonPlanarCore_k33Fin6, hmax, hskew⟩

/-- Unconditional non-degenerate witness for `facialWalks_deg3_iff` on `K_4` at vertex `0`. -/
theorem witness_K4_deg3 :
    (completeGraph (Fin 4)).IsTopologicallyPlanar ∧
    ∃ (u : Fin 3 ≃ (completeGraph (Fin 4)).neighborSet 0)
      (x : Fin 4 → ℤ) (c : Fin 4 → (completeGraph (Fin 4)).Dart → ℤ)
      (p : ∀ v : Fin 4, (completeGraph (Fin 4)).neighborSet v →
        (completeGraph (Fin 4)).neighborSet v → ℤ)
      (pv : ℤ),
      FacialWalksCore (completeGraph (Fin 4)) 4 (fun _ ↦ 1) x c p ∧
      FacialWalksDeg3At (completeGraph (Fin 4)) 4 (fun _ ↦ 1) c 0 u pv := by
  classical
  have hpl : (completeGraph (Fin 4)).IsTopologicallyPlanar :=
    isTopologicallyPlanar_of_card_le_four (by simp [Nat.card_eq_fintype_card])
  have hconn : (completeGraph (Fin 4)).Connected := by
    refine @Connected.mk _ _ (fun a b ↦ ?_) ⟨0⟩
    by_cases h : a = b
    · rw [h]
    · exact (show (completeGraph (Fin 4)).Adj a b from h).reachable
  have hs : IsBinary (fun _ : (completeGraph (Fin 4)).edgeSet ↦ (1 : ℤ)) :=
    isBinary_iff.mpr fun _ ↦ Or.inr rfl
  have hsub : subgraphOf (completeGraph (Fin 4)) (fun _ ↦ 1) = completeGraph (Fin 4) := by
    ext a b; rw [subgraphOf_adj_iff]; simp
  obtain ⟨x, c, p, hfw, _, _⟩ :=
    facialWalks_complete_of_connected (fBar := 4) hs (hsub.symm ▸ hconn) (hsub.symm ▸ hpl)
      (by simp [Nat.card_eq_fintype_card]) (by simp [Nat.card_eq_fintype_card])
  let u : Fin 3 ≃ (completeGraph (Fin 4)).neighborSet 0 :=
    { toFun := fun i ↦ ⟨⟨i.1 + 1, by omega⟩, by
        change (0 : Fin 4) ≠ ⟨i.1 + 1, by omega⟩
        intro h; have := congrArg (Fin.val : Fin 4 → ℕ) h; dsimp at this; omega⟩
      invFun := fun w ↦ ⟨w.1.1 - 1, by
        have hne : w.1.1 ≠ 0 := fun h ↦ w.2 (Fin.ext h.symm)
        omega⟩
      left_inv := fun i ↦ Fin.ext (by simp)
      right_inv := fun w ↦ Subtype.ext (Fin.ext (by
        have hne : w.1.1 ≠ 0 := fun h ↦ w.2 (Fin.ext h.symm)
        dsimp only; omega)) }
  rcases (facialWalksCore_iff _ _ _ _ _ _).mp hfw with
    ⟨_, _, hc_bin, hp_bin, _, _, _, h1f, h1g, h1h, h1i, h1j, h1k, h1l⟩
  obtain ⟨pv, hpv⟩ := (facialWalks_deg3_iff hs hc_bin h1f h1g 0 u).mpr
    ⟨p 0, hp_bin 0, fun i a b ↦ h1h i 0 a b, fun i a b ↦ h1i i 0 a b, h1j 0, h1k 0, h1l 0⟩
  exact ⟨hpl, u, x, c, p, pv, hfw, hpv⟩

end Papers.arxiv_1804_07143
