module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Nakahata, Jun Kawahara, Shoji Kasahara,
   "Enumerating Graph Partitions Without Too Small Connected Components Using Zero-suppressed
   Binary and Ternary Decision Diagrams", arXiv:1804.02160, https://arxiv.org/abs/1804.02160.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1804_02160.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith

/-!
# Graph-Theoretic Observations and Pipeline Correctness (`arXiv:1804.02160`)

This module proves the graph-theoretic core of Nakahata, Kawahara, and Kasahara
(`arXiv:1804.02160`, Sections 3.1, 3.3, 3.4, and 4):

- **Observation 1** (`observation1_component_iff`, `observation1_matches_signedSubgraph`,
  `main.tex:269-276`): characterization of when a graph partition `A` contains `(dom(S), S)` as a
  connected component, bridged to Mathlib's `SimpleGraph.ConnectedComponent`
  (`isEdgeComponentIn_iff_exists_connectedComponent`).
- **Minimal cutset property** (`signedSubgraphWithMinCut_is_min_cutset`, `main.tex:284-287`):
  `abs(S^-)` is the unique minimum cutset isolating `(dom(S), S)` in `G`.
- **Observation 2** (`observation2_minimal_cutset_iff`, `main.tex:333-339`): exact local
  characterization of signed subgraphs with minimal cutset.
- **Single-vertex components and pipeline correctness** (`isolatedVertex_component_iff`,
  `mem_forbiddenSupersetFull_iff`, `pipeline_set_diff_eq`, `main.tex:295-302, 384-397`).
- **Cardinality preservation** (`natCard_signedForbidden_eq`, `main.tex:680`), **disparity lower
  bound** (`disparity_lower_bound`, `main.tex:644`), and the **induced partition bijection**
  (`inducedPartition_equiv_connectedSetoid`, `main.tex:634`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1804_02160

section ObservationsFintype

variable {V : Type*} [Fintype V]

/-- Characterization of `ℱ_v` (`main.tex:393-394`): a graph partition `A ⊆ E` has `({v}, ∅)` as a
connected component iff `A` contains no edge incident to `v`. -/
theorem isolatedVertex_component_iff {G : SimpleGraph V} {A : Finset (Sym2 V)}
    (hA : A ⊆ graphEdges G) (v : V) :
    A ∈ isolatedVertexFamily G v ↔
      compVerts A ((partitionGraph A).connectedComponentMk v) = {v} := by
  rw [mem_isolatedVertexFamily_iff]
  constructor
  · rintro ⟨_, hno⟩
    ext u
    rw [mem_compVerts, Finset.mem_singleton, SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq]
    constructor
    · intro hreach
      by_contra huv
      obtain ⟨w, hvw⟩ := hreach.symm.nonempty_neighborSet_left (Ne.symm huv)
      rw [SimpleGraph.mem_neighborSet, partitionGraph_adj] at hvw
      exact hno s(v, w) hvw.1 (Sym2.mem_mk_left v w)
    · rintro rfl
      exact SimpleGraph.Reachable.refl _
  · intro hcomp
    refine ⟨hA, ?_⟩
    intro e heA hve
    refine Sym2.inductionOn e (fun a b hab hva ↦ ?_) heA hve
    have hne : a ≠ b := (G.mem_edgeSet.mp (mem_graphEdges.mp (hA hab))).ne
    have hadj : (partitionGraph A).Adj a b := partitionGraph_adj.mpr ⟨hab, hne⟩
    rcases Sym2.mem_iff.mp hva with rfl | rfl
    · have hb : b ∈ compVerts A ((partitionGraph A).connectedComponentMk v) := by
        rw [mem_compVerts, SimpleGraph.ConnectedComponent.mem_supp_iff,
          SimpleGraph.ConnectedComponent.eq]
        exact hadj.reachable.symm
      rw [hcomp, Finset.mem_singleton] at hb
      exact hne hb.symm
    · have ha : a ∈ compVerts A ((partitionGraph A).connectedComponentMk v) := by
        rw [mem_compVerts, SimpleGraph.ConnectedComponent.mem_supp_iff,
          SimpleGraph.ConnectedComponent.eq]
        exact hadj.reachable
      rw [hcomp, Finset.mem_singleton] at ha
      exact hne ha

/-- Sum of component weights equals total graph vertex weight `P = ∑_{v ∈ V} p(v)`. -/
theorem sum_compWeight_eq_total (p : V → ℕ) (A : Finset (Sym2 V))
    [Fintype (partitionGraph A).ConnectedComponent] :
    ∑ C : (partitionGraph A).ConnectedComponent, compWeight p A C = ∑ v : V, p v := by
  classical
  simp only [compWeight_eq_sum]
  rw [← Finset.sum_biUnion]
  · congr 1
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_compVerts, iff_true]
    exact ⟨(partitionGraph A).connectedComponentMk v,
      (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩
  · intro C₁ _ C₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [mem_compVerts, SimpleGraph.ConnectedComponent.mem_supp_iff] at hv₁ hv₂
    exact hne (hv₁.symm.trans hv₂)

/-- Disparity lower bound (`Sec. 4`, `main.tex:644`): if a graph partition has `k` connected
components and the weight ratio of any two components is at most `r ≥ 0`, then every component
has weight at least `P / (r * (k - 1) + 1)`. -/
theorem disparity_lower_bound (p : V → ℕ) (A : Finset (Sym2 V))
    [Fintype (partitionGraph A).ConnectedComponent]
    {r : ℝ} (hr : 0 ≤ r)
    (hratio : ∀ C₁ C₂ : (partitionGraph A).ConnectedComponent,
      (compWeight p A C₁ : ℝ) ≤ r * (compWeight p A C₂ : ℝ))
    (C : (partitionGraph A).ConnectedComponent) :
    (∑ v : V, (p v : ℝ)) /
        (r * ((Fintype.card (partitionGraph A).ConnectedComponent : ℝ) - 1) + 1) ≤
      (compWeight p A C : ℝ) := by
  classical
  set k : ℕ := Fintype.card (partitionGraph A).ConnectedComponent
  have hk_pos : 1 ≤ k := Fintype.card_pos_iff.mpr ⟨C⟩
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
  have hdenom_pos : 0 < r * ((k : ℝ) - 1) + 1 := by
    have : 0 ≤ r * ((k : ℝ) - 1) := mul_nonneg hr (by linarith)
    linarith
  rw [div_le_iff₀ hdenom_pos]
  have hsum : (∑ v : V, (p v : ℝ)) =
      ∑ C' : (partitionGraph A).ConnectedComponent, (compWeight p A C' : ℝ) := by
    have h := congrArg (Nat.castAddMonoidHom ℝ) (sum_compWeight_eq_total p A).symm
    simpa only [map_sum, Nat.coe_castAddMonoidHom] using h
  rw [hsum]
  have hsplit :
      ∑ C' : (partitionGraph A).ConnectedComponent, (compWeight p A C' : ℝ) =
        (compWeight p A C : ℝ) +
          ∑ C' ∈ Finset.univ.erase C, (compWeight p A C' : ℝ) :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ C)).symm
  rw [hsplit]
  have hbound :
      ∑ C' ∈ Finset.univ.erase C, (compWeight p A C' : ℝ) ≤
        ((Finset.univ.erase C).card : ℝ) * (r * (compWeight p A C : ℝ)) := by
    calc
      ∑ C' ∈ Finset.univ.erase C, (compWeight p A C' : ℝ)
        ≤ ∑ _C' ∈ Finset.univ.erase C, (r * (compWeight p A C : ℝ)) :=
          Finset.sum_le_sum fun C' _ ↦ hratio C' C
      _ = ((Finset.univ.erase C).card : ℝ) * (r * (compWeight p A C : ℝ)) := by
          simp
  have hcard : ((Finset.univ.erase C).card : ℝ) = (k : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ C), Finset.card_univ]
    rw [Nat.cast_sub hk_pos, Nat.cast_one]
  rw [hcard] at hbound
  linarith

end ObservationsFintype

section Observations

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Observation 1 and Minimal Cutsets (`Sec. 3.1`) -/

/-- **Observation 1** (`main.tex:269-276`, `\label{lem:component}`):
For a graph partition `A ⊆ E` and an edge set `S ⊆ E` with `(dom(S), S)` connected, `A`
contains `(dom(S), S)` as a connected component iff (1) `S ⊆ A` and (2) `A` contains no edge
`e ∈ E \ S` incident to a vertex in `dom(S)`. -/
theorem observation1_component_iff {G : SimpleGraph V} {A S : Finset (Sym2 V)}
    (hA : A ⊆ graphEdges G) (hS : IsConnectedEdgeSet G S) :
    IsEdgeComponentIn G A S ↔
      S ⊆ A ∧ ∀ e ∈ graphEdges G \ S, (∃ v ∈ e, v ∈ edgeDom S) → e ∉ A := by
  rw [isEdgeComponentIn_iff]
  rw [isConnectedEdgeSet_iff] at hS
  constructor
  · rintro ⟨_, hSA, hno, _⟩
    refine ⟨hSA, ?_⟩
    intro e he ⟨v, hve, hvdom⟩ heA
    have heAS : e ∈ A \ S := Finset.mem_sdiff.mpr ⟨heA, (Finset.mem_sdiff.mp he).2⟩
    exact hno e heAS v hve hvdom
  · rintro ⟨hSA, hno⟩
    refine ⟨hA, hSA, ?_, hS.2⟩
    intro e heAS v hve hvdom
    rcases Finset.mem_sdiff.mp heAS with ⟨heA, heS⟩
    exact hno e (Finset.mem_sdiff.mpr ⟨hA heA, heS⟩) ⟨v, hve, hvdom⟩ heA

/-- Observation 1 restated in terms of `MatchesSignedSet` and `signedSubgraphWithMinCut`
(`Eqs. (1)–(3)`, `main.tex:278-283`). -/
theorem observation1_matches_signedSubgraph {G : SimpleGraph V} {A S : Finset (Sym2 V)}
    (hA : A ⊆ graphEdges G) (hS : IsConnectedEdgeSet G S) :
    IsEdgeComponentIn G A S ↔ MatchesSignedSet A (signedSubgraphWithMinCut G S) := by
  rw [observation1_component_iff hA hS, matchesSignedSet_iff]
  rw [isConnectedEdgeSet_iff] at hS
  rw [pos_signedSubgraphWithMinCut hS.1, Finset.disjoint_left]
  constructor
  · rintro ⟨hSA, hno⟩
    refine ⟨hSA, ?_⟩
    intro e he
    rw [mem_neg_signedSubgraphWithMinCut] at he
    exact hno e he.1 he.2
  · rintro ⟨hSA, hdisj⟩
    refine ⟨hSA, ?_⟩
    intro e he hdom
    exact hdisj (mem_neg_signedSubgraphWithMinCut.mpr ⟨he, hdom⟩)

/-- Minimal cutset property (`main.tex:284-287`): removing `abs(S^-)` from `G` leaves
`(dom(S), S)` as a connected component, and `abs(S^-)` is the unique minimum among all cutsets
`K ⊆ E \ S` whose removal leaves `(dom(S), S)` as a connected component. -/
theorem signedSubgraphWithMinCut_is_min_cutset {G : SimpleGraph V} {S : Finset (Sym2 V)}
    (hS : IsConnectedEdgeSet G S) :
    IsEdgeComponentIn G (graphEdges G \ (signedSubgraphWithMinCut G S).neg) S ∧
      ∀ K : Finset (Sym2 V),
        IsEdgeComponentIn G (graphEdges G \ K) S →
        (signedSubgraphWithMinCut G S).neg ⊆ K := by
  have hSsub : S ⊆ graphEdges G := (isConnectedEdgeSet_iff.mp hS).1
  constructor
  · rw [observation1_matches_signedSubgraph Finset.sdiff_subset hS, matchesSignedSet_iff]
    rw [pos_signedSubgraphWithMinCut hSsub]
    refine ⟨?_, Finset.disjoint_sdiff⟩
    intro e heS
    refine Finset.mem_sdiff.mpr ⟨hSsub heS, ?_⟩
    intro hneg
    exact Finset.disjoint_left.mp (signedSubgraphWithMinCut G S).disjoint_pos_neg
      (by rwa [pos_signedSubgraphWithMinCut hSsub]) hneg
  · intro K hK e hneg
    rw [observation1_matches_signedSubgraph Finset.sdiff_subset hS, matchesSignedSet_iff] at hK
    have hnotmem : e ∉ graphEdges G \ K := Finset.disjoint_left.mp hK.2 hneg
    rw [mem_neg_signedSubgraphWithMinCut] at hneg
    have heG : e ∈ graphEdges G := (Finset.mem_sdiff.mp hneg.1).1
    by_contra heK
    exact hnotmem (Finset.mem_sdiff.mpr ⟨heG, heK⟩)

/-! ### Bridge to Mathlib `SimpleGraph.ConnectedComponent` -/

private theorem reachable_of_mem_edgeDom_closed {A S : Finset (Sym2 V)}
    (hno : ∀ e ∈ A \ S, ∀ v ∈ e, v ∉ edgeDom S)
    {u v : V} (hu : u ∈ edgeDom S) (hreach : (partitionGraph A).Reachable u v) :
    v ∈ edgeDom S := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => exact hu
  | @cons a b c hab _ ih =>
    apply ih
    rw [partitionGraph_adj] at hab
    by_cases hmemS : s(a, b) ∈ S
    · exact mem_edgeDom.mpr ⟨s(a, b), hmemS, Sym2.mem_mk_right a b⟩
    · exfalso
      exact hno s(a, b) (Finset.mem_sdiff.mpr ⟨hab.1, hmemS⟩) a (Sym2.mem_mk_left a b) hu

omit [Fintype V] [DecidableEq V] in
private theorem sym2_eq_mk_of_mem_of_ne {e : Sym2 V} {w v : V}
    (hw : w ∈ e) (hv : v ∈ e) (hvw : w ≠ v) : e = s(w, v) := by
  refine Sym2.inductionOn e (fun a b hwa hva ↦ ?_) hw hv
  rw [Sym2.mem_iff] at hwa hva
  rcases hwa with rfl | rfl <;> rcases hva with rfl | rfl
  · exact absurd rfl hvw
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hvw

/-- Bridge theorem connecting the paper's literal definition `IsEdgeComponentIn G A S`
(`main.tex:99`) to Mathlib's `SimpleGraph.ConnectedComponent` for any nonempty edge set `S`. -/
theorem isEdgeComponentIn_iff_exists_connectedComponent {G : SimpleGraph V}
    {A S : Finset (Sym2 V)} (hA : A ⊆ graphEdges G) (hS_ne : S.Nonempty) :
    IsEdgeComponentIn G A S ↔
      ∃ C : (partitionGraph A).ConnectedComponent,
        compVerts A C = edgeDom S ∧
        (A.filter fun e ↦ ∃ v ∈ e, v ∈ compVerts A C) = S := by
  rw [isEdgeComponentIn_iff]
  constructor
  · rintro ⟨_, hSA, hno, hconn⟩
    obtain ⟨u₀, hu₀⟩ := edgeDom_nonempty_of_nonempty hS_ne
    refine ⟨(partitionGraph A).connectedComponentMk u₀, ?_, ?_⟩
    · ext v
      rw [mem_compVerts, SimpleGraph.ConnectedComponent.mem_supp_iff,
        SimpleGraph.ConnectedComponent.eq]
      constructor
      · intro hreach
        exact reachable_of_mem_edgeDom_closed hno hu₀ hreach.symm
      · intro hv
        exact ((hconn u₀ hu₀ v hv).mono (partitionGraph_mono hSA)).symm
    · ext e
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨heA, v, hve, hvC⟩
        have hvdom : v ∈ edgeDom S := by
          rw [mem_compVerts, SimpleGraph.ConnectedComponent.mem_supp_iff,
            SimpleGraph.ConnectedComponent.eq] at hvC
          exact reachable_of_mem_edgeDom_closed hno hu₀ hvC.symm
        by_contra heS
        exact hno e (Finset.mem_sdiff.mpr ⟨heA, heS⟩) v hve hvdom
      · intro heS
        refine ⟨hSA heS, ?_⟩
        refine Sym2.inductionOn e (fun a b hab ↦ ?_) heS
        refine ⟨a, Sym2.mem_mk_left a b, ?_⟩
        rw [mem_compVerts, SimpleGraph.ConnectedComponent.mem_supp_iff,
          SimpleGraph.ConnectedComponent.eq]
        have ha : a ∈ edgeDom S := mem_edgeDom.mpr ⟨s(a, b), hab, Sym2.mem_mk_left a b⟩
        exact ((hconn u₀ hu₀ a ha).mono (partitionGraph_mono hSA)).symm
  · rintro ⟨C, hverts, hedges⟩
    have hSA : S ⊆ A := by
      rw [← hedges]
      exact Finset.filter_subset _ _
    have hno : ∀ e ∈ A \ S, ∀ v ∈ e, v ∉ edgeDom S := by
      intro e heAS v hve hvdom
      rcases Finset.mem_sdiff.mp heAS with ⟨heA, heS⟩
      apply heS
      rw [← hedges, Finset.mem_filter]
      exact ⟨heA, v, hve, hverts.symm ▸ hvdom⟩
    refine ⟨hA, hSA, hno, ?_⟩
    intro u hu v hv
    have huC : u ∈ C.supp := mem_compVerts.mp (hverts.symm ▸ hu)
    have hvC : v ∈ C.supp := mem_compVerts.mp (hverts.symm ▸ hv)
    have hreachA : (partitionGraph A).Reachable u v := by
      rw [← SimpleGraph.ConnectedComponent.eq]
      exact (SimpleGraph.ConnectedComponent.mem_supp_iff C u).mp huC |>.trans
        ((SimpleGraph.ConnectedComponent.mem_supp_iff C v).mp hvC).symm
    clear hv huC hvC
    obtain ⟨p⟩ := hreachA
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab _ ih =>
      have haS : a ∈ edgeDom S := hu
      rw [partitionGraph_adj] at hab
      have habS : s(a, b) ∈ S := by
        by_contra hnot
        exact hno s(a, b) (Finset.mem_sdiff.mpr ⟨hab.1, hnot⟩) a (Sym2.mem_mk_left a b) haS
      have hbS : b ∈ edgeDom S := mem_edgeDom.mpr ⟨s(a, b), habS, Sym2.mem_mk_right a b⟩
      have hab_adj : (partitionGraph S).Adj a b := partitionGraph_adj.mpr ⟨habS, hab.2⟩
      exact hab_adj.reachable.trans (ih hbS)

/-- Every connected component `C` of `(V, A)` either is an isolated vertex `({v}, ∅)` or is
realized by a nonempty edge set `S` satisfying `IsEdgeComponentIn G A S` with equal vertex set. -/
theorem connectedComponent_cases {G : SimpleGraph V} {A : Finset (Sym2 V)}
    (hA : A ⊆ graphEdges G) (C : (partitionGraph A).ConnectedComponent) :
    (∃ v : V, compVerts A C = {v} ∧ A ∈ isolatedVertexFamily G v) ∨
      (∃ S : Finset (Sym2 V),
        S.Nonempty ∧ IsEdgeComponentIn G A S ∧ compVerts A C = edgeDom S) := by
  set S := A.filter fun e ↦ ∃ v ∈ e, v ∈ compVerts A C
  by_cases hSne : S.Nonempty
  · right
    have hverts : compVerts A C = edgeDom S := by
      ext v
      rw [mem_edgeDom]
      constructor
      · intro hvC
        obtain ⟨e₀, he₀⟩ := hSne
        rw [Finset.mem_filter] at he₀
        rcases he₀ with ⟨he₀A, w, hwe₀, hwC⟩
        by_cases hvw : v = w
        · subst hvw
          exact ⟨e₀, Finset.mem_filter.mpr ⟨he₀A, v, hwe₀, hvC⟩, hwe₀⟩
        · have hreach : (partitionGraph A).Reachable v w := by
            rw [← SimpleGraph.ConnectedComponent.eq]
            have hv' := (SimpleGraph.ConnectedComponent.mem_supp_iff C v).mp (mem_compVerts.mp hvC)
            have hw' := (SimpleGraph.ConnectedComponent.mem_supp_iff C w).mp (mem_compVerts.mp hwC)
            exact hv'.trans hw'.symm
          obtain ⟨u, hvu⟩ := hreach.nonempty_neighborSet_left hvw
          rw [SimpleGraph.mem_neighborSet, partitionGraph_adj] at hvu
          refine ⟨s(v, u), Finset.mem_filter.mpr ⟨hvu.1, v, Sym2.mem_mk_left v u, hvC⟩,
            Sym2.mem_mk_left v u⟩
      · rintro ⟨e, heS, hve⟩
        rw [Finset.mem_filter] at heS
        rcases heS with ⟨heA, w, hwe, hwC⟩
        have hreach : (partitionGraph A).Reachable w v := by
          by_cases hvw : w = v
          · exact hvw ▸ SimpleGraph.Reachable.refl w
          · have heq : e = s(w, v) := sym2_eq_mk_of_mem_of_ne hwe hve hvw
            have hadj : (partitionGraph A).Adj w v :=
              partitionGraph_adj.mpr ⟨heq ▸ heA, hvw⟩
            exact hadj.reachable
        rw [mem_compVerts, SimpleGraph.ConnectedComponent.mem_supp_iff] at hwC ⊢
        rw [← hwC, SimpleGraph.ConnectedComponent.eq]
        exact hreach.symm
    refine ⟨S, hSne, ?_, hverts⟩
    exact (isEdgeComponentIn_iff_exists_connectedComponent hA hSne).mpr ⟨C, hverts, rfl⟩
  · left
    rw [Finset.not_nonempty_iff_eq_empty] at hSne
    obtain ⟨v, hvC⟩ := C.nonempty_supp
    have hvC' : v ∈ compVerts A C := mem_compVerts.mpr hvC
    have hnoinc : ∀ e ∈ A, v ∉ e := by
      intro e heA hve
      have : e ∈ S := Finset.mem_filter.mpr ⟨heA, v, hve, hvC'⟩
      rw [hSne] at this
      exact Finset.notMem_empty e this
    refine ⟨v, ?_, mem_isolatedVertexFamily_iff.mpr ⟨hA, hnoinc⟩⟩
    ext u
    rw [mem_compVerts, Finset.mem_singleton, SimpleGraph.ConnectedComponent.mem_supp_iff]
    constructor
    · intro huC
      have hreach : (partitionGraph A).Reachable v u := by
        rw [← SimpleGraph.ConnectedComponent.eq]
        exact (SimpleGraph.ConnectedComponent.mem_supp_iff C v).mp hvC |>.trans huC.symm
      by_contra huv
      obtain ⟨w, hvw⟩ := hreach.nonempty_neighborSet_left (Ne.symm huv)
      rw [SimpleGraph.mem_neighborSet, partitionGraph_adj] at hvw
      exact hnoinc s(v, w) hvw.1 (Sym2.mem_mk_left v w)
    · rintro rfl
      exact (SimpleGraph.ConnectedComponent.mem_supp_iff C u).mp hvC

/-! ### Observation 2 (`Sec. 3.3`) -/

/-- **Observation 2** (`main.tex:333-339`, `\label{lem:bordered_subgraph}`):
A signed subgraph `T` of `G` is a signed subgraph with minimal cutset (for some edge set `S ⊆ E`,
connected or disconnected) iff:
1. For all `v ∈ V`, not both a zero edge and a positive edge are incident to `v`.
2. For all negative edges `{u, v}`, a positive edge is incident to at least one of `u` and `v`. -/
theorem observation2_minimal_cutset_iff {G : SimpleGraph V} {T : SignedSet (Sym2 V)} :
    SatisfiesObs2 G T ↔ ∃ S ⊆ graphEdges G, T = signedSubgraphWithMinCut G S := by
  rw [satisfiesObs2_iff]
  constructor
  · rintro ⟨hpos, hneg, hcond1, hcond2⟩
    refine ⟨T.pos, hpos, ?_⟩
    ext e
    · rw [pos_signedSubgraphWithMinCut hpos]
    · rw [mem_neg_signedSubgraphWithMinCut]
      constructor
      · intro he
        have henotpos : e ∉ T.pos := Finset.disjoint_right.mp T.disjoint_pos_neg he
        refine ⟨Finset.mem_sdiff.mpr ⟨hneg he, henotpos⟩, ?_⟩
        rcases hcond2 e he with ⟨v, hve, e', he'pos, hve'⟩
        exact ⟨v, hve, mem_edgeDom.mpr ⟨e', he'pos, hve'⟩⟩
      · rintro ⟨he, v, hve, hvdom⟩
        rcases Finset.mem_sdiff.mp he with ⟨heG, hepos⟩
        rw [mem_edgeDom] at hvdom
        by_contra heneg
        have hezero : e ∈ graphEdges G \ T.abs := by
          refine Finset.mem_sdiff.mpr ⟨heG, ?_⟩
          rw [SignedSet.mem_abs]
          push Not
          exact ⟨hepos, heneg⟩
        exact hcond1 v ⟨⟨e, hezero, hve⟩, hvdom⟩
  · rintro ⟨S, hS, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [pos_signedSubgraphWithMinCut hS]
      exact hS
    · intro e he
      rw [mem_neg_signedSubgraphWithMinCut] at he
      exact (Finset.mem_sdiff.mp he.1).1
    · intro v ⟨⟨e₁, he₁, hve₁⟩, ⟨e₂, he₂, hve₂⟩⟩
      rw [pos_signedSubgraphWithMinCut hS] at he₂
      rcases Finset.mem_sdiff.mp he₁ with ⟨he₁G, he₁abs⟩
      rw [SignedSet.mem_abs, pos_signedSubgraphWithMinCut hS] at he₁abs
      push Not at he₁abs
      have he₁neg : e₁ ∈ (signedSubgraphWithMinCut G S).neg :=
        mem_neg_signedSubgraphWithMinCut.mpr
          ⟨Finset.mem_sdiff.mpr ⟨he₁G, he₁abs.1⟩, ⟨v, hve₁, mem_edgeDom.mpr ⟨e₂, he₂, hve₂⟩⟩⟩
      exact he₁abs.2 he₁neg
    · intro e he
      rw [mem_neg_signedSubgraphWithMinCut] at he
      rcases he.2 with ⟨v, hve, hvdom⟩
      rw [mem_edgeDom] at hvdom
      rcases hvdom with ⟨e', he'S, hve'⟩
      exact ⟨v, hve, e', by rwa [pos_signedSubgraphWithMinCut hS], hve'⟩

/-! ### Set-Theoretic Pipeline Correctness (`Sec. 3.1, 3.4`) -/

/-- The signed family `𝒮^± = {S^± | S ∈ 𝒮}` (`Sec. 3.1`, `main.tex:299`). -/
noncomputable def signedForbiddenSubgraphs (G : SimpleGraph V) (p : V → ℕ) (L : ℕ) :
    Set (SignedSet (Sym2 V)) :=
  signedSubgraphWithMinCut G '' forbiddenComponents G p L

/-- The edge-bearing superset family of Eq. (4) (`main.tex:384-389`): partitions matching some
signed forbidden component in `𝒮^±`. -/
def forbiddenSupersetEdge (G : SimpleGraph V) (p : V → ℕ) (L : ℕ) : Set (Finset (Sym2 V)) :=
  {A | A ⊆ graphEdges G ∧ ∃ T ∈ signedForbiddenSubgraphs G p L, MatchesSignedSet A T}

/-- The complete forbidden partition family `𝒮^↑` combining Eq. (4) with single-vertex families
`ℱ_v` for `p(v) < L` (`Sec. 3.4`, `main.tex:396-397`). -/
def forbiddenSupersetFull (G : SimpleGraph V) (p : V → ℕ) (L : ℕ) : Set (Finset (Sym2 V)) :=
  forbiddenSupersetEdge G p L ∪ ⋃ (v : V) (_ : p v < L), isolatedVertexFamily G v

/-- Unfolding lemma for `forbiddenSupersetFull G p L` (`Sec. 3.1, 3.4`). -/
theorem mem_forbiddenSupersetFull_def {G : SimpleGraph V} {p : V → ℕ} {L : ℕ}
    {A : Finset (Sym2 V)} :
    A ∈ forbiddenSupersetFull G p L ↔
      (A ⊆ graphEdges G ∧
        ∃ S ∈ forbiddenComponents G p L, MatchesSignedSet A (signedSubgraphWithMinCut G S)) ∨
      (A ⊆ graphEdges G ∧ ∃ v : V, p v < L ∧ ∀ e ∈ A, v ∉ e) := by
  simp [forbiddenSupersetFull, forbiddenSupersetEdge, signedForbiddenSubgraphs,
    mem_isolatedVertexFamily_iff]

/-- Fundamental soundness of the 4-step algorithm (`Sec. 3.1, 3.4`): a graph partition `A ⊆ E`
lies in `𝒮^↑` iff it violates the lower bound constraint `L`. -/
theorem mem_forbiddenSupersetFull_iff {G : SimpleGraph V} {p : V → ℕ} {L : ℕ}
    {A : Finset (Sym2 V)} (hA : A ⊆ graphEdges G) :
    A ∈ forbiddenSupersetFull G p L ↔ ¬ SatisfiesLowerBound p L A := by
  rw [satisfiesLowerBound_iff]
  constructor
  · rintro (⟨_, T, ⟨S, hS, rfl⟩, hmatch⟩ | hIso) hsat
    · rcases mem_forbiddenComponents_iff.mp hS with ⟨hSne, hSconn, hSwt⟩
      have hcomp : IsEdgeComponentIn G A S :=
        (observation1_matches_signedSubgraph hA hSconn).mpr hmatch
      obtain ⟨C, hverts, _⟩ :=
        (isEdgeComponentIn_iff_exists_connectedComponent hA hSne).mp hcomp
      have hge := hsat C
      have heq : compWeight p A C = edgeDomWeight p S := by
        rw [compWeight_eq_sum, edgeDomWeight_eq_sum, hverts]
      omega
    · simp only [Set.mem_iUnion] at hIso
      rcases hIso with ⟨v, hvlt, hAv⟩
      have hverts := (isolatedVertex_component_iff hA v).mp hAv
      have hge := hsat ((partitionGraph A).connectedComponentMk v)
      have heq : compWeight p A ((partitionGraph A).connectedComponentMk v) = p v := by
        rw [compWeight_eq_sum, hverts, Finset.sum_singleton]
      omega
  · intro hnot
    push Not at hnot
    rcases hnot with ⟨C, hClt⟩
    rcases connectedComponent_cases hA C with
      ⟨v, hverts, hAv⟩ | ⟨S, hSne, hcomp, hverts⟩
    · right
      simp only [Set.mem_iUnion]
      refine ⟨v, ?_, hAv⟩
      have heq : compWeight p A C = p v := by
        rw [compWeight_eq_sum, hverts, Finset.sum_singleton]
      omega
    · left
      rcases isEdgeComponentIn_iff.mp hcomp with ⟨_, hSA, _, hSreach⟩
      have hSconn : IsConnectedEdgeSet G S := isConnectedEdgeSet_iff.mpr ⟨hSA.trans hA, hSreach⟩
      have hSwt : edgeDomWeight p S < L := by
        have heq : compWeight p A C = edgeDomWeight p S := by
          rw [compWeight_eq_sum, edgeDomWeight_eq_sum, hverts]
        omega
      refine ⟨hA, signedSubgraphWithMinCut G S,
        ⟨S, mem_forbiddenComponents_iff.mpr ⟨hSne, hSconn, hSwt⟩, rfl⟩, ?_⟩
      exact (observation1_matches_signedSubgraph hA hSconn).mp hcomp

/-- Step 4 set-difference correctness (`main.tex:301`):
`𝒜 \ 𝒮^↑ = {A ∈ 𝒜 | SatisfiesLowerBound}`. -/
theorem pipeline_set_diff_eq {G : SimpleGraph V} {p : V → ℕ} {L : ℕ}
    {𝒜 : Set (Finset (Sym2 V))} (h𝒜 : ∀ A ∈ 𝒜, A ⊆ graphEdges G) :
    𝒜 \ forbiddenSupersetFull G p L = {A ∈ 𝒜 | SatisfiesLowerBound p L A} := by
  ext A
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hA, hnot⟩
    refine ⟨hA, ?_⟩
    by_contra hfail
    exact hnot ((mem_forbiddenSupersetFull_iff (h𝒜 A hA)).mpr hfail)
  · rintro ⟨hA, hsat⟩
    refine ⟨hA, ?_⟩
    rw [mem_forbiddenSupersetFull_iff (h𝒜 A hA)]
    exact not_not.mpr hsat

/-- Cardinality preservation (`main.tex:680`): `S ↦ S^±` is injective on edge subsets of `G`, so
`|𝒮^±| = |𝒮|`. -/
theorem signedSubgraphWithMinCut_injOn (G : SimpleGraph V) :
    Set.InjOn (signedSubgraphWithMinCut G) {S | S ⊆ graphEdges G} := by
  intro S₁ hS₁ S₂ hS₂ heq
  have := congrArg SignedSet.pos heq
  rwa [pos_signedSubgraphWithMinCut hS₁, pos_signedSubgraphWithMinCut hS₂] at this

/-- Exact cardinality equality `|𝒮^±| = |𝒮|` (`main.tex:680`). -/
theorem natCard_signedForbidden_eq (G : SimpleGraph V) (p : V → ℕ) (L : ℕ) :
    Nat.card (signedForbiddenSubgraphs G p L) = Nat.card (forbiddenComponents G p L) := by
  have hinj : Set.InjOn (signedSubgraphWithMinCut G) (forbiddenComponents G p L) :=
    (signedSubgraphWithMinCut_injOn G).mono fun _ h ↦
      (isConnectedEdgeSet_iff.mp (mem_forbiddenComponents_iff.mp h).2.1).1
  exact Nat.card_congr (Equiv.Set.imageOfInjOn (signedSubgraphWithMinCut G) _ hinj).symm

/-! ### Section 4 Induced Partitions Bijection -/

/-- An induced graph partition (`Sec. 4`, `main.tex:633`): `A ⊆ E` such that every connected
component of `(V, A)` is an induced subgraph of `G`. -/
def IsInducedPartition (G : SimpleGraph V) (A : Finset (Sym2 V)) : Prop :=
  A ⊆ graphEdges G ∧
    ∀ u v : V, G.Adj u v → (partitionGraph A).Reachable u v → s(u, v) ∈ A

/-- A vertex partition (`Setoid V`) whose equivalence classes induce connected subgraphs of `G`. -/
def IsConnectedVertexPartition (G : SimpleGraph V) (π : Setoid V) : Prop :=
  ∀ u v : V, π u v →
    (SimpleGraph.fromEdgeSet
      {e ∈ G.edgeSet | ∀ a b : V, e = s(a, b) → π a b}).Reachable u v

/-- Bijection between induced graph partitions and vertex partitions into `G`-connected blocks
(`Sec. 4`, `main.tex:634`). -/
noncomputable def inducedPartition_equiv_connectedSetoid (G : SimpleGraph V) :
    {A : Finset (Sym2 V) // IsInducedPartition G A} ≃
      {π : Setoid V // IsConnectedVertexPartition G π} where
  toFun A :=
    ⟨(partitionGraph A.1).reachableSetoid, by
      intro u v hreach
      have hle : partitionGraph A.1 ≤
          SimpleGraph.fromEdgeSet
            {e ∈ G.edgeSet | ∀ a b : V, e = s(a, b) → (partitionGraph A.1).Reachable a b} := by
        intro x y hxy
        rw [SimpleGraph.fromEdgeSet_adj]
        rw [partitionGraph_adj] at hxy
        refine ⟨⟨mem_graphEdges.mp (A.2.1 hxy.1), ?_⟩, hxy.2⟩
        intro a b hab
        have hxy' : (partitionGraph A.1).Adj x y := partitionGraph_adj.mpr hxy
        rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hxy'.reachable
        · exact hxy'.reachable.symm
      exact hreach.mono hle⟩
  invFun π := by
    classical
    refine ⟨(graphEdges G).filter fun e ↦ ∀ a b : V, e = s(a, b) → π.1 a b, ?_⟩
    set A := (graphEdges G).filter fun e ↦ ∀ a b : V, e = s(a, b) → π.1 a b
    have hA_sub : A ⊆ graphEdges G := Finset.filter_subset _ _
    have hreach_eq : ∀ u v : V, (partitionGraph A).Reachable u v ↔ π.1 u v := by
      intro u v
      constructor
      · intro h
        obtain ⟨p⟩ := h
        induction p with
        | nil => exact π.1.refl _
        | @cons a b c hab _ ih =>
          rw [partitionGraph_adj] at hab
          have hab' := (Finset.mem_filter.mp hab.1).2 a b rfl
          exact π.1.trans hab' ih
      · intro huv
        have h := π.2 u v huv
        refine h.mono ?_
        intro x y hxy
        rw [SimpleGraph.fromEdgeSet_adj] at hxy
        rw [partitionGraph_adj]
        refine ⟨Finset.mem_filter.mpr ⟨mem_graphEdges.mpr hxy.1.1, hxy.1.2⟩, hxy.2⟩
    refine ⟨hA_sub, ?_⟩
    intro u v hadj hreach
    refine Finset.mem_filter.mpr ⟨mem_graphEdges.mpr (G.mem_edgeSet.mpr hadj), ?_⟩
    intro a b hab
    have huv : π.1 u v := (hreach_eq u v).mp hreach
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huv
    · exact π.1.symm huv
  left_inv A := by
    classical
    apply Subtype.ext
    ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨heG, hrel⟩
      refine Sym2.inductionOn e (fun u v huv hrel' ↦ ?_) heG hrel
      exact A.2.2 u v (G.mem_edgeSet.mp (mem_graphEdges.mp huv)) (hrel' u v rfl)
    · intro heA
      refine ⟨A.2.1 heA, ?_⟩
      intro a b hab
      subst hab
      exact (partitionGraph_adj_of_mem (fun x hx ↦ mem_graphEdges.mp (A.2.1 hx)) heA).reachable
  right_inv π := by
    classical
    apply Subtype.ext
    apply Setoid.ext
    intro u v
    change (partitionGraph ((graphEdges G).filter
      fun e ↦ ∀ a b : V, e = s(a, b) → π.1 a b)).Reachable u v ↔ π.1 u v
    constructor
    · intro h
      obtain ⟨p⟩ := h
      induction p with
      | nil => exact π.1.refl _
      | @cons a b c hab _ ih =>
        rw [partitionGraph_adj] at hab
        exact π.1.trans ((Finset.mem_filter.mp hab.1).2 a b rfl) ih
    · intro huv
      refine (π.2 u v huv).mono ?_
      intro x y hxy
      rw [SimpleGraph.fromEdgeSet_adj] at hxy
      rw [partitionGraph_adj]
      exact ⟨Finset.mem_filter.mpr ⟨mem_graphEdges.mpr hxy.1.1, hxy.1.2⟩, hxy.2⟩

end Observations

end Papers.arxiv_1804_02160
