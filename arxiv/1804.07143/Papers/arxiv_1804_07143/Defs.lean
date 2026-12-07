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

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Data.Set.Card
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.SphereTriangulation
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat
import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring

/-!
# Common Foundation and Kuratowski Subdivision Model for Maximum Planar Subgraph

This module formalizes Section 2 of Markus Chimani, Ivo Hedtke, and Tilo Wiedera,
*"Exact Algorithms for the Maximum Planar Subgraph Problem: New Models and Experiments"*
(`arXiv:1804.07143`, `main.tex`, lines 299–381):

* Binary edge-selection variables `s : G.edgeSet → ℤ` (`IsBinary`, `subgraphOf`, `edgeSelectorOf`)
  and the weighted Maximum Planar Subgraph objective (`edgeWeightSum`, `maxPlanarSubgraphWeight`)
  along with the inverse measure `skewness` (`main.tex:259–260, 344–350`).
* Standing preprocessing assumptions of Section 2.2 (`IsNonPlanarCore`, `main.tex:341`) and
  Euler's planar edge bound (`euler_edge_bound`, `main.tex:351–352`).
* Kuratowski's Theorem (`kuratowski_theorem`, `main.tex:356–358`) and the Kuratowski subdivision
  ILP formulation (`IsExactSubdivisionOf`, `IsKuratowskiSubdivision`, `KuratowskiILPFeasible`,
  `kuratowskiILP_iff_isTopologicallyPlanar`, `kuratowskiILP_maxWeight_eq`, `main.tex:359–361`).
-/

public section

open SimpleGraph

namespace Papers.arxiv_1804_07143

section BinaryVariables

variable {α : Type*}

/-- A `ℤ`-valued ILP variable assignment is binary if every coordinate lies in `{0, 1}`. -/
def IsBinary (f : α → ℤ) : Prop :=
  ∀ a : α, f a = 0 ∨ f a = 1

theorem isBinary_iff {f : α → ℤ} : IsBinary f ↔ ∀ a : α, f a = 0 ∨ f a = 1 :=
  Iff.rfl

theorem IsBinary.eq_zero_or_one {f : α → ℤ} (hf : IsBinary f) (a : α) :
    f a = 0 ∨ f a = 1 :=
  hf a

theorem IsBinary.nonneg {f : α → ℤ} (hf : IsBinary f) (a : α) : 0 ≤ f a := by
  rcases hf a with h | h <;> omega

theorem IsBinary.le_one {f : α → ℤ} (hf : IsBinary f) (a : α) : f a ≤ 1 := by
  rcases hf a with h | h <;> omega

theorem IsBinary.eq_one_iff_ne_zero {f : α → ℤ} (hf : IsBinary f) (a : α) :
    f a = 1 ↔ f a ≠ 0 := by
  rcases hf a with h | h <;> simp [h]

theorem IsBinary.eq_zero_iff_ne_one {f : α → ℤ} (hf : IsBinary f) (a : α) :
    f a = 0 ↔ f a ≠ 1 := by
  rcases hf a with h | h <;> simp [h]

theorem IsBinary.eq_one_of_pos {f : α → ℤ} (hf : IsBinary f) {a : α} (h : 0 < f a) :
    f a = 1 := by
  rcases hf a with ha | ha <;> omega

end BinaryVariables

section CommonFoundation

variable {V : Type*}

/-- Spanning subgraph of `G` selected by a variable assignment `s : G.edgeSet → ℤ`: an edge
`{u, v}` of `G` is retained if and only if `s ⟨s(u, v), _⟩ = 1`. -/
def subgraphOf (G : SimpleGraph V) (s : G.edgeSet → ℤ) : SimpleGraph V where
  Adj u v := ∃ h : G.Adj u v, s ⟨s(u, v), h⟩ = 1
  symm.symm u v := by
    rintro ⟨h, hs⟩
    refine ⟨h.symm, ?_⟩
    have heq : (⟨s(v, u), h.symm⟩ : G.edgeSet) = ⟨s(u, v), h⟩ := Subtype.ext Sym2.eq_swap
    rwa [heq]
  loopless.irrefl u := by
    rintro ⟨h, _⟩
    exact G.loopless.irrefl u h

theorem subgraphOf_adj_iff (G : SimpleGraph V) (s : G.edgeSet → ℤ) (u v : V) :
    (subgraphOf G s).Adj u v ↔ ∃ h : G.Adj u v, s ⟨s(u, v), h⟩ = 1 :=
  Iff.rfl

theorem subgraphOf_le (G : SimpleGraph V) (s : G.edgeSet → ℤ) : subgraphOf G s ≤ G :=
  fun _ _ ⟨h, _⟩ ↦ h

theorem mem_edgeSet_subgraphOf_iff (G : SimpleGraph V) (s : G.edgeSet → ℤ) (e : Sym2 V) :
    e ∈ (subgraphOf G s).edgeSet ↔ ∃ h : e ∈ G.edgeSet, s ⟨e, h⟩ = 1 := by
  induction e using Sym2.ind with
  | _ u v => exact subgraphOf_adj_iff G s u v

/-- Binary edge-selection vector `s_e ∈ {0, 1}` corresponding to a spanning subgraph `H ≤ G`. -/
noncomputable def edgeSelectorOf {G : SimpleGraph V} (H : SimpleGraph V) : G.edgeSet → ℤ :=
  fun e ↦ @ite _ (e.1 ∈ H.edgeSet) (Classical.dec _) 1 0

theorem edgeSelectorOf_isBinary {G : SimpleGraph V} (H : SimpleGraph V) :
    IsBinary (edgeSelectorOf (G := G) H) := by
  intro e
  unfold edgeSelectorOf
  split_ifs <;> simp

theorem edgeSelectorOf_eq_one_iff {G : SimpleGraph V} (H : SimpleGraph V) (e : G.edgeSet) :
    edgeSelectorOf (G := G) H e = 1 ↔ e.1 ∈ H.edgeSet := by
  unfold edgeSelectorOf
  split_ifs with h <;> simp [h]

theorem edgeSelectorOf_eq_zero_iff {G : SimpleGraph V} (H : SimpleGraph V) (e : G.edgeSet) :
    edgeSelectorOf (G := G) H e = 0 ↔ e.1 ∉ H.edgeSet := by
  unfold edgeSelectorOf
  split_ifs with h <;> simp [h]

theorem subgraphOf_edgeSelectorOf {G H : SimpleGraph V} (hHG : H ≤ G) :
    subgraphOf G (edgeSelectorOf H) = H := by
  ext u v
  rw [subgraphOf_adj_iff]
  constructor
  · rintro ⟨_, hs⟩
    exact (edgeSelectorOf_eq_one_iff H _).mp hs
  · intro huv
    exact ⟨hHG huv, (edgeSelectorOf_eq_one_iff H _).mpr huv⟩

theorem edgeSelectorOf_subgraphOf {G : SimpleGraph V} {s : G.edgeSet → ℤ} (hs : IsBinary s) :
    edgeSelectorOf (G := G) (subgraphOf G s) = s := by
  funext e
  rcases hs e with h0 | h1
  · rw [h0, edgeSelectorOf_eq_zero_iff, mem_edgeSet_subgraphOf_iff]
    rintro ⟨_, h⟩
    have : (⟨e.1, e.2⟩ : G.edgeSet) = e := rfl
    rw [this, h0] at h
    omega
  · rw [h1, edgeSelectorOf_eq_one_iff, mem_edgeSet_subgraphOf_iff]
    exact ⟨e.2, h1⟩

/-- Sum of edge selector variables equals the number of edges in `subgraphOf G s`. -/
theorem finsum_edgeSelector_eq_ncard [Finite V] {G : SimpleGraph V} {s : G.edgeSet → ℤ}
    (hs : IsBinary s) :
    (∑ᶠ e : G.edgeSet, s e) = ((subgraphOf G s).edgeSet.ncard : ℤ) := by
  cases nonempty_fintype V
  classical
  rw [finsum_eq_sum_of_fintype]
  have hcard : (subgraphOf G s).edgeSet.ncard =
      (Finset.univ.filter fun e : G.edgeSet ↦ s e = 1).card := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun e he ↦ ⟨e, (mem_edgeSet_subgraphOf_iff G s e).mp he |>.1⟩)
      ?_ ?_ ?_
    · intro e he
      rcases (mem_edgeSet_subgraphOf_iff G s e).mp he with ⟨hG, hs1⟩
      simp [hs1]
    · intro e₁ e₂ _ _ h
      exact congrArg Subtype.val h
    · intro ⟨e, he⟩ hmem
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact ⟨e, (mem_edgeSet_subgraphOf_iff G s e).mpr ⟨he, hmem⟩, rfl⟩
  rw [hcard, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rcases hs e with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Weighted objective `∑_{e ∈ E(G)} w(e) * s_e` of an edge-selection vector (`main.tex:349`). -/
noncomputable def edgeWeightSum (G : SimpleGraph V) (w : G.edgeSet → ℕ)
    (s : G.edgeSet → ℤ) : ℤ :=
  ∑ᶠ e : G.edgeSet, (w e : ℤ) * s e

theorem edgeWeightSum_eq_finsum (G : SimpleGraph V) (w : G.edgeSet → ℕ) (s : G.edgeSet → ℤ) :
    edgeWeightSum G w s = ∑ᶠ e : G.edgeSet, (w e : ℤ) * s e := by
  unfold edgeWeightSum; rfl

/-- Natural-number weight of a spanning subgraph `H ≤ G` under edge weights `w : G.edgeSet → ℕ`. -/
noncomputable def subgraphWeight (G : SimpleGraph V) (w : G.edgeSet → ℕ)
    (H : SimpleGraph V) : ℕ :=
  ∑ᶠ e : G.edgeSet, @ite _ (e.1 ∈ H.edgeSet) (Classical.dec _) (w e) 0

theorem edgeWeightSum_eq_subgraphWeight [Finite V] (G : SimpleGraph V) (w : G.edgeSet → ℕ)
    {s : G.edgeSet → ℤ} (hs : IsBinary s) :
    edgeWeightSum G w s = (subgraphWeight G w (subgraphOf G s) : ℤ) := by
  cases nonempty_fintype V
  classical
  unfold edgeWeightSum subgraphWeight
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rcases hs e with h0 | h1
  · have hnot : e.1 ∉ (subgraphOf G s).edgeSet := by
      rw [mem_edgeSet_subgraphOf_iff]
      rintro ⟨_, h⟩
      have : (⟨e.1, e.2⟩ : G.edgeSet) = e := rfl
      rw [this, h0] at h
      omega
    simp [h0, hnot]
  · have hmem : e.1 ∈ (subgraphOf G s).edgeSet :=
      (mem_edgeSet_subgraphOf_iff G s e.1).mpr ⟨e.2, h1⟩
    simp [h1, hmem]

theorem subgraphWeight_mono [Finite V] {G H₁ H₂ : SimpleGraph V} (w : G.edgeSet → ℕ)
    (hle : H₁ ≤ H₂) : subgraphWeight G w H₁ ≤ subgraphWeight G w H₂ := by
  cases nonempty_fintype V
  classical
  unfold subgraphWeight
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact (h2 (SimpleGraph.edgeSet_mono hle h1)).elim
  · exact Nat.zero_le _
  · exact le_rfl

theorem subgraphWeight_ones [Finite V] (G : SimpleGraph V) {H : SimpleGraph V} (hHG : H ≤ G) :
    subgraphWeight G (fun _ ↦ 1) H = H.edgeSet.ncard := by
  have h := edgeWeightSum_eq_subgraphWeight G (fun _ ↦ 1) (edgeSelectorOf_isBinary (G := G) H)
  rw [subgraphOf_edgeSelectorOf hHG] at h
  have hsum : edgeWeightSum G (fun _ ↦ 1) (edgeSelectorOf H) =
      ∑ᶠ e : G.edgeSet, edgeSelectorOf H e := by
    unfold edgeWeightSum
    simp
  rw [hsum, finsum_edgeSelector_eq_ncard (edgeSelectorOf_isBinary H),
    subgraphOf_edgeSelectorOf hHG] at h
  exact Int.ofNat.inj h.symm

/-- The Maximum Planar Subgraph optimal weight `max { ∑_{e ∈ E(H)} w(e) | H ≤ G planar }`
(`main.tex:256, 349`). -/
noncomputable def maxPlanarSubgraphWeight (G : SimpleGraph V) (w : G.edgeSet → ℕ) : ℕ :=
  sSup {k : ℕ | ∃ H : SimpleGraph V, H ≤ G ∧ H.IsTopologicallyPlanar ∧
    subgraphWeight G w H = k}

private lemma planarWeights_nonempty [Finite V] (G : SimpleGraph V) (w : G.edgeSet → ℕ) :
    {k : ℕ | ∃ H : SimpleGraph V, H ≤ G ∧ H.IsTopologicallyPlanar ∧
      subgraphWeight G w H = k}.Nonempty := by
  refine ⟨subgraphWeight G w ⊥, ⊥, bot_le, ?_, rfl⟩
  rw [isTopologicallyPlanar_iff_isKuratowskiPlanar]
  have hbot_eq : ∀ {a b : V}, (⊥ : SimpleGraph V).Walk a b → a = b := by
    intro a b w
    cases w with
    | nil => rfl
    | cons h _ => exact h.elim
  constructor
  · rintro ⟨f, hf, P, _⟩
    have h01 : (completeGraph (Fin 5)).Adj 0 1 := by decide
    exact absurd (hf (hbot_eq (P h01))) (by decide)
  · rintro ⟨f, hf, P, _⟩
    have h01 : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inl 0) (Sum.inr 0) := by simp
    have hEq := hf (hbot_eq (P h01))
    cases hEq

private lemma planarWeights_bddAbove [Finite V] (G : SimpleGraph V) (w : G.edgeSet → ℕ) :
    BddAbove {k : ℕ | ∃ H : SimpleGraph V, H ≤ G ∧ H.IsTopologicallyPlanar ∧
      subgraphWeight G w H = k} := by
  refine ⟨subgraphWeight G w G, ?_⟩
  rintro k ⟨H, hHG, _, rfl⟩
  exact subgraphWeight_mono w hHG

theorem subgraphWeight_le_maxPlanarSubgraphWeight [Finite V] {G H : SimpleGraph V}
    (w : G.edgeSet → ℕ) (hHG : H ≤ G) (hpl : H.IsTopologicallyPlanar) :
    subgraphWeight G w H ≤ maxPlanarSubgraphWeight G w :=
  le_csSup (planarWeights_bddAbove G w) ⟨H, hHG, hpl, rfl⟩

theorem exists_planar_subgraph_eq_maxPlanarSubgraphWeight [Finite V] (G : SimpleGraph V)
    (w : G.edgeSet → ℕ) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsTopologicallyPlanar ∧
      subgraphWeight G w H = maxPlanarSubgraphWeight G w :=
  Nat.sSup_mem (planarWeights_nonempty G w) (planarWeights_bddAbove G w)

/-- The *skewness* of a graph `G`, i.e., the minimum number of edges that must be deleted from `G`
to obtain a planar subgraph (`main.tex:259–260`). -/
noncomputable def skewness (G : SimpleGraph V) : ℕ :=
  G.edgeSet.ncard - maxPlanarSubgraphWeight G (fun _ ↦ 1)

theorem skewness_add_maxPlanarEdges [Finite V] (G : SimpleGraph V) :
    skewness G + maxPlanarSubgraphWeight G (fun _ ↦ 1) = G.edgeSet.ncard := by
  unfold skewness
  have hle : maxPlanarSubgraphWeight G (fun _ ↦ 1) ≤ G.edgeSet.ncard := by
    obtain ⟨H, hHG, _, heq⟩ := exists_planar_subgraph_eq_maxPlanarSubgraphWeight G (fun _ ↦ 1)
    rw [← heq, subgraphWeight_ones G hHG]
    exact Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hHG) (Set.toFinite _)
  omega

/-- Standing preprocessing assumptions of Section 2.2 (`main.tex:341`): `G` is biconnected,
non-planar, and has minimum degree at least `3`. -/
def IsNonPlanarCore (G : SimpleGraph V) : Prop :=
  G.IsVertexConnected 2 ∧ ¬ G.IsTopologicallyPlanar ∧ ∀ v : V, 3 ≤ (G.neighborSet v).ncard

theorem isNonPlanarCore_iff (G : SimpleGraph V) :
    IsNonPlanarCore G ↔
      G.IsVertexConnected 2 ∧ ¬ G.IsTopologicallyPlanar ∧ ∀ v : V, 3 ≤ (G.neighborSet v).ncard :=
  Iff.rfl

/-- Every non-planar finite graph has at least `5` vertices. -/
theorem five_le_natCard_of_not_isTopologicallyPlanar [Finite V] {G : SimpleGraph V}
    (hnp : ¬ G.IsTopologicallyPlanar) : 5 ≤ Nat.card V := by
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card]
  by_contra hlt
  push Not at hlt
  have hkp : G.IsKuratowskiPlanar := SimpleGraph.isKuratowskiPlanar_of_card_le_four G (by omega)
  exact hnp ((SimpleGraph.isTopologicallyPlanar_iff_isKuratowskiPlanar G).mpr hkp)

/-- Euler's planar edge bound (`main.tex:351–352`): for any finite graph on `n ≥ 3` vertices and
any binary edge selection `s` inducing a planar subgraph, `∑ e, s e ≤ 3 * n - 6`. -/
theorem euler_edge_bound [Finite V] {G : SimpleGraph V} {s : G.edgeSet → ℤ}
    (hV : 3 ≤ Nat.card V) (hs : IsBinary s) (hpl : (subgraphOf G s).IsTopologicallyPlanar) :
    (∑ᶠ e : G.edgeSet, s e) ≤ 3 * (Nat.card V : ℤ) - 6 := by
  rw [finsum_edgeSelector_eq_ncard hs]
  have h := hpl.ncard_edgeSet_add_six_le hV
  omega

end CommonFoundation

section KuratowskiModel

variable {W V : Type*}

/-- **Kuratowski's Theorem** (Theorem 1, `main.tex:356–358`, citing Kuratowski 1930): a finite
simple graph is planar if and only if it contains neither a subdivision of `K_5` nor a subdivision
of `K_{3,3}`. Directly recalls `SimpleGraph.isTopologicallyPlanar_iff_isKuratowskiPlanar`. -/
theorem kuratowski_theorem [Finite V] (G : SimpleGraph V) :
    G.IsTopologicallyPlanar ↔ G.IsKuratowskiPlanar :=
  SimpleGraph.isTopologicallyPlanar_iff_isKuratowskiPlanar G

/-- Pushing a topological minor forward along an injective graph homomorphism `φ : H →g G`. -/
theorem isTopologicalMinor_of_hom_injective {U : Type*} {P : SimpleGraph U}
    {H : SimpleGraph W} {G : SimpleGraph V} (φ : H →g G) (hφ : Function.Injective φ)
    (hm : SimpleGraph.IsTopologicalMinor P H) : SimpleGraph.IsTopologicalMinor P G := by
  rcases hm with ⟨f, hf, paths, hrev, hpath, havoid, hdisj⟩
  refine ⟨φ ∘ f, hφ.comp hf, fun _ _ h ↦ (paths h).map φ, fun _ _ h ↦ ?_, fun _ _ h ↦ ?_,
    fun _ _ h w hw ↦ ?_, fun _ _ _ _ h₁ h₂ hne z hz₁ hz₂ ↦ ?_⟩
  · dsimp only; rw [hrev h, ← SimpleGraph.Walk.reverse_map]
  · dsimp only; rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
    exact (hpath h).support_nodup.map hφ
  · dsimp only at hw; rw [SimpleGraph.Walk.support_map, List.mem_map] at hw
    obtain ⟨x, hx, hxf⟩ := hw
    exact havoid h w (hφ hxf ▸ hx)
  · dsimp only at hz₁ hz₂; rw [SimpleGraph.Walk.support_map, List.mem_map] at hz₁ hz₂
    obtain ⟨x₁, hx₁, rfl⟩ := hz₁
    obtain ⟨x₂, hx₂, hx12⟩ := hz₂
    have hEq : x₂ = x₁ := hφ hx12
    obtain ⟨hL, hR⟩ := hdisj h₁ h₂ hne x₁ hx₁ (hEq ▸ hx₂)
    exact ⟨hL.imp (congrArg φ) (congrArg φ), hR.imp (congrArg φ) (congrArg φ)⟩

/-- Topological planarity pulls back along any injective graph homomorphism `φ : H →g G`. -/
theorem isTopologicallyPlanar_of_hom_injective [Finite W] [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} (φ : H →g G) (hφ : Function.Injective φ)
    (hG : G.IsTopologicallyPlanar) : H.IsTopologicallyPlanar := by
  rw [kuratowski_theorem] at hG ⊢
  exact ⟨fun hm ↦ hG.not_isTopologicalMinor_completeGraph_fin5
      (isTopologicalMinor_of_hom_injective φ hφ hm),
    fun hm ↦ hG.not_isTopologicalMinor_completeBipartiteGraph_fin3
      (isTopologicalMinor_of_hom_injective φ hφ hm)⟩

/-- A spanning subgraph `K` on `V` is an *exact subdivision* of a pattern graph `H` on `W` if
there exists a topological minor model of `H` in `K` whose path edges exhaust `K.edgeSet`. -/
def IsExactSubdivisionOf (H : SimpleGraph W) (K : SimpleGraph V) : Prop :=
  ∃ f : W → V, Function.Injective f ∧
    ∃ P : ∀ ⦃u v : W⦄, H.Adj u v → K.Walk (f u) (f v),
      (∀ ⦃u v : W⦄ (h : H.Adj u v), P h.symm = (P h).reverse) ∧
      (∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath) ∧
      (∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v) ∧
      (∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
        s(u₁, v₁) ≠ s(u₂, v₂) → ∀ z : V, z ∈ (P h₁).support → z ∈ (P h₂).support →
          (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂)) ∧
      (∀ e : Sym2 V, e ∈ K.edgeSet → ∃ u v : W, ∃ h : H.Adj u v, e ∈ (P h).edges)

theorem isExactSubdivisionOf_iff {H : SimpleGraph W} {K : SimpleGraph V} :
    IsExactSubdivisionOf H K ↔
      ∃ f : W → V, Function.Injective f ∧
        ∃ P : ∀ ⦃u v : W⦄, H.Adj u v → K.Walk (f u) (f v),
          (∀ ⦃u v : W⦄ (h : H.Adj u v), P h.symm = (P h).reverse) ∧
          (∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath) ∧
          (∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v) ∧
          (∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
            s(u₁, v₁) ≠ s(u₂, v₂) → ∀ z : V, z ∈ (P h₁).support → z ∈ (P h₂).support →
              (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂)) ∧
          (∀ e : Sym2 V, e ∈ K.edgeSet → ∃ u v : W, ∃ h : H.Adj u v, e ∈ (P h).edges) :=
  Iff.rfl

theorem IsExactSubdivisionOf.isTopologicalMinor {H : SimpleGraph W} {K : SimpleGraph V}
    (h : IsExactSubdivisionOf H K) : SimpleGraph.IsTopologicalMinor H K := by
  rcases h with ⟨f, hf, P, hsymm, hpath, havoid, hdisj, _⟩
  exact ⟨f, hf, P, hsymm, hpath, havoid, hdisj⟩

private lemma walk_transfer_congr {G K : SimpleGraph V} {x y : V}
    {p q : G.Walk x y} (hpq : p = q)
    (hp : ∀ e ∈ p.edges, e ∈ K.edgeSet) (hq : ∀ e ∈ q.edges, e ∈ K.edgeSet) :
    p.transfer K hp = q.transfer K hq := by
  subst hpq
  rfl

/-- Every topological minor of `H` inside `G` contains an exact subdivision `K ≤ G` of `H`. -/
theorem exists_isExactSubdivisionOf_of_isTopologicalMinor {H : SimpleGraph W} {G : SimpleGraph V}
    (h : SimpleGraph.IsTopologicalMinor H G) :
    ∃ K : SimpleGraph V, K ≤ G ∧ IsExactSubdivisionOf H K := by
  rcases h with ⟨f, hf, P, hsymm, hpath, havoid, hdisj⟩
  let edgeS : Set (Sym2 V) := {e | ∃ u v : W, ∃ hadj : H.Adj u v, e ∈ (P hadj).edges}
  let K : SimpleGraph V := SimpleGraph.fromEdgeSet edgeS
  have hK_le : K ≤ G := by
    intro a b hab
    rw [SimpleGraph.fromEdgeSet_adj] at hab
    rcases hab.1 with ⟨u, v, hadj, hmem⟩
    exact (P hadj).adj_of_mem_edges hmem
  have hK_edge : ∀ ⦃u v : W⦄ (hadj : H.Adj u v) (e : Sym2 V),
      e ∈ (P hadj).edges → e ∈ K.edgeSet := by
    intro u v hadj e hmem
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj]
      refine ⟨⟨u, v, hadj, hmem⟩, ?_⟩
      exact ((P hadj).adj_of_mem_edges hmem).ne
  let PK : ∀ ⦃u v : W⦄, H.Adj u v → K.Walk (f u) (f v) :=
    fun _ _ hadj ↦ (P hadj).transfer K (fun e hm ↦ hK_edge hadj e hm)
  have hPK_supp : ∀ ⦃u v : W⦄ (hadj : H.Adj u v), (PK hadj).support = (P hadj).support := by
    intro u v hadj
    exact SimpleGraph.Walk.support_transfer _ _
  have hPK_edges : ∀ ⦃u v : W⦄ (hadj : H.Adj u v), (PK hadj).edges = (P hadj).edges := by
    intro u v hadj
    exact SimpleGraph.Walk.edges_transfer _ _
  refine ⟨K, hK_le, f, hf, PK, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v hadj
    dsimp only [PK]
    rw [SimpleGraph.Walk.reverse_transfer]
    exact walk_transfer_congr (hsymm hadj) _ _
  · intro u v hadj
    rw [SimpleGraph.Walk.isPath_def, hPK_supp hadj]
    exact (hpath hadj).support_nodup
  · intro u v hadj w hw
    rw [hPK_supp hadj] at hw
    exact havoid hadj w hw
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂
    rw [hPK_supp h₁] at hz₁
    rw [hPK_supp h₂] at hz₂
    exact hdisj h₁ h₂ hne z hz₁ hz₂
  · intro e he
    rw [SimpleGraph.edgeSet_fromEdgeSet] at he
    rcases he.1 with ⟨u, v, hadj, hmem⟩
    exact ⟨u, v, hadj, by rw [hPK_edges hadj]; exact hmem⟩

/-- Member of the family `𝒦(G)` of all Kuratowski subdivisions in `G` (`main.tex:359`). -/
def IsKuratowskiSubdivision (G K : SimpleGraph V) : Prop :=
  K ≤ G ∧
    (IsExactSubdivisionOf (completeGraph (Fin 5)) K ∨
      IsExactSubdivisionOf (completeBipartiteGraph (Fin 3) (Fin 3)) K)

theorem isKuratowskiSubdivision_iff (G K : SimpleGraph V) :
    IsKuratowskiSubdivision G K ↔
      K ≤ G ∧
        (IsExactSubdivisionOf (completeGraph (Fin 5)) K ∨
          IsExactSubdivisionOf (completeBipartiteGraph (Fin 3) (Fin 3)) K) :=
  Iff.rfl

theorem IsKuratowskiSubdivision.le {G K : SimpleGraph V} (h : IsKuratowskiSubdivision G K) :
    K ≤ G :=
  h.1

theorem IsKuratowskiSubdivision.isK5_or_isK33 {G K : SimpleGraph V}
    (h : IsKuratowskiSubdivision G K) :
    IsExactSubdivisionOf (completeGraph (Fin 5)) K ∨
      IsExactSubdivisionOf (completeBipartiteGraph (Fin 3) (Fin 3)) K :=
  h.2

/-- Feasibility of a binary edge-selection vector `s : G.edgeSet → ℤ` in the Kuratowski
subdivision ILP (`main.tex:351–352, 359–361`), combining binary integrality, Euler's bound
`∑_{e ∈ E(G)} s_e ≤ 3n - 6` (for `n ≥ 3`), and the subdivision-elimination cuts
`∑_{e ∈ E(K)} s_e ≤ |E(K)| - 1` for all `K ∈ 𝒦(G)`. -/
def KuratowskiILPFeasible (G : SimpleGraph V) (s : G.edgeSet → ℤ) : Prop :=
  IsBinary s ∧
    (3 ≤ Nat.card V → (∑ᶠ e : G.edgeSet, s e) ≤ 3 * (Nat.card V : ℤ) - 6) ∧
    ∀ K : SimpleGraph V, (hK : IsKuratowskiSubdivision G K) →
      (∑ᶠ e : K.edgeSet, s ⟨e.1, SimpleGraph.edgeSet_mono hK.le e.2⟩) ≤
        (K.edgeSet.ncard : ℤ) - 1

theorem kuratowskiILPFeasible_iff (G : SimpleGraph V) (s : G.edgeSet → ℤ) :
    KuratowskiILPFeasible G s ↔
      IsBinary s ∧
        (3 ≤ Nat.card V → (∑ᶠ e : G.edgeSet, s e) ≤ 3 * (Nat.card V : ℤ) - 6) ∧
        ∀ K : SimpleGraph V, (hK : IsKuratowskiSubdivision G K) →
          (∑ᶠ e : K.edgeSet, s ⟨e.1, SimpleGraph.edgeSet_mono hK.le e.2⟩) ≤
            (K.edgeSet.ncard : ℤ) - 1 :=
  Iff.rfl

private lemma fintype_card_edgeSet_eq_ncard (K : SimpleGraph V) [Fintype K.edgeSet] :
    Fintype.card K.edgeSet = K.edgeSet.ncard := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- **Correctness of the Kuratowski Subdivision ILP** (`main.tex:356–361`): a binary edge
selection `s` is feasible for the Kuratowski ILP if and only if its induced spanning subgraph
`subgraphOf G s` is topologically planar. -/
theorem kuratowskiILP_iff_isTopologicallyPlanar [Finite V] {G : SimpleGraph V}
    {s : G.edgeSet → ℤ} (hs : IsBinary s) :
    KuratowskiILPFeasible G s ↔ (subgraphOf G s).IsTopologicallyPlanar := by
  cases nonempty_fintype V
  classical
  constructor
  · intro hfeas
    rw [kuratowski_theorem, SimpleGraph.isKuratowskiPlanar_iff]
    constructor
    · intro h5
      obtain ⟨K, hKH, hsub5⟩ := exists_isExactSubdivisionOf_of_isTopologicalMinor h5
      have hKG : K ≤ G := hKH.trans (subgraphOf_le G s)
      have hK : IsKuratowskiSubdivision G K := ⟨hKG, Or.inl hsub5⟩
      have hcut := hfeas.2.2 K hK
      have hall : ∀ e : K.edgeSet, s ⟨e.1, SimpleGraph.edgeSet_mono hKG e.2⟩ = 1 := by
        intro e
        have hmem : e.1 ∈ (subgraphOf G s).edgeSet := SimpleGraph.edgeSet_mono hKH e.2
        exact ((mem_edgeSet_subgraphOf_iff G s e.1).mp hmem).2
      rw [finsum_eq_sum_of_fintype] at hcut
      have hsum : (∑ e : K.edgeSet, s ⟨e.1, SimpleGraph.edgeSet_mono hKG e.2⟩) =
          (K.edgeSet.ncard : ℤ) := by
        calc (∑ e : K.edgeSet, s ⟨e.1, SimpleGraph.edgeSet_mono hKG e.2⟩)
            = ∑ _e : K.edgeSet, (1 : ℤ) := Finset.sum_congr rfl fun e _ ↦ hall e
          _ = (Fintype.card K.edgeSet : ℤ) := by simp
          _ = (K.edgeSet.ncard : ℤ) := by rw [fintype_card_edgeSet_eq_ncard]
      omega
    · intro h33
      obtain ⟨K, hKH, hsub33⟩ := exists_isExactSubdivisionOf_of_isTopologicalMinor h33
      have hKG : K ≤ G := hKH.trans (subgraphOf_le G s)
      have hK : IsKuratowskiSubdivision G K := ⟨hKG, Or.inr hsub33⟩
      have hcut := hfeas.2.2 K hK
      have hall : ∀ e : K.edgeSet, s ⟨e.1, SimpleGraph.edgeSet_mono hKG e.2⟩ = 1 := by
        intro e
        have hmem : e.1 ∈ (subgraphOf G s).edgeSet := SimpleGraph.edgeSet_mono hKH e.2
        exact ((mem_edgeSet_subgraphOf_iff G s e.1).mp hmem).2
      rw [finsum_eq_sum_of_fintype] at hcut
      have hsum : (∑ e : K.edgeSet, s ⟨e.1, SimpleGraph.edgeSet_mono hKG e.2⟩) =
          (K.edgeSet.ncard : ℤ) := by
        calc (∑ e : K.edgeSet, s ⟨e.1, SimpleGraph.edgeSet_mono hKG e.2⟩)
            = ∑ _e : K.edgeSet, (1 : ℤ) := Finset.sum_congr rfl fun e _ ↦ hall e
          _ = (Fintype.card K.edgeSet : ℤ) := by simp
          _ = (K.edgeSet.ncard : ℤ) := by rw [fintype_card_edgeSet_eq_ncard]
      omega
  · intro hpl
    refine ⟨hs, fun hV ↦ euler_edge_bound hV hs hpl, fun K hK ↦ ?_⟩
    have hnotle : ¬ K ≤ subgraphOf G s := by
      intro hle
      have hkp : (subgraphOf G s).IsKuratowskiPlanar := (kuratowski_theorem _).mp hpl
      have hkpK : K.IsKuratowskiPlanar := hkp.mono hle
      rcases hK.isK5_or_isK33 with h5 | h33
      · exact hkpK.not_isTopologicalMinor_completeGraph_fin5 h5.isTopologicalMinor
      · exact hkpK.not_isTopologicalMinor_completeBipartiteGraph_fin3 h33.isTopologicalMinor
    have hex : ∃ e : K.edgeSet, s ⟨e.1, SimpleGraph.edgeSet_mono hK.le e.2⟩ = 0 := by
      by_contra hall
      push Not at hall
      apply hnotle
      intro u v huv
      rw [subgraphOf_adj_iff]
      refine ⟨hK.le huv, ?_⟩
      exact (hs.eq_one_iff_ne_zero _).mpr (hall ⟨s(u, v), huv⟩)
    obtain ⟨e₀, he₀⟩ := hex
    rw [finsum_eq_sum_of_fintype]
    have hle_sum : (∑ e : K.edgeSet, s ⟨e.1, SimpleGraph.edgeSet_mono hK.le e.2⟩) ≤
        (∑ _e ∈ Finset.univ.erase e₀, (1 : ℤ)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀), he₀, zero_add]
      exact Finset.sum_le_sum fun e _ ↦ hs.le_one _
    have hcard : (K.edgeSet.ncard : ℤ) = (Fintype.card K.edgeSet : ℤ) := by
      rw [fintype_card_edgeSet_eq_ncard]
    have hpos : 1 ≤ Fintype.card K.edgeSet := Fintype.card_pos_iff.mpr ⟨e₀⟩
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ e₀),
      Finset.card_univ, nsmul_eq_mul, mul_one] at hle_sum
    omega

/-- The Kuratowski ILP attains the exact Maximum Planar Subgraph optimal weight. -/
theorem kuratowskiILP_maxWeight_eq [Finite V] (G : SimpleGraph V) (w : G.edgeSet → ℕ) :
    (∀ s : G.edgeSet → ℤ, KuratowskiILPFeasible G s →
      edgeWeightSum G w s ≤ (maxPlanarSubgraphWeight G w : ℤ)) ∧
    (∃ s : G.edgeSet → ℤ, KuratowskiILPFeasible G s ∧
      edgeWeightSum G w s = (maxPlanarSubgraphWeight G w : ℤ)) := by
  constructor
  · intro s hfeas
    rw [edgeWeightSum_eq_subgraphWeight G w hfeas.1]
    exact_mod_cast subgraphWeight_le_maxPlanarSubgraphWeight w (subgraphOf_le G s)
      ((kuratowskiILP_iff_isTopologicallyPlanar hfeas.1).mp hfeas)
  · obtain ⟨H, hHG, hpl, heq⟩ := exists_planar_subgraph_eq_maxPlanarSubgraphWeight G w
    refine ⟨edgeSelectorOf H, ?_, ?_⟩
    · rw [kuratowskiILP_iff_isTopologicallyPlanar (edgeSelectorOf_isBinary H),
        subgraphOf_edgeSelectorOf hHG]
      exact hpl
    · rw [edgeWeightSum_eq_subgraphWeight G w (edgeSelectorOf_isBinary H),
        subgraphOf_edgeSelectorOf hHG, heq]

end KuratowskiModel

end Papers.arxiv_1804_07143
