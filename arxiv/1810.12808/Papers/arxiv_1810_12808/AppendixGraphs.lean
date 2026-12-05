module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João F. Doriguello, Ashley Montanaro,
   "Quantum sketching protocols for Hamming distance and beyond", arXiv:1810.12808,
   https://arxiv.org/abs/1810.12808, DOI: https://doi.org/10.1103/PhysRevA.99.062331. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1810_12808.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import PaperLib.Combinatorics.SimpleGraph.HammingGraph
import Papers.arxiv_1810_12808.L1Graphs

/-!
# Appendix: `ℓ₁`-Graph Half-Space Convexity and Rescaling Lemmas (Lemmas 6–9)

Formalization of the sound Appendix results (`main.tex:478-536`) of João F. Doriguello and
Ashley Montanaro, *Quantum sketching protocols for Hamming distance and beyond*
(`arXiv:1810.12808`):

- Lemma 6 (`\label{lem:lem7}`, `main.tex:489-497`): every finite connected `ℓ₁`-graph has convex
  half-spaces `G(a | b)` for every edge `(a, b)`.
- Definitions of the `k`-rescaled graph `G^{(k)}` (`rescaledGraph`), pendant extension
  `G ⊕ (v, v')` (`addPendant`), and edge-subdivision sets `V^{(k)}(u, v)` (`edgeAddedVertices`).
- Lemma 7 (`\label{lem:lem5}`, `main.tex:512-518`): `G^{(k)}` is bipartite whenever `k` is even.
- Lemma 8 (`\label{ref2}`, `main.tex:519-525`): attaching a pendant vertex preserves convexity.
- Lemma 9 (`\label{ref1}`, `main.tex:526-536`): `S ⊆ V` is convex in `G` iff `S^{(k)}` is
  convex in `G^{(k)}`.

The formal Case-2 refutations of the false converse claims (Theorem `\label{lem:lem3}`,
Lemma `\label{lem:lem4}`, and Lemma 11) live in `Papers.arxiv_1810_12808.AppendixRefutations`.

## Main definitions

- `RescaledVert`, `rescaledGraph`, `edgeEnd₁`, `edgeEnd₂`, `edgeEnd_sym2`: the `k`-rescaled graph
  `G^{(k)}` subdividing each edge of `G` with `k - 1` interior vertices (`main.tex:500-502`).
- `addPendant`: the pendant-edge extension `G ⊕ (v, v')` (`main.tex:503-505`).
- `edgeAddedVertices`: the set `V^{(k)}(u, v)` (`\label{def:def1}`, `main.tex:506-508`).
- `rescaledSet`: the `k`-rescaled vertex subset `S^{(k)} ⊆ V^{(k)}` (`main.tex:527-531`).

## Main results

- `lemma6_closerSet_convex_of_isL1Graph` (Lemma `\label{lem:lem7}`).
- `lemma7_rescaledGraph_isBipartite` (Lemma `\label{lem:lem5}`).
- `lemma8_isGraphConvex_addPendant` (Lemma `\label{ref2}`).
- `lemma9_isGraphConvex_iff_rescaled` (Lemma `\label{ref1}`).
-/

public section

namespace Papers.arxiv_1810_12808

open Finset SimpleGraph

/-! ### Lemma 6 (`\label{lem:lem7}`, `main.tex:489-497`): `ℓ₁`-graphs have convex half-spaces -/

/-- **Lemma 6 (`\label{lem:lem7}`, `main.tex:489-497`)**: If `G` is a finite connected `ℓ₁`-graph,
then for every edge `(a, b)` of `G`, the half-space `G(a | b)` is convex in `G`. -/
theorem lemma6_closerSet_convex_of_isL1Graph {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hL1 : IsL1Graph G)
    {a b : V} (hab : G.Adj a b) :
    IsGraphConvex G (closerSet G a b) := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨k, m, hEmb⟩ := (isL1Graph_iff_exists_scaleEmbedding_hypercube G).mp hL1
  obtain ⟨hk_pos, σ, hσ⟩ := scaleEmbedding_iff.mp hEmb
  have hdist_eq (u v : V) : hammingDist (σ u) (σ v) = k * G.dist u v := by
    rw [← SimpleGraph.dist_hypercubeGraph]; exact hσ u v
  let S : Finset (Fin m) := Finset.univ.filter fun i ↦ σ a i ≠ σ b i
  have hS_card : S.card = k := by
    have h1 : hammingDist (σ a) (σ b) = k := by
      rw [hdist_eq a b, SimpleGraph.dist_eq_one_iff_adj.mpr hab, mul_one]
    simpa only [S, hammingDist] using h1
  -- Key characterization: `v ∈ G(a | b) ↔ ∀ i ∈ S, σ v i = σ a i`.
  have hchar : ∀ v : V, v ∈ closerSet G a b ↔ ∀ i ∈ S, σ v i = σ a i := by
    intro v
    rw [mem_closerSet]
    -- Split `hammingDist (σ v) (σ a)` and `hammingDist (σ v) (σ b)` over `S` and `Sᶜ`.
    have hpart (w : V) : hammingDist (σ v) (σ w) =
        (S.filter fun i ↦ σ v i ≠ σ w i).card +
          (Sᶜ.filter fun i ↦ σ v i ≠ σ w i).card := by
      have hunion : S ∪ Sᶜ = Finset.univ := Finset.union_compl S
      rw [hammingDist, ← Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter disjoint_compl_right), ← Finset.filter_union, hunion]
    have hcompl : (Sᶜ.filter fun i ↦ σ v i ≠ σ a i) = (Sᶜ.filter fun i ↦ σ v i ≠ σ b i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_compl, S, Finset.mem_univ, true_and, not_not]
      constructor
      · rintro ⟨heq, hne⟩; exact ⟨heq, by rw [← heq]; exact hne⟩
      · rintro ⟨heq, hne⟩; exact ⟨heq, by rw [heq]; exact hne⟩
    have hS_sum : (S.filter fun i ↦ σ v i ≠ σ a i).card +
        (S.filter fun i ↦ σ v i ≠ σ b i).card = k := by
      have hdisj : Disjoint (S.filter fun i ↦ σ v i ≠ σ a i) (S.filter fun i ↦ σ v i ≠ σ b i) := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        have hiS : i ∈ S := (Finset.mem_filter.mp h1).1
        have hne_ab : σ a i ≠ σ b i := (Finset.mem_filter.mp hiS).2
        have hne_a : σ v i ≠ σ a i := (Finset.mem_filter.mp h1).2
        have hne_b : σ v i ≠ σ b i := (Finset.mem_filter.mp h2).2
        cases hvi : σ v i <;> cases hai : σ a i <;> cases hbi : σ b i <;> simp_all
      have hunion : (S.filter fun i ↦ σ v i ≠ σ a i) ∪ (S.filter fun i ↦ σ v i ≠ σ b i) = S := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hiS
          have hne_ab : σ a i ≠ σ b i := (Finset.mem_filter.mp hiS).2
          by_cases h : σ v i = σ a i
          · exact Or.inr ⟨hiS, by rw [h]; exact hne_ab⟩
          · exact Or.inl ⟨hiS, h⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hS_card]
    set t : ℕ := (S.filter fun i ↦ σ v i ≠ σ a i).card
    have hdiff_eq : k * G.dist v b + t =
      k * G.dist v a + (S.filter fun i ↦ σ v i ≠ σ b i).card := by
      have ha := hpart a
      have hb := hpart b
      rw [hdist_eq v a] at ha
      rw [hdist_eq v b, ← hcompl] at hb
      omega
    constructor
    · intro hlt
      have htri : G.dist v b ≤ G.dist v a + 1 := by
        have := hconn.dist_triangle (u := v) (v := a) (w := b)
        rwa [SimpleGraph.dist_eq_one_iff_adj.mpr hab] at this
      have hsucc : G.dist v b = G.dist v a + 1 := by omega
      have ht0 : t = 0 := by
        rw [hsucc, mul_add, mul_one] at hdiff_eq
        omega
      intro i hiS
      by_contra hne
      have hmem : i ∈ S.filter fun i ↦ σ v i ≠ σ a i := Finset.mem_filter.mpr ⟨hiS, hne⟩
      have : 0 < t := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    · intro hall
      have ht0 : t = 0 := by
        refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i hiS ↦ ?_)
        simp [hall i hiS]
      have hkb : (S.filter fun i ↦ σ v i ≠ σ b i).card = k := by omega
      rw [ht0, hkb, add_zero] at hdiff_eq
      have hlt_mul : k * G.dist v a < k * G.dist v b := by omega
      exact Nat.lt_of_mul_lt_mul_left hlt_mul
  -- Prove convexity using `hchar` and coordinatewise triangle inequality on Hamming distance.
  rw [isGraphConvex_iff]
  intro x y z hx hy hgeod
  rw [hchar] at hx hy ⊢
  intro i hiS
  by_contra hzne
  have hge_coord : ∀ j : Fin m, (if σ x j ≠ σ y j then (1 : ℕ) else 0) ≤
      (if σ x j ≠ σ z j then 1 else 0) + (if σ z j ≠ σ y j then 1 else 0) := by
    intro j
    by_cases h1 : σ x j = σ z j <;> by_cases h2 : σ z j = σ y j <;>
      by_cases h3 : σ x j = σ y j <;> simp_all
  have hstrict_i : (if σ x i ≠ σ y i then (1 : ℕ) else 0) <
      (if σ x i ≠ σ z i then 1 else 0) + (if σ z i ≠ σ y i then 1 else 0) := by
    have hxi : σ x i = σ a i := hx i hiS
    have hyi : σ y i = σ a i := hy i hiS
    simp [hxi, hyi, hzne, Ne.symm hzne]
  have hsum_lt : (∑ j : Fin m, if σ x j ≠ σ y j then (1 : ℕ) else 0) <
      ∑ j : Fin m, ((if σ x j ≠ σ z j then 1 else 0) + (if σ z j ≠ σ y j then 1 else 0)) :=
    Finset.sum_lt_sum (fun j _ ↦ hge_coord j) ⟨i, Finset.mem_univ i, hstrict_i⟩
  rw [Finset.sum_add_distrib] at hsum_lt
  have hham (u v : V) : (∑ j : Fin m, if σ u j ≠ σ v j then (1 : ℕ) else 0) =
      hammingDist (σ u) (σ v) := by
    simp [hammingDist, Finset.card_filter]
  rw [hham x y, hham x z, hham z y, hdist_eq x y, hdist_eq x z, hdist_eq z y, hgeod,
    mul_add] at hsum_lt
  exact lt_irrefl _ hsum_lt

/-! ### `k`-rescaled graph `G^{(k)}` and pendant extension `G ⊕ (v, v')` (`main.tex:500-509`) -/

/-- Vertex type of the `k`-rescaled graph `G^{(k)}` (`main.tex:500-502`): original vertices
`Sum.inl v` together with `k - 1` interior subdivision vertices `Sum.inr (e, i)` on each edge
`e ∈ E(G)`. -/
abbrev RescaledVert {V : Type*} (G : SimpleGraph V) (k : ℕ) : Type _ :=
  V ⊕ (G.edgeSet × Fin (k - 1))

/-- Canonical first endpoint of an edge `e : G.edgeSet`. -/
noncomputable def edgeEnd₁ {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) : V :=
  e.1.out.1

/-- Canonical second endpoint of an edge `e : G.edgeSet`. -/
noncomputable def edgeEnd₂ {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) : V :=
  e.1.out.2

/-- The canonical endpoints of `e : G.edgeSet` represent `e` and are adjacent in `G`. -/
theorem edgeEnd_adj {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) :
    G.Adj (edgeEnd₁ e) (edgeEnd₂ e) := by
  have he : s(edgeEnd₁ e, edgeEnd₂ e) = e.1 := Quot.out_eq e.1
  have hmem : s(edgeEnd₁ e, edgeEnd₂ e) ∈ G.edgeSet := by rw [he]; exact e.2
  exact G.mem_edgeSet.mp hmem

/-- `s(edgeEnd₁ e, edgeEnd₂ e) = e.1`. -/
theorem edgeEnd_sym2 {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) :
    s(edgeEnd₁ e, edgeEnd₂ e) = e.1 :=
  Quot.out_eq e.1

/-- **Definition (`main.tex:500-502`)**: the `k`-rescaled graph `G^{(k)}` obtained by replacing
each edge `e ∈ E(G)` by a path of length `k` (inserting `k - 1` new degree-2 vertices).
For `k = 1`, `G^{(1)} ≃g G`. -/
noncomputable def rescaledGraph {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    SimpleGraph (RescaledVert G k) where
  Adj x y :=
    if k = 0 then False
    else if k = 1 then
      match x, y with
      | .inl a, .inl b => G.Adj a b
      | _, _ => False
    else
      match x, y with
      | .inl a, .inr (e, i) =>
          (i.val = 0 ∧ a = edgeEnd₁ e) ∨ (i.val + 1 = k - 1 ∧ a = edgeEnd₂ e)
      | .inr (e, i), .inl a =>
          (i.val = 0 ∧ a = edgeEnd₁ e) ∨ (i.val + 1 = k - 1 ∧ a = edgeEnd₂ e)
      | .inr (e₁, i), .inr (e₂, j) =>
          e₁ = e₂ ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)
      | .inl _, .inl _ => False
  symm := ⟨fun x y ↦ by
    split_ifs with h0 h1
    · exact id
    · cases x <;> cases y <;> simp only [false_imp_iff]
      exact fun h ↦ h.symm
    · cases x with
      | inl a =>
        cases y with
        | inl b => exact id
        | inr q => exact id
      | inr p =>
        cases y with
        | inl b => exact id
        | inr q =>
          rintro ⟨he, hstep⟩
          exact ⟨he.symm, hstep.symm⟩⟩
  loopless := ⟨fun x ↦ by
    split_ifs with h0 h1
    · exact id
    · cases x with
      | inl a => exact G.loopless.irrefl a
      | inr p => exact id
    · cases x with
      | inl a => exact id
      | inr p => rintro ⟨_, h | h⟩ <;> omega⟩

/-- Vertex cardinality formula `|V^{(k)}| = |V| + (k - 1) * |E|` (`main.tex:501`). -/
theorem card_rescaledVert {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (k : ℕ) :
    Fintype.card (RescaledVert G k) = Fintype.card V + (k - 1) * Fintype.card G.edgeSet := by
  simp only [RescaledVert, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mul_comm]

/-- Adjacency in `rescaledGraph G k` (`k ≥ 2`) between an original vertex `inl a` and an interior
subdivision vertex `inr (e, i)`. -/
theorem rescaledGraph_adj_inl_inr {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k)
    (a : V) (e : G.edgeSet) (i : Fin (k - 1)) :
    (rescaledGraph G k).Adj (.inl a) (.inr (e, i)) ↔
      (i.val = 0 ∧ a = edgeEnd₁ e) ∨ (i.val + 1 = k - 1 ∧ a = edgeEnd₂ e) := by
  have hk0 : k ≠ 0 := by omega
  have hk1 : k ≠ 1 := by omega
  simp [rescaledGraph, hk0, hk1]

/-- For `k = 1`, `rescaledGraph G 1` is isomorphic to `G` (`G^{(1)} = G`, `main.tex:501`). -/
noncomputable def rescaledGraphOneIso {V : Type*} (G : SimpleGraph V) :
    rescaledGraph G 1 ≃g G where
  toFun
    | .inl a => a
    | .inr (_, i) => Fin.elim0 i
  invFun a := .inl a
  left_inv
    | .inl _ => rfl
    | .inr (_, i) => Fin.elim0 i
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    cases x with
    | inl a =>
      cases y with
      | inl b => simp [rescaledGraph]
      | inr p => exact Fin.elim0 p.2
    | inr p => exact Fin.elim0 p.2

/-- **Lemma 7 (`\label{lem:lem5}`, `main.tex:512-518`)**: For every positive even integer `k`,
the `k`-rescaled graph `G^{(k)}` is bipartite. -/
theorem lemma7_rescaledGraph_isBipartite {V : Type*} (G : SimpleGraph V)
    {k : ℕ} (hk : 0 < k) (heven : Even k) :
    (rescaledGraph G k).IsBipartite := by
  obtain ⟨m, hm⟩ := heven
  have hk2 : 2 ≤ k := by omega
  have hk0 : k ≠ 0 := by omega
  have hk1 : k ≠ 1 := by omega
  let s : Set (RescaledVert G k) :=
    {x | match x with | .inl _ => True | .inr (_, i) => i.val % 2 = 1}
  let t : Set (RescaledVert G k) := sᶜ
  refine SimpleGraph.IsBipartiteWith.isBipartite (s := s) (t := t)
    ⟨disjoint_compl_right, fun {x y} hxy ↦ ?_⟩
  simp only [rescaledGraph, hk0, hk1, ite_false] at hxy
  cases x with
  | inl a =>
    cases y with
    | inl b => exact hxy.elim
    | inr q =>
      left
      refine ⟨trivial, ?_⟩
      simp only [t, Set.mem_compl_iff, s, Set.mem_ofPred_eq]
      rcases hxy with ⟨hi, _⟩ | ⟨hi, _⟩ <;> omega
  | inr p =>
    cases y with
    | inl b =>
      right
      refine ⟨?_, trivial⟩
      simp only [t, Set.mem_compl_iff, s, Set.mem_ofPred_eq]
      rcases hxy with ⟨hi, _⟩ | ⟨hi, _⟩ <;> omega
    | inr q =>
      rcases hxy with ⟨_, hstep | hstep⟩
      · by_cases hp : p.2.val % 2 = 1
        · left; refine ⟨hp, ?_⟩; simp only [t, Set.mem_compl_iff, s, Set.mem_ofPred_eq]; omega
        · right; refine ⟨by simp [t, s, hp], by simp only [s, Set.mem_ofPred_eq]; omega⟩
      · by_cases hp : p.2.val % 2 = 1
        · left; refine ⟨hp, ?_⟩; simp only [t, Set.mem_compl_iff, s, Set.mem_ofPred_eq]; omega
        · right; refine ⟨by simp [t, s, hp], by simp only [s, Set.mem_ofPred_eq]; omega⟩

/-! ### Exact distance formula on `rescaledGraph G k` -/

/-- Closed-form shortest-path distance formula on `rescaledGraph G k` (`k ≥ 1`). -/
private noncomputable def rescaledDist {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    RescaledVert G k → RescaledVert G k → ℕ
  | .inl a, .inl b => k * G.dist a b
  | .inl a, .inr (e, i) =>
      min (k * G.dist a (edgeEnd₁ e) + (i.val + 1))
          (k * G.dist a (edgeEnd₂ e) + (k - 1 - i.val))
  | .inr (e, i), .inl b =>
      min (k * G.dist (edgeEnd₁ e) b + (i.val + 1))
          (k * G.dist (edgeEnd₂ e) b + (k - 1 - i.val))
  | .inr (e₁, i), .inr (e₂, j) =>
      @ite ℕ (e₁ = e₂) (Classical.propDecidable _) (Int.natAbs ((i.val : ℤ) - (j.val : ℤ)))
        (min (min ((i.val + 1) + k * G.dist (edgeEnd₁ e₁) (edgeEnd₁ e₂) + (j.val + 1))
                  ((i.val + 1) + k * G.dist (edgeEnd₁ e₁) (edgeEnd₂ e₂) + (k - 1 - j.val)))
             (min ((k - 1 - i.val) + k * G.dist (edgeEnd₂ e₁) (edgeEnd₁ e₂) + (j.val + 1))
                  ((k - 1 - i.val) + k * G.dist (edgeEnd₂ e₁) (edgeEnd₂ e₂) + (k - 1 - j.val))))

/-- `rescaledDist G k x x = 0`. -/
private theorem rescaledDist_self {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (x : RescaledVert G k) : rescaledDist G k x x = 0 := by
  cases x with
  | inl a => simp [rescaledDist]
  | inr p => simp [rescaledDist]

/-- Symmetry of `rescaledDist G k`. -/
private theorem rescaledDist_comm {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (x y : RescaledVert G k) : rescaledDist G k x y = rescaledDist G k y x := by
  cases x with
  | inl a =>
    cases y with
    | inl b => simp [rescaledDist, SimpleGraph.dist_comm]
    | inr q => simp [rescaledDist, SimpleGraph.dist_comm]
  | inr p =>
    cases y with
    | inl b => simp [rescaledDist, SimpleGraph.dist_comm]
    | inr q =>
      rcases p with ⟨e₁, i⟩
      rcases q with ⟨e₂, j⟩
      simp only [rescaledDist]
      by_cases he : e₁ = e₂
      · subst he
        simp only [ite_true]
        omega
      · have he' : e₂ ≠ e₁ := Ne.symm he
        simp only [he, he', ite_false, SimpleGraph.dist_comm]
        omega

/-- 1-step triangle inequality for `rescaledDist` along any edge of `rescaledGraph G k`. -/
private theorem rescaledDist_le_add_one_of_adj {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {k : ℕ} (hk : 0 < k) {x y : RescaledVert G k}
    (hxy : (rescaledGraph G k).Adj x y) (z : RescaledVert G k) :
    rescaledDist G k x z ≤ rescaledDist G k y z + 1 := by
  have hk0 : k ≠ 0 := by omega
  by_cases hk1 : k = 1
  · subst hk1
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        cases z with
        | inl c =>
          simp only [rescaledGraph, hk0, ite_false, ite_true] at hxy
          simp only [rescaledDist, one_mul]
          have := hconn.dist_triangle (u := a) (v := b) (w := c)
          rw [SimpleGraph.dist_eq_one_iff_adj.mpr hxy] at this
          omega
        | inr r => exact Fin.elim0 r.2
      | inr q => exact Fin.elim0 q.2
    | inr p => exact Fin.elim0 p.2
  · have hk2 : 2 ≤ k := by omega
    simp only [rescaledGraph, hk0, hk1, ite_false] at hxy
    have hedge_tri (e : G.edgeSet) (w : V) :
        G.dist (edgeEnd₁ e) w ≤ G.dist (edgeEnd₂ e) w + 1 ∧
        G.dist (edgeEnd₂ e) w ≤ G.dist (edgeEnd₁ e) w + 1 := by
      have hadj := edgeEnd_adj e
      have h1 := hconn.dist_triangle (u := edgeEnd₁ e) (v := edgeEnd₂ e) (w := w)
      have h2 := hconn.dist_triangle (u := edgeEnd₂ e) (v := edgeEnd₁ e) (w := w)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at h1
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm] at h2
      omega
    cases x with
    | inl a =>
      cases y with
      | inl b => exact hxy.elim
      | inr q =>
        rcases q with ⟨e, i⟩
        have hi_lt : i.val < k - 1 := i.isLt
        rcases hxy with ⟨hi0, rfl⟩ | ⟨hilast, rfl⟩
        · cases z with
          | inl c =>
            simp only [rescaledDist, hi0]
            have := (hedge_tri e c).1
            have hmul : k * G.dist (edgeEnd₁ e) c ≤ k * G.dist (edgeEnd₂ e) c + k := by
              have := Nat.mul_le_mul_left k this
              rw [mul_add, mul_one] at this; exact this
            omega
          | inr r =>
            rcases r with ⟨e', j⟩
            have hj_lt : j.val < k - 1 := j.isLt
            simp only [rescaledDist, hi0]
            by_cases hee' : e = e'
            · subst hee'
              simp only [ite_true, SimpleGraph.dist_self, mul_zero, zero_add]
              omega
            · simp only [hee', ite_false]
              have h1 := (hedge_tri e (edgeEnd₁ e')).1
              have h2 := (hedge_tri e (edgeEnd₂ e')).1
              have hm1 : k * G.dist (edgeEnd₁ e) (edgeEnd₁ e') ≤
                  k * G.dist (edgeEnd₂ e) (edgeEnd₁ e') + k := by
                have := Nat.mul_le_mul_left k h1; rw [mul_add, mul_one] at this; exact this
              have hm2 : k * G.dist (edgeEnd₁ e) (edgeEnd₂ e') ≤
                  k * G.dist (edgeEnd₂ e) (edgeEnd₂ e') + k := by
                have := Nat.mul_le_mul_left k h2; rw [mul_add, mul_one] at this; exact this
              omega
        · cases z with
          | inl c =>
            simp only [rescaledDist]
            have := (hedge_tri e c).2
            have hmul : k * G.dist (edgeEnd₂ e) c ≤ k * G.dist (edgeEnd₁ e) c + k := by
              have := Nat.mul_le_mul_left k this; rw [mul_add, mul_one] at this; exact this
            omega
          | inr r =>
            rcases r with ⟨e', j⟩
            have hj_lt : j.val < k - 1 := j.isLt
            simp only [rescaledDist]
            by_cases hee' : e = e'
            · subst hee'
              simp only [ite_true, SimpleGraph.dist_self, mul_zero, zero_add]
              omega
            · simp only [hee', ite_false]
              have h1 := (hedge_tri e (edgeEnd₁ e')).2
              have h2 := (hedge_tri e (edgeEnd₂ e')).2
              have hm1 : k * G.dist (edgeEnd₂ e) (edgeEnd₁ e') ≤
                  k * G.dist (edgeEnd₁ e) (edgeEnd₁ e') + k := by
                have := Nat.mul_le_mul_left k h1; rw [mul_add, mul_one] at this; exact this
              have hm2 : k * G.dist (edgeEnd₂ e) (edgeEnd₂ e') ≤
                  k * G.dist (edgeEnd₁ e) (edgeEnd₂ e') + k := by
                have := Nat.mul_le_mul_left k h2; rw [mul_add, mul_one] at this; exact this
              omega
    | inr p =>
      rcases p with ⟨e, i⟩
      have hi_lt : i.val < k - 1 := i.isLt
      cases y with
      | inl b =>
        rcases hxy with ⟨hi0, rfl⟩ | ⟨hilast, rfl⟩
        · cases z with
          | inl c =>
            simp only [rescaledDist, hi0]
            omega
          | inr r =>
            rcases r with ⟨e', j⟩
            have hj_lt : j.val < k - 1 := j.isLt
            simp only [rescaledDist, hi0]
            by_cases hee' : e = e'
            · subst hee'
              simp only [ite_true, SimpleGraph.dist_self, mul_zero, zero_add]
              have h1 : G.dist (edgeEnd₁ e) (edgeEnd₂ e) = 1 :=
                SimpleGraph.dist_eq_one_iff_adj.mpr (edgeEnd_adj e)
              rw [h1, mul_one]
              omega
            · simp only [hee', ite_false]
              omega
        · cases z with
          | inl c =>
            simp only [rescaledDist]
            omega
          | inr r =>
            rcases r with ⟨e', j⟩
            have hj_lt : j.val < k - 1 := j.isLt
            simp only [rescaledDist]
            by_cases hee' : e = e'
            · subst hee'
              simp only [ite_true, SimpleGraph.dist_self, mul_zero, zero_add]
              have h1 : G.dist (edgeEnd₂ e) (edgeEnd₁ e) = 1 :=
                SimpleGraph.dist_eq_one_iff_adj.mpr (edgeEnd_adj e).symm
              rw [h1, mul_one]
              omega
            · simp only [hee', ite_false]
              omega
      | inr q =>
        rcases q with ⟨e', j⟩
        rcases hxy with ⟨rfl, hstep⟩
        have hj_lt : j.val < k - 1 := j.isLt
        cases z with
        | inl c =>
          simp only [rescaledDist]
          omega
        | inr r =>
          rcases r with ⟨e₂, l⟩
          have hl_lt : l.val < k - 1 := l.isLt
          simp only [rescaledDist]
          by_cases hee₂ : e = e₂
          · subst hee₂
            simp only [ite_true]
            omega
          · simp only [hee₂, ite_false]
            omega

/-- Lower bound `rescaledDist G k x y ≤ p.length` for any walk `p` in `rescaledGraph G k`. -/
private theorem rescaledDist_le_walk_length {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {k : ℕ} (hk : 0 < k) {x y : RescaledVert G k}
    (p : (rescaledGraph G k).Walk x y) :
    rescaledDist G k x y ≤ p.length := by
  induction p with
  | nil => rw [rescaledDist_self]; exact Nat.zero_le _
  | @cons u v w huv p ih =>
    have hstep := rescaledDist_le_add_one_of_adj hconn hk huv w
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- Segment walk inside edge `e` from `inl (edgeEnd₁ e)` to `inr (e, i)` of length `i + 1`. -/
private theorem exists_walk_end₁_to_interior {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk2 : 2 ≤ k) (e : G.edgeSet) :
    ∀ (m : ℕ) (hm : m < k - 1),
      ∃ p : (rescaledGraph G k).Walk (.inl (edgeEnd₁ e)) (.inr (e, ⟨m, hm⟩)),
        p.length = m + 1 := by
  have hk0 : k ≠ 0 := by omega
  have hk1 : k ≠ 1 := by omega
  intro m
  induction m with
  | zero =>
    intro hm
    have hadj : (rescaledGraph G k).Adj (.inl (edgeEnd₁ e)) (.inr (e, ⟨0, hm⟩)) := by
      simp [rescaledGraph, hk0, hk1]
    exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, rfl⟩
  | succ m ih =>
    intro hm
    obtain ⟨p, hp⟩ := ih (by omega)
    have hadj : (rescaledGraph G k).Adj (.inr (e, ⟨m, by omega⟩)) (.inr (e, ⟨m + 1, hm⟩)) := by
      simp [rescaledGraph, hk0, hk1]
    exact ⟨p.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil), by simp [hp]⟩

/-- Segment walk inside edge `e` from `inr (e, i)` to `inl (edgeEnd₂ e)` of length `k - 1 - i`. -/
private theorem exists_walk_interior_to_end₂ {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk2 : 2 ≤ k) (e : G.edgeSet) :
    ∀ (d : ℕ) (i : Fin (k - 1)), k - 1 - i.val = d + 1 →
      ∃ p : (rescaledGraph G k).Walk (.inr (e, i)) (.inl (edgeEnd₂ e)),
        p.length = d + 1 := by
  have hk0 : k ≠ 0 := by omega
  have hk1 : k ≠ 1 := by omega
  intro d
  induction d with
  | zero =>
    intro i hi
    have hadj : (rescaledGraph G k).Adj (.inr (e, i)) (.inl (edgeEnd₂ e)) := by
      simp only [rescaledGraph, hk0, hk1, ite_false]
      right; exact ⟨by omega, trivial⟩
    exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, rfl⟩
  | succ d ih =>
    intro i hi
    let j : Fin (k - 1) := ⟨i.val + 1, by omega⟩
    have hadj : (rescaledGraph G k).Adj (.inr (e, i)) (.inr (e, j)) := by
      simp [rescaledGraph, hk0, hk1, j]
    obtain ⟨p, hp⟩ := ih j (by dsimp only [j]; omega)
    exact ⟨SimpleGraph.Walk.cons hadj p, by simp [hp]⟩

/-- Segment walk inside edge `e` between `inr (e, i)` and `inr (e, j)` of length `|i - j|`. -/
private theorem exists_walk_same_edge {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk2 : 2 ≤ k) (e : G.edgeSet) (i j : Fin (k - 1)) :
    ∃ p : (rescaledGraph G k).Walk (.inr (e, i)) (.inr (e, j)),
      p.length = Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) := by
  have hk0 : k ≠ 0 := by omega
  have hk1 : k ≠ 1 := by omega
  suffices hle : ∀ (d : ℕ) (a b : Fin (k - 1)), b.val = a.val + d →
      ∃ p : (rescaledGraph G k).Walk (.inr (e, a)) (.inr (e, b)), p.length = d by
    rcases le_total i.val j.val with hij | hji
    · obtain ⟨p, hp⟩ := hle (j.val - i.val) i j (by omega)
      exact ⟨p, by rw [hp]; omega⟩
    · obtain ⟨p, hp⟩ := hle (i.val - j.val) j i (by omega)
      exact ⟨p.reverse, by rw [SimpleGraph.Walk.length_reverse, hp]; omega⟩
  intro d
  induction d with
  | zero =>
    intro a b hab
    have : a = b := Fin.ext (by omega)
    subst this
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ d ih =>
    intro a b hab
    let c : Fin (k - 1) := ⟨a.val + 1, by omega⟩
    have hadj : (rescaledGraph G k).Adj (.inr (e, a)) (.inr (e, c)) := by
      simp [rescaledGraph, hk0, hk1, c]
    obtain ⟨p, hp⟩ := ih c b (by dsimp only [c]; omega)
    exact ⟨SimpleGraph.Walk.cons hadj p, by simp [hp]⟩

/-- Lifting any edge of `G` to a walk of length `k` in `rescaledGraph G k`. -/
private theorem exists_walk_rescaled_of_adj {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : 0 < k) {a b : V} (hab : G.Adj a b) :
    ∃ p : (rescaledGraph G k).Walk (.inl a) (.inl b), p.length = k := by
  by_cases hk1 : k = 1
  · subst hk1
    have hadj : (rescaledGraph G 1).Adj (.inl a) (.inl b) := by simp [rescaledGraph, hab]
    exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, rfl⟩
  · have hk2 : 2 ≤ k := by omega
    let e : G.edgeSet := ⟨s(a, b), G.mem_edgeSet.mpr hab⟩
    have hsym : s(edgeEnd₁ e, edgeEnd₂ e) = s(a, b) := edgeEnd_sym2 e
    obtain ⟨p₁, hp₁⟩ := exists_walk_end₁_to_interior hk2 e 0 (by omega)
    obtain ⟨p₂, hp₂⟩ := exists_walk_interior_to_end₂ hk2 e (k - 2) ⟨0, by omega⟩ (by dsimp; omega)
    have hwalk : ∃ p : (rescaledGraph G k).Walk (.inl (edgeEnd₁ e)) (.inl (edgeEnd₂ e)),
        p.length = k :=
      ⟨p₁.append p₂, by rw [SimpleGraph.Walk.length_append, hp₁, hp₂]; omega⟩
    rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hwalk; exact hwalk
    · rw [h1, h2] at hwalk
      obtain ⟨p, hp⟩ := hwalk
      exact ⟨p.reverse, by rw [SimpleGraph.Walk.length_reverse, hp]⟩

/-- Lifting any walk in `G` to a walk of length `k * p.length` in `rescaledGraph G k`. -/
private theorem exists_walk_rescaled_of_walk {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : 0 < k) {a b : V} (p : G.Walk a b) :
    ∃ q : (rescaledGraph G k).Walk (.inl a) (.inl b), q.length = k * p.length := by
  induction p with
  | nil => exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | @cons u v w huv p ih =>
    obtain ⟨q₁, hq₁⟩ := exists_walk_rescaled_of_adj hk huv
    obtain ⟨q₂, hq₂⟩ := ih
    refine ⟨q₁.append q₂, ?_⟩
    rw [SimpleGraph.Walk.length_append, hq₁, hq₂, SimpleGraph.Walk.length_cons, mul_add, mul_one]
    omega

/-- Upper bound: there exists a walk in `rescaledGraph G k` of length `rescaledDist G k x y`. -/
private theorem exists_walk_length_eq_rescaledDist {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {k : ℕ} (hk : 0 < k) (x y : RescaledVert G k) :
    ∃ p : (rescaledGraph G k).Walk x y, p.length = rescaledDist G k x y := by
  have horig (a b : V) :
      ∃ p : (rescaledGraph G k).Walk (.inl a) (.inl b), p.length = k * G.dist a b := by
    obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist a b
    obtain ⟨q, hq⟩ := exists_walk_rescaled_of_walk hk w
    exact ⟨q, by rw [hq, hw]⟩
  by_cases hk1 : k = 1
  · subst hk1
    cases x with
    | inl a =>
      cases y with
      | inl b => exact horig a b
      | inr q => exact Fin.elim0 q.2
    | inr p => exact Fin.elim0 p.2
  · have hk2 : 2 ≤ k := by omega
    have hfrom1 (e : G.edgeSet) (i : Fin (k - 1)) :
        ∃ p : (rescaledGraph G k).Walk (.inl (edgeEnd₁ e)) (.inr (e, i)), p.length = i.val + 1 :=
      exists_walk_end₁_to_interior hk2 e i.val i.isLt
    have hto2 (e : G.edgeSet) (i : Fin (k - 1)) :
        ∃ p : (rescaledGraph G k).Walk (.inr (e, i)) (.inl (edgeEnd₂ e)),
          p.length = k - 1 - i.val := by
      have hpos : 1 ≤ k - 1 - i.val := by omega
      obtain ⟨p, hp⟩ := exists_walk_interior_to_end₂ hk2 e (k - 1 - i.val - 1) i (by omega)
      exact ⟨p, by omega⟩
    cases x with
    | inl a =>
      cases y with
      | inl b => exact horig a b
      | inr q =>
        rcases q with ⟨e, i⟩
        obtain ⟨w₁, hw₁⟩ := horig a (edgeEnd₁ e)
        obtain ⟨w₂, hw₂⟩ := horig a (edgeEnd₂ e)
        obtain ⟨s₁, hs₁⟩ := hfrom1 e i
        obtain ⟨s₂, hs₂⟩ := hto2 e i
        simp only [rescaledDist]
        rcases le_total (k * G.dist a (edgeEnd₁ e) + (i.val + 1))
            (k * G.dist a (edgeEnd₂ e) + (k - 1 - i.val)) with h | h
        · rw [min_eq_left h]
          exact ⟨w₁.append s₁, by rw [SimpleGraph.Walk.length_append, hw₁, hs₁]⟩
        · rw [min_eq_right h]
          exact ⟨w₂.append s₂.reverse, by
            rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hw₂, hs₂]⟩
    | inr p =>
      rcases p with ⟨e₁, i⟩
      cases y with
      | inl b =>
        obtain ⟨w₁, hw₁⟩ := horig (edgeEnd₁ e₁) b
        obtain ⟨w₂, hw₂⟩ := horig (edgeEnd₂ e₁) b
        obtain ⟨s₁, hs₁⟩ := hfrom1 e₁ i
        obtain ⟨s₂, hs₂⟩ := hto2 e₁ i
        simp only [rescaledDist]
        rcases le_total (k * G.dist (edgeEnd₁ e₁) b + (i.val + 1))
            (k * G.dist (edgeEnd₂ e₁) b + (k - 1 - i.val)) with h | h
        · rw [min_eq_left h]
          exact ⟨s₁.reverse.append w₁, by
            rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hs₁, hw₁]; omega⟩
        · rw [min_eq_right h]
          exact ⟨s₂.append w₂, by
            rw [SimpleGraph.Walk.length_append, hs₂, hw₂]; omega⟩
      | inr q =>
        rcases q with ⟨e₂, j⟩
        simp only [rescaledDist]
        by_cases he : e₁ = e₂
        · subst he
          simp only [ite_true]
          exact exists_walk_same_edge hk2 e₁ i j
        · simp only [he, ite_false]
          obtain ⟨s₁a, hs₁a⟩ := hfrom1 e₁ i
          obtain ⟨s₁b, hs₁b⟩ := hto2 e₁ i
          obtain ⟨s₂a, hs₂a⟩ := hfrom1 e₂ j
          obtain ⟨s₂b, hs₂b⟩ := hto2 e₂ j
          obtain ⟨w11, hw11⟩ := horig (edgeEnd₁ e₁) (edgeEnd₁ e₂)
          obtain ⟨w12, hw12⟩ := horig (edgeEnd₁ e₁) (edgeEnd₂ e₂)
          obtain ⟨w21, hw21⟩ := horig (edgeEnd₂ e₁) (edgeEnd₁ e₂)
          obtain ⟨w22, hw22⟩ := horig (edgeEnd₂ e₁) (edgeEnd₂ e₂)
          let c11 := (i.val + 1) + k * G.dist (edgeEnd₁ e₁) (edgeEnd₁ e₂) + (j.val + 1)
          let c12 := (i.val + 1) + k * G.dist (edgeEnd₁ e₁) (edgeEnd₂ e₂) + (k - 1 - j.val)
          let c21 := (k - 1 - i.val) + k * G.dist (edgeEnd₂ e₁) (edgeEnd₁ e₂) + (j.val + 1)
          let c22 := (k - 1 - i.val) + k * G.dist (edgeEnd₂ e₁) (edgeEnd₂ e₂) + (k - 1 - j.val)
          change ∃ w : (rescaledGraph G k).Walk (.inr (e₁, i)) (.inr (e₂, j)),
            w.length = min (min c11 c12) (min c21 c22)
          rcases le_total (min c11 c12) (min c21 c22) with h12 | h12
          · rw [min_eq_left h12]
            rcases le_total c11 c12 with h | h
            · rw [min_eq_left h]
              exact ⟨(s₁a.reverse.append w11).append s₂a, by
                simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
                  hs₁a, hw11, hs₂a, c11]⟩
            · rw [min_eq_right h]
              exact ⟨(s₁a.reverse.append w12).append s₂b.reverse, by
                simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
                  hs₁a, hw12, hs₂b, c12]⟩
          · rw [min_eq_right h12]
            rcases le_total c21 c22 with h | h
            · rw [min_eq_left h]
              exact ⟨(s₁b.append w21).append s₂a, by
                simp only [SimpleGraph.Walk.length_append, hs₁b, hw21, hs₂a, c21]⟩
            · rw [min_eq_right h]
              exact ⟨(s₁b.append w22).append s₂b.reverse, by
                simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
                  hs₁b, hw22, hs₂b, c22]⟩

/-- Connectedness of `rescaledGraph G k` for connected `G` and `k ≥ 1`. -/
theorem rescaledGraph_connected {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {k : ℕ} (hk : 0 < k) :
    (rescaledGraph G k).Connected := by
  have : Nonempty (RescaledVert G k) := ⟨.inl hconn.nonempty.some⟩
  refine SimpleGraph.Connected.mk fun x y ↦ ?_
  obtain ⟨p, _⟩ := exists_walk_length_eq_rescaledDist hconn hk x y
  exact ⟨p⟩

/-- Exact distance formula on `rescaledGraph G k`: `d_{G^{(k)}}(x, y) = rescaledDist G k x y`. -/
private theorem rescaledGraph_dist_eq {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {k : ℕ} (hk : 0 < k) (x y : RescaledVert G k) :
    (rescaledGraph G k).dist x y = rescaledDist G k x y := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_walk_length_eq_rescaledDist hconn hk x y
    exact (SimpleGraph.dist_le p).trans_eq hp
  · obtain ⟨p, hp⟩ := (rescaledGraph_connected hconn hk).exists_walk_length_eq_dist x y
    rw [← hp]
    exact rescaledDist_le_walk_length hconn hk p

/-- Distances between original vertices are scaled by `k` in `G^{(k)}`. -/
theorem rescaledGraph_dist_inl {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {k : ℕ} (hk : 0 < k) (a b : V) :
    (rescaledGraph G k).dist (.inl a) (.inl b) = k * G.dist a b := by
  rw [rescaledGraph_dist_eq hconn hk]
  rfl

/-- Exact distance in `G^{(k)}` from an original vertex `inl a` to an interior vertex
`inr (e, i)`. -/
theorem rescaledGraph_dist_inl_inr {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {k : ℕ} (hk : 0 < k) (a : V) (e : G.edgeSet) (i : Fin (k - 1)) :
    (rescaledGraph G k).dist (.inl a) (.inr (e, i)) =
      min (k * G.dist a (edgeEnd₁ e) + (i.val + 1))
          (k * G.dist a (edgeEnd₂ e) + (k - 1 - i.val)) := by
  rw [rescaledGraph_dist_eq hconn hk]
  rfl

/-- **Definition (`\label{def:def1}`, `main.tex:506-508`)**: Given an edge `(u, v)` of `G`,
`V^{(k)}(u, v) := {w ∈ V^{(k)} | d_{G^{(k)}}(u, w) < k ∧ d_{G^{(k)}}(v, w) < k}`. -/
def edgeAddedVertices {V : Type*} (G : SimpleGraph V) (k : ℕ) (u v : V) :
    Set (RescaledVert G k) :=
  {w | (rescaledGraph G k).dist (.inl u) w < k ∧ (rescaledGraph G k).dist (.inl v) w < k}

/-- Verification of `main.tex:509`: for an edge `(u, v)` of a connected graph `G`,
`V^{(k)}(u, v)` consists precisely of the `k - 1` subdivision vertices placed on edge `(u, v)`. -/
theorem mem_edgeAddedVertices_iff {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {k : ℕ} (hk : 0 < k) {u v : V} (huv : G.Adj u v)
    (w : RescaledVert G k) :
    w ∈ edgeAddedVertices G k u v ↔
      ∃ i : Fin (k - 1), w = .inr (⟨s(u, v), G.mem_edgeSet.mpr huv⟩, i) := by
  let e₀ : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
  simp only [edgeAddedVertices, Set.mem_ofPred_eq, rescaledGraph_dist_eq hconn hk]
  cases w with
  | inl c =>
    simp only [rescaledDist, reduceCtorEq, exists_false, iff_false]
    rintro ⟨h1, h2⟩
    have hc1 : G.dist u c = 0 := by
      by_contra hne
      have : k ≤ k * G.dist u c := Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero hne)
      omega
    have hc2 : G.dist v c = 0 := by
      by_contra hne
      have : k ≤ k * G.dist v c := Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero hne)
      omega
    have heq1 : u = c := (hconn.dist_eq_zero_iff).mp hc1
    have heq2 : v = c := (hconn.dist_eq_zero_iff).mp hc2
    exact huv.ne (heq1.trans heq2.symm)
  | inr p =>
    rcases p with ⟨e, i⟩
    have hi_lt : i.val < k - 1 := i.isLt
    simp only [rescaledDist, Sum.inr.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      have hu_end : u = edgeEnd₁ e ∨ u = edgeEnd₂ e := by
        by_contra hne
        push Not at hne
        have hd1 : 1 ≤ G.dist u (edgeEnd₁ e) := hconn.pos_dist_of_ne hne.1
        have hd2 : 1 ≤ G.dist u (edgeEnd₂ e) := hconn.pos_dist_of_ne hne.2
        have hm1 : k ≤ k * G.dist u (edgeEnd₁ e) := Nat.le_mul_of_pos_right k hd1
        have hm2 : k ≤ k * G.dist u (edgeEnd₂ e) := Nat.le_mul_of_pos_right k hd2
        omega
      have hv_end : v = edgeEnd₁ e ∨ v = edgeEnd₂ e := by
        by_contra hne
        push Not at hne
        have hd1 : 1 ≤ G.dist v (edgeEnd₁ e) := hconn.pos_dist_of_ne hne.1
        have hd2 : 1 ≤ G.dist v (edgeEnd₂ e) := hconn.pos_dist_of_ne hne.2
        have hm1 : k ≤ k * G.dist v (edgeEnd₁ e) := Nat.le_mul_of_pos_right k hd1
        have hm2 : k ≤ k * G.dist v (edgeEnd₂ e) := Nat.le_mul_of_pos_right k hd2
        omega
      have he_eq : e = e₀ := by
        apply Subtype.ext
        rw [← edgeEnd_sym2 e]
        dsimp only [e₀]
        rcases hu_end with rfl | rfl <;> rcases hv_end with h | h
        · exact (huv.ne h.symm).elim
        · rw [h]
        · rw [h, Sym2.eq_swap]
        · exact (huv.ne h.symm).elim
      exact ⟨i, he_eq, rfl⟩
    · rintro ⟨j, he_eq, rfl⟩
      have hsym : s(edgeEnd₁ e, edgeEnd₂ e) = s(u, v) := by
        rw [edgeEnd_sym2 e, he_eq]
      rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, SimpleGraph.dist_self, SimpleGraph.dist_self, mul_zero, zero_add, zero_add]
        omega
      · rw [h1, h2, SimpleGraph.dist_self, SimpleGraph.dist_self, mul_zero, zero_add, zero_add]
        omega

/-! ### Pendant extension `G ⊕ (v, v')` and Lemma 8 (`\label{ref2}`, `main.tex:519-525`) -/

/-- **Definition (`main.tex:503-505`)**: `addPendant G v` is the graph `G ⊕ (v, v')` obtained by
adjoining a new vertex `none` (`v'`) connected exclusively to `some v`. -/
def addPendant {V : Type*} (G : SimpleGraph V) (v : V) : SimpleGraph (Option V) where
  Adj
    | .some a, .some b => G.Adj a b
    | .none, .some b => b = v
    | .some a, .none => a = v
    | .none, .none => False
  symm := ⟨fun x y ↦ by
    cases x <;> cases y <;> simp only [imp_self]
    exact fun h ↦ h.symm⟩
  loopless := ⟨fun x ↦ by
    cases x with
    | none => exact id
    | some a => exact G.loopless.irrefl a⟩

/-- Exact distance formula on `addPendant G v`. -/
private noncomputable def pendantDist {V : Type*} (G : SimpleGraph V) (v : V) :
    Option V → Option V → ℕ
  | .some a, .some b => G.dist a b
  | .none, .some b => G.dist v b + 1
  | .some a, .none => G.dist a v + 1
  | .none, .none => 0

private theorem pendantDist_le_add_one_of_adj {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (v : V) {x y : Option V}
    (hxy : (addPendant G v).Adj x y) (z : Option V) :
    pendantDist G v x z ≤ pendantDist G v y z + 1 := by
  cases x with
  | none =>
    cases y with
    | none => exact hxy.elim
    | some b =>
      have hb : b = v := hxy
      subst hb
      cases z with
      | none => simp [pendantDist]
      | some c => simp [pendantDist]
  | some a =>
    cases y with
    | none =>
      have ha : a = v := hxy
      subst ha
      cases z with
      | none => simp [pendantDist]
      | some c => simp [pendantDist]; omega
    | some b =>
      have hab : G.Adj a b := hxy
      cases z with
      | none =>
        simp only [pendantDist]
        have := hconn.dist_triangle (u := a) (v := b) (w := v)
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hab] at this
        omega
      | some c =>
        simp only [pendantDist]
        have := hconn.dist_triangle (u := a) (v := b) (w := c)
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hab] at this
        omega

private theorem pendantDist_le_walk_length {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (v : V) {x y : Option V} (p : (addPendant G v).Walk x y) :
    pendantDist G v x y ≤ p.length := by
  induction p with
  | nil =>
    rename_i u
    cases u <;> simp [pendantDist]
  | @cons u w z huw p ih =>
    have := pendantDist_le_add_one_of_adj hconn v huw z
    simp only [SimpleGraph.Walk.length_cons]
    omega

private theorem addPendant_dist_eq {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (v : V) (x y : Option V) :
    (addPendant G v).dist x y = pendantDist G v x y := by
  have hlift {a b : V} (p : G.Walk a b) :
      ∃ q : (addPendant G v).Walk (.some a) (.some b), q.length = p.length := by
    induction p with
    | nil => exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | @cons u w z huw p ih =>
      obtain ⟨q, hq⟩ := ih
      exact ⟨SimpleGraph.Walk.cons (show (addPendant G v).Adj (.some u) (.some w) from huw) q,
        by simp [hq]⟩
  have hex : ∃ p : (addPendant G v).Walk x y, p.length = pendantDist G v x y := by
    have hedge : (addPendant G v).Adj none (.some v) := rfl
    cases x with
    | none =>
      cases y with
      | none => exact ⟨SimpleGraph.Walk.nil, rfl⟩
      | some b =>
        obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist v b
        obtain ⟨q, hq⟩ := hlift w
        exact ⟨SimpleGraph.Walk.cons hedge q, by simp [pendantDist, hq, hw]⟩
    | some a =>
      cases y with
      | none =>
        obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist a v
        obtain ⟨q, hq⟩ := hlift w
        exact ⟨q.append (SimpleGraph.Walk.cons hedge.symm SimpleGraph.Walk.nil), by
          simp [pendantDist, hq, hw]⟩
      | some b =>
        obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist a b
        obtain ⟨q, hq⟩ := hlift w
        exact ⟨q, by simp [pendantDist, hq, hw]⟩
  apply le_antisymm
  · obtain ⟨p, hp⟩ := hex
    exact (SimpleGraph.dist_le p).trans_eq hp
  · have hconn' : (addPendant G v).Connected := by
      refine SimpleGraph.Connected.mk fun a b ↦ ?_
      have hedge : (addPendant G v).Adj none (.some v) := rfl
      cases a with
      | none =>
        cases b with
        | none => exact ⟨SimpleGraph.Walk.nil⟩
        | some u =>
          obtain ⟨w, _⟩ := hconn.exists_walk_length_eq_dist v u
          obtain ⟨q, _⟩ := hlift w
          exact ⟨SimpleGraph.Walk.cons hedge q⟩
      | some u =>
        cases b with
        | none =>
          obtain ⟨w, _⟩ := hconn.exists_walk_length_eq_dist u v
          obtain ⟨q, _⟩ := hlift w
          exact ⟨q.append (SimpleGraph.Walk.cons hedge.symm SimpleGraph.Walk.nil)⟩
        | some w =>
          obtain ⟨p, _⟩ := hconn.exists_walk_length_eq_dist u w
          obtain ⟨q, _⟩ := hlift p
          exact ⟨q⟩
    obtain ⟨p, hp⟩ := hconn'.exists_walk_length_eq_dist x y
    rw [← hp]
    exact pendantDist_le_walk_length hconn v p

/-- **Lemma 8 (`\label{ref2}`, `main.tex:519-525`)**: Let `G` be connected, `S ⊆ V` convex in `G`,
and `v ∈ S`. Then `S ∪ {v'}` (`insert none (some '' S)`) is convex in `G ⊕ (v, v')`. -/
theorem lemma8_isGraphConvex_addPendant {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {S : Set V} (hS : IsGraphConvex G S) {v : V} (hv : v ∈ S) :
    IsGraphConvex (addPendant G v) (insert none (Option.some '' S)) := by
  rw [isGraphConvex_iff] at hS ⊢
  intro x y z hx hy hgeod
  simp only [addPendant_dist_eq hconn v] at hgeod
  cases z with
  | none => exact Set.mem_insert _ _
  | some c =>
    apply Set.mem_insert_of_mem
    refine ⟨c, ?_, rfl⟩
    rcases hx with rfl | ⟨a, ha, rfl⟩
    · rcases hy with rfl | ⟨b, hb, rfl⟩
      · simp only [pendantDist] at hgeod
        omega
      · simp only [pendantDist] at hgeod
        exact hS hv hb (by omega)
    · rcases hy with rfl | ⟨b, hb, rfl⟩
      · simp only [pendantDist] at hgeod
        have heq : G.dist a v = G.dist a c + G.dist c v := by omega
        exact hS ha hv heq
      · simp only [pendantDist] at hgeod
        exact hS ha hb hgeod

/-! ### Lemma 9 (`\label{ref1}`, `main.tex:526-536`): `k`-rescaling preserves convexity -/

/-- The `k`-rescaled subset `S^{(k)} ⊆ V^{(k)}` (`main.tex:527-531`): all original vertices in `S`
together with all interior subdivision vertices on edges whose two endpoints both belong to `S`. -/
def rescaledSet {V : Type*} (G : SimpleGraph V) (k : ℕ) (S : Set V) : Set (RescaledVert G k) :=
  {w | match w with
    | .inl a => a ∈ S
    | .inr (e, _) => edgeEnd₁ e ∈ S ∧ edgeEnd₂ e ∈ S}

/-- Triangle-inequality bound for passing between two original vertices `a, b` via an interior
subdivision vertex `(e, l)` in `G^{(k)}`. -/
private theorem rescaled_edge_geodesic_bound {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {k : ℕ} (a b : V) (e : G.edgeSet) (l : Fin (k - 1)) :
    k * G.dist a b ≤
      min (k * G.dist a (edgeEnd₁ e) + (l.val + 1))
          (k * G.dist a (edgeEnd₂ e) + (k - 1 - l.val)) +
      min (k * G.dist (edgeEnd₁ e) b + (l.val + 1))
          (k * G.dist (edgeEnd₂ e) b + (k - 1 - l.val)) := by
  have hl : l.val < k - 1 := l.isLt
  have h11 := Nat.mul_le_mul_left k (hconn.dist_triangle (u := a) (v := edgeEnd₁ e) (w := b))
  have h22 := Nat.mul_le_mul_left k (hconn.dist_triangle (u := a) (v := edgeEnd₂ e) (w := b))
  have h12 : G.dist a b ≤ G.dist a (edgeEnd₁ e) + 1 + G.dist (edgeEnd₂ e) b := by
    have := hconn.dist_triangle (u := a) (v := edgeEnd₁ e) (w := edgeEnd₂ e)
    have := hconn.dist_triangle (u := a) (v := edgeEnd₂ e) (w := b)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr (edgeEnd_adj e)] at *; omega
  have h21 : G.dist a b ≤ G.dist a (edgeEnd₂ e) + 1 + G.dist (edgeEnd₁ e) b := by
    have := hconn.dist_triangle (u := a) (v := edgeEnd₂ e) (w := edgeEnd₁ e)
    have := hconn.dist_triangle (u := a) (v := edgeEnd₁ e) (w := b)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr (edgeEnd_adj e).symm] at *; omega
  have hm12 := Nat.mul_le_mul_left k h12
  have hm21 := Nat.mul_le_mul_left k h21
  simp only [mul_add, mul_one] at h11 h22 hm12 hm21
  omega

/-- If `a, b ∈ S` for convex `S` and an interior vertex `(e, l)` lies on a shortest path from
`inl a` to `inl b` in `G^{(k)}`, then both endpoints of `e` lie in `S`. -/
private theorem rescaled_edge_in_convex {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {k : ℕ} {S : Set V}
    (hS : ∀ ⦃x y z : V⦄, x ∈ S → y ∈ S → G.dist x y = G.dist x z + G.dist z y → z ∈ S)
    {a b : V} (ha : a ∈ S) (hb : b ∈ S) (e : G.edgeSet) (l : Fin (k - 1))
    (h : k * G.dist a b =
      min (k * G.dist a (edgeEnd₁ e) + (l.val + 1))
          (k * G.dist a (edgeEnd₂ e) + (k - 1 - l.val)) +
      min (k * G.dist (edgeEnd₁ e) b + (l.val + 1))
          (k * G.dist (edgeEnd₂ e) b + (k - 1 - l.val))) :
    edgeEnd₁ e ∈ S ∧ edgeEnd₂ e ∈ S := by
  have hl : l.val < k - 1 := l.isLt
  have htri1 := hconn.dist_triangle (u := a) (v := edgeEnd₁ e) (w := b)
  have htri2 := hconn.dist_triangle (u := a) (v := edgeEnd₂ e) (w := b)
  have htri12 : G.dist a b ≤ G.dist a (edgeEnd₁ e) + 1 + G.dist (edgeEnd₂ e) b := by
    have h1 := hconn.dist_triangle (u := a) (v := edgeEnd₁ e) (w := edgeEnd₂ e)
    have h2 := hconn.dist_triangle (u := a) (v := edgeEnd₂ e) (w := b)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr (edgeEnd_adj e)] at h1; omega
  have htri21 : G.dist a b ≤ G.dist a (edgeEnd₂ e) + 1 + G.dist (edgeEnd₁ e) b := by
    have h1 := hconn.dist_triangle (u := a) (v := edgeEnd₂ e) (w := edgeEnd₁ e)
    have h2 := hconn.dist_triangle (u := a) (v := edgeEnd₁ e) (w := b)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr (edgeEnd_adj e).symm] at h1; omega
  have hm1 := Nat.mul_le_mul_left k htri1
  have hm2 := Nat.mul_le_mul_left k htri2
  simp only [mul_add] at hm1 hm2
  have hcase : (G.dist a b = G.dist a (edgeEnd₁ e) + 1 + G.dist (edgeEnd₂ e) b) ∨
      (G.dist a b = G.dist a (edgeEnd₂ e) + 1 + G.dist (edgeEnd₁ e) b) := by
    by_contra hneither
    push Not at hneither
    have hm12' := Nat.mul_le_mul_left k
      (show G.dist a b + 1 ≤ G.dist a (edgeEnd₁ e) + 1 + G.dist (edgeEnd₂ e) b by omega)
    have hm21' := Nat.mul_le_mul_left k
      (show G.dist a b + 1 ≤ G.dist a (edgeEnd₂ e) + 1 + G.dist (edgeEnd₁ e) b by omega)
    simp only [mul_add, mul_one] at hm12' hm21'
    omega
  rcases hcase with h12 | h21
  · have he1 : G.dist a b = G.dist a (edgeEnd₁ e) + G.dist (edgeEnd₁ e) b := by
      have := hconn.dist_triangle (u := edgeEnd₁ e) (v := edgeEnd₂ e) (w := b)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr (edgeEnd_adj e)] at this; omega
    have he2 : G.dist a b = G.dist a (edgeEnd₂ e) + G.dist (edgeEnd₂ e) b := by
      have := hconn.dist_triangle (u := a) (v := edgeEnd₁ e) (w := edgeEnd₂ e)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr (edgeEnd_adj e)] at this; omega
    exact ⟨hS ha hb he1, hS ha hb he2⟩
  · have he2 : G.dist a b = G.dist a (edgeEnd₂ e) + G.dist (edgeEnd₂ e) b := by
      have := hconn.dist_triangle (u := edgeEnd₂ e) (v := edgeEnd₁ e) (w := b)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr (edgeEnd_adj e).symm] at this; omega
    have he1 : G.dist a b = G.dist a (edgeEnd₁ e) + G.dist (edgeEnd₁ e) b := by
      have := hconn.dist_triangle (u := a) (v := edgeEnd₂ e) (w := edgeEnd₁ e)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr (edgeEnd_adj e).symm] at this; omega
    exact ⟨hS ha hb he1, hS ha hb he2⟩

/-- Pure arithmetic helper: factoring `min` out of a 4-way additive expression. -/
private theorem min4_add_factor_left (a1 a2 x1 x2 u1 u2 y1 y2 : ℕ) :
    min (min (a1 + x1 + u1) (a1 + x2 + u2)) (min (a2 + y1 + u1) (a2 + y2 + u2)) =
      min (a1 + min (x1 + u1) (x2 + u2)) (a2 + min (y1 + u1) (y2 + u2)) := by omega

/-- Pure arithmetic helper: factoring `min` on the right of a 4-way additive expression. -/
private theorem min4_add_factor_right (b1 b2 x1 x2 y1 y2 : ℕ) :
    min (min (x1 + b1) (x2 + b2)) (min (y1 + b1) (y2 + b2)) =
      min (min x1 y1 + b1) (min x2 y2 + b2) := by omega

/-- Pure arithmetic helper: tightness extraction for a 2-way min equal to a sum with a 2-way min. -/
private theorem min2_eq_add_min2 {a1 a2 c1 c2 x y1 y2 : ℕ}
    (h1 : c1 ≤ x + y1) (h2 : c2 ≤ x + y2)
    (heq : min (c1 + a1) (c2 + a2) = x + min (y1 + a1) (y2 + a2)) :
    c1 = x + y1 ∨ c2 = x + y2 := by
  omega

/-- Pure arithmetic helper: left-symmetric tightness extraction for a 2-way min. -/
private theorem min2_eq_min2_add {a1 a2 c1 c2 x1 x2 y : ℕ}
    (h1 : c1 ≤ x1 + y) (h2 : c2 ≤ x2 + y)
    (heq : min (c1 + a1) (c2 + a2) = min (a1 + x1) (a2 + x2) + y) :
    c1 = x1 + y ∨ c2 = x2 + y := by
  omega

/-- Pure arithmetic helper: same-edge shortest path cannot detour through another edge. -/
private theorem natAbs_ne_min_add_min {k i j D₁ D₂ : ℕ}
    (hi : i < k - 1) (hj : j < k - 1) (hD1 : 1 ≤ D₁) (hD2 : 1 ≤ D₂) (hsum : k ≤ D₁ + D₂) :
    Int.natAbs ((i : ℤ) - (j : ℤ)) ≠
      min (i + 1 + D₁) (k - 1 - i + D₂) + min (D₁ + (j + 1)) (D₂ + (k - 1 - j)) := by
  omega

/-- Pure arithmetic helper: tightness extraction when a 4-way min equals a sum of 2-way mins. -/
private theorem min4_eq_min2_add_min2 {a1 a2 b1 b2 x1 x2 y1 y2 c11 c12 c21 c22 : ℕ}
    (h11 : c11 ≤ x1 + y1) (h12 : c12 ≤ x1 + y2) (h21 : c21 ≤ x2 + y1) (h22 : c22 ≤ x2 + y2)
    (heq : min (min (a1 + c11 + b1) (a1 + c12 + b2))
               (min (a2 + c21 + b1) (a2 + c22 + b2)) =
           min (a1 + x1) (a2 + x2) + min (y1 + b1) (y2 + b2)) :
    c11 = x1 + y1 ∨ c12 = x1 + y2 ∨ c21 = x2 + y1 ∨ c22 = x2 + y2 := by
  omega

/-- **Lemma 9 (`\label{ref1}`, `main.tex:526-536`)**: For any connected graph `G`, `k ≥ 1`, and
`S ⊆ V`, `S` is convex in `G` if and only if `S^{(k)}` is convex in `G^{(k)}`. -/
theorem lemma9_isGraphConvex_iff_rescaled {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {k : ℕ} (hk : 0 < k) (S : Set V) :
    IsGraphConvex G S ↔ IsGraphConvex (rescaledGraph G k) (rescaledSet G k S) := by
  constructor
  · intro hS
    rw [isGraphConvex_iff] at hS ⊢
    intro x y z hx hy hgeod
    rw [rescaledGraph_dist_eq hconn hk, rescaledGraph_dist_eq hconn hk,
      rescaledGraph_dist_eq hconn hk] at hgeod
    have hS_mul {a b c : V} (ha : a ∈ S) (hb : b ∈ S)
        (h : k * G.dist a b = k * G.dist a c + k * G.dist c b) : c ∈ S := by
      apply hS ha hb
      have : k * G.dist a b = k * (G.dist a c + G.dist c b) := by rw [mul_add]; exact h
      exact Nat.eq_of_mul_eq_mul_left hk this
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        cases z with
        | inl c =>
          simp only [rescaledDist] at hgeod
          exact hS_mul hx hy hgeod
        | inr r =>
          rcases r with ⟨e, l⟩
          simp only [rescaledDist] at hgeod
          exact rescaled_edge_in_convex hconn hS hx hy e l hgeod
      | inr q =>
        rcases q with ⟨e₂, j⟩
        have hj : j.val < k - 1 := j.isLt
        rcases hy with ⟨he₂1, he₂2⟩
        cases z with
        | inl c =>
          simp only [rescaledDist] at hgeod
          have htri1 := Nat.mul_le_mul_left k (hconn.dist_triangle (u := a) (v := c)
            (w := edgeEnd₁ e₂))
          have htri2 := Nat.mul_le_mul_left k (hconn.dist_triangle (u := a) (v := c)
            (w := edgeEnd₂ e₂))
          rw [mul_add] at htri1 htri2
          have hcases : k * G.dist a (edgeEnd₁ e₂) = k * G.dist a c + k * G.dist c (edgeEnd₁ e₂) ∨
              k * G.dist a (edgeEnd₂ e₂) = k * G.dist a c + k * G.dist c (edgeEnd₂ e₂) := by omega
          rcases hcases with h1 | h2
          · exact hS_mul hx he₂1 h1
          · exact hS_mul hx he₂2 h2
        | inr r =>
          rcases r with ⟨e, l⟩
          by_cases hee₂ : e = e₂
          · subst hee₂; exact ⟨he₂1, he₂2⟩
          · simp only [rescaledDist, hee₂, ite_false] at hgeod
            have hge1 := rescaled_edge_geodesic_bound hconn a (edgeEnd₁ e₂) e l
            have hge2 := rescaled_edge_geodesic_bound hconn a (edgeEnd₂ e₂) e l
            rw [min4_add_factor_right] at hgeod
            simp only [add_comm (l.val + 1), add_comm (k - 1 - l.val)] at hgeod
            have htight := min2_eq_add_min2 hge1 hge2 hgeod
            rcases htight with h1 | h2
            · exact rescaled_edge_in_convex hconn hS hx he₂1 e l h1
            · exact rescaled_edge_in_convex hconn hS hx he₂2 e l h2
    | inr p =>
      rcases p with ⟨e₁, i⟩
      have hi : i.val < k - 1 := i.isLt
      rcases hx with ⟨he₁1, he₁2⟩
      cases y with
      | inl b =>
        cases z with
        | inl c =>
          simp only [rescaledDist] at hgeod
          have htri1 := Nat.mul_le_mul_left k (hconn.dist_triangle (u := edgeEnd₁ e₁) (v := c)
            (w := b))
          have htri2 := Nat.mul_le_mul_left k (hconn.dist_triangle (u := edgeEnd₂ e₁) (v := c)
            (w := b))
          rw [mul_add] at htri1 htri2
          have hcases : k * G.dist (edgeEnd₁ e₁) b = k * G.dist (edgeEnd₁ e₁) c + k * G.dist c b ∨
              k * G.dist (edgeEnd₂ e₁) b = k * G.dist (edgeEnd₂ e₁) c + k * G.dist c b := by
            rw [add_comm (k * G.dist (edgeEnd₁ e₁) c),
              add_comm (k * G.dist (edgeEnd₂ e₁) c)] at hgeod
            exact min2_eq_min2_add htri1 htri2 hgeod
          rcases hcases with h1 | h2
          · exact hS_mul he₁1 hy h1
          · exact hS_mul he₁2 hy h2
        | inr r =>
          rcases r with ⟨e, l⟩
          by_cases hee₁ : e = e₁
          · subst hee₁; exact ⟨he₁1, he₁2⟩
          · have hne₁ : e₁ ≠ e := Ne.symm hee₁
            simp only [rescaledDist, hne₁, ite_false] at hgeod
            have hge1 := rescaled_edge_geodesic_bound hconn (edgeEnd₁ e₁) b e l
            have hge2 := rescaled_edge_geodesic_bound hconn (edgeEnd₂ e₁) b e l
            rw [min4_add_factor_left] at hgeod
            have htight := min2_eq_min2_add hge1 hge2 hgeod
            rcases htight with h1 | h2
            · exact rescaled_edge_in_convex hconn hS he₁1 hy e l h1
            · exact rescaled_edge_in_convex hconn hS he₁2 hy e l h2
      | inr q =>
        rcases q with ⟨e₂, j⟩
        have hj : j.val < k - 1 := j.isLt
        rcases hy with ⟨he₂1, he₂2⟩
        by_cases he12 : e₁ = e₂
        · subst he12
          cases z with
          | inl c =>
            simp only [rescaledDist, ite_true] at hgeod
            have hlt_k : Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) < k := by omega
            have hc1 : G.dist (edgeEnd₁ e₁) c = 0 ∨ G.dist (edgeEnd₂ e₁) c = 0 := by
              by_contra hne
              push Not at hne
              have hd1 : k ≤ k * G.dist (edgeEnd₁ e₁) c :=
                Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero hne.1)
              have hd2 : k ≤ k * G.dist (edgeEnd₂ e₁) c :=
                Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero hne.2)
              omega
            rcases hc1 with h0 | h0
            · have : edgeEnd₁ e₁ = c := hconn.dist_eq_zero_iff.mp h0
              exact this ▸ he₁1
            · have : edgeEnd₂ e₁ = c := hconn.dist_eq_zero_iff.mp h0
              exact this ▸ he₁2
          | inr r =>
            rcases r with ⟨e, l⟩
            by_cases hee₁ : e = e₁
            · subst hee₁; exact ⟨he₁1, he₁2⟩
            · have hl : l.val < k - 1 := l.isLt
              have hne1 : e₁ ≠ e := Ne.symm hee₁
              simp only [rescaledDist, ite_true, hne1, hee₁, ite_false] at hgeod
              let D₁ := min (k * G.dist (edgeEnd₁ e₁) (edgeEnd₁ e) + (l.val + 1))
                  (k * G.dist (edgeEnd₁ e₁) (edgeEnd₂ e) + (k - 1 - l.val))
              let D₂ := min (k * G.dist (edgeEnd₂ e₁) (edgeEnd₁ e) + (l.val + 1))
                  (k * G.dist (edgeEnd₂ e₁) (edgeEnd₂ e) + (k - 1 - l.val))
              have hD_sum : k ≤ D₁ + D₂ := by
                have h := rescaled_edge_geodesic_bound hconn (edgeEnd₁ e₁) (edgeEnd₂ e₁) e l
                rw [SimpleGraph.dist_eq_one_iff_adj.mpr (edgeEnd_adj e₁), mul_one,
                  SimpleGraph.dist_comm (u := edgeEnd₁ e) (v := edgeEnd₂ e₁),
                  SimpleGraph.dist_comm (u := edgeEnd₂ e) (v := edgeEnd₂ e₁)] at h
                exact h
              have h1_sub : 1 ≤ k - 1 - l.val := Nat.sub_pos_of_lt hl
              have hD1_pos : 1 ≤ D₁ :=
                le_min (Nat.le_add_left _ _) (le_trans h1_sub (Nat.le_add_left _ _))
              have hD2_pos : 1 ≤ D₂ :=
                le_min (Nat.le_add_left _ _) (le_trans h1_sub (Nat.le_add_left _ _))
              have hL_eq :
                  min (min (i.val + 1 + k * G.dist (edgeEnd₁ e₁) (edgeEnd₁ e) + (l.val + 1))
                           (i.val + 1 + k * G.dist (edgeEnd₁ e₁) (edgeEnd₂ e) + (k - 1 - l.val)))
                      (min (k - 1 - i.val + k * G.dist (edgeEnd₂ e₁) (edgeEnd₁ e) + (l.val + 1))
                           (k - 1 - i.val + k * G.dist (edgeEnd₂ e₁) (edgeEnd₂ e) +
                             (k - 1 - l.val))) =
                  min ((i.val + 1) + D₁) ((k - 1 - i.val) + D₂) :=
                min4_add_factor_left _ _ _ _ _ _ _ _
              have hR_eq :
                  min (min (l.val + 1 + k * G.dist (edgeEnd₁ e) (edgeEnd₁ e₁) + (j.val + 1))
                           (l.val + 1 + k * G.dist (edgeEnd₁ e) (edgeEnd₂ e₁) + (k - 1 - j.val)))
                      (min (k - 1 - l.val + k * G.dist (edgeEnd₂ e) (edgeEnd₁ e₁) + (j.val + 1))
                           (k - 1 - l.val + k * G.dist (edgeEnd₂ e) (edgeEnd₂ e₁) +
                             (k - 1 - j.val))) =
                  min (D₁ + (j.val + 1)) (D₂ + (k - 1 - j.val)) := by
                rw [min4_add_factor_right,
                  SimpleGraph.dist_comm (u := edgeEnd₁ e) (v := edgeEnd₁ e₁),
                  SimpleGraph.dist_comm (u := edgeEnd₂ e) (v := edgeEnd₁ e₁),
                  SimpleGraph.dist_comm (u := edgeEnd₁ e) (v := edgeEnd₂ e₁),
                  SimpleGraph.dist_comm (u := edgeEnd₂ e) (v := edgeEnd₂ e₁)]
                dsimp only [D₁, D₂]
                simp only [add_comm (l.val + 1), add_comm (k - 1 - l.val)]
              rw [hL_eq, hR_eq] at hgeod
              exact (natAbs_ne_min_add_min hi hj hD1_pos hD2_pos hD_sum hgeod).elim
        · cases z with
          | inl c =>
            simp only [rescaledDist, he12, ite_false] at hgeod
            have htri11 := Nat.mul_le_mul_left k (hconn.dist_triangle (u := edgeEnd₁ e₁) (v := c)
              (w := edgeEnd₁ e₂))
            have htri12 := Nat.mul_le_mul_left k (hconn.dist_triangle (u := edgeEnd₁ e₁) (v := c)
              (w := edgeEnd₂ e₂))
            have htri21 := Nat.mul_le_mul_left k (hconn.dist_triangle (u := edgeEnd₂ e₁) (v := c)
              (w := edgeEnd₁ e₂))
            have htri22 := Nat.mul_le_mul_left k (hconn.dist_triangle (u := edgeEnd₂ e₁) (v := c)
              (w := edgeEnd₂ e₂))
            rw [mul_add] at htri11 htri12 htri21 htri22
            rw [add_comm (k * G.dist (edgeEnd₁ e₁) c),
              add_comm (k * G.dist (edgeEnd₂ e₁) c)] at hgeod
            have hcases := min4_eq_min2_add_min2 htri11 htri12 htri21 htri22 hgeod
            rcases hcases with h | h | h | h
            · exact hS_mul he₁1 he₂1 h
            · exact hS_mul he₁1 he₂2 h
            · exact hS_mul he₁2 he₂1 h
            · exact hS_mul he₁2 he₂2 h
          | inr r =>
            rcases r with ⟨e, l⟩
            by_cases hee₁ : e = e₁
            · subst hee₁; exact ⟨he₁1, he₁2⟩
            · by_cases hee₂ : e = e₂
              · subst hee₂; exact ⟨he₂1, he₂2⟩
              · have hl : l.val < k - 1 := l.isLt
                have hne1 : e₁ ≠ e := Ne.symm hee₁
                simp only [rescaledDist, he12, hne1, hee₂, ite_false] at hgeod
                have h11 := rescaled_edge_geodesic_bound hconn (edgeEnd₁ e₁) (edgeEnd₁ e₂) e l
                have h12 := rescaled_edge_geodesic_bound hconn (edgeEnd₁ e₁) (edgeEnd₂ e₂) e l
                have h21 := rescaled_edge_geodesic_bound hconn (edgeEnd₂ e₁) (edgeEnd₁ e₂) e l
                have h22 := rescaled_edge_geodesic_bound hconn (edgeEnd₂ e₁) (edgeEnd₂ e₂) e l
                let dL (a : V) := min (k * G.dist a (edgeEnd₁ e) + (l.val + 1))
                    (k * G.dist a (edgeEnd₂ e) + (k - 1 - l.val))
                let dR (b : V) := min (k * G.dist (edgeEnd₁ e) b + (l.val + 1))
                    (k * G.dist (edgeEnd₂ e) b + (k - 1 - l.val))
                change k * G.dist (edgeEnd₁ e₁) (edgeEnd₁ e₂) ≤
                    dL (edgeEnd₁ e₁) + dR (edgeEnd₁ e₂) at h11
                change k * G.dist (edgeEnd₁ e₁) (edgeEnd₂ e₂) ≤
                    dL (edgeEnd₁ e₁) + dR (edgeEnd₂ e₂) at h12
                change k * G.dist (edgeEnd₂ e₁) (edgeEnd₁ e₂) ≤
                    dL (edgeEnd₂ e₁) + dR (edgeEnd₁ e₂) at h21
                change k * G.dist (edgeEnd₂ e₁) (edgeEnd₂ e₂) ≤
                    dL (edgeEnd₂ e₁) + dR (edgeEnd₂ e₂) at h22
                have hL_eq :
                    min (min (i.val + 1 + k * G.dist (edgeEnd₁ e₁) (edgeEnd₁ e) + (l.val + 1))
                             (i.val + 1 + k * G.dist (edgeEnd₁ e₁) (edgeEnd₂ e) + (k - 1 - l.val)))
                        (min (k - 1 - i.val + k * G.dist (edgeEnd₂ e₁) (edgeEnd₁ e) + (l.val + 1))
                             (k - 1 - i.val + k * G.dist (edgeEnd₂ e₁) (edgeEnd₂ e) +
                               (k - 1 - l.val))) =
                    min ((i.val + 1) + dL (edgeEnd₁ e₁)) ((k - 1 - i.val) + dL (edgeEnd₂ e₁)) :=
                  min4_add_factor_left _ _ _ _ _ _ _ _
                have hR_eq :
                    min (min (l.val + 1 + k * G.dist (edgeEnd₁ e) (edgeEnd₁ e₂) + (j.val + 1))
                             (l.val + 1 + k * G.dist (edgeEnd₁ e) (edgeEnd₂ e₂) + (k - 1 - j.val)))
                        (min (k - 1 - l.val + k * G.dist (edgeEnd₂ e) (edgeEnd₁ e₂) + (j.val + 1))
                             (k - 1 - l.val + k * G.dist (edgeEnd₂ e) (edgeEnd₂ e₂) +
                               (k - 1 - j.val))) =
                    min (dR (edgeEnd₁ e₂) + (j.val + 1))
                        (dR (edgeEnd₂ e₂) + (k - 1 - j.val)) := by
                  rw [min4_add_factor_right]
                  dsimp only [dR]
                  simp only [add_comm (l.val + 1), add_comm (k - 1 - l.val)]
                rw [hL_eq, hR_eq] at hgeod
                have htight := min4_eq_min2_add_min2 h11 h12 h21 h22 hgeod
                rcases htight with h | h | h | h
                · exact rescaled_edge_in_convex hconn hS he₁1 he₂1 e l h
                · exact rescaled_edge_in_convex hconn hS he₁1 he₂2 e l h
                · exact rescaled_edge_in_convex hconn hS he₁2 he₂1 e l h
                · exact rescaled_edge_in_convex hconn hS he₁2 he₂2 e l h
  · intro hSk
    rw [isGraphConvex_iff] at hSk ⊢
    intro x y z hx hy hgeod
    have hgeod' : (rescaledGraph G k).dist (.inl x) (.inl y) =
        (rescaledGraph G k).dist (.inl x) (.inl z) +
          (rescaledGraph G k).dist (.inl z) (.inl y) := by
      rw [rescaledGraph_dist_inl hconn hk, rescaledGraph_dist_inl hconn hk,
        rescaledGraph_dist_inl hconn hk, hgeod, mul_add]
    exact hSk hx hy hgeod'

end Papers.arxiv_1810_12808
