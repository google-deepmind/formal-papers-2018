module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christine Dahn, Nils M. Kriege, Petra
   Mutzel, "A Fixed-Parameter Algorithm for the Max-Cut Problem on Embedded 1-Planar Graphs",
   arXiv:1803.10983v1, https://arxiv.org/abs/1803.10983v1, DOI:
   https://doi.org/10.1007/978-3-319-94667-2_12. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1803_10983.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Cut Transfer Lemmas and Crossing Endpoint Classification

Formalizes Lemma 2 (`\label{lem:cut-transfer-to-G}`), the 8-partition classification of crossing
endpoints (`\label{fig:8sepOptions}`), and Lemma 3 (`\label{lem:cut-transfer-from-G}`) from
Dahn, Kriege, and Mutzel (`arXiv:1803.10983`):

- `lemma2_contraction` (`\label{lem:cut-transfer-to-G_contraction}`): splitting a cut of `G / xy`
  preserves its cut value in `G` for arbitrary edge weights.
- `lemma2_removal_edges`, `lemma2_removal` (`\label{lem:cut-transfer-to-G_removal}`): deleting an
  edge `{x, y}` whose endpoints lie on the same side of `S` preserves both `δ(S, G)` and its value.
- `CrossingPartition`, `classifyCrossingPartition`: the 8 non-isomorphic partitions `(a)`–`(h)`
  of the four endpoints `{v, w, y, z}` of a crossing `χ = {e_{vy}, e_{wz}}`.
- `lemma3_contraction_yz`, `lemma3_contraction_wy`: cut value and optimality transfer from `G` to
  `G / yz` and `G / wy` unconditionally for arbitrary edge weights.
- `lemma3_removal_wz_value`, `lemma3_removal_wz`: value equality for arbitrary weights, and sharp
  optimality transfer to `G - e_{wz}` under `0 ≤ G.weight w z`.
- `signedCounterexampleK4`, `not_lemma3_removal_wz_signed`: compiling counterexample showing that
  the optimality conclusion of Lemma 3(iii) fails when `G.weight w z < 0` is permitted.
-/

public section

namespace Papers.arxiv_1803_10983

open SimpleGraph

/-! ### 1. Lemma 2: Cut Transfer from Modified Graphs to `G` -/

section Lemma2

variable {V R : Type*}

private lemma fiber_contractMap [Fintype V] [DecidableEq V] {x y : V} (hxy : x ≠ y)
    (c : ContractVert V y) :
    Finset.univ.filter (fun u : V ↦ contractMap x y hxy u = c) =
      if c.1 = x then {x, y} else {c.1} := by
  split_ifs with hc
  · have hc' : c = contractedNode x y hxy := Subtype.ext hc
    ext u
    simp [hc', contractMap_eq_contractedNode_iff hxy]
  · ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hu
      by_cases huy : u = y
      · subst huy
        rw [contractMap_right] at hu
        exact (hc (congrArg Subtype.val hu.symm)).elim
      · rw [contractMap_of_ne hxy huy] at hu
        exact congrArg Subtype.val hu
    · rintro rfl
      exact contractMap_of_ne hxy c.2

private lemma sum_fiber_contract_weight [AddCommMonoid R] [Fintype V] [DecidableEq V]
    (G : WeightedGraph V R) {x y : V} (hxy : x ≠ y) {a b : ContractVert V y} (hab : a ≠ b) :
    ∑ u ∈ Finset.univ.filter (fun u : V ↦ contractMap x y hxy u = a),
      ∑ v ∈ Finset.univ.filter (fun v : V ↦ contractMap x y hxy v = b), G.weight u v =
      (G.contract x y hxy).weight a b := by
  rw [fiber_contractMap hxy a, fiber_contractMap hxy b, WeightedGraph.contract_weight]
  simp only [hab, ↓reduceIte]
  split_ifs with ha hb
  · exact (hab (Subtype.ext (ha.trans hb.symm))).elim
  · simp [Finset.sum_pair hxy]
  · simp [Finset.sum_pair hxy]
  · simp

/-- **Lemma 2(i)** (`\label{lem:cut-transfer-to-G_contraction}`): for any weighted graph `G` with
arbitrary edge weights in `R`, distinct vertices `x ≠ y`, and vertex subset `S` of `G / xy`,
projecting `S` back to `G` via `splitCut` yields a cut with the exact same value. -/
theorem lemma2_contraction [AddCommMonoid R] [Fintype V] [DecidableEq V] (G : WeightedGraph V R)
    {x y : V} (hxy : x ≠ y) (S : Finset (ContractVert V y)) :
    G.cutWeight (splitCut x y hxy S) = (G.contract x y hxy).cutWeight S := by
  have hdecomp (A : Finset (ContractVert V y)) (f : V → R) :
      ∑ u ∈ splitCut x y hxy A, f u =
        ∑ a ∈ A, ∑ u ∈ Finset.univ.filter (fun u : V ↦ contractMap x y hxy u = a), f u := by
    rw [← Finset.sum_fiberwise_of_maps_to fun _ hu ↦ (mem_splitCut_iff hxy A _).mp hu]
    refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, mem_splitCut_iff, true_and,
      and_iff_right_iff_imp]
    exact fun h ↦ h ▸ ha
  have hcompl : splitCut x y hxy (Finset.univ \ S) = Finset.univ \ splitCut x y hxy S :=
    Cslib.WeightedCut.pullbackCut_compl (contractMap x y hxy) S
  rw [WeightedGraph.cutWeight_eq_sum, WeightedGraph.cutWeight_eq_sum]
  rw [← hcompl, hdecomp S]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  calc
    ∑ u ∈ Finset.univ.filter (fun u : V ↦ contractMap x y hxy u = a),
        ∑ v ∈ splitCut x y hxy (Finset.univ \ S), G.weight u v
      = ∑ u ∈ Finset.univ.filter (fun u : V ↦ contractMap x y hxy u = a),
          ∑ b ∈ Finset.univ \ S,
            ∑ v ∈ Finset.univ.filter (fun v : V ↦ contractMap x y hxy v = b), G.weight u v :=
        Finset.sum_congr rfl fun u _ ↦ hdecomp (Finset.univ \ S) (G.weight u)
    _ = ∑ b ∈ Finset.univ \ S,
          ∑ u ∈ Finset.univ.filter (fun u : V ↦ contractMap x y hxy u = a),
            ∑ v ∈ Finset.univ.filter (fun v : V ↦ contractMap x y hxy v = b), G.weight u v :=
        Finset.sum_comm
    _ = ∑ b ∈ Finset.univ \ S, (G.contract x y hxy).weight a b :=
        Finset.sum_congr rfl fun b hb ↦
          sum_fiber_contract_weight G hxy fun h ↦ (Finset.mem_sdiff.mp hb).2 (h ▸ ha)

/-- **Lemma 2(ii) (cut edge set)** (`\label{lem:cut-transfer-to-G_removal}`): if `x` and `y` lie on
the same side of `S`, then `δ(S, G) = δ(S, G - e_{xy})`. -/
theorem lemma2_removal_edges [Zero R] [Fintype V] [DecidableEq V] (G : WeightedGraph V R)
    [DecidableRel G.graph.Adj] {x y : V} [DecidableRel (G.deleteEdge x y).graph.Adj]
    {S : Finset V} (hsame : x ∈ S ↔ y ∈ S) :
    (G.deleteEdge x y).cutEdges S = G.cutEdges S := by
  ext e
  induction e using Sym2.ind with | _ u v =>
  rw [(G.deleteEdge x y).mem_cutEdges_iff S, G.mem_cutEdges_iff S]
  rw [WeightedGraph.deleteEdge_graph, SimpleGraph.deleteEdges_adj]
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hadj, _⟩, hsep⟩
    exact ⟨hadj, hsep⟩
  · rintro ⟨hadj, hsep⟩
    refine ⟨⟨hadj, fun heq ↦ ?_⟩, hsep⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hsep.mp (hsame.mpr (by tauto)) (by tauto)
    · exact hsep.mp (hsame.mp (by tauto)) (by tauto)

/-- Exact cut-weight change upon deleting `{x, y}`: equals `G.cutWeight S` when `x` and `y` lie on
the same side of `S`, and differs by `G.weight x y` when `S` separates `x` and `y`. -/
theorem deleteEdge_cutWeight_eq_or_add [AddCommMonoid R] [Fintype V] [DecidableEq V]
    (G : WeightedGraph V R) (x y : V) (S : Finset V) :
    ((x ∈ S ↔ y ∈ S) → (G.deleteEdge x y).cutWeight S = G.cutWeight S) ∧
    ((x ∈ S ↔ y ∉ S) → (G.deleteEdge x y).cutWeight S + G.weight x y = G.cutWeight S) := by
  classical
  have hcut : ∀ (a b : V), a ∈ S → b ∈ Finset.univ \ S →
      (G.deleteEdge x y).weight a b = if s(a, b) = s(x, y) then 0 else G.weight a b := fun _ _ _ _ ↦
    WeightedGraph.deleteEdge_weight G x y _ _
  constructor
  · intro hsame
    rw [WeightedGraph.cutWeight_eq_sum, WeightedGraph.cutWeight_eq_sum]
    refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
    rw [hcut u v hu hv]
    split_ifs with heq
    · have hv' : v ∉ S := (Finset.mem_sdiff.mp hv).2
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hv' (hsame.mp hu)).elim
      · exact (hv' (hsame.mpr hu)).elim
    · rfl
  · intro hsep
    by_cases hx : x ∈ S
    · have hy : y ∉ S := hsep.mp hx
      have hy' : y ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩
      rw [WeightedGraph.cutWeight_eq_sum, WeightedGraph.cutWeight_eq_sum]
      rw [← Finset.add_sum_erase S _ hx, ← Finset.add_sum_erase S _ hx,
        ← Finset.add_sum_erase (Finset.univ \ S) _ hy',
        ← Finset.add_sum_erase (Finset.univ \ S) _ hy']
      have h1 : (G.deleteEdge x y).weight x y = 0 := by simp [WeightedGraph.deleteEdge_weight]
      have h2 : ∑ v ∈ (Finset.univ \ S).erase y, (G.deleteEdge x y).weight x v =
          ∑ v ∈ (Finset.univ \ S).erase y, G.weight x v := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
        have hne : s(x, v) ≠ s(x, y) := fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
          · exact hvy h
          · exact hy (h ▸ hx)
        simp only [WeightedGraph.deleteEdge_weight, hne, ↓reduceIte]
      have h3 : ∑ u ∈ S.erase x, ∑ v ∈ Finset.univ \ S, (G.deleteEdge x y).weight u v =
          ∑ u ∈ S.erase x, ∑ v ∈ Finset.univ \ S, G.weight u v := by
        refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
        have hux : u ≠ x := (Finset.mem_erase.mp hu).1
        have hu' : u ∈ S := (Finset.mem_erase.mp hu).2
        have hne : s(u, v) ≠ s(x, y) := fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
          · exact hux h
          · exact hy (h ▸ hu')
        simp only [WeightedGraph.deleteEdge_weight, hne, ↓reduceIte]
      rw [h1, zero_add, h2, h3, add_assoc, add_comm (∑ u ∈ S.erase x, _), ← add_assoc,
        add_comm _ (G.weight x y)]
    · have hy : y ∈ S := by tauto
      have hx' : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      rw [WeightedGraph.cutWeight_eq_sum, WeightedGraph.cutWeight_eq_sum]
      rw [← Finset.add_sum_erase S _ hy, ← Finset.add_sum_erase S _ hy,
        ← Finset.add_sum_erase (Finset.univ \ S) _ hx',
        ← Finset.add_sum_erase (Finset.univ \ S) _ hx']
      have h1 : (G.deleteEdge x y).weight y x = 0 := by
        simp only [WeightedGraph.deleteEdge_weight, Sym2.eq_swap, ↓reduceIte]
      have h2 : ∑ v ∈ (Finset.univ \ S).erase x, (G.deleteEdge x y).weight y v =
          ∑ v ∈ (Finset.univ \ S).erase x, G.weight y v := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hvx : v ≠ x := (Finset.mem_erase.mp hv).1
        have hne : s(y, v) ≠ s(x, y) := fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩
          · exact hx (h ▸ hy)
          · exact hvx h
        simp only [WeightedGraph.deleteEdge_weight, hne, ↓reduceIte]
      have h3 : ∑ u ∈ S.erase y, ∑ v ∈ Finset.univ \ S, (G.deleteEdge x y).weight u v =
          ∑ u ∈ S.erase y, ∑ v ∈ Finset.univ \ S, G.weight u v := by
        refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
        have huy : u ≠ y := (Finset.mem_erase.mp hu).1
        have hu' : u ∈ S := (Finset.mem_erase.mp hu).2
        have hne : s(u, v) ≠ s(x, y) := fun heq ↦ by
          rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
          · exact hx (h ▸ hu')
          · exact huy h
        simp only [WeightedGraph.deleteEdge_weight, hne, ↓reduceIte]
      rw [h1, zero_add, h2, h3, G.weight_symm y x, add_assoc, add_comm (∑ u ∈ S.erase y, _),
        ← add_assoc, add_comm _ (G.weight x y)]

/-- **Lemma 2(ii) (cut value)** (`\label{lem:cut-transfer-to-G_removal}`): if `x` and `y` lie on
the same side of `S`, then `G - e_{xy}` and `G` assign `S` the exact same cut value. -/
theorem lemma2_removal [AddCommMonoid R] [Fintype V] [DecidableEq V] (G : WeightedGraph V R)
    {x y : V} {S : Finset V} (hsame : x ∈ S ↔ y ∈ S) :
    (G.deleteEdge x y).cutWeight S = G.cutWeight S :=
  (deleteEdge_cutWeight_eq_or_add G x y S).1 hsame

/-- When `0 ≤ G.weight x y`, deleting `{x, y}` never increases the value of any cut `S`. -/
theorem deleteEdge_cutWeight_le [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    [Fintype V] [DecidableEq V] (G : WeightedGraph V R) {x y : V} (hw : 0 ≤ G.weight x y)
    (S : Finset V) : (G.deleteEdge x y).cutWeight S ≤ G.cutWeight S := by
  by_cases hsame : x ∈ S ↔ y ∈ S
  · exact (lemma2_removal G hsame).le
  · have hsep : x ∈ S ↔ y ∉ S := by tauto
    have heq := (deleteEdge_cutWeight_eq_or_add G x y S).2 hsep
    calc
      (G.deleteEdge x y).cutWeight S = (G.deleteEdge x y).cutWeight S + 0 := (add_zero _).symm
      _ ≤ (G.deleteEdge x y).cutWeight S + G.weight x y := add_le_add_right hw _
      _ = G.cutWeight S := heq

end Lemma2

/-! ### 2. The 8 Non-Isomorphic Partitions of Crossing Endpoints (Figure 3) -/

/-- The 8 non-isomorphic two-part partitions of the four endpoints `{v, w, y, z}` of a crossing
`χ = {e_{vy}, e_{wz}}` (`main.tex` lines 527–565, `\label{fig:8sepOptions}`):
- `optA` (a): `{v, w, y, z}` in one side;
- `optB` (b): `{w, y, z}` vs `{v}`;
- `optC` (c): `{v, y, z}` vs `{w}`;
- `optD` (d): `{v, w, z}` vs `{y}`;
- `optE` (e): `{v, w, y}` vs `{z}`;
- `optF` (f): `{v, w}` vs `{y, z}`;
- `optG` (g): `{v, z}` vs `{w, y}`;
- `optH` (h): `{v, y}` vs `{w, z}`. -/
inductive CrossingPartition
  | optA
  | optB
  | optC
  | optD
  | optE
  | optF
  | optG
  | optH
  deriving DecidableEq, Repr

/-- Classifies how a vertex subset `S ⊆ V` partitions the four endpoints `(v, w, y, z)` of a
crossing `χ = {e_{vy}, e_{wz}}` up to complementing `S`. -/
@[expose]
def classifyCrossingPartition {V : Type*} [DecidableEq V] (v w y z : V) (S : Finset V) :
    CrossingPartition :=
  match decide (w ∈ S) == decide (v ∈ S),
        decide (y ∈ S) == decide (v ∈ S),
        decide (z ∈ S) == decide (v ∈ S) with
  | true,  true,  true  => .optA
  | false, false, false => .optB
  | false, true,  true  => .optC
  | true,  false, true  => .optD
  | true,  true,  false => .optE
  | true,  false, false => .optF
  | false, false, true  => .optG
  | false, true,  false => .optH

theorem classifyCrossingPartition_in_yz_iff {V : Type*} [DecidableEq V] (v w y z : V)
    (S : Finset V) :
    (classifyCrossingPartition v w y z S = .optA ∨
      classifyCrossingPartition v w y z S = .optB ∨
      classifyCrossingPartition v w y z S = .optC ∨
      classifyCrossingPartition v w y z S = .optF) ↔ (y ∈ S ↔ z ∈ S) := by
  unfold classifyCrossingPartition
  by_cases hv : v ∈ S <;> by_cases hw : w ∈ S <;> by_cases hy : y ∈ S <;> by_cases hz : z ∈ S <;>
    simp [hv, hw, hy, hz]

theorem classifyCrossingPartition_in_wy_iff {V : Type*} [DecidableEq V] (v w y z : V)
    (S : Finset V) :
    (classifyCrossingPartition v w y z S = .optA ∨
      classifyCrossingPartition v w y z S = .optB ∨
      classifyCrossingPartition v w y z S = .optE ∨
      classifyCrossingPartition v w y z S = .optG) ↔ (w ∈ S ↔ y ∈ S) := by
  unfold classifyCrossingPartition
  by_cases hv : v ∈ S <;> by_cases hw : w ∈ S <;> by_cases hy : y ∈ S <;> by_cases hz : z ∈ S <;>
    simp [hv, hw, hy, hz]

theorem classifyCrossingPartition_in_wz_iff {V : Type*} [DecidableEq V] (v w y z : V)
    (S : Finset V) :
    (classifyCrossingPartition v w y z S = .optA ∨
      classifyCrossingPartition v w y z S = .optB ∨
      classifyCrossingPartition v w y z S = .optD ∨
      classifyCrossingPartition v w y z S = .optH) ↔ (w ∈ S ↔ z ∈ S) := by
  unfold classifyCrossingPartition
  by_cases hv : v ∈ S <;> by_cases hw : w ∈ S <;> by_cases hy : y ∈ S <;> by_cases hz : z ∈ S <;>
    simp [hv, hw, hy, hz]

/-- Exhaustiveness of the three branch cases `(i) yz`, `(ii) wy`, `(iii) wz` over all 8 crossing
endpoint partitions. -/
theorem classifyCrossingPartition_cases {V : Type*} (w y z : V) (S : Finset V) :
    (w ∈ S ↔ y ∈ S) ∨ (y ∈ S ↔ z ∈ S) ∨ (w ∈ S ↔ z ∈ S) := by
  by_cases hw : w ∈ S <;> by_cases hy : y ∈ S <;> by_cases hz : z ∈ S <;> simp [hw, hy, hz]

/-! ### 3. Lemma 3: Cut Transfer from `G` to Modified Graphs -/

section Lemma3

variable {V R : Type*}

/-- **Lemma 3(i)** (`\label{lem:cut-transfer-from-G_contraction_yz}`): if `S` places the endpoints
of `χ = {e_{vy}, e_{wz}}` in partition (a), (b), (c), or (f) (i.e. `y ∈ S ↔ z ∈ S`), then
`S / yz` defines a cut in `G / yz` of equal value, and optimality in `G` transfers to `G / yz`
for arbitrary edge weights. -/
theorem lemma3_contraction_yz [AddCommMonoid R] [Preorder R] [Fintype V] [DecidableEq V]
    (G : WeightedGraph V R) (E : OnePlanarEmbedding G.graph) {v w y z : V}
    (hχ : s(s(v, y), s(w, z)) ∈ E.crossings) {S : Finset V}
    (hpart : classifyCrossingPartition v w y z S = .optA ∨
      classifyCrossingPartition v w y z S = .optB ∨
      classifyCrossingPartition v w y z S = .optC ∨
      classifyCrossingPartition v w y z S = .optF) :
    ∃ hyz : y ≠ z,
      (G.contract y z hyz).cutWeight (contractCut y z hyz S) = G.cutWeight S ∧
      (G.IsMaxCut S → (G.contract y z hyz).IsMaxCut (contractCut y z hyz S)) := by
  obtain ⟨e₁, e₂, heq, _, _, hdisj⟩ := isCrossingPair_iff.mp (E.valid.isCrossingPair hχ)
  have hyz : y ≠ z := by
    intro h
    subst h
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hdisj y ⟨Sym2.mem_mk_right v y, Sym2.mem_mk_right w y⟩
    · exact hdisj y ⟨Sym2.mem_mk_right w y, Sym2.mem_mk_right v y⟩
  have hsame : y ∈ S ↔ z ∈ S := (classifyCrossingPartition_in_yz_iff v w y z S).mp hpart
  have hval : (G.contract y z hyz).cutWeight (contractCut y z hyz S) = G.cutWeight S := by
    rw [← lemma2_contraction G hyz, splitCut_contractCut hyz hsame]
  refine ⟨hyz, hval, fun hmax ↦ WeightedGraph.isMaxCut_iff.mpr fun T ↦ ?_⟩
  rw [hval, ← lemma2_contraction G hyz T]
  exact hmax.le (splitCut y z hyz T)

/-- **Lemma 3(ii)** (`\label{lem:cut-transfer-from-G_contraction_wy}`): if `S` places the endpoints
of `χ = {e_{vy}, e_{wz}}` in partition (a), (b), (e), or (g) (i.e. `w ∈ S ↔ y ∈ S`), then
`S / wy` defines a cut in `G / wy` of equal value, and optimality in `G` transfers to `G / wy`
for arbitrary edge weights. -/
theorem lemma3_contraction_wy [AddCommMonoid R] [Preorder R] [Fintype V] [DecidableEq V]
    (G : WeightedGraph V R) (E : OnePlanarEmbedding G.graph) {v w y z : V}
    (hχ : s(s(v, y), s(w, z)) ∈ E.crossings) {S : Finset V}
    (hpart : classifyCrossingPartition v w y z S = .optA ∨
      classifyCrossingPartition v w y z S = .optB ∨
      classifyCrossingPartition v w y z S = .optE ∨
      classifyCrossingPartition v w y z S = .optG) :
    ∃ hwy : w ≠ y,
      (G.contract w y hwy).cutWeight (contractCut w y hwy S) = G.cutWeight S ∧
      (G.IsMaxCut S → (G.contract w y hwy).IsMaxCut (contractCut w y hwy S)) := by
  obtain ⟨e₁, e₂, heq, _, _, hdisj⟩ := isCrossingPair_iff.mp (E.valid.isCrossingPair hχ)
  have hwy : w ≠ y := by
    intro h
    subst h
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hdisj w ⟨Sym2.mem_mk_right v w, Sym2.mem_mk_left w z⟩
    · exact hdisj w ⟨Sym2.mem_mk_left w z, Sym2.mem_mk_right v w⟩
  have hsame : w ∈ S ↔ y ∈ S := (classifyCrossingPartition_in_wy_iff v w y z S).mp hpart
  have hval : (G.contract w y hwy).cutWeight (contractCut w y hwy S) = G.cutWeight S := by
    rw [← lemma2_contraction G hwy, splitCut_contractCut hwy hsame]
  refine ⟨hwy, hval, fun hmax ↦ WeightedGraph.isMaxCut_iff.mpr fun T ↦ ?_⟩
  rw [hval, ← lemma2_contraction G hwy T]
  exact hmax.le (splitCut w y hwy T)

/-- **Lemma 3(iii) (cut value equality, arbitrary weights)**
(`\label{lem:cut-transfer-from-G_removal_wz}`): if `S` places the endpoints of
`χ = {e_{vy}, e_{wz}}` in partition (a), (b), (d), or (h) (i.e. `w ∈ S ↔ z ∈ S`), then `S`
defines a cut of the exact same value in `G - e_{wz}`. -/
theorem lemma3_removal_wz_value [AddCommMonoid R] [Fintype V] [DecidableEq V]
    (G : WeightedGraph V R) {v w y z : V} {S : Finset V}
    (hpart : classifyCrossingPartition v w y z S = .optA ∨
      classifyCrossingPartition v w y z S = .optB ∨
      classifyCrossingPartition v w y z S = .optD ∨
      classifyCrossingPartition v w y z S = .optH) :
    (G.deleteEdge w z).cutWeight S = G.cutWeight S :=
  lemma2_removal G ((classifyCrossingPartition_in_wz_iff v w y z S).mp hpart)

/-- **Lemma 3(iii) (sharp repaired optimality transfer)**
(`\label{lem:cut-transfer-from-G_removal_wz}`): under the sharp nonnegativity hypothesis
`0 ≤ G.weight w z` on the deleted crossing edge, if `S` places the endpoints of `χ` in partition
(a), (b), (d), or (h) and `S` is a maximum cut in `G`, then `S` is also a maximum cut in
`G - e_{wz}`. -/
theorem lemma3_removal_wz [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    [Fintype V] [DecidableEq V] (G : WeightedGraph V R) {v w y z : V}
    (hwz : 0 ≤ G.weight w z) {S : Finset V}
    (hpart : classifyCrossingPartition v w y z S = .optA ∨
      classifyCrossingPartition v w y z S = .optB ∨
      classifyCrossingPartition v w y z S = .optD ∨
      classifyCrossingPartition v w y z S = .optH) :
    (G.deleteEdge w z).cutWeight S = G.cutWeight S ∧
      (G.IsMaxCut S → (G.deleteEdge w z).IsMaxCut S) := by
  have hval := lemma3_removal_wz_value G hpart
  refine ⟨hval, fun hmax ↦ WeightedGraph.isMaxCut_iff.mpr fun T ↦ ?_⟩
  rw [hval]
  exact (deleteEdge_cutWeight_le G hwz T).trans (hmax.le T)

end Lemma3

/-! ### 4. Compiling Counterexample to Unrepaired Signed Lemma 3(iii) -/

section SignedCounterexample

/-- Concrete `ℤ`-weighted `K₄` on `Fin 4` (`0 = v`, `1 = w`, `2 = y`, `3 = z`) with crossing
`χ = {{0, 2}, {1, 3}}` and weights `c(0,1) = c(1,2) = 10`, `c(0,2) = 1`,
`c(0,3) = c(2,3) = -5`, `c(1,3) = -100`. -/
@[expose]
def signedCounterexampleK4 : WeightedGraph (Fin 4) ℤ where
  graph := completeGraph (Fin 4)
  weight u v :=
    if u = v then 0
    else if s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) then 10
    else if s(u, v) = s(0, 2) then 1
    else if s(u, v) = s(0, 3) ∨ s(u, v) = s(2, 3) then -5
    else -100
  weight_symm u v := by
    fin_cases u <;> fin_cases v <;> decide
  weight_eq_zero_of_not_adj u v h := by
    fin_cases u <;> fin_cases v <;> simp at h ⊢

/-- Concrete `ℤ`-weighted 6-vertex 1-planar graph (`0 = v, 1 = w, 2 = y, 3 = z, 4 = a, 5 = b`)
where ONLY the crossing edge `{1, 3}` has negative weight (`-100`) and every other edge has
strictly positive weight (`c(0,1)=c(1,2)=c(2,3)=c(3,0)=5`, `c(0,2)=1`,
`c(1,4)=c(4,5)=c(5,3)=10`). -/
@[expose]
def signedCounterexamplePosExceptOne : WeightedGraph (Fin 6) ℤ where
  graph := SimpleGraph.fromEdgeSet
    {s(0, 1), s(1, 2), s(2, 3), s(3, 0), s(0, 2), s(1, 3), s(1, 4), s(4, 5), s(5, 3)}
  weight u v :=
    if s(u, v) = s(0, 1) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(3, 0) then 5
    else if s(u, v) = s(0, 2) then 1
    else if s(u, v) = s(1, 3) then -100
    else if s(u, v) = s(1, 4) ∨ s(u, v) = s(4, 5) ∨ s(u, v) = s(5, 3) then 10
    else 0
  weight_symm u v := by
    fin_cases u <;> fin_cases v <;> decide
  weight_eq_zero_of_not_adj u v h := by
    fin_cases u <;> fin_cases v <;> simp [SimpleGraph.fromEdgeSet] at h ⊢

/-- The underlying simple graph of `signedCounterexamplePosExceptOne`. -/
theorem signedCounterexamplePosExceptOne_graph :
    signedCounterexamplePosExceptOne.graph = SimpleGraph.fromEdgeSet
      {s(0, 1), s(1, 2), s(2, 3), s(3, 0), s(0, 2), s(1, 3), s(1, 4), s(4, 5), s(5, 3)} :=
  rfl

/-- In `signedCounterexampleK4`, `S = {0, 2}` lies in partition `(h)` (`optH`) and is a maximum
cut of value `10`, yet `S` is NOT a maximum cut of `G - e_{13}` because `{1}` achieves `20 > 10`. -/
theorem not_lemma3_removal_wz_signed_k4 :
    let G := signedCounterexampleK4
    let S : Finset (Fin 4) := {0, 2}
    classifyCrossingPartition (0 : Fin 4) 1 2 3 S = .optH ∧
      G.cutWeight S = 10 ∧
      G.IsMaxCut S ∧
      (G.deleteEdge 1 3).cutWeight ({1} : Finset (Fin 4)) = 20 ∧
      ¬ (G.deleteEdge 1 3).IsMaxCut S := by
  refine ⟨by decide, by decide, ?_, by decide, ?_⟩
  · rw [WeightedGraph.isMaxCut_iff]
    intro T
    have hfin : ∀ U : Finset (Fin 4),
        signedCounterexampleK4.cutWeight U ≤ signedCounterexampleK4.cutWeight {0, 2} := by
      decide
    exact hfin T
  · intro hmax
    have hle := hmax.le ({1} : Finset (Fin 4))
    have h1 : (signedCounterexampleK4.deleteEdge 1 3).cutWeight ({1} : Finset (Fin 4)) = 20 := by
      decide
    have h2 : (signedCounterexampleK4.deleteEdge 1 3).cutWeight ({0, 2} : Finset (Fin 4)) = 10 := by
      decide
    omega

/-- Even when ONLY the deleted crossing edge `{1, 3}` has negative weight (`-100`) and all other
edges have strictly positive weights, `S = {0, 2, 4}` is a maximum cut in partition `(h)` (value
`40`) of `signedCounterexamplePosExceptOne`, yet `{0, 1, 5}` achieves `41 > 40` in `G - e_{13}`. -/
theorem not_lemma3_removal_wz_signed_single_neg :
    let G := signedCounterexamplePosExceptOne
    let S : Finset (Fin 6) := {0, 2, 4}
    (∀ u v : Fin 6, s(u, v) ≠ s(1, 3) → 0 ≤ G.weight u v) ∧
      classifyCrossingPartition (0 : Fin 6) 1 2 3 S = .optH ∧
      G.cutWeight S = 40 ∧
      G.IsMaxCut S ∧
      (G.deleteEdge 1 3).cutWeight ({0, 1, 5} : Finset (Fin 6)) = 41 ∧
      ¬ (G.deleteEdge 1 3).IsMaxCut S := by
  refine ⟨by decide, by decide, by decide, ?_, by decide, ?_⟩
  · rw [WeightedGraph.isMaxCut_iff]
    intro T
    have hfin : ∀ U : Finset (Fin 6),
        signedCounterexamplePosExceptOne.cutWeight U ≤
          signedCounterexamplePosExceptOne.cutWeight {0, 2, 4} := by
      decide
    exact hfin T
  · intro hmax
    have hle := hmax.le ({0, 1, 5} : Finset (Fin 6))
    have h1 : (signedCounterexamplePosExceptOne.deleteEdge 1 3).cutWeight
        ({0, 1, 5} : Finset (Fin 6)) = 41 := by decide
    have h2 : (signedCounterexamplePosExceptOne.deleteEdge 1 3).cutWeight
        ({0, 2, 4} : Finset (Fin 6)) = 40 := by decide
    omega

end SignedCounterexample

end Papers.arxiv_1803_10983
