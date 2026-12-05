module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shu-Li Zhao, Rong-Xia Hao, "The $g$-good
   neighbour diagnosability of hierarchical cubic networks", arXiv:1812.00004 (v1),
   https://arxiv.org/abs/1812.00004v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Hierarchical Cubic Networks and Structural Extremal Bounds

This module formalizes the $n$-dimensional hierarchical cubic network $\mathrm{HCN}_n$ on
$(\mathrm{Fin}\,n \to \mathrm{Bool}) \times (\mathrm{Fin}\,n \to \mathrm{Bool})$ and its structural,
degree, matching, triangle-freeness, minimum-degree subgraph size, and common-neighbor properties
for `arXiv:1812.00004v1`:

1. **Bitwise complement and outside neighbors**: `bitCompl` on `Fin n → Bool`, `hcnOutsideNeighbor`
   on `(Fin n → Bool) × (Fin n → Bool)`, the hierarchical cubic network `hcnGraph n`, vertex count
   `2 ^ (2 * n)`, `(n + 1)`-regularity for `1 ≤ n`, connectedness, cluster $n$-cubes
   `hcnClusterSet` / `hcnClusterFinset` / `hcnClusterIso`, and the crossing subgraph
   `hcnCrossingSubgraph`.
2. **Crossing edges and perfect matching**: uniqueness of the outside neighbor of every vertex,
   exact classification and cardinality (`2` when complementary, `1` otherwise) of the crossing
   edges `hcnClusterCrossingEdges` between two distinct clusters, and `IsPerfectMatching` for
   `hcnCrossingSubgraph`.
3. **Minimum-degree vertex-count lower bounds and triangle-freeness**: inductive proof of the
   $2^g$ vertex-count lower bound for subsets and subgraphs of minimum degree at least $g$ in
   $Q_n$, `CliqueFree 3` for `hcnGraph n`, and the $2^g$ vertex-count lower bound for subsets and
   subgraphs of minimum degree at least $g$ ($1 \le g$) in $\mathrm{HCN}_n$.
4. **Common-neighbor classification**: exact count of common neighbors (`2` whenever nonempty) in
   $Q_n$ and exact three-case formula (`2` within a cluster when nonempty, `1` across distinct
   clusters when nonempty, `0` otherwise) in $\mathrm{HCN}_n$ for $2 \le n$.

## Main declarations

* `Papers.arxiv_1812_00004.bitCompl`, `Papers.arxiv_1812_00004.hcnOutsideNeighbor`,
  `Papers.arxiv_1812_00004.hcnGraph`, `Papers.arxiv_1812_00004.degree_hcnGraph`,
  `Papers.arxiv_1812_00004.isRegularOfDegree_hcnGraph`,
  `Papers.arxiv_1812_00004.connected_hcnGraph`.
* `Papers.arxiv_1812_00004.hcnClusterSet`, `Papers.arxiv_1812_00004.hcnClusterFinset`,
  `Papers.arxiv_1812_00004.hcnClusterIso`, `Papers.arxiv_1812_00004.hcnCrossingSubgraph`,
  `Papers.arxiv_1812_00004.hcnClusterCrossingEdges`.
* `Papers.arxiv_1812_00004.outside_neighbors_eq_singleton`,
  `Papers.arxiv_1812_00004.existsUnique_outside_neighbor_hcnGraph`,
  `Papers.arxiv_1812_00004.ncard_outside_neighbors_hcnGraph`,
  `Papers.arxiv_1812_00004.ncard_hcnClusterCrossingEdges`,
  `Papers.arxiv_1812_00004.isPerfectMatching_hcnCrossingSubgraph`.
* `Papers.arxiv_1812_00004.two_pow_le_ncard_of_degree_hypercubeGraph`,
  `Papers.arxiv_1812_00004.two_pow_le_card_of_minDegree_subgraph_hypercubeGraph`,
  `Papers.arxiv_1812_00004.cliqueFree_three_hcnGraph`,
  `Papers.arxiv_1812_00004.two_pow_le_ncard_of_degree_hcnGraph`,
  `Papers.arxiv_1812_00004.two_pow_le_card_of_minDegree_subgraph_hcnGraph`.
* `Papers.arxiv_1812_00004.ncard_commonNeighbors_hypercubeGraph_eq_two`,
  `Papers.arxiv_1812_00004.ncard_commonNeighbors_hcnGraph`,
  `Papers.arxiv_1812_00004.ncard_commonNeighbors_hcnGraph_le_two`.

## Source correspondence

* `diagnosability.tex`:
  * Section 2,  (lines 101–113): `bitCompl`, `hcnOutsideNeighbor`, `hcnGraph`,
    `degree_hcnGraph`, `isRegularOfDegree_hcnGraph`, `connected_hcnGraph`, `hcnClusterSet`,
    `hcnClusterFinset`, `hcnClusterIso`, `hcnCrossingSubgraph`.
  * Section 3,  (lines 130–137): `outside_neighbors_eq_singleton`,
    `existsUnique_outside_neighbor_hcnGraph`, `ncard_outside_neighbors_hcnGraph`,
    `hcnClusterCrossingEdges`, `hcnClusterCrossingEdges_of_eq_bitCompl`,
    `hcnClusterCrossingEdges_of_ne_bitCompl`, `ncard_hcnClusterCrossingEdges`,
    `ncard_hcnClusterCrossingEdges_eq_two_iff`, `ncard_hcnClusterCrossingEdges_eq_one_iff`,
    `isPerfectMatching_hcnCrossingSubgraph`.
  * Section 3,  (line 141): `two_pow_le_ncard_of_degree_hypercubeGraph`,
    `two_pow_le_card_of_minDegree_subgraph_hypercubeGraph`.
  * Section 3,  (line 145): `cliqueFree_three_hcnGraph`.
  * Section 3,  (line 166): `two_pow_le_ncard_of_degree_hcnGraph`,
    `two_pow_le_card_of_minDegree_subgraph_hcnGraph`.
  * Section 3,  (line 189): `ncard_commonNeighbors_hypercubeGraph_eq_two`.
  * Section 3,  (line 195): `ncard_commonNeighbors_hcnGraph`,
    `ncard_commonNeighbors_hcnGraph_le_two`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_1812_00004

/-! ### Bitwise complement, outside neighbor, and the hierarchical cubic network -/

/-- Bitwise Boolean complement $\overline{x}$ of an $n$-bit string `x : Fin n → Bool`. -/
def bitCompl {n : ℕ} (x : Fin n → Bool) : Fin n → Bool :=
  fun i ↦ !x i

/-- Definitional unfolding of `bitCompl`. -/
theorem bitCompl_def {n : ℕ} (x : Fin n → Bool) :
    bitCompl x = fun i ↦ !x i :=
  rfl

/-- Coordinatewise evaluation of `bitCompl`. -/
@[simp, grind =]
theorem bitCompl_apply {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    bitCompl x i = !x i :=
  rfl

/-- Bitwise complement is self-inverse on `Fin n → Bool`. -/
@[simp]
theorem bitCompl_bitCompl {n : ℕ} (x : Fin n → Bool) :
    bitCompl (bitCompl x) = x := by
  ext i
  simp

/-- `bitCompl` is an involution on `Fin n → Bool`. -/
theorem bitCompl_involutive (n : ℕ) : Involutive (bitCompl (n := n)) :=
  bitCompl_bitCompl

/-- `bitCompl` is injective on `Fin n → Bool`. -/
theorem bitCompl_injective (n : ℕ) : Injective (bitCompl (n := n)) :=
  (bitCompl_involutive n).injective

/-- For `1 ≤ n`, no bitstring equals its bitwise complement. -/
theorem bitCompl_ne_self {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) :
    bitCompl x ≠ x := by
  intro h
  have h0 := congrFun h ⟨0, hn⟩
  simp at h0

/-- The Hamming distance between any `n`-bit string `x` and `bitCompl x` is `n`. -/
theorem hammingDist_bitCompl {n : ℕ} (x : Fin n → Bool) :
    hammingDist x (bitCompl x) = n := by
  have hfilter : (Finset.univ.filter fun i : Fin n ↦ x i ≠ bitCompl x i) = Finset.univ := by
    ext i
    simp
  rw [hammingDist, hfilter, Finset.card_univ, Fintype.card_fin]

/-- For `2 ≤ n`, a bitstring `x` and its bitwise complement `bitCompl x` are not adjacent in the
hypercube $Q_n$. -/
theorem not_adj_hypercubeGraph_bitCompl {n : ℕ} (hn : 2 ≤ n) (x : Fin n → Bool) :
    ¬ (SimpleGraph.hypercubeGraph n).Adj x (bitCompl x) := by
  rw [SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one, hammingDist_bitCompl]
  omega

/-- The outside neighbor of a vertex `u = (x, y)` in $\mathrm{HCN}_n$: `(bitCompl x, bitCompl y)`
if `x = y`, and `(y, x)` if `x ≠ y`. -/
def hcnOutsideNeighbor {n : ℕ} (u : (Fin n → Bool) × (Fin n → Bool)) :
    (Fin n → Bool) × (Fin n → Bool) :=
  if u.1 = u.2 then (bitCompl u.1, bitCompl u.2) else (u.2, u.1)

/-- Definitional unfolding of `hcnOutsideNeighbor`. -/
theorem hcnOutsideNeighbor_def {n : ℕ} (u : (Fin n → Bool) × (Fin n → Bool)) :
    hcnOutsideNeighbor u = if u.1 = u.2 then (bitCompl u.1, bitCompl u.2) else (u.2, u.1) :=
  rfl

/-- On a diagonal vertex (`u.1 = u.2`), `hcnOutsideNeighbor` complements both coordinates. -/
theorem hcnOutsideNeighbor_of_eq {n : ℕ} {u : (Fin n → Bool) × (Fin n → Bool)} (h : u.1 = u.2) :
    hcnOutsideNeighbor u = (bitCompl u.1, bitCompl u.2) := by
  simp [hcnOutsideNeighbor, h]

/-- On an off-diagonal vertex (`u.1 ≠ u.2`), `hcnOutsideNeighbor` swaps the two coordinates. -/
theorem hcnOutsideNeighbor_of_ne {n : ℕ} {u : (Fin n → Bool) × (Fin n → Bool)} (h : u.1 ≠ u.2) :
    hcnOutsideNeighbor u = (u.2, u.1) := by
  simp [hcnOutsideNeighbor, h]

/-- `hcnOutsideNeighbor` is self-inverse for every `n : ℕ`. -/
@[simp]
theorem hcnOutsideNeighbor_hcnOutsideNeighbor {n : ℕ}
    (u : (Fin n → Bool) × (Fin n → Bool)) :
    hcnOutsideNeighbor (hcnOutsideNeighbor u) = u := by
  rcases u with ⟨x, y⟩
  by_cases hxy : x = y
  · subst hxy
    simp [hcnOutsideNeighbor]
  · have hyx : y ≠ x := Ne.symm hxy
    simp [hcnOutsideNeighbor, hxy, hyx]

/-- `hcnOutsideNeighbor` is an involution on `(Fin n → Bool) × (Fin n → Bool)`. -/
theorem hcnOutsideNeighbor_involutive (n : ℕ) :
    Involutive (hcnOutsideNeighbor (n := n)) :=
  hcnOutsideNeighbor_hcnOutsideNeighbor

/-- For `1 ≤ n`, `hcnOutsideNeighbor u` always lies in a cluster distinct from `u.1`. -/
theorem hcnOutsideNeighbor_fst_ne {n : ℕ} (hn : 1 ≤ n)
    (u : (Fin n → Bool) × (Fin n → Bool)) :
    (hcnOutsideNeighbor u).1 ≠ u.1 := by
  rcases u with ⟨x, y⟩
  by_cases hxy : x = y
  · subst hxy
    simpa [hcnOutsideNeighbor] using bitCompl_ne_self hn x
  · simpa [hcnOutsideNeighbor, hxy] using Ne.symm hxy

/-- For `1 ≤ n`, `hcnOutsideNeighbor u` is distinct from `u`. -/
theorem hcnOutsideNeighbor_ne_self {n : ℕ} (hn : 1 ≤ n)
    (u : (Fin n → Bool) × (Fin n → Bool)) :
    hcnOutsideNeighbor u ≠ u :=
  fun h ↦ hcnOutsideNeighbor_fst_ne hn u (congrArg Prod.fst h)

/-- The $n$-dimensional hierarchical cubic network $\mathrm{HCN}_n$ on vertex type
`(Fin n → Bool) × (Fin n → Bool)`, combining $2^n$ cluster hypercubes $x Q_n$ with crossing edges
linking each vertex `u` to `hcnOutsideNeighbor u` (when distinct). -/
def hcnGraph (n : ℕ) : SimpleGraph ((Fin n → Bool) × (Fin n → Bool)) where
  Adj u v :=
    (u.1 = v.1 ∧ (SimpleGraph.hypercubeGraph n).Adj u.2 v.2) ∨
      (u ≠ v ∧ v = hcnOutsideNeighbor u)
  symm := by
    refine ⟨fun u v h ↦ ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨hne, rfl⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨hne.symm, (hcnOutsideNeighbor_hcnOutsideNeighbor u).symm⟩
  loopless := by
    refine ⟨fun u h ↦ ?_⟩
    rcases h with ⟨_, h2⟩ | ⟨hne, _⟩
    · exact (SimpleGraph.hypercubeGraph n).loopless.irrefl u.2 h2
    · exact hne rfl

/-- Decidable adjacency instance for `hcnGraph n`. -/
instance instDecidableRelHcnGraphAdj (n : ℕ) : DecidableRel (hcnGraph n).Adj :=
  fun u v ↦
    inferInstanceAs <|
      Decidable
        ((u.1 = v.1 ∧ (SimpleGraph.hypercubeGraph n).Adj u.2 v.2) ∨
          (u ≠ v ∧ v = hcnOutsideNeighbor u))

/-- Definitional expansion of `hcnGraph n`. -/
theorem hcnGraph_def (n : ℕ) :
    hcnGraph n =
      { Adj := fun u v ↦
          (u.1 = v.1 ∧ (SimpleGraph.hypercubeGraph n).Adj u.2 v.2) ∨
            (u ≠ v ∧ v = hcnOutsideNeighbor u)
        symm := (hcnGraph n).symm
        loopless := (hcnGraph n).loopless } :=
  rfl

/-- Adjacency characterization in `hcnGraph n`. -/
@[simp, grind =]
theorem hcnGraph_adj {n : ℕ} {u v : (Fin n → Bool) × (Fin n → Bool)} :
    (hcnGraph n).Adj u v ↔
      (u.1 = v.1 ∧ (SimpleGraph.hypercubeGraph n).Adj u.2 v.2) ∨
        (u ≠ v ∧ v = hcnOutsideNeighbor u) :=
  Iff.rfl

/-- For `1 ≤ n`, adjacency in `hcnGraph n` holds if and only if `u` and `v` lie in the same cluster
and are hypercube-adjacent in their second coordinates, or `v = hcnOutsideNeighbor u`. -/
theorem hcnGraph_adj_iff_of_one_le {n : ℕ} (hn : 1 ≤ n)
    {u v : (Fin n → Bool) × (Fin n → Bool)} :
    (hcnGraph n).Adj u v ↔
      (u.1 = v.1 ∧ (SimpleGraph.hypercubeGraph n).Adj u.2 v.2) ∨
        v = hcnOutsideNeighbor u := by
  rw [hcnGraph_adj]
  refine or_congr_right ⟨And.right, fun hv ↦ ⟨?_, hv⟩⟩
  rw [hv]
  exact (hcnOutsideNeighbor_ne_self hn u).symm

/-- Every vertex `u` is adjacent to `hcnOutsideNeighbor u` in `hcnGraph n` for `1 ≤ n`. -/
theorem adj_hcnOutsideNeighbor {n : ℕ} (hn : 1 ≤ n)
    (u : (Fin n → Bool) × (Fin n → Bool)) :
    (hcnGraph n).Adj u (hcnOutsideNeighbor u) :=
  (hcnGraph_adj_iff_of_one_le hn).mpr (Or.inr rfl)

/-- Within the same cluster (`u.1 = v.1`), adjacency in `hcnGraph n` reduces to hypercube adjacency
in the second coordinate (valid for all `n : ℕ`). -/
theorem hcnGraph_adj_iff_of_fst_eq {n : ℕ} {u v : (Fin n → Bool) × (Fin n → Bool)}
    (h : u.1 = v.1) :
    (hcnGraph n).Adj u v ↔ (SimpleGraph.hypercubeGraph n).Adj u.2 v.2 := by
  rw [hcnGraph_adj]
  refine ⟨fun hadj ↦ ?_, fun hadj ↦ Or.inl ⟨h, hadj⟩⟩
  rcases hadj with ⟨_, h2⟩ | ⟨hne, hv⟩
  · exact h2
  · rcases n with _ | m
    · exact (hne (Subsingleton.elim u v)).elim
    · have hfst := hcnOutsideNeighbor_fst_ne (Nat.succ_pos m) u
      rw [← hv] at hfst
      exact (hfst h.symm).elim

/-- Across distinct clusters (`u.1 ≠ v.1`) with `1 ≤ n`, adjacency in `hcnGraph n` holds if and
only if `v = hcnOutsideNeighbor u`. -/
theorem hcnGraph_adj_iff_of_fst_ne {n : ℕ} (hn : 1 ≤ n)
    {u v : (Fin n → Bool) × (Fin n → Bool)} (h : u.1 ≠ v.1) :
    (hcnGraph n).Adj u v ↔ v = hcnOutsideNeighbor u := by
  rw [hcnGraph_adj_iff_of_one_le hn]
  exact ⟨fun hadj ↦ hadj.resolve_left fun ⟨heq, _⟩ ↦ h heq, Or.inr⟩

/-- Across distinct clusters (`u.1 ≠ v.1`) for arbitrary `n`, adjacency in `hcnGraph n` implies
`v = hcnOutsideNeighbor u`. -/
theorem eq_hcnOutsideNeighbor_of_adj_of_fst_ne {n : ℕ}
    {u v : (Fin n → Bool) × (Fin n → Bool)} (hadj : (hcnGraph n).Adj u v) (h : u.1 ≠ v.1) :
    v = hcnOutsideNeighbor u := by
  rcases hadj with ⟨heq, _⟩ | ⟨_, hv⟩
  · exact (h heq).elim
  · exact hv

/-- For `n = 0`, `hcnGraph 0` is the edgeless graph on a single vertex. -/
@[simp]
theorem hcnGraph_zero_eq_bot : hcnGraph 0 = ⊥ := by
  rw [SimpleGraph.eq_bot_iff_forall_not_adj]
  intro u v hadj
  exact hadj.ne (Subsingleton.elim u v)

private lemma card_hcnVertex (n : ℕ) :
    Fintype.card ((Fin n → Bool) × (Fin n → Bool)) = 2 ^ (2 * n) := by
  simp [Fintype.card_prod, two_mul, pow_add]

private lemma ncard_univ_hcnVertex (n : ℕ) :
    (Set.univ : Set ((Fin n → Bool) × (Fin n → Bool))).ncard = 2 ^ (2 * n) := by
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, card_hcnVertex]

/-- For `1 ≤ n`, the neighbor finset of `u` in `hcnGraph n` is obtained by inserting
`hcnOutsideNeighbor u` into the image of the hypercube neighbor finset of `u.2` inside cluster
`u.1`. -/
theorem neighborFinset_hcnGraph {n : ℕ} (hn : 1 ≤ n)
    (u : (Fin n → Bool) × (Fin n → Bool)) :
    (hcnGraph n).neighborFinset u =
      insert (hcnOutsideNeighbor u)
        (((SimpleGraph.hypercubeGraph n).neighborFinset u.2).image fun y ↦ (u.1, y)) := by
  ext v
  simp only [SimpleGraph.mem_neighborFinset, hcnGraph_adj_iff_of_one_le hn, Finset.mem_insert,
    Finset.mem_image]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨h1, h2⟩ | hv
    · exact Or.inr ⟨v.2, h2, Prod.ext h1 rfl⟩
    · exact Or.inl hv
  · rcases h with rfl | ⟨y, hy, rfl⟩
    · exact Or.inr rfl
    · exact Or.inl ⟨rfl, hy⟩

/-- Every vertex in `hcnGraph n` (`1 ≤ n`) has degree `n + 1`. -/
@[simp]
theorem degree_hcnGraph {n : ℕ} (hn : 1 ≤ n)
    (u : (Fin n → Bool) × (Fin n → Bool)) :
    (hcnGraph n).degree u = n + 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_hcnGraph hn u]
  have hnotmem : hcnOutsideNeighbor u ∉
      (((SimpleGraph.hypercubeGraph n).neighborFinset u.2).image fun y ↦ (u.1, y)) := by
    simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, not_exists, not_and]
    intro y _ hEq
    have hfst : (hcnOutsideNeighbor u).1 = u.1 := (congrArg Prod.fst hEq).symm
    exact hcnOutsideNeighbor_fst_ne hn u hfst
  have hinj : Injective (fun y : Fin n → Bool ↦ (u.1, y)) := fun _ _ h ↦ (Prod.mk.inj h).2
  rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective _ hinj,
    SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.degree_hypercubeGraph, Nat.add_comm]

/-- For `1 ≤ n`, the hierarchical cubic network `hcnGraph n` is `(n + 1)`-regular. -/
theorem isRegularOfDegree_hcnGraph {n : ℕ} (hn : 1 ≤ n) :
    (hcnGraph n).IsRegularOfDegree (n + 1) :=
  degree_hcnGraph hn

/-- Within any cluster `x`, vertices `(x, y₁)` and `(x, y₂)` are reachable from one another in
`hcnGraph n`. -/
private lemma reachable_hcnGraph_same_cluster (n : ℕ) (x y₁ y₂ : Fin n → Bool) :
    (hcnGraph n).Reachable (x, y₁) (x, y₂) := by
  let f : SimpleGraph.hypercubeGraph n →g hcnGraph n :=
    { toFun := fun y ↦ (x, y)
      map_rel' := fun {_ _} hadj ↦ Or.inl ⟨rfl, hadj⟩ }
  exact ((SimpleGraph.connected_hypercubeGraph n).preconnected y₁ y₂).map f

/-- For every `n : ℕ`, the hierarchical cubic network `hcnGraph n` is connected. -/
theorem connected_hcnGraph (n : ℕ) : (hcnGraph n).Connected := by
  rcases n with _ | m
  · exact ⟨fun u v ↦ Subsingleton.elim u v ▸ SimpleGraph.Reachable.refl u⟩
  · have hn : 1 ≤ m + 1 := Nat.succ_pos m
    refine ⟨fun u v ↦ ?_⟩
    rcases u with ⟨x₁, y₁⟩
    rcases v with ⟨x₂, y₂⟩
    by_cases hx : x₁ = x₂
    · subst hx
      exact reachable_hcnGraph_same_cluster (m + 1) x₁ y₁ y₂
    · have hstep₁ : (hcnGraph (m + 1)).Reachable (x₁, y₁) (x₁, x₂) :=
        reachable_hcnGraph_same_cluster (m + 1) x₁ y₁ x₂
      have hcross : (hcnGraph (m + 1)).Adj (x₁, x₂) (x₂, x₁) := by
        rw [hcnGraph_adj_iff_of_one_le hn]
        exact Or.inr (hcnOutsideNeighbor_of_ne (u := (x₁, x₂)) hx).symm
      have hstep₂ : (hcnGraph (m + 1)).Reachable (x₂, x₁) (x₂, y₂) :=
        reachable_hcnGraph_same_cluster (m + 1) x₂ x₁ y₂
      exact hstep₁.trans (hcross.reachable.trans hstep₂)

/-! ### Cluster hypercubes and crossing subgraph -/

/-- The vertex set `{u | u.1 = x}` of the cluster $n$-cube $x Q_n$ in `hcnGraph n`. -/
def hcnClusterSet (n : ℕ) (x : Fin n → Bool) : Set ((Fin n → Bool) × (Fin n → Bool)) :=
  {u | u.1 = x}

/-- Membership characterization for `hcnClusterSet`. -/
@[simp, grind =]
theorem mem_hcnClusterSet {n : ℕ} {x : Fin n → Bool} {u : (Fin n → Bool) × (Fin n → Bool)} :
    u ∈ hcnClusterSet n x ↔ u.1 = x :=
  Iff.rfl

/-- The finset of vertices of the cluster $n$-cube $x Q_n$ in `hcnGraph n`. -/
def hcnClusterFinset (n : ℕ) (x : Fin n → Bool) : Finset ((Fin n → Bool) × (Fin n → Bool)) :=
  Finset.univ.image fun y ↦ (x, y)

/-- Membership characterization for `hcnClusterFinset`. -/
@[simp, grind =]
theorem mem_hcnClusterFinset {n : ℕ} {x : Fin n → Bool} {u : (Fin n → Bool) × (Fin n → Bool)} :
    u ∈ hcnClusterFinset n x ↔ u.1 = x := by
  simp only [hcnClusterFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, h⟩ ↦ congrArg Prod.fst h.symm, fun h ↦ ⟨u.2, Prod.ext h.symm rfl⟩⟩

/-- Coercion from `hcnClusterFinset n x` to `Set` equals `hcnClusterSet n x`. -/
@[simp]
theorem coe_hcnClusterFinset (n : ℕ) (x : Fin n → Bool) :
    (hcnClusterFinset n x : Set ((Fin n → Bool) × (Fin n → Bool))) = hcnClusterSet n x := by
  ext u
  simp

/-- Every cluster finset `hcnClusterFinset n x` has cardinality $2^n$. -/
@[simp]
theorem card_hcnClusterFinset (n : ℕ) (x : Fin n → Bool) :
    #(hcnClusterFinset n x) = 2 ^ n := by
  have hinj : Injective (fun y : Fin n → Bool ↦ (x, y)) := fun _ _ h ↦ (Prod.mk.inj h).2
  rw [hcnClusterFinset, Finset.card_image_of_injective _ hinj]
  simp

/-- Canonical graph isomorphism `(hcnGraph n).induce (hcnClusterSet n x) ≃g hypercubeGraph n`
identifying the induced subgraph on cluster `x` with $Q_n$ via projection to the second
coordinate. -/
def hcnClusterIso (n : ℕ) (x : Fin n → Bool) :
    (hcnGraph n).induce (hcnClusterSet n x) ≃g SimpleGraph.hypercubeGraph n where
  toFun u := u.1.2
  invFun y := ⟨(x, y), rfl⟩
  left_inv := by
    rintro ⟨⟨_, _⟩, h⟩
    exact Subtype.ext (Prod.ext h.symm rfl)
  right_inv := by
    intro _
    rfl
  map_rel_iff' := by
    intro u v
    change (SimpleGraph.hypercubeGraph n).Adj u.1.2 v.1.2 ↔ (hcnGraph n).Adj u.1 v.1
    exact (hcnGraph_adj_iff_of_fst_eq (u.2.trans v.2.symm)).symm

/-- Evaluation of `hcnClusterIso` on a cluster vertex. -/
@[simp, grind =]
theorem hcnClusterIso_apply (n : ℕ) (x : Fin n → Bool)
    (u : hcnClusterSet n x) :
    hcnClusterIso n x u = u.1.2 :=
  rfl

/-- Evaluation of `(hcnClusterIso n x).symm` on `y : Fin n → Bool`. -/
@[simp, grind =]
theorem hcnClusterIso_symm_apply (n : ℕ) (x y : Fin n → Bool) :
    (hcnClusterIso n x).symm y = ⟨(x, y), rfl⟩ :=
  rfl

/-- The spanning subgraph of `hcnGraph n` consisting of all crossing edges
`{u, hcnOutsideNeighbor u}` with `u ≠ hcnOutsideNeighbor u`. -/
def hcnCrossingSubgraph (n : ℕ) : (hcnGraph n).Subgraph where
  verts := Set.univ
  Adj u v := u ≠ v ∧ v = hcnOutsideNeighbor u
  adj_sub := by
    intro _ _ h
    exact Or.inr h
  edge_vert := by
    intro _ _ _
    exact Set.mem_univ _
  symm := by
    refine ⟨fun u _ ⟨hne, hv⟩ ↦ ?_⟩
    exact ⟨hne.symm, hv ▸ (hcnOutsideNeighbor_hcnOutsideNeighbor u).symm⟩

/-- Vertex set of `hcnCrossingSubgraph n`. -/
@[simp]
theorem hcnCrossingSubgraph_verts (n : ℕ) :
    (hcnCrossingSubgraph n).verts = Set.univ :=
  rfl

/-- Adjacency characterization of `hcnCrossingSubgraph n`. -/
@[simp, grind =]
theorem hcnCrossingSubgraph_adj {n : ℕ} {u v : (Fin n → Bool) × (Fin n → Bool)} :
    (hcnCrossingSubgraph n).Adj u v ↔ u ≠ v ∧ v = hcnOutsideNeighbor u :=
  Iff.rfl

/-- For `1 ≤ n`, adjacency in `hcnCrossingSubgraph n` holds if and only if
`v = hcnOutsideNeighbor u`. -/
theorem hcnCrossingSubgraph_adj_iff_of_one_le {n : ℕ} (hn : 1 ≤ n)
    {u v : (Fin n → Bool) × (Fin n → Bool)} :
    (hcnCrossingSubgraph n).Adj u v ↔ v = hcnOutsideNeighbor u :=
  ⟨And.right, fun hv ↦ ⟨hv ▸ (hcnOutsideNeighbor_ne_self hn u).symm, hv⟩⟩

/-! ### Outside neighbors, cluster crossing edges, and perfect matching -/

/-- For `1 ≤ n`, the set of outside neighbors of `u` in `hcnGraph n` is the singleton
`{hcnOutsideNeighbor u}`. -/
theorem outside_neighbors_eq_singleton {n : ℕ} (hn : 1 ≤ n)
    (u : (Fin n → Bool) × (Fin n → Bool)) :
    {v | (hcnGraph n).Adj u v ∧ v.1 ≠ u.1} = {hcnOutsideNeighbor u} := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨hadj, hne⟩ ↦ eq_hcnOutsideNeighbor_of_adj_of_fst_ne hadj hne.symm, fun hv ↦ ?_⟩
  subst hv
  exact ⟨adj_hcnOutsideNeighbor hn u, hcnOutsideNeighbor_fst_ne hn u⟩

/-- For `1 ≤ n`, every vertex of `hcnGraph n` has a unique outside neighbor. -/
theorem existsUnique_outside_neighbor_hcnGraph_of_one_le {n : ℕ} (hn : 1 ≤ n)
    (u : (Fin n → Bool) × (Fin n → Bool)) :
    ∃! v, (hcnGraph n).Adj u v ∧ v.1 ≠ u.1 :=
  ⟨hcnOutsideNeighbor u,
    ⟨adj_hcnOutsideNeighbor hn u, hcnOutsideNeighbor_fst_ne hn u⟩,
    fun _ ⟨hadj, hne⟩ ↦ eq_hcnOutsideNeighbor_of_adj_of_fst_ne hadj hne.symm⟩

/-- For `2 ≤ n`, every vertex of `hcnGraph n` has a unique outside neighbor. -/
theorem existsUnique_outside_neighbor_hcnGraph {n : ℕ} (hn : 2 ≤ n)
    (u : (Fin n → Bool) × (Fin n → Bool)) :
    ∃! v, (hcnGraph n).Adj u v ∧ v.1 ≠ u.1 :=
  existsUnique_outside_neighbor_hcnGraph_of_one_le (by omega) u

/-- For `2 ≤ n`, the set of outside neighbors of any vertex `u` in `hcnGraph n` has cardinality
`1`. -/
theorem ncard_outside_neighbors_hcnGraph {n : ℕ} (hn : 2 ≤ n)
    (u : (Fin n → Bool) × (Fin n → Bool)) :
    {v | (hcnGraph n).Adj u v ∧ v.1 ≠ u.1}.ncard = 1 := by
  rw [outside_neighbors_eq_singleton (by omega), Set.ncard_singleton]

/-- The set of crossing edges of `hcnGraph n` with one endpoint in cluster $x Q_n$ and one endpoint
in cluster $y Q_n$. -/
def hcnClusterCrossingEdges (n : ℕ) (x y : Fin n → Bool) :
    Set (Sym2 ((Fin n → Bool) × (Fin n → Bool))) :=
  {e ∈ (hcnCrossingSubgraph n).edgeSet |
    (∃ u ∈ hcnClusterSet n x, u ∈ e) ∧ (∃ v ∈ hcnClusterSet n y, v ∈ e)}

/-- Membership characterization for `hcnClusterCrossingEdges` when `x ≠ y` and `1 ≤ n`: an edge `e`
is a crossing edge between $x Q_n$ and $y Q_n$ if and only if `e = s(u, hcnOutsideNeighbor u)` for
some `u` with `u.1 = x` and `(hcnOutsideNeighbor u).1 = y`. -/
theorem mem_hcnClusterCrossingEdges_iff {n : ℕ} (hn : 1 ≤ n) {x y : Fin n → Bool} (hxy : x ≠ y)
    {e : Sym2 ((Fin n → Bool) × (Fin n → Bool))} :
    e ∈ hcnClusterCrossingEdges n x y ↔
      ∃ z : Fin n → Bool,
        (hcnOutsideNeighbor (x, z)).1 = y ∧ e = s((x, z), hcnOutsideNeighbor (x, z)) := by
  constructor
  · rintro ⟨he, ⟨u, hu, hue⟩, ⟨v, hv, hve⟩⟩
    rw [mem_hcnClusterSet] at hu hv
    have huv : u ≠ v := fun h ↦ hxy (hu.symm.trans (h ▸ hv))
    have he_eq : e = s(u, v) := (Sym2.mem_and_mem_iff huv).mp ⟨hue, hve⟩
    rw [he_eq, SimpleGraph.Subgraph.mem_edgeSet, hcnCrossingSubgraph_adj_iff_of_one_le hn] at he
    have hu_eta : (x, u.2) = u := Prod.ext hu.symm rfl
    refine ⟨u.2, ?_, ?_⟩
    · rw [hu_eta, ← he]
      exact hv
    · rw [hu_eta, ← he, he_eq]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨?_, ⟨(x, z), rfl, Sym2.mem_mk_left _ _⟩,
      ⟨hcnOutsideNeighbor (x, z), hz, Sym2.mem_mk_right _ _⟩⟩
    rw [SimpleGraph.Subgraph.mem_edgeSet, hcnCrossingSubgraph_adj_iff_of_one_le hn]

/-- Explicit characterization of `hcnClusterCrossingEdges n x y` for `1 ≤ n` and `x ≠ y` when
`y = bitCompl x`: the crossing edges between $x Q_n$ and $\overline{x} Q_n$ are precisely
`s((x, y), (y, x))` and `s((x, x), (y, y))`. -/
theorem hcnClusterCrossingEdges_of_eq_bitCompl {n : ℕ} (hn : 1 ≤ n) {x y : Fin n → Bool}
    (hy : y = bitCompl x) :
    hcnClusterCrossingEdges n x y = {s((x, y), (y, x)), s((x, x), (y, y))} := by
  have hxy : x ≠ y := by
    rw [hy]
    exact (bitCompl_ne_self hn x).symm
  ext e
  rw [mem_hcnClusterCrossingEdges_iff hn hxy, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    by_cases hxz : x = z
    · subst hxz
      right
      simp [hcnOutsideNeighbor, hy]
    · left
      have hzy : z = y := by simpa [hcnOutsideNeighbor, hxz] using hz
      subst hzy
      simp [hcnOutsideNeighbor, hxz]
  · rintro (rfl | rfl)
    · refine ⟨y, ?_, ?_⟩
      · simp [hcnOutsideNeighbor, hxy]
      · simp [hcnOutsideNeighbor, hxy]
    · refine ⟨x, ?_, ?_⟩
      · simp [hcnOutsideNeighbor, hy]
      · simp [hcnOutsideNeighbor, hy]

/-- Explicit characterization of `hcnClusterCrossingEdges n x y` for `1 ≤ n` and `x ≠ y` when
`y ≠ bitCompl x`: the unique crossing edge between $x Q_n$ and $y Q_n$ is `s((x, y), (y, x))`. -/
theorem hcnClusterCrossingEdges_of_ne_bitCompl {n : ℕ} (hn : 1 ≤ n) {x y : Fin n → Bool}
    (hxy : x ≠ y) (hy : y ≠ bitCompl x) :
    hcnClusterCrossingEdges n x y = {s((x, y), (y, x))} := by
  ext e
  rw [mem_hcnClusterCrossingEdges_iff hn hxy, Set.mem_singleton_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    by_cases hxz : x = z
    · subst hxz
      simp only [hcnOutsideNeighbor, ↓reduceIte] at hz
      exact (hy hz.symm).elim
    · have hzy : z = y := by simpa [hcnOutsideNeighbor, hxz] using hz
      subst hzy
      simp [hcnOutsideNeighbor, hxz]
  · rintro rfl
    exact ⟨y, by simp [hcnOutsideNeighbor, hxy], by simp [hcnOutsideNeighbor, hxy]⟩

/-- For `1 ≤ n` and distinct clusters `x ≠ y`, the number of crossing edges between $x Q_n$ and
$y Q_n$ is `2` if `y = bitCompl x` and `1` otherwise. -/
theorem ncard_hcnClusterCrossingEdges_of_one_le {n : ℕ} (hn : 1 ≤ n) {x y : Fin n → Bool}
    (hxy : x ≠ y) :
    (hcnClusterCrossingEdges n x y).ncard = if y = bitCompl x then 2 else 1 := by
  by_cases hy : y = bitCompl x
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hy).elim, hcnClusterCrossingEdges_of_eq_bitCompl hn hy]
    refine Set.ncard_pair fun hEq ↦ ?_
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hxy (Prod.mk.inj h1).2.symm
    · exact hxy (Prod.mk.inj h1).1
  · rw [ite_eq_right_iff.mpr fun h ↦ (hy h).elim,
      hcnClusterCrossingEdges_of_ne_bitCompl hn hxy hy, Set.ncard_singleton]

/-- For `2 ≤ n` and distinct clusters `x ≠ y`, the number of crossing edges between $x Q_n$ and
$y Q_n$ is `2` if `y = bitCompl x` and `1` otherwise. -/
theorem ncard_hcnClusterCrossingEdges {n : ℕ} (hn : 2 ≤ n) {x y : Fin n → Bool} (hxy : x ≠ y) :
    (hcnClusterCrossingEdges n x y).ncard = if y = bitCompl x then 2 else 1 :=
  ncard_hcnClusterCrossingEdges_of_one_le (by omega) hxy

/-- For `1 ≤ n` and distinct clusters `x ≠ y`, there are two crossing edges between $x Q_n$ and
$y Q_n$ if and only if `y = bitCompl x`. -/
theorem ncard_hcnClusterCrossingEdges_eq_two_iff_of_one_le {n : ℕ} (hn : 1 ≤ n)
    {x y : Fin n → Bool} (hxy : x ≠ y) :
    (hcnClusterCrossingEdges n x y).ncard = 2 ↔ y = bitCompl x := by
  rw [ncard_hcnClusterCrossingEdges_of_one_le hn hxy]
  split_ifs with hy <;> simp [hy]

/-- For `2 ≤ n` and distinct clusters `x ≠ y`, there are two crossing edges between $x Q_n$ and
$y Q_n$ if and only if `y = bitCompl x`. -/
theorem ncard_hcnClusterCrossingEdges_eq_two_iff {n : ℕ} (hn : 2 ≤ n)
    {x y : Fin n → Bool} (hxy : x ≠ y) :
    (hcnClusterCrossingEdges n x y).ncard = 2 ↔ y = bitCompl x :=
  ncard_hcnClusterCrossingEdges_eq_two_iff_of_one_le (by omega) hxy

/-- For `1 ≤ n` and distinct clusters `x ≠ y`, there is one crossing edge between $x Q_n$ and
$y Q_n$ if and only if `y ≠ bitCompl x`. -/
theorem ncard_hcnClusterCrossingEdges_eq_one_iff_of_one_le {n : ℕ} (hn : 1 ≤ n)
    {x y : Fin n → Bool} (hxy : x ≠ y) :
    (hcnClusterCrossingEdges n x y).ncard = 1 ↔ y ≠ bitCompl x := by
  rw [ncard_hcnClusterCrossingEdges_of_one_le hn hxy]
  split_ifs with hy <;> simp [hy]

/-- For `2 ≤ n` and distinct clusters `x ≠ y`, there is one crossing edge between $x Q_n$ and
$y Q_n$ if and only if `y ≠ bitCompl x`. -/
theorem ncard_hcnClusterCrossingEdges_eq_one_iff {n : ℕ} (hn : 2 ≤ n)
    {x y : Fin n → Bool} (hxy : x ≠ y) :
    (hcnClusterCrossingEdges n x y).ncard = 1 ↔ y ≠ bitCompl x :=
  ncard_hcnClusterCrossingEdges_eq_one_iff_of_one_le (by omega) hxy

/-- For `1 ≤ n`, the crossing subgraph `hcnCrossingSubgraph n` is a perfect matching of
`hcnGraph n`. -/
theorem isPerfectMatching_hcnCrossingSubgraph_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    (hcnCrossingSubgraph n).IsPerfectMatching := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  intro u
  refine ⟨hcnOutsideNeighbor u, ?_, fun w hw ↦ ?_⟩
  · exact (hcnCrossingSubgraph_adj_iff_of_one_le hn).mpr rfl
  · exact (hcnCrossingSubgraph_adj_iff_of_one_le hn).mp hw

/-- For `2 ≤ n`, the crossing subgraph `hcnCrossingSubgraph n` is a perfect matching of
`hcnGraph n`. -/
theorem isPerfectMatching_hcnCrossingSubgraph {n : ℕ} (hn : 2 ≤ n) :
    (hcnCrossingSubgraph n).IsPerfectMatching :=
  isPerfectMatching_hcnCrossingSubgraph_of_one_le (by omega)

/-! ### Minimum-degree vertex-count lower bounds in $Q_n$ and $\mathrm{HCN}_n$, and triangles -/

/-- Fiber inclusion `(Fin n → Bool) → (Fin (n + 1) → Bool)` prepending bit `b` at coordinate `0`. -/
private def consBit {n : ℕ} (b : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.cons (α := fun _ ↦ Bool) b x

@[simp]
private lemma consBit_zero {n : ℕ} (b : Bool) (x : Fin n → Bool) :
    consBit b x 0 = b :=
  rfl

@[simp]
private lemma consBit_succ {n : ℕ} (b : Bool) (x : Fin n → Bool) (i : Fin n) :
    consBit b x i.succ = x i :=
  rfl

private lemma consBit_self_tail {n : ℕ} (z : Fin (n + 1) → Bool) :
    consBit (z 0) (Fin.tail z) = z :=
  Fin.cons_self_tail z

private lemma consBit_injective {n : ℕ} (b : Bool) :
    Injective (consBit b : (Fin n → Bool) → (Fin (n + 1) → Bool)) := by
  intro x y h
  ext i
  simpa using congrFun h i.succ

/-- Two bitstrings in the same `0`-coordinate slice `{x | x 0 = b}` of $Q_{n + 1}$ are adjacent if
and only if their tails are adjacent in $Q_n$. -/
private lemma hypercubeGraph_succ_adj_consBit_iff {n : ℕ} (b : Bool) (x y : Fin n → Bool) :
    (SimpleGraph.hypercubeGraph (n + 1)).Adj (consBit b x) (consBit b y) ↔
      (SimpleGraph.hypercubeGraph n).Adj x y := by
  simp only [SimpleGraph.hypercubeGraph_adj]
  constructor
  · rintro ⟨i, hne, heq⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact (hne rfl).elim
    · exact ⟨j, hne, fun k hk ↦ heq k.succ ((Fin.succ_injective n).ne hk)⟩
  · rintro ⟨j, hne, heq⟩
    refine ⟨j.succ, hne, fun i hi ↦ ?_⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
    · rfl
    · exact heq k fun hkj ↦ hi (congrArg Fin.succ hkj)

/-- Across opposite `0`-coordinate slices of $Q_{n + 1}$, any `x` with `x 0 = b` has at most one
neighbor in `{z | z 0 = !b}`. -/
private lemma neighborSet_hypercubeGraph_succ_inter_opposite_subsingleton {n : ℕ} (b : Bool)
    (x : Fin (n + 1) → Bool) (hx : x 0 = b) :
    ((SimpleGraph.hypercubeGraph (n + 1)).neighborSet x ∩ {z | z 0 = !b}).Subsingleton := by
  rintro y₁ ⟨hadj₁, hy₁⟩ y₂ ⟨hadj₂, hy₂⟩
  rw [Set.mem_ofPred_eq] at hy₁ hy₂
  obtain ⟨i₁, _, heq₁⟩ := hadj₁
  obtain ⟨i₂, _, heq₂⟩ := hadj₂
  have hi₁ : i₁ = 0 := by
    by_contra h0
    have := heq₁ 0 (Ne.symm h0)
    rw [hx, hy₁] at this
    exact Bool.not_ne_self b this.symm
  have hi₂ : i₂ = 0 := by
    by_contra h0
    have := heq₂ 0 (Ne.symm h0)
    rw [hx, hy₂] at this
    exact Bool.not_ne_self b this.symm
  subst hi₁; subst hi₂
  ext j
  by_cases hj : j = 0
  · subst hj; exact hy₁.trans hy₂.symm
  · exact (heq₁ j hj).symm.trans (heq₂ j hj)

/-- Every nonempty subset `A` of $Q_n$ in which each vertex has at least `g` neighbors inside `A`
has cardinality at least $2^g$. -/
theorem two_pow_le_ncard_of_degree_hypercubeGraph {n g : ℕ} {A : Set (Fin n → Bool)}
    (hA : A.Nonempty)
    (hdeg : ∀ x ∈ A, g ≤ ((SimpleGraph.hypercubeGraph n).neighborSet x ∩ A).ncard) :
    2 ^ g ≤ A.ncard := by
  induction n generalizing g with
  | zero =>
    obtain ⟨x, hx⟩ := hA
    rcases eq_or_ne g 0 with rfl | hg
    · exact Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem hx)
    · have hempty : (SimpleGraph.hypercubeGraph 0).neighborSet x ∩ A = ∅ := by
        ext y
        simp [SimpleGraph.hypercubeGraph_eq_bot_iff.mpr rfl]
      have h0 := hdeg x hx
      rw [hempty, Set.ncard_empty] at h0
      omega
  | succ m ih =>
    have hpart : A = (consBit false '' (consBit false ⁻¹' A)) ∪
        (consBit true '' (consBit true ⁻¹' A)) := by
      ext z
      simp only [Set.mem_union, Set.mem_image, Set.mem_preimage]
      constructor
      · intro hz
        cases hz0 : z 0
        · have hcons : consBit false (Fin.tail z) = z := by
            rw [← hz0]; exact consBit_self_tail z
          exact Or.inl ⟨Fin.tail z, hcons.symm ▸ hz, hcons⟩
        · have hcons : consBit true (Fin.tail z) = z := by
            rw [← hz0]; exact consBit_self_tail z
          exact Or.inr ⟨Fin.tail z, hcons.symm ▸ hz, hcons⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> exact hx
    have hdisj : Disjoint (consBit false '' (consBit false ⁻¹' A))
        (consBit true '' (consBit true ⁻¹' A)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨x, _, rfl⟩ ⟨y, _, hEq⟩
      have h0 := congrFun hEq 0
      simp at h0
    have hcard_split :
        A.ncard = (consBit false ⁻¹' A).ncard + (consBit true ⁻¹' A).ncard := by
      conv_lhs => rw [hpart]
      rw [Set.ncard_union_eq hdisj,
        Set.ncard_image_of_injective _ (consBit_injective false),
        Set.ncard_image_of_injective _ (consBit_injective true)]
    have hslice_deg : ∀ (b : Bool) (x : Fin m → Bool),
        ((SimpleGraph.hypercubeGraph (m + 1)).neighborSet (consBit b x) ∩ A).ncard ≤
          ((SimpleGraph.hypercubeGraph m).neighborSet x ∩ (consBit b ⁻¹' A)).ncard +
            ((SimpleGraph.hypercubeGraph (m + 1)).neighborSet (consBit b x) ∩
              (A ∩ {z | z 0 = !b})).ncard := by
      intro b x
      let Ssame := (SimpleGraph.hypercubeGraph (m + 1)).neighborSet (consBit b x) ∩
        (A ∩ {z | z 0 = b})
      let Sopp := (SimpleGraph.hypercubeGraph (m + 1)).neighborSet (consBit b x) ∩
        (A ∩ {z | z 0 = !b})
      have hunion : (SimpleGraph.hypercubeGraph (m + 1)).neighborSet (consBit b x) ∩ A =
          Ssame ∪ Sopp := by
        ext z
        simp only [Ssame, Sopp, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
        rcases Bool.eq_or_eq_not (z 0) b with hzb | hzb <;> simp [hzb]
      have hsame_img : Ssame = consBit b ''
          ((SimpleGraph.hypercubeGraph m).neighborSet x ∩ (consBit b ⁻¹' A)) := by
        ext z
        simp only [Ssame, Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Set.mem_ofPred_eq,
          Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨hadj, hzA, hz0⟩
          have hcons : consBit b (Fin.tail z) = z := by
            rw [← hz0]; exact consBit_self_tail z
          refine ⟨Fin.tail z, ⟨?_, ?_⟩, hcons⟩
          · rw [← hypercubeGraph_succ_adj_consBit_iff b, hcons]; exact hadj
          · rwa [hcons]
        · rintro ⟨y, ⟨hadj, hyA⟩, rfl⟩
          exact ⟨(hypercubeGraph_succ_adj_consBit_iff b x y).mpr hadj, hyA, consBit_zero b y⟩
      calc
        ((SimpleGraph.hypercubeGraph (m + 1)).neighborSet (consBit b x) ∩ A).ncard
          = (Ssame ∪ Sopp).ncard := by rw [hunion]
        _ ≤ Ssame.ncard + Sopp.ncard := Set.ncard_union_le Ssame Sopp
        _ = ((SimpleGraph.hypercubeGraph m).neighborSet x ∩ (consBit b ⁻¹' A)).ncard +
              Sopp.ncard := by
            rw [hsame_img, Set.ncard_image_of_injective _ (consBit_injective b)]
    have hopp_le_one : ∀ (b : Bool) (x : Fin m → Bool),
        ((SimpleGraph.hypercubeGraph (m + 1)).neighborSet (consBit b x) ∩
          (A ∩ {z | z 0 = !b})).ncard ≤ 1 := by
      intro b x
      refine Set.ncard_le_one_iff_subsingleton.mpr ?_
      exact (neighborSet_hypercubeGraph_succ_inter_opposite_subsingleton b
        (consBit b x) (consBit_zero b x)).anti (fun z hz ↦ ⟨hz.1, hz.2.2⟩)
    have hopp_eq_zero : ∀ (b : Bool), ¬ (consBit (!b) ⁻¹' A).Nonempty → ∀ x : Fin m → Bool,
        ((SimpleGraph.hypercubeGraph (m + 1)).neighborSet (consBit b x) ∩
          (A ∩ {z | z 0 = !b})).ncard = 0 := by
      intro b hnot x
      have hempty : (SimpleGraph.hypercubeGraph (m + 1)).neighborSet (consBit b x) ∩
          (A ∩ {z | z 0 = !b}) = ∅ := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro _ hzA hz0
        refine hnot ⟨Fin.tail z, ?_⟩
        change consBit (!b) (Fin.tail z) ∈ A
        have hcons : consBit (!b) (Fin.tail z) = z := by
          rw [← hz0]; exact consBit_self_tail z
        rwa [hcons]
      rw [hempty, Set.ncard_empty]
    by_cases hA₀ : (consBit false ⁻¹' A).Nonempty <;>
      by_cases hA₁ : (consBit true ⁻¹' A).Nonempty
    · rcases eq_or_ne g 0 with rfl | hg
      · obtain ⟨x, hx⟩ := hA
        exact Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem hx)
      · have h0_le : 2 ^ (g - 1) ≤ (consBit false ⁻¹' A).ncard := by
          refine ih hA₀ fun x hx ↦ ?_
          have hmain := hdeg (consBit false x) hx
          have hle := hslice_deg false x
          have h1 := hopp_le_one false x
          omega
        have h1_le : 2 ^ (g - 1) ≤ (consBit true ⁻¹' A).ncard := by
          refine ih hA₁ fun x hx ↦ ?_
          have hmain := hdeg (consBit true x) hx
          have hle := hslice_deg true x
          have h1 := hopp_le_one true x
          omega
        have hpow : 2 ^ g = 2 ^ (g - 1) + 2 ^ (g - 1) := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg
          simp [pow_succ, mul_two]
        omega
    · have h0_le : 2 ^ g ≤ (consBit false ⁻¹' A).ncard := by
        refine ih hA₀ fun x hx ↦ ?_
        have hmain := hdeg (consBit false x) hx
        have hle := hslice_deg false x
        have h0 := hopp_eq_zero false hA₁ x
        omega
      omega
    · have h1_le : 2 ^ g ≤ (consBit true ⁻¹' A).ncard := by
        refine ih hA₁ fun x hx ↦ ?_
        have hmain := hdeg (consBit true x) hx
        have hle := hslice_deg true x
        have h0 := hopp_eq_zero true hA₀ x
        omega
      omega
    · have hA₀_empty : consBit false ⁻¹' A = ∅ := Set.not_nonempty_iff_eq_empty.mp hA₀
      have hA₁_empty : consBit true ⁻¹' A = ∅ := Set.not_nonempty_iff_eq_empty.mp hA₁
      rw [hA₀_empty, hA₁_empty, Set.image_empty, Set.image_empty, Set.union_empty] at hpart
      exact (hA.ne_empty hpart).elim

/-- Bridging lemma: for any subgraph `X` of a finite simple graph `G` and any `v : X.verts`,
the degree of `v` in `X.coe` is at most `(G.neighborSet v.1 ∩ X.verts).ncard`. -/
private lemma degree_coe_le_ncard_neighborSet_inter {V : Type*} [Finite V] {G : SimpleGraph V}
    (X : G.Subgraph) (v : X.verts) [Fintype (X.coe.neighborSet v)] :
    X.coe.degree v ≤ (G.neighborSet v.1 ∩ X.verts).ncard := by
  rw [← SimpleGraph.ncard_neighborSet]
  exact Set.ncard_le_ncard_of_injOn Subtype.val
    (fun w hw ↦ ⟨X.adj_sub hw, w.2⟩) Subtype.val_injective.injOn

/-- Every nonempty subgraph `X` of `hypercubeGraph n` with minimum degree at least `g` has at least
$2^g$ vertices. -/
theorem two_pow_le_card_of_minDegree_subgraph_hypercubeGraph {n g : ℕ}
    (X : (SimpleGraph.hypercubeGraph n).Subgraph) [Nonempty X.verts] [Fintype X.verts]
    [DecidableRel X.coe.Adj] (hδ : g ≤ X.coe.minDegree) :
    2 ^ g ≤ Fintype.card X.verts := by
  have hne : X.verts.Nonempty := Set.nonempty_coe_sort.mp inferInstance
  have hle : 2 ^ g ≤ X.verts.ncard := by
    refine two_pow_le_ncard_of_degree_hypercubeGraph hne fun x hx ↦ ?_
    exact (hδ.trans (X.coe.minDegree_le_degree ⟨x, hx⟩)).trans
      (degree_coe_le_ncard_neighborSet_inter X ⟨x, hx⟩)
  have hcard : X.verts.ncard = Fintype.card X.verts := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  omega

/-- For every `n : ℕ`, the hierarchical cubic network `hcnGraph n` is triangle-free
(`CliqueFree 3`). Within any single cluster $x Q_n$ this follows from bipartiteness of $Q_n$;
across two or three clusters it follows from uniqueness of the outside neighbor of a vertex. -/
theorem cliqueFree_three_hcnGraph (n : ℕ) : (hcnGraph n).CliqueFree 3 := by
  intro s hs
  rw [SimpleGraph.is3Clique_iff] at hs
  obtain ⟨u, v, w, huv, huw, hvw, -⟩ := hs
  by_cases h1 : u.1 = v.1
  · by_cases h2 : v.1 = w.1
    · have huw1 : u.1 = w.1 := h1.trans h2
      have hab : (SimpleGraph.hypercubeGraph n).Adj u.2 v.2 :=
        (hcnGraph_adj_iff_of_fst_eq h1).mp huv
      have hac : (SimpleGraph.hypercubeGraph n).Adj u.2 w.2 :=
        (hcnGraph_adj_iff_of_fst_eq huw1).mp huw
      have hbc : (SimpleGraph.hypercubeGraph n).Adj v.2 w.2 :=
        (hcnGraph_adj_iff_of_fst_eq h2).mp hvw
      obtain ⟨C⟩ := SimpleGraph.isBipartite_hypercubeGraph n
      have hcu : (C u.2).val ≠ (C v.2).val := fun h ↦ C.valid hab (Fin.ext h)
      have hcw : (C u.2).val ≠ (C w.2).val := fun h ↦ C.valid hac (Fin.ext h)
      have hcvw : (C v.2).val ≠ (C w.2).val := fun h ↦ C.valid hbc (Fin.ext h)
      have hu_lt := (C u.2).isLt
      have hv_lt := (C v.2).isLt
      have hw_lt := (C w.2).isLt
      omega
    · have hwu : u = hcnOutsideNeighbor w :=
        eq_hcnOutsideNeighbor_of_adj_of_fst_ne huw.symm fun h ↦ h2 (h1.symm.trans h.symm)
      have hwv : v = hcnOutsideNeighbor w :=
        eq_hcnOutsideNeighbor_of_adj_of_fst_ne hvw.symm (Ne.symm h2)
      exact huv.ne (hwu.trans hwv.symm)
  · by_cases h2 : u.1 = w.1
    · have hvu : u = hcnOutsideNeighbor v :=
        eq_hcnOutsideNeighbor_of_adj_of_fst_ne huv.symm (Ne.symm h1)
      have hvw' : w = hcnOutsideNeighbor v :=
        eq_hcnOutsideNeighbor_of_adj_of_fst_ne hvw fun h ↦ h1 (h2.trans h.symm)
      exact huw.ne (hvu.trans hvw'.symm)
    · have huv' : v = hcnOutsideNeighbor u :=
        eq_hcnOutsideNeighbor_of_adj_of_fst_ne huv h1
      have huw' : w = hcnOutsideNeighbor u :=
        eq_hcnOutsideNeighbor_of_adj_of_fst_ne huw h2
      exact hvw.ne (huv'.trans huw'.symm)

/-- Every nonempty subset `A` of `hcnGraph n` in which every vertex has at least `g` (`1 ≤ g`)
neighbors inside `A` has cardinality at least $2^g$. -/
theorem two_pow_le_ncard_of_degree_hcnGraph {n g : ℕ} (hg : 1 ≤ g)
    {A : Set ((Fin n → Bool) × (Fin n → Bool))} (hA : A.Nonempty)
    (hdeg : ∀ u ∈ A, g ≤ ((hcnGraph n).neighborSet u ∩ A).ncard) :
    2 ^ g ≤ A.ncard := by
  rcases n with _ | m
  · obtain ⟨u, hu⟩ := hA
    have hempty : (hcnGraph 0).neighborSet u ∩ A = ∅ := by
      ext v
      simp [hcnGraph_zero_eq_bot]
    have h0 := hdeg u hu
    rw [hempty, Set.ncard_empty] at h0
    omega
  · have hn : 1 ≤ m + 1 := Nat.succ_pos m
    let fiber : (Fin (m + 1) → Bool) → Set (Fin (m + 1) → Bool) :=
      fun x ↦ {y | (x, y) ∈ A}
    have hcluster_deg : ∀ x y, (x, y) ∈ A →
        ((hcnGraph (m + 1)).neighborSet (x, y) ∩ A).ncard ≤
          ((SimpleGraph.hypercubeGraph (m + 1)).neighborSet y ∩ fiber x).ncard +
            ({hcnOutsideNeighbor (x, y)} ∩ A).ncard := by
      intro x y _
      let S_in : Set ((Fin (m + 1) → Bool) × (Fin (m + 1) → Bool)) :=
        (fun z ↦ (x, z)) '' ((SimpleGraph.hypercubeGraph (m + 1)).neighborSet y ∩ fiber x)
      let S_out : Set ((Fin (m + 1) → Bool) × (Fin (m + 1) → Bool)) :=
        {hcnOutsideNeighbor (x, y)} ∩ A
      have hsub : (hcnGraph (m + 1)).neighborSet (x, y) ∩ A ⊆ S_in ∪ S_out := by
        rintro v ⟨hadj, hvA⟩
        rw [SimpleGraph.mem_neighborSet, hcnGraph_adj_iff_of_one_le hn] at hadj
        rcases hadj with ⟨h1, h2⟩ | hv
        · have hv_eq : (x, v.2) = v := Prod.ext h1 rfl
          refine Or.inl ⟨v.2, ⟨h2, ?_⟩, hv_eq⟩
          change (x, v.2) ∈ A
          rwa [hv_eq]
        · exact Or.inr ⟨hv, hvA⟩
      have hinj : Injective (fun z : Fin (m + 1) → Bool ↦ (x, z)) :=
        fun _ _ h ↦ (Prod.mk.inj h).2
      calc
        ((hcnGraph (m + 1)).neighborSet (x, y) ∩ A).ncard
          ≤ (S_in ∪ S_out).ncard := Set.ncard_le_ncard hsub
        _ ≤ S_in.ncard + S_out.ncard := Set.ncard_union_le S_in S_out
        _ = ((SimpleGraph.hypercubeGraph (m + 1)).neighborSet y ∩ fiber x).ncard +
              ({hcnOutsideNeighbor (x, y)} ∩ A).ncard := by
            rw [Set.ncard_image_of_injective _ hinj]
    obtain ⟨⟨x₀, y₀⟩, hu₀⟩ := hA
    have hfx₀ : (fiber x₀).Nonempty := ⟨y₀, hu₀⟩
    by_cases hall : ∀ u ∈ A, u.1 = x₀
    · have hA_eq : A = (fun y ↦ (x₀, y)) '' fiber x₀ := by
        ext u
        simp only [Set.mem_image, fiber, Set.mem_ofPred_eq]
        refine ⟨fun hu ↦ ?_, fun ⟨y, hy, hEq⟩ ↦ hEq ▸ hy⟩
        have hu_eq : (x₀, u.2) = u := Prod.ext (hall u hu).symm rfl
        exact ⟨u.2, hu_eq.symm ▸ hu, hu_eq⟩
      have hinj : Injective (fun y : Fin (m + 1) → Bool ↦ (x₀, y)) :=
        fun _ _ h ↦ (Prod.mk.inj h).2
      rw [hA_eq, Set.ncard_image_of_injective _ hinj]
      refine two_pow_le_ncard_of_degree_hypercubeGraph hfx₀ fun y hy ↦ ?_
      have hle := hcluster_deg x₀ y hy
      have hout_empty : {hcnOutsideNeighbor (x₀, y)} ∩ A = ∅ := by
        ext v
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
          not_and]
        rintro rfl hvA
        exact hcnOutsideNeighbor_fst_ne hn (x₀, y) (hall _ hvA)
      have hout_zero : ({hcnOutsideNeighbor (x₀, y)} ∩ A).ncard = 0 := by
        rw [hout_empty, Set.ncard_empty]
      have hmain := hdeg (x₀, y) hy
      omega
    · push Not at hall
      obtain ⟨⟨x₁, y₁⟩, hu₁, hx₁₀⟩ := hall
      have hfx₁ : (fiber x₁).Nonempty := ⟨y₁, hu₁⟩
      have hbound : ∀ x, (fiber x).Nonempty → 2 ^ (g - 1) ≤ (fiber x).ncard := by
        intro x hfx
        refine two_pow_le_ncard_of_degree_hypercubeGraph hfx fun y hy ↦ ?_
        have hle := hcluster_deg x y hy
        have hout_le : ({hcnOutsideNeighbor (x, y)} ∩ A).ncard ≤ 1 :=
          (Set.ncard_inter_le_ncard_left _ _).trans (by simp)
        have hmain := hdeg (x, y) hy
        omega
      have hb₀ := hbound x₀ hfx₀
      have hb₁ := hbound x₁ hfx₁
      let S₀ : Set ((Fin (m + 1) → Bool) × (Fin (m + 1) → Bool)) := (fun y ↦ (x₀, y)) '' fiber x₀
      let S₁ : Set ((Fin (m + 1) → Bool) × (Fin (m + 1) → Bool)) := (fun y ↦ (x₁, y)) '' fiber x₁
      have hsub : S₀ ∪ S₁ ⊆ A := by
        rintro _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) <;> exact hy
      have hdisj : Disjoint S₀ S₁ := by
        rw [Set.disjoint_left]
        rintro _ ⟨_, _, rfl⟩ ⟨_, _, hEq⟩
        exact hx₁₀ (Prod.mk.inj hEq).1
      have hinj₀ : Injective (fun y : Fin (m + 1) → Bool ↦ (x₀, y)) :=
        fun _ _ h ↦ (Prod.mk.inj h).2
      have hinj₁ : Injective (fun y : Fin (m + 1) → Bool ↦ (x₁, y)) :=
        fun _ _ h ↦ (Prod.mk.inj h).2
      have hcard_union : (S₀ ∪ S₁).ncard = (fiber x₀).ncard + (fiber x₁).ncard := by
        rw [Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ hinj₀,
          Set.ncard_image_of_injective _ hinj₁]
      have hle_A : (S₀ ∪ S₁).ncard ≤ A.ncard := Set.ncard_le_ncard hsub
      have hpow : 2 ^ g = 2 ^ (g - 1) + 2 ^ (g - 1) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g ≠ 0)
        simp [pow_succ, mul_two]
      omega

/-- Every subgraph `X` of `hcnGraph n` with minimum degree at least `g` (`1 ≤ g`) has at least
$2^g$ vertices. Note that `1 ≤ g ≤ X.coe.minDegree` forces `X.verts` to be nonempty because
`minDegree` on a subsingleton type is `0`. -/
theorem two_pow_le_card_of_minDegree_subgraph_hcnGraph {n g : ℕ} (hg₁ : 1 ≤ g)
    (X : (hcnGraph n).Subgraph) [Fintype X.verts] [DecidableRel X.coe.Adj]
    (hδ : g ≤ X.coe.minDegree) :
    2 ^ g ≤ Fintype.card X.verts := by
  have hne_type : Nonempty X.verts := by
    by_contra hemp
    have : IsEmpty X.verts := not_nonempty_iff.mp hemp
    have hzero : X.coe.minDegree = 0 := X.coe.minDegree_of_subsingleton
    omega
  have hne : X.verts.Nonempty := Set.nonempty_coe_sort.mp hne_type
  have hle : 2 ^ g ≤ X.verts.ncard := by
    refine two_pow_le_ncard_of_degree_hcnGraph hg₁ hne fun u hu ↦ ?_
    exact (hδ.trans (X.coe.minDegree_le_degree ⟨u, hu⟩)).trans
      (degree_coe_le_ncard_neighborSet_inter X ⟨u, hu⟩)
  have hcard : X.verts.ncard = Fintype.card X.verts := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  omega

/-! ### Common neighbors in $Q_n$ and $\mathrm{HCN}_n$ -/

/-- For any `n : ℕ` and any two distinct vertices `u ≠ v` in `hypercubeGraph n`, if `u` and `v`
have at least one common neighbor, then they have `2` common neighbors. -/
theorem ncard_commonNeighbors_hypercubeGraph_eq_two {n : ℕ}
    {u v : Fin n → Bool} (hne : u ≠ v)
    (hcn : ((SimpleGraph.hypercubeGraph n).commonNeighbors u v).Nonempty) :
    ((SimpleGraph.hypercubeGraph n).commonNeighbors u v).ncard = 2 := by
  obtain ⟨w, hwu, hwv⟩ := hcn
  rw [SimpleGraph.mem_neighborSet, SimpleGraph.adj_comm,
    SimpleGraph.hypercubeGraph_adj_iff_exists_update_not] at hwu hwv
  obtain ⟨i, rfl⟩ := hwu
  obtain ⟨j, rfl⟩ := hwv
  have hij : i ≠ j := fun h ↦ hne (h ▸ rfl)
  let w' : Fin n → Bool := update (update w i (!w i)) j (!w j)
  have hset : (SimpleGraph.hypercubeGraph n).commonNeighbors
      (update w i (!w i)) (update w j (!w j)) = {w, w'} := by
    ext z
    simp only [SimpleGraph.mem_commonNeighbors, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hzu, hzv⟩
      rw [SimpleGraph.hypercubeGraph_adj_iff_exists_update_not] at hzu hzv
      obtain ⟨a, hza⟩ := hzu
      obtain ⟨b, hzb⟩ := hzv
      have ha_mem : a = i ∨ a = j := by
        by_contra hnot
        push Not at hnot
        have hval := congrFun hza a
        simp only [update_self, update_of_ne hnot.1] at hval
        by_cases hbj : b = j
        · subst hbj
          have hval2 := congrFun hzb a
          simp only [update_of_ne hnot.2] at hval2
          rw [hval] at hval2
          exact Bool.not_ne_self (w a) hval2
        · have hvalj := congrFun hzb j
          simp only [update_of_ne (Ne.symm hbj), update_self] at hvalj
          have hzaj := congrFun hza j
          simp only [update_of_ne (Ne.symm hnot.2), update_of_ne (Ne.symm hij)] at hzaj
          rw [hzaj] at hvalj
          exact Bool.not_ne_self (w j) hvalj.symm
      rcases ha_mem with hai | haj
      · left
        subst hai
        rw [hza]
        ext k
        by_cases hk : k = a
        · subst hk; simp
        · simp [update_of_ne hk]
      · right
        subst haj
        rw [hza]
        ext k
        by_cases hkj : k = a
        · subst hkj; simp [w', update_of_ne hij.symm]
        · simp [w', update_of_ne hkj]
    · rintro (rfl | rfl)
      · exact ⟨(SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mpr ⟨i, rfl⟩).symm,
          (SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mpr ⟨j, rfl⟩).symm⟩
      · constructor
        · rw [SimpleGraph.hypercubeGraph_adj_iff_exists_update_not]
          refine ⟨j, ?_⟩
          simp [w', hij.symm]
        · rw [SimpleGraph.hypercubeGraph_adj_iff_exists_update_not]
          refine ⟨i, ?_⟩
          ext k
          by_cases hki : k = i
          · subst hki; simp [w', hij]
          · by_cases hkj : k = j
            · subst hkj; simp [w', hki]
            · simp [w', update_of_ne hki, update_of_ne hkj]
  have hw_ne : w ≠ w' := by
    intro hEq
    have hval := congrFun hEq i
    simp only [w', update_of_ne hij, update_self] at hval
    exact Bool.not_ne_self (w i) hval.symm
  rw [hset, Set.ncard_pair hw_ne]

/-- Within the same cluster (`u.1 = v.1`), every common neighbor of distinct vertices `u` and `v`
in `hcnGraph n` also belongs to cluster `u.1`. -/
private lemma commonNeighbors_hcnGraph_eq_image_of_fst_eq {n : ℕ}
    {u v : (Fin n → Bool) × (Fin n → Bool)} (hne : u ≠ v) (hfst : u.1 = v.1) :
    (hcnGraph n).commonNeighbors u v =
      (fun z ↦ (u.1, z)) '' (SimpleGraph.hypercubeGraph n).commonNeighbors u.2 v.2 := by
  ext w
  simp only [SimpleGraph.mem_commonNeighbors, Set.mem_image]
  constructor
  · rintro ⟨huw, hvw⟩
    have hw1 : w.1 = u.1 := by
      by_contra hne_w
      have hw_u : w = hcnOutsideNeighbor u :=
        eq_hcnOutsideNeighbor_of_adj_of_fst_ne huw (Ne.symm hne_w)
      have hw_v : w = hcnOutsideNeighbor v :=
        eq_hcnOutsideNeighbor_of_adj_of_fst_ne hvw (hfst ▸ Ne.symm hne_w)
      have huv_eq := (hcnOutsideNeighbor_involutive n).injective (hw_u.symm.trans hw_v)
      exact hne huv_eq
    refine ⟨w.2, ⟨?_, ?_⟩, Prod.ext hw1.symm rfl⟩
    · exact (hcnGraph_adj_iff_of_fst_eq hw1.symm).mp huw
    · exact (hcnGraph_adj_iff_of_fst_eq (hfst.symm.trans hw1.symm)).mp hvw
  · rintro ⟨z, ⟨hzu, hzv⟩, rfl⟩
    exact ⟨Or.inl ⟨rfl, hzu⟩, Or.inl ⟨hfst.symm, hzv⟩⟩

/-- Across distinct clusters (`u.1 ≠ v.1`) and for `2 ≤ n`, the set of common neighbors of `u` and
`v` in `hcnGraph n` has at most one element (`Subsingleton`). -/
private lemma subsingleton_commonNeighbors_hcnGraph_of_fst_ne {n : ℕ} (hn : 2 ≤ n)
    {u v : (Fin n → Bool) × (Fin n → Bool)} (hfst : u.1 ≠ v.1) :
    ((hcnGraph n).commonNeighbors u v).Subsingleton := by
  rintro w₁ ⟨hu₁, hv₁⟩ w₂ ⟨hu₂, hv₂⟩
  have hmem : ∀ w, (hcnGraph n).Adj u w → (hcnGraph n).Adj v w →
      (w = hcnOutsideNeighbor v ∧ w.1 = u.1) ∨ (w = hcnOutsideNeighbor u ∧ w.1 = v.1) := by
    intro w huw hvw
    by_cases hw_u : u.1 = w.1
    · have hw_v : v.1 ≠ w.1 := fun h ↦ hfst (hw_u.trans h.symm)
      exact Or.inl ⟨eq_hcnOutsideNeighbor_of_adj_of_fst_ne hvw hw_v, hw_u.symm⟩
    · have hw_eq : w = hcnOutsideNeighbor u :=
        eq_hcnOutsideNeighbor_of_adj_of_fst_ne huw hw_u
      by_cases hw_v : v.1 = w.1
      · exact Or.inr ⟨hw_eq, hw_v.symm⟩
      · have hw_eq_v : w = hcnOutsideNeighbor v :=
          eq_hcnOutsideNeighbor_of_adj_of_fst_ne hvw hw_v
        have huv_eq := (hcnOutsideNeighbor_involutive n).injective (hw_eq.symm.trans hw_eq_v)
        exact (hfst (congrArg Prod.fst huv_eq)).elim
  have hnot_both : ¬ ((hcnGraph n).Adj u (hcnOutsideNeighbor v) ∧
      (hcnOutsideNeighbor v).1 = u.1 ∧
      (hcnGraph n).Adj v (hcnOutsideNeighbor u) ∧
      (hcnOutsideNeighbor u).1 = v.1) := by
    rintro ⟨hadj_uv, hv_fst, hadj_vu, hu_fst⟩
    rcases u with ⟨x, y₁⟩
    rcases v with ⟨y, x₂⟩
    dsimp only at hfst hv_fst hu_fst
    by_cases hxy₁ : x = y₁
    · rw [← hxy₁] at hu_fst hadj_uv
      have hy : y = bitCompl x := by simpa [hcnOutsideNeighbor] using hu_fst.symm
      by_cases hyx₂ : y = x₂
      · rw [← hyx₂] at hadj_uv
        have hout_v : hcnOutsideNeighbor (y, y) = (x, x) := by
          simp [hcnOutsideNeighbor, hy]
        rw [hout_v] at hadj_uv
        exact hadj_uv.ne rfl
      · have hx₂ : x₂ = x := by simpa [hcnOutsideNeighbor, hyx₂] using hv_fst
        rw [hx₂] at hadj_uv
        have hout_v : hcnOutsideNeighbor (y, x) = (x, y) :=
          hcnOutsideNeighbor_of_ne (u := (y, x)) hfst.symm
        rw [hout_v] at hadj_uv
        have hcube : (SimpleGraph.hypercubeGraph n).Adj x y :=
          (hcnGraph_adj_iff_of_fst_eq (u := (x, x)) (v := (x, y)) rfl).mp hadj_uv
        rw [hy] at hcube
        exact not_adj_hypercubeGraph_bitCompl hn x hcube
    · have hy₁ : y₁ = y := by simpa [hcnOutsideNeighbor, hxy₁] using hu_fst
      rw [hy₁] at hadj_uv hadj_vu
      have hout_u : hcnOutsideNeighbor (x, y) = (y, x) :=
        hcnOutsideNeighbor_of_ne (u := (x, y)) hfst
      by_cases hyx₂ : y = x₂
      · rw [← hyx₂] at hv_fst hadj_vu
        have hx : x = bitCompl y := by simpa [hcnOutsideNeighbor] using hv_fst.symm
        rw [hout_u] at hadj_vu
        have hcube : (SimpleGraph.hypercubeGraph n).Adj y x :=
          (hcnGraph_adj_iff_of_fst_eq (u := (y, y)) (v := (y, x)) rfl).mp hadj_vu
        rw [hx] at hcube
        exact not_adj_hypercubeGraph_bitCompl hn y hcube
      · have hx₂ : x₂ = x := by simpa [hcnOutsideNeighbor, hyx₂] using hv_fst
        rw [hx₂] at hadj_uv
        have hout_v : hcnOutsideNeighbor (y, x) = (x, y) :=
          hcnOutsideNeighbor_of_ne (u := (y, x)) hfst.symm
        rw [hout_v] at hadj_uv
        exact hadj_uv.ne rfl
  rcases hmem w₁ hu₁ hv₁ with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
    rcases hmem w₂ hu₂ hv₂ with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
  · rfl
  · exact (hnot_both ⟨hu₁, h1, hv₂, h2⟩).elim
  · exact (hnot_both ⟨hu₂, h2, hv₁, h1⟩).elim
  · rfl

/-- Decidable instance for nonemptiness of common neighborhoods in `hcnGraph n`. -/
instance instDecidableCommonNeighborsHcnGraphNonempty (n : ℕ)
    (u v : (Fin n → Bool) × (Fin n → Bool)) :
    Decidable ((hcnGraph n).commonNeighbors u v).Nonempty :=
  decidable_of_iff (∃ w, w ∈ (hcnGraph n).commonNeighbors u v) Iff.rfl

/-- Exact cardinality of the common neighborhood of any two distinct vertices `u ≠ v` in
`hcnGraph n` (`2 ≤ n`): `2` if `u` and `v` lie in the same cluster and have a common neighbor,
`1` if `u` and `v` lie in different clusters and have a common neighbor, and `0` otherwise. -/
theorem ncard_commonNeighbors_hcnGraph {n : ℕ} (hn : 2 ≤ n)
    {u v : (Fin n → Bool) × (Fin n → Bool)} (hne : u ≠ v) :
    ((hcnGraph n).commonNeighbors u v).ncard =
      if ((hcnGraph n).commonNeighbors u v).Nonempty then
        (if u.1 = v.1 then 2 else 1)
      else 0 := by
  by_cases hcn : ((hcnGraph n).commonNeighbors u v).Nonempty
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hcn).elim]
    by_cases hfst : u.1 = v.1
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hfst).elim]
      have himg := commonNeighbors_hcnGraph_eq_image_of_fst_eq hne hfst
      have hinj : Injective (fun z : Fin n → Bool ↦ (u.1, z)) :=
        fun _ _ h ↦ (Prod.mk.inj h).2
      have hne2 : u.2 ≠ v.2 := fun h2 ↦ hne (Prod.ext hfst h2)
      have hcn_cube : ((SimpleGraph.hypercubeGraph n).commonNeighbors u.2 v.2).Nonempty := by
        rw [himg] at hcn
        exact hcn.of_image
      rw [himg, Set.ncard_image_of_injective _ hinj,
        ncard_commonNeighbors_hypercubeGraph_eq_two hne2 hcn_cube]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hfst h).elim]
      have hle : ((hcnGraph n).commonNeighbors u v).ncard ≤ 1 :=
        Set.ncard_le_one_iff_subsingleton.mpr
          (subsingleton_commonNeighbors_hcnGraph_of_fst_ne hn hfst)
      obtain ⟨w, hw⟩ := hcn
      have hpos : 1 ≤ ((hcnGraph n).commonNeighbors u v).ncard :=
        Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem hw)
      omega
  · rw [ite_eq_right_iff.mpr fun h ↦ (hcn h).elim]
    rw [Set.not_nonempty_iff_eq_empty.mp hcn, Set.ncard_empty]

/-- Any two distinct vertices `u ≠ v` in `hcnGraph n` (`2 ≤ n`) share at most `2` common
neighbors. -/
theorem ncard_commonNeighbors_hcnGraph_le_two {n : ℕ} (hn : 2 ≤ n)
    {u v : (Fin n → Bool) × (Fin n → Bool)} (hne : u ≠ v) :
    ((hcnGraph n).commonNeighbors u v).ncard ≤ 2 := by
  rw [ncard_commonNeighbors_hcnGraph hn hne]
  split_ifs <;> omega

/-! ### Non-degenerate witnesses on $\mathrm{HCN}_2$ -/

/-- Concrete structural witness on $\mathrm{HCN}_2$: `hcnGraph 2` has `16` vertices, is `3`-regular,
connected, triangle-free, and its crossing subgraph `hcnCrossingSubgraph 2` is a perfect
matching. -/
theorem hcnGraph_two_structural_witness :
    Fintype.card ((Fin 2 → Bool) × (Fin 2 → Bool)) = 16 ∧
      (hcnGraph 2).IsRegularOfDegree 3 ∧
      (hcnGraph 2).Connected ∧
      (hcnGraph 2).CliqueFree 3 ∧
      (hcnCrossingSubgraph 2).IsPerfectMatching :=
  ⟨card_hcnVertex 2,
    isRegularOfDegree_hcnGraph (by decide),
    connected_hcnGraph 2,
    cliqueFree_three_hcnGraph 2,
    isPerfectMatching_hcnCrossingSubgraph (by decide)⟩

end Papers.arxiv_1812_00004
