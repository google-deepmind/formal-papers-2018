module

/- Source paper attribution (adapted work):
Title: Spectral bounds for non-uniform hypergraphs using weighted clique expansion
Authors: Ashwin Guha, Ambedkar Dukkipati
Source: https://arxiv.org/abs/1808.04553 (arXiv:1808.04553v1, 2018-08-14)
Copyright: Copyright © 2018 Ashwin Guha and Ambedkar Dukkipati
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
Warranty: Provided without warranties (see CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: No endorsement by the original authors or licensors is implied. -/

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.Combinatorics.Hypergraph.SpectralTensor

/-!
# Weighted Clique Expansion, Laplacian Degrees, and Rank Inequalities

This module formalizes the foundational definitions, weighted clique expansion adjacency and
Laplacian matrices, Laplacian degree identities, rank-degree inequalities, and Dirichlet quadratic
form from Section 1 of Guha and Dukkipati (`arXiv:1808.04553v1`).

## Main declarations

- **Minimum rank**: `Papers.arxiv_1808_04553.minRank`, `minRank_def`, `bot_minRank`,
  `trivialOn_minRank`, `minRank_le_of_mem`, `minRank_le_maxRank`, `isUniform_minRank_eq`.
- **Weighted clique adjacency matrix**: `cliqueAdjCount`, `cliqueAdjCount_def`,
  `cliqueAdjCount_self`, `cliqueAdjCount_of_ne`, `cliqueAdjCount_of_ne_decidable`,
  `cliqueAdjCount_comm`, `cliqueAdjMatrix`, `cliqueAdjMatrix_def`, `cliqueAdjMatrix_apply_self`,
  `cliqueAdjMatrix_apply_of_ne`, `cliqueAdjMatrix_apply`,
  `cliqueAdjMatrix_apply_eq_cliqueAdjCount`, `isSymm_cliqueAdjMatrix`,
  `isHermitian_cliqueAdjMatrix`, `cliqueAdjMatrix_nonneg`,
  `cliqueAdjMatrix_pos_iff_primalGraph_adj`.
- **Laplacian degree & inequalities**: `cliqueLapDeg`, `cliqueLapDeg_def`,
  `cliqueLapDeg_eq_outWeight`, `outWeight_cliqueAdjMatrix`, `cliqueLapDeg_nonneg`,
  `cliqueLapDeg_pos_iff`, `cliqueLapDeg_eq_sum_card_sub_degree`, `isUniform_cliqueLapDeg_eq`,
  `minRank_sub_one_mul_degree_le_cliqueLapDeg`, `cliqueLapDeg_le_maxRank_sub_one_mul_degree`,
  `exists_degree_lt_and_cliqueLapDeg_gt`.
- **Weighted clique Laplacian matrix**: `cliqueLapMatrix`, `cliqueLapMatrix_def`,
  `cliqueLapMatrix_apply_self`, `cliqueLapMatrix_apply_of_ne`, `cliqueLapMatrix_apply`,
  `isSymm_cliqueLapMatrix`, `isHermitian_cliqueLapMatrix`, `posSemidef_cliqueLapMatrix`,
  `cliqueLapMatrix_mulVec_one`, `cliqueLapMatrix_mulVec_apply`, `dotProduct_cliqueLapMatrix_mulVec`.

## Source correspondence

- `fs_conf_05.tex` (`arXiv:1808.04553v1`), Section 1 (lines 76–94):
  - `minRank`, `cliqueAdjMatrix`, `cliqueLapDeg`, `cliqueLapDeg_eq_sum_card_sub_degree`,
    `isUniform_cliqueLapDeg_eq`, `minRank_sub_one_mul_degree_le_cliqueLapDeg`,
    `cliqueLapDeg_le_maxRank_sub_one_mul_degree`, `exists_degree_lt_and_cliqueLapDeg_gt`,
    `cliqueLapMatrix`.

## Implementation notes

- **Piecewise notation for `A_{ij}`**: `fs_conf_05.tex` displays a third `0 otherwise` branch
  alongside `i = j` and `i, j ∈ e_ℓ`, matching the standard definition giving the number of
  hyperedges containing both `i` and `j` when `i ≠ j` and `0` on the diagonal.
- **Totalized rank bounds**: when `E(H) = ∅`, `minRank` and `maxRank` totalize to `0`
  (`sInf ∅ = 0`, `sSup ∅ = 0`), while all degrees and Laplacian degrees are `0`, so the rank
  inequalities hold unconditionally; `minRank_le_maxRank` requires `E(H).Finite`.
-/

@[expose] public section

open scoped Finset Matrix

namespace Papers.arxiv_1808_04553

open Hypergraph

/-! ### 1. Minimum Rank -/

section MinRank

variable {V : Type*}

/-- The *minimum rank* of a hypergraph `H`: the infimum `sInf (Set.ncard '' E(H))` of the natural
cardinalities of its hyperedges (`0` when `E(H) = ∅`). -/
noncomputable def minRank (H : Hypergraph V) : ℕ :=
  sInf (Set.ncard '' E(H))

/-- Definitional unfolding of `Papers.arxiv_1808_04553.minRank`. -/
lemma minRank_def (H : Hypergraph V) : minRank H = sInf (Set.ncard '' E(H)) := rfl

/-- The empty hypergraph `⊥` has minimum rank `0`. -/
@[simp]
theorem bot_minRank : minRank (⊥ : Hypergraph V) = 0 := by
  simp [minRank_def]

/-- The edgeless hypergraph `trivialOn s` has minimum rank `0`. -/
@[simp]
theorem trivialOn_minRank (s : Set V) : minRank (trivialOn s) = 0 := by
  simp [minRank_def]

/-- Every hyperedge `e ∈ E(H)` has natural cardinality at least `minRank H`. -/
theorem minRank_le_of_mem {H : Hypergraph V} {e : Set V} (he : e ∈ E(H)) :
    minRank H ≤ e.ncard :=
  Nat.sInf_le (Set.mem_image_of_mem Set.ncard he)

/-- In a hypergraph with finitely many hyperedges, `minRank H ≤ H.maxRank`. -/
theorem minRank_le_maxRank {H : Hypergraph V} (hE : E(H).Finite) :
    minRank H ≤ H.maxRank := by
  rcases E(H).eq_empty_or_nonempty with hemp | ⟨e, he⟩
  · simp [minRank_def, maxRank_def, hemp]
  · exact (minRank_le_of_mem he).trans (H.le_maxRank_of_mem hE he)

/-- Every nonempty `r`-uniform hypergraph has minimum rank `r`. -/
theorem isUniform_minRank_eq {H : Hypergraph V} {r : ℕ} (hu : H.IsUniform r)
    (hne : E(H).Nonempty) : minRank H = r := by
  have himg : Set.ncard '' E(H) = {r} := by
    ext k
    simp only [Set.mem_image, Set.mem_singleton_iff]
    refine ⟨fun ⟨e, he, hk⟩ ↦ hk.symm.trans (hu.ncard_eq he), fun hk ↦ ?_⟩
    obtain ⟨e, he⟩ := hne
    exact ⟨e, he, (hu.ncard_eq he).trans hk.symm⟩
  rw [minRank_def, himg, csInf_singleton]

end MinRank

/-! ### 2. Weighted Clique Adjacency Matrix -/

section CliqueAdjMatrix

variable {V : Type*} [Fintype V]

/-- The number of hyperedges of `H` containing both distinct vertices `i` and `j` (`0` when
`i = j`). -/
noncomputable def cliqueAdjCount (H : Hypergraph V) (i j : V) : ℕ := by
  classical exact if i = j then 0 else (H.edgeFinset.filter fun e ↦ i ∈ e ∧ j ∈ e).card

/-- Definitional unfolding of `Papers.arxiv_1808_04553.cliqueAdjCount`. -/
lemma cliqueAdjCount_def (H : Hypergraph V) (i j : V) :
    cliqueAdjCount H i j =
      by classical exact if i = j then 0 else (H.edgeFinset.filter fun e ↦ i ∈ e ∧ j ∈ e).card :=
  rfl

@[simp, grind =]
theorem cliqueAdjCount_self (H : Hypergraph V) (i : V) : cliqueAdjCount H i i = 0 := by
  classical simp [cliqueAdjCount_def]

theorem cliqueAdjCount_of_ne (H : Hypergraph V) {i j : V} (hij : i ≠ j) :
    cliqueAdjCount H i j =
      by classical exact (H.edgeFinset.filter fun e ↦ i ∈ e ∧ j ∈ e).card := by
  classical simp [cliqueAdjCount_def, hij]

/-- On a decidable vertex type, `cliqueAdjCount H i j` (`i ≠ j`) evaluates with the caller's
`DecidableEq V` instance. -/
theorem cliqueAdjCount_of_ne_decidable [DecidableEq V] (H : Hypergraph V) {i j : V}
    (hij : i ≠ j) :
    cliqueAdjCount H i j = (H.edgeFinset.filter fun e ↦ i ∈ e ∧ j ∈ e).card := by
  rw [cliqueAdjCount_of_ne H hij]
  congr 1
  exact Finset.filter_congr_decidable _ _ _

/-- Symmetry of `cliqueAdjCount`. -/
theorem cliqueAdjCount_comm (H : Hypergraph V) (i j : V) :
    cliqueAdjCount H i j = cliqueAdjCount H j i := by
  classical
  simp only [cliqueAdjCount_def, eq_comm (a := i) (b := j)]
  split_ifs
  · rfl
  · congr 1; ext e; simp [and_comm]

/-- The weighted clique expansion adjacency matrix `A(H)` over `R`: `A(H) i i = 0`, and for
`i ≠ j`, `A(H) i j` is the number of hyperedges containing both `i` and `j`, cast to `R`. -/
noncomputable def cliqueAdjMatrix (H : Hypergraph V) (R : Type*) [Zero R] [NatCast R] :
    Matrix V V R := by
  classical
  exact Matrix.of fun i j ↦
    if i = j then 0 else ((H.edgeFinset.filter fun e ↦ i ∈ e ∧ j ∈ e).card : R)

/-- Definitional unfolding of `Papers.arxiv_1808_04553.cliqueAdjMatrix`. -/
lemma cliqueAdjMatrix_def (H : Hypergraph V) (R : Type*) [Zero R] [NatCast R] :
    cliqueAdjMatrix H R = by
      classical
      exact Matrix.of fun i j ↦
        if i = j then 0 else ((H.edgeFinset.filter fun e ↦ i ∈ e ∧ j ∈ e).card : R) :=
  rfl

@[simp, grind =]
theorem cliqueAdjMatrix_apply_self {R : Type*} [Zero R] [NatCast R] (H : Hypergraph V) (i : V) :
    cliqueAdjMatrix H R i i = 0 := by
  classical simp [cliqueAdjMatrix_def]

theorem cliqueAdjMatrix_apply_of_ne {R : Type*} [Zero R] [NatCast R] (H : Hypergraph V)
    {i j : V} (hij : i ≠ j) :
    cliqueAdjMatrix H R i j =
      by classical exact ((H.edgeFinset.filter fun e ↦ i ∈ e ∧ j ∈ e).card : R) := by
  classical simp [cliqueAdjMatrix_def, hij]

theorem cliqueAdjMatrix_apply {R : Type*} [Zero R] [NatCast R] (H : Hypergraph V) (i j : V) :
    cliqueAdjMatrix H R i j =
      by classical exact
        if i = j then 0 else ((H.edgeFinset.filter fun e ↦ i ∈ e ∧ j ∈ e).card : R) :=
  rfl

/-- Relating `cliqueAdjMatrix H R i j` to the natural-number count `cliqueAdjCount H i j`. -/
theorem cliqueAdjMatrix_apply_eq_cliqueAdjCount {R : Type*} [AddMonoidWithOne R]
    (H : Hypergraph V) (i j : V) :
    cliqueAdjMatrix H R i j = (cliqueAdjCount H i j : R) := by
  classical
  rw [cliqueAdjMatrix_apply, cliqueAdjCount_def]
  split_ifs <;> simp

/-- The weighted clique adjacency matrix `cliqueAdjMatrix H R` is symmetric. -/
theorem isSymm_cliqueAdjMatrix (H : Hypergraph V) (R : Type*) [Zero R] [NatCast R] :
    (cliqueAdjMatrix H R).IsSymm := by
  classical
  ext i j
  simp only [Matrix.transpose_apply, cliqueAdjMatrix_apply, eq_comm (a := j) (b := i)]
  split_ifs
  · rfl
  · congr 2; ext e; simp [and_comm]

/-- The weighted clique adjacency matrix `cliqueAdjMatrix H R` is Hermitian whenever `R` is a
non-associative semiring with star. -/
theorem isHermitian_cliqueAdjMatrix (H : Hypergraph V) (R : Type*)
    [NonAssocSemiring R] [StarRing R] : (cliqueAdjMatrix H R).IsHermitian := by
  classical
  ext i j
  simp only [Matrix.conjTranspose_apply, cliqueAdjMatrix_apply, eq_comm (a := j) (b := i)]
  split_ifs
  · simp
  · rw [star_natCast]; congr 2; ext e; simp [and_comm]

/-- Every entry of `cliqueAdjMatrix H R` is nonnegative in an ordered semiring. -/
theorem cliqueAdjMatrix_nonneg {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (H : Hypergraph V) (i j : V) : 0 ≤ cliqueAdjMatrix H R i j := by
  classical
  rw [cliqueAdjMatrix_apply]
  split_ifs
  · exact le_rfl
  · exact Nat.cast_nonneg _

/-- An entry `cliqueAdjMatrix H ℝ i j` is strictly positive if and only if `i` and `j` are
adjacent in the primal graph `H.primalGraph`. -/
theorem cliqueAdjMatrix_pos_iff_primalGraph_adj (H : Hypergraph V) (i j : V) :
    0 < cliqueAdjMatrix H ℝ i j ↔ H.primalGraph.Adj i j := by
  classical
  rw [cliqueAdjMatrix_apply, primalGraph_adj]
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right hij]
    simp only [Nat.cast_pos, Finset.card_pos, Finset.Nonempty, Finset.mem_filter, mem_edgeFinset]
    refine ⟨?_, fun ⟨_, e, heE, hi, hj⟩ ↦ ?_⟩
    · rintro ⟨e, heE, hi, hj⟩
      exact ⟨hij, (e : Set V), heE, Finset.mem_coe.mpr hi, Finset.mem_coe.mpr hj⟩
    · have hef : e.Finite := H.finite_of_mem_edgeSet (Set.toFinite V(H)) heE
      exact ⟨hef.toFinset, by simpa using heE, by simpa using hi, by simpa using hj⟩

end CliqueAdjMatrix

/-! ### 3. Laplacian Degrees and Rank-Degree Inequalities -/

section CliqueLapDeg

variable {V : Type*} [Fintype V]

/-- The *Laplacian degree* `δ_i = ∑ j, A_{ij}` of a vertex `i` in `H`, computed from the weighted
clique adjacency matrix `cliqueAdjMatrix H R`. -/
noncomputable def cliqueLapDeg (H : Hypergraph V) (R : Type*) [AddCommMonoid R] [NatCast R]
    (i : V) : R :=
  ∑ j : V, cliqueAdjMatrix H R i j

/-- Definitional unfolding of `Papers.arxiv_1808_04553.cliqueLapDeg`. -/
lemma cliqueLapDeg_def (H : Hypergraph V) (R : Type*) [AddCommMonoid R] [NatCast R] (i : V) :
    cliqueLapDeg H R i = ∑ j : V, cliqueAdjMatrix H R i j := rfl

/-- The Laplacian degree `cliqueLapDeg H R i` equals the out-weight
`(cliqueAdjMatrix H R).outWeight i`. -/
theorem cliqueLapDeg_eq_outWeight {R : Type*} [AddCommMonoid R] [NatCast R]
    (H : Hypergraph V) (i : V) :
    cliqueLapDeg H R i = (cliqueAdjMatrix H R).outWeight i := rfl

/-- Simplification of `(cliqueAdjMatrix H R).outWeight i` to `cliqueLapDeg H R i`. -/
@[simp, grind =]
theorem outWeight_cliqueAdjMatrix {R : Type*} [AddCommMonoid R] [NatCast R]
    (H : Hypergraph V) (i : V) :
    (cliqueAdjMatrix H R).outWeight i = cliqueLapDeg H R i := rfl

/-- Every Laplacian degree `cliqueLapDeg H R i` is nonnegative in an ordered semiring. -/
theorem cliqueLapDeg_nonneg {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (H : Hypergraph V) (i : V) : 0 ≤ cliqueLapDeg H R i :=
  Finset.sum_nonneg fun j _ ↦ cliqueAdjMatrix_nonneg H i j

/-- The Laplacian degree `cliqueLapDeg H ℝ i` is strictly positive if and only if `i` has a
neighbor in the primal graph `H.primalGraph`. -/
theorem cliqueLapDeg_pos_iff (H : Hypergraph V) (i : V) :
    0 < cliqueLapDeg H ℝ i ↔ ∃ j : V, H.primalGraph.Adj i j := by
  rw [cliqueLapDeg_def, Finset.sum_pos_iff_of_nonneg (fun j _ ↦ cliqueAdjMatrix_nonneg H i j)]
  simp [cliqueAdjMatrix_pos_iff_primalGraph_adj H]

private lemma cliqueLapDeg_nat_eq_sum_card_sub_one (H : Hypergraph V) (i : V) :
    cliqueLapDeg H ℕ i = ∑ e ∈ H.incEdgeFinset i, (e.card - 1) := by
  classical
  rw [cliqueLapDeg_def]
  have hterm : ∀ j : V, cliqueAdjMatrix H ℕ i j =
      if i = j then 0 else ∑ e ∈ H.incEdgeFinset i, if j ∈ e then 1 else 0 := fun j ↦ by
    rw [cliqueAdjMatrix_apply]
    split_ifs with hij
    · rfl
    · rw [Finset.card_filter, incEdgeFinset_def, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hie : i ∈ e <;> by_cases hje : j ∈ e <;> simp [hie, hje]
  simp_rw [hterm]
  calc ∑ j : V, (if i = j then 0 else ∑ e ∈ H.incEdgeFinset i, if j ∈ e then 1 else 0)
      = ∑ j ∈ Finset.univ.erase i, ∑ e ∈ H.incEdgeFinset i, if j ∈ e then 1 else 0 := by
        rw [← Finset.add_sum_erase Finset.univ
          (fun j ↦ if i = j then 0 else ∑ e ∈ H.incEdgeFinset i, if j ∈ e then 1 else 0)
          (Finset.mem_univ i)]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [ite_eq_right (Finset.mem_erase.mp hj).1.symm]
    _ = ∑ e ∈ H.incEdgeFinset i, ∑ j ∈ Finset.univ.erase i, if j ∈ e then 1 else 0 :=
        Finset.sum_comm
    _ = ∑ e ∈ H.incEdgeFinset i, (e.card - 1) := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have hie : i ∈ e := (mem_incEdgeFinset.mp he).2
        rw [← Finset.card_filter,
          show (Finset.univ.erase i).filter (fun j ↦ j ∈ e) = e.erase i by
            ext j; simp [and_comm],
          Finset.card_erase_of_mem hie]

/-- Exact formula for the Laplacian degree of a vertex in any hypergraph:
`δ_i = (∑ e ∈ H.incEdgeFinset i, |e|) - d_i`. -/
theorem cliqueLapDeg_eq_sum_card_sub_degree {R : Type*} [Ring R] (H : Hypergraph V) (i : V) :
    cliqueLapDeg H R i = (∑ e ∈ H.incEdgeFinset i, (e.card : R)) - (H.degree i : R) := by
  classical
  have hcast : cliqueLapDeg H R i = (cliqueLapDeg H ℕ i : R) := by
    simp only [cliqueLapDeg_def, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [cliqueAdjMatrix_apply_eq_cliqueAdjCount, Nat.cast_id]
  have hsum : (∑ e ∈ H.incEdgeFinset i, ((e.card - 1 : ℕ) : R)) =
      (∑ e ∈ H.incEdgeFinset i, (e.card : R)) - (H.degree i : R) := by
    rw [← H.card_incEdgeFinset i, ← Nat.cast_sum, ← Nat.cast_sum]
    have hcongr : ∑ e ∈ H.incEdgeFinset i, (e.card - 1) + #(H.incEdgeFinset i) =
        ∑ e ∈ H.incEdgeFinset i, e.card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hpos : 1 ≤ e.card := Finset.card_pos.mpr ⟨i, (mem_incEdgeFinset.mp he).2⟩
      omega
    have hcast_eq := congrArg (Nat.cast (R := R)) hcongr
    rw [Nat.cast_add] at hcast_eq
    exact eq_sub_of_add_eq hcast_eq
  rw [hcast, cliqueLapDeg_nat_eq_sum_card_sub_one, Nat.cast_sum, hsum]

/-- For a `k`-uniform hypergraph, `cliqueLapDeg H R i = ((k : R) - 1) * (H.degree i : R)`. -/
theorem isUniform_cliqueLapDeg_eq {R : Type*} [Ring R] {H : Hypergraph V} {k : ℕ}
    (hu : H.IsUniform k) (i : V) :
    cliqueLapDeg H R i = ((k : R) - 1) * (H.degree i : R) := by
  rw [cliqueLapDeg_eq_sum_card_sub_degree H]
  have hsum : ∑ e ∈ H.incEdgeFinset i, (e.card : R) = (k : R) * (H.degree i : R) := by
    have hcongr : ∀ e ∈ H.incEdgeFinset i, (e.card : R) = (k : R) := fun e he ↦ by
      rw [hu.card_eq_of_mem_edgeFinset (mem_edgeFinset.mpr (mem_incEdgeFinset.mp he).1)]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, H.card_incEdgeFinset i, nsmul_eq_mul,
      ← Nat.cast_mul, Nat.mul_comm, Nat.cast_mul]
  rw [hsum, sub_mul, one_mul]

/-- Lower rank-degree inequality: `(k_min - 1) * d_i ≤ δ_i`. -/
theorem minRank_sub_one_mul_degree_le_cliqueLapDeg (H : Hypergraph V) (i : V) :
    ((minRank H : ℝ) - 1) * (H.degree i : ℝ) ≤ cliqueLapDeg H ℝ i := by
  rw [cliqueLapDeg_eq_sum_card_sub_degree H]
  have hle : (minRank H : ℝ) * (H.degree i : ℝ) ≤ ∑ e ∈ H.incEdgeFinset i, (e.card : ℝ) := by
    calc (minRank H : ℝ) * (H.degree i : ℝ)
        = ∑ _e ∈ H.incEdgeFinset i, (minRank H : ℝ) := by
          rw [Finset.sum_const, H.card_incEdgeFinset i, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ H.incEdgeFinset i, (e.card : ℝ) := Finset.sum_le_sum fun e he ↦ by
          have hmin : minRank H ≤ (e : Set V).ncard :=
            minRank_le_of_mem (mem_incEdgeFinset.mp he).1
          rw [Set.ncard_coe_finset] at hmin
          exact Nat.cast_le.mpr hmin
  linarith

/-- Upper rank-degree inequality: `δ_i ≤ (k_max - 1) * d_i`. -/
theorem cliqueLapDeg_le_maxRank_sub_one_mul_degree (H : Hypergraph V) (i : V) :
    cliqueLapDeg H ℝ i ≤ ((H.maxRank : ℝ) - 1) * (H.degree i : ℝ) := by
  rw [cliqueLapDeg_eq_sum_card_sub_degree H]
  have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet (Set.toFinite V(H))
  have hle : ∑ e ∈ H.incEdgeFinset i, (e.card : ℝ) ≤ (H.maxRank : ℝ) * (H.degree i : ℝ) := by
    calc ∑ e ∈ H.incEdgeFinset i, (e.card : ℝ)
        ≤ ∑ _e ∈ H.incEdgeFinset i, (H.maxRank : ℝ) := Finset.sum_le_sum fun e he ↦ by
          have hmax : (e : Set V).ncard ≤ H.maxRank :=
            H.le_maxRank_of_mem hE (mem_incEdgeFinset.mp he).1
          rw [Set.ncard_coe_finset] at hmax
          exact Nat.cast_le.mpr hmax
      _ = (H.maxRank : ℝ) * (H.degree i : ℝ) := by
          rw [Finset.sum_const, H.card_incEdgeFinset i, nsmul_eq_mul, mul_comm]
  linarith

/-- Non-uniform separation witness: the vertex maximizing combinatorial degree need not maximize
Laplacian degree. On `Fin 5` with edges `{{0, 1}, {0, 2}, {0, 3}, {1, 2, 3, 4}}`, vertex `0` attains
`H.maxDegree = 3 > 2 = H.degree 1`, yet `cliqueLapDeg H ℝ 0 = 3 < 4 = cliqueLapDeg H ℝ 1`. -/
theorem exists_degree_lt_and_cliqueLapDeg_gt :
    ∃ (H : Hypergraph (Fin 5)) (u v : Fin 5),
      H.degree v = H.maxDegree ∧ H.degree u < H.degree v ∧
        cliqueLapDeg H ℝ v < cliqueLapDeg H ℝ u := by
  let H : Hypergraph (Fin 5) :=
    { vertexSet := Set.univ
      edgeSet := {{0, 1}, {0, 2}, {0, 3}, {1, 2, 3, 4}}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  have hmemE : ∀ s : Finset (Fin 5),
      (s : Set (Fin 5)) ∈ E(H) ↔ s = {0, 1} ∨ s = {0, 2} ∨ s = {0, 3} ∨ s = {1, 2, 3, 4} := by
    intro s
    simp only [H, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h | h | h)
      · exact Or.inl (Finset.coe_injective (by simpa using h))
      · exact Or.inr (Or.inl (Finset.coe_injective (by simpa using h)))
      · exact Or.inr (Or.inr (Or.inl (Finset.coe_injective (by simpa using h))))
      · exact Or.inr (Or.inr (Or.inr (Finset.coe_injective (by simpa using h))))
    · rintro (rfl | rfl | rfl | rfl) <;> simp
  have hinc0 : H.incEdgeFinset 0 = {{0, 1}, {0, 2}, {0, 3}} := by
    ext s
    rw [mem_incEdgeFinset, hmemE s]
    refine ⟨fun ⟨hs, h0⟩ ↦ ?_, fun hs ↦ ?_⟩
    · rcases hs with rfl | rfl | rfl | rfl <;> simp_all
    · rcases (by simpa using hs : s = {0, 1} ∨ s = {0, 2} ∨ s = {0, 3}) with rfl | rfl | rfl <;>
        simp
  have hinc1 : H.incEdgeFinset 1 = {{0, 1}, {1, 2, 3, 4}} := by
    ext s
    rw [mem_incEdgeFinset, hmemE s]
    refine ⟨fun ⟨hs, h1⟩ ↦ ?_, fun hs ↦ ?_⟩
    · rcases hs with rfl | rfl | rfl | rfl <;> simp_all
    · rcases (by simpa using hs : s = {0, 1} ∨ s = {1, 2, 3, 4}) with rfl | rfl <;> simp
  have hdeg_le : ∀ w : Fin 5, H.degree w ≤ 3 := fun w ↦ by
    rw [← H.card_incEdgeFinset w]
    have hsub : H.incEdgeFinset w ⊆ {{0, 1}, {0, 2}, {0, 3}, {1, 2, 3, 4}} := by
      intro s hs; rw [mem_incEdgeFinset, hmemE s] at hs; simp [hs.1]
    have hw_not : ∃ t ∈ ({{0, 1}, {0, 2}, {0, 3}, {1, 2, 3, 4}} : Finset (Finset (Fin 5))),
        t ∉ H.incEdgeFinset w := by
      fin_cases w
      · exact ⟨{1, 2, 3, 4}, by decide, fun h ↦ by simp [mem_incEdgeFinset] at h⟩
      · exact ⟨{0, 2}, by decide, fun h ↦ by simp [mem_incEdgeFinset] at h⟩
      · exact ⟨{0, 1}, by decide, fun h ↦ by simp [mem_incEdgeFinset] at h⟩
      · exact ⟨{0, 1}, by decide, fun h ↦ by simp [mem_incEdgeFinset] at h⟩
      · exact ⟨{0, 1}, by decide, fun h ↦ by simp [mem_incEdgeFinset] at h⟩
    rcases hw_not with ⟨t, ht1, ht2⟩
    have hss : H.incEdgeFinset w ⊂ {{0, 1}, {0, 2}, {0, 3}, {1, 2, 3, 4}} :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ht2 (heq ▸ ht1)⟩
    have hlt := Finset.card_lt_card hss
    have h4 : (#({{0, 1}, {0, 2}, {0, 3}, {1, 2, 3, 4}} : Finset (Finset (Fin 5)))) = 4 := by
      decide
    omega
  have hdeg0 : H.degree 0 = 3 := by rw [← H.card_incEdgeFinset 0, hinc0]; decide
  have hdeg1 : H.degree 1 = 2 := by rw [← H.card_incEdgeFinset 1, hinc1]; decide
  have hmax : H.maxDegree = 3 := by
    rw [maxDegree_def]
    have hle : H.degree 0 ≤ sSup (H.degree '' V(H)) :=
      le_csSup (Set.toFinite _).bddAbove (Set.mem_image_of_mem H.degree (Set.mem_univ 0))
    have hge : sSup (H.degree '' V(H)) ≤ 3 := by
      refine csSup_le (Set.Nonempty.image H.degree Set.univ_nonempty) ?_
      rintro _ ⟨w, -, rfl⟩
      exact hdeg_le w
    omega
  have hlap0 : cliqueLapDeg H ℝ 0 = 3 := by
    rw [cliqueLapDeg_eq_sum_card_sub_degree H, hinc0, hdeg0]
    have hsum0 : (∑ e ∈ ({{0, 1}, {0, 2}, {0, 3}} : Finset (Finset (Fin 5))), e.card) = 6 := by
      decide
    rw [← Nat.cast_sum, hsum0]
    norm_num
  have hlap1 : cliqueLapDeg H ℝ 1 = 4 := by
    rw [cliqueLapDeg_eq_sum_card_sub_degree H, hinc1, hdeg1]
    have hsum1 : (∑ e ∈ ({{0, 1}, {1, 2, 3, 4}} : Finset (Finset (Fin 5))), e.card) = 6 := by
      decide
    rw [← Nat.cast_sum, hsum1]
    norm_num
  refine ⟨H, 1, 0, hdeg0.trans hmax.symm, by omega, by linarith⟩

end CliqueLapDeg

/-! ### 4. Weighted Clique Laplacian Matrix and Dirichlet Quadratic Form -/

section CliqueLapMatrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The weighted clique Laplacian matrix `L(H) = diag(δ) - A(H)` of `H`, defined as the
out-Laplacian `(cliqueAdjMatrix H R).outLaplacian`. -/
noncomputable def cliqueLapMatrix (H : Hypergraph V) (R : Type*) [Ring R] : Matrix V V R :=
  (cliqueAdjMatrix H R).outLaplacian

/-- Definitional unfolding of `Papers.arxiv_1808_04553.cliqueLapMatrix`. -/
lemma cliqueLapMatrix_def (H : Hypergraph V) (R : Type*) [Ring R] :
    cliqueLapMatrix H R = (cliqueAdjMatrix H R).outLaplacian := rfl

theorem cliqueLapMatrix_apply_self {R : Type*} [Ring R] (H : Hypergraph V) (i : V) :
    cliqueLapMatrix H R i i = cliqueLapDeg H R i := by
  rw [cliqueLapMatrix_def, Matrix.outLaplacian_diag, cliqueAdjMatrix_apply_self, sub_zero,
    outWeight_cliqueAdjMatrix]

theorem cliqueLapMatrix_apply_of_ne {R : Type*} [Ring R] (H : Hypergraph V) {i j : V}
    (hij : i ≠ j) : cliqueLapMatrix H R i j = -cliqueAdjMatrix H R i j := by
  rw [cliqueLapMatrix_def, Matrix.outLaplacian_apply_of_ne _ hij]

@[simp, grind =]
theorem cliqueLapMatrix_apply {R : Type*} [Ring R] (H : Hypergraph V) (i j : V) :
    cliqueLapMatrix H R i j =
      if i = j then cliqueLapDeg H R i else -cliqueAdjMatrix H R i j := by
  by_cases hij : i = j
  · subst hij; simp [cliqueLapMatrix_apply_self]
  · simp [cliqueLapMatrix_apply_of_ne, hij]

/-- The weighted clique Laplacian matrix `cliqueLapMatrix H R` is symmetric. -/
theorem isSymm_cliqueLapMatrix (H : Hypergraph V) (R : Type*) [Ring R] :
    (cliqueLapMatrix H R).IsSymm := by
  rw [cliqueLapMatrix_def, Matrix.isSymm_outLaplacian_iff]
  exact isSymm_cliqueAdjMatrix H R

/-- The weighted clique Laplacian matrix `cliqueLapMatrix H R` is Hermitian whenever `R` is a ring
with star. -/
theorem isHermitian_cliqueLapMatrix (H : Hypergraph V) (R : Type*) [Ring R] [StarRing R] :
    (cliqueLapMatrix H R).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, cliqueLapMatrix_apply, eq_comm (a := j) (b := i)]
  split_ifs with h
  · subst h
    simp only [cliqueLapDeg_def, star_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := congrFun (congrFun (isHermitian_cliqueAdjMatrix H R).eq i) k
    have hsym := (isSymm_cliqueAdjMatrix H R).apply i k
    simp only [Matrix.conjTranspose_apply] at hk
    rw [hsym] at hk
    exact hk
  · have h' := congrFun (congrFun (isHermitian_cliqueAdjMatrix H R).eq i) j
    simp only [Matrix.conjTranspose_apply] at h'
    rw [star_neg, h']

/-- The real weighted clique Laplacian matrix `cliqueLapMatrix H ℝ` is positive semidefinite. -/
theorem posSemidef_cliqueLapMatrix (H : Hypergraph V) : (cliqueLapMatrix H ℝ).PosSemidef := by
  rw [cliqueLapMatrix_def, ← Matrix.symOutLaplacian_eq_of_isSymm (isSymm_cliqueAdjMatrix H ℝ)]
  exact Matrix.posSemidef_symOutLaplacian_of_isWeightBalanced (cliqueAdjMatrix_nonneg H)
    (isSymm_cliqueAdjMatrix H ℝ).isWeightBalanced

/-- The all-ones vector lies in the kernel of `cliqueLapMatrix H R`. -/
theorem cliqueLapMatrix_mulVec_one (H : Hypergraph V) (R : Type*) [Ring R] :
    cliqueLapMatrix H R *ᵥ 1 = 0 :=
  (cliqueAdjMatrix H R).outLaplacian_mulVec_const 1

/-- Coordinatewise action of `cliqueLapMatrix H R` on a vector `x : V → R`. -/
theorem cliqueLapMatrix_mulVec_apply {R : Type*} [Ring R] (H : Hypergraph V) (x : V → R)
    (i : V) :
    (cliqueLapMatrix H R *ᵥ x) i = ∑ j : V, cliqueAdjMatrix H R i j * (x i - x j) :=
  (cliqueAdjMatrix H R).outLaplacian_mulVec_apply x i

/-- Dirichlet quadratic form identity for `cliqueLapMatrix H ℝ`. -/
theorem dotProduct_cliqueLapMatrix_mulVec (H : Hypergraph V) (x : V → ℝ) :
    x ⬝ᵥ (cliqueLapMatrix H ℝ *ᵥ x) =
      (2 : ℝ)⁻¹ * ∑ i : V, ∑ j : V, cliqueAdjMatrix H ℝ i j * (x i - x j) ^ 2 :=
  Matrix.dotProduct_outLaplacian_mulVec_eq_dirichlet
    (isSymm_cliqueAdjMatrix H ℝ).isWeightBalanced x

end CliqueLapMatrix

end Papers.arxiv_1808_04553
