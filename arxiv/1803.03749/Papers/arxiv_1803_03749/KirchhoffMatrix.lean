module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Petrunin, "Counting trees in a
   graph", arXiv:1803.03749 (v1), https://arxiv.org/abs/1803.03749v1, DOI:
   https://doi.org/10.4213/kvant20180902. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1803_03749.SpanningTrees
public import Papers.arxiv_1803_03749.Determinants
public import PaperLib.Combinatorics.ElectricalNetwork.SpanningTrees
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Graphs as Matrices (§4 of *Counting trees in a graph*)

Formalization of Section 4 (*Графы как матрицы*, `trees.tex` lines 391–540) of Anton Petrunin's
*"Counting trees in a graph"* (`arXiv:1803.03749v1`) under standard Lean axioms:

- **Adjacency matrix $A_\Gamma$, Kirchhoff Laplacian $A'$, and Kirchhoff minor $K_\Gamma$**:
  `multigraphAdjMatrix`, `kirchhoffLaplacian`, and `kirchhoffMinor`, symmetry, zero row and
  column sums, relation to vertex degrees on loopless multigraphs, and explicit verification on
  Petrunin's 4-vertex airline multigraph (`det K = 5`).
- **Unique reconstruction of $A'$ from $K_\Gamma$**: `reconstructLaplacian` and
  `existsUnique_zeroSum_extension`, showing that bordering $K_\Gamma$ to zero row and column
  sums uniquely recovers $A'$.
- **Petrunin's axiomatic characterization (`IsKirchhoffTreeCount`) and Property (5) uniqueness**:
  both `Matrix.det` and the reconstructed spanning-tree count `deltaOfKirchhoffMinor` satisfy
  Petrunin's four axioms (simultaneous row/column permutation invariance, corner
  deletion–contraction $\delta(K) = \delta(K^\circ) + \delta(K^\bullet)$, vanishing when all row
  sums are zero, and normalization $\delta(I) = 1$), uniquely determining $\delta(K) = |K|$ on
  every Kirchhoff minor (`isKirchhoffTreeCount_unique`).
- **Kirchhoff's Matrix–Tree Theorem (`(**)`)**:
  `spanningTreeCount_eq_det_kirchhoffMinor` ($\tau(\Gamma) = |K_\Gamma|$), proved both via
  Petrunin's axiomatic uniqueness and cross-checked with `Graph.det_reducedLaplacian_one`.
-/

public section

open Set Matrix
open scoped Graph Sym2

namespace Papers.arxiv_1803_03749

/-! ### 1. Adjacency Matrix $A_\Gamma$, Kirchhoff Matrix $A'$, and Kirchhoff Minor $K_\Gamma$ -/

section Matrices

/-- The `n × n` adjacency matrix `A_Γ` of a multigraph `G` on `Fin n`, whose `(i, j)` entry counts
the edges `e ∈ E(G)` linking `i` and `j`. -/
@[expose] noncomputable def multigraphAdjMatrix {n : ℕ} {β : Type*}
    (G : Graph (Fin n) β) [Fintype E(G)] : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦
    ((@Finset.filter (E(G)) (fun e ↦ G.IsLink e.1 i j) (Classical.decPred _)
      Finset.univ).card : ℤ)

@[simp]
theorem multigraphAdjMatrix_apply {n : ℕ} {β : Type*}
    (G : Graph (Fin n) β) [Fintype E(G)] (i j : Fin n) :
    multigraphAdjMatrix G i j =
      ((@Finset.filter (E(G)) (fun e ↦ G.IsLink e.1 i j) (Classical.decPred _)
        Finset.univ).card : ℤ) := rfl

/-- Evaluating `multigraphAdjMatrix G i j` with any `DecidablePred` instance. -/
theorem multigraphAdjMatrix_apply_eq_card {n : ℕ} {β : Type*}
    (G : Graph (Fin n) β) [Fintype E(G)]
    (i j : Fin n) [DecidablePred fun e : E(G) ↦ G.IsLink e.1 i j] :
    multigraphAdjMatrix G i j =
      ((Finset.univ.filter fun e : E(G) ↦ G.IsLink e.1 i j).card : ℤ) := by
  rw [multigraphAdjMatrix_apply, Nat.cast_inj]; congr 1; exact Finset.filter_congr_decidable _ _ _

/-- Every entry of `multigraphAdjMatrix G` is nonnegative. -/
theorem multigraphAdjMatrix_nonneg {n : ℕ} {β : Type*}
    (G : Graph (Fin n) β) [Fintype E(G)] (i j : Fin n) : 0 ≤ multigraphAdjMatrix G i j :=
  Int.natCast_nonneg _

/-- The multigraph adjacency matrix `A_Γ` is symmetric. -/
theorem isSymm_multigraphAdjMatrix {n : ℕ} {β : Type*}
    (G : Graph (Fin n) β) [Fintype E(G)] : (multigraphAdjMatrix G).IsSymm := by
  classical
  ext i j; simp only [transpose_apply, multigraphAdjMatrix_apply_eq_card, Nat.cast_inj]
  exact congrArg Finset.card (Finset.filter_congr fun _ _ ↦ ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩)

/-- On a loopless multigraph, the diagonal entries of `multigraphAdjMatrix G` vanish. -/
theorem multigraphAdjMatrix_diag_of_loopless {n : ℕ} {β : Type*}
    (G : Graph (Fin n) β) [Fintype E(G)] [G.Loopless] (i : Fin n) :
    multigraphAdjMatrix G i i = 0 := by
  classical
  rw [multigraphAdjMatrix_apply_eq_card, Nat.cast_eq_zero, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  exact fun e _ h ↦ ‹G.Loopless›.not_isLoopAt e.1 i h

/-- Petrunin's Kirchhoff Laplacian matrix `A'` of a multigraph `G` on `Fin n`: off-diagonal entries
are `-A_Γ(i, j)` and diagonal entries are `∑_{j ≠ i} A_Γ(i, j)`, so every row and column sums to
`0` even when `G` has loops. -/
@[expose] noncomputable def kirchhoffLaplacian {n : ℕ} {β : Type*}
    (G : Graph (Fin n) β) [Fintype E(G)] : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦
    if i = j then ∑ l ∈ Finset.univ.erase i, multigraphAdjMatrix G i l
    else -multigraphAdjMatrix G i j

theorem kirchhoffLaplacian_apply_self {n : ℕ} {β : Type*}
    (G : Graph (Fin n) β) [Fintype E(G)] (i : Fin n) :
    kirchhoffLaplacian G i i = ∑ l ∈ Finset.univ.erase i, multigraphAdjMatrix G i l := by
  simp [kirchhoffLaplacian]

theorem kirchhoffLaplacian_apply_of_ne {n : ℕ} {β : Type*}
    (G : Graph (Fin n) β) [Fintype E(G)] {i j : Fin n} (hij : i ≠ j) :
    kirchhoffLaplacian G i j = -multigraphAdjMatrix G i j := by
  simp [kirchhoffLaplacian, hij]

/-- Petrunin's Kirchhoff Laplacian matrix `A'` is symmetric. -/
theorem isSymm_kirchhoffLaplacian {n : ℕ} {β : Type*}
    (G : Graph (Fin n) β) [Fintype E(G)] : (kirchhoffLaplacian G).IsSymm := by
  ext i j; by_cases hij : i = j
  · subst hij; rfl
  · simp only [transpose_apply, kirchhoffLaplacian_apply_of_ne G hij,
      kirchhoffLaplacian_apply_of_ne G (Ne.symm hij), neg_inj]
    exact congr_fun₂ (isSymm_multigraphAdjMatrix G) i j

/-- Every row of `kirchhoffLaplacian G` sums to `0`. -/
theorem sum_row_kirchhoffLaplacian_eq_zero {n : ℕ} {β : Type*}
    (G : Graph (Fin n) β) [Fintype E(G)] (i : Fin n) :
    ∑ j : Fin n, kirchhoffLaplacian G i j = 0 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), kirchhoffLaplacian_apply_self,
    Finset.sum_congr rfl fun j hj ↦
      kirchhoffLaplacian_apply_of_ne G (Finset.ne_of_mem_erase hj).symm,
    Finset.sum_neg_distrib, add_neg_cancel]

/-- Every column of `kirchhoffLaplacian G` sums to `0`. -/
theorem sum_col_kirchhoffLaplacian_eq_zero {n : ℕ} {β : Type*}
    (G : Graph (Fin n) β) [Fintype E(G)] (j : Fin n) :
    ∑ i : Fin n, kirchhoffLaplacian G i j = 0 :=
  (Finset.sum_congr rfl fun i _ ↦
    congr_fun₂ (isSymm_kirchhoffLaplacian G) j i).trans (sum_row_kirchhoffLaplacian_eq_zero G j)

/-- For a loopless multigraph, `kirchhoffLaplacian G = diag(deg_G) - A_Γ`. -/
theorem kirchhoffLaplacian_eq_degree_sub_adj_of_loopless {n : ℕ} {β : Type*}
    (G : Graph (Fin n) β) [Fintype E(G)] [G.Loopless] :
    kirchhoffLaplacian G =
      Matrix.diagonal (fun i : Fin n ↦ (G.degree i : ℤ)) - multigraphAdjMatrix G := by
  classical
  ext i j; rw [Matrix.sub_apply]
  by_cases hij : i = j
  · subst hij; rw [kirchhoffLaplacian_apply_self, diagonal_apply_eq,
      multigraphAdjMatrix_diag_of_loopless, sub_zero]
    have hloop : G.loopSet i = ∅ :=
      eq_empty_of_forall_notMem fun e he ↦ ‹G.Loopless›.not_isLoopAt e i he
    have hdeg : G.degree i = (G.incidenceSet i).ncard := by
      rw [G.degree_eq_ncard_add_ncard_of_finite i, hloop, Set.ncard_empty, add_zero]
    let incFin : Finset E(G) := Finset.univ.filter fun e : E(G) ↦ G.Inc e.1 i
    have hset : G.incidenceSet i = Subtype.val '' (incFin : Set E(G)) := by
      ext e; simp only [Graph.mem_incidenceSet, mem_image, Finset.mem_coe, incFin,
        Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
      exact ⟨fun h ↦ ⟨e, h.edge_mem, h, rfl⟩, fun ⟨_, _, h, he⟩ ↦ he ▸ h⟩
    have hbi : incFin = (Finset.univ.erase i).biUnion
        fun l ↦ Finset.univ.filter fun e : E(G) ↦ G.IsLink e.1 i l := by
      ext e; simp only [incFin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_erase]
      exact ⟨fun ⟨l, hil⟩ ↦
          ⟨l, ⟨fun hli ↦ ‹G.Loopless›.not_isLoopAt e.1 i (hli ▸ hil), trivial⟩, hil⟩,
        fun ⟨l, _, hil⟩ ↦ ⟨l, hil⟩⟩
    have hdisj : ((Finset.univ.erase i : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
        fun l ↦ Finset.univ.filter fun e : E(G) ↦ G.IsLink e.1 i l := by
      intro l₁ _ l₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro e he₁ he₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
      exact hne (he₁.right_unique he₂)
    rw [hdeg, hset, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset,
      hbi, Finset.card_biUnion hdisj, Nat.cast_sum]
    exact Finset.sum_congr rfl fun l _ ↦ (multigraphAdjMatrix_apply_eq_card G i l).symm
  · simp [kirchhoffLaplacian, hij]

/-- Petrunin's Kirchhoff minor `K_Γ` of a multigraph `G` on `Fin (k + 1)`, obtained by deleting the
last row and last column from `kirchhoffLaplacian G`. -/
@[expose] noncomputable def kirchhoffMinor {k : ℕ} {β : Type*}
    (G : Graph (Fin (k + 1)) β) [Fintype E(G)] : Matrix (Fin k) (Fin k) ℤ :=
  (kirchhoffLaplacian G).submatrix Fin.castSucc Fin.castSucc

@[simp] theorem kirchhoffMinor_apply {k : ℕ} {β : Type*}
    (G : Graph (Fin (k + 1)) β) [Fintype E(G)] (i j : Fin k) :
    kirchhoffMinor G i j = kirchhoffLaplacian G i.castSucc j.castSucc := rfl

/-- The Kirchhoff minor `K_Γ` is symmetric. -/
theorem isSymm_kirchhoffMinor {k : ℕ} {β : Type*}
    (G : Graph (Fin (k + 1)) β) [Fintype E(G)] : (kirchhoffMinor G).IsSymm := by
  ext i j; exact congr_fun₂ (isSymm_kirchhoffLaplacian G) i.castSucc j.castSucc

/-! #### Benchmark: Petrunin's Airline Multigraph (`trees.tex`, lines 424–478) -/

/-- Explicit edge enumeration `Fin 6 ≃ E(airlineGraph)` for Petrunin's airline multigraph. -/
def airlineEdgeEquiv : Fin 6 ≃ E(airlineGraph) :=
  ⟨fun e ↦ ⟨e, trivial⟩, fun e ↦ e.1, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Explicit edge enumeration `Fin 5 ≃ E(airlineGraph.deleteEdges {5})` for the loopless airline
multigraph. -/
def airlineLooplessEdgeEquiv :
    Fin 5 ≃ E(airlineGraph.deleteEdges ({5} : Set (Fin 6))) where
  toFun e := ⟨e.castSucc, by
    rw [Graph.edgeSet_deleteEdges]; exact ⟨trivial, Fin.castSucc_ne_last e⟩⟩
  invFun e := e.1.castPred fun h ↦
    ((airlineGraph.edgeSet_deleteEdges {5}) ▸ e.2 : e.1 ∈ E(airlineGraph) \ {5}).2 h
  left_inv _ := Fin.castPred_castSucc
  right_inv _ := Subtype.ext (Fin.castSucc_castPred _ _)

/-- Adjacency matrix of Petrunin's 4-vertex, 6-edge `airlineGraph` (including the loop at vertex `2`
as entry `(2, 2) = 1`). -/
theorem multigraphAdjMatrix_airlineGraph :
    @multigraphAdjMatrix _ _ airlineGraph (Fintype.ofEquiv _ airlineEdgeEquiv) =
      ![![0, 1, 0, 0], ![1, 0, 1, 2], ![0, 1, 1, 1], ![0, 2, 1, 0]] := by
  classical
  let _ : Fintype E(airlineGraph) := Fintype.ofEquiv _ airlineEdgeEquiv
  ext i j; rw [multigraphAdjMatrix_apply_eq_card]
  have hcard : (Finset.univ.filter fun e : E(airlineGraph) ↦ airlineGraph.IsLink e.1 i j).card =
      (Finset.univ.filter fun e : Fin 6 ↦ airlineEnds e = s(i, j)).card :=
    Finset.card_bij (fun e _ ↦ e.1)
      (fun e he ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Eq.symm ((Finset.mem_filter.mp he).2 : s(i, j) = airlineEnds e.1)⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun e he ↦ ⟨⟨e, trivial⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Eq.symm ((Finset.mem_filter.mp he).2 : airlineEnds e = s(i, j))⟩, rfl⟩)
  rw [hcard]; fin_cases i <;> fin_cases j <;> decide

/-- Adjacency matrix of the loopless airline multigraph `airlineGraph.deleteEdges {5}`, matching
Petrunin's displayed matrix `A` (`trees.tex` lines 426–436). -/
theorem multigraphAdjMatrix_airlineGraph_loopless :
    @multigraphAdjMatrix _ _ (airlineGraph.deleteEdges ({5} : Set (Fin 6)))
      (Fintype.ofEquiv _ airlineLooplessEdgeEquiv) =
      ![![0, 1, 0, 0], ![1, 0, 1, 2], ![0, 1, 0, 1], ![0, 2, 1, 0]] := by
  classical
  let _ : Fintype E(airlineGraph.deleteEdges ({5} : Set (Fin 6))) :=
    Fintype.ofEquiv _ airlineLooplessEdgeEquiv
  ext i j; rw [multigraphAdjMatrix_apply_eq_card]
  have hcard : (Finset.univ.filter fun e : E(airlineGraph.deleteEdges ({5} : Set (Fin 6))) ↦
      (airlineGraph.deleteEdges ({5} : Set (Fin 6))).IsLink e.1 i j).card =
      (Finset.univ.filter fun e : Fin 5 ↦ airlineEnds e.castSucc = s(i, j)).card :=
    Finset.card_bij
      (fun e _ ↦ e.1.castPred fun h ↦
        ((airlineGraph.edgeSet_deleteEdges {5}) ▸ e.2 : e.1 ∈ E(airlineGraph) \ {5}).2 h)
      (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h := (Finset.mem_filter.mp he).2; rw [Graph.deleteEdges_isLink] at h
        exact Eq.symm (h.1 : s(i, j) = airlineEnds e.1)⟩)
      (fun _ _ _ _ h ↦ Subtype.ext <| by simpa using congrArg Fin.castSucc h)
      (fun e he ↦
        ⟨⟨e.castSucc, by rw [Graph.edgeSet_deleteEdges]; exact ⟨trivial, Fin.castSucc_ne_last e⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [Graph.deleteEdges_isLink]
            exact ⟨Eq.symm ((Finset.mem_filter.mp he).2 : airlineEnds e.castSucc = s(i, j)),
              Fin.castSucc_ne_last e⟩⟩,
          Fin.castPred_castSucc⟩)
  rw [hcard]; fin_cases i <;> fin_cases j <;> decide

/-- Kirchhoff Laplacian `A'` of `airlineGraph` (`trees.tex` lines 457–467). -/
theorem kirchhoffLaplacian_airlineGraph :
    @kirchhoffLaplacian _ _ airlineGraph (Fintype.ofEquiv _ airlineEdgeEquiv) =
      ![![1, -1, 0, 0], ![-1, 4, -1, -2], ![0, -1, 2, -1], ![0, -2, -1, 3]] := by
  let _ : Fintype E(airlineGraph) := Fintype.ofEquiv _ airlineEdgeEquiv
  ext i j; rw [kirchhoffLaplacian, of_apply, multigraphAdjMatrix_airlineGraph]
  fin_cases i <;> fin_cases j <;> decide

/-- Kirchhoff minor `K_Γ` of `airlineGraph` (`trees.tex` lines 469–477). -/
theorem kirchhoffMinor_airlineGraph :
    @kirchhoffMinor _ _ airlineGraph (Fintype.ofEquiv _ airlineEdgeEquiv) =
      ![![1, -1, 0], ![-1, 4, -1], ![0, -1, 2]] := by
  let _ : Fintype E(airlineGraph) := Fintype.ofEquiv _ airlineEdgeEquiv
  ext i j; rw [kirchhoffMinor_apply, kirchhoffLaplacian_airlineGraph]
  fin_cases i <;> fin_cases j <;> rfl

/-- The determinant of the Kirchhoff minor of `airlineGraph` is `|K_Γ| = 5 = τ(Γ)`. -/
theorem det_kirchhoffMinor_airlineGraph :
    (@kirchhoffMinor _ _ airlineGraph (Fintype.ofEquiv _ airlineEdgeEquiv)).det = 5 := by
  rw [kirchhoffMinor_airlineGraph]
  exact (det_fin_three_formula ![![1, -1, 0], ![-1, 4, -1], ![0, -1, 2]]).trans (by norm_num)

end Matrices

/-! ### 2. Unique Reconstruction of $A'$ from $K_\Gamma$ (`trees.tex`, lines 479–482) -/

section Reconstruction

/-- Borders a `k × k` matrix `K` with a `(k + 1)`-st row and column chosen so that every row and
every column of the resulting `(k + 1) × (k + 1)` matrix sums to `0`. -/
@[expose] def reconstructLaplacian {k : ℕ} (K : Matrix (Fin k) (Fin k) ℤ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
  Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases (∑ r : Fin k, ∑ c : Fin k, K r c) (fun j' ↦ -∑ r : Fin k, K r j') j)
      (fun i' ↦ Fin.lastCases (-∑ c : Fin k, K i' c) (fun j' ↦ K i' j') j)
      i

@[simp] theorem reconstructLaplacian_castSucc_castSucc {k : ℕ} (K : Matrix (Fin k) (Fin k) ℤ)
    (i j : Fin k) : reconstructLaplacian K i.castSucc j.castSucc = K i j := by
  simp [reconstructLaplacian]

@[simp] theorem reconstructLaplacian_castSucc_last {k : ℕ} (K : Matrix (Fin k) (Fin k) ℤ)
    (i : Fin k) : reconstructLaplacian K i.castSucc (Fin.last k) = -∑ c : Fin k, K i c := by
  simp [reconstructLaplacian]

@[simp] theorem reconstructLaplacian_last_castSucc {k : ℕ} (K : Matrix (Fin k) (Fin k) ℤ)
    (j : Fin k) : reconstructLaplacian K (Fin.last k) j.castSucc = -∑ r : Fin k, K r j := by
  simp [reconstructLaplacian]

@[simp] theorem reconstructLaplacian_last_last {k : ℕ} (K : Matrix (Fin k) (Fin k) ℤ) :
    reconstructLaplacian K (Fin.last k) (Fin.last k) = ∑ r : Fin k, ∑ c : Fin k, K r c := by
  simp [reconstructLaplacian]

/-- Every row of `reconstructLaplacian K` sums to `0`. -/
theorem sum_row_reconstructLaplacian_eq_zero {k : ℕ} (K : Matrix (Fin k) (Fin k) ℤ)
    (i : Fin (k + 1)) : ∑ j : Fin (k + 1), reconstructLaplacian K i j = 0 := by
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.sum_univ_castSucc, reconstructLaplacian_last_last]
    simp only [reconstructLaplacian_last_castSucc, Finset.sum_neg_distrib]
    rw [Finset.sum_comm, neg_add_cancel]
  | cast _ => rw [Fin.sum_univ_castSucc]; simp

/-- Every column of `reconstructLaplacian K` sums to `0`. -/
theorem sum_col_reconstructLaplacian_eq_zero {k : ℕ} (K : Matrix (Fin k) (Fin k) ℤ)
    (j : Fin (k + 1)) : ∑ i : Fin (k + 1), reconstructLaplacian K i j = 0 := by
  induction j using Fin.lastCases <;> (rw [Fin.sum_univ_castSucc]; simp)

/-- If `K` is symmetric, then `reconstructLaplacian K` is symmetric. -/
theorem isSymm_reconstructLaplacian_of_isSymm {k : ℕ} {K : Matrix (Fin k) (Fin k) ℤ}
    (hK : K.IsSymm) : (reconstructLaplacian K).IsSymm := by
  ext i j; induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · rfl
  · simp only [transpose_apply, reconstructLaplacian_last_castSucc,
      reconstructLaplacian_castSucc_last]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun r _ ↦ congr_fun₂ hK r _)
  · simp only [transpose_apply, reconstructLaplacian_castSucc_last,
      reconstructLaplacian_last_castSucc]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun r _ ↦ congr_fun₂ hK _ r)
  · simp only [transpose_apply, reconstructLaplacian_castSucc_castSucc]; exact congr_fun₂ hK _ _

/-- **Unique Reconstruction (`trees.tex`, lines 479–482)**: there is a unique `(k + 1) × (k + 1)`
integer matrix extending `K` in the top-left `k × k` block whose row sums and column sums all
equal `0`. -/
theorem existsUnique_zeroSum_extension {k : ℕ} (K : Matrix (Fin k) (Fin k) ℤ) :
    ∃! M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ,
      M.submatrix Fin.castSucc Fin.castSucc = K ∧
      (∀ i, ∑ j, M i j = 0) ∧
      (∀ j, ∑ i, M i j = 0) := by
  refine ⟨reconstructLaplacian K,
    ⟨by ext i j; simp, sum_row_reconstructLaplacian_eq_zero K,
      sum_col_reconstructLaplacian_eq_zero K⟩, ?_⟩
  rintro M ⟨hsub, hrow, hcol⟩; ext i j
  have hcast : ∀ i' j' : Fin k, M i'.castSucc j'.castSucc = K i' j' := congr_fun₂ hsub
  have hlast_col : ∀ i' : Fin k, M i'.castSucc (Fin.last k) = -∑ c : Fin k, K i' c := fun i' ↦ by
    have hr := hrow i'.castSucc; rw [Fin.sum_univ_castSucc] at hr; simp [hcast] at hr; linarith
  have hlast_row : ∀ j' : Fin k, M (Fin.last k) j'.castSucc = -∑ r : Fin k, K r j' := fun j' ↦ by
    have hc := hcol j'.castSucc; rw [Fin.sum_univ_castSucc] at hc; simp [hcast] at hc; linarith
  have hcorner : M (Fin.last k) (Fin.last k) = ∑ r : Fin k, ∑ c : Fin k, K r c := by
    have hr := hrow (Fin.last k); rw [Fin.sum_univ_castSucc] at hr
    simp only [hlast_row, Finset.sum_neg_distrib] at hr; rw [Finset.sum_comm] at hr; linarith
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [hcorner, hlast_row, hlast_col, hcast]

/-- Bordering the Kirchhoff minor `K_Γ` to zero row and column sums recovers `A'`. -/
theorem reconstructLaplacian_kirchhoffMinor {k : ℕ} {β : Type*}
    (G : Graph (Fin (k + 1)) β) [Fintype E(G)] :
    reconstructLaplacian (kirchhoffMinor G) = kirchhoffLaplacian G :=
  (existsUnique_zeroSum_extension (kirchhoffMinor G)).unique
    ⟨by ext i j; simp, sum_row_reconstructLaplacian_eq_zero _,
      sum_col_reconstructLaplacian_eq_zero _⟩
    ⟨rfl, sum_row_kirchhoffLaplacian_eq_zero G, sum_col_kirchhoffLaplacian_eq_zero G⟩

end Reconstruction

/-! ### 3. Kirchhoff Minors and Canonical Multigraph Reconstruction -/

section CanonicalGraph

/-- A `k × k` integer matrix `K` is a *Kirchhoff minor* if it is symmetric, has nonpositive
off-diagonal entries, and has nonnegative row sums. -/
def IsKirchhoffMinor {k : ℕ} (K : Matrix (Fin k) (Fin k) ℤ) : Prop :=
  K.IsSymm ∧ (∀ i j : Fin k, i ≠ j → K i j ≤ 0) ∧ (∀ i : Fin k, 0 ≤ ∑ j : Fin k, K i j)

/-- Every multigraph Kirchhoff minor `kirchhoffMinor G` satisfies `IsKirchhoffMinor`. -/
theorem kirchhoffMinor_isKirchhoffMinor {k : ℕ} {β : Type*}
    (G : Graph (Fin (k + 1)) β) [Fintype E(G)] :
    IsKirchhoffMinor (kirchhoffMinor G) := by
  refine ⟨isSymm_kirchhoffMinor G, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hne : i.castSucc ≠ j.castSucc := Fin.castSucc_inj.ne.mpr hij
    simp only [kirchhoffMinor_apply, kirchhoffLaplacian_apply_of_ne G hne, Right.neg_nonpos_iff]
    exact multigraphAdjMatrix_nonneg G i.castSucc j.castSucc
  · have hrow := sum_row_kirchhoffLaplacian_eq_zero G i.castSucc
    rw [Fin.sum_univ_castSucc, kirchhoffLaplacian_apply_of_ne G (Fin.castSucc_ne_last i)] at hrow
    have := multigraphAdjMatrix_nonneg G i.castSucc (Fin.last k)
    simp only [kirchhoffMinor_apply]; linarith

/-- Simultaneous row and column permutation preserves `IsKirchhoffMinor`. -/
theorem isKirchhoffMinor_submatrix_perm {k : ℕ} {K : Matrix (Fin k) (Fin k) ℤ}
    (hK : IsKirchhoffMinor K) (σ : Fin k ≃ Fin k) :
    IsKirchhoffMinor (K.submatrix σ σ) := by
  refine ⟨funext₂ fun i j ↦ congr_fun₂ hK.1 (σ i) (σ j),
    fun i j hij ↦ hK.2.1 (σ i) (σ j) (σ.injective.ne hij), fun i ↦ ?_⟩
  simp only [submatrix_apply]; rw [Equiv.sum_comp σ (fun j ↦ K (σ i) j)]; exact hK.2.2 (σ i)

/-- Subtracting `1` from the `(0, 0)` entry preserves `IsKirchhoffMinor` when row `0` has
strictly positive sum. -/
theorem isKirchhoffMinor_sub_single_zero {m : ℕ} {K : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ}
    (hK : IsKirchhoffMinor K) (hpos : 0 < ∑ j : Fin (m + 1), K 0 j) :
    IsKirchhoffMinor (K - Matrix.single 0 0 1) := by
  refine ⟨?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · ext i j; have hji : K j i = K i j := congr_fun₂ hK.1 i j
    simp only [transpose_apply, Matrix.sub_apply, Matrix.single_apply, hji]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, Ne.symm]
  · simp only [Matrix.sub_apply, Matrix.single_apply]
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · exact absurd (hi.trans hj.symm) hij
    · subst hi; simp [Ne.symm hj]; linarith [hK.2.1 0 j hij]
    · subst hj; simp [Ne.symm hi]; linarith [hK.2.1 i 0 hij]
    · simpa [Ne.symm hi, Ne.symm hj] using hK.2.1 i j hij
  · simp only [Matrix.sub_apply, Finset.sum_sub_distrib]
    by_cases hi : i = 0
    · subst hi
      have h1 : ∑ j : Fin (m + 1), Matrix.single (0 : Fin (m + 1)) 0 (1 : ℤ) 0 j = 1 := by
        rw [Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [hj.symm]) (by simp),
          Matrix.single_apply_same]
      rw [h1]; omega
    · have h0 : ∑ j : Fin (m + 1), Matrix.single (0 : Fin (m + 1)) 0 (1 : ℤ) i j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hi]
      rw [h0, sub_zero]; exact hK.2.2 i

/-- Deleting row `0` and column `0` preserves `IsKirchhoffMinor`. -/
theorem isKirchhoffMinor_submatrix_succ {m : ℕ} {K : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ}
    (hK : IsKirchhoffMinor K) : IsKirchhoffMinor (K.submatrix Fin.succ Fin.succ) := by
  refine ⟨funext₂ fun i j ↦ congr_fun₂ hK.1 i.succ j.succ,
    fun i j hij ↦ hK.2.1 i.succ j.succ ((Fin.succ_injective m).ne hij), fun i ↦ ?_⟩
  have hrow := hK.2.2 i.succ; rw [Fin.sum_univ_succ (fun l : Fin (m + 1) ↦ K i.succ l)] at hrow
  have h0 : K i.succ 0 ≤ 0 := hK.2.1 i.succ 0 (Fin.succ_ne_zero i)
  simp only [submatrix_apply]; linarith

/-- The `k × k` identity matrix satisfies `IsKirchhoffMinor`. -/
theorem isKirchhoffMinor_one (k : ℕ) : IsKirchhoffMinor (1 : Matrix (Fin k) (Fin k) ℤ) :=
  ⟨Matrix.isSymm_one, fun _ _ hij ↦ by simp [hij], fun _ ↦ by simp [Matrix.one_apply]⟩

/-- Symmetric off-diagonal edge multiplicity `-A'(x, y)` associated with `K`. -/
@[expose] def symmEdgeMult {k : ℕ} (K : Matrix (Fin k) (Fin k) ℤ)
    (x y : Fin (k + 1)) : ℤ :=
  if x ≤ y then -reconstructLaplacian K x y else -reconstructLaplacian K y x

/-- Symmetry of `symmEdgeMult K x y` for distinct vertices `x ≠ y`. -/
theorem symmEdgeMult_comm {k : ℕ} (K : Matrix (Fin k) (Fin k) ℤ)
    {x y : Fin (k + 1)} (hxy : x ≠ y) : symmEdgeMult K x y = symmEdgeMult K y x := by
  simp only [symmEdgeMult]; split_ifs with h1 h2 h2
  exacts [absurd (le_antisymm h1 h2) hxy, rfl, rfl, absurd (le_of_not_ge h1) h2]

private lemma symmEdgeMult_eq_neg_of_isSymm {k : ℕ} {K : Matrix (Fin k) (Fin k) ℤ}
    (hK : K.IsSymm) (x y : Fin (k + 1)) : symmEdgeMult K x y = -reconstructLaplacian K x y := by
  simp only [symmEdgeMult]; split_ifs
  exacts [rfl, congrArg Neg.neg (congr_fun₂ (isSymm_reconstructLaplacian_of_isSymm hK) x y)]

private lemma symmEdgeMult_nonneg_of_isKirchhoffMinor {k : ℕ} {K : Matrix (Fin k) (Fin k) ℤ}
    (hK : IsKirchhoffMinor K) {x y : Fin (k + 1)} (hxy : x ≠ y) :
    0 ≤ symmEdgeMult K x y := by
  rw [symmEdgeMult_eq_neg_of_isSymm hK.1, Right.nonneg_neg_iff]
  induction x using Fin.lastCases <;> induction y using Fin.lastCases
  · exact absurd rfl hxy
  · simp only [reconstructLaplacian_last_castSucc, neg_nonpos]
    rw [Finset.sum_congr rfl fun r _ ↦ show K r _ = K _ r from congr_fun₂ hK.1 _ r]
    exact hK.2.2 _
  · simp [hK.2.2 _]
  · simp [hK.2.1 _ _ (Fin.castSucc_inj.ne.mp hxy)]

/-- Upper bound on edge multiplicity indices in `reconstructGraph K`. -/
@[expose] noncomputable def reconstructEdgeBound {k : ℕ} (K : Matrix (Fin k) (Fin k) ℤ) : ℕ :=
  Finset.univ.sup fun p : Fin (k + 1) × Fin (k + 1) ↦ (symmEdgeMult K p.1 p.2).toNat

/-- Finite edge set of `reconstructGraph K`. -/
@[expose] noncomputable def reconstructEdgeFinset {k : ℕ} (K : Matrix (Fin k) (Fin k) ℤ) :
    Finset (Sym2 (Fin (k + 1)) × ℕ) :=
  @Finset.filter (Sym2 (Fin (k + 1)) × ℕ)
    (fun e ↦ ∃ x y : Fin (k + 1), x ≠ y ∧ s(x, y) = e.1 ∧ (e.2 : ℤ) < symmEdgeMult K x y)
    (Classical.decPred _)
    ((Finset.univ : Finset (Sym2 (Fin (k + 1)))) ×ˢ Finset.range (reconstructEdgeBound K))

private lemma mem_reconstructEdgeFinset_iff {k : ℕ} (K : Matrix (Fin k) (Fin k) ℤ)
    (e : Sym2 (Fin (k + 1)) × ℕ) :
    e ∈ reconstructEdgeFinset K ↔
      ∃ x y : Fin (k + 1), x ≠ y ∧ s(x, y) = e.1 ∧ (e.2 : ℤ) < symmEdgeMult K x y := by
  simp only [reconstructEdgeFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    Finset.mem_range, true_and, and_iff_right_iff_imp]
  rintro ⟨x, y, _, _, hlt⟩
  exact lt_of_lt_of_le ((Int.lt_toNat).mpr hlt)
    (Finset.le_sup (f := fun p : Fin (k + 1) × Fin (k + 1) ↦ (symmEdgeMult K p.1 p.2).toNat)
      (Finset.mem_univ (x, y)))

/-- Canonical loopless multigraph on `Fin (k + 1)` reconstructed from a `k × k` Kirchhoff minor
`K`, placing `-A'(x, y)` parallel edges between each pair of distinct vertices `x ≠ y`. -/
@[expose] noncomputable def reconstructGraph {k : ℕ} (K : Matrix (Fin k) (Fin k) ℤ) :
    Graph (Fin (k + 1)) (Sym2 (Fin (k + 1)) × ℕ) where
  vertexSet := Set.univ
  edgeSet := (reconstructEdgeFinset K : Set (Sym2 (Fin (k + 1)) × ℕ))
  IsLink e x y := x ≠ y ∧ s(x, y) = e.1 ∧ (e.2 : ℤ) < symmEdgeMult K x y
  isLink_symm _ _ :=
    ⟨fun _ _ h ↦ ⟨h.1.symm, Sym2.eq_swap.trans h.2.1, symmEdgeMult_comm K h.1 ▸ h.2.2⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h h' := by
    rcases Sym2.eq_iff.mp (h.2.1.trans h'.2.1.symm) with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  edge_mem_iff_exists_isLink e := by simp only [Finset.mem_coe, mem_reconstructEdgeFinset_iff]
  left_mem_of_isLink _ _ _ _ := mem_univ _

@[simp] theorem reconstructGraph_vertexSet {k : ℕ} (K : Matrix (Fin k) (Fin k) ℤ) :
    V(reconstructGraph K) = Set.univ := rfl

private lemma mem_reconstructGraph_edgeSet_iff {k : ℕ} (K : Matrix (Fin k) (Fin k) ℤ)
    (e : Sym2 (Fin (k + 1)) × ℕ) :
    e ∈ E(reconstructGraph K) ↔ e ∈ reconstructEdgeFinset K := Iff.rfl

private lemma reconstructGraph_isLink_iff {k : ℕ} (K : Matrix (Fin k) (Fin k) ℤ)
    (e : Sym2 (Fin (k + 1)) × ℕ) (x y : Fin (k + 1)) :
    (reconstructGraph K).IsLink e x y ↔
      x ≠ y ∧ s(x, y) = e.1 ∧ (e.2 : ℤ) < symmEdgeMult K x y := Iff.rfl

instance instLooplessReconstructGraph {k : ℕ} (K : Matrix (Fin k) (Fin k) ℤ) :
    (reconstructGraph K).Loopless where
  not_isLoopAt _ _ h := h.1 rfl

noncomputable instance instFintypeEdgeSetReconstructGraph {k : ℕ}
    (K : Matrix (Fin k) (Fin k) ℤ) : Fintype E(reconstructGraph K) :=
  Finset.fintypeCoeSort (reconstructEdgeFinset K)

private lemma card_isLink_reconstructGraph {k : ℕ} {K : Matrix (Fin k) (Fin k) ℤ}
    (hK : IsKirchhoffMinor K) {x y : Fin (k + 1)} (hxy : x ≠ y) :
    multigraphAdjMatrix (reconstructGraph K) x y = -reconstructLaplacian K x y := by
  classical
  rw [multigraphAdjMatrix_apply_eq_card]
  have hnonneg : 0 ≤ -reconstructLaplacian K x y :=
    symmEdgeMult_eq_neg_of_isSymm hK.1 x y ▸ symmEdgeMult_nonneg_of_isKirchhoffMinor hK hxy
  have hcard : (Finset.univ.filter fun e : E(reconstructGraph K) ↦
      (reconstructGraph K).IsLink e.1 x y).card = (-reconstructLaplacian K x y).toNat := by
    rw [← Finset.card_range (-reconstructLaplacian K x y).toNat]
    refine Finset.card_bij (fun (e : E(reconstructGraph K)) _ ↦ e.1.2)
      (fun e he ↦ Finset.mem_range.mpr ((Int.lt_toNat).mpr (by
        simpa [symmEdgeMult_eq_neg_of_isSymm hK.1] using (Finset.mem_filter.mp he).2.2.2)))
      (fun e₁ he₁ e₂ he₂ hm ↦ Subtype.ext (Prod.ext
        ((Finset.mem_filter.mp he₁).2.2.1.symm.trans (Finset.mem_filter.mp he₂).2.2.1) hm))
      (fun m hm ↦ ?_)
    have hm' : (m : ℤ) < symmEdgeMult K x y := by
      rw [symmEdgeMult_eq_neg_of_isSymm hK.1]; exact (Int.lt_toNat).mp (Finset.mem_range.mp hm)
    exact ⟨⟨(s(x, y), m), (mem_reconstructEdgeFinset_iff K _).mpr ⟨x, y, hxy, rfl, hm'⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hxy, rfl, hm'⟩⟩, rfl⟩
  rw [hcard, Int.toNat_of_nonneg hnonneg]

/-- For any Kirchhoff minor `K`, the Kirchhoff minor of `reconstructGraph K` is `K` itself. -/
theorem kirchhoffMinor_reconstructGraph {k : ℕ} {K : Matrix (Fin k) (Fin k) ℤ}
    (hK : IsKirchhoffMinor K) :
    kirchhoffMinor (reconstructGraph K) = K := by
  have hsub : (reconstructLaplacian K).submatrix Fin.castSucc Fin.castSucc =
      kirchhoffMinor (reconstructGraph K) := by
    ext i j
    simp only [submatrix_apply, reconstructLaplacian_castSucc_castSucc, kirchhoffMinor_apply]
    by_cases hij : i = j
    · subst hij; simp only [kirchhoffLaplacian_apply_self]
      have hrow := sum_row_reconstructLaplacian_eq_zero K i.castSucc
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i.castSucc),
        reconstructLaplacian_castSucc_castSucc] at hrow
      have hsum_eq : ∑ l ∈ Finset.univ.erase i.castSucc, reconstructLaplacian K i.castSucc l =
          -∑ l ∈ Finset.univ.erase i.castSucc,
            multigraphAdjMatrix (reconstructGraph K) i.castSucc l := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun l hl ↦ by
          rw [card_isLink_reconstructGraph hK (Finset.ne_of_mem_erase hl).symm, neg_neg]
      linarith
    · have hne : i.castSucc ≠ j.castSucc := Fin.castSucc_inj.ne.mpr hij
      rw [kirchhoffLaplacian_apply_of_ne _ hne, card_isLink_reconstructGraph hK hne, neg_neg]; simp
  have hlap : kirchhoffLaplacian (reconstructGraph K) = reconstructLaplacian K :=
    (existsUnique_zeroSum_extension (kirchhoffMinor (reconstructGraph K))).unique
      ⟨rfl, sum_row_kirchhoffLaplacian_eq_zero _, sum_col_kirchhoffLaplacian_eq_zero _⟩
      ⟨hsub, sum_row_reconstructLaplacian_eq_zero K, sum_col_reconstructLaplacian_eq_zero K⟩
  ext i j; rw [kirchhoffMinor_apply, hlap, reconstructLaplacian_castSucc_castSucc]

end CanonicalGraph

/-! ### 4. Petrunin's Four Axioms & Property (5) Uniqueness (`trees.tex`, lines 483–530) -/

section AxiomaticCharacterization

/-- Petrunin's reconstructed spanning-tree invariant `δ(K) = τ(reconstructGraph K)`. -/
noncomputable def deltaOfKirchhoffMinor {k : ℕ} (K : Matrix (Fin k) (Fin k) ℤ) : ℤ :=
  ((reconstructGraph K).spanningTreeCount : ℤ)

/-- Petrunin's four characterizing properties of `δ(K)` on Kirchhoff minors (`trees.tex` lines
486–519):
1. simultaneous permutation of rows and columns leaves `δ(K)` invariant;
2. when row `0` has strictly positive sum, `δ(K) = δ(K - E_{0,0}) + δ(K_{>0, >0})`;
3. when every row sum of `K` vanishes, `δ(K) = 0`;
4. `δ(I_k) = 1`. -/
structure IsKirchhoffTreeCount (δ : ∀ {k : ℕ}, Matrix (Fin k) (Fin k) ℤ → ℤ) : Prop where
  /-- Property (1): simultaneous row/column permutation invariance. -/
  perm_invariant : ∀ {k : ℕ} (K : Matrix (Fin k) (Fin k) ℤ) (σ : Fin k ≃ Fin k),
    IsKirchhoffMinor K → δ (K.submatrix σ σ) = δ K
  /-- Property (2): deletion–contraction recurrence `δ(K) = δ(K^∘) + δ(K^•)`. -/
  deletion_contraction : ∀ {m : ℕ} (K : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ),
    IsKirchhoffMinor K → 0 < ∑ j : Fin (m + 1), K 0 j →
    δ K = δ (K - Matrix.single 0 0 1) + δ (K.submatrix Fin.succ Fin.succ)
  /-- Property (3): vanishing when all row sums of `K` equal `0`. -/
  zero_of_rowSum_zero : ∀ {m : ℕ} (K : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ),
    IsKirchhoffMinor K → (∀ i : Fin (m + 1), ∑ j : Fin (m + 1), K i j = 0) →
    δ K = 0
  /-- Property (4): normalization `δ(I_k) = 1`. -/
  one_eq : ∀ (k : ℕ), δ (1 : Matrix (Fin k) (Fin k) ℤ) = 1

/-- The standard matrix determinant `K ↦ K.det` satisfies Petrunin's four properties. -/
theorem matrixDet_isKirchhoffTreeCount :
    IsKirchhoffTreeCount (fun K ↦ K.det) where
  perm_invariant K σ _ := Matrix.det_submatrix_equiv_self σ K
  deletion_contraction K _ _ := det_eq_det_sub_single_add_det_submatrix K
  zero_of_rowSum_zero K _ hrow :=
    Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors
      (v := fun _ ↦ (1 : ℤ)) (by ext i; simp [mulVec, dotProduct, hrow i])
      (i := 0) (mem_nonZeroDivisors_of_ne_zero one_ne_zero)
  one_eq _ := Matrix.det_one

private def extendPermLast {k : ℕ} (σ : Fin k ≃ Fin k) : Fin (k + 1) ≃ Fin (k + 1) where
  toFun := Fin.lastCases (Fin.last k) (fun i ↦ (σ i).castSucc)
  invFun := Fin.lastCases (Fin.last k) (fun i ↦ (σ.symm i).castSucc)
  left_inv x := by induction x using Fin.lastCases <;> simp
  right_inv x := by induction x using Fin.lastCases <;> simp

private lemma reconstructLaplacian_submatrix_perm {k : ℕ} (K : Matrix (Fin k) (Fin k) ℤ)
    (σ : Fin k ≃ Fin k) :
    reconstructLaplacian (K.submatrix σ σ) =
      (reconstructLaplacian K).submatrix (extendPermLast σ) (extendPermLast σ) := by
  refine (existsUnique_zeroSum_extension (K.submatrix σ σ)).unique
    ⟨by ext i j; simp, sum_row_reconstructLaplacian_eq_zero _,
      sum_col_reconstructLaplacian_eq_zero _⟩
    ⟨by ext i j; simp [extendPermLast], fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [submatrix_apply]
    rw [Equiv.sum_comp (extendPermLast σ) (fun j ↦ reconstructLaplacian K (extendPermLast σ i) j)]
    exact sum_row_reconstructLaplacian_eq_zero K _
  · simp only [submatrix_apply]
    rw [Equiv.sum_comp (extendPermLast σ) (fun i ↦ reconstructLaplacian K i (extendPermLast σ j))]
    exact sum_col_reconstructLaplacian_eq_zero K _

private lemma symmEdgeMult_submatrix_perm {k : ℕ} {K : Matrix (Fin k) (Fin k) ℤ}
    (hK : K.IsSymm) (σ : Fin k ≃ Fin k) (x y : Fin (k + 1)) :
    symmEdgeMult (K.submatrix σ σ) x y =
      symmEdgeMult K (extendPermLast σ x) (extendPermLast σ y) := by
  have hK' : (K.submatrix σ σ).IsSymm := by ext i j; exact congr_fun₂ hK (σ i) (σ j)
  rw [symmEdgeMult_eq_neg_of_isSymm hK', symmEdgeMult_eq_neg_of_isSymm hK,
    reconstructLaplacian_submatrix_perm K σ, submatrix_apply]

private lemma sym2_map_mk {α β : Type*} (f : α → β) (a b : α) :
    Sym2.map f s(a, b) = s(f a, f b) := rfl

private lemma sym2_map_symm_apply {α β : Type*} (e : α ≃ β) (s : Sym2 α) :
    Sym2.map e.symm (Sym2.map e s) = s := by
  induction s using Sym2.ind with | _ a b => simp

private lemma sym2_map_apply_symm {α β : Type*} (e : α ≃ β) (s : Sym2 β) :
    Sym2.map e (Sym2.map e.symm s) = s := sym2_map_symm_apply e.symm s

private lemma mem_reconstructEdgeFinset_map_perm {k : ℕ} {K : Matrix (Fin k) (Fin k) ℤ}
    (hK : K.IsSymm) (σ : Fin k ≃ Fin k) (e : Sym2 (Fin (k + 1)) × ℕ) :
    (Sym2.map (extendPermLast σ) e.1, e.2) ∈ reconstructEdgeFinset K ↔
      e ∈ reconstructEdgeFinset (K.submatrix σ σ) := by
  let σ' := extendPermLast σ
  simp only [mem_reconstructEdgeFinset_iff, symmEdgeMult_submatrix_perm hK σ]
  refine ⟨fun ⟨x, y, hxy, hs, hlt⟩ ↦ ⟨σ'.symm x, σ'.symm y, σ'.symm.injective.ne hxy,
      by rw [← sym2_map_mk, hs, sym2_map_symm_apply],
      by rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply]⟩,
    fun ⟨x, y, hxy, hs, hlt⟩ ↦ ⟨σ' x, σ' y, σ'.injective.ne hxy, by rw [← sym2_map_mk, hs], hlt⟩⟩

private noncomputable def reconstructGraphPermIso {k : ℕ} {K : Matrix (Fin k) (Fin k) ℤ}
    (hK : K.IsSymm) (σ : Fin k ≃ Fin k) :
    (reconstructGraph (K.submatrix σ σ)).Iso (reconstructGraph K) where
  vertexEquiv :=
    { toFun := fun x ↦ ⟨extendPermLast σ x.1, mem_univ _⟩
      invFun := fun y ↦ ⟨(extendPermLast σ).symm y.1, mem_univ _⟩
      left_inv := fun x ↦ Subtype.ext ((extendPermLast σ).symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext ((extendPermLast σ).apply_symm_apply y.1) }
  edgeEquiv :=
    { toFun := fun e ↦ ⟨(Sym2.map (extendPermLast σ) e.1.1, e.1.2),
        (mem_reconstructEdgeFinset_map_perm hK σ e.1).mpr e.2⟩
      invFun := fun e ↦ ⟨(Sym2.map (extendPermLast σ).symm e.1.1, e.1.2),
        (mem_reconstructEdgeFinset_map_perm hK σ _).mp (by rw [sym2_map_apply_symm]; exact e.2)⟩
      left_inv := fun e ↦ Subtype.ext <| Prod.ext (sym2_map_symm_apply _ _) rfl
      right_inv := fun e ↦ Subtype.ext <| Prod.ext (sym2_map_apply_symm _ _) rfl }
  map_isLink_iff := fun e x y ↦ by
    change (extendPermLast σ x.1 ≠ extendPermLast σ y.1 ∧
      s(extendPermLast σ x.1, extendPermLast σ y.1) =
        (Sym2.map (extendPermLast σ) e.1.1, e.1.2).1 ∧
      (e.1.2 : ℤ) < symmEdgeMult K (extendPermLast σ x.1) (extendPermLast σ y.1)) ↔
      (x.1 ≠ y.1 ∧ s(x.1, y.1) = e.1.1 ∧ (e.1.2 : ℤ) < symmEdgeMult (K.submatrix σ σ) x.1 y.1)
    simp only [symmEdgeMult_submatrix_perm hK σ]
    refine ⟨fun ⟨hxy, hs, hlt⟩ ↦ ⟨fun h ↦ hxy (congrArg (extendPermLast σ) h), ?_, hlt⟩,
      fun ⟨hxy, hs, hlt⟩ ↦ ⟨(extendPermLast σ).injective.ne hxy, by rw [← sym2_map_mk, hs], hlt⟩⟩
    have hs' := congrArg (Sym2.map (extendPermLast σ).symm) hs
    rwa [sym2_map_mk, (extendPermLast σ).symm_apply_apply,
      (extendPermLast σ).symm_apply_apply, sym2_map_symm_apply] at hs'

private lemma deltaOfKirchhoffMinor_perm {k : ℕ} {K : Matrix (Fin k) (Fin k) ℤ}
    (hK : K.IsSymm) (σ : Fin k ≃ Fin k) :
    deltaOfKirchhoffMinor (K.submatrix σ σ) = deltaOfKirchhoffMinor K :=
  congrArg Nat.cast (Iso.spanningTreeCount_eq (reconstructGraphPermIso hK σ))

private lemma deltaOfKirchhoffMinor_zero_of_rowSum_zero {m : ℕ}
    (K : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) (hK : IsKirchhoffMinor K)
    (hrow : ∀ i : Fin (m + 1), ∑ j : Fin (m + 1), K i j = 0) :
    deltaOfKirchhoffMinor K = 0 := by
  simp only [deltaOfKirchhoffMinor, Nat.cast_eq_zero]
  refine spanningTreeCount_eq_zero_of_not_connected fun hconn ↦ ?_
  obtain ⟨-, ⟨p⟩⟩ :=
    Graph.reachable_def.mp (hconn.reachable (mem_univ (Fin.last (m + 1))) (mem_univ 0))
  cases p with
  | @cons _ y _ e he _ =>
    obtain ⟨hne, _, hlt⟩ := he
    have hmult0 : symmEdgeMult K (Fin.last (m + 1)) y = 0 := by
      rw [symmEdgeMult_eq_neg_of_isSymm hK.1]
      induction y using Fin.lastCases with
      | last => exact absurd rfl hne
      | cast j' =>
        simp only [reconstructLaplacian_last_castSucc, neg_neg]
        rw [Finset.sum_congr rfl (fun r _ ↦ show K r j' = K j' r from congr_fun₂ hK.1 j' r),
          hrow j']
    omega

private lemma deltaOfKirchhoffMinor_one (k : ℕ) :
    deltaOfKirchhoffMinor (1 : Matrix (Fin k) (Fin k) ℤ) = 1 := by
  simp only [deltaOfKirchhoffMinor, Nat.cast_eq_one]
  let G := reconstructGraph (1 : Matrix (Fin k) (Fin k) ℤ)
  have h1 : IsKirchhoffMinor (1 : Matrix (Fin k) (Fin k) ℤ) := isKirchhoffMinor_one k
  have hmult_last : ∀ i : Fin k,
      symmEdgeMult (1 : Matrix (Fin k) (Fin k) ℤ) i.castSucc (Fin.last k) = 1 := fun i ↦ by
    rw [symmEdgeMult_eq_neg_of_isSymm h1.1, reconstructLaplacian_castSucc_last]
    simp [Matrix.one_apply]
  have hmult_cast : ∀ i j : Fin k, i ≠ j →
      symmEdgeMult (1 : Matrix (Fin k) (Fin k) ℤ) i.castSucc j.castSucc = 0 := fun i j hij ↦ by
    rw [symmEdgeMult_eq_neg_of_isSymm h1.1, reconstructLaplacian_castSucc_castSucc]; simp [hij]
  have hE : E(G) = Set.range (fun i : Fin k ↦ (s(i.castSucc, Fin.last k), (0 : ℕ))) := by
    ext e; rw [mem_reconstructGraph_edgeSet_iff, mem_reconstructEdgeFinset_iff, mem_range]
    refine ⟨?_, fun ⟨i, hi⟩ ↦ hi ▸ ⟨i.castSucc, Fin.last k, Fin.castSucc_ne_last i, rfl,
      by rw [hmult_last i]; norm_num⟩⟩
    rintro ⟨x, y, hxy, hs, hlt⟩
    induction x using Fin.lastCases <;> induction y using Fin.lastCases
    · exact absurd rfl hxy
    · rename_i j; rw [symmEdgeMult_comm _ hxy, hmult_last j] at hlt
      exact ⟨j, Prod.ext (Sym2.eq_swap.trans hs) (by omega)⟩
    · rename_i i; rw [hmult_last i] at hlt; exact ⟨i, Prod.ext hs (by omega)⟩
    · rename_i i j; rw [hmult_cast i j (Fin.castSucc_inj.ne.mp hxy)] at hlt; omega
  have hinj : Function.Injective (fun i : Fin k ↦ (s(i.castSucc, Fin.last k), (0 : ℕ))) := by
    intro i j h; rcases Sym2.eq_iff.mp (congrArg Prod.fst h) with ⟨h1', _⟩ | ⟨h1', _⟩
    exacts [Fin.castSucc_inj.mp h1', absurd h1' (Fin.castSucc_ne_last i)]
  have hconn : G.Connected := by
    rw [Graph.connected_iff_forall_reachable]
    have hfrom_last : ∀ x : Fin (k + 1), G.Reachable (Fin.last k) x := fun x ↦ by
      induction x using Fin.lastCases with
      | last => exact Graph.Reachable.refl (mem_univ _)
      | cast i => exact (Graph.IsLink.reachable
          (⟨Fin.castSucc_ne_last i, rfl, by rw [hmult_last i]; norm_num⟩ :
            G.IsLink (s(i.castSucc, Fin.last k), (0 : ℕ)) i.castSucc (Fin.last k))).symm
    exact ⟨⟨Fin.last k, mem_univ _⟩, fun x y _ _ ↦ (hfrom_last x).symm.trans (hfrom_last y)⟩
  have hE_ncard : E(G).ncard = k := by
    rw [hE, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hV_ncard : V(G).ncard = k + 1 := by
    rw [reconstructGraph_vertexSet, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  dsimp only [G] at hV_ncard hE_ncard
  exact spanningTreeCount_eq_one_of_isTree
    (Graph.isTree_iff_connected_and_ncard_vertexSet_eq.mpr ⟨hconn, by omega⟩)

private lemma fin_last_ne_zero (m : ℕ) : (Fin.last (m + 1) : Fin (m + 2)) ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp at this

private lemma reconstructLaplacian_sub_single_zero {m : ℕ}
    (K : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) :
    reconstructLaplacian (K - Matrix.single 0 0 1) =
      reconstructLaplacian K - Matrix.single 0 0 1 -
        Matrix.single (Fin.last (m + 1)) (Fin.last (m + 1)) 1 +
        Matrix.single 0 (Fin.last (m + 1)) 1 +
        Matrix.single (Fin.last (m + 1)) 0 1 := by
  have hsum00 : ∑ r : Fin (m + 1), ∑ c : Fin (m + 1),
      Matrix.single (0 : Fin (m + 1)) 0 (1 : ℤ) r c = 1 := by
    simp only [Matrix.single_apply]
    rw [Finset.sum_eq_single (0 : Fin (m + 1))
        (fun r _ hr ↦ Finset.sum_eq_zero fun c _ ↦ by simp [hr.symm]) (by simp),
      Finset.sum_eq_single (0 : Fin (m + 1)) (fun c _ hc ↦ by simp [hc.symm]) (by simp)]; simp
  have hcast_eq_zero : ∀ a : Fin (m + 1), ((0 : Fin (m + 2)) = a.castSucc) ↔ (0 = a) := fun a ↦
    ⟨fun h ↦ Fin.castSucc_inj.mp (Fin.castSucc_zero.trans h),
      fun h ↦ by subst h; exact Fin.castSucc_zero.symm⟩
  ext i j; induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · simp only [Matrix.sub_apply, Matrix.add_apply, reconstructLaplacian_last_last,
      Finset.sum_sub_distrib]
    rw [hsum00]; simp [(fin_last_ne_zero m).symm]
  · rename_i j'
    simp only [Matrix.sub_apply, Matrix.add_apply, reconstructLaplacian_last_castSucc,
      Finset.sum_sub_distrib, Matrix.single_apply, (Fin.castSucc_ne_last j').symm,
      (fin_last_ne_zero m).symm, and_false, false_and, ↓reduceIte, sub_zero, add_zero,
      hcast_eq_zero]
    by_cases hj0 : j' = 0
    · subst hj0; simp; ring
    · have hs : ∑ r : Fin (m + 1), (if (0 : Fin (m + 1)) = r ∧ 0 = j' then (1 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by simp [Ne.symm hj0]
      rw [hs]; simp [Ne.symm hj0]
  · rename_i i'
    simp only [Matrix.sub_apply, Matrix.add_apply, reconstructLaplacian_castSucc_last,
      Finset.sum_sub_distrib, Matrix.single_apply, (Fin.castSucc_ne_last i').symm,
      (fin_last_ne_zero m).symm, and_false, false_and, ↓reduceIte, sub_zero, add_zero,
      hcast_eq_zero]
    by_cases hi0 : i' = 0
    · subst hi0; simp; ring
    · have hs : ∑ c : Fin (m + 1), (if (0 : Fin (m + 1)) = i' ∧ 0 = c then (1 : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun c _ ↦ by simp [Ne.symm hi0]
      rw [hs]; simp [Ne.symm hi0]
  · rename_i i' j'
    simp only [Matrix.sub_apply, Matrix.add_apply, reconstructLaplacian_castSucc_castSucc,
      Matrix.single_apply, (Fin.castSucc_ne_last i').symm, (Fin.castSucc_ne_last j').symm,
      and_false, false_and, ↓reduceIte, sub_zero, add_zero, hcast_eq_zero]

private def contractVertexMap {m : ℕ} : Fin (m + 1) → Fin (m + 2) :=
  Fin.lastCases (Fin.last (m + 1)) (fun i ↦ i.castSucc.succ)

private def contractVertexInv {m : ℕ} : Fin (m + 2) → Fin (m + 1) :=
  Fin.lastCases (Fin.last m) (Fin.cases (Fin.last m) Fin.castSucc)

@[simp] private lemma contractVertexMap_last {m : ℕ} :
    contractVertexMap (Fin.last m) = Fin.last (m + 1) := by simp [contractVertexMap]

@[simp] private lemma contractVertexMap_castSucc {m : ℕ} (i : Fin m) :
    contractVertexMap i.castSucc = i.castSucc.succ := by simp [contractVertexMap]

@[simp] private lemma contractVertexInv_last {m : ℕ} :
    contractVertexInv (Fin.last (m + 1)) = Fin.last m := by simp [contractVertexInv]

@[simp] private lemma contractVertexInv_zero {m : ℕ} :
    contractVertexInv (0 : Fin (m + 2)) = Fin.last m := by
  dsimp [contractVertexInv]; rw [← Fin.castSucc_zero, Fin.lastCases_castSucc, Fin.cases_zero]

@[simp] private lemma contractVertexInv_castSucc_succ {m : ℕ} (j : Fin m) :
    contractVertexInv (j.castSucc.succ : Fin (m + 2)) = j.castSucc := by
  rw [← Fin.castSucc_succ]; simp [contractVertexInv, -Fin.castSucc_succ]

private lemma contractVertexInv_succ_castSucc {m : ℕ} (j : Fin m) :
    contractVertexInv (j.succ.castSucc : Fin (m + 2)) = j.castSucc := by
  simp [contractVertexInv, -Fin.castSucc_succ]

private lemma contractVertexInv_apply {m : ℕ} (i : Fin (m + 1)) :
    contractVertexInv (contractVertexMap i) = i := by
  induction i using Fin.lastCases <;> simp

private lemma contractVertexMap_ne_zero {m : ℕ} (i : Fin (m + 1)) :
    contractVertexMap i ≠ 0 := by
  induction i using Fin.lastCases <;> simp [fin_last_ne_zero m]

private def otherOfLast {m : ℕ} : Sym2 (Fin (m + 1)) → Option (Fin m) :=
  Sym2.lift ⟨fun a b ↦ if a = Fin.last m then Fin.lastCases none some b
    else if b = Fin.last m then Fin.lastCases none some a else none,
    fun a b ↦ by by_cases ha : a = Fin.last m <;> by_cases hb : b = Fin.last m <;> simp [ha, hb]⟩

@[simp] private lemma otherOfLast_castSucc_last {m : ℕ} (i : Fin m) :
    otherOfLast s(i.castSucc, Fin.last m) = some i := by simp [otherOfLast, Fin.castSucc_ne_last]

@[simp] private lemma otherOfLast_last_castSucc {m : ℕ} (i : Fin m) :
    otherOfLast s(Fin.last m, i.castSucc) = some i := by
  rw [Sym2.eq_swap, otherOfLast_castSucc_last]

@[simp] private lemma otherOfLast_castSucc_castSucc {m : ℕ} (i j : Fin m) :
    otherOfLast s(i.castSucc, j.castSucc) = none := by simp [otherOfLast, Fin.castSucc_ne_last]

private def liftNonZeroCast {m : ℕ} : Fin (m + 2) → Option (Fin m) :=
  Fin.lastCases none (Fin.cases none some)

@[simp] private lemma liftNonZeroCast_succ_castSucc {m : ℕ} (i : Fin m) :
    liftNonZeroCast (i.castSucc.succ : Fin (m + 2)) = some i := by
  rw [← Fin.castSucc_succ]; simp [liftNonZeroCast, -Fin.castSucc_succ]

private def otherOfLast2 {m : ℕ} : Sym2 (Fin (m + 2)) → Option (Fin m) :=
  Sym2.lift ⟨fun a b ↦ if a = Fin.last (m + 1) then liftNonZeroCast b
    else if b = Fin.last (m + 1) then liftNonZeroCast a else none,
    fun a b ↦ by
      by_cases ha : a = Fin.last (m + 1) <;> by_cases hb : b = Fin.last (m + 1) <;> simp [ha, hb]⟩

@[simp] private lemma otherOfLast2_succ_last {m : ℕ} (i : Fin m) :
    otherOfLast2 s(i.castSucc.succ, Fin.last (m + 1)) = some i := by
  rw [← Fin.castSucc_succ]
  simp [otherOfLast2, liftNonZeroCast, Fin.castSucc_ne_last, -Fin.castSucc_succ]

@[simp] private lemma otherOfLast2_last_succ {m : ℕ} (i : Fin m) :
    otherOfLast2 s(Fin.last (m + 1), i.castSucc.succ) = some i := by
  rw [Sym2.eq_swap, otherOfLast2_succ_last]

@[simp] private lemma otherOfLast2_castSucc_castSucc {m : ℕ} (i j : Fin (m + 1)) :
    otherOfLast2 s(i.castSucc, j.castSucc) = none := by simp [otherOfLast2, Fin.castSucc_ne_last]

@[simp] private lemma otherOfLast2_succ_castSucc_zero {m : ℕ} (i : Fin m) :
    otherOfLast2 s(i.castSucc.succ, (0 : Fin (m + 2))) = none := by
  rw [← Fin.castSucc_succ, ← Fin.castSucc_zero, otherOfLast2_castSucc_castSucc]

@[simp] private lemma otherOfLast2_succ_castSucc_succ_castSucc {m : ℕ} (i j : Fin m) :
    otherOfLast2 s(i.castSucc.succ, j.castSucc.succ) = none := by
  rw [← Fin.castSucc_succ, ← Fin.castSucc_succ, otherOfLast2_castSucc_castSucc]

private def otherOfZero2 {m : ℕ} : Sym2 (Fin (m + 2)) → Option (Fin m) :=
  Sym2.lift ⟨fun a b ↦ if a = 0 then liftNonZeroCast b
    else if b = 0 then liftNonZeroCast a else none,
    fun a b ↦ by by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]⟩

@[simp] private lemma otherOfZero2_succ_zero {m : ℕ} (i : Fin m) :
    otherOfZero2 s(i.castSucc.succ, 0) = some i := by simp [otherOfZero2]

@[simp] private lemma otherOfZero2_zero_succ {m : ℕ} (i : Fin m) :
    otherOfZero2 s(0, i.castSucc.succ) = some i := by rw [Sym2.eq_swap, otherOfZero2_succ_zero]

@[simp] private lemma otherOfZero2_succ_succ {m : ℕ} (i j : Fin (m + 1)) :
    otherOfZero2 s(i.succ, j.succ) = none := by simp [otherOfZero2]

private def contractFwdEdge {m : ℕ} (aMult : Fin m → ℕ)
    (e : Sym2 (Fin (m + 1)) × ℕ) : Sym2 (Fin (m + 2)) × ℕ :=
  match otherOfLast e.1 with
  | some i => if e.2 < aMult i then (s(i.castSucc.succ, Fin.last (m + 1)), e.2)
    else (s(i.castSucc.succ, 0), e.2 - aMult i)
  | none => (Sym2.map contractVertexMap e.1, e.2)

private def contractInvEdge {m : ℕ} (aMult : Fin m → ℕ)
    (e : Sym2 (Fin (m + 2)) × ℕ) : Sym2 (Fin (m + 1)) × ℕ :=
  match otherOfLast2 e.1 with
  | some i => (s(i.castSucc, Fin.last m), e.2)
  | none => match otherOfZero2 e.1 with
    | some i => (s(i.castSucc, Fin.last m), aMult i + e.2)
    | none => (Sym2.map contractVertexInv e.1, e.2)

private lemma contractInvEdge_fwdEdge {m : ℕ} (aMult : Fin m → ℕ)
    {e : Sym2 (Fin (m + 1)) × ℕ} {x y : Fin (m + 1)} (hxy : x ≠ y) (hs : s(x, y) = e.1) :
    contractInvEdge aMult (contractFwdEdge aMult e) = e := by
  rcases e with ⟨p, r⟩; dsimp only at hs; subst hs
  have hcl : ∀ i : Fin m,
      contractInvEdge aMult (contractFwdEdge aMult (s(i.castSucc, Fin.last m), r)) =
        (s(i.castSucc, Fin.last m), r) := fun i ↦ by
    simp only [contractFwdEdge, contractInvEdge, otherOfLast_castSucc_last]
    split_ifs with hr
    · simp
    · simp only [otherOfLast2_succ_castSucc_zero, otherOfZero2_succ_zero]
      exact Prod.ext rfl (by omega)
  induction x using Fin.lastCases <;> induction y using Fin.lastCases
  · exact absurd rfl hxy
  · rename_i j; rw [Sym2.eq_swap]; exact hcl j
  · rename_i i; exact hcl i
  · rename_i i j; simp [contractFwdEdge, contractInvEdge]

private lemma contractFwdEdge_invEdge {m : ℕ} (aMult : Fin m → ℕ)
    {e : Sym2 (Fin (m + 2)) × ℕ} {x y : Fin (m + 2)} (hxy : x ≠ y) (hs : s(x, y) = e.1)
    (hne0l : s(x, y) ≠ s(0, Fin.last (m + 1)))
    (hr_last : ∀ i : Fin m, s(x, y) = s(i.castSucc.succ, Fin.last (m + 1)) → e.2 < aMult i) :
    contractFwdEdge aMult (contractInvEdge aMult e) = e := by
  rcases e with ⟨p, r⟩; dsimp only at hs hr_last; subst hs
  have h0 : ∀ i : Fin m, contractFwdEdge aMult (contractInvEdge aMult (s(i.castSucc.succ, 0), r)) =
      (s(i.castSucc.succ, 0), r) := fun i ↦ by
    simp only [contractInvEdge, contractFwdEdge, otherOfLast2_succ_castSucc_zero,
      otherOfZero2_succ_zero, otherOfLast_castSucc_last]
    have hnotlt : ¬ (aMult i + r < aMult i) := by omega
    simp only [hnotlt, ↓reduceIte]; exact Prod.ext rfl (by omega)
  induction x using Fin.lastCases <;> induction y using Fin.lastCases
  · exact absurd rfl hxy
  · rename_i j; induction j using Fin.cases with
    | zero => exact absurd Sym2.eq_swap hne0l
    | succ j' =>
      rw [Sym2.eq_swap]; simp [contractInvEdge, contractFwdEdge, hr_last j' Sym2.eq_swap]
  · rename_i i; induction i using Fin.cases with
    | zero => exact absurd rfl hne0l
    | succ i' => simp [contractInvEdge, contractFwdEdge, hr_last i' rfl]
  · rename_i i j; induction i using Fin.cases <;> induction j using Fin.cases
    · exact absurd rfl hxy
    · rename_i j'; rw [Sym2.eq_swap]; exact h0 j'
    · rename_i i'; exact h0 i'
    · rename_i i' j'
      rw [Fin.castSucc_succ, Fin.castSucc_succ]; simp [contractInvEdge, contractFwdEdge]

private lemma contractProj_singleton_eq_iff_local {α : Type*} {β : Type*}
    {G : Graph α β} {ρ : β} {w u : α} (hρ : G.IsLink ρ w u) {x : α} (hx : x ∈ V(G)) (y : α) :
    G.contractProj {ρ} x = G.contractProj {ρ} y ↔
      x = y ∨ (x = w ∧ y = u) ∨ (x = u ∧ y = w) := by
  rw [G.contractProj_eq_iff_reachable_restrict hx]
  refine ⟨fun hr ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hr; clear hr hx
    induction p with
    | nil => exact Or.inl rfl
    | @cons a b _ e he _ ih =>
      obtain ⟨rfl, hab⟩ := he
      rcases hρ.eq_and_eq_or_eq_and_eq hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases ih with rfl | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> simp_all
  · rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Graph.Reachable.refl hx, Graph.IsLink.reachable (e := ρ) ⟨rfl, hρ⟩,
      Graph.IsLink.reachable (e := ρ) ⟨rfl, hρ.symm⟩]

private lemma contractInvEdge_fst_eq {m : ℕ} (aMult : Fin m → ℕ)
    {e : Sym2 (Fin (m + 2)) × ℕ} {a b : Fin (m + 2)}
    (hab : a ≠ b) (hs : s(a, b) = e.1) (hne0l : s(a, b) ≠ s(0, Fin.last (m + 1))) :
    (contractInvEdge aMult e).1 = s(contractVertexInv a, contractVertexInv b) := by
  rcases e with ⟨p, r⟩; dsimp only at hs; subst hs
  induction a using Fin.lastCases <;> induction b using Fin.lastCases
  · exact absurd rfl hab
  · rename_i j; induction j using Fin.cases with
    | zero => exact absurd Sym2.eq_swap hne0l
    | succ j' => rw [Fin.castSucc_succ]; simp [contractInvEdge, Sym2.eq_swap]
  · rename_i i; induction i using Fin.cases with
    | zero => exact absurd rfl hne0l
    | succ i' => rw [Fin.castSucc_succ]; simp [contractInvEdge]
  · rename_i i j; induction i using Fin.cases <;> induction j using Fin.cases
    · exact absurd rfl hab
    · rename_i j'; rw [Fin.castSucc_succ]; simp [contractInvEdge, Sym2.eq_swap]
    · rename_i i'; rw [Fin.castSucc_succ]; simp [contractInvEdge]
    · rename_i i' j'; simp [contractInvEdge]

private lemma spanningTreeCount_deleteEdges_loops {α β : Type*} {H : Graph α β}
    (hfinE : E(H).Finite) {L : Set β} (hL : ∀ e ∈ E(H) ∩ L, ∃ x, H.IsLoopAt e x) :
    (H.deleteEdges L).spanningTreeCount = H.spanningTreeCount := by
  have heq : H.deleteEdges L = H.deleteEdges (E(H) ∩ L) :=
    Graph.ext (by simp) fun e x y ↦ by
      simp only [Graph.deleteEdges_isLink, Set.mem_inter_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun ⟨_, hL'⟩ ↦ h2 hL'⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun hL' ↦ h2 ⟨h1.edge_mem, hL'⟩⟩⟩
  rw [heq]
  refine Set.Finite.induction_on (E(H) ∩ L) (hfinE.inter_of_left L)
    (motive := fun T _ ↦
      (∀ e ∈ T, ∃ x, H.IsLoopAt e x) → (H.deleteEdges T).spanningTreeCount = H.spanningTreeCount)
    ?_ ?_ hL
  · intro _; exact congrArg Graph.spanningTreeCount (Graph.ext (by simp) fun _ _ _ ↦ by simp)
  · intro e₀ S he₀ _ ih hL'
    have hsplit : H.deleteEdges (insert e₀ S) = (H.deleteEdges S).deleteEdges {e₀} :=
      Graph.ext (by simp) fun e x y ↦ by
        simp only [Graph.deleteEdges_isLink, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        tauto
    obtain ⟨x, hx⟩ := hL' e₀ (Set.mem_insert e₀ S)
    have hxS : (H.deleteEdges S).IsLoopAt e₀ x := by
      rw [← Graph.isLink_self_iff, Graph.deleteEdges_isLink]; exact ⟨hx, he₀⟩
    rw [hsplit, ← spanningTreeCount_delete_loop hxS]
    exact ih fun e he ↦ hL' e (Set.mem_insert_of_mem e₀ he)

private noncomputable def contractCornerIso {m : ℕ}
    (K : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) (hK : IsKirchhoffMinor K)
    (hpos : 0 < ∑ j : Fin (m + 1), K 0 j) :
    (reconstructGraph (K.submatrix Fin.succ Fin.succ)).Iso
      (((reconstructGraph K).contractEdges
        {(s(0, Fin.last (m + 1)), (∑ j : Fin (m + 1), K 0 j - 1).toNat)}).deleteEdges
          {e | e.1 = s(0, Fin.last (m + 1))}) := by
  classical
  let G := reconstructGraph K
  let K' := K.submatrix Fin.succ Fin.succ
  let G' := reconstructGraph K'
  have hK' : IsKirchhoffMinor K' := isKirchhoffMinor_submatrix_succ hK
  let c : ℤ := ∑ j : Fin (m + 1), K 0 j
  let ρ : Sym2 (Fin (m + 2)) × ℕ := (s(0, Fin.last (m + 1)), (c - 1).toNat)
  let L : Set (Sym2 (Fin (m + 2)) × ℕ) := {e | e.1 = s(0, Fin.last (m + 1))}
  let H := (G.contractEdges {ρ}).deleteEdges L
  have hmult_corner : symmEdgeMult K 0 (Fin.last (m + 1)) = c := by
    rw [symmEdgeMult_eq_neg_of_isSymm hK.1, ← Fin.castSucc_zero, reconstructLaplacian_castSucc_last]
    simp [c]
  have hρ_link : G.IsLink ρ 0 (Fin.last (m + 1)) := by
    refine ⟨(fin_last_ne_zero m).symm, rfl, ?_⟩
    dsimp only [ρ]; rw [hmult_corner]; exact (Int.lt_toNat).mp (by omega)
  have hproj_iff : ∀ x y : Fin (m + 2),
      G.contractProj {ρ} x = G.contractProj {ρ} y ↔
        x = y ∨ (x = 0 ∧ y = Fin.last (m + 1)) ∨ (x = Fin.last (m + 1) ∧ y = 0) :=
    fun x y ↦ contractProj_singleton_eq_iff_local hρ_link (show x ∈ V(G) from mem_univ x) y
  have hproj_inv : ∀ x : Fin (m + 2),
      G.contractProj {ρ} (contractVertexMap (contractVertexInv x)) = G.contractProj {ρ} x := by
    intro x; rw [hproj_iff]
    induction x using Fin.lastCases with
    | last => simp
    | cast j => induction j using Fin.cases with
      | zero => exact Or.inr (Or.inr ⟨by simp, rfl⟩)
      | succ _ => exact Or.inl (by simp)
  let aMult : Fin m → ℕ := fun i ↦ (symmEdgeMult K i.castSucc.succ (Fin.last (m + 1))).toNat
  let bMult : Fin m → ℕ := fun i ↦ (symmEdgeMult K i.castSucc.succ 0).toNat
  have haMult_cast : ∀ i : Fin m,
      (aMult i : ℤ) = symmEdgeMult K i.castSucc.succ (Fin.last (m + 1)) := fun i ↦
    Int.toNat_of_nonneg (symmEdgeMult_nonneg_of_isKirchhoffMinor hK
      (by rw [← Fin.castSucc_succ]; exact Fin.castSucc_ne_last i.succ))
  have hbMult_cast : ∀ i : Fin m, (bMult i : ℤ) = symmEdgeMult K i.castSucc.succ 0 := fun i ↦
    Int.toNat_of_nonneg (symmEdgeMult_nonneg_of_isKirchhoffMinor hK (Fin.succ_ne_zero _))
  have hK'_last : ∀ i : Fin m,
      symmEdgeMult K' i.castSucc (Fin.last m) = (aMult i : ℤ) + (bMult i : ℤ) := fun i ↦ by
    rw [haMult_cast, hbMult_cast, symmEdgeMult_eq_neg_of_isSymm hK'.1,
      symmEdgeMult_eq_neg_of_isSymm hK.1, symmEdgeMult_eq_neg_of_isSymm hK.1,
      ← Fin.castSucc_succ, reconstructLaplacian_castSucc_last, reconstructLaplacian_castSucc_last,
      ← Fin.castSucc_zero, reconstructLaplacian_castSucc_castSucc]
    have hrow := hK.2.2 i.succ; have hsum := Fin.sum_univ_succ (fun l : Fin (m + 1) ↦ K i.succ l)
    simp only [K', submatrix_apply]; linarith
  have hK'_cast : ∀ i j : Fin m, i ≠ j →
      symmEdgeMult K' i.castSucc j.castSucc = symmEdgeMult K i.castSucc.succ j.castSucc.succ := by
    intro i j _; rw [symmEdgeMult_eq_neg_of_isSymm hK'.1, symmEdgeMult_eq_neg_of_isSymm hK.1,
      ← Fin.castSucc_succ, ← Fin.castSucc_succ,
      reconstructLaplacian_castSucc_castSucc, reconstructLaplacian_castSucc_castSucc]; rfl
  have hfwd_link : ∀ (e : E(G')) (x y : Fin (m + 1)), G'.IsLink e.1 x y →
      G.IsLink (contractFwdEdge aMult e.1) (contractVertexMap x) (contractVertexMap y) ∨
        (∃ a b : Fin (m + 2), G.IsLink (contractFwdEdge aMult e.1) a b ∧
          G.contractProj {ρ} a = G.contractProj {ρ} (contractVertexMap x) ∧
          G.contractProj {ρ} b = G.contractProj {ρ} (contractVertexMap y)) := by
    have hcl : ∀ (e : E(G')) (i : Fin m), G'.IsLink e.1 i.castSucc (Fin.last m) →
        G.IsLink (contractFwdEdge aMult e.1) (contractVertexMap i.castSucc)
            (contractVertexMap (Fin.last m)) ∨
          (∃ a b, G.IsLink (contractFwdEdge aMult e.1) a b ∧
            G.contractProj {ρ} a = G.contractProj {ρ} (contractVertexMap i.castSucc) ∧
            G.contractProj {ρ} b = G.contractProj {ρ} (contractVertexMap (Fin.last m))) := by
      intro e i hlink; rcases e with ⟨⟨p, r⟩, he⟩; obtain ⟨hxy, hs, hlt⟩ := hlink
      dsimp only at hs hlt; subst hs
      simp only [contractFwdEdge, otherOfLast_castSucc_last, hK'_last i,
        contractVertexMap_castSucc, contractVertexMap_last] at hlt ⊢
      split_ifs with hr
      · left; refine ⟨by rw [← Fin.castSucc_succ]; exact Fin.castSucc_ne_last i.succ, rfl, ?_⟩
        rw [← haMult_cast i]; exact Int.ofNat_lt.mpr hr
      · right; refine ⟨i.castSucc.succ, 0, ⟨Fin.succ_ne_zero _, rfl, ?_⟩, rfl, ?_⟩
        · rw [← hbMult_cast i]; omega
        · rw [hproj_iff]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    intro e x y hlink; induction x using Fin.lastCases <;> induction y using Fin.lastCases
    · exact absurd rfl hlink.1
    · rename_i j; rcases hcl e j hlink.symm with hl | ⟨a, b, hl, ha, hb⟩
      exacts [Or.inl hl.symm, Or.inr ⟨b, a, hl.symm, hb, ha⟩]
    · rename_i i; exact hcl e i hlink
    · rename_i i j; rcases e with ⟨⟨p, r⟩, he⟩; obtain ⟨hxy, hs, hlt⟩ := hlink
      dsimp only at hs hlt; subst hs; have hij : i ≠ j := Fin.castSucc_inj.ne.mp hxy
      simp only [contractFwdEdge, otherOfLast_castSucc_castSucc, sym2_map_mk,
        contractVertexMap_castSucc]; left
      refine ⟨?_, rfl, by rwa [← hK'_cast i j hij]⟩
      rw [← Fin.castSucc_succ, ← Fin.castSucc_succ]
      exact Fin.castSucc_inj.ne.mpr ((Fin.succ_injective m).ne hij)
  have hfwd_ne0l : ∀ e : E(G'), (contractFwdEdge aMult e.1).1 ≠ s(0, Fin.last (m + 1)) := by
    intro e hf; rcases e with ⟨⟨p, r⟩, he⟩; dsimp only [contractFwdEdge] at hf
    cases hopt : otherOfLast p with
    | some i =>
      rw [hopt] at hf; simp only at hf
      have hil : i.castSucc.succ ≠ Fin.last (m + 1) := by
        rw [← Fin.castSucc_succ]; exact Fin.castSucc_ne_last i.succ
      split_ifs at hf <;> rcases Sym2.eq_iff.mp hf with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        exact absurd h1 (by first | exact Fin.succ_ne_zero _ | exact hil)
    | none =>
      rw [hopt] at hf; simp only at hf; induction p using Sym2.ind with
      | _ u v =>
        rw [sym2_map_mk] at hf; rcases Sym2.eq_iff.mp hf with ⟨h1, _⟩ | ⟨_, h2⟩
        exacts [contractVertexMap_ne_zero u h1, contractVertexMap_ne_zero v h2]
  have hfwd_mem : ∀ e : E(G'), contractFwdEdge aMult e.1 ∈ E(H) := by
    intro e; dsimp only [H]; rw [Graph.edgeSet_deleteEdges, Graph.edgeSet_contractEdges]
    refine ⟨⟨?_, fun h ↦ hfwd_ne0l e (congrArg Prod.fst h)⟩, hfwd_ne0l e⟩
    obtain ⟨x, y, hxy⟩ := G'.exists_isLink_of_mem_edgeSet e.2
    rcases hfwd_link e x y hxy with hl | ⟨a, b, hl, _, _⟩ <;> exact hl.edge_mem
  have hedge_mem_H : ∀ e : E(H), e.1 ∈ E(G) ∧ e.1.1 ≠ s(0, Fin.last (m + 1)) := by
    intro e; let f : Sym2 (Fin (m + 2)) × ℕ := e.1
    have hf : f ∈ E((G.contractEdges {ρ}).deleteEdges L) := e.2
    rw [Graph.edgeSet_deleteEdges, Graph.edgeSet_contractEdges] at hf; exact ⟨hf.1.1, hf.2⟩
  have hinv_mem : ∀ e : E(H), contractInvEdge aMult e.1 ∈ E(G') := by
    intro e; obtain ⟨he1, heL⟩ := hedge_mem_H e
    obtain ⟨x, y, hxy, hs, hlt⟩ := (mem_reconstructEdgeFinset_iff K e.1).mp he1
    rcases e with ⟨⟨p, r⟩, he⟩; dsimp only at hs hlt heL ⊢; subst hs
    rw [mem_reconstructGraph_edgeSet_iff, mem_reconstructEdgeFinset_iff]
    have hlast_case : ∀ (i : Fin (m + 1)) (r : ℕ),
        s(i.castSucc, Fin.last (m + 1)) ≠ s(0, Fin.last (m + 1)) →
        (r : ℤ) < symmEdgeMult K i.castSucc (Fin.last (m + 1)) →
        ∃ a b : Fin (m + 1), a ≠ b ∧
          s(a, b) = (contractInvEdge aMult (s(i.castSucc, Fin.last (m + 1)), r)).1 ∧
          ((contractInvEdge aMult (s(i.castSucc, Fin.last (m + 1)), r)).2 : ℤ) <
            symmEdgeMult K' a b := by
      intro i r hne0l hlt'; induction i using Fin.cases with
      | zero =>
        rw [(Fin.castSucc_zero : (0 : Fin (m + 1)).castSucc = 0)] at hne0l; exact absurd rfl hne0l
      | succ i' =>
        rw [Fin.castSucc_succ] at hlt' ⊢; simp only [contractInvEdge, otherOfLast2_succ_last]
        refine ⟨i'.castSucc, Fin.last m, Fin.castSucc_ne_last i', rfl, ?_⟩
        rw [hK'_last i']; rw [← haMult_cast i'] at hlt'; omega
    have hzero_case : ∀ (i' : Fin m) (r : ℕ), (r : ℤ) < symmEdgeMult K i'.castSucc.succ 0 →
        ∃ a b : Fin (m + 1), a ≠ b ∧
          s(a, b) = (contractInvEdge aMult (s(i'.castSucc.succ, 0), r)).1 ∧
          ((contractInvEdge aMult (s(i'.castSucc.succ, 0), r)).2 : ℤ) <
            symmEdgeMult K' a b := by
      intro i' r hlt'
      simp only [contractInvEdge, otherOfLast2_succ_castSucc_zero, otherOfZero2_succ_zero]
      refine ⟨i'.castSucc, Fin.last m, Fin.castSucc_ne_last i', rfl, ?_⟩
      rw [hK'_last i']; rw [← hbMult_cast i'] at hlt'; omega
    have h0 : ((0 : Fin (m + 1)).castSucc : Fin (m + 2)) = 0 := Fin.castSucc_zero
    induction x using Fin.lastCases <;> induction y using Fin.lastCases
    · exact absurd rfl hxy
    · rename_i j; rw [Sym2.eq_swap] at heL
      rw [(Prod.ext Sym2.eq_swap rfl :
        (s(Fin.last (m + 1), j.castSucc), r) = (s(j.castSucc, Fin.last (m + 1)), r))]
      exact hlast_case j r heL (symmEdgeMult_comm K hxy ▸ hlt)
    · rename_i i; exact hlast_case i r heL hlt
    · rename_i i j; induction i using Fin.cases <;> induction j using Fin.cases
      · exact absurd rfl hxy
      · rename_i j'; rw [h0, Fin.castSucc_succ] at hlt ⊢
        rw [(Prod.ext Sym2.eq_swap rfl :
          (s((0 : Fin (m + 2)), j'.castSucc.succ), r) = (s(j'.castSucc.succ, 0), r))]
        exact hzero_case j' r (symmEdgeMult_comm K hxy ▸ hlt)
      · rename_i i'; rw [h0, Fin.castSucc_succ] at hlt ⊢; exact hzero_case i' r hlt
      · rename_i i' j'; rw [Fin.castSucc_succ, Fin.castSucc_succ] at hlt ⊢
        simp only [contractInvEdge, otherOfLast2_succ_castSucc_succ_castSucc,
          otherOfZero2_succ_succ, sym2_map_mk, contractVertexInv_castSucc_succ]
        have hij : i' ≠ j' := fun h ↦ hxy (by rw [h])
        refine ⟨i'.castSucc, j'.castSucc, Fin.castSucc_inj.ne.mpr hij, rfl, ?_⟩
        rwa [hK'_cast i' j' hij]
  have hz_ex : ∀ z : V(H), ∃ a ∈ V(G), G.contractProj {ρ} a = z.1 := fun z ↦ by
    simpa [H, Graph.vertexSet_deleteEdges, Graph.vertexSet_contractEdges] using z.2
  let pickVert (z : V(H)) : Fin (m + 2) := Classical.choose (hz_ex z)
  have hpickVert_spec : ∀ z, G.contractProj {ρ} (pickVert z) = z.1 := fun z ↦
    (Classical.choose_spec (hz_ex z)).2
  have hproj_inj : ∀ (a : Fin (m + 2)) (x : Fin (m + 1)),
      G.contractProj {ρ} a = G.contractProj {ρ} (contractVertexMap x) →
      contractVertexInv a = x := by
    intro a x h; have hp := (hproj_inv a).trans h; rw [hproj_iff] at hp
    rcases hp with h1 | ⟨h1, _⟩ | ⟨_, h2⟩
    · exact (contractVertexInv_apply _).symm.trans
        ((congrArg contractVertexInv h1).trans (contractVertexInv_apply _))
    exacts [absurd h1 (contractVertexMap_ne_zero _), absurd h2 (contractVertexMap_ne_zero _)]
  exact
    { vertexEquiv :=
        { toFun := fun x ↦ ⟨G.contractProj {ρ} (contractVertexMap x.1), by
            rw [Graph.vertexSet_deleteEdges]
            exact Graph.contractProj_mem_vertexSet (G := G)
              (by rw [reconstructGraph_vertexSet]; exact mem_univ _)⟩
          invFun := fun z ↦ ⟨contractVertexInv (pickVert z),
            show contractVertexInv (pickVert z) ∈ V(G') from mem_univ _⟩
          left_inv := fun x ↦ Subtype.ext <| hproj_inj _ x.1 (hpickVert_spec _)
          right_inv := fun z ↦ Subtype.ext ((hproj_inv (pickVert z)).trans (hpickVert_spec z)) }
      edgeEquiv :=
        { toFun := fun e ↦ ⟨contractFwdEdge aMult e.1, hfwd_mem e⟩
          invFun := fun e ↦ ⟨contractInvEdge aMult e.1, hinv_mem e⟩
          left_inv := fun e ↦ Subtype.ext <| by
            obtain ⟨x, y, hxy, hs, _⟩ := (mem_reconstructEdgeFinset_iff K' e.1).mp
              ((mem_reconstructGraph_edgeSet_iff K' e.1).mp e.2)
            exact contractInvEdge_fwdEdge aMult hxy hs
          right_inv := fun e ↦ Subtype.ext <| by
            obtain ⟨he1, heL⟩ := hedge_mem_H e
            obtain ⟨x, y, hxy, hs, hlt⟩ := (mem_reconstructEdgeFinset_iff K e.1).mp he1
            rcases e with ⟨⟨p, r⟩, he⟩; dsimp only at hs hlt heL; subst hs
            refine contractFwdEdge_invEdge aMult hxy rfl heL (fun i hi ↦ ?_)
            rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [← haMult_cast i] at hlt; exact Int.ofNat_lt.mp hlt
            · rw [symmEdgeMult_comm _ hxy, ← haMult_cast i] at hlt; exact Int.ofNat_lt.mp hlt }
      map_isLink_iff := fun e x y ↦ by
        rw [Graph.deleteEdges_isLink, Graph.contractEdges_isLink]
        simp only [mem_singleton_iff, Set.mem_ofPred_eq]
        refine ⟨?_, fun h ↦ ?_⟩
        · rintro ⟨⟨a, b, hl, _, ha, hb⟩, hnotL⟩
          have hxa : contractVertexInv a = x.1 := hproj_inj a x.1 ha
          have hyb : contractVertexInv b = y.1 := hproj_inj b y.1 hb
          obtain ⟨u, v, huv, hs, _⟩ := (mem_reconstructEdgeFinset_iff K' e.1).mp
            ((mem_reconstructGraph_edgeSet_iff K' e.1).mp e.2)
          have hinv_e : contractInvEdge aMult (contractFwdEdge aMult e.1) = e.1 :=
            contractInvEdge_fwdEdge aMult huv hs
          obtain ⟨u', v', huv', hs', hlt'⟩ := (mem_reconstructEdgeFinset_iff K' e.1).mp
            (hinv_e ▸ hinv_mem ⟨contractFwdEdge aMult e.1, hfwd_mem e⟩)
          obtain ⟨_, hs_hl, _⟩ := (reconstructGraph_isLink_iff K _ a b).mp hl
          have hne0l : s(a, b) ≠ s(0, Fin.last (m + 1)) := fun h ↦ hnotL (hs_hl.symm.trans h)
          have hxy_ne : x.1 ≠ y.1 := by
            intro h
            have hab_eq := ha.trans ((Subtype.ext h : x = y) ▸ hb).symm
            rcases (hproj_iff a b).mp hab_eq with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [hl.1 rfl, hne0l rfl, hne0l Sym2.eq_swap]
          have he1 : (contractInvEdge aMult (contractFwdEdge aMult e.1)).1 =
              s(contractVertexInv a, contractVertexInv b) :=
            contractInvEdge_fst_eq aMult hl.1 hs_hl hne0l
          refine ⟨hxy_ne, by rw [← hxa, ← hyb, ← he1, hinv_e], ?_⟩
          have hs_eq : s(x.1, y.1) = s(u', v') := by rw [← hxa, ← hyb, ← he1, hinv_e, ← hs']
          rcases Sym2.eq_iff.mp hs_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hlt'
          · exact symmEdgeMult_comm K' huv' ▸ hlt'
        · have hneρ : contractFwdEdge aMult e.1 ≠ ρ := fun h' ↦ hfwd_ne0l e (congrArg Prod.fst h')
          rcases hfwd_link e x.1 y.1 h with hl | ⟨a, b, hl, ha, hb⟩
          · exact ⟨⟨contractVertexMap x.1, contractVertexMap y.1, hl, hneρ, rfl, rfl⟩, hfwd_ne0l e⟩
          · exact ⟨⟨a, b, hl, hneρ, ha, hb⟩, hfwd_ne0l e⟩ }

private lemma neg_reconstructLaplacian_sub_single_zero_of_ne {m : ℕ}
    (K : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) {x y : Fin (m + 2)} (hxy : x ≠ y) :
    -reconstructLaplacian (K - Matrix.single 0 0 1) x y =
      -reconstructLaplacian K x y - if s(x, y) = s(0, Fin.last (m + 1)) then 1 else 0 := by
  rw [reconstructLaplacian_sub_single_zero]
  by_cases hpair : s(x, y) = s(0, Fin.last (m + 1))
  · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [fin_last_ne_zero m, (fin_last_ne_zero m).symm] <;> ring
  · have h0l : ¬ ((0 : Fin (m + 2)) = x ∧ Fin.last (m + 1) = y) :=
      fun ⟨h1, h2⟩ ↦ hpair (by rw [← h1, ← h2])
    have hl0 : ¬ (Fin.last (m + 1) = x ∧ (0 : Fin (m + 2)) = y) :=
      fun ⟨h1, h2⟩ ↦ hpair (by rw [← h1, ← h2, Sym2.eq_swap])
    have h00 : ¬ ((0 : Fin (m + 2)) = x ∧ (0 : Fin (m + 2)) = y) :=
      fun ⟨h1, h2⟩ ↦ hxy (h1.symm.trans h2)
    have hll : ¬ (Fin.last (m + 1) = x ∧ Fin.last (m + 1) = y) :=
      fun ⟨h1, h2⟩ ↦ hxy (h1.symm.trans h2)
    simp [hpair, h0l, hl0, h00, hll]

private lemma deltaOfKirchhoffMinor_deletion_contraction {m : ℕ}
    (K : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) (hK : IsKirchhoffMinor K)
    (hpos : 0 < ∑ j : Fin (m + 1), K 0 j) :
    deltaOfKirchhoffMinor K =
      deltaOfKirchhoffMinor (K - Matrix.single 0 0 1) +
        deltaOfKirchhoffMinor (K.submatrix Fin.succ Fin.succ) := by
  let G := reconstructGraph K
  let c : ℤ := ∑ j : Fin (m + 1), K 0 j
  let ρ : Sym2 (Fin (m + 2)) × ℕ := (s(0, Fin.last (m + 1)), (c - 1).toNat)
  let L : Set (Sym2 (Fin (m + 2)) × ℕ) := {e | e.1 = s(0, Fin.last (m + 1))}
  have hmult_corner : symmEdgeMult K 0 (Fin.last (m + 1)) = c := by
    rw [symmEdgeMult_eq_neg_of_isSymm hK.1, ← Fin.castSucc_zero, reconstructLaplacian_castSucc_last]
    simp [c]
  have hρ_link : G.IsLink ρ 0 (Fin.last (m + 1)) := by
    refine ⟨(fin_last_ne_zero m).symm, rfl, ?_⟩
    dsimp only [ρ]; rw [hmult_corner]; exact (Int.lt_toNat).mp (by omega)
  have hdc := spanningTreeCount_deletion_contraction hρ_link.edge_mem
    fun x hx ↦ (instLooplessReconstructGraph K).not_isLoopAt ρ x hx
  have hdel_eq : G.deleteEdges {ρ} = reconstructGraph (K - Matrix.single 0 0 1) := by
    have hK₀ := isKirchhoffMinor_sub_single_zero hK hpos
    have hrec_corner : ∀ x y : Fin (m + 2), s(x, y) = s(0, Fin.last (m + 1)) →
        -reconstructLaplacian K x y = c := by
      intro x y hpair; rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [← Fin.castSucc_zero, reconstructLaplacian_castSucc_last]; simp [c]
      · rw [← Fin.castSucc_zero, reconstructLaplacian_last_castSucc,
          Finset.sum_congr rfl fun r _ ↦ show K r 0 = K 0 r from congr_fun₂ hK.1 0 r, neg_neg]
    refine Graph.ext (by simp [G]) fun e x y ↦ ?_
    rw [Graph.deleteEdges_isLink, mem_singleton_iff]
    simp only [G, reconstructGraph_isLink_iff, symmEdgeMult_eq_neg_of_isSymm hK.1,
      symmEdgeMult_eq_neg_of_isSymm hK₀.1]
    refine ⟨fun ⟨⟨hxy, hs, hlt⟩, heρ⟩ ↦ ⟨hxy, hs, ?_⟩, fun ⟨hxy, hs, hlt⟩ ↦ ?_⟩
    · rw [neg_reconstructLaplacian_sub_single_zero_of_ne K hxy]; split_ifs with hpair
      · have := hrec_corner x y hpair
        have : e.2 ≠ (c - 1).toNat := fun h ↦ heρ (Prod.ext (hs.symm.trans hpair) h); omega
      · omega
    · rw [neg_reconstructLaplacian_sub_single_zero_of_ne K hxy] at hlt; split_ifs at hlt with hpair
      · have := hrec_corner x y hpair; refine ⟨⟨hxy, hs, by omega⟩, fun h ↦ ?_⟩
        have he2 := congrArg Prod.snd h; dsimp only [ρ] at he2; omega
      · refine ⟨⟨hxy, hs, by omega⟩, fun h ↦ hpair (hs.trans (congrArg Prod.fst h))⟩
  have hloops : ∀ e ∈ E(G.contractEdges {ρ}) ∩ L, ∃ x, (G.contractEdges {ρ}).IsLoopAt e x := by
    intro e ⟨heH, heL⟩
    have heG : e ∈ E(G) \ {ρ} := (Graph.edgeSet_contractEdges G {ρ}) ▸ heH
    obtain ⟨x, y, hxy, hs, hlt⟩ := (mem_reconstructEdgeFinset_iff K e).mp heG.1
    have hlinkG : G.IsLink e 0 (Fin.last (m + 1)) := ⟨(fin_last_ne_zero m).symm, heL.symm, by
      rcases Sym2.eq_iff.mp (hs.trans heL) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hlt, symmEdgeMult_comm _ hxy ▸ hlt]⟩
    refine ⟨G.contractProj {ρ} 0, ?_⟩; rw [← Graph.isLink_self_iff, Graph.contractEdges_isLink]
    refine ⟨0, Fin.last (m + 1), hlinkG, heG.2, rfl, ?_⟩
    rw [contractProj_singleton_eq_iff_local hρ_link
      (show Fin.last (m + 1) ∈ V(G) from mem_univ _) 0]
    exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  have hcon_eq : (G.contractEdges {ρ}).spanningTreeCount =
      ((G.contractEdges {ρ}).deleteEdges L).spanningTreeCount :=
    (spanningTreeCount_deleteEdges_loops
      ((Graph.edgeSet_contractEdges G {ρ}).symm ▸ (Set.toFinite E(G)).sdiff) hloops).symm
  simp only [deltaOfKirchhoffMinor]
  rw [hdc, hdel_eq, hcon_eq, (Iso.spanningTreeCount_eq (contractCornerIso K hK hpos)).symm,
    Nat.cast_add]

/-- Petrunin's reconstructed spanning-tree count `δ(K) = τ(reconstructGraph K)` satisfies all
four axioms `IsKirchhoffTreeCount`. -/
theorem deltaOfKirchhoffMinor_isKirchhoffTreeCount :
    IsKirchhoffTreeCount deltaOfKirchhoffMinor where
  perm_invariant _ σ hK := deltaOfKirchhoffMinor_perm hK.1 σ
  deletion_contraction K hK hpos := deltaOfKirchhoffMinor_deletion_contraction K hK hpos
  zero_of_rowSum_zero K hK hrow := deltaOfKirchhoffMinor_zero_of_rowSum_zero K hK hrow
  one_eq k := deltaOfKirchhoffMinor_one k

/-- **Petrunin's Property (5) Uniqueness (`trees.tex`, lines 520–530)**: any function `δ`
satisfying Petrunin's four axioms (`IsKirchhoffTreeCount δ`) agrees with the determinant `K.det`
on every Kirchhoff minor `K`. -/
theorem isKirchhoffTreeCount_unique {δ : ∀ {k : ℕ}, Matrix (Fin k) (Fin k) ℤ → ℤ}
    (hδ : IsKirchhoffTreeCount δ) {k : ℕ} (K : Matrix (Fin k) (Fin k) ℤ)
    (hK : IsKirchhoffMinor K) : δ K = K.det := by
  induction k with
  | zero => rw [Subsingleton.elim K (1 : Matrix (Fin 0) (Fin 0) ℤ), hδ.one_eq 0, Matrix.det_one]
  | succ m ih =>
    let tot : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ → ℕ :=
      fun M ↦ (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), M i j).toNat
    have hnonneg : ∀ M, IsKirchhoffMinor M → 0 ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), M i j :=
      fun _ hM ↦ Finset.sum_nonneg fun i _ ↦ hM.2.2 i
    suffices h : ∀ (s : ℕ) (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ),
        IsKirchhoffMinor M → tot M = s → δ M = M.det from h (tot K) K hK rfl
    intro s; induction s with
    | zero =>
      intro M hM hs; have := hnonneg M hM; dsimp only [tot] at hs
      have hall0 : ∀ i : Fin (m + 1), ∑ j : Fin (m + 1), M i j = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hM.2.2 j).mp (by omega) i (Finset.mem_univ i)
      rw [hδ.zero_of_rowSum_zero M hM hall0,
        matrixDet_isKirchhoffTreeCount.zero_of_rowSum_zero M hM hall0]
    | succ s ih_s =>
      intro M hM hs; have := hnonneg M hM; dsimp only [tot] at hs
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (m + 1), 0 < ∑ j : Fin (m + 1), M i₀ j := by
        by_contra hall; push Not at hall
        have := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦ hall i; omega
      let σ : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap 0 i₀
      let M' := M.submatrix σ σ
      have hM' : IsKirchhoffMinor M' := isKirchhoffMinor_submatrix_perm hM σ
      have hpos0 : 0 < ∑ j : Fin (m + 1), M' 0 j := by
        simp only [M', submatrix_apply, σ, Equiv.swap_apply_left]
        rw [Equiv.sum_comp (Equiv.swap 0 i₀) (fun j ↦ M i₀ j)]; exact hi₀
      have htot' : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), M' i j =
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), M i j := by
        simp only [M', submatrix_apply]; rw [Equiv.sum_comp σ (fun i ↦ ∑ j, M i (σ j))]
        exact Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp σ (fun j ↦ M i j)
      have hsingle : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          Matrix.single (0 : Fin (m + 1)) 0 (1 : ℤ) i j = 1 := by
        simp only [Matrix.single_apply]
        rw [Finset.sum_eq_single 0 (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hi])
            (by simp), Finset.sum_eq_single 0 (fun j _ hj ↦ by simp [Ne.symm hj]) (by simp)]; simp
      have hs'₀ : tot (M' - Matrix.single 0 0 1) = s := by
        dsimp only [tot]; simp only [Matrix.sub_apply, Finset.sum_sub_distrib, hsingle]; omega
      rw [← hδ.perm_invariant M σ hM, hδ.deletion_contraction M' hM' hpos0,
        ih_s _ (isKirchhoffMinor_sub_single_zero hM' hpos0) hs'₀,
        ih _ (isKirchhoffMinor_submatrix_succ hM'),
        ← det_eq_det_sub_single_add_det_submatrix M', Matrix.det_submatrix_equiv_self σ M]

end AxiomaticCharacterization

/-! ### 5. The Matrix–Tree Theorem (`(**)`) and Cross-Check (`trees.tex`, line 533) -/

section MatrixTreeTheorem

private lemma multigraphAdjMatrix_eq_finsum {n : ℕ} {β : Type*}
    (G : Graph (Fin n) β) [Fintype E(G)] (x y : Fin n)
    [DecidablePred fun f : β ↦ G.IsLink f x y] :
    multigraphAdjMatrix G x y = ∑ᶠ f ∈ E(G), if G.IsLink f x y then (1 : ℤ) else 0 := by
  have hfin : (E(G) : Set β).Finite := Set.toFinite (E(G) : Set β)
  rw [multigraphAdjMatrix_apply_eq_card, finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_boole]
  refine congrArg (Nat.cast : ℕ → ℤ) (Finset.card_bij
    (s := Finset.univ.filter fun e : E(G) ↦ G.IsLink e.1 x y)
    (t := hfin.toFinset.filter fun f : β ↦ G.IsLink f x y) (fun e _ ↦ e.1)
    (fun e he ↦ Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr e.2, (Finset.mem_filter.mp he).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun f hf ↦ ?_))
  obtain ⟨hfE, hfl⟩ := Finset.mem_filter.mp hf
  exact ⟨⟨f, hfin.mem_toFinset.mp hfE⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfl⟩, rfl⟩

/-- Entrywise agreement between `kirchhoffMinor G` and `Graph.reducedLaplacian` with unit weights
at the root vertex `Fin.last k`. -/
theorem kirchhoffMinor_det_eq_det_reducedLaplacian {k : ℕ} {β : Type*}
    (G : Graph (Fin (k + 1)) β) [Fintype V(G)] [Fintype E(G)] (hV : V(G) = Set.univ) :
    (kirchhoffMinor G).det =
      (G.reducedLaplacian (fun _ ↦ (1 : ℤ)) ⟨Fin.last k, by simp [hV]⟩).det := by
  classical
  let v₀ : V(G) := ⟨Fin.last k, by simp [hV]⟩
  let e : Fin k ≃ {x : V(G) // x ≠ v₀} :=
    { toFun := fun i ↦ ⟨⟨i.castSucc, by simp [hV]⟩,
        fun h ↦ Fin.castSucc_ne_last i (congrArg Subtype.val h)⟩
      invFun := fun x ↦ x.1.1.castPred fun h ↦ x.2 (Subtype.ext h)
      left_inv := fun _ ↦ Fin.castPred_castSucc
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext (Fin.castSucc_castPred _ _)) }
  have he_coe : ∀ r : Fin k, (e r : V(G)) = ⟨r.castSucc, by simp [hV]⟩ := fun _ ↦ rfl
  rw [← Matrix.det_submatrix_equiv_self e (G.reducedLaplacian (fun _ ↦ (1 : ℤ)) v₀)]
  congr 1; ext i j; simp only [submatrix_apply, Graph.reducedLaplacian_apply, he_coe]
  by_cases hij : i = j
  · subst hij
    rw [kirchhoffMinor_apply, kirchhoffLaplacian_apply_self, Graph.weightedLaplacian_apply_self]
    have hfin : E(G).Finite := Set.toFinite E(G)
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin,
      Finset.sum_congr rfl fun l _ ↦ by
        rw [multigraphAdjMatrix_eq_finsum, finsum_mem_eq_finite_toFinset_sum _ hfin],
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hnl : G.IsNonloopAt f i.castSucc
    · obtain ⟨w, hwi, hfw⟩ := hnl
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨w, hwi, hfw⟩ h),
        Finset.sum_eq_single w
          (fun l _ hlw ↦
            ite_eq_right_iff.mpr fun hfl ↦ False.elim (hlw (hfw.right_unique hfl).symm))
          (fun hw ↦ absurd (Finset.mem_erase.mpr ⟨hwi, Finset.mem_univ _⟩) hw),
        ite_eq_left_iff.mpr (fun h ↦ absurd hfw h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnl)]
      exact Finset.sum_eq_zero fun l hl ↦
        ite_eq_right_iff.mpr fun hfl ↦ False.elim (hnl ⟨l, Finset.ne_of_mem_erase hl, hfl⟩)
  · have hne : i.castSucc ≠ j.castSucc := Fin.castSucc_inj.ne.mpr hij
    rw [kirchhoffMinor_apply, kirchhoffLaplacian_apply_of_ne G hne,
      Graph.weightedLaplacian_apply_of_ne G _ fun h ↦ hne (congrArg Subtype.val h),
      multigraphAdjMatrix_eq_finsum]

/-- The spanning-tree count of any finite multigraph `G` on `Fin (k + 1)` with `V(G) = Set.univ`
equals the spanning-tree count of `reconstructGraph (kirchhoffMinor G)`. -/
theorem spanningTreeCount_eq_reconstructGraph {k : ℕ} {β : Type*}
    (G : Graph (Fin (k + 1)) β) [Fintype E(G)] (hV : V(G) = Set.univ) :
    G.spanningTreeCount = (reconstructGraph (kirchhoffMinor G)).spanningTreeCount := by
  classical
  let _ : Fintype V(G) := Subtype.fintype _
  have h1 : (G.spanningTreeCount : ℤ) = (kirchhoffMinor G).det := by
    rw [kirchhoffMinor_det_eq_det_reducedLaplacian G hV, Graph.det_reducedLaplacian_one]
  exact Nat.cast_inj.mp (h1.trans (isKirchhoffTreeCount_unique
    deltaOfKirchhoffMinor_isKirchhoffTreeCount (kirchhoffMinor G)
    (kirchhoffMinor_isKirchhoffMinor G)).symm)

/-- **Kirchhoff's Matrix–Tree Theorem (`(**)`, `trees.tex` line 533)**: for any finite multigraph
`G` on `Fin (k + 1)` with `V(G) = Set.univ`, the number of spanning trees `τ(Γ)` equals the
determinant of the Kirchhoff minor `|K_Γ|`. -/
theorem spanningTreeCount_eq_det_kirchhoffMinor {k : ℕ} {β : Type*}
    (G : Graph (Fin (k + 1)) β) [Fintype E(G)] (hV : V(G) = Set.univ) :
    (G.spanningTreeCount : ℤ) = (kirchhoffMinor G).det := by
  rw [congrArg Nat.cast (spanningTreeCount_eq_reconstructGraph G hV)]
  exact isKirchhoffTreeCount_unique deltaOfKirchhoffMinor_isKirchhoffTreeCount
    (kirchhoffMinor G) (kirchhoffMinor_isKirchhoffMinor G)

/-- Cross-check of the Matrix–Tree Theorem (`(**)`) via `Graph.det_reducedLaplacian_one`. -/
theorem spanningTreeCount_eq_det_kirchhoffMinor_of_reducedLaplacian {k : ℕ} {β : Type*}
    (G : Graph (Fin (k + 1)) β) [Finite V(G)] [Fintype E(G)] (hV : V(G) = Set.univ) :
    (G.spanningTreeCount : ℤ) = (kirchhoffMinor G).det := by
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  rw [kirchhoffMinor_det_eq_det_reducedLaplacian G hV, Graph.det_reducedLaplacian_one]

end MatrixTreeTheorem

end Papers.arxiv_1803_03749
