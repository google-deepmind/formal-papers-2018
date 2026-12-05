module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guido Cavraro and Vassilis Kekatos, "Inverter Probing for Power Distribution Network Topology
Processing", arXiv:1802.06027v3 (2019-02-20), https://arxiv.org/abs/1802.06027. Original paper
copyright (c) 2018 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.ElectricalNetwork.SusceptancePTDF
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Papers.arxiv_1802_06027.Algorithms
public import Papers.arxiv_1802_06027.LaplacianRelaxation
public import Papers.arxiv_1802_06027.TreeLevelSets

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.PosDef

/-!
# Radial Power Flow, Reduced Laplacians, and Resistance Matrices

This module formalizes the branch-bus incidence structure, reduced weighted Laplacians,
tree resistance matrices, path-incidence inverses, and linearized distribution flow (LDF) model
(`arXiv:1802.06027v3`, Sections II-B and III-A):

1. **Branch-bus incidence and substation identity (Eq. (2), Eq. (29))**:
   `branchIncidence`, `substationIncidenceCol`, `reducedIncidence`, `reducedIncidenceOption`,
   the conservation identity `a₀ = -A 1`, and coincidence of `laplacianLift` of `paramLaplacian`
   with `ElectricalNetwork.busSusceptanceMatrix`.
2. **Orientation-free reduced weighted Laplacian (Eq. (7))**:
   `reducedWeightedLaplacian`, `reducedWeightedLaplacianOption`, edge orientations
   `IsEdgeOrientation`, and factorization `Aᵀ diag(w⁻¹) A = Θ_o`.
3. **Tree resistance matrix, path-incidence inverse, and LDF model (Eq. (3), Eq. (4), Eq. (7))**:
   `treeResistanceMatrix`, `treeResistanceMatrixOption`, explicit path-incidence inverse
   `treePathInvMatrix`, invertibility of `A` on any oriented tree, `Θ_o⁻¹ = R_o`, positive
   definiteness of `Θ_o`, and `v = R_o p + X_o q + 1`.

## Main declarations

All declarations live in `namespace Papers.arxiv_1802_06027`:

- `branchIncidence`, `substationIncidenceCol`, `reducedIncidence`,
  `substationIncidenceCol_eq_neg_reducedIncidence_mulVec_one`, `optionNoneEquiv`,
  `reducedIncidenceOption`, `substationIncidenceColOption_eq_neg_mulVec_one`,
  `laplacianLift_paramLaplacian_eq_busSusceptanceMatrix`,
  `paramLaplacian_reducedIncidenceOption_posSemidef`.
- `reducedWeightedLaplacian`, `reducedWeightedLaplacianOption`, `IsEdgeOrientation`,
  `reducedIncidence_transpose_mul_diagonal_mul_eq`,
  `paramLaplacian_reducedIncidenceOption_eq_reducedWeightedLaplacianOption`.
- `treeResistanceMatrix`, `treeResistanceMatrixOption`, `treeResistanceMatrix_eq_sum_edgeFinset`,
  `treePathInvMatrix`, `reducedIncidence_mul_treePathInvMatrix`,
  `treePathInvMatrix_mul_reducedIncidence`, `isUnit_det_reducedIncidence_reindex`,
  `reducedWeightedLaplacian_mul_treeResistanceMatrix`,
  `treeResistanceMatrix_mul_reducedWeightedLaplacian`,
  `treeResistanceMatrix_eq_inv_reducedWeightedLaplacian`,
  `treeResistanceMatrixOption_eq_inv_reducedWeightedLaplacianOption`,
  `posDef_reducedWeightedLaplacian`, `posDef_reducedWeightedLaplacianOption`,
  `ldf_voltage_eq_resistance_mulVec`.

## Source correspondence

- `Final_main.tex` (`arXiv:1802.06027v3`):
  - Section II-B (Eq. (2), Eq. (3), Eq. (4)): incidence identities, invertibility of the reduced
    incidence matrix of a tree, LDF voltage model, and path-ancestor resistance entry formula.
  - Section III-A (Eq. (7)) and Section IV-A (Eq. (29)): reduced weighted Laplacian factorization
    and positive definiteness.
-/

@[expose] public section

namespace Papers.arxiv_1802_06027

open Matrix SimpleGraph ElectricalNetwork

/-! ### Branch-Bus Incidence, Substation Column, and Option Reduction -/

section Incidence

variable {V L : Type*} [DecidableEq V]

/-- Row-indexed branch-bus incidence matrix `A_tilde ∈ ℝ^{L × V}`, the transpose of
`ElectricalNetwork.directedIncidenceMatrix`. -/
def branchIncidence (fromNode toNode : L → V) : Matrix L V ℝ :=
  (directedIncidenceMatrix fromNode toNode)ᵀ

theorem branchIncidence_def (fromNode toNode : L → V) :
    branchIncidence fromNode toNode = (directedIncidenceMatrix fromNode toNode)ᵀ := rfl

@[simp, grind =]
theorem branchIncidence_apply (fromNode toNode : L → V) (ℓ : L) (v : V) :
    branchIncidence fromNode toNode ℓ v =
      (if v = toNode ℓ then (1 : ℝ) else 0) - (if v = fromNode ℓ then 1 else 0) := rfl

/-- Substation column `a₀` of the branch-bus incidence matrix at root `o`. -/
def substationIncidenceCol (fromNode toNode : L → V) (o : V) : L → ℝ :=
  fun ℓ ↦ branchIncidence fromNode toNode ℓ o

theorem substationIncidenceCol_def (fromNode toNode : L → V) (o : V) :
    substationIncidenceCol fromNode toNode o = fun ℓ ↦ branchIncidence fromNode toNode ℓ o := rfl

@[simp, grind =]
theorem substationIncidenceCol_apply (fromNode toNode : L → V) (o : V) (ℓ : L) :
    substationIncidenceCol fromNode toNode o ℓ = branchIncidence fromNode toNode ℓ o := rfl

/-- Reduced branch-bus incidence matrix `A ∈ ℝ^{L × {v // v ≠ o}}` obtained by deleting the
substation column `o`. -/
def reducedIncidence (fromNode toNode : L → V) (o : V) : Matrix L {v : V // v ≠ o} ℝ :=
  (branchIncidence fromNode toNode).submatrix id Subtype.val

theorem reducedIncidence_def (fromNode toNode : L → V) (o : V) :
    reducedIncidence fromNode toNode o =
      (branchIncidence fromNode toNode).submatrix id Subtype.val := rfl

@[simp, grind =]
theorem reducedIncidence_apply (fromNode toNode : L → V) (o : V) (ℓ : L)
    (v : {v : V // v ≠ o}) :
    reducedIncidence fromNode toNode o ℓ v = branchIncidence fromNode toNode ℓ v.1 := rfl

/-- Substation incidence identity `a₀ = -A 1`: deleting the substation column `o` leaves row
sums opposing `a₀`. -/
theorem substationIncidenceCol_eq_neg_reducedIncidence_mulVec_one [Fintype V]
    (fromNode toNode : L → V) (o : V) :
    substationIncidenceCol fromNode toNode o = -(reducedIncidence fromNode toNode o *ᵥ 1) := by
  ext ℓ
  have hcol : ∑ v : V, directedIncidenceMatrix fromNode toNode v ℓ = 0 :=
    sum_directedIncidenceMatrix_col fromNode toNode ℓ
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ o)] at hcol
  have hsub : ∑ v ∈ Finset.univ.erase o, directedIncidenceMatrix fromNode toNode v ℓ =
      ∑ v : {v : V // v ≠ o}, reducedIncidence fromNode toNode o ℓ v :=
    Finset.sum_subtype (Finset.univ.erase o) (p := (· ≠ o))
      (fun _ ↦ by simp) (fun v ↦ directedIncidenceMatrix fromNode toNode v ℓ)
  simp only [Pi.neg_apply, mulVec, dotProduct, Pi.one_apply, mul_one]
  change directedIncidenceMatrix fromNode toNode o ℓ =
    -(∑ v : {v : V // v ≠ o}, reducedIncidence fromNode toNode o ℓ v)
  linarith

end Incidence

section OptionIncidence

variable {N L : Type*}

/-- Canonical bijection between `N` and non-root vertices `{u : Option N // u ≠ none}`. -/
def optionNoneEquiv (N : Type*) : N ≃ {u : Option N // u ≠ none} where
  toFun m := ⟨some m, Option.some_ne_none m⟩
  invFun u := Option.get u.1 (Option.ne_none_iff_isSome.mp u.2)
  left_inv _ := rfl
  right_inv u := by
    rcases u with ⟨_ | a, ha⟩
    · exact absurd rfl ha
    · rfl

@[simp, grind =]
theorem optionNoneEquiv_apply (N : Type*) (m : N) :
    (optionNoneEquiv N m).1 = some m := rfl

@[simp, grind =]
theorem optionNoneEquiv_symm_some (N : Type*) (m : N) (h : (some m : Option N) ≠ none) :
    (optionNoneEquiv N).symm ⟨some m, h⟩ = m := rfl

variable [DecidableEq N]

/-- Reduced branch-bus incidence matrix `A ∈ ℝ^{L × N}` indexed over `Option N` with substation
`none`. -/
def reducedIncidenceOption (fromNode toNode : L → Option N) : Matrix L N ℝ :=
  (branchIncidence fromNode toNode).submatrix id Option.some

theorem reducedIncidenceOption_def (fromNode toNode : L → Option N) :
    reducedIncidenceOption fromNode toNode =
      (branchIncidence fromNode toNode).submatrix id Option.some := rfl

@[simp, grind =]
theorem reducedIncidenceOption_apply (fromNode toNode : L → Option N) (ℓ : L) (m : N) :
    reducedIncidenceOption fromNode toNode ℓ m =
      branchIncidence fromNode toNode ℓ (some m) := rfl

/-- Equivalence between `reducedIncidenceOption` and `reducedIncidence ... none` via
`optionNoneEquiv`. -/
theorem reducedIncidenceOption_eq_submatrix (fromNode toNode : L → Option N) :
    reducedIncidenceOption fromNode toNode =
      (reducedIncidence fromNode toNode none).submatrix id (optionNoneEquiv N) := by
  ext ℓ m; rfl

/-- Substation column `a₀` on `Option N` (`o = none`). -/
def substationIncidenceColOption (fromNode toNode : L → Option N) : L → ℝ :=
  substationIncidenceCol fromNode toNode none

@[simp, grind =]
theorem substationIncidenceColOption_apply (fromNode toNode : L → Option N) (ℓ : L) :
    substationIncidenceColOption fromNode toNode ℓ =
      branchIncidence fromNode toNode ℓ none := rfl

/-- Substation incidence identity `a₀ = -A 1` on `Option N`. -/
theorem substationIncidenceColOption_eq_neg_mulVec_one [Fintype N]
    (fromNode toNode : L → Option N) :
    substationIncidenceColOption fromNode toNode =
      -(reducedIncidenceOption fromNode toNode *ᵥ 1) := by
  rw [substationIncidenceColOption, substationIncidenceCol_eq_neg_reducedIncidence_mulVec_one]
  ext ℓ
  simp only [Pi.neg_apply, mulVec, dotProduct, Pi.one_apply, mul_one,
    reducedIncidenceOption_eq_submatrix, submatrix_apply, id_eq]
  rw [Fintype.sum_equiv (optionNoneEquiv N) _ _ fun _ ↦ rfl]

variable [Fintype L] [DecidableEq L]

/-- The full-Laplacian lift of `paramLaplacian (reducedIncidenceOption fromNode toNode) r b`
coincides entrywise with `busSusceptanceMatrix fromNode toNode (fun ℓ ↦ b ℓ / r ℓ)`. -/
theorem laplacianLift_paramLaplacian_eq_busSusceptanceMatrix [Fintype N]
    (fromNode toNode : L → Option N) (r b : L → ℝ) :
    laplacianLift (paramLaplacian (reducedIncidenceOption fromNode toNode) r b) =
      busSusceptanceMatrix fromNode toNode (fun ℓ ↦ b ℓ / r ℓ) := by
  set B := busSusceptanceMatrix fromNode toNode (fun ℓ ↦ b ℓ / r ℓ)
  set Θ := paramLaplacian (reducedIncidenceOption fromNode toNode) r b
  have hsome : ∀ i j : N, Θ i j = B (some i) (some j) := fun i j ↦ by
    simp only [Θ, B, paramLaplacian_def, busSusceptanceMatrix_eq_incidence_mul,
      Matrix.mul_apply, transpose_apply, reducedIncidenceOption_apply, branchIncidence_def]
  have hcol : ∀ j : N, B none (some j) = -(∑ i : N, Θ i j) := fun j ↦ by
    have hsum := sum_busSusceptanceMatrix_col fromNode toNode (fun ℓ ↦ b ℓ / r ℓ) (some j)
    rw [Fintype.sum_option] at hsum
    have heq : ∑ i : N, B (some i) (some j) = ∑ i : N, Θ i j :=
      Finset.sum_congr rfl fun i _ ↦ (hsome i j).symm
    change B none (some j) + ∑ i : N, B (some i) (some j) = 0 at hsum
    linarith
  have hrow : ∀ i : N, B (some i) none = -(∑ j : N, Θ i j) := fun i ↦ by
    have hsum := sum_busSusceptanceMatrix_row fromNode toNode (fun ℓ ↦ b ℓ / r ℓ) (some i)
    rw [Fintype.sum_option] at hsum
    have heq : ∑ j : N, B (some i) (some j) = ∑ j : N, Θ i j :=
      Finset.sum_congr rfl fun j _ ↦ (hsome i j).symm
    change B (some i) none + ∑ j : N, B (some i) (some j) = 0 at hsum
    linarith
  have hnn : B none none = ∑ i : N, ∑ j : N, Θ i j := by
    have hsum := sum_busSusceptanceMatrix_row fromNode toNode (fun ℓ ↦ b ℓ / r ℓ) none
    rw [Fintype.sum_option] at hsum
    have heq : ∑ j : N, B none (some j) = -(∑ i : N, ∑ j : N, Θ i j) := by
      rw [Finset.sum_congr rfl fun j _ ↦ hcol j, Finset.sum_neg_distrib, Finset.sum_comm]
    change B none none + ∑ j : N, B none (some j) = 0 at hsum
    linarith
  ext u v; cases u <;> cases v
  · simp [B, Θ, hnn]
  · simp [B, Θ, hcol]
  · simp [B, Θ, hrow]
  · simp [B, Θ, hsome]

/-- When all effective conductances `b ℓ / r ℓ` are nonnegative, `paramLaplacian` on
`reducedIncidenceOption` is positive semidefinite. -/
theorem paramLaplacian_reducedIncidenceOption_posSemidef [Finite N]
    (fromNode toNode : L → Option N) (r b : L → ℝ) (hc : ∀ ℓ : L, 0 ≤ b ℓ / r ℓ) :
    (paramLaplacian (reducedIncidenceOption fromNode toNode) r b).PosSemidef := by
  classical
  have : Fintype N := Fintype.ofFinite N
  rw [← laplacianLift_posSemidef_iff, laplacianLift_paramLaplacian_eq_busSusceptanceMatrix]
  exact PosSemidef.of_dotProduct_mulVec_nonneg (by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact busSusceptanceMatrix_transpose _ _ _) fun θ ↦
    dotProduct_busSusceptanceMatrix_mulVec_nonneg hc θ

end OptionIncidence

/-! ### Orientation-Free Reduced Laplacians, Tree Invertibility, and Resistance Matrices -/

section ReducedLaplacian

variable {V : Type*} [Fintype V]

/-- Reduced weighted graph Laplacian `Θ_o` of a finite simple graph `G` with edge weights
`w : Sym2 V → ℝ` (interpreted as line resistances, with conductances `(w e)⁻¹`) after deleting
the substation row and column `o`. -/
noncomputable def reducedWeightedLaplacian (G : SimpleGraph V) (w : Sym2 V → ℝ) (o : V) :
    Matrix {v : V // v ≠ o} {v : V // v ≠ o} ℝ := by
  classical
  exact Matrix.of fun i j ↦
    if i = j then ∑ z : V, if G.Adj i.1 z then (w s(i.1, z))⁻¹ else 0
    else if G.Adj i.1 j.1 then -(w s(i.1, j.1))⁻¹ else 0

theorem reducedWeightedLaplacian_def (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (o : V) :
    reducedWeightedLaplacian G w o = Matrix.of fun i j ↦
      if i = j then ∑ z : V, if G.Adj i.1 z then (w s(i.1, z))⁻¹ else 0
      else if G.Adj i.1 j.1 then -(w s(i.1, j.1))⁻¹ else 0 := by
  dsimp [reducedWeightedLaplacian]; congr!

@[simp, grind =]
theorem reducedWeightedLaplacian_apply_self (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (o : V) (i : {v : V // v ≠ o}) :
    reducedWeightedLaplacian G w o i i =
      ∑ z : V, if G.Adj i.1 z then (w s(i.1, z))⁻¹ else 0 := by
  classical
  rw [reducedWeightedLaplacian_def]; simp

theorem reducedWeightedLaplacian_apply_of_ne (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (o : V) {i j : {v : V // v ≠ o}} (hij : i ≠ j) :
    reducedWeightedLaplacian G w o i j =
      if G.Adj i.1 j.1 then -(w s(i.1, j.1))⁻¹ else 0 := by
  classical
  rw [reducedWeightedLaplacian_def]; simp [hij]

theorem reducedWeightedLaplacian_isSymm (G : SimpleGraph V) (w : Sym2 V → ℝ) (o : V) :
    (reducedWeightedLaplacian G w o).IsSymm := by
  classical
  ext i j
  rw [transpose_apply]
  by_cases hij : j = i
  · subst hij; rfl
  · rw [reducedWeightedLaplacian_apply_of_ne G w o hij,
      reducedWeightedLaplacian_apply_of_ne G w o (Ne.symm hij)]
    simp only [adj_comm, Sym2.eq_swap]

/-- `Option N` specialization of `SimpleGraph.reducedWeightedLaplacian` at root `none`. -/
noncomputable def reducedWeightedLaplacianOption {N : Type*} [Fintype N]
    (G : SimpleGraph (Option N)) (w : Sym2 (Option N) → ℝ) : Matrix N N ℝ :=
  (reducedWeightedLaplacian G w none).submatrix
    (optionNoneEquiv N) (optionNoneEquiv N)

theorem reducedWeightedLaplacianOption_def {N : Type*} [Fintype N]
    (G : SimpleGraph (Option N)) (w : Sym2 (Option N) → ℝ) :
    reducedWeightedLaplacianOption G w =
      (reducedWeightedLaplacian G w none).submatrix
        (optionNoneEquiv N) (optionNoneEquiv N) := rfl

@[simp, grind =]
theorem reducedWeightedLaplacianOption_apply_self {N : Type*} [Fintype N]
    (G : SimpleGraph (Option N)) [DecidableRel G.Adj] (w : Sym2 (Option N) → ℝ) (i : N) :
    reducedWeightedLaplacianOption G w i i =
      ∑ z : Option N, if G.Adj (some i) z then (w s(some i, z))⁻¹ else 0 := by
  rw [reducedWeightedLaplacianOption_def, submatrix_apply,
    reducedWeightedLaplacian_apply_self]
  rfl

theorem reducedWeightedLaplacianOption_apply_of_ne {N : Type*} [Fintype N]
    (G : SimpleGraph (Option N)) [DecidableRel G.Adj] (w : Sym2 (Option N) → ℝ)
    {i j : N} (hij : i ≠ j) :
    reducedWeightedLaplacianOption G w i j =
      if G.Adj (some i) (some j) then -(w s(some i, some j))⁻¹ else 0 := by
  rw [reducedWeightedLaplacianOption_def, submatrix_apply,
    reducedWeightedLaplacian_apply_of_ne G w none
      (fun h ↦ hij ((optionNoneEquiv N).injective h))]
  rfl

theorem reducedWeightedLaplacianOption_isSymm {N : Type*} [Fintype N]
    (G : SimpleGraph (Option N)) (w : Sym2 (Option N) → ℝ) :
    (reducedWeightedLaplacianOption G w).IsSymm := by
  rw [reducedWeightedLaplacianOption_def, IsSymm, transpose_submatrix,
    (reducedWeightedLaplacian_isSymm G w none).eq]

end ReducedLaplacian

section Orientation

variable {V L : Type*}

/-- An edge-indexing and orientation `(fromNode, toNode) : L → V` represents a simple graph `G`
iff every `ℓ : L` realizes an edge of `G` and `ℓ ↦ s(fromNode ℓ, toNode ℓ)` is injective with
image `G.edgeSet`. -/
def IsEdgeOrientation (G : SimpleGraph V) (fromNode toNode : L → V) : Prop :=
  (∀ ℓ : L, G.Adj (fromNode ℓ) (toNode ℓ)) ∧
    Function.Injective (fun ℓ ↦ s(fromNode ℓ, toNode ℓ)) ∧
    ∀ e ∈ G.edgeSet, ∃ ℓ : L, s(fromNode ℓ, toNode ℓ) = e

theorem isEdgeOrientation_def (G : SimpleGraph V) (fromNode toNode : L → V) :
    IsEdgeOrientation G fromNode toNode ↔
      (∀ ℓ : L, G.Adj (fromNode ℓ) (toNode ℓ)) ∧
        Function.Injective (fun ℓ ↦ s(fromNode ℓ, toNode ℓ)) ∧
        ∀ e ∈ G.edgeSet, ∃ ℓ : L, s(fromNode ℓ, toNode ℓ) = e := Iff.rfl

end Orientation

section Factorization

variable {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]

omit [Fintype V] in
private lemma reducedIncidence_mul_diag_mul_apply (fromNode toNode : L → V) (o : V)
    (c : L → ℝ) (i j : {v : V // v ≠ o}) :
    ((reducedIncidence fromNode toNode o)ᵀ * diagonal c *
        reducedIncidence fromNode toNode o) i j =
      ∑ ℓ : L, c ℓ *
        (branchIncidence fromNode toNode ℓ i.1 *
          branchIncidence fromNode toNode ℓ j.1) := by
  rw [Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply, reducedIncidence_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ by ring

/-- For any edge orientation `(fromNode, toNode)` of a finite simple graph `G`, the reduced
weighted incidence product `Aᵀ diag(w⁻¹) A` coincides with `G.reducedWeightedLaplacian w o`. -/
theorem reducedIncidence_transpose_mul_diagonal_mul_eq {G : SimpleGraph V}
    {fromNode toNode : L → V} (hor : IsEdgeOrientation G fromNode toNode)
    (w : Sym2 V → ℝ) (o : V) :
    (reducedIncidence fromNode toNode o)ᵀ *
        diagonal (fun ℓ ↦ (w s(fromNode ℓ, toNode ℓ))⁻¹) *
        reducedIncidence fromNode toNode o =
      reducedWeightedLaplacian G w o := by
  classical
  ext i j
  rw [reducedIncidence_mul_diag_mul_apply]
  by_cases hij : i = j
  · subst hij
    rw [reducedWeightedLaplacian_apply_self]
    have himg : ∀ ℓ : L,
        (w s(fromNode ℓ, toNode ℓ))⁻¹ *
            (branchIncidence fromNode toNode ℓ i.1 *
              branchIncidence fromNode toNode ℓ i.1) =
          if i.1 = fromNode ℓ ∨ i.1 = toNode ℓ then (w s(fromNode ℓ, toNode ℓ))⁻¹ else 0 := by
      intro ℓ
      have hne : fromNode ℓ ≠ toNode ℓ := (hor.1 ℓ).ne
      simp only [branchIncidence_apply]
      by_cases h1 : i.1 = fromNode ℓ <;> by_cases h2 : i.1 = toNode ℓ
      · exfalso; exact hne (h1.symm.trans h2)
      · simp [h1, hne]
      · simp [h2, hne.symm]
      · simp [h1, h2]
    simp_rw [himg, ← Finset.sum_filter]
    refine Finset.sum_bij
      (fun ℓ _ ↦ if i.1 = fromNode ℓ then toNode ℓ else fromNode ℓ)
      (fun ℓ hℓ ↦ ?_) (fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ hEq ↦ ?_) (fun z hz ↦ ?_) (fun ℓ hℓ ↦ ?_)
    · rw [Finset.mem_filter] at hℓ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_cases hif : i.1 = fromNode ℓ
      · simpa [hif] using hor.1 ℓ
      · have hit : i.1 = toNode ℓ := hℓ.2.resolve_left hif
        simp only [hif, ↓reduceIte]
        rw [hit]
        exact (hor.1 ℓ).symm
    · rw [Finset.mem_filter] at hℓ₁ hℓ₂
      have hs₁ : s(i.1, if i.1 = fromNode ℓ₁ then toNode ℓ₁ else fromNode ℓ₁) =
          s(fromNode ℓ₁, toNode ℓ₁) := by
        by_cases hif : i.1 = fromNode ℓ₁
        · simp [hif]
        · have hit : i.1 = toNode ℓ₁ := hℓ₁.2.resolve_left hif
          simp only [hif, ↓reduceIte]
          rw [← hit, Sym2.eq_swap]
      have hs₂ : s(i.1, if i.1 = fromNode ℓ₂ then toNode ℓ₂ else fromNode ℓ₂) =
          s(fromNode ℓ₂, toNode ℓ₂) := by
        by_cases hif : i.1 = fromNode ℓ₂
        · simp [hif]
        · have hit : i.1 = toNode ℓ₂ := hℓ₂.2.resolve_left hif
          simp only [hif, ↓reduceIte]
          rw [← hit, Sym2.eq_swap]
      exact hor.2.1 (hs₁.symm.trans ((congrArg (fun v ↦ s(i.1, v)) hEq).trans hs₂))
    · rw [Finset.mem_filter] at hz
      obtain ⟨ℓ, hℓ⟩ := hor.2.2 s(i.1, z) (G.mem_edgeSet.mpr hz.2)
      have hmem : i.1 ∈ s(fromNode ℓ, toNode ℓ) := by rw [hℓ]; exact Sym2.mem_mk_left i.1 z
      simp only [Sym2.mem_iff] at hmem
      refine ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hmem⟩, ?_⟩
      by_cases hif : i.1 = fromNode ℓ
      · have h' : s(fromNode ℓ, toNode ℓ) = s(fromNode ℓ, z) := hℓ.trans (by rw [hif])
        simp only [hif, ↓reduceIte]
        exact (Sym2.eq_iff.mp h').elim (fun ⟨_, b⟩ ↦ b)
          (fun ⟨_, b⟩ ↦ False.elim ((hor.1 ℓ).ne b.symm))
      · have hit : i.1 = toNode ℓ := hmem.resolve_left hif
        have h' : s(toNode ℓ, fromNode ℓ) = s(toNode ℓ, z) :=
          (Sym2.eq_swap.trans hℓ).trans (by rw [hit])
        simp only [hif, ↓reduceIte]
        exact (Sym2.eq_iff.mp h').elim (fun ⟨_, b⟩ ↦ b)
          (fun ⟨_, b⟩ ↦ False.elim ((hor.1 ℓ).ne.symm b.symm))
    · rw [Finset.mem_filter] at hℓ
      by_cases hif : i.1 = fromNode ℓ
      · simp [hif]
      · have hit : i.1 = toNode ℓ := hℓ.2.resolve_left hif
        simp only [hif, ↓reduceIte]
        rw [← hit, Sym2.eq_swap]
  · rw [reducedWeightedLaplacian_apply_of_ne G w o hij]
    have hij' : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
    have hterm : ∀ ℓ : L,
        (w s(fromNode ℓ, toNode ℓ))⁻¹ *
            (branchIncidence fromNode toNode ℓ i.1 *
              branchIncidence fromNode toNode ℓ j.1) =
          if s(i.1, j.1) = s(fromNode ℓ, toNode ℓ) then -(w s(i.1, j.1))⁻¹ else 0 := by
      intro ℓ
      have hne : fromNode ℓ ≠ toNode ℓ := (hor.1 ℓ).ne
      simp only [branchIncidence_apply]
      by_cases hs : s(i.1, j.1) = s(fromNode ℓ, toNode ℓ)
      · simp only [hs, ↓reduceIte]
        rw [← hs]
        rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          simp [h1, h2, hne, Ne.symm hne]
      · simp only [hs, ↓reduceIte]
        have hnot : ¬ ((i.1 = toNode ℓ ∧ j.1 = fromNode ℓ) ∨
            (i.1 = fromNode ℓ ∧ j.1 = toNode ℓ)) := by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact hs (by rw [h1, h2, Sym2.eq_swap])
          · exact hs (by rw [h1, h2])
        by_cases h1 : i.1 = toNode ℓ <;> by_cases h2 : i.1 = fromNode ℓ <;>
          by_cases h3 : j.1 = toNode ℓ <;> by_cases h4 : j.1 = fromNode ℓ
        all_goals
          first
          | exact False.elim (hne (h2.symm.trans h1))
          | exact False.elim (hne (h4.symm.trans h3))
          | exact False.elim (hij' (h1.trans h3.symm))
          | exact False.elim (hij' (h2.trans h4.symm))
          | exact False.elim (hnot (Or.inl ⟨h1, h4⟩))
          | exact False.elim (hnot (Or.inr ⟨h2, h3⟩))
          | simp [h1, h2, h3, h4]
    simp_rw [hterm]
    by_cases hadj : G.Adj i.1 j.1
    · simp only [hadj, ↓reduceIte]
      obtain ⟨ℓ₀, hℓ₀⟩ := hor.2.2 s(i.1, j.1) (G.mem_edgeSet.mpr hadj)
      rw [Finset.sum_eq_single ℓ₀
        (fun ℓ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd (hor.2.1 (hℓ₀.trans h).symm) hne)
        (fun h ↦ absurd (Finset.mem_univ ℓ₀) h)]
      simp [hℓ₀.symm]
    · simp only [hadj, ↓reduceIte]
      refine Finset.sum_eq_zero fun ℓ _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ?_ hadj
      rw [← G.mem_edgeSet, h]
      exact G.mem_edgeSet.mpr (hor.1 ℓ)

/-- `Option N` specialization of `reducedIncidence_transpose_mul_diagonal_mul_eq`: for any edge
orientation `(fromNode, toNode)` of `G : SimpleGraph (Option N)` and
`r ℓ = w s(fromNode ℓ, toNode ℓ)`,
`paramLaplacian (reducedIncidenceOption fromNode toNode) r 1 = reducedWeightedLaplacianOption G w`.
-/
theorem paramLaplacian_reducedIncidenceOption_eq_reducedWeightedLaplacianOption
    {N : Type*} [Fintype N] [DecidableEq N] {G : SimpleGraph (Option N)}
    {fromNode toNode : L → Option N} (hor : IsEdgeOrientation G fromNode toNode)
    (w : Sym2 (Option N) → ℝ) :
    paramLaplacian (reducedIncidenceOption fromNode toNode)
        (fun ℓ ↦ w s(fromNode ℓ, toNode ℓ)) 1 =
      reducedWeightedLaplacianOption G w := by
  ext i j
  have h := congrFun (congrFun
    (reducedIncidence_transpose_mul_diagonal_mul_eq hor w none)
    (optionNoneEquiv N i)) (optionNoneEquiv N j)
  rw [reducedWeightedLaplacianOption_def, submatrix_apply, ← h]
  simp only [paramLaplacian_def, Matrix.mul_apply, transpose_apply,
    reducedIncidenceOption_apply, reducedIncidence_apply,
    optionNoneEquiv_apply, Pi.one_apply, one_div]

end Factorization

/-! ### Tree Resistance Matrix, Path-Incidence Inverse, and LDF Model -/

section TreePowerFlow

variable {V : Type*} [Fintype V]

/-- Reduced resistance matrix `R_o` of a rooted tree `(G, o)` with edge weights `w`:
`[R_o]_{mn}` sums `w` over all edges along the common ancestor path `A_m ∩ A_n`. -/
noncomputable def treeResistanceMatrix {G : SimpleGraph V} (hG : G.IsTree)
    (w : Sym2 V → ℝ) (o : V) : Matrix {v : V // v ≠ o} {v : V // v ≠ o} ℝ := by
  classical
  exact Matrix.of fun m n ↦ ∑ u : V,
    if u ≠ o ∧ hG.IsAncestor o u m.1 ∧ hG.IsAncestor o u n.1 then
      w s(hG.treeParent o u, u)
    else 0

theorem treeResistanceMatrix_def {G : SimpleGraph V} (hG : G.IsTree)
    (w : Sym2 V → ℝ) (o : V)
    [∀ m n u : V, Decidable (u ≠ o ∧ hG.IsAncestor o u m ∧ hG.IsAncestor o u n)] :
    treeResistanceMatrix hG w o = Matrix.of fun m n ↦ ∑ u : V,
      if u ≠ o ∧ hG.IsAncestor o u m.1 ∧ hG.IsAncestor o u n.1 then
        w s(hG.treeParent o u, u)
      else 0 := by
  dsimp [treeResistanceMatrix]; congr!

@[simp, grind =]
theorem treeResistanceMatrix_apply {G : SimpleGraph V} (hG : G.IsTree)
    (w : Sym2 V → ℝ) (o : V) (m n : {v : V // v ≠ o})
    [∀ u : V, Decidable (u ≠ o ∧ hG.IsAncestor o u m.1 ∧ hG.IsAncestor o u n.1)] :
    treeResistanceMatrix hG w o m n = ∑ u : V,
      if u ≠ o ∧ hG.IsAncestor o u m.1 ∧ hG.IsAncestor o u n.1 then
        w s(hG.treeParent o u, u)
      else 0 := by
  classical
  rw [treeResistanceMatrix_def]; dsimp only [of_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_; congr!

theorem treeResistanceMatrix_isSymm {G : SimpleGraph V} (hG : G.IsTree)
    (w : Sym2 V → ℝ) (o : V) : (treeResistanceMatrix hG w o).IsSymm := by
  classical
  ext m n
  simp only [transpose_apply, treeResistanceMatrix_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases h1 : u ≠ o <;> by_cases h2 : hG.IsAncestor o u m.1 <;>
    by_cases h3 : hG.IsAncestor o u n.1 <;> simp [h1, h2, h3]

/-- `Option N` specialization of `IsTree.treeResistanceMatrix` at root `none`. -/
noncomputable def treeResistanceMatrixOption {N : Type*} [Fintype N]
    {G : SimpleGraph (Option N)} (hG : G.IsTree) (w : Sym2 (Option N) → ℝ) : Matrix N N ℝ :=
  (treeResistanceMatrix hG w none).submatrix
    (optionNoneEquiv N) (optionNoneEquiv N)

theorem treeResistanceMatrixOption_def {N : Type*} [Fintype N]
    {G : SimpleGraph (Option N)} (hG : G.IsTree) (w : Sym2 (Option N) → ℝ) :
    treeResistanceMatrixOption hG w =
      (treeResistanceMatrix hG w none).submatrix
        (optionNoneEquiv N) (optionNoneEquiv N) := rfl

@[simp, grind =]
theorem treeResistanceMatrixOption_apply {N : Type*} [Fintype N]
    {G : SimpleGraph (Option N)} (hG : G.IsTree) (w : Sym2 (Option N) → ℝ) (m n : N) :
    treeResistanceMatrixOption hG w m n =
      treeResistanceMatrix hG w none
        (optionNoneEquiv N m) (optionNoneEquiv N n) := rfl

/-- Edge-set formula for `IsTree.treeResistanceMatrix`: `[R_o]_{mn}` equals the sum of `w e` over
all edges `e` of `G` with both endpoints in `A_m ∩ A_n`. -/
theorem treeResistanceMatrix_eq_sum_edgeFinset {G : SimpleGraph V} [DecidableEq V]
    [DecidableRel G.Adj] (hG : G.IsTree) (w : Sym2 V → ℝ) (o : V) (m n : {v : V // v ≠ o}) :
    treeResistanceMatrix hG w o m n =
      ∑ e ∈ G.edgeFinset with (∀ v ∈ e, v ∈ hG.ancestorFinset o m.1 ∩ hG.ancestorFinset o n.1),
        w e := by
  classical
  rw [treeResistanceMatrix_apply, ← Finset.sum_filter]
  refine Finset.sum_bij (fun u _ ↦ s(hG.treeParent o u, u)) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro u hu
    rw [Finset.mem_filter] at hu ⊢
    refine ⟨G.mem_edgeFinset.mpr (hG.adj_treeParent hu.2.1), fun v hv ↦ ?_⟩
    rw [Finset.mem_inter, IsTree.mem_ancestorFinset_iff, IsTree.mem_ancestorFinset_iff]
    rw [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact ⟨hG.isAncestor_trans (hG.treeParent_isAncestor hu.2.1) hu.2.2.1,
        hG.isAncestor_trans (hG.treeParent_isAncestor hu.2.1) hu.2.2.2⟩
    · exact hu.2.2
  · intro u₁ hu₁ u₂ hu₂ hEq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    have h1 := hG.vertexLength_treeParent_add_one hu₁.1
    have h2 := hG.vertexLength_treeParent_add_one hu₂.1
    rcases Sym2.eq_iff.mp hEq with ⟨_, hu⟩ | ⟨h12, h21⟩
    · exact hu
    · exfalso; rw [h12, h21] at h1; omega
  · intro e he
    simp only [Finset.mem_filter, mem_edgeFinset] at he
    have hadj : G.Adj e.out.1 e.out.2 := by
      rw [← mem_edgeSet, Sym2.mk_fst_out_snd_out]; exact he.1
    rcases (hG.adj_iff_isChild_or_isChild (o := o)).mp hadj with hc | hc
    · have hp : hG.treeParent o e.out.2 = e.out.1 := hG.isAncestor_treeParent_of_isChild hc
      have hmem_e : e.out.2 ∈ e := by
        have hm : e.out.2 ∈ s(e.out.1, e.out.2) := Sym2.mem_mk_right _ _
        rwa [e.mk_fst_out_snd_out] at hm
      have hmem : e.out.2 ∈ hG.ancestorFinset o m.1 ∩ hG.ancestorFinset o n.1 := he.2 e.out.2 hmem_e
      rw [Finset.mem_inter, IsTree.mem_ancestorFinset_iff, IsTree.mem_ancestorFinset_iff] at hmem
      exact ⟨e.out.2, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hc.ne_root, hmem⟩), by simp [hp, e.mk_fst_out_snd_out]⟩
    · have hp : hG.treeParent o e.out.1 = e.out.2 := hG.isAncestor_treeParent_of_isChild hc
      have hmem_e : e.out.1 ∈ e := by
        have hm : e.out.1 ∈ s(e.out.1, e.out.2) := Sym2.mem_mk_left _ _
        rwa [e.mk_fst_out_snd_out] at hm
      have hmem : e.out.1 ∈ hG.ancestorFinset o m.1 ∩ hG.ancestorFinset o n.1 := he.2 e.out.1 hmem_e
      rw [Finset.mem_inter, IsTree.mem_ancestorFinset_iff, IsTree.mem_ancestorFinset_iff] at hmem
      exact ⟨e.out.1, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hc.ne_root, hmem⟩), by simp [hp, Sym2.eq_swap, e.mk_fst_out_snd_out]⟩

end TreePowerFlow

section TreeInverseAndLDF

variable {V L : Type*}

private noncomputable def edgeChild {G : SimpleGraph V} (hG : G.IsTree) (o : V)
    (fromNode toNode : L → V) (hor : IsEdgeOrientation G fromNode toNode) (ℓ : L) :
    {v : V // v ≠ o} := by
  classical
  exact if h : hG.IsChild o (fromNode ℓ) (toNode ℓ) then ⟨toNode ℓ, h.ne_root⟩
  else ⟨fromNode ℓ,
    (((hG.adj_iff_isChild_or_isChild (o := o)).mp (hor.1 ℓ)).resolve_left h).ne_root⟩

private noncomputable def edgeSign {G : SimpleGraph V} (hG : G.IsTree) (o : V)
    (fromNode toNode : L → V) (ℓ : L) : ℝ := by
  classical
  exact if hG.IsChild o (fromNode ℓ) (toNode ℓ) then 1 else -1

private lemma edgeSign_mul_self {G : SimpleGraph V} (hG : G.IsTree) (o : V)
    (fromNode toNode : L → V) (ℓ : L) :
    edgeSign hG o fromNode toNode ℓ * edgeSign hG o fromNode toNode ℓ = 1 := by
  classical
  dsimp [edgeSign]; split_ifs <;> norm_num

private lemma edgeChild_spec [DecidableEq V] {G : SimpleGraph V} (hG : G.IsTree) (o : V)
    {fromNode toNode : L → V} (hor : IsEdgeOrientation G fromNode toNode) (ℓ : L) :
    let c := (edgeChild hG o fromNode toNode hor ℓ).1
    let p := hG.treeParent o c
    let s := edgeSign hG o fromNode toNode ℓ
    s(p, c) = s(fromNode ℓ, toNode ℓ) ∧
      ∀ v : V, ((if v = toNode ℓ then (1 : ℝ) else 0) - (if v = fromNode ℓ then 1 else 0)) =
        s * ((if v = c then (1 : ℝ) else 0) - (if v = p then 1 else 0)) := by
  classical
  dsimp only [edgeChild, edgeSign]
  by_cases h : hG.IsChild o (fromNode ℓ) (toNode ℓ)
  · have hp : hG.treeParent o (toNode ℓ) = fromNode ℓ := hG.isAncestor_treeParent_of_isChild h
    simp [h, hp]
  · have hc : hG.IsChild o (toNode ℓ) (fromNode ℓ) :=
      ((hG.adj_iff_isChild_or_isChild (o := o)).mp (hor.1 ℓ)).resolve_left h
    have hp : hG.treeParent o (fromNode ℓ) = toNode ℓ := hG.isAncestor_treeParent_of_isChild hc
    simp only [h, ↓reduceDIte, ↓reduceIte, hp, Sym2.eq_swap, true_and]
    intro v; ring

private lemma edgeChild_bijective {G : SimpleGraph V} (hG : G.IsTree) (o : V)
    {fromNode toNode : L → V} (hor : IsEdgeOrientation G fromNode toNode) :
    Function.Bijective (edgeChild hG o fromNode toNode hor) := by
  classical
  refine ⟨fun ℓ₁ ℓ₂ hEq ↦ ?_, fun u ↦ ?_⟩
  · have hs₁ := (edgeChild_spec hG o hor ℓ₁).1
    have hs₂ := (edgeChild_spec hG o hor ℓ₂).1
    have hc : (edgeChild hG o fromNode toNode hor ℓ₁).1 =
        (edgeChild hG o fromNode toNode hor ℓ₂).1 := congrArg Subtype.val hEq
    exact hor.2.1 (hs₁.symm.trans (by rw [hc]; exact hs₂))
  · obtain ⟨ℓ, hℓ⟩ := hor.2.2 s(hG.treeParent o u.1, u.1)
      (G.mem_edgeSet.mpr (hG.adj_treeParent u.2))
    refine ⟨ℓ, Subtype.ext ?_⟩
    have hs := (edgeChild_spec hG o hor ℓ).1.trans hℓ
    have h1 := hG.vertexLength_treeParent_add_one (edgeChild hG o fromNode toNode hor ℓ).2
    have h2 := hG.vertexLength_treeParent_add_one u.2
    rcases Sym2.eq_iff.mp hs with ⟨_, hu⟩ | ⟨h12, h21⟩
    · exact hu
    · exfalso; rw [h12, h21] at h1; omega

/-- Canonical path-incidence inverse `B ∈ ℝ^{{v // v ≠ o} × L}` for an oriented tree `(G, o)`,
satisfying `A * B = 1` and `B * A = 1` where `A` is `reducedIncidence fromNode toNode o`. -/
noncomputable def treePathInvMatrix {G : SimpleGraph V} (hG : G.IsTree) (o : V)
    (fromNode toNode : L → V) : Matrix {v : V // v ≠ o} L ℝ := by
  classical
  exact Matrix.of fun m ℓ ↦
    if hG.IsChild o (fromNode ℓ) (toNode ℓ) then
      if hG.IsAncestor o (toNode ℓ) m.1 then 1 else 0
    else if hG.IsChild o (toNode ℓ) (fromNode ℓ) then
      if hG.IsAncestor o (fromNode ℓ) m.1 then -1 else 0
    else 0

private lemma treePathInvMatrix_apply_eq {G : SimpleGraph V} (hG : G.IsTree) (o : V)
    {fromNode toNode : L → V} (hor : IsEdgeOrientation G fromNode toNode)
    (m : {v : V // v ≠ o}) (ℓ : L) :
    treePathInvMatrix hG o fromNode toNode m ℓ = by
      classical
      exact if hG.IsAncestor o (edgeChild hG o fromNode toNode hor ℓ).1 m.1 then
        edgeSign hG o fromNode toNode ℓ
      else 0 := by
  classical
  dsimp only [treePathInvMatrix, of_apply, edgeChild, edgeSign]
  by_cases h : hG.IsChild o (fromNode ℓ) (toNode ℓ)
  · simp [h]
  · have hc : hG.IsChild o (toNode ℓ) (fromNode ℓ) :=
      ((hG.adj_iff_isChild_or_isChild (o := o)).mp (hor.1 ℓ)).resolve_left h
    simp [h, hc]

/-- Right-inverse identity `A * B = 1` for the reduced incidence matrix of a tree. -/
theorem reducedIncidence_mul_treePathInvMatrix [Fintype V] [DecidableEq V] [DecidableEq L]
    {G : SimpleGraph V} (hG : G.IsTree) (o : V) {fromNode toNode : L → V}
    (hor : IsEdgeOrientation G fromNode toNode) :
    reducedIncidence fromNode toNode o *
        treePathInvMatrix hG o fromNode toNode = 1 := by
  classical
  ext ℓ₁ ℓ₂
  simp only [Matrix.mul_apply, reducedIncidence_apply,
    branchIncidence_apply, Matrix.one_apply]
  simp_rw [treePathInvMatrix_apply_eq hG o hor]
  have hspec := edgeChild_spec hG o hor ℓ₁
  set c₁ := edgeChild hG o fromNode toNode hor ℓ₁
  set p₁ := hG.treeParent o c₁.1
  set c₂ := edgeChild hG o fromNode toNode hor ℓ₂
  have hsum : ∑ m : {v : V // v ≠ o},
      ((if m.1 = toNode ℓ₁ then (1 : ℝ) else 0) - (if m.1 = fromNode ℓ₁ then 1 else 0)) *
        (if hG.IsAncestor o c₂.1 m.1 then edgeSign hG o fromNode toNode ℓ₂ else 0) =
      edgeSign hG o fromNode toNode ℓ₁ * edgeSign hG o fromNode toNode ℓ₂ *
        ((if hG.IsAncestor o c₂.1 c₁.1 then (1 : ℝ) else 0) -
          (if hG.IsAncestor o c₂.1 p₁ then 1 else 0)) := by
    have hre : ∀ m : {v : V // v ≠ o},
        ((if m.1 = toNode ℓ₁ then (1 : ℝ) else 0) - (if m.1 = fromNode ℓ₁ then 1 else 0)) *
          (if hG.IsAncestor o c₂.1 m.1 then edgeSign hG o fromNode toNode ℓ₂ else 0) =
        edgeSign hG o fromNode toNode ℓ₁ * edgeSign hG o fromNode toNode ℓ₂ *
          ((if m = c₁ then (if hG.IsAncestor o c₂.1 m.1 then (1 : ℝ) else 0) else 0) -
            (if m.1 = p₁ then (if hG.IsAncestor o c₂.1 m.1 then (1 : ℝ) else 0) else 0)) := by
      intro m
      rw [hspec.2 m.1]
      have hmc : (m.1 = c₁.1) ↔ (m = c₁) := ⟨Subtype.ext, congrArg Subtype.val⟩
      simp only [hmc]
      split_ifs <;> ring
    simp_rw [hre, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have hsum1 : (∑ m : {v : V // v ≠ o},
        if m = c₁ then (if hG.IsAncestor o c₂.1 m.1 then (1 : ℝ) else 0) else 0) =
        if hG.IsAncestor o c₂.1 c₁.1 then 1 else 0 := by
      rw [Finset.sum_eq_single c₁ (fun m _ hm ↦ by simp [hm])
        (fun h ↦ absurd (Finset.mem_univ c₁) h)]
      simp
    rw [hsum1]
    congr 2
    by_cases hp : p₁ = o
    · have hnot : ¬ hG.IsAncestor o c₂.1 p₁ := by
        rw [hp]; intro hanc; exact c₂.2 (hG.isAncestor_root_iff.mp hanc)
      have hnone : ∀ m : {v : V // v ≠ o}, m.1 ≠ p₁ := fun m h ↦ m.2 (h.trans hp)
      simp [hnot, hnone]
    · let p₁' : {v : V // v ≠ o} := ⟨p₁, hp⟩
      rw [Finset.sum_eq_single p₁'
        (fun m _ hm ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hm)
        (fun h ↦ absurd (Finset.mem_univ p₁') h)]
      simp [p₁']
  rw [hsum]
  by_cases heq : ℓ₁ = ℓ₂
  · subst heq
    have hc21 : c₂ = c₁ := rfl
    have hself : hG.IsAncestor o c₁.1 c₁.1 := hG.isAncestor_refl o c₁.1
    have hnot : ¬ hG.IsAncestor o c₁.1 p₁ := fun hanc ↦ by
      have hlen := hG.vertexLength_le_of_isAncestor hanc
      have hp1 := hG.vertexLength_treeParent_add_one c₁.2
      change G.vertexLength o p₁ + 1 = G.vertexLength o c₁.1 at hp1
      omega
    rw [hc21]
    simp only [hself, hnot, ↓reduceIte, sub_zero, mul_one, edgeSign_mul_self]
  · have hcne : c₂.1 ≠ c₁.1 := fun h ↦ heq ((edgeChild_bijective hG o hor).1 (Subtype.ext h)).symm
    have hiff : hG.IsAncestor o c₂.1 c₁.1 ↔ hG.IsAncestor o c₂.1 p₁ := by
      rw [hG.isAncestor_iff_eq_or_isAncestor_treeParent c₁.2]
      simp [hcne, p₁]
    simp [hiff, heq]

/-- Left-inverse identity `B * A = 1` for the reduced incidence matrix of a tree. -/
theorem treePathInvMatrix_mul_reducedIncidence [Finite V] [DecidableEq V] [Fintype L]
    {G : SimpleGraph V} (hG : G.IsTree) (o : V) {fromNode toNode : L → V}
    (hor : IsEdgeOrientation G fromNode toNode) :
    treePathInvMatrix hG o fromNode toNode *
        reducedIncidence fromNode toNode o = 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let e : L ≃ {v : V // v ≠ o} := Equiv.ofBijective _ (edgeChild_bijective hG o hor)
  let A' : Matrix {v : V // v ≠ o} {v : V // v ≠ o} ℝ :=
    (reducedIncidence fromNode toNode o).submatrix e.symm id
  let B' : Matrix {v : V // v ≠ o} {v : V // v ≠ o} ℝ :=
    (treePathInvMatrix hG o fromNode toNode).submatrix id e.symm
  have hAB' : A' * B' = 1 := by
    ext u v
    have h := congrFun (congrFun (reducedIncidence_mul_treePathInvMatrix hG o hor)
      (e.symm u)) (e.symm v)
    simp only [A', B', Matrix.mul_apply, submatrix_apply, id_eq, Matrix.one_apply,
      e.symm.apply_eq_iff_eq] at h ⊢
    simpa [Fintype.sum_equiv e] using h
  have hBA' : B' * A' = 1 := mul_eq_one_comm.mp hAB'
  ext u v
  have h := congrFun (congrFun hBA' u) v
  simp only [B', A', Matrix.mul_apply, submatrix_apply, id_eq, Matrix.one_apply] at h ⊢
  rw [← Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl)]
  exact h

/-- Invertibility of the reindexed square reduced incidence matrix `A` of any oriented tree
(`[GodsilRoyle]`). -/
theorem isUnit_det_reducedIncidence_reindex [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsTree) (o : V) {fromNode toNode : L → V}
    (hor : IsEdgeOrientation G fromNode toNode) (e : L ≃ {v : V // v ≠ o}) :
    IsUnit ((reducedIncidence fromNode toNode o).submatrix e.symm id).det := by
  classical
  let A' := (reducedIncidence fromNode toNode o).submatrix e.symm id
  let B' := (treePathInvMatrix hG o fromNode toNode).submatrix id e.symm
  have hAB : A' * B' = 1 := by
    ext u v
    have h := congrFun (congrFun (reducedIncidence_mul_treePathInvMatrix hG o hor)
      (e.symm u)) (e.symm v)
    simp only [A', B', Matrix.mul_apply, submatrix_apply, id_eq, Matrix.one_apply,
      e.symm.apply_eq_iff_eq] at h ⊢
    exact h
  exact isUnit_iff_exists_inv.mpr ⟨B'.det, by rw [← det_mul, hAB, det_one]⟩

private lemma treePathInvMatrix_mul_diagonal_mul_transpose [Fintype L] [DecidableEq L]
    {G : SimpleGraph V} (hG : G.IsTree) (o : V) {fromNode toNode : L → V}
    (hor : IsEdgeOrientation G fromNode toNode) (w : Sym2 V → ℝ) [Fintype V] :
    treePathInvMatrix hG o fromNode toNode * diagonal (fun ℓ ↦ w s(fromNode ℓ, toNode ℓ)) *
        (treePathInvMatrix hG o fromNode toNode)ᵀ =
      treeResistanceMatrix hG w o := by
  classical
  ext m n
  simp only [Matrix.mul_apply, transpose_apply, treeResistanceMatrix_apply]
  simp_rw [treePathInvMatrix_apply_eq hG o hor]
  have hsplit : (∑ u : V,
      if u ≠ o ∧ hG.IsAncestor o u m.1 ∧ hG.IsAncestor o u n.1 then
        w s(hG.treeParent o u, u)
      else 0) =
      ∑ u : {v : V // v ≠ o},
        if hG.IsAncestor o u.1 m.1 ∧ hG.IsAncestor o u.1 n.1 then
          w s(hG.treeParent o u.1, u.1)
        else 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ o)]
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add]
    rw [Finset.sum_subtype (Finset.univ.erase o) (p := (· ≠ o)) (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun u _ ↦ by simp [u.2]
  rw [hsplit]
  let e : L ≃ {v : V // v ≠ o} := Equiv.ofBijective _ (edgeChild_bijective hG o hor)
  rw [← Fintype.sum_equiv e]
  intro ℓ
  have hspec := (edgeChild_spec hG o hor ℓ).1
  change (∑ x : L,
      (if hG.IsAncestor o (edgeChild hG o fromNode toNode hor x).1 m.1 then
          edgeSign hG o fromNode toNode x else 0) *
        diagonal (fun ℓ' ↦ w s(fromNode ℓ', toNode ℓ')) x ℓ) *
      (if hG.IsAncestor o (edgeChild hG o fromNode toNode hor ℓ).1 n.1 then
        edgeSign hG o fromNode toNode ℓ else 0) =
    if hG.IsAncestor o (edgeChild hG o fromNode toNode hor ℓ).1 m.1 ∧
        hG.IsAncestor o (edgeChild hG o fromNode toNode hor ℓ).1 n.1 then
      w s(hG.treeParent o (edgeChild hG o fromNode toNode hor ℓ).1,
        (edgeChild hG o fromNode toNode hor ℓ).1)
    else 0
  rw [Finset.sum_eq_single ℓ
    (fun x _ hx ↦ by simp [diagonal_apply_ne _ hx])
    (fun h ↦ absurd (Finset.mem_univ ℓ) h), diagonal_apply_eq, ← hspec]
  by_cases hm : hG.IsAncestor o (edgeChild hG o fromNode toNode hor ℓ).1 m.1 <;>
    by_cases hn : hG.IsAncestor o (edgeChild hG o fromNode toNode hor ℓ).1 n.1
  · simp only [hm, hn, and_self, ite_true]
    calc edgeSign hG o fromNode toNode ℓ * w s(hG.treeParent o _, _) *
          edgeSign hG o fromNode toNode ℓ
        = (edgeSign hG o fromNode toNode ℓ * edgeSign hG o fromNode toNode ℓ) *
            w s(hG.treeParent o _, _) := by ring
      _ = w s(hG.treeParent o _, _) := by rw [edgeSign_mul_self, one_mul]
  · simp [hm, hn]
  · simp [hm, hn]
  · simp [hm, hn]

private lemma isEdgeOrientation_edgeFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsEdgeOrientation G (fun e : G.edgeFinset ↦ e.1.out.1) (fun e : G.edgeFinset ↦ e.1.out.2) := by
  refine ⟨fun e ↦ ?_, fun e₁ e₂ h ↦ Subtype.ext ?_, fun e he ↦ ?_⟩
  · have hmem : e.1 ∈ G.edgeSet := mem_edgeFinset.mp e.2
    rwa [← mem_edgeSet, Sym2.mk_fst_out_snd_out]
  · simpa [Sym2.mk_fst_out_snd_out] using h
  · exact ⟨⟨e, mem_edgeFinset.mpr he⟩, Sym2.mk_fst_out_snd_out e⟩

/-- Right-inverse identity `Θ_o * R_o = 1` for a tree `(G, o)` with nonzero edge weights `w`. -/
theorem reducedWeightedLaplacian_mul_treeResistanceMatrix [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsTree) {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, w e ≠ 0) (o : V) :
    reducedWeightedLaplacian G w o * treeResistanceMatrix hG w o = 1 := by
  classical
  let fromN := fun e : G.edgeFinset ↦ e.1.out.1
  let toN := fun e : G.edgeFinset ↦ e.1.out.2
  have hor := isEdgeOrientation_edgeFinset G
  let A := reducedIncidence fromN toN o
  let B := treePathInvMatrix hG o fromN toN
  have hΘ : reducedWeightedLaplacian G w o =
      Aᵀ * diagonal (fun ℓ ↦ (w s(fromN ℓ, toN ℓ))⁻¹) * A :=
    (reducedIncidence_transpose_mul_diagonal_mul_eq hor w o).symm
  have hR : treeResistanceMatrix hG w o =
      B * diagonal (fun ℓ ↦ w s(fromN ℓ, toN ℓ)) * Bᵀ :=
    (treePathInvMatrix_mul_diagonal_mul_transpose hG o hor w).symm
  have hAB : A * B = 1 := reducedIncidence_mul_treePathInvMatrix hG o hor
  have hBA : B * A = 1 := treePathInvMatrix_mul_reducedIncidence hG o hor
  have hdiag : diagonal (fun ℓ ↦ (w s(fromN ℓ, toN ℓ))⁻¹) *
      diagonal (fun ℓ ↦ w s(fromN ℓ, toN ℓ)) = 1 := by
    rw [diagonal_mul_diagonal]
    rw [show (fun ℓ ↦ (w s(fromN ℓ, toN ℓ))⁻¹ * w s(fromN ℓ, toN ℓ)) = fun _ ↦ (1 : ℝ) from
      funext fun ℓ ↦ inv_mul_cancel₀ (hw _ (G.mem_edgeSet.mpr (hor.1 ℓ)))]
    exact diagonal_one
  calc reducedWeightedLaplacian G w o * treeResistanceMatrix hG w o
      = Aᵀ * diagonal (fun ℓ ↦ (w s(fromN ℓ, toN ℓ))⁻¹) * (A * B) *
          diagonal (fun ℓ ↦ w s(fromN ℓ, toN ℓ)) * Bᵀ := by
        rw [hΘ, hR]; simp only [Matrix.mul_assoc]
    _ = Aᵀ * (diagonal (fun ℓ ↦ (w s(fromN ℓ, toN ℓ))⁻¹) *
          diagonal (fun ℓ ↦ w s(fromN ℓ, toN ℓ))) * Bᵀ := by
        rw [hAB, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Aᵀ * Bᵀ := by rw [hdiag, Matrix.mul_one]
    _ = (B * A)ᵀ := by rw [← transpose_mul]
    _ = 1 := by rw [hBA, transpose_one]

/-- `R_o * Θ_o = 1` for a tree `(G, o)` with nonzero edge weights `w`. -/
theorem treeResistanceMatrix_mul_reducedWeightedLaplacian [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsTree) {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, w e ≠ 0) (o : V) :
    treeResistanceMatrix hG w o * reducedWeightedLaplacian G w o = 1 :=
  mul_eq_one_comm.mp (reducedWeightedLaplacian_mul_treeResistanceMatrix hG hw o)

/-- Exact inverse identity `R_o = Θ_o⁻¹` for a tree `(G, o)` with nonzero edge weights. -/
theorem treeResistanceMatrix_eq_inv_reducedWeightedLaplacian [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsTree) {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, w e ≠ 0) (o : V) :
    treeResistanceMatrix hG w o = (reducedWeightedLaplacian G w o)⁻¹ :=
  (inv_eq_right_inv (reducedWeightedLaplacian_mul_treeResistanceMatrix hG hw o)).symm

/-- `Option N` specialization of `R_o = Θ_o⁻¹`. -/
theorem treeResistanceMatrixOption_eq_inv_reducedWeightedLaplacianOption
    {N : Type*} [Fintype N] [DecidableEq N] {G : SimpleGraph (Option N)} (hG : G.IsTree)
    {w : Sym2 (Option N) → ℝ} (hw : ∀ e ∈ G.edgeSet, w e ≠ 0) :
    treeResistanceMatrixOption hG w = (reducedWeightedLaplacianOption G w)⁻¹ := by
  refine (inv_eq_right_inv ?_).symm
  ext i j
  have hmul := congrFun (congrFun (reducedWeightedLaplacian_mul_treeResistanceMatrix hG hw none)
    (optionNoneEquiv N i)) (optionNoneEquiv N j)
  simp only [Matrix.mul_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq] at hmul ⊢
  rw [← Fintype.sum_equiv (optionNoneEquiv N) _ _ (fun _ ↦ rfl)] at hmul
  simpa [reducedWeightedLaplacianOption_def, treeResistanceMatrixOption_def, submatrix_apply]
    using hmul

/-- Positive definiteness of `G.reducedWeightedLaplacian w o` on any tree with strictly positive
edge resistances `0 < w`. -/
theorem posDef_reducedWeightedLaplacian [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) (o : V) :
    (reducedWeightedLaplacian G w o).PosDef := by
  classical
  let fromN := fun e : G.edgeFinset ↦ e.1.out.1
  let toN := fun e : G.edgeFinset ↦ e.1.out.2
  have hor := isEdgeOrientation_edgeFinset G
  let A := reducedIncidence fromN toN o
  let B := treePathInvMatrix hG o fromN toN
  have hΘ : reducedWeightedLaplacian G w o =
      Aᵀ * diagonal (fun ℓ ↦ (w s(fromN ℓ, toN ℓ))⁻¹) * A :=
    (reducedIncidence_transpose_mul_diagonal_mul_eq hor w o).symm
  have hBA : B * A = 1 := treePathInvMatrix_mul_reducedIncidence hG o hor
  refine PosDef.of_dotProduct_mulVec_pos
    (by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
        exact reducedWeightedLaplacian_isSymm G w o) fun x hx ↦ ?_
  have hAx : A *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
    calc x = (B * A) *ᵥ x := by rw [hBA, one_mulVec]
      _ = B *ᵥ (A *ᵥ x) := by rw [← mulVec_mulVec]
      _ = 0 := by rw [h0, mulVec_zero]
  obtain ⟨ℓ₀, hℓ₀⟩ : ∃ ℓ : G.edgeFinset, (A *ᵥ x) ℓ ≠ 0 := by
    by_contra hall; push Not at hall; exact hAx (funext hall)
  have hquad : star x ⬝ᵥ (reducedWeightedLaplacian G) w o *ᵥ x =
      ∑ ℓ : G.edgeFinset, (w s(fromN ℓ, toN ℓ))⁻¹ * ((A *ᵥ x) ℓ) ^ 2 := by
    rw [hΘ, star_trivial, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, transpose_transpose]
    simp only [dotProduct, mulVec_diagonal]
    refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
  rw [hquad]
  exact Finset.sum_pos' (fun ℓ _ ↦ mul_nonneg
    (inv_nonneg.mpr (hw _ (G.mem_edgeSet.mpr (hor.1 ℓ))).le) (sq_nonneg _))
    ⟨ℓ₀, Finset.mem_univ ℓ₀,
      mul_pos (inv_pos.mpr (hw _ (G.mem_edgeSet.mpr (hor.1 ℓ₀)))) (pow_two_pos_of_ne_zero hℓ₀)⟩

/-- `Option N` specialization: `reducedWeightedLaplacianOption G w` is positive definite when `G` is
a tree and `0 < w` on `G.edgeSet`. -/
theorem posDef_reducedWeightedLaplacianOption {N : Type*} [Fintype N]
    {G : SimpleGraph (Option N)} (hG : G.IsTree) {w : Sym2 (Option N) → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) :
    (reducedWeightedLaplacianOption G w).PosDef := by
  rw [reducedWeightedLaplacianOption_def]
  exact (posDef_reducedWeightedLaplacian hG hw none).submatrix
    (optionNoneEquiv N).injective

/-- Linearized distribution flow (LDF) voltage relation `v = R_o p + X_o q + 1`: given active
and reactive branch flows `P, Q` satisfying nodal balance `Aᵀ P = p`, `Aᵀ Q = q` and linearized
branch voltage drops `A (v - 1) = diag(r) P + diag(x) Q` on an oriented tree, the bus voltage
vector satisfies `v = R_o p + X_o q + 1`. -/
theorem ldf_voltage_eq_resistance_mulVec [Fintype V] [DecidableEq V] [Fintype L]
    [DecidableEq L] {G : SimpleGraph V} (hG : G.IsTree) (o : V) {fromNode toNode : L → V}
    (hor : IsEdgeOrientation G fromNode toNode) (r x : L → ℝ)
    (v p q : {v : V // v ≠ o} → ℝ) (P Q : L → ℝ)
    (hp : (reducedIncidence fromNode toNode o)ᵀ *ᵥ P = p)
    (hq : (reducedIncidence fromNode toNode o)ᵀ *ᵥ Q = q)
    (hv : reducedIncidence fromNode toNode o *ᵥ (v - 1) =
      diagonal r *ᵥ P + diagonal x *ᵥ Q) :
    v = (treeResistanceMatrix hG (fun e ↦
        if he : ∃ ℓ, s(fromNode ℓ, toNode ℓ) = e then r he.choose else 0) o) *ᵥ p +
      (treeResistanceMatrix hG (fun e ↦
        if he : ∃ ℓ, s(fromNode ℓ, toNode ℓ) = e then x he.choose else 0) o) *ᵥ q + 1 := by
  classical
  let A := reducedIncidence fromNode toNode o
  let B := treePathInvMatrix hG o fromNode toNode
  let wr : Sym2 V → ℝ := fun e ↦ if he : ∃ ℓ, s(fromNode ℓ, toNode ℓ) = e then r he.choose else 0
  let wx : Sym2 V → ℝ := fun e ↦ if he : ∃ ℓ, s(fromNode ℓ, toNode ℓ) = e then x he.choose else 0
  have hwr : ∀ ℓ, wr s(fromNode ℓ, toNode ℓ) = r ℓ := fun ℓ ↦ by
    have he : ∃ ℓ', s(fromNode ℓ', toNode ℓ') = s(fromNode ℓ, toNode ℓ) := ⟨ℓ, rfl⟩
    dsimp only [wr]
    rw [dite_eq_left_of_eq_true (eq_true he)]
    exact congrArg r (hor.2.1 he.choose_spec)
  have hwx : ∀ ℓ, wx s(fromNode ℓ, toNode ℓ) = x ℓ := fun ℓ ↦ by
    have he : ∃ ℓ', s(fromNode ℓ', toNode ℓ') = s(fromNode ℓ, toNode ℓ) := ⟨ℓ, rfl⟩
    dsimp only [wx]
    rw [dite_eq_left_of_eq_true (eq_true he)]
    exact congrArg x (hor.2.1 he.choose_spec)
  have hRr : treeResistanceMatrix hG wr o = B * diagonal r * Bᵀ := by
    rw [← treePathInvMatrix_mul_diagonal_mul_transpose hG o hor wr]
    congr 1; congr 1; ext ℓ₁ ℓ₂; by_cases h : ℓ₁ = ℓ₂ <;> simp [h, hwr]
  have hRx : treeResistanceMatrix hG wx o = B * diagonal x * Bᵀ := by
    rw [← treePathInvMatrix_mul_diagonal_mul_transpose hG o hor wx]
    congr 1; congr 1; ext ℓ₁ ℓ₂; by_cases h : ℓ₁ = ℓ₂ <;> simp [h, hwx]
  have hBA : B * A = 1 := treePathInvMatrix_mul_reducedIncidence hG o hor
  have hAB : A * B = 1 := reducedIncidence_mul_treePathInvMatrix hG o hor
  have hBT : Bᵀ * Aᵀ = 1 := by rw [← transpose_mul, hAB, transpose_one]
  have hP_eq : Bᵀ *ᵥ p = P := by
    calc Bᵀ *ᵥ p = (Bᵀ * Aᵀ) *ᵥ P := by rw [← hp, mulVec_mulVec]
      _ = P := by rw [hBT, one_mulVec]
  have hQ_eq : Bᵀ *ᵥ q = Q := by
    calc Bᵀ *ᵥ q = (Bᵀ * Aᵀ) *ᵥ Q := by rw [← hq, mulVec_mulVec]
      _ = Q := by rw [hBT, one_mulVec]
  have hdiff : v - 1 = B *ᵥ (diagonal r *ᵥ P + diagonal x *ᵥ Q) := by
    calc v - 1 = (B * A) *ᵥ (v - 1) := by rw [hBA, one_mulVec]
      _ = B *ᵥ (A *ᵥ (v - 1)) := by rw [← mulVec_mulVec]
      _ = B *ᵥ (diagonal r *ᵥ P + diagonal x *ᵥ Q) := by rw [hv]
  have hv' : v = B *ᵥ (diagonal r *ᵥ P + diagonal x *ᵥ Q) + 1 := eq_add_of_sub_eq hdiff
  rw [hv', mulVec_add, ← hP_eq, ← hQ_eq, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
    mulVec_mulVec, ← hRr, ← hRx]

end TreeInverseAndLDF

end Papers.arxiv_1802_06027
