module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John N. Jomo, Frits de Prenter, Mohamed
   Elhaddad, Davide D'Angella, Clemens V. Verhoosel, Stefan Kollmannsberger, Jan S. Kirschke,
   Vera Nübel, Harald van Brummelen, Ernst Rank, "Robust and parallel scalable iterative
   solutions for large-scale finite cell analyses", arXiv:1809.00828,
   https://arxiv.org/abs/1809.00828, DOI: https://doi.org/10.1016/j.finel.2019.01.009. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.GaussRadau
public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Level $hp$ Hierarchy, Additive-Schwarz Blocks, and Basis Definitions

Core data structures and definitions for dyadic multi-level $hp$ overlay meshes in 1D and $d$D,
overlay-boundary vertex deactivation, full and truncated elementwise Additive-Schwarz blocks, and
the $C^0$ hierarchical linear hat and integrated-Legendre bubble basis functions.

## Main declarations

- **Trees & cells**: `CellTree1D`, `MlhpMesh1D`, `LeafCell1D`, `leafList1D`, `leaves1D`,
  `leftCoord`, `rightCoord`, `dyadicPath`, `hasCell`, `MlhpMesh`, `LeafCell`, `leaves`.
- **Vertex deactivation & ancestor search**: `isActiveVertex`,
  `exists_active_endpoint_at_leaf_level`, `findActiveAncestor`, `leftVertex`, `rightVertex`,
  `leftVertex_spec`, `rightVertex_spec`, `max_leftVertex_rightVertex_level`,
  `leftVertex_ne_rightVertex`.
- **Additive-Schwarz blocks**: `BasisId1D`, `truncatedBlock1D`, `overlapsLeaf`, `fullLinearIds1D`,
  `fullBlock1D`, `truncatedBlock1D_subset_fullBlock1D`, `BasisId`, `truncatedBlock`, `fullBlock`,
  `truncatedBlock_subset_fullBlock`.
- **Multi-level $hp$ basis**: `hat1D`, `hatBasis1D`, `cellAffineMap`, `bubbleBasis1D`, `basis1D`,
  `basis`, `isActiveBasis1D`.

## Source correspondence

- `problemformulation/problemformulation.tex` (`arXiv:1809.00828v2`):
  Section 2.2.
- `preconditioning/preconditioning.tex` (`arXiv:1809.00828v2`):
  Section 3.2 (lines 65–87).
-/

public section

namespace Papers.arxiv_1809_00828

/-! ### 1. Dyadic Refinement Trees and Leaf Cells -/

/-- Binary dyadic refinement tree for a 1D base cell: `.leaf` or refined `.node left right`. -/
inductive CellTree1D : Type where
  | leaf : CellTree1D
  | node (left right : CellTree1D) : CellTree1D
  deriving DecidableEq, Repr
/-- Checks whether `path : List Bool` (`false` = left, `true` = right) reaches a `.leaf`. -/
def CellTree1D.isLeafPath : CellTree1D → List Bool → Bool
  | .leaf, [] => true
  | .node l _, false :: rest => l.isLeafPath rest
  | .node _ r, true :: rest => r.isLeafPath rest
  | _, _ => false
/-- Checks whether `path : List Bool` reaches any cell (leaf or refined node) in `t`. -/
def CellTree1D.hasPath : CellTree1D → List Bool → Bool
  | _, [] => true
  | .leaf, _ :: _ => false
  | .node l _, false :: rest => l.hasPath rest
  | .node _ r, true :: rest => r.hasPath rest
/-- Enumerates all root-to-leaf binary paths of a `CellTree1D` from left to right. -/
def CellTree1D.leafPaths : CellTree1D → List (List Bool)
  | .leaf => [[]]
  | .node l r => (l.leafPaths.map (false :: ·)) ++ (r.leafPaths.map (true :: ·))
/-- Definitional equation for `CellTree1D.isLeafPath`. -/
theorem CellTree1D.isLeafPath_def (t : CellTree1D) (p : List Bool) :
    t.isLeafPath p = match t, p with
      | .leaf, [] => true
      | .node l _, false :: rest => l.isLeafPath rest
      | .node _ r, true :: rest => r.isLeafPath rest
      | _, _ => false := by
  cases t <;> rcases p with _ | ⟨_ | _, _⟩ <;> simp [CellTree1D.isLeafPath]
/-- Definitional equation for `CellTree1D.hasPath`. -/
theorem CellTree1D.hasPath_def (t : CellTree1D) (p : List Bool) :
    t.hasPath p = match t, p with
      | _, [] => true
      | .leaf, _ :: _ => false
      | .node l _, false :: rest => l.hasPath rest
      | .node _ r, true :: rest => r.hasPath rest := by
  cases t <;> rcases p with _ | ⟨_ | _, _⟩ <;> simp [CellTree1D.hasPath]
/-- Leaf paths of `.leaf`. -/
@[simp] theorem CellTree1D.leafPaths_leaf : CellTree1D.leaf.leafPaths = [[]] := by
  simp [CellTree1D.leafPaths]
/-- Leaf paths of `.node l r`. -/
@[simp] theorem CellTree1D.leafPaths_node (l r : CellTree1D) : (CellTree1D.node l r).leafPaths =
    (l.leafPaths.map (false :: ·)) ++ (r.leafPaths.map (true :: ·)) := by
  simp [CellTree1D.leafPaths]
/-- Every leaf path reaches a cell in `t`. -/
theorem CellTree1D.hasPath_of_isLeafPath {t : CellTree1D} {p : List Bool}
    (h : t.isLeafPath p = true) : t.hasPath p = true := by
  induction t generalizing p with
  | leaf => cases p <;> simp_all [CellTree1D.isLeafPath, CellTree1D.hasPath]
  | node l r ihl ihr =>
    cases p with
    | nil => simp [CellTree1D.isLeafPath] at h
    | cons b _ => cases b <;> [exact ihl h; exact ihr h]
/-- Sibling child paths in `t` share the same cell existence status. -/
theorem CellTree1D.hasPath_append_false_eq_true (t : CellTree1D) (p : List Bool) :
    t.hasPath (p ++ [false]) = t.hasPath (p ++ [true]) := by
  induction t generalizing p with
  | leaf => cases p <;> simp [CellTree1D.hasPath]
  | node l r ihl ihr =>
    cases p with
    | nil => simp [CellTree1D.hasPath]
    | cons b _ => cases b <;> [exact ihl _; exact ihr _]
/-- Any prefix of a valid path in `t` is also a valid path in `t`. -/
theorem CellTree1D.hasPath_prefix {t : CellTree1D} {p s : List Bool}
    (h : t.hasPath (p ++ s) = true) : t.hasPath p = true := by
  induction t generalizing p with
  | leaf => cases p <;> simp_all [CellTree1D.hasPath]
  | node l r ihl ihr =>
    cases p with
    | nil => simp [CellTree1D.hasPath]
    | cons b _ => cases b <;> [exact ihl h; exact ihr h]
/-- No proper extension of a leaf path can itself be a leaf path in `t`. -/
theorem CellTree1D.isLeafPath_prefix {t : CellTree1D} {p s : List Bool}
    (hp : t.isLeafPath p = true) (hps : t.isLeafPath (p ++ s) = true) : s = [] := by
  induction t generalizing p with
  | leaf => cases p <;> cases s <;> simp_all [CellTree1D.isLeafPath]
  | node l r ihl ihr =>
    cases p with
    | nil => simp [CellTree1D.isLeafPath] at hp
    | cons b _ => cases b <;> [exact ihl hp hps; exact ihr hp hps]
/-- No strict extension of a leaf path exists in `t`. -/
theorem CellTree1D.hasPath_append_cons_eq_false {t : CellTree1D} {p : List Bool}
    (hp : t.isLeafPath p = true) (c : Bool) (s : List Bool) :
    t.hasPath (p ++ c :: s) = false := by
  induction t generalizing p with
  | leaf => cases p <;> simp_all [CellTree1D.isLeafPath, CellTree1D.hasPath]
  | node l r ihl ihr =>
    cases p with
    | nil => simp [CellTree1D.isLeafPath] at hp
    | cons b _ => cases b <;> [exact ihl hp; exact ihr hp]
/-- Membership in `t.leafPaths` characterizes `t.isLeafPath p = true`. -/
theorem CellTree1D.mem_leafPaths_iff (t : CellTree1D) (p : List Bool) :
    p ∈ t.leafPaths ↔ t.isLeafPath p = true := by
  induction t generalizing p with
  | leaf => cases p <;> simp [CellTree1D.isLeafPath]
  | node l r ihl ihr =>
    cases p with | nil => simp [CellTree1D.isLeafPath] | cons b rest =>
      cases b <;> simp [CellTree1D.isLeafPath, ihl rest, ihr rest]

/-- One-dimensional multi-level `hp` hierarchical mesh on `[0, N₀]` (`N₀ ≥ 1`). -/
@[ext] structure MlhpMesh1D (N₀ : ℕ) where
  hN₀ : 0 < N₀
  /-- Binary refinement tree for each base cell. -/
  trees : Fin N₀ → CellTree1D
/-- Dyadic cell address in a 1D mesh with `N₀` base cells. -/
@[ext] structure LeafCell1D (N₀ : ℕ) where
  /-- Index of the base cell containing this leaf (`0 ≤ base < N₀`). -/
  base : Fin N₀
  /-- Binary dyadic refinement path from the root of `base`. -/
  path : List Bool
  deriving DecidableEq, Repr
private def stepIdx (acc : ℕ) (b : Bool) : ℕ := 2 * acc + if b then 1 else 0
private theorem stepIdx_div (x : ℕ) (c : Bool) : stepIdx x c / 2 = x := by
  cases c <;> simp [stepIdx]; omega
/-- Refinement level of a 1D dyadic cell (`0` for base cells). -/
def LeafCell1D.level {N₀ : ℕ} (T : LeafCell1D N₀) : ℕ := T.path.length
/-- Definitional expansion of `LeafCell1D.level`. -/
theorem LeafCell1D.level_def {N₀ : ℕ} (T : LeafCell1D N₀) : T.level = T.path.length := by
  rw [LeafCell1D.level]
/-- Level of a cell constructed from `(b, p)`. -/
@[simp] theorem LeafCell1D.level_mk {N₀ : ℕ} (b : Fin N₀) (p : List Bool) :
    (⟨b, p⟩ : LeafCell1D N₀).level = p.length := by rw [LeafCell1D.level]
/-- Dyadic cell index at `T.level` (`0 ≤ T.idx < N₀ * 2 ^ T.level`). -/
def LeafCell1D.idx {N₀ : ℕ} (T : LeafCell1D N₀) : ℕ := T.path.foldl stepIdx T.base.val
/-- Definitional expansion of `LeafCell1D.idx`. -/
theorem LeafCell1D.idx_def {N₀ : ℕ} (T : LeafCell1D N₀) :
    T.idx = T.path.foldl (fun acc (b : Bool) ↦ 2 * acc + if b then 1 else 0) T.base.val := by
  rw [LeafCell1D.idx]; rfl
/-- Ordered list of all active (leaf) cells in a 1D multi-level `hp` mesh. -/
def leafList1D {N₀ : ℕ} (mesh : MlhpMesh1D N₀) : List (LeafCell1D N₀) :=
  (List.finRange N₀).flatMap fun b ↦ (mesh.trees b).leafPaths.map fun p ↦ ⟨b, p⟩
/-- Definitional expansion of `leafList1D`. -/
theorem leafList1D_def {N₀ : ℕ} (mesh : MlhpMesh1D N₀) : leafList1D mesh =
    (List.finRange N₀).flatMap fun b ↦ (mesh.trees b).leafPaths.map fun p ↦ ⟨b, p⟩ := by
  rw [leafList1D]
/-- Finite set of all active (leaf) cells in a 1D multi-level `hp` mesh. -/
def leaves1D {N₀ : ℕ} (mesh : MlhpMesh1D N₀) : Finset (LeafCell1D N₀) := (leafList1D mesh).toFinset
/-- Definitional expansion of `leaves1D`. -/
theorem leaves1D_def {N₀ : ℕ} (mesh : MlhpMesh1D N₀) :
    leaves1D mesh = (leafList1D mesh).toFinset := by rw [leaves1D]
/-- Membership characterization for `leaves1D`. -/
theorem mem_leaves1D_iff {N₀ : ℕ} (mesh : MlhpMesh1D N₀) (T : LeafCell1D N₀) :
    T ∈ leaves1D mesh ↔ (mesh.trees T.base).isLeafPath T.path = true := by
  rw [leaves1D_def, List.mem_toFinset, leafList1D_def, List.mem_flatMap]
  constructor
  · rintro ⟨b, _, hb⟩; rcases List.mem_map.mp hb with ⟨p, hp, rfl⟩
    exact (CellTree1D.mem_leafPaths_iff _ _).mp hp
  · exact fun h ↦ ⟨T.base, List.mem_finRange T.base,
      List.mem_map.mpr ⟨T.path, (CellTree1D.mem_leafPaths_iff _ _).mpr h, rfl⟩⟩
/-- Left physical endpoint `j / 2 ^ ℓ` of dyadic cell `(ℓ, j)`. -/
noncomputable def leftCoord (ℓ j : ℕ) : ℝ := (j : ℝ) / (2 : ℝ) ^ ℓ
/-- Definitional expansion of `leftCoord`. -/
theorem leftCoord_def (ℓ j : ℕ) : leftCoord ℓ j = (j : ℝ) / (2 : ℝ) ^ ℓ := by rw [leftCoord]
/-- Right physical endpoint `(j + 1) / 2 ^ ℓ` of dyadic cell `(ℓ, j)`. -/
noncomputable def rightCoord (ℓ j : ℕ) : ℝ := ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ ℓ
/-- Definitional expansion of `rightCoord`. -/
theorem rightCoord_def (ℓ j : ℕ) : rightCoord ℓ j = ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ ℓ := by
  rw [rightCoord]
/-- Right endpoint of cell `(ℓ, j)` equals left endpoint of `(ℓ, j + 1)`. -/
theorem rightCoord_eq_leftCoord_succ (ℓ j : ℕ) :
    rightCoord ℓ j = leftCoord ℓ (j + 1) := by rw [rightCoord_def, leftCoord_def]
/-- Every dyadic cell has strictly positive length (`leftCoord ℓ j < rightCoord ℓ j`). -/
theorem leftCoord_lt_rightCoord (ℓ j : ℕ) : leftCoord ℓ j < rightCoord ℓ j := by
  rw [leftCoord_def, rightCoord_def]; gcongr; omega
/-- Dyadic scaling invariance `leftCoord (r + k) (v * 2 ^ k) = leftCoord r v`. -/
theorem leftCoord_mul_pow (r k v : ℕ) : leftCoord (r + k) (v * 2 ^ k) = leftCoord r v := by
  rw [leftCoord_def, leftCoord_def, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  have : (2 : ℝ) ^ r ≠ 0 := pow_ne_zero _ two_ne_zero
  have : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp
/-- Binary refinement path of length `ℓ` reaching cell `j` inside base cell `j / 2 ^ ℓ`. -/
def dyadicPath : ℕ → ℕ → List Bool
  | 0, _ => []
  | ℓ + 1, j => dyadicPath ℓ (j / 2) ++ [decide (j % 2 = 1)]
/-- Base case of `dyadicPath`. -/
@[simp] theorem dyadicPath_zero (j : ℕ) : dyadicPath 0 j = [] := by simp [dyadicPath]
/-- Recursive step of `dyadicPath`. -/
@[simp] theorem dyadicPath_succ (ℓ j : ℕ) :
    dyadicPath (ℓ + 1) j = dyadicPath ℓ (j / 2) ++ [decide (j % 2 = 1)] := by simp [dyadicPath]
private theorem foldl_stepIdx_lt (b N₀ : ℕ) (hb : b < N₀) (p : List Bool) :
    p.foldl stepIdx b < N₀ * 2 ^ p.length := by
  induction p using List.reverseRecOn with
  | nil => simpa using hb
  | append_singleton _ c _ =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton, pow_succ, ← mul_assoc]; simp only [stepIdx]; cases c <;> simp <;> omega
private theorem foldl_stepIdx_div (b : ℕ) (p : List Bool) :
    (p.foldl stepIdx b) / 2 ^ p.length = b := by
  induction p using List.reverseRecOn with
  | nil => simp
  | append_singleton init c ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton, pow_succ', ← Nat.div_div_eq_div_mul, stepIdx_div, ih]
private theorem dyadicPath_foldl_stepIdx (b : ℕ) (p : List Bool) :
    dyadicPath p.length (p.foldl stepIdx b) = p := by
  induction p using List.reverseRecOn with
  | nil => simp
  | append_singleton init c ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton, dyadicPath_succ, stepIdx_div, ih,
      show decide (stepIdx (init.foldl stepIdx b) c % 2 = 1) = c by cases c <;> simp [stepIdx]]
/-- Index bound `T.idx < N₀ * 2 ^ T.level`. -/
theorem LeafCell1D.idx_lt {N₀ : ℕ} (T : LeafCell1D N₀) : T.idx < N₀ * 2 ^ T.level := by
  rw [LeafCell1D.idx, LeafCell1D.level]; exact foldl_stepIdx_lt T.base.val N₀ T.base.isLt T.path
/-- Base-cell recovery `T.idx / 2 ^ T.level = T.base.val`. -/
theorem LeafCell1D.idx_div {N₀ : ℕ} (T : LeafCell1D N₀) : T.idx / 2 ^ T.level = T.base.val := by
  rw [LeafCell1D.idx, LeafCell1D.level]; exact foldl_stepIdx_div T.base.val T.path
/-- Path recovery `dyadicPath T.level T.idx = T.path`. -/
theorem LeafCell1D.dyadicPath_idx {N₀ : ℕ} (T : LeafCell1D N₀) :
    dyadicPath T.level T.idx = T.path := by
  rw [LeafCell1D.idx, LeafCell1D.level]; exact dyadicPath_foldl_stepIdx T.base.val T.path
/-- Active cell membership at dyadic level `ℓ` and cell index `j` in `mesh`. -/
def hasCell {N₀ : ℕ} (mesh : MlhpMesh1D N₀) (ℓ j : ℕ) : Bool :=
  if h : j / 2 ^ ℓ < N₀ then (mesh.trees ⟨j / 2 ^ ℓ, h⟩).hasPath (dyadicPath ℓ j) else false
/-- Definitional expansion of `hasCell`. -/
theorem hasCell_def {N₀ : ℕ} (mesh : MlhpMesh1D N₀) (ℓ j : ℕ) : hasCell mesh ℓ j =
    if h : j / 2 ^ ℓ < N₀ then (mesh.trees ⟨j / 2 ^ ℓ, h⟩).hasPath (dyadicPath ℓ j)
    else false := by rw [hasCell]
/-- Any active cell index satisfies `j < N₀ * 2 ^ ℓ`. -/
theorem hasCell_lt {N₀ : ℕ} {mesh : MlhpMesh1D N₀} {ℓ j : ℕ}
    (h : hasCell mesh ℓ j = true) : j < N₀ * 2 ^ ℓ := by
  rw [hasCell_def] at h; split_ifs at h with hdiv
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mp hdiv
/-- Sibling cells `2 * q` and `2 * q + 1` at level `ℓ + 1` exist simultaneously. -/
theorem hasCell_two_mul_eq {N₀ : ℕ} (mesh : MlhpMesh1D N₀) (ℓ q : ℕ) :
    hasCell mesh (ℓ + 1) (2 * q) = hasCell mesh (ℓ + 1) (2 * q + 1) := by
  have hdiv : (2 * q) / 2 ^ (ℓ + 1) = (2 * q + 1) / 2 ^ (ℓ + 1) := by
    rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]; congr 1; omega
  have hp0 : dyadicPath (ℓ + 1) (2 * q) = dyadicPath ℓ q ++ [false] := by
    rw [dyadicPath_succ, show (2 * q) / 2 = q by omega,
      show decide ((2 * q) % 2 = 1) = false by simp]
  have hp1 : dyadicPath (ℓ + 1) (2 * q + 1) = dyadicPath ℓ q ++ [true] := by
    rw [dyadicPath_succ, show (2 * q + 1) / 2 = q by omega,
      show decide ((2 * q + 1) % 2 = 1) = true by simp]
  simp only [hasCell_def, hdiv]; split_ifs
  · rw [hp0, hp1, CellTree1D.hasPath_append_false_eq_true]
  · rfl
/-- Parent of an existing cell also exists in `mesh`. -/
theorem hasCell_parent {N₀ : ℕ} {mesh : MlhpMesh1D N₀} {ℓ j : ℕ}
    (h : hasCell mesh (ℓ + 1) j = true) : hasCell mesh ℓ (j / 2) = true := by
  have hdiv : (j / 2) / 2 ^ ℓ = j / 2 ^ (ℓ + 1) := by rw [pow_succ', ← Nat.div_div_eq_div_mul]
  rw [hasCell_def] at h; split_ifs at h with hlt
  have hlt' : (j / 2) / 2 ^ ℓ < N₀ := hdiv ▸ hlt
  rw [hasCell_def]; simp only [hlt', ↓reduceDIte]; rw [dyadicPath_succ] at h
  have hfin : (⟨(j / 2) / 2 ^ ℓ, hlt'⟩ : Fin N₀) = ⟨j / 2 ^ (ℓ + 1), hlt⟩ := by ext; exact hdiv
  rw [hfin]; exact CellTree1D.hasPath_prefix h
/-- Every leaf cell in `leaves1D mesh` exists in `hasCell`. -/
theorem hasCell_of_mem_leaves1D {N₀ : ℕ} {mesh : MlhpMesh1D N₀} {T : LeafCell1D N₀}
    (hT : T ∈ leaves1D mesh) : hasCell mesh T.level T.idx = true := by
  rw [mem_leaves1D_iff] at hT
  have hdiv : T.idx / 2 ^ T.level < N₀ := by rw [T.idx_div]; exact T.base.isLt
  rw [hasCell_def]; simp only [hdiv, ↓reduceDIte]
  have hfin : (⟨T.idx / 2 ^ T.level, hdiv⟩ : Fin N₀) = T.base := by ext; exact T.idx_div
  rw [hfin, T.dyadicPath_idx]; exact CellTree1D.hasPath_of_isLeafPath hT
/-- Active vertex predicate implementing overlay-boundary deactivation and odd-index
hierarchical deduplication (`v % 2 = 1` for `ℓ ≥ 1`): at level `0`, `v ≤ N₀`; at `ℓ ≥ 1`,
`0 < v < N₀ * 2 ^ ℓ`, `v % 2 = 1`, and both adjacent level-`ℓ` cells exist. -/
def isActiveVertex {N₀ : ℕ} (mesh : MlhpMesh1D N₀) (ℓ v : ℕ) : Bool :=
  match ℓ with
  | 0 => decide (v ≤ N₀)
  | ℓ' + 1 =>
    decide (0 < v ∧ v < N₀ * 2 ^ (ℓ' + 1) ∧ v % 2 = 1) &&
      hasCell mesh (ℓ' + 1) (v - 1) && hasCell mesh (ℓ' + 1) v
/-- Base-level active vertex equation. -/
@[simp] theorem isActiveVertex_zero {N₀ : ℕ} (mesh : MlhpMesh1D N₀) (v : ℕ) :
    isActiveVertex mesh 0 v = decide (v ≤ N₀) := by simp [isActiveVertex]
/-- Overlay-level active vertex equation. -/
@[simp] theorem isActiveVertex_succ {N₀ : ℕ} (mesh : MlhpMesh1D N₀) (ℓ v : ℕ) :
    isActiveVertex mesh (ℓ + 1) v = (decide (0 < v ∧ v < N₀ * 2 ^ (ℓ + 1) ∧ v % 2 = 1) &&
      hasCell mesh (ℓ + 1) (v - 1) && hasCell mesh (ℓ + 1) v) := by simp [isActiveVertex]
/-- Characterization of an active overlay vertex (`ℓ ≥ 1`). -/
theorem isActiveVertex_succ_iff {N₀ : ℕ} (mesh : MlhpMesh1D N₀) (ℓ v : ℕ) :
    isActiveVertex mesh (ℓ + 1) v = true ↔ 0 < v ∧ v < N₀ * 2 ^ (ℓ + 1) ∧ v % 2 = 1 ∧
      hasCell mesh (ℓ + 1) (v - 1) = true ∧ hasCell mesh (ℓ + 1) v = true := by
  simp only [isActiveVertex_succ, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
/-- Canonical 1D piecewise-linear hat function `x ↦ max (1 - |x|) 0`. -/
def hat1D (x : ℝ) : ℝ := max (1 - |x|) 0
/-- Definitional expansion of `hat1D`. -/
theorem hat1D_def (x : ℝ) : hat1D x = max (1 - |x|) 0 := by rfl
/-- Nonnegativity of `hat1D`. -/
theorem hat1D_nonneg (x : ℝ) : 0 ≤ hat1D x := le_max_right _ _
/-- Upper bound `hat1D x ≤ 1`. -/
theorem hat1D_le_one (x : ℝ) : hat1D x ≤ 1 := max_le (by linarith [abs_nonneg x]) zero_le_one
/-- Value `hat1D 0 = 1`. -/
@[simp] theorem hat1D_zero : hat1D 0 = 1 := by simp [hat1D]
/-- Even symmetry `hat1D (-x) = hat1D x`. -/
@[simp] theorem hat1D_neg (x : ℝ) : hat1D (-x) = hat1D x := by simp [hat1D]
/-- Integer nodal values of `hat1D`. -/
theorem hat1D_intCast (n : ℤ) : hat1D (n : ℝ) = if n = 0 then 1 else 0 := by
  by_cases h : n = 0
  · subst h; simp
  · simp only [h, ↓reduceIte, hat1D, max_eq_right_iff, sub_nonpos]
    have h1 : (1 : ℤ) ≤ |n| := Int.one_le_abs h
    exact_mod_cast h1
/-- Open support characterization `hat1D x ≠ 0 ↔ |x| < 1`. -/
theorem hat1D_ne_zero_iff {x : ℝ} : hat1D x ≠ 0 ↔ |x| < 1 := by
  rw [hat1D, ne_eq, max_eq_right_iff, sub_nonpos, not_le]
/-- Outside `(-1, 1)`, `hat1D x = 0`. -/
theorem hat1D_eq_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : hat1D x = 0 :=
  max_eq_right (sub_nonpos.mpr hx)
/-- Inside `[-1, 1]`, `hat1D x = 1 - |x|`. -/
theorem hat1D_eq_one_sub_abs_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : hat1D x = 1 - |x| :=
  max_eq_left (sub_nonneg.mpr hx)
/-- Continuity of `hat1D`. -/
theorem continuous_hat1D : Continuous hat1D :=
  (continuous_const.sub continuous_abs).max continuous_const
/-- Global `1`-Lipschitz regularity of `hat1D`. -/
theorem lipschitzWith_hat1D : LipschitzWith 1 hat1D :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [Real.dist_eq, hat1D, NNReal.coe_one, one_mul]
    calc |max (1 - |x|) 0 - max (1 - |y|) 0|
        ≤ |(1 - |x|) - (1 - |y|)| := abs_max_sub_max_le_abs _ _ _
      _ = |(|y| - |x|)| := by ring_nf
      _ ≤ |y - x| := abs_abs_sub_abs_le_abs_sub y x
      _ = |x - y| := abs_sub_comm y x
/-- Hierarchical 1D piecewise linear hat function `x ↦ hat1D (2 ^ ℓ * x - v)`. -/
noncomputable def hatBasis1D (ℓ v : ℕ) (x : ℝ) : ℝ :=
  hat1D ((2 : ℝ) ^ ℓ * x - (v : ℝ))
/-- Definitional expansion of `hatBasis1D`. -/
theorem hatBasis1D_def (ℓ v : ℕ) (x : ℝ) :
    hatBasis1D ℓ v x = hat1D ((2 : ℝ) ^ ℓ * x - (v : ℝ)) := by rw [hatBasis1D]

/-! ### 2. Overlay-Boundary Deactivation & Deepest Active Endpoint Selection -/

/-- Every leaf element `T` has at least one active endpoint at its own leaf level `T.level`. -/
theorem exists_active_endpoint_at_leaf_level {N₀ : ℕ} (mesh : MlhpMesh1D N₀)
    {T : LeafCell1D N₀} (hT : T ∈ leaves1D mesh) :
    isActiveVertex mesh T.level T.idx = true ∨ isActiveVertex mesh T.level (T.idx + 1) = true := by
  have hcell := hasCell_of_mem_leaves1D hT; have hlt := T.idx_lt
  cases hℓ : T.level with
  | zero => left; rw [hℓ] at hlt; simp only [isActiveVertex_zero, decide_eq_true_eq]; omega
  | succ ℓ' =>
    rw [hℓ] at hcell hlt; set q := T.idx / 2
    have hpow : N₀ * 2 ^ (ℓ' + 1) = 2 * (N₀ * 2 ^ ℓ') := by rw [pow_succ']; ring
    have hboth : hasCell mesh (ℓ' + 1) (2 * q) = true ∧
        hasCell mesh (ℓ' + 1) (2 * q + 1) = true := by
      rcases Nat.mod_two_eq_zero_or_one T.idx with hev | hod
      · rw [← hasCell_two_mul_eq mesh ℓ' q, show 2 * q = T.idx by omega]; exact ⟨hcell, hcell⟩
      · rw [hasCell_two_mul_eq mesh ℓ' q, show 2 * q + 1 = T.idx by omega]; exact ⟨hcell, hcell⟩
    have hact : isActiveVertex mesh (ℓ' + 1) (2 * q + 1) = true := by
      rw [isActiveVertex_succ_iff]; exact ⟨by omega, by omega, by omega, by simp [hboth.1], hboth.2⟩
    rcases Nat.mod_two_eq_zero_or_one T.idx with hev | hod
    · right; rwa [show T.idx + 1 = 2 * q + 1 by omega]
    · left; rwa [show T.idx = 2 * q + 1 by omega]
private theorem exists_active_ancestor_aux {N₀ : ℕ} (mesh : MlhpMesh1D N₀) :
    ∀ ℓ j m : ℕ, hasCell mesh ℓ j = true → (m = j ∨ m = j + 1) →
      ∃ r ≤ ℓ, m % 2 ^ (ℓ - r) = 0 ∧ isActiveVertex mesh r (m / 2 ^ (ℓ - r)) = true
  | 0, j, m, hcell, hm => by
    have hlt := hasCell_lt hcell; refine ⟨0, le_rfl, by simp [Nat.mod_one], ?_⟩
    simp only [Nat.sub_zero, pow_zero, Nat.div_one, isActiveVertex_zero, decide_eq_true_eq]; omega
  | ℓ' + 1, j, m, hcell, hm => by
    have hlt := hasCell_lt hcell
    rcases Nat.mod_two_eq_zero_or_one m with hev | hod
    · obtain ⟨r, hr, hmod, hact⟩ :=
        exists_active_ancestor_aux mesh ℓ' (j / 2) (m / 2) (hasCell_parent hcell) (by omega)
      have hsub : ℓ' + 1 - r = (ℓ' - r) + 1 := by omega
      have hm2 : m = 2 * (m / 2) := by omega
      exact ⟨r, Nat.le_succ_of_le hr,
        by rw [hsub, pow_succ', hm2, Nat.mul_mod_mul_left, hmod, mul_zero],
        by rw [hsub, pow_succ', hm2, Nat.mul_div_mul_left _ _ (by positivity)]; exact hact⟩
    · refine ⟨ℓ' + 1, le_rfl, by simp [Nat.mod_one], ?_⟩
      simp only [Nat.sub_self, pow_zero, Nat.div_one]; rw [isActiveVertex_succ_iff]; set q := m / 2
      have hmlt : m < N₀ * 2 ^ (ℓ' + 1) := by
        have : 2 ∣ N₀ * 2 ^ (ℓ' + 1) := ⟨N₀ * 2 ^ ℓ', by rw [pow_succ]; ring⟩; omega
      have hboth : hasCell mesh (ℓ' + 1) (m - 1) = true ∧ hasCell mesh (ℓ' + 1) m = true := by
        rcases hm with rfl | rfl
        · rw [show m - 1 = 2 * q by omega, show m = 2 * q + 1 by omega,
            hasCell_two_mul_eq mesh ℓ' q, show 2 * q + 1 = m by omega]; exact ⟨hcell, hcell⟩
        · rw [Nat.add_sub_cancel]; refine ⟨hcell, ?_⟩
          rw [show j + 1 = 2 * q + 1 by omega, ← hasCell_two_mul_eq mesh ℓ' q,
            show 2 * q = j by omega]; exact hcell
      exact ⟨by omega, hmlt, hod, hboth.1, hboth.2⟩
/-- Searches downward from level `k ≤ ℓ` to level `0` for the deepest active vertex `(r, v)`
coinciding with `m / 2 ^ ℓ`. -/
def findActiveAncestor {N₀ : ℕ} (mesh : MlhpMesh1D N₀) (ℓ m : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, m / 2 ^ ℓ)
  | r + 1 =>
    if m % 2 ^ (ℓ - (r + 1)) = 0 ∧
        isActiveVertex mesh (r + 1) (m / 2 ^ (ℓ - (r + 1))) = true then
      (r + 1, m / 2 ^ (ℓ - (r + 1)))
    else findActiveAncestor mesh ℓ m r
/-- Base case of `findActiveAncestor`. -/
@[simp] theorem findActiveAncestor_zero {N₀ : ℕ} (mesh : MlhpMesh1D N₀) (ℓ m : ℕ) :
    findActiveAncestor mesh ℓ m 0 = (0, m / 2 ^ ℓ) := by simp [findActiveAncestor]
/-- Step equation for `findActiveAncestor`. -/
theorem findActiveAncestor_succ {N₀ : ℕ} (mesh : MlhpMesh1D N₀) (ℓ m r : ℕ) :
    findActiveAncestor mesh ℓ m (r + 1) = if m % 2 ^ (ℓ - (r + 1)) = 0 ∧
        isActiveVertex mesh (r + 1) (m / 2 ^ (ℓ - (r + 1))) = true then
      (r + 1, m / 2 ^ (ℓ - (r + 1))) else findActiveAncestor mesh ℓ m r := by
  simp [findActiveAncestor]
private theorem findActiveAncestor_spec {N₀ : ℕ} (mesh : MlhpMesh1D N₀) (ℓ m k : ℕ)
    (h0 : ∃ r₀ ≤ k, m % 2 ^ (ℓ - r₀) = 0 ∧
      isActiveVertex mesh r₀ (m / 2 ^ (ℓ - r₀)) = true) :
    let res := findActiveAncestor mesh ℓ m k
    res.1 ≤ k ∧ m % 2 ^ (ℓ - res.1) = 0 ∧ res.2 = m / 2 ^ (ℓ - res.1) ∧
      isActiveVertex mesh res.1 res.2 = true ∧
      ∀ r' ≤ k, ∀ v', v' * 2 ^ (ℓ - r') = m → isActiveVertex mesh r' v' = true → r' ≤ res.1 := by
  induction k with
  | zero =>
    obtain ⟨r₀, hr₀, hmod, hact⟩ := h0; have : r₀ = 0 := by omega
    subst this; exact ⟨le_rfl, hmod, rfl, hact, fun r' _ _ _ _ ↦ by omega⟩
  | succ r ih =>
    rw [findActiveAncestor_succ]; split_ifs with hc
    · exact ⟨le_rfl, hc.1, rfl, hc.2, fun r' hr' _ _ _ ↦ hr'⟩
    · obtain ⟨r₀, hr₀, hmod, hact⟩ := h0
      have : r₀ ≠ r + 1 := by rintro rfl; exact hc ⟨hmod, hact⟩
      obtain ⟨h1, h2, h3, h4, hmax⟩ := ih ⟨r₀, by omega, hmod, hact⟩
      refine ⟨Nat.le_succ_of_le h1, h2, h3, h4, fun r' hr' v' hv' hact' ↦ ?_⟩
      have : r' ≠ r + 1 := by
        rintro rfl
        have hd' : m / 2 ^ (ℓ - (r + 1)) = v' := by rw [← hv', Nat.mul_div_cancel _ (by positivity)]
        exact hc ⟨by rw [← hv', Nat.mul_mod_left], hd' ▸ hact'⟩
      exact hmax r' (by omega) v' hv' hact'
/-- Deepest active vertex `(r₁, v₁)` coinciding with the left endpoint of leaf `T`. -/
def leftVertex {N₀ : ℕ} (mesh : MlhpMesh1D N₀) (T : LeafCell1D N₀) : ℕ × ℕ :=
  findActiveAncestor mesh T.level T.idx T.level
/-- Definitional expansion of `leftVertex`. -/
theorem leftVertex_def {N₀ : ℕ} (mesh : MlhpMesh1D N₀) (T : LeafCell1D N₀) :
    leftVertex mesh T = findActiveAncestor mesh T.level T.idx T.level := by rw [leftVertex]
/-- Deepest active vertex `(r₂, v₂)` coinciding with the right endpoint of leaf `T`. -/
def rightVertex {N₀ : ℕ} (mesh : MlhpMesh1D N₀) (T : LeafCell1D N₀) : ℕ × ℕ :=
  findActiveAncestor mesh T.level (T.idx + 1) T.level
/-- Definitional expansion of `rightVertex`. -/
theorem rightVertex_def {N₀ : ℕ} (mesh : MlhpMesh1D N₀) (T : LeafCell1D N₀) :
    rightVertex mesh T = findActiveAncestor mesh T.level (T.idx + 1) T.level := by rw [rightVertex]
private theorem endpointVertex_spec {N₀ : ℕ} (mesh : MlhpMesh1D N₀) {T : LeafCell1D N₀}
    (hT : T ∈ leaves1D mesh) {m : ℕ} (hm : m = T.idx ∨ m = T.idx + 1) :
    let res := findActiveAncestor mesh T.level m T.level
    res.1 ≤ T.level ∧ res.2 * 2 ^ (T.level - res.1) = m ∧
      leftCoord res.1 res.2 = leftCoord T.level m ∧ isActiveVertex mesh res.1 res.2 = true ∧
      ∀ r' ≤ T.level, ∀ v', v' * 2 ^ (T.level - r') = m →
        isActiveVertex mesh r' v' = true → r' ≤ res.1 := by
  have h0 := exists_active_ancestor_aux mesh T.level T.idx m (hasCell_of_mem_leaves1D hT) hm
  obtain ⟨h1, h2, h3, h4, hmax⟩ := findActiveAncestor_spec mesh T.level m T.level h0
  set res := findActiveAncestor mesh T.level m T.level
  have hmul : res.2 * 2 ^ (T.level - res.1) = m := by
    rw [h3, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h2)]
  have hcoord : leftCoord res.1 res.2 = leftCoord T.level m := by
    rw [← hmul, ← leftCoord_mul_pow res.1 (T.level - res.1) res.2, Nat.add_sub_cancel' h1]
  exact ⟨h1, hmul, hcoord, h4, hmax⟩
/-- Specification of `leftVertex`: level bound, alignment, coordinate match, and activity. -/
theorem leftVertex_spec {N₀ : ℕ} (mesh : MlhpMesh1D N₀) {T : LeafCell1D N₀}
    (hT : T ∈ leaves1D mesh) : (leftVertex mesh T).1 ≤ T.level ∧
      (leftVertex mesh T).2 * 2 ^ (T.level - (leftVertex mesh T).1) = T.idx ∧
      leftCoord (leftVertex mesh T).1 (leftVertex mesh T).2 = leftCoord T.level T.idx ∧
      isActiveVertex mesh (leftVertex mesh T).1 (leftVertex mesh T).2 = true := by
  have h := endpointVertex_spec mesh hT (Or.inl rfl); exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
/-- Specification of `rightVertex`: level bound, alignment, coordinate match, and activity. -/
theorem rightVertex_spec {N₀ : ℕ} (mesh : MlhpMesh1D N₀) {T : LeafCell1D N₀}
    (hT : T ∈ leaves1D mesh) : (rightVertex mesh T).1 ≤ T.level ∧
      (rightVertex mesh T).2 * 2 ^ (T.level - (rightVertex mesh T).1) = T.idx + 1 ∧
      leftCoord (rightVertex mesh T).1 (rightVertex mesh T).2 = rightCoord T.level T.idx ∧
      isActiveVertex mesh (rightVertex mesh T).1 (rightVertex mesh T).2 = true := by
  have h := endpointVertex_spec mesh hT (Or.inr rfl); exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
/-- At least one of `leftVertex` and `rightVertex` lives at the leaf level `T.level`. -/
theorem max_leftVertex_rightVertex_level {N₀ : ℕ} (mesh : MlhpMesh1D N₀)
    {T : LeafCell1D N₀} (hT : T ∈ leaves1D mesh) :
    max (leftVertex mesh T).1 (rightVertex mesh T).1 = T.level := by
  obtain ⟨h1, _, _, _, hmax1⟩ := endpointVertex_spec mesh hT (Or.inl rfl)
  obtain ⟨h2, _, _, _, hmax2⟩ := endpointVertex_spec mesh hT (Or.inr rfl)
  rcases exists_active_endpoint_at_leaf_level mesh hT with hl | hr
  · exact Nat.le_antisymm (max_le h1 h2)
      ((hmax1 T.level le_rfl T.idx (by simp) hl).trans (le_max_left _ _))
  · exact Nat.le_antisymm (max_le h1 h2)
      ((hmax2 T.level le_rfl (T.idx + 1) (by simp) hr).trans (le_max_right _ _))
/-- The left and right selected active vertices of a leaf cell `T` are always distinct. -/
theorem leftVertex_ne_rightVertex {N₀ : ℕ} (mesh : MlhpMesh1D N₀)
    {T : LeafCell1D N₀} (hT : T ∈ leaves1D mesh) : leftVertex mesh T ≠ rightVertex mesh T := by
  intro heq; have h1 := (leftVertex_spec mesh hT).2.2.1; have h2 := (rightVertex_spec mesh hT).2.2.1
  rw [heq] at h1; linarith [leftCoord_lt_rightCoord T.level T.idx]

/-! ### 3. Full vs. Truncated Additive-Schwarz Blocks in 1D & $d$D -/

/-- Identifier of a 1D multi-level `hp` basis function: linear hat `(ℓ, v)` or bubble `deg`. -/
inductive BasisId1D (N₀ p : ℕ) : Type where
  | linear (ℓ v : ℕ) : BasisId1D N₀ p
  | bubble (T : LeafCell1D N₀) (deg : Fin (p - 1)) : BasisId1D N₀ p
  deriving DecidableEq
/-- Truncated 1D Additive-Schwarz block on leaf `T`: endpoint linear hats plus `p - 1` bubbles. -/
def truncatedBlock1D {N₀ : ℕ} (mesh : MlhpMesh1D N₀) (p : ℕ) (_hp : 1 ≤ p)
    (T : LeafCell1D N₀) : Finset (BasisId1D N₀ p) :=
  let vL := leftVertex mesh T; let vR := rightVertex mesh T
  insert (.linear vL.1 vL.2) (insert (.linear vR.1 vR.2)
    ((Finset.univ : Finset (Fin (p - 1))).image (BasisId1D.bubble T)))
/-- Definitional expansion of `truncatedBlock1D`. -/
theorem truncatedBlock1D_def {N₀ : ℕ} (mesh : MlhpMesh1D N₀) (p : ℕ) (hp : 1 ≤ p)
    (T : LeafCell1D N₀) :
    truncatedBlock1D mesh p hp T =
      insert (.linear (leftVertex mesh T).1 (leftVertex mesh T).2)
        (insert (.linear (rightVertex mesh T).1 (rightVertex mesh T).2)
          ((Finset.univ : Finset (Fin (p - 1))).image (BasisId1D.bubble T))) := by
  rw [truncatedBlock1D]
/-- Checks whether `r ≤ T.level` and `hatBasis1D r v` overlaps `(leftCoord T, rightCoord T)`. -/
def overlapsLeaf {N₀ : ℕ} (T : LeafCell1D N₀) (r v : ℕ) : Bool :=
  decide (r ≤ T.level ∧
    v * 2 ^ (T.level - r) < T.idx + 1 + 2 ^ (T.level - r) ∧ T.idx < (v + 1) * 2 ^ (T.level - r))
/-- Definitional expansion of `overlapsLeaf`. -/
theorem overlapsLeaf_def {N₀ : ℕ} (T : LeafCell1D N₀) (r v : ℕ) :
    overlapsLeaf T r v = decide (r ≤ T.level ∧ v * 2 ^ (T.level - r) < T.idx + 1 + 2 ^ (T.level - r)
      ∧ T.idx < (v + 1) * 2 ^ (T.level - r)) := by rw [overlapsLeaf]
/-- Active linear basis pairs `(r, v)` across levels `r ≤ T.level` overlapping leaf `T`. -/
def fullLinearIds1D {N₀ : ℕ} (mesh : MlhpMesh1D N₀) (T : LeafCell1D N₀) : Finset (ℕ × ℕ) :=
  ((Finset.range (T.level + 1)) ×ˢ (Finset.range (T.idx + 2))).filter
    fun rv ↦ isActiveVertex mesh rv.1 rv.2 && overlapsLeaf T rv.1 rv.2
/-- Definitional expansion of `fullLinearIds1D`. -/
theorem fullLinearIds1D_def {N₀ : ℕ} (mesh : MlhpMesh1D N₀) (T : LeafCell1D N₀) :
    fullLinearIds1D mesh T = ((Finset.range (T.level + 1)) ×ˢ (Finset.range (T.idx + 2))).filter
      fun rv ↦ isActiveVertex mesh rv.1 rv.2 && overlapsLeaf T rv.1 rv.2 := by rw [fullLinearIds1D]
/-- Full 1D Additive-Schwarz block on leaf `T`: all overlapping active hats plus `p - 1` bubbles. -/
def fullBlock1D {N₀ : ℕ} (mesh : MlhpMesh1D N₀) (p : ℕ) (_hp : 1 ≤ p)
    (T : LeafCell1D N₀) : Finset (BasisId1D N₀ p) :=
  ((fullLinearIds1D mesh T).image fun rv ↦ .linear rv.1 rv.2) ∪
    ((Finset.univ : Finset (Fin (p - 1))).image (BasisId1D.bubble T))
/-- Definitional expansion of `fullBlock1D`. -/
theorem fullBlock1D_def {N₀ : ℕ} (mesh : MlhpMesh1D N₀) (p : ℕ) (hp : 1 ≤ p)
    (T : LeafCell1D N₀) :
    fullBlock1D mesh p hp T = ((fullLinearIds1D mesh T).image fun rv ↦ .linear rv.1 rv.2) ∪
      ((Finset.univ : Finset (Fin (p - 1))).image (BasisId1D.bubble T)) := by rw [fullBlock1D]
/-- Membership characterization for `fullLinearIds1D`. -/
theorem mem_fullLinearIds1D_iff {N₀ : ℕ} (mesh : MlhpMesh1D N₀) (T : LeafCell1D N₀)
    (r v : ℕ) : (r, v) ∈ fullLinearIds1D mesh T ↔
      isActiveVertex mesh r v = true ∧ overlapsLeaf T r v = true := by
  rw [fullLinearIds1D_def, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_range, Bool.and_eq_true]
  refine ⟨fun h ↦ h.2, fun ⟨hact, hov⟩ ↦ ?_⟩
  have hov' := hov; simp only [overlapsLeaf_def, decide_eq_true_eq] at hov'
  have : 1 ≤ 2 ^ (T.level - r) := Nat.one_le_two_pow; exact ⟨⟨by omega, by nlinarith⟩, hact, hov⟩
private theorem mem_fullLinearIds1D_of_endpoint {N₀ : ℕ} {mesh : MlhpMesh1D N₀}
    {T : LeafCell1D N₀} {r v m : ℕ} (hr : r ≤ T.level) (hact : isActiveVertex mesh r v = true)
    (hm : m = T.idx ∨ m = T.idx + 1) (hv : v * 2 ^ (T.level - r) = m) :
    (r, v) ∈ fullLinearIds1D mesh T := by
  have : 1 ≤ 2 ^ (T.level - r) := Nat.one_le_two_pow
  rw [mem_fullLinearIds1D_iff, overlapsLeaf_def, decide_eq_true_eq]
  refine ⟨hact, hr, by omega, ?_⟩; rw [add_mul, one_mul, hv]; omega
/-- Every 1D truncated block is a subset of the corresponding full block. -/
theorem truncatedBlock1D_subset_fullBlock1D {N₀ : ℕ} (mesh : MlhpMesh1D N₀) (p : ℕ) (hp : 1 ≤ p)
    {T : LeafCell1D N₀} (hT : T ∈ leaves1D mesh) :
    truncatedBlock1D mesh p hp T ⊆ fullBlock1D mesh p hp T := by
  intro φ hφ; rw [truncatedBlock1D_def] at hφ; rw [fullBlock1D_def, Finset.mem_union]
  rcases Finset.mem_insert.mp hφ with rfl | hφ'
  · obtain ⟨h1, h2, _, h4⟩ := leftVertex_spec mesh hT
    exact Or.inl (Finset.mem_image.mpr
      ⟨_, mem_fullLinearIds1D_of_endpoint h1 h4 (.inl rfl) h2, rfl⟩)
  · rcases Finset.mem_insert.mp hφ' with rfl | hbub
    · obtain ⟨h1, h2, _, h4⟩ := rightVertex_spec mesh hT
      exact Or.inl (Finset.mem_image.mpr
        ⟨_, mem_fullLinearIds1D_of_endpoint h1 h4 (.inr rfl) h2, rfl⟩)
    · exact Or.inr hbub
/-- Tensor-product `d`-dimensional multi-level `hp` mesh. -/
abbrev MlhpMesh (d N₀ : ℕ) : Type := Fin d → MlhpMesh1D N₀
/-- Tensor-product `d`-dimensional leaf element. -/
abbrev LeafCell (d N₀ : ℕ) : Type := ∀ _ : Fin d, LeafCell1D N₀
/-- Tensor-product `d`-dimensional basis function identifier of polynomial order `p`. -/
abbrev BasisId (d N₀ p : ℕ) : Type := ∀ _ : Fin d, BasisId1D N₀ p
/-- Finite set of all `d`-dimensional leaf elements in `mesh`. -/
def leaves {d N₀ : ℕ} (mesh : MlhpMesh d N₀) : Finset (LeafCell d N₀) :=
  Fintype.piFinset fun k ↦ leaves1D (mesh k)
/-- Definitional expansion of `leaves`. -/
theorem leaves_def {d N₀ : ℕ} (mesh : MlhpMesh d N₀) :
    leaves mesh = Fintype.piFinset fun k ↦ leaves1D (mesh k) := by rw [leaves]
/-- Truncated `d`-dimensional tensor-product Additive-Schwarz block on leaf `T`. -/
def truncatedBlock {d N₀ : ℕ} (mesh : MlhpMesh d N₀) (p : ℕ) (hp : 1 ≤ p)
    (T : LeafCell d N₀) : Finset (BasisId d N₀ p) :=
  Fintype.piFinset fun k ↦ truncatedBlock1D (mesh k) p hp (T k)
/-- Definitional expansion of `truncatedBlock`. -/
theorem truncatedBlock_def {d N₀ : ℕ} (mesh : MlhpMesh d N₀) (p : ℕ) (hp : 1 ≤ p)
    (T : LeafCell d N₀) :
    truncatedBlock mesh p hp T = Fintype.piFinset fun k ↦ truncatedBlock1D (mesh k) p hp (T k) := by
  rw [truncatedBlock]
/-- Full `d`-dimensional tensor-product Additive-Schwarz block on leaf `T`. -/
def fullBlock {d N₀ : ℕ} (mesh : MlhpMesh d N₀) (p : ℕ) (hp : 1 ≤ p)
    (T : LeafCell d N₀) : Finset (BasisId d N₀ p) :=
  Fintype.piFinset fun k ↦ fullBlock1D (mesh k) p hp (T k)
/-- Definitional expansion of `fullBlock`. -/
theorem fullBlock_def {d N₀ : ℕ} (mesh : MlhpMesh d N₀) (p : ℕ) (hp : 1 ≤ p)
    (T : LeafCell d N₀) :
    fullBlock mesh p hp T = Fintype.piFinset fun k ↦ fullBlock1D (mesh k) p hp (T k) := by
  rw [fullBlock]
/-- Every `d`-dimensional truncated block is a subset of the corresponding full block. -/
theorem truncatedBlock_subset_fullBlock {d N₀ : ℕ} (mesh : MlhpMesh d N₀) (p : ℕ) (hp : 1 ≤ p)
    {T : LeafCell d N₀} (hT : T ∈ leaves mesh) :
    truncatedBlock mesh p hp T ⊆ fullBlock mesh p hp T := by
  rw [leaves_def, Fintype.mem_piFinset] at hT
  intro Φ hΦ; rw [truncatedBlock_def, Fintype.mem_piFinset] at hΦ
  rw [fullBlock_def, Fintype.mem_piFinset]
  exact fun k ↦ truncatedBlock1D_subset_fullBlock1D (mesh k) p hp (hT k) (hΦ k)

/-! ### 4. Affine Cell Pullback, Integrated-Legendre Bubbles, and Global Basis -/

/-- Affine pullback mapping leaf `T = [a, b]` onto the reference element `[-1, 1]`. -/
noncomputable def cellAffineMap {N₀ : ℕ} (T : LeafCell1D N₀) (x : ℝ) : ℝ :=
  (2 * x - (leftCoord T.level T.idx + rightCoord T.level T.idx)) /
    (rightCoord T.level T.idx - leftCoord T.level T.idx)
/-- Definitional expansion of `cellAffineMap`. -/
theorem cellAffineMap_def {N₀ : ℕ} (T : LeafCell1D N₀) (x : ℝ) :
    cellAffineMap T x = (2 * x - (leftCoord T.level T.idx + rightCoord T.level T.idx)) /
      (rightCoord T.level T.idx - leftCoord T.level T.idx) := by rw [cellAffineMap]
/-- `cellAffineMap T` sends the left endpoint to `-1`. -/
@[simp] theorem cellAffineMap_leftCoord {N₀ : ℕ} (T : LeafCell1D N₀) :
    cellAffineMap T (leftCoord T.level T.idx) = -1 := by
  rw [cellAffineMap_def, div_eq_iff (sub_ne_zero.mpr (leftCoord_lt_rightCoord T.level T.idx).ne')]
  ring
/-- `cellAffineMap T` sends the right endpoint to `1`. -/
@[simp] theorem cellAffineMap_rightCoord {N₀ : ℕ} (T : LeafCell1D N₀) :
    cellAffineMap T (rightCoord T.level T.idx) = 1 := by
  rw [cellAffineMap_def, div_eq_iff (sub_ne_zero.mpr (leftCoord_lt_rightCoord T.level T.idx).ne')]
  ring
/-- Hierarchical 1D integrated-Legendre bubble mode of index `deg : ℕ` on leaf `T`. -/
noncomputable def bubbleBasis1D {N₀ : ℕ} (T : LeafCell1D N₀) (deg : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Set.Icc (leftCoord T.level T.idx) (rightCoord T.level T.idx) then
    (Quadrature.integratedLegendre (deg + 1)).eval (cellAffineMap T x) else 0
/-- Definitional expansion of `bubbleBasis1D`. -/
theorem bubbleBasis1D_def {N₀ : ℕ} (T : LeafCell1D N₀) (deg : ℕ) (x : ℝ) : bubbleBasis1D T deg x =
    if x ∈ Set.Icc (leftCoord T.level T.idx) (rightCoord T.level T.idx) then
      (Quadrature.integratedLegendre (deg + 1)).eval (cellAffineMap T x)
    else 0 := by rw [bubbleBasis1D]
/-- Evaluation of `bubbleBasis1D` on the closed leaf cell `[a, b]`. -/
theorem bubbleBasis1D_of_mem_Icc {N₀ : ℕ} {T : LeafCell1D N₀} (deg : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (leftCoord T.level T.idx) (rightCoord T.level T.idx)) :
    bubbleBasis1D T deg x = (Quadrature.integratedLegendre (deg + 1)).eval (cellAffineMap T x) := by
  rw [bubbleBasis1D_def, ite_eq_left_iff]; exact fun h ↦ (h hx).elim
/-- Vanishing of `bubbleBasis1D` outside the closed leaf cell `[a, b]`. -/
theorem bubbleBasis1D_of_not_mem_Icc {N₀ : ℕ} {T : LeafCell1D N₀} (deg : ℕ) {x : ℝ}
    (hx : x ∉ Set.Icc (leftCoord T.level T.idx) (rightCoord T.level T.idx)) :
    bubbleBasis1D T deg x = 0 := by
  rw [bubbleBasis1D_def, ite_eq_right_iff]; exact fun h ↦ (hx h).elim
/-- Vanishing of `bubbleBasis1D` at the left cell endpoint. -/
@[simp] theorem bubbleBasis1D_leftCoord {N₀ : ℕ} (T : LeafCell1D N₀) (deg : ℕ) :
    bubbleBasis1D T deg (leftCoord T.level T.idx) = 0 := by
  rw [bubbleBasis1D_of_mem_Icc deg ⟨le_rfl, (leftCoord_lt_rightCoord T.level T.idx).le⟩,
    cellAffineMap_leftCoord, Quadrature.eval_neg_one_integratedLegendre]
/-- Vanishing of `bubbleBasis1D` at the right cell endpoint. -/
@[simp] theorem bubbleBasis1D_rightCoord {N₀ : ℕ} (T : LeafCell1D N₀) (deg : ℕ) :
    bubbleBasis1D T deg (rightCoord T.level T.idx) = 0 := by
  rw [bubbleBasis1D_of_mem_Icc deg ⟨(leftCoord_lt_rightCoord T.level T.idx).le, le_rfl⟩,
    cellAffineMap_rightCoord, Quadrature.eval_one_integratedLegendre]; simp
/-- A bubble mode vanishes everywhere outside the open leaf interval `(a, b)`. -/
theorem bubbleBasis1D_eq_zero_of_not_mem_Ioo {N₀ : ℕ} {T : LeafCell1D N₀} (deg : ℕ) {x : ℝ}
    (hx : x ∉ Set.Ioo (leftCoord T.level T.idx) (rightCoord T.level T.idx)) :
    bubbleBasis1D T deg x = 0 := by
  by_cases hmem : x ∈ Set.Icc (leftCoord T.level T.idx) (rightCoord T.level T.idx)
  · rcases eq_or_lt_of_le hmem.1 with rfl | h1
    · exact bubbleBasis1D_leftCoord T deg
    · rcases eq_or_lt_of_le hmem.2 with rfl | h2
      · exact bubbleBasis1D_rightCoord T deg
      · exact (hx ⟨h1, h2⟩).elim
  · exact bubbleBasis1D_of_not_mem_Icc deg hmem
/-- Evaluation of a 1D multi-level `hp` basis function (`hatBasis1D` or `bubbleBasis1D`). -/
noncomputable def basis1D {N₀ p : ℕ} : BasisId1D N₀ p → ℝ → ℝ
  | .linear r v => hatBasis1D r v
  | .bubble T deg => bubbleBasis1D T deg.val
/-- Evaluation of a linear basis function identifier. -/
@[simp] theorem basis1D_linear {N₀ p : ℕ} (r v : ℕ) :
    basis1D (N₀ := N₀) (p := p) (.linear r v) = hatBasis1D r v := by simp [basis1D]
/-- Evaluation of a bubble basis function identifier. -/
@[simp] theorem basis1D_bubble {N₀ p : ℕ} (T : LeafCell1D N₀) (deg : Fin (p - 1)) :
    basis1D (N₀ := N₀) (p := p) (.bubble T deg) = bubbleBasis1D T deg.val := by simp [basis1D]
/-- Tensor-product `d`-dimensional multi-level `hp` basis function. -/
noncomputable def basis {d N₀ p : ℕ} (Φ : BasisId d N₀ p) (x : Fin d → ℝ) : ℝ :=
  ∏ k : Fin d, basis1D (Φ k) (x k)
/-- Definitional expansion of `basis`. -/
theorem basis_def {d N₀ p : ℕ} (Φ : BasisId d N₀ p) (x : Fin d → ℝ) :
    basis Φ x = ∏ k : Fin d, basis1D (Φ k) (x k) := by rw [basis]
/-- Active 1D multi-level `hp` basis function predicate. -/
def isActiveBasis1D {N₀ : ℕ} (mesh : MlhpMesh1D N₀) (p : ℕ) : BasisId1D N₀ p → Prop
  | .linear r v => isActiveVertex mesh r v = true
  | .bubble T _ => T ∈ leaves1D mesh
/-- Activity characterization for a linear basis identifier. -/
@[simp] theorem isActiveBasis1D_linear {N₀ : ℕ} (mesh : MlhpMesh1D N₀) (p r v : ℕ) :
    isActiveBasis1D mesh p (.linear r v) ↔ isActiveVertex mesh r v = true := by
  simp [isActiveBasis1D]
/-- Activity characterization for a bubble basis identifier. -/
@[simp] theorem isActiveBasis1D_bubble {N₀ : ℕ} (mesh : MlhpMesh1D N₀) (p : ℕ)
    (T : LeafCell1D N₀) (deg : Fin (p - 1)) :
    isActiveBasis1D mesh p (.bubble T deg) ↔ T ∈ leaves1D mesh := by simp [isActiveBasis1D]

end Papers.arxiv_1809_00828
end
