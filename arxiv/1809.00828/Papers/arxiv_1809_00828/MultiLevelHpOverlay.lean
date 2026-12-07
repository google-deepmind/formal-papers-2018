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

public import Papers.arxiv_1809_00828.MultiLevelHpCartesianD

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Locally Refined $d$D Hierarchical Overlay Meshes and Active Basis Independence

Formalizes $d$-dimensional locally refined hierarchical overlay meshes (`CellTreeD`, `OverlayMesh`,
`OverlayBasisId`), boundary/parent topological deactivation, global $C^0$-continuity and linear
independence (`continuous_overlayBasis`, `linearIndependent_overlayBasis`) in arbitrary dimension
`d` (see `MultiLevelHpHangingNode` for the 2D/3D hanging-node impossibility theorems).

## Source correspondence

- `problemformulation/problemformulation.tex` (Section 2.2, Figure 2(b)/(c)) and
  `preconditioning/preconditioning.tex` (Section 3.2, Table 3) of `arXiv:1809.00828v2`.
-/

public section

namespace Papers.arxiv_1809_00828

/-! ### 1. Genuine $d$-Dimensional Refinement Trees and Hierarchical Overlay Meshes -/

/-- Enumerates all `2 ^ d` boolean orthant directions `Fin d → Bool`. -/
def allBoolVecs : (d : ℕ) → List (Fin d → Bool)
  | 0 => [fun k ↦ k.elim0]
  | d + 1 => (allBoolVecs d).flatMap fun v ↦ [Fin.snoc v false, Fin.snoc v true]

/-- Every boolean vector `b : Fin d → Bool` appears in `allBoolVecs d`. -/
theorem mem_allBoolVecs : ∀ {d : ℕ} (b : Fin d → Bool), b ∈ allBoolVecs d
  | 0, b => by simp [allBoolVecs, Subsingleton.elim b (fun k ↦ k.elim0)]
  | d + 1, b => by
    simp only [allBoolVecs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨fun k ↦ b k.castSucc, mem_allBoolVecs _, ?_⟩
    cases hb : b (Fin.last d)
    · left; ext k; cases k using Fin.lastCases <;> simp [hb]
    · right; ext k; cases k using Fin.lastCases <;> simp [hb]

/-- Genuine $d$-dimensional $2^d$-tree for a base cell: `.leaf` or `2^d`-refined `.node`. -/
inductive CellTreeD (d : ℕ) : Type where
  | leaf : CellTreeD d
  | node (children : (Fin d → Bool) → CellTreeD d) : CellTreeD d

/-- Checks whether a path reaches a `.leaf` in a `CellTreeD`. -/
def CellTreeD.isLeafPath {d : ℕ} : CellTreeD d → List (Fin d → Bool) → Bool
  | .leaf, [] => true
  | .node ch, b :: rest => (ch b).isLeafPath rest
  | _, _ => false

/-- Simp equations for `CellTreeD.isLeafPath`. -/
@[simp] theorem CellTreeD.isLeafPath_leaf_nil {d : ℕ} :
    (CellTreeD.leaf (d := d)).isLeafPath [] = true := by rfl

/-- A leaf has no nonempty leaf paths. -/
@[simp] theorem CellTreeD.isLeafPath_leaf_cons {d : ℕ} (b : Fin d → Bool)
    (rest : List (Fin d → Bool)) :
    (CellTreeD.leaf (d := d)).isLeafPath (b :: rest) = false := by rfl

/-- An internal node is not a leaf at the empty path. -/
@[simp] theorem CellTreeD.isLeafPath_node_nil {d : ℕ} (ch : (Fin d → Bool) → CellTreeD d) :
    (CellTreeD.node ch).isLeafPath [] = false := by rfl

/-- Recursive equation for `CellTreeD.isLeafPath` on a node. -/
@[simp] theorem CellTreeD.isLeafPath_node_cons {d : ℕ} (ch : (Fin d → Bool) → CellTreeD d)
    (b : Fin d → Bool) (rest : List (Fin d → Bool)) :
    (CellTreeD.node ch).isLeafPath (b :: rest) = (ch b).isLeafPath rest := by rfl

/-- Checks whether a path reaches any node (leaf or internal) in a `CellTreeD`. -/
def CellTreeD.hasPath {d : ℕ} : CellTreeD d → List (Fin d → Bool) → Bool
  | _, [] => true
  | .leaf, _ :: _ => false
  | .node ch, b :: rest => (ch b).hasPath rest

/-- Every tree has the empty path. -/
@[simp] theorem CellTreeD.hasPath_nil {d : ℕ} (t : CellTreeD d) : t.hasPath [] = true := by
  cases t <;> rfl

/-- A leaf has no nonempty paths. -/
@[simp] theorem CellTreeD.hasPath_leaf_cons {d : ℕ} (b : Fin d → Bool)
    (rest : List (Fin d → Bool)) :
    (CellTreeD.leaf (d := d)).hasPath (b :: rest) = false := by rfl

/-- Recursive equation for `CellTreeD.hasPath` on a node. -/
@[simp] theorem CellTreeD.hasPath_node_cons {d : ℕ} (ch : (Fin d → Bool) → CellTreeD d)
    (b : Fin d → Bool) (rest : List (Fin d → Bool)) :
    (CellTreeD.node ch).hasPath (b :: rest) = (ch b).hasPath rest := by rfl

/-- Lists all root-to-leaf paths in a `CellTreeD`. -/
def CellTreeD.leafPaths {d : ℕ} : CellTreeD d → List (List (Fin d → Bool))
  | .leaf => [[]]
  | .node ch => (allBoolVecs d).flatMap fun b ↦ (ch b).leafPaths.map (b :: ·)

/-- Membership in `t.leafPaths` is equivalent to `t.isLeafPath p = true`. -/
theorem CellTreeD.mem_leafPaths_iff {d : ℕ} (t : CellTreeD d) (p : List (Fin d → Bool)) :
    p ∈ t.leafPaths ↔ t.isLeafPath p = true := by
  induction t generalizing p with
  | leaf => cases p <;> simp [CellTreeD.leafPaths]
  | node ch ih =>
    cases p with
    | nil => simp [CellTreeD.leafPaths]
    | cons b rest =>
      simp only [CellTreeD.leafPaths, List.mem_flatMap, List.mem_map,
        CellTreeD.isLeafPath_node_cons]
      exact ⟨fun ⟨b', _, q, hq, heq⟩ ↦ by rcases heq with ⟨rfl, rfl⟩; exact (ih b rest).mp hq,
        fun h ↦ ⟨b, mem_allBoolVecs b, rest, (ih b rest).mpr h, rfl⟩⟩

/-- Prefix closure of `CellTreeD.hasPath`. -/
theorem CellTreeD.hasPath_prefix {d : ℕ} {t : CellTreeD d} {p s : List (Fin d → Bool)}
    (h : t.hasPath (p ++ s) = true) : t.hasPath p = true := by
  induction t generalizing p with
  | leaf => cases p <;> simp_all
  | node ch ih => cases p with | nil => rfl | cons b _ => exact ih b h

/-- Prefix-freeness of root-to-leaf paths in a `CellTreeD`. -/
theorem CellTreeD.isLeafPath_prefix {d : ℕ} {t : CellTreeD d} {p s : List (Fin d → Bool)}
    (hp : t.isLeafPath p = true) (hps : t.isLeafPath (p ++ s) = true) : s = [] := by
  induction t generalizing p with
  | leaf => cases p <;> cases s <;> simp_all
  | node ch ih =>
    cases p with | nil => simp at hp | cons b _ => exact ih b hp hps

/-- General $d$-dimensional locally refined hierarchical overlay mesh on `∏_k [0, N₀ k]`. -/
structure OverlayMesh (d : ℕ) (N₀ : Fin d → ℕ) where
  /-- Positivity of the base grid size in every coordinate direction. -/
  hN₀ : ∀ k : Fin d, 0 < N₀ k
  /-- Per-base-cell `2^d`-refinement tree. -/
  trees : (∀ k : Fin d, Fin (N₀ k)) → CellTreeD d

/-- Cell address in a $d$-dimensional hierarchical overlay mesh. -/
@[ext] structure OverlayCell (d : ℕ) (N₀ : Fin d → ℕ) where
  /-- Base grid cell multi-index. -/
  base : ∀ k : Fin d, Fin (N₀ k)
  /-- Root-to-cell orthant refinement path. -/
  path : List (Fin d → Bool)
  deriving DecidableEq

/-- Refinement level (path length) of an `OverlayCell`. -/
def OverlayCell.level {d : ℕ} {N₀ : Fin d → ℕ} (T : OverlayCell d N₀) : ℕ := T.path.length

/-- Definitional expansion of `OverlayCell.level`. -/
@[simp] theorem OverlayCell.level_def {d : ℕ} {N₀ : Fin d → ℕ} (T : OverlayCell d N₀) :
    T.level = T.path.length := by rfl

/-- Projection of an `OverlayCell` onto its `k`-th 1D coordinate leaf cell. -/
def OverlayCell.coordCell {d : ℕ} {N₀ : Fin d → ℕ} (T : OverlayCell d N₀) (k : Fin d) :
    LeafCell1D (N₀ k) := ⟨T.base k, T.path.map (· k)⟩

/-- Definitional expansion of `OverlayCell.coordCell`. -/
theorem OverlayCell.coordCell_def {d : ℕ} {N₀ : Fin d → ℕ} (T : OverlayCell d N₀) (k : Fin d) :
    T.coordCell k = ⟨T.base k, T.path.map (· k)⟩ := by rfl

/-- Dyadic grid index of an `OverlayCell` along coordinate `k`. -/
def OverlayCell.idx {d : ℕ} {N₀ : Fin d → ℕ} (T : OverlayCell d N₀) (k : Fin d) : ℕ :=
  (T.coordCell k).idx

/-- Definitional expansion of `OverlayCell.idx`. -/
theorem OverlayCell.idx_def {d : ℕ} {N₀ : Fin d → ℕ} (T : OverlayCell d N₀) (k : Fin d) :
    T.idx k = (T.coordCell k).idx := by rfl

private theorem coordCell_level {d : ℕ} {N₀ : Fin d → ℕ} (T : OverlayCell d N₀) (k : Fin d) :
    (T.coordCell k).level = T.level := by
  simp [OverlayCell.coordCell, OverlayCell.level, LeafCell1D.level_def]

/-- Dyadic $2^d$-refinement path of length `ℓ` reaching multi-index `j : Fin d → ℕ`. -/
def dyadicPathD {d : ℕ} : ℕ → (Fin d → ℕ) → List (Fin d → Bool)
  | 0, _ => []
  | ℓ + 1, j => dyadicPathD ℓ (fun k ↦ j k / 2) ++ [fun k ↦ decide (j k % 2 = 1)]

/-- Length of `dyadicPathD ℓ j` equals `ℓ`. -/
@[simp] theorem dyadicPathD_length {d : ℕ} (ℓ : ℕ) (j : Fin d → ℕ) :
    (dyadicPathD ℓ j).length = ℓ := by induction ℓ generalizing j <;> simp [dyadicPathD, *]

/-- Zero-length dyadic path is empty. -/
@[simp] theorem dyadicPathD_zero {d : ℕ} (j : Fin d → ℕ) : dyadicPathD 0 j = [] := by rfl

/-- Coordinate projection of `dyadicPathD ℓ j` equals 1D `dyadicPath ℓ (j k)`. -/
theorem dyadicPathD_map {d : ℕ} (ℓ : ℕ) (j : Fin d → ℕ) (k : Fin d) :
    (dyadicPathD ℓ j).map (· k) = dyadicPath ℓ (j k) := by
  induction ℓ generalizing j <;> simp [dyadicPathD, dyadicPath_succ, *]

/-- Active cell existence in `OverlayMesh` at level `ℓ` and multi-index `j`. -/
def hasOverlayCell {d : ℕ} {N₀ : Fin d → ℕ} (mesh : OverlayMesh d N₀)
    (ℓ : ℕ) (j : Fin d → ℕ) : Bool :=
  if h : ∀ k : Fin d, j k / 2 ^ ℓ < N₀ k then
    (mesh.trees fun k ↦ ⟨j k / 2 ^ ℓ, h k⟩).hasPath (dyadicPathD ℓ j)
  else false

/-- Definitional expansion of `hasOverlayCell`. -/
theorem hasOverlayCell_def {d : ℕ} {N₀ : Fin d → ℕ} (mesh : OverlayMesh d N₀)
    (ℓ : ℕ) (j : Fin d → ℕ) :
    hasOverlayCell mesh ℓ j = if h : ∀ k : Fin d, j k / 2 ^ ℓ < N₀ k then
      (mesh.trees fun k ↦ ⟨j k / 2 ^ ℓ, h k⟩).hasPath (dyadicPathD ℓ j) else false := by
  rw [hasOverlayCell]

private theorem hasOverlayCell_parent {d : ℕ} {N₀ : Fin d → ℕ} {mesh : OverlayMesh d N₀}
    {ℓ : ℕ} {j : Fin d → ℕ} (h : hasOverlayCell mesh (ℓ + 1) j = true) :
    hasOverlayCell mesh ℓ (fun i ↦ j i / 2) = true := by
  rw [hasOverlayCell_def] at h ⊢; split_ifs at h with hlt
  have hdiv : ∀ i : Fin d, (j i / 2) / 2 ^ ℓ = j i / 2 ^ (ℓ + 1) :=
    fun i ↦ by rw [pow_succ', ← Nat.div_div_eq_div_mul]
  have hlt' : ∀ i : Fin d, (j i / 2) / 2 ^ ℓ < N₀ i := fun i ↦ (hdiv i).symm ▸ hlt i
  rw [dite_eq_left hlt']
  have hfin : (fun i ↦ (⟨(j i / 2) / 2 ^ ℓ, hlt' i⟩ : Fin (N₀ i))) =
      (fun i ↦ ⟨j i / 2 ^ (ℓ + 1), hlt i⟩) := funext fun i ↦ Fin.ext (hdiv i)
  rw [hfin]; exact CellTreeD.hasPath_prefix h

/-- Ancestor closure: if level-`(ℓ + k_step)` cell `j` exists, its level-`ℓ` ancestor exists. -/
theorem hasOverlayCell_ancestor {d : ℕ} {N₀ : Fin d → ℕ} {mesh : OverlayMesh d N₀} :
    ∀ k_step ℓ {j : Fin d → ℕ}, hasOverlayCell mesh (ℓ + k_step) j = true →
      hasOverlayCell mesh ℓ (fun i ↦ j i / 2 ^ k_step) = true
  | 0, _, _, h => by simpa using h
  | k_step + 1, ℓ, j, h => by
    have ih := hasOverlayCell_ancestor k_step ℓ
      (hasOverlayCell_parent (by simpa [add_assoc] using h))
    convert ih using 2; ext i; rw [pow_succ', ← Nat.div_div_eq_div_mul]

/-- Finite set of all active leaf cells in `mesh : OverlayMesh d N₀`. -/
def overlayLeaves {d : ℕ} {N₀ : Fin d → ℕ} (mesh : OverlayMesh d N₀) :
    Finset (OverlayCell d N₀) :=
  (Finset.univ : Finset (∀ k : Fin d, Fin (N₀ k))).biUnion fun b ↦
    (mesh.trees b).leafPaths.toFinset.image fun p ↦ ⟨b, p⟩

/-- Membership in `overlayLeaves mesh` is equivalent to `isLeafPath = true`. -/
theorem mem_overlayLeaves_iff {d : ℕ} {N₀ : Fin d → ℕ} (mesh : OverlayMesh d N₀)
    (T : OverlayCell d N₀) :
    T ∈ overlayLeaves mesh ↔ (mesh.trees T.base).isLeafPath T.path = true := by
  rw [overlayLeaves, Finset.mem_biUnion]; constructor
  · rintro ⟨b, _, hb⟩; rcases Finset.mem_image.mp hb with ⟨p, hp, rfl⟩
    exact (CellTreeD.mem_leafPaths_iff _ _).mp (List.mem_toFinset.mp hp)
  · exact fun h ↦ ⟨T.base, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨T.path, List.mem_toFinset.mpr ((CellTreeD.mem_leafPaths_iff _ _).mpr h), rfl⟩⟩

/-- Closed $d$-dimensional Cartesian box occupied by an `OverlayCell`. -/
noncomputable def overlayBox {d : ℕ} {N₀ : Fin d → ℕ} (T : OverlayCell d N₀) : Set (Fin d → ℝ) :=
  Set.univ.pi fun k ↦ Set.Icc (leftCoord T.level (T.idx k)) (rightCoord T.level (T.idx k))

/-- Membership characterization for `overlayBox`. -/
@[simp] theorem mem_overlayBox_iff {d : ℕ} {N₀ : Fin d → ℕ} {T : OverlayCell d N₀}
    {x : Fin d → ℝ} :
    x ∈ overlayBox T ↔ ∀ k : Fin d,
      leftCoord T.level (T.idx k) ≤ x k ∧ x k ≤ rightCoord T.level (T.idx k) := by
  simp [overlayBox, Pi.le_def, forall_and]

/-- Open $d$-dimensional Cartesian box (interior) occupied by an `OverlayCell`. -/
noncomputable def overlayOpenBox {d : ℕ} {N₀ : Fin d → ℕ} (T : OverlayCell d N₀) :
    Set (Fin d → ℝ) :=
  Set.univ.pi fun k ↦ Set.Ioo (leftCoord T.level (T.idx k)) (rightCoord T.level (T.idx k))

private theorem dyadic_div_eq_of_Ioo {a b A B k : ℕ} (hk : a + k = b)
    {x : ℝ} (ha : x ∈ Set.Ioo (leftCoord a A) (rightCoord a A))
    (hb : x ∈ Set.Ioo (leftCoord b B) (rightCoord b B)) : B / 2 ^ k = A := by
  have h2b : (2 : ℝ) ^ b = (2 : ℝ) ^ a * (2 : ℝ) ^ k := by rw [← hk, pow_add]
  have h2a : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hL : (A : ℝ) * (2 : ℝ) ^ k < (B : ℝ) + 1 := by
    have := ha.1.trans hb.2; rw [leftCoord_def, rightCoord_def, h2b] at this
    push_cast at this; field_simp at this ⊢; exact this
  have hR : (B : ℝ) < ((A : ℝ) + 1) * (2 : ℝ) ^ k := by
    have := hb.1.trans ha.2; rw [leftCoord_def, rightCoord_def, h2b] at this
    push_cast at this; field_simp at this ⊢; exact this
  have h1 : B / 2 ^ k < A + 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact_mod_cast hR)
  have h2 : A ≤ B / 2 ^ k :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (Nat.lt_succ_iff.mp (by exact_mod_cast hL))
  omega

private theorem dyadicPath_append_suffix (a : ℕ) : ∀ (t m : ℕ), ∃ sk : List Bool,
    sk.length = t ∧ dyadicPath (a + t) m = dyadicPath a (m / 2 ^ t) ++ sk
  | 0, m => ⟨[], rfl, by simp⟩
  | t + 1, m => by
    obtain ⟨sk, hlen, hp⟩ := dyadicPath_append_suffix a t (m / 2)
    exact ⟨sk ++ [decide (m % 2 = 1)], by simp [hlen], by
      rw [← add_assoc, dyadicPath_succ, hp, List.append_assoc, pow_succ',
        Nat.div_div_eq_div_mul]⟩

private theorem overlay_prefix_of_open_mem {d : ℕ} {N₀ : Fin d → ℕ} {mesh : OverlayMesh d N₀}
    {A B : OverlayCell d N₀} (hA : A ∈ overlayLeaves mesh) (hB : B ∈ overlayLeaves mesh)
    (hle : A.level ≤ B.level) {x : Fin d → ℝ}
    (hxA : x ∈ overlayOpenBox A) (hxB : x ∈ overlayOpenBox B) : A = B := by
  set k_diff := B.level - A.level; have hk : A.level + k_diff = B.level := Nat.add_sub_cancel' hle
  have hdiv : ∀ k : Fin d, B.idx k / 2 ^ k_diff = A.idx k := fun k ↦
    dyadic_div_eq_of_Ioo hk (hxA k (Set.mem_univ k)) (hxB k (Set.mem_univ k))
  have hbase : A.base = B.base := funext fun k ↦ Fin.ext <| by
    have ha := (A.coordCell k).idx_div; have hb := (B.coordCell k).idx_div
    rw [coordCell_level] at ha hb
    change A.idx k / 2 ^ A.level = (A.base k).val at ha
    change B.idx k / 2 ^ B.level = (B.base k).val at hb
    rw [← ha, ← hb, ← hk, pow_add, mul_comm ((2 : ℕ) ^ A.level), ← Nat.div_div_eq_div_mul, hdiv k]
  have hpref : ∃ s : List (Fin d → Bool), B.path = A.path ++ s := by
    refine ⟨B.path.drop A.path.length, List.ext_getElem (by
        simp [OverlayCell.level] at hle ⊢; omega) fun i hi1 hi2 ↦ ?_⟩
    by_cases hiA : i < A.path.length
    · rw [List.getElem_append_left hiA]; ext k
      obtain ⟨sk, _, hsp⟩ := dyadicPath_append_suffix A.level k_diff (B.idx k)
      rw [hk, hdiv k] at hsp
      have ha_p := (A.coordCell k).dyadicPath_idx; have hb_p := (B.coordCell k).dyadicPath_idx
      rw [coordCell_level] at ha_p hb_p
      change dyadicPath A.level (A.idx k) = _ at ha_p
      change dyadicPath B.level (B.idx k) = _ at hb_p
      rw [ha_p, hb_p] at hsp
      have hget := congrArg (fun l : List Bool ↦ l[i]?) hsp
      have hiB : i < B.path.length := lt_of_lt_of_le hiA (by simpa [OverlayCell.level] using hle)
      dsimp only [OverlayCell.coordCell] at hget
      rw [List.getElem?_map, List.getElem?_eq_getElem hiB,
        List.getElem?_append_left (by simp [hiA]),
        List.getElem?_map, List.getElem?_eq_getElem hiA, Option.map_some, Option.map_some,
        Option.some.injEq] at hget
      exact hget
    · rw [List.getElem_append_right (Nat.not_lt.mp hiA), List.getElem_drop]; congr 1; omega
  obtain ⟨s, hs⟩ := hpref; rw [mem_overlayLeaves_iff] at hA hB; rw [← hbase, hs] at hB
  exact OverlayCell.ext hbase (by rw [hs, CellTreeD.isLeafPath_prefix hA hB, List.append_nil])

/-- Distinct leaf cells in `overlayLeaves mesh` have disjoint open interiors. -/
theorem overlayLeaves_open_disjoint {d : ℕ} {N₀ : Fin d → ℕ} (mesh : OverlayMesh d N₀)
    {T₁ T₂ : OverlayCell d N₀} (h1 : T₁ ∈ overlayLeaves mesh) (h2 : T₂ ∈ overlayLeaves mesh)
    (hne : T₁ ≠ T₂) : Disjoint (overlayOpenBox T₁) (overlayOpenBox T₂) := by
  rw [Set.disjoint_iff_forall_ne]; rintro x hx1 _ hx2 rfl
  rcases le_total T₁.level T₂.level with hle | hle
  · exact hne (overlay_prefix_of_open_mem h1 h2 hle hx1 hx2)
  · exact hne (overlay_prefix_of_open_mem h2 h1 hle hx2 hx1).symm

/-! ### 2. True Topological Hierarchical Overlay Basis & Global Linear Independence -/

/-- Basis function identifier on a $d$-dimensional overlay mesh: vertex hats and $S$-face modes. -/
inductive OverlayBasisId (d : ℕ) (N₀ : Fin d → ℕ) (p : ℕ) : Type where
  | hat (ℓ : ℕ) (v : Fin d → ℕ) : OverlayBasisId d N₀ p
  | mode (ℓ : ℕ) (S : Finset (Fin d)) (coord : Fin d → ℕ) (deg : Fin d → ℕ) :
      OverlayBasisId d N₀ p
  deriving DecidableEq

/-- Refinement level of an `OverlayBasisId`. -/
def overlayLevel {d : ℕ} {N₀ : Fin d → ℕ} {p : ℕ} : OverlayBasisId d N₀ p → ℕ
  | .hat ℓ _ => ℓ
  | .mode ℓ _ _ _ => ℓ

/-- In-domain level-`ℓ` cells incident to vertex multi-index `v`. -/
def incidentVertexCells {d : ℕ} (N₀ : Fin d → ℕ) (ℓ : ℕ) (v : Fin d → ℕ) :
    Finset (Fin d → ℕ) :=
  Fintype.piFinset fun k ↦ (Finset.Icc (v k - 1) (v k)).filter fun jk ↦
    jk < N₀ k * 2 ^ ℓ ∧ (jk = v k ∨ (0 < v k ∧ jk + 1 = v k))

/-- Characterization of membership in `incidentVertexCells`. -/
@[simp, grind =]
theorem mem_incidentVertexCells_iff {d : ℕ} {N₀ : Fin d → ℕ} {ℓ : ℕ} {v j : Fin d → ℕ} :
    j ∈ incidentVertexCells N₀ ℓ v ↔
      ∀ k : Fin d, j k < N₀ k * 2 ^ ℓ ∧ (j k = v k ∨ (0 < v k ∧ j k + 1 = v k)) := by
  simp only [incidentVertexCells, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_Icc]
  exact forall_congr' fun k ↦ ⟨fun h ↦ h.2, fun ⟨hlt, hopt⟩ ↦ ⟨⟨by omega, by omega⟩, hlt, hopt⟩⟩

/-- In-domain level-`ℓ` cells incident to an $S$-face `(ℓ, S, coord)`. -/
def incidentModeCells {d : ℕ} (N₀ : Fin d → ℕ) (ℓ : ℕ) (S : Finset (Fin d))
    (coord : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun k ↦ if k ∈ S then {coord k}
    else (Finset.Icc (coord k - 1) (coord k)).filter fun jk ↦
      jk < N₀ k * 2 ^ ℓ ∧ (jk = coord k ∨ (0 < coord k ∧ jk + 1 = coord k))

/-- Characterization of membership in `incidentModeCells`. -/
@[simp, grind =]
theorem mem_incidentModeCells_iff {d : ℕ} {N₀ : Fin d → ℕ} {ℓ : ℕ} {S : Finset (Fin d)}
    {coord j : Fin d → ℕ} :
    j ∈ incidentModeCells N₀ ℓ S coord ↔
      (∀ k ∈ S, j k = coord k) ∧
      (∀ k ∉ S, j k < N₀ k * 2 ^ ℓ ∧ (j k = coord k ∨ (0 < coord k ∧ j k + 1 = coord k))) := by
  simp only [incidentModeCells, Fintype.mem_piFinset]
  refine ⟨fun h ↦ ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩, fun ⟨hS, hNS⟩ k ↦ ?_⟩
  · have h1 := h k; simp only [hk, ↓reduceIte, Finset.mem_singleton] at h1; exact h1
  · have h1 := h k; simp only [hk, ↓reduceIte, Finset.mem_filter, Finset.mem_Icc] at h1; exact h1.2
  · by_cases hk : k ∈ S
    · simp only [hk, ↓reduceIte, Finset.mem_singleton, hS k hk]
    · simp only [hk, ↓reduceIte, Finset.mem_filter, Finset.mem_Icc]
      obtain ⟨hlt, hopt⟩ := hNS k hk; exact ⟨⟨by omega, by omega⟩, hlt, hopt⟩

/-- Topological activation predicate for a level-`ℓ` vertex hat in `mesh`. -/
def isActiveOverlayVertex {d : ℕ} {N₀ : Fin d → ℕ} (mesh : OverlayMesh d N₀)
    (ℓ : ℕ) (v : Fin d → ℕ) : Prop :=
  (∀ k : Fin d, v k ≤ N₀ k * 2 ^ ℓ) ∧ (ℓ = 0 ∨ ∃ k : Fin d, v k % 2 = 1) ∧
    ∀ j ∈ incidentVertexCells N₀ ℓ v, hasOverlayCell mesh ℓ j = true

/-- Definitional expansion of `isActiveOverlayVertex`. -/
theorem isActiveOverlayVertex_def {d : ℕ} {N₀ : Fin d → ℕ} (mesh : OverlayMesh d N₀)
    (ℓ : ℕ) (v : Fin d → ℕ) :
    isActiveOverlayVertex mesh ℓ v ↔
      (∀ k : Fin d, v k ≤ N₀ k * 2 ^ ℓ) ∧ (ℓ = 0 ∨ ∃ k : Fin d, v k % 2 = 1) ∧
        ∀ j ∈ incidentVertexCells N₀ ℓ v, hasOverlayCell mesh ℓ j = true := by rfl

/-- Predicate asserting that every child subface of `(ℓ, S, coord)` is refined at level `ℓ + 1`. -/
def allSubfacesRefined {d : ℕ} {N₀ : Fin d → ℕ} (mesh : OverlayMesh d N₀) (ℓ : ℕ)
    (S : Finset (Fin d)) (coord : Fin d → ℕ) : Prop :=
  ∀ bits : Fin d → Bool, ∀ j ∈ incidentModeCells N₀ (ℓ + 1) S (fun k ↦
    if k ∈ S then 2 * coord k + if bits k then 1 else 0 else 2 * coord k),
    hasOverlayCell mesh (ℓ + 1) j = true

/-- Topological activation predicate for an $S$-face higher-order mode in `mesh`. -/
def isActiveOverlayMode {d : ℕ} {N₀ : Fin d → ℕ} (mesh : OverlayMesh d N₀) (p : ℕ)
    (ℓ : ℕ) (S : Finset (Fin d)) (coord deg : Fin d → ℕ) : Prop :=
  S.Nonempty ∧ (∀ k ∈ S, coord k < N₀ k * 2 ^ ℓ) ∧ (∀ k ∉ S, coord k ≤ N₀ k * 2 ^ ℓ) ∧
    (∀ k ∈ S, deg k < p - 1) ∧ (∀ k ∉ S, deg k = 0) ∧
    (∀ j ∈ incidentModeCells N₀ ℓ S coord, hasOverlayCell mesh ℓ j = true) ∧
    ¬ allSubfacesRefined mesh ℓ S coord

/-- Definitional expansion of `isActiveOverlayMode`. -/
theorem isActiveOverlayMode_def {d : ℕ} {N₀ : Fin d → ℕ} (mesh : OverlayMesh d N₀) (p : ℕ)
    (ℓ : ℕ) (S : Finset (Fin d)) (coord deg : Fin d → ℕ) :
    isActiveOverlayMode mesh p ℓ S coord deg ↔
      S.Nonempty ∧ (∀ k ∈ S, coord k < N₀ k * 2 ^ ℓ) ∧ (∀ k ∉ S, coord k ≤ N₀ k * 2 ^ ℓ) ∧
        (∀ k ∈ S, deg k < p - 1) ∧ (∀ k ∉ S, deg k = 0) ∧
        (∀ j ∈ incidentModeCells N₀ ℓ S coord, hasOverlayCell mesh ℓ j = true) ∧
        ¬ allSubfacesRefined mesh ℓ S coord := by rfl

/-- Combined activation predicate for an `OverlayBasisId` in `mesh` of polynomial degree `p`. -/
def isActiveOverlayBasis {d : ℕ} {N₀ : Fin d → ℕ} (mesh : OverlayMesh d N₀) (p : ℕ) :
    OverlayBasisId d N₀ p → Prop
  | .hat ℓ v => isActiveOverlayVertex mesh ℓ v
  | .mode ℓ S coord deg => isActiveOverlayMode mesh p ℓ S coord deg

/-- Activation of a vertex hat equals `isActiveOverlayVertex`. -/
@[simp] theorem isActiveOverlayBasis_hat {d : ℕ} {N₀ : Fin d → ℕ} (mesh : OverlayMesh d N₀)
    (p ℓ : ℕ) (v : Fin d → ℕ) :
    isActiveOverlayBasis mesh p (.hat ℓ v) ↔ isActiveOverlayVertex mesh ℓ v := by rfl

/-- Activation of an $S$-face mode equals `isActiveOverlayMode`. -/
@[simp] theorem isActiveOverlayBasis_mode {d : ℕ} {N₀ : Fin d → ℕ} (mesh : OverlayMesh d N₀)
    (p ℓ : ℕ) (S : Finset (Fin d)) (coord deg : Fin d → ℕ) :
    isActiveOverlayBasis mesh p (.mode ℓ S coord deg) ↔
      isActiveOverlayMode mesh p ℓ S coord deg := by rfl

/-- Subtype of active hierarchical overlay basis identifiers in `mesh` at order `p`. -/
abbrev ActiveOverlayBasis {d : ℕ} {N₀ : Fin d → ℕ} (mesh : OverlayMesh d N₀) (p : ℕ) : Type :=
  {Φ : OverlayBasisId d N₀ p // isActiveOverlayBasis mesh p Φ}

private theorem continuous_finset_prod' {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    rw [show (fun x ↦ ∏ j ∈ insert i s, f j x) = fun x ↦ f i x * ∏ j ∈ s, f j x from
      funext fun x ↦ Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Evaluation of a hierarchical $d$-dimensional overlay basis function on `Fin d → ℝ`. -/
noncomputable def overlayBasis {d : ℕ} {N₀ : Fin d → ℕ} {p : ℕ} :
    OverlayBasisId d N₀ p → (Fin d → ℝ) → ℝ
  | .hat ℓ v => fun x ↦ ∏ k : Fin d, hatBasis1D ℓ (v k) (x k)
  | .mode ℓ S coord deg => fun x ↦
      ∏ k : Fin d, if k ∈ S then bubble1D ℓ (coord k) (deg k) (x k)
        else hatBasis1D ℓ (coord k) (x k)

/-- Evaluation formula for a vertex hat basis function. -/
@[simp] theorem overlayBasis_hat {d : ℕ} {N₀ : Fin d → ℕ} {p ℓ : ℕ} (v : Fin d → ℕ)
    (x : Fin d → ℝ) :
    overlayBasis (N₀ := N₀) (p := p) (.hat ℓ v) x =
      ∏ k : Fin d, hatBasis1D ℓ (v k) (x k) := by rfl

/-- Evaluation formula for an $S$-face higher-order mode basis function. -/
@[simp] theorem overlayBasis_mode {d : ℕ} {N₀ : Fin d → ℕ} {p ℓ : ℕ} (S : Finset (Fin d))
    (coord deg : Fin d → ℕ) (x : Fin d → ℝ) :
    overlayBasis (N₀ := N₀) (p := p) (.mode ℓ S coord deg) x =
      ∏ k : Fin d, if k ∈ S then bubble1D ℓ (coord k) (deg k) (x k)
        else hatBasis1D ℓ (coord k) (x k) := by rfl

/-- Every hierarchical overlay basis function is globally continuous on `Fin d → ℝ`. -/
theorem continuous_overlayBasis {d : ℕ} {N₀ : Fin d → ℕ} {p : ℕ} (Φ : OverlayBasisId d N₀ p) :
    Continuous (overlayBasis Φ) := by
  cases Φ with
  | hat ℓ v =>
    exact continuous_finset_prod' Finset.univ fun k _ ↦
      (continuous_hatBasis1D ℓ (v k)).comp (continuous_apply k)
  | mode ℓ S coord deg =>
    refine continuous_finset_prod' Finset.univ fun k _ ↦ ?_
    split_ifs
    · exact (continuous_bubble1D ℓ (coord k) (deg k)).comp (continuous_apply k)
    · exact (continuous_hatBasis1D ℓ (coord k)).comp (continuous_apply k)

private theorem exists_incident_hat_cell_1D {M ℓ r jm v : ℕ} (hle : ℓ + 1 ≤ r)
    (hj_lt : jm < M * 2 ^ (ℓ + 1)) {t : ℝ}
    (ht_dom : leftCoord (ℓ + 1) jm ≤ t ∧ t ≤ rightCoord (ℓ + 1) jm)
    (ht_nz : hatBasis1D r v t ≠ 0) :
    ∃ jk : ℕ, jk < M * 2 ^ r ∧ (jk = v ∨ (0 < v ∧ jk + 1 = v)) ∧ jk / 2 ^ (r - (ℓ + 1)) = jm := by
  rw [hatBasis1D_def] at ht_nz
  obtain ⟨hlo, hhi⟩ := abs_lt.mp (hat1D_ne_zero_iff.mp ht_nz)
  set s := r - (ℓ + 1); have hrs : ℓ + 1 + s = r := Nat.add_sub_cancel' hle
  have hpow : (2 : ℝ) ^ r = (2 : ℝ) ^ (ℓ + 1) * (2 : ℝ) ^ s := by rw [← hrs, pow_add]
  have h2l : (0 : ℝ) < (2 : ℝ) ^ (ℓ + 1) := by positivity
  have h2s : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hxlo : (jm : ℝ) * (2 : ℝ) ^ s ≤ (2 : ℝ) ^ r * t := by
    have := (div_le_iff₀ h2l).mp (leftCoord_def (ℓ + 1) jm ▸ ht_dom.1); rw [hpow]; nlinarith
  have hxhi : (2 : ℝ) ^ r * t ≤ ((jm : ℝ) + 1) * (2 : ℝ) ^ s := by
    have := (le_div_iff₀ h2l).mp (rightCoord_def (ℓ + 1) jm ▸ ht_dom.2)
    rw [hpow]; push_cast at this ⊢; nlinarith
  have hv_lo : jm * 2 ^ s ≤ v := by
    have h1 : ((jm * 2 ^ s : ℕ) : ℝ) < ((v + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h2 : jm * 2 ^ s < v + 1 := by exact_mod_cast h1
    omega
  have hv_hi : v ≤ (jm + 1) * 2 ^ s := by
    have h1 : (v : ℝ) < (((jm + 1) * 2 ^ s + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h2 : v < (jm + 1) * 2 ^ s + 1 := by exact_mod_cast h1
    omega
  have hpowN : M * 2 ^ r = (M * 2 ^ (ℓ + 1)) * 2 ^ s := by rw [← hrs, pow_add, mul_assoc]
  have h1le : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  rcases lt_or_eq_of_le hv_hi with hlt | heq
  · refine ⟨v, by nlinarith, Or.inl rfl, ?_⟩
    have hlt' : v / 2 ^ s < jm + 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt)
    have hle' : jm ≤ v / 2 ^ s := (Nat.le_div_iff_mul_le (by positivity)).mpr hv_lo; omega
  · have hpos : 0 < v := by rw [heq]; positivity
    have hlt_mr : v < M * 2 ^ r + 1 := by rw [heq, hpowN]; nlinarith [hj_lt, h1le]
    refine ⟨v - 1, by omega, Or.inr ⟨hpos, by omega⟩, ?_⟩
    have hrem : v - 1 = 2 ^ s * jm + (2 ^ s - 1) := by rw [heq, add_mul, one_mul, mul_comm]; omega
    rw [hrem, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (by omega), add_zero]

private theorem overlayBasis_eq_zero_on_missing_subface {d : ℕ} {N₀ : Fin d → ℕ}
    {mesh : OverlayMesh d N₀} {p ℓ : ℕ} {S : Finset (Fin d)} {subC j_miss : Fin d → ℕ}
    (hj_sub : ∀ k ∈ S, j_miss k = subC k)
    (hj_ns : ∀ k ∉ S, j_miss k < N₀ k * 2 ^ (ℓ + 1) ∧
      (j_miss k = subC k ∨ (0 < subC k ∧ j_miss k + 1 = subC k)))
    (hsub_lt : ∀ k ∈ S, subC k < N₀ k * 2 ^ (ℓ + 1))
    (hmiss : hasOverlayCell mesh (ℓ + 1) j_miss = false)
    {x : Fin d → ℝ} (hxS : ∀ k ∈ S, x k ∈ Set.Ioo (leftCoord (ℓ + 1) (subC k))
      (rightCoord (ℓ + 1) (subC k)))
    (hxNS : ∀ k ∉ S, x k = leftCoord (ℓ + 1) (subC k))
    (Φ : ActiveOverlayBasis mesh p) (hlev : ℓ + 1 ≤ overlayLevel Φ.1) :
    overlayBasis Φ.1 x = 0 := by
  have hj_lt : ∀ k, j_miss k < N₀ k * 2 ^ (ℓ + 1) := fun k ↦
    if hk : k ∈ S then (hj_sub k hk) ▸ hsub_lt k hk else (hj_ns k hk).1
  have hx_dom : ∀ k, leftCoord (ℓ + 1) (j_miss k) ≤ x k ∧
      x k ≤ rightCoord (ℓ + 1) (j_miss k) := fun k ↦ by
    by_cases hk : k ∈ S
    · rw [hj_sub k hk]; exact ⟨(hxS k hk).1.le, (hxS k hk).2.le⟩
    · rw [hxNS k hk]; rcases (hj_ns k hk).2 with heq | ⟨_, hsucc⟩
      · rw [heq]; exact ⟨le_rfl, (leftCoord_lt_rightCoord _ _).le⟩
      · rw [← hsucc, ← rightCoord_eq_leftCoord_succ]
        exact ⟨(leftCoord_lt_rightCoord _ _).le, le_rfl⟩
  by_contra hnz
  rcases hΦ : Φ.1 with ⟨r, v⟩ | ⟨r, S', coord', deg'⟩
  · have hr : ℓ + 1 ≤ r := by simpa [overlayLevel, hΦ] using hlev
    have hact : isActiveOverlayVertex mesh r v := by simpa [isActiveOverlayBasis, hΦ] using Φ.2
    have h1d : ∀ k, ∃ jk : ℕ, jk < N₀ k * 2 ^ r ∧ (jk = v k ∨ (0 < v k ∧ jk + 1 = v k)) ∧
        jk / 2 ^ (r - (ℓ + 1)) = j_miss k := fun k ↦
      exists_incident_hat_cell_1D hr (hj_lt k) (hx_dom k) fun h0 ↦
        hnz (by rw [hΦ]; exact Finset.prod_eq_zero (Finset.mem_univ k) h0)
    choose j' hj' using h1d
    have hanc := hasOverlayCell_ancestor (r - (ℓ + 1)) (ℓ + 1)
      (by rw [Nat.add_sub_cancel' hr]
          exact hact.2.2 j' (mem_incidentVertexCells_iff.mpr fun k ↦ ⟨(hj' k).1, (hj' k).2.1⟩))
    rw [show (fun i ↦ j' i / 2 ^ (r - (ℓ + 1))) = j_miss from funext fun k ↦ (hj' k).2.2,
      hmiss] at hanc; contradiction
  · have hr : ℓ + 1 ≤ r := by simpa [overlayLevel, hΦ] using hlev
    have hact : isActiveOverlayMode mesh p r S' coord' deg' := by
      simpa [isActiveOverlayBasis, hΦ] using Φ.2
    have hfac_nz : ∀ k, (if k ∈ S' then bubble1D r (coord' k) (deg' k) (x k)
        else hatBasis1D r (coord' k) (x k)) ≠ 0 := fun k h0 ↦
      hnz (by rw [hΦ]; exact Finset.prod_eq_zero (Finset.mem_univ k) h0)
    set s := r - (ℓ + 1); have hrs : ℓ + 1 + s = r := Nat.add_sub_cancel' hr
    have hS'_sub : S' ⊆ S := fun k hkS' ↦ by
      by_contra hkNS; have hfac := hfac_nz k; simp only [hkS', ↓reduceIte] at hfac
      apply hfac; apply bubble1D_eq_zero_of_not_mem_Ioo; rintro ⟨h1, h2⟩
      simp only [hxNS k hkNS, leftCoord_def, rightCoord_def] at h1 h2
      have hpow : (2 : ℝ) ^ r = (2 : ℝ) ^ (ℓ + 1) * (2 : ℝ) ^ s := by rw [← hrs, pow_add]
      rw [hpow] at h1 h2
      have h2l : (0 : ℝ) < (2 : ℝ) ^ (ℓ + 1) := by positivity
      have h2s : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
      field_simp at h1 h2
      have h1' : coord' k < 2 ^ s * subC k := by exact_mod_cast h1
      have h2' : 2 ^ s * subC k < coord' k + 1 := by exact_mod_cast h2
      omega
    have hj_S' : ∀ k ∈ S', coord' k / 2 ^ s = j_miss k := fun k hkS' ↦ by
      have hkS := hS'_sub hkS'; rw [hj_sub k hkS]
      have hfac := hfac_nz k; simp only [hkS', ↓reduceIte] at hfac
      have hxI : x k ∈ Set.Ioo (leftCoord r (coord' k)) (rightCoord r (coord' k)) := by
        by_contra hnot; exact hfac (bubble1D_eq_zero_of_not_mem_Ioo hnot)
      exact dyadic_div_eq_of_Ioo hrs (hxS k hkS) hxI
    have h1d : ∀ k, ∃ jk : ℕ, (k ∈ S' → jk = coord' k) ∧
        (k ∉ S' → jk < N₀ k * 2 ^ r ∧ (jk = coord' k ∨ (0 < coord' k ∧ jk + 1 = coord' k))) ∧
        jk / 2 ^ s = j_miss k := fun k ↦ by
      by_cases hk : k ∈ S'
      · exact ⟨coord' k, fun _ ↦ rfl, fun h ↦ absurd hk h, hj_S' k hk⟩
      · have hfac := hfac_nz k; simp only [hk, ↓reduceIte] at hfac
        obtain ⟨jk, h1, h2, h3⟩ := exists_incident_hat_cell_1D hr (hj_lt k) (hx_dom k) hfac
        exact ⟨jk, fun h ↦ absurd h hk, fun _ ↦ ⟨h1, h2⟩, h3⟩
    choose j' hj' using h1d
    have hanc := hasOverlayCell_ancestor s (ℓ + 1) (hrs.symm ▸ hact.2.2.2.2.2.1 j'
      (mem_incidentModeCells_iff.mpr ⟨fun k hk ↦ (hj' k).1 hk, fun k hk ↦ (hj' k).2.1 hk⟩))
    rw [show (fun i ↦ j' i / 2 ^ s) = j_miss from funext fun k ↦ (hj' k).2.2, hmiss] at hanc
    contradiction

/-- Global linear independence of all active overlay basis functions on `∏_k [0, N₀ k]` for ALL
dimensions `d`, polynomial orders `p`, and locally refined meshes `OverlayMesh d N₀`. -/
theorem linearIndependent_overlayBasis {d : ℕ} {N₀ : Fin d → ℕ} (mesh : OverlayMesh d N₀) (p : ℕ) :
    LinearIndependent ℝ (fun Φ : ActiveOverlayBasis mesh p ↦
      Set.domRestrict (Set.univ.pi fun k : Fin d ↦ Set.Icc (0 : ℝ) (N₀ k : ℝ))
        (overlayBasis Φ.1)) := by
  classical
  rw [linearIndependent_iff']; intro s g hg
  set snz := s.filter fun Φ ↦ g Φ ≠ 0; by_contra hne; push Not at hne
  obtain ⟨Φ_init, hΦ_s, hg_init⟩ := hne
  have hsnz : snz.Nonempty := ⟨Φ_init, Finset.mem_filter.mpr ⟨hΦ_s, hg_init⟩⟩
  obtain ⟨Φ_min, hΦ_min, hmin⟩ := Finset.exists_min_image snz (fun Φ ↦ overlayLevel Φ.1) hsnz
  set r_min := overlayLevel Φ_min.1
  set snz_min := snz.filter fun Φ ↦ overlayLevel Φ.1 = r_min
  have heval_nz : ∀ x ∈ Set.univ.pi (fun k : Fin d ↦ Set.Icc (0 : ℝ) (N₀ k : ℝ)),
      ∑ Φ ∈ snz, g Φ * overlayBasis Φ.1 x = 0 := fun x hx ↦ by
    have hx0 := congr_fun hg ⟨x, hx⟩
    simp only [Finset.sum_apply, Pi.smul_apply, Set.domRestrict_apply, smul_eq_mul, Pi.zero_apply]
      at hx0
    rw [← hx0, Finset.sum_filter]; exact Finset.sum_congr rfl fun Φ _ ↦ by split_ifs <;> simp_all
  let isMode : OverlayBasisId d N₀ p → Bool | .hat _ _ => false | .mode _ _ _ _ => true
  let modeDim : OverlayBasisId d N₀ p → ℕ | .hat _ _ => 0 | .mode _ S _ _ => S.card
  by_cases hmodes : (snz_min.filter fun Φ ↦ isMode Φ.1).Nonempty
  · obtain ⟨Φ₀, hΦ₀_mem, hdim_min⟩ :=
      Finset.exists_min_image (snz_min.filter fun Φ ↦ isMode Φ.1) (fun Φ ↦ modeDim Φ.1) hmodes
    have hΦ₀_snz := (Finset.mem_filter.mp (Finset.mem_filter.mp hΦ₀_mem).1).1
    have hΦ₀_lev := (Finset.mem_filter.mp (Finset.mem_filter.mp hΦ₀_mem).1).2
    rcases hΦ₀ : Φ₀.1 with ⟨_, _⟩ | ⟨r₀, S, coord, deg₀⟩
    · simp [isMode, hΦ₀] at hΦ₀_mem
    · have hr₀_eq : r₀ = r_min := by simpa [overlayLevel, hΦ₀] using hΦ₀_lev
      have hact0 : isActiveOverlayMode mesh p r₀ S coord deg₀ := by
        simpa [isActiveOverlayBasis, hΦ₀] using Φ₀.2
      obtain ⟨hS, hS_lt, hNS_le, hdeg_lt, hdeg0, _, hnot_sub⟩ := hact0
      rw [allSubfacesRefined] at hnot_sub; push Not at hnot_sub
      obtain ⟨bits, j_miss, hj_miss, hj_false⟩ := hnot_sub
      let subC : Fin d → ℕ := fun k ↦
        if k ∈ S then 2 * coord k + if bits k then 1 else 0 else 2 * coord k
      have hsub_lt : ∀ k ∈ S, subC k < N₀ k * 2 ^ (r₀ + 1) := fun k hk ↦ by
        have hlt := hS_lt k hk
        simp only [subC, hk, ↓reduceIte, pow_succ]
        rw [← mul_assoc]; cases bits k <;> simp <;> omega
      have ha_le : ∀ k ∈ S, leftCoord r₀ (coord k) ≤ leftCoord (r₀ + 1) (subC k) := fun k hk ↦ by
        simp only [subC, hk, ↓reduceIte]; rw [← leftCoord_mul_pow r₀ 1 (coord k)]
        rw [leftCoord_def, leftCoord_def]; gcongr; cases bits k <;> omega
      have hb_le : ∀ k ∈ S, rightCoord (r₀ + 1) (subC k) ≤ rightCoord r₀ (coord k) := fun k hk ↦ by
        simp only [subC, hk, ↓reduceIte]; rw [rightCoord_def, rightCoord_def, pow_succ]
        have h2r : (0 : ℝ) < (2 : ℝ) ^ r₀ := by positivity
        rw [div_le_div_iff₀ (by positivity) h2r]; push_cast; cases bits k <;> simp <;> linarith
      obtain ⟨k₀, hk₀⟩ := hS
      let eS : Fin S.card ≃ ↥S := S.equivFin.symm
      let F : ∀ i : Fin S.card, Fin (p + 1) →
          (Set.Ioo (leftCoord (r₀ + 1) (subC (eS i).1))
            (rightCoord (r₀ + 1) (subC (eS i).1)) → ℝ) :=
        fun i j y ↦ if j.val = 0 then (1 : ℝ) else if j.val = 1 then y.1
          else bubble1D r₀ (coord (eS i).1) (j.val - 2) y.1
      have hF_li : ∀ i : Fin S.card, LinearIndependent ℝ (F i) := fun i ↦ by
        have hp1 : p - 1 + 2 = p + 1 := by have := hdeg_lt k₀ hk₀; omega
        have h := hat_bubble_1d_linearIndependent r₀ (coord (eS i).1) (p - 1)
          (ha_le _ (eS i).2) (leftCoord_lt_rightCoord _ _) (hb_le _ (eS i).2)
        exact h.comp (Fin.cast hp1.symm) fun a b hab ↦ Fin.ext (by simpa using congrArg Fin.val hab)
      have hprod_li := linearIndependent_prod_fin F hF_li
      let pt : (∀ i : Fin S.card, Set.Ioo (leftCoord (r₀ + 1) (subC (eS i).1))
          (rightCoord (r₀ + 1) (subC (eS i).1))) → Fin d → ℝ :=
        fun y k ↦ if hk : k ∈ S then (y (eS.symm ⟨k, hk⟩)).1 else leftCoord (r₀ + 1) (subC k)
      have hpt_dom : ∀ y, pt y ∈ Set.univ.pi (fun k : Fin d ↦ Set.Icc (0 : ℝ) (N₀ k : ℝ)) := by
        intro y k _; by_cases hk : k ∈ S
        · simp only [pt, hk, ↓reduceDIte]
          have hy := (y (eS.symm ⟨k, hk⟩)).2
          have hek : (eS (eS.symm ⟨k, hk⟩)).1 = k := congrArg Subtype.val (eS.apply_symm_apply _)
          have hy1 : leftCoord (r₀ + 1) (subC k) < (y (eS.symm ⟨k, hk⟩)).1 := by
            simpa [hek] using hy.1
          have hy2 : (y (eS.symm ⟨k, hk⟩)).1 < rightCoord (r₀ + 1) (subC k) := by
            simpa [hek] using hy.2
          have h0 : (0 : ℝ) ≤ leftCoord (r₀ + 1) (subC k) := by rw [leftCoord_def]; positivity
          have hN : rightCoord (r₀ + 1) (subC k) ≤ N₀ k := by
            rw [rightCoord_def, div_le_iff₀ (by positivity)]
            exact_mod_cast (Nat.succ_le_of_lt (hsub_lt k hk))
          exact ⟨h0.trans hy1.le, hy2.le.trans hN⟩
        · simp only [pt, hk, ↓reduceDIte, subC, ↓reduceIte, leftCoord_def, Set.mem_Icc]
          refine ⟨by positivity, ?_⟩
          rw [div_le_iff₀ (by positivity)]
          exact_mod_cast (by have := hNS_le k hk; rw [pow_succ]; nlinarith)
      have hpt_sub : ∀ y, (∀ k ∈ S, pt y k ∈ Set.Ioo (leftCoord (r₀ + 1) (subC k))
          (rightCoord (r₀ + 1) (subC k))) ∧
          (∀ k ∉ S, pt y k = leftCoord (r₀ + 1) (subC k)) := fun y ↦
        ⟨fun k hk ↦ by simpa [pt, hk] using (y (eS.symm ⟨k, hk⟩)).2, fun k hk ↦ by simp [pt, hk]⟩
      have hpt_ns_eq : ∀ y, ∀ k ∉ S, pt y k = leftCoord r₀ (coord k) := fun y k hk ↦ by
        simp only [pt, hk, ↓reduceDIte, subC, leftCoord_def, pow_succ]; push_cast; ring
      choose hat_c₀ hat_c₁ hhat_aff using fun v k ↦ hatBasis1D_on_dyadicCell r₀ v k
      let coeff_Φ : ActiveOverlayBasis mesh p → (Fin S.card → Fin (p + 1)) → ℝ :=
        fun Φ idx ↦ if overlayLevel Φ.1 ≠ r₀ then 0 else match Φ.1 with
          | .hat _ v =>
            (∏ k : Fin d, if k ∈ S then 1 else hatBasis1D r₀ (v k) (leftCoord r₀ (coord k))) *
            ∏ i : Fin S.card, if (idx i).val = 0 then hat_c₀ (v (eS i).1) (coord (eS i).1)
              else if (idx i).val = 1 then hat_c₁ (v (eS i).1) (coord (eS i).1) else 0
          | .mode _ S' coord' deg' =>
            if S' = S ∧ coord' = coord ∧ ∀ i, (idx i).val = deg' (eS i).1 + 2 then 1 else 0
      have hΦ_exp : ∀ Φ ∈ snz, ∀ y, overlayBasis Φ.1 (pt y) =
          ∑ idx : (Fin S.card → Fin (p + 1)), coeff_Φ Φ idx *
            ∏ i : Fin S.card, F i (idx i) (y i) := fun Φ hΦ y ↦ by
        by_cases hr : overlayLevel Φ.1 = r₀
        · rcases hΨ : Φ.1 with ⟨r', v⟩ | ⟨r', S', coord', deg'⟩
          · have hr' : r' = r₀ := by simpa [overlayLevel, hΨ] using hr
            subst r'
            let w : Fin S.card → Fin (p + 1) → ℝ := fun i j ↦
              if j.val = 0 then hat_c₀ (v (eS i).1) (coord (eS i).1)
              else if j.val = 1 then hat_c₁ (v (eS i).1) (coord (eS i).1) else 0
            have h1d_sum : ∀ i : Fin S.card, hatBasis1D r₀ (v (eS i).1) (pt y (eS i).1) =
                ∑ j : Fin (p + 1), w i j * F i j (y i) := fun i ↦ by
              have hyi := (hpt_sub y).1 (eS i).1 (eS i).2
              have heq := hhat_aff (v (eS i).1) (coord (eS i).1) (pt y (eS i).1)
                ⟨(ha_le _ (eS i).2).trans hyi.1.le, hyi.2.le.trans (hb_le _ (eS i).2)⟩
              have h1lt : 1 < p + 1 := by have := hdeg_lt k₀ hk₀; omega
              have hsum2 : ∑ j : Fin (p + 1), w i j * F i j (y i) =
                  w i 0 * F i 0 (y i) + w i ⟨1, h1lt⟩ * F i ⟨1, h1lt⟩ (y i) := by
                let pair : Finset (Fin (p + 1)) := {0, ⟨1, h1lt⟩}
                rw [← Finset.sum_subset (Finset.subset_univ pair)]
                · rw [Finset.sum_pair (fun h ↦ by have := congrArg Fin.val h; simp at this)]
                · intro j _ hj; simp only [pair, Finset.mem_insert, Finset.mem_singleton,
                    not_or] at hj
                  have h1 : j.val ≠ 1 := fun h ↦ hj.2 (Fin.ext h); simp [w, hj.1, h1]
              have hpti : pt y (eS i).1 = (y i).1 := by
                simp only [pt, (eS i).2, ↓reduceDIte]
                exact congrArg (fun j ↦ (y j).1) (eS.symm_apply_apply i)
              rw [hsum2, heq, hpti]; simp [w, F]
            have hsplit_d : ∀ f : Fin d → ℝ, ∏ k : Fin d, f k =
                (∏ k ∈ S, f k) * ∏ k ∈ Finset.univ \ S, f k := fun f ↦
              (Finset.prod_sdiff (Finset.subset_univ S)).symm.trans (mul_comm _ _)
            rw [overlayBasis]; dsimp only; rw [hsplit_d]
            have hNS : (∏ k ∈ Finset.univ \ S, hatBasis1D r₀ (v k) (pt y k)) =
                ∏ k : Fin d, if k ∈ S then 1 else hatBasis1D r₀ (v k) (leftCoord r₀ (coord k)) := by
              rw [hsplit_d fun k ↦
                if k ∈ S then 1 else hatBasis1D r₀ (v k) (leftCoord r₀ (coord k))]
              have hS1 : (∏ k ∈ S, if k ∈ S then (1 : ℝ)
                  else hatBasis1D r₀ (v k) (leftCoord r₀ (coord k))) = 1 :=
                Finset.prod_eq_one fun k hk ↦ ite_eq_left hk
              rw [hS1, one_mul]
              exact Finset.prod_congr rfl fun k hk ↦ by
                have hkNS := (Finset.mem_sdiff.mp hk).2; simp [hkNS, hpt_ns_eq y k hkNS]
            have hS_prod : (∏ k ∈ S, hatBasis1D r₀ (v k) (pt y k)) =
                ∏ i : Fin S.card, ∑ j : Fin (p + 1), w i j * F i j (y i) := by
              rw [← Finset.prod_coe_sort S]
              exact (Fintype.prod_equiv eS _ _ fun i ↦ (h1d_sum i).symm).symm
            rw [hNS, hS_prod, mul_comm _ (∏ i, _), Fintype.prod_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun idx _ ↦ by
              simp only [coeff_Φ, hΨ, overlayLevel, ne_eq, not_true_eq_false, ↓reduceIte,
                Finset.prod_mul_distrib, mul_assoc, w]
          · have hr' : r' = r₀ := by simpa [overlayLevel, hΨ] using hr
            subst r'
            have hactΨ : isActiveOverlayMode mesh p r₀ S' coord' deg' := by
              simpa [isActiveOverlayBasis, hΨ] using Φ.2
            by_cases hSC : S' = S ∧ coord' = coord
            · obtain ⟨hS', hC'⟩ := hSC; subst S' coord'
              let idxΨ : Fin S.card → Fin (p + 1) :=
                fun i ↦ ⟨deg' (eS i).1 + 2, by have := hactΨ.2.2.2.1 (eS i).1 (eS i).2; omega⟩
              rw [Finset.sum_eq_single idxΨ]
              · have hc1 : coeff_Φ Φ idxΨ = 1 := by simp [coeff_Φ, hΨ, overlayLevel, idxΨ]
                rw [hc1, one_mul, overlayBasis]; dsimp only
                rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
                have hNS : ∏ k ∈ Finset.univ \ S, (if k ∈ S then
                    bubble1D r₀ (coord k) (deg' k) (pt y k)
                    else hatBasis1D r₀ (coord k) (pt y k)) = 1 := Finset.prod_eq_one fun k hk ↦ by
                  have hkNS := (Finset.mem_sdiff.mp hk).2
                  have h2r : (2 : ℝ) ^ r₀ ≠ 0 := by positivity
                  simp [hkNS, hpt_ns_eq y k hkNS, hatBasis1D_def, leftCoord_def,
                    mul_div_cancel₀ _ h2r]
                rw [hNS, mul_one, ← Finset.prod_coe_sort S]
                refine (Fintype.prod_equiv eS _ _ fun i ↦ ?_).symm
                have hpti : pt y (eS i).1 = (y i).1 := by
                  simp only [pt, (eS i).2, ↓reduceDIte]
                  exact congrArg (fun j ↦ (y j).1) (eS.symm_apply_apply i)
                simp [F, idxΨ, (eS i).2, hpti]
              · intro idx _ hne
                have hno : ¬ (∀ i, (idx i).val = deg' (eS i).1 + 2) :=
                  fun h ↦ hne (funext fun i ↦ Fin.ext (h i))
                simp [coeff_Φ, hΨ, overlayLevel, hno]
              · intro h; exact absurd (Finset.mem_univ idxΨ) h
            · have hzero : overlayBasis (OverlayBasisId.mode (N₀ := N₀) (p := p)
                  r₀ S' coord' deg') (pt y) = 0 := by
                by_cases hS_eq : S' = S
                · subst S'
                  obtain ⟨k, hk⟩ : ∃ k, coord' k ≠ coord k := by
                    by_contra h; push Not at h; exact hSC ⟨rfl, funext h⟩
                  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
                  by_cases hkS : k ∈ S
                  · simp only [hkS, ↓reduceIte]; apply bubble1D_eq_zero_of_not_mem_Ioo
                    rintro ⟨h1, h2⟩; have hyk := (hpt_sub y).1 k hkS
                    have hsubI : pt y k ∈ Set.Ioo (leftCoord r₀ (coord k))
                        (rightCoord r₀ (coord k)) :=
                      ⟨lt_of_le_of_lt (ha_le k hkS) hyk.1, lt_of_lt_of_le hyk.2 (hb_le k hkS)⟩
                    have hdeq := dyadic_div_eq_of_Ioo (a := r₀) (b := r₀) (k := 0)
                      rfl hsubI ⟨h1, h2⟩
                    exact hk (by simpa using hdeq)
                  · simp only [hkS, ↓reduceIte, hpt_ns_eq y k hkS, hatBasis1D_def, leftCoord_def]
                    apply hat1D_eq_zero_of_one_le_abs
                    have h2r : (2 : ℝ) ^ r₀ ≠ 0 := by positivity
                    rw [mul_div_cancel₀ _ h2r]
                    have hne : coord k ≠ coord' k := fun h ↦ hk h.symm
                    rcases lt_or_gt_of_ne hne with hlt | hgt
                    · have h1 : (coord k : ℝ) + 1 ≤ (coord' k : ℝ) := by exact_mod_cast hlt
                      rw [abs_of_neg (by linarith)]; linarith
                    · have h1 : (coord' k : ℝ) + 1 ≤ (coord k : ℝ) := by exact_mod_cast hgt
                      rw [abs_of_pos (by linarith)]; linarith
                · have hnot_sub : ¬ (S' ⊆ S) := fun hsub ↦ by
                    have hle_c := hdim_min Φ (Finset.mem_filter.mpr
                      ⟨Finset.mem_filter.mpr ⟨hΦ, hr.trans hr₀_eq⟩, by simp [isMode, hΨ]⟩)
                    simp only [modeDim, hΨ, hΦ₀] at hle_c
                    exact hS_eq (Finset.eq_of_subset_of_card_le hsub hle_c)
                  obtain ⟨k, hkS', hkNS⟩ := Finset.not_subset.mp hnot_sub
                  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
                  simp only [hkS', ↓reduceIte]; apply bubble1D_eq_zero_of_not_mem_Ioo
                  rintro ⟨h1, h2⟩
                  simp only [hpt_ns_eq y k hkNS, leftCoord_def, rightCoord_def] at h1 h2
                  have h2r : (0 : ℝ) < (2 : ℝ) ^ r₀ := by positivity
                  rw [div_lt_div_iff_of_pos_right h2r] at h1 h2
                  have h1n : coord' k < coord k := by exact_mod_cast h1
                  have h2n : coord k < coord' k + 1 := by exact_mod_cast h2
                  omega
              rw [hzero]; symm
              exact Finset.sum_eq_zero fun idx _ ↦ by
                have hno : ¬ (S' = S ∧ coord' = coord ∧
                    ∀ i, (idx i).val = deg' (eS i).1 + 2) := fun h ↦ hSC ⟨h.1, h.2.1⟩
                simp [coeff_Φ, hΨ, overlayLevel, hno]
        · have hgt : r₀ + 1 ≤ overlayLevel Φ.1 := by have := hmin Φ hΦ; rw [← hr₀_eq] at this; omega
          rw [overlayBasis_eq_zero_on_missing_subface (mem_incidentModeCells_iff.mp hj_miss).1
            (mem_incidentModeCells_iff.mp hj_miss).2 hsub_lt (Bool.eq_false_iff.mpr hj_false)
            (hpt_sub y).1 (hpt_sub y).2 Φ hgt]
          symm; exact Finset.sum_eq_zero fun idx _ ↦ by simp [coeff_Φ, hr]
      have hsum_zero : ∑ idx : (Fin S.card → Fin (p + 1)), (∑ Φ ∈ snz, g Φ * coeff_Φ Φ idx) •
          (fun y : (i : Fin S.card) → Set.Ioo (leftCoord (r₀ + 1) (subC (eS i).1))
              (rightCoord (r₀ + 1) (subC (eS i).1)) ↦
            ∏ i : Fin S.card, F i (idx i) (y i)) = 0 := by
        ext y; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        calc ∑ idx, (∑ Φ ∈ snz, g Φ * coeff_Φ Φ idx) * ∏ i, F i (idx i) (y i)
            = ∑ Φ ∈ snz, g Φ * ∑ idx, coeff_Φ Φ idx * ∏ i, F i (idx i) (y i) := by
                simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun Φ _ ↦ Finset.sum_congr rfl fun idx _ ↦ by ring
          _ = ∑ Φ ∈ snz, g Φ * overlayBasis Φ.1 (pt y) :=
                Finset.sum_congr rfl fun Φ hΦ ↦ by rw [hΦ_exp Φ hΦ y]
          _ = 0 := heval_nz (pt y) (hpt_dom y)
      let idx₀ : Fin S.card → Fin (p + 1) :=
        fun i ↦ ⟨deg₀ (eS i).1 + 2, by have := hdeg_lt (eS i).1 (eS i).2; omega⟩
      have hidx₀ := (Fintype.linearIndependent_iff).mp hprod_li _ hsum_zero idx₀
      have hterm : ∀ Φ ∈ snz, g Φ * coeff_Φ Φ idx₀ = if Φ = Φ₀ then g Φ₀ else 0 := fun Φ _ ↦ by
        split_ifs with heq
        · subst heq; simp [coeff_Φ, hΦ₀, overlayLevel, idx₀]
        · by_cases hr : overlayLevel Φ.1 = r₀
          · rcases hΨ : Φ.1 with ⟨r', v⟩ | ⟨r', S', coord', deg'⟩
            · have hle_c : 0 < S.card := Finset.card_pos.mpr ⟨k₀, hk₀⟩
              have hge : 2 ≤ (idx₀ ⟨0, hle_c⟩).val := by simp [idx₀]
              have h0prod : (∏ i : Fin S.card,
                  if (idx₀ i).val = 0 then hat_c₀ (v (eS i).1) (coord (eS i).1)
                  else if (idx₀ i).val = 1 then hat_c₁ (v (eS i).1) (coord (eS i).1) else 0) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ ⟨0, hle_c⟩) <| by
                  have hne0 : (idx₀ ⟨0, hle_c⟩).val ≠ 0 := by omega
                  have hne1 : (idx₀ ⟨0, hle_c⟩).val ≠ 1 := by omega
                  simp [hne0, hne1]
              have hc0 : coeff_Φ Φ idx₀ = 0 := by
                simp only [coeff_Φ, hΨ, h0prod, mul_zero, ite_self]
              rw [hc0, mul_zero]
            · have hr' : r' = r₀ := by simpa [overlayLevel, hΨ] using hr
              subst r'
              by_cases hall : S' = S ∧ coord' = coord ∧ ∀ i, (idx₀ i).val = deg' (eS i).1 + 2
              · exfalso; apply heq; apply Subtype.ext; rw [hΨ, hΦ₀]; congr 1
                · exact hall.1
                · exact hall.2.1
                · ext k; by_cases hk : k ∈ S
                  · have hi := hall.2.2 (eS.symm ⟨k, hk⟩); simp [idx₀] at hi; omega
                  · have hactΨ : isActiveOverlayMode mesh p r₀ S' coord' deg' := by
                      simpa [isActiveOverlayBasis, hΨ] using Φ.2
                    rw [hdeg0 k hk, hactΨ.2.2.2.2.1 k (hall.1 ▸ hk)]
              · simp [coeff_Φ, hΨ, overlayLevel, hall]
          · simp [coeff_Φ, hr]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr fun h ↦ (h hΦ₀_snz).elim] at hidx₀
      exact (Finset.mem_filter.mp hΦ₀_snz).2 hidx₀
  · simp only [Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem,
      Finset.mem_filter, not_and, Bool.not_eq_true] at hmodes
    rcases hΦ_min_eq : Φ_min.1 with ⟨r₀, v₀⟩ | ⟨r₀, S, coord, deg⟩
    · have hr₀ : r₀ = r_min := by simp [r_min, overlayLevel, hΦ_min_eq]
      have hact0 : isActiveOverlayVertex mesh r₀ v₀ := by
        simpa [isActiveOverlayBasis, hΦ_min_eq] using Φ_min.2
      let xv : Fin d → ℝ := fun k ↦ (v₀ k : ℝ) / (2 : ℝ) ^ r₀
      have hxv_dom : xv ∈ Set.univ.pi (fun k : Fin d ↦ Set.Icc (0 : ℝ) (N₀ k : ℝ)) := fun k _ ↦
        ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hact0.1 k)⟩
      have hsum0 := heval_nz xv hxv_dom
      have hterm : ∀ Φ ∈ snz, g Φ * overlayBasis Φ.1 xv = if Φ = Φ_min then g Φ_min else 0 := by
        intro Φ hΦ; split_ifs with heq
        · subst heq; rw [hΦ_min_eq, overlayBasis]; dsimp only
          have h1 : ∏ k : Fin d, hatBasis1D r₀ (v₀ k) (xv k) = 1 := Finset.prod_eq_one fun k _ ↦ by
            have h2r : (2 : ℝ) ^ r₀ ≠ 0 := by positivity
            simp [xv, hatBasis1D_def, mul_div_cancel₀ _ h2r]
          rw [h1, mul_one]
        · have hle : r₀ ≤ overlayLevel Φ.1 := hr₀ ▸ hmin Φ hΦ
          rcases hΨ : Φ.1 with ⟨r, v⟩ | ⟨r, S, coord, deg⟩
          · obtain hr_eq | hr_lt := eq_or_lt_of_le (by simpa [overlayLevel, hΨ] using hle)
            · subst hr_eq
              have hvne : v ≠ v₀ := fun h ↦ heq (Subtype.ext (by rw [hΨ, hΦ_min_eq, h]))
              obtain ⟨k, hk⟩ := Function.ne_iff.mp hvne
              have h0 : overlayBasis (OverlayBasisId.hat (N₀ := N₀) (p := p) r₀ v) xv = 0 := by
                rw [overlayBasis]; refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
                have h2r : (2 : ℝ) ^ r₀ ≠ 0 := by positivity
                have hne_z : (v₀ k : ℤ) - (v k : ℤ) ≠ 0 := by omega
                rw [hatBasis1D_def,
                  show (2 : ℝ) ^ r₀ * xv k - v k = (((v₀ k : ℤ) - (v k : ℤ) : ℤ) : ℝ) by
                    dsimp only [xv]; rw [mul_div_cancel₀ _ h2r]; push_cast; ring,
                  hat1D_intCast, ite_eq_right hne_z]
              rw [h0, mul_zero]
            · have hactΨ : isActiveOverlayVertex mesh r v := by
                simpa [isActiveOverlayBasis, hΨ] using Φ.2
              obtain ⟨k, hk⟩ := hactΨ.2.1.resolve_left (by omega)
              have h0 : overlayBasis (OverlayBasisId.hat (N₀ := N₀) (p := p) r v) xv = 0 := by
                rw [overlayBasis]; refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
                have hrs : r₀ + (r - r₀) = r := Nat.add_sub_cancel' hr_lt.le
                have hmod : (v₀ k * 2 ^ (r - r₀)) % 2 = 0 := Nat.mod_eq_zero_of_dvd <|
                  dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega : r - r₀ ≠ 0)) _
                have hne_z : ((v₀ k * 2 ^ (r - r₀) : ℕ) : ℤ) - (v k : ℤ) ≠ 0 := by omega
                have h2r : (2 : ℝ) ^ r₀ ≠ 0 := by positivity
                have hexp : (2 : ℝ) ^ r * xv k - v k =
                    (((v₀ k * 2 ^ (r - r₀) : ℕ) : ℤ) - (v k : ℤ) : ℤ) := by
                  have hpow : (2 : ℝ) ^ r = (2 : ℝ) ^ (r - r₀) * (2 : ℝ) ^ r₀ := by
                    rw [← pow_add, Nat.sub_add_cancel hr_lt.le]
                  dsimp only [xv]; rw [hpow, mul_assoc, mul_div_cancel₀ _ h2r]; push_cast; ring
                rw [hatBasis1D_def, hexp, hat1D_intCast, ite_eq_right hne_z]
              rw [h0, mul_zero]
          · have hactΨ : isActiveOverlayMode mesh p r S coord deg := by
              simpa [isActiveOverlayBasis, hΨ] using Φ.2
            obtain ⟨k, hk⟩ := hactΨ.1
            have h0 : overlayBasis (OverlayBasisId.mode (N₀ := N₀) (p := p)
                r S coord deg) xv = 0 := by
              rw [overlayBasis]; refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
              simp only [hk, ↓reduceIte]; apply bubble1D_eq_zero_of_not_mem_Ioo; rintro ⟨h1, h2⟩
              have hle_r : r₀ ≤ r := by simpa [overlayLevel, hΨ] using hle
              have hpow_r : (2 : ℝ) ^ r = (2 : ℝ) ^ r₀ * (2 : ℝ) ^ (r - r₀) := by
                rw [← pow_add, Nat.add_sub_cancel' hle_r]
              simp only [leftCoord_def, rightCoord_def, hpow_r] at h1 h2
              have h2m : (0 : ℝ) < (2 : ℝ) ^ r₀ := by positivity
              have h2s : (0 : ℝ) < (2 : ℝ) ^ (r - r₀) := by positivity
              dsimp only [xv] at h1 h2
              rw [div_lt_div_iff₀ (mul_pos h2m h2s) h2m] at h1
              rw [div_lt_div_iff₀ h2m (mul_pos h2m h2s)] at h2
              push_cast at h2
              have h1' : (coord k : ℝ) < (v₀ k : ℝ) * (2 : ℝ) ^ (r - r₀) := by nlinarith
              have h2' : (v₀ k : ℝ) * (2 : ℝ) ^ (r - r₀) < (coord k : ℝ) + 1 := by nlinarith
              have h1n : coord k < v₀ k * 2 ^ (r - r₀) := by exact_mod_cast h1'
              have h2n : v₀ k * 2 ^ (r - r₀) < coord k + 1 := by exact_mod_cast h2'
              omega
            rw [h0, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr fun h ↦ (h hΦ_min).elim] at hsum0
      exact (Finset.mem_filter.mp hΦ_min).2 hsum0
    · have hm := hmodes Φ_min (Finset.mem_filter.mpr ⟨hΦ_min, rfl⟩)
      simp [isMode, hΦ_min_eq] at hm

end Papers.arxiv_1809_00828
end
