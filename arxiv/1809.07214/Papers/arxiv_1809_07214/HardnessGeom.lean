module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyabrata Jana, Supantha Pandit, "Covering
   and Packing of Rectilinear Subdivision", arXiv:1809.07214, https://arxiv.org/abs/1809.07214.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1809_07214.GridBridge
public import Papers.arxiv_1809_07214.RP3SATReduce

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Shared Geometric and Polynomial-Time Helpers for NP-Hardness Reductions

Provides integer-coordinate segment and closed-rectangle constructors, topological recognition and
intersection criteria on `rectFaces` and `boundedFaces`, extremal Hanan-grid cell lemmas for
analyzing non-rectangular outer faces, `RP3SAT` non-crossing port ordering corollaries, and
polynomial-time builders targeting `encSubdivisionTarget`.

## Main definitions

* `hSeg`, `vSeg`, `rectSegs`, `intRect`, `intOpenRect`: integer axis-parallel segments and boxes.
* `isValidRP3SATBool`: decidable polynomial-time validator for `IsValidRP3SAT`.
* `unitSquareSegs`: four-segment unit square used for trivial no-instances.

## Main results

* `intRect_mem_rectFaces`, `intOpenRect_mem_boundedOpenFaces`: explicit box face recognition.
* `intRect_disjoint_iff`, `intRect_inter_nonempty_iff`, `intRect_eq_iff`: exact integer criteria.
* `exists_min_row_min_col_cell`, `exists_max_row_min_col_cell`: extremal grid cells of bounded
  faces with guaranteed boundary walls.
* `rp3_clause_nonCrossing_port`, `rp3_clause_sameHeight_order`, `rp3_exists_unused_last_port`:
  planarity and port-capacity lemmas for `RP3SAT`.
* `computableInPolyTime_isValidRP3SATBool`, `computableInPolyTime_hSeg`,
  `computableInPolyTime_vSeg`, `computableInPolyTime_mkSubdivisionTarget`: poly-time builders.
-/

public section

namespace Papers.arxiv_1809_07214

open Cslib.Orthogonal Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Integer Axis-Parallel Segments and Closed Rectangles -/

/-- Horizontal integer segment from `(x₁, y)` to `(x₂, y)`. -/
@[expose] def hSeg (x₁ x₂ y : ℤ) : SegmentInput := ((x₁, y), (x₂, y))

/-- Vertical integer segment from `(x, y₁)` to `(x, y₂)`. -/
@[expose] def vSeg (x y₁ y₂ : ℤ) : SegmentInput := ((x, y₁), (x, y₂))

@[simp] theorem hSeg_fst (x₁ x₂ y : ℤ) : (hSeg x₁ x₂ y).1 = (x₁, y) := rfl
@[simp] theorem hSeg_snd (x₁ x₂ y : ℤ) : (hSeg x₁ x₂ y).2 = (x₂, y) := rfl
@[simp] theorem vSeg_fst (x y₁ y₂ : ℤ) : (vSeg x y₁ y₂).1 = (x, y₁) := rfl
@[simp] theorem vSeg_snd (x y₁ y₂ : ℤ) : (vSeg x y₁ y₂).2 = (x, y₂) := rfl

theorem hSeg_eq (x₁ x₂ y : ℤ) : hSeg x₁ x₂ y = ((x₁, y), (x₂, y)) := rfl
theorem vSeg_eq (x y₁ y₂ : ℤ) : vSeg x y₁ y₂ = ((x, y₁), (x, y₂)) := rfl

/-- Four axis-parallel segments bounding the rectangle `[x₁, x₂] × [y₁, y₂]`. -/
@[expose] def rectSegs (x₁ x₂ y₁ y₂ : ℤ) : List SegmentInput :=
  [hSeg x₁ x₂ y₁, hSeg x₁ x₂ y₂, vSeg x₁ y₁ y₂, vSeg x₂ y₁ y₂]

theorem rectSegs_eq (x₁ x₂ y₁ y₂ : ℤ) :
    rectSegs x₁ x₂ y₁ y₂ = [hSeg x₁ x₂ y₁, hSeg x₁ x₂ y₂, vSeg x₁ y₁ y₂, vSeg x₂ y₁ y₂] :=
  rfl

theorem mem_rectSegs_iff {s : SegmentInput} {x₁ x₂ y₁ y₂ : ℤ} :
    s ∈ rectSegs x₁ x₂ y₁ y₂ ↔
      s = hSeg x₁ x₂ y₁ ∨ s = hSeg x₁ x₂ y₂ ∨ s = vSeg x₁ y₁ y₂ ∨ s = vSeg x₂ y₁ y₂ := by
  simp [rectSegs]

/-- Closed integer-corner rectangle `[x₁, x₂] × [y₁, y₂]` in `ℝ × ℝ`. -/
@[expose] def intRect (x₁ x₂ y₁ y₂ : ℤ) : Set (ℝ × ℝ) :=
  Set.Icc (x₁ : ℝ) (x₂ : ℝ) ×ˢ Set.Icc (y₁ : ℝ) (y₂ : ℝ)

theorem intRect_eq (x₁ x₂ y₁ y₂ : ℤ) :
    intRect x₁ x₂ y₁ y₂ = Set.Icc (x₁ : ℝ) (x₂ : ℝ) ×ˢ Set.Icc (y₁ : ℝ) (y₂ : ℝ) :=
  rfl

theorem mem_intRect_iff {p : ℝ × ℝ} {x₁ x₂ y₁ y₂ : ℤ} :
    p ∈ intRect x₁ x₂ y₁ y₂ ↔
      ((x₁ : ℝ) ≤ p.1 ∧ p.1 ≤ (x₂ : ℝ)) ∧ ((y₁ : ℝ) ≤ p.2 ∧ p.2 ≤ (y₂ : ℝ)) :=
  Iff.rfl

/-- Open integer-corner rectangle `(x₁, x₂) × (y₁, y₂)` in `ℝ × ℝ`. -/
@[expose] def intOpenRect (x₁ x₂ y₁ y₂ : ℤ) : Set (ℝ × ℝ) :=
  Set.Ioo (x₁ : ℝ) (x₂ : ℝ) ×ˢ Set.Ioo (y₁ : ℝ) (y₂ : ℝ)

theorem intOpenRect_eq (x₁ x₂ y₁ y₂ : ℤ) :
    intOpenRect x₁ x₂ y₁ y₂ = Set.Ioo (x₁ : ℝ) (x₂ : ℝ) ×ˢ Set.Ioo (y₁ : ℝ) (y₂ : ℝ) :=
  rfl

theorem mem_intOpenRect_iff {p : ℝ × ℝ} {x₁ x₂ y₁ y₂ : ℤ} :
    p ∈ intOpenRect x₁ x₂ y₁ y₂ ↔
      ((x₁ : ℝ) < p.1 ∧ p.1 < (x₂ : ℝ)) ∧ ((y₁ : ℝ) < p.2 ∧ p.2 < (y₂ : ℝ)) :=
  Iff.rfl

/-- Four-segment unit square `[0, 1] × [0, 1]`. -/
@[expose] def unitSquareSegs : SubdivisionInput := rectSegs 0 1 0 1

theorem axisAligned_hSeg {x₁ x₂ y : ℤ} (h : x₁ ≠ x₂) :
    AxisAligned (hSeg x₁ x₂ y).1 (hSeg x₁ x₂ y).2 :=
  ⟨Or.inr rfl, fun heq => h (congrArg Prod.fst heq)⟩

theorem axisAligned_vSeg {x y₁ y₂ : ℤ} (h : y₁ ≠ y₂) :
    AxisAligned (vSeg x y₁ y₂).1 (vSeg x y₁ y₂).2 :=
  ⟨Or.inl rfl, fun heq => h (congrArg Prod.snd heq)⟩

theorem isValidSubdivision_rectSegs {x₁ x₂ y₁ y₂ : ℤ} (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) :
    IsValidSubdivision (rectSegs x₁ x₂ y₁ y₂) := by
  intro s hs
  simp only [rectSegs, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact axisAligned_hSeg hx
  · exact axisAligned_hSeg hx
  · exact axisAligned_vSeg hy
  · exact axisAligned_vSeg hy

theorem mem_segment_hSeg_iff {a b y : ℤ} (hab : a ≤ b) {p : ℝ × ℝ} :
    p ∈ Cslib.Orthogonal.segment (a, y) (b, y) ↔
      p.2 = (y : ℝ) ∧ (a : ℝ) ≤ p.1 ∧ p.1 ≤ (b : ℝ) := by
  have h : Cslib.Orthogonal.segment (a, y) (b, y) =
      _root_.segment ℝ ((a : ℝ), (y : ℝ)) ((b : ℝ), (y : ℝ)) := rfl
  rw [h, mem_horizontal, Set.uIcc_of_le (by exact_mod_cast hab), Set.mem_Icc]

theorem mem_segment_vSeg_iff {x a b : ℤ} (hab : a ≤ b) {p : ℝ × ℝ} :
    p ∈ Cslib.Orthogonal.segment (x, a) (x, b) ↔
      p.1 = (x : ℝ) ∧ (a : ℝ) ≤ p.2 ∧ p.2 ≤ (b : ℝ) := by
  have h : Cslib.Orthogonal.segment (x, a) (x, b) =
      _root_.segment ℝ ((x : ℝ), (a : ℝ)) ((x : ℝ), (b : ℝ)) := rfl
  rw [h, mem_vertical, Set.uIcc_of_le (by exact_mod_cast hab), Set.mem_Icc]

theorem disjoint_intOpenRect_hSeg {x₁ x₂ y₁ y₂ a b y : ℤ} (hab : a ≤ b)
    (h : y ≤ y₁ ∨ y₂ ≤ y ∨ b ≤ x₁ ∨ x₂ ≤ a) :
    Disjoint (intOpenRect x₁ x₂ y₁ y₂) (Cslib.Orthogonal.segment (a, y) (b, y)) := by
  rw [Set.disjoint_left]
  intro p hp hseg
  rw [mem_segment_hSeg_iff hab] at hseg
  rcases h with h | h | h | h
  · have : (y : ℝ) ≤ (y₁ : ℝ) := by exact_mod_cast h
    linarith [hp.2.1, hseg.1]
  · have : (y₂ : ℝ) ≤ (y : ℝ) := by exact_mod_cast h
    linarith [hp.2.2, hseg.1]
  · have : (b : ℝ) ≤ (x₁ : ℝ) := by exact_mod_cast h
    linarith [hp.1.1, hseg.2.2]
  · have : (x₂ : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
    linarith [hp.1.2, hseg.2.1]

theorem disjoint_intOpenRect_vSeg {x₁ x₂ y₁ y₂ x a b : ℤ} (hab : a ≤ b)
    (h : x ≤ x₁ ∨ x₂ ≤ x ∨ b ≤ y₁ ∨ y₂ ≤ a) :
    Disjoint (intOpenRect x₁ x₂ y₁ y₂) (Cslib.Orthogonal.segment (x, a) (x, b)) := by
  rw [Set.disjoint_left]
  intro p hp hseg
  rw [mem_segment_vSeg_iff hab] at hseg
  rcases h with h | h | h | h
  · have : (x : ℝ) ≤ (x₁ : ℝ) := by exact_mod_cast h
    linarith [hp.1.1, hseg.1]
  · have : (x₂ : ℝ) ≤ (x : ℝ) := by exact_mod_cast h
    linarith [hp.1.2, hseg.1]
  · have : (b : ℝ) ≤ (y₁ : ℝ) := by exact_mod_cast h
    linarith [hp.2.1, hseg.2.2]
  · have : (y₂ : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
    linarith [hp.2.2, hseg.2.1]

theorem mem_arrangement_of_hSeg {segs : SubdivisionInput} {a b y : ℤ}
    (hs : hSeg a b y ∈ segs) (hab : a ≤ b) {x : ℝ} (hx₁ : (a : ℝ) ≤ x) (hx₂ : x ≤ (b : ℝ)) :
    (x, (y : ℝ)) ∈ arrangement segs :=
  Set.mem_iUnion₂.mpr ⟨hSeg a b y, hs, (mem_segment_hSeg_iff hab).mpr ⟨rfl, hx₁, hx₂⟩⟩

theorem mem_arrangement_of_vSeg {segs : SubdivisionInput} {x a b : ℤ}
    (hs : vSeg x a b ∈ segs) (hab : a ≤ b) {y : ℝ} (hy₁ : (a : ℝ) ≤ y) (hy₂ : y ≤ (b : ℝ)) :
    ((x : ℝ), y) ∈ arrangement segs :=
  Set.mem_iUnion₂.mpr ⟨vSeg x a b, hs, (mem_segment_vSeg_iff hab).mpr ⟨rfl, hy₁, hy₂⟩⟩

theorem mem_arrangement_hSide_of_intCover {segs : SubdivisionInput} {x₁ x₂ y : ℤ} (hx : x₁ < x₂)
    (hcov : ∀ k : ℤ, x₁ ≤ k → k < x₂ → ∃ a b : ℤ, a ≤ k ∧ k + 1 ≤ b ∧ hSeg a b y ∈ segs)
    {x : ℝ} (hx₁ : (x₁ : ℝ) ≤ x) (hx₂ : x ≤ (x₂ : ℝ)) :
    (x, (y : ℝ)) ∈ arrangement segs := by
  by_cases htop : x = (x₂ : ℝ)
  · obtain ⟨a, b, ha, hb, hmem⟩ := hcov (x₂ - 1) (by omega) (by omega)
    exact mem_arrangement_of_hSeg hmem (by omega)
      (by rw [htop]; exact_mod_cast (show a ≤ x₂ by omega))
      (by rw [htop]; exact_mod_cast (show x₂ ≤ b by omega))
  · have hxlt : x < (x₂ : ℝ) := lt_of_le_of_ne hx₂ htop
    set k : ℤ := ⌊x⌋
    have hk₁ : x₁ ≤ k := Int.le_floor.mpr hx₁
    have hk₂ : k < x₂ := Int.floor_lt.mpr hxlt
    obtain ⟨a, b, ha, hb, hmem⟩ := hcov k hk₁ hk₂
    have hkx₁ : (k : ℝ) ≤ x := Int.floor_le x
    have hkx₂ : x ≤ ((k + 1 : ℤ) : ℝ) := by
      have := (Int.lt_floor_add_one x).le; exact_mod_cast this
    exact mem_arrangement_of_hSeg hmem (by omega)
      (le_trans (by exact_mod_cast ha) hkx₁)
      (le_trans hkx₂ (by exact_mod_cast hb))

theorem mem_arrangement_vSide_of_intCover {segs : SubdivisionInput} {x y₁ y₂ : ℤ} (hy : y₁ < y₂)
    (hcov : ∀ k : ℤ, y₁ ≤ k → k < y₂ → ∃ a b : ℤ, a ≤ k ∧ k + 1 ≤ b ∧ vSeg x a b ∈ segs)
    {y : ℝ} (hy₁ : (y₁ : ℝ) ≤ y) (hy₂ : y ≤ (y₂ : ℝ)) :
    ((x : ℝ), y) ∈ arrangement segs := by
  by_cases htop : y = (y₂ : ℝ)
  · obtain ⟨a, b, ha, hb, hmem⟩ := hcov (y₂ - 1) (by omega) (by omega)
    exact mem_arrangement_of_vSeg hmem (by omega)
      (by rw [htop]; exact_mod_cast (show a ≤ y₂ by omega))
      (by rw [htop]; exact_mod_cast (show y₂ ≤ b by omega))
  · have hylt : y < (y₂ : ℝ) := lt_of_le_of_ne hy₂ htop
    set k : ℤ := ⌊y⌋
    have hk₁ : y₁ ≤ k := Int.le_floor.mpr hy₁
    have hk₂ : k < y₂ := Int.floor_lt.mpr hylt
    obtain ⟨a, b, ha, hb, hmem⟩ := hcov k hk₁ hk₂
    have hky₁ : (k : ℝ) ≤ y := Int.floor_le y
    have hky₂ : y ≤ ((k + 1 : ℤ) : ℝ) := by
      have := (Int.lt_floor_add_one y).le; exact_mod_cast this
    exact mem_arrangement_of_vSeg hmem (by omega)
      (le_trans (by exact_mod_cast ha) hky₁)
      (le_trans hky₂ (by exact_mod_cast hb))

/-- Recognition criterion for an explicit integer-corner open rectangle as a bounded open face. -/
theorem intOpenRect_mem_boundedOpenFaces {segs : SubdivisionInput} {x₁ x₂ y₁ y₂ : ℤ}
    (hx : x₁ < x₂) (hy : y₁ < y₂)
    (hdisj : ∀ s ∈ segs, Disjoint (intOpenRect x₁ x₂ y₁ y₂) (Cslib.Orthogonal.segment s.1 s.2))
    (hL : ∀ y : ℝ, (y₁ : ℝ) ≤ y → y ≤ (y₂ : ℝ) → ((x₁ : ℝ), y) ∈ arrangement segs)
    (hR : ∀ y : ℝ, (y₁ : ℝ) ≤ y → y ≤ (y₂ : ℝ) → ((x₂ : ℝ), y) ∈ arrangement segs)
    (hB : ∀ x : ℝ, (x₁ : ℝ) ≤ x → x ≤ (x₂ : ℝ) → (x, (y₁ : ℝ)) ∈ arrangement segs)
    (hT : ∀ x : ℝ, (x₁ : ℝ) ≤ x → x ≤ (x₂ : ℝ) → (x, (y₂ : ℝ)) ∈ arrangement segs) :
    intOpenRect x₁ x₂ y₁ y₂ ∈ boundedOpenFaces segs := by
  have hx' : (x₁ : ℝ) < (x₂ : ℝ) := by exact_mod_cast hx
  have hy' : (y₁ : ℝ) < (y₂ : ℝ) := by exact_mod_cast hy
  apply mem_boundedOpenFaces_of_frontier
  · exact isOpen_Ioo.prod isOpen_Ioo
  · exact (Set.nonempty_Ioo.mpr hx').prod (Set.nonempty_Ioo.mpr hy')
  · exact (isConnected_Ioo hx').prod (isConnected_Ioo hy')
  · exact (Metric.isBounded_Ioo _ _).prod (Metric.isBounded_Ioo _ _)
  · rw [Set.disjoint_left]
    intro p hp harr
    rw [mem_arrangement_iff] at harr
    obtain ⟨s, hs, hps⟩ := harr
    exact Set.disjoint_left.mp (hdisj s hs) hp hps
  · rw [intOpenRect, frontier_Ioo_prod_Ioo hx' hy']
    rintro ⟨px, py⟩ (⟨hx_eq, hy_mem⟩ | ⟨hx_mem, hy_eq⟩)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx_eq
      rcases hx_eq with rfl | rfl
      · exact hL py hy_mem.1 hy_mem.2
      · exact hR py hy_mem.1 hy_mem.2
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy_eq
      rcases hy_eq with rfl | rfl
      · exact hB px hx_mem.1 hx_mem.2
      · exact hT px hx_mem.1 hx_mem.2

/-- Recognition criterion for an explicit integer-corner rectangle as a rectangular bounded face. -/
theorem intRect_mem_rectFaces {segs : SubdivisionInput} {x₁ x₂ y₁ y₂ : ℤ}
    (hx : x₁ < x₂) (hy : y₁ < y₂)
    (hdisj : ∀ s ∈ segs, Disjoint (intOpenRect x₁ x₂ y₁ y₂) (Cslib.Orthogonal.segment s.1 s.2))
    (hL : ∀ y : ℝ, (y₁ : ℝ) ≤ y → y ≤ (y₂ : ℝ) → ((x₁ : ℝ), y) ∈ arrangement segs)
    (hR : ∀ y : ℝ, (y₁ : ℝ) ≤ y → y ≤ (y₂ : ℝ) → ((x₂ : ℝ), y) ∈ arrangement segs)
    (hB : ∀ x : ℝ, (x₁ : ℝ) ≤ x → x ≤ (x₂ : ℝ) → (x, (y₁ : ℝ)) ∈ arrangement segs)
    (hT : ∀ x : ℝ, (x₁ : ℝ) ≤ x → x ≤ (x₂ : ℝ) → (x, (y₂ : ℝ)) ∈ arrangement segs) :
    intRect x₁ x₂ y₁ y₂ ∈ rectFaces segs := by
  have hx' : (x₁ : ℝ) < (x₂ : ℝ) := by exact_mod_cast hx
  have hy' : (y₁ : ℝ) < (y₂ : ℝ) := by exact_mod_cast hy
  have hmem := intOpenRect_mem_boundedOpenFaces hx hy hdisj hL hR hB hT
  have hcl : closure (intOpenRect x₁ x₂ y₁ y₂) = intRect x₁ x₂ y₁ y₂ := by
    rw [intOpenRect, intRect, closure_prod_eq, closure_Ioo hx'.ne, closure_Ioo hy'.ne]
  exact ⟨⟨_, hmem, hcl⟩, ⟨(x₁ : ℝ), (x₂ : ℝ), (y₁ : ℝ), (y₂ : ℝ), hx', hy', rfl⟩⟩

theorem closure_intOpenRect {x₁ x₂ y₁ y₂ : ℤ} (hx : x₁ < x₂) (hy : y₁ < y₂) :
    closure (intOpenRect x₁ x₂ y₁ y₂) = intRect x₁ x₂ y₁ y₂ := by
  have hx' : (x₁ : ℝ) < (x₂ : ℝ) := by exact_mod_cast hx
  have hy' : (y₁ : ℝ) < (y₂ : ℝ) := by exact_mod_cast hy
  rw [intOpenRect, intRect, closure_prod_eq, closure_Ioo hx'.ne, closure_Ioo hy'.ne]

theorem intRect_inter_nonempty_iff {x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ : ℤ}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    (intRect x₁ x₂ y₁ y₂ ∩ intRect u₁ u₂ v₁ v₂).Nonempty ↔
      x₁ ≤ u₂ ∧ u₁ ≤ x₂ ∧ y₁ ≤ v₂ ∧ v₁ ≤ y₂ := by
  constructor
  · rintro ⟨⟨px, py⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨⟨h5, h6⟩, ⟨h7, h8⟩⟩⟩
    exact ⟨by exact_mod_cast h1.trans h6, by exact_mod_cast h5.trans h2,
      by exact_mod_cast h3.trans h8, by exact_mod_cast h7.trans h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨(((max x₁ u₁ : ℤ) : ℝ), ((max y₁ v₁ : ℤ) : ℝ)),
      ⟨⟨by dsimp only; exact_mod_cast le_max_left x₁ u₁,
        by dsimp only; exact_mod_cast max_le hx h2⟩,
       ⟨by dsimp only; exact_mod_cast le_max_left y₁ v₁,
        by dsimp only; exact_mod_cast max_le hy h4⟩⟩,
      ⟨⟨by dsimp only; exact_mod_cast le_max_right x₁ u₁,
        by dsimp only; exact_mod_cast max_le h1 hu⟩,
       ⟨by dsimp only; exact_mod_cast le_max_right y₁ v₁,
        by dsimp only; exact_mod_cast max_le h3 hv⟩⟩⟩

theorem intRect_disjoint_iff {x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ : ℤ}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    Disjoint (intRect x₁ x₂ y₁ y₂) (intRect u₁ u₂ v₁ v₂) ↔
      x₂ < u₁ ∨ u₂ < x₁ ∨ y₂ < v₁ ∨ v₂ < y₁ := by
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty,
    intRect_inter_nonempty_iff hx hy hu hv]
  omega

theorem intRect_eq_iff {x₁ x₂ y₁ y₂ u₁ u₂ v₁ v₂ : ℤ}
    (hx : x₁ < x₂) (hy : y₁ < y₂) (hu : u₁ < u₂) (hv : v₁ < v₂) :
    intRect x₁ x₂ y₁ y₂ = intRect u₁ u₂ v₁ v₂ ↔
      x₁ = u₁ ∧ x₂ = u₂ ∧ y₁ = v₁ ∧ y₂ = v₂ := by
  constructor
  · intro heq
    have hmem : ∀ a b : ℤ, (a : ℝ) ∈ Set.Icc (x₁ : ℝ) x₂ ∧ (b : ℝ) ∈ Set.Icc (y₁ : ℝ) y₂ ↔
        (a : ℝ) ∈ Set.Icc (u₁ : ℝ) u₂ ∧ (b : ℝ) ∈ Set.Icc (v₁ : ℝ) v₂ := fun a b => by
      have := Set.ext_iff.mp heq ((a : ℝ), (b : ℝ))
      simpa only [intRect, Set.mem_prod] using this
    have h1 := (hmem x₁ y₁).mp
      ⟨⟨le_rfl, by exact_mod_cast hx.le⟩, ⟨le_rfl, by exact_mod_cast hy.le⟩⟩
    have h2 := (hmem x₂ y₂).mp
      ⟨⟨by exact_mod_cast hx.le, le_rfl⟩, ⟨by exact_mod_cast hy.le, le_rfl⟩⟩
    have h3 := (hmem u₁ v₁).mpr
      ⟨⟨le_rfl, by exact_mod_cast hu.le⟩, ⟨le_rfl, by exact_mod_cast hv.le⟩⟩
    have h4 := (hmem u₂ v₂).mpr
      ⟨⟨by exact_mod_cast hu.le, le_rfl⟩, ⟨by exact_mod_cast hv.le, le_rfl⟩⟩
    have hx₁ : u₁ ≤ x₁ := by exact_mod_cast h1.1.1
    have hx₂ : x₂ ≤ u₂ := by exact_mod_cast h2.1.2
    have hy₁ : v₁ ≤ y₁ := by exact_mod_cast h1.2.1
    have hy₂ : y₂ ≤ v₂ := by exact_mod_cast h2.2.2
    have hu₁ : x₁ ≤ u₁ := by exact_mod_cast h3.1.1
    have hu₂ : u₂ ≤ x₂ := by exact_mod_cast h4.1.2
    have hv₁ : y₁ ≤ v₁ := by exact_mod_cast h3.2.1
    have hv₂ : v₂ ≤ y₂ := by exact_mod_cast h4.2.2
    omega
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

theorem unitSquareSegs_valid : IsValidSubdivision unitSquareSegs :=
  isValidSubdivision_rectSegs (by omega) (by omega)

theorem unitSquare_mem_rectFaces : intRect 0 1 0 1 ∈ rectFaces unitSquareSegs := by
  apply intRect_mem_rectFaces (by omega) (by omega)
  · intro s hs
    simp only [unitSquareSegs, rectSegs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
    · exact disjoint_intOpenRect_hSeg (by omega) (by omega)
    · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
    · exact disjoint_intOpenRect_vSeg (by omega) (by omega)
  · intro y hy₁ hy₂
    exact mem_arrangement_of_vSeg (by simp [unitSquareSegs, rectSegs]) (by omega) hy₁ hy₂
  · intro y hy₁ hy₂
    exact mem_arrangement_of_vSeg (by simp [unitSquareSegs, rectSegs]) (by omega) hy₁ hy₂
  · intro x hx₁ hx₂
    exact mem_arrangement_of_hSeg (by simp [unitSquareSegs, rectSegs]) (by omega) hx₁ hx₂
  · intro x hx₁ hx₂
    exact mem_arrangement_of_hSeg (by simp [unitSquareSegs, rectSegs]) (by omega) hx₁ hx₂

private lemma pairwise_lt_eq_01 {l : List ℤ} (hpw : l.Pairwise (· < ·))
    (hmem : ∀ z, z ∈ l ↔ z = 0 ∨ z = 1) : l = [0, 1] := by
  have h0 : (0 : ℤ) ∈ l := (hmem 0).mpr (Or.inl rfl)
  have h1 : (1 : ℤ) ∈ l := (hmem 1).mpr (Or.inr rfl)
  cases l with
  | nil => simp at h0
  | cons a as =>
    rw [List.pairwise_cons] at hpw
    have ha : a = 0 := by
      rcases (hmem a).mp List.mem_cons_self with rfl | rfl
      · rfl
      · have h0' : (0 : ℤ) ∈ as := by
          rcases List.mem_cons.mp h0 with h | h
          · omega
          · exact h
        have := hpw.1 0 h0'; omega
    subst ha
    cases as with
    | nil => simp at h1
    | cons b bs =>
      rw [List.pairwise_cons] at hpw
      have hb : b = 1 := by
        rcases (hmem b).mp (List.mem_cons_of_mem _ List.mem_cons_self) with rfl | rfl
        · have := hpw.1 0 List.mem_cons_self; omega
        · rfl
      subst hb
      cases bs with
      | nil => rfl
      | cons c cs =>
        have hc := hpw.2.1 c List.mem_cons_self
        rcases (hmem c).mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          with rfl | rfl <;> omega

theorem unitSquare_boundedFaces_subset_singleton :
    boundedFaces unitSquareSegs = {intRect 0 1 0 1} := by
  have hxcoords : xCoords unitSquareSegs = [0, 1] := by
    apply pairwise_lt_eq_01 (xCoords_pairwise_lt _)
    intro z; rw [mem_xCoords_iff]
    simp [unitSquareSegs, rectSegs, hSeg, vSeg]
  have hycoords : yCoords unitSquareSegs = [0, 1] := by
    apply pairwise_lt_eq_01 (yCoords_pairwise_lt _)
    intro z; rw [mem_yCoords_iff]
    simp [unitSquareSegs, rectSegs, hSeg, vSeg]; tauto
  have hx1 : xCount unitSquareSegs = 1 := by simp [xCount_eq, hxcoords]
  have hy1 : yCount unitSquareSegs = 1 := by simp [yCount_eq, hycoords]
  have hx : 0 < xCount unitSquareSegs := by omega
  have hy : 0 < yCount unitSquareSegs := by omega
  apply Set.Subset.antisymm
  · intro f hf
    have hval := unitSquareSegs_valid
    rcases hf with ⟨U, hU, rfl⟩
    rw [boundedOpenFaces_eq_image_compRegion hval hx hy] at hU
    obtain ⟨C, hCne, rfl⟩ := hU
    obtain ⟨u, hu⟩ := C.nonempty_supp
    cases u with
    | none =>
      exact absurd ((C.mem_supp_iff none).mp hu).symm hCne
    | some c =>
      have hc0 : c = (⟨0, hx⟩, ⟨0, hy⟩) := by
        rcases c with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
        ext <;> dsimp only <;> omega
      rw [closure_compRegion_eq_biUnion_closedCell hval hx hy hCne]
      have huniq : ∀ c' : GridCell unitSquareSegs, some c' ∈ C.supp → c' = c := fun c' _ => by
        rw [hc0]; rcases c' with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩; ext <;> dsimp only <;> omega
      have hcl : (⋃ (c' : GridCell unitSquareSegs) (_ : some c' ∈ C.supp),
          closedCell unitSquareSegs c') = closedCell unitSquareSegs c := by
        ext p
        simp only [Set.mem_iUnion, exists_prop]
        exact ⟨fun ⟨c', hc', hp⟩ => huniq c' hc' ▸ hp, fun hp => ⟨c, hu, hp⟩⟩
      rw [hcl, hc0]
      change closedCell unitSquareSegs (⟨0, hx⟩, ⟨0, hy⟩) ∈ ({intRect 0 1 0 1} : Set _)
      rw [Set.mem_singleton_iff]
      ext p
      simp [mem_closedCell_iff, mem_intRect_iff, xAt_eq, yAt_eq, hxcoords, hycoords]
  · intro f hf
    rw [Set.mem_singleton_iff] at hf
    exact hf ▸ unitSquare_mem_rectFaces.1

/-! ### 2. Extremal Hanan-Grid Cell Lemmas for Bounded Outer Faces -/

theorem xCount_pos_of_mem_xCoords {segs : SubdivisionInput} {a b : ℤ}
    (ha : a ∈ xCoords segs) (hb : b ∈ xCoords segs) (hne : a ≠ b) : 0 < xCount segs := by
  have hnd : (xCoords segs).Nodup := (xCoords_pairwise_lt segs).imp ne_of_lt
  have hlen : 2 ≤ (xCoords segs).length := by
    by_contra hlt
    have hle : (xCoords segs).length ≤ 1 := by omega
    cases hl : xCoords segs with
    | nil => rw [hl] at ha; simp at ha
    | cons x xs =>
      cases xs with
      | nil =>
        rw [hl] at ha hb
        simp only [List.mem_singleton] at ha hb
        exact hne (ha.trans hb.symm)
      | cons _ _ => rw [hl] at hle; simp at hle
  rw [xCount_eq]; omega

theorem yCount_pos_of_mem_yCoords {segs : SubdivisionInput} {a b : ℤ}
    (ha : a ∈ yCoords segs) (hb : b ∈ yCoords segs) (hne : a ≠ b) : 0 < yCount segs := by
  have hlen : 2 ≤ (yCoords segs).length := by
    by_contra hlt
    have hle : (yCoords segs).length ≤ 1 := by omega
    cases hl : yCoords segs with
    | nil => rw [hl] at ha; simp at ha
    | cons y ys =>
      cases ys with
      | nil =>
        rw [hl] at ha hb
        simp only [List.mem_singleton] at ha hb
        exact hne (ha.trans hb.symm)
      | cons _ _ => rw [hl] at hle; simp at hle
  rw [yCount_eq]; omega

theorem xInt_lt_xInt_succ {segs : SubdivisionInput} (c : GridCell segs) :
    xInt segs c.1.1 < xInt segs (c.1.1 + 1) :=
  xInt_lt_xInt (Nat.lt_succ_self _) (fin_x_succ_lt c.1)

theorem yInt_lt_yInt_succ {segs : SubdivisionInput} (c : GridCell segs) :
    yInt segs c.2.1 < yInt segs (c.2.1 + 1) :=
  yInt_lt_yInt (Nat.lt_succ_self _) (fin_y_succ_lt c.2)

theorem exists_seg_of_hWall {segs : SubdivisionInput} {i j : ℕ} (hw : hWall segs i j = true) :
    ∃ s ∈ segs, s.1.2 = s.2.2 ∧ s.1.2 = yInt segs j ∧
      min s.1.1 s.2.1 ≤ xInt segs i ∧ xInt segs (i + 1) ≤ max s.1.1 s.2.1 :=
  hWall_eq_true_iff.mp hw

theorem exists_seg_of_vWall {segs : SubdivisionInput} {i j : ℕ} (hw : vWall segs i j = true) :
    ∃ s ∈ segs, s.1.1 = s.2.1 ∧ s.1.1 = xInt segs i ∧
      min s.1.2 s.2.2 ≤ yInt segs j ∧ yInt segs (j + 1) ≤ max s.1.2 s.2.2 :=
  vWall_eq_true_iff.mp hw

theorem closedCell_subset_closure_compRegion {segs : SubdivisionInput}
    (hval : IsValidSubdivision segs) (hx : 0 < xCount segs) (hy : 0 < yCount segs)
    {C : (gridGraph segs).ConnectedComponent}
    (hCne : C ≠ (gridGraph segs).connectedComponentMk none)
    {c : GridCell segs} (hc : some c ∈ C.supp) :
    closedCell segs c ⊆ closure (compRegion segs hx hy C) := by
  rw [closure_compRegion_eq_biUnion_closedCell hval hx hy hCne]
  intro p hp
  exact Set.mem_iUnion₂.mpr ⟨c, hc, hp⟩

/-- If `C` is a bounded face distinct from an explicit integer rectangular face `intRect`, then
every grid cell of `C` lies strictly outside that integer box. -/
theorem cell_outside_intRect_of_ne {segs : SubdivisionInput}
    (hval : IsValidSubdivision segs) (hx : 0 < xCount segs) (hy : 0 < yCount segs)
    {C : (gridGraph segs).ConnectedComponent}
    (hCne : C ≠ (gridGraph segs).connectedComponentMk none)
    {x₁ x₂ y₁ y₂ : ℤ} (hx12 : x₁ < x₂) (hy12 : y₁ < y₂)
    (hx₁ : x₁ ∈ xCoords segs) (hx₂ : x₂ ∈ xCoords segs)
    (hy₁ : y₁ ∈ yCoords segs) (hy₂ : y₂ ∈ yCoords segs)
    (hopen : intOpenRect x₁ x₂ y₁ y₂ ∈ boundedOpenFaces segs)
    (hne : closure (compRegion segs hx hy C) ≠ intRect x₁ x₂ y₁ y₂)
    {c : GridCell segs} (hc : some c ∈ C.supp) :
    xInt segs (c.1.1 + 1) ≤ x₁ ∨ x₂ ≤ xInt segs c.1.1 ∨
    yInt segs (c.2.1 + 1) ≤ y₁ ∨ y₂ ≤ yInt segs c.2.1 := by
  have hU_mem : compRegion segs hx hy C ∈ boundedOpenFaces segs := by
    rw [boundedOpenFaces_eq_image_compRegion hval hx hy]
    exact ⟨C, hCne, rfl⟩
  have hUne : compRegion segs hx hy C ≠ intOpenRect x₁ x₂ y₁ y₂ := fun heq =>
    hne (by rw [heq, closure_intOpenRect hx12 hy12])
  have hdisj := disjoint_of_mem_boundedOpenFaces hU_mem hopen hUne
  have hcenter_cl : cellCenter segs c ∈ closure (compRegion segs hx hy C) := by
    apply closedCell_subset_closure_compRegion hval hx hy hCne hc
    rw [← closure_openCell]
    exact subset_closure (cellCenter_mem_openCell c)
  have hnot_in : cellCenter segs c ∉ intOpenRect x₁ x₂ y₁ y₂ := by
    intro hmem
    obtain ⟨q, hq1, hq2⟩ := mem_closure_iff.mp hcenter_cl (intOpenRect x₁ x₂ y₁ y₂)
      (isOpen_Ioo.prod isOpen_Ioo) hmem
    exact Set.disjoint_left.mp hdisj hq2 hq1
  have hx1_nb := mem_pairwise_not_between (xCoords_pairwise_lt segs) (fin_x_succ_lt c.1) hx₁
  have hx2_nb := mem_pairwise_not_between (xCoords_pairwise_lt segs) (fin_x_succ_lt c.1) hx₂
  have hy1_nb := mem_pairwise_not_between (yCoords_pairwise_lt segs) (fin_y_succ_lt c.2) hy₁
  have hy2_nb := mem_pairwise_not_between (yCoords_pairwise_lt segs) (fin_y_succ_lt c.2) hy₂
  have hxc := xInt_lt_xInt_succ c
  have hyc := yInt_lt_yInt_succ c
  by_contra hbad
  push Not at hbad
  apply hnot_in
  simp only [xInt_eq, yInt_eq] at hxc hyc hbad
  have hx_lo : x₁ ≤ xInt segs c.1.1 := by
    rw [xInt_eq]
    rcases hx1_nb with h | h <;> omega
  have hx_hi : xInt segs (c.1.1 + 1) ≤ x₂ := by
    rw [xInt_eq]
    rcases hx2_nb with h | h <;> omega
  have hy_lo : y₁ ≤ yInt segs c.2.1 := by
    rw [yInt_eq]
    rcases hy1_nb with h | h <;> omega
  have hy_hi : yInt segs (c.2.1 + 1) ≤ y₂ := by
    rw [yInt_eq]
    rcases hy2_nb with h | h <;> omega
  rw [mem_intOpenRect_iff]
  simp only [cellCenter_fst, cellCenter_snd]
  have h1 : (x₁ : ℝ) ≤ xAt segs c.1.1 := by exact_mod_cast hx_lo
  have h2 : xAt segs (c.1.1 + 1) ≤ (x₂ : ℝ) := by exact_mod_cast hx_hi
  have h3 : (y₁ : ℝ) ≤ yAt segs c.2.1 := by exact_mod_cast hy_lo
  have h4 : yAt segs (c.2.1 + 1) ≤ (y₂ : ℝ) := by exact_mod_cast hy_hi
  have h5 : xAt segs c.1.1 < xAt segs (c.1.1 + 1) := by exact_mod_cast hxc
  have h6 : yAt segs c.2.1 < yAt segs (c.2.1 + 1) := by exact_mod_cast hyc
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Every non-exterior connected component `C` of `gridGraph segs` has a cell in its minimum row
that is leftmost in that row; both its bottom wall and left wall must be present. -/
theorem exists_min_row_min_col_cell {segs : SubdivisionInput}
    {C : (gridGraph segs).ConnectedComponent}
    (hCne : C ≠ (gridGraph segs).connectedComponentMk none) :
    ∃ c : GridCell segs, some c ∈ C.supp ∧
      (∀ c' : GridCell segs, some c' ∈ C.supp → c.2.1 ≤ c'.2.1) ∧
      (∀ c' : GridCell segs, some c' ∈ C.supp → c'.2 = c.2 → c.1.1 ≤ c'.1.1) ∧
      hWall segs c.1.1 c.2.1 = true ∧ vWall segs c.1.1 c.2.1 = true := by
  classical
  let S : Finset (GridCell segs) := Finset.univ.filter fun c => some c ∈ C.supp
  have hSne : S.Nonempty := by
    obtain ⟨u, hu⟩ := C.nonempty_supp
    cases u with
    | none => exact absurd ((C.mem_supp_iff none).mp hu).symm hCne
    | some c => exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
  obtain ⟨c0, hc0S, hminRow⟩ := S.exists_min_image (fun c => c.2.1) hSne
  let R : Finset (GridCell segs) := S.filter fun c => c.2 = c0.2
  have hRne : R.Nonempty := ⟨c0, Finset.mem_filter.mpr ⟨hc0S, rfl⟩⟩
  obtain ⟨c, hcR, hminCol⟩ := R.exists_min_image (fun c => c.1.1) hRne
  have hcS : c ∈ S := (Finset.mem_filter.mp hcR).1
  have hc_row : c.2 = c0.2 := (Finset.mem_filter.mp hcR).2
  have hc_supp : some c ∈ C.supp := (Finset.mem_filter.mp hcS).2
  have hrow_all : ∀ c' : GridCell segs, some c' ∈ C.supp → c.2.1 ≤ c'.2.1 := fun c' hc' => by
    rw [hc_row]; exact hminRow c' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'⟩)
  have hcol_all : ∀ c' : GridCell segs, some c' ∈ C.supp → c'.2 = c.2 → c.1.1 ≤ c'.1.1 :=
    fun c' hc' hreq => hminCol c'
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'⟩, hreq.trans hc_row⟩)
  have hh : hWall segs c.1.1 c.2.1 = true := by
    by_contra hne
    have hfalse : hWall segs c.1.1 c.2.1 = false := by
      cases h : hWall segs c.1.1 c.2.1 <;> simp_all
    by_cases hj0 : c.2.1 = 0
    · have hadj : (gridGraph segs).Adj (some c) none := by
        rw [gridGraph_adj_iff]
        exact ⟨by simp, Or.inl (Or.inr (Or.inr (Or.inl ⟨hj0, hj0 ▸ hfalse⟩)))⟩
      have hreach := (C.mem_supp_iff (some c)).mp hc_supp
      exact hCne (hreach.symm.trans (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable))
    · let c' : GridCell segs := (c.1, ⟨c.2.1 - 1, by omega⟩)
      have hstep : gridStep segs (some c') (some c) := by
        right; refine ⟨by dsimp [c']; omega, rfl, ?_⟩
        simpa [c', show c.2.1 - 1 + 1 = c.2.1 by omega] using hfalse
      have hadj : (gridGraph segs).Adj (some c) (some c') := by
        rw [gridGraph_adj_iff]
        refine ⟨fun heq => ?_, Or.inr hstep⟩
        have := congrArg (fun o => o.map (fun x => x.2.1)) heq
        simp only [Option.map_some, Option.some.injEq, c'] at this
        omega
      have hc'_supp : some c' ∈ C.supp := by
        rw [C.mem_supp_iff]
        exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans
          ((C.mem_supp_iff (some c)).mp hc_supp)
      have hle := hrow_all c' hc'_supp
      dsimp [c'] at hle; omega
  have hv : vWall segs c.1.1 c.2.1 = true := by
    by_contra hne
    have hfalse : vWall segs c.1.1 c.2.1 = false := by
      cases h : vWall segs c.1.1 c.2.1 <;> simp_all
    by_cases hi0 : c.1.1 = 0
    · have hadj : (gridGraph segs).Adj (some c) none := by
        rw [gridGraph_adj_iff]
        exact ⟨by simp, Or.inl (Or.inl ⟨hi0, hi0 ▸ hfalse⟩)⟩
      have hreach := (C.mem_supp_iff (some c)).mp hc_supp
      exact hCne (hreach.symm.trans (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable))
    · let c' : GridCell segs := (⟨c.1.1 - 1, by omega⟩, c.2)
      have hstep : gridStep segs (some c') (some c) := by
        left; refine ⟨by dsimp [c']; omega, rfl, ?_⟩
        simpa [c', show c.1.1 - 1 + 1 = c.1.1 by omega] using hfalse
      have hadj : (gridGraph segs).Adj (some c) (some c') := by
        rw [gridGraph_adj_iff]
        refine ⟨fun heq => ?_, Or.inr hstep⟩
        have := congrArg (fun o => o.map (fun x => x.1.1)) heq
        simp only [Option.map_some, Option.some.injEq, c'] at this
        omega
      have hc'_supp : some c' ∈ C.supp := by
        rw [C.mem_supp_iff]
        exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans
          ((C.mem_supp_iff (some c)).mp hc_supp)
      have hle := hcol_all c' hc'_supp rfl
      dsimp [c'] at hle; omega
  exact ⟨c, hc_supp, hrow_all, hcol_all, hh, hv⟩

/-- Every non-exterior connected component `C` of `gridGraph segs` has a cell in its maximum row
that is leftmost in that row; both its top wall and left wall must be present. -/
theorem exists_max_row_min_col_cell {segs : SubdivisionInput}
    {C : (gridGraph segs).ConnectedComponent}
    (hCne : C ≠ (gridGraph segs).connectedComponentMk none) :
    ∃ c : GridCell segs, some c ∈ C.supp ∧
      (∀ c' : GridCell segs, some c' ∈ C.supp → c'.2.1 ≤ c.2.1) ∧
      (∀ c' : GridCell segs, some c' ∈ C.supp → c'.2 = c.2 → c.1.1 ≤ c'.1.1) ∧
      hWall segs c.1.1 (c.2.1 + 1) = true ∧ vWall segs c.1.1 c.2.1 = true := by
  classical
  let S : Finset (GridCell segs) := Finset.univ.filter fun c => some c ∈ C.supp
  have hSne : S.Nonempty := by
    obtain ⟨u, hu⟩ := C.nonempty_supp
    cases u with
    | none => exact absurd ((C.mem_supp_iff none).mp hu).symm hCne
    | some c => exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
  obtain ⟨c0, hc0S, hmaxRow⟩ := S.exists_max_image (fun c => c.2.1) hSne
  let R : Finset (GridCell segs) := S.filter fun c => c.2 = c0.2
  have hRne : R.Nonempty := ⟨c0, Finset.mem_filter.mpr ⟨hc0S, rfl⟩⟩
  obtain ⟨c, hcR, hminCol⟩ := R.exists_min_image (fun c => c.1.1) hRne
  have hcS : c ∈ S := (Finset.mem_filter.mp hcR).1
  have hc_row : c.2 = c0.2 := (Finset.mem_filter.mp hcR).2
  have hc_supp : some c ∈ C.supp := (Finset.mem_filter.mp hcS).2
  have hrow_all : ∀ c' : GridCell segs, some c' ∈ C.supp → c'.2.1 ≤ c.2.1 := fun c' hc' => by
    rw [hc_row]; exact hmaxRow c' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'⟩)
  have hcol_all : ∀ c' : GridCell segs, some c' ∈ C.supp → c'.2 = c.2 → c.1.1 ≤ c'.1.1 :=
    fun c' hc' hreq => hminCol c'
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'⟩, hreq.trans hc_row⟩)
  have hh : hWall segs c.1.1 (c.2.1 + 1) = true := by
    by_contra hne
    have hfalse : hWall segs c.1.1 (c.2.1 + 1) = false := by
      cases h : hWall segs c.1.1 (c.2.1 + 1) <;> simp_all
    by_cases hjtop : c.2.1 + 1 = yCount segs
    · have hfalse' : hWall segs c.1.1 (yCount segs) = false := by
        simpa [hjtop] using hfalse
      have hadj : (gridGraph segs).Adj (some c) none := by
        rw [gridGraph_adj_iff]
        exact ⟨by simp, Or.inl (Or.inr (Or.inr (Or.inr ⟨hjtop, hfalse'⟩)))⟩
      have hreach := (C.mem_supp_iff (some c)).mp hc_supp
      exact hCne (hreach.symm.trans (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable))
    · have hlt : c.2.1 + 1 < yCount segs := by have := c.2.isLt; omega
      let c' : GridCell segs := (c.1, ⟨c.2.1 + 1, hlt⟩)
      have hstep : gridStep segs (some c) (some c') := by
        right; exact ⟨rfl, rfl, hfalse⟩
      have hadj : (gridGraph segs).Adj (some c) (some c') := by
        rw [gridGraph_adj_iff]
        refine ⟨fun heq => ?_, Or.inl hstep⟩
        have := congrArg (fun o => o.map (fun x => x.2.1)) heq
        simp only [Option.map_some, Option.some.injEq, c'] at this
        omega
      have hc'_supp : some c' ∈ C.supp := by
        rw [C.mem_supp_iff]
        exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans
          ((C.mem_supp_iff (some c)).mp hc_supp)
      have hle := hrow_all c' hc'_supp
      dsimp [c'] at hle; omega
  have hv : vWall segs c.1.1 c.2.1 = true := by
    by_contra hne
    have hfalse : vWall segs c.1.1 c.2.1 = false := by
      cases h : vWall segs c.1.1 c.2.1 <;> simp_all
    by_cases hi0 : c.1.1 = 0
    · have hadj : (gridGraph segs).Adj (some c) none := by
        rw [gridGraph_adj_iff]
        exact ⟨by simp, Or.inl (Or.inl ⟨hi0, hi0 ▸ hfalse⟩)⟩
      have hreach := (C.mem_supp_iff (some c)).mp hc_supp
      exact hCne (hreach.symm.trans (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable))
    · let c' : GridCell segs := (⟨c.1.1 - 1, by omega⟩, c.2)
      have hstep : gridStep segs (some c') (some c) := by
        left; refine ⟨by dsimp [c']; omega, rfl, ?_⟩
        simpa [c', show c.1.1 - 1 + 1 = c.1.1 by omega] using hfalse
      have hadj : (gridGraph segs).Adj (some c) (some c') := by
        rw [gridGraph_adj_iff]
        refine ⟨fun heq => ?_, Or.inr hstep⟩
        have := congrArg (fun o => o.map (fun x => x.1.1)) heq
        simp only [Option.map_some, Option.some.injEq, c'] at this
        omega
      have hc'_supp : some c' ∈ C.supp := by
        rw [C.mem_supp_iff]
        exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans
          ((C.mem_supp_iff (some c)).mp hc_supp)
      have hle := hcol_all c' hc'_supp rfl
      dsimp [c'] at hle; omega
  exact ⟨c, hc_supp, hrow_all, hcol_all, hh, hv⟩

/-! ### 3. `RP3SAT` Non-Crossing Port Order and Capacity Lemmas -/

/-- For any two same-side clauses `c₁, c₂` with `c₁.height < c₂.height` in a valid `RP3SAT`
instance, every variable `v` touched by `c₂` lies strictly outside `(c₁.v1, c₁.v3)` and, if it
equals `c₁.v1` or `c₁.v3`, its port rank is strictly outside `c₁`'s span. -/
theorem rp3_clause_nonCrossing_port {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c₁ c₂ : RP3SATClause} (hc₁ : c₁ ∈ φ.clauses) (hc₂ : c₂ ∈ φ.clauses)
    (hside : c₁.side = c₂.side) (hh : c₁.height < c₂.height)
    {v : ℕ} (hv : clauseTouches c₂ v = true) :
    v < c₁.v1 ∨ (v = c₁.v1 ∧ portRank φ v c₂ < portRank φ v c₁) ∨
    (v = c₁.v3 ∧ portRank φ v c₁ < portRank φ v c₂) ∨ c₁.v3 < v := by
  rcases portRank_nonCrossing hval hc₁ hc₂ hside hh hv with (h | h) | (h | h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

/-- Same-side distinct clauses at equal height have strictly disjoint variable intervals. -/
theorem rp3_clause_sameHeight_disjoint {φ : RP3SATInstance} (hval : IsValidRP3SAT φ)
    {c₁ c₂ : RP3SATClause} (hc₁ : c₁ ∈ φ.clauses) (hc₂ : c₂ ∈ φ.clauses)
    (hne : c₁ ≠ c₂) (hside : c₁.side = c₂.side) (hh : c₁.height = c₂.height) :
    c₁.v3 < c₂.v1 ∨ c₂.v3 < c₁.v1 := by
  have hnc := nonCrossing_of_mem hval hc₁ hc₂ hne
  rcases hnc with h | h | h | ⟨hgt, _⟩ | ⟨hgt, _⟩
  · exact absurd hside h
  · exact Or.inl h
  · exact Or.inr h
  · omega
  · omega

/-- For any variable `v` in a valid `RP3SAT` instance with `m = φ.clauses.length`, at least one of
its two sides (`true` or `false`) never uses port rank `m - 1`. -/
theorem rp3_exists_unused_last_port {φ : RP3SATInstance} (hval : IsValidRP3SAT φ) (v : ℕ) :
    (∀ c ∈ φ.clauses, c.side = true → clauseTouches c v = true →
      portRank φ v c + 1 < φ.clauses.length) ∨
    (∀ c ∈ φ.clauses, c.side = false → clauseTouches c v = true →
      portRank φ v c + 1 < φ.clauses.length) := by
  have hsum : (φ.clauses.filter fun c => c.side == true && clauseTouches c v).length +
      (φ.clauses.filter fun c => c.side == false && clauseTouches c v).length ≤
      φ.clauses.length := by
    induction φ.clauses with
    | nil => simp
    | cons c rest ih =>
      simp only [List.filter_cons, List.length_cons]
      cases hc : c.side <;> cases ht : clauseTouches c v <;> simp_all <;> omega
  have hm : 1 ≤ φ.clauses.length := hval.2.1
  have hrank_lt : ∀ (s : Bool) (c : RP3SATClause), c ∈ φ.clauses → c.side = s →
      clauseTouches c v = true →
      portRank φ v c < (φ.clauses.filter fun c' => c'.side == s && clauseTouches c' v).length := by
    intro s c hc hs ht
    have hsub : (φ.clauses.filter fun c' =>
        (c'.side == c.side) && clauseTouches c' v && portLt v c' c).Sublist
        (φ.clauses.filter fun c' => c'.side == s && clauseTouches c' v) := by
      subst hs
      clear hsum hm hval hc ht
      induction φ.clauses with
      | nil => simp
      | cons a as ih =>
        simp only [List.filter_cons]
        cases h1 : (a.side == c.side && clauseTouches a v)
        · simp [ih]
        · cases h2 : portLt v a c
          · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            exact List.Sublist.cons a ih
          · simp only [Bool.and_true, ↓reduceIte]
            exact List.Sublist.cons_cons a ih
    have hirrefl : portLt v c c = false := by
      rcases hval.2.2.2.1 c hc with ⟨hv1, hv2, _, _⟩
      rw [portLt_eq]
      by_cases h3 : v = c.v3
      · subst h3; simp
      · by_cases h2 : v = c.v2
        · subst h2; simp [h3, show c.v2 ≠ c.v1 by omega]
        · simp [h3, h2]
    have hnot : c ∉ φ.clauses.filter (fun c' =>
        (c'.side == c.side) && clauseTouches c' v && portLt v c' c) := by
      simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq, not_and]
      intro _ _ hlt
      exact absurd hlt (by rw [hirrefl]; decide)
    have hmem : c ∈ φ.clauses.filter (fun c' => c'.side == s && clauseTouches c' v) := by
      simp [hc, hs, ht]
    have hne : (φ.clauses.filter fun c' =>
        (c'.side == c.side) && clauseTouches c' v && portLt v c' c) ≠
        (φ.clauses.filter fun c' => c'.side == s && clauseTouches c' v) := fun heq =>
      hnot (heq ▸ hmem)
    have hlt_len : (φ.clauses.filter fun c' =>
        (c'.side == c.side) && clauseTouches c' v && portLt v c' c).length <
        (φ.clauses.filter fun c' => c'.side == s && clauseTouches c' v).length := by
      have hle := hsub.length_le
      by_contra hge
      exact hne (hsub.eq_of_length (by omega))
    exact hlt_len
  by_cases htop : (φ.clauses.filter fun c => c.side == true && clauseTouches c v).length <
      φ.clauses.length
  · left
    intro c hc hs ht
    have := hrank_lt true c hc hs ht
    omega
  · right
    intro c hc hs ht
    have := hrank_lt false c hc hs ht
    omega

/-! ### 4. Decidable `IsValidRP3SAT` and Polynomial-Time Subdivision Builders -/

/-- Extensional function rewrite helper for `ComputableInPolyTime` avoiding kernel `whnf` blowup. -/
theorem polyTime_of_fun_eq {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hg : ComputableInPolyTime g encIn encOut) (h : ∀ x, f x = g x) :
    ComputableInPolyTime f encIn encOut :=
  (funext h) ▸ hg

/-- Boolean checker for `ClauseValid`. -/
@[expose] def clauseValidBool (numVars : ℕ) (c : RP3SATClause) : Bool :=
  decide (c.v1 < c.v2) && decide (c.v2 < c.v3) && decide (c.v3 < numVars) && decide (1 ≤ c.height)

/-- Boolean checker for `ClausesNonCrossing`. -/
@[expose] def clausesNonCrossingBool (c1 c2 : RP3SATClause) : Bool :=
  !(c1.side == c2.side) ||
  decide (c1.v3 < c2.v1) || decide (c2.v3 < c1.v1) ||
  (decide (c1.height < c2.height) &&
    !(decide (c1.v1 < c2.v1) && decide (c2.v1 < c1.v3)) &&
    !(decide (c1.v1 < c2.v2) && decide (c2.v2 < c1.v3)) &&
    !(decide (c1.v1 < c2.v3) && decide (c2.v3 < c1.v3))) ||
  (decide (c2.height < c1.height) &&
    !(decide (c2.v1 < c1.v1) && decide (c1.v1 < c2.v3)) &&
    !(decide (c2.v1 < c1.v2) && decide (c1.v2 < c2.v3)) &&
    !(decide (c2.v1 < c1.v3) && decide (c1.v3 < c2.v3)))

/-- Boolean checker for `IsValidRP3SAT`. -/
@[expose] def isValidRP3SATBool (φ : RP3SATInstance) : Bool :=
  decide (1 ≤ φ.numVars) && decide (1 ≤ φ.clauses.length) &&
  (φ.clauses.all (clauseValidBool φ.numVars)) &&
  (φ.clauses.zipIdx.all fun p =>
    φ.clauses.zipIdx.all fun q =>
      decide (p.2 = q.2) || (!(decide (p.1 = q.1)) && clausesNonCrossingBool p.1 q.1))

theorem clauseValidBool_eq_true_iff (n : ℕ) (c : RP3SATClause) :
    clauseValidBool n c = true ↔ ClauseValid n c := by
  simp [clauseValidBool, clauseValid_iff, Bool.and_eq_true, and_assoc]

theorem clausesNonCrossingBool_eq_true_iff (c1 c2 : RP3SATClause) :
    clausesNonCrossingBool c1 c2 = true ↔ ClausesNonCrossing c1 c2 := by
  simp only [clausesNonCrossingBool, clausesNonCrossing_iff, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq, Bool.and_eq_false_iff,
    decide_eq_false_iff_not, not_and, or_assoc, and_assoc, not_lt]
  have hiff : ∀ a b c : ℕ, (b ≤ a ∨ c ≤ b) ↔ (a < b → c ≤ b) := fun a b c => by omega
  simp only [hiff]

theorem isValidRP3SATBool_eq_true_iff (φ : RP3SATInstance) :
    isValidRP3SATBool φ = true ↔ IsValidRP3SAT φ := by
  simp only [isValidRP3SATBool, isValidRP3SAT_iff, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, clauseValidBool_eq_true_iff, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, clausesNonCrossingBool_eq_true_iff]
  constructor
  · rintro ⟨⟨⟨hn, hm⟩, hcv⟩, hpw⟩
    have hidx : ∀ i j (hi : i < φ.clauses.length) (hj : j < φ.clauses.length), i ≠ j →
        φ.clauses[i]'hi ≠ φ.clauses[j]'hj ∧
        ClausesNonCrossing (φ.clauses[i]'hi) (φ.clauses[j]'hj) := by
      intro i j hi hj hij
      have h1 : (φ.clauses[i]'hi, i) ∈ φ.clauses.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?]; simp [hi]
      have h2 : (φ.clauses[j]'hj, j) ∈ φ.clauses.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?]; simp [hj]
      rcases hpw _ h1 _ h2 with h | h
      · exact absurd h hij
      · exact h
    refine ⟨hn, hm, List.pairwise_iff_getElem.mpr fun i j hi hj hij => (hidx i j hi hj hij.ne).1,
      hcv, List.pairwise_iff_getElem.mpr fun i j hi hj hij => (hidx i j hi hj hij.ne).2⟩
  · rintro ⟨hn, hm, hnd, hcv, hpw⟩
    refine ⟨⟨⟨hn, hm⟩, hcv⟩, fun p hp q hq => ?_⟩
    rw [List.mem_zipIdx_iff_getElem?] at hp hq
    have hpi : p.2 < φ.clauses.length := by
      by_contra hge; rw [List.getElem?_eq_none (by omega)] at hp; simp at hp
    have hqi : q.2 < φ.clauses.length := by
      by_contra hge; rw [List.getElem?_eq_none (by omega)] at hq; simp at hq
    rw [List.getElem?_eq_getElem hpi, Option.some.injEq] at hp
    rw [List.getElem?_eq_getElem hqi, Option.some.injEq] at hq
    by_cases heq : p.2 = q.2
    · exact Or.inl heq
    · right
      rcases lt_or_gt_of_ne heq with hlt | hgt
      · exact ⟨hp ▸ hq ▸ List.pairwise_iff_getElem.mp hnd _ _ hpi hqi hlt,
          hp ▸ hq ▸ List.pairwise_iff_getElem.mp hpw _ _ hpi hqi hlt⟩
      · have h1 := List.pairwise_iff_getElem.mp hnd _ _ hqi hpi hgt
        have h2 := List.pairwise_iff_getElem.mp hpw _ _ hqi hpi hgt
        refine ⟨hp ▸ hq ▸ Ne.symm h1, hp ▸ hq ▸ ?_⟩
        rcases h2 with h | h | h | h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

@[fun_prop] theorem computableInPolyTime_point :
    ComputableInPolyTime (fun p : ℤ × ℤ => (p : Point)) (encPair encIntBin encIntBin) encPoint :=
  ComputableInPolyTime.id'.of_enc_eq fun _ => rfl

@[fun_prop] theorem computableInPolyTime_segPair :
    ComputableInPolyTime (fun p : Point × Point => (p : SegmentInput))
      (encPair encPoint encPoint) encSegmentInput :=
  ComputableInPolyTime.id'.of_enc_eq fun _ => rfl

theorem computableInPolyTime_hSeg {γ : Type} {encIn : γ ↪ List Bool}
    {x₁ x₂ y : γ → ℤ}
    (hx₁ : ComputableInPolyTime x₁ encIn encIntBin)
    (hx₂ : ComputableInPolyTime x₂ encIn encIntBin)
    (hy : ComputableInPolyTime y encIn encIntBin) :
    ComputableInPolyTime (fun g => hSeg (x₁ g) (x₂ g) (y g)) encIn encSegmentInput :=
  polyTime_of_fun_eq
    (computableInPolyTime_segPair.comp
      ((computableInPolyTime_point.comp (hx₁.prod hy)).prod
        (computableInPolyTime_point.comp (hx₂.prod hy))))
    fun _ => rfl

theorem computableInPolyTime_vSeg {γ : Type} {encIn : γ ↪ List Bool}
    {x y₁ y₂ : γ → ℤ}
    (hx : ComputableInPolyTime x encIn encIntBin)
    (hy₁ : ComputableInPolyTime y₁ encIn encIntBin)
    (hy₂ : ComputableInPolyTime y₂ encIn encIntBin) :
    ComputableInPolyTime (fun g => vSeg (x g) (y₁ g) (y₂ g)) encIn encSegmentInput :=
  polyTime_of_fun_eq
    (computableInPolyTime_segPair.comp
      ((computableInPolyTime_point.comp (hx.prod hy₁)).prod
        (computableInPolyTime_point.comp (hx.prod hy₂))))
    fun _ => rfl

theorem computableInPolyTime_rectSegs {γ : Type} {encIn : γ ↪ List Bool}
    {x₁ x₂ y₁ y₂ : γ → ℤ}
    (hx₁ : ComputableInPolyTime x₁ encIn encIntBin)
    (hx₂ : ComputableInPolyTime x₂ encIn encIntBin)
    (hy₁ : ComputableInPolyTime y₁ encIn encIntBin)
    (hy₂ : ComputableInPolyTime y₂ encIn encIntBin) :
    ComputableInPolyTime (fun g => rectSegs (x₁ g) (x₂ g) (y₁ g) (y₂ g))
      encIn (encList encSegmentInput) :=
  (computableInPolyTime_hSeg hx₁ hx₂ hy₁).cons'
    ((computableInPolyTime_hSeg hx₁ hx₂ hy₂).cons'
      ((computableInPolyTime_vSeg hx₁ hy₁ hy₂).cons'
        ((computableInPolyTime_vSeg hx₂ hy₁ hy₂).cons' (ComputableInPolyTime.const []))))

theorem computableInPolyTime_mkSubdivisionTarget {γ : Type} {encIn : γ ↪ List Bool}
    {segs : γ → SubdivisionInput} {k : γ → ℕ}
    (hsegs : ComputableInPolyTime segs encIn encSubdivision)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun g => SubdivisionTargetInstance.mk (segs g) (k g))
      encIn encSubdivisionTarget := by
  have hk_bin : ComputableInPolyTime k encIn encNat :=
    polyTime_of_fun_eq
      (ComputableInPolyTime.intBin_toNat.comp
        (ComputableInPolyTime.intBin_natCast_unary.comp hk))
      fun _ => by simp only [Function.comp_apply, Int.toNat_natCast]
  exact encSubdivisionTarget_mk_polyTime hsegs hk_bin

theorem computableInPolyTime_subdivision_of_list {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → List SegmentInput}
    (hf : ComputableInPolyTime f encIn (encList encSegmentInput)) :
    ComputableInPolyTime f encIn encSubdivision :=
  hf.of_enc_eq fun _ => rfl

@[fun_prop] theorem computableInPolyTime_clauseValidBool :
    ComputableInPolyTime (fun p : ℕ × RP3SATClause => clauseValidBool p.1 p.2)
      (encPair encUnary encRP3SATClause) encBool := by
  let E := encPair encUnary encRP3SATClause
  have hn : ComputableInPolyTime (fun p : ℕ × RP3SATClause => p.1) E encUnary :=
    ComputableInPolyTime.fst _ _
  have hc : ComputableInPolyTime (fun p : ℕ × RP3SATClause => p.2) E encRP3SATClause :=
    ComputableInPolyTime.snd _ _
  have hv1 := computableInPolyTime_rp3Clause_v1.comp hc
  have hv2 := computableInPolyTime_rp3Clause_v2.comp hc
  have hv3 := computableInPolyTime_rp3Clause_v3.comp hc
  have hh := computableInPolyTime_rp3Clause_height.comp hc
  exact polyTime_of_fun_eq
    ((((ComputableInPolyTime.unary_lt' hv1 hv2).bool_and'
      (ComputableInPolyTime.unary_lt' hv2 hv3)).bool_and'
      (ComputableInPolyTime.unary_lt' hv3 hn)).bool_and'
      (ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 1) hh))
    fun _ => by simp only [clauseValidBool, Function.comp_apply]

@[fun_prop] theorem computableInPolyTime_clausesNonCrossingBool :
    ComputableInPolyTime (fun p : RP3SATClause × RP3SATClause => clausesNonCrossingBool p.1 p.2)
      (encPair encRP3SATClause encRP3SATClause) encBool := by
  let E := encPair encRP3SATClause encRP3SATClause
  have h1 : ComputableInPolyTime (fun p : RP3SATClause × RP3SATClause => p.1) E encRP3SATClause :=
    ComputableInPolyTime.fst _ _
  have h2 : ComputableInPolyTime (fun p : RP3SATClause × RP3SATClause => p.2) E encRP3SATClause :=
    ComputableInPolyTime.snd _ _
  have a1 := computableInPolyTime_rp3Clause_v1.comp h1
  have a2 := computableInPolyTime_rp3Clause_v2.comp h1
  have a3 := computableInPolyTime_rp3Clause_v3.comp h1
  have ah := computableInPolyTime_rp3Clause_height.comp h1
  have as := computableInPolyTime_rp3Clause_side.comp h1
  have b1 := computableInPolyTime_rp3Clause_v1.comp h2
  have b2 := computableInPolyTime_rp3Clause_v2.comp h2
  have b3 := computableInPolyTime_rp3Clause_v3.comp h2
  have bh := computableInPolyTime_rp3Clause_height.comp h2
  have bs := computableInPolyTime_rp3Clause_side.comp h2
  have hside : ComputableInPolyTime
      (fun p : RP3SATClause × RP3SATClause => !(p.1.side == p.2.side)) E encBool :=
    polyTime_of_fun_eq (ComputableInPolyTime.bool_not.comp (as.decide_eq' bs)) fun p => by
      dsimp only [Function.comp_apply]
      congr 1
  have hd1 := ComputableInPolyTime.unary_lt' a3 b1
  have hd2 := ComputableInPolyTime.unary_lt' b3 a1
  have hnot_in := fun (l x r : RP3SATClause × RP3SATClause → ℕ)
      (hl : ComputableInPolyTime l E encUnary) (hx : ComputableInPolyTime x E encUnary)
      (hr : ComputableInPolyTime r E encUnary) =>
    ComputableInPolyTime.bool_not.comp
      ((ComputableInPolyTime.unary_lt' hl hx).bool_and' (ComputableInPolyTime.unary_lt' hx hr))
  have hc12 :=
    (((ComputableInPolyTime.unary_lt' ah bh).bool_and' (hnot_in _ _ _ a1 b1 a3)).bool_and'
      (hnot_in _ _ _ a1 b2 a3)).bool_and' (hnot_in _ _ _ a1 b3 a3)
  have hc21 :=
    (((ComputableInPolyTime.unary_lt' bh ah).bool_and' (hnot_in _ _ _ b1 a1 b3)).bool_and'
      (hnot_in _ _ _ b1 a2 b3)).bool_and' (hnot_in _ _ _ b1 a3 b3)
  exact polyTime_of_fun_eq ((((hside.bool_or' hd1).bool_or' hd2).bool_or' hc12).bool_or' hc21)
    fun _ => by simp only [clausesNonCrossingBool, Function.comp_apply]

@[fun_prop] theorem computableInPolyTime_isValidRP3SATBool :
    ComputableInPolyTime isValidRP3SATBool encRP3SAT encBool := by
  have hn := computableInPolyTime_rp3_numVars
  have hcs := computableInPolyTime_rp3_clauses
  have h1 := ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 1) hn
  have h2 := ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 1)
    ((ComputableInPolyTime.length_list encRP3SATClause).comp hcs)
  have h3 : ComputableInPolyTime
      (fun φ : RP3SATInstance => φ.clauses.all (clauseValidBool φ.numVars)) encRP3SAT encBool := by
    apply ComputableInPolyTime.allWithInput hcs
    exact computableInPolyTime_clauseValidBool.comp
      ((hn.comp (ComputableInPolyTime.fst encRP3SAT encRP3SATClause)).prod
        (ComputableInPolyTime.snd encRP3SAT encRP3SATClause))
  have hzip : ComputableInPolyTime
      (fun φ : RP3SATInstance => φ.clauses.zipIdx)
      encRP3SAT (encList (encPair encRP3SATClause encUnary)) :=
    (ComputableInPolyTime.zipIdx encRP3SATClause).comp hcs
  have h4 : ComputableInPolyTime
      (fun φ : RP3SATInstance =>
        φ.clauses.zipIdx.all fun p =>
          φ.clauses.zipIdx.all fun q =>
            decide (p.2 = q.2) || (!(decide (p.1 = q.1)) && clausesNonCrossingBool p.1 q.1))
      encRP3SAT encBool := by
    apply ComputableInPolyTime.allWithInput hzip
    let E1 := encPair encRP3SAT (encPair encRP3SATClause encUnary)
    apply ComputableInPolyTime.allWithInput
      (hzip.comp (ComputableInPolyTime.fst encRP3SAT (encPair encRP3SATClause encUnary)))
    let E2 := encPair E1 (encPair encRP3SATClause encUnary)
    have hp1 : ComputableInPolyTime
        (fun r : (RP3SATInstance × (RP3SATClause × ℕ)) × (RP3SATClause × ℕ) => r.1.2.1)
        E2 encRP3SATClause :=
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp
        (ComputableInPolyTime.fst E1 (encPair encRP3SATClause encUnary))
    have hp2 : ComputableInPolyTime
        (fun r : (RP3SATInstance × (RP3SATClause × ℕ)) × (RP3SATClause × ℕ) => r.1.2.2)
        E2 encUnary :=
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)).comp
        (ComputableInPolyTime.fst E1 (encPair encRP3SATClause encUnary))
    have hq1 : ComputableInPolyTime
        (fun r : (RP3SATInstance × (RP3SATClause × ℕ)) × (RP3SATClause × ℕ) => r.2.1)
        E2 encRP3SATClause :=
      (ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.snd E1 (encPair encRP3SATClause encUnary))
    have hq2 : ComputableInPolyTime
        (fun r : (RP3SATInstance × (RP3SATClause × ℕ)) × (RP3SATClause × ℕ) => r.2.2)
        E2 encUnary :=
      (ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.snd E1 (encPair encRP3SATClause encUnary))
    have heq_idx := hp2.decide_eq' hq2
    have hne_c := ComputableInPolyTime.bool_not.comp (hp1.decide_eq' hq1)
    have hnc := computableInPolyTime_clausesNonCrossingBool.comp (hp1.prod hq1)
    exact polyTime_of_fun_eq (heq_idx.bool_or' (hne_c.bool_and' hnc)) fun _ => by
      simp only [Function.comp_apply]
  exact polyTime_of_fun_eq (((h1.bool_and' h2).bool_and' h3).bool_and' h4) fun _ => by
    simp only [isValidRP3SATBool, Function.comp_apply]

end Papers.arxiv_1809_07214
