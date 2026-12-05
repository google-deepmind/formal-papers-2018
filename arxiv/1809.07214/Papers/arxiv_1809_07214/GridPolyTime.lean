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

public import CslibFrontier.Computability.Complexity.Classes.ApproximationSchemes
public import Papers.arxiv_1809_07214.GridStabbing

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Hanan Grid Extraction and Stabbing Optimization Problem

Provides polynomial-time computable Hanan-grid face extraction, vertex-face incidence testing,
and the canonical `Cslib.Complexity.NPOptimizationProblem` formulation `stabbingOptProblem` for
`(P1)` `Stabbing-Subdivision` in arXiv:1809.07214.

## Main definitions

* `allGridCells`, `cellAdjBool`, `cellTouchesExtBool`, `reachStep`, `extCells`, `compCells`,
  `boundedFaceCells`, `vertexStabsFaceCells`: computable Hanan-grid BFS and face extraction.
* `IsVertexStabbingRoute`, `checkVertexStabbingRoute`: feasibility predicate and poly-time checker.
* `stabbingOptProblem`: canonical `Cslib.Complexity.NPOptimizationProblem` for stabbing all bounded
  rectilinear faces by subdivision vertices.

## Main results

* `computableInPolyTime_xCoords`, `computableInPolyTime_yCoords`,
  `computableInPolyTime_boundedFaceCells`, `computableInPolyTime_vertexStabsFaceCells`:
  polynomial-time certificates on multi-tape Turing machines.
* `mem_boundedFaceCells_iff`: exact bijection between `boundedFaceCells segs` and bounded
  connected components of `gridGraph segs`.
* `stabbingOptProblem_isApproximate_real`: every `k`-approximate solution of `stabbingOptProblem`
  is `k`-approximate against all real-plane stabbing sets `S : Finset (ℝ × ℝ)`.
-/

public section

namespace Papers.arxiv_1809_07214

open Cslib.Orthogonal Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Polynomial-Time Coordinate Sorting and Basic Subdivision Primitives -/

/-- Sort and deduplicate an integer list using insertion sort and equality deduplication. -/
@[expose] def sortedUniqueInt (l : List ℤ) : List ℤ :=
  (l.insertionSort (· ≤ ·)).eraseDupsBy (fun a b => decide (a = b))

private theorem list_eq_of_pairwise_lt_of_mem_iff {l₁ l₂ : List ℤ}
    (h1 : l₁.Pairwise (· < ·)) (h2 : l₂.Pairwise (· < ·))
    (hmem : ∀ z, z ∈ l₁ ↔ z ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs => exact absurd ((hmem b).mpr List.mem_cons_self) (by simp)
  | cons a as ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).mp List.mem_cons_self) (by simp)
    | cons b bs =>
      rw [List.pairwise_cons] at h1 h2
      have hab : a = b := by
        have ha : a ∈ b :: bs := (hmem a).mp List.mem_cons_self
        have hb : b ∈ a :: as := (hmem b).mpr List.mem_cons_self
        rcases List.mem_cons.mp ha with rfl | ha'
        · rfl
        · rcases List.mem_cons.mp hb with rfl | hb'
          · rfl
          · exfalso; linarith [h1.1 b hb', h2.1 a ha']
      subst hab
      congr 1
      apply ih h1.2 h2.2
      intro z
      constructor
      · intro hz
        have hz' : z ∈ a :: bs := (hmem z).mp (List.mem_cons_of_mem a hz)
        rcases List.mem_cons.mp hz' with rfl | hz''
        · exact absurd (h1.1 z hz) (lt_irrefl _)
        · exact hz''
      · intro hz
        have hz' : z ∈ a :: as := (hmem z).mpr (List.mem_cons_of_mem a hz)
        rcases List.mem_cons.mp hz' with rfl | hz''
        · exact absurd (h2.1 z hz) (lt_irrefl _)
        · exact hz''

private theorem sortedUniqueInt_pairwise_lt (l : List ℤ) :
    (sortedUniqueInt l).Pairwise (· < ·) := by
  have hle : (l.insertionSort (· ≤ ·)).Pairwise (· ≤ ·) := List.pairwise_insertionSort (· ≤ ·) l
  have hsub := List.eraseDupsBy_sublist (r :=
    fun a b : ℤ => decide (a = b)) (l.insertionSort (· ≤ ·))
  have hle' : (sortedUniqueInt l).Pairwise (· ≤ ·) := hle.sublist hsub
  have hnd : (sortedUniqueInt l).Nodup := List.nodup_eraseDupsBy_eq _
  exact (hle'.and hnd).imp fun h => lt_of_le_of_ne h.1 h.2

private theorem mem_sortedUniqueInt_iff (l : List ℤ) (z : ℤ) :
    z ∈ sortedUniqueInt l ↔ z ∈ l := by
  rw [sortedUniqueInt, List.mem_eraseDupsBy_eq, List.mem_insertionSort]

/-- `xCoords segs` agrees identically with the poly-time computable `sortedUniqueInt` pipeline. -/
theorem xCoords_eq_sortedUniqueInt (segs : SubdivisionInput) :
    xCoords segs = sortedUniqueInt (segs.flatMap fun s => [s.1.1, s.2.1]) := by
  apply list_eq_of_pairwise_lt_of_mem_iff (xCoords_pairwise_lt segs) (sortedUniqueInt_pairwise_lt _)
  intro z
  rw [mem_xCoords_iff, mem_sortedUniqueInt_iff]
  simp [List.mem_flatMap]

/-- `yCoords segs` agrees identically with the poly-time computable `sortedUniqueInt` pipeline. -/
theorem yCoords_eq_sortedUniqueInt (segs : SubdivisionInput) :
    yCoords segs = sortedUniqueInt (segs.flatMap fun s => [s.1.2, s.2.2]) := by
  apply list_eq_of_pairwise_lt_of_mem_iff (yCoords_pairwise_lt segs) (sortedUniqueInt_pairwise_lt _)
  intro z
  rw [mem_yCoords_iff, mem_sortedUniqueInt_iff]
  simp [List.mem_flatMap]

private theorem computableInPolyTime_sortedUniqueInt {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → List ℤ} (hf : ComputableInPolyTime f encIn (encList encIntBin)) :
    ComputableInPolyTime (fun x => sortedUniqueInt (f x)) encIn (encList encIntBin) := by
  have hsort : ComputableInPolyTime (fun x => (f x).insertionSort (· ≤ ·))
      encIn (encList encIntBin) := by
    apply ComputableInPolyTime.insertionSortWithInput hf
    have h1 : ComputableInPolyTime (fun p : (γ × ℤ) × ℤ => p.1.2)
        (encCapturedComparison encIn encIntBin) encIntBin :=
      (ComputableInPolyTime.snd encIn encIntBin).comp
        (ComputableInPolyTime.fst (encPair encIn encIntBin) encIntBin)
    have h2 : ComputableInPolyTime (fun p : (γ × ℤ) × ℤ => p.2)
        (encCapturedComparison encIn encIntBin) encIntBin :=
      ComputableInPolyTime.snd (encPair encIn encIntBin) encIntBin
    exact ComputableInPolyTime.intBin_le' h1 h2
  apply ComputableInPolyTime.eraseDupsByWithInput hsort
  have h1 : ComputableInPolyTime (fun p : (γ × ℤ) × ℤ => p.1.2)
      (encPair (encPair encIn encIntBin) encIntBin) encIntBin :=
    (ComputableInPolyTime.snd encIn encIntBin).comp
      (ComputableInPolyTime.fst (encPair encIn encIntBin) encIntBin)
  have h2 : ComputableInPolyTime (fun p : (γ × ℤ) × ℤ => p.2)
      (encPair (encPair encIn encIntBin) encIntBin) encIntBin :=
    ComputableInPolyTime.snd (encPair encIn encIntBin) encIntBin
  exact h1.decide_eq' h2

/-- `xCoords` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_xCoords :
    ComputableInPolyTime xCoords encSubdivision (encList encIntBin) := by
  have heq : xCoords = fun segs => sortedUniqueInt (segs.flatMap fun s => [s.1.1, s.2.1]) :=
    funext xCoords_eq_sortedUniqueInt
  rw [heq]
  apply computableInPolyTime_sortedUniqueInt
  have hpair : ComputableInPolyTime (fun p : SubdivisionInput × SegmentInput => [p.2.1.1, p.2.2.1])
      (encPair encSubdivision encSegmentInput) (encList encIntBin) := by
    have h1 : ComputableInPolyTime (fun p : SubdivisionInput × SegmentInput => p.2.1.1)
        (encPair encSubdivision encSegmentInput) encIntBin :=
      (ComputableInPolyTime.fst encIntBin encIntBin).comp
        ((ComputableInPolyTime.fst encPoint encPoint).comp
          (ComputableInPolyTime.snd encSubdivision encSegmentInput))
    have h2 : ComputableInPolyTime (fun p : SubdivisionInput × SegmentInput => p.2.2.1)
        (encPair encSubdivision encSegmentInput) encIntBin :=
      (ComputableInPolyTime.fst encIntBin encIntBin).comp
        ((ComputableInPolyTime.snd encPoint encPoint).comp
          (ComputableInPolyTime.snd encSubdivision encSegmentInput))
    exact h1.cons' (h2.cons' (ComputableInPolyTime.const []))
  exact ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.id' hpair

/-- `yCoords` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_yCoords :
    ComputableInPolyTime yCoords encSubdivision (encList encIntBin) := by
  have heq : yCoords = fun segs => sortedUniqueInt (segs.flatMap fun s => [s.1.2, s.2.2]) :=
    funext yCoords_eq_sortedUniqueInt
  rw [heq]
  apply computableInPolyTime_sortedUniqueInt
  have hpair : ComputableInPolyTime (fun p : SubdivisionInput × SegmentInput => [p.2.1.2, p.2.2.2])
      (encPair encSubdivision encSegmentInput) (encList encIntBin) := by
    have h1 : ComputableInPolyTime (fun p : SubdivisionInput × SegmentInput => p.2.1.2)
        (encPair encSubdivision encSegmentInput) encIntBin :=
      (ComputableInPolyTime.snd encIntBin encIntBin).comp
        ((ComputableInPolyTime.fst encPoint encPoint).comp
          (ComputableInPolyTime.snd encSubdivision encSegmentInput))
    have h2 : ComputableInPolyTime (fun p : SubdivisionInput × SegmentInput => p.2.2.2)
        (encPair encSubdivision encSegmentInput) encIntBin :=
      (ComputableInPolyTime.snd encIntBin encIntBin).comp
        ((ComputableInPolyTime.snd encPoint encPoint).comp
          (ComputableInPolyTime.snd encSubdivision encSegmentInput))
    exact h1.cons' (h2.cons' (ComputableInPolyTime.const []))
  exact ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.id' hpair

private theorem unary_add_one {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun x => f x + 1) encIn encUnary := by
  fun_prop

/-- `xCount` is computable in polynomial time in unary. -/
@[fun_prop]
theorem computableInPolyTime_xCount :
    ComputableInPolyTime xCount encSubdivision encUnary := by
  change ComputableInPolyTime (fun segs => (xCoords segs).length - 1) encSubdivision encUnary
  fun_prop

/-- `yCount` is computable in polynomial time in unary. -/
@[fun_prop]
theorem computableInPolyTime_yCount :
    ComputableInPolyTime yCount encSubdivision encUnary := by
  change ComputableInPolyTime (fun segs => (yCoords segs).length - 1) encSubdivision encUnary
  fun_prop

/-- `xInt` at a unary index is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_xInt :
    ComputableInPolyTime (fun p : SubdivisionInput × ℕ => xInt p.1 p.2)
      (encPair encSubdivision encUnary) encIntBin := by
  have heq : (fun p : SubdivisionInput × ℕ => xInt p.1 p.2) =
      fun p => (xCoords p.1).getD p.2 0 := funext fun p => xInt_eq p.1 p.2
  rw [heq]
  exact ComputableInPolyTime.listGetDWithInput
    (computableInPolyTime_xCoords.comp (ComputableInPolyTime.fst encSubdivision encUnary))
    (ComputableInPolyTime.snd encSubdivision encUnary) 0

/-- `yInt` at a unary index is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_yInt :
    ComputableInPolyTime (fun p : SubdivisionInput × ℕ => yInt p.1 p.2)
      (encPair encSubdivision encUnary) encIntBin := by
  have heq : (fun p : SubdivisionInput × ℕ => yInt p.1 p.2) =
      fun p => (yCoords p.1).getD p.2 0 := funext fun p => yInt_eq p.1 p.2
  rw [heq]
  exact ComputableInPolyTime.listGetDWithInput
    (computableInPolyTime_yCoords.comp (ComputableInPolyTime.fst encSubdivision encUnary))
    (ComputableInPolyTime.snd encSubdivision encUnary) 0

private theorem computableInPolyTime_intBin_min {γ : Type} {encIn : γ ↪ List Bool}
    {f g : γ → ℤ} (hf : ComputableInPolyTime f encIn encIntBin)
    (hg : ComputableInPolyTime g encIn encIntBin) :
    ComputableInPolyTime (fun x => min (f x) (g x)) encIn encIntBin := by
  have heq : (fun x => min (f x) (g x)) = fun x => if decide (f x ≤ g x) then f x else g x := by
    funext x; simp [min_def]
  rw [heq]
  exact (ComputableInPolyTime.intBin_le' hf hg).ite hf hg

private theorem computableInPolyTime_intBin_max {γ : Type} {encIn : γ ↪ List Bool}
    {f g : γ → ℤ} (hf : ComputableInPolyTime f encIn encIntBin)
    (hg : ComputableInPolyTime g encIn encIntBin) :
    ComputableInPolyTime (fun x => max (f x) (g x)) encIn encIntBin := by
  have heq : (fun x => max (f x) (g x)) = fun x => if decide (f x ≤ g x) then g x else f x := by
    funext x; simp [max_def]
  rw [heq]
  exact (ComputableInPolyTime.intBin_le' hf hg).ite hg hf

/-- `vWall` at unary indices `(i, j)` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_vWall :
    ComputableInPolyTime (fun p : SubdivisionInput × (ℕ × ℕ) => vWall p.1 p.2.1 p.2.2)
      (encPair encSubdivision (encPair encUnary encUnary)) encBool := by
  have heq : (fun p : SubdivisionInput × (ℕ × ℕ) => vWall p.1 p.2.1 p.2.2) =
      fun p => p.1.any fun s =>
        decide (s.1.1 = s.2.1) && decide (s.1.1 = xInt p.1 p.2.1) &&
        decide (min s.1.2 s.2.2 ≤ yInt p.1 p.2.2) &&
        decide (yInt p.1 (p.2.2 + 1) ≤ max s.1.2 s.2.2) := by
    funext p; simp [vWall_eq, Bool.and_assoc]
  rw [heq]
  apply ComputableInPolyTime.anyWithInput
    (ComputableInPolyTime.fst encSubdivision (encPair encUnary encUnary))
  let E := encPair (encPair encSubdivision (encPair encUnary encUnary)) encSegmentInput
  have hs11 : ComputableInPolyTime (fun q : (SubdivisionInput × (ℕ × ℕ)) × SegmentInput => q.2.1.1)
      E encIntBin := (ComputableInPolyTime.fst encIntBin encIntBin).comp
        ((ComputableInPolyTime.fst encPoint encPoint).comp (ComputableInPolyTime.snd _ _))
  have hs12 : ComputableInPolyTime (fun q : (SubdivisionInput × (ℕ × ℕ)) × SegmentInput => q.2.1.2)
      E encIntBin := (ComputableInPolyTime.snd encIntBin encIntBin).comp
        ((ComputableInPolyTime.fst encPoint encPoint).comp (ComputableInPolyTime.snd _ _))
  have hs21 : ComputableInPolyTime (fun q : (SubdivisionInput × (ℕ × ℕ)) × SegmentInput => q.2.2.1)
      E encIntBin := (ComputableInPolyTime.fst encIntBin encIntBin).comp
        ((ComputableInPolyTime.snd encPoint encPoint).comp (ComputableInPolyTime.snd _ _))
  have hs22 : ComputableInPolyTime (fun q : (SubdivisionInput × (ℕ × ℕ)) × SegmentInput => q.2.2.2)
      E encIntBin := (ComputableInPolyTime.snd encIntBin encIntBin).comp
        ((ComputableInPolyTime.snd encPoint encPoint).comp (ComputableInPolyTime.snd _ _))
  have hsegs : ComputableInPolyTime (fun q : (SubdivisionInput × (ℕ × ℕ)) × SegmentInput => q.1.1)
      E encSubdivision := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hi : ComputableInPolyTime (fun q : (SubdivisionInput × (ℕ × ℕ)) × SegmentInput => q.1.2.1)
      E encUnary := (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hj : ComputableInPolyTime (fun q : (SubdivisionInput × (ℕ × ℕ)) × SegmentInput => q.1.2.2)
      E encUnary := (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hxi := computableInPolyTime_xInt.comp (hsegs.prod hi)
  have hyj := computableInPolyTime_yInt.comp (hsegs.prod hj)
  have hyj1 := computableInPolyTime_yInt.comp (hsegs.prod (unary_add_one hj))
  have hmin := computableInPolyTime_intBin_min hs12 hs22
  have hmax := computableInPolyTime_intBin_max hs12 hs22
  exact (((hs11.decide_eq' hs21).bool_and' (hs11.decide_eq' hxi)).bool_and'
    (ComputableInPolyTime.intBin_le' hmin hyj)).bool_and'
    (ComputableInPolyTime.intBin_le' hyj1 hmax)

/-- `hWall` at unary indices `(i, j)` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_hWall :
    ComputableInPolyTime (fun p : SubdivisionInput × (ℕ × ℕ) => hWall p.1 p.2.1 p.2.2)
      (encPair encSubdivision (encPair encUnary encUnary)) encBool := by
  have heq : (fun p : SubdivisionInput × (ℕ × ℕ) => hWall p.1 p.2.1 p.2.2) =
      fun p => p.1.any fun s =>
        decide (s.1.2 = s.2.2) && decide (s.1.2 = yInt p.1 p.2.2) &&
        decide (min s.1.1 s.2.1 ≤ xInt p.1 p.2.1) &&
        decide (xInt p.1 (p.2.1 + 1) ≤ max s.1.1 s.2.1) := by
    funext p; simp [hWall_eq, Bool.and_assoc]
  rw [heq]
  apply ComputableInPolyTime.anyWithInput
    (ComputableInPolyTime.fst encSubdivision (encPair encUnary encUnary))
  let E := encPair (encPair encSubdivision (encPair encUnary encUnary)) encSegmentInput
  have hs11 : ComputableInPolyTime (fun q : (SubdivisionInput × (ℕ × ℕ)) × SegmentInput => q.2.1.1)
      E encIntBin := (ComputableInPolyTime.fst encIntBin encIntBin).comp
        ((ComputableInPolyTime.fst encPoint encPoint).comp (ComputableInPolyTime.snd _ _))
  have hs12 : ComputableInPolyTime (fun q : (SubdivisionInput × (ℕ × ℕ)) × SegmentInput => q.2.1.2)
      E encIntBin := (ComputableInPolyTime.snd encIntBin encIntBin).comp
        ((ComputableInPolyTime.fst encPoint encPoint).comp (ComputableInPolyTime.snd _ _))
  have hs21 : ComputableInPolyTime (fun q : (SubdivisionInput × (ℕ × ℕ)) × SegmentInput => q.2.2.1)
      E encIntBin := (ComputableInPolyTime.fst encIntBin encIntBin).comp
        ((ComputableInPolyTime.snd encPoint encPoint).comp (ComputableInPolyTime.snd _ _))
  have hs22 : ComputableInPolyTime (fun q : (SubdivisionInput × (ℕ × ℕ)) × SegmentInput => q.2.2.2)
      E encIntBin := (ComputableInPolyTime.snd encIntBin encIntBin).comp
        ((ComputableInPolyTime.snd encPoint encPoint).comp (ComputableInPolyTime.snd _ _))
  have hsegs : ComputableInPolyTime (fun q : (SubdivisionInput × (ℕ × ℕ)) × SegmentInput => q.1.1)
      E encSubdivision := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hi : ComputableInPolyTime (fun q : (SubdivisionInput × (ℕ × ℕ)) × SegmentInput => q.1.2.1)
      E encUnary := (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hj : ComputableInPolyTime (fun q : (SubdivisionInput × (ℕ × ℕ)) × SegmentInput => q.1.2.2)
      E encUnary := (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hyj := computableInPolyTime_yInt.comp (hsegs.prod hj)
  have hxi := computableInPolyTime_xInt.comp (hsegs.prod hi)
  have hxi1 := computableInPolyTime_xInt.comp (hsegs.prod (unary_add_one hi))
  have hmin := computableInPolyTime_intBin_min hs11 hs21
  have hmax := computableInPolyTime_intBin_max hs11 hs21
  exact (((hs12.decide_eq' hs22).bool_and' (hs12.decide_eq' hyj)).bool_and'
    (ComputableInPolyTime.intBin_le' hmin hxi)).bool_and'
    (ComputableInPolyTime.intBin_le' hxi1 hmax)

/-- Checking `IsValidSubdivision` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isValidSubdivision :
    ComputableInPolyTime (fun segs => decide (IsValidSubdivision segs)) encSubdivision encBool := by
  have heq : (fun segs => decide (IsValidSubdivision segs)) =
      fun segs => segs.all fun s =>
        (decide (s.1.1 = s.2.1) || decide (s.1.2 = s.2.2)) && decide (s.1 ≠ s.2) := by
    funext segs; rw [Bool.eq_iff_iff, decide_eq_true_eq, isValidSubdivision_iff]
    simp only [AxisAligned, List.all_eq_true,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  rw [heq]
  apply ComputableInPolyTime.allWithInput ComputableInPolyTime.id'
  let E := encPair encSubdivision encSegmentInput
  have hs1 : ComputableInPolyTime (fun q : SubdivisionInput × SegmentInput => q.2.1) E encPoint :=
    (ComputableInPolyTime.fst encPoint encPoint).comp (ComputableInPolyTime.snd _ _)
  have hs2 : ComputableInPolyTime (fun q : SubdivisionInput × SegmentInput => q.2.2) E encPoint :=
    (ComputableInPolyTime.snd encPoint encPoint).comp (ComputableInPolyTime.snd _ _)
  have hs11 := (ComputableInPolyTime.fst encIntBin encIntBin).comp hs1
  have hs12 := (ComputableInPolyTime.snd encIntBin encIntBin).comp hs1
  have hs21 := (ComputableInPolyTime.fst encIntBin encIntBin).comp hs2
  have hs22 := (ComputableInPolyTime.snd encIntBin encIntBin).comp hs2
  exact ((hs11.decide_eq' hs21).bool_or' (hs12.decide_eq' hs22)).bool_and' (hs1.decide_ne hs2)

/-- `subdivisionVertexList` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_subdivisionVertexList :
    ComputableInPolyTime subdivisionVertexList encSubdivision encRoute := by
  change ComputableInPolyTime (fun segs => (segs.flatMap fun s => [s.1, s.2]) ++
    (segs.flatMap fun s => segs.filterMap fun t => hvIntersection s t)) encSubdivision encRoute
  have h1 : ComputableInPolyTime (fun segs : SubdivisionInput => segs.flatMap fun s => [s.1, s.2])
      encSubdivision encRoute := by
    apply ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.id'
    have hs1 : ComputableInPolyTime (fun q : SubdivisionInput × SegmentInput => q.2.1)
        (encPair encSubdivision encSegmentInput) encPoint :=
      (ComputableInPolyTime.fst encPoint encPoint).comp (ComputableInPolyTime.snd _ _)
    have hs2 : ComputableInPolyTime (fun q : SubdivisionInput × SegmentInput => q.2.2)
        (encPair encSubdivision encSegmentInput) encPoint :=
      (ComputableInPolyTime.snd encPoint encPoint).comp (ComputableInPolyTime.snd _ _)
    exact hs1.cons' (hs2.cons' (ComputableInPolyTime.const []))
  have h2 : ComputableInPolyTime
      (fun segs : SubdivisionInput =>
        segs.flatMap fun s => segs.filterMap fun t => hvIntersection s t)
      encSubdivision encRoute := by
    have heq : (fun segs : SubdivisionInput =>
        segs.flatMap fun s => segs.filterMap fun t => hvIntersection s t) =
      fun segs => segs.flatMap fun s => segs.flatMap fun t =>
        match hvIntersection s t with | none => [] | some p => [p] := by
      funext segs; congr 1; funext s
      induction segs with
      | nil => rfl
      | cons t ts ih => cases h : hvIntersection s t <;> simp [h, ih]
    rw [heq]
    apply ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.id'
    apply ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.fst _ _)
    let E := encPair (encPair encSubdivision encSegmentInput) encSegmentInput
    have hs : ComputableInPolyTime (fun q : (SubdivisionInput × SegmentInput) × SegmentInput =>
        q.1.2) E encSegmentInput :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have ht : ComputableInPolyTime (fun q : (SubdivisionInput × SegmentInput) × SegmentInput =>
        q.2) E encSegmentInput := ComputableInPolyTime.snd _ _
    have hs11 := (ComputableInPolyTime.fst encIntBin encIntBin).comp
      ((ComputableInPolyTime.fst encPoint encPoint).comp hs)
    have hs12 := (ComputableInPolyTime.snd encIntBin encIntBin).comp
      ((ComputableInPolyTime.fst encPoint encPoint).comp hs)
    have hs21 := (ComputableInPolyTime.fst encIntBin encIntBin).comp
      ((ComputableInPolyTime.snd encPoint encPoint).comp hs)
    have hs22 := (ComputableInPolyTime.snd encIntBin encIntBin).comp
      ((ComputableInPolyTime.snd encPoint encPoint).comp hs)
    have ht11 := (ComputableInPolyTime.fst encIntBin encIntBin).comp
      ((ComputableInPolyTime.fst encPoint encPoint).comp ht)
    have ht12 := (ComputableInPolyTime.snd encIntBin encIntBin).comp
      ((ComputableInPolyTime.fst encPoint encPoint).comp ht)
    have ht21 := (ComputableInPolyTime.fst encIntBin encIntBin).comp
      ((ComputableInPolyTime.snd encPoint encPoint).comp ht)
    have ht22 := (ComputableInPolyTime.snd encIntBin encIntBin).comp
      ((ComputableInPolyTime.snd encPoint encPoint).comp ht)
    have hcond : ComputableInPolyTime
        (fun q : (SubdivisionInput × SegmentInput) × SegmentInput =>
          decide (q.1.2.1.2 = q.1.2.2.2) && decide (q.2.1.1 = q.2.2.1) &&
          decide (min q.1.2.1.1 q.1.2.2.1 ≤ q.2.1.1) &&
          decide (q.2.1.1 ≤ max q.1.2.1.1 q.1.2.2.1) &&
          decide (min q.2.1.2 q.2.2.2 ≤ q.1.2.1.2) &&
          decide (q.1.2.1.2 ≤ max q.2.1.2 q.2.2.2)) E encBool :=
      (((((hs12.decide_eq' hs22).bool_and' (ht11.decide_eq' ht21)).bool_and'
        (ComputableInPolyTime.intBin_le'
          (computableInPolyTime_intBin_min hs11 hs21) ht11)).bool_and'
        (ComputableInPolyTime.intBin_le' ht11
          (computableInPolyTime_intBin_max hs11 hs21))).bool_and'
        (ComputableInPolyTime.intBin_le'
          (computableInPolyTime_intBin_min ht12 ht22) hs12)).bool_and'
        (ComputableInPolyTime.intBin_le' hs12 (computableInPolyTime_intBin_max ht12 ht22))
    have hpt : ComputableInPolyTime
        (fun q : (SubdivisionInput × SegmentInput) × SegmentInput => [(q.2.1.1, q.1.2.1.2)])
        E encRoute :=
      (ht11.prod hs12).cons' (ComputableInPolyTime.const [])
    have hite := hcond.ite hpt (ComputableInPolyTime.const [])
    have hite_eq : (fun q : (SubdivisionInput × SegmentInput) × SegmentInput =>
        match hvIntersection q.1.2 q.2 with | none => [] | some p => [p]) =
        fun q => if (decide (q.1.2.1.2 = q.1.2.2.2) && decide (q.2.1.1 = q.2.2.1) &&
          decide (min q.1.2.1.1 q.1.2.2.1 ≤ q.2.1.1) &&
          decide (q.2.1.1 ≤ max q.1.2.1.1 q.1.2.2.1) &&
          decide (min q.2.1.2 q.2.2.2 ≤ q.1.2.1.2) &&
          decide (q.1.2.1.2 ≤ max q.2.1.2 q.2.2.2)) = true
        then [(q.2.1.1, q.1.2.1.2)] else [] := by
      funext q
      simp only [hvIntersection_eq, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
      split_ifs <;> rfl
    rw [hite_eq]; exact hite
  exact (ComputableInPolyTime.listAppend encPoint).comp (h1.prod h2)

/-! ### 2. Computable Hanan-Grid BFS and Bounded-Face Extraction -/

/-- Canonical enumeration of all Hanan grid cells `(i, j)` with `i < xCount` and `j < yCount`. -/
@[expose] def allGridCells (segs : SubdivisionInput) : List (ℕ × ℕ) :=
  (List.range (xCount segs)).flatMap fun i => (List.range (yCount segs)).map fun j => (i, j)

/-- Whether two Hanan grid cells `(i, j)` and `(i', j')` are adjacent across a wall-free shared
edge. -/
@[expose] def cellAdjBool (segs : SubdivisionInput) (c₁ c₂ : ℕ × ℕ) : Bool :=
  (decide (c₂.1 = c₁.1 + 1) && decide (c₂.2 = c₁.2) && !vWall segs (c₁.1 + 1) c₁.2) ||
  (decide (c₁.1 = c₂.1 + 1) && decide (c₁.2 = c₂.2) && !vWall segs (c₂.1 + 1) c₂.2) ||
  (decide (c₂.2 = c₁.2 + 1) && decide (c₂.1 = c₁.1) && !hWall segs c₁.1 (c₁.2 + 1)) ||
  (decide (c₁.2 = c₂.2 + 1) && decide (c₁.1 = c₂.1) && !hWall segs c₂.1 (c₂.2 + 1))

/-- Whether grid cell `c = (i, j)` touches the unbounded exterior across a wall-free outer boundary
edge. -/
@[expose] def cellTouchesExtBool (segs : SubdivisionInput) (c : ℕ × ℕ) : Bool :=
  (decide (c.1 = 0) && !vWall segs 0 c.2) ||
  (decide (c.1 + 1 = xCount segs) && !vWall segs (xCount segs) c.2) ||
  (decide (c.2 = 0) && !hWall segs c.1 0) ||
  (decide (c.2 + 1 = yCount segs) && !hWall segs c.1 (yCount segs))

/-- One BFS expansion step on `allGridCells segs`, preserving canonical sublist order. -/
@[expose] def reachStep (segs : SubdivisionInput) (S : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (allGridCells segs).filter fun c => S.any fun r => decide (r = c) || cellAdjBool segs r c

/-- All grid cells in the unbounded exterior component of `gridGraph segs`. -/
@[expose] def extCells (segs : SubdivisionInput) : List (ℕ × ℕ) :=
  (reachStep segs)^[(allGridCells segs).length]
    ((allGridCells segs).filter (cellTouchesExtBool segs))

/-- Canonical sorted cell list of the component of cell `c` in the cell-only subgraph. -/
@[expose] def compCells (segs : SubdivisionInput) (c : ℕ × ℕ) : List (ℕ × ℕ) :=
  (reachStep segs)^[(allGridCells segs).length] [c]

/-- Duplicate-free list of canonical cell-lists, one for each bounded rectilinear face of `segs`. -/
@[expose] def boundedFaceCells (segs : SubdivisionInput) : List (List (ℕ × ℕ)) :=
  (((allGridCells segs).filter fun c =>
    !(extCells segs).contains c).map (compCells segs)).eraseDupsBy
    (fun a b => decide (a = b))

/-- Computable integer test for whether `realPoint v` lies in the bounded face `F`. -/
@[expose] def vertexStabsFaceCells (segs : SubdivisionInput) (v : Point) (F : List (ℕ × ℕ)) :
    Bool :=
  F.any fun c =>
    decide (xInt segs c.1 ≤ v.1) && decide (v.1 ≤ xInt segs (c.1 + 1)) &&
    decide (yInt segs c.2 ≤ v.2) && decide (v.2 ≤ yInt segs (c.2 + 1))

/-! ### 3. Semantic Correctness of Computable Grid BFS -/

private theorem mem_allGridCells_iff {segs : SubdivisionInput} {p : ℕ × ℕ} :
    p ∈ allGridCells segs ↔ p.1 < xCount segs ∧ p.2 < yCount segs := by
  simp only [allGridCells, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨i, hi, j, hj, hEq⟩; cases hEq; exact ⟨hi, hj⟩
  · rintro ⟨hi, hj⟩; exact ⟨p.1, hi, p.2, hj, rfl⟩

theorem boundedFaceCells_eq_nil_of_degenerate {segs : SubdivisionInput}
    (hdeg : xCount segs = 0 ∨ yCount segs = 0) : boundedFaceCells segs = [] := by
  have hemp : allGridCells segs = [] := by
    unfold allGridCells
    rcases hdeg with hx | hy
    · simp [hx]
    · simp [hy]
  simp [boundedFaceCells, hemp]

private theorem cellAdjBool_iff_adj {segs : SubdivisionInput} {c₁ c₂ : GridCell segs} :
    cellAdjBool segs (c₁.1.1, c₁.2.1) (c₂.1.1, c₂.2.1) = true ↔
      (gridGraph segs).Adj (some c₁) (some c₂) := by
  simp only [cellAdjBool, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, gridGraph_adj_iff, gridStep_some_some]
  constructor
  · rintro (((⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩)
    · refine ⟨fun h => ?_, Or.inl (Or.inl ⟨h1, Fin.ext h2, h3⟩)⟩
      have := congrArg (fun x : GridCell segs => x.1.1) (Option.some.inj h); omega
    · refine ⟨fun h => ?_, Or.inr (Or.inl ⟨h1, Fin.ext h2, h3⟩)⟩
      have := congrArg (fun x : GridCell segs => x.1.1) (Option.some.inj h); omega
    · refine ⟨fun h => ?_, Or.inl (Or.inr ⟨h1, Fin.ext h2, h3⟩)⟩
      have := congrArg (fun x : GridCell segs => x.2.1) (Option.some.inj h); omega
    · refine ⟨fun h => ?_, Or.inr (Or.inr ⟨h1, Fin.ext h2, h3⟩)⟩
      have := congrArg (fun x : GridCell segs => x.2.1) (Option.some.inj h); omega
  · rintro ⟨_, (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)⟩
    · exact Or.inl (Or.inl (Or.inl ⟨⟨h1, congrArg Fin.val h2⟩, h3⟩))
    · exact Or.inl (Or.inr ⟨⟨h1, congrArg Fin.val h2⟩, h3⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨⟨h1, congrArg Fin.val h2⟩, h3⟩))
    · exact Or.inr ⟨⟨h1, congrArg Fin.val h2⟩, h3⟩

private theorem cellTouchesExtBool_iff_adj {segs : SubdivisionInput} {c : GridCell segs} :
    cellTouchesExtBool segs (c.1.1, c.2.1) = true ↔ (gridGraph segs).Adj (some c) none := by
  simp only [cellTouchesExtBool, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, gridGraph_adj_iff, gridStep_some_none, gridStep_none, or_false]
  tauto

private theorem reachStep_sublist (segs : SubdivisionInput) (S : List (ℕ × ℕ)) :
    (reachStep segs S).Sublist (allGridCells segs) :=
  List.filter_sublist

private theorem reachStep_mono {segs : SubdivisionInput} {S₁ S₂ : List (ℕ × ℕ)}
    (hsub : ∀ x ∈ S₁, x ∈ S₂) : ∀ x ∈ reachStep segs S₁, x ∈ reachStep segs S₂ := by
  intro x hx
  simp only [reachStep, List.mem_filter, List.any_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at hx ⊢
  obtain ⟨hmem, r, hr, hrel⟩ := hx
  exact ⟨hmem, r, hsub r hr, hrel⟩

private theorem subset_reachStep {segs : SubdivisionInput} {S : List (ℕ × ℕ)}
    (hS : ∀ x ∈ S, x ∈ allGridCells segs) : ∀ x ∈ S, x ∈ reachStep segs S := by
  intro x hx
  simp only [reachStep, List.mem_filter, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  exact ⟨hS x hx, x, hx, Or.inl rfl⟩

private theorem reachStep_iterate_mono_step {segs : SubdivisionInput} {S : List (ℕ × ℕ)}
    (hS : ∀ x ∈ S, x ∈ allGridCells segs) (k : ℕ) :
    ∀ x ∈ (reachStep segs)^[k] S, x ∈ (reachStep segs)^[k + 1] S := by
  induction k with
  | zero => exact subset_reachStep hS
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply'] at hx ⊢
    exact reachStep_mono ih x hx

private theorem reachStep_iterate_subset_all {segs : SubdivisionInput} {S : List (ℕ × ℕ)}
    (hS : ∀ x ∈ S, x ∈ allGridCells segs) (k : ℕ) :
    ∀ x ∈ (reachStep segs)^[k] S, x ∈ allGridCells segs := by
  cases k with
  | zero => exact hS
  | succ k =>
    intro x hx
    rw [Function.iterate_succ_apply'] at hx
    exact (reachStep_sublist segs _).subset hx

private theorem reachStep_iterate_fixed {segs : SubdivisionInput} {S : List (ℕ × ℕ)}
    (hS : ∀ x ∈ S, x ∈ allGridCells segs) :
    ∀ x ∈ (reachStep segs)^[(allGridCells segs).length + 1] S,
      x ∈ (reachStep segs)^[(allGridCells segs).length] S := by
  -- Pigeonhole on cardinalities of `Finset` images inside `(allGridCells segs).toFinset`:
  let N := (allGridCells segs).length
  let T : ℕ → Finset (ℕ × ℕ) := fun k => ((reachStep segs)^[k] S).toFinset
  have hT_mono : ∀ k, T k ⊆ T (k + 1) := fun k x hx =>
    List.mem_toFinset.mpr (reachStep_iterate_mono_step hS k x (List.mem_toFinset.mp hx))
  have hT_sub : ∀ k, T k ⊆ (allGridCells segs).toFinset := fun k x hx =>
    List.mem_toFinset.mpr (reachStep_iterate_subset_all hS k x (List.mem_toFinset.mp hx))
  have hex_eq : ∃ k ≤ N, T k = T (k + 1) := by
    by_contra hne; push Not at hne
    have hlt : ∀ k ≤ N, (T k).card < (T (k + 1)).card := fun k hk =>
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hT_mono k, hne k hk⟩)
    have hge : ∀ k ≤ N + 1, k ≤ (T k).card := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hlt k (by omega)
        omega
    have hbig := hge (N + 1) le_rfl
    have hle : (T (N + 1)).card ≤ N :=
      (Finset.card_le_card (hT_sub (N + 1))).trans (List.toFinset_card_le _)
    omega
  obtain ⟨k, hkN, hTeq⟩ := hex_eq
  have hstep_eq : ∀ m, T (k + m) = T k := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      apply Finset.Subset.antisymm _ (by rw [← ih]; exact hT_mono (k + m))
      intro x hx
      rw [hTeq]
      have hx' : x ∈ (reachStep segs)^[(k + m) + 1] S := by
        simpa [T, Nat.add_assoc] using List.mem_toFinset.mp hx
      rw [Function.iterate_succ_apply'] at hx'
      have hsub_km : ∀ y ∈ (reachStep segs)^[k + m] S, y ∈ (reachStep segs)^[k] S := by
        intro y hy
        have hy' : y ∈ T (k + m) := List.mem_toFinset.mpr hy
        rw [ih] at hy'
        exact List.mem_toFinset.mp hy'
      exact List.mem_toFinset.mpr (by
        rw [Function.iterate_succ_apply']; exact reachStep_mono hsub_km x hx')
  intro x hx
  have h1 := hstep_eq (N - k + 1)
  have h2 := hstep_eq (N - k)
  rw [show k + (N - k + 1) = N + 1 by omega] at h1
  rw [show k + (N - k) = N by omega] at h2
  have hx1 : x ∈ T (N + 1) := List.mem_toFinset.mpr hx
  rw [h1, ← h2] at hx1
  exact List.mem_toFinset.mp hx1

/-- Exact characterization of `extCells segs`: a grid cell `c` lies in `extCells segs` iff
`some c` is reachable from `none` in `gridGraph segs`. -/
theorem mem_extCells_iff {segs : SubdivisionInput} (c : GridCell segs) :
    (c.1.1, c.2.1) ∈ extCells segs ↔ (gridGraph segs).Reachable (some c) none := by
  let S₀ := (allGridCells segs).filter (cellTouchesExtBool segs)
  have hS₀ : ∀ x ∈ S₀, x ∈ allGridCells segs := fun x hx => (List.mem_filter.mp hx).1
  constructor
  · have hsound : ∀ k (x : ℕ × ℕ), x ∈ (reachStep segs)^[k] S₀ →
        ∃ (cx : GridCell segs), (cx.1.1, cx.2.1) = x ∧
          (gridGraph segs).Reachable (some cx) none := by
      intro k; induction k with
      | zero =>
        rintro ⟨xi, xj⟩ hx
        rw [Function.iterate_zero_apply] at hx
        obtain ⟨hx_all, htouch⟩ := List.mem_filter.mp hx
        obtain ⟨hi, hj⟩ := mem_allGridCells_iff.mp hx_all
        let cx : GridCell segs := (⟨xi, hi⟩, ⟨xj, hj⟩)
        exact ⟨cx, rfl, (cellTouchesExtBool_iff_adj (c := cx).mp htouch).reachable⟩
      | succ k ih =>
        rintro ⟨xi, xj⟩ hx
        rw [Function.iterate_succ_apply'] at hx
        simp only [reachStep, List.mem_filter, List.any_eq_true, Bool.or_eq_true,
          decide_eq_true_eq] at hx
        obtain ⟨hx_all, r, hr, hrel⟩ := hx
        obtain ⟨hi, hj⟩ := mem_allGridCells_iff.mp hx_all
        obtain ⟨cr, hcr_eq, hreach⟩ := ih r hr
        rcases hrel with rfl | hadj
        · exact ⟨cr, hcr_eq, hreach⟩
        · let cx : GridCell segs := (⟨xi, hi⟩, ⟨xj, hj⟩)
          have hadj' : (gridGraph segs).Adj (some cr) (some cx) := by
            rw [← cellAdjBool_iff_adj, hcr_eq]; exact hadj
          exact ⟨cx, rfl, hadj'.symm.reachable.trans hreach⟩
    intro hc
    obtain ⟨cx, hcx_eq, hreach⟩ := hsound _ _ hc
    have : cx = c := Prod.ext (Fin.ext (congrArg Prod.fst hcx_eq))
      (Fin.ext (congrArg Prod.snd hcx_eq))
    rwa [← this]
  · intro hreach
    obtain ⟨w⟩ := hreach
    have hwalk : ∀ (u v : Option (GridCell segs)) (w : (gridGraph segs).Walk u v),
        v = none → ∀ c' : GridCell segs, u = some c' → (c'.1.1, c'.2.1) ∈ extCells segs := by
      intro u v w
      induction w with
      | nil => intro hv c' hu; subst hv; simp at hu
      | @cons a b d hab w' ih =>
        intro hd c' ha; subst ha; subst hd
        cases b with
        | none =>
          have h0 : (c'.1.1, c'.2.1) ∈ S₀ :=
            List.mem_filter.mpr ⟨mem_allGridCells_iff (p := (c'.1.1, c'.2.1)).mpr
              ⟨c'.1.isLt, c'.2.isLt⟩, cellTouchesExtBool_iff_adj.mpr hab⟩
          have hle : ∀ k, (c'.1.1, c'.2.1) ∈ (reachStep segs)^[k] S₀ := by
            intro k; induction k with
            | zero => exact h0
            | succ k hk => exact reachStep_iterate_mono_step hS₀ k _ hk
          exact hle _
        | some b' =>
          have hb_in : (b'.1.1, b'.2.1) ∈ extCells segs := ih rfl b' rfl
          have hstep : (c'.1.1, c'.2.1) ∈ (reachStep segs)^[(allGridCells segs).length + 1] S₀ := by
            rw [Function.iterate_succ_apply']
            simp only [reachStep, List.mem_filter, List.any_eq_true, Bool.or_eq_true,
              decide_eq_true_eq]
            exact ⟨mem_allGridCells_iff (p := (c'.1.1, c'.2.1)).mpr ⟨c'.1.isLt, c'.2.isLt⟩,
              (b'.1.1, b'.2.1), hb_in, Or.inr (cellAdjBool_iff_adj.mpr hab.symm)⟩
          exact reachStep_iterate_fixed hS₀ _ hstep
    exact hwalk (some c) none w rfl c rfl

/-- For any bounded grid cell `c₁` (not reachable from `none`), `compCells segs (c₁.1, c₁.2)`
contains exactly the cells in the connected component of `some c₁`. -/
theorem mem_compCells_iff {segs : SubdivisionInput} {c₁ : GridCell segs}
    (hbdd : ¬ (gridGraph segs).Reachable (some c₁) none) (c₂ : GridCell segs) :
    (c₂.1.1, c₂.2.1) ∈ compCells segs (c₁.1.1, c₁.2.1) ↔
      (gridGraph segs).Reachable (some c₁) (some c₂) := by
  let S₀ : List (ℕ × ℕ) := [(c₁.1.1, c₁.2.1)]
  have hS₀ : ∀ x ∈ S₀, x ∈ allGridCells segs := by
    intro x hx; simp only [S₀, List.mem_singleton] at hx; subst hx
    exact mem_allGridCells_iff (p := (c₁.1.1, c₁.2.1)).mpr ⟨c₁.1.isLt, c₁.2.isLt⟩
  constructor
  · have hsound : ∀ k (x : ℕ × ℕ), x ∈ (reachStep segs)^[k] S₀ →
        ∃ (cx : GridCell segs), (cx.1.1, cx.2.1) = x ∧
          (gridGraph segs).Reachable (some c₁) (some cx) := by
      intro k; induction k with
      | zero =>
        intro x hx
        simp only [Function.iterate_zero_apply, S₀, List.mem_singleton] at hx; subst hx
        exact ⟨c₁, rfl, SimpleGraph.Reachable.refl _⟩
      | succ k ih =>
        rintro ⟨xi, xj⟩ hx
        rw [Function.iterate_succ_apply'] at hx
        simp only [reachStep, List.mem_filter, List.any_eq_true, Bool.or_eq_true,
          decide_eq_true_eq] at hx
        obtain ⟨hx_all, r, hr, hrel⟩ := hx
        obtain ⟨hi, hj⟩ := mem_allGridCells_iff.mp hx_all
        obtain ⟨cr, hcr_eq, hreach⟩ := ih r hr
        rcases hrel with rfl | hadj
        · exact ⟨cr, hcr_eq, hreach⟩
        · let cx : GridCell segs := (⟨xi, hi⟩, ⟨xj, hj⟩)
          have hadj' : (gridGraph segs).Adj (some cr) (some cx) := by
            rw [← cellAdjBool_iff_adj, hcr_eq]; exact hadj
          exact ⟨cx, rfl, hreach.trans hadj'.reachable⟩
    intro hc
    obtain ⟨cx, hcx_eq, hreach⟩ := hsound _ _ hc
    have : cx = c₂ := Prod.ext (Fin.ext (congrArg Prod.fst hcx_eq))
      (Fin.ext (congrArg Prod.snd hcx_eq))
    rwa [← this]
  · intro hreach
    obtain ⟨w⟩ := hreach.symm
    have hwalk : ∀ (u v : Option (GridCell segs)) (w : (gridGraph segs).Walk u v),
        v = some c₁ → ∀ c' : GridCell segs, u = some c' →
          (c'.1.1, c'.2.1) ∈ compCells segs (c₁.1.1, c₁.2.1) := by
      intro u v w
      induction w with
      | nil =>
        intro hv c' hu; rw [hv] at hu; cases Option.some.inj hu
        have hle : ∀ k, (c₁.1.1, c₁.2.1) ∈ (reachStep segs)^[k] S₀ := by
          intro k; induction k with
          | zero => simp [S₀]
          | succ k hk => exact reachStep_iterate_mono_step hS₀ k _ hk
        exact hle _
      | @cons a b d hab w' ih =>
        intro hd c' ha; subst ha; subst hd
        cases b with
        | none =>
          exact absurd w'.reachable.symm hbdd
        | some b' =>
          have hb_in : (b'.1.1, b'.2.1) ∈ compCells segs (c₁.1.1, c₁.2.1) := ih rfl b' rfl
          have hstep : (c'.1.1, c'.2.1) ∈ (reachStep segs)^[(allGridCells segs).length + 1] S₀ := by
            rw [Function.iterate_succ_apply']
            simp only [reachStep, List.mem_filter, List.any_eq_true, Bool.or_eq_true,
              decide_eq_true_eq]
            exact ⟨mem_allGridCells_iff (p := (c'.1.1, c'.2.1)).mpr ⟨c'.1.isLt, c'.2.isLt⟩,
              (b'.1.1, b'.2.1), hb_in, Or.inr (cellAdjBool_iff_adj.mpr hab.symm)⟩
          exact reachStep_iterate_fixed hS₀ _ hstep
    exact hwalk (some c₂) (some c₁) w rfl c₂ rfl

/-- Canonical cell-list representation of a connected component `C` of `gridGraph segs`. -/
noncomputable def compCellList (segs : SubdivisionInput) (C : (gridGraph segs).ConnectedComponent) :
    List (ℕ × ℕ) := by
  classical
  exact (allGridCells segs).filter fun p =>
    decide (∃ (hi : p.1 < xCount segs) (hj : p.2 < yCount segs),
      some (⟨p.1, hi⟩, ⟨p.2, hj⟩) ∈ C.supp)

private theorem compCells_eq_compCellList {segs : SubdivisionInput} {c : GridCell segs}
    (hbdd : ¬ (gridGraph segs).Reachable (some c) none) :
    compCells segs (c.1.1, c.2.1) =
      compCellList segs ((gridGraph segs).connectedComponentMk (some c)) := by
  classical
  have hpos : 0 < (allGridCells segs).length :=
    List.length_pos_of_mem (mem_allGridCells_iff (p := (c.1.1, c.2.1)).mpr ⟨c.1.isLt, c.2.isLt⟩)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  unfold compCells compCellList
  rw [hm, Function.iterate_succ_apply']
  simp only [reachStep]
  apply List.filter_congr
  intro p hp
  obtain ⟨hi, hj⟩ := mem_allGridCells_iff.mp hp
  let cp : GridCell segs := (⟨p.1, hi⟩, ⟨p.2, hj⟩)
  have hiff1 : p ∈ (reachStep segs)^[m + 1] [(c.1.1, c.2.1)] ↔
      (gridGraph segs).Reachable (some c) (some cp) := by
    rw [← Nat.succ_eq_add_one, ← hm]; exact mem_compCells_iff hbdd cp
  have hiff2 : (∃ (hi' : p.1 < xCount segs) (hj' : p.2 < yCount segs),
      some (⟨p.1, hi'⟩, ⟨p.2, hj'⟩) ∈ ((gridGraph segs).connectedComponentMk (some c)).supp) ↔
      (gridGraph segs).Reachable (some c) (some cp) := by
    constructor
    · rintro ⟨_, _, hmem⟩
      exact SimpleGraph.ConnectedComponent.exact
        ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hmem).symm
    · intro hreach
      exact ⟨hi, hj, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
        (SimpleGraph.ConnectedComponent.eq.mpr hreach.symm)⟩
  rw [Bool.eq_iff_iff]
  have hmem_lhs : (List.any ((reachStep segs)^[m] [(c.1.1, c.2.1)]) fun r =>
      decide (r = p) || cellAdjBool segs r p) = true ↔
      p ∈ (reachStep segs)^[m + 1] [(c.1.1, c.2.1)] := by
    rw [Function.iterate_succ_apply']; simp [reachStep, hp]
  rw [hmem_lhs, hiff1, decide_eq_true_eq, hiff2]

/-- Exact characterization of `boundedFaceCells segs`: its elements are precisely
`compCellList segs C` as `C` ranges over non-exterior connected components of `gridGraph segs`. -/
theorem mem_boundedFaceCells_iff {segs : SubdivisionInput} {F : List (ℕ × ℕ)} :
    F ∈ boundedFaceCells segs ↔
      ∃ C : (gridGraph segs).ConnectedComponent,
        C ≠ (gridGraph segs).connectedComponentMk none ∧ F = compCellList segs C := by
  simp only [boundedFaceCells, List.mem_eraseDupsBy_eq, List.mem_map, List.mem_filter,
    Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
  constructor
  · rintro ⟨p, ⟨hp_all, hp_notext⟩, rfl⟩
    obtain ⟨hi, hj⟩ := mem_allGridCells_iff.mp hp_all
    let c : GridCell segs := (⟨p.1, hi⟩, ⟨p.2, hj⟩)
    have hbdd : ¬ (gridGraph segs).Reachable (some c) none := by
      rwa [← mem_extCells_iff c]
    refine ⟨(gridGraph segs).connectedComponentMk (some c),
      fun h => hbdd (SimpleGraph.ConnectedComponent.exact h), compCells_eq_compCellList hbdd⟩
  · rintro ⟨C, hCne, rfl⟩
    obtain ⟨u, hu⟩ := C.nonempty_supp
    have hu_ne : u ≠ none := fun h => hCne (by rw [← (C.mem_supp_iff u).mp hu, h])
    obtain ⟨c, rfl⟩ := Option.ne_none_iff_exists'.mp hu_ne
    have hCu : (gridGraph segs).connectedComponentMk (some c) = C := (C.mem_supp_iff _).mp hu
    have hbdd : ¬ (gridGraph segs).Reachable (some c) none := fun h =>
      hCne (hCu.symm.trans (SimpleGraph.ConnectedComponent.eq.mpr h))
    refine ⟨(c.1.1, c.2.1), ⟨mem_allGridCells_iff (p := (c.1.1, c.2.1)).mpr ⟨c.1.isLt, c.2.isLt⟩,
      by rwa [mem_extCells_iff c]⟩, ?_⟩
    rw [compCells_eq_compCellList hbdd, hCu]

/-- `vertexStabsFaceCells segs v (compCellList segs C)` matches real-plane stabbing of the closed
bounded face `closure (compRegion segs hx hy C)`. -/
theorem vertexStabsFaceCells_compCellList_iff {segs : SubdivisionInput}
    (hval : IsValidSubdivision segs) (hx : 0 < xCount segs) (hy : 0 < yCount segs)
    {C : (gridGraph segs).ConnectedComponent}
    (hne : C ≠ (gridGraph segs).connectedComponentMk none) (v : Point) :
    vertexStabsFaceCells segs v (compCellList segs C) = true ↔
      realPoint v ∈ closure (compRegion segs hx hy C) := by
  classical
  rw [mem_closure_compRegion_iff hval hx hy hne]
  simp only [vertexStabsFaceCells, compCellList, List.any_eq_true, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨p, ⟨_, hi, hj, hcC⟩, ⟨⟨⟨hx1, hx2⟩, hy1⟩, hy2⟩⟩
    refine ⟨(⟨p.1, hi⟩, ⟨p.2, hj⟩), hcC, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
    · dsimp only [realPoint]; exact_mod_cast hx1
    · dsimp only [realPoint]; exact_mod_cast hx2
    · dsimp only [realPoint]; exact_mod_cast hy1
    · dsimp only [realPoint]; exact_mod_cast hy2
  · rintro ⟨c, hcC, ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩⟩
    dsimp only [realPoint] at hx1 hx2 hy1 hy2
    refine ⟨(c.1.1, c.2.1), ⟨mem_allGridCells_iff (p := (c.1.1, c.2.1)).mpr ⟨c.1.isLt, c.2.isLt⟩,
      c.1.isLt, c.2.isLt, hcC⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
    · exact_mod_cast hx1
    · exact_mod_cast hx2
    · exact_mod_cast hy1
    · exact_mod_cast hy2

/-! ### 4. Polynomial-Time Certificates for Grid BFS and Face Extraction -/

/-- `allGridCells` is computable in polynomial time (with unary cell coordinates). -/
@[fun_prop]
theorem computableInPolyTime_allGridCells :
    ComputableInPolyTime allGridCells encSubdivision (encList (encPair encUnary encUnary)) := by
  change ComputableInPolyTime (fun segs => (List.range (xCount segs)).flatMap fun i =>
    (List.range (yCount segs)).map fun j => (i, j))
    encSubdivision (encList (encPair encUnary encUnary))
  apply ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.range.comp computableInPolyTime_xCount)
  apply ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp
      (computableInPolyTime_yCount.comp (ComputableInPolyTime.fst encSubdivision encUnary)))
  exact ((ComputableInPolyTime.snd encSubdivision encUnary).comp
    (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)

/-- `cellAdjBool` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_cellAdjBool :
    ComputableInPolyTime
      (fun p : (SubdivisionInput × (ℕ × ℕ)) × (ℕ × ℕ) => cellAdjBool p.1.1 p.1.2 p.2)
      (encPair (encPair encSubdivision (encPair encUnary encUnary)) (encPair encUnary encUnary))
      encBool := by
  dsimp only [cellAdjBool]
  let E := encPair (encPair encSubdivision (encPair encUnary encUnary)) (encPair encUnary encUnary)
  have hsegs : ComputableInPolyTime
      (fun p : (SubdivisionInput × (ℕ × ℕ)) × (ℕ × ℕ) => p.1.1) E encSubdivision :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hc11 : ComputableInPolyTime
      (fun p : (SubdivisionInput × (ℕ × ℕ)) × (ℕ × ℕ) => p.1.2.1) E encUnary :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hc12 : ComputableInPolyTime
      (fun p : (SubdivisionInput × (ℕ × ℕ)) × (ℕ × ℕ) => p.1.2.2) E encUnary :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hc21 : ComputableInPolyTime
      (fun p : (SubdivisionInput × (ℕ × ℕ)) × (ℕ × ℕ) => p.2.1) E encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hc22 : ComputableInPolyTime
      (fun p : (SubdivisionInput × (ℕ × ℕ)) × (ℕ × ℕ) => p.2.2) E encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hc11s := unary_add_one hc11
  have hc12s := unary_add_one hc12
  have hc21s := unary_add_one hc21
  have hc22s := unary_add_one hc22
  have hv1 := ComputableInPolyTime.bool_not.comp
    (computableInPolyTime_vWall.comp (hsegs.prod (hc11s.prod hc12)))
  have hv2 := ComputableInPolyTime.bool_not.comp
    (computableInPolyTime_vWall.comp (hsegs.prod (hc21s.prod hc22)))
  have hh1 := ComputableInPolyTime.bool_not.comp
    (computableInPolyTime_hWall.comp (hsegs.prod (hc11.prod hc12s)))
  have hh2 := ComputableInPolyTime.bool_not.comp
    (computableInPolyTime_hWall.comp (hsegs.prod (hc21.prod hc22s)))
  have hb1 := ((hc21.decide_eq' hc11s).bool_and' (hc22.decide_eq' hc12)).bool_and' hv1
  have hb2 := ((hc11.decide_eq' hc21s).bool_and' (hc12.decide_eq' hc22)).bool_and' hv2
  have hb3 := ((hc22.decide_eq' hc12s).bool_and' (hc21.decide_eq' hc11)).bool_and' hh1
  have hb4 := ((hc12.decide_eq' hc22s).bool_and' (hc11.decide_eq' hc21)).bool_and' hh2
  exact ((hb1.bool_or' hb2).bool_or' hb3).bool_or' hb4

/-- `cellTouchesExtBool` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_cellTouchesExtBool :
    ComputableInPolyTime
      (fun p : SubdivisionInput × (ℕ × ℕ) => cellTouchesExtBool p.1 p.2)
      (encPair encSubdivision (encPair encUnary encUnary)) encBool := by
  dsimp only [cellTouchesExtBool]
  let E := encPair encSubdivision (encPair encUnary encUnary)
  have hsegs : ComputableInPolyTime (fun p : SubdivisionInput × (ℕ × ℕ) => p.1) E encSubdivision :=
    ComputableInPolyTime.fst _ _
  have hc1 : ComputableInPolyTime (fun p : SubdivisionInput × (ℕ × ℕ) => p.2.1) E encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hc2 : ComputableInPolyTime (fun p : SubdivisionInput × (ℕ × ℕ) => p.2.2) E encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hxc := computableInPolyTime_xCount.comp hsegs
  have hyc := computableInPolyTime_yCount.comp hsegs
  have hv0 : ComputableInPolyTime (fun p : SubdivisionInput × (ℕ × ℕ) => !vWall p.1 0 p.2.2)
      E encBool := ComputableInPolyTime.bool_not.comp
        (computableInPolyTime_vWall.comp (hsegs.prod ((ComputableInPolyTime.const 0).prod hc2)))
  have hvx : ComputableInPolyTime
      (fun p : SubdivisionInput × (ℕ × ℕ) => !vWall p.1 (xCount p.1) p.2.2) E encBool :=
    ComputableInPolyTime.bool_not.comp
      (computableInPolyTime_vWall.comp (hsegs.prod (hxc.prod hc2)))
  have hh0 : ComputableInPolyTime (fun p : SubdivisionInput × (ℕ × ℕ) => !hWall p.1 p.2.1 0)
      E encBool := ComputableInPolyTime.bool_not.comp
        (computableInPolyTime_hWall.comp (hsegs.prod (hc1.prod (ComputableInPolyTime.const 0))))
  have hhy : ComputableInPolyTime
      (fun p : SubdivisionInput × (ℕ × ℕ) => !hWall p.1 p.2.1 (yCount p.1)) E encBool :=
    ComputableInPolyTime.bool_not.comp
      (computableInPolyTime_hWall.comp (hsegs.prod (hc1.prod hyc)))
  have hb1 := (hc1.decide_eq' (ComputableInPolyTime.const 0)).bool_and' hv0
  have hb2 := ((by fun_prop : ComputableInPolyTime
    (fun p : SubdivisionInput × (ℕ × ℕ) => p.2.1 + 1) E encUnary).decide_eq' hxc).bool_and' hvx
  have hb3 := (hc2.decide_eq' (ComputableInPolyTime.const 0)).bool_and' hh0
  have hb4 := ((by fun_prop : ComputableInPolyTime
    (fun p : SubdivisionInput × (ℕ × ℕ) => p.2.2 + 1) E encUnary).decide_eq' hyc).bool_and' hhy
  exact ((hb1.bool_or' hb2).bool_or' hb3).bool_or' hb4

/-- `reachStep` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_reachStep :
    ComputableInPolyTime
      (fun p : SubdivisionInput × List (ℕ × ℕ) => reachStep p.1 p.2)
      (encPair encSubdivision (encList (encPair encUnary encUnary)))
      (encList (encPair encUnary encUnary)) := by
  dsimp only [reachStep]
  apply ComputableInPolyTime.filterWithInput
    (computableInPolyTime_allGridCells.comp (ComputableInPolyTime.fst _ _))
  apply ComputableInPolyTime.anyWithInput
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  let encC := encPair encUnary encUnary
  let E := encPair (encPair (encPair encSubdivision (encList encC)) encC) encC
  have hsegs : ComputableInPolyTime
      (fun q : ((SubdivisionInput × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.1.1)
      E encSubdivision :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hc : ComputableInPolyTime
      (fun q : ((SubdivisionInput × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2) E encC :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hr : ComputableInPolyTime
      (fun q : ((SubdivisionInput × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => q.2) E encC :=
    ComputableInPolyTime.snd _ _
  exact (hr.decide_eq' hc).bool_or'
    (computableInPolyTime_cellAdjBool.comp ((hsegs.prod hr).prod hc))

private theorem polyBounded_allGridCells_encLength :
    PolyBounded (fun segs => (encSubdivision segs).length)
      (fun segs => (encList (encPair encUnary encUnary) (allGridCells segs)).length) :=
  ((ComputableInPolyTime.encoding_length _).comp computableInPolyTime_allGridCells).polyBounded

/-- `extCells` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_extCells :
    ComputableInPolyTime extCells encSubdivision (encList (encPair encUnary encUnary)) := by
  let encC := encPair encUnary encUnary
  change ComputableInPolyTime
    (fun segs => (reachStep segs)^[(allGridCells segs).length]
      ((allGridCells segs).filter (cellTouchesExtBool segs)))
    encSubdivision (encList encC)
  have hcount : ComputableInPolyTime (fun segs => (allGridCells segs).length)
      encSubdivision encUnary :=
    (ComputableInPolyTime.length_list encC).comp computableInPolyTime_allGridCells
  have hinit : ComputableInPolyTime
      (fun segs => (allGridCells segs).filter (cellTouchesExtBool segs))
      encSubdivision (encList encC) :=
    ComputableInPolyTime.filterWithInput computableInPolyTime_allGridCells
      computableInPolyTime_cellTouchesExtBool
  exact ComputableInPolyTime.iterateWith ComputableInPolyTime.id' hcount hinit
    computableInPolyTime_reachStep polyBounded_allGridCells_encLength fun segs i _ => by
      cases i with
      | zero => exact length_encList_sublist encC List.filter_sublist
      | succ i =>
        rw [Function.iterate_succ_apply']
        exact length_encList_sublist encC (reachStep_sublist segs _)

/-- `compCells` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_compCells :
    ComputableInPolyTime (fun p : SubdivisionInput × (ℕ × ℕ) => compCells p.1 p.2)
      (encPair encSubdivision (encPair encUnary encUnary))
      (encList (encPair encUnary encUnary)) := by
  let encC := encPair encUnary encUnary
  let E := encPair encSubdivision encC
  dsimp only [compCells]
  have hpar : ComputableInPolyTime (fun p : SubdivisionInput × (ℕ × ℕ) => p.1) E encSubdivision :=
    ComputableInPolyTime.fst _ _
  have hcount : ComputableInPolyTime
      (fun p : SubdivisionInput × (ℕ × ℕ) => (allGridCells p.1).length) E encUnary :=
    (ComputableInPolyTime.length_list encC).comp (computableInPolyTime_allGridCells.comp hpar)
  have hinit : ComputableInPolyTime (fun p : SubdivisionInput × (ℕ × ℕ) => [p.2])
      E (encList encC) :=
    (ComputableInPolyTime.snd _ _).cons' (ComputableInPolyTime.const [])
  have hbound : PolyBounded (fun p => (E p).length)
      (fun p => (encList encC (allGridCells p.1)).length + (encList encC [p.2]).length) := by
    have h1 : ComputableInPolyTime
        (fun p : SubdivisionInput × (ℕ × ℕ) => (encList encC (allGridCells p.1)).length)
        E encUnary :=
      (ComputableInPolyTime.encoding_length _).comp (computableInPolyTime_allGridCells.comp hpar)
    have h2 : ComputableInPolyTime
        (fun p : SubdivisionInput × (ℕ × ℕ) => (encList encC [p.2]).length) E encUnary :=
      (ComputableInPolyTime.encoding_length _).comp hinit
    exact (by fun_prop : ComputableInPolyTime
      (fun p : SubdivisionInput × (ℕ × ℕ) =>
        (encList encC (allGridCells p.1)).length + (encList encC [p.2]).length)
      E encUnary).polyBounded
  exact ComputableInPolyTime.iterateWith hpar hcount hinit computableInPolyTime_reachStep hbound
    fun p i _ => by
      cases i with
      | zero => exact Nat.le_add_left _ _
      | succ i =>
        rw [Function.iterate_succ_apply']
        exact (length_encList_sublist encC (reachStep_sublist p.1 _)).trans (Nat.le_add_right _ _)

/-- `boundedFaceCells` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_boundedFaceCells :
    ComputableInPolyTime boundedFaceCells encSubdivision
      (encList (encList (encPair encUnary encUnary))) := by
  let encC := encPair encUnary encUnary
  let encF := encList encC
  change ComputableInPolyTime
    (fun segs => (((allGridCells segs).filter fun c => !(extCells segs).contains c).map
      (compCells segs)).eraseDupsBy (fun a b => decide (a = b)))
    encSubdivision (encList encF)
  have hfilt : ComputableInPolyTime
      (fun segs => (allGridCells segs).filter fun c => !(extCells segs).contains c)
      encSubdivision (encList encC) := by
    apply ComputableInPolyTime.filterWithInput computableInPolyTime_allGridCells
    exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.contains
      (computableInPolyTime_extCells.comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _))
  have hmap : ComputableInPolyTime
      (fun segs => ((allGridCells segs).filter fun c => !(extCells segs).contains c).map
        (compCells segs))
      encSubdivision (encList encF) :=
    ComputableInPolyTime.mapWithInput hfilt computableInPolyTime_compCells
  apply ComputableInPolyTime.eraseDupsByWithInput hmap
  have h1 : ComputableInPolyTime (fun q : (SubdivisionInput × List (ℕ × ℕ)) × List (ℕ × ℕ) =>
      q.1.2) (encPair (encPair encSubdivision encF) encF) encF :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have h2 : ComputableInPolyTime (fun q : (SubdivisionInput × List (ℕ × ℕ)) × List (ℕ × ℕ) => q.2)
      (encPair (encPair encSubdivision encF) encF) encF := ComputableInPolyTime.snd _ _
  exact h1.decide_eq' h2

/-- `vertexStabsFaceCells` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_vertexStabsFaceCells :
    ComputableInPolyTime
      (fun p : (SubdivisionInput × Point) × List (ℕ × ℕ) => vertexStabsFaceCells p.1.1 p.1.2 p.2)
      (encPair (encPair encSubdivision encPoint) (encList (encPair encUnary encUnary)))
      encBool := by
  let encC := encPair encUnary encUnary
  dsimp only [vertexStabsFaceCells]
  apply ComputableInPolyTime.anyWithInput (ComputableInPolyTime.snd _ _)
  let E := encPair (encPair (encPair encSubdivision encPoint) (encList encC)) encC
  have hsegs : ComputableInPolyTime
      (fun q : ((SubdivisionInput × Point) × List (ℕ × ℕ)) × (ℕ × ℕ) => q.1.1.1)
      E encSubdivision :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hv1 : ComputableInPolyTime
      (fun q : ((SubdivisionInput × Point) × List (ℕ × ℕ)) × (ℕ × ℕ) => q.1.1.2.1) E encIntBin :=
    (ComputableInPolyTime.fst encIntBin encIntBin).comp
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  have hv2 : ComputableInPolyTime
      (fun q : ((SubdivisionInput × Point) × List (ℕ × ℕ)) × (ℕ × ℕ) => q.1.1.2.2) E encIntBin :=
    (ComputableInPolyTime.snd encIntBin encIntBin).comp
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  have hc1 : ComputableInPolyTime
      (fun q : ((SubdivisionInput × Point) × List (ℕ × ℕ)) × (ℕ × ℕ) => q.2.1) E encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hc2 : ComputableInPolyTime
      (fun q : ((SubdivisionInput × Point) × List (ℕ × ℕ)) × (ℕ × ℕ) => q.2.2) E encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hxl := computableInPolyTime_xInt.comp (hsegs.prod hc1)
  have hxr := computableInPolyTime_xInt.comp (hsegs.prod (unary_add_one hc1))
  have hyl := computableInPolyTime_yInt.comp (hsegs.prod hc2)
  have hyr := computableInPolyTime_yInt.comp (hsegs.prod (unary_add_one hc2))
  exact (((ComputableInPolyTime.intBin_le' hxl hv1).bool_and'
    (ComputableInPolyTime.intBin_le' hv1 hxr)).bool_and'
    (ComputableInPolyTime.intBin_le' hyl hv2)).bool_and'
    (ComputableInPolyTime.intBin_le' hv2 hyr)

/-! ### 5. Canonical NP Optimization Problem for `Stabbing-Subdivision` -/

/-- A duplicate-free list of subdivision vertices that stabs every bounded rectilinear face
whenever `segs` is a valid rectilinear subdivision. -/
@[expose] def IsVertexStabbingRoute (segs : SubdivisionInput) (pts : Route) : Prop :=
  pts.Nodup ∧ (∀ v ∈ pts, v ∈ subdivisionVertices segs) ∧
    (IsValidSubdivision segs → IsStabbingSet (boundedFaces segs) (pts.toFinset.image realPoint))

/-- Computable polynomial-time feasibility checker for `IsVertexStabbingRoute`. -/
@[expose] def checkVertexStabbingRoute (segs : SubdivisionInput) (pts : Route) : Bool :=
  decide pts.Nodup &&
  pts.all (fun v => (subdivisionVertexList segs).contains v) &&
  (!decide (IsValidSubdivision segs) ||
    (boundedFaceCells segs).all fun F => pts.any fun v => vertexStabsFaceCells segs v F)

/-- Exact correctness of `checkVertexStabbingRoute`. -/
theorem checkVertexStabbingRoute_eq_true_iff (segs : SubdivisionInput) (pts : Route) :
    checkVertexStabbingRoute segs pts = true ↔ IsVertexStabbingRoute segs pts := by
  simp only [checkVertexStabbingRoute, IsVertexStabbingRoute, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true,
    List.contains_eq_mem, List.any_eq_true, mem_subdivisionVertices_iff]
  constructor
  · rintro ⟨⟨hnd, hsub⟩, hstab_bool⟩
    refine ⟨hnd, hsub, fun hval f hf => ?_⟩
    have hstab_cells : ∀ F ∈ boundedFaceCells segs, ∃ v ∈ pts, vertexStabsFaceCells segs v F =
      true :=
      hstab_bool.elim (fun hn => absurd hval hn) id
    by_cases hdeg : xCount segs = 0 ∨ yCount segs = 0
    · have hemp : boundedFaces segs = ∅ :=
        boundedFaces_eq_empty_of_open_empty (boundedOpenFaces_eq_empty_of_degenerate hdeg)
      rw [hemp] at hf; exact False.elim hf
    · push Not at hdeg
      have hx : 0 < xCount segs := Nat.pos_of_ne_zero hdeg.1
      have hy : 0 < yCount segs := Nat.pos_of_ne_zero hdeg.2
      rw [boundedFaces_eq_image_comp hval hx hy] at hf
      obtain ⟨C, hCne, rfl⟩ := hf
      have hF : compCellList segs C ∈ boundedFaceCells segs :=
        mem_boundedFaceCells_iff.mpr ⟨C, hCne, rfl⟩
      obtain ⟨v, hv_pts, hv_stabs⟩ := hstab_cells _ hF
      exact ⟨realPoint v, Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hv_pts),
        (vertexStabsFaceCells_compCellList_iff hval hx hy hCne v).mp hv_stabs⟩
  · rintro ⟨hnd, hsub, hstab⟩
    refine ⟨⟨hnd, hsub⟩, ?_⟩
    by_cases hval : IsValidSubdivision segs
    · right
      intro F hF
      obtain ⟨C, hCne, rfl⟩ := mem_boundedFaceCells_iff.mp hF
      obtain ⟨u, hu⟩ := C.nonempty_supp
      have hu_ne : u ≠ none := fun h => hCne (by rw [← (C.mem_supp_iff u).mp hu, h])
      obtain ⟨c, rfl⟩ := Option.ne_none_iff_exists'.mp hu_ne
      have hx : 0 < xCount segs := Nat.pos_of_ne_zero (by have := c.1.isLt; omega)
      have hy : 0 < yCount segs := Nat.pos_of_ne_zero (by have := c.2.isLt; omega)
      have hf : closure (compRegion segs hx hy C) ∈ boundedFaces segs :=
        (boundedFaces_eq_image_comp hval hx hy).symm ▸ ⟨C, hCne, rfl⟩
      obtain ⟨p, hp_img, hp_f⟩ := hstab hval _ hf
      obtain ⟨v, hv_fin, rfl⟩ := Finset.mem_image.mp hp_img
      exact ⟨v, List.mem_toFinset.mp hv_fin,
        (vertexStabsFaceCells_compCellList_iff hval hx hy hCne v).mpr hp_f⟩
    · exact Or.inl hval

/-- `checkVertexStabbingRoute` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_checkVertexStabbingRoute :
    ComputableInPolyTime (fun p : SubdivisionInput × Route => checkVertexStabbingRoute p.1 p.2)
      (encPair encSubdivision encRoute) encBool := by
  let E := encPair encSubdivision encRoute
  dsimp only [checkVertexStabbingRoute]
  have h1 : ComputableInPolyTime (fun p : SubdivisionInput × Route => decide p.2.Nodup) E encBool :=
    ComputableInPolyTime.decide_nodup (ComputableInPolyTime.snd _ _)
  have h2 : ComputableInPolyTime
      (fun p : SubdivisionInput × Route => p.2.all fun v => (subdivisionVertexList p.1).contains v)
      E encBool := by
    apply ComputableInPolyTime.allWithInput (ComputableInPolyTime.snd _ _)
    exact ComputableInPolyTime.contains
      (computableInPolyTime_subdivisionVertexList.comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
      (ComputableInPolyTime.snd _ _)
  have h3a : ComputableInPolyTime
      (fun p : SubdivisionInput × Route => !decide (IsValidSubdivision p.1)) E encBool :=
    ComputableInPolyTime.bool_not.comp
      (computableInPolyTime_isValidSubdivision.comp (ComputableInPolyTime.fst _ _))
  have h3b : ComputableInPolyTime
      (fun p : SubdivisionInput × Route =>
        (boundedFaceCells p.1).all fun F => p.2.any fun v => vertexStabsFaceCells p.1 v F)
      E encBool := by
    apply ComputableInPolyTime.allWithInput
      (computableInPolyTime_boundedFaceCells.comp (ComputableInPolyTime.fst _ _))
    apply ComputableInPolyTime.anyWithInput
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    let encF := encList (encPair encUnary encUnary)
    let E' := encPair (encPair E encF) encPoint
    have hsegs : ComputableInPolyTime
        (fun q : ((SubdivisionInput × Route) × List (ℕ × ℕ)) × Point => q.1.1.1)
        E' encSubdivision :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hF : ComputableInPolyTime
        (fun q : ((SubdivisionInput × Route) × List (ℕ × ℕ)) × Point => q.1.2) E' encF :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hv : ComputableInPolyTime
        (fun q : ((SubdivisionInput × Route) × List (ℕ × ℕ)) × Point => q.2) E' encPoint :=
      ComputableInPolyTime.snd _ _
    exact computableInPolyTime_vertexStabsFaceCells.comp ((hsegs.prod hv).prod hF)
  exact (h1.bool_and' h2).bool_and' (h3a.bool_or' h3b)

/-- Canonical `NPOptimizationProblem` for `(P1)` `Stabbing-Subdivision` (Sections 2.2–2.3 of
arXiv:1809.07214): minimize the number of subdivision vertices stabbing all bounded faces. -/
noncomputable def stabbingOptProblem : NPOptimizationProblem encSubdivision encRoute where
  Feasible := IsVertexStabbingRoute
  exists_feasible segs := by
    by_cases hval : IsValidSubdivision segs
    · refine ⟨(subdivisionVertexList segs).eraseDupsBy (fun a b => decide (a = b)),
        List.nodup_eraseDupsBy_eq _, fun v hv =>
          mem_subdivisionVertices_iff.mpr (List.mem_eraseDupsBy_eq.mp hv),
        fun _ f hf => ?_⟩
      by_cases hdeg : xCount segs = 0 ∨ yCount segs = 0
      · have hemp : boundedFaces segs = ∅ :=
          boundedFaces_eq_empty_of_open_empty (boundedOpenFaces_eq_empty_of_degenerate hdeg)
        rw [hemp] at hf; exact False.elim hf
      · push Not at hdeg
        have hx : 0 < xCount segs := Nat.pos_of_ne_zero hdeg.1
        have hy : 0 < yCount segs := Nat.pos_of_ne_zero hdeg.2
        rw [boundedFaces_eq_image_comp hval hx hy] at hf
        obtain ⟨C, hCne, rfl⟩ := hf
        obtain ⟨v, hv, hvC⟩ := exists_vertex_in_bounded_comp hval hx hy hCne
        refine ⟨realPoint v, Finset.mem_image_of_mem _ (List.mem_toFinset.mpr ?_), hvC⟩
        rw [List.mem_eraseDupsBy_eq]
        exact mem_subdivisionVertices_iff.mp hv
    · exact ⟨[], List.nodup_nil, fun _ h => by simp at h, fun hv => absurd hv hval⟩
  feasible_mem_P := by
    rw [mem_P]
    exact ⟨fun p => checkVertexStabbingRoute p.1 p.2, computableInPolyTime_checkVertexStabbingRoute,
      fun p => (checkVertexStabbingRoute_eq_true_iff p.1 p.2).symm⟩
  solution_length_bound := by
    let L : SubdivisionInput → ℕ :=
      fun segs => (encList encPoint (subdivisionVertexList segs)).length
    have hL : ComputableInPolyTime L encSubdivision encUnary :=
      (ComputableInPolyTime.encoding_length (encList encPoint)).comp
        computableInPolyTime_subdivisionVertexList
    have hB : PolyBounded (fun segs => (encSubdivision segs).length)
        (fun segs => L segs * (2 * L segs + 1)) :=
      (by fun_prop : ComputableInPolyTime (fun segs => L segs * (2 * L segs + 1))
        encSubdivision encUnary).polyBounded
    obtain ⟨p, hp⟩ := hB.exists_polynomial
    refine ⟨p, fun segs pts ⟨hnd, hsub, _⟩ => ?_⟩
    have helem : ∀ v ∈ pts, (encPoint v).length ≤ L segs := fun v hv =>
      SizedListEncoding.length_elem_le (encA := encPoint) (encL := encList encPoint)
        (subdivisionVertexList segs) v (mem_subdivisionVertices_iff.mp (hsub v hv))
    have hlen_le : pts.length ≤ L segs := by
      have hcard : pts.toFinset.card ≤ (subdivisionVertexList segs).toFinset.card :=
        Finset.card_le_card fun v hv => hsub v (List.mem_toFinset.mp hv)
      calc pts.length = pts.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
        _ ≤ (subdivisionVertexList segs).toFinset.card := hcard
        _ ≤ (subdivisionVertexList segs).length := List.toFinset_card_le _
        _ ≤ L segs := SizedListEncoding.length_le (encA := encPoint) (encL := encList encPoint) _
    exact ((length_encList_le encPoint pts helem).trans
      (Nat.mul_le_mul_right (2 * L segs + 1) hlen_le)).trans (hp segs)
  value := fun p => p.2.length
  computableInPolyTime_value :=
    ComputableInPolyTime.length_list_binary' (ComputableInPolyTime.snd _ _)
  goal := .minimize

/-- Semantic characterization of `stabbingOptProblem.Feasible`. -/
theorem stabbingOptProblem_feasible (segs : SubdivisionInput) (pts : Route) :
    stabbingOptProblem.Feasible segs pts ↔ IsVertexStabbingRoute segs pts := by
  rfl

/-- Objective value of `stabbingOptProblem`. -/
theorem stabbingOptProblem_value (p : SubdivisionInput × Route) :
    stabbingOptProblem.value p = p.2.length := by
  rfl

/-- Optimization goal of `stabbingOptProblem`. -/
theorem stabbingOptProblem_goal :
    stabbingOptProblem.goal = .minimize := by
  rfl

/-- Bridge to arbitrary real-plane stabbing sets: any `k`-approximate solution `pts` to
`stabbingOptProblem` on a valid subdivision `segs` stabs all bounded faces of `segs` and satisfies
`k * pts.length ≤ (k + 1) * S.card` for every real-plane stabbing set `S : Finset (ℝ × ℝ)`. -/
theorem stabbingOptProblem_isApproximate_real {segs : SubdivisionInput}
    (hval : IsValidSubdivision segs) {k : ℕ} {pts : Route}
    (happrox : stabbingOptProblem.IsApproximate k segs pts) :
    IsStabbingSet (boundedFaces segs) (pts.toFinset.image realPoint) ∧
    ∀ S : Finset (ℝ × ℝ), IsStabbingSet (boundedFaces segs) S →
      k * pts.length ≤ (k + 1) * S.card := by
  refine ⟨happrox.1.2.2 hval, fun S hS => ?_⟩
  obtain ⟨V, hVsub, hVcard, hVstab⟩ := exists_optimal_vertex_stabbing hval hS
  let vlist := V.toList
  have hfeas : stabbingOptProblem.Feasible segs vlist := by
    refine ⟨V.nodup_toList, fun v hv => hVsub (Finset.mem_toList.mp hv), fun _ => ?_⟩
    simpa [vlist, Finset.toList_toFinset] using hVstab
  have hopt := happrox.2 vlist hfeas
  have hvlen : vlist.length = V.card := Finset.length_toList V
  dsimp [stabbingOptProblem] at hopt
  rw [hvlen] at hopt
  exact hopt.trans (Nat.mul_le_mul_left (k + 1) hVcard)

end Papers.arxiv_1809_07214
