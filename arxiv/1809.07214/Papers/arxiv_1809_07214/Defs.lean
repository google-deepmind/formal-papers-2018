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

public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Geometry.Orthogonal.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.Geometry.Orthogonal
public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Instances.Real.Lemmas

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Core Definitions for Covering and Packing of Rectilinear Subdivisions

Defines rectilinear planar subdivisions induced by finite lists of integer-endpoint axis-parallel
line segments in `ℝ × ℝ`, their bounded open and closed rectilinear faces (via topological
connected components of the complement), rectangular faces, subdivision vertices, and the three
geometric covering/packing problems studied in arXiv:1809.07214 (*Covering and Packing of
Rectilinear Subdivision* by Satyabrata Jana and Supantha Pandit):

1. `StabbingSubdivision` / `StabbingSubdivisionRect` (`(P1)` `\stab`): stabbing bounded faces by
   a minimum number of real points in the plane.
2. `IndependentSubdivision` / `IndependentSubdivisionRect` (`(P2)` `\ind`): selecting a maximum
   collection of pairwise non-intersecting bounded faces.
3. `DominatingSubdivision` / `DominatingSubdivisionRect` (`(P3)` `\dom`): selecting a minimum
   collection of bounded faces intersecting every other bounded face.

## Main definitions

* `SubdivisionInput`, `IsValidSubdivision`, `encSubdivision`
* `arrangement`, `boundedOpenFaces`, `boundedFaces`, `IsRectFace`, `rectFaces`
* `subdivisionVertices`, `IsStabbingSet`, `IsIndependentFaces`, `IsDominatingFaces`
* `SubdivisionTargetInstance`, `encSubdivisionTarget`
* `StabbingSubdivision`, `StabbingSubdivisionRect`
* `IndependentSubdivision`, `IndependentSubdivisionRect`
* `DominatingSubdivision`, `DominatingSubdivisionRect`
-/

public section

namespace Papers.arxiv_1809_07214

open Cslib.Orthogonal Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Axis-Parallel Segment Arrangements and Faces -/

/-- A single integer-endpoint line segment given by its two endpoints. -/
abbrev SegmentInput : Type := Point × Point

/-- A finite list of integer-endpoint segments specifying a planar arrangement. -/
abbrev SubdivisionInput : Type := List SegmentInput

/-- Binary encoding of an integer-endpoint segment. -/
@[expose] def encSegmentInput : SegmentInput ↪ List Bool :=
  encPair encPoint encPoint

/-- Binary encoding of a list of integer-endpoint segments. -/
@[expose] def encSubdivision : SubdivisionInput ↪ List Bool :=
  encList encSegmentInput

/-- A segment list specifies a valid rectilinear subdivision when every segment is proper and
axis-aligned (horizontal or vertical with distinct endpoints). -/
@[expose] def IsValidSubdivision (segs : SubdivisionInput) : Prop :=
  ∀ s ∈ segs, AxisAligned s.1 s.2

instance : DecidablePred IsValidSubdivision :=
  fun segs => inferInstanceAs (Decidable (∀ s ∈ segs, AxisAligned s.1 s.2))

/-- The closed real-plane arrangement formed by the union of all segments in `segs`. -/
@[expose] def arrangement (segs : SubdivisionInput) : Set (ℝ × ℝ) :=
  ⋃ s ∈ segs, Cslib.Orthogonal.segment s.1 s.2

/-- The bounded open faces of the planar subdivision induced by `segs`: bounded connected
components of the complement `(arrangement segs)ᶜ` in `ℝ × ℝ`. -/
@[expose] def boundedOpenFaces (segs : SubdivisionInput) : Set (Set (ℝ × ℝ)) :=
  {U | ∃ x ∈ (arrangement segs)ᶜ, U = connectedComponentIn (arrangement segs)ᶜ x ∧
    Bornology.IsBounded U}

/-- The closed bounded rectilinear faces of the planar subdivision induced by `segs`, given as
closures of the bounded open faces. -/
@[expose] def boundedFaces (segs : SubdivisionInput) : Set (Set (ℝ × ℝ)) :=
  closure '' boundedOpenFaces segs

/-- A closed face is rectangular if it equals a nondegenerate closed axis-aligned rectangle
`[x₁, x₂] × [y₁, y₂]` with `x₁ < x₂` and `y₁ < y₂`. -/
@[expose] def IsRectFace (f : Set (ℝ × ℝ)) : Prop :=
  ∃ x₁ x₂ y₁ y₂ : ℝ, x₁ < x₂ ∧ y₁ < y₂ ∧ f = Set.Icc x₁ x₂ ×ˢ Set.Icc y₁ y₂

/-- The rectangular bounded faces of the planar subdivision induced by `segs`. -/
@[expose] def rectFaces (segs : SubdivisionInput) : Set (Set (ℝ × ℝ)) :=
  {f ∈ boundedFaces segs | IsRectFace f}

/-- Whether two axis-aligned segments cross or meet as a horizontal-vertical pair at integer
point `p`. -/
@[expose] def hvIntersection (s t : SegmentInput) : Option Point :=
  if s.1.2 = s.2.2 ∧ t.1.1 = t.2.1 ∧
      min s.1.1 s.2.1 ≤ t.1.1 ∧ t.1.1 ≤ max s.1.1 s.2.1 ∧
      min t.1.2 t.2.2 ≤ s.1.2 ∧ s.1.2 ≤ max t.1.2 t.2.2 then
    some (t.1.1, s.1.2)
  else none

/-- All geometric vertices of the rectilinear subdivision induced by `segs`: all segment endpoints
together with all intersection points of horizontal and vertical segments. -/
@[expose] def subdivisionVertexList (segs : SubdivisionInput) : List Point :=
  (segs.flatMap fun s => [s.1, s.2]) ++
    (segs.flatMap fun s => segs.filterMap fun t => hvIntersection s t)

/-- The finite set of vertices of the rectilinear subdivision induced by `segs`. -/
@[expose] def subdivisionVertices (segs : SubdivisionInput) : Finset Point :=
  (subdivisionVertexList segs).toFinset

/-- Characterization of `IsValidSubdivision`. -/
theorem isValidSubdivision_iff {segs : SubdivisionInput} :
    IsValidSubdivision segs ↔ ∀ s ∈ segs, AxisAligned s.1 s.2 := Iff.rfl

/-- Point membership characterization for `arrangement`. -/
theorem mem_arrangement_iff {segs : SubdivisionInput} {p : ℝ × ℝ} :
    p ∈ arrangement segs ↔ ∃ s ∈ segs, p ∈ Cslib.Orthogonal.segment s.1 s.2 := by
  simp only [arrangement, Set.mem_iUnion, exists_prop]

/-- Face membership characterization for `boundedFaces`. -/
theorem mem_boundedFaces_iff {segs : SubdivisionInput} {f : Set (ℝ × ℝ)} :
    f ∈ boundedFaces segs ↔ ∃ U ∈ boundedOpenFaces segs, closure U = f := Iff.rfl

/-- Image formula for `boundedFaces`. -/
theorem boundedFaces_eq_image (segs : SubdivisionInput) :
    boundedFaces segs = closure '' boundedOpenFaces segs := rfl

/-- When `boundedOpenFaces segs` is empty, `boundedFaces segs` is also empty. -/
theorem boundedFaces_eq_empty_of_open_empty {segs : SubdivisionInput}
    (h : boundedOpenFaces segs = ∅) : boundedFaces segs = ∅ := by
  simp [boundedFaces, h]

/-- Evaluation formula for `hvIntersection`. -/
theorem hvIntersection_eq (s t : SegmentInput) :
    hvIntersection s t =
      if s.1.2 = s.2.2 ∧ t.1.1 = t.2.1 ∧
          min s.1.1 s.2.1 ≤ t.1.1 ∧ t.1.1 ≤ max s.1.1 s.2.1 ∧
          min t.1.2 t.2.2 ≤ s.1.2 ∧ s.1.2 ≤ max t.1.2 t.2.2 then
        some (t.1.1, s.1.2)
      else none := rfl

/-- Membership characterization for `subdivisionVertexList`. -/
theorem mem_subdivisionVertexList_iff {segs : SubdivisionInput} {p : Point} :
    p ∈ subdivisionVertexList segs ↔
      (∃ s ∈ segs, p = s.1 ∨ p = s.2) ∨
      (∃ s ∈ segs, ∃ t ∈ segs, hvIntersection s t = some p) := by
  simp only [subdivisionVertexList, List.mem_append, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_filterMap]

/-- Membership characterization for `subdivisionVertices`. -/
theorem mem_subdivisionVertices_iff {segs : SubdivisionInput} {p : Point} :
    p ∈ subdivisionVertices segs ↔ p ∈ subdivisionVertexList segs :=
  List.mem_toFinset

/-- Every endpoint of a segment in `segs` is a vertex of the subdivision. -/
theorem fst_mem_subdivisionVertices {segs : SubdivisionInput} {s : SegmentInput} (hs : s ∈ segs) :
    s.1 ∈ subdivisionVertices segs := by
  simp only [subdivisionVertices, subdivisionVertexList, List.mem_toFinset, List.mem_append,
    List.mem_flatMap, List.mem_cons]
  exact Or.inl ⟨s, hs, Or.inl rfl⟩

/-- Every second endpoint of a segment in `segs` is a vertex of the subdivision. -/
theorem snd_mem_subdivisionVertices {segs : SubdivisionInput} {s : SegmentInput} (hs : s ∈ segs) :
    s.2 ∈ subdivisionVertices segs := by
  simp only [subdivisionVertices, subdivisionVertexList, List.mem_toFinset, List.mem_append,
    List.mem_flatMap, List.mem_cons]
  exact Or.inl ⟨s, hs, Or.inr (Or.inl rfl)⟩

/-- Every horizontal-vertical intersection of segments in `segs` is a vertex of the subdivision. -/
theorem hvIntersection_mem_subdivisionVertices {segs : SubdivisionInput} {s t : SegmentInput}
    (hs : s ∈ segs) (ht : t ∈ segs) {p : Point} (hp : hvIntersection s t = some p) :
    p ∈ subdivisionVertices segs := by
  simp only [subdivisionVertices, subdivisionVertexList, List.mem_toFinset, List.mem_append,
    List.mem_flatMap, List.mem_filterMap]
  exact Or.inr ⟨s, hs, t, ht, hp⟩

/-! ### 2. Covering and Packing Predicates -/

/-- A finite set of real points `S` stabs a collection of faces `F` if every face `f ∈ F` contains
at least one point of `S`. -/
@[expose] def IsStabbingSet (F : Set (Set (ℝ × ℝ))) (S : Finset (ℝ × ℝ)) : Prop :=
  ∀ f ∈ F, ∃ p ∈ S, p ∈ f

/-- A finite set of faces `F'` is independent if distinct faces in `F'` are disjoint (sharing
neither an edge nor a vertex). -/
@[expose] def IsIndependentFaces (F' : Finset (Set (ℝ × ℝ))) : Prop :=
  ∀ f₁ ∈ F', ∀ f₂ ∈ F', f₁ ≠ f₂ → Disjoint f₁ f₂

/-- A finite set of faces `D` dominates a face collection `F` if every face in `F` has nonempty
intersection with some face in `D`. -/
@[expose] def IsDominatingFaces (F : Set (Set (ℝ × ℝ))) (D : Finset (Set (ℝ × ℝ))) : Prop :=
  ∀ f ∈ F, ∃ g ∈ D, (f ∩ g).Nonempty

/-- Equivalent characterization matching the paper's `(P3)` phrasing (`∀ f ∈ F \ D, ...`) when
every face in `F` is nonempty. -/
theorem isDominatingFaces_iff_sdiff {F : Set (Set (ℝ × ℝ))} {D : Finset (Set (ℝ × ℝ))}
    (hne : ∀ f ∈ F, f.Nonempty) :
    IsDominatingFaces F D ↔ ∀ f ∈ F, f ∉ D → ∃ g ∈ D, (f ∩ g).Nonempty := by
  constructor
  · intro h f hf _
    exact h f hf
  · intro h f hf
    by_cases hfD : f ∈ D
    · exact ⟨f, hfD, by simpa only [Set.inter_self] using hne f hf⟩
    · exact h f hf hfD

/-! ### 3. Decision Problem Instances and Languages -/

/-- An instance `(segs, k)` for the decision versions of `Stabbing-Subdivision`,
`Independent-Subdivision`, and `Dominating-Subdivision`. -/
@[ext] structure SubdivisionTargetInstance where
  /-- The axis-parallel line segments inducing the planar subdivision. -/
  segs : SubdivisionInput
  /-- The target cardinality bound. -/
  k : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `(segs, k)`. -/
enc_structure encSubdivisionTarget : SubdivisionTargetInstance where
  segs : encSubdivision,
  k : encNat

/-- Decision version of `(P1)` `Stabbing-Subdivision` for all bounded rectilinear faces: valid
subdivisions whose bounded faces can be stabbed by at most `k` points in `ℝ × ℝ`. -/
@[expose] def StabbingSubdivision : Set SubdivisionTargetInstance :=
  {x | IsValidSubdivision x.segs ∧
    ∃ S : Finset (ℝ × ℝ), S.card ≤ x.k ∧ IsStabbingSet (boundedFaces x.segs) S}

/-- Decision version of `(P1)` `Stabbing-Subdivision` restricted to rectangular bounded faces. -/
@[expose] def StabbingSubdivisionRect : Set SubdivisionTargetInstance :=
  {x | IsValidSubdivision x.segs ∧
    ∃ S : Finset (ℝ × ℝ), S.card ≤ x.k ∧ IsStabbingSet (rectFaces x.segs) S}

/-- Decision version of `(P2)` `Independent-Subdivision` for all bounded rectilinear faces: valid
subdivisions admitting at least `k` pairwise disjoint bounded faces. -/
@[expose] def IndependentSubdivision : Set SubdivisionTargetInstance :=
  {x | IsValidSubdivision x.segs ∧
    ∃ F' : Finset (Set (ℝ × ℝ)), (↑F' : Set (Set (ℝ × ℝ))) ⊆ boundedFaces x.segs ∧
      IsIndependentFaces F' ∧ x.k ≤ F'.card}

/-- Decision version of `(P2)` `Independent-Subdivision` restricted to rectangular bounded faces.
-/
@[expose] def IndependentSubdivisionRect : Set SubdivisionTargetInstance :=
  {x | IsValidSubdivision x.segs ∧
    ∃ F' : Finset (Set (ℝ × ℝ)), (↑F' : Set (Set (ℝ × ℝ))) ⊆ rectFaces x.segs ∧
      IsIndependentFaces F' ∧ x.k ≤ F'.card}

/-- Decision version of `(P3)` `Dominating-Subdivision` for all bounded rectilinear faces: valid
subdivisions admitting a dominating set of at most `k` bounded faces. -/
@[expose] def DominatingSubdivision : Set SubdivisionTargetInstance :=
  {x | IsValidSubdivision x.segs ∧
    ∃ D : Finset (Set (ℝ × ℝ)), (↑D : Set (Set (ℝ × ℝ))) ⊆ boundedFaces x.segs ∧
      IsDominatingFaces (boundedFaces x.segs) D ∧ D.card ≤ x.k}

/-- Decision version of `(P3)` `Dominating-Subdivision` restricted to rectangular bounded faces.
-/
@[expose] def DominatingSubdivisionRect : Set SubdivisionTargetInstance :=
  {x | IsValidSubdivision x.segs ∧
    ∃ D : Finset (Set (ℝ × ℝ)), (↑D : Set (Set (ℝ × ℝ))) ⊆ rectFaces x.segs ∧
      IsDominatingFaces (rectFaces x.segs) D ∧ D.card ≤ x.k}

/-- Membership characterization for `StabbingSubdivision`. -/
theorem mem_stabbingSubdivision_iff {x : SubdivisionTargetInstance} :
    x ∈ StabbingSubdivision ↔ IsValidSubdivision x.segs ∧
      ∃ S : Finset (ℝ × ℝ), S.card ≤ x.k ∧ IsStabbingSet (boundedFaces x.segs) S := Iff.rfl

/-- Membership characterization for `StabbingSubdivisionRect`. -/
theorem mem_stabbingSubdivisionRect_iff {x : SubdivisionTargetInstance} :
    x ∈ StabbingSubdivisionRect ↔ IsValidSubdivision x.segs ∧
      ∃ S : Finset (ℝ × ℝ), S.card ≤ x.k ∧ IsStabbingSet (rectFaces x.segs) S := Iff.rfl

/-- Membership characterization for `IndependentSubdivision`. -/
theorem mem_independentSubdivision_iff {x : SubdivisionTargetInstance} :
    x ∈ IndependentSubdivision ↔ IsValidSubdivision x.segs ∧
      ∃ F' : Finset (Set (ℝ × ℝ)), (↑F' : Set (Set (ℝ × ℝ))) ⊆ boundedFaces x.segs ∧
        IsIndependentFaces F' ∧ x.k ≤ F'.card := Iff.rfl

/-- Membership characterization for `IndependentSubdivisionRect`. -/
theorem mem_independentSubdivisionRect_iff {x : SubdivisionTargetInstance} :
    x ∈ IndependentSubdivisionRect ↔ IsValidSubdivision x.segs ∧
      ∃ F' : Finset (Set (ℝ × ℝ)), (↑F' : Set (Set (ℝ × ℝ))) ⊆ rectFaces x.segs ∧
        IsIndependentFaces F' ∧ x.k ≤ F'.card := Iff.rfl

/-- Membership characterization for `DominatingSubdivision`. -/
theorem mem_dominatingSubdivision_iff {x : SubdivisionTargetInstance} :
    x ∈ DominatingSubdivision ↔ IsValidSubdivision x.segs ∧
      ∃ D : Finset (Set (ℝ × ℝ)), (↑D : Set (Set (ℝ × ℝ))) ⊆ boundedFaces x.segs ∧
        IsDominatingFaces (boundedFaces x.segs) D ∧ D.card ≤ x.k := Iff.rfl

/-- Membership characterization for `DominatingSubdivisionRect`. -/
theorem mem_dominatingSubdivisionRect_iff {x : SubdivisionTargetInstance} :
    x ∈ DominatingSubdivisionRect ↔ IsValidSubdivision x.segs ∧
      ∃ D : Finset (Set (ℝ × ℝ)), (↑D : Set (Set (ℝ × ℝ))) ⊆ rectFaces x.segs ∧
        IsDominatingFaces (rectFaces x.segs) D ∧ D.card ≤ x.k := Iff.rfl

end Papers.arxiv_1809_07214
