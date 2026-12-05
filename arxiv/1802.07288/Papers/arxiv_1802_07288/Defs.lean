module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroshi Okumura, "A note on a problem
   invoving a square in a curvilinear triangle", arXiv:1802.07288 (v1),
   https://arxiv.org/abs/1802.07288v1. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Projection
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Geometric Definitions for Squares and Congruent Circles in a Curvilinear Triangle

Foundational planar Euclidean definitions and API lemmas for Hiroshi Okumura's note
*A note on a problem invoving a square in a curvilinear triangle* (`arXiv:1802.07288v1`):

* **Lines, perpendicular feet, and line-circle tangency**: `IsLine`, `footOfPerp`,
  `LineTangentToCircle`, and `OnSameSideOfLine` in real Euclidean affine spaces.
* **Externally tangent circles and chains on a line**: `ExternallyTangentCircles`,
  `ExternallyTangentCirclesAt` (including internal division of the segment of centers in ratio
  `r₁ : r₂`), and `CongruentCirclesOnLine` (a chain of congruent circles touching a line from
  the same side without backtracking).
* **Curvilinear triangle and inscribed square**: `IsCurvilinearTriangleConfig`,
  `InCurvilinearTriangle`, `CircleInCurvilinearTriangle`, and `IsSquare`.

## Main declarations

* `Papers.arxiv_1802_07288.IsLine`, `Papers.arxiv_1802_07288.footOfPerp`,
  `Papers.arxiv_1802_07288.LineTangentToCircle`,
  `Papers.arxiv_1802_07288.OnSameSideOfLine`.
* `Papers.arxiv_1802_07288.ExternallyTangentCircles`,
  `Papers.arxiv_1802_07288.ExternallyTangentCirclesAt`,
  `Papers.arxiv_1802_07288.ExternallyTangentCirclesAt.eq_lineMap`,
  `Papers.arxiv_1802_07288.CongruentCirclesOnLine`.
* `Papers.arxiv_1802_07288.IsCurvilinearTriangleConfig`,
  `Papers.arxiv_1802_07288.InCurvilinearTriangle`,
  `Papers.arxiv_1802_07288.CircleInCurvilinearTriangle`,
  `Papers.arxiv_1802_07288.IsSquare`.

## Source correspondence

* `arxiv_square.tex` (`arXiv:1802.07288v1`):
  - Problem 1 (lines 150–165): `IsCurvilinearTriangleConfig`, `InCurvilinearTriangle`,
    `IsSquare`.
  - Lines 183–191: `CongruentCirclesOnLine`, `CircleInCurvilinearTriangle`.
  - Proof of Theorem 1 (lines 207–209): `ExternallyTangentCirclesAt.eq_lineMap`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_1802_07288

section LinesAndPerpendiculars

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- A one-dimensional affine subspace (line) in a real affine space `P`. -/
structure IsLine (L : AffineSubspace ℝ P) : Prop where
  /-- The line is nonempty. -/
  nonempty : (L : Set P).Nonempty
  /-- The direction of the line is one-dimensional. -/
  finrank_eq_one : Module.finrank ℝ L.direction = 1

/-- Characterization of `IsLine`. -/
@[simp]
theorem isLine_iff {L : AffineSubspace ℝ P} :
    IsLine L ↔ (L : Set P).Nonempty ∧ Module.finrank ℝ L.direction = 1 :=
  ⟨fun h ↦ ⟨h.nonempty, h.finrank_eq_one⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- The foot of the perpendicular (orthogonal projection) from `p` onto a nonempty
finite-dimensional affine subspace `L`. -/
noncomputable def footOfPerp (L : AffineSubspace ℝ P) (hL : (L : Set P).Nonempty)
    [FiniteDimensional ℝ L.direction] (p : P) : P :=
  (L.direction.starProjection (p -ᵥ hL.some) : V) +ᵥ hL.some

/-- Definitional expansion of `footOfPerp`. -/
theorem footOfPerp_def (L : AffineSubspace ℝ P) (hL : (L : Set P).Nonempty)
    [FiniteDimensional ℝ L.direction] (p : P) :
    footOfPerp L hL p = (L.direction.starProjection (p -ᵥ hL.some) : V) +ᵥ hL.some :=
  rfl

/-- The foot of the perpendicular `footOfPerp L hL p` lies on `L`. -/
@[simp]
theorem footOfPerp_mem (L : AffineSubspace ℝ P) (hL : (L : Set P).Nonempty)
    [FiniteDimensional ℝ L.direction] (p : P) :
    footOfPerp L hL p ∈ L :=
  AffineSubspace.vadd_mem_of_mem_direction
    (L.direction.starProjection_apply_mem (p -ᵥ hL.some)) hL.some_mem

/-- The displacement `p -ᵥ footOfPerp L hL p` is orthogonal to the direction of `L`. -/
theorem vsub_footOfPerp_mem_orthogonal (L : AffineSubspace ℝ P) (hL : (L : Set P).Nonempty)
    [FiniteDimensional ℝ L.direction] (p : P) :
    p -ᵥ footOfPerp L hL p ∈ L.directionᗮ := by
  rw [footOfPerp_def, vsub_vadd_eq_vsub_sub]
  exact L.direction.sub_starProjection_mem_orthogonal (p -ᵥ hL.some)

/-- Characterization of `footOfPerp`: `q = footOfPerp L hL p` iff `q ∈ L` and
`p -ᵥ q ∈ L.directionᗮ`. -/
theorem eq_footOfPerp_iff {L : AffineSubspace ℝ P} (hL : (L : Set P).Nonempty)
    [FiniteDimensional ℝ L.direction] {p q : P} :
    q = footOfPerp L hL p ↔ q ∈ L ∧ p -ᵥ q ∈ L.directionᗮ := by
  constructor
  · rintro rfl
    exact ⟨footOfPerp_mem L hL p, vsub_footOfPerp_mem_orthogonal L hL p⟩
  · rintro ⟨hq, horth⟩
    set q₀ := footOfPerp L hL p
    have hdir : q₀ -ᵥ q ∈ L.direction :=
      AffineSubspace.vsub_mem_direction (footOfPerp_mem L hL p) hq
    have horth' : q₀ -ᵥ q ∈ L.directionᗮ := by
      have heq : q₀ -ᵥ q = (p -ᵥ q) - (p -ᵥ q₀) := by
        rw [← vsub_sub_vsub_cancel_left p q q₀, ← neg_vsub_eq_vsub_rev p q₀]
        abel
      rw [heq]
      exact Submodule.sub_mem _ horth (vsub_footOfPerp_mem_orthogonal L hL p)
    have hbot : q₀ -ᵥ q ∈ (⊥ : Submodule ℝ V) := by
      rw [← Submodule.inf_orthogonal_eq_bot L.direction]
      exact ⟨hdir, horth'⟩
    rw [Submodule.mem_bot, vsub_eq_zero_iff_eq] at hbot
    exact hbot.symm

/-- If `p ∈ L`, then `footOfPerp L hL p = p`. -/
@[simp]
theorem footOfPerp_eq_self_of_mem {L : AffineSubspace ℝ P} (hL : (L : Set P).Nonempty)
    [FiniteDimensional ℝ L.direction] {p : P} (hp : p ∈ L) :
    footOfPerp L hL p = p :=
  ((eq_footOfPerp_iff hL).mpr ⟨hp, by rw [vsub_self]; exact Submodule.zero_mem _⟩).symm

/-- `footOfPerp L hL p = p` if and only if `p ∈ L`. -/
@[simp]
theorem footOfPerp_eq_self_iff {L : AffineSubspace ℝ P} (hL : (L : Set P).Nonempty)
    [FiniteDimensional ℝ L.direction] {p : P} :
    footOfPerp L hL p = p ↔ p ∈ L :=
  ⟨fun h ↦ h ▸ footOfPerp_mem L hL p, footOfPerp_eq_self_of_mem hL⟩

/-- `footOfPerp` commutes with affine isometry equivalences. -/
theorem footOfPerp_map {V₂ P₂ : Type*} [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂]
    [MetricSpace P₂] [NormedAddTorsor V₂ P₂]
    (e : P ≃ᵃⁱ[ℝ] P₂) (L : AffineSubspace ℝ P) (hL : (L : Set P).Nonempty)
    [FiniteDimensional ℝ L.direction]
    (hL₂ : ((L.map e.toAffineMap : AffineSubspace ℝ P₂) : Set P₂).Nonempty)
    [FiniteDimensional ℝ (L.map e.toAffineMap).direction] (p : P) :
    footOfPerp (L.map e.toAffineMap) hL₂ (e p) = e (footOfPerp L hL p) := by
  symm
  rw [eq_footOfPerp_iff hL₂]
  refine ⟨⟨footOfPerp L hL p, footOfPerp_mem L hL p, rfl⟩, ?_⟩
  rw [Submodule.mem_orthogonal]
  intro w hw
  rw [AffineSubspace.map_direction] at hw
  rcases hw with ⟨u, hu, rfl⟩
  have hev : e p -ᵥ e (footOfPerp L hL p) = e.linearIsometryEquiv (p -ᵥ footOfPerp L hL p) :=
    (e.map_vsub p (footOfPerp L hL p)).symm
  have hlin : (e.toAffineMap).linear u = e.linearIsometryEquiv u := rfl
  rw [hev, hlin, LinearIsometryEquiv.inner_map_map]
  exact Submodule.inner_right_of_mem_orthogonal hu (vsub_footOfPerp_mem_orthogonal L hL p)

/-- A line `L` is tangent to a sphere `α` of positive radius if the perpendicular distance from
`α.center` to `L` equals `α.radius`. -/
structure LineTangentToCircle (L : AffineSubspace ℝ P) (hL : IsLine L)
    [FiniteDimensional ℝ L.direction] (α : EuclideanGeometry.Sphere P) : Prop where
  /-- The circle has positive radius. -/
  radius_pos : 0 < α.radius
  /-- The perpendicular distance from the center to `L` equals the radius. -/
  dist_center_foot : dist α.center (footOfPerp L hL.nonempty α.center) = α.radius

/-- Characterization of `LineTangentToCircle`. -/
@[simp]
theorem lineTangentToCircle_iff {L : AffineSubspace ℝ P} {hL : IsLine L}
    [FiniteDimensional ℝ L.direction] {α : EuclideanGeometry.Sphere P} :
    LineTangentToCircle L hL α ↔
      0 < α.radius ∧ dist α.center (footOfPerp L hL.nonempty α.center) = α.radius :=
  ⟨fun h ↦ ⟨h.radius_pos, h.dist_center_foot⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Two points `p, q ∉ L` lie on the same open side of a line `L` if their perpendicular
displacements from `L` have strictly positive inner product. -/
structure OnSameSideOfLine (L : AffineSubspace ℝ P) (hL : IsLine L)
    [FiniteDimensional ℝ L.direction] (p q : P) : Prop where
  /-- The first point does not lie on `L`. -/
  left_notMem : p ∉ L
  /-- The second point does not lie on `L`. -/
  right_notMem : q ∉ L
  /-- The perpendicular displacements from `L` point to the same side. -/
  inner_pos : 0 < ⟪p -ᵥ footOfPerp L hL.nonempty p, q -ᵥ footOfPerp L hL.nonempty q⟫

/-- Characterization of `OnSameSideOfLine`. -/
@[simp]
theorem onSameSideOfLine_iff {L : AffineSubspace ℝ P} {hL : IsLine L}
    [FiniteDimensional ℝ L.direction] {p q : P} :
    OnSameSideOfLine L hL p q ↔
      p ∉ L ∧ q ∉ L ∧ 0 < ⟪p -ᵥ footOfPerp L hL.nonempty p, q -ᵥ footOfPerp L hL.nonempty q⟫ :=
  ⟨fun h ↦ ⟨h.left_notMem, h.right_notMem, h.inner_pos⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- Any point `p ∉ L` lies on the same side of `L` as itself. -/
theorem onSameSideOfLine_self {L : AffineSubspace ℝ P} {hL : IsLine L}
    [FiniteDimensional ℝ L.direction] {p : P} (hp : p ∉ L) :
    OnSameSideOfLine L hL p p := by
  refine ⟨hp, hp, ?_⟩
  rw [real_inner_self_pos (F := V), vsub_ne_zero]
  intro h
  exact hp ((footOfPerp_eq_self_iff hL.nonempty).mp h.symm)

/-- Symmetry of `OnSameSideOfLine`. -/
theorem OnSameSideOfLine.symm {L : AffineSubspace ℝ P} {hL : IsLine L}
    [FiniteDimensional ℝ L.direction] {p q : P} (h : OnSameSideOfLine L hL p q) :
    OnSameSideOfLine L hL q p :=
  ⟨h.right_notMem, h.left_notMem, real_inner_comm (F := V) _ _ ▸ h.inner_pos⟩

end LinesAndPerpendiculars

section TangentCircles

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Two circles `α₁` and `α₂` of positive radii touch externally when the distance between their
centers equals the sum of their radii. -/
structure ExternallyTangentCircles (α₁ α₂ : EuclideanGeometry.Sphere P) : Prop where
  /-- The first circle has positive radius. -/
  radius_left_pos : 0 < α₁.radius
  /-- The second circle has positive radius. -/
  radius_right_pos : 0 < α₂.radius
  /-- The distance between centers equals the sum of radii. -/
  dist_centers : dist α₁.center α₂.center = α₁.radius + α₂.radius

/-- Characterization of `ExternallyTangentCircles`. -/
@[simp]
theorem externallyTangentCircles_iff {α₁ α₂ : EuclideanGeometry.Sphere P} :
    ExternallyTangentCircles α₁ α₂ ↔
      0 < α₁.radius ∧ 0 < α₂.radius ∧ dist α₁.center α₂.center = α₁.radius + α₂.radius :=
  ⟨fun h ↦ ⟨h.radius_left_pos, h.radius_right_pos, h.dist_centers⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- Symmetry of external circle tangency. -/
theorem ExternallyTangentCircles.symm {α₁ α₂ : EuclideanGeometry.Sphere P}
    (h : ExternallyTangentCircles α₁ α₂) : ExternallyTangentCircles α₂ α₁ :=
  ⟨h.radius_right_pos, h.radius_left_pos, by rw [dist_comm, add_comm]; exact h.dist_centers⟩

/-- Two circles `α₁` and `α₂` touch externally at a common point `p`. -/
structure ExternallyTangentCirclesAt (α₁ α₂ : EuclideanGeometry.Sphere P) (p : P) : Prop where
  /-- The two circles touch externally. -/
  tangent : ExternallyTangentCircles α₁ α₂
  /-- The tangency point lies on the first circle. -/
  mem_left : p ∈ α₁
  /-- The tangency point lies on the second circle. -/
  mem_right : p ∈ α₂

/-- Characterization of `ExternallyTangentCirclesAt`. -/
@[simp]
theorem externallyTangentCirclesAt_iff {α₁ α₂ : EuclideanGeometry.Sphere P} {p : P} :
    ExternallyTangentCirclesAt α₁ α₂ p ↔
      ExternallyTangentCircles α₁ α₂ ∧ p ∈ α₁ ∧ p ∈ α₂ :=
  ⟨fun h ↦ ⟨h.tangent, h.mem_left, h.mem_right⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- Symmetry of external circle tangency at `p`. -/
theorem ExternallyTangentCirclesAt.symm {α₁ α₂ : EuclideanGeometry.Sphere P} {p : P}
    (h : ExternallyTangentCirclesAt α₁ α₂ p) : ExternallyTangentCirclesAt α₂ α₁ p :=
  ⟨h.tangent.symm, h.mem_right, h.mem_left⟩

/-- If `α₁` and `α₂` touch externally at `p`, then `p` divides the segment from `α₁.center` to
`α₂.center` internally in the ratio `α₁.radius : α₂.radius`. -/
theorem ExternallyTangentCirclesAt.eq_lineMap {α₁ α₂ : EuclideanGeometry.Sphere P} {p : P}
    (h : ExternallyTangentCirclesAt α₁ α₂ p) :
    p = AffineMap.lineMap α₁.center α₂.center (α₁.radius / (α₁.radius + α₂.radius)) := by
  rcases h with ⟨⟨hr₁, hr₂, hd⟩, hp₁, hp₂⟩
  rw [EuclideanGeometry.mem_sphere] at hp₁ hp₂
  have hsum : 0 < α₁.radius + α₂.radius := add_pos hr₁ hr₂
  set t : ℝ := α₁.radius / (α₁.radius + α₂.radius)
  set u : V := p -ᵥ α₁.center
  set v : V := α₂.center -ᵥ α₁.center
  have hu : ‖u‖ = α₁.radius := by rw [← dist_eq_norm_vsub V, hp₁]
  have hv : ‖v‖ = α₁.radius + α₂.radius := by rw [← dist_eq_norm_vsub V, dist_comm, hd]
  have hvu : ‖v - u‖ = α₂.radius := by
    have hvsub : v - u = α₂.center -ᵥ p := vsub_sub_vsub_cancel_right α₂.center p α₁.center
    rw [hvsub, ← dist_eq_norm_vsub V, dist_comm, hp₂]
  have hinner : ⟪u, v⟫ = α₁.radius * (α₁.radius + α₂.radius) := by
    have hsq := norm_sub_sq_real v u
    rw [hvu, hv, hu, real_inner_comm u v] at hsq
    linarith
  have hnorm_zero : ‖u - t • v‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (div_nonneg hr₁.le hsum.le),
      inner_smul_right, hu, hv, hinner]
    dsimp [t]
    field_simp [hsum.ne']
    ring
  have huv_eq : u = t • v := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_zero))
  have hvsub_eq : p -ᵥ α₁.center = (AffineMap.lineMap α₁.center α₂.center t) -ᵥ α₁.center := by
    rw [AffineMap.lineMap_apply, vadd_vsub]
    exact huv_eq
  exact vsub_left_cancel hvsub_eq

/-- A finite sequence `γ : Fin n → Sphere P` of congruent circles on a line `s`: all circles share a
positive radius `b`, touch `s` from the same side, consecutive circles touch externally, and each
`γ_{i+2}` touches `γ_{i+1}` from the side opposite to `γ_i`. -/
structure CongruentCirclesOnLine (s : AffineSubspace ℝ P) (hs : IsLine s)
    [FiniteDimensional ℝ s.direction] {n : ℕ} (γ : Fin n → EuclideanGeometry.Sphere P) : Prop where
  /-- All circles have the same positive radius. -/
  same_radius : ∃ b > 0, ∀ i : Fin n, (γ i).radius = b
  /-- Every circle touches `s`. -/
  tangent_line : ∀ i : Fin n, LineTangentToCircle s hs (γ i)
  /-- All circle centers lie on the same side of `s`. -/
  same_side : ∀ i j : Fin n, OnSameSideOfLine s hs (γ i).center (γ j).center
  /-- Consecutive circles touch externally. -/
  chain_tangent : ∀ (i : ℕ) (hi : i + 1 < n),
    ExternallyTangentCircles (γ ⟨i, Nat.lt_of_succ_lt hi⟩) (γ ⟨i + 1, hi⟩)
  /-- Non-backtracking: `γ_{i+2}` touches `γ_{i+1}` from the side opposite to `γ_i`. -/
  no_backtrack : ∀ (i : ℕ) (hi : i + 2 < n),
    (γ ⟨i + 2, hi⟩).center ≠ (γ ⟨i, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hi)⟩).center

end TangentCircles

section CurvilinearTriangleAndSquare

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Configuration of two externally tangent congruent circles `α₁` and `α₂` of radius `a > 0`
lying on the same side of their external common tangent line `t`. -/
structure IsCurvilinearTriangleConfig (t : AffineSubspace ℝ P) (ht : IsLine t)
    [FiniteDimensional ℝ t.direction] (α₁ α₂ : EuclideanGeometry.Sphere P) (a : ℝ) : Prop where
  /-- The common radius `a` is positive. -/
  radius_pos : 0 < a
  /-- The first circle has radius `a`. -/
  radius_left : α₁.radius = a
  /-- The second circle has radius `a`. -/
  radius_right : α₂.radius = a
  /-- The two circles touch externally. -/
  circles_tangent : ExternallyTangentCircles α₁ α₂
  /-- The first circle touches `t`. -/
  tangent_left : LineTangentToCircle t ht α₁
  /-- The second circle touches `t`. -/
  tangent_right : LineTangentToCircle t ht α₂
  /-- Both circles lie on the same side of `t`. -/
  same_side : OnSameSideOfLine t ht α₁.center α₂.center

/-- A point `p : P` lies in the closed curvilinear triangle `Δ` bounded by `α₁`, `α₂`, and their
external common tangent `t`. -/
structure InCurvilinearTriangle (t : AffineSubspace ℝ P) (ht : IsLine t)
    [FiniteDimensional ℝ t.direction] (α₁ α₂ : EuclideanGeometry.Sphere P) (p : P) : Prop where
  /-- `p` lies on `t` or on the same side of `t` as `α₁`. -/
  above_base :
    0 ≤ ⟪p -ᵥ footOfPerp t ht.nonempty α₁.center, α₁.center -ᵥ footOfPerp t ht.nonempty α₁.center⟫
  /-- `p` lies on or below the line joining the centers of `α₁` and `α₂`. -/
  below_centers :
    ⟪p -ᵥ footOfPerp t ht.nonempty α₁.center, α₁.center -ᵥ footOfPerp t ht.nonempty α₁.center⟫ ≤
      α₁.radius ^ 2
  /-- `p` lies on the `α₂`-side of the perpendicular to `t` through `α₁.center`. -/
  right_of_left_center : 0 ≤ ⟪p -ᵥ α₁.center, α₂.center -ᵥ α₁.center⟫
  /-- `p` lies on the `α₁`-side of the perpendicular to `t` through `α₂.center`. -/
  left_of_right_center : 0 ≤ ⟪p -ᵥ α₂.center, α₁.center -ᵥ α₂.center⟫
  /-- `p` lies outside the open disk bounded by `α₁`. -/
  outside_left_disk : α₁.radius ≤ dist p α₁.center
  /-- `p` lies outside the open disk bounded by `α₂`. -/
  outside_right_disk : α₂.radius ≤ dist p α₂.center

/-- A circle `β` of positive radius lies in the curvilinear triangle `Δ` bounded by `α₁`, `α₂`, and
`t` if every point of `β` belongs to `Δ`. -/
structure CircleInCurvilinearTriangle (t : AffineSubspace ℝ P) (ht : IsLine t)
    [FiniteDimensional ℝ t.direction] (α₁ α₂ β : EuclideanGeometry.Sphere P) : Prop where
  /-- The circle has positive radius. -/
  radius_pos : 0 < β.radius
  /-- Every point on `β` lies in the closed curvilinear triangle `Δ`. -/
  subset_triangle : ∀ p ∈ β, InCurvilinearTriangle t ht α₁ α₂ p

/-- Four points `A, B, C, D` in a Euclidean affine space form a non-degenerate planar square `ABCD`
with consecutive sides `AB`, `BC`, `CD`, `DA`. -/
structure IsSquare (A B C D : P) : Prop where
  /-- Adjacent vertices `A` and `B` are distinct. -/
  ne_ab : A ≠ B
  /-- Adjacent sides `AB` and `AD` have equal length. -/
  side_ab_ad : dist A B = dist A D
  /-- Adjacent sides `AB` and `AD` are perpendicular. -/
  orth_ab_ad : ⟪B -ᵥ A, D -ᵥ A⟫ = 0
  /-- `ABCD` is a planar parallelogram: `C -ᵥ A = (B -ᵥ A) + (D -ᵥ A)`. -/
  c_vsub_a_eq : C -ᵥ A = (B -ᵥ A) + (D -ᵥ A)

/-- Characterization of `IsSquare`. -/
@[simp]
theorem isSquare_iff {A B C D : P} :
    IsSquare A B C D ↔
      A ≠ B ∧ dist A B = dist A D ∧ ⟪B -ᵥ A, D -ᵥ A⟫ = 0 ∧ C -ᵥ A = (B -ᵥ A) + (D -ᵥ A) :=
  ⟨fun h ↦ ⟨h.ne_ab, h.side_ab_ad, h.orth_ab_ad, h.c_vsub_a_eq⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- In a square `ABCD`, all four sides have equal length `dist A B`. -/
theorem IsSquare.side_lengths_eq {A B C D : P} (h : IsSquare A B C D) :
    dist A B = dist B C ∧ dist B C = dist C D ∧ dist C D = dist D A := by
  have hbc : dist B C = dist A D := by
    have hv : C -ᵥ B = D -ᵥ A := by
      rw [← vsub_sub_vsub_cancel_right C B A, h.c_vsub_a_eq, add_sub_cancel_left]
    rw [dist_eq_norm_vsub' V, dist_eq_norm_vsub' V, hv]
  have hcd : dist C D = dist A B := by
    have hv : C -ᵥ D = B -ᵥ A := by
      rw [← vsub_sub_vsub_cancel_right C D A, h.c_vsub_a_eq, add_sub_cancel_right]
    rw [dist_eq_norm_vsub V, dist_eq_norm_vsub' V, hv]
  refine ⟨?_, ?_, ?_⟩
  · rw [hbc, h.side_ab_ad]
  · rw [hbc, hcd, h.side_ab_ad]
  · rw [hcd, h.side_ab_ad, dist_comm]

end CurvilinearTriangleAndSquare

section PlanarFrames

/-- Horizontal reflection `(x, y) ↦ (-x, y)` on `EuclideanSpace ℝ (Fin 2)` as an affine isometry
equivalence. -/
noncomputable def reflectX : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ({ toFun := fun v ↦ WithLp.toLp 2 ![-v 0, v 1]
     invFun := fun v ↦ WithLp.toLp 2 ![-v 0, v 1]
     left_inv := fun v ↦ by ext i; fin_cases i <;> simp
     right_inv := fun v ↦ by ext i; fin_cases i <;> simp
     map_add' := fun u v ↦ by
       ext i
       fin_cases i
       · simp; ring
       · simp
     map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp
     norm_map' := fun v ↦ by
       rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
       congr 1
       simp [Fin.sum_univ_two] } :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)).toAffineIsometryEquiv

/-- Evaluation of `reflectX` on coordinates. -/
@[simp]
theorem reflectX_apply (p : EuclideanSpace ℝ (Fin 2)) :
    reflectX p = WithLp.toLp 2 ![-p 0, p 1] :=
  rfl

/-- Given a line `L` and a point `p₀ ∉ L` in a Euclidean plane `P`, there exists an affine
isometry equivalence `e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)` sending `footOfPerp L hL.nonempty p₀`
to `(0, 0)` and `p₀` to `(0, dist p₀ (footOfPerp L hL.nonempty p₀))`, placing `L` along the first
coordinate axis. -/
theorem exists_affineIsometryEquiv_line_xAxis (V : Type*) {P : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    [Fact (Module.finrank ℝ V = 2)] {L : AffineSubspace ℝ P} (hL : IsLine L)
    [FiniteDimensional ℝ L.direction] {p₀ : P} (hp₀ : p₀ ∉ L) :
    ∃ e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2),
      e (footOfPerp L hL.nonempty p₀) = WithLp.toLp 2 ![0, 0] ∧
      e p₀ = WithLp.toLp 2 ![0, dist p₀ (footOfPerp L hL.nonempty p₀)] ∧
      (∀ q : P, q ∈ L ↔ (e q) 1 = 0) ∧
      (∀ q : P, OnSameSideOfLine L hL p₀ q ↔ 0 < (e q) 1) ∧
      (∀ q : P, (e (footOfPerp L hL.nonempty q)) 0 = (e q) 0 ∧
        (e (footOfPerp L hL.nonempty q)) 1 = 0) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_fact_finrank_eq_two
  set T₀ := footOfPerp L hL.nonempty p₀
  have hT₀_mem : T₀ ∈ L := footOfPerp_mem L hL.nonempty p₀
  have hv₁_ne : p₀ -ᵥ T₀ ≠ 0 := vsub_ne_zero.mpr (fun h ↦ hp₀ (h ▸ hT₀_mem))
  have hd_pos : 0 < dist p₀ T₀ := dist_pos.mpr (vsub_ne_zero.mp hv₁_ne)
  have hv₁_orth : p₀ -ᵥ T₀ ∈ L.directionᗮ := vsub_footOfPerp_mem_orthogonal L hL.nonempty p₀
  obtain ⟨w, hw_ne, _⟩ := finrank_eq_one_iff'.mp hL.finrank_eq_one
  have hwV_ne : (w : V) ≠ 0 := Subtype.coe_ne_coe.mpr hw_ne
  let u₀ : V := ‖(w : V)‖⁻¹ • (w : V)
  have hu₀_mem : u₀ ∈ L.direction := L.direction.smul_mem _ w.property
  have hu₀_norm : ‖u₀‖ = 1 := by
    dsimp [u₀]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hwV_ne)]
  let u₁ : V := (dist p₀ T₀)⁻¹ • (p₀ -ᵥ T₀)
  have hu₁_orth : u₁ ∈ L.directionᗮ := L.directionᗮ.smul_mem _ hv₁_orth
  have hu₁_norm : ‖u₁‖ = 1 := by
    dsimp [u₁]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), ← dist_eq_norm_vsub V,
      inv_mul_cancel₀ hd_pos.ne']
  have horth₀₁ : ⟪u₀, u₁⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hu₀_mem hu₁_orth
  have horth₁₀ : ⟪u₁, u₀⟫ = 0 := by rw [real_inner_comm (F := V), horth₀₁]
  let v : Fin 2 → V := ![u₀, u₁]
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [v, hu₀_norm, hu₁_norm, horth₀₁, horth₁₀]
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ V := by
    simpa [Fintype.card_fin] using (Fact.out : Module.finrank ℝ V = 2).symm
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range v) :=
    (hv_orth.linearIndependent.span_eq_top_of_card_eq_finrank hcard).ge
  let b : OrthonormalBasis (Fin 2) ℝ V := OrthonormalBasis.mk hv_orth hspan
  have hb₀ : b 0 = u₀ := by simp [b, v]
  have hb₁ : b 1 = u₁ := by simp [b, v]
  let e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (AffineIsometryEquiv.vaddConst ℝ T₀).symm.trans b.repr.toAffineIsometryEquiv
  have he_apply : ∀ q : P, e q = b.repr (q -ᵥ T₀) := fun _ ↦ rfl
  have he_T₀ : e T₀ = WithLp.toLp 2 ![0, 0] := by
    ext i
    rw [he_apply, vsub_self, map_zero]
    fin_cases i <;> simp
  have he_p₀ : e p₀ = WithLp.toLp 2 ![0, dist p₀ T₀] := by
    have hp₀_eq : p₀ -ᵥ T₀ = dist p₀ T₀ • b 1 := by
      rw [hb₁]
      dsimp [u₁]
      rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
    ext i
    rw [he_apply, hp₀_eq, map_smul, OrthonormalBasis.repr_self]
    fin_cases i <;> simp [PiLp.smul_apply]
  have hmem_L : ∀ q : P, q ∈ L ↔ (e q) 1 = 0 := by
    intro q
    constructor
    · intro hq
      have hdir : q -ᵥ T₀ ∈ L.direction := AffineSubspace.vsub_mem_direction hq hT₀_mem
      have hperp : ⟪b 1, q -ᵥ T₀⟫ = 0 := by
        rw [hb₁]
        exact Submodule.inner_left_of_mem_orthogonal hdir hu₁_orth
      rw [he_apply, OrthonormalBasis.repr_apply_apply]
      exact hperp
    · intro hq1
      have hrepr : q -ᵥ T₀ = (e q) 0 • u₀ + (e q) 1 • u₁ := by
        have hsum := b.sum_repr (q -ᵥ T₀)
        rw [Fin.sum_univ_two, hb₀, hb₁] at hsum
        exact hsum.symm
      rw [hq1, zero_smul, add_zero] at hrepr
      have hdir : q -ᵥ T₀ ∈ L.direction := hrepr ▸ L.direction.smul_mem _ hu₀_mem
      simpa only [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hdir hT₀_mem
  have hfoot_coords : ∀ q : P,
      (e (footOfPerp L hL.nonempty q)) 0 = (e q) 0 ∧
      (e (footOfPerp L hL.nonempty q)) 1 = 0 := by
    intro q
    set fq := footOfPerp L hL.nonempty q
    have hfq1 : (e fq) 1 = 0 := (hmem_L fq).mp (footOfPerp_mem L hL.nonempty q)
    have horth_fq : q -ᵥ fq ∈ L.directionᗮ := vsub_footOfPerp_mem_orthogonal L hL.nonempty q
    have hinner0 : ⟪b 0, q -ᵥ fq⟫ = 0 := by
      rw [hb₀]
      exact Submodule.inner_right_of_mem_orthogonal hu₀_mem horth_fq
    have hsub_eq : q -ᵥ fq = (q -ᵥ T₀) - (fq -ᵥ T₀) := (vsub_sub_vsub_cancel_right q fq T₀).symm
    rw [hsub_eq, inner_sub_right, sub_eq_zero] at hinner0
    refine ⟨?_, hfq1⟩
    rw [he_apply, he_apply, OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply]
    exact hinner0.symm
  have hside : ∀ q : P, OnSameSideOfLine L hL p₀ q ↔ 0 < (e q) 1 := by
    intro q
    rw [onSameSideOfLine_iff, hmem_L q]
    have hp₀1 : (e p₀) 1 = dist p₀ T₀ := by rw [he_p₀]; rfl
    have hinner_eq :
        ⟪p₀ -ᵥ T₀, q -ᵥ footOfPerp L hL.nonempty q⟫ = dist p₀ T₀ * (e q) 1 := by
      have hmap_inner :
          ⟪e p₀ -ᵥ e T₀, e q -ᵥ e (footOfPerp L hL.nonempty q)⟫ =
            ⟪p₀ -ᵥ T₀, q -ᵥ footOfPerp L hL.nonempty q⟫ := by
        rw [← e.map_vsub, ← e.map_vsub, LinearIsometryEquiv.inner_map_map]
      rw [← hmap_inner, PiLp.inner_apply, Fin.sum_univ_two]
      obtain ⟨hfq0, hfq1⟩ := hfoot_coords q
      have heT0 : (e T₀) 0 = 0 := by rw [he_T₀]; rfl
      have heT1 : (e T₀) 1 = 0 := by rw [he_T₀]; rfl
      have hep0 : (e p₀) 0 = 0 := by rw [he_p₀]; rfl
      simp [hep0, hp₀1, heT0, heT1, hfq0, hfq1]
      ring
    rw [hinner_eq]
    constructor
    · rintro ⟨_, _, hpos⟩
      exact pos_of_mul_pos_right hpos hd_pos.le
    · intro hq1_pos
      exact ⟨hp₀, hq1_pos.ne', mul_pos hd_pos hq1_pos⟩
  exact ⟨e, he_T₀, he_p₀, hmem_L, hside, hfoot_coords⟩

end PlanarFrames

end Papers.arxiv_1802_07288
