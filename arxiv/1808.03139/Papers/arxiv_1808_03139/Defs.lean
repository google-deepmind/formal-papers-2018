module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael T. Goodrich, Timothy Johnson, "Low
   Ply Drawings of Trees and 2-Trees", arXiv:1808.03139, https://arxiv.org/abs/1808.03139.
   Original paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Core Definitions for Low-Ply Graph Drawings

This module defines the fundamental geometric graph-drawing notions from Section 1 of
Goodrich and Johnson, *Low Ply Drawings of Trees and 2-Trees* (`arXiv:1808.03139`):

- `maxIncidentEdgeLength`: the length of the longest edge incident to a vertex `v` in a planar
  straight-line drawing `Γ : V → EuclideanSpace ℝ (Fin 2)` (with `0` for isolated vertices).
- `plyRadius` and `plyDisk`: the open `α`-ply disk `C_v^α` centered at `Γ v` of radius
  `α * maxIncidentEdgeLength G Γ v`.
- `plySetAt`, `plyAt`, and `plyNumber`: the set and count of ply disks containing a point `q ∈ ℝ²`,
  and the `α`-ply number `pn_α(Γ) = max_{q ∈ ℝ²} |S_q^α|`.
- `xSpan`, `ySpan`, and `drawingArea`: the axis-aligned bounding-box dimensions and area of a
  planar drawing of a finite nonempty graph.
-/

public section

namespace Papers.arxiv_1808_03139

open Metric

section PlyDefinitions

variable {V : Type*} [Fintype V]

/-- The length of the longest edge incident to vertex `v` in the planar drawing `Γ` of `G`
(equal to `0` if `v` has no neighbors in `G`). -/
noncomputable def maxIncidentEdgeLength (G : SimpleGraph V)
    (Γ : V → EuclideanSpace ℝ (Fin 2)) (v : V) : ℝ := by
  classical
  exact (((Finset.univ.filter (G.Adj v)).sup (fun w ↦ nndist (Γ v) (Γ w)) : NNReal) : ℝ)

/-- The `α`-ply radius `r_v^α` of vertex `v` in the drawing `Γ` of `G`, equal to `α` times the
length of the longest edge incident to `v`. -/
noncomputable def plyRadius (G : SimpleGraph V) (Γ : V → EuclideanSpace ℝ (Fin 2))
    (α : ℝ) (v : V) : ℝ :=
  α * maxIncidentEdgeLength G Γ v

/-- The open `α`-ply disk `C_v^α` of vertex `v` in the drawing `Γ` of `G`. -/
noncomputable def plyDisk (G : SimpleGraph V) (Γ : V → EuclideanSpace ℝ (Fin 2))
    (α : ℝ) (v : V) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball (Γ v) (plyRadius G Γ α v)

/-- The finite set of vertices whose open `α`-ply disks contain the point `q ∈ ℝ²`. -/
noncomputable def plySetAt (G : SimpleGraph V) (Γ : V → EuclideanSpace ℝ (Fin 2))
    (α : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : Finset V := by
  classical
  exact Finset.univ.filter (fun v ↦ q ∈ plyDisk G Γ α v)

/-- The number of open `α`-ply disks containing the point `q ∈ ℝ²`. -/
noncomputable def plyAt (G : SimpleGraph V) (Γ : V → EuclideanSpace ℝ (Fin 2))
    (α : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : ℕ :=
  (plySetAt G Γ α q).card

/-- The `α`-ply number `pn_α(Γ)` of a straight-line drawing `Γ` of `G`, defined as the maximum
number of open `α`-ply disks containing a single point `q ∈ ℝ²`. -/
noncomputable def plyNumber (G : SimpleGraph V) (Γ : V → EuclideanSpace ℝ (Fin 2))
    (α : ℝ) : ℕ :=
  sSup (Set.range (plyAt G Γ α))

/-- The longest incident edge length is always nonnegative. -/
theorem maxIncidentEdgeLength_nonneg (G : SimpleGraph V)
    (Γ : V → EuclideanSpace ℝ (Fin 2)) (v : V) :
    0 ≤ maxIncidentEdgeLength G Γ v := by
  classical
  unfold maxIncidentEdgeLength
  exact NNReal.coe_nonneg _

/-- Every edge incident to `v` has length at most `maxIncidentEdgeLength G Γ v`. -/
theorem dist_le_maxIncidentEdgeLength {G : SimpleGraph V}
    {Γ : V → EuclideanSpace ℝ (Fin 2)} {v w : V} (hadj : G.Adj v w) :
    dist (Γ v) (Γ w) ≤ maxIncidentEdgeLength G Γ v := by
  classical
  unfold maxIncidentEdgeLength
  have hw : w ∈ Finset.univ.filter (G.Adj v) := by
    simp [hadj]
  have hle : nndist (Γ v) (Γ w) ≤
      (Finset.univ.filter (G.Adj v)).sup (fun u ↦ nndist (Γ v) (Γ u)) :=
    Finset.le_sup (f := fun u ↦ nndist (Γ v) (Γ u)) hw
  exact_mod_cast hle

/-- Upper bound criterion for `maxIncidentEdgeLength`: it is at most `M ≥ 0` if every incident
edge has length at most `M`. -/
theorem maxIncidentEdgeLength_le {G : SimpleGraph V}
    {Γ : V → EuclideanSpace ℝ (Fin 2)} {v : V} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ w, G.Adj v w → dist (Γ v) (Γ w) ≤ M) :
    maxIncidentEdgeLength G Γ v ≤ M := by
  classical
  unfold maxIncidentEdgeLength
  have hle : (Finset.univ.filter (G.Adj v)).sup (fun u ↦ nndist (Γ v) (Γ u)) ≤
      ⟨M, hM⟩ := by
    refine Finset.sup_le ?_
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact_mod_cast h w hw
  exact_mod_cast hle

/-- If `v` has no neighbors in `G`, then `maxIncidentEdgeLength G Γ v = 0`. -/
theorem maxIncidentEdgeLength_eq_zero_of_isolated {G : SimpleGraph V}
    {Γ : V → EuclideanSpace ℝ (Fin 2)} {v : V} (h : ∀ w, ¬G.Adj v w) :
    maxIncidentEdgeLength G Γ v = 0 := by
  refine le_antisymm (maxIncidentEdgeLength_le le_rfl ?_) (maxIncidentEdgeLength_nonneg G Γ v)
  intro w hw
  exact (h w hw).elim

/-- If `v` has a neighbor `w` and `Γ` is injective, then `maxIncidentEdgeLength G Γ v > 0`. -/
theorem maxIncidentEdgeLength_pos_of_adj {G : SimpleGraph V}
    {Γ : V → EuclideanSpace ℝ (Fin 2)} (hinj : Function.Injective Γ)
    {v w : V} (hadj : G.Adj v w) :
    0 < maxIncidentEdgeLength G Γ v := by
  have hne : Γ v ≠ Γ w := fun h ↦ hadj.ne (hinj h)
  exact lt_of_lt_of_le (dist_pos.mpr hne) (dist_le_maxIncidentEdgeLength hadj)

/-- Adding edges to a graph on the same vertex set does not decrease `maxIncidentEdgeLength`. -/
theorem maxIncidentEdgeLength_mono {G H : SimpleGraph V} (hGH : G ≤ H)
    (Γ : V → EuclideanSpace ℝ (Fin 2)) (v : V) :
    maxIncidentEdgeLength G Γ v ≤ maxIncidentEdgeLength H Γ v := by
  refine maxIncidentEdgeLength_le (maxIncidentEdgeLength_nonneg H Γ v) ?_
  intro w hw
  exact dist_le_maxIncidentEdgeLength (hGH hw)

/-- `maxIncidentEdgeLength` is invariant under Euclidean isometries of the plane. -/
theorem maxIncidentEdgeLength_comp_isometry (G : SimpleGraph V)
    (Γ : V → EuclideanSpace ℝ (Fin 2)) {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : Isometry f) (v : V) :
    maxIncidentEdgeLength G (f ∘ Γ) v = maxIncidentEdgeLength G Γ v := by
  refine le_antisymm ?_ ?_
  · refine maxIncidentEdgeLength_le (maxIncidentEdgeLength_nonneg G Γ v) ?_
    intro w hw
    simp only [Function.comp_apply, hf.dist_eq]
    exact dist_le_maxIncidentEdgeLength hw
  · refine maxIncidentEdgeLength_le (maxIncidentEdgeLength_nonneg G (f ∘ Γ) v) ?_
    intro w hw
    have hle := dist_le_maxIncidentEdgeLength (Γ := f ∘ Γ) hw
    simpa only [Function.comp_apply, hf.dist_eq] using hle

/-- Uniform positive scaling by `c ≥ 0` scales `maxIncidentEdgeLength` by `c`. -/
theorem maxIncidentEdgeLength_smul (G : SimpleGraph V)
    (Γ : V → EuclideanSpace ℝ (Fin 2)) {c : ℝ} (hc : 0 ≤ c) (v : V) :
    maxIncidentEdgeLength G (fun u ↦ c • Γ u) v = c * maxIncidentEdgeLength G Γ v := by
  refine le_antisymm ?_ ?_
  · refine maxIncidentEdgeLength_le (mul_nonneg hc (maxIncidentEdgeLength_nonneg G Γ v)) ?_
    intro w hw
    rw [dist_smul₀, Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (dist_le_maxIncidentEdgeLength hw) hc
  · by_cases hc0 : c = 0
    · subst hc0
      simp [maxIncidentEdgeLength_nonneg]
    · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
      rw [← le_div_iff₀' hcpos]
      refine maxIncidentEdgeLength_le
        (div_nonneg (maxIncidentEdgeLength_nonneg G (fun u ↦ c • Γ u) v) hc) ?_
      intro w hw
      rw [le_div_iff₀' hcpos]
      have hle := dist_le_maxIncidentEdgeLength (Γ := fun u ↦ c • Γ u) hw
      rwa [dist_smul₀, Real.norm_of_nonneg hc] at hle

/-- The `α`-ply radius `r_v^α` equals `α * maxIncidentEdgeLength G Γ v`. -/
theorem plyRadius_eq (G : SimpleGraph V) (Γ : V → EuclideanSpace ℝ (Fin 2))
    (α : ℝ) (v : V) :
    plyRadius G Γ α v = α * maxIncidentEdgeLength G Γ v := by
  rfl

/-- For `α ≥ 0`, the `α`-ply radius is nonnegative. -/
theorem plyRadius_nonneg (G : SimpleGraph V) (Γ : V → EuclideanSpace ℝ (Fin 2))
    {α : ℝ} (hα : 0 ≤ α) (v : V) :
    0 ≤ plyRadius G Γ α v :=
  mul_nonneg hα (maxIncidentEdgeLength_nonneg G Γ v)

/-- For `α ≥ 0`, an upper bound `M` on `maxIncidentEdgeLength` gives `plyRadius ≤ α * M`. -/
theorem plyRadius_le_mul {G : SimpleGraph V} {Γ : V → EuclideanSpace ℝ (Fin 2)}
    {α M : ℝ} (hα : 0 ≤ α) {v : V} (hM : maxIncidentEdgeLength G Γ v ≤ M) :
    plyRadius G Γ α v ≤ α * M :=
  mul_le_mul_of_nonneg_left hM hα

/-- For `α > 0`, an incident edge of positive length yields a strictly positive ply radius. -/
theorem plyRadius_pos_of_dist_pos {G : SimpleGraph V} {Γ : V → EuclideanSpace ℝ (Fin 2)}
    {α : ℝ} (hα : 0 < α) {v w : V} (hadj : G.Adj v w) (hpos : 0 < dist (Γ v) (Γ w)) :
    0 < plyRadius G Γ α v :=
  mul_pos hα (lt_of_lt_of_le hpos (dist_le_maxIncidentEdgeLength hadj))

/-- For `α ≥ 0`, every edge incident to `v` gives a lower bound `α * dist (Γ v) (Γ w)` on the
`α`-ply radius of `v`. -/
theorem mul_dist_le_plyRadius {G : SimpleGraph V} {Γ : V → EuclideanSpace ℝ (Fin 2)}
    {α : ℝ} (hα : 0 ≤ α) {v w : V} (hadj : G.Adj v w) :
    α * dist (Γ v) (Γ w) ≤ plyRadius G Γ α v :=
  mul_le_mul_of_nonneg_left (dist_le_maxIncidentEdgeLength hadj) hα

/-- Membership characterization for `plyDisk`. -/
theorem mem_plyDisk_iff {G : SimpleGraph V} {Γ : V → EuclideanSpace ℝ (Fin 2)}
    {α : ℝ} {v : V} {q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ plyDisk G Γ α v ↔ dist q (Γ v) < plyRadius G Γ α v :=
  Iff.rfl

/-- Membership characterization for `plySetAt`. -/
theorem mem_plySetAt_iff {G : SimpleGraph V} {Γ : V → EuclideanSpace ℝ (Fin 2)}
    {α : ℝ} {q : EuclideanSpace ℝ (Fin 2)} {v : V} :
    v ∈ plySetAt G Γ α q ↔ q ∈ plyDisk G Γ α v := by
  classical
  simp [plySetAt]

/-- For `α ≤ 0`, every open `α`-ply disk is empty. -/
theorem plyDisk_eq_empty_of_nonpos {G : SimpleGraph V} {Γ : V → EuclideanSpace ℝ (Fin 2)}
    {α : ℝ} (hα : α ≤ 0) (v : V) :
    plyDisk G Γ α v = ∅ := by
  have hr : plyRadius G Γ α v ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hα (maxIncidentEdgeLength_nonneg G Γ v)
  exact Metric.ball_eq_empty.mpr hr

/-- The ply at `q` equals the cardinality of `plySetAt G Γ α q`. -/
theorem plyAt_eq_card (G : SimpleGraph V) (Γ : V → EuclideanSpace ℝ (Fin 2))
    (α : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    plyAt G Γ α q = (plySetAt G Γ α q).card := by
  rfl

/-- The ply at any point is bounded above by the number of vertices. -/
theorem plyAt_le_card (G : SimpleGraph V) (Γ : V → EuclideanSpace ℝ (Fin 2))
    (α : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    plyAt G Γ α q ≤ Fintype.card V :=
  Finset.card_le_univ _

/-- The range of `plyAt` is bounded above in `ℕ`. -/
theorem bddAbove_range_plyAt (G : SimpleGraph V) (Γ : V → EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    BddAbove (Set.range (plyAt G Γ α)) :=
  ⟨Fintype.card V, by rintro _ ⟨q, rfl⟩; exact plyAt_le_card G Γ α q⟩

/-- At every point `q ∈ ℝ²`, `plyAt G Γ α q ≤ plyNumber G Γ α`. -/
theorem plyAt_le_plyNumber (G : SimpleGraph V) (Γ : V → EuclideanSpace ℝ (Fin 2))
    (α : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    plyAt G Γ α q ≤ plyNumber G Γ α :=
  le_csSup (bddAbove_range_plyAt G Γ α) ⟨q, rfl⟩

/-- `plyNumber G Γ α ≤ k` if and only if at most `k` ply disks contain every point `q ∈ ℝ²`. -/
theorem plyNumber_le_iff {G : SimpleGraph V} {Γ : V → EuclideanSpace ℝ (Fin 2)}
    {α : ℝ} {k : ℕ} :
    plyNumber G Γ α ≤ k ↔ ∀ q, plyAt G Γ α q ≤ k := by
  constructor
  · intro h q
    exact (plyAt_le_plyNumber G Γ α q).trans h
  · intro h
    refine csSup_le ⟨plyAt G Γ α 0, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨q, rfl⟩
    exact h q

/-- If `α ≤ 0`, then the ply number is `0`. -/
theorem plyNumber_eq_zero_of_nonpos {G : SimpleGraph V} {Γ : V → EuclideanSpace ℝ (Fin 2)}
    {α : ℝ} (hα : α ≤ 0) :
    plyNumber G Γ α = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [plyNumber_le_iff]
  intro q
  refine Nat.le_zero.mpr (Finset.card_eq_zero.mpr ?_)
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  rw [mem_plySetAt_iff, plyDisk_eq_empty_of_nonpos hα] at hv
  exact Set.notMem_empty q hv

/-- A drawing has `α`-ply number at most `1` if and only if distinct vertices have disjoint
open `α`-ply disks. -/
theorem plyNumber_le_one_iff_pairwise_disjoint {G : SimpleGraph V}
    {Γ : V → EuclideanSpace ℝ (Fin 2)} {α : ℝ} :
    plyNumber G Γ α ≤ 1 ↔ Pairwise (fun u v ↦ Disjoint (plyDisk G Γ α u) (plyDisk G Γ α v)) := by
  rw [plyNumber_le_iff]
  constructor
  · intro h u v huv
    rw [Set.disjoint_left]
    intro q hu hv
    have hcard : plyAt G Γ α q ≤ 1 := h q
    have hu' : u ∈ plySetAt G Γ α q := mem_plySetAt_iff.mpr hu
    have hv' : v ∈ plySetAt G Γ α q := mem_plySetAt_iff.mpr hv
    exact huv (Finset.card_le_one.mp hcard u hu' v hv')
  · intro h q
    refine Finset.card_le_one.mpr ?_
    intro u hu v hv
    by_contra huv
    exact Set.disjoint_left.mp (h huv) (mem_plySetAt_iff.mp hu) (mem_plySetAt_iff.mp hv)

/-- Adding edges to a graph (with `α ≥ 0`) does not decrease its `α`-ply number. -/
theorem plyNumber_mono_graph {G H : SimpleGraph V} (hGH : G ≤ H)
    (Γ : V → EuclideanSpace ℝ (Fin 2)) {α : ℝ} (hα : 0 ≤ α) :
    plyNumber G Γ α ≤ plyNumber H Γ α := by
  rw [plyNumber_le_iff]
  intro q
  refine le_trans ?_ (plyAt_le_plyNumber H Γ α q)
  refine Finset.card_le_card ?_
  intro v hv
  rw [mem_plySetAt_iff, mem_plyDisk_iff] at hv ⊢
  exact lt_of_lt_of_le hv
    (mul_le_mul_of_nonneg_left (maxIncidentEdgeLength_mono hGH Γ v) hα)

/-- Increasing `α` does not decrease the `α`-ply number. -/
theorem plyNumber_mono_alpha (G : SimpleGraph V) (Γ : V → EuclideanSpace ℝ (Fin 2))
    {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    plyNumber G Γ α₁ ≤ plyNumber G Γ α₂ := by
  rw [plyNumber_le_iff]
  intro q
  refine le_trans ?_ (plyAt_le_plyNumber G Γ α₂ q)
  refine Finset.card_le_card ?_
  intro v hv
  rw [mem_plySetAt_iff, mem_plyDisk_iff] at hv ⊢
  exact lt_of_lt_of_le hv
    (mul_le_mul_of_nonneg_right hα (maxIncidentEdgeLength_nonneg G Γ v))

end PlyDefinitions

section BoundingBoxArea

variable {V : Type*} [Fintype V] [Nonempty V]

/-- Horizontal span `max_v x(v) - min_v x(v)` of a planar drawing `Γ`. -/
noncomputable def xSpan (Γ : V → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Finset.univ.image (fun v ↦ Γ v 0)).max' (Finset.univ_nonempty.image _) -
    (Finset.univ.image (fun v ↦ Γ v 0)).min' (Finset.univ_nonempty.image _)

/-- Vertical span `max_v y(v) - min_v y(v)` of a planar drawing `Γ`. -/
noncomputable def ySpan (Γ : V → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Finset.univ.image (fun v ↦ Γ v 1)).max' (Finset.univ_nonempty.image _) -
    (Finset.univ.image (fun v ↦ Γ v 1)).min' (Finset.univ_nonempty.image _)

/-- Axis-aligned bounding-box area `xSpan Γ * ySpan Γ` of a planar drawing `Γ`. -/
noncomputable def drawingArea (Γ : V → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  xSpan Γ * ySpan Γ

/-- The horizontal span of any drawing is nonnegative. -/
theorem xSpan_nonneg (Γ : V → EuclideanSpace ℝ (Fin 2)) : 0 ≤ xSpan Γ := by
  unfold xSpan
  exact sub_nonneg.mpr (Finset.min'_le_max' _ _)

/-- The vertical span of any drawing is nonnegative. -/
theorem ySpan_nonneg (Γ : V → EuclideanSpace ℝ (Fin 2)) : 0 ≤ ySpan Γ := by
  unfold ySpan
  exact sub_nonneg.mpr (Finset.min'_le_max' _ _)

/-- The bounding-box area of any drawing is nonnegative. -/
theorem drawingArea_nonneg (Γ : V → EuclideanSpace ℝ (Fin 2)) : 0 ≤ drawingArea Γ :=
  mul_nonneg (xSpan_nonneg Γ) (ySpan_nonneg Γ)

private lemma coord_diff_le_dist (p q : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |p i - q i| ≤ dist p q := by
  have h1 : |p i - q i| = ‖(p - q) i‖ := by
    simp [Real.norm_eq_abs]
  rw [h1, dist_eq_norm]
  exact PiLp.norm_apply_le (p - q) i

/-- If every vertex lies within distance `R ≥ 0` of a center `c`, then the horizontal span is at
most `2 * R`. -/
theorem xSpan_le_two_mul_of_dist_le {Γ : V → EuclideanSpace ℝ (Fin 2)}
    {c : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (h : ∀ v, dist (Γ v) c ≤ R) :
    xSpan Γ ≤ 2 * R := by
  unfold xSpan
  have hmax : (Finset.univ.image (fun v ↦ Γ v 0)).max' (Finset.univ_nonempty.image _) ≤
      c 0 + R := by
    refine Finset.max'_le _ _ _ ?_
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨v, -, rfl⟩
    have := (abs_le.mp ((coord_diff_le_dist (Γ v) c 0).trans (h v))).2
    linarith
  have hmin : c 0 - R ≤
      (Finset.univ.image (fun v ↦ Γ v 0)).min' (Finset.univ_nonempty.image _) := by
    refine Finset.le_min' _ _ _ ?_
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨v, -, rfl⟩
    have := (abs_le.mp ((coord_diff_le_dist (Γ v) c 0).trans (h v))).1
    linarith
  linarith

/-- If every vertex lies within distance `R ≥ 0` of a center `c`, then the vertical span is at
most `2 * R`. -/
theorem ySpan_le_two_mul_of_dist_le {Γ : V → EuclideanSpace ℝ (Fin 2)}
    {c : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (h : ∀ v, dist (Γ v) c ≤ R) :
    ySpan Γ ≤ 2 * R := by
  unfold ySpan
  have hmax : (Finset.univ.image (fun v ↦ Γ v 1)).max' (Finset.univ_nonempty.image _) ≤
      c 1 + R := by
    refine Finset.max'_le _ _ _ ?_
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨v, -, rfl⟩
    have := (abs_le.mp ((coord_diff_le_dist (Γ v) c 1).trans (h v))).2
    linarith
  have hmin : c 1 - R ≤
      (Finset.univ.image (fun v ↦ Γ v 1)).min' (Finset.univ_nonempty.image _) := by
    refine Finset.le_min' _ _ _ ?_
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨v, -, rfl⟩
    have := (abs_le.mp ((coord_diff_le_dist (Γ v) c 1).trans (h v))).1
    linarith
  linarith

/-- If every vertex lies within distance `R ≥ 0` of a center `c`, then the bounding-box area is at
most `4 * R ^ 2`. -/
theorem drawingArea_le_four_mul_sq_of_dist_le {Γ : V → EuclideanSpace ℝ (Fin 2)}
    {c : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 ≤ R) (h : ∀ v, dist (Γ v) c ≤ R) :
    drawingArea Γ ≤ 4 * R ^ 2 := by
  unfold drawingArea
  have hx := xSpan_le_two_mul_of_dist_le h
  have hy := ySpan_le_two_mul_of_dist_le h
  calc
    xSpan Γ * ySpan Γ ≤ (2 * R) * (2 * R) :=
      mul_le_mul hx hy (ySpan_nonneg Γ) (by linarith)
    _ = 4 * R ^ 2 := by ring

end BoundingBoxArea

end Papers.arxiv_1808_03139
