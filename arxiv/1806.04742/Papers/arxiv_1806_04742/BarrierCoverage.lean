module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Cabello, Kshitij Jain, Anna Lubiw,
   Debajyoti Mondal, "Minimum Shared-Power Edge Cut", arXiv:1806.04742,
   https://arxiv.org/abs/1806.04742. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1806_04742.Defs
public import Papers.arxiv_1806_04742.PoincareMiranda
public import Papers.arxiv_1806_04742.PlanarBarrier
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Barrier Coverage in a Sensor Network: Reduction from Minimum Shrinkage to MSPEC

This module formalizes Section 3 (`main.tex:220–305`, specifically Subsections 3.2–3.3,
`main.tex:275–305`) of Sergio Cabello, Kshitij Jain, Anna Lubiw, and Debajyoti Mondal,
*Minimum Shared-Power Edge Cut* (`arXiv:1806.04742v1`),
modelling sensor disks in the Euclidean plane `EuclideanSpace ℝ (Fin 2)` and proving the exact
reduction from Minimum Shrinkage for rectangular barrier coverage (both for unit disks and for
general non-uniform radii, `main.tex:304`) to MSPEC.

## Main definitions

* `Papers.arxiv_1806_04742.BarrierVert`: vertex type `left | right | sensor i` of the barrier
  reduction graph.
* `Papers.arxiv_1806_04742.unitDiskGraph`, `diskGraph`: intersection graph of disks in `ℝ²`.
* `Papers.arxiv_1806_04742.barrierGraph`, `barrierWeight`: the MSPEC graph and edge weights
  constructed in Section 3.3 (`2 - dist u v` for unit disks, `r u + r v - dist u v` in general;
  `r u - dist(u, R_l)` and `r u - dist(u, R_r)` for boundary edges).
* `Papers.arxiv_1806_04742.shrunkenDiskGraph`: intersection graph of the non-empty shrunken open
  disks `Metric.ball (c i) (r i - s i)` together with the left and right boundary lines
  `{q | q 0 = x_l}` and `{q | q 0 = x_r}`.
* `Papers.arxiv_1806_04742.IsShrinkageFeasible`, `minShrinkageOpt`: feasible disk shrinkages
  `0 ≤ s i ≤ r i` breaking the disk-chain barrier and the minimum total shrinkage.
* `Papers.arxiv_1806_04742.IsContinuousShrinkageFeasible`, `minContinuousShrinkageOpt`:
  continuous free-space path formulation inside `Rect x_l x_r y_b y_t` connecting `y = y_b` to
  `y = y_t` outside every shrunken open disk (Section 3.2, `main.tex:281–285`).

## Main results

* `Papers.arxiv_1806_04742.inter_ball_nonempty_iff_dist_lt`: two non-empty open Euclidean balls
  intersect iff the distance between their centers is strictly less than the sum of their radii.
* `Papers.arxiv_1806_04742.inter_ball_verticalLine_nonempty_iff`: an open ball intersects a
  vertical line `{q | q 0 = x₀}` iff `|c 0 - x₀| < ρ`.
* `Papers.arxiv_1806_04742.isContinuousShrinkageFeasible_iff_isShrinkageFeasible`: topological
  equivalence (via `poincare_miranda_2d` and `exists_vertical_crossing_of_open_partition`)
  between continuous bottom-to-top free-space paths and Kumar et al.'s (2007) combinatorial
  left-to-right disk-chain criterion when positive-radius disks lie in the open strip
  `y_b < y < y_t`.
* `Papers.arxiv_1806_04742.isShrinkageFeasible_iff_mspec`,
  `Papers.arxiv_1806_04742.isContinuousShrinkageFeasible_iff_mspec`: exact equivalences between
  breaking the shrunken-disk barrier and MSPEC feasibility on `barrierGraph`.
* `Papers.arxiv_1806_04742.minShrinkageOpt_eq_mspecOpt`,
  `Papers.arxiv_1806_04742.minContinuousShrinkageOpt_eq_mspecOpt`,
  `Papers.arxiv_1806_04742.unitDisk_minContinuousShrinkageOpt_eq_mspecOpt`: the Minimum Shrinkage
  optimum equals `mspecOpt` on `barrierGraph` (for both unit disks and general radii).
-/

public section

namespace Papers.arxiv_1806_04742

/-- Vertical line `{q : PlanePt | q 0 = x₀}`. -/
def verticalLine (x₀ : ℝ) : Set PlanePt :=
  {q : PlanePt | q 0 = x₀}

/-- Distance from a point `p ∈ ℝ²` to the vertical line `x = x₀`. -/
def distToVerticalLine (x₀ : ℝ) (p : PlanePt) : ℝ :=
  |p 0 - x₀|

/-- Explicit formula for `distToVerticalLine`. -/
theorem distToVerticalLine_eq (x₀ : ℝ) (p : PlanePt) :
    distToVerticalLine x₀ p = |p 0 - x₀| := by
  rfl

theorem distToVerticalLine_nonneg (x₀ : ℝ) (p : PlanePt) : 0 ≤ distToVerticalLine x₀ p :=
  abs_nonneg _

/-- Two non-empty open balls in a real normed space intersect if and only if the distance between
their centers is strictly less than the sum of their radii. -/
theorem inter_ball_nonempty_iff_dist_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (Metric.ball x r₁ ∩ Metric.ball y r₂).Nonempty ↔ dist x y < r₁ + r₂ := by
  constructor
  · rintro ⟨z, hz₁, hz₂⟩
    rw [Metric.mem_ball, dist_comm] at hz₁
    rw [Metric.mem_ball] at hz₂
    exact (dist_triangle x z y).trans_lt (add_lt_add hz₁ hz₂)
  · intro hlt
    have hsum : 0 < r₁ + r₂ := add_pos hr₁ hr₂
    let t : ℝ := r₁ / (r₁ + r₂)
    have ht0 : 0 ≤ t := div_nonneg hr₁.le hsum.le
    have ht1 : 0 ≤ 1 - t := by
      dsimp only [t]
      rw [sub_nonneg, div_le_one hsum]
      linarith
    let z : E := (1 - t) • x + t • y
    refine ⟨z, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hzx : z - x = t • (y - x) := by
        dsimp only [z]
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [hzx, norm_smul, Real.norm_of_nonneg ht0, ← dist_eq_norm, dist_comm]
      have h1 : t * dist x y < t * (r₁ + r₂) :=
        mul_lt_mul_of_pos_left hlt (div_pos hr₁ hsum)
      have h2 : t * (r₁ + r₂) = r₁ := div_mul_cancel₀ r₁ hsum.ne'
      linarith
    · rw [Metric.mem_ball, dist_eq_norm]
      have hzy : z - y = (1 - t) • (x - y) := by
        dsimp only [z]
        rw [smul_sub, sub_smul, one_smul, sub_smul, one_smul]
        abel
      rw [hzy, norm_smul, Real.norm_of_nonneg ht1, ← dist_eq_norm]
      have h1mt : 1 - t = r₂ / (r₁ + r₂) := by
        dsimp only [t]
        field_simp [hsum.ne']
        ring
      have h1 : (1 - t) * dist x y < (1 - t) * (r₁ + r₂) := by
        rw [h1mt]
        exact mul_lt_mul_of_pos_left hlt (div_pos hr₂ hsum)
      have h2 : (1 - t) * (r₁ + r₂) = r₂ := by
        rw [h1mt]
        exact div_mul_cancel₀ r₂ hsum.ne'
      linarith

/-- An open ball `Metric.ball c ρ` (`0 < ρ`) in `ℝ²` intersects the vertical line `x = x₀` if and
only if `|c 0 - x₀| < ρ`. -/
theorem inter_ball_verticalLine_nonempty_iff {c : PlanePt} {x₀ ρ : ℝ} :
    (Metric.ball c ρ ∩ verticalLine x₀).Nonempty ↔ distToVerticalLine x₀ c < ρ := by
  constructor
  · rintro ⟨q, hq_ball, hq_line⟩
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hq_ball
    have hq0 : q 0 = x₀ := hq_line
    have hcoord : |c 0 - q 0| ≤ ‖c - q‖ := by
      have h := PiLp.norm_apply_le (c - q) (0 : Fin 2)
      simpa [Real.norm_eq_abs] using h
    unfold distToVerticalLine
    rw [← hq0]
    exact hcoord.trans_lt hq_ball
  · intro hlt
    let q : PlanePt := WithLp.toLp 2 ![x₀, c 1]
    refine ⟨q, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_comm, dist_eq_norm]
      have hsq : ‖c - q‖ ^ 2 = (c 0 - x₀) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        rw [Fin.sum_univ_two]
        simp [q, Real.norm_eq_abs]
      have hnorm : ‖c - q‖ = |c 0 - x₀| := by
        have h1 : ‖c - q‖ ^ 2 = |c 0 - x₀| ^ 2 := by rw [hsq, sq_abs]
        have h2 : 0 ≤ ‖c - q‖ := norm_nonneg _
        have h3 : 0 ≤ |c 0 - x₀| := abs_nonneg _
        nlinarith
      rw [hnorm]
      exact hlt
    · simp [verticalLine, q]

/-- Vertices of the barrier-coverage MSPEC reduction graph: `left` (`s`), `right` (`t`), and one
vertex per sensor `i : ι`. -/
inductive BarrierVert (ι : Type*) where
  /-- Special terminal `s` representing the left boundary of the rectangle. -/
  | left : BarrierVert ι
  /-- Special terminal `t` representing the right boundary of the rectangle. -/
  | right : BarrierVert ι
  /-- Sensor vertex `i`. -/
  | sensor : ι → BarrierVert ι
  deriving DecidableEq

/-- Equivalence between `BarrierVert ι` and `Option (Option ι)` for `Fintype` transport. -/
def BarrierVert.equivOption (ι : Type*) : BarrierVert ι ≃ Option (Option ι) where
  toFun
    | .left => none
    | .right => some none
    | .sensor i => some (some i)
  invFun
    | none => .left
    | some none => .right
    | some (some i) => .sensor i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | (_ | i) <;> rfl

instance BarrierVert.instFintype {ι : Type*} [Fintype ι] : Fintype (BarrierVert ι) :=
  Fintype.ofEquiv (Option (Option ι)) (BarrierVert.equivOption ι).symm

section BarrierReduction

variable {ι : Type*}

/-- Disk intersection graph induced by centers `c : ι → PlanePt` and radii `r : ι → ℝ`. -/
def diskGraph (c : ι → PlanePt) (r : ι → ℝ) : SimpleGraph ι where
  Adj u v := u ≠ v ∧ dist (c u) (c v) ≤ r u + r v
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [dist_comm, add_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Unit disk graph `UDG(P)` (`r ≡ 1`, Section 3.3, line 293). -/
def unitDiskGraph (c : ι → PlanePt) : SimpleGraph ι :=
  diskGraph c (fun _ => 1)

/-- The MSPEC reduction graph for rectangular barrier coverage (Section 3.3, lines 295–304):
sensors are adjacent when their closed disks intersect (`dist (c u) (c v) ≤ r u + r v`),
`left` (`s`) is adjacent to sensors whose disk meets the left boundary (`distLeft ≤ r u`), and
`right` (`t`) is adjacent to sensors whose disk meets the right boundary (`distRight ≤ r u`). -/
def barrierGraph (c : ι → PlanePt) (r : ι → ℝ) (x_l x_r : ℝ) : SimpleGraph (BarrierVert ι) where
  Adj
    | .sensor u, .sensor v => u ≠ v ∧ dist (c u) (c v) ≤ r u + r v
    | .left, .sensor u => distToVerticalLine x_l (c u) ≤ r u
    | .sensor u, .left => distToVerticalLine x_l (c u) ≤ r u
    | .right, .sensor u => distToVerticalLine x_r (c u) ≤ r u
    | .sensor u, .right => distToVerticalLine x_r (c u) ≤ r u
    | _, _ => False
  symm := ⟨fun a b h => by
    cases a <;> cases b
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact ⟨Ne.symm h.1, by rw [dist_comm, add_comm]; exact h.2⟩⟩
  loopless := ⟨fun a h => by cases a <;> simp_all⟩

/-- The terminals `left` and `right` are non-adjacent in `barrierGraph`. -/
theorem barrierGraph_not_adj_terminals (c : ι → PlanePt) (r : ι → ℝ) (x_l x_r : ℝ) :
    ¬ (barrierGraph c r x_l x_r).Adj .left .right :=
  fun h => h

/-- Edge weights of `barrierGraph` (Section 3.3, lines 296–304):
`r u + r v - dist (c u) (c v)` on sensor–sensor edges (`2 - dist u v` for unit disks),
`r u - dist(c u, R_l)` on left-boundary edges, and `r u - dist(c u, R_r)` on right-boundary
edges (clamped below at `0` off-edge). -/
noncomputable def barrierWeight (c : ι → PlanePt) (r : ι → ℝ) (x_l x_r : ℝ) :
    Sym2 (BarrierVert ι) → ℝ :=
  Sym2.lift
    ⟨fun a b =>
      match a, b with
      | .sensor u, .sensor v => max (r u + r v - dist (c u) (c v)) 0
      | .left, .sensor u => max (r u - distToVerticalLine x_l (c u)) 0
      | .sensor u, .left => max (r u - distToVerticalLine x_l (c u)) 0
      | .right, .sensor u => max (r u - distToVerticalLine x_r (c u)) 0
      | .sensor u, .right => max (r u - distToVerticalLine x_r (c u)) 0
      | _, _ => 0,
      fun a b => by
        cases a <;> cases b <;> simp [dist_comm, add_comm]⟩

/-- All edge weights of `barrierWeight` are non-negative. -/
theorem barrierWeight_nonneg (c : ι → PlanePt) (r : ι → ℝ) (x_l x_r : ℝ)
    (e : Sym2 (BarrierVert ι)) : 0 ≤ barrierWeight c r x_l x_r e := by
  induction e using Sym2.ind with
  | _ a b =>
    cases a <;> cases b <;> simp [barrierWeight]

/-- The geometric intersection graph of the shrunken open disks `Metric.ball (c i) (r i - s i)`
(keeping only sensors with positive shrunken radius `s i < r i`) together with the left and right
boundary lines `verticalLine x_l` and `verticalLine x_r`. -/
def shrunkenDiskGraph (c : ι → PlanePt) (r : ι → ℝ) (x_l x_r : ℝ) (s : ι → ℝ) :
    SimpleGraph (BarrierVert ι) where
  Adj
    | .sensor u, .sensor v =>
        u ≠ v ∧ s u < r u ∧ s v < r v ∧
          (Metric.ball (c u) (r u - s u) ∩ Metric.ball (c v) (r v - s v)).Nonempty
    | .left, .sensor u =>
        s u < r u ∧ (Metric.ball (c u) (r u - s u) ∩ verticalLine x_l).Nonempty
    | .sensor u, .left =>
        s u < r u ∧ (Metric.ball (c u) (r u - s u) ∩ verticalLine x_l).Nonempty
    | .right, .sensor u =>
        s u < r u ∧ (Metric.ball (c u) (r u - s u) ∩ verticalLine x_r).Nonempty
    | .sensor u, .right =>
        s u < r u ∧ (Metric.ball (c u) (r u - s u) ∩ verticalLine x_r).Nonempty
    | _, _ => False
  symm := ⟨fun a b h => by
    cases a <;> cases b
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact ⟨Ne.symm h.1, h.2.2.1, h.2.1, by rw [Set.inter_comm]; exact h.2.2.2⟩⟩
  loopless := ⟨fun a h => by cases a <;> simp_all⟩

/-- Adjacency between `left` and a sensor in `shrunkenDiskGraph`. -/
theorem shrunkenDiskGraph_adj_left_sensor (c : ι → PlanePt) (r : ι → ℝ) (x_l x_r : ℝ)
    (s : ι → ℝ) (u : ι) :
    (shrunkenDiskGraph c r x_l x_r s).Adj .left (.sensor u) ↔
      s u < r u ∧ (Metric.ball (c u) (r u - s u) ∩ verticalLine x_l).Nonempty :=
  Iff.rfl

/-- Adjacency between two sensors in `shrunkenDiskGraph`. -/
theorem shrunkenDiskGraph_adj_sensor_sensor (c : ι → PlanePt) (r : ι → ℝ) (x_l x_r : ℝ)
    (s : ι → ℝ) (u v : ι) :
    (shrunkenDiskGraph c r x_l x_r s).Adj (.sensor u) (.sensor v) ↔
      u ≠ v ∧ s u < r u ∧ s v < r v ∧
        (Metric.ball (c u) (r u - s u) ∩ Metric.ball (c v) (r v - s v)).Nonempty :=
  Iff.rfl

/-- Adjacency between a sensor and `right` in `shrunkenDiskGraph`. -/
theorem shrunkenDiskGraph_adj_sensor_right (c : ι → PlanePt) (r : ι → ℝ) (x_l x_r : ℝ)
    (s : ι → ℝ) (u : ι) :
    (shrunkenDiskGraph c r x_l x_r s).Adj (.sensor u) .right ↔
      s u < r u ∧ (Metric.ball (c u) (r u - s u) ∩ verticalLine x_r).Nonempty :=
  Iff.rfl

/-- Embed a sensor shrinkage `s : ι → ℝ` into a vertex power assignment on `BarrierVert ι` with
`0` at `left` and `right`. -/
def shrinkageToPower (s : ι → ℝ) : BarrierVert ι → ℝ
  | .left => 0
  | .right => 0
  | .sensor i => s i

/-- `shrinkageToPower s` evaluates to `0` on `left`. -/
theorem shrinkageToPower_left (s : ι → ℝ) : shrinkageToPower s .left = 0 := by rfl

/-- `shrinkageToPower s` evaluates to `0` on `right`. -/
theorem shrinkageToPower_right (s : ι → ℝ) : shrinkageToPower s .right = 0 := by rfl

/-- `shrinkageToPower s` evaluates to `s i` on `sensor i`. -/
theorem shrinkageToPower_sensor (s : ι → ℝ) (i : ι) : shrinkageToPower s (.sensor i) = s i := by
  rfl

/-- Total power of `shrinkageToPower s` equals `∑ i, s i`. -/
theorem totalPower_shrinkageToPower [Fintype ι] (s : ι → ℝ) :
    totalPower (shrinkageToPower s) = ∑ i : ι, s i := by
  rw [totalPower_eq_sum]
  let e := BarrierVert.equivOption ι
  rw [← Equiv.sum_comp e.symm]
  simp only [Fintype.sum_option, e, BarrierVert.equivOption, Equiv.coe_fn_symm_mk,
    shrinkageToPower, zero_add]

/-- A shrinkage `s : ι → ℝ` is feasible for rectangular barrier coverage if `0 ≤ s i ≤ r i` for
every sensor and the shrunken open disks have no intersecting chain connecting `verticalLine x_l`
to `verticalLine x_r` (Kumar et al.'s 2007 rectangular barrier criterion, Section 3,
`main.tex:233–235`, and Section 3.3, `main.tex:295–304`). -/
def IsShrinkageFeasible (c : ι → PlanePt) (r : ι → ℝ) (x_l x_r : ℝ) (s : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ s i ∧ s i ≤ r i) ∧ ¬ (shrunkenDiskGraph c r x_l x_r s).Reachable .left .right

/-- Characterization of `IsShrinkageFeasible`. -/
theorem isShrinkageFeasible_iff {c : ι → PlanePt} {r : ι → ℝ} {x_l x_r : ℝ} {s : ι → ℝ} :
    IsShrinkageFeasible c r x_l x_r s ↔
      (∀ i, 0 ≤ s i ∧ s i ≤ r i) ∧ ¬ (shrunkenDiskGraph c r x_l x_r s).Reachable .left .right :=
  Iff.rfl

/-- Minimum total shrinkage (`MSS`) for rectangular barrier coverage. -/
noncomputable def minShrinkageOpt [Fintype ι] (c : ι → PlanePt) (r : ι → ℝ) (x_l x_r : ℝ) : ℝ :=
  sInf ((fun s => ∑ i : ι, s i) '' {s | IsShrinkageFeasible c r x_l x_r s})

/-- Every edge of `shrunkenDiskGraph` (for non-negative shrinkage `s`) is also an edge of
`residualGraph (barrierGraph ...) (barrierWeight ...) (shrinkageToPower s)`. -/
theorem shrunkenDiskGraph_le_residualGraph {c : ι → PlanePt} {r : ι → ℝ} {x_l x_r : ℝ}
    {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) :
    shrunkenDiskGraph c r x_l x_r s ≤
      residualGraph (barrierGraph c r x_l x_r) (barrierWeight c r x_l x_r)
        (shrinkageToPower s) := by
  intro a b h
  rw [residualGraph_adj]
  cases a <;> cases b
  · exact h.elim
  · exact h.elim
  · rename_i u
    obtain ⟨hsu, hinter⟩ := h
    have hlt : distToVerticalLine x_l (c u) < r u - s u :=
      inter_ball_verticalLine_nonempty_iff.mp hinter
    have hle : distToVerticalLine x_l (c u) ≤ r u := by linarith [hs u]
    refine ⟨hle, ?_⟩
    simp only [shrinkageToPower, barrierWeight, Sym2.lift_mk, zero_add]
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  · exact h.elim
  · exact h.elim
  · rename_i u
    obtain ⟨hsu, hinter⟩ := h
    have hlt : distToVerticalLine x_r (c u) < r u - s u :=
      inter_ball_verticalLine_nonempty_iff.mp hinter
    have hle : distToVerticalLine x_r (c u) ≤ r u := by linarith [hs u]
    refine ⟨hle, ?_⟩
    simp only [shrinkageToPower, barrierWeight, Sym2.lift_mk, zero_add]
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  · rename_i u
    obtain ⟨hsu, hinter⟩ := h
    have hlt : distToVerticalLine x_l (c u) < r u - s u :=
      inter_ball_verticalLine_nonempty_iff.mp hinter
    have hle : distToVerticalLine x_l (c u) ≤ r u := by linarith [hs u]
    refine ⟨hle, ?_⟩
    simp only [shrinkageToPower, barrierWeight, Sym2.lift_mk, add_zero]
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  · rename_i u
    obtain ⟨hsu, hinter⟩ := h
    have hlt : distToVerticalLine x_r (c u) < r u - s u :=
      inter_ball_verticalLine_nonempty_iff.mp hinter
    have hle : distToVerticalLine x_r (c u) ≤ r u := by linarith [hs u]
    refine ⟨hle, ?_⟩
    simp only [shrinkageToPower, barrierWeight, Sym2.lift_mk, add_zero]
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  · rename_i u v
    obtain ⟨hne, hsu, hsv, hinter⟩ := h
    have hlt : dist (c u) (c v) < (r u - s u) + (r v - s v) :=
      (inter_ball_nonempty_iff_dist_lt (sub_pos.mpr hsu) (sub_pos.mpr hsv)).mp hinter
    have hle : dist (c u) (c v) ≤ r u + r v := by linarith [hs u, hs v]
    refine ⟨⟨hne, hle⟩, ?_⟩
    simp only [shrinkageToPower, barrierWeight, Sym2.lift_mk]
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)

/-- Triangle-inequality shortcutting: any `left`–`right` path in the MSPEC residual graph for a
valid power assignment `p` yields a `left`–`right` chain of intersecting non-empty open disks
for the clamped shrinkage `s i = min (p (.sensor i)) (r i)`. -/
private theorem reachable_shrunken_of_residual {c : ι → PlanePt} {r : ι → ℝ} {x_l x_r : ℝ}
    {p : BarrierVert ι → ℝ} (hp : IsPowerAssignment .left .right p)
    (hreach : (residualGraph (barrierGraph c r x_l x_r)
      (barrierWeight c r x_l x_r) p).Reachable .left .right) :
    (shrunkenDiskGraph c r x_l x_r (fun i => min (p (.sensor i)) (r i))).Reachable
      .left .right := by
  set Gp := residualGraph (barrierGraph c r x_l x_r) (barrierWeight c r x_l x_r) p
  set s : ι → ℝ := fun i => min (p (.sensor i)) (r i)
  set Gs := shrunkenDiskGraph c r x_l x_r s
  have hps : p .left = 0 := hp.at_s
  have hpt : p .right = 0 := hp.at_t
  have hadj_left (u : ι) (h : Gp.Adj .left (.sensor u)) :
      Gs.Adj .left (.sensor u) ∧ p (.sensor u) < r u := by
    rw [residualGraph_adj] at h
    have h1 : p .left + p (.sensor u) < max (r u - distToVerticalLine x_l (c u)) 0 := h.2
    have hdist_nn : 0 ≤ distToVerticalLine x_l (c u) := distToVerticalLine_nonneg x_l (c u)
    have hmax : max (r u - distToVerticalLine x_l (c u)) 0 = r u - distToVerticalLine x_l (c u) :=
      max_eq_left (sub_nonneg.mpr h.1)
    rw [hps, zero_add, hmax] at h1
    have hpu_lt : p (.sensor u) < r u := by linarith
    have hsu_eq : s u = p (.sensor u) := min_eq_left hpu_lt.le
    refine ⟨⟨by rw [hsu_eq]; exact hpu_lt,
      inter_ball_verticalLine_nonempty_iff.mpr (by rw [hsu_eq]; linarith)⟩, hpu_lt⟩
  have hadj_right (u : ι) (h : Gp.Adj (.sensor u) .right) :
      Gs.Adj (.sensor u) .right ∧ p (.sensor u) < r u := by
    rw [residualGraph_adj] at h
    have h1 : p (.sensor u) + p .right < max (r u - distToVerticalLine x_r (c u)) 0 := h.2
    have hdist_nn : 0 ≤ distToVerticalLine x_r (c u) := distToVerticalLine_nonneg x_r (c u)
    have hmax : max (r u - distToVerticalLine x_r (c u)) 0 = r u - distToVerticalLine x_r (c u) :=
      max_eq_left (sub_nonneg.mpr h.1)
    rw [hpt, add_zero, hmax] at h1
    have hpu_lt : p (.sensor u) < r u := by linarith
    have hsu_eq : s u = p (.sensor u) := min_eq_left hpu_lt.le
    refine ⟨⟨by rw [hsu_eq]; exact hpu_lt,
      inter_ball_verticalLine_nonempty_iff.mpr (by rw [hsu_eq]; linarith)⟩, hpu_lt⟩
  have hdist_edge (u v : ι) (h : Gp.Adj (.sensor u) (.sensor v)) :
      dist (c u) (c v) < (r u - p (.sensor u)) + (r v - p (.sensor v)) := by
    rw [residualGraph_adj] at h
    have h1 : p (.sensor u) + p (.sensor v) < max (r u + r v - dist (c u) (c v)) 0 := h.2
    have hmax : max (r u + r v - dist (c u) (c v)) 0 = r u + r v - dist (c u) (c v) :=
      max_eq_left (sub_nonneg.mpr h.1.2)
    rw [hmax] at h1
    linarith
  have hstep_active (u v : ι) (hru : Gs.Reachable .left (.sensor u)) (hu : p (.sensor u) < r u)
      (hv : p (.sensor v) < r v)
      (hd : dist (c u) (c v) < (r u - p (.sensor u)) + (r v - p (.sensor v))) :
      Gs.Reachable .left (.sensor v) := by
    by_cases huv : u = v
    · subst huv; exact hru
    · have hsu : s u = p (.sensor u) := min_eq_left hu.le
      have hsv : s v = p (.sensor v) := min_eq_left hv.le
      have hadj : Gs.Adj (.sensor u) (.sensor v) := by
        refine ⟨huv, by rw [hsu]; exact hu, by rw [hsv]; exact hv, ?_⟩
        rw [hsu, hsv]
        exact (inter_ball_nonempty_iff_dist_lt (sub_pos.mpr hu) (sub_pos.mpr hv)).mpr hd
      exact hru.trans hadj.reachable
  -- Walk invariant tracking the last active sensor along any `Gp`-walk from `.left`.
  let Inv : BarrierVert ι → Prop
    | .left => True
    | .right => Gs.Reachable .left .right
    | .sensor v =>
        Gs.Reachable .left .right ∨
        ∃ u : ι, Gs.Reachable .left (.sensor u) ∧ p (.sensor u) < r u ∧
          dist (c u) (c v) < (r u - p (.sensor u)) + (r v - p (.sensor v))
  have hstep : ∀ {a b : BarrierVert ι}, Gp.Adj a b → Inv a → Inv b := by
    intro a b hab ha
    cases a with
    | left =>
      cases b with
      | left => exact trivial
      | right => exact ((residualGraph_adj.mp hab).1).elim
      | sensor v =>
        obtain ⟨hgs, hpv⟩ := hadj_left v hab
        refine Or.inr ⟨v, hgs.reachable, hpv, ?_⟩
        rw [dist_self]
        linarith
    | right =>
      cases b with
      | left => exact trivial
      | right => exact ha
      | sensor _ => exact Or.inl ha
    | sensor v =>
      rcases ha with hdone | ⟨u, hru, hpu, hduv⟩
      · cases b with
        | left => exact trivial
        | right => exact hdone
        | sensor _ => exact Or.inl hdone
      · cases b with
        | left => exact trivial
        | right =>
          obtain ⟨hgs, hpv⟩ := hadj_right v hab
          exact (hstep_active u v hru hpu hpv hduv).trans hgs.reachable
        | sensor w =>
          have hdvw := hdist_edge v w hab
          by_cases hpv : p (.sensor v) < r v
          · exact Or.inr ⟨v, hstep_active u v hru hpu hpv hduv, hpv, hdvw⟩
          · push Not at hpv
            refine Or.inr ⟨u, hru, hpu, ?_⟩
            have htri := dist_triangle (c u) (c v) (c w)
            linarith
  obtain ⟨walk⟩ := hreach
  suffices ∀ {a b : BarrierVert ι}, Gp.Walk a b → Inv a → Inv b from this walk trivial
  intro a b w'
  induction w' with
  | nil => exact id
  | cons hab _ ih => exact fun ha => ih (hstep hab ha)

/-- **Exact feasibility equivalence between Minimum Shrinkage and MSPEC** (Section 3.3, line 302):
a bounded shrinkage `0 ≤ s i ≤ r i` breaks the shrunken open-disk barrier if and only if
`shrinkageToPower s` is a feasible MSPEC solution on `(barrierGraph, barrierWeight)`. -/
theorem isShrinkageFeasible_iff_mspec {c : ι → PlanePt} {r : ι → ℝ} {x_l x_r : ℝ} {s : ι → ℝ}
    (hs_bounds : ∀ i, 0 ≤ s i ∧ s i ≤ r i) :
    IsShrinkageFeasible c r x_l x_r s ↔
      IsFeasible (barrierGraph c r x_l x_r) (barrierWeight c r x_l x_r) .left .right
        (shrinkageToPower s) := by
  have hpa : IsPowerAssignment .left .right (shrinkageToPower s) := by
    rw [isPowerAssignment_iff]
    refine ⟨fun v => ?_, rfl, rfl⟩
    cases v with
    | left => exact le_rfl
    | right => exact le_rfl
    | sensor i => exact (hs_bounds i).1
  rw [IsShrinkageFeasible, isFeasible_iff]
  refine ⟨fun ⟨_, hnr⟩ => ⟨hpa, fun hreach => hnr ?_⟩,
    fun ⟨_, hnr⟩ => ⟨hs_bounds, fun hreach => hnr ?_⟩⟩
  · have hcl := reachable_shrunken_of_residual hpa hreach
    have heq : (fun i => min (shrinkageToPower s (.sensor i)) (r i)) = s := by
      funext i
      exact min_eq_left (hs_bounds i).2
    rwa [heq] at hcl
  · exact hreach.mono (shrunkenDiskGraph_le_residualGraph fun i => (hs_bounds i).1)

/-- **Clamping lemma for barrier MSPEC**: for any feasible MSPEC power assignment `p` on
`barrierGraph`, clamping `s i = min (p (.sensor i)) (r i)` yields a feasible shrinkage of no
greater total cost. -/
theorem barrier_clamping_preserves_feasible [Fintype ι] {c : ι → PlanePt} {r : ι → ℝ}
    {x_l x_r : ℝ} (hr : ∀ i, 0 ≤ r i) {p : BarrierVert ι → ℝ}
    (hp : IsFeasible (barrierGraph c r x_l x_r) (barrierWeight c r x_l x_r) .left .right p) :
    let s : ι → ℝ := fun i => min (p (.sensor i)) (r i)
    IsShrinkageFeasible c r x_l x_r s ∧ ∑ i : ι, s i ≤ totalPower p := by
  intro s
  have hs_bounds : ∀ i, 0 ≤ s i ∧ s i ≤ r i := fun i =>
    ⟨le_min (hp.power.nonneg (.sensor i)) (hr i), min_le_right _ _⟩
  refine ⟨⟨hs_bounds, fun hreach => ?_⟩, ?_⟩
  · -- Every edge of `shrunkenDiskGraph ... s` only uses sensors with `s i < r i`, where
    -- `p (.sensor i) = s i`, so it is also an edge of `residualGraph ... p`.
    refine hp.not_reachable (hreach.mono fun a b hab => ?_)
    have hres := shrunkenDiskGraph_le_residualGraph (fun i => (hs_bounds i).1) hab
    rw [residualGraph_adj] at hres ⊢
    refine ⟨hres.1, ?_⟩
    cases a <;> cases b
    · exact hab.elim
    · exact hab.elim
    · rename_i u
      have heq : p (.sensor u) = s u := by
        have hlt : min (p (.sensor u)) (r u) < r u := hab.1
        rcases le_total (p (.sensor u)) (r u) with hle | hge
        · exact (min_eq_left hle).symm
        · rw [min_eq_right hge] at hlt; exact (lt_irrefl _ hlt).elim
      rw [hp.power.at_s, heq]
      exact hres.2
    · exact hab.elim
    · exact hab.elim
    · rename_i u
      have heq : p (.sensor u) = s u := by
        have hlt : min (p (.sensor u)) (r u) < r u := hab.1
        rcases le_total (p (.sensor u)) (r u) with hle | hge
        · exact (min_eq_left hle).symm
        · rw [min_eq_right hge] at hlt; exact (lt_irrefl _ hlt).elim
      rw [hp.power.at_t, heq]
      exact hres.2
    · rename_i u
      have heq : p (.sensor u) = s u := by
        have hlt : min (p (.sensor u)) (r u) < r u := hab.1
        rcases le_total (p (.sensor u)) (r u) with hle | hge
        · exact (min_eq_left hle).symm
        · rw [min_eq_right hge] at hlt; exact (lt_irrefl _ hlt).elim
      rw [hp.power.at_s, heq]
      exact hres.2
    · rename_i u
      have heq : p (.sensor u) = s u := by
        have hlt : min (p (.sensor u)) (r u) < r u := hab.1
        rcases le_total (p (.sensor u)) (r u) with hle | hge
        · exact (min_eq_left hle).symm
        · rw [min_eq_right hge] at hlt; exact (lt_irrefl _ hlt).elim
      rw [hp.power.at_t, heq]
      exact hres.2
    · rename_i u v
      have hequ : p (.sensor u) = s u := by
        have hlt : min (p (.sensor u)) (r u) < r u := hab.2.1
        rcases le_total (p (.sensor u)) (r u) with hle | hge
        · exact (min_eq_left hle).symm
        · rw [min_eq_right hge] at hlt; exact (lt_irrefl _ hlt).elim
      have heqv : p (.sensor v) = s v := by
        have hlt : min (p (.sensor v)) (r v) < r v := hab.2.2.1
        rcases le_total (p (.sensor v)) (r v) with hle | hge
        · exact (min_eq_left hle).symm
        · rw [min_eq_right hge] at hlt; exact (lt_irrefl _ hlt).elim
      rw [hequ, heqv]
      exact hres.2
  · rw [← totalPower_shrinkageToPower s]
    exact totalPower_mono fun v => by
      cases v with
      | left => rw [hp.power.at_s]; exact le_rfl
      | right => rw [hp.power.at_t]; exact le_rfl
      | sensor i => exact min_le_left _ _

/-- **Section 3.3 Reduction Theorem (Minimum Shrinkage = MSPEC)**: for any finite collection of
disks in `ℝ²` with non-negative radii `r : ι → ℝ` (including unit disks `r ≡ 1`, line 293, and
non-uniform radii, line 304), the Minimum Shrinkage optimum `minShrinkageOpt` equals `mspecOpt`
on `(barrierGraph c r x_l x_r, barrierWeight c r x_l x_r)`. -/
theorem minShrinkageOpt_eq_mspecOpt [Fintype ι] (c : ι → PlanePt) (r : ι → ℝ) (x_l x_r : ℝ)
    (hr : ∀ i, 0 ≤ r i) :
    minShrinkageOpt c r x_l x_r =
      mspecOpt (barrierGraph c r x_l x_r) (barrierWeight c r x_l x_r) .left .right := by
  have hne : (BarrierVert.left : BarrierVert ι) ≠ .right := fun h => by cases h
  have hnadj := barrierGraph_not_adj_terminals c r x_l x_r
  obtain ⟨pOpt, hpOpt, hpVal⟩ := exists_isOptimal (G := barrierGraph c r x_l x_r)
    (w := barrierWeight c r x_l x_r) hne hnadj
  obtain ⟨hs_feas, hs_le⟩ := barrier_clamping_preserves_feasible hr hpOpt.feasible
  have hS_bdd : BddBelow ((fun s => ∑ i : ι, s i) '' {s | IsShrinkageFeasible c r x_l x_r s}) :=
    ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact Finset.sum_nonneg fun i _ => (hs.1 i).1⟩
  have hS_ne : ((fun s => ∑ i : ι, s i) '' {s | IsShrinkageFeasible c r x_l x_r s}).Nonempty :=
    ⟨_, _, hs_feas, rfl⟩
  apply le_antisymm
  · rw [← hpVal]
    exact (csInf_le hS_bdd ⟨_, hs_feas, rfl⟩).trans hs_le
  · refine le_csInf hS_ne ?_
    rintro _ ⟨s, hs, rfl⟩
    dsimp only
    rw [← totalPower_shrinkageToPower s]
    exact mspecOpt_le_totalPower ((isShrinkageFeasible_iff_mspec hs.1).mp hs)

/-- Unit-disk specialization of `minShrinkageOpt_eq_mspecOpt` (Section 3.3, lines 295–302). -/
theorem unitDisk_minShrinkageOpt_eq_mspecOpt [Fintype ι] (c : ι → PlanePt) (x_l x_r : ℝ) :
    minShrinkageOpt c (fun _ => 1) x_l x_r =
      mspecOpt (barrierGraph c (fun _ => 1) x_l x_r) (barrierWeight c (fun _ => 1) x_l x_r)
        .left .right :=
  minShrinkageOpt_eq_mspecOpt c (fun _ => 1) x_l x_r (fun _ => zero_le_one)

section ContinuousBarrier

/-- A shrinkage `s : ι → ℝ` is continuously feasible for rectangular barrier coverage on
`Rect x_l x_r y_b y_t` if `0 ≤ s i ≤ r i` for every sensor and there exists a continuous path `γ`
inside `Rect x_l x_r y_b y_t` from the bottom boundary `y = y_b` to the top boundary `y = y_t`
that stays outside every shrunken open disk `Metric.ball (c i) (r i - s i)` (Section 3.2,
`main.tex:281–285`). -/
def IsContinuousShrinkageFeasible (c : ι → PlanePt) (r : ι → ℝ) (x_l x_r y_b y_t : ℝ)
    (s : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ s i ∧ s i ≤ r i) ∧
  ∃ (a b : PlanePt) (γ : Path a b),
    a ∈ Rect x_l x_r y_b y_t ∧ a 1 = y_b ∧
    b ∈ Rect x_l x_r y_b y_t ∧ b 1 = y_t ∧
    (∀ t : unitInterval,
      γ t ∈ Rect x_l x_r y_b y_t ∧ ∀ i, γ t ∉ Metric.ball (c i) (r i - s i))

/-- Minimum total shrinkage (`MSS`) under the continuous bottom-to-top free-space path
formulation inside `Rect x_l x_r y_b y_t` (Section 3.2, `main.tex:282–285`). -/
noncomputable def minContinuousShrinkageOpt [Fintype ι] (c : ι → PlanePt) (r : ι → ℝ)
    (x_l x_r y_b y_t : ℝ) : ℝ :=
  sInf ((fun s => ∑ i : ι, s i) '' {s | IsContinuousShrinkageFeasible c r x_l x_r y_b y_t s})

private noncomputable def segPath {p q : PlanePt} : Path p q where
  toFun t := (1 - (t : ℝ)) • p + (t : ℝ) • q
  continuous_toFun :=
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  source' := by simp
  target' := by simp

private lemma segPath_mem_ball {p q c : PlanePt} {ρ : ℝ}
    (hp : p ∈ Metric.ball c ρ) (hq : q ∈ Metric.ball c ρ) (t : unitInterval) :
    segPath (p := p) (q := q) t ∈ Metric.ball c ρ := by
  rw [Metric.mem_ball, dist_eq_norm] at hp hq ⊢
  dsimp only [segPath, Path.coe_mk_mk]
  have hdiff : ((1 - (t : ℝ)) • p + (t : ℝ) • q) - c =
      (1 - (t : ℝ)) • (p - c) + (t : ℝ) • (q - c) := by
    ext k
    · fin_cases k <;> simp <;> ring
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  rw [hdiff]
  have htri : ‖(1 - (t : ℝ)) • (p - c) + (t : ℝ) • (q - c)‖ ≤
      (1 - (t : ℝ)) * ‖p - c‖ + (t : ℝ) * ‖q - c‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht1, Real.norm_of_nonneg ht0]
  have hstrict : (1 - (t : ℝ)) * ‖p - c‖ + (t : ℝ) * ‖q - c‖ < ρ := by
    by_cases ht_eq : (t : ℝ) = 1
    · rw [ht_eq]; linarith
    · have ht1_pos : 0 < 1 - (t : ℝ) := sub_pos.mpr (lt_of_le_of_ne t.2.2 ht_eq)
      nlinarith
  exact htri.trans_lt hstrict

private lemma exists_horizontal_curve_of_reachable {c : ι → PlanePt} {r : ι → ℝ}
    {x_l x_r : ℝ} {s : ι → ℝ}
    (hreach : (shrunkenDiskGraph c r x_l x_r s).Reachable .left .right) :
    ∃ (a_x b_x : PlanePt) (α : Path a_x b_x),
      a_x 0 = x_l ∧ b_x 0 = x_r ∧
      (∀ t : unitInterval, α t ∈ ⋃ i : ι, Metric.ball (c i) (r i - s i)) := by
  set Gs := shrunkenDiskGraph c r x_l x_r s
  set U : Set PlanePt := ⋃ i : ι, Metric.ball (c i) (r i - s i)
  have hstrong : ∀ N : ℕ,
      (∀ (w : Gs.Walk .left .right), w.length ≤ N →
        ∃ (a_x b_x : PlanePt) (α : Path a_x b_x),
          a_x 0 = x_l ∧ b_x 0 = x_r ∧ ∀ t : unitInterval, α t ∈ U) ∧
      (∀ (i : ι) (p : PlanePt) (w : Gs.Walk (.sensor i) .right),
        w.length ≤ N → p ∈ Metric.ball (c i) (r i - s i) →
        (∃ (b_x : PlanePt) (β : Path p b_x), b_x 0 = x_r ∧ ∀ t : unitInterval, β t ∈ U) ∨
        (∃ (a_x b_x : PlanePt) (α : Path a_x b_x),
          a_x 0 = x_l ∧ b_x 0 = x_r ∧ ∀ t : unitInterval, α t ∈ U)) := by
    intro N
    induction N with
    | zero =>
      refine ⟨fun w hw => ?_, fun i p w hw _ => ?_⟩
      · cases w with
        | cons _ _ => simp at hw
      · cases w with
        | cons _ _ => simp at hw
    | @succ m ih =>
      refine ⟨fun w hw => ?_, fun i p w hw hp => ?_⟩
      · cases w with
        | cons hadj w_tail =>
          rename_i v
          have htail_len : w_tail.length ≤ m := by simp at hw; omega
          cases v with
          | left => exact ih.1 w_tail htail_len
          | right => exact hadj.elim
          | sensor i =>
            obtain ⟨a, ha, hline⟩ := hadj.2
            rcases ih.2 i a w_tail htail_len ha with
              ⟨b_x, β, hbx, hβ⟩ | ⟨a_x, b_x, α, hax, hbx, hα⟩
            · exact ⟨a, b_x, β, hline, hbx, hβ⟩
            · exact ⟨a_x, b_x, α, hax, hbx, hα⟩
      · cases w with
        | cons hadj w_tail =>
          rename_i v
          have htail_len : w_tail.length ≤ m := by simp at hw; omega
          cases v with
          | left =>
            exact Or.inr (ih.1 w_tail htail_len)
          | right =>
            obtain ⟨b, hb, hline⟩ := hadj.2
            refine Or.inl ⟨b, segPath (p := p) (q := b), hline, fun t => ?_⟩
            exact Set.mem_iUnion.mpr ⟨i, segPath_mem_ball hp hb t⟩
          | sensor j =>
            obtain ⟨_, _, _, q, hqi, hqj⟩ := hadj
            rcases ih.2 j q w_tail htail_len hqj with
              ⟨b_x, β, hbx, hβ⟩ | ⟨a_x, b_x, α, hax, hbx, hα⟩
            · refine Or.inl ⟨b_x, (segPath (p := p) (q := q)).trans β, hbx, fun t => ?_⟩
              rw [Path.trans_apply]
              split_ifs
              · exact Set.mem_iUnion.mpr ⟨i, segPath_mem_ball hp hqi _⟩
              · exact hβ _
            · exact Or.inr ⟨a_x, b_x, α, hax, hbx, hα⟩
  obtain ⟨w⟩ := hreach
  exact (hstrong w.length).1 w le_rfl

/-- **Topological equivalence for rectangular barrier coverage** (Kumar et al. 2007, Section 3,
`main.tex:233–235, 281–304`): when all positive-radius sensor disks lie strictly inside the open
horizontal strip `y_b < y < y_t` of a non-degenerate rectangle `x_l < x_r, y_b < y_t`, a bounded
shrinkage `0 ≤ s i ≤ r i` permits a continuous bottom-to-top free-space curve in
`Rect x_l x_r y_b y_t` if and only if no intersecting chain of shrunken open disks connects
`verticalLine x_l` to `verticalLine x_r`. -/
theorem isContinuousShrinkageFeasible_iff_isShrinkageFeasible [Finite ι]
    {c : ι → PlanePt} {r : ι → ℝ} {x_l x_r y_b y_t : ℝ} {s : ι → ℝ}
    (hx : x_l < x_r) (hy : y_b < y_t)
    (h_strip : ∀ i, r i ≤ 0 ∨ (y_b < (c i) 1 - r i ∧ (c i) 1 + r i < y_t)) :
    IsContinuousShrinkageFeasible c r x_l x_r y_b y_t s ↔
      IsShrinkageFeasible c r x_l x_r s := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  constructor
  · rintro ⟨hs_bounds, a_y, b_y, γ, _, hay, _, hby, hγ⟩
    refine ⟨hs_bounds, fun hreach => ?_⟩
    obtain ⟨a_x, b_x, α, hax, hbx, hα⟩ := exists_horizontal_curve_of_reachable hreach
    have hα_strip : ∀ t : unitInterval, y_b ≤ (α t) 1 ∧ (α t) 1 ≤ y_t := fun t => by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hα t)
      rw [Metric.mem_ball, dist_eq_norm] at hi
      have hpos_rad : 0 < r i - s i := (norm_nonneg _).trans_lt hi
      have hpos_r : 0 < r i := by linarith [(hs_bounds i).1]
      rcases h_strip i with hle0 | ⟨hyb, hyt⟩
      · exact (hle0.not_gt hpos_r).elim
      · have hcoord : |(α t) 1 - (c i) 1| ≤ ‖α t - c i‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (α t - c i) (1 : Fin 2)
        have habs : |(α t) 1 - (c i) 1| < r i := by linarith [(hs_bounds i).1, hcoord]
        rw [abs_lt] at habs
        exact ⟨by linarith, by linarith⟩
    exact no_horizontal_curve_when_vertical_crossing α γ hax hbx hα_strip hα hay hby
      (fun t => (hγ t).1) (fun t hmem => by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
        exact (hγ t).2 i hi)
  · rintro ⟨hs_bounds, hnr⟩
    refine ⟨hs_bounds, ?_⟩
    let L_set : Finset ι :=
      Finset.univ.filter fun i => (shrunkenDiskGraph c r x_l x_r s).Reachable .left (.sensor i)
    have h_strip_s : ∀ i, r i - s i ≤ 0 ∨
        (y_b < (c i) 1 - (r i - s i) ∧ (c i) 1 + (r i - s i) < y_t) := fun i => by
      by_cases hle : r i - s i ≤ 0
      · exact Or.inl hle
      · push Not at hle
        have hpos_r : 0 < r i := by linarith [(hs_bounds i).1]
        rcases h_strip i with hr0 | ⟨hyb, hyt⟩
        · exact (hr0.not_gt hpos_r).elim
        · exact Or.inr ⟨by linarith [(hs_bounds i).1], by linarith [(hs_bounds i).1]⟩
    have h_disj : ∀ i ∈ L_set, ∀ j ∉ L_set,
        Disjoint (Metric.ball (c i) (r i - s i)) (Metric.ball (c j) (r j - s j)) := by
      intro i hi j hj
      rw [Finset.mem_filter] at hi hj
      refine Set.disjoint_left.mpr fun z hzi hzj => ?_
      have hij : i ≠ j := fun heq => hj ⟨Finset.mem_univ _, heq ▸ hi.2⟩
      have hsi : s i < r i := by
        rw [Metric.mem_ball] at hzi
        linarith [dist_nonneg (x := z) (y := c i)]
      have hsj : s j < r j := by
        rw [Metric.mem_ball] at hzj
        linarith [dist_nonneg (x := z) (y := c j)]
      have hadj : (shrunkenDiskGraph c r x_l x_r s).Adj (.sensor i) (.sensor j) :=
        ⟨hij, hsi, hsj, ⟨z, hzi, hzj⟩⟩
      exact hj ⟨Finset.mem_univ _, hi.2.trans hadj.reachable⟩
    have h_left_wall : ∀ i ∈ L_set,
        Disjoint (Metric.ball (c i) (r i - s i)) {q : PlanePt | q 0 = x_r} := by
      intro i hi
      rw [Finset.mem_filter] at hi
      refine Set.disjoint_left.mpr fun z hzi hzr => ?_
      have hsi : s i < r i := by
        rw [Metric.mem_ball] at hzi
        linarith [dist_nonneg (x := z) (y := c i)]
      have hadj : (shrunkenDiskGraph c r x_l x_r s).Adj (.sensor i) .right :=
        ⟨hsi, ⟨z, hzi, hzr⟩⟩
      exact hnr (hi.2.trans hadj.reachable)
    have h_right_wall : ∀ i ∉ L_set,
        Disjoint (Metric.ball (c i) (r i - s i)) {q : PlanePt | q 0 = x_l} := by
      intro i hi
      rw [Finset.mem_filter] at hi
      refine Set.disjoint_left.mpr fun z hzi hzl => ?_
      have hsi : s i < r i := by
        rw [Metric.mem_ball] at hzi
        linarith [dist_nonneg (x := z) (y := c i)]
      have hadj : (shrunkenDiskGraph c r x_l x_r s).Adj .left (.sensor i) :=
        ⟨hsi, ⟨z, hzi, hzl⟩⟩
      exact hi ⟨Finset.mem_univ _, hadj.reachable⟩
    exact exists_vertical_crossing_of_open_partition hx hy c (fun i => r i - s i) L_set
      h_strip_s h_disj h_left_wall h_right_wall

/-- **Continuous feasibility equivalence with MSPEC** (Section 3.3, `main.tex:302`): under the
open-strip condition on positive-radius disks, `s` yields a continuous bottom-to-top free-space
path in `Rect x_l x_r y_b y_t` if and only if `shrinkageToPower s` is a feasible MSPEC solution
on `(barrierGraph, barrierWeight)`. -/
theorem isContinuousShrinkageFeasible_iff_mspec [Finite ι]
    {c : ι → PlanePt} {r : ι → ℝ} {x_l x_r y_b y_t : ℝ} {s : ι → ℝ}
    (hx : x_l < x_r) (hy : y_b < y_t)
    (h_strip : ∀ i, r i ≤ 0 ∨ (y_b < (c i) 1 - r i ∧ (c i) 1 + r i < y_t))
    (hs_bounds : ∀ i, 0 ≤ s i ∧ s i ≤ r i) :
    IsContinuousShrinkageFeasible c r x_l x_r y_b y_t s ↔
      IsFeasible (barrierGraph c r x_l x_r) (barrierWeight c r x_l x_r) .left .right
        (shrinkageToPower s) :=
  (isContinuousShrinkageFeasible_iff_isShrinkageFeasible hx hy h_strip).trans
    (isShrinkageFeasible_iff_mspec hs_bounds)

/-- **Section 3.3 Continuous Minimum Shrinkage = MSPEC**: for any finite collection of sensor
disks in `ℝ²` with non-negative radii `r : ι → ℝ` whose positive-radius disks lie strictly in
the open horizontal strip `y_b < y < y_t` of `[x_l, x_r] × [y_b, y_t]` (`x_l < x_r, y_b < y_t`),
the continuous Minimum Shrinkage optimum `minContinuousShrinkageOpt` equals `mspecOpt` on
`(barrierGraph c r x_l x_r, barrierWeight c r x_l x_r)`. -/
theorem minContinuousShrinkageOpt_eq_mspecOpt [Fintype ι]
    (c : ι → PlanePt) (r : ι → ℝ) (x_l x_r y_b y_t : ℝ)
    (hx : x_l < x_r) (hy : y_b < y_t)
    (hr : ∀ i, 0 ≤ r i)
    (h_strip : ∀ i, r i ≤ 0 ∨ (y_b < (c i) 1 - r i ∧ (c i) 1 + r i < y_t)) :
    minContinuousShrinkageOpt c r x_l x_r y_b y_t =
      mspecOpt (barrierGraph c r x_l x_r) (barrierWeight c r x_l x_r) .left .right := by
  have hset : {s | IsContinuousShrinkageFeasible c r x_l x_r y_b y_t s} =
      {s | IsShrinkageFeasible c r x_l x_r s} := by
    ext s
    exact isContinuousShrinkageFeasible_iff_isShrinkageFeasible hx hy h_strip
  dsimp only [minContinuousShrinkageOpt]
  rw [hset]
  exact minShrinkageOpt_eq_mspecOpt c r x_l x_r hr

/-- Unit-disk specialization of `minContinuousShrinkageOpt_eq_mspecOpt` (Section 3.3,
`main.tex:295–302`). -/
theorem unitDisk_minContinuousShrinkageOpt_eq_mspecOpt [Fintype ι]
    (c : ι → PlanePt) (x_l x_r y_b y_t : ℝ)
    (hx : x_l < x_r) (hy : y_b < y_t)
    (h_strip : ∀ i, y_b < (c i) 1 - 1 ∧ (c i) 1 + 1 < y_t) :
    minContinuousShrinkageOpt c (fun _ => 1) x_l x_r y_b y_t =
      mspecOpt (barrierGraph c (fun _ => 1) x_l x_r) (barrierWeight c (fun _ => 1) x_l x_r)
        .left .right :=
  minContinuousShrinkageOpt_eq_mspecOpt c (fun _ => 1) x_l x_r y_b y_t hx hy
    (fun _ => zero_le_one) (fun i => Or.inr (h_strip i))

end ContinuousBarrier

end BarrierReduction

end Papers.arxiv_1806_04742
