module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiwei Zhang, "Weighted Super Poincare
   Inequalities for Infinite-Dimensional Extension of the Dirichlet Distribution",
   arXiv:1810.09359, https://arxiv.org/abs/1810.09359. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1810_09359.FiniteDirichlet
public import TauCeti.Analysis.Normed.Lp.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Bases
import Mathlib.MeasureTheory.Measure.Restrict

/-!
# The Infinite-Dimensional Simplex `Δ^{(∞)}`

This module formalizes the infinite-dimensional simplex
$\Delta^{(\infty)} := \{x \in [0, 1]^{\mathbb{N}} : |x|_1 := \sum_{i=1}^\infty x_i \le 1\}$
equipped with the $\ell^1$ metric (`main.tex:94-96`), using `lp (fun _ : ℕ ↦ ℝ) 1` as the ambient
Banach space carrier.

* `InfiniteSimplex`: subtype wrapper around `lp (fun _ : ℕ ↦ ℝ) 1` with `MetricSpace`,
  `SecondCountableTopology`, `CompleteSpace`, `MeasurableSpace := borel`, and `BorelSpace`.
* `InfiniteSimplex.coord`, `InfiniteSimplex.oneSubNorm`, `openInfiniteSimplex`: coordinates, slack
  mass `1 - ∑' i, x.coord i`, and open interior.
* `InfiniteSimplex.clipSeq`, `InfiniteSimplex.padZero`, `InfiniteSimplex.truncCoord`, and
  `InfiniteSimplex.lumpTail`: measurable maps between `ℕ → ℝ`, `Fin m → ℝ`, and
  `InfiniteSimplex`, including `lumpTail_dist_le` and `tendsto_lumpTail`.
* `InfiniteSimplex.measurable_iff_forall_coord` and `ext_measure_of_map_truncCoord`: Borel
  measurability characterization and finite-marginal uniqueness for finite measures on
  `InfiniteSimplex`.
-/

public section

noncomputable section

open scoped Topology ENNReal
open Filter MeasureTheory Set Finset

namespace Papers.arxiv_1810_09359

/-- The infinite-dimensional simplex
`Δ^{(∞)} = {x ∈ [0, 1]^ℕ : |x|_1 = ∑' i, x_i ≤ 1}` (`main.tex:95`), realized as a closed
subset of `lp (fun _ : ℕ ↦ ℝ) 1` with the induced `ℓ¹` metric (`main.tex:96`). -/
@[ext]
structure InfiniteSimplex where
  /-- Underlying `ℓ¹` sequence. -/
  toLp : lp (fun _ : ℕ ↦ ℝ) 1
  /-- Coordinatewise nonnegativity. -/
  nonneg' : ∀ i, 0 ≤ toLp i
  /-- `ℓ¹`-norm bound `∑' i, |x_i| ≤ 1`. -/
  norm_le_one' : ‖toLp‖ ≤ 1

namespace InfiniteSimplex

/-- The `i`-th coordinate (`0`-indexed) of a point in `InfiniteSimplex`. -/
def coord (x : InfiniteSimplex) (i : ℕ) : ℝ := x.toLp i

@[simp]
theorem coord_mk (v : lp (fun _ : ℕ ↦ ℝ) 1) (hv0 : ∀ i, 0 ≤ v i) (hv1 : ‖v‖ ≤ 1) (i : ℕ) :
    coord ⟨v, hv0, hv1⟩ i = v i := by
  simp only [coord]

theorem coord_def (x : InfiniteSimplex) (i : ℕ) : x.coord i = x.toLp i := by
  simp only [coord]

theorem toLp_injective : Function.Injective InfiniteSimplex.toLp := fun _ _ h ↦
  InfiniteSimplex.ext h

@[ext]
theorem ext_coord {x y : InfiniteSimplex} (h : ∀ i, x.coord i = y.coord i) : x = y := by
  apply InfiniteSimplex.ext
  ext i
  exact h i

theorem coord_nonneg (x : InfiniteSimplex) (i : ℕ) : 0 ≤ x.coord i :=
  x.nonneg' i

theorem hasSum_coord (x : InfiniteSimplex) : HasSum x.coord ‖x.toLp‖ := by
  have h := lp.hasSum_norm_one x.toLp
  refine h.congr_fun fun i ↦ ?_
  rw [coord_def]
  exact (Real.norm_of_nonneg (x.nonneg' i)).symm

theorem summable_coord (x : InfiniteSimplex) : Summable x.coord :=
  x.hasSum_coord.summable

theorem tsum_coord_eq_norm (x : InfiniteSimplex) : ∑' i, x.coord i = ‖x.toLp‖ :=
  x.hasSum_coord.tsum_eq

theorem tsum_coord_le_one (x : InfiniteSimplex) : ∑' i, x.coord i ≤ 1 :=
  x.tsum_coord_eq_norm.symm ▸ x.norm_le_one'

theorem coord_le_one (x : InfiniteSimplex) (i : ℕ) : x.coord i ≤ 1 :=
  (x.summable_coord.le_tsum i fun j _ ↦ x.coord_nonneg j).trans x.tsum_coord_le_one

theorem sum_range_coord_le_one (x : InfiniteSimplex) (n : ℕ) :
    ∑ i ∈ range n, x.coord i ≤ 1 :=
  (x.summable_coord.sum_le_tsum (range n) fun j _ ↦ x.coord_nonneg j).trans x.tsum_coord_le_one

/-- Slack mass `1 - |x|_1 = 1 - ∑' i, x.coord i` on `InfiniteSimplex`. -/
def oneSubNorm (x : InfiniteSimplex) : ℝ := 1 - ∑' i, x.coord i

theorem oneSubNorm_def (x : InfiniteSimplex) : x.oneSubNorm = 1 - ∑' i, x.coord i := by
  simp only [oneSubNorm]

theorem oneSubNorm_nonneg (x : InfiniteSimplex) : 0 ≤ x.oneSubNorm :=
  sub_nonneg.2 x.tsum_coord_le_one

theorem oneSubNorm_le_one (x : InfiniteSimplex) : x.oneSubNorm ≤ 1 :=
  sub_le_self 1 (tsum_nonneg x.coord_nonneg)

end InfiniteSimplex

/-- Zero element `0 ∈ InfiniteSimplex`. -/
scoped instance instZeroInfiniteSimplex : Zero InfiniteSimplex where
  zero := ⟨0, fun _ ↦ le_rfl, by simp⟩

/-- Inhabited instance for `InfiniteSimplex`. -/
scoped instance instInhabitedInfiniteSimplex : Inhabited InfiniteSimplex := ⟨0⟩

namespace InfiniteSimplex

@[simp]
theorem toLp_zero : (0 : InfiniteSimplex).toLp = 0 := rfl

@[simp]
theorem coord_zero (i : ℕ) : (0 : InfiniteSimplex).coord i = 0 := by
  simp [coord]

end InfiniteSimplex

/-- `ℓ¹` metric space structure on `InfiniteSimplex`, induced from `lp (fun _ : ℕ ↦ ℝ) 1`. -/
scoped instance instMetricSpaceInfiniteSimplex : MetricSpace InfiniteSimplex :=
  MetricSpace.induced InfiniteSimplex.toLp InfiniteSimplex.toLp_injective inferInstance

namespace InfiniteSimplex

theorem dist_def (x y : InfiniteSimplex) : dist x y = ‖x.toLp - y.toLp‖ :=
  dist_eq_norm x.toLp y.toLp

theorem dist_eq_tsum (x y : InfiniteSimplex) :
    dist x y = ∑' i, |x.coord i - y.coord i| := by
  rw [dist_def]
  have h := lp.hasSum_norm_one (x.toLp - y.toLp)
  have h' : HasSum (fun i ↦ |x.coord i - y.coord i|) ‖x.toLp - y.toLp‖ := by
    refine h.congr_fun fun i ↦ ?_
    simp [Real.norm_eq_abs, coord_def]
  exact h'.tsum_eq.symm

theorem isInducing_toLp : Topology.IsInducing InfiniteSimplex.toLp := ⟨rfl⟩

end InfiniteSimplex

scoped instance instSecondCountableTopologyInfiniteSimplex :
    SecondCountableTopology InfiniteSimplex := by
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 1) :=
    lp.separableSpace (by norm_num)
  exact InfiniteSimplex.isInducing_toLp.secondCountableTopology

scoped instance instCompleteSpaceInfiniteSimplex : CompleteSpace InfiniteSimplex := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hiso : Isometry InfiniteSimplex.toLp := fun _ _ ↦ rfl
  have hca : CauchySeq (fun n ↦ (u n).toLp) := hiso.uniformContinuous.comp_cauchySeq hu
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hca
  have hv0 : ∀ i, 0 ≤ v i := fun i ↦ by
    have h0 : (0 : ℝ) ≤ lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 i v :=
      ge_of_tendsto ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 i).continuous.continuousAt.tendsto.comp hv)
        (Eventually.of_forall fun n ↦ by simpa [lp.evalCLM_apply] using (u n).nonneg' i)
    simpa [lp.evalCLM_apply] using h0
  have hv1 : ‖v‖ ≤ 1 :=
    le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hv)
      (Eventually.of_forall fun n ↦ (u n).norm_le_one')
  exact ⟨⟨v, hv0, hv1⟩, InfiniteSimplex.isInducing_toLp.tendsto_nhds_iff.2 hv⟩

/-- Borel measurable space structure on `InfiniteSimplex`. -/
scoped instance instMeasurableSpaceInfiniteSimplex : MeasurableSpace InfiniteSimplex :=
  borel InfiniteSimplex

scoped instance instBorelSpaceInfiniteSimplex : BorelSpace InfiniteSimplex := ⟨rfl⟩

namespace InfiniteSimplex

@[fun_prop]
theorem continuous_toLp : Continuous InfiniteSimplex.toLp :=
  isInducing_toLp.continuous

@[fun_prop]
theorem continuous_coord (i : ℕ) : Continuous fun x : InfiniteSimplex ↦ x.coord i := by
  change Continuous fun x : InfiniteSimplex ↦ lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 i x.toLp
  exact (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 i).continuous.comp continuous_toLp

@[fun_prop]
theorem measurable_coord (i : ℕ) : Measurable fun x : InfiniteSimplex ↦ x.coord i :=
  (continuous_coord i).measurable

@[fun_prop]
theorem continuous_tsum_coord : Continuous fun x : InfiniteSimplex ↦ ∑' i, x.coord i := by
  simp_rw [tsum_coord_eq_norm]
  exact continuous_norm.comp continuous_toLp

@[fun_prop]
theorem continuous_oneSubNorm : Continuous oneSubNorm := by
  rw [show oneSubNorm = fun x ↦ 1 - ∑' i, x.coord i from rfl]
  exact continuous_const.sub continuous_tsum_coord

@[fun_prop]
theorem measurable_oneSubNorm : Measurable oneSubNorm :=
  continuous_oneSubNorm.measurable

/-- Open interior of `InfiniteSimplex`, where all coordinates and the slack mass are strictly
positive. -/
def openInfiniteSimplex : Set InfiniteSimplex :=
  {x | (∀ i, 0 < x.coord i) ∧ ∑' i, x.coord i < 1}

@[simp]
theorem mem_openInfiniteSimplex_iff {x : InfiniteSimplex} :
    x ∈ openInfiniteSimplex ↔ (∀ i, 0 < x.coord i) ∧ ∑' i, x.coord i < 1 := Iff.rfl

theorem measurableSet_openInfiniteSimplex : MeasurableSet openInfiniteSimplex := by
  have h1 : MeasurableSet {x : InfiniteSimplex | ∀ i, 0 < x.coord i} := by
    simpa only [Set.ofPred_forall] using MeasurableSet.iInter fun i ↦
      measurableSet_lt measurable_const (measurable_coord i)
  have h2 : MeasurableSet {x : InfiniteSimplex | ∑' i, x.coord i < 1} :=
    measurableSet_lt continuous_tsum_coord.measurable measurable_const
  exact h1.inter h2

/-- Construct an element of `InfiniteSimplex` from a nonnegative sequence with uniformly
bounded partial sums `∑ i ∈ range n, f i ≤ 1`. -/
def mkOfSumRangeLe (f : ℕ → ℝ) (hf0 : ∀ i, 0 ≤ f i)
    (hsum : ∀ n, ∑ i ∈ range n, f i ≤ 1) : InfiniteSimplex :=
  have hmem : Memℓp f 1 := by
    refine memℓp_gen' (C := 1) fun s ↦ ?_
    calc ∑ i ∈ s, ‖f i‖ ^ (1 : ℝ≥0∞).toReal
        = ∑ i ∈ s, f i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Real.norm_of_nonneg (hf0 i)]
      _ ≤ ∑ i ∈ range (s.sup id + 1), f i :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun i hi ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)))
            (fun i _ _ ↦ hf0 i)
      _ ≤ 1 := hsum _
  ⟨⟨f, hmem⟩, hf0, by
    have hs : Summable fun i ↦ ‖f i‖ := by
      simpa only [ENNReal.toReal_one, Real.rpow_one] using hmem.summable (p := 1) (by simp)
    refine (lp.norm_le_tsum_norm ⟨f, hmem⟩ hs).trans ?_
    have hsf : Summable f := hs.congr fun i ↦ Real.norm_of_nonneg (hf0 i)
    calc ∑' i, ‖(⟨f, hmem⟩ : lp (fun _ : ℕ ↦ ℝ) 1) i‖
        = ∑' i, f i := tsum_congr fun i ↦ Real.norm_of_nonneg (hf0 i)
      _ ≤ 1 := hsf.tsum_le_of_sum_range_le hsum⟩

@[simp]
theorem coord_mkOfSumRangeLe (f : ℕ → ℝ) (hf0 : ∀ i, 0 ≤ f i)
    (hsum : ∀ n, ∑ i ∈ range n, f i ≤ 1) (i : ℕ) :
    (mkOfSumRangeLe f hf0 hsum).coord i = f i := by
  simp only [mkOfSumRangeLe, coord_mk]

/-- Construct an element of `InfiniteSimplex` from `HasSum f S` with `∀ i, 0 ≤ f i` and `S ≤ 1`.
-/
def mkOfHasSum {f : ℕ → ℝ} {S : ℝ} (hf0 : ∀ i, 0 ≤ f i) (hhas : HasSum f S) (hS : S ≤ 1) :
    InfiniteSimplex :=
  mkOfSumRangeLe f hf0 fun n ↦
    (hhas.summable.sum_le_tsum (range n) fun i _ ↦ hf0 i).trans (hhas.tsum_eq.symm ▸ hS)

@[simp]
theorem coord_mkOfHasSum {f : ℕ → ℝ} {S : ℝ} (hf0 : ∀ i, 0 ≤ f i) (hhas : HasSum f S)
    (hS : S ≤ 1) (i : ℕ) : (mkOfHasSum hf0 hhas hS).coord i = f i := by
  simp only [mkOfHasSum, coord_mkOfSumRangeLe]

private def clipTerm (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  min (max (x i) 0) (max (1 - ∑ k ∈ range i, max (x k) 0) 0)

private theorem clipTerm_nonneg (x : ℕ → ℝ) (i : ℕ) : 0 ≤ clipTerm x i :=
  le_min (le_max_right _ _) (le_max_right _ _)

private theorem sum_range_clipTerm (x : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, clipTerm x i = min 1 (∑ i ∈ range n, max (x i) 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    dsimp only [clipTerm]
    rcases le_total (∑ k ∈ range n, max (x k) 0) 1 with hn | hn
    · rw [min_eq_right hn, max_eq_left (sub_nonneg.2 hn)]
      rcases le_total (max (x n) 0) (1 - ∑ k ∈ range n, max (x k) 0) with hx | hx
      · rw [min_eq_left hx, min_eq_right (by linarith)]
      · rw [min_eq_right hx, min_eq_left (by linarith)]
        ring
    · rw [min_eq_left hn, max_eq_right (sub_nonpos.2 hn),
        min_eq_right (le_max_right (x n) 0), add_zero,
        min_eq_left (hn.trans (le_add_of_nonneg_right (le_max_right _ _)))]

private theorem clipTerm_eq_self {x : ℕ → ℝ} (hx0 : ∀ i, 0 ≤ x i)
    (hx1 : ∀ n, ∑ i ∈ range n, x i ≤ 1) (i : ℕ) : clipTerm x i = x i := by
  have hsum_range : ∑ k ∈ range (i + 1), x k ≤ 1 := hx1 (i + 1)
  rw [Finset.sum_range_succ] at hsum_range
  have hpref : ∑ k ∈ range i, max (x k) 0 = ∑ k ∈ range i, x k :=
    Finset.sum_congr rfl fun k _ ↦ max_eq_left (hx0 k)
  rw [clipTerm, max_eq_left (hx0 i), hpref]
  have hle : x i ≤ 1 - ∑ k ∈ range i, x k := by linarith
  have hnn : 0 ≤ 1 - ∑ k ∈ range i, x k := (hx0 i).trans hle
  rw [max_eq_left hnn, min_eq_left hle]

/-- Canonical measurable retraction from `ℕ → ℝ` onto `InfiniteSimplex`, equal to the identity
whenever `(∀ i, 0 ≤ x i) ∧ ∀ n, ∑ i ∈ range n, x i ≤ 1`. -/
def clipSeq (x : ℕ → ℝ) : InfiniteSimplex :=
  mkOfSumRangeLe (clipTerm x) (clipTerm_nonneg x) fun n ↦
    (sum_range_clipTerm x n).symm ▸ min_le_left 1 _

theorem coord_clipSeq (x : ℕ → ℝ) (i : ℕ) :
    (clipSeq x).coord i = min (max (x i) 0) (max (1 - ∑ k ∈ range i, max (x k) 0) 0) := by
  simp only [clipSeq, coord_mkOfSumRangeLe, clipTerm]

theorem coord_clipSeq_of_bounds {x : ℕ → ℝ} (hx0 : ∀ i, 0 ≤ x i)
    (hx1 : ∀ n, ∑ i ∈ range n, x i ≤ 1) (i : ℕ) : (clipSeq x).coord i = x i := by
  simp only [clipSeq, coord_mkOfSumRangeLe]
  exact clipTerm_eq_self hx0 hx1 i

/-- Truncate a point of `InfiniteSimplex` to its first `m` coordinates. -/
def truncCoord (m : ℕ) (x : InfiniteSimplex) : Fin m → ℝ := fun i ↦ x.coord i.1

@[simp]
theorem truncCoord_apply (m : ℕ) (x : InfiniteSimplex) (i : Fin m) :
    truncCoord m x i = x.coord i.1 := by
  simp only [truncCoord]

@[fun_prop]
theorem continuous_truncCoord (m : ℕ) : Continuous (truncCoord m) :=
  continuous_pi fun i ↦ continuous_coord i.1

@[fun_prop]
theorem measurable_truncCoord (m : ℕ) : Measurable (truncCoord m) :=
  (continuous_truncCoord m).measurable

theorem truncCoord_mem_finiteSimplex (m : ℕ) (x : InfiniteSimplex) :
    truncCoord m x ∈ finiteSimplex m := by
  rw [mem_finiteSimplex_iff]
  refine ⟨fun i ↦ x.coord_nonneg i.1, ?_⟩
  rw [show (∑ i, truncCoord m x i) = ∑ i : Fin m, x.coord i.1 from rfl,
    Fin.sum_univ_eq_sum_range (fun i ↦ x.coord i)]
  exact x.sum_range_coord_le_one m

/-- Embed a finite-dimensional vector `x : Fin m → ℝ` into `InfiniteSimplex` by zero-padding
and clipping so the map is globally continuous and agrees with zero-padding on `Δ^{(m)}`. -/
def padZero (m : ℕ) (x : Fin m → ℝ) : InfiniteSimplex :=
  clipSeq (fun i ↦ if h : i < m then x ⟨i, h⟩ else 0)

theorem coord_padZero_of_ge (m : ℕ) (x : Fin m → ℝ) {i : ℕ} (hi : m ≤ i) :
    (padZero m x).coord i = 0 := by
  rw [padZero, coord_clipSeq, dite_eq_right (not_lt.2 hi), max_self,
    min_eq_left (le_max_right _ _)]

theorem coord_padZero_of_mem {m : ℕ} {x : Fin m → ℝ} (hx : x ∈ finiteSimplex m) (i : ℕ) :
    (padZero m x).coord i = if h : i < m then x ⟨i, h⟩ else 0 := by
  rw [mem_finiteSimplex_iff] at hx
  rw [padZero]
  refine coord_clipSeq_of_bounds (fun j ↦ ?_) (fun n ↦ ?_) i
  · split_ifs with hj
    · exact hx.1 ⟨j, hj⟩
    · exact le_rfl
  · calc ∑ j ∈ range n, (if h : j < m then x ⟨j, h⟩ else 0)
        = ∑ j ∈ (range n).filter (· < m), (if h : j < m then x ⟨j, h⟩ else 0) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> rfl
      _ ≤ ∑ j ∈ range m, (if h : j < m then x ⟨j, h⟩ else 0) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun j _ _ ↦ ?_)
          · exact Finset.mem_range.2 (Finset.mem_filter.1 hj).2
          · split_ifs with h <;> [exact hx.1 ⟨j, h⟩; exact le_rfl]
      _ = ∑ j : Fin m, x j := by
          rw [← Fin.sum_univ_eq_sum_range (fun j ↦ if h : j < m then x ⟨j, h⟩ else 0)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [dite_eq_left j.2]
      _ ≤ 1 := hx.2

@[simp]
theorem truncCoord_padZero_of_mem {m : ℕ} {x : Fin m → ℝ} (hx : x ∈ finiteSimplex m) :
    truncCoord m (padZero m x) = x := by
  ext i
  rw [truncCoord_apply, coord_padZero_of_mem hx, dite_eq_left i.2]

@[fun_prop]
theorem continuous_padZero (m : ℕ) : Continuous (padZero m) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  let g : ℕ → (Fin m → ℝ) → ℝ := fun i z ↦ (padZero m z).coord i
  have hg_cont (i : ℕ) : Continuous (g i) := by
    simp only [g, padZero, coord_clipSeq]
    have hstep (k : ℕ) : Continuous fun z : Fin m → ℝ ↦
        if h : k < m then z ⟨k, h⟩ else 0 := by
      by_cases hk : k < m
      · simpa only [dite_eq_left hk] using continuous_apply (⟨k, hk⟩ : Fin m)
      · simpa only [dite_eq_right hk] using continuous_const
    refine Continuous.min ((hstep i).max continuous_const) ?_
    have hmax (k : ℕ) : Continuous fun z : Fin m → ℝ ↦
        max (if h : k < m then z ⟨k, h⟩ else 0) 0 :=
      (hstep k).max continuous_const
    have hsum_cont : Continuous fun z : Fin m → ℝ ↦
        ∑ k ∈ range i, max (if h : k < m then z ⟨k, h⟩ else 0) 0 := by fun_prop
    exact (continuous_const.sub hsum_cont).max continuous_const
  have hfin : Continuous fun z : Fin m → ℝ ↦ ∑ i ∈ range m, |g i z - g i x| := by
    have hterm (i : ℕ) : Continuous fun z : Fin m → ℝ ↦ |g i z - g i x| :=
      ((hg_cont i).sub continuous_const).abs
    fun_prop
  have h0 : (∑ i ∈ range m, |g i x - g i x|) = 0 := by simp
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hfin.continuousAt ε hε
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have hdist : dist (padZero m y) (padZero m x) = ∑ i ∈ range m, |g i y - g i x| := by
    rw [dist_eq_tsum]
    refine tsum_eq_sum fun i hi ↦ ?_
    have him : m ≤ i := by simpa [Finset.mem_range] using hi
    simp only [coord_padZero_of_ge m y him, coord_padZero_of_ge m x him, sub_self, abs_zero]
  rw [hdist]
  have hnn : 0 ≤ ∑ i ∈ range m, |g i y - g i x| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  simpa only [Real.dist_eq, h0, sub_zero, abs_of_nonneg hnn] using hball hy

@[fun_prop]
theorem measurable_padZero (m : ℕ) : Measurable (padZero m) :=
  (continuous_padZero m).measurable

/-- Finite-dimensional tail lumping map on `InfiniteSimplex`: for `m = 0`, maps to `0`; for
`m = k + 1`, keeps coordinates `0, ..., k - 1`, sets coordinate `k` to `∑' r, x.coord (k + r)`,
and sets coordinates `> k` to `0`. -/
def lumpTail (m : ℕ) (x : InfiniteSimplex) : InfiniteSimplex :=
  match m with
  | 0 => 0
  | k + 1 =>
    let f : ℕ → ℝ := fun i ↦
      if i < k then x.coord i else if i = k then ∑' r, x.coord (k + r) else 0
    have hf0 : ∀ i, 0 ≤ f i := fun i ↦ by
      dsimp only [f]
      split_ifs
      · exact x.coord_nonneg i
      · exact tsum_nonneg fun r ↦ x.coord_nonneg _
      · exact le_rfl
    have hsum : HasSum f (∑' i, x.coord i) := by
      have hfin : ∑ i ∈ range (k + 1), f i = ∑' i, x.coord i := by
        rw [Finset.sum_range_succ]
        have hpref : ∑ i ∈ range k, f i = ∑ i ∈ range k, x.coord i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp [f, Finset.mem_range.1 hi]
        have hlast : f k = ∑' r, x.coord (k + r) := by simp [f]
        rw [hpref, hlast]
        simp_rw [add_comm k]
        exact x.summable_coord.sum_add_tsum_nat_add k
      rw [← hfin]
      refine hasSum_sum_of_ne_finset_zero fun i hi ↦ ?_
      have hge : k + 1 ≤ i := by simpa [Finset.mem_range] using hi
      dsimp only [f]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    mkOfHasSum hf0 hsum x.tsum_coord_le_one

@[simp]
theorem lumpTail_zero (x : InfiniteSimplex) : lumpTail 0 x = 0 := by
  simp only [lumpTail]

theorem coord_lumpTail_succ (k : ℕ) (x : InfiniteSimplex) (i : ℕ) :
    (lumpTail (k + 1) x).coord i =
      if i < k then x.coord i else if i = k then ∑' r, x.coord (k + r) else 0 := by
  simp only [lumpTail, coord_mkOfHasSum]

theorem oneSubNorm_lumpTail (m : ℕ) (x : InfiniteSimplex) (hm : 0 < m) :
    (lumpTail m x).oneSubNorm = x.oneSubNorm := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [oneSubNorm_def, oneSubNorm_def]
  congr 1
  have hsum : ∑' i, (lumpTail (k + 1) x).coord i =
      ∑ i ∈ range (k + 1), (lumpTail (k + 1) x).coord i :=
    tsum_eq_sum fun i hi ↦ by
      have hge : k + 1 ≤ i := by simpa [Finset.mem_range] using hi
      rw [coord_lumpTail_succ, ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [hsum, Finset.sum_range_succ]
  have hpref : ∑ i ∈ range k, (lumpTail (k + 1) x).coord i = ∑ i ∈ range k, x.coord i :=
    Finset.sum_congr rfl fun i hi ↦ by simp [coord_lumpTail_succ, Finset.mem_range.1 hi]
  rw [hpref, coord_lumpTail_succ, ite_eq_right (lt_irrefl k), ite_eq_left rfl]
  simp_rw [add_comm k]
  exact x.summable_coord.sum_add_tsum_nat_add k

theorem lipschitzWith_lumpTail (m : ℕ) : LipschitzWith 1 (lumpTail m) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul]
  rcases m with _ | k
  · simp [lumpTail_zero]
  · rw [dist_eq_tsum, dist_eq_tsum]
    have htsum : ∑' i, |(lumpTail (k + 1) x).coord i - (lumpTail (k + 1) y).coord i| =
        (∑ i ∈ range k, |x.coord i - y.coord i|) +
          |∑' r, x.coord (k + r) - ∑' r, y.coord (k + r)| := by
      rw [tsum_eq_sum (s := range (k + 1)) (fun i hi ↦ by
        have hge : k + 1 ≤ i := by simpa [Finset.mem_range] using hi
        rw [coord_lumpTail_succ, coord_lumpTail_succ, ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          sub_self, abs_zero]), Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [coord_lumpTail_succ, Finset.mem_range.1 hi]
      · simp [coord_lumpTail_succ]
    have hx_tail : Summable fun r ↦ x.coord (k + r) :=
      x.summable_coord.comp_injective (add_right_injective k)
    have hy_tail : Summable fun r ↦ y.coord (k + r) :=
      y.summable_coord.comp_injective (add_right_injective k)
    have hdiff_tail : Summable fun r ↦ x.coord (k + r) - y.coord (k + r) :=
      hx_tail.sub hy_tail
    have htail_le : |∑' r, x.coord (k + r) - ∑' r, y.coord (k + r)| ≤
        ∑' r, |x.coord (k + r) - y.coord (k + r)| := by
      rw [← hx_tail.tsum_sub hy_tail]
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hdiff_tail.norm
    have hsum_abs : Summable fun i ↦ |x.coord i - y.coord i| :=
      (x.summable_coord.sub y.summable_coord).abs
    have hsplit : ∑' i, |x.coord i - y.coord i| =
        (∑ i ∈ range k, |x.coord i - y.coord i|) +
          ∑' r, |x.coord (k + r) - y.coord (k + r)| := by
      simpa only [add_comm k] using (hsum_abs.sum_add_tsum_nat_add k).symm
    linarith [htsum, htail_le, hsplit]

@[fun_prop]
theorem continuous_lumpTail (m : ℕ) : Continuous (lumpTail m) :=
  (lipschitzWith_lumpTail m).continuous

@[fun_prop]
theorem measurable_lumpTail (m : ℕ) : Measurable (lumpTail m) :=
  (continuous_lumpTail m).measurable

theorem lumpTail_dist_le (k : ℕ) (x : InfiniteSimplex) :
    dist (lumpTail (k + 1) x) x ≤ 2 * ∑' r, x.coord (k + r) := by
  rw [dist_eq_tsum]
  have hx_tail : Summable fun r ↦ x.coord (k + r) :=
    x.summable_coord.comp_injective (add_right_injective k)
  have hsum_tail : Summable fun r ↦ |(lumpTail (k + 1) x).coord (k + r) - x.coord (k + r)| :=
    (((lumpTail (k + 1) x).summable_coord.comp_injective (add_right_injective k)).sub
      hx_tail).abs
  have hsum_all : Summable fun i ↦ |(lumpTail (k + 1) x).coord i - x.coord i| :=
    ((lumpTail (k + 1) x).summable_coord.sub x.summable_coord).abs
  have hpref : ∑ i ∈ range k, |(lumpTail (k + 1) x).coord i - x.coord i| = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp [coord_lumpTail_succ, Finset.mem_range.1 hi]
  have hk0 : |(lumpTail (k + 1) x).coord (k + 0) - x.coord (k + 0)| ≤
      ∑' r, x.coord (k + r) := by
    rw [add_zero, coord_lumpTail_succ, ite_eq_right (lt_irrefl k), ite_eq_left rfl,
      hx_tail.tsum_eq_zero_add, add_zero, add_sub_cancel_left,
      abs_of_nonneg (tsum_nonneg fun _ ↦ x.coord_nonneg _)]
    exact le_add_of_nonneg_left (x.coord_nonneg k)
  have hrest : ∑' r, |(lumpTail (k + 1) x).coord (k + (r + 1)) - x.coord (k + (r + 1))| ≤
      ∑' r, x.coord (k + r) := by
    have hsucc : (fun r ↦ |(lumpTail (k + 1) x).coord (k + (r + 1)) - x.coord (k + (r + 1))|) =
        fun r ↦ x.coord (k + (r + 1)) := by
      funext r
      rw [coord_lumpTail_succ, ite_eq_right (by omega), ite_eq_right (by omega), zero_sub, abs_neg,
        abs_of_nonneg (x.coord_nonneg _)]
    rw [hsucc]
    calc ∑' r, x.coord (k + (r + 1))
        ≤ x.coord (k + 0) + ∑' r, x.coord (k + (r + 1)) :=
          le_add_of_nonneg_left (x.coord_nonneg _)
      _ = ∑' r, x.coord (k + r) := by
          simpa only [add_zero] using hx_tail.tsum_eq_zero_add.symm
  calc ∑' i, |(lumpTail (k + 1) x).coord i - x.coord i|
      = ∑ i ∈ range k, |(lumpTail (k + 1) x).coord i - x.coord i| +
          ∑' r, |(lumpTail (k + 1) x).coord (r + k) - x.coord (r + k)| :=
        (hsum_all.sum_add_tsum_nat_add k).symm
    _ = ∑' r, |(lumpTail (k + 1) x).coord (k + r) - x.coord (k + r)| := by
        rw [hpref, zero_add]
        simp_rw [add_comm _ k]
    _ = |(lumpTail (k + 1) x).coord (k + 0) - x.coord (k + 0)| +
          ∑' r, |(lumpTail (k + 1) x).coord (k + (r + 1)) - x.coord (k + (r + 1))| :=
        hsum_tail.tsum_eq_zero_add
    _ ≤ ∑' r, x.coord (k + r) + ∑' r, x.coord (k + r) := add_le_add hk0 hrest
    _ = 2 * ∑' r, x.coord (k + r) := (two_mul _).symm

theorem tendsto_lumpTail (x : InfiniteSimplex) :
    Tendsto (fun m ↦ lumpTail m x) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsum : Tendsto (fun k ↦ ∑ i ∈ range k, x.coord i) atTop (𝓝 (∑' i, x.coord i)) :=
    (hasSum_iff_tendsto_nat_of_nonneg x.coord_nonneg _).1 x.summable_coord.hasSum
  have htail_eq (k : ℕ) : ∑' r, x.coord (k + r) = (∑' i, x.coord i) - ∑ i ∈ range k, x.coord i := by
    have hadd := x.summable_coord.sum_add_tsum_nat_add k
    simp_rw [add_comm _ k] at hadd
    linarith
  have htend : Tendsto (fun k ↦ ∑' r, x.coord (k + r)) atTop (𝓝 0) := by
    simp_rw [htail_eq]
    simpa only [sub_self] using (tendsto_const_nhds (x := ∑' i, x.coord i)).sub hsum
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 htend (ε / 2) (half_pos hε)
  refine ⟨K + 1, fun m hm ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hkK : K ≤ k := Nat.succ_le_succ_iff.1 hm
  have hlt : ∑' r, x.coord (k + r) < ε / 2 := by
    have hd := hK k hkK
    simpa only [Real.dist_eq, sub_zero,
      abs_of_nonneg (tsum_nonneg fun _ ↦ x.coord_nonneg _)] using hd
  exact (lumpTail_dist_le k x).trans_lt (by linarith)

private theorem mem_closedBall_iff_forall_sum_range {c y : InfiniteSimplex} {r : ℝ} :
    y ∈ Metric.closedBall c r ↔ ∀ n, ∑ i ∈ range n, |y.coord i - c.coord i| ≤ r := by
  rw [Metric.mem_closedBall, dist_eq_tsum]
  have hs : Summable fun i ↦ |y.coord i - c.coord i| :=
    (y.summable_coord.sub c.summable_coord).abs
  constructor
  · intro h n
    exact (hs.sum_le_tsum (range n) fun _ _ ↦ abs_nonneg _).trans h
  · intro h
    exact hs.tsum_le_of_sum_range_le h

private theorem open_eq_biUnion_closedBall (U : Set InfiniteSimplex) (hU : IsOpen U) :
    ∃ s : Set InfiniteSimplex, s.Countable ∧
      ∃ A : Set (s × ℚ),
        U = ⋃ p ∈ A, Metric.closedBall p.1.1 (p.2 : ℝ) ∧
        ∀ p ∈ A, (0 : ℝ) < p.2 := by
  obtain ⟨s, hs_cnt, hs_dense⟩ := TopologicalSpace.exists_countable_dense InfiniteSimplex
  let A : Set (s × ℚ) := {p | 0 < (p.2 : ℝ) ∧ Metric.closedBall p.1.1 (p.2 : ℝ) ⊆ U}
  refine ⟨s, hs_cnt, A, ?_, fun _ hp ↦ hp.1⟩
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · intro hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
    obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn (half_pos hε)
    have hx_cl : x ∈ closure s := hs_dense.closure_eq ▸ Set.mem_univ x
    obtain ⟨d, hd, hdx⟩ := Metric.mem_closure_iff.1 hx_cl (q : ℝ) hq0
    refine ⟨(⟨d, hd⟩, q), ⟨hq0, fun y hy ↦ hball ?_⟩, ?_⟩
    · rw [Metric.mem_ball]
      have hyd : dist y d ≤ q := Metric.mem_closedBall.1 hy
      linarith [dist_triangle y d x, dist_comm x d]
    · rw [Metric.mem_closedBall]
      dsimp only
      exact hdx.le
  · rintro ⟨p, hp, hxp⟩
    exact hp.2 hxp

/-- Measurability into `InfiniteSimplex` is equivalent to measurability of every coordinate. -/
theorem measurable_iff_forall_coord {Ω : Type*} [MeasurableSpace Ω] (φ : Ω → InfiniteSimplex) :
    Measurable φ ↔ ∀ i, Measurable fun ω ↦ (φ ω).coord i := by
  refine ⟨fun h i ↦ (measurable_coord i).comp h, fun h ↦ ?_⟩
  change @Measurable Ω InfiniteSimplex _
    (MeasurableSpace.generateFrom {U : Set InfiniteSimplex | IsOpen U}) φ
  refine measurable_generateFrom fun U hU ↦ ?_
  obtain ⟨s, hs_cnt, A, rfl, _⟩ := open_eq_biUnion_closedBall U hU
  have : Countable s := hs_cnt.to_subtype
  have hA_cnt : A.Countable := Set.to_countable A
  rw [Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion hA_cnt fun p _ ↦ ?_
  have hpre : φ ⁻¹' Metric.closedBall p.1.1 (p.2 : ℝ) =
      ⋂ n : ℕ, {ω | ∑ i ∈ range n, |(φ ω).coord i - p.1.1.coord i| ≤ (p.2 : ℝ)} := by
    ext ω
    simp only [Set.mem_preimage, mem_closedBall_iff_forall_sum_range, Set.mem_iInter,
      Set.mem_ofPred_eq]
  rw [hpre]
  refine MeasurableSet.iInter fun n ↦ measurableSet_le ?_ measurable_const
  exact Finset.measurable_sum _ fun i _ ↦
    continuous_abs.measurable.comp ((h i).sub measurable_const)

/-- Two finite measures on `InfiniteSimplex` with identical finite-prefix marginals are equal. -/
theorem ext_measure_of_map_truncCoord {μ ν : Measure InfiniteSimplex}
    [IsFiniteMeasure μ]
    (h : ∀ m : ℕ, μ.map (truncCoord m) = ν.map (truncCoord m)) : μ = ν := by
  let C : Set (Set InfiniteSimplex) :=
    {E | ∃ m : ℕ, ∃ S : Set (Fin m → ℝ), MeasurableSet S ∧ E = truncCoord m ⁻¹' S}
  have hC_pi : IsPiSystem C := by
    rintro E₁ ⟨m₁, S₁, hS₁, rfl⟩ E₂ ⟨m₂, S₂, hS₂, rfl⟩ _
    let m := max m₁ m₂
    let π₁ : (Fin m → ℝ) → (Fin m₁ → ℝ) := fun z i ↦ z (Fin.castLE (le_max_left m₁ m₂) i)
    let π₂ : (Fin m → ℝ) → (Fin m₂ → ℝ) := fun z j ↦ z (Fin.castLE (le_max_right m₁ m₂) j)
    have hm₁ : Measurable π₁ := Measurable.of_eval fun i ↦ measurable_pi_apply _
    have hm₂ : Measurable π₂ := Measurable.of_eval fun j ↦ measurable_pi_apply _
    refine ⟨m, (π₁ ⁻¹' S₁) ∩ (π₂ ⁻¹' S₂), (hS₁.preimage hm₁).inter (hS₂.preimage hm₂), ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, truncCoord_apply, π₁, π₂]
    rfl
  have hgen : (inferInstance : MeasurableSpace InfiniteSimplex) =
      MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ ?_
    · change borel InfiniteSimplex ≤ MeasurableSpace.generateFrom C
      refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
      obtain ⟨s, hs_cnt, A, rfl, _⟩ := open_eq_biUnion_closedBall U hU
      have : Countable s := hs_cnt.to_subtype
      refine MeasurableSet.biUnion (Set.to_countable A) fun p _ ↦ ?_
      have hcb : Metric.closedBall p.1.1 (p.2 : ℝ) =
          ⋂ n : ℕ, truncCoord n ⁻¹'
            {z : Fin n → ℝ | ∑ i : Fin n, |z i - p.1.1.coord i.1| ≤ p.2} := by
        ext y
        simp only [mem_closedBall_iff_forall_sum_range, Set.mem_iInter, Set.mem_preimage,
          Set.mem_ofPred_eq, truncCoord_apply]
        refine forall_congr' fun n ↦ ?_
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ |y.coord i - p.1.1.coord i|)]
      rw [hcb]
      refine MeasurableSet.iInter fun n ↦ MeasurableSpace.measurableSet_generateFrom ?_
      refine ⟨n, {z : Fin n → ℝ | ∑ i : Fin n, |z i - p.1.1.coord i.1| ≤ p.2}, ?_, rfl⟩
      refine measurableSet_le (Finset.measurable_sum _ fun i _ ↦ ?_) measurable_const
      exact continuous_abs.measurable.comp ((measurable_pi_apply i).sub measurable_const)
    · refine MeasurableSpace.generateFrom_le ?_
      rintro E ⟨m, S, hS, rfl⟩
      exact hS.preimage (measurable_truncCoord m)
  refine Measure.ext_of_generateFrom_of_iUnion C (fun _ ↦ Set.univ) hgen hC_pi
    (Set.iUnion_const Set.univ)
    (fun _ ↦ ⟨0, Set.univ, MeasurableSet.univ, rfl⟩)
    (fun _ ↦ measure_ne_top μ _) ?_
  rintro E ⟨m, S, hS, rfl⟩
  rw [← Measure.map_apply (measurable_truncCoord m) hS, h m,
    Measure.map_apply (measurable_truncCoord m) hS]

end InfiniteSimplex

end Papers.arxiv_1810_09359
