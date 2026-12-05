module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaohui Yang, Cunhua Pan, Mohammad
   Shikh-Bahaei, Wei Xu, Ming Chen, Maged Elkashlan, Arumugam Nallanathan, "Joint Altitude,
   Beamwidth, Location and Bandwidth Optimization for UAV-Enabled Communications",
   arXiv:1806.02221 (v1), https://arxiv.org/abs/1806.02221. Original paper copyright (c) 2018
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1806_02221.SystemModel
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Optimal Location Planning Subproblem for UAV-Enabled Communications

This module formalizes Section III.B (*Optimal Location Planning*, Problem (19)) of
Yang et al., *Joint Altitude, Beamwidth, Location and Bandwidth Optimization for UAV-Enabled
Communications* (`arXiv:1806.02221v1`). For fixed UAV altitude $H$, half-beamwidth $\Theta$, and
terminal bandwidth allocation $\mathbf{w}$, optimizing the horizontal UAV placement
$\mathbf{y} \in \mathbb{R}^2$ reduces to a convex optimization problem whose feasible region is
compact and whose objective attains a global minimum whenever the subproblem is feasible.

## Main declarations

- `Papers.arxiv_1806_02221.UavSystem.subproblem2Coeff`: positive terminal weight coefficient
  $C_k = a w_k (2^{R_k / w_k} - 1) \Theta^2$.
- `Papers.arxiv_1806_02221.UavSystem.subproblem2EnergyBound`: transformed slant-distance energy
  bound $\bar{E}_k = (P_k / C_k)^{2 / \alpha}$.
- `Papers.arxiv_1806_02221.UavSystem.subproblem2Obj`: location-planning objective
  $\sum_{k=1}^K C_k (\|\mathbf{y} - \mathbf{x}_k\|^2 + H^2)^{\alpha / 2}$, shown equal to
  `UavSystem.sumPower`.
- `Papers.arxiv_1806_02221.UavSystem.subproblem2FeasibleSet`: feasible horizontal location set
  for Problem (19), proven equivalent to the joint feasibility conditions of Problem (5)
  when $(H, \Theta, \mathbf{w})$ satisfies the altitude, beamwidth, and bandwidth constraints.
- `Papers.arxiv_1806_02221.UavSystem.convexOn_subproblem2Obj`: convexity of the location-planning
  objective via scalar composition of convex and monotone functions.
- `Papers.arxiv_1806_02221.UavSystem.convex_subproblem2FeasibleSet`: convexity of the feasible
  location region.
- `Papers.arxiv_1806_02221.UavSystem.isCompact_subproblem2FeasibleSet`: compactness of the
  feasible location region in $\mathbb{R}^2$.
- `Papers.arxiv_1806_02221.UavSystem.exists_isMinOn_subproblem2`: global minimizer attainment
  on any nonempty feasible location set.

## Source correspondence

- `UavSystem.subproblem2Coeff`, `UavSystem.subproblem2EnergyBound`, `UavSystem.subproblem2Obj`,
  `UavSystem.subproblem2FeasibleSet`: Section III.B, Problem (19).
- `UavSystem.convexOn_norm_sq_sub`, `UavSystem.convexOn_add_sq_rpow`,
  `UavSystem.monotoneOn_add_sq_rpow`, `UavSystem.convexOn_dist_sq_add_rpow`,
  `UavSystem.convexOn_subproblem2Obj`, `UavSystem.convex_subproblem2FeasibleSet`: Section III.B,
  convexity analysis of Problem (19).
-/

public section

namespace Papers.arxiv_1806_02221

namespace UavSystem

variable {K : ℕ} (sys : UavSystem K)

/-- Weight coefficient `C_k = a w_k (2^{R_k / w_k} - 1) \Theta^2` appearing in the location
planning subproblem (19) for fixed `(H, \Theta, w)`. -/
noncomputable def subproblem2Coeff (Θ : ℝ) (w : Fin K → ℝ) (k : Fin K) : ℝ :=
  sys.normNoiseFactor * w k * ((2 : ℝ) ^ (sys.rateDemand k / w k) - 1) * Θ ^ 2

theorem subproblem2Coeff_def (Θ : ℝ) (w : Fin K → ℝ) (k : Fin K) :
    sys.subproblem2Coeff Θ w k =
      sys.normNoiseFactor * w k * ((2 : ℝ) ^ (sys.rateDemand k / w k) - 1) * Θ ^ 2 := by
  unfold subproblem2Coeff
  rfl

theorem subproblem2Coeff_pos {Θ : ℝ} (hΘ : 0 < Θ) {w : Fin K → ℝ} {k : Fin K} (hw : 0 < w k) :
    0 < sys.subproblem2Coeff Θ w k := by
  rw [subproblem2Coeff_def]
  have ha : 0 < sys.normNoiseFactor := sys.normNoiseFactor_pos
  have hpow : 1 < (2 : ℝ) ^ (sys.rateDemand k / w k) :=
    Real.one_lt_rpow one_lt_two (div_pos (sys.hR k) hw)
  have hsub : 0 < (2 : ℝ) ^ (sys.rateDemand k / w k) - 1 := sub_pos.mpr hpow
  positivity

/-- Transformed slant-range upper bound `\bar{E}_k = (P_k / C_k)^{2 / \alpha}` in
Problem (19). -/
noncomputable def subproblem2EnergyBound (Θ : ℝ) (w : Fin K → ℝ) (k : Fin K) : ℝ :=
  (sys.maxPower k / sys.subproblem2Coeff Θ w k) ^ ((2 : ℝ) / sys.pathLossExp)

theorem subproblem2EnergyBound_def (Θ : ℝ) (w : Fin K → ℝ) (k : Fin K) :
    sys.subproblem2EnergyBound Θ w k =
      (sys.maxPower k / sys.subproblem2Coeff Θ w k) ^ ((2 : ℝ) / sys.pathLossExp) := by
  unfold subproblem2EnergyBound
  rfl

theorem subproblem2EnergyBound_pos {Θ : ℝ} (hΘ : 0 < Θ) {w : Fin K → ℝ} {k : Fin K}
    (hw : 0 < w k) : 0 < sys.subproblem2EnergyBound Θ w k := by
  rw [subproblem2EnergyBound_def]
  exact Real.rpow_pos_of_pos (div_pos (sys.hP k) (sys.subproblem2Coeff_pos hΘ hw)) _

/-- Objective function `\sum_{k=1}^K C_k (\|y - x_k\|^2 + H^2)^{\alpha / 2}` of the location
planning subproblem (19a). -/
noncomputable def subproblem2Obj (H Θ : ℝ) (w : Fin K → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ k : Fin K, sys.subproblem2Coeff Θ w k *
    (‖y - sys.gtLoc k‖ ^ 2 + H ^ 2) ^ (sys.pathLossExp / 2)

theorem subproblem2Obj_def (H Θ : ℝ) (w : Fin K → ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    sys.subproblem2Obj H Θ w y =
      ∑ k : Fin K, sys.subproblem2Coeff Θ w k *
        (‖y - sys.gtLoc k‖ ^ 2 + H ^ 2) ^ (sys.pathLossExp / 2) := by
  unfold subproblem2Obj
  rfl

/-- For any `(H, \Theta, w, y)`, the subproblem objective `subproblem2Obj` coincides identically
with the joint sum-power objective `sumPower`. -/
theorem subproblem2Obj_eq_sumPower (H Θ : ℝ) (w : Fin K → ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    sys.subproblem2Obj H Θ w y = sys.sumPower H Θ y w := by
  rw [subproblem2Obj_def, sumPower_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [subproblem2Coeff_def, minReqPower_def]

/-- Feasible horizontal UAV location set for subproblem (19) at fixed
`(H, \Theta, w)`. -/
def subproblem2FeasibleSet (H Θ : ℝ) (w : Fin K → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | (∀ k, ‖y - sys.gtLoc k‖ ^ 2 + H ^ 2 ≤ sys.subproblem2EnergyBound Θ w k) ∧
       (∀ k, ‖y - sys.gtLoc k‖ ^ 2 ≤ H ^ 2 * Real.tan Θ ^ 2)}

@[simp]
theorem mem_subproblem2FeasibleSet_iff {H Θ : ℝ} {w : Fin K → ℝ}
    {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ sys.subproblem2FeasibleSet H Θ w ↔
      (∀ k, ‖y - sys.gtLoc k‖ ^ 2 + H ^ 2 ≤ sys.subproblem2EnergyBound Θ w k) ∧
      (∀ k, ‖y - sys.gtLoc k‖ ^ 2 ≤ H ^ 2 * Real.tan Θ ^ 2) :=
  Iff.rfl

private theorem slantDistSq_le_energyBound_iff_minReqPower_le
    {H Θ : ℝ} (hΘ : 0 < Θ) {w : Fin K → ℝ} {k : Fin K} (hw : 0 < w k)
    (y : EuclideanSpace ℝ (Fin 2)) :
    ‖y - sys.gtLoc k‖ ^ 2 + H ^ 2 ≤ sys.subproblem2EnergyBound Θ w k ↔
      sys.minReqPower H Θ y w k ≤ sys.maxPower k := by
  have hC : 0 < sys.subproblem2Coeff Θ w k := sys.subproblem2Coeff_pos hΘ hw
  have hP : 0 < sys.maxPower k := sys.hP k
  have hB : 0 < sys.maxPower k / sys.subproblem2Coeff Θ w k := div_pos hP hC
  have hα : 0 < sys.pathLossExp := lt_of_lt_of_le zero_lt_two sys.hAlpha
  set D : ℝ := ‖y - sys.gtLoc k‖ ^ 2 + H ^ 2
  have hD : 0 ≤ D := by positivity
  rw [subproblem2EnergyBound_def, minReqPower_def, ← subproblem2Coeff_def, ← le_div_iff₀' hC]
  constructor
  · intro hle
    have hpow := Real.rpow_le_rpow hD hle (div_nonneg hα.le zero_le_two)
    rw [← Real.rpow_mul hB.le, div_mul_div_cancel₀ hα.ne', div_self two_ne_zero,
      Real.rpow_one] at hpow
    exact hpow
  · intro hle
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hD _) hle (div_nonneg zero_le_two hα.le)
    rw [← Real.rpow_mul hD, div_mul_div_cancel₀ two_ne_zero, div_self hα.ne',
      Real.rpow_one] at hpow
    exact hpow

/-- When `(H, \Theta, w)` satisfies the altitude, beamwidth, and bandwidth constraints of
Problem (5), membership in `subproblem2FeasibleSet H Θ w` is equivalent to the joint
feasibility constraints of Problem (5) at `(H, \Theta, y, w)`. -/
theorem mem_subproblem2FeasibleSet_iff_jointFeasible
    {H Θ : ℝ} {w : Fin K → ℝ}
    (hH : sys.hMin ≤ H ∧ H ≤ sys.hMax) (hΘ : sys.thetaMin ≤ Θ ∧ Θ ≤ sys.thetaMax)
    (hwSum : ∑ k : Fin K, w k ≤ sys.maxBandwidth) (hw : ∀ k, 0 < w k)
    (y : EuclideanSpace ℝ (Fin 2)) :
    y ∈ sys.subproblem2FeasibleSet H Θ w ↔
      (∀ k, sys.minReqPower H Θ y w k ≤ sys.maxPower k) ∧
      (∀ k, ‖y - sys.gtLoc k‖ ^ 2 ≤ H ^ 2 * Real.tan Θ ^ 2) ∧
      (∑ k : Fin K, w k ≤ sys.maxBandwidth) ∧
      (sys.hMin ≤ H ∧ H ≤ sys.hMax) ∧
      (sys.thetaMin ≤ Θ ∧ Θ ≤ sys.thetaMax) ∧
      (∀ k, 0 < w k) := by
  have hΘpos : 0 < Θ := lt_of_lt_of_le sys.hThetaMin hΘ.1
  rw [mem_subproblem2FeasibleSet_iff]
  simp [sys.slantDistSq_le_energyBound_iff_minReqPower_le hΘpos (hw _) y,
    hH, hΘ, hwSum, hw]

private theorem convexOn_comp_of_monotoneOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} {t : Set ℝ} {f : E → ℝ} {g : ℝ → ℝ}
    (hf : ConvexOn ℝ s f) (hst : ∀ x ∈ s, f x ∈ t)
    (hg : ConvexOn ℝ t g) (hg_mono : MonotoneOn g t) :
    ConvexOn ℝ s (fun x ↦ g (f x)) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ s := hf.1 hx hy ha hb hab
  have h1 : f (a • x + b • y) ≤ a * f x + b * f y := hf.2 hx hy ha hb hab
  have hmono : g (f (a • x + b • y)) ≤ g (a * f x + b * f y) :=
    hg_mono (hst _ hxy) (hg.1 (hst x hx) (hst y hy) ha hb hab) h1
  have hconv : g (a * f x + b * f y) ≤ a * g (f x) + b * g (f y) :=
    hg.2 (hst x hx) (hst y hy) ha hb hab
  exact hmono.trans hconv

/-- Squared Euclidean distance `y \mapsto \|y - x_0\|^2` is convex on `EuclideanSpace ℝ (Fin 2)`. -/
theorem convexOn_norm_sq_sub (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - x₀‖ ^ 2) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  have hcomb : (a • y₁ + b • y₂) - x₀ = a • (y₁ - x₀) + b • (y₂ - x₀) := by
    calc (a • y₁ + b • y₂) - x₀
      _ = (a • y₁ + b • y₂) - (a + b) • x₀ := by rw [hab, one_smul]
      _ = (a • y₁ + b • y₂) - (a • x₀ + b • x₀) := by rw [add_smul]
      _ = (a • y₁ - a • x₀) + (b • y₂ - b • x₀) := by abel
      _ = a • (y₁ - x₀) + b • (y₂ - x₀) := by rw [smul_sub, smul_sub]
  have hnorm : ‖(a • y₁ + b • y₂) - x₀‖ ≤ a * ‖y₁ - x₀‖ + b * ‖y₂ - x₀‖ := by
    rw [hcomb]
    calc ‖a • (y₁ - x₀) + b • (y₂ - x₀)‖
      _ ≤ ‖a • (y₁ - x₀)‖ + ‖b • (y₂ - x₀)‖ := norm_add_le _ _
      _ = a * ‖y₁ - x₀‖ + b * ‖y₂ - x₀‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq : ‖(a • y₁ + b • y₂) - x₀‖ ^ 2 ≤ (a * ‖y₁ - x₀‖ + b * ‖y₂ - x₀‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hdiff : (a * ‖y₁ - x₀‖ + b * ‖y₂ - x₀‖) ^ 2 ≤
      a * ‖y₁ - x₀‖ ^ 2 + b * ‖y₂ - x₀‖ ^ 2 := by
    have hsqdiff : 0 ≤ a * b * (‖y₁ - x₀‖ - ‖y₂ - x₀‖) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    nlinarith
  simpa only [smul_eq_mul] using hsq.trans hdiff

/-- For `\alpha \ge 2`, the scalar function `t \mapsto (t + H^2)^{\alpha / 2}` is monotone on
`[0, \infty)`. -/
theorem monotoneOn_add_sq_rpow {H α : ℝ} (hα : 2 ≤ α) :
    MonotoneOn (fun t : ℝ ↦ (t + H ^ 2) ^ (α / 2)) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  have ht₁' : 0 ≤ t₁ := ht₁
  exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)

/-- For `\alpha \ge 2`, the scalar function `t \mapsto (t + H^2)^{\alpha / 2}` is convex on
`[0, \infty)`. -/
theorem convexOn_add_sq_rpow {H α : ℝ} (hα : 2 ≤ α) :
    ConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ (t + H ^ 2) ^ (α / 2)) := by
  have hconv_pow : ConvexOn ℝ (Set.Ici 0) (fun u : ℝ ↦ u ^ (α / 2)) :=
    convexOn_rpow (by linarith)
  have hmono_pow : MonotoneOn (fun u : ℝ ↦ u ^ (α / 2)) (Set.Ici 0) :=
    Real.monotoneOn_rpow_Ici_of_exponent_nonneg (by linarith)
  have hconv_shift : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ t + H ^ 2) := by
    refine ⟨convex_Ici 0, fun t₁ _ t₂ _ a b _ _ hab ↦ ?_⟩
    simp only [smul_eq_mul]
    nlinarith
  refine convexOn_comp_of_monotoneOn hconv_shift (fun t ht ↦ ?_) hconv_pow hmono_pow
  have ht' : 0 ≤ t := ht
  change 0 ≤ t + H ^ 2
  positivity

/-- For each terminal `k`, the composite function `y \mapsto (\|y - x_k\|^2 + H^2)^{\alpha / 2}`
is convex on `EuclideanSpace ℝ (Fin 2)`. -/
theorem convexOn_dist_sq_add_rpow (H : ℝ) (k : Fin K) :
    ConvexOn ℝ Set.univ
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (‖y - sys.gtLoc k‖ ^ 2 + H ^ 2) ^ (sys.pathLossExp / 2)) := by
  refine convexOn_comp_of_monotoneOn
    (convexOn_norm_sq_sub (sys.gtLoc k))
    (fun y _ ↦ ?_)
    (convexOn_add_sq_rpow sys.hAlpha)
    (monotoneOn_add_sq_rpow sys.hAlpha)
  change 0 ≤ ‖y - sys.gtLoc k‖ ^ 2
  positivity

/-- The location-planning objective `subproblem2Obj H Θ w` is convex on `EuclideanSpace ℝ (Fin 2)`
for any positive terminal bandwidth allocation `w`. -/
theorem convexOn_subproblem2Obj (H Θ : ℝ) (w : Fin K → ℝ) (hw : ∀ k, 0 < w k) :
    ConvexOn ℝ Set.univ (sys.subproblem2Obj H Θ w) := by
  have hterm : ∀ k : Fin K,
      ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin 2) ↦
        sys.subproblem2Coeff Θ w k *
          (‖y - sys.gtLoc k‖ ^ 2 + H ^ 2) ^ (sys.pathLossExp / 2)) := by
    intro k
    have hc : 0 ≤ sys.subproblem2Coeff Θ w k := by
      rw [subproblem2Coeff_def]
      have ha : 0 < sys.normNoiseFactor := sys.normNoiseFactor_pos
      have hpow : 1 < (2 : ℝ) ^ (sys.rateDemand k / w k) :=
        Real.one_lt_rpow one_lt_two (div_pos (sys.hR k) (hw k))
      have hsub : 0 < (2 : ℝ) ^ (sys.rateDemand k / w k) - 1 := sub_pos.mpr hpow
      have hΘsq : 0 ≤ Θ ^ 2 := sq_nonneg Θ
      exact mul_nonneg (mul_nonneg (mul_nonneg ha.le (hw k).le) hsub.le) hΘsq
    simpa only [smul_eq_mul] using (sys.convexOn_dist_sq_add_rpow H k).smul hc
  have hsum : ∀ s : Finset (Fin K),
      ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ∑ k ∈ s, sys.subproblem2Coeff Θ w k *
          (‖y - sys.gtLoc k‖ ^ 2 + H ^ 2) ^ (sys.pathLossExp / 2)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simpa using (convexOn_const (0 : ℝ) convex_univ :
        ConvexOn ℝ Set.univ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)))
    | insert a s ha ih =>
      have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦
          ∑ k ∈ insert a s, sys.subproblem2Coeff Θ w k *
            (‖y - sys.gtLoc k‖ ^ 2 + H ^ 2) ^ (sys.pathLossExp / 2)) =
          (fun y ↦ sys.subproblem2Coeff Θ w a *
            (‖y - sys.gtLoc a‖ ^ 2 + H ^ 2) ^ (sys.pathLossExp / 2)) +
          (fun y ↦ ∑ k ∈ s, sys.subproblem2Coeff Θ w k *
            (‖y - sys.gtLoc k‖ ^ 2 + H ^ 2) ^ (sys.pathLossExp / 2)) := by
        ext y
        exact Finset.sum_insert ha
      rw [heq]
      exact (hterm a).add ih
  have hobj : sys.subproblem2Obj H Θ w =
      fun y ↦ ∑ k : Fin K, sys.subproblem2Coeff Θ w k *
        (‖y - sys.gtLoc k‖ ^ 2 + H ^ 2) ^ (sys.pathLossExp / 2) := by
    ext y
    exact sys.subproblem2Obj_def H Θ w y
  rw [hobj]
  exact hsum Finset.univ

/-- The feasible location set `subproblem2FeasibleSet H Θ w` is convex. -/
theorem convex_subproblem2FeasibleSet (H Θ : ℝ) (w : Fin K → ℝ) :
    Convex ℝ (sys.subproblem2FeasibleSet H Θ w) := by
  have heq : sys.subproblem2FeasibleSet H Θ w =
      (⋂ k : Fin K, {y | ‖y - sys.gtLoc k‖ ^ 2 + H ^ 2 ≤ sys.subproblem2EnergyBound Θ w k}) ∩
      (⋂ k : Fin K, {y | ‖y - sys.gtLoc k‖ ^ 2 ≤ H ^ 2 * Real.tan Θ ^ 2}) := by
    ext y
    simp only [mem_subproblem2FeasibleSet_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
  rw [heq]
  refine Convex.inter (convex_iInter fun k ↦ ?_) (convex_iInter fun k ↦ ?_)
  · have hconv : ConvexOn ℝ Set.univ
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - sys.gtLoc k‖ ^ 2 + H ^ 2) :=
      (convexOn_norm_sq_sub (sys.gtLoc k)).add (convexOn_const (H ^ 2) convex_univ)
    simpa using hconv.convex_le (sys.subproblem2EnergyBound Θ w k)
  · simpa using (convexOn_norm_sq_sub (sys.gtLoc k)).convex_le (H ^ 2 * Real.tan Θ ^ 2)

/-- The feasible location set `subproblem2FeasibleSet H Θ w` is closed. -/
theorem isClosed_subproblem2FeasibleSet (H Θ : ℝ) (w : Fin K → ℝ) :
    IsClosed (sys.subproblem2FeasibleSet H Θ w) := by
  have heq : sys.subproblem2FeasibleSet H Θ w =
      (⋂ k : Fin K, {y | ‖y - sys.gtLoc k‖ ^ 2 + H ^ 2 ≤ sys.subproblem2EnergyBound Θ w k}) ∩
      (⋂ k : Fin K, {y | ‖y - sys.gtLoc k‖ ^ 2 ≤ H ^ 2 * Real.tan Θ ^ 2}) := by
    ext y
    simp only [mem_subproblem2FeasibleSet_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun k ↦ ?_) (isClosed_iInter fun k ↦ ?_)
  · exact isClosed_le
      (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const)
      continuous_const
  · exact isClosed_le
      ((continuous_id.sub continuous_const).norm.pow 2)
      continuous_const

/-- The feasible location set `subproblem2FeasibleSet H Θ w` is bounded in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_subproblem2FeasibleSet (H Θ : ℝ) (w : Fin K → ℝ) :
    Bornology.IsBounded (sys.subproblem2FeasibleSet H Θ w) := by
  let k₀ : Fin K := ⟨0, sys.hK⟩
  refine (Metric.isBounded_closedBall (x := sys.gtLoc k₀) (r := |H * Real.tan Θ|)).subset
    (fun y hy ↦ ?_)
  have hcone : ‖y - sys.gtLoc k₀‖ ^ 2 ≤ (H * Real.tan Θ) ^ 2 := by
    have h := (sys.mem_subproblem2FeasibleSet_iff.mp hy).2 k₀
    linarith [show H ^ 2 * Real.tan Θ ^ 2 = (H * Real.tan Θ) ^ 2 by ring]
  have hdist : ‖y - sys.gtLoc k₀‖ ≤ |H * Real.tan Θ| := by
    nlinarith [norm_nonneg (y - sys.gtLoc k₀), abs_nonneg (H * Real.tan Θ),
      sq_abs (H * Real.tan Θ)]
  simpa only [Metric.mem_closedBall, dist_eq_norm] using hdist

/-- The feasible location set `subproblem2FeasibleSet H Θ w` is compact in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_subproblem2FeasibleSet (H Θ : ℝ) (w : Fin K → ℝ) :
    IsCompact (sys.subproblem2FeasibleSet H Θ w) :=
  Metric.isCompact_of_isClosed_isBounded
    (sys.isClosed_subproblem2FeasibleSet H Θ w)
    (sys.isBounded_subproblem2FeasibleSet H Θ w)

/-- The location-planning objective `subproblem2Obj H Θ w` is continuous on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_subproblem2Obj (H Θ : ℝ) (w : Fin K → ℝ) :
    Continuous (sys.subproblem2Obj H Θ w) := by
  have hterm : ∀ k : Fin K,
      Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
        sys.subproblem2Coeff Θ w k *
          (‖y - sys.gtLoc k‖ ^ 2 + H ^ 2) ^ (sys.pathLossExp / 2)) := by
    intro k
    refine continuous_const.mul ?_
    exact (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const).rpow_const
      (fun _ ↦ Or.inr (by linarith [sys.hAlpha]))
  have hsum : ∀ s : Finset (Fin K),
      Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ∑ k ∈ s, sys.subproblem2Coeff Θ w k *
          (‖y - sys.gtLoc k‖ ^ 2 + H ^ 2) ^ (sys.pathLossExp / 2)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simpa using (continuous_const : Continuous (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)))
    | insert a s ha ih =>
      have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦
          ∑ k ∈ insert a s, sys.subproblem2Coeff Θ w k *
            (‖y - sys.gtLoc k‖ ^ 2 + H ^ 2) ^ (sys.pathLossExp / 2)) =
          (fun y ↦ sys.subproblem2Coeff Θ w a *
            (‖y - sys.gtLoc a‖ ^ 2 + H ^ 2) ^ (sys.pathLossExp / 2)) +
          (fun y ↦ ∑ k ∈ s, sys.subproblem2Coeff Θ w k *
            (‖y - sys.gtLoc k‖ ^ 2 + H ^ 2) ^ (sys.pathLossExp / 2)) := by
        ext y
        exact Finset.sum_insert ha
      rw [heq]
      exact (hterm a).add ih
  have hobj : sys.subproblem2Obj H Θ w =
      fun y ↦ ∑ k : Fin K, sys.subproblem2Coeff Θ w k *
        (‖y - sys.gtLoc k‖ ^ 2 + H ^ 2) ^ (sys.pathLossExp / 2) := by
    ext y
    exact sys.subproblem2Obj_def H Θ w y
  rw [hobj]
  exact hsum Finset.univ

/-- Whenever the location planning subproblem (19) has a nonempty feasible set,
there exists a horizontal UAV location `y^*` attaining the global minimum of
`subproblem2Obj H Θ w`. -/
theorem exists_isMinOn_subproblem2 (H Θ : ℝ) (w : Fin K → ℝ)
    (hne : (sys.subproblem2FeasibleSet H Θ w).Nonempty) :
    ∃ yStar ∈ sys.subproblem2FeasibleSet H Θ w,
      IsMinOn (sys.subproblem2Obj H Θ w) (sys.subproblem2FeasibleSet H Θ w) yStar :=
  (sys.isCompact_subproblem2FeasibleSet H Θ w).exists_isMinOn hne
    (sys.continuous_subproblem2Obj H Θ w).continuousOn

/-- Jointly feasible location-planning corollary: for fixed `(H, \Theta, w)` satisfying the
altitude, beamwidth, and bandwidth bounds and any feasible horizontal location `y_0`, there exists
a feasible location `y^*` minimizing `sumPower H Θ · w` over all feasible locations. -/
theorem exists_isMinOn_sumPower_of_jointFeasible
    {H Θ : ℝ} {w : Fin K → ℝ}
    (hH : sys.hMin ≤ H ∧ H ≤ sys.hMax) (hΘ : sys.thetaMin ≤ Θ ∧ Θ ≤ sys.thetaMax)
    (hwSum : ∑ k : Fin K, w k ≤ sys.maxBandwidth) (hw : ∀ k, 0 < w k)
    {y₀ : EuclideanSpace ℝ (Fin 2)}
    (hy₀ : y₀ ∈ sys.subproblem2FeasibleSet H Θ w) :
    ∃ yStar : EuclideanSpace ℝ (Fin 2),
      (∀ k, sys.minReqPower H Θ yStar w k ≤ sys.maxPower k) ∧
      (∀ k, ‖yStar - sys.gtLoc k‖ ^ 2 ≤ H ^ 2 * Real.tan Θ ^ 2) ∧
      (∑ k : Fin K, w k ≤ sys.maxBandwidth) ∧
      (sys.hMin ≤ H ∧ H ≤ sys.hMax) ∧
      (sys.thetaMin ≤ Θ ∧ Θ ≤ sys.thetaMax) ∧
      (∀ k, 0 < w k) ∧
      ∀ y : EuclideanSpace ℝ (Fin 2),
        (∀ k, sys.minReqPower H Θ y w k ≤ sys.maxPower k) →
        (∀ k, ‖y - sys.gtLoc k‖ ^ 2 ≤ H ^ 2 * Real.tan Θ ^ 2) →
        sys.sumPower H Θ yStar w ≤ sys.sumPower H Θ y w := by
  have hiff := sys.mem_subproblem2FeasibleSet_iff_jointFeasible hH hΘ hwSum hw
  obtain ⟨yStar, hyStar_mem, hyStar_min⟩ := sys.exists_isMinOn_subproblem2 H Θ w ⟨y₀, hy₀⟩
  obtain ⟨hP, hCone, hB, hH', hΘ', hw'⟩ := (hiff yStar).mp hyStar_mem
  refine ⟨yStar, hP, hCone, hB, hH', hΘ', hw', fun y hyP hyCone ↦ ?_⟩
  rw [← sys.subproblem2Obj_eq_sumPower H Θ w yStar, ← sys.subproblem2Obj_eq_sumPower H Θ w y]
  exact hyStar_min ((hiff y).mpr ⟨hyP, hyCone, hwSum, hH, hΘ, hw⟩)

end UavSystem

end Papers.arxiv_1806_02221
