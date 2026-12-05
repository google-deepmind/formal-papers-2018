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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Optimal Altitude and Beamwidth Optimization for Fixed UAV Location and Bandwidth

This module formalizes Section III.A of Yang et al., *Joint Altitude, Beamwidth, Location and
Bandwidth Optimization for UAV-Enabled Communications* (`arXiv:1806.02221v1`), analyzing the
subproblem of jointly optimizing the UAV altitude $H$ and half-beamwidth $\Theta$ for fixed
horizontal position $\pmb{y}$ and terminal bandwidth allocation $\pmb{w}$.

## Main declarations

- `Papers.arxiv_1806_02221.UavSystem.subproblem1Coeff`: terminal rate-bandwidth coefficient
  $A_k = a w_k (2^{R_k / w_k} - 1)$.
- `Papers.arxiv_1806_02221.UavSystem.gtHorizDistSq`,
  `Papers.arxiv_1806_02221.UavSystem.maxGtHorizDistSq`: squared horizontal distances
  $D_k = \|\pmb{y} - \pmb{x}_k\|^2$ and $D_{\max} = \max_k D_k$.
- `Papers.arxiv_1806_02221.UavSystem.subproblem1Obj`,
  `Papers.arxiv_1806_02221.UavSystem.IsSubproblem1Feasible`: objective and feasibility predicate
  of Problem (6).
- `Papers.arxiv_1806_02221.UavSystem.optAltitude`,
  `Papers.arxiv_1806_02221.UavSystem.optAltitude_feasible_and_le`,
  `Papers.arxiv_1806_02221.UavSystem.optAltitude_eq_of_isMin`: closed-form optimal altitude
  $H^*(\Theta) = \max\{\sqrt{D_{\max}} / \tan\Theta, H_{\min}\}$ in Eq. (7) and proof
  by contradiction of optimality.
- `Papers.arxiv_1806_02221.UavSystem.case1OptTheta`,
  `Papers.arxiv_1806_02221.UavSystem.case1_feasible_iff`,
  `Papers.arxiv_1806_02221.UavSystem.case1_isGlobalMin`: Case 1 (`H^* = H_{\min}`) closed-form
  optimal beamwidth (9), exact feasibility characterization (10), and global optimality for
  Problem (8).
- `Papers.arxiv_1806_02221.UavSystem.IsCase2Feasible`,
  `Papers.arxiv_1806_02221.UavSystem.isCase2Feasible_iff_isSubproblem1Feasible`,
  `Papers.arxiv_1806_02221.UavSystem.beamObjTerm`,
  `Papers.arxiv_1806_02221.UavSystem.auxH1`,
  `Papers.arxiv_1806_02221.UavSystem.auxH2`: Case 2 feasibility for Problem (11) (with the upper
  altitude bound $H^* \le H_{\max}$ from (6d) restored), auxiliary functions (12)–(14) for
  $\alpha = 2$, their derivatives (15)–(17), limits, the $D_k - \frac{2}{3} D_{\max}$ unimodality
  dichotomy, convexity of power sublevel sets (18), and the three-case global optimality theorem
  `Papers.arxiv_1806_02221.UavSystem.case2_alphaTwo_three_cases_optimal`.

## Source correspondence

- `subproblem1Obj`, `IsSubproblem1Feasible`: Section III.A, Problem (6).
- `optAltitude`, `optAltitude_feasible_and_le`, `optAltitude_eq_of_isMin`: Section III.A,
  Eq. (7).
- `IsCase1Feasible`, `case1OptTheta`, `case1_feasible_iff`, `case1_isGlobalMin`: Section III.A,
  Problem (8) and Eqs. (9)–(10).
- `IsCase2Feasible`, `isCase2Feasible_iff_isSubproblem1Feasible`, `beamObjTerm`, `auxH1`,
  `auxH2`, `hasDerivAt_beamObjTerm`, `hasDerivAt_auxH1`, `hasDerivAt_auxH2`,
  `convex_beamObjTerm_sublevel`, `hasDerivAt_unweightedBeamObj`,
  `case2_alphaTwo_three_cases_optimal`: Section III.A, Problem (11) and Eqs. (12)–(18).
-/

public section

namespace Papers.arxiv_1806_02221

namespace UavSystem

variable {K : ℕ} (sys : UavSystem K)

/-! ### Problem (6) for Fixed Location and Bandwidth -/

/-- Terminal coefficient `A_k = a w_k (2^{R_k / w_k} - 1)` in Problem (6). -/
noncomputable def subproblem1Coeff (w : Fin K → ℝ) (k : Fin K) : ℝ :=
  sys.normNoiseFactor * w k * ((2 : ℝ) ^ (sys.rateDemand k / w k) - 1)

theorem subproblem1Coeff_def (w : Fin K → ℝ) (k : Fin K) :
    sys.subproblem1Coeff w k =
      sys.normNoiseFactor * w k * ((2 : ℝ) ^ (sys.rateDemand k / w k) - 1) := by
  unfold subproblem1Coeff
  rfl

theorem subproblem1Coeff_pos {w : Fin K → ℝ} (hw : ∀ k, 0 < w k) (k : Fin K) :
    0 < sys.subproblem1Coeff w k := by
  rw [subproblem1Coeff_def]
  have ha : 0 < sys.normNoiseFactor := sys.normNoiseFactor_pos
  have hwk : 0 < w k := hw k
  have hpow : 1 < (2 : ℝ) ^ (sys.rateDemand k / w k) :=
    Real.one_lt_rpow one_lt_two (div_pos (sys.hR k) hwk)
  have hsub : 0 < (2 : ℝ) ^ (sys.rateDemand k / w k) - 1 := sub_pos.mpr hpow
  positivity

/-- Squared horizontal distance `D_k = ‖y - x_k‖²` from UAV projection `y` to GT `k`. -/
noncomputable def gtHorizDistSq (y : EuclideanSpace ℝ (Fin 2)) (k : Fin K) : ℝ :=
  ‖y - sys.gtLoc k‖ ^ 2

theorem gtHorizDistSq_def (y : EuclideanSpace ℝ (Fin 2)) (k : Fin K) :
    sys.gtHorizDistSq y k = ‖y - sys.gtLoc k‖ ^ 2 := by
  unfold gtHorizDistSq
  rfl

theorem gtHorizDistSq_nonneg (y : EuclideanSpace ℝ (Fin 2)) (k : Fin K) :
    0 ≤ sys.gtHorizDistSq y k := by
  rw [gtHorizDistSq_def]
  positivity

/-- Maximum squared horizontal distance `D_{\max} = \max_{k=1,\dots,K} D_k`. -/
noncomputable def maxGtHorizDistSq (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, sys.hK⟩⟩) (sys.gtHorizDistSq y)

theorem maxGtHorizDistSq_def (y : EuclideanSpace ℝ (Fin 2)) :
    sys.maxGtHorizDistSq y =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, sys.hK⟩⟩) (sys.gtHorizDistSq y) := by
  unfold maxGtHorizDistSq
  rfl

theorem gtHorizDistSq_le_maxGtHorizDistSq (y : EuclideanSpace ℝ (Fin 2)) (k : Fin K) :
    sys.gtHorizDistSq y k ≤ sys.maxGtHorizDistSq y := by
  rw [maxGtHorizDistSq_def]
  exact Finset.le_sup' (sys.gtHorizDistSq y) (Finset.mem_univ k)

theorem maxGtHorizDistSq_nonneg (y : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ sys.maxGtHorizDistSq y :=
  le_trans (sys.gtHorizDistSq_nonneg y ⟨0, sys.hK⟩)
    (sys.gtHorizDistSq_le_maxGtHorizDistSq y ⟨0, sys.hK⟩)

theorem maxGtHorizDistSq_le_iff {y : EuclideanSpace ℝ (Fin 2)} {c : ℝ} :
    sys.maxGtHorizDistSq y ≤ c ↔ ∀ k, sys.gtHorizDistSq y k ≤ c := by
  rw [maxGtHorizDistSq_def, Finset.sup'_le_iff]
  simp

theorem exists_gtHorizDistSq_eq_max (y : EuclideanSpace ℝ (Fin 2)) :
    ∃ k : Fin K, sys.gtHorizDistSq y k = sys.maxGtHorizDistSq y := by
  rw [maxGtHorizDistSq_def]
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, sys.hK⟩⟩) (sys.gtHorizDistSq y)
  exact ⟨k, hk.symm⟩

/-- Objective function `\sum_{k=1}^K A_k \Theta^2 (D_k + H^2)^{\alpha / 2}` of
Problem (6a). -/
noncomputable def subproblem1Obj (y : EuclideanSpace ℝ (Fin 2)) (w : Fin K → ℝ)
    (H Θ : ℝ) : ℝ :=
  ∑ k : Fin K, sys.subproblem1Coeff w k * Θ ^ 2 *
    (sys.gtHorizDistSq y k + H ^ 2) ^ (sys.pathLossExp / 2)

theorem subproblem1Obj_def (y : EuclideanSpace ℝ (Fin 2)) (w : Fin K → ℝ) (H Θ : ℝ) :
    sys.subproblem1Obj y w H Θ =
      ∑ k : Fin K, sys.subproblem1Coeff w k * Θ ^ 2 *
        (sys.gtHorizDistSq y k + H ^ 2) ^ (sys.pathLossExp / 2) := by
  unfold subproblem1Obj
  rfl

theorem subproblem1Obj_eq_sumPower (y : EuclideanSpace ℝ (Fin 2)) (w : Fin K → ℝ) (H Θ : ℝ) :
    sys.subproblem1Obj y w H Θ = sys.sumPower H Θ y w := by
  rw [subproblem1Obj_def, sumPower_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [subproblem1Coeff_def, gtHorizDistSq_def, minReqPower_def]

/-- Feasibility predicate for Problem (6) at fixed `(y, w)`. -/
def IsSubproblem1Feasible (y : EuclideanSpace ℝ (Fin 2)) (w : Fin K → ℝ) (H Θ : ℝ) : Prop :=
  (∀ k, sys.subproblem1Coeff w k * Θ ^ 2 *
      (sys.gtHorizDistSq y k + H ^ 2) ^ (sys.pathLossExp / 2) ≤ sys.maxPower k) ∧
  (sys.maxGtHorizDistSq y ≤ H ^ 2 * Real.tan Θ ^ 2) ∧
  (sys.hMin ≤ H ∧ H ≤ sys.hMax) ∧
  (sys.thetaMin ≤ Θ ∧ Θ ≤ sys.thetaMax)

theorem isSubproblem1Feasible_iff {y : EuclideanSpace ℝ (Fin 2)} {w : Fin K → ℝ} {H Θ : ℝ} :
    sys.IsSubproblem1Feasible y w H Θ ↔
      (∀ k, sys.subproblem1Coeff w k * Θ ^ 2 *
          (sys.gtHorizDistSq y k + H ^ 2) ^ (sys.pathLossExp / 2) ≤ sys.maxPower k) ∧
      (sys.maxGtHorizDistSq y ≤ H ^ 2 * Real.tan Θ ^ 2) ∧
      (sys.hMin ≤ H ∧ H ≤ sys.hMax) ∧
      (sys.thetaMin ≤ Θ ∧ Θ ≤ sys.thetaMax) := by
  unfold IsSubproblem1Feasible
  rfl

theorem IsSubproblem1Feasible.altitude_pos {y : EuclideanSpace ℝ (Fin 2)} {w : Fin K → ℝ}
    {H Θ : ℝ} (hf : sys.IsSubproblem1Feasible y w H Θ) : 0 < H :=
  lt_of_lt_of_le sys.hHMin hf.2.2.1.1

theorem IsSubproblem1Feasible.theta_pos {y : EuclideanSpace ℝ (Fin 2)} {w : Fin K → ℝ}
    {H Θ : ℝ} (hf : sys.IsSubproblem1Feasible y w H Θ) : 0 < Θ :=
  lt_of_lt_of_le sys.hThetaMin hf.2.2.2.1

theorem IsSubproblem1Feasible.theta_lt_pi_div_two {y : EuclideanSpace ℝ (Fin 2)} {w : Fin K → ℝ}
    {H Θ : ℝ} (hf : sys.IsSubproblem1Feasible y w H Θ) : Θ < Real.pi / 2 :=
  lt_of_le_of_lt hf.2.2.2.2 sys.hThetaMax

private lemma tan_pos_of_Ioo {Θ : ℝ} (hΘ0 : 0 < Θ) (hΘpi : Θ < Real.pi / 2) :
    0 < Real.tan Θ := by
  have h0 : Real.tan 0 < Real.tan Θ :=
    Real.strictMonoOn_tan
      ⟨neg_lt_zero.mpr (div_pos Real.pi_pos two_pos), div_pos Real.pi_pos two_pos⟩
      ⟨lt_trans (neg_lt_zero.mpr (div_pos Real.pi_pos two_pos)) hΘ0, hΘpi⟩ hΘ0
  simpa using h0

/-! ### Optimal Altitude Formula (7) -/

/-- Optimal altitude `H^*(\Theta) = \max\{\sqrt{D_{\max}} / \tan\Theta, H_{\min}\}` in
Eq. (7). -/
noncomputable def optAltitude (y : EuclideanSpace ℝ (Fin 2)) (Θ : ℝ) : ℝ :=
  max (Real.sqrt (sys.maxGtHorizDistSq y) / Real.tan Θ) sys.hMin

theorem optAltitude_def (y : EuclideanSpace ℝ (Fin 2)) (Θ : ℝ) :
    sys.optAltitude y Θ = max (Real.sqrt (sys.maxGtHorizDistSq y) / Real.tan Θ) sys.hMin := by
  unfold optAltitude
  rfl

theorem optAltitude_pos (y : EuclideanSpace ℝ (Fin 2)) (Θ : ℝ) :
    0 < sys.optAltitude y Θ := by
  rw [optAltitude_def]
  exact lt_of_lt_of_le sys.hHMin (le_max_right _ _)

/-- For any feasible pair `(H, \Theta)` of Problem (6), `(H^*(\Theta), \Theta)` is also
feasible with `H^*(\Theta) \le H`, achieves no larger objective value, and achieves a strictly
smaller objective value whenever `H^*(\Theta) < H`. -/
theorem optAltitude_feasible_and_le {y : EuclideanSpace ℝ (Fin 2)} {w : Fin K → ℝ}
    (hw : ∀ k, 0 < w k) {H Θ : ℝ} (hf : sys.IsSubproblem1Feasible y w H Θ) :
    sys.IsSubproblem1Feasible y w (sys.optAltitude y Θ) Θ ∧
    sys.optAltitude y Θ ≤ H ∧
    sys.subproblem1Obj y w (sys.optAltitude y Θ) Θ ≤ sys.subproblem1Obj y w H Θ ∧
    (sys.optAltitude y Θ < H →
      sys.subproblem1Obj y w (sys.optAltitude y Θ) Θ < sys.subproblem1Obj y w H Θ) := by
  have hHpos : 0 < H := hf.altitude_pos
  have hΘpos : 0 < Θ := hf.theta_pos
  have hΘpi : Θ < Real.pi / 2 := hf.theta_lt_pi_div_two
  have htan : 0 < Real.tan Θ := tan_pos_of_Ioo hΘpos hΘpi
  have hHstar_ge_min : sys.hMin ≤ sys.optAltitude y Θ := by
    rw [optAltitude_def]
    exact le_max_right _ _
  have hHstar_le_H : sys.optAltitude y Θ ≤ H := by
    rw [optAltitude_def]
    refine max_le ?_ hf.2.2.1.1
    rw [div_le_iff₀ htan, Real.sqrt_le_iff]
    refine ⟨mul_nonneg hHpos.le htan.le, ?_⟩
    calc
      sys.maxGtHorizDistSq y ≤ H ^ 2 * Real.tan Θ ^ 2 := hf.2.1
      _ = (H * Real.tan Θ) ^ 2 := by ring
  have hHstar_pos : 0 < sys.optAltitude y Θ := sys.optAltitude_pos y Θ
  have hcov_star : sys.maxGtHorizDistSq y ≤ (sys.optAltitude y Θ) ^ 2 * Real.tan Θ ^ 2 := by
    have hle : Real.sqrt (sys.maxGtHorizDistSq y) ≤ sys.optAltitude y Θ * Real.tan Θ := by
      rw [← div_le_iff₀ htan, optAltitude_def]
      exact le_max_left _ _
    calc
      sys.maxGtHorizDistSq y = (Real.sqrt (sys.maxGtHorizDistSq y)) ^ 2 :=
        (Real.sq_sqrt (sys.maxGtHorizDistSq_nonneg y)).symm
      _ ≤ (sys.optAltitude y Θ * Real.tan Θ) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
      _ = (sys.optAltitude y Θ) ^ 2 * Real.tan Θ ^ 2 := by ring
  have hexp : 0 < sys.pathLossExp / 2 := by
    have := sys.hAlpha
    linarith
  have hterm_le : ∀ k : Fin K,
      sys.subproblem1Coeff w k * Θ ^ 2 *
          (sys.gtHorizDistSq y k + (sys.optAltitude y Θ) ^ 2) ^ (sys.pathLossExp / 2) ≤
        sys.subproblem1Coeff w k * Θ ^ 2 *
          (sys.gtHorizDistSq y k + H ^ 2) ^ (sys.pathLossExp / 2) := by
    intro k
    have hAk : 0 < sys.subproblem1Coeff w k := sys.subproblem1Coeff_pos hw k
    have hbase_pos : 0 < sys.gtHorizDistSq y k + (sys.optAltitude y Θ) ^ 2 := by
      have := sys.gtHorizDistSq_nonneg y k
      positivity
    have hbase_le :
        sys.gtHorizDistSq y k + (sys.optAltitude y Θ) ^ 2 ≤ sys.gtHorizDistSq y k + H ^ 2 := by
      gcongr
    have hrpow :
        (sys.gtHorizDistSq y k + (sys.optAltitude y Θ) ^ 2) ^ (sys.pathLossExp / 2) ≤
          (sys.gtHorizDistSq y k + H ^ 2) ^ (sys.pathLossExp / 2) :=
      Real.rpow_le_rpow hbase_pos.le hbase_le hexp.le
    gcongr
  have hfeas_star : sys.IsSubproblem1Feasible y w (sys.optAltitude y Θ) Θ :=
    ⟨fun k ↦ le_trans (hterm_le k) (hf.1 k), hcov_star,
      ⟨hHstar_ge_min, le_trans hHstar_le_H hf.2.2.1.2⟩, hf.2.2.2⟩
  have hobj_le :
      sys.subproblem1Obj y w (sys.optAltitude y Θ) Θ ≤ sys.subproblem1Obj y w H Θ := by
    rw [subproblem1Obj_def, subproblem1Obj_def]
    exact Finset.sum_le_sum fun k _ ↦ hterm_le k
  refine ⟨hfeas_star, hHstar_le_H, hobj_le, fun hlt ↦ ?_⟩
  rw [subproblem1Obj_def, subproblem1Obj_def]
  refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, sys.hK⟩⟩) fun k _ ↦ ?_
  have hAk : 0 < sys.subproblem1Coeff w k := sys.subproblem1Coeff_pos hw k
  have hΘsq : 0 < Θ ^ 2 := sq_pos_of_pos hΘpos
  have hbase_pos : 0 < sys.gtHorizDistSq y k + (sys.optAltitude y Θ) ^ 2 := by
    have := sys.gtHorizDistSq_nonneg y k
    positivity
  have hbase_lt :
      sys.gtHorizDistSq y k + (sys.optAltitude y Θ) ^ 2 < sys.gtHorizDistSq y k + H ^ 2 := by
    gcongr
  have hrpow :
      (sys.gtHorizDistSq y k + (sys.optAltitude y Θ) ^ 2) ^ (sys.pathLossExp / 2) <
        (sys.gtHorizDistSq y k + H ^ 2) ^ (sys.pathLossExp / 2) :=
    Real.rpow_lt_rpow hbase_pos.le hbase_lt hexp
  exact mul_lt_mul_of_pos_left hrpow (mul_pos hAk hΘsq)

/-- Proof by contradiction of Eq. (7): any globally optimal `(H, \Theta)` of
Problem (6) satisfies `H = \max\{\sqrt{D_{\max}} / \tan\Theta, H_{\min}\}`. -/
theorem optAltitude_eq_of_isMin {y : EuclideanSpace ℝ (Fin 2)} {w : Fin K → ℝ}
    (hw : ∀ k, 0 < w k) {H Θ : ℝ} (hf : sys.IsSubproblem1Feasible y w H Θ)
    (hmin : ∀ H' Θ', sys.IsSubproblem1Feasible y w H' Θ' →
      sys.subproblem1Obj y w H Θ ≤ sys.subproblem1Obj y w H' Θ') :
    H = sys.optAltitude y Θ := by
  by_contra hne
  obtain ⟨hfeas_star, hle, _, hlt⟩ := sys.optAltitude_feasible_and_le hw hf
  have hstrict : sys.subproblem1Obj y w (sys.optAltitude y Θ) Θ < sys.subproblem1Obj y w H Θ :=
    hlt (lt_of_le_of_ne hle (Ne.symm hne))
  exact not_lt_of_ge (hmin (sys.optAltitude y Θ) Θ hfeas_star) hstrict

/-! ### Case 1: `H^* = H_{\min}` (Problem (8) and Eqs. (9)–(10)) -/

/-- Feasibility predicate for Case 1 (`H = H_{\min}`, Problem (8)). -/
def IsCase1Feasible (y : EuclideanSpace ℝ (Fin 2)) (w : Fin K → ℝ) (Θ : ℝ) : Prop :=
  (∀ k, sys.subproblem1Coeff w k * Θ ^ 2 *
      (sys.gtHorizDistSq y k + sys.hMin ^ 2) ^ (sys.pathLossExp / 2) ≤ sys.maxPower k) ∧
  (sys.maxGtHorizDistSq y ≤ sys.hMin ^ 2 * Real.tan Θ ^ 2) ∧
  (sys.thetaMin ≤ Θ ∧ Θ ≤ sys.thetaMax)

theorem isCase1Feasible_iff_isSubproblem1Feasible {y : EuclideanSpace ℝ (Fin 2)} {w : Fin K → ℝ}
    {Θ : ℝ} :
    sys.IsCase1Feasible y w Θ ↔ sys.IsSubproblem1Feasible y w sys.hMin Θ := by
  unfold IsCase1Feasible IsSubproblem1Feasible
  have hh : sys.hMin ≤ sys.hMin ∧ sys.hMin ≤ sys.hMax := ⟨le_rfl, sys.hHBounds⟩
  tauto

/-- Candidate optimal half-beamwidth `\Theta^* = \max\{\arctan(\sqrt{D_{\max}} / H_{\min}),
\Theta_{\min}\}` in Case 1 (Eq. (9)). -/
noncomputable def case1OptTheta (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max (Real.arctan (Real.sqrt (sys.maxGtHorizDistSq y) / sys.hMin)) sys.thetaMin

theorem case1OptTheta_def (y : EuclideanSpace ℝ (Fin 2)) :
    sys.case1OptTheta y =
      max (Real.arctan (Real.sqrt (sys.maxGtHorizDistSq y) / sys.hMin)) sys.thetaMin := by
  unfold case1OptTheta
  rfl

/-- Upper bound `\min\{\min_k \sqrt{P_k / (A_k (D_k + H_{\min}^2)^{\alpha/2})}, \Theta_{\max}\}`
in the Case 1 feasibility criterion (10). -/
noncomputable def case1ThetaUpperBound (y : EuclideanSpace ℝ (Fin 2)) (w : Fin K → ℝ) : ℝ :=
  min (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, sys.hK⟩⟩) fun k ↦
    Real.sqrt (sys.maxPower k /
      (sys.subproblem1Coeff w k * (sys.gtHorizDistSq y k + sys.hMin ^ 2) ^
        (sys.pathLossExp / 2))))
    sys.thetaMax

theorem case1ThetaUpperBound_def (y : EuclideanSpace ℝ (Fin 2)) (w : Fin K → ℝ) :
    sys.case1ThetaUpperBound y w =
      min (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, sys.hK⟩⟩) fun k ↦
        Real.sqrt (sys.maxPower k /
          (sys.subproblem1Coeff w k * (sys.gtHorizDistSq y k + sys.hMin ^ 2) ^
            (sys.pathLossExp / 2))))
        sys.thetaMax := by
  unfold case1ThetaUpperBound
  rfl

private lemma arctan_le_iff_le_tan {c Θ : ℝ} (hΘ1 : -(Real.pi / 2) < Θ)
    (hΘ2 : Θ < Real.pi / 2) :
    Real.arctan c ≤ Θ ↔ c ≤ Real.tan Θ := by
  calc
    Real.arctan c ≤ Θ ↔ Real.arctan c ≤ Real.arctan (Real.tan Θ) := by
      rw [Real.arctan_tan hΘ1 hΘ2]
    _ ↔ c ≤ Real.tan Θ := Real.arctan_le_arctan_iff

private lemma le_arctan_iff_tan_le {c Θ : ℝ} (hΘ1 : -(Real.pi / 2) < Θ)
    (hΘ2 : Θ < Real.pi / 2) :
    Θ ≤ Real.arctan c ↔ Real.tan Θ ≤ c := by
  calc
    Θ ≤ Real.arctan c ↔ Real.arctan (Real.tan Θ) ≤ Real.arctan c := by
      rw [Real.arctan_tan hΘ1 hΘ2]
    _ ↔ Real.tan Θ ≤ c := Real.arctan_le_arctan_iff

/-- Exact interval characterization of Case 1 feasibility: `\Theta` is feasible for
Problem (8) if and only if `\Theta^* \le \Theta \le \Theta_{\mathrm{ub}}`. -/
theorem isCase1Feasible_iff_mem_Icc {y : EuclideanSpace ℝ (Fin 2)} {w : Fin K → ℝ}
    (hw : ∀ k, 0 < w k) {Θ : ℝ} :
    sys.IsCase1Feasible y w Θ ↔
      sys.case1OptTheta y ≤ Θ ∧ Θ ≤ sys.case1ThetaUpperBound y w := by
  have hUpperLeMax : sys.case1ThetaUpperBound y w ≤ sys.thetaMax := by
    rw [case1ThetaUpperBound_def]
    exact min_le_right _ _
  have hOptGeMin : sys.thetaMin ≤ sys.case1OptTheta y := by
    rw [case1OptTheta_def]
    exact le_max_right _ _
  constructor
  · intro hf
    have hΘpos : 0 < Θ := lt_of_lt_of_le sys.hThetaMin hf.2.2.1
    have hΘpi : Θ < Real.pi / 2 := lt_of_le_of_lt hf.2.2.2 sys.hThetaMax
    have htan : 0 < Real.tan Θ := tan_pos_of_Ioo hΘpos hΘpi
    have hcov_sqrt : Real.sqrt (sys.maxGtHorizDistSq y) / sys.hMin ≤ Real.tan Θ := by
      rw [div_le_iff₀ sys.hHMin]
      have hsq : (Real.sqrt (sys.maxGtHorizDistSq y)) ^ 2 ≤ (Real.tan Θ * sys.hMin) ^ 2 := by
        rw [Real.sq_sqrt (sys.maxGtHorizDistSq_nonneg y)]
        linarith [hf.2.1]
      nlinarith [Real.sqrt_nonneg (sys.maxGtHorizDistSq y), mul_pos htan sys.hHMin]
    have harctan : Real.arctan (Real.sqrt (sys.maxGtHorizDistSq y) / sys.hMin) ≤ Θ :=
      (arctan_le_iff_le_tan (lt_trans (neg_lt_zero.mpr (div_pos Real.pi_pos two_pos)) hΘpos)
        hΘpi).mpr hcov_sqrt
    have hlow : sys.case1OptTheta y ≤ Θ := by
      rw [case1OptTheta_def]
      exact max_le harctan hf.2.2.1
    have hhigh : Θ ≤ sys.case1ThetaUpperBound y w := by
      rw [case1ThetaUpperBound_def]
      refine le_min ?_ hf.2.2.2
      rw [Finset.le_inf'_iff]
      intro k _
      set Ck : ℝ := sys.subproblem1Coeff w k *
        (sys.gtHorizDistSq y k + sys.hMin ^ 2) ^ (sys.pathLossExp / 2)
      have hCk : 0 < Ck := by
        have := sys.subproblem1Coeff_pos hw k
        have := sys.gtHorizDistSq_nonneg y k
        have := sys.hHMin
        positivity
      rw [Real.le_sqrt hΘpos.le (div_nonneg (sys.hP k).le hCk.le), le_div_iff₀ hCk]
      linarith [hf.1 k]
    exact ⟨hlow, hhigh⟩
  · rintro ⟨hlow, hhigh⟩
    have hΘmin : sys.thetaMin ≤ Θ := le_trans hOptGeMin hlow
    have hΘmax : Θ ≤ sys.thetaMax := le_trans hhigh hUpperLeMax
    have hΘpos : 0 < Θ := lt_of_lt_of_le sys.hThetaMin hΘmin
    have hΘpi : Θ < Real.pi / 2 := lt_of_le_of_lt hΘmax sys.hThetaMax
    have htan : 0 < Real.tan Θ := tan_pos_of_Ioo hΘpos hΘpi
    have harctan : Real.arctan (Real.sqrt (sys.maxGtHorizDistSq y) / sys.hMin) ≤ Θ := by
      rw [case1OptTheta_def] at hlow
      exact le_trans (le_max_left _ _) hlow
    have hdiv : Real.sqrt (sys.maxGtHorizDistSq y) / sys.hMin ≤ Real.tan Θ :=
      (arctan_le_iff_le_tan (lt_trans (neg_lt_zero.mpr (div_pos Real.pi_pos two_pos)) hΘpos)
        hΘpi).mp harctan
    have hcov : sys.maxGtHorizDistSq y ≤ sys.hMin ^ 2 * Real.tan Θ ^ 2 := by
      rw [div_le_iff₀ sys.hHMin] at hdiv
      calc
        sys.maxGtHorizDistSq y = (Real.sqrt (sys.maxGtHorizDistSq y)) ^ 2 :=
          (Real.sq_sqrt (sys.maxGtHorizDistSq_nonneg y)).symm
        _ ≤ (Real.tan Θ * sys.hMin) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hdiv 2
        _ = sys.hMin ^ 2 * Real.tan Θ ^ 2 := by ring
    have hpow : ∀ k, sys.subproblem1Coeff w k * Θ ^ 2 *
        (sys.gtHorizDistSq y k + sys.hMin ^ 2) ^ (sys.pathLossExp / 2) ≤ sys.maxPower k := by
      intro k
      rw [case1ThetaUpperBound_def] at hhigh
      have hinf : Θ ≤ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, sys.hK⟩⟩) fun j ↦
          Real.sqrt (sys.maxPower j /
            (sys.subproblem1Coeff w j * (sys.gtHorizDistSq y j + sys.hMin ^ 2) ^
              (sys.pathLossExp / 2))) :=
        le_trans hhigh (min_le_left _ _)
      rw [Finset.le_inf'_iff] at hinf
      have hk_le := hinf k (Finset.mem_univ k)
      set Ck : ℝ := sys.subproblem1Coeff w k *
        (sys.gtHorizDistSq y k + sys.hMin ^ 2) ^ (sys.pathLossExp / 2)
      have hCk : 0 < Ck := by
        have := sys.subproblem1Coeff_pos hw k
        have := sys.gtHorizDistSq_nonneg y k
        have := sys.hHMin
        positivity
      rw [Real.le_sqrt hΘpos.le (div_nonneg (sys.hP k).le hCk.le), le_div_iff₀ hCk] at hk_le
      linarith
    exact ⟨hpow, hcov, hΘmin, hΘmax⟩

/-- Feasibility characterization (10) for Case 1 (Problem (8)). -/
theorem case1_feasible_iff {y : EuclideanSpace ℝ (Fin 2)} {w : Fin K → ℝ}
    (hw : ∀ k, 0 < w k) :
    (∃ Θ, sys.IsCase1Feasible y w Θ) ↔
      sys.case1OptTheta y ≤ sys.case1ThetaUpperBound y w := by
  constructor
  · rintro ⟨Θ, hf⟩
    obtain ⟨hlow, hhigh⟩ := (sys.isCase1Feasible_iff_mem_Icc hw).mp hf
    exact le_trans hlow hhigh
  · intro hle
    exact ⟨sys.case1OptTheta y, (sys.isCase1Feasible_iff_mem_Icc hw).mpr ⟨le_rfl, hle⟩⟩

/-- Global optimality of `\Theta^*` (`case1OptTheta y`) in Case 1 (Problem (8)): for any
Case-1 feasible `\Theta`, `\Theta^*` is Case-1 feasible, satisfies `\Theta^* \le \Theta`, and
minimizes both `\Theta` and the Case-1 objective `subproblem1Obj y w H_{\min} \Theta`. -/
theorem case1_isGlobalMin {y : EuclideanSpace ℝ (Fin 2)} {w : Fin K → ℝ}
    (hw : ∀ k, 0 < w k) {Θ : ℝ} (hf : sys.IsCase1Feasible y w Θ) :
    sys.IsCase1Feasible y w (sys.case1OptTheta y) ∧
    sys.case1OptTheta y ≤ Θ ∧
    sys.subproblem1Obj y w sys.hMin (sys.case1OptTheta y) ≤ sys.subproblem1Obj y w sys.hMin Θ ∧
    (sys.case1OptTheta y < Θ →
      sys.subproblem1Obj y w sys.hMin (sys.case1OptTheta y) <
        sys.subproblem1Obj y w sys.hMin Θ) := by
  obtain ⟨hlow, hhigh⟩ := (sys.isCase1Feasible_iff_mem_Icc hw).mp hf
  have hf_star : sys.IsCase1Feasible y w (sys.case1OptTheta y) :=
    (sys.isCase1Feasible_iff_mem_Icc hw).mpr ⟨le_rfl, le_trans hlow hhigh⟩
  have hstar_pos : 0 < sys.case1OptTheta y := by
    rw [case1OptTheta_def]
    exact lt_of_lt_of_le sys.hThetaMin (le_max_right _ _)
  have hobj_le :
      sys.subproblem1Obj y w sys.hMin (sys.case1OptTheta y) ≤
        sys.subproblem1Obj y w sys.hMin Θ := by
    rw [subproblem1Obj_def, subproblem1Obj_def]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hAk : 0 < sys.subproblem1Coeff w k := sys.subproblem1Coeff_pos hw k
    have hdist : 0 < (sys.gtHorizDistSq y k + sys.hMin ^ 2) ^ (sys.pathLossExp / 2) := by
      have := sys.gtHorizDistSq_nonneg y k
      have := sys.hHMin
      positivity
    have hsq : (sys.case1OptTheta y) ^ 2 ≤ Θ ^ 2 :=
      pow_le_pow_left₀ hstar_pos.le hlow 2
    gcongr
  refine ⟨hf_star, hlow, hobj_le, fun hlt ↦ ?_⟩
  rw [subproblem1Obj_def, subproblem1Obj_def]
  refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, sys.hK⟩⟩) fun k _ ↦ ?_
  have hAk : 0 < sys.subproblem1Coeff w k := sys.subproblem1Coeff_pos hw k
  have hdist : 0 < (sys.gtHorizDistSq y k + sys.hMin ^ 2) ^ (sys.pathLossExp / 2) := by
    have := sys.gtHorizDistSq_nonneg y k
    have := sys.hHMin
    positivity
  have hsq : (sys.case1OptTheta y) ^ 2 < Θ ^ 2 :=
    pow_lt_pow_left₀ hlt hstar_pos.le (by norm_num)
  have hmul : 0 < sys.subproblem1Coeff w k *
      (sys.gtHorizDistSq y k + sys.hMin ^ 2) ^ (sys.pathLossExp / 2) := mul_pos hAk hdist
  nlinarith

/-- Whenever `H^*(\Theta) = H_{\min}` at a feasible `(H, \Theta)` of Problem (6), the
Case-1 solution `(H_{\min}, \Theta^*)` is feasible for Problem (6) and achieves at most
the objective value of `(H, \Theta)`. -/
theorem case1_beats_subproblem1_of_optAltitude_eq_hMin {y : EuclideanSpace ℝ (Fin 2)}
    {w : Fin K → ℝ} (hw : ∀ k, 0 < w k) {H Θ : ℝ} (hf : sys.IsSubproblem1Feasible y w H Θ)
    (hh : sys.optAltitude y Θ = sys.hMin) :
    sys.IsSubproblem1Feasible y w sys.hMin (sys.case1OptTheta y) ∧
    sys.subproblem1Obj y w sys.hMin (sys.case1OptTheta y) ≤ sys.subproblem1Obj y w H Θ := by
  obtain ⟨hf_optH, _, hobj1, _⟩ := sys.optAltitude_feasible_and_le hw hf
  rw [hh] at hf_optH hobj1
  have hf_c1 : sys.IsCase1Feasible y w Θ :=
    sys.isCase1Feasible_iff_isSubproblem1Feasible.mpr hf_optH
  obtain ⟨hf_star, _, hobj2, _⟩ := sys.case1_isGlobalMin hw hf_c1
  exact ⟨sys.isCase1Feasible_iff_isSubproblem1Feasible.mp hf_star, le_trans hobj2 hobj1⟩

/-! ### Case 2 (Problem (11)) and Special Case `\alpha = 2` -/

/-- Feasibility predicate for Case 2 (`H = \sqrt{D_{\max}} / \tan\Theta`, Problem (11) with
the upper altitude constraint `H^* \le H_{\max}` from (6d) restored). -/
def IsCase2Feasible (y : EuclideanSpace ℝ (Fin 2)) (w : Fin K → ℝ) (Θ : ℝ) : Prop :=
  (∀ k, sys.subproblem1Coeff w k * Θ ^ 2 *
      (sys.gtHorizDistSq y k + sys.maxGtHorizDistSq y / Real.tan Θ ^ 2) ^
        (sys.pathLossExp / 2) ≤ sys.maxPower k) ∧
  (sys.hMin ^ 2 * Real.tan Θ ^ 2 ≤ sys.maxGtHorizDistSq y) ∧
  (sys.maxGtHorizDistSq y ≤ sys.hMax ^ 2 * Real.tan Θ ^ 2) ∧
  (sys.thetaMin ≤ Θ ∧ Θ ≤ sys.thetaMax)

/-- Exact equivalence between Case-2 feasibility and Problem (6) feasibility along
`H = \sqrt{D_{\max}} / \tan\Theta`. -/
theorem isCase2Feasible_iff_isSubproblem1Feasible {y : EuclideanSpace ℝ (Fin 2)}
    {w : Fin K → ℝ} {Θ : ℝ} :
    sys.IsCase2Feasible y w Θ ↔
      sys.IsSubproblem1Feasible y w (Real.sqrt (sys.maxGtHorizDistSq y) / Real.tan Θ) Θ := by
  unfold IsCase2Feasible IsSubproblem1Feasible
  constructor
  · rintro ⟨hp, hmin_cov, hmax_cov, hθmin, hθmax⟩
    have hΘpos : 0 < Θ := lt_of_lt_of_le sys.hThetaMin hθmin
    have hΘpi : Θ < Real.pi / 2 := lt_of_le_of_lt hθmax sys.hThetaMax
    have htan : 0 < Real.tan Θ := tan_pos_of_Ioo hΘpos hΘpi
    have hsqH : (Real.sqrt (sys.maxGtHorizDistSq y) / Real.tan Θ) ^ 2 =
        sys.maxGtHorizDistSq y / Real.tan Θ ^ 2 := by
      rw [div_pow, Real.sq_sqrt (sys.maxGtHorizDistSq_nonneg y)]
    have hHmax_pos : 0 < sys.hMax := lt_of_lt_of_le sys.hHMin sys.hHBounds
    refine ⟨fun k ↦ by simpa only [hsqH] using hp k, ?_, ⟨?_, ?_⟩, hθmin, hθmax⟩
    · rw [hsqH, div_mul_cancel₀ _ (sq_pos_of_pos htan).ne']
    · rw [le_div_iff₀ htan]
      have hsq : (sys.hMin * Real.tan Θ) ^ 2 ≤ (Real.sqrt (sys.maxGtHorizDistSq y)) ^ 2 := by
        rw [Real.sq_sqrt (sys.maxGtHorizDistSq_nonneg y)]
        linarith
      nlinarith [Real.sqrt_nonneg (sys.maxGtHorizDistSq y), mul_pos sys.hHMin htan]
    · rw [div_le_iff₀ htan]
      have hsq : (Real.sqrt (sys.maxGtHorizDistSq y)) ^ 2 ≤ (sys.hMax * Real.tan Θ) ^ 2 := by
        rw [Real.sq_sqrt (sys.maxGtHorizDistSq_nonneg y)]
        linarith
      nlinarith [Real.sqrt_nonneg (sys.maxGtHorizDistSq y), mul_pos hHmax_pos htan]
  · rintro ⟨hp, _, ⟨hHmin_le, hHmax_ge⟩, hθmin, hθmax⟩
    have hΘpos : 0 < Θ := lt_of_lt_of_le sys.hThetaMin hθmin
    have hΘpi : Θ < Real.pi / 2 := lt_of_le_of_lt hθmax sys.hThetaMax
    have htan : 0 < Real.tan Θ := tan_pos_of_Ioo hΘpos hΘpi
    have hsqH : (Real.sqrt (sys.maxGtHorizDistSq y) / Real.tan Θ) ^ 2 =
        sys.maxGtHorizDistSq y / Real.tan Θ ^ 2 := by
      rw [div_pow, Real.sq_sqrt (sys.maxGtHorizDistSq_nonneg y)]
    refine ⟨fun k ↦ by simpa only [← hsqH] using hp k, ?_, ?_, hθmin, hθmax⟩
    · rw [le_div_iff₀ htan] at hHmin_le
      calc
        sys.hMin ^ 2 * Real.tan Θ ^ 2 = (sys.hMin * Real.tan Θ) ^ 2 := by ring
        _ ≤ (Real.sqrt (sys.maxGtHorizDistSq y)) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg sys.hHMin.le htan.le) hHmin_le 2
        _ = sys.maxGtHorizDistSq y := Real.sq_sqrt (sys.maxGtHorizDistSq_nonneg y)
    · rw [div_le_iff₀ htan] at hHmax_ge
      calc
        sys.maxGtHorizDistSq y = (Real.sqrt (sys.maxGtHorizDistSq y)) ^ 2 :=
          (Real.sq_sqrt (sys.maxGtHorizDistSq_nonneg y)).symm
        _ ≤ (sys.hMax * Real.tan Θ) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hHmax_ge 2
        _ = sys.hMax ^ 2 * Real.tan Θ ^ 2 := by ring

/-- On any Case-2 feasible half-beamwidth `\Theta`, the optimal altitude Eq. (7) equals
`\sqrt{D_{\max}} / \tan\Theta`. -/
theorem optAltitude_eq_case2_of_isCase2Feasible {y : EuclideanSpace ℝ (Fin 2)}
    {w : Fin K → ℝ} {Θ : ℝ} (hf : sys.IsCase2Feasible y w Θ) :
    sys.optAltitude y Θ = Real.sqrt (sys.maxGtHorizDistSq y) / Real.tan Θ := by
  have hf1 := sys.isCase2Feasible_iff_isSubproblem1Feasible.mp hf
  rw [optAltitude_def, max_eq_left hf1.2.2.1.1]

theorem maxGtHorizDistSq_pos_of_isCase2Feasible {y : EuclideanSpace ℝ (Fin 2)} {w : Fin K → ℝ}
    {Θ : ℝ} (hf : sys.IsCase2Feasible y w Θ) :
    0 < sys.maxGtHorizDistSq y := by
  have hΘpos : 0 < Θ := lt_of_lt_of_le sys.hThetaMin hf.2.2.2.1
  have hΘpi : Θ < Real.pi / 2 := lt_of_le_of_lt hf.2.2.2.2 sys.hThetaMax
  have htan : 0 < Real.tan Θ := tan_pos_of_Ioo hΘpos hΘpi
  have hHMin : 0 < sys.hMin := sys.hHMin
  exact lt_of_lt_of_le (by positivity) hf.2.1

/-- Per-terminal beamwidth objective factor `f_k(x) = x^2 (D_k + D_{\max} / \tan^2 x)` for
`\alpha = 2` in Section III.A. -/
noncomputable def beamObjTerm (D_k D_max x : ℝ) : ℝ :=
  x ^ 2 * (D_k + D_max / Real.tan x ^ 2)

theorem beamObjTerm_def (D_k D_max x : ℝ) :
    beamObjTerm D_k D_max x = x ^ 2 * (D_k + D_max / Real.tan x ^ 2) := by
  unfold beamObjTerm
  rfl

/-- Auxiliary function `h_1(x) = (\cot x - x - x \cot^2 x)\cot x` in Section III.A. -/
noncomputable def auxH1 (x : ℝ) : ℝ :=
  ((Real.tan x)⁻¹ - x - x * ((Real.tan x)⁻¹) ^ 2) * (Real.tan x)⁻¹

theorem auxH1_def (x : ℝ) :
    auxH1 x = ((Real.tan x)⁻¹ - x - x * ((Real.tan x)⁻¹) ^ 2) * (Real.tan x)⁻¹ := by
  unfold auxH1
  rfl

/-- Auxiliary function `h_2(x) = x + 2 x \cos^2 x - \frac{3}{2} \sin(2x)` in Section III.A. -/
noncomputable def auxH2 (x : ℝ) : ℝ :=
  x + 2 * x * Real.cos x ^ 2 - (3 / 2) * Real.sin (2 * x)

theorem auxH2_def (x : ℝ) :
    auxH2 x = x + 2 * x * Real.cos x ^ 2 - (3 / 2) * Real.sin (2 * x) := by
  unfold auxH2
  rfl

private lemma sin_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) : 0 < Real.sin x :=
  Real.sin_pos_of_mem_Ioo (Set.Ioo_subset_Ioo_right (div_le_self Real.pi_pos.le one_le_two) hx)

private lemma cos_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) : 0 < Real.cos x :=
  Real.cos_pos_of_mem_Ioo (Set.Ioo_subset_Ioo_left
    (neg_nonpos.mpr (div_pos Real.pi_pos two_pos).le) hx)

/-- Derivative formula (17) for `h_2`:
`h_2'(x) = -4 (x \cos x - \sin x) \sin x`. -/
theorem hasDerivAt_auxH2 (x : ℝ) :
    HasDerivAt auxH2 (-4 * (x * Real.cos x - Real.sin x) * Real.sin x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id' x
  have h2a : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
    simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
  have hcos : HasDerivAt Real.cos (-Real.sin x) x := Real.hasDerivAt_cos x
  have hcos2 : HasDerivAt (fun t : ℝ ↦ Real.cos t ^ 2) (2 * Real.cos x * (-Real.sin x)) x := by
    simpa using hcos.fun_pow 2
  have h2b : HasDerivAt (fun t : ℝ ↦ 2 * t * Real.cos t ^ 2)
      (2 * Real.cos x ^ 2 + 2 * x * (2 * Real.cos x * (-Real.sin x))) x :=
    h2a.fun_mul hcos2
  have hsin2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t)) (Real.cos (2 * x) * 2) x :=
    (Real.hasDerivAt_sin (2 * x)).comp x h2a
  have h3 : HasDerivAt (fun t : ℝ ↦ (3 / 2 : ℝ) * Real.sin (2 * t))
      ((3 / 2 : ℝ) * (Real.cos (2 * x) * 2)) x :=
    hsin2.const_mul (3 / 2 : ℝ)
  have heq : auxH2 = fun t : ℝ ↦ t + 2 * t * Real.cos t ^ 2 - (3 / 2) * Real.sin (2 * t) := by
    ext t
    exact auxH2_def t
  rw [heq]
  refine ((h1.fun_add h2b).fun_sub h3).congr_deriv ?_
  have hc2 : Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1 := Real.cos_two_mul x
  have hsc : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  rw [hc2]
  linear_combination -4 * hsc

private lemma hasDerivAt_inv_tan {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    HasDerivAt (fun t : ℝ ↦ (Real.tan t)⁻¹) (-((Real.sin x)⁻¹ ^ 2)) x := by
  have hsin := sin_pos_of_mem_Ioo hx
  have hcos := cos_pos_of_mem_Ioo hx
  have htan : 0 < Real.tan x := tan_pos_of_Ioo hx.1 hx.2
  have hd := (Real.hasDerivAt_tan hcos.ne').inv htan.ne'
  refine hd.congr_deriv ?_
  rw [Real.tan_eq_sin_div_cos]
  field_simp [hsin.ne', hcos.ne']

/-- Derivative formula (16) for `h_1`:
`h_1'(x) = (\sin x)^{-4} h_2(x)` for `x \in (0, \pi / 2)`. -/
theorem hasDerivAt_auxH1 {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    HasDerivAt auxH1 ((Real.sin x)⁻¹ ^ 4 * auxH2 x) x := by
  have hsin := sin_pos_of_mem_Ioo hx
  have hcos := cos_pos_of_mem_Ioo hx
  have hcot := hasDerivAt_inv_tan hx
  have hcot2 : HasDerivAt (fun t : ℝ ↦ ((Real.tan t)⁻¹) ^ 2)
      (2 * (Real.tan x)⁻¹ * (-((Real.sin x)⁻¹ ^ 2))) x := by
    simpa [Real.cot] using hcot.fun_pow 2
  have hxcot2 : HasDerivAt (fun t : ℝ ↦ t * ((Real.tan t)⁻¹) ^ 2)
      (1 * ((Real.tan x)⁻¹) ^ 2 + x * (2 * (Real.tan x)⁻¹ * (-((Real.sin x)⁻¹ ^ 2)))) x :=
    (hasDerivAt_id' x).fun_mul hcot2
  have hu : HasDerivAt (fun t : ℝ ↦ (Real.tan t)⁻¹ - t - t * ((Real.tan t)⁻¹) ^ 2)
      (-((Real.sin x)⁻¹ ^ 2) - 1 -
        (1 * ((Real.tan x)⁻¹) ^ 2 + x * (2 * (Real.tan x)⁻¹ * (-((Real.sin x)⁻¹ ^ 2))))) x :=
    (hcot.fun_sub (hasDerivAt_id' x)).fun_sub hxcot2
  have heq : auxH1 = fun t : ℝ ↦
      ((Real.tan t)⁻¹ - t - t * ((Real.tan t)⁻¹) ^ 2) * (Real.tan t)⁻¹ := by
    ext t
    exact auxH1_def t
  rw [heq]
  refine (hu.fun_mul hcot).congr_deriv ?_
  rw [auxH2_def, Real.tan_eq_sin_div_cos, Real.sin_two_mul]
  have hsc : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  have hcot_eq : (Real.sin x / Real.cos x)⁻¹ = Real.cos x / Real.sin x := inv_div _ _
  rw [hcot_eq]
  field_simp [hsin.ne', hcos.ne']
  linear_combination (-Real.cos x * Real.sin x + x) * hsc

/-- Derivative formula (15) for `f_k`:
`f_k'(x) = 2 x (D_k + D_{\max} h_1(x))` for `x \in (0, \pi / 2)`. -/
theorem hasDerivAt_beamObjTerm (D_k D_max : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    HasDerivAt (beamObjTerm D_k D_max) (2 * x * (D_k + D_max * auxH1 x)) x := by
  have hsin := sin_pos_of_mem_Ioo hx
  have hcos := cos_pos_of_mem_Ioo hx
  have hx2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_id' x).fun_pow 2
  have hcot := hasDerivAt_inv_tan hx
  have hcot2 : HasDerivAt (fun t : ℝ ↦ ((Real.tan t)⁻¹) ^ 2)
      (2 * (Real.tan x)⁻¹ * (-((Real.sin x)⁻¹ ^ 2))) x := by
    simpa [Real.cot] using hcot.fun_pow 2
  have hinner : HasDerivAt (fun t : ℝ ↦ D_k + D_max * ((Real.tan t)⁻¹) ^ 2)
      (D_max * (2 * (Real.tan x)⁻¹ * (-((Real.sin x)⁻¹ ^ 2)))) x :=
    (hcot2.const_mul D_max).const_add D_k
  have htot := hx2.fun_mul hinner
  have hcongr : (fun t : ℝ ↦ t ^ 2 * (D_k + D_max * ((Real.tan t)⁻¹) ^ 2)) =
      beamObjTerm D_k D_max := by
    ext t
    rw [beamObjTerm_def, div_eq_mul_inv, inv_pow]
  rw [hcongr] at htot
  refine htot.congr_deriv ?_
  rw [auxH1_def, Real.tan_eq_sin_div_cos]
  have hsc : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  have hcot_eq : (Real.sin x / Real.cos x)⁻¹ = Real.cos x / Real.sin x := inv_div _ _
  rw [hcot_eq]
  field_simp [hsin.ne', hcos.ne']
  linear_combination x ^ 2 * D_max * Real.cos x * hsc

/-- Positivity of `h_2(x)` on `(0, \pi / 2)` via `x < \tan x`. -/
theorem auxH2_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < auxH2 x := by
  have hmono : StrictMonoOn auxH2 (Set.Icc 0 x) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x) ?_ ?_
    · rw [show auxH2 = fun t ↦ t + 2 * t * Real.cos t ^ 2 - (3 / 2) * Real.sin (2 * t) by
        ext t; exact auxH2_def t]
      fun_prop
    · intro t ht
      rw [interior_Icc] at ht
      have ht_mem : t ∈ Set.Ioo 0 (Real.pi / 2) := ⟨ht.1, lt_trans ht.2 hx.2⟩
      rw [(hasDerivAt_auxH2 t).deriv]
      have hsin := sin_pos_of_mem_Ioo ht_mem
      have hcos := cos_pos_of_mem_Ioo ht_mem
      have hlt_tan : t < Real.tan t := Real.lt_tan ht_mem.1 ht_mem.2
      rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos] at hlt_tan
      nlinarith
  have h0 : auxH2 0 = 0 := by
    rw [auxH2_def]
    simp
  rw [← h0]
  exact hmono ⟨le_rfl, hx.1.le⟩ ⟨hx.1.le, le_rfl⟩ hx.1

/-- Strict monotonicity of `h_1` on `(0, \pi / 2)`. -/
theorem strictMonoOn_auxH1 : StrictMonoOn auxH1 (Set.Ioo 0 (Real.pi / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 (Real.pi / 2)) ?_ ?_
  · intro x hx
    exact HasDerivAt.continuousAt (hasDerivAt_auxH1 hx) |>.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hasDerivAt_auxH1 hx).deriv]
    have hsin := sin_pos_of_mem_Ioo hx
    have hh2 : 0 < auxH2 x := auxH2_pos_of_mem_Ioo hx
    positivity

private lemma auxH1_eq_trig {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    auxH1 x = (Real.sin x * Real.cos x - x) * Real.cos x / Real.sin x ^ 3 := by
  have hsin := sin_pos_of_mem_Ioo hx
  have hcos := cos_pos_of_mem_Ioo hx
  rw [auxH1_def, Real.tan_eq_sin_div_cos]
  have hsc : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  have hcot_eq : (Real.sin x / Real.cos x)⁻¹ = Real.cos x / Real.sin x := inv_div _ _
  rw [hcot_eq]
  field_simp [hsin.ne', hcos.ne']
  linear_combination -x * hsc

private lemma sin_lt_sub_cube_add_fifth {u : ℝ} (hu : 0 < u) :
    Real.sin u < u - u ^ 3 / 6 + u ^ 5 / 120 := by
  let g1 : ℝ → ℝ := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24)
  have hg1_deriv : ∀ t : ℝ, HasDerivAt g1 (t - t ^ 3 / 6 - Real.sin t) t := by
    intro t
    have hd : HasDerivAt g1 (-Real.sin t - (0 - 2 * t / 2 + 4 * t ^ 3 / 24)) t := by
      unfold g1
      have hcos := Real.hasDerivAt_cos t
      have ht2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) (2 * t / 2) t := by
        simpa using ((hasDerivAt_id' t).fun_pow 2).div_const 2
      have ht4 : HasDerivAt (fun s : ℝ ↦ s ^ 4 / 24) (4 * t ^ 3 / 24) t := by
        simpa using ((hasDerivAt_id' t).fun_pow 4).div_const 24
      exact hcos.fun_sub (((hasDerivAt_const t (1 : ℝ)).fun_sub ht2).fun_add ht4)
    refine hd.congr_deriv ?_
    ring
  have hg1_anti : StrictAntiOn g1 (Set.Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) (by unfold g1; fun_prop) ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [(hg1_deriv t).deriv]
    linarith [Real.sin_gt_sub_cube ht]
  have hg1_neg : ∀ t : ℝ, 0 < t → Real.cos t < 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
    intro t ht
    have hlt := hg1_anti (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht.le ht
    have hg1_0 : g1 0 = 0 := by simp [g1]
    rw [hg1_0] at hlt
    linarith [show g1 t = Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24) from rfl]
  let g2 : ℝ → ℝ := fun t ↦ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t
  have hg2_deriv : ∀ t : ℝ, HasDerivAt g2 (1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) t := by
    intro t
    have hd : HasDerivAt g2 ((1 - 3 * t ^ 2 / 6 + 5 * t ^ 4 / 120) - Real.cos t) t := by
      unfold g2
      have ht3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 6) (3 * t ^ 2 / 6) t := by
        simpa using ((hasDerivAt_id' t).fun_pow 3).div_const 6
      have ht5 : HasDerivAt (fun s : ℝ ↦ s ^ 5 / 120) (5 * t ^ 4 / 120) t := by
        simpa using ((hasDerivAt_id' t).fun_pow 5).div_const 120
      exact (((hasDerivAt_id' t).fun_sub ht3).fun_add ht5).fun_sub (Real.hasDerivAt_sin t)
    refine hd.congr_deriv ?_
    ring
  have hg2_mono : StrictMonoOn g2 (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by unfold g2; fun_prop) ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [(hg2_deriv t).deriv]
    linarith [hg1_neg t ht]
  have hlt := hg2_mono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hu.le hu
  have hg2_0 : g2 0 = 0 := by simp [g2]
  rw [hg2_0] at hlt
  linarith [show g2 u = (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u from rfl]

/-- Right-hand limit at `0`: `\lim_{x \to 0^+} h_1(x) = -2/3`. -/
theorem tendsto_auxH1_zero :
    Filter.Tendsto auxH1 (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(2 / 3))) := by
  have hIoo : Set.Ioo 0 (Real.pi / 2) ∈ nhdsWithin 0 (Set.Ioi 0) :=
    Ioo_mem_nhdsGT (div_pos Real.pi_pos two_pos)
  have h_quot : Filter.Tendsto (fun x : ℝ ↦ (Real.sin x * Real.cos x - x) / x ^ 3)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(2 / 3))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (f := fun x : ℝ ↦ (Real.sin x * Real.cos x - x) / x ^ 3)
      (g := fun _ : ℝ ↦ -(2 / 3 : ℝ))
      (h := fun x : ℝ ↦ -(2 / 3 : ℝ) + (2 / 15 : ℝ) * x ^ 2)
      tendsto_const_nhds ?_
      (Filter.eventually_of_mem self_mem_nhdsWithin fun x (hx : 0 < x) ↦ ?_)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun x (hx : 0 < x) ↦ ?_)
    · have h0 : Filter.Tendsto (fun x : ℝ ↦ -(2 / 3 : ℝ) + (2 / 15 : ℝ) * x ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(2 / 3) + (2 / 15) * 0 ^ 2)) :=
        (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
      simpa using h0
    · have hlow := Real.sin_gt_sub_cube (mul_pos two_pos hx)
      have hsc : Real.sin (2 * x) = 2 * Real.sin x * Real.cos x := Real.sin_two_mul x
      rw [le_div_iff₀ (pow_pos hx 3)]
      ring_nf at hlow hsc ⊢
      linarith
    · have hhigh := sin_lt_sub_cube_add_fifth (mul_pos two_pos hx)
      have hsc : Real.sin (2 * x) = 2 * Real.sin x * Real.cos x := Real.sin_two_mul x
      rw [div_le_iff₀ (pow_pos hx 3)]
      have h1 : Real.sin x * Real.cos x < x - (2 / 3) * x ^ 3 + (2 / 15) * x ^ 5 := by
        linear_combination (1 / 2 : ℝ) * hhigh - (1 / 2 : ℝ) * hsc
      nlinarith [sq_nonneg x]
  have h_sin_div : Filter.Tendsto (fun x : ℝ ↦ Real.sin x / x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hslope := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    simp only [Real.sin_zero, zero_add, sub_zero, Real.cos_zero, smul_eq_mul,
      inv_mul_eq_div] at hslope
    exact hslope.mono_left (nhdsWithin_mono 0 fun _ (hy : _ ∈ Set.Ioi (0 : ℝ)) ↦ hy.ne')
  have h_inv_cube : Filter.Tendsto (fun x : ℝ ↦ ((Real.sin x / x)⁻¹) ^ 3)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using (h_sin_div.inv₀ one_ne_zero).pow 3
  have h_cos : Filter.Tendsto Real.cos (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using (Real.continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds
  have h_prod := (h_quot.mul h_inv_cube).mul h_cos
  simp only [mul_one] at h_prod
  refine h_prod.congr' (Filter.eventually_of_mem hIoo fun x hx ↦ ?_)
  rw [auxH1_eq_trig hx]
  have hx0 : x ≠ 0 := hx.1.ne'
  have hsin0 : Real.sin x ≠ 0 := (sin_pos_of_mem_Ioo hx).ne'
  field_simp [hx0, hsin0]

/-- Left-hand limit at `\pi / 2`: `\lim_{x \to (\pi/2)^-} h_1(x) = 0`. -/
theorem tendsto_auxH1_pi_div_two :
    Filter.Tendsto auxH1 (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2))) (nhds 0) := by
  have hIoo : Set.Ioo 0 (Real.pi / 2) ∈ nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)) :=
    Ioo_mem_nhdsLT (div_pos Real.pi_pos two_pos)
  have hnum : Filter.Tendsto (fun x : ℝ ↦ (Real.sin x * Real.cos x - x) * Real.cos x)
      (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)))
      (nhds ((Real.sin (Real.pi / 2) * Real.cos (Real.pi / 2) - Real.pi / 2) *
        Real.cos (Real.pi / 2))) :=
    (Continuous.tendsto (by fun_prop) (Real.pi / 2)).mono_left nhdsWithin_le_nhds
  have hden : Filter.Tendsto (fun x : ℝ ↦ Real.sin x ^ 3)
      (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)))
      (nhds (Real.sin (Real.pi / 2) ^ 3)) :=
    (Continuous.tendsto (by fun_prop) (Real.pi / 2)).mono_left nhdsWithin_le_nhds
  simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, mul_zero] at hnum hden
  have hdiv := hnum.div hden (by norm_num)
  rw [zero_div] at hdiv
  exact hdiv.congr' (Filter.eventually_of_mem hIoo fun x hx ↦ (auxH1_eq_trig hx).symm)

/-- Range bound `-2/3 < h_1(x) < 0` for all `x \in (0, \pi / 2)`. -/
theorem auxH1_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 (Real.pi / 2)) :
    -(2 / 3) < auxH1 x ∧ auxH1 x < 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor
  · have hx2 : x / 2 ∈ Set.Ioo 0 (Real.pi / 2) := ⟨half_pos hx.1, by linarith [hx.1, hx.2]⟩
    have hlt : auxH1 (x / 2) < auxH1 x := strictMonoOn_auxH1 hx2 hx (half_lt_self hx.1)
    have hle : -(2 / 3) ≤ auxH1 (x / 2) := by
      refine le_of_tendsto tendsto_auxH1_zero ?_
      filter_upwards [Ioo_mem_nhdsGT (half_pos hx.1)] with z hz
      exact (strictMonoOn_auxH1 ⟨hz.1, lt_trans hz.2 hx2.2⟩ hx2 hz.2).le
    exact lt_of_le_of_lt hle hlt
  · let w : ℝ := (x + Real.pi / 2) / 2
    have hw : w ∈ Set.Ioo 0 (Real.pi / 2) :=
      ⟨by dsimp only [w]; linarith [hx.1], by dsimp only [w]; linarith [hx.2]⟩
    have hlt : auxH1 x < auxH1 w := strictMonoOn_auxH1 hx hw (by dsimp only [w]; linarith [hx.2])
    have hle : auxH1 w ≤ 0 := by
      refine ge_of_tendsto tendsto_auxH1_pi_div_two ?_
      filter_upwards [Ioo_mem_nhdsLT (show w < Real.pi / 2 by dsimp only [w]; linarith [hx.2])]
        with z hz
      exact (strictMonoOn_auxH1 hw ⟨lt_trans hw.1 hz.1, hz.2⟩ hz.1).le
    exact lt_of_lt_of_le hlt hle

/-- Part (a) of the `D_k - \frac{2}{3} D_{\max}` dichotomy: when `D_{\max} > 0` and
`\frac{2}{3} D_{\max} \le D_k`, `f_k(x)` is strictly increasing on `(0, \pi / 2)`. -/
theorem strictMonoOn_beamObjTerm_of_two_thirds_le {D_k D_max : ℝ} (hDmax : 0 < D_max)
    (hDk : (2 / 3) * D_max ≤ D_k) :
    StrictMonoOn (beamObjTerm D_k D_max) (Set.Ioo 0 (Real.pi / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 (Real.pi / 2)) ?_ ?_
  · intro x hx
    exact HasDerivAt.continuousAt (hasDerivAt_beamObjTerm D_k D_max hx) |>.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hasDerivAt_beamObjTerm D_k D_max hx).deriv]
    have hh1 := (auxH1_mem_Ioo hx).1
    have hpos : 0 < D_k + D_max * auxH1 x := by nlinarith
    exact mul_pos (mul_pos two_pos hx.1) hpos

/-- Boundary case `D_k = 0` with `D_{\max} > 0`: `f_k(x)` is strictly decreasing on
`(0, \pi / 2)`. -/
theorem strictAntiOn_beamObjTerm_of_zero {D_max : ℝ} (hDmax : 0 < D_max) :
    StrictAntiOn (beamObjTerm 0 D_max) (Set.Ioo 0 (Real.pi / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (Real.pi / 2)) ?_ ?_
  · intro x hx
    exact HasDerivAt.continuousAt (hasDerivAt_beamObjTerm 0 D_max hx) |>.continuousWithinAt
  · intro x hx
    rw [interior_Ioo] at hx
    rw [(hasDerivAt_beamObjTerm 0 D_max hx).deriv]
    have hh1 := (auxH1_mem_Ioo hx).2
    have hneg : 0 + D_max * auxH1 x < 0 := by nlinarith
    exact mul_neg_of_pos_of_neg (mul_pos two_pos hx.1) hneg

/-- Part (b) of the `D_k - \frac{2}{3} D_{\max}` dichotomy: when `0 < D_{\max}` and
`0 < D_k < \frac{2}{3} D_{\max}`, there exists a unique stationary point `x_k \in (0, \pi / 2)`
satisfying `D_k + D_{\max} h_1(x_k) = 0`, and `f_k` is strictly decreasing on `(0, x_k]` and
strictly increasing on `[x_k, \pi / 2)`. -/
theorem existsUnique_root_and_monotone_beamObjTerm {D_k D_max : ℝ} (hDmax : 0 < D_max)
    (hDk0 : 0 < D_k) (hDk : D_k < (2 / 3) * D_max) :
    ∃! x_k : ℝ, x_k ∈ Set.Ioo 0 (Real.pi / 2) ∧
      D_k + D_max * auxH1 x_k = 0 ∧
      StrictAntiOn (beamObjTerm D_k D_max) (Set.Ioc 0 x_k) ∧
      StrictMonoOn (beamObjTerm D_k D_max) (Set.Ico x_k (Real.pi / 2)) := by
  let g : ℝ → ℝ := fun x ↦ D_k + D_max * auxH1 x
  have hg_cont : ContinuousOn g (Set.Ioo 0 (Real.pi / 2)) := by
    intro x hx
    exact (continuousAt_const.add (continuousAt_const.mul
      (HasDerivAt.continuousAt (hasDerivAt_auxH1 hx)))).continuousWithinAt
  have hg_mono : StrictMonoOn g (Set.Ioo 0 (Real.pi / 2)) := by
    intro a ha b hb hab
    dsimp [g]
    exact add_lt_add_right (mul_lt_mul_of_pos_left (strictMonoOn_auxH1 ha hb hab) hDmax) D_k
  have hg_zero : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0))
      (nhds (D_k + D_max * (-(2 / 3)))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_auxH1_zero)
  have hg_pi2 : Filter.Tendsto g (nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)))
      (nhds (D_k + D_max * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_auxH1_pi_div_two)
  rw [mul_zero, add_zero] at hg_pi2
  have hIoo_0 : nhdsWithin 0 (Set.Ioi 0) ≤ Filter.principal (Set.Ioo 0 (Real.pi / 2)) :=
    Filter.le_principal_iff.mpr (Ioo_mem_nhdsGT (div_pos Real.pi_pos two_pos))
  have hIoo_pi2 : nhdsWithin (Real.pi / 2) (Set.Iio (Real.pi / 2)) ≤
      Filter.principal (Set.Ioo 0 (Real.pi / 2)) :=
    Filter.le_principal_iff.mpr (Ioo_mem_nhdsLT (div_pos Real.pi_pos two_pos))
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (D_k + D_max * (-(2 / 3))) D_k := ⟨by linarith, hDk0⟩
  obtain ⟨x_k, hx_k, hgx_k⟩ := isConnected_Ioo (div_pos Real.pi_pos two_pos)
    |>.isPreconnected.intermediate_value_Ioo hIoo_0 hIoo_pi2 hg_cont hg_zero hg_pi2 h0_mem
  have hanti : StrictAntiOn (beamObjTerm D_k D_max) (Set.Ioc 0 x_k) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 x_k) ?_ ?_
    · intro x hx
      exact HasDerivAt.continuousAt
        (hasDerivAt_beamObjTerm D_k D_max ⟨hx.1, lt_of_le_of_lt hx.2 hx_k.2⟩)
        |>.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      have hx_mem : x ∈ Set.Ioo 0 (Real.pi / 2) := ⟨hx.1, lt_trans hx.2 hx_k.2⟩
      rw [(hasDerivAt_beamObjTerm D_k D_max hx_mem).deriv]
      have hlt : auxH1 x < auxH1 x_k := strictMonoOn_auxH1 hx_mem hx_k hx.2
      have hg_neg : D_k + D_max * auxH1 x < 0 := by nlinarith
      exact mul_neg_of_pos_of_neg (mul_pos two_pos hx.1) hg_neg
  have hmono : StrictMonoOn (beamObjTerm D_k D_max) (Set.Ico x_k (Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico x_k (Real.pi / 2)) ?_ ?_
    · intro x hx
      exact HasDerivAt.continuousAt
        (hasDerivAt_beamObjTerm D_k D_max ⟨lt_of_lt_of_le hx_k.1 hx.1, hx.2⟩)
        |>.continuousWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      have hx_mem : x ∈ Set.Ioo 0 (Real.pi / 2) := ⟨lt_trans hx_k.1 hx.1, hx.2⟩
      rw [(hasDerivAt_beamObjTerm D_k D_max hx_mem).deriv]
      have hlt : auxH1 x_k < auxH1 x := strictMonoOn_auxH1 hx_k hx_mem hx.1
      have hg_pos : 0 < D_k + D_max * auxH1 x := by nlinarith
      exact mul_pos (mul_pos two_pos hx_mem.1) hg_pos
  refine ⟨x_k, ⟨hx_k, hgx_k, hanti, hmono⟩, ?_⟩
  rintro x' ⟨hx', hgx', _, _⟩
  rcases lt_trichotomy x' x_k with hlt | rfl | hgt
  · linarith [hg_mono hx' hx_k hlt]
  · rfl
  · linarith [hg_mono hx_k hx' hgt]

private lemma convex_combo_le_right {a b x₁ x₂ : ℝ} (ha : 0 ≤ a) (hab : a + b = 1) (h12 : x₁ ≤ x₂) :
    a * x₁ + b * x₂ ≤ x₂ := by
  have h1 : 0 ≤ a * (x₂ - x₁) := mul_nonneg ha (sub_nonneg.mpr h12)
  have h2 : a * x₁ + b * x₂ = x₂ - a * (x₂ - x₁) := by linear_combination x₂ * hab
  linarith

private lemma convex_combo_ge_left {a b x₁ x₂ : ℝ} (hb : 0 ≤ b) (hab : a + b = 1) (h12 : x₁ ≤ x₂) :
    x₁ ≤ a * x₁ + b * x₂ := by
  have h1 : 0 ≤ b * (x₂ - x₁) := mul_nonneg hb (sub_nonneg.mpr h12)
  have h2 : a * x₁ + b * x₂ = x₁ + b * (x₂ - x₁) := by linear_combination x₁ * hab
  linarith

/-- Convexity of each terminal's power sublevel set
`\{x \in (0, \pi / 2) \mid A_k f_k(x) \le P_k\}` for `\alpha = 2` (Eq. (18)). -/
theorem convex_beamObjTerm_sublevel {D_k D_max A_k P_k : ℝ} (hDmax : 0 < D_max)
    (hDk0 : 0 ≤ D_k) (hAk : 0 < A_k) :
    Convex ℝ {x ∈ Set.Ioo 0 (Real.pi / 2) | A_k * beamObjTerm D_k D_max x ≤ P_k} := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  have hx_mem : a * x₁ + b * x₂ ∈ Set.Ioo 0 (Real.pi / 2) :=
    convex_Ioo 0 (Real.pi / 2) hx₁.1 hx₂.1 ha hb hab
  refine ⟨hx_mem, ?_⟩
  have hle_of_val : ∀ {z : ℝ}, beamObjTerm D_k D_max (a * x₁ + b * x₂) ≤ beamObjTerm D_k D_max z →
      A_k * beamObjTerm D_k D_max z ≤ P_k →
      A_k * beamObjTerm D_k D_max (a * x₁ + b * x₂) ≤ P_k := by
    intro z hfz hPz
    nlinarith
  by_cases h1 : (2 / 3) * D_max ≤ D_k
  · have hmono := strictMonoOn_beamObjTerm_of_two_thirds_le hDmax h1
    rcases le_total x₁ x₂ with h12 | h21
    · exact hle_of_val (hmono.monotoneOn hx_mem hx₂.1 (convex_combo_le_right ha hab h12)) hx₂.2
    · exact hle_of_val (hmono.monotoneOn hx_mem hx₁.1
        (by rw [add_comm] at hab; rw [add_comm]; exact convex_combo_le_right hb hab h21)) hx₁.2
  · push Not at h1
    rcases hDk0.eq_or_lt with rfl | hDk_pos
    · have hanti := strictAntiOn_beamObjTerm_of_zero hDmax
      rcases le_total x₁ x₂ with h12 | h21
      · exact hle_of_val (hanti.antitoneOn hx₁.1 hx_mem (convex_combo_ge_left hb hab h12)) hx₁.2
      · exact hle_of_val (hanti.antitoneOn hx₂.1 hx_mem
          (by rw [add_comm] at hab; rw [add_comm]; exact convex_combo_ge_left ha hab h21)) hx₂.2
    · obtain ⟨x_k, ⟨hx_k, _, hanti, hmono⟩, _⟩ :=
        existsUnique_root_and_monotone_beamObjTerm hDmax hDk_pos h1
      rcases le_total (a * x₁ + b * x₂) x_k with hle_xk | hge_xk
      · rcases le_total x₁ x₂ with h12 | h21
        · have hx1_le := convex_combo_ge_left hb hab h12
          exact hle_of_val (hanti.antitoneOn ⟨hx₁.1.1, le_trans hx1_le hle_xk⟩
            ⟨hx_mem.1, hle_xk⟩ hx1_le) hx₁.2
        · have hx2_le : x₂ ≤ a * x₁ + b * x₂ := by
            rw [add_comm] at hab ⊢
            exact convex_combo_ge_left ha hab h21
          exact hle_of_val (hanti.antitoneOn ⟨hx₂.1.1, le_trans hx2_le hle_xk⟩
            ⟨hx_mem.1, hle_xk⟩ hx2_le) hx₂.2
      · rcases le_total x₁ x₂ with h12 | h21
        · have hle_x2 := convex_combo_le_right ha hab h12
          exact hle_of_val (hmono.monotoneOn ⟨hge_xk, hx_mem.2⟩
            ⟨le_trans hge_xk hle_x2, hx₂.1.2⟩ hle_x2) hx₂.2
        · have hle_x1 : a * x₁ + b * x₂ ≤ x₁ := by
            rw [add_comm] at hab ⊢
            exact convex_combo_le_right hb hab h21
          exact hle_of_val (hmono.monotoneOn ⟨hge_xk, hx_mem.2⟩
            ⟨le_trans hge_xk hle_x1, hx₁.1.2⟩ hle_x1) hx₁.2

/-- Unweighted beamwidth sum `f(\Theta) = \sum_{k=1}^K f_k(\Theta)` from line 319 of
Section III.A. -/
noncomputable def unweightedBeamObj (y : EuclideanSpace ℝ (Fin 2)) (Θ : ℝ) : ℝ :=
  ∑ k : Fin K, beamObjTerm (sys.gtHorizDistSq y k) (sys.maxGtHorizDistSq y) Θ

theorem unweightedBeamObj_def (y : EuclideanSpace ℝ (Fin 2)) (Θ : ℝ) :
    sys.unweightedBeamObj y Θ =
      ∑ k : Fin K, beamObjTerm (sys.gtHorizDistSq y k) (sys.maxGtHorizDistSq y) Θ := by
  unfold unweightedBeamObj
  rfl

/-- Derivative identity `f'(\Theta) = 2\Theta (\sum_{k=1}^K D_k + K D_{\max} h_1(\Theta))` for the
unweighted beamwidth objective on `(0, \pi / 2)`. -/
theorem hasDerivAt_unweightedBeamObj (y : EuclideanSpace ℝ (Fin 2))
    {Θ : ℝ} (hΘ : Θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    HasDerivAt (sys.unweightedBeamObj y)
      (2 * Θ * ((∑ k : Fin K, sys.gtHorizDistSq y k) +
        (K : ℝ) * sys.maxGtHorizDistSq y * auxH1 Θ)) Θ := by
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ k : Fin K,
      beamObjTerm (sys.gtHorizDistSq y k) (sys.maxGtHorizDistSq y) t)
      (∑ k : Fin K, 2 * Θ * (sys.gtHorizDistSq y k + sys.maxGtHorizDistSq y * auxH1 Θ)) Θ :=
    HasDerivAt.fun_sum fun k _ ↦
      hasDerivAt_beamObjTerm (sys.gtHorizDistSq y k) (sys.maxGtHorizDistSq y) hΘ
  have hcongr : (fun t : ℝ ↦ ∑ k : Fin K,
      beamObjTerm (sys.gtHorizDistSq y k) (sys.maxGtHorizDistSq y) t) =
      sys.unweightedBeamObj y := by
    ext t
    exact (sys.unweightedBeamObj_def y t).symm
  rw [hcongr] at hsum
  refine hsum.congr_deriv ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Weighted Case-2 objective `\sum_{k=1}^K A_k f_k(\Theta)` for `\alpha = 2`. -/
noncomputable def weightedBeamObj (y : EuclideanSpace ℝ (Fin 2)) (w : Fin K → ℝ)
    (Θ : ℝ) : ℝ :=
  ∑ k : Fin K, sys.subproblem1Coeff w k *
    beamObjTerm (sys.gtHorizDistSq y k) (sys.maxGtHorizDistSq y) Θ

theorem weightedBeamObj_def (y : EuclideanSpace ℝ (Fin 2)) (w : Fin K → ℝ) (Θ : ℝ) :
    sys.weightedBeamObj y w Θ =
      ∑ k : Fin K, sys.subproblem1Coeff w k *
        beamObjTerm (sys.gtHorizDistSq y k) (sys.maxGtHorizDistSq y) Θ := by
  unfold weightedBeamObj
  rfl

/-- Derivative factor `\sum_{k=1}^K A_k D_k + (\sum_{k=1}^K A_k) D_{\max} h_1(\Theta)` of the
weighted Case-2 objective for `\alpha = 2`. -/
noncomputable def weightedBeamDerivFactor (y : EuclideanSpace ℝ (Fin 2)) (w : Fin K → ℝ)
    (Θ : ℝ) : ℝ :=
  (∑ k : Fin K, sys.subproblem1Coeff w k * sys.gtHorizDistSq y k) +
    (∑ k : Fin K, sys.subproblem1Coeff w k) * sys.maxGtHorizDistSq y * auxH1 Θ

theorem weightedBeamDerivFactor_def (y : EuclideanSpace ℝ (Fin 2)) (w : Fin K → ℝ) (Θ : ℝ) :
    sys.weightedBeamDerivFactor y w Θ =
      (∑ k : Fin K, sys.subproblem1Coeff w k * sys.gtHorizDistSq y k) +
        (∑ k : Fin K, sys.subproblem1Coeff w k) * sys.maxGtHorizDistSq y * auxH1 Θ := by
  unfold weightedBeamDerivFactor
  rfl

theorem hasDerivAt_weightedBeamObj (y : EuclideanSpace ℝ (Fin 2)) (w : Fin K → ℝ)
    {Θ : ℝ} (hΘ : Θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    HasDerivAt (sys.weightedBeamObj y w) (2 * Θ * sys.weightedBeamDerivFactor y w Θ) Θ := by
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ k : Fin K,
      sys.subproblem1Coeff w k *
        beamObjTerm (sys.gtHorizDistSq y k) (sys.maxGtHorizDistSq y) t)
      (∑ k : Fin K, sys.subproblem1Coeff w k *
        (2 * Θ * (sys.gtHorizDistSq y k + sys.maxGtHorizDistSq y * auxH1 Θ))) Θ :=
    HasDerivAt.fun_sum fun k _ ↦
      (hasDerivAt_beamObjTerm (sys.gtHorizDistSq y k) (sys.maxGtHorizDistSq y) hΘ).const_mul _
  have hcongr : (fun t : ℝ ↦ ∑ k : Fin K,
      sys.subproblem1Coeff w k *
        beamObjTerm (sys.gtHorizDistSq y k) (sys.maxGtHorizDistSq y) t) =
      sys.weightedBeamObj y w := by
    ext t
    exact (sys.weightedBeamObj_def y w t).symm
  rw [hcongr] at hsum
  refine hsum.congr_deriv ?_
  rw [weightedBeamDerivFactor_def]
  have hterm : ∀ k : Fin K,
      sys.subproblem1Coeff w k *
        (2 * Θ * (sys.gtHorizDistSq y k + sys.maxGtHorizDistSq y * auxH1 Θ)) =
        2 * Θ * (sys.subproblem1Coeff w k * sys.gtHorizDistSq y k +
          sys.subproblem1Coeff w k * (sys.maxGtHorizDistSq y * auxH1 Θ)) := by
    intro k
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

/-- Identity between `weightedBeamObj` and `subproblem1Obj` along
`H = \sqrt{D_{\max}} / \tan\Theta` when `\alpha = 2`. -/
theorem weightedBeamObj_eq_subproblem1Obj_of_alpha_eq_two (hAlpha : sys.pathLossExp = 2)
    (y : EuclideanSpace ℝ (Fin 2)) (w : Fin K → ℝ) (Θ : ℝ) :
    sys.weightedBeamObj y w Θ =
      sys.subproblem1Obj y w (Real.sqrt (sys.maxGtHorizDistSq y) / Real.tan Θ) Θ := by
  rw [weightedBeamObj_def, subproblem1Obj_def, hAlpha]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [beamObjTerm_def, div_pow, Real.sq_sqrt (sys.maxGtHorizDistSq_nonneg y)]
  norm_num
  ring

/-- Equivalence of Case-2 feasibility with the `\alpha = 2` power sublevel constraints and the
angle bounds `\arctan(\sqrt{D_{\max}} / H_{\max}) \le \Theta` and
`\Theta \le \arctan(\sqrt{D_{\max}} / H_{\min})` (Eq. (18) with `H^* \le H_{\max}` from (6d)
restored). -/
theorem isCase2Feasible_iff_alpha_eq_two (hAlpha : sys.pathLossExp = 2)
    {y : EuclideanSpace ℝ (Fin 2)} {w : Fin K → ℝ} {Θ : ℝ} :
    sys.IsCase2Feasible y w Θ ↔
      (∀ k, sys.subproblem1Coeff w k *
        beamObjTerm (sys.gtHorizDistSq y k) (sys.maxGtHorizDistSq y) Θ ≤ sys.maxPower k) ∧
      Real.arctan (Real.sqrt (sys.maxGtHorizDistSq y) / sys.hMax) ≤ Θ ∧
      Θ ≤ Real.arctan (Real.sqrt (sys.maxGtHorizDistSq y) / sys.hMin) ∧
      sys.thetaMin ≤ Θ ∧ Θ ≤ sys.thetaMax := by
  unfold IsCase2Feasible
  have hHmax_pos : 0 < sys.hMax := lt_of_lt_of_le sys.hHMin sys.hHBounds
  have hpow_eq : (∀ k, sys.subproblem1Coeff w k * Θ ^ 2 *
      (sys.gtHorizDistSq y k + sys.maxGtHorizDistSq y / Real.tan Θ ^ 2) ^
        (sys.pathLossExp / 2) ≤ sys.maxPower k) ↔
      (∀ k, sys.subproblem1Coeff w k *
        beamObjTerm (sys.gtHorizDistSq y k) (sys.maxGtHorizDistSq y) Θ ≤ sys.maxPower k) := by
    refine forall_congr' fun k ↦ ?_
    rw [hAlpha, beamObjTerm_def]
    norm_num
    ring_nf
  constructor
  · rintro ⟨hp, hmin_cov, hmax_cov, hθmin, hθmax⟩
    have hΘpos : 0 < Θ := lt_of_lt_of_le sys.hThetaMin hθmin
    have hΘpi : Θ < Real.pi / 2 := lt_of_le_of_lt hθmax sys.hThetaMax
    have htan : 0 < Real.tan Θ := tan_pos_of_Ioo hΘpos hΘpi
    have htan_ge : Real.sqrt (sys.maxGtHorizDistSq y) / sys.hMax ≤ Real.tan Θ := by
      rw [div_le_iff₀ hHmax_pos]
      have hsq : (Real.sqrt (sys.maxGtHorizDistSq y)) ^ 2 ≤ (Real.tan Θ * sys.hMax) ^ 2 := by
        rw [Real.sq_sqrt (sys.maxGtHorizDistSq_nonneg y)]
        linarith
      nlinarith [Real.sqrt_nonneg (sys.maxGtHorizDistSq y), mul_pos htan hHmax_pos]
    have harctan_min : Real.arctan (Real.sqrt (sys.maxGtHorizDistSq y) / sys.hMax) ≤ Θ :=
      (arctan_le_iff_le_tan (lt_trans (neg_lt_zero.mpr (div_pos Real.pi_pos two_pos)) hΘpos)
        hΘpi).mpr htan_ge
    have htan_le : Real.tan Θ ≤ Real.sqrt (sys.maxGtHorizDistSq y) / sys.hMin := by
      rw [le_div_iff₀ sys.hHMin]
      have hsq : (Real.tan Θ * sys.hMin) ^ 2 ≤ (Real.sqrt (sys.maxGtHorizDistSq y)) ^ 2 := by
        rw [Real.sq_sqrt (sys.maxGtHorizDistSq_nonneg y)]
        linarith
      nlinarith [Real.sqrt_nonneg (sys.maxGtHorizDistSq y), mul_pos htan sys.hHMin]
    have harctan_max : Θ ≤ Real.arctan (Real.sqrt (sys.maxGtHorizDistSq y) / sys.hMin) :=
      (le_arctan_iff_tan_le (lt_trans (neg_lt_zero.mpr (div_pos Real.pi_pos two_pos)) hΘpos)
        hΘpi).mpr htan_le
    exact ⟨hpow_eq.mp hp, harctan_min, harctan_max, hθmin, hθmax⟩
  · rintro ⟨hp, harctan_min, harctan_max, hθmin, hθmax⟩
    have hΘpos : 0 < Θ := lt_of_lt_of_le sys.hThetaMin hθmin
    have hΘpi : Θ < Real.pi / 2 := lt_of_le_of_lt hθmax sys.hThetaMax
    have htan : 0 < Real.tan Θ := tan_pos_of_Ioo hΘpos hΘpi
    have htan_ge : Real.sqrt (sys.maxGtHorizDistSq y) / sys.hMax ≤ Real.tan Θ :=
      (arctan_le_iff_le_tan (lt_trans (neg_lt_zero.mpr (div_pos Real.pi_pos two_pos)) hΘpos)
        hΘpi).mp harctan_min
    have hmax_cov : sys.maxGtHorizDistSq y ≤ sys.hMax ^ 2 * Real.tan Θ ^ 2 := by
      rw [div_le_iff₀ hHmax_pos] at htan_ge
      calc
        sys.maxGtHorizDistSq y = (Real.sqrt (sys.maxGtHorizDistSq y)) ^ 2 :=
          (Real.sq_sqrt (sys.maxGtHorizDistSq_nonneg y)).symm
        _ ≤ (Real.tan Θ * sys.hMax) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) htan_ge 2
        _ = sys.hMax ^ 2 * Real.tan Θ ^ 2 := by ring
    have htan_le : Real.tan Θ ≤ Real.sqrt (sys.maxGtHorizDistSq y) / sys.hMin :=
      (le_arctan_iff_tan_le (lt_trans (neg_lt_zero.mpr (div_pos Real.pi_pos two_pos)) hΘpos)
        hΘpi).mp harctan_max
    have hmin_cov : sys.hMin ^ 2 * Real.tan Θ ^ 2 ≤ sys.maxGtHorizDistSq y := by
      rw [le_div_iff₀ sys.hHMin] at htan_le
      calc
        sys.hMin ^ 2 * Real.tan Θ ^ 2 = (Real.tan Θ * sys.hMin) ^ 2 := by ring
        _ ≤ (Real.sqrt (sys.maxGtHorizDistSq y)) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg htan.le sys.hHMin.le) htan_le 2
        _ = sys.maxGtHorizDistSq y := Real.sq_sqrt (sys.maxGtHorizDistSq_nonneg y)
    exact ⟨hpow_eq.mpr hp, hmin_cov, hmax_cov, hθmin, hθmax⟩

/-- Three-case global optimality theorem for the Case-2 objective
`f(\Theta) = \sum_{k=1}^K A_k f_k(\Theta)` on `[\bar{\Theta}_{\min}, \bar{\Theta}_{\max}] \subseteq
(0, \pi / 2)` when `\alpha = 2` and `D_{\max} > 0`:
1. If `g(\bar{\Theta}_{\min}) \ge 0`, `f` is strictly increasing on `[\bar{\Theta}_{\min},
   \bar{\Theta}_{\max}]` and `\Theta^* = \bar{\Theta}_{\min}`.
2. If `g(\bar{\Theta}_{\max}) \le 0`, `f` is strictly decreasing on `[\bar{\Theta}_{\min},
   \bar{\Theta}_{\max}]` and `\Theta^* = \bar{\Theta}_{\max}`.
3. If `g(\bar{\Theta}_{\min}) < 0 < g(\bar{\Theta}_{\max})`, there is a unique interior root
   `\bar{\Theta} \in (\bar{\Theta}_{\min}, \bar{\Theta}_{\max})` of `g(\Theta) = 0`, `f` is
   strictly decreasing on `[\bar{\Theta}_{\min}, \bar{\Theta}]` and strictly increasing on
   `[\bar{\Theta}, \bar{\Theta}_{\max}]`, and `\Theta^* = \bar{\Theta}`. -/
theorem case2_alphaTwo_three_cases_optimal {y : EuclideanSpace ℝ (Fin 2)}
    (hDmax : 0 < sys.maxGtHorizDistSq y) {w : Fin K → ℝ} (hw : ∀ k, 0 < w k)
    {barThetaMin barThetaMax : ℝ} (hbarMin : 0 < barThetaMin)
    (hbarMax : barThetaMax < Real.pi / 2) (hbar : barThetaMin ≤ barThetaMax) :
    (0 ≤ sys.weightedBeamDerivFactor y w barThetaMin →
      StrictMonoOn (sys.weightedBeamObj y w) (Set.Icc barThetaMin barThetaMax) ∧
      ∀ Θ ∈ Set.Icc barThetaMin barThetaMax,
        sys.weightedBeamObj y w barThetaMin ≤ sys.weightedBeamObj y w Θ) ∧
    (sys.weightedBeamDerivFactor y w barThetaMax ≤ 0 →
      StrictAntiOn (sys.weightedBeamObj y w) (Set.Icc barThetaMin barThetaMax) ∧
      ∀ Θ ∈ Set.Icc barThetaMin barThetaMax,
        sys.weightedBeamObj y w barThetaMax ≤ sys.weightedBeamObj y w Θ) ∧
    (sys.weightedBeamDerivFactor y w barThetaMin < 0 ∧
        0 < sys.weightedBeamDerivFactor y w barThetaMax →
      ∃! thetaStar : ℝ, thetaStar ∈ Set.Ioo barThetaMin barThetaMax ∧
        sys.weightedBeamDerivFactor y w thetaStar = 0 ∧
        StrictAntiOn (sys.weightedBeamObj y w) (Set.Icc barThetaMin thetaStar) ∧
        StrictMonoOn (sys.weightedBeamObj y w) (Set.Icc thetaStar barThetaMax) ∧
        ∀ Θ ∈ Set.Icc barThetaMin barThetaMax,
          sys.weightedBeamObj y w thetaStar ≤ sys.weightedBeamObj y w Θ) := by
  have hsumA_pos : 0 < ∑ k : Fin K, sys.subproblem1Coeff w k :=
    Finset.sum_pos (fun k _ ↦ sys.subproblem1Coeff_pos hw k)
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, sys.hK⟩⟩)
  have hg_cont : ContinuousOn (sys.weightedBeamDerivFactor y w)
      (Set.Icc barThetaMin barThetaMax) := by
    intro Θ hΘ
    have hΘ_mem : Θ ∈ Set.Ioo 0 (Real.pi / 2) :=
      ⟨lt_of_lt_of_le hbarMin hΘ.1, lt_of_le_of_lt hΘ.2 hbarMax⟩
    have hc : ContinuousAt (sys.weightedBeamDerivFactor y w) Θ := by
      have heq : sys.weightedBeamDerivFactor y w = fun t ↦
          (∑ k : Fin K, sys.subproblem1Coeff w k * sys.gtHorizDistSq y k) +
            (∑ k : Fin K, sys.subproblem1Coeff w k) * sys.maxGtHorizDistSq y * auxH1 t := by
        ext t
        exact sys.weightedBeamDerivFactor_def y w t
      rw [heq]
      exact continuousAt_const.add
        (continuousAt_const.mul (hasDerivAt_auxH1 hΘ_mem).continuousAt)
    exact hc.continuousWithinAt
  have hg_mono : StrictMonoOn (sys.weightedBeamDerivFactor y w)
      (Set.Icc barThetaMin barThetaMax) := by
    intro a ha b hb hab
    have ha_mem : a ∈ Set.Ioo 0 (Real.pi / 2) :=
      ⟨lt_of_lt_of_le hbarMin ha.1, lt_of_le_of_lt ha.2 hbarMax⟩
    have hb_mem : b ∈ Set.Ioo 0 (Real.pi / 2) :=
      ⟨lt_of_lt_of_le hbarMin hb.1, lt_of_le_of_lt hb.2 hbarMax⟩
    rw [weightedBeamDerivFactor_def, weightedBeamDerivFactor_def]
    have hh1 := strictMonoOn_auxH1 ha_mem hb_mem hab
    have hdiff : 0 < (∑ k : Fin K, sys.subproblem1Coeff w k) * sys.maxGtHorizDistSq y *
        (auxH1 b - auxH1 a) :=
      mul_pos (mul_pos hsumA_pos hDmax) (sub_pos.mpr hh1)
    linarith
  have hf_cont_on : ∀ {a b : ℝ}, barThetaMin ≤ a → b ≤ barThetaMax →
      ContinuousOn (sys.weightedBeamObj y w) (Set.Icc a b) := by
    intro a b ha hb Θ hΘ
    have hΘ_mem : Θ ∈ Set.Ioo 0 (Real.pi / 2) :=
      ⟨lt_of_lt_of_le hbarMin (le_trans ha hΘ.1), lt_of_le_of_lt (le_trans hΘ.2 hb) hbarMax⟩
    exact (sys.hasDerivAt_weightedBeamObj y w hΘ_mem).continuousAt.continuousWithinAt
  refine ⟨?_, ?_, ?_⟩
  · intro hg_min
    have hmono : StrictMonoOn (sys.weightedBeamObj y w) (Set.Icc barThetaMin barThetaMax) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc barThetaMin barThetaMax)
        (hf_cont_on le_rfl le_rfl) ?_
      intro Θ hΘ
      rw [interior_Icc] at hΘ
      have hΘ_mem : Θ ∈ Set.Ioo 0 (Real.pi / 2) :=
        ⟨lt_trans hbarMin hΘ.1, lt_trans hΘ.2 hbarMax⟩
      rw [(sys.hasDerivAt_weightedBeamObj y w hΘ_mem).deriv]
      have hg_pos : 0 < sys.weightedBeamDerivFactor y w Θ :=
        lt_of_le_of_lt hg_min (hg_mono ⟨le_rfl, hbar⟩ ⟨hΘ.1.le, hΘ.2.le⟩ hΘ.1)
      nlinarith [hΘ_mem.1]
    exact ⟨hmono, fun Θ hΘ ↦ hmono.monotoneOn ⟨le_rfl, hbar⟩ hΘ hΘ.1⟩
  · intro hg_max
    have hanti : StrictAntiOn (sys.weightedBeamObj y w) (Set.Icc barThetaMin barThetaMax) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc barThetaMin barThetaMax)
        (hf_cont_on le_rfl le_rfl) ?_
      intro Θ hΘ
      rw [interior_Icc] at hΘ
      have hΘ_mem : Θ ∈ Set.Ioo 0 (Real.pi / 2) :=
        ⟨lt_trans hbarMin hΘ.1, lt_trans hΘ.2 hbarMax⟩
      rw [(sys.hasDerivAt_weightedBeamObj y w hΘ_mem).deriv]
      have hg_neg : sys.weightedBeamDerivFactor y w Θ < 0 :=
        lt_of_lt_of_le (hg_mono ⟨hΘ.1.le, hΘ.2.le⟩ ⟨hbar, le_rfl⟩ hΘ.2) hg_max
      nlinarith [hΘ_mem.1]
    exact ⟨hanti, fun Θ hΘ ↦ hanti.antitoneOn hΘ ⟨hbar, le_rfl⟩ hΘ.2⟩
  · rintro ⟨hg_min, hg_max⟩
    obtain ⟨thetaStar, hstar_mem, hg_star⟩ :=
      intermediate_value_Ioo hbar hg_cont ⟨hg_min, hg_max⟩
    have hanti : StrictAntiOn (sys.weightedBeamObj y w) (Set.Icc barThetaMin thetaStar) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc barThetaMin thetaStar)
        (hf_cont_on le_rfl hstar_mem.2.le) ?_
      intro Θ hΘ
      rw [interior_Icc] at hΘ
      have hΘ_mem : Θ ∈ Set.Ioo 0 (Real.pi / 2) :=
        ⟨lt_trans hbarMin hΘ.1, lt_trans (lt_trans hΘ.2 hstar_mem.2) hbarMax⟩
      rw [(sys.hasDerivAt_weightedBeamObj y w hΘ_mem).deriv]
      have hg_neg : sys.weightedBeamDerivFactor y w Θ < 0 := by
        rw [← hg_star]
        exact hg_mono ⟨hΘ.1.le, le_trans hΘ.2.le hstar_mem.2.le⟩
          ⟨hstar_mem.1.le, hstar_mem.2.le⟩ hΘ.2
      nlinarith [hΘ_mem.1]
    have hmono : StrictMonoOn (sys.weightedBeamObj y w) (Set.Icc thetaStar barThetaMax) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc thetaStar barThetaMax)
        (hf_cont_on hstar_mem.1.le le_rfl) ?_
      intro Θ hΘ
      rw [interior_Icc] at hΘ
      have hΘ_mem : Θ ∈ Set.Ioo 0 (Real.pi / 2) :=
        ⟨lt_trans hbarMin (lt_trans hstar_mem.1 hΘ.1), lt_trans hΘ.2 hbarMax⟩
      rw [(sys.hasDerivAt_weightedBeamObj y w hΘ_mem).deriv]
      have hg_pos : 0 < sys.weightedBeamDerivFactor y w Θ := by
        rw [← hg_star]
        exact hg_mono ⟨hstar_mem.1.le, hstar_mem.2.le⟩
          ⟨le_trans hstar_mem.1.le hΘ.1.le, hΘ.2.le⟩ hΘ.1
      nlinarith [hΘ_mem.1]
    have hopt : ∀ Θ ∈ Set.Icc barThetaMin barThetaMax,
        sys.weightedBeamObj y w thetaStar ≤ sys.weightedBeamObj y w Θ := by
      intro Θ hΘ
      rcases le_total Θ thetaStar with hle | hge
      · exact hanti.antitoneOn ⟨hΘ.1, hle⟩ ⟨hstar_mem.1.le, le_rfl⟩ hle
      · exact hmono.monotoneOn ⟨le_rfl, hstar_mem.2.le⟩ ⟨hge, hΘ.2⟩ hge
    refine ⟨thetaStar, ⟨hstar_mem, hg_star, hanti, hmono, hopt⟩, ?_⟩
    rintro theta' ⟨ht'_mem, hg_t', _, _, _⟩
    rcases lt_trichotomy theta' thetaStar with hlt | rfl | hgt
    · linarith [hg_mono ⟨ht'_mem.1.le, ht'_mem.2.le⟩ ⟨hstar_mem.1.le, hstar_mem.2.le⟩ hlt]
    · rfl
    · linarith [hg_mono ⟨hstar_mem.1.le, hstar_mem.2.le⟩ ⟨ht'_mem.1.le, ht'_mem.2.le⟩ hgt]

end UavSystem

end Papers.arxiv_1806_02221
