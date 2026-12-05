module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fuhui Zhou, Yongpeng Wu, Haijian Sun, Zheng
   Chu, "UAV-Enabled Mobile Edge Computing: Offloading Optimization and Trajectory Design",
   arXiv:1802.03906 (v1), https://arxiv.org/abs/1802.03906. Original paper copyright (c) 2018
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1802_03906.TrajectorySurrogate
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# KKT Tangency and Alternating Optimization Convergence (Algorithm 1)

This module formalizes the smooth nonlinear programming representations of $\mathrm{P}_3$ and
$\mathrm{P}_4$, exact first-order Fréchet derivative matching at the expansion trajectory
$\mathbf{q}_u = \mathbf{q}_{\mathrm{ref}}$, KKT inheritance from $\mathrm{P}_4$ to
$\mathrm{P}_3$, and monotonic descent and convergence of the sequential convex approximation
(SCA) inner loop and alternating optimization outer loop (Algorithm 1, Table 1) from Section III.C
of Fuhui Zhou, Yongpeng Wu, Haijian Sun, and Zheng Chu, *UAV-Enabled Mobile Edge Computing:
Offloading Optimization and Trajectory Design* (`arXiv:1802.03906v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `SystemParams.p3NonlinearProgram`, `SystemParams.p4NonlinearProgram`,
  `SystemParams.isFeasible_p3NonlinearProgram_iff`,
  `SystemParams.isFeasible_p4NonlinearProgram_iff`,
  `SystemParams.hasFDerivAt_p4_eq_p3_at_self`, `SystemParams.isKKTPoint_p3_of_p4`: smooth NLP
  representations, exact Fréchet derivative matching at $\mathbf{q}_u = \mathbf{q}_{\mathrm{ref}}$,
  and KKT inheritance from $\mathrm{P}_4$ to $\mathrm{P}_3$.
* `SystemParams.sca_step_descent`, `SystemParams.sca_sequence_antitone_tendsto`,
  `SystemParams.algorithm1InnerStoppingCriterion`,
  `SystemParams.algorithm1OuterStoppingCriterion`, `Algorithm1Iter`,
  `Algorithm1Iter.ofInnerSCA`, `algorithm1_antitone_and_tendsto`: monotonic descent and
  convergence of the inner SCA loop and outer alternating optimization iterates (Table 1).
* `benchmark_straightLine_isFeasible_and_optimal_p3_p4`,
  `exists_nondegenerate_algorithm1Iter`: non-vacuity witnesses for $\mathrm{P}_3$, $\mathrm{P}_4$,
  and `Algorithm1Iter`.

## Source correspondence

* Section III.C (`ICC4.tex:165-192`): KKT condition guarantee for $\mathrm{P}_3$ via $\mathrm{P}_4$.
* Table 1 (`ICC4.tex:202-236`): Algorithm 1 alternating optimization and inner SCA stopping rule.

## Formalization notes

In Table 1 (`ICC4.tex:221`), the inner SCA termination test is literally printed as
$\sum_{n=1}^N \|\mathbf{q}_u^j[n] - \mathbf{q}_u^j[n]\| \le \xi$, which vanishes identically.
Here `algorithm1InnerStoppingCriterion` models the intended consecutive-iterate difference
$\sum_{n=1}^N \|\mathbf{q}_u^j[n] - \mathbf{q}_u^{j-1}[n]\| \le \xi$.
-/

public section

namespace Papers.arxiv_1802_03906

open Finset
open Optimization
open scoped RealInnerProductSpace Topology BigOperators

private lemma hasFDerivAt_inv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {g' : StrongDual ℝ E} {x : E} (hg : HasFDerivAt g g' x) (hx : g x ≠ 0) :
    HasFDerivAt (fun y => (g y)⁻¹) (-(g x ^ 2)⁻¹ • g') x := by
  refine ((hasFDerivAt_inv hx).comp x hg).congr_fderiv ?_
  ext v
  simp [mul_comm]

namespace SystemParams

variable (sys : SystemParams)

/-! ### 1. Smooth Nonlinear Programming Representations and KKT Tangency -/

/-- Smooth nonlinear program representation of Problem $\mathrm{P}_3$ using squared speed bounds
so that all objective and constraint functions are everywhere Fréchet differentiable. -/
noncomputable def p3NonlinearProgram (alloc : sys.Allocation) :
    Optimization.NonlinearProgram sys.Trajectory (Fin 2 ⊕ Fin 2)
      ((Fin sys.numUsers × Fin sys.numSlots) ⊕ Fin sys.numSlots) where
  obj := sys.p3Obj
  eqCon := fun i q_u => match i with
    | Sum.inl c => (q_u 0 - sys.initPos) c
    | Sum.inr c => (q_u (Fin.last sys.numSlots) - sys.finalPos) c
  ineqCon := fun j q_u => match j with
    | Sum.inl (k, n) =>
      sys.harvestedEnergy q_u k n -
        ((∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
            sys.userLocalEnergy (alloc.userFreq k i)) +
          ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
            sys.tdmaSlotDuration *
              sys.transmitPower k (q_u i.castSucc) (alloc.offloadBits k i))
    | Sum.inr n =>
      (sys.maxSpeed * (sys.numUsers : ℝ) * sys.tdmaSlotDuration) ^ 2 -
        ‖q_u n.succ - q_u n.castSucc‖ ^ 2

/-- Smooth nonlinear program representation of the convex surrogate Problem $\mathrm{P}_4$. -/
noncomputable def p4NonlinearProgram (q_ref : sys.Trajectory) (alloc : sys.Allocation) :
    Optimization.NonlinearProgram sys.Trajectory (Fin 2 ⊕ Fin 2)
      ((Fin sys.numUsers × Fin sys.numSlots) ⊕ Fin sys.numSlots) where
  obj := sys.p3Obj
  eqCon := fun i q_u => match i with
    | Sum.inl c => (q_u 0 - sys.initPos) c
    | Sum.inr c => (q_u (Fin.last sys.numSlots) - sys.finalPos) c
  ineqCon := fun j q_u => match j with
    | Sum.inl (k, n) =>
      sys.surrogateHarvestedEnergy q_ref k n q_u -
        ((∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
            sys.userLocalEnergy (alloc.userFreq k i)) +
          ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
            sys.tdmaSlotDuration *
              sys.transmitPower k (q_u i.castSucc) (alloc.offloadBits k i))
    | Sum.inr n =>
      (sys.maxSpeed * (sys.numUsers : ℝ) * sys.tdmaSlotDuration) ^ 2 -
        ‖q_u n.succ - q_u n.castSucc‖ ^ 2

@[simp]
theorem p3NonlinearProgram_obj (alloc : sys.Allocation) :
    (sys.p3NonlinearProgram alloc).obj = sys.p3Obj := by
  rw [p3NonlinearProgram]

@[simp]
theorem p4NonlinearProgram_obj (q_ref : sys.Trajectory) (alloc : sys.Allocation) :
    (sys.p4NonlinearProgram q_ref alloc).obj = sys.p3Obj := by
  rw [p4NonlinearProgram]

@[simp]
theorem p3NonlinearProgram_eqCon (alloc : sys.Allocation) :
    (sys.p3NonlinearProgram alloc).eqCon = fun i q_u => match i with
      | Sum.inl c => (q_u 0 - sys.initPos) c
      | Sum.inr c => (q_u (Fin.last sys.numSlots) - sys.finalPos) c := by
  rw [p3NonlinearProgram]
  rfl

@[simp]
theorem p4NonlinearProgram_eqCon (q_ref : sys.Trajectory) (alloc : sys.Allocation) :
    (sys.p4NonlinearProgram q_ref alloc).eqCon = fun i q_u => match i with
      | Sum.inl c => (q_u 0 - sys.initPos) c
      | Sum.inr c => (q_u (Fin.last sys.numSlots) - sys.finalPos) c := by
  rw [p4NonlinearProgram]
  rfl

@[simp]
theorem p3NonlinearProgram_ineqCon_inr (alloc : sys.Allocation) (n : Fin sys.numSlots)
    (q_u : sys.Trajectory) :
    (sys.p3NonlinearProgram alloc).ineqCon (Sum.inr n) q_u =
      (sys.maxSpeed * (sys.numUsers : ℝ) * sys.tdmaSlotDuration) ^ 2 -
        ‖q_u n.succ - q_u n.castSucc‖ ^ 2 := by
  rw [p3NonlinearProgram]

@[simp]
theorem p4NonlinearProgram_ineqCon_inr (q_ref : sys.Trajectory) (alloc : sys.Allocation)
    (n : Fin sys.numSlots) (q_u : sys.Trajectory) :
    (sys.p4NonlinearProgram q_ref alloc).ineqCon (Sum.inr n) q_u =
      (sys.maxSpeed * (sys.numUsers : ℝ) * sys.tdmaSlotDuration) ^ 2 -
        ‖q_u n.succ - q_u n.castSucc‖ ^ 2 := by
  rw [p4NonlinearProgram]

@[simp]
theorem p3NonlinearProgram_ineqCon_inl (alloc : sys.Allocation) (k : Fin sys.numUsers)
    (n : Fin sys.numSlots) (q_u : sys.Trajectory) :
    (sys.p3NonlinearProgram alloc).ineqCon (Sum.inl (k, n)) q_u =
      sys.harvestedEnergy q_u k n -
        ((∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
            sys.userLocalEnergy (alloc.userFreq k i)) +
          ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
            sys.tdmaSlotDuration *
              sys.transmitPower k (q_u i.castSucc) (alloc.offloadBits k i)) := by
  rw [p3NonlinearProgram]

@[simp]
theorem p4NonlinearProgram_ineqCon_inl (q_ref : sys.Trajectory) (alloc : sys.Allocation)
    (k : Fin sys.numUsers) (n : Fin sys.numSlots) (q_u : sys.Trajectory) :
    (sys.p4NonlinearProgram q_ref alloc).ineqCon (Sum.inl (k, n)) q_u =
      sys.surrogateHarvestedEnergy q_ref k n q_u -
        ((∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
            sys.userLocalEnergy (alloc.userFreq k i)) +
          ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
            sys.tdmaSlotDuration *
              sys.transmitPower k (q_u i.castSucc) (alloc.offloadBits k i)) := by
  rw [p4NonlinearProgram]

private lemma eqCon_eq_zero_iff_constraintC7 (q_u : sys.Trajectory) :
    (∀ i : Fin 2 ⊕ Fin 2,
      (match i with
        | Sum.inl c => (q_u 0 - sys.initPos) c
        | Sum.inr c => (q_u (Fin.last sys.numSlots) - sys.finalPos) c) = 0) ↔
      sys.ConstraintC7 q_u := by
  rw [constraintC7_def]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext c
      exact sub_eq_zero.mp (h (Sum.inl c))
    · ext c
      exact sub_eq_zero.mp (h (Sum.inr c))
  · rintro ⟨h0, hF⟩ (c | c)
    · simp [h0]
    · simp [hF]

private lemma speed_sq_ineq_iff_constraintC6 (q_u : sys.Trajectory) :
    (∀ n : Fin sys.numSlots,
      0 ≤ (sys.maxSpeed * (sys.numUsers : ℝ) * sys.tdmaSlotDuration) ^ 2 -
        ‖q_u n.succ - q_u n.castSucc‖ ^ 2) ↔ sys.ConstraintC6 q_u := by
  rw [constraintC6_def]
  have hmax : 0 ≤ sys.maxSpeed * (sys.numUsers : ℝ) * sys.tdmaSlotDuration :=
    mul_nonneg (mul_nonneg sys.maxSpeed_pos.le (Nat.cast_nonneg _)) sys.tdmaSlotDuration_pos.le
  refine forall_congr' fun n => ?_
  rw [sub_nonneg, sq_le_sq₀ (norm_nonneg _) hmax]

/-- Feasibility equivalence between `p3NonlinearProgram` and `SystemParams.IsFeasibleP3`. -/
theorem isFeasible_p3NonlinearProgram_iff (alloc : sys.Allocation) (q_u : sys.Trajectory) :
    (sys.p3NonlinearProgram alloc).IsFeasible q_u ↔ sys.IsFeasibleP3 alloc q_u := by
  rw [NonlinearProgram.isFeasible_iff, isFeasibleP3_iff, constraintC2_def]
  constructor
  · rintro ⟨heq, hineq⟩
    refine ⟨fun k n => ?_, ?_, (sys.eqCon_eq_zero_iff_constraintC7 q_u).mp heq⟩
    · exact sub_nonneg.mp (hineq (Sum.inl (k, n)))
    · exact (sys.speed_sq_ineq_iff_constraintC6 q_u).mp fun n => hineq (Sum.inr n)
  · rintro ⟨hc2, hc6, hc7⟩
    refine ⟨(sys.eqCon_eq_zero_iff_constraintC7 q_u).mpr hc7, ?_⟩
    rintro (⟨k, n⟩ | n)
    · exact sub_nonneg.mpr (hc2 k n)
    · exact (sys.speed_sq_ineq_iff_constraintC6 q_u).mpr hc6 n

/-- Feasibility equivalence between `p4NonlinearProgram` and `SystemParams.IsFeasibleP4`. -/
theorem isFeasible_p4NonlinearProgram_iff (q_ref : sys.Trajectory) (alloc : sys.Allocation)
    (q_u : sys.Trajectory) :
    (sys.p4NonlinearProgram q_ref alloc).IsFeasible q_u ↔ sys.IsFeasibleP4 q_ref alloc q_u := by
  rw [NonlinearProgram.isFeasible_iff, isFeasibleP4_iff, constraintC2Approx_def]
  constructor
  · rintro ⟨heq, hineq⟩
    refine ⟨fun k n => ?_, ?_, (sys.eqCon_eq_zero_iff_constraintC7 q_u).mp heq⟩
    · exact sub_nonneg.mp (hineq (Sum.inl (k, n)))
    · exact (sys.speed_sq_ineq_iff_constraintC6 q_u).mp fun n => hineq (Sum.inr n)
  · rintro ⟨hc2, hc6, hc7⟩
    refine ⟨(sys.eqCon_eq_zero_iff_constraintC7 q_u).mpr hc7, ?_⟩
    rintro (⟨k, n⟩ | n)
    · exact sub_nonneg.mpr (hc2 k n)
    · exact (sys.speed_sq_ineq_iff_constraintC6 q_u).mpr hc6 n

private noncomputable def trajEval (m : Fin (sys.numSlots + 1)) :
    sys.Trajectory →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.proj m

private noncomputable def distSqFDeriv (q_ref : sys.Trajectory) (k : Fin sys.numUsers)
    (i : Fin sys.numSlots) : StrongDual ℝ sys.Trajectory :=
  2 • (innerSL ℝ (q_ref i.castSucc - sys.userPos k)).comp (sys.trajEval i.castSucc)

private lemma hasFDerivAt_dist_sq (q_ref : sys.Trajectory) (k : Fin sys.numUsers)
    (i : Fin sys.numSlots) :
    HasFDerivAt (fun q_u : sys.Trajectory => ‖q_u i.castSucc - sys.userPos k‖ ^ 2)
      (sys.distSqFDeriv q_ref k i) q_ref := by
  have hsub : HasFDerivAt (fun q_u : sys.Trajectory => q_u i.castSucc - sys.userPos k)
      (sys.trajEval i.castSucc) q_ref :=
    (sys.trajEval i.castSucc).hasFDerivAt.sub_const (sys.userPos k)
  exact hsub.norm_sq

private lemma hasFDerivAt_step_norm_sq (q_ref : sys.Trajectory) (n : Fin sys.numSlots) :
    HasFDerivAt (fun q_u : sys.Trajectory => ‖q_u n.succ - q_u n.castSucc‖ ^ 2)
      (2 • (innerSL ℝ (q_ref n.succ - q_ref n.castSucc)).comp
        (sys.trajEval n.succ - sys.trajEval n.castSucc)) q_ref :=
  ((sys.trajEval n.succ).hasFDerivAt.sub (sys.trajEval n.castSucc).hasFDerivAt).norm_sq

private noncomputable def harvestFDeriv (q_ref : sys.Trajectory) (k : Fin sys.numUsers)
    (n : Fin sys.numSlots) : StrongDual ℝ sys.Trajectory :=
  ((sys.numUsers : ℝ) * sys.tdmaSlotDuration * sys.harvestEff * sys.uavPower * sys.refGain) •
    ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
      (-((sys.altitude ^ 2 + ‖q_ref i.castSucc - sys.userPos k‖ ^ 2) ^ 2)⁻¹) •
        sys.distSqFDeriv q_ref k i

private lemma hasFDerivAt_harvestedEnergy (q_ref : sys.Trajectory) (k : Fin sys.numUsers)
    (n : Fin sys.numSlots) :
    HasFDerivAt (fun q_u : sys.Trajectory => sys.harvestedEnergy q_u k n)
      (sys.harvestFDeriv q_ref k n) q_ref := by
  have hfun : (fun q_u : sys.Trajectory => sys.harvestedEnergy q_u k n) =
      fun q_u => ((sys.numUsers : ℝ) * sys.tdmaSlotDuration * sys.harvestEff * sys.uavPower *
        sys.refGain) * ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
          (sys.altitude ^ 2 + ‖q_u i.castSucc - sys.userPos k‖ ^ 2)⁻¹ := by
    ext q_u
    exact sys.harvestedEnergy_eq_tdma_sum q_u k n
  rw [hfun]
  have hsum : HasFDerivAt (fun q_u : sys.Trajectory =>
      ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
        (sys.altitude ^ 2 + ‖q_u i.castSucc - sys.userPos k‖ ^ 2)⁻¹)
      (∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
        (-((sys.altitude ^ 2 + ‖q_ref i.castSucc - sys.userPos k‖ ^ 2) ^ 2)⁻¹) •
          sys.distSqFDeriv q_ref k i) q_ref := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have hden : HasFDerivAt (fun q_u : sys.Trajectory =>
        sys.altitude ^ 2 + ‖q_u i.castSucc - sys.userPos k‖ ^ 2)
        (sys.distSqFDeriv q_ref k i) q_ref :=
      (sys.hasFDerivAt_dist_sq q_ref k i).const_add (sys.altitude ^ 2)
    exact hasFDerivAt_inv_comp hden (sys.altitude_sq_add_dist_sq_pos k _).ne'
  exact hsum.const_mul _

private lemma hasFDerivAt_surrogateHarvestedEnergy (q_ref : sys.Trajectory)
    (k : Fin sys.numUsers) (n : Fin sys.numSlots) :
    HasFDerivAt (fun q_u : sys.Trajectory => sys.surrogateHarvestedEnergy q_ref k n q_u)
      (sys.harvestFDeriv q_ref k n) q_ref := by
  have hfun : (fun q_u : sys.Trajectory => sys.surrogateHarvestedEnergy q_ref k n q_u) =
      fun q_u => ((sys.numUsers : ℝ) * sys.tdmaSlotDuration * sys.harvestEff * sys.uavPower *
        sys.refGain) * ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
          (sys.altitude ^ 2 + 2 * ‖q_ref i.castSucc - sys.userPos k‖ ^ 2 -
              ‖q_u i.castSucc - sys.userPos k‖ ^ 2) /
            (sys.altitude ^ 2 + ‖q_ref i.castSucc - sys.userPos k‖ ^ 2) ^ 2 := by
    ext q_u
    rw [surrogateHarvestedEnergy_def, surrogateChannelSum_def]
  rw [hfun]
  have hsum : HasFDerivAt (fun q_u : sys.Trajectory =>
      ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
        (sys.altitude ^ 2 + 2 * ‖q_ref i.castSucc - sys.userPos k‖ ^ 2 -
            ‖q_u i.castSucc - sys.userPos k‖ ^ 2) /
          (sys.altitude ^ 2 + ‖q_ref i.castSucc - sys.userPos k‖ ^ 2) ^ 2)
      (∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
        (-((sys.altitude ^ 2 + ‖q_ref i.castSucc - sys.userPos k‖ ^ 2) ^ 2)⁻¹) •
          sys.distSqFDeriv q_ref k i) q_ref := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have hterm : (fun q_u : sys.Trajectory =>
        (sys.altitude ^ 2 + 2 * ‖q_ref i.castSucc - sys.userPos k‖ ^ 2 -
            ‖q_u i.castSucc - sys.userPos k‖ ^ 2) /
          (sys.altitude ^ 2 + ‖q_ref i.castSucc - sys.userPos k‖ ^ 2) ^ 2) =
        fun q_u => (sys.altitude ^ 2 + 2 * ‖q_ref i.castSucc - sys.userPos k‖ ^ 2) /
            (sys.altitude ^ 2 + ‖q_ref i.castSucc - sys.userPos k‖ ^ 2) ^ 2 +
          (-((sys.altitude ^ 2 + ‖q_ref i.castSucc - sys.userPos k‖ ^ 2) ^ 2)⁻¹) *
            ‖q_u i.castSucc - sys.userPos k‖ ^ 2 := by
      ext q_u
      ring
    rw [hterm]
    exact ((sys.hasFDerivAt_dist_sq q_ref k i).const_mul _).const_add _
  exact hsum.const_mul _

private lemma hasFDerivAt_txSum (q_ref : sys.Trajectory) (alloc : sys.Allocation)
    (k : Fin sys.numUsers) (n : Fin sys.numSlots) :
    ∃ f' : StrongDual ℝ sys.Trajectory,
      HasFDerivAt (fun q_u : sys.Trajectory =>
        (∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
            sys.userLocalEnergy (alloc.userFreq k i)) +
          ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
            sys.tdmaSlotDuration *
              sys.transmitPower k (q_u i.castSucc) (alloc.offloadBits k i)) f' q_ref := by
  refine ⟨∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
    (sys.tdmaSlotDuration * sys.capacityGap * sys.noisePower *
      ((2 : ℝ) ^ (alloc.offloadBits k i / (sys.bandwidth * sys.tdmaSlotDuration)) - 1) /
        sys.refGain) • sys.distSqFDeriv q_ref k i, ?_⟩
  have htx : HasFDerivAt (fun q_u : sys.Trajectory =>
      ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
        sys.tdmaSlotDuration *
          sys.transmitPower k (q_u i.castSucc) (alloc.offloadBits k i))
      (∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
        (sys.tdmaSlotDuration * sys.capacityGap * sys.noisePower *
          ((2 : ℝ) ^ (alloc.offloadBits k i / (sys.bandwidth * sys.tdmaSlotDuration)) - 1) /
            sys.refGain) • sys.distSqFDeriv q_ref k i) q_ref := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have hfun : (fun q_u : sys.Trajectory =>
        sys.tdmaSlotDuration *
          sys.transmitPower k (q_u i.castSucc) (alloc.offloadBits k i)) =
        fun q_u => (sys.tdmaSlotDuration * sys.capacityGap * sys.noisePower *
          ((2 : ℝ) ^ (alloc.offloadBits k i / (sys.bandwidth * sys.tdmaSlotDuration)) - 1) /
            sys.refGain) * (sys.altitude ^ 2 + ‖q_u i.castSucc - sys.userPos k‖ ^ 2) := by
      ext q_u
      exact sys.tdmaSlotDuration_mul_transmitPower_eq k _ _
    rw [hfun]
    exact ((sys.hasFDerivAt_dist_sq q_ref k i).const_add (sys.altitude ^ 2)).const_mul _
  exact htx.const_add _

/-- All objective and constraint functions and their Fréchet derivatives in `p4NonlinearProgram`
agree identically with those of `p3NonlinearProgram` at the expansion trajectory `q_ref`. -/
theorem hasFDerivAt_p4_eq_p3_at_self (q_ref : sys.Trajectory) (alloc : sys.Allocation) :
    (sys.p4NonlinearProgram q_ref alloc).obj = (sys.p3NonlinearProgram alloc).obj ∧
      (sys.p4NonlinearProgram q_ref alloc).eqCon = (sys.p3NonlinearProgram alloc).eqCon ∧
      (∀ j, (sys.p4NonlinearProgram q_ref alloc).ineqCon j q_ref =
        (sys.p3NonlinearProgram alloc).ineqCon j q_ref) ∧
      (∃ f' : sys.Trajectory →L[ℝ] ℝ,
        HasFDerivAt (sys.p4NonlinearProgram q_ref alloc).obj f' q_ref ∧
        HasFDerivAt (sys.p3NonlinearProgram alloc).obj f' q_ref) ∧
      (∀ i, ∃ h' : sys.Trajectory →L[ℝ] ℝ,
        HasFDerivAt ((sys.p4NonlinearProgram q_ref alloc).eqCon i) h' q_ref ∧
        HasFDerivAt ((sys.p3NonlinearProgram alloc).eqCon i) h' q_ref) ∧
      (∀ j, ∃ g' : sys.Trajectory →L[ℝ] ℝ,
        HasFDerivAt ((sys.p4NonlinearProgram q_ref alloc).ineqCon j) g' q_ref ∧
        HasFDerivAt ((sys.p3NonlinearProgram alloc).ineqCon j) g' q_ref) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rintro (⟨k, n⟩ | n)
    · simp [sys.theorem2_harvestedEnergy_eq_self q_ref k n]
    · simp
  · have hp3 : HasFDerivAt sys.p3Obj
        (∑ n : Fin sys.numSlots,
          (sys.propulsionCoeff / ((sys.numUsers : ℝ) * sys.tdmaSlotDuration) ^ 2) •
            (2 • (innerSL ℝ (q_ref n.succ - q_ref n.castSucc)).comp
              (sys.trajEval n.succ - sys.trajEval n.castSucc))) q_ref := by
      have hfun : sys.p3Obj = fun q_u : sys.Trajectory =>
          ∑ n : Fin sys.numSlots,
            (sys.propulsionCoeff / ((sys.numUsers : ℝ) * sys.tdmaSlotDuration) ^ 2) *
              ‖q_u n.succ - q_u n.castSucc‖ ^ 2 := by
        ext q_u
        exact sys.p3Obj_eq_sum_norm_sq q_u
      rw [hfun]
      exact HasFDerivAt.fun_sum fun n _ => (sys.hasFDerivAt_step_norm_sq q_ref n).const_mul _
    exact ⟨_, hp3, hp3⟩
  · rintro (c | c)
    · have h0 : HasFDerivAt (fun q_u : sys.Trajectory => (q_u 0 - sys.initPos) c)
          ((EuclideanSpace.proj (𝕜 := ℝ) c).comp (sys.trajEval 0)) q_ref := by
        have hproj := (EuclideanSpace.proj (𝕜 := ℝ) c).hasFDerivAt.comp q_ref
          ((sys.trajEval 0).hasFDerivAt.sub_const sys.initPos)
        simpa [Function.comp_def, trajEval] using hproj
      exact ⟨_, h0, h0⟩
    · have hF : HasFDerivAt (fun q_u : sys.Trajectory =>
          (q_u (Fin.last sys.numSlots) - sys.finalPos) c)
          ((EuclideanSpace.proj (𝕜 := ℝ) c).comp (sys.trajEval (Fin.last sys.numSlots))) q_ref := by
        have hproj := (EuclideanSpace.proj (𝕜 := ℝ) c).hasFDerivAt.comp q_ref
          ((sys.trajEval (Fin.last sys.numSlots)).hasFDerivAt.sub_const sys.finalPos)
        simpa [Function.comp_def, trajEval] using hproj
      exact ⟨_, hF, hF⟩
  · rintro (⟨k, n⟩ | n)
    · obtain ⟨tx', htx'⟩ := sys.hasFDerivAt_txSum q_ref alloc k n
      refine ⟨sys.harvestFDeriv q_ref k n - tx', ?_, ?_⟩
      · exact (sys.hasFDerivAt_surrogateHarvestedEnergy q_ref k n).fun_sub htx'
      · exact (sys.hasFDerivAt_harvestedEnergy q_ref k n).fun_sub htx'
    · have hsp : HasFDerivAt (fun q_u : sys.Trajectory =>
          (sys.maxSpeed * (sys.numUsers : ℝ) * sys.tdmaSlotDuration) ^ 2 -
            ‖q_u n.succ - q_u n.castSucc‖ ^ 2)
          (-(2 • (innerSL ℝ (q_ref n.succ - q_ref n.castSucc)).comp
            (sys.trajEval n.succ - sys.trajEval n.castSucc))) q_ref :=
        ((hasFDerivAt_const ((sys.maxSpeed * (sys.numUsers : ℝ) * sys.tdmaSlotDuration) ^ 2)
          q_ref).sub (sys.hasFDerivAt_step_norm_sq q_ref n)).congr_fderiv (zero_sub _)
      exact ⟨_, hsp, hsp⟩

/-- **KKT Inheritance ($\mathrm{P}_4 \implies \mathrm{P}_3$)**: any KKT point `(q_ref, μ, lam)` of
the surrogate problem `p4NonlinearProgram` centered at `q_ref` is automatically a KKT point of
the original trajectory problem `p3NonlinearProgram`. -/
theorem isKKTPoint_p3_of_p4 (q_ref : sys.Trajectory) (alloc : sys.Allocation)
    (μ : Fin 2 ⊕ Fin 2 → ℝ)
    (lam : (Fin sys.numUsers × Fin sys.numSlots) ⊕ Fin sys.numSlots → ℝ)
    (hkkt : (sys.p4NonlinearProgram q_ref alloc).IsKKTPoint q_ref μ lam) :
    (sys.p3NonlinearProgram alloc).IsKKTPoint q_ref μ lam := by
  obtain ⟨hobj, heq, hineq_val, ⟨_, hf4, hf3⟩, heq_d, hineq_d⟩ :=
    sys.hasFDerivAt_p4_eq_p3_at_self q_ref alloc
  rw [NonlinearProgram.isKKTPoint_iff] at hkkt ⊢
  obtain ⟨hfeas4, hlam_nonneg, hcompl4, hstat4⟩ := hkkt
  have hfeas3 : (sys.p3NonlinearProgram alloc).IsFeasible q_ref := by
    rw [sys.isFeasible_p3NonlinearProgram_iff]
    rw [sys.isFeasible_p4NonlinearProgram_iff] at hfeas4
    exact (sys.mem_feasibleSetP3_iff alloc).mp
      (sys.feasibleSetP4_subset_feasibleSetP3 q_ref alloc
        ((sys.mem_feasibleSetP4_iff q_ref alloc).mpr hfeas4))
  have hf_eq : fderiv ℝ (sys.p4NonlinearProgram q_ref alloc).obj q_ref =
      fderiv ℝ (sys.p3NonlinearProgram alloc).obj q_ref :=
    hf4.fderiv.trans hf3.fderiv.symm
  have heq_fderiv : ∀ i, fderiv ℝ ((sys.p4NonlinearProgram q_ref alloc).eqCon i) q_ref =
      fderiv ℝ ((sys.p3NonlinearProgram alloc).eqCon i) q_ref := fun i =>
    let ⟨_, hd4, hd3⟩ := heq_d i
    hd4.fderiv.trans hd3.fderiv.symm
  have hineq_fderiv : ∀ j, fderiv ℝ ((sys.p4NonlinearProgram q_ref alloc).ineqCon j) q_ref =
      fderiv ℝ ((sys.p3NonlinearProgram alloc).ineqCon j) q_ref := fun j =>
    let ⟨_, hd4, hd3⟩ := hineq_d j
    hd4.fderiv.trans hd3.fderiv.symm
  refine ⟨hfeas3, hlam_nonneg, fun j => ?_, ?_⟩
  · rw [← hineq_val j]
    exact hcompl4 j
  · simpa only [hf_eq, heq_fderiv, hineq_fderiv] using hstat4

/-! ### 2. Algorithm 1 (Table 1): SCA Descent and Alternating Convergence -/

/-- One-step SCA descent: an optimal solution `q_next` of $\mathrm{P}_4$ centered at
`q_ref ∈ feasibleSetP3 alloc` remains in `feasibleSetP3 alloc` with non-increasing `p3Obj`. -/
theorem sca_step_descent {alloc : sys.Allocation} {q_ref q_next : sys.Trajectory}
    (hq_ref : q_ref ∈ sys.feasibleSetP3 alloc)
    (hopt : sys.IsOptimalP4 q_ref alloc q_next) :
    q_next ∈ sys.feasibleSetP3 alloc ∧ sys.p3Obj q_next ≤ sys.p3Obj q_ref := by
  rw [isOptimalP4_iff] at hopt
  exact ⟨sys.feasibleSetP4_subset_feasibleSetP3 q_ref alloc
      ((sys.mem_feasibleSetP4_iff q_ref alloc).mpr hopt.1),
    hopt.2 q_ref ((sys.mem_feasibleSetP4_iff q_ref alloc).mp
      (sys.self_mem_feasibleSetP4_of_mem_feasibleSetP3 hq_ref))⟩

/-- Inner SCA sequence convergence: any trajectory sequence starting in `feasibleSetP3 alloc`
with `q (j + 1)` optimal for $\mathrm{P}_4$ around `q j` stays $\mathrm{P}_3$-feasible, has
antitone propulsion energy, and converges to its infimum. -/
theorem sca_sequence_antitone_tendsto {alloc : sys.Allocation} (q : ℕ → sys.Trajectory)
    (hq0 : q 0 ∈ sys.feasibleSetP3 alloc)
    (hstep : ∀ j : ℕ, sys.IsOptimalP4 (q j) alloc (q (j + 1))) :
    (∀ j : ℕ, q j ∈ sys.feasibleSetP3 alloc) ∧
      Antitone (fun j : ℕ => sys.p3Obj (q j)) ∧
      Filter.Tendsto (fun j : ℕ => sys.p3Obj (q j)) Filter.atTop
        (nhds (⨅ j : ℕ, sys.p3Obj (q j))) := by
  have hfeas : ∀ j : ℕ, q j ∈ sys.feasibleSetP3 alloc := by
    intro j
    induction j with
    | zero => exact hq0
    | succ j ih => exact (sys.sca_step_descent ih (hstep j)).1
  have hanti : Antitone (fun j : ℕ => sys.p3Obj (q j)) :=
    antitone_nat_of_succ_le fun j => (sys.sca_step_descent (hfeas j) (hstep j)).2
  have hbdd : BddBelow (Set.range (fun j : ℕ => sys.p3Obj (q j))) :=
    ⟨0, by rintro _ ⟨j, rfl⟩; exact sys.p3Obj_nonneg (q j)⟩
  exact ⟨hfeas, hanti, tendsto_atTop_ciInf hanti hbdd⟩

/-- Inner SCA stopping criterion (repaired Table 1 termination rule): total Euclidean trajectory
change $\sum_{n=1}^N \|\mathbf{q}_{\mathrm{curr}}[n] - \mathbf{q}_{\mathrm{prev}}[n]\| \le \xi$
across slots $1, \dots, N$. -/
def algorithm1InnerStoppingCriterion (q_curr q_prev : sys.Trajectory) (tol : ℝ) : Prop :=
  (∑ n : Fin sys.numSlots, ‖q_curr n.castSucc - q_prev n.castSucc‖) ≤ tol

/-- Definitional unfolding of `SystemParams.algorithm1InnerStoppingCriterion`. -/
theorem algorithm1InnerStoppingCriterion_def (q_curr q_prev : sys.Trajectory) (tol : ℝ) :
    sys.algorithm1InnerStoppingCriterion q_curr q_prev tol =
      ((∑ n : Fin sys.numSlots, ‖q_curr n.castSucc - q_prev n.castSucc‖) ≤ tol) := by
  rw [algorithm1InnerStoppingCriterion]

/-- Outer alternating-optimization stopping criterion (Table 1):
$|E_{\mathrm{curr}} - E_{\mathrm{prev}}| \le \xi_1$. -/
def algorithm1OuterStoppingCriterion (e_curr e_prev tol₁ : ℝ) : Prop :=
  |e_curr - e_prev| ≤ tol₁

/-- Definitional unfolding of `SystemParams.algorithm1OuterStoppingCriterion`. -/
theorem algorithm1OuterStoppingCriterion_def (e_curr e_prev tol₁ : ℝ) :
    algorithm1OuterStoppingCriterion e_curr e_prev tol₁ = (|e_curr - e_prev| ≤ tol₁) := by
  rw [algorithm1OuterStoppingCriterion]

end SystemParams

/-- Outer alternating-optimization iterate sequence generated by Algorithm 1 (Table 1):
starting from a $C6, C7$-feasible trajectory `traj 0`, each outer step `i` optimizes the
offloading and CPU-frequency subproblem $\mathrm{P}_2$ at `traj i` to obtain `alloc i`, and then
updates the trajectory to `traj (i + 1)` via the inner SCA trajectory subproblem for `alloc i`. -/
structure Algorithm1Iter (sys : SystemParams) where
  /-- Outer trajectory iterate $\mathbf{q}_u^i$. -/
  traj : ℕ → sys.Trajectory
  /-- Outer offloading and CPU-frequency allocation iterate at iteration $i$. -/
  alloc : ℕ → sys.Allocation
  /-- Initial trajectory satisfies the maximum flying speed constraint $C6$. -/
  init_c6 : sys.ConstraintC6 (traj 0)
  /-- Initial trajectory satisfies the prescribed endpoint condition $C7$. -/
  init_c7 : sys.ConstraintC7 (traj 0)
  /-- At each outer iteration $i$, `alloc i` satisfies constraints $C1$–$C5$ and $C8$ for the
  given trajectory `traj i`. -/
  alloc_feas : ∀ i : ℕ, sys.ConstraintC1 (alloc i) ∧ sys.ConstraintC2 (traj i) (alloc i) ∧
    sys.ConstraintC3 (alloc i) ∧ sys.ConstraintC4 (alloc i) ∧
    sys.ConstraintC5 (alloc i) ∧ sys.ConstraintC8 (alloc i)
  /-- At each outer iteration $i$, `alloc i` minimizes the UAV offloading computation energy
  objective of $\mathrm{P}_2$ for the given trajectory `traj i`. -/
  alloc_opt : ∀ (i : ℕ) (a' : sys.Allocation), sys.ConstraintC1 a' →
    sys.ConstraintC2 (traj i) a' → sys.ConstraintC3 a' → sys.ConstraintC4 a' →
    sys.ConstraintC5 a' → sys.ConstraintC8 a' →
    (∑ n ∈ univ.filter (fun n : Fin sys.numSlots => 0 < n.val),
        sys.uavOffloadEnergy ((alloc i).uavFreq n)) ≤
      ∑ n ∈ univ.filter (fun n : Fin sys.numSlots => 0 < n.val),
        sys.uavOffloadEnergy (a'.uavFreq n)
  /-- At each outer iteration $i$, `traj (i + 1)` is returned by the inner SCA trajectory
  subproblem for `alloc i`, remaining $\mathrm{P}_3$-feasible without increasing `p3Obj`. -/
  traj_step : ∀ i : ℕ, sys.IsFeasibleP3 (alloc i) (traj (i + 1)) ∧
    sys.p3Obj (traj (i + 1)) ≤ sys.p3Obj (traj i)

/-- Constructor building an `Algorithm1Iter` directly from explicit inner SCA trajectories
`inner i : ℕ → sys.Trajectory` solving Problem $\mathrm{P}_4$ iteratively and stopping at index
`steps i` (with `steps i = 0` or `algorithm1InnerStoppingCriterion` satisfied). -/
noncomputable def Algorithm1Iter.ofInnerSCA (sys : SystemParams)
    (traj : ℕ → sys.Trajectory) (alloc : ℕ → sys.Allocation)
    (init_c6 : sys.ConstraintC6 (traj 0)) (init_c7 : sys.ConstraintC7 (traj 0))
    (alloc_feas : ∀ i : ℕ, sys.ConstraintC1 (alloc i) ∧ sys.ConstraintC2 (traj i) (alloc i) ∧
      sys.ConstraintC3 (alloc i) ∧ sys.ConstraintC4 (alloc i) ∧
      sys.ConstraintC5 (alloc i) ∧ sys.ConstraintC8 (alloc i))
    (alloc_opt : ∀ (i : ℕ) (a' : sys.Allocation), sys.ConstraintC1 a' →
      sys.ConstraintC2 (traj i) a' → sys.ConstraintC3 a' → sys.ConstraintC4 a' →
      sys.ConstraintC5 a' → sys.ConstraintC8 a' →
      (∑ n ∈ univ.filter (fun n : Fin sys.numSlots => 0 < n.val),
          sys.uavOffloadEnergy ((alloc i).uavFreq n)) ≤
        ∑ n ∈ univ.filter (fun n : Fin sys.numSlots => 0 < n.val),
          sys.uavOffloadEnergy (a'.uavFreq n))
    (inner : ℕ → ℕ → sys.Trajectory) (steps : ℕ → ℕ)
    (hinner0 : ∀ i : ℕ, inner i 0 = traj i)
    (hinner_step : ∀ i j : ℕ, sys.IsOptimalP4 (inner i j) (alloc i) (inner i (j + 1)))
    (hupdate : ∀ i : ℕ, traj (i + 1) = inner i (steps i)) :
    Algorithm1Iter sys where
  traj := traj
  alloc := alloc
  init_c6 := init_c6
  init_c7 := init_c7
  alloc_feas := alloc_feas
  alloc_opt := alloc_opt
  traj_step := by
    have hc67 : ∀ i : ℕ, sys.ConstraintC6 (traj i) ∧ sys.ConstraintC7 (traj i) := by
      intro i
      induction i with
      | zero => exact ⟨init_c6, init_c7⟩
      | succ i ih =>
        have hq0 : inner i 0 ∈ sys.feasibleSetP3 (alloc i) := by
          rw [hinner0 i, SystemParams.mem_feasibleSetP3_iff, SystemParams.isFeasibleP3_iff]
          exact ⟨(alloc_feas i).2.1, ih.1, ih.2⟩
        have hsca := sys.sca_sequence_antitone_tendsto (inner i) hq0 (hinner_step i)
        have hfeas : sys.IsFeasibleP3 (alloc i) (traj (i + 1)) := by
          rw [hupdate i, ← SystemParams.mem_feasibleSetP3_iff]
          exact hsca.1 (steps i)
        rw [SystemParams.isFeasibleP3_iff] at hfeas
        exact ⟨hfeas.2.1, hfeas.2.2⟩
    intro i
    have hq0 : inner i 0 ∈ sys.feasibleSetP3 (alloc i) := by
      rw [hinner0 i, SystemParams.mem_feasibleSetP3_iff, SystemParams.isFeasibleP3_iff]
      exact ⟨(alloc_feas i).2.1, (hc67 i).1, (hc67 i).2⟩
    have hsca := sys.sca_sequence_antitone_tendsto (inner i) hq0 (hinner_step i)
    have hfeas : sys.IsFeasibleP3 (alloc i) (traj (i + 1)) := by
      rw [hupdate i, ← SystemParams.mem_feasibleSetP3_iff]
      exact hsca.1 (steps i)
    have hle : sys.p3Obj (traj (i + 1)) ≤ sys.p3Obj (traj i) := by
      rw [hupdate i, ← hinner0 i]
      exact hsca.2.1 (Nat.zero_le (steps i))
    exact ⟨hfeas, hle⟩

/-- **Algorithm 1 Feasibility and Monotonic Convergence**: every iterate `(it.traj i, it.alloc i)`
is jointly feasible for Problem $\mathrm{P}_1$, the total UAV energy `totalUavEnergy` is
monotonically non-increasing and bounded below by $T P_u$, and the objective sequence converges to
its infimum. -/
theorem algorithm1_antitone_and_tendsto {sys : SystemParams} (it : Algorithm1Iter sys) :
    (∀ i : ℕ, sys.IsFeasibleP1 (it.traj i) (it.alloc i)) ∧
      Antitone (fun i : ℕ => sys.totalUavEnergy (it.traj i) (it.alloc i)) ∧
      (∀ i : ℕ, sys.horizon * sys.uavPower ≤ sys.totalUavEnergy (it.traj i) (it.alloc i)) ∧
      Filter.Tendsto (fun i : ℕ => sys.totalUavEnergy (it.traj i) (it.alloc i)) Filter.atTop
        (nhds (⨅ i : ℕ, sys.totalUavEnergy (it.traj i) (it.alloc i))) := by
  have hc67 : ∀ i : ℕ, sys.ConstraintC6 (it.traj i) ∧ sys.ConstraintC7 (it.traj i) := by
    intro i
    cases i with
    | zero => exact ⟨it.init_c6, it.init_c7⟩
    | succ i =>
      have hfeas := (it.traj_step i).1
      rw [SystemParams.isFeasibleP3_iff] at hfeas
      exact ⟨hfeas.2.1, hfeas.2.2⟩
  have hP1 : ∀ i : ℕ, sys.IsFeasibleP1 (it.traj i) (it.alloc i) := by
    intro i
    rw [SystemParams.isFeasibleP1_def]
    obtain ⟨hc1, hc2, hc3, hc4, hc5, hc8⟩ := it.alloc_feas i
    exact ⟨hc1, hc2, hc3, hc4, hc5, (hc67 i).1, (hc67 i).2, hc8⟩
  have hanti : Antitone (fun i : ℕ => sys.totalUavEnergy (it.traj i) (it.alloc i)) := by
    refine antitone_nat_of_succ_le fun i => ?_
    have htraj : sys.totalUavEnergy (it.traj (i + 1)) (it.alloc i) ≤
        sys.totalUavEnergy (it.traj i) (it.alloc i) := by
      rw [sys.totalUavEnergy_eq_p3Obj_add_offload, sys.totalUavEnergy_eq_p3Obj_add_offload]
      linarith [(it.traj_step i).2]
    have halloc : sys.totalUavEnergy (it.traj (i + 1)) (it.alloc (i + 1)) ≤
        sys.totalUavEnergy (it.traj (i + 1)) (it.alloc i) := by
      rw [sys.totalUavEnergy_eq_p3Obj_add_offload, sys.totalUavEnergy_eq_p3Obj_add_offload]
      obtain ⟨hc1, _, hc3, hc4, hc5, hc8⟩ := it.alloc_feas i
      have hc2' : sys.ConstraintC2 (it.traj (i + 1)) (it.alloc i) := by
        have hfeas := (it.traj_step i).1
        rw [SystemParams.isFeasibleP3_iff] at hfeas
        exact hfeas.1
      have hopt := it.alloc_opt (i + 1) (it.alloc i) hc1 hc2' hc3 hc4 hc5 hc8
      linarith
    exact halloc.trans htraj
  have hlb : ∀ i : ℕ, sys.horizon * sys.uavPower ≤ sys.totalUavEnergy (it.traj i) (it.alloc i) :=
    fun i => sys.totalUavEnergy_ge_horizon_mul_uavPower (it.alloc_feas i).2.2.2.2.2
  have hbdd : BddBelow (Set.range (fun i : ℕ => sys.totalUavEnergy (it.traj i) (it.alloc i))) :=
    ⟨sys.horizon * sys.uavPower, by rintro _ ⟨i, rfl⟩; exact hlb i⟩
  exact ⟨hP1, hanti, hlb, tendsto_atTop_ciInf hanti hbdd⟩

/-! ### 3. Non-Vacuity Witnesses -/

/-- Non-vacuity check: `benchmarkSystemParams.straightLineTrajectory` is feasible and globally
optimal for Problem $\mathrm{P}_3$ and for Problem $\mathrm{P}_4$ centered at itself under
`benchmarkAllocation`, as well as feasible for `p3NonlinearProgram` and `p4NonlinearProgram`. -/
theorem benchmark_straightLine_isFeasible_and_optimal_p3_p4 :
    benchmarkSystemParams.IsFeasibleP3 benchmarkAllocation
        benchmarkSystemParams.straightLineTrajectory ∧
      benchmarkSystemParams.IsOptimalP3 benchmarkAllocation
        benchmarkSystemParams.straightLineTrajectory ∧
      benchmarkSystemParams.IsFeasibleP4 benchmarkSystemParams.straightLineTrajectory
        benchmarkAllocation benchmarkSystemParams.straightLineTrajectory ∧
      benchmarkSystemParams.IsOptimalP4 benchmarkSystemParams.straightLineTrajectory
        benchmarkAllocation benchmarkSystemParams.straightLineTrajectory ∧
      (benchmarkSystemParams.p3NonlinearProgram benchmarkAllocation).IsFeasible
        benchmarkSystemParams.straightLineTrajectory ∧
      (benchmarkSystemParams.p4NonlinearProgram benchmarkSystemParams.straightLineTrajectory
        benchmarkAllocation).IsFeasible benchmarkSystemParams.straightLineTrajectory := by
  have hp1 := benchmarkSystemParams_isFeasibleP1
  rw [SystemParams.isFeasibleP1_def] at hp1
  obtain ⟨_, hc2, _, _, _, hc6, hc7, _⟩ := hp1
  have hp3 : benchmarkSystemParams.IsFeasibleP3 benchmarkAllocation
      benchmarkSystemParams.straightLineTrajectory := by
    rw [SystemParams.isFeasibleP3_iff]
    exact ⟨hc2, hc6, hc7⟩
  have hopt3 : benchmarkSystemParams.IsOptimalP3 benchmarkAllocation
      benchmarkSystemParams.straightLineTrajectory := by
    rw [SystemParams.isOptimalP3_iff]
    refine ⟨hp3, fun q' hq' => ?_⟩
    rw [SystemParams.isFeasibleP3_iff] at hq'
    exact benchmarkSystemParams.straightLineTrajectory_p3Obj_le_of_constraintC7 hq'.2.2
  have hp4 : benchmarkSystemParams.IsFeasibleP4 benchmarkSystemParams.straightLineTrajectory
      benchmarkAllocation benchmarkSystemParams.straightLineTrajectory := by
    rw [← SystemParams.mem_feasibleSetP4_iff]
    exact benchmarkSystemParams.self_mem_feasibleSetP4_of_mem_feasibleSetP3
      ((SystemParams.mem_feasibleSetP3_iff _ _).mpr hp3)
  have hopt4 : benchmarkSystemParams.IsOptimalP4 benchmarkSystemParams.straightLineTrajectory
      benchmarkAllocation benchmarkSystemParams.straightLineTrajectory := by
    rw [SystemParams.isOptimalP4_iff]
    refine ⟨hp4, fun q' hq' => ?_⟩
    rw [SystemParams.isFeasibleP4_iff] at hq'
    exact benchmarkSystemParams.straightLineTrajectory_p3Obj_le_of_constraintC7 hq'.2.2
  have hnlp3 :=
    (benchmarkSystemParams.isFeasible_p3NonlinearProgram_iff benchmarkAllocation
      benchmarkSystemParams.straightLineTrajectory).mpr hp3
  have hnlp4 :=
    (benchmarkSystemParams.isFeasible_p4NonlinearProgram_iff
      benchmarkSystemParams.straightLineTrajectory benchmarkAllocation
      benchmarkSystemParams.straightLineTrajectory).mpr hp4
  exact ⟨hp3, hopt3, hp4, hopt4, hnlp3, hnlp4⟩

private noncomputable def witnessSystemParams : SystemParams where
  numUsers := 2
  numSlots := 2
  altitude := 10
  horizon := 2
  refGain := (10 : ℝ) ^ (-5 : ℤ)
  harvestEff := 4 / 5
  uavPower := (10 : ℝ) ^ (7 : ℤ)
  bandwidth := 4 * (10 : ℝ) ^ (7 : ℤ)
  noisePower := (10 : ℝ) ^ (-9 : ℤ)
  capacityGap := 1
  capacitance := (10 : ℝ) ^ (-28 : ℤ)
  uavMass := 965 / 100
  cyclesPerBit := 1000
  maxSpeed := 10
  userPos := ![point2D 0 0, point2D 0 10]
  initPos := point2D 0 0
  finalPos := point2D 10 0
  reqBits := ![100, 200]
  numUsers_pos := by decide
  two_le_numSlots := by decide
  altitude_pos := by norm_num
  horizon_pos := by norm_num
  refGain_pos := by norm_num
  harvestEff_pos := by norm_num
  harvestEff_le_one := by norm_num
  uavPower_pos := by norm_num
  bandwidth_pos := by norm_num
  noisePower_pos := by norm_num
  capacityGap_pos := by norm_num
  capacitance_pos := by norm_num
  uavMass_pos := by norm_num
  cyclesPerBit_pos := by norm_num
  maxSpeed_pos := by norm_num
  reqBits_nonneg := by
    intro k
    fin_cases k <;> norm_num

private noncomputable def witnessAllocation : witnessSystemParams.Allocation where
  uavFreq := fun _ => 0
  offloadBits := fun _ _ => 0
  userFreq := fun k _ =>
    witnessSystemParams.reqBits k * witnessSystemParams.cyclesPerBit /
      witnessSystemParams.horizon

/-- Non-degenerate existence witness for `Algorithm1Iter`: with $K = 2$ users, $N = 2$ slots,
strictly positive required bits $R_k > 0$, and distinct endpoints
$\mathbf{q}_0 \ne \mathbf{q}_F$, there exists a valid `Algorithm1Iter` constructed via
`Algorithm1Iter.ofInnerSCA` satisfying the inner stopping criterion for every tolerance
$\xi \ge 0$. -/
theorem exists_nondegenerate_algorithm1Iter :
    ∃ (sys : SystemParams) (it : Algorithm1Iter sys),
      (∀ k : Fin sys.numUsers, 0 < sys.reqBits k) ∧
      sys.initPos ≠ sys.finalPos ∧
      ∀ (i : ℕ) {tol : ℝ}, 0 ≤ tol →
        sys.algorithm1InnerStoppingCriterion (it.traj (i + 1)) (it.traj i) tol := by
  have hlam : witnessSystemParams.tdmaSlotDuration = (1 : ℝ) / 2 := by
    rw [SystemParams.tdmaSlotDuration_def]
    norm_num [witnessSystemParams]
  have hklam : (witnessSystemParams.numUsers : ℝ) * witnessSystemParams.tdmaSlotDuration = 1 := by
    rw [hlam]
    norm_num [witnessSystemParams]
  have hc6 : witnessSystemParams.ConstraintC6 witnessSystemParams.straightLineTrajectory := by
    apply SystemParams.straightLineTrajectory_constraintC6
    dsimp only [witnessSystemParams]
    rw [← Real.sqrt_sq (norm_nonneg _), point2D_norm_sq_sub]
    norm_num
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hc7 : witnessSystemParams.ConstraintC7 witnessSystemParams.straightLineTrajectory :=
    witnessSystemParams.straightLineTrajectory_constraintC7
  have hc1 : witnessSystemParams.ConstraintC1 witnessAllocation := by
    rw [SystemParams.constraintC1_def]
    intro k
    have hoff : (∑ n ∈ univ.filter (fun n : Fin witnessSystemParams.numSlots =>
        n.val < witnessSystemParams.numSlots - 1), witnessAllocation.offloadBits k n) = 0 := by
      simp [witnessAllocation]
    rw [hoff, add_zero]
    have hterm : ∀ n : Fin witnessSystemParams.numSlots,
        witnessSystemParams.tdmaSlotDuration * (witnessSystemParams.numUsers : ℝ) *
            witnessAllocation.userFreq k n / witnessSystemParams.cyclesPerBit =
          witnessSystemParams.reqBits k / 2 := by
      intro n
      have hM : witnessSystemParams.cyclesPerBit ≠ 0 := witnessSystemParams.cyclesPerBit_pos.ne'
      have hT : witnessSystemParams.horizon = 2 := rfl
      dsimp only [witnessAllocation]
      have hlin : witnessSystemParams.tdmaSlotDuration * (witnessSystemParams.numUsers : ℝ) *
          (witnessSystemParams.reqBits k * witnessSystemParams.cyclesPerBit /
            witnessSystemParams.horizon) / witnessSystemParams.cyclesPerBit =
          ((witnessSystemParams.numUsers : ℝ) * witnessSystemParams.tdmaSlotDuration) *
            (witnessSystemParams.reqBits k / witnessSystemParams.horizon) *
            (witnessSystemParams.cyclesPerBit / witnessSystemParams.cyclesPerBit) := by
        ring
      rw [hlin, hklam, hT, div_self hM]
      ring
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hN : witnessSystemParams.numSlots = 2 := rfl
    rw [hN]
    ring
  have hc2 : witnessSystemParams.ConstraintC2
      witnessSystemParams.straightLineTrajectory witnessAllocation := by
    rw [SystemParams.constraintC2_def]
    intro k n
    have htx : (∑ i ∈ univ.filter (fun i : Fin witnessSystemParams.numSlots => i.val ≤ n.val),
        witnessSystemParams.tdmaSlotDuration * witnessSystemParams.transmitPower k
          (witnessSystemParams.straightLineTrajectory i.castSucc)
          (witnessAllocation.offloadBits k i)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [witnessAllocation]
    rw [htx, add_zero, SystemParams.harvestedEnergy_def]
    refine Finset.sum_le_sum fun i _ => ?_
    have hloc_le : witnessSystemParams.userLocalEnergy (witnessAllocation.userFreq k i) ≤
        (1 : ℝ) / 100 := by
      rw [SystemParams.userLocalEnergy_def]
      have hfreq : witnessAllocation.userFreq k i ≤ 100000 := by
        fin_cases k <;> simp [witnessAllocation, witnessSystemParams] <;> norm_num
      have hfreq0 : 0 ≤ witnessAllocation.userFreq k i := by
        fin_cases k <;> simp [witnessAllocation, witnessSystemParams] <;> norm_num
      have hpow : witnessAllocation.userFreq k i ^ 3 ≤ (100000 : ℝ) ^ 3 :=
        pow_le_pow_left₀ hfreq0 hfreq 3
      have hcap : witnessSystemParams.capacitance = (10 : ℝ) ^ (-28 : ℤ) := rfl
      rw [mul_assoc witnessSystemParams.capacitance, hklam, mul_one, hcap]
      nlinarith [show (0 : ℝ) < (10 : ℝ) ^ (-28 : ℤ) by norm_num]
    have hslot_ge : (1 : ℝ) / 100 ≤ witnessSystemParams.slotHarvestedEnergy k
        (witnessSystemParams.straightLineTrajectory i.castSucc) := by
      rw [SystemParams.slotHarvestedEnergy_def, SystemParams.channelGain_def,
        SystemParams.straightLineTrajectory_def]
      have hpos : witnessSystemParams.initPos +
          (((i.castSucc).val : ℝ) / (witnessSystemParams.numSlots : ℝ)) •
            (witnessSystemParams.finalPos - witnessSystemParams.initPos) =
          point2D (((i.val : ℝ) / 2) * 10) 0 := by
        rw [Fin.val_castSucc]
        ext c
        fin_cases c <;> simp [witnessSystemParams]
      rw [hpos]
      have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
      have hi2 : (i.val : ℝ) ≤ 2 := by exact_mod_cast le_of_lt i.isLt
      have hbound : witnessSystemParams.altitude ^ 2 +
          ‖point2D (((i.val : ℝ) / 2) * 10) 0 - witnessSystemParams.userPos k‖ ^ 2 ≤ 300 := by
        fin_cases k <;> simp [witnessSystemParams, point2D_norm_sq_sub] <;> nlinarith
      have hden_pos : 0 < witnessSystemParams.altitude ^ 2 +
          ‖point2D (((i.val : ℝ) / 2) * 10) 0 - witnessSystemParams.userPos k‖ ^ 2 :=
        witnessSystemParams.altitude_sq_add_dist_sq_pos k _
      have hch : (10 : ℝ) ^ (-5 : ℤ) / 300 ≤ witnessSystemParams.refGain /
          (witnessSystemParams.altitude ^ 2 +
            ‖point2D (((i.val : ℝ) / 2) * 10) 0 - witnessSystemParams.userPos k‖ ^ 2) := by
        have href : witnessSystemParams.refGain = (10 : ℝ) ^ (-5 : ℤ) := rfl
        rw [href]
        exact div_le_div_of_nonneg_left (by norm_num) hden_pos hbound
      have hN : (witnessSystemParams.numSlots : ℝ) = 2 := by norm_num [witnessSystemParams]
      have hT : witnessSystemParams.horizon = 2 := rfl
      have heff : witnessSystemParams.harvestEff = 4 / 5 := rfl
      have hP : witnessSystemParams.uavPower = (10 : ℝ) ^ (7 : ℤ) := rfl
      rw [hN, hT, heff, hP]
      have hmul : (2 : ℝ) * (4 / 5) * ((10 : ℝ) ^ (-5 : ℤ) / 300) * (10 : ℝ) ^ (7 : ℤ) / 2 ≤
          (2 : ℝ) * (4 / 5) *
            (witnessSystemParams.refGain / (witnessSystemParams.altitude ^ 2 +
              ‖point2D (((i.val : ℝ) / 2) * 10) 0 - witnessSystemParams.userPos k‖ ^ 2)) *
            (10 : ℝ) ^ (7 : ℤ) / 2 := by
        gcongr
      norm_num at hmul ⊢
      linarith
    exact hloc_le.trans hslot_ge
  have hc3 : witnessSystemParams.ConstraintC3 witnessAllocation := by
    rw [SystemParams.constraintC3_def]
    intro _ _
    simp [witnessAllocation]
  have hc4 : witnessSystemParams.ConstraintC4 witnessAllocation := by
    rw [SystemParams.constraintC4_def]
    simp [witnessAllocation]
  have hc5 : witnessSystemParams.ConstraintC5 witnessAllocation := by
    rw [SystemParams.constraintC5_def]
    simp [witnessAllocation]
  have hc8 : witnessSystemParams.ConstraintC8 witnessAllocation := by
    rw [SystemParams.constraintC8_def]
    refine ⟨fun _ => le_rfl, fun k _ => ?_⟩
    fin_cases k <;> simp [witnessAllocation, witnessSystemParams] <;> norm_num
  have hp4_opt : witnessSystemParams.IsOptimalP4 witnessSystemParams.straightLineTrajectory
      witnessAllocation witnessSystemParams.straightLineTrajectory := by
    rw [SystemParams.isOptimalP4_iff]
    refine ⟨?_, fun q' hq' => ?_⟩
    · rw [← SystemParams.mem_feasibleSetP4_iff]
      exact witnessSystemParams.self_mem_feasibleSetP4_of_mem_feasibleSetP3
        ((SystemParams.mem_feasibleSetP3_iff _ _).mpr
          ((SystemParams.isFeasibleP3_iff _ _ _).mpr ⟨hc2, hc6, hc7⟩))
    · rw [SystemParams.isFeasibleP4_iff] at hq'
      exact witnessSystemParams.straightLineTrajectory_p3Obj_le_of_constraintC7 hq'.2.2
  let it : Algorithm1Iter witnessSystemParams :=
    Algorithm1Iter.ofInnerSCA witnessSystemParams
      (fun _ => witnessSystemParams.straightLineTrajectory)
      (fun _ => witnessAllocation)
      hc6 hc7
      (fun _ => ⟨hc1, hc2, hc3, hc4, hc5, hc8⟩)
      (fun _ a' _ _ _ _ _ ha8 => by
        have hzero : (∑ n ∈ univ.filter (fun n : Fin witnessSystemParams.numSlots => 0 < n.val),
            witnessSystemParams.uavOffloadEnergy (witnessAllocation.uavFreq n)) = 0 := by
          simp [witnessAllocation]
        rw [hzero]
        rw [SystemParams.constraintC8_def] at ha8
        exact Finset.sum_nonneg fun n _ => witnessSystemParams.uavOffloadEnergy_nonneg (ha8.1 n))
      (fun _ _ => witnessSystemParams.straightLineTrajectory)
      (fun _ => 1)
      (fun _ => rfl)
      (fun _ _ => hp4_opt)
      (fun _ => rfl)
  refine ⟨witnessSystemParams, it, ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> simp [witnessSystemParams]
  · intro heq
    have h0 := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) heq
    norm_num [witnessSystemParams] at h0
  · intro i tol htol
    rw [SystemParams.algorithm1InnerStoppingCriterion_def]
    dsimp only [it, Algorithm1Iter.ofInnerSCA]
    simpa using htol

end Papers.arxiv_1802_03906

end
