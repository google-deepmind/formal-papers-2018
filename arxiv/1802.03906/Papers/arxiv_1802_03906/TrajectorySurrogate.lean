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

public import Papers.arxiv_1802_03906.SystemModel
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Trajectory Subproblem $\mathrm{P}_3$, Theorem 2, and Convex Surrogate $\mathrm{P}_4$

This module formalizes the trajectory optimization subproblem $\mathrm{P}_3$ (Equations (9a)–(9b)),
the scalar convexity supporting-tangent inequality (Equation (11)), Theorem 2 (the global concave
lower bound on cumulative harvested energy, Equations (10a)–(10b)), and the convex surrogate
subproblem $\mathrm{P}_4$ (Equations (12a)–(12c)) together with its convexity and
inner-approximation properties from Section III.C of Fuhui Zhou, Yongpeng Wu, Haijian Sun, and
Zheng Chu, *UAV-Enabled Mobile Edge Computing: Offloading Optimization and Trajectory Design*
(`arXiv:1802.03906v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `SystemParams.p3Obj`, `SystemParams.IsFeasibleP3`, `SystemParams.feasibleSetP3`,
  `SystemParams.IsOptimalP3`, `SystemParams.convexOn_p3Obj`,
  `SystemParams.convex_constraintC6_inter_C7`,
  `SystemParams.straightLineTrajectory_p3Obj_le_of_constraintC7`: Problem $\mathrm{P}_3$
  (Equations (9a)–(9b)) and convexity/straight-line lower-bound properties.
* `inv_linear_sub_tangent_eq`, `inv_linear_ge_tangent`, `inv_linear_eq_tangent_iff`,
  `convexOn_inv_linear`, `strictConvexOn_inv_linear`: first-order supporting hyperplane and
  convexity of $z \mapsto a / (b + z)$ on $[0, \infty)$ (Equation (11)).
* `SystemParams.surrogateChannelSum`, `SystemParams.surrogateHarvestedEnergy`,
  `SystemParams.harvestedEnergy_eq_tdma_sum`, `SystemParams.theorem2_harvestedEnergy_lowerBound`,
  `SystemParams.theorem2_harvestedEnergy_eq_self`, `SystemParams.concaveOn_surrogateChannelSum`,
  `SystemParams.concaveOn_surrogateHarvestedEnergy`: Theorem 2 (Equations (10a)–(10b)).
* `SystemParams.ConstraintC2Approx`, `SystemParams.IsFeasibleP4`, `SystemParams.feasibleSetP4`,
  `SystemParams.IsOptimalP4`, `SystemParams.convex_feasibleSetP4`,
  `SystemParams.feasibleSetP4_subset_feasibleSetP3`,
  `SystemParams.self_mem_feasibleSetP4_of_mem_feasibleSetP3`: convex surrogate Problem
  $\mathrm{P}_4$ (Equations (12a)–(12c)) and inner-approximation soundness.

## Source correspondence

* Section III.C (`ICC4.tex:157-192`): Problem $\mathrm{P}_3$ (Eqs. (9a)–(9b)), Theorem 2
  (Eqs. (10a)–(10b)), Equation (11), and Problem $\mathrm{P}_4$ (Eqs. (12a)–(12c)).
-/

public section

namespace Papers.arxiv_1802_03906

open Finset
open scoped RealInnerProductSpace Topology BigOperators

/-! ### Auxiliary Convexity Helpers -/

private lemma convexOn_univ_norm_sq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    ConvexOn ℝ Set.univ (fun x : E => ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc
      ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hquad : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * b * (‖x‖ - ‖y‖) ^ 2 := by
      calc
        a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2
          = (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - (a * ‖x‖ + b * ‖y‖) ^ 2 := by
              rw [hab, one_mul]
        _ = a * b * (‖x‖ - ‖y‖) ^ 2 := by ring
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]
  simpa [smul_eq_mul] using hsq.trans hquad

private lemma convexOn_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) (t : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ t, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s (fun x => ∑ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) hs
  | @insert a s' ha ih =>
    have hfa : ConvexOn ℝ s (f a) := hf a (Finset.mem_insert_self a s')
    have hfs : ConvexOn ℝ s (fun x => ∑ i ∈ s', f i x) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum := hfa.add hfs
    refine hsum.congr fun x _ => ?_
    simp [Finset.sum_insert ha]

private lemma concaveOn_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) (t : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ t, ConcaveOn ℝ s (f i)) :
    ConcaveOn ℝ s (fun x => ∑ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using concaveOn_const (0 : ℝ) hs
  | @insert a s' ha ih =>
    have hfa : ConcaveOn ℝ s (f a) := hf a (Finset.mem_insert_self a s')
    have hfs : ConcaveOn ℝ s (fun x => ∑ i ∈ s', f i x) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum := hfa.add hfs
    refine hsum.congr fun x _ => ?_
    simp [Finset.sum_insert ha]

namespace SystemParams

variable (sys : SystemParams)

/-! ### 1. Problem $\mathrm{P}_3$: Trajectory Optimization Formulation and Convexity -/

/-- Objective function of Problem $\mathrm{P}_3$: total UAV propulsion energy
$\sum_{n=1}^N \kappa \|v_u[n]\|^2$ over all slots. -/
noncomputable def p3Obj (q_u : sys.Trajectory) : ℝ :=
  ∑ n : Fin sys.numSlots, sys.propulsionEnergy (q_u n.succ) (q_u n.castSucc)

/-- Definitional unfolding of `SystemParams.p3Obj`. -/
theorem p3Obj_def (q_u : sys.Trajectory) :
    sys.p3Obj q_u =
      ∑ n : Fin sys.numSlots, sys.propulsionEnergy (q_u n.succ) (q_u n.castSucc) := by
  rw [p3Obj]

/-- Nonnegativity of the $\mathrm{P}_3$ propulsion energy objective. -/
theorem p3Obj_nonneg (q_u : sys.Trajectory) : 0 ≤ sys.p3Obj q_u := by
  rw [p3Obj_def]
  exact Finset.sum_nonneg fun n _ => sys.propulsionEnergy_nonneg _ _

/-- Quadratic-norm expansion of `SystemParams.p3Obj`. -/
theorem p3Obj_eq_sum_norm_sq (q_u : sys.Trajectory) :
    sys.p3Obj q_u =
      ∑ n : Fin sys.numSlots,
        (sys.propulsionCoeff / ((sys.numUsers : ℝ) * sys.tdmaSlotDuration) ^ 2) *
          ‖q_u n.succ - q_u n.castSucc‖ ^ 2 := by
  rw [p3Obj_def]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [propulsionEnergy_def, uavSpeed_def]
  ring

/-- Total UAV energy decomposed as propulsion energy `p3Obj` plus constant hover power and UAV
offloading CPU computation energy. -/
theorem totalUavEnergy_eq_p3Obj_add_offload (q_u : sys.Trajectory) (alloc : sys.Allocation) :
    sys.totalUavEnergy q_u alloc =
      sys.p3Obj q_u + sys.horizon * sys.uavPower +
        ∑ n ∈ univ.filter (fun n : Fin sys.numSlots => 0 < n.val),
          sys.uavOffloadEnergy (alloc.uavFreq n) := by
  rw [totalUavEnergy_def, p3Obj_def]

/-- Feasibility predicate for the trajectory subproblem $\mathrm{P}_3$: constraints $C2$, $C6$,
and $C7$. -/
def IsFeasibleP3 (alloc : sys.Allocation) (q_u : sys.Trajectory) : Prop :=
  sys.ConstraintC2 q_u alloc ∧ sys.ConstraintC6 q_u ∧ sys.ConstraintC7 q_u

/-- Definitional unfolding of `SystemParams.IsFeasibleP3`. -/
theorem isFeasibleP3_def (alloc : sys.Allocation) (q_u : sys.Trajectory) :
    sys.IsFeasibleP3 alloc q_u =
      (sys.ConstraintC2 q_u alloc ∧ sys.ConstraintC6 q_u ∧ sys.ConstraintC7 q_u) := by
  rw [IsFeasibleP3]

/-- Equivalence characterization of `SystemParams.IsFeasibleP3`. -/
@[simp, grind =]
theorem isFeasibleP3_iff (alloc : sys.Allocation) (q_u : sys.Trajectory) :
    sys.IsFeasibleP3 alloc q_u ↔
      sys.ConstraintC2 q_u alloc ∧ sys.ConstraintC6 q_u ∧ sys.ConstraintC7 q_u := by
  rw [isFeasibleP3_def]

/-- Feasible trajectory set of Problem $\mathrm{P}_3$ for a fixed resource allocation. -/
def feasibleSetP3 (alloc : sys.Allocation) : Set sys.Trajectory :=
  {q_u | sys.IsFeasibleP3 alloc q_u}

/-- Definitional unfolding of `SystemParams.feasibleSetP3`. -/
theorem feasibleSetP3_def (alloc : sys.Allocation) :
    sys.feasibleSetP3 alloc = {q_u | sys.IsFeasibleP3 alloc q_u} := by
  rw [feasibleSetP3]

/-- Membership characterization of `SystemParams.feasibleSetP3`. -/
@[simp, grind =]
theorem mem_feasibleSetP3_iff (alloc : sys.Allocation) {q_u : sys.Trajectory} :
    q_u ∈ sys.feasibleSetP3 alloc ↔ sys.IsFeasibleP3 alloc q_u := by
  rw [feasibleSetP3_def]
  rfl

/-- Global optimality predicate for Problem $\mathrm{P}_3$. -/
def IsOptimalP3 (alloc : sys.Allocation) (q_u : sys.Trajectory) : Prop :=
  sys.IsFeasibleP3 alloc q_u ∧ ∀ q', sys.IsFeasibleP3 alloc q' → sys.p3Obj q_u ≤ sys.p3Obj q'

/-- Definitional unfolding of `SystemParams.IsOptimalP3`. -/
theorem isOptimalP3_def (alloc : sys.Allocation) (q_u : sys.Trajectory) :
    sys.IsOptimalP3 alloc q_u =
      (sys.IsFeasibleP3 alloc q_u ∧
        ∀ q', sys.IsFeasibleP3 alloc q' → sys.p3Obj q_u ≤ sys.p3Obj q') := by
  rw [IsOptimalP3]

/-- Equivalence characterization of `SystemParams.IsOptimalP3`. -/
@[simp, grind =]
theorem isOptimalP3_iff (alloc : sys.Allocation) (q_u : sys.Trajectory) :
    sys.IsOptimalP3 alloc q_u ↔
      sys.IsFeasibleP3 alloc q_u ∧
        ∀ q', sys.IsFeasibleP3 alloc q' → sys.p3Obj q_u ≤ sys.p3Obj q' := by
  rw [isOptimalP3_def]

/-- Convexity of the propulsion energy objective `SystemParams.p3Obj` on all trajectories. -/
theorem convexOn_p3Obj : ConvexOn ℝ Set.univ sys.p3Obj := by
  have hc : 0 ≤ sys.propulsionCoeff / ((sys.numUsers : ℝ) * sys.tdmaSlotDuration) ^ 2 := by
    positivity [sys.propulsionCoeff_pos, sys.numUsers_mul_tdmaSlotDuration_pos]
  have hsum : ConvexOn ℝ Set.univ (fun q_u : sys.Trajectory =>
      ∑ n : Fin sys.numSlots,
        (sys.propulsionCoeff / ((sys.numUsers : ℝ) * sys.tdmaSlotDuration) ^ 2) *
          ‖q_u n.succ - q_u n.castSucc‖ ^ 2) := by
    refine convexOn_finset_sum convex_univ Finset.univ fun n _ => ?_
    let L : sys.Trajectory →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun q_u => q_u n.succ - q_u n.castSucc
        map_add' := fun x y => by simp only [Pi.add_apply]; abel
        map_smul' := fun r x => by
          simp only [Pi.smul_apply, RingHom.id_apply, smul_sub] }
    have hcomp : ConvexOn ℝ Set.univ (fun q_u : sys.Trajectory => ‖L q_u‖ ^ 2) :=
      convexOn_univ_norm_sq.comp_linearMap L
    exact hcomp.smul hc
  exact hsum.congr fun q_u _ => (sys.p3Obj_eq_sum_norm_sq q_u).symm

/-- Convexity of the speed-and-endpoint constraint set $C6 \cap C7$. -/
theorem convex_constraintC6_inter_C7 :
    Convex ℝ {q_u : sys.Trajectory | sys.ConstraintC6 q_u ∧ sys.ConstraintC7 q_u} := by
  have hC6 : Convex ℝ {q_u : sys.Trajectory | sys.ConstraintC6 q_u} := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    rw [Set.mem_ofPred_eq, constraintC6_def] at hq₁ hq₂ ⊢
    intro n
    have hdiff : (a • q₁ + b • q₂) n.succ - (a • q₁ + b • q₂) n.castSucc =
        a • (q₁ n.succ - q₁ n.castSucc) + b • (q₂ n.succ - q₂ n.castSucc) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_sub]
      abel
    rw [hdiff]
    calc
      ‖a • (q₁ n.succ - q₁ n.castSucc) + b • (q₂ n.succ - q₂ n.castSucc)‖
        ≤ ‖a • (q₁ n.succ - q₁ n.castSucc)‖ + ‖b • (q₂ n.succ - q₂ n.castSucc)‖ :=
          norm_add_le _ _
      _ = a * ‖q₁ n.succ - q₁ n.castSucc‖ + b * ‖q₂ n.succ - q₂ n.castSucc‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * (sys.maxSpeed * (sys.numUsers : ℝ) * sys.tdmaSlotDuration) +
            b * (sys.maxSpeed * (sys.numUsers : ℝ) * sys.tdmaSlotDuration) := by
          gcongr
          · exact hq₁ n
          · exact hq₂ n
      _ = sys.maxSpeed * (sys.numUsers : ℝ) * sys.tdmaSlotDuration := by
          rw [← add_mul, hab, one_mul]
  have hC7 : Convex ℝ {q_u : sys.Trajectory | sys.ConstraintC7 q_u} := by
    intro q₁ hq₁ q₂ hq₂ a b _ _ hab
    rw [Set.mem_ofPred_eq, constraintC7_def] at hq₁ hq₂ ⊢
    refine ⟨?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, hq₁.1, hq₂.1]
      rw [← add_smul, hab, one_smul]
    · simp only [Pi.add_apply, Pi.smul_apply, hq₁.2, hq₂.2]
      rw [← add_smul, hab, one_smul]
  exact hC6.inter hC7

/-- Among all trajectories satisfying the endpoint condition $C7$, the constant-velocity straight
line `SystemParams.straightLineTrajectory` minimizes the propulsion energy `SystemParams.p3Obj`. -/
theorem straightLineTrajectory_p3Obj_le_of_constraintC7 {q' : sys.Trajectory}
    (hc7 : sys.ConstraintC7 q') :
    sys.p3Obj sys.straightLineTrajectory ≤ sys.p3Obj q' := by
  rw [p3Obj_eq_sum_norm_sq, p3Obj_eq_sum_norm_sq]
  have hc : 0 ≤ sys.propulsionCoeff / ((sys.numUsers : ℝ) * sys.tdmaSlotDuration) ^ 2 := by
    positivity [sys.propulsionCoeff_pos, sys.numUsers_mul_tdmaSlotDuration_pos]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hc
  let d_avg : EuclideanSpace ℝ (Fin 2) :=
    ((1 : ℝ) / (sys.numSlots : ℝ)) • (sys.finalPos - sys.initPos)
  have hN : (sys.numSlots : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt sys.numSlots_pos)
  have hstraight : ∀ n : Fin sys.numSlots,
      sys.straightLineTrajectory n.succ - sys.straightLineTrajectory n.castSucc = d_avg := by
    intro n
    rw [straightLineTrajectory_def, straightLineTrajectory_def, add_sub_add_left_eq_sub,
      ← sub_smul]
    congr 1
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  have hsum_step : (∑ n : Fin sys.numSlots, (q' n.succ - q' n.castSucc)) =
      sys.finalPos - sys.initPos := by
    have htele : ∀ m : ℕ, (hm : m ≤ sys.numSlots) →
        (∑ n ∈ univ.filter (fun n : Fin sys.numSlots => n.val < m),
          (q' n.succ - q' n.castSucc)) = q' ⟨m, Nat.lt_succ_of_le hm⟩ - q' 0 := by
      intro m
      induction m with
      | zero =>
        intro _
        simp
      | succ m ih =>
        intro hm
        have hsplit : univ.filter (fun n : Fin sys.numSlots => n.val < m + 1) =
            insert ⟨m, hm⟩ (univ.filter (fun n : Fin sys.numSlots => n.val < m)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnotmem : (⟨m, hm⟩ : Fin sys.numSlots) ∉
            univ.filter (fun n : Fin sys.numSlots => n.val < m) := by
          simp
        rw [hsplit, Finset.sum_insert hnotmem, ih (Nat.le_of_succ_le hm)]
        have hsucc : (⟨m, hm⟩ : Fin sys.numSlots).succ = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := rfl
        have hcast : (⟨m, hm⟩ : Fin sys.numSlots).castSucc =
            ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ := rfl
        rw [hsucc, hcast]
        abel
    have hfull := htele sys.numSlots le_rfl
    have huniv : univ.filter (fun n : Fin sys.numSlots => n.val < sys.numSlots) = univ := by
      ext x
      simp
    rw [huniv] at hfull
    rw [constraintC7_def] at hc7
    have hlast : (⟨sys.numSlots, Nat.lt_succ_self sys.numSlots⟩ : Fin (sys.numSlots + 1)) =
        Fin.last sys.numSlots := rfl
    rw [hfull, hlast, hc7.1, hc7.2]
  have hres : 0 ≤ ∑ n : Fin sys.numSlots, ‖(q' n.succ - q' n.castSucc) - d_avg‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexpand : (∑ n : Fin sys.numSlots, ‖(q' n.succ - q' n.castSucc) - d_avg‖ ^ 2) =
      (∑ n : Fin sys.numSlots, ‖q' n.succ - q' n.castSucc‖ ^ 2) -
        ∑ _n : Fin sys.numSlots, ‖d_avg‖ ^ 2 := by
    have hterm : ∀ n : Fin sys.numSlots,
        ‖(q' n.succ - q' n.castSucc) - d_avg‖ ^ 2 =
          ‖q' n.succ - q' n.castSucc‖ ^ 2 - 2 * ⟪q' n.succ - q' n.castSucc, d_avg⟫ +
            ‖d_avg‖ ^ 2 := fun n => norm_sub_sq_real _ _
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← sum_inner, hsum_step]
    have hcross : 2 * ⟪sys.finalPos - sys.initPos, d_avg⟫ =
        2 * ∑ _n : Fin sys.numSlots, ‖d_avg‖ ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [d_avg]
      rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
        real_inner_self_eq_norm_sq]
      field_simp [hN]
    linarith
  have hstraight_sum : (∑ n : Fin sys.numSlots,
      ‖sys.straightLineTrajectory n.succ - sys.straightLineTrajectory n.castSucc‖ ^ 2) =
      ∑ _n : Fin sys.numSlots, ‖d_avg‖ ^ 2 := by
    refine Finset.sum_congr rfl fun n _ => by rw [hstraight n]
  rw [hstraight_sum]
  linarith

end SystemParams

/-! ### 2. Scalar Convexity Inequality (Equation (11)) -/

/-- Exact tangent-remainder identity for $z \mapsto a / (b + z)$:
$\frac{a}{b + z} - \left(\frac{a}{b + z_0} - \frac{a}{(b + z_0)^2}(z - z_0)\right) =
\frac{a (z - z_0)^2}{(b + z)(b + z_0)^2}$. -/
theorem inv_linear_sub_tangent_eq (a b z z₀ : ℝ) (hz : b + z ≠ 0) (hz₀ : b + z₀ ≠ 0) :
    a / (b + z) - (a / (b + z₀) - a / (b + z₀) ^ 2 * (z - z₀)) =
      a * (z - z₀) ^ 2 / ((b + z) * (b + z₀) ^ 2) := by
  field_simp [hz, hz₀]
  ring

/-- Supporting-tangent lower bound for $z \mapsto a / (b + z)$ on $[0, \infty)$ (Equation (11)):
$\frac{a}{b + z_0} - \frac{a}{(b + z_0)^2}(z - z_0) \le \frac{a}{b + z}$. -/
theorem inv_linear_ge_tangent {a b z z₀ : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hz : 0 ≤ z)
    (hz₀ : 0 ≤ z₀) :
    a / (b + z₀) - a / (b + z₀) ^ 2 * (z - z₀) ≤ a / (b + z) := by
  have hbz : 0 < b + z := by linarith
  have hbz₀ : 0 < b + z₀ := by linarith
  rw [← sub_nonneg, inv_linear_sub_tangent_eq a b z z₀ hbz.ne' hbz₀.ne']
  positivity

/-- Equality in Equation (11) holds iff $z = z_0$ when $a > 0$ and $b > 0$. -/
theorem inv_linear_eq_tangent_iff {a b z z₀ : ℝ} (ha : 0 < a) (hb : 0 < b) (hz : 0 ≤ z)
    (hz₀ : 0 ≤ z₀) :
    a / (b + z₀) - a / (b + z₀) ^ 2 * (z - z₀) = a / (b + z) ↔ z = z₀ := by
  constructor
  · intro heq
    have hbz : 0 < b + z := by linarith
    have hbz₀ : 0 < b + z₀ := by linarith
    have hzero : a * (z - z₀) ^ 2 / ((b + z) * (b + z₀) ^ 2) = 0 := by
      rw [← inv_linear_sub_tangent_eq a b z z₀ hbz.ne' hbz₀.ne', heq, sub_self]
    have hnum : a * (z - z₀) ^ 2 = 0 := (div_eq_zero_iff.mp hzero).resolve_right (by positivity)
    have hsq : (z - z₀) ^ 2 = 0 := (mul_eq_zero.mp hnum).resolve_left ha.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro rfl
    ring

/-- Convexity of $z \mapsto a / (b + z)$ on $[0, \infty)$ for $a \ge 0$ and $b > 0$. -/
theorem convexOn_inv_linear (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    ConvexOn ℝ (Set.Ici 0) (fun z : ℝ => a / (b + z)) := by
  refine ⟨convex_Ici 0, fun x hx y hy t s ht hs hts => ?_⟩
  set z₀ : ℝ := t * x + s * y
  have hz₀ : 0 ≤ z₀ := by
    dsimp only [z₀]
    exact add_nonneg (mul_nonneg ht hx) (mul_nonneg hs hy)
  have hx_ge := inv_linear_ge_tangent ha hb hx hz₀
  have hy_ge := inv_linear_ge_tangent ha hb hy hz₀
  have hcomb : t * (a / (b + z₀) - a / (b + z₀) ^ 2 * (x - z₀)) +
      s * (a / (b + z₀) - a / (b + z₀) ^ 2 * (y - z₀)) = a / (b + z₀) := by
    calc
      t * (a / (b + z₀) - a / (b + z₀) ^ 2 * (x - z₀)) +
          s * (a / (b + z₀) - a / (b + z₀) ^ 2 * (y - z₀))
        = (t + s) * (a / (b + z₀)) - a / (b + z₀) ^ 2 * ((t * x + s * y) - (t + s) * z₀) := by
          ring
      _ = a / (b + z₀) := by simp [z₀, hts]
  have hle : a / (b + z₀) ≤ t * (a / (b + x)) + s * (a / (b + y)) := by
    nlinarith [mul_le_mul_of_nonneg_left hx_ge ht, mul_le_mul_of_nonneg_left hy_ge hs]
  simpa [z₀, smul_eq_mul] using hle

/-- Strict convexity of $z \mapsto a / (b + z)$ on $[0, \infty)$ for $a > 0$ and $b > 0$. -/
theorem strictConvexOn_inv_linear (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    StrictConvexOn ℝ (Set.Ici 0) (fun z : ℝ => a / (b + z)) := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy t s ht hs hts => ?_⟩
  set z₀ : ℝ := t * x + s * y
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  have hz₀ : 0 ≤ z₀ := by
    dsimp only [z₀]
    exact add_nonneg (mul_nonneg ht.le hx0) (mul_nonneg hs.le hy0)
  have hbx : 0 < b + x := by linarith
  have hbz₀ : 0 < b + z₀ := by linarith
  have hdiffx : x - z₀ = s * (x - y) := by
    dsimp only [z₀]
    calc
      x - (t * x + s * y) = (t + s) * x - (t * x + s * y) := by rw [hts, one_mul]
      _ = s * (x - y) := by ring
  have hne : x - z₀ ≠ 0 := by
    rw [hdiffx]
    exact mul_ne_zero hs.ne' (sub_ne_zero.mpr hxy)
  have hrem_x : 0 < a / (b + x) - (a / (b + z₀) - a / (b + z₀) ^ 2 * (x - z₀)) := by
    rw [inv_linear_sub_tangent_eq a b x z₀ hbx.ne' hbz₀.ne']
    have hsq : 0 < (x - z₀) ^ 2 := sq_pos_of_ne_zero hne
    positivity
  have hlt_x : a / (b + z₀) - a / (b + z₀) ^ 2 * (x - z₀) < a / (b + x) := sub_pos.mp hrem_x
  have hge_y : a / (b + z₀) - a / (b + z₀) ^ 2 * (y - z₀) ≤ a / (b + y) :=
    inv_linear_ge_tangent ha.le hb hy0 hz₀
  have hcomb : t * (a / (b + z₀) - a / (b + z₀) ^ 2 * (x - z₀)) +
      s * (a / (b + z₀) - a / (b + z₀) ^ 2 * (y - z₀)) = a / (b + z₀) := by
    calc
      t * (a / (b + z₀) - a / (b + z₀) ^ 2 * (x - z₀)) +
          s * (a / (b + z₀) - a / (b + z₀) ^ 2 * (y - z₀))
        = (t + s) * (a / (b + z₀)) - a / (b + z₀) ^ 2 * ((t * x + s * y) - (t + s) * z₀) := by
          ring
      _ = a / (b + z₀) := by simp [z₀, hts]
  have hlt : a / (b + z₀) < t * (a / (b + x)) + s * (a / (b + y)) := by
    have h1 := mul_lt_mul_of_pos_left hlt_x ht
    have h2 := mul_le_mul_of_nonneg_left hge_y hs.le
    linarith
  simpa [z₀, smul_eq_mul] using hlt

namespace SystemParams

variable (sys : SystemParams)

/-! ### 3. Theorem 2: Concave Lower Bound for Cumulative Harvested Energy -/

/-- Surrogate channel sum $\overline{h_k}[n]$ from Theorem 2 (Equation (10b)) around local
reference trajectory `q_ref`. -/
noncomputable def surrogateChannelSum (q_ref : sys.Trajectory) (k : Fin sys.numUsers)
    (n : Fin sys.numSlots) (q_u : sys.Trajectory) : ℝ :=
  ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
    (sys.altitude ^ 2 + 2 * ‖q_ref i.castSucc - sys.userPos k‖ ^ 2 -
        ‖q_u i.castSucc - sys.userPos k‖ ^ 2) /
      (sys.altitude ^ 2 + ‖q_ref i.castSucc - sys.userPos k‖ ^ 2) ^ 2

/-- Definitional unfolding of `SystemParams.surrogateChannelSum`. -/
theorem surrogateChannelSum_def (q_ref : sys.Trajectory) (k : Fin sys.numUsers)
    (n : Fin sys.numSlots) (q_u : sys.Trajectory) :
    sys.surrogateChannelSum q_ref k n q_u =
      ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
        (sys.altitude ^ 2 + 2 * ‖q_ref i.castSucc - sys.userPos k‖ ^ 2 -
            ‖q_u i.castSucc - sys.userPos k‖ ^ 2) /
          (sys.altitude ^ 2 + ‖q_ref i.castSucc - sys.userPos k‖ ^ 2) ^ 2 := by
  rw [surrogateChannelSum]

/-- Surrogate lower-bound harvested energy $K \lambda \eta P_u \beta_0 \overline{h_k}[n]$
(Equation (10a)). -/
noncomputable def surrogateHarvestedEnergy (q_ref : sys.Trajectory) (k : Fin sys.numUsers)
    (n : Fin sys.numSlots) (q_u : sys.Trajectory) : ℝ :=
  (sys.numUsers : ℝ) * sys.tdmaSlotDuration * sys.harvestEff * sys.uavPower * sys.refGain *
    sys.surrogateChannelSum q_ref k n q_u

/-- Definitional unfolding of `SystemParams.surrogateHarvestedEnergy`. -/
theorem surrogateHarvestedEnergy_def (q_ref : sys.Trajectory) (k : Fin sys.numUsers)
    (n : Fin sys.numSlots) (q_u : sys.Trajectory) :
    sys.surrogateHarvestedEnergy q_ref k n q_u =
      (sys.numUsers : ℝ) * sys.tdmaSlotDuration * sys.harvestEff * sys.uavPower * sys.refGain *
        sys.surrogateChannelSum q_ref k n q_u := by
  rw [surrogateHarvestedEnergy]

/-- TDMA-expanded formula for `SystemParams.harvestedEnergy` matching the left-hand side of
Equation (10a). -/
theorem harvestedEnergy_eq_tdma_sum (q_u : sys.Trajectory) (k : Fin sys.numUsers)
    (n : Fin sys.numSlots) :
    sys.harvestedEnergy q_u k n =
      (sys.numUsers : ℝ) * sys.tdmaSlotDuration * sys.harvestEff * sys.uavPower * sys.refGain *
        ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
          (sys.altitude ^ 2 + ‖q_u i.castSucc - sys.userPos k‖ ^ 2)⁻¹ := by
  rw [harvestedEnergy_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [slotHarvestedEnergy_eq_tdma, channelGain_def]
  ring

/-- **Theorem 2 (Lower Bound, Equation (10a))**: `surrogateHarvestedEnergy` is a global lower bound
on the cumulative harvested energy `harvestedEnergy`. -/
theorem theorem2_harvestedEnergy_lowerBound (q_ref : sys.Trajectory) (k : Fin sys.numUsers)
    (n : Fin sys.numSlots) (q_u : sys.Trajectory) :
    sys.surrogateHarvestedEnergy q_ref k n q_u ≤ sys.harvestedEnergy q_u k n := by
  rw [surrogateHarvestedEnergy_def, surrogateChannelSum_def, harvestedEnergy_eq_tdma_sum]
  have hconst : 0 ≤ (sys.numUsers : ℝ) * sys.tdmaSlotDuration * sys.harvestEff * sys.uavPower *
      sys.refGain :=
    by positivity [sys.numUsers_mul_tdmaSlotDuration_pos, sys.harvestEff_pos,
      sys.uavPower_pos, sys.refGain_pos]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hconst
  have htan := inv_linear_ge_tangent (a := 1) (b := sys.altitude ^ 2)
    (z := ‖q_u i.castSucc - sys.userPos k‖ ^ 2) (z₀ := ‖q_ref i.castSucc - sys.userPos k‖ ^ 2)
    zero_le_one (sq_pos_of_pos sys.altitude_pos) (sq_nonneg _) (sq_nonneg _)
  have hden : sys.altitude ^ 2 + ‖q_ref i.castSucc - sys.userPos k‖ ^ 2 ≠ 0 :=
    (sys.altitude_sq_add_dist_sq_pos k _).ne'
  have hlhs : (sys.altitude ^ 2 + 2 * ‖q_ref i.castSucc - sys.userPos k‖ ^ 2 -
      ‖q_u i.castSucc - sys.userPos k‖ ^ 2) /
      (sys.altitude ^ 2 + ‖q_ref i.castSucc - sys.userPos k‖ ^ 2) ^ 2 =
      1 / (sys.altitude ^ 2 + ‖q_ref i.castSucc - sys.userPos k‖ ^ 2) -
        1 / (sys.altitude ^ 2 + ‖q_ref i.castSucc - sys.userPos k‖ ^ 2) ^ 2 *
          (‖q_u i.castSucc - sys.userPos k‖ ^ 2 - ‖q_ref i.castSucc - sys.userPos k‖ ^ 2) := by
    field_simp [hden]
    ring
  rw [hlhs, ← one_div]
  exact htan

/-- **Theorem 2 (Tightness at Expansion Point)**: `surrogateHarvestedEnergy` equals
`harvestedEnergy` when evaluated at the reference trajectory `q_ref`. -/
theorem theorem2_harvestedEnergy_eq_self (q_ref : sys.Trajectory) (k : Fin sys.numUsers)
    (n : Fin sys.numSlots) :
    sys.surrogateHarvestedEnergy q_ref k n q_ref = sys.harvestedEnergy q_ref k n := by
  rw [surrogateHarvestedEnergy_def, surrogateChannelSum_def, harvestedEnergy_eq_tdma_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hden : sys.altitude ^ 2 + ‖q_ref i.castSucc - sys.userPos k‖ ^ 2 ≠ 0 :=
    (sys.altitude_sq_add_dist_sq_pos k _).ne'
  field_simp [hden]
  ring

/-- Concavity of the surrogate channel sum `SystemParams.surrogateChannelSum` in `q_u`. -/
theorem concaveOn_surrogateChannelSum (q_ref : sys.Trajectory) (k : Fin sys.numUsers)
    (n : Fin sys.numSlots) :
    ConcaveOn ℝ Set.univ (fun q_u => sys.surrogateChannelSum q_ref k n q_u) := by
  have hsum : ConcaveOn ℝ Set.univ (fun q_u : sys.Trajectory =>
      ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
        (sys.altitude ^ 2 + 2 * ‖q_ref i.castSucc - sys.userPos k‖ ^ 2 -
            ‖q_u i.castSucc - sys.userPos k‖ ^ 2) /
          (sys.altitude ^ 2 + ‖q_ref i.castSucc - sys.userPos k‖ ^ 2) ^ 2) := by
    refine concaveOn_finset_sum convex_univ _ fun i _ => ?_
    let d₀ : ℝ := sys.altitude ^ 2 + ‖q_ref i.castSucc - sys.userPos k‖ ^ 2
    let c₀ : ℝ := (sys.altitude ^ 2 + 2 * ‖q_ref i.castSucc - sys.userPos k‖ ^ 2) / d₀ ^ 2
    let L : sys.Trajectory →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun q_u => q_u i.castSucc
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hnorm : ConvexOn ℝ Set.univ (fun q_u : sys.Trajectory => ‖L q_u - sys.userPos k‖ ^ 2) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
      have hconv := (convexOn_univ_norm_sq (E := EuclideanSpace ℝ (Fin 2))).2
        (Set.mem_univ (L x - sys.userPos k)) (Set.mem_univ (L y - sys.userPos k)) ha hb hab
      have hlin : a • (L x - sys.userPos k) + b • (L y - sys.userPos k) =
          L (a • x + b • y) - sys.userPos k := by
        rw [map_add, map_smul, map_smul]
        calc
          a • (L x - sys.userPos k) + b • (L y - sys.userPos k)
            = a • L x + b • L y - (a + b) • sys.userPos k := by module
          _ = a • L x + b • L y - sys.userPos k := by rw [hab, one_smul]
      simpa only [hlin, smul_eq_mul] using hconv
    have hterm : ConcaveOn ℝ Set.univ (fun q_u : sys.Trajectory =>
        c₀ - (d₀ ^ 2)⁻¹ * ‖q_u i.castSucc - sys.userPos k‖ ^ 2) := by
      have hsc : ConvexOn ℝ Set.univ
          (fun q_u : sys.Trajectory => (d₀ ^ 2)⁻¹ • ‖L q_u - sys.userPos k‖ ^ 2) :=
        hnorm.smul (inv_nonneg.mpr (sq_nonneg d₀))
      exact (concaveOn_const c₀ convex_univ).sub hsc
    refine hterm.congr fun q_u _ => ?_
    dsimp only [c₀, d₀, L]
    ring
  exact hsum.congr fun q_u _ => (sys.surrogateChannelSum_def q_ref k n q_u).symm

/-- Concavity of the surrogate harvested energy `SystemParams.surrogateHarvestedEnergy` in `q_u`. -/
theorem concaveOn_surrogateHarvestedEnergy (q_ref : sys.Trajectory) (k : Fin sys.numUsers)
    (n : Fin sys.numSlots) :
    ConcaveOn ℝ Set.univ (fun q_u => sys.surrogateHarvestedEnergy q_ref k n q_u) := by
  have hc : 0 ≤ (sys.numUsers : ℝ) * sys.tdmaSlotDuration * sys.harvestEff * sys.uavPower *
      sys.refGain :=
    by positivity [sys.numUsers_mul_tdmaSlotDuration_pos, sys.harvestEff_pos,
      sys.uavPower_pos, sys.refGain_pos]
  have hsc := (sys.concaveOn_surrogateChannelSum q_ref k n).smul hc
  exact hsc.congr fun q_u _ => (sys.surrogateHarvestedEnergy_def q_ref k n q_u).symm

/-! ### 4. Problem $\mathrm{P}_4$: Convexity and Inner Approximation -/

/-- Quadratic-norm expansion of $\lambda P_k[n]$ as a function of the UAV position `q`. -/
theorem tdmaSlotDuration_mul_transmitPower_eq (k : Fin sys.numUsers)
    (q : EuclideanSpace ℝ (Fin 2)) (bits : ℝ) :
    sys.tdmaSlotDuration * sys.transmitPower k q bits =
      (sys.tdmaSlotDuration * sys.capacityGap * sys.noisePower *
        ((2 : ℝ) ^ (bits / (sys.bandwidth * sys.tdmaSlotDuration)) - 1) / sys.refGain) *
        (sys.altitude ^ 2 + ‖q - sys.userPos k‖ ^ 2) := by
  rw [transmitPower_def, channelGain_def]
  have href : sys.refGain ≠ 0 := sys.refGain_pos.ne'
  have hden : sys.altitude ^ 2 + ‖q - sys.userPos k‖ ^ 2 ≠ 0 :=
    (sys.altitude_sq_add_dist_sq_pos k q).ne'
  field_simp [href, hden]

/-- Surrogate causal energy harvesting constraint (Equation (12c)) for Problem $\mathrm{P}_4$. -/
def ConstraintC2Approx (q_ref : sys.Trajectory) (alloc : sys.Allocation)
    (q_u : sys.Trajectory) : Prop :=
  ∀ (k : Fin sys.numUsers) (n : Fin sys.numSlots),
    (∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
        sys.userLocalEnergy (alloc.userFreq k i)) +
      (∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
        sys.tdmaSlotDuration * sys.transmitPower k (q_u i.castSucc) (alloc.offloadBits k i)) ≤
      sys.surrogateHarvestedEnergy q_ref k n q_u

/-- Definitional unfolding of `SystemParams.ConstraintC2Approx`. -/
theorem constraintC2Approx_def (q_ref : sys.Trajectory) (alloc : sys.Allocation)
    (q_u : sys.Trajectory) :
    sys.ConstraintC2Approx q_ref alloc q_u =
      (∀ (k : Fin sys.numUsers) (n : Fin sys.numSlots),
        (∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
            sys.userLocalEnergy (alloc.userFreq k i)) +
          (∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
            sys.tdmaSlotDuration *
              sys.transmitPower k (q_u i.castSucc) (alloc.offloadBits k i)) ≤
          sys.surrogateHarvestedEnergy q_ref k n q_u) := by
  rw [ConstraintC2Approx]

/-- Feasibility predicate for the convex surrogate Problem $\mathrm{P}_4$. -/
def IsFeasibleP4 (q_ref : sys.Trajectory) (alloc : sys.Allocation)
    (q_u : sys.Trajectory) : Prop :=
  sys.ConstraintC2Approx q_ref alloc q_u ∧ sys.ConstraintC6 q_u ∧ sys.ConstraintC7 q_u

/-- Definitional unfolding of `SystemParams.IsFeasibleP4`. -/
theorem isFeasibleP4_def (q_ref : sys.Trajectory) (alloc : sys.Allocation)
    (q_u : sys.Trajectory) :
    sys.IsFeasibleP4 q_ref alloc q_u =
      (sys.ConstraintC2Approx q_ref alloc q_u ∧ sys.ConstraintC6 q_u ∧ sys.ConstraintC7 q_u) := by
  rw [IsFeasibleP4]

/-- Equivalence characterization of `SystemParams.IsFeasibleP4`. -/
@[simp, grind =]
theorem isFeasibleP4_iff (q_ref : sys.Trajectory) (alloc : sys.Allocation)
    (q_u : sys.Trajectory) :
    sys.IsFeasibleP4 q_ref alloc q_u ↔
      sys.ConstraintC2Approx q_ref alloc q_u ∧ sys.ConstraintC6 q_u ∧ sys.ConstraintC7 q_u := by
  rw [isFeasibleP4_def]

/-- Feasible trajectory set of Problem $\mathrm{P}_4$. -/
def feasibleSetP4 (q_ref : sys.Trajectory) (alloc : sys.Allocation) : Set sys.Trajectory :=
  {q_u | sys.IsFeasibleP4 q_ref alloc q_u}

/-- Definitional unfolding of `SystemParams.feasibleSetP4`. -/
theorem feasibleSetP4_def (q_ref : sys.Trajectory) (alloc : sys.Allocation) :
    sys.feasibleSetP4 q_ref alloc = {q_u | sys.IsFeasibleP4 q_ref alloc q_u} := by
  rw [feasibleSetP4]

/-- Membership characterization of `SystemParams.feasibleSetP4`. -/
@[simp, grind =]
theorem mem_feasibleSetP4_iff (q_ref : sys.Trajectory) (alloc : sys.Allocation)
    {q_u : sys.Trajectory} :
    q_u ∈ sys.feasibleSetP4 q_ref alloc ↔ sys.IsFeasibleP4 q_ref alloc q_u := by
  rw [feasibleSetP4_def, Set.mem_ofPred_eq]

/-- Global optimality predicate for Problem $\mathrm{P}_4$. -/
def IsOptimalP4 (q_ref : sys.Trajectory) (alloc : sys.Allocation)
    (q_u : sys.Trajectory) : Prop :=
  sys.IsFeasibleP4 q_ref alloc q_u ∧
    ∀ q', sys.IsFeasibleP4 q_ref alloc q' → sys.p3Obj q_u ≤ sys.p3Obj q'

/-- Definitional unfolding of `SystemParams.IsOptimalP4`. -/
theorem isOptimalP4_def (q_ref : sys.Trajectory) (alloc : sys.Allocation)
    (q_u : sys.Trajectory) :
    sys.IsOptimalP4 q_ref alloc q_u =
      (sys.IsFeasibleP4 q_ref alloc q_u ∧
        ∀ q', sys.IsFeasibleP4 q_ref alloc q' → sys.p3Obj q_u ≤ sys.p3Obj q') := by
  rw [IsOptimalP4]

/-- Equivalence characterization of `SystemParams.IsOptimalP4`. -/
@[simp, grind =]
theorem isOptimalP4_iff (q_ref : sys.Trajectory) (alloc : sys.Allocation)
    (q_u : sys.Trajectory) :
    sys.IsOptimalP4 q_ref alloc q_u ↔
      sys.IsFeasibleP4 q_ref alloc q_u ∧
        ∀ q', sys.IsFeasibleP4 q_ref alloc q' → sys.p3Obj q_u ≤ sys.p3Obj q' := by
  rw [isOptimalP4_def]

/-- Convexity of the surrogate problem $\mathrm{P}_4$ feasible set whenever all offloading bits
are nonnegative. -/
theorem convex_feasibleSetP4 (q_ref : sys.Trajectory) (alloc : sys.Allocation)
    (hoff : ∀ k i, 0 ≤ alloc.offloadBits k i) :
    Convex ℝ (sys.feasibleSetP4 q_ref alloc) := by
  have hc2 : Convex ℝ {q_u : sys.Trajectory | sys.ConstraintC2Approx q_ref alloc q_u} := by
    have hkn : ∀ (k : Fin sys.numUsers) (n : Fin sys.numSlots),
        Convex ℝ {q_u : sys.Trajectory |
          (∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
              sys.userLocalEnergy (alloc.userFreq k i)) +
            (∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
              sys.tdmaSlotDuration *
                sys.transmitPower k (q_u i.castSucc) (alloc.offloadBits k i)) ≤
            sys.surrogateHarvestedEnergy q_ref k n q_u} := by
      intro k n
      have htx_conv : ConvexOn ℝ Set.univ (fun q_u : sys.Trajectory =>
          ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
            sys.tdmaSlotDuration *
              sys.transmitPower k (q_u i.castSucc) (alloc.offloadBits k i)) := by
        refine convexOn_finset_sum convex_univ _ fun i _ => ?_
        let c : ℝ := sys.tdmaSlotDuration * sys.capacityGap * sys.noisePower *
          ((2 : ℝ) ^ (alloc.offloadBits k i / (sys.bandwidth * sys.tdmaSlotDuration)) - 1) /
          sys.refGain
        have hden_pos : 0 < sys.bandwidth * sys.tdmaSlotDuration :=
          mul_pos sys.bandwidth_pos sys.tdmaSlotDuration_pos
        have hexp : 0 ≤ alloc.offloadBits k i / (sys.bandwidth * sys.tdmaSlotDuration) :=
          div_nonneg (hoff k i) hden_pos.le
        have hpow : (1 : ℝ) ≤
            (2 : ℝ) ^ (alloc.offloadBits k i / (sys.bandwidth * sys.tdmaSlotDuration)) :=
          Real.one_le_rpow (by norm_num) hexp
        have hc_nonneg : 0 ≤ c := by
          dsimp only [c]
          exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg sys.tdmaSlotDuration_pos.le
            sys.capacityGap_pos.le) sys.noisePower_pos.le) (sub_nonneg.mpr hpow))
            sys.refGain_pos.le
        let L : sys.Trajectory →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
          { toFun := fun q_u => q_u i.castSucc
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hnorm : ConvexOn ℝ Set.univ
            (fun q_u : sys.Trajectory => ‖L q_u - sys.userPos k‖ ^ 2) := by
          refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
          have hconv := (convexOn_univ_norm_sq (E := EuclideanSpace ℝ (Fin 2))).2
            (Set.mem_univ (L x - sys.userPos k)) (Set.mem_univ (L y - sys.userPos k)) ha hb hab
          have hlin : a • (L x - sys.userPos k) + b • (L y - sys.userPos k) =
              L (a • x + b • y) - sys.userPos k := by
            rw [map_add, map_smul, map_smul]
            calc
              a • (L x - sys.userPos k) + b • (L y - sys.userPos k)
                = a • L x + b • L y - (a + b) • sys.userPos k := by module
              _ = a • L x + b • L y - sys.userPos k := by rw [hab, one_smul]
          simpa only [hlin, smul_eq_mul] using hconv
        have hquad : ConvexOn ℝ Set.univ
            (fun q_u : sys.Trajectory =>
              sys.altitude ^ 2 + ‖q_u i.castSucc - sys.userPos k‖ ^ 2) :=
          (convexOn_const (sys.altitude ^ 2) convex_univ).add hnorm
        have hsc := hquad.smul hc_nonneg
        refine hsc.congr fun q_u _ => ?_
        dsimp only [c]
        rw [smul_eq_mul, sys.tdmaSlotDuration_mul_transmitPower_eq]
      let cLoc : ℝ := ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
        sys.userLocalEnergy (alloc.userFreq k i)
      have hlhs_conv : ConvexOn ℝ Set.univ (fun q_u : sys.Trajectory =>
          cLoc + ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
            sys.tdmaSlotDuration *
              sys.transmitPower k (q_u i.castSucc) (alloc.offloadBits k i)) :=
        (convexOn_const cLoc convex_univ).add htx_conv
      have hdiff : ConvexOn ℝ Set.univ (fun q_u : sys.Trajectory =>
          cLoc + (∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
            sys.tdmaSlotDuration *
              sys.transmitPower k (q_u i.castSucc) (alloc.offloadBits k i)) -
            sys.surrogateHarvestedEnergy q_ref k n q_u) :=
        hlhs_conv.sub (sys.concaveOn_surrogateHarvestedEnergy q_ref k n)
      have hsub := hdiff.convex_le 0
      convert hsub using 1
      ext q_u
      simp [cLoc]
    have heq : {q_u : sys.Trajectory | sys.ConstraintC2Approx q_ref alloc q_u} =
        ⋂ k : Fin sys.numUsers, ⋂ n : Fin sys.numSlots,
          {q_u : sys.Trajectory |
            (∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
                sys.userLocalEnergy (alloc.userFreq k i)) +
              (∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
                sys.tdmaSlotDuration *
                  sys.transmitPower k (q_u i.castSucc) (alloc.offloadBits k i)) ≤
              sys.surrogateHarvestedEnergy q_ref k n q_u} := by
      ext q_u
      simp [constraintC2Approx_def]
    rw [heq]
    exact convex_iInter fun k => convex_iInter fun n => hkn k n
  have hfe : sys.feasibleSetP4 q_ref alloc =
      {q_u | sys.ConstraintC2Approx q_ref alloc q_u} ∩
        {q_u | sys.ConstraintC6 q_u ∧ sys.ConstraintC7 q_u} := by
    ext q_u
    simp [mem_feasibleSetP4_iff, isFeasibleP4_iff]
  rw [hfe]
  exact hc2.inter sys.convex_constraintC6_inter_C7

/-- Inner-approximation inclusion: every trajectory feasible for $\mathrm{P}_4$ is feasible for
$\mathrm{P}_3$. -/
theorem feasibleSetP4_subset_feasibleSetP3 (q_ref : sys.Trajectory) (alloc : sys.Allocation) :
    sys.feasibleSetP4 q_ref alloc ⊆ sys.feasibleSetP3 alloc := by
  intro q_u hq
  rw [mem_feasibleSetP4_iff, isFeasibleP4_iff, constraintC2Approx_def] at hq
  rw [mem_feasibleSetP3_iff, isFeasibleP3_iff, constraintC2_def]
  refine ⟨fun k n => (hq.1 k n).trans (sys.theorem2_harvestedEnergy_lowerBound q_ref k n q_u),
    hq.2.1, hq.2.2⟩

/-- Feasibility persistence at the expansion point: if `q_ref` is feasible for $\mathrm{P}_3$, then
it is feasible for the surrogate subproblem $\mathrm{P}_4$ centered at `q_ref`. -/
theorem self_mem_feasibleSetP4_of_mem_feasibleSetP3 {q_ref : sys.Trajectory}
    {alloc : sys.Allocation} (hq : q_ref ∈ sys.feasibleSetP3 alloc) :
    q_ref ∈ sys.feasibleSetP4 q_ref alloc := by
  rw [mem_feasibleSetP3_iff, isFeasibleP3_iff, constraintC2_def] at hq
  rw [mem_feasibleSetP4_iff, isFeasibleP4_iff, constraintC2Approx_def]
  refine ⟨fun k n => ?_, hq.2.1, hq.2.2⟩
  rw [sys.theorem2_harvestedEnergy_eq_self q_ref k n]
  exact hq.1 k n

end SystemParams

end Papers.arxiv_1802_03906

end
