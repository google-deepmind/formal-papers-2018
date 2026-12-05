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
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Offloading and CPU Frequency Subproblem $\mathrm{P}_2$: Convexity and Lagrangian

Formalization of Problem $\mathrm{P}_2$ (Section III.B, `ICC4.tex:118-127`, Equations (7a)–(7b)),
its equivalence with fixed-trajectory $\mathrm{P}_1$, convexity of the objective and feasible set
in `AllocVec`, and the Lagrangian (Equation (13), `ICC4.tex:195-199`) of Fuhui Zhou, Yongpeng Wu,
Haijian Sun, and Zheng Chu, *UAV-Enabled Mobile Edge Computing: Offloading Optimization and
Trajectory Design* (`arXiv:1802.03906v1`), under standard Lean axioms.

## Main declarations

* `SystemParams.p2Obj`, `SystemParams.IsFeasibleP2`, `SystemParams.IsOptimalP2`,
  `SystemParams.isOptimalP1_fixedTraj_iff_isOptimalP2`, `SystemParams.c2Lhs`: Problem
  $\mathrm{P}_2$ formulation and equivalence with fixed-trajectory $\mathrm{P}_1$.
* `AllocVec`, `toAllocVec`, `ofAllocVec`, `SystemParams.convexOn_p2Obj`,
  `SystemParams.convexOn_c2Lhs`, `SystemParams.convex_feasibleSetP2Vec`: vector-space encoding and
  convexity of Problem $\mathrm{P}_2$.
* `DualVarsP2`, `SystemParams.lagrangianP2`, `SystemParams.printedLagrangianP2`, `P2EqIdx`,
  `P2IneqIdx`, `DualVarsP2.toEqMult`, `DualVarsP2.toIneqMult`, `SystemParams.p2NonlinearProgram`,
  `SystemParams.p2NonlinearProgram_isFeasible_iff`, `SystemParams.p2NonlinearProgram_lagrangian_eq`:
  dual variables, Equation (13) Lagrangian, and `Optimization.NonlinearProgram` connection.

## Source correspondence

* Section III.B (`ICC4.tex:118-127`): Problem $\mathrm{P}_2$, Equations (7a)–(7b), and convexity.
* Equation (13) (`ICC4.tex:195-199`): Lagrangian $L(\Xi_1)$ of Problem $\mathrm{P}_2$.

## Formalization notes

In Equation (13) (`ICC4.tex:196-197`), the $C1$ penalty term omits the factor $K$ from
$\lambda K f_k[n] / M$ (Equation (6b)), and the $C2$ penalty term writes $\sum_{i=1}^n E_k[i]$
instead of the cumulative harvested energy $E_k[n]$. Here `lagrangianP2` repairs both typos while
`printedLagrangianP2` records the literal printed formula.
-/

public section

namespace Papers.arxiv_1802_03906

open Finset
open Optimization
open scoped BigOperators

/-! ### 1. Problem P2 and Equivalence with Fixed-Trajectory P1 -/

namespace SystemParams

variable (sys : SystemParams)

/-- Objective function of Problem $\mathrm{P}_2$ (`ICC4.tex:123`, Equation (7a)). -/
noncomputable def p2Obj (alloc : sys.Allocation) : ℝ :=
  ∑ n ∈ univ.filter (fun n : Fin sys.numSlots => 0 < n.val),
    sys.uavOffloadEnergy (alloc.uavFreq n)

theorem p2Obj_def (alloc : sys.Allocation) :
    sys.p2Obj alloc = ∑ n ∈ univ.filter (fun n : Fin sys.numSlots => 0 < n.val),
      sys.uavOffloadEnergy (alloc.uavFreq n) := by rw [p2Obj]

/-- Nonnegativity of `p2Obj` under the CPU frequency nonnegativity constraint $C8$. -/
theorem p2Obj_nonneg {alloc : sys.Allocation} (hc8 : sys.ConstraintC8 alloc) :
    0 ≤ sys.p2Obj alloc := by
  rw [p2Obj_def]; rw [constraintC8_def] at hc8
  exact Finset.sum_nonneg fun n _ => sys.uavOffloadEnergy_nonneg (hc8.1 n)

/-- Feasibility predicate for Problem $\mathrm{P}_2$ (`ICC4.tex:124`, Equation (7b)). -/
def IsFeasibleP2 (q_u : sys.Trajectory) (alloc : sys.Allocation) : Prop :=
  sys.ConstraintC1 alloc ∧ sys.ConstraintC2 q_u alloc ∧ sys.ConstraintC3 alloc ∧
    sys.ConstraintC4 alloc ∧ sys.ConstraintC5 alloc ∧ sys.ConstraintC8 alloc

theorem isFeasibleP2_def (q_u : sys.Trajectory) (alloc : sys.Allocation) :
    sys.IsFeasibleP2 q_u alloc = (sys.ConstraintC1 alloc ∧ sys.ConstraintC2 q_u alloc ∧
      sys.ConstraintC3 alloc ∧ sys.ConstraintC4 alloc ∧ sys.ConstraintC5 alloc ∧
      sys.ConstraintC8 alloc) := by rw [IsFeasibleP2]

@[simp, grind =] theorem isFeasibleP2_iff (q_u : sys.Trajectory) (alloc : sys.Allocation) :
    sys.IsFeasibleP2 q_u alloc ↔ sys.ConstraintC1 alloc ∧ sys.ConstraintC2 q_u alloc ∧
      sys.ConstraintC3 alloc ∧ sys.ConstraintC4 alloc ∧ sys.ConstraintC5 alloc ∧
      sys.ConstraintC8 alloc := by rw [isFeasibleP2_def]

/-- Equivalence between feasibility for $\mathrm{P}_1$ and $\mathrm{P}_2$ plus $C6, C7$. -/
theorem isFeasibleP1_iff_isFeasibleP2_and (q_u : sys.Trajectory) (alloc : sys.Allocation) :
    sys.IsFeasibleP1 q_u alloc ↔
      sys.IsFeasibleP2 q_u alloc ∧ sys.ConstraintC6 q_u ∧ sys.ConstraintC7 q_u := by
  rw [isFeasibleP1_def, isFeasibleP2_def]; tauto

/-- Optimality predicate for Problem $\mathrm{P}_2$ at a fixed trajectory `q_u`. -/
def IsOptimalP2 (q_u : sys.Trajectory) (alloc : sys.Allocation) : Prop :=
  sys.IsFeasibleP2 q_u alloc ∧ ∀ a', sys.IsFeasibleP2 q_u a' → sys.p2Obj alloc ≤ sys.p2Obj a'

theorem isOptimalP2_def (q_u : sys.Trajectory) (alloc : sys.Allocation) :
    sys.IsOptimalP2 q_u alloc = (sys.IsFeasibleP2 q_u alloc ∧
      ∀ a', sys.IsFeasibleP2 q_u a' → sys.p2Obj alloc ≤ sys.p2Obj a') := by rw [IsOptimalP2]

@[simp, grind =] theorem isOptimalP2_iff (q_u : sys.Trajectory) (alloc : sys.Allocation) :
    sys.IsOptimalP2 q_u alloc ↔ sys.IsFeasibleP2 q_u alloc ∧
      ∀ a', sys.IsFeasibleP2 q_u a' → sys.p2Obj alloc ≤ sys.p2Obj a' := by rw [isOptimalP2_def]

/-- Decomposition of total UAV energy in $\mathrm{P}_1$ into trajectory terms and `p2Obj`. -/
theorem totalUavEnergy_eq_propulsion_add_p2Obj (q_u : sys.Trajectory) (alloc : sys.Allocation) :
    sys.totalUavEnergy q_u alloc =
      (∑ n : Fin sys.numSlots, sys.propulsionEnergy (q_u n.succ) (q_u n.castSucc)) +
        sys.horizon * sys.uavPower + sys.p2Obj alloc := by
  rw [totalUavEnergy_def, p2Obj_def]

/-- For fixed `q_u` satisfying $C6, C7$, fixed-trajectory $\mathrm{P}_1$ and $\mathrm{P}_2$
have the exact same optimal allocations. -/
theorem isOptimalP1_fixedTraj_iff_isOptimalP2 (q_u : sys.Trajectory)
    (hq6 : sys.ConstraintC6 q_u) (hq7 : sys.ConstraintC7 q_u) (alloc : sys.Allocation) :
    (sys.IsFeasibleP1 q_u alloc ∧ ∀ a', sys.IsFeasibleP1 q_u a' →
        sys.totalUavEnergy q_u alloc ≤ sys.totalUavEnergy q_u a') ↔
      sys.IsOptimalP2 q_u alloc := by
  simp only [isFeasibleP1_iff_isFeasibleP2_and, totalUavEnergy_eq_propulsion_add_p2Obj,
    hq6, hq7, and_true, add_le_add_iff_left, isOptimalP2_iff]

/-- Left-hand side of energy causality constraint $C2$ for user `k` through slot `n`. -/
noncomputable def c2Lhs (q_u : sys.Trajectory) (alloc : sys.Allocation)
    (k : Fin sys.numUsers) (n : Fin sys.numSlots) : ℝ :=
  (∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
      sys.userLocalEnergy (alloc.userFreq k i)) +
    ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
      sys.tdmaSlotDuration * sys.transmitPower k (q_u i.castSucc) (alloc.offloadBits k i)

theorem c2Lhs_def (q_u : sys.Trajectory) (alloc : sys.Allocation)
    (k : Fin sys.numUsers) (n : Fin sys.numSlots) :
    sys.c2Lhs q_u alloc k n =
      (∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
          sys.userLocalEnergy (alloc.userFreq k i)) +
        ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
          sys.tdmaSlotDuration *
            sys.transmitPower k (q_u i.castSucc) (alloc.offloadBits k i) := by rw [c2Lhs]

theorem constraintC2_iff_c2Lhs (q_u : sys.Trajectory) (alloc : sys.Allocation) :
    sys.ConstraintC2 q_u alloc ↔ ∀ (k : Fin sys.numUsers) (n : Fin sys.numSlots),
      sys.c2Lhs q_u alloc k n ≤ sys.harvestedEnergy q_u k n := by
  rw [constraintC2_def]; simp only [c2Lhs_def]

end SystemParams

/-! ### 2. Coordinate Space and Convexity of Problem P2 -/

/-- Real vector space encoding of resource allocation variables $(f_u, l, f)$. -/
abbrev AllocVec (sys : SystemParams) : Type :=
  (Fin sys.numSlots → ℝ) × (Fin sys.numUsers → Fin sys.numSlots → ℝ) ×
    (Fin sys.numUsers → Fin sys.numSlots → ℝ)

/-- Embed an `Allocation` into `AllocVec`. -/
def toAllocVec (sys : SystemParams) (alloc : sys.Allocation) : AllocVec sys :=
  (alloc.uavFreq, alloc.offloadBits, alloc.userFreq)

theorem toAllocVec_def (sys : SystemParams) (alloc : sys.Allocation) :
    toAllocVec sys alloc = (alloc.uavFreq, alloc.offloadBits, alloc.userFreq) := by
  rw [toAllocVec]

/-- Reconstruct an `Allocation` from `AllocVec`. -/
def ofAllocVec (sys : SystemParams) (v : AllocVec sys) : sys.Allocation where
  uavFreq := v.1; offloadBits := v.2.1; userFreq := v.2.2

theorem ofAllocVec_def (sys : SystemParams) (v : AllocVec sys) :
    ofAllocVec sys v = ⟨v.1, v.2.1, v.2.2⟩ := by rw [ofAllocVec]

@[simp] theorem ofAllocVec_uavFreq (sys : SystemParams) (v : AllocVec sys) :
    (ofAllocVec sys v).uavFreq = v.1 := by rw [ofAllocVec_def]

@[simp] theorem ofAllocVec_offloadBits (sys : SystemParams) (v : AllocVec sys) :
    (ofAllocVec sys v).offloadBits = v.2.1 := by rw [ofAllocVec_def]

@[simp] theorem ofAllocVec_userFreq (sys : SystemParams) (v : AllocVec sys) :
    (ofAllocVec sys v).userFreq = v.2.2 := by rw [ofAllocVec_def]

@[simp] theorem ofAllocVec_toAllocVec (sys : SystemParams) (alloc : sys.Allocation) :
    ofAllocVec sys (toAllocVec sys alloc) = alloc := by ext <;> simp [toAllocVec_def]

@[simp] theorem toAllocVec_ofAllocVec (sys : SystemParams) (v : AllocVec sys) :
    toAllocVec sys (ofAllocVec sys v) = v := by
  rw [toAllocVec_def, ofAllocVec_uavFreq, ofAllocVec_offloadBits, ofAllocVec_userFreq]

private lemma convexOn_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) (t : Finset ι) (f : ι → E → ℝ)
    (hf : ∀ i ∈ t, ConvexOn ℝ s (f i)) : ConvexOn ℝ s (fun x => ∑ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) hs
  | @insert a t ha ih =>
    have hsum : (fun x => ∑ i ∈ insert a t, f i x) = f a + fun x => ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private def uavCoordLin (sys : SystemParams) (n : Fin sys.numSlots) : AllocVec sys →ₗ[ℝ] ℝ :=
  { toFun := fun v => v.1 n, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

private def offCoordLin (sys : SystemParams) (k : Fin sys.numUsers)
    (n : Fin sys.numSlots) : AllocVec sys →ₗ[ℝ] ℝ :=
  { toFun := fun v => v.2.1 k n, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

private def userCoordLin (sys : SystemParams) (k : Fin sys.numUsers)
    (n : Fin sys.numSlots) : AllocVec sys →ₗ[ℝ] ℝ :=
  { toFun := fun v => v.2.2 k n, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

private lemma convex_nonnegUavSet (sys : SystemParams) :
    Convex ℝ {v : AllocVec sys | ∀ n, 0 ≤ v.1 n} := fun _ hx _ hy _ _ ha hb _ n =>
  add_nonneg (mul_nonneg ha (hx n)) (mul_nonneg hb (hy n))

private lemma convex_nonnegUserSet (sys : SystemParams) :
    Convex ℝ {v : AllocVec sys | ∀ k n, 0 ≤ v.2.2 k n} := fun _ hx _ hy _ _ ha hb _ k n =>
  add_nonneg (mul_nonneg ha (hx k n)) (mul_nonneg hb (hy k n))

private lemma convexOn_cube_nonneg : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ 3) :=
  convexOn_pow 3

private lemma convexOn_cube_lin {sys : SystemParams} {D : Set (AllocVec sys)} (hD : Convex ℝ D)
    (L : AllocVec sys →ₗ[ℝ] ℝ) (hL : ∀ v ∈ D, 0 ≤ L v) {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ D (fun v => c * (L v) ^ 3) :=
  ((convexOn_cube_nonneg.comp_linearMap L).subset (fun v hv => hL v hv) hD).smul hc

private lemma convexOn_transmitPower_1D (sys : SystemParams) (k : Fin sys.numUsers)
    (q : EuclideanSpace ℝ (Fin 2)) {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ (fun t : ℝ => c * (sys.tdmaSlotDuration * sys.transmitPower k q t)) := by
  let L : ℝ →ₗ[ℝ] ℝ := (sys.bandwidth * sys.tdmaSlotDuration)⁻¹ • LinearMap.id
  have hbase : ConvexOn ℝ Set.univ (fun x : ℝ => (2 : ℝ) ^ x) := convexOn_rpow_left (by norm_num)
  have hcomp : ConvexOn ℝ Set.univ (fun t : ℝ => (2 : ℝ) ^ (L t)) := hbase.comp_linearMap L
  have hh := sys.channelGain_pos k q
  have hcoeff : 0 ≤ c * (sys.tdmaSlotDuration * sys.capacityGap * sys.noisePower /
      sys.channelGain k q) :=
    mul_nonneg hc (by positivity [sys.tdmaSlotDuration_pos, sys.capacityGap_pos,
      sys.noisePower_pos])
  convert (hcomp.add_const (-1 : ℝ)).smul hcoeff using 1
  ext t; rw [SystemParams.transmitPower_def]
  simp only [smul_eq_mul, Pi.add_apply, LinearMap.smul_apply, LinearMap.id_apply, L]
  rw [div_eq_inv_mul]; ring

private lemma convexOn_transmitPower_vec (sys : SystemParams) (k : Fin sys.numUsers)
    (q : EuclideanSpace ℝ (Fin 2)) (i : Fin sys.numSlots) {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ (fun v : AllocVec sys =>
      c * (sys.tdmaSlotDuration * sys.transmitPower k q (v.2.1 k i))) :=
  (convexOn_transmitPower_1D sys k q hc).comp_linearMap (offCoordLin sys k i)

/-- Convexity of the $\mathrm{P}_2$ objective `p2Obj` on nonnegative UAV frequencies. -/
theorem convexOn_p2Obj (sys : SystemParams) :
    ConvexOn ℝ {v : AllocVec sys | ∀ n, 0 ≤ v.1 n}
      (fun v => sys.p2Obj (ofAllocVec sys v)) := by
  have hs := convex_nonnegUavSet sys
  have hc : 0 ≤ sys.capacitance * (sys.numUsers : ℝ) * sys.tdmaSlotDuration :=
    mul_nonneg (mul_nonneg sys.capacitance_pos.le (Nat.cast_nonneg _)) sys.tdmaSlotDuration_pos.le
  convert convexOn_finset_sum hs (univ.filter fun n : Fin sys.numSlots => 0 < n.val)
    (fun n v => sys.capacitance * (sys.numUsers : ℝ) * sys.tdmaSlotDuration * (v.1 n) ^ 3)
    (fun n _ => convexOn_cube_lin hs (uavCoordLin sys n) (fun _ hv => hv n) hc) using 1
  ext v; rw [SystemParams.p2Obj_def, ofAllocVec_uavFreq]
  exact Finset.sum_congr rfl fun n _ => sys.uavOffloadEnergy_def (v.1 n)

/-- Convexity of `c2Lhs` for fixed `q_u, k, n` on nonnegative user CPU frequencies. -/
theorem convexOn_c2Lhs (sys : SystemParams) (q_u : sys.Trajectory)
    (k : Fin sys.numUsers) (n : Fin sys.numSlots) :
    ConvexOn ℝ {v : AllocVec sys | ∀ k' i, 0 ≤ v.2.2 k' i}
      (fun v => sys.c2Lhs q_u (ofAllocVec sys v) k n) := by
  have hs := convex_nonnegUserSet sys
  have hc : 0 ≤ sys.capacitance * (sys.numUsers : ℝ) * sys.tdmaSlotDuration :=
    mul_nonneg (mul_nonneg sys.capacitance_pos.le (Nat.cast_nonneg _)) sys.tdmaSlotDuration_pos.le
  have h1 : ConvexOn ℝ {v : AllocVec sys | ∀ k' i, 0 ≤ v.2.2 k' i}
      (fun v => ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
        sys.userLocalEnergy (v.2.2 k i)) := by
    refine convexOn_finset_sum hs _ _ fun i _ => ?_
    convert convexOn_cube_lin hs (userCoordLin sys k i) (fun _ hv => hv k i) hc using 1
    ext v; rw [SystemParams.userLocalEnergy_def]; rfl
  have h2 : ConvexOn ℝ {v : AllocVec sys | ∀ k' i, 0 ≤ v.2.2 k' i}
      (fun v => ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
        sys.tdmaSlotDuration * sys.transmitPower k (q_u i.castSucc) (v.2.1 k i)) :=
    convexOn_finset_sum hs _ _ fun i _ => by
      convert (convexOn_transmitPower_vec sys k (q_u i.castSucc) i zero_le_one).subset
        (Set.subset_univ _) hs using 1
      ext v; ring
  convert h1.add h2 using 1
  ext v; rw [SystemParams.c2Lhs_def, ofAllocVec_userFreq, ofAllocVec_offloadBits]; rfl

/-- Convexity of the feasible set of Problem $\mathrm{P}_2$ in `AllocVec`. -/
theorem convex_feasibleSetP2Vec (sys : SystemParams) (q_u : sys.Trajectory) :
    Convex ℝ {v : AllocVec sys | sys.IsFeasibleP2 q_u (ofAllocVec sys v)} := by
  intro x hx y hy a b ha hb hab
  rw [Set.mem_ofPred_eq, SystemParams.isFeasibleP2_iff] at hx hy ⊢
  obtain ⟨hx1, hx2, hx3, hx4, hx5, hx8⟩ := hx
  obtain ⟨hy1, hy2, hy3, hy4, hy5, hy8⟩ := hy
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SystemParams.constraintC1_def] at hx1 hy1 ⊢
    intro k; have hkx := hx1 k; have hky := hy1 k
    simp only [ofAllocVec_userFreq, ofAllocVec_offloadBits, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, add_div,
      Finset.sum_add_distrib, ← Finset.mul_sum] at hkx hky ⊢
    have hmul : ∀ n, sys.tdmaSlotDuration * (sys.numUsers : ℝ) * (a * x.2.2 k n) /
        sys.cyclesPerBit = a * (sys.tdmaSlotDuration * (sys.numUsers : ℝ) * x.2.2 k n /
        sys.cyclesPerBit) := fun n => by ring
    have hmul2 : ∀ n, sys.tdmaSlotDuration * (sys.numUsers : ℝ) * (b * y.2.2 k n) /
        sys.cyclesPerBit = b * (sys.tdmaSlotDuration * (sys.numUsers : ℝ) * y.2.2 k n /
        sys.cyclesPerBit) := fun n => by ring
    simp_rw [hmul, hmul2, ← Finset.mul_sum]
    linear_combination a * hkx + b * hky + sys.reqBits k * hab
  · rw [SystemParams.constraintC2_iff_c2Lhs] at hx2 hy2 ⊢
    rw [SystemParams.constraintC8_def] at hx8 hy8
    intro k n
    have hconv := (convexOn_c2Lhs sys q_u k n).2 hx8.2 hy8.2 ha hb hab
    have h1 := hx2 k n; have h2 := hy2 k n
    simp only [smul_eq_mul] at hconv
    calc sys.c2Lhs q_u (ofAllocVec sys (a • x + b • y)) k n
        ≤ a * sys.c2Lhs q_u (ofAllocVec sys x) k n +
          b * sys.c2Lhs q_u (ofAllocVec sys y) k n := hconv
      _ ≤ a * sys.harvestedEnergy q_u k n + b * sys.harvestedEnergy q_u k n := by gcongr
      _ = sys.harvestedEnergy q_u k n := by linear_combination sys.harvestedEnergy q_u k n * hab
  · rw [SystemParams.constraintC3_def] at hx3 hy3 ⊢
    intro n hn; have hnx := hx3 n hn; have hny := hy3 n hn
    simp only [ofAllocVec_uavFreq, ofAllocVec_offloadBits, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, add_div,
      Finset.sum_add_distrib, ← Finset.mul_sum] at hnx hny ⊢
    have hl : ∀ j, (a * x.1 j * (sys.numUsers : ℝ) * sys.tdmaSlotDuration / sys.cyclesPerBit =
        a * (x.1 j * (sys.numUsers : ℝ) * sys.tdmaSlotDuration / sys.cyclesPerBit)) ∧
        (b * y.1 j * (sys.numUsers : ℝ) * sys.tdmaSlotDuration / sys.cyclesPerBit =
        b * (y.1 j * (sys.numUsers : ℝ) * sys.tdmaSlotDuration / sys.cyclesPerBit)) :=
      fun j => ⟨by ring, by ring⟩
    simp_rw [fun j => (hl j).1, fun j => (hl j).2, ← Finset.mul_sum]
    gcongr
  · rw [SystemParams.constraintC4_def] at hx4 hy4 ⊢
    simp only [ofAllocVec_uavFreq, ofAllocVec_offloadBits, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, add_div,
      Finset.sum_add_distrib, ← Finset.mul_sum] at hx4 hy4 ⊢
    have hl : ∀ j, (a * x.1 j * (sys.numUsers : ℝ) * sys.tdmaSlotDuration / sys.cyclesPerBit =
        a * (x.1 j * (sys.numUsers : ℝ) * sys.tdmaSlotDuration / sys.cyclesPerBit)) ∧
        (b * y.1 j * (sys.numUsers : ℝ) * sys.tdmaSlotDuration / sys.cyclesPerBit =
        b * (y.1 j * (sys.numUsers : ℝ) * sys.tdmaSlotDuration / sys.cyclesPerBit)) :=
      fun j => ⟨by ring, by ring⟩
    simp_rw [fun j => (hl j).1, fun j => (hl j).2, ← Finset.mul_sum]
    rw [hx4, hy4]
  · rw [SystemParams.constraintC5_def] at hx5 hy5 ⊢
    simp only [ofAllocVec_offloadBits, ofAllocVec_uavFreq, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx5 hy5 ⊢
    exact ⟨fun k => by rw [hx5.1 k, hy5.1 k]; ring, by rw [hx5.2, hy5.2]; ring⟩
  · rw [SystemParams.constraintC8_def] at hx8 hy8 ⊢
    exact ⟨fun n => add_nonneg (mul_nonneg ha (hx8.1 n)) (mul_nonneg hb (hy8.1 n)),
      fun k n => add_nonneg (mul_nonneg ha (hx8.2 k n)) (mul_nonneg hb (hy8.2 k n))⟩

/-! ### 3. Lagrangian and NonlinearProgram Connection -/

/-- Dual variables for Problem $\mathrm{P}_2$ (`ICC4.tex:148, 195-199, 293`). -/
@[ext]
structure DualVarsP2 (sys : SystemParams) where
  /-- Dual variables $\mu_k$ associated with total computation constraints $C1$. -/
  mu : Fin sys.numUsers → ℝ
  /-- Dual variables $\nu_{k,n}$ associated with energy causality constraints $C2$. -/
  nu : Fin sys.numUsers → Fin sys.numSlots → ℝ
  /-- Dual variables $\theta_n$ for $C3$ ($n < N - 1$) and $\theta_N$ for $C4$ ($n = N - 1$). -/
  theta : Fin sys.numSlots → ℝ
  /-- Dual variables $\rho_k$ associated with $l_k[N] = 0$ in $C5$. -/
  rho : Fin sys.numUsers → ℝ
  /-- Dual variable $\vartheta$ associated with $f_u[1] = 0$ in $C5$. -/
  vartheta : ℝ

namespace SystemParams

variable (sys : SystemParams)

/-- Repaired Lagrangian of Problem $\mathrm{P}_2$ (`ICC4.tex:195-199`, Equation (13)). -/
noncomputable def lagrangianP2 (q_u : sys.Trajectory) (dual : DualVarsP2 sys)
    (alloc : sys.Allocation) : ℝ :=
  sys.p2Obj alloc +
    (∑ k : Fin sys.numUsers, dual.mu k * (sys.reqBits k -
      (∑ n : Fin sys.numSlots,
        sys.tdmaSlotDuration * (sys.numUsers : ℝ) * alloc.userFreq k n / sys.cyclesPerBit) -
      (∑ n ∈ univ.filter (fun n : Fin sys.numSlots => n.val < sys.numSlots - 1),
        alloc.offloadBits k n))) +
    (∑ k : Fin sys.numUsers, ∑ n : Fin sys.numSlots, dual.nu k n *
      (sys.c2Lhs q_u alloc k n - sys.harvestedEnergy q_u k n)) +
    (∑ n ∈ univ.filter (fun n : Fin sys.numSlots => n.val < sys.numSlots - 1), dual.theta n *
      ((∑ j ∈ univ.filter (fun j : Fin sys.numSlots => 0 < j.val ∧ j.val ≤ n.val),
          alloc.uavFreq j * (sys.numUsers : ℝ) * sys.tdmaSlotDuration / sys.cyclesPerBit) -
        ∑ k : Fin sys.numUsers, ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val < n.val),
          alloc.offloadBits k i)) +
    dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩ *
      ((∑ k : Fin sys.numUsers, ∑ i ∈ univ.filter (fun i : Fin sys.numSlots =>
          i.val < sys.numSlots - 1), alloc.offloadBits k i) -
        ∑ j ∈ univ.filter (fun j : Fin sys.numSlots => 0 < j.val),
          alloc.uavFreq j * (sys.numUsers : ℝ) * sys.tdmaSlotDuration / sys.cyclesPerBit) +
    (∑ k : Fin sys.numUsers, dual.rho k *
      alloc.offloadBits k ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩) +
    dual.vartheta * alloc.uavFreq ⟨0, sys.numSlots_pos⟩

theorem lagrangianP2_def (q_u : sys.Trajectory) (dual : DualVarsP2 sys)
    (alloc : sys.Allocation) :
    sys.lagrangianP2 q_u dual alloc =
      sys.p2Obj alloc +
        (∑ k : Fin sys.numUsers, dual.mu k * (sys.reqBits k -
          (∑ n : Fin sys.numSlots,
            sys.tdmaSlotDuration * (sys.numUsers : ℝ) * alloc.userFreq k n / sys.cyclesPerBit) -
          (∑ n ∈ univ.filter (fun n : Fin sys.numSlots => n.val < sys.numSlots - 1),
            alloc.offloadBits k n))) +
        (∑ k : Fin sys.numUsers, ∑ n : Fin sys.numSlots, dual.nu k n *
          (sys.c2Lhs q_u alloc k n - sys.harvestedEnergy q_u k n)) +
        (∑ n ∈ univ.filter (fun n : Fin sys.numSlots => n.val < sys.numSlots - 1), dual.theta n *
          ((∑ j ∈ univ.filter (fun j : Fin sys.numSlots => 0 < j.val ∧ j.val ≤ n.val),
              alloc.uavFreq j * (sys.numUsers : ℝ) * sys.tdmaSlotDuration / sys.cyclesPerBit) -
            ∑ k : Fin sys.numUsers, ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val < n.val),
              alloc.offloadBits k i)) +
        dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩ *
          ((∑ k : Fin sys.numUsers, ∑ i ∈ univ.filter (fun i : Fin sys.numSlots =>
              i.val < sys.numSlots - 1), alloc.offloadBits k i) -
            ∑ j ∈ univ.filter (fun j : Fin sys.numSlots => 0 < j.val),
              alloc.uavFreq j * (sys.numUsers : ℝ) * sys.tdmaSlotDuration / sys.cyclesPerBit) +
        (∑ k : Fin sys.numUsers, dual.rho k *
          alloc.offloadBits k ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩) +
        dual.vartheta * alloc.uavFreq ⟨0, sys.numSlots_pos⟩ := by rw [lagrangianP2]

/-- Literal printed Equation (13) (`ICC4.tex:195-199`) omitting $K$ in $C1$ and double-summing
$E_k[i]$ in $C2$. -/
noncomputable def printedLagrangianP2 (q_u : sys.Trajectory) (dual : DualVarsP2 sys)
    (alloc : sys.Allocation) : ℝ :=
  sys.p2Obj alloc +
    (∑ k : Fin sys.numUsers, dual.mu k * (sys.reqBits k -
      (∑ n : Fin sys.numSlots, sys.tdmaSlotDuration * alloc.userFreq k n / sys.cyclesPerBit) -
      (∑ n ∈ univ.filter (fun n : Fin sys.numSlots => n.val < sys.numSlots - 1),
        alloc.offloadBits k n))) +
    (∑ k : Fin sys.numUsers, ∑ n : Fin sys.numSlots, dual.nu k n *
      (sys.c2Lhs q_u alloc k n - ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
        sys.harvestedEnergy q_u k i)) +
    (∑ n ∈ univ.filter (fun n : Fin sys.numSlots => n.val < sys.numSlots - 1), dual.theta n *
      ((∑ j ∈ univ.filter (fun j : Fin sys.numSlots => 0 < j.val ∧ j.val ≤ n.val),
          alloc.uavFreq j * (sys.numUsers : ℝ) * sys.tdmaSlotDuration / sys.cyclesPerBit) -
        ∑ k : Fin sys.numUsers, ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val < n.val),
          alloc.offloadBits k i)) +
    dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩ *
      ((∑ k : Fin sys.numUsers, ∑ i ∈ univ.filter (fun i : Fin sys.numSlots =>
          i.val < sys.numSlots - 1), alloc.offloadBits k i) -
        ∑ j ∈ univ.filter (fun j : Fin sys.numSlots => 0 < j.val),
          alloc.uavFreq j * (sys.numUsers : ℝ) * sys.tdmaSlotDuration / sys.cyclesPerBit) +
    (∑ k : Fin sys.numUsers, dual.rho k *
      alloc.offloadBits k ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩) +
    dual.vartheta * alloc.uavFreq ⟨0, sys.numSlots_pos⟩

theorem printedLagrangianP2_def (q_u : sys.Trajectory) (dual : DualVarsP2 sys)
    (alloc : sys.Allocation) :
    sys.printedLagrangianP2 q_u dual alloc =
      sys.p2Obj alloc +
        (∑ k : Fin sys.numUsers, dual.mu k * (sys.reqBits k -
          (∑ n : Fin sys.numSlots, sys.tdmaSlotDuration * alloc.userFreq k n / sys.cyclesPerBit) -
          (∑ n ∈ univ.filter (fun n : Fin sys.numSlots => n.val < sys.numSlots - 1),
            alloc.offloadBits k n))) +
        (∑ k : Fin sys.numUsers, ∑ n : Fin sys.numSlots, dual.nu k n *
          (sys.c2Lhs q_u alloc k n -
            ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val ≤ n.val),
              sys.harvestedEnergy q_u k i)) +
        (∑ n ∈ univ.filter (fun n : Fin sys.numSlots => n.val < sys.numSlots - 1), dual.theta n *
          ((∑ j ∈ univ.filter (fun j : Fin sys.numSlots => 0 < j.val ∧ j.val ≤ n.val),
              alloc.uavFreq j * (sys.numUsers : ℝ) * sys.tdmaSlotDuration / sys.cyclesPerBit) -
            ∑ k : Fin sys.numUsers, ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val < n.val),
              alloc.offloadBits k i)) +
        dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩ *
          ((∑ k : Fin sys.numUsers, ∑ i ∈ univ.filter (fun i : Fin sys.numSlots =>
              i.val < sys.numSlots - 1), alloc.offloadBits k i) -
            ∑ j ∈ univ.filter (fun j : Fin sys.numSlots => 0 < j.val),
              alloc.uavFreq j * (sys.numUsers : ℝ) * sys.tdmaSlotDuration / sys.cyclesPerBit) +
        (∑ k : Fin sys.numUsers, dual.rho k *
          alloc.offloadBits k ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩) +
        dual.vartheta * alloc.uavFreq ⟨0, sys.numSlots_pos⟩ := by rw [printedLagrangianP2]

end SystemParams

/-- Equality constraint index type ($C1, C4, C5_{\mathrm{off}}, C5_u$) for
`p2NonlinearProgram`. -/
abbrev P2EqIdx (sys : SystemParams) : Type :=
  Fin sys.numUsers ⊕ Unit ⊕ Fin sys.numUsers ⊕ Unit

/-- Inequality constraint index type ($C2, C3, C8_u, C8_k$) for `p2NonlinearProgram`. -/
abbrev P2IneqIdx (sys : SystemParams) : Type :=
  (Fin sys.numUsers × Fin sys.numSlots) ⊕
    {n : Fin sys.numSlots // n.val < sys.numSlots - 1} ⊕ Fin sys.numSlots ⊕
    (Fin sys.numUsers × Fin sys.numSlots)

/-- Encode `DualVarsP2` as equality multipliers for `p2NonlinearProgram`. -/
def DualVarsP2.toEqMult {sys : SystemParams} (dual : DualVarsP2 sys) : P2EqIdx sys → ℝ
  | Sum.inl k => dual.mu k
  | Sum.inr (Sum.inl ()) => dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩
  | Sum.inr (Sum.inr (Sum.inl k)) => -dual.rho k
  | Sum.inr (Sum.inr (Sum.inr ())) => -dual.vartheta

theorem DualVarsP2.toEqMult_def {sys : SystemParams} (dual : DualVarsP2 sys) (i : P2EqIdx sys) :
    dual.toEqMult i = match i with
      | Sum.inl k => dual.mu k
      | Sum.inr (Sum.inl ()) =>
        dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩
      | Sum.inr (Sum.inr (Sum.inl k)) => -dual.rho k
      | Sum.inr (Sum.inr (Sum.inr ())) => -dual.vartheta := by
  rcases i with k | ⟨⟨⟩ | k | ⟨⟩⟩ <;> rw [DualVarsP2.toEqMult]

/-- Encode `DualVarsP2` as inequality multipliers for `p2NonlinearProgram` ($0$ on $C8$). -/
def DualVarsP2.toIneqMult {sys : SystemParams} (dual : DualVarsP2 sys) : P2IneqIdx sys → ℝ
  | Sum.inl (k, n) => dual.nu k n
  | Sum.inr (Sum.inl n) => dual.theta n.1
  | Sum.inr (Sum.inr (Sum.inl _)) => 0
  | Sum.inr (Sum.inr (Sum.inr _)) => 0

theorem DualVarsP2.toIneqMult_def {sys : SystemParams} (dual : DualVarsP2 sys)
    (j : P2IneqIdx sys) :
    dual.toIneqMult j = match j with
      | Sum.inl (k, n) => dual.nu k n
      | Sum.inr (Sum.inl n) => dual.theta n.1
      | Sum.inr (Sum.inr (Sum.inl _)) => 0
      | Sum.inr (Sum.inr (Sum.inr _)) => 0 := by
  rcases j with ⟨k, n⟩ | ⟨n | n | ⟨k, n⟩⟩ <;> rw [DualVarsP2.toIneqMult]

namespace SystemParams

variable (sys : SystemParams)

/-- Problem $\mathrm{P}_2$ packaged as an `Optimization.NonlinearProgram` over `AllocVec sys`. -/
noncomputable def p2NonlinearProgram (q_u : sys.Trajectory) :
    NonlinearProgram (AllocVec sys) (P2EqIdx sys) (P2IneqIdx sys) where
  obj v := sys.p2Obj (ofAllocVec sys v)
  eqCon
    | Sum.inl k => fun v =>
      (∑ n : Fin sys.numSlots,
        sys.tdmaSlotDuration * (sys.numUsers : ℝ) * v.2.2 k n / sys.cyclesPerBit) +
      (∑ n ∈ univ.filter (fun n : Fin sys.numSlots => n.val < sys.numSlots - 1),
        v.2.1 k n) - sys.reqBits k
    | Sum.inr (Sum.inl ()) => fun v =>
      (∑ j ∈ univ.filter (fun j : Fin sys.numSlots => 0 < j.val),
        v.1 j * (sys.numUsers : ℝ) * sys.tdmaSlotDuration / sys.cyclesPerBit) -
      ∑ k : Fin sys.numUsers,
        ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val < sys.numSlots - 1), v.2.1 k i
    | Sum.inr (Sum.inr (Sum.inl k)) => fun v =>
      v.2.1 k ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩
    | Sum.inr (Sum.inr (Sum.inr ())) => fun v => v.1 ⟨0, sys.numSlots_pos⟩
  ineqCon
    | Sum.inl (k, n) => fun v =>
      sys.harvestedEnergy q_u k n - sys.c2Lhs q_u (ofAllocVec sys v) k n
    | Sum.inr (Sum.inl n) => fun v =>
      (∑ k : Fin sys.numUsers,
        ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val < n.1.val), v.2.1 k i) -
      ∑ j ∈ univ.filter (fun j : Fin sys.numSlots => 0 < j.val ∧ j.val ≤ n.1.val),
        v.1 j * (sys.numUsers : ℝ) * sys.tdmaSlotDuration / sys.cyclesPerBit
    | Sum.inr (Sum.inr (Sum.inl n)) => fun v => v.1 n
    | Sum.inr (Sum.inr (Sum.inr (k, n))) => fun v => v.2.2 k n

theorem p2NonlinearProgram_def (q_u : sys.Trajectory) :
    (sys.p2NonlinearProgram q_u).obj = (fun v => sys.p2Obj (ofAllocVec sys v)) := by
  rw [p2NonlinearProgram]

/-- Equivalence between `NonlinearProgram.IsFeasible` for `p2NonlinearProgram` and
`IsFeasibleP2`. -/
theorem p2NonlinearProgram_isFeasible_iff (q_u : sys.Trajectory) (v : AllocVec sys) :
    (sys.p2NonlinearProgram q_u).IsFeasible v ↔ sys.IsFeasibleP2 q_u (ofAllocVec sys v) := by
  rw [NonlinearProgram.isFeasible_iff, isFeasibleP2_iff, constraintC1_def, constraintC2_iff_c2Lhs,
    constraintC3_def, constraintC4_def, constraintC5_def, constraintC8_def]
  constructor
  · rintro ⟨heq, hineq⟩
    exact ⟨fun k => sub_eq_zero.mp (heq (Sum.inl k)),
      fun k n => sub_nonneg.mp (hineq (Sum.inl (k, n))),
      fun n hn => sub_nonneg.mp (hineq (Sum.inr (Sum.inl ⟨n, hn⟩))),
      sub_eq_zero.mp (heq (Sum.inr (Sum.inl ()))),
      ⟨fun k => heq (Sum.inr (Sum.inr (Sum.inl k))), heq (Sum.inr (Sum.inr (Sum.inr ())))⟩,
      ⟨fun n => hineq (Sum.inr (Sum.inr (Sum.inl n))),
        fun k n => hineq (Sum.inr (Sum.inr (Sum.inr (k, n))))⟩⟩
  · rintro ⟨h1, h2, h3, h4, h5, h8⟩
    refine ⟨?_, ?_⟩
    · rintro (k | ⟨⟨⟩ | k | ⟨⟩⟩)
      · exact sub_eq_zero.mpr (h1 k)
      · exact sub_eq_zero.mpr h4
      · exact h5.1 k
      · exact h5.2
    · rintro (⟨k, n⟩ | ⟨n | n | ⟨k, n⟩⟩)
      · exact sub_nonneg.mpr (h2 k n)
      · exact sub_nonneg.mpr (h3 n.1 n.2)
      · exact h8.1 n
      · exact h8.2 k n

/-- Exact agreement between `NonlinearProgram.lagrangian` and `lagrangianP2`. -/
theorem p2NonlinearProgram_lagrangian_eq (q_u : sys.Trajectory) (dual : DualVarsP2 sys)
    (v : AllocVec sys) :
    (sys.p2NonlinearProgram q_u).lagrangian v dual.toEqMult dual.toIneqMult =
      sys.lagrangianP2 q_u dual (ofAllocVec sys v) := by
  rw [NonlinearProgram.lagrangian_apply, lagrangianP2_def]
  simp only [p2NonlinearProgram, DualVarsP2.toEqMult, DualVarsP2.toIneqMult,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique, ofAllocVec_uavFreq,
    ofAllocVec_offloadBits, ofAllocVec_userFreq]
  let g : Fin sys.numSlots → ℝ := fun n => dual.theta n *
    ((∑ k : Fin sys.numUsers,
        ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val < n.val), v.2.1 k i) -
      ∑ j ∈ univ.filter (fun j : Fin sys.numSlots => 0 < j.val ∧ j.val ≤ n.val),
        v.1 j * (sys.numUsers : ℝ) * sys.tdmaSlotDuration / sys.cyclesPerBit)
  have hsub :
      (∑ n : {n : Fin sys.numSlots // n.val < sys.numSlots - 1}, dual.theta n.1 *
        ((∑ k : Fin sys.numUsers,
            ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val < n.1.val), v.2.1 k i) -
          ∑ j ∈ univ.filter (fun j : Fin sys.numSlots => 0 < j.val ∧ j.val ≤ n.1.val),
            v.1 j * (sys.numUsers : ℝ) * sys.tdmaSlotDuration / sys.cyclesPerBit)) =
      ∑ n ∈ univ.filter (fun n : Fin sys.numSlots => n.val < sys.numSlots - 1), g n := by
    simpa [g] using (Finset.sum_subtype
      (univ.filter (fun n : Fin sys.numSlots => n.val < sys.numSlots - 1))
      (fun _ => by simp) g).symm
  rw [hsub]; dsimp only [g]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const_zero, zero_mul, add_zero]
  have hrho : (∑ k : Fin sys.numUsers, -dual.rho k *
      v.2.1 k ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩) =
      -(∑ k : Fin sys.numUsers, dual.rho k *
        v.2.1 k ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩) := by
    simp_rw [neg_mul, Finset.sum_neg_distrib]
  have hr1 : ∀ k, (∑ n : Fin sys.numSlots,
      sys.tdmaSlotDuration * (sys.numUsers : ℝ) * v.2.2 k n / sys.cyclesPerBit) =
      ∑ n : Fin sys.numSlots,
        sys.tdmaSlotDuration * (sys.numUsers : ℝ) * sys.cyclesPerBit⁻¹ * v.2.2 k n :=
    fun k => Finset.sum_congr rfl fun _ _ => by ring
  rw [hrho]; simp_rw [hr1]; ring

end SystemParams

end Papers.arxiv_1802_03906

end
