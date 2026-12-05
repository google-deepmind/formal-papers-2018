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

public import Papers.arxiv_1802_03906.OffloadingDerivatives

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Theorem 1: Closed-Form Optimal Offloading and CPU Frequencies for $\mathrm{P}_2$

Formalization of Theorem 1 (`ICC4.tex:128-149`, Equations (8a)–(8c)) of Fuhui Zhou, Yongpeng Wu,
Haijian Sun, and Zheng Chu, *UAV-Enabled Mobile Edge Computing: Offloading Optimization and
Trajectory Design* (`arXiv:1802.03906v1`), under standard Lean axioms.

## Main declarations

* `SystemParams.optOffloadBits`, `SystemParams.optUavFreq`, `SystemParams.optUserFreq`,
  `SystemParams.optUserFreqPrinted`, `SystemParams.optAllocation`: closed-form optimal offloading
  bits $l_k^{\mathrm{opt}}[n]$ (Equation (8a)), UAV CPU frequency $f_u^{\mathrm{opt}}[n]$
  (Equation (8b)), and user CPU frequency $f_k^{\mathrm{opt}}[n]$ (repaired Equation (8c) and
  literal printed Equation (8c)).
* `SystemParams.theorem1_stationarity_iff`: exact equivalence between vanishing partial
  derivatives of `lagrangianP2` and the closed-form expressions (Equations (8a)–(8c)).
* `SystemParams.theorem1_isOptimalP2`: global optimality of `optAllocation` for Problem
  $\mathrm{P}_2$ under KKT feasibility, dual nonnegativity, and complementary slackness.

## Source correspondence

* Section III.B (`ICC4.tex:128-149`): Theorem 1, Equations (8a)–(8c).

## Formalization notes

In Equation (8c) (`ICC4.tex:145`), the typo in Equation (13) adds a spurious factor $K$ inside the
denominator $\sqrt{\mu_k / (3\gamma_c M K \sum_{j=n}^N \nu_{k,j})}$. Here `optUserFreq` gives the
true optimal user CPU frequency while `optUserFreqPrinted` records the literal printed formula.
-/

public section

namespace Papers.arxiv_1802_03906

open Finset
open scoped BigOperators

private def lastSlot (sys : SystemParams) : Fin sys.numSlots :=
  ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩

private def nuTail (sys : SystemParams) (dual : DualVarsP2 sys)
    (k : Fin sys.numUsers) (i : Fin sys.numSlots) : ℝ :=
  ∑ j ∈ univ.filter (fun j : Fin sys.numSlots => i.val ≤ j.val), dual.nu k j

private def thetaGe (sys : SystemParams) (dual : DualVarsP2 sys) (j : Fin sys.numSlots) : ℝ :=
  ∑ n ∈ univ.filter (fun n : Fin sys.numSlots => j.val ≤ n.val ∧ n.val < sys.numSlots - 1),
    dual.theta n

private def thetaGt (sys : SystemParams) (dual : DualVarsP2 sys) (i : Fin sys.numSlots) : ℝ :=
  ∑ n ∈ univ.filter (fun n : Fin sys.numSlots => i.val < n.val ∧ n.val < sys.numSlots - 1),
    dual.theta n

private noncomputable def lagrangianP2Sep (sys : SystemParams) (q_u : sys.Trajectory)
    (dual : DualVarsP2 sys) (alloc : sys.Allocation) : ℝ :=
  (∑ j ∈ univ.filter (fun j : Fin sys.numSlots => 0 < j.val),
      (sys.uavOffloadEnergy (alloc.uavFreq j) +
        (thetaGe sys dual j - dual.theta (lastSlot sys)) *
          ((sys.numUsers : ℝ) * sys.tdmaSlotDuration / sys.cyclesPerBit) * alloc.uavFreq j)) +
    dual.vartheta * alloc.uavFreq ⟨0, sys.numSlots_pos⟩ +
    (∑ k : Fin sys.numUsers, ∑ i : Fin sys.numSlots,
      (nuTail sys dual k i * sys.userLocalEnergy (alloc.userFreq k i) -
        (dual.mu k * sys.tdmaSlotDuration * (sys.numUsers : ℝ) / sys.cyclesPerBit) *
          alloc.userFreq k i)) +
    (∑ k : Fin sys.numUsers,
      ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val < sys.numSlots - 1),
        (nuTail sys dual k i * (sys.tdmaSlotDuration *
          sys.transmitPower k (q_u i.castSucc) (alloc.offloadBits k i)) -
          (thetaGt sys dual i + dual.mu k - dual.theta (lastSlot sys)) *
            alloc.offloadBits k i)) +
    (∑ k : Fin sys.numUsers,
      (nuTail sys dual k (lastSlot sys) * (sys.tdmaSlotDuration *
        sys.transmitPower k (q_u (lastSlot sys).castSucc) (alloc.offloadBits k (lastSlot sys))) +
        dual.rho k * alloc.offloadBits k (lastSlot sys))) +
    ((∑ k : Fin sys.numUsers, dual.mu k * sys.reqBits k) -
      ∑ k : Fin sys.numUsers, ∑ n : Fin sys.numSlots,
        dual.nu k n * sys.harvestedEnergy q_u k n)

private lemma sum_filter_le_swap {N : ℕ} (w f : Fin N → ℝ) :
    (∑ n : Fin N, ∑ i ∈ univ.filter (fun i : Fin N => i.val ≤ n.val), w n * f i) =
      ∑ i : Fin N, (∑ n ∈ univ.filter (fun n : Fin N => i.val ≤ n.val), w n) * f i := by
  simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun n _ => by split_ifs <;> ring

private lemma sum_filter_pair_swap {N : ℕ} (p r : Fin N → Prop) (q : Fin N → Fin N → Prop)
    [DecidablePred p] [DecidablePred r] [∀ n j, Decidable (q n j)]
    (hpr : ∀ n j, p n → q n j → r j) (w f : Fin N → ℝ) :
    (∑ n ∈ univ.filter p, ∑ j ∈ univ.filter (fun j => q n j), w n * f j) =
      ∑ j ∈ univ.filter r, (∑ n ∈ univ.filter (fun n => p n ∧ q n j), w n) * f j := by
  simp_rw [Finset.sum_filter]
  have h1 : ∀ n : Fin N, (if p n then ∑ j : Fin N, if q n j then w n * f j else 0 else 0) =
      ∑ j : Fin N, if p n ∧ q n j then w n * f j else 0 :=
    fun n => by by_cases hp : p n <;> simp [hp]
  simp_rw [h1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hr : r j
  · rw [ite_eq_left_iff.mpr (fun h => absurd hr h), Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ => by by_cases h : p n ∧ q n j <;> simp [h]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hr)]
    exact Finset.sum_eq_zero fun n _ => by
      have hnot : ¬ (p n ∧ q n j) := fun h => hr (hpr n j h.1 h.2); simp [hnot]

private lemma sum_split_last {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) :
    (∑ i : Fin N, f i) = (∑ i ∈ univ.filter (fun i : Fin N => i.val < N - 1), f i) +
        f ⟨N - 1, Nat.sub_lt hN (by decide)⟩ := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin N))
    (fun i : Fin N => i.val < N - 1)]
  congr 1
  have hsing : univ.filter (fun i : Fin N => ¬ i.val < N - 1) =
      {⟨N - 1, Nat.sub_lt hN (by decide)⟩} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
      Finset.mem_singleton, Fin.ext_iff]; omega
  rw [hsing, Finset.sum_singleton]

private lemma lagrangianP2_eq_separated (sys : SystemParams) (q_u : sys.Trajectory)
    (dual : DualVarsP2 sys) (alloc : sys.Allocation) :
    sys.lagrangianP2 q_u dual alloc = lagrangianP2Sep sys q_u dual alloc := by
  classical
  rw [SystemParams.lagrangianP2_def, SystemParams.p2Obj_def, lagrangianP2Sep]
  dsimp only [lastSlot, nuTail, thetaGe, thetaGt]
  simp only [SystemParams.c2Lhs_def, mul_add, mul_sub, add_mul, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.mul_sum]
  have hc2_el : ∀ k, (∑ n : Fin sys.numSlots, ∑ i ∈ univ.filter (fun i : Fin sys.numSlots =>
      i.val ≤ n.val), dual.nu k n * sys.userLocalEnergy (alloc.userFreq k i)) =
      ∑ i : Fin sys.numSlots, (∑ n ∈ univ.filter (fun n : Fin sys.numSlots => i.val ≤ n.val),
        dual.nu k n) * sys.userLocalEnergy (alloc.userFreq k i) :=
    fun k => sum_filter_le_swap _ _
  have hc2_tx : ∀ k, (∑ n : Fin sys.numSlots, ∑ i ∈ univ.filter (fun i : Fin sys.numSlots =>
      i.val ≤ n.val), dual.nu k n * (sys.tdmaSlotDuration *
        sys.transmitPower k (q_u i.castSucc) (alloc.offloadBits k i))) =
      (∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val < sys.numSlots - 1),
        (∑ n ∈ univ.filter (fun n : Fin sys.numSlots => i.val ≤ n.val), dual.nu k n) *
          (sys.tdmaSlotDuration *
            sys.transmitPower k (q_u i.castSucc) (alloc.offloadBits k i))) +
      (∑ n ∈ univ.filter (fun n : Fin sys.numSlots =>
          (⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩ :
            Fin sys.numSlots).val ≤ n.val), dual.nu k n) *
        (sys.tdmaSlotDuration * sys.transmitPower k (q_u (⟨sys.numSlots - 1,
          Nat.sub_lt sys.numSlots_pos (by decide)⟩ : Fin sys.numSlots).castSucc)
          (alloc.offloadBits k ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩)) :=
    fun k => by rw [sum_filter_le_swap, sum_split_last sys.numSlots_pos]
  have hc3_uav := sum_filter_pair_swap (fun n : Fin sys.numSlots => n.val < sys.numSlots - 1)
    (fun j : Fin sys.numSlots => 0 < j.val)
    (fun n j : Fin sys.numSlots => 0 < j.val ∧ j.val ≤ n.val) (fun _ _ _ h => h.1) dual.theta
    (fun j => alloc.uavFreq j * (sys.numUsers : ℝ) * sys.tdmaSlotDuration / sys.cyclesPerBit)
  have hc3_uav' : (∑ j ∈ univ.filter (fun j : Fin sys.numSlots => 0 < j.val),
      (∑ n ∈ univ.filter (fun n : Fin sys.numSlots => n.val < sys.numSlots - 1 ∧
        0 < j.val ∧ j.val ≤ n.val), dual.theta n) * (alloc.uavFreq j * (sys.numUsers : ℝ) *
        sys.tdmaSlotDuration / sys.cyclesPerBit)) =
      ∑ j ∈ univ.filter (fun j : Fin sys.numSlots => 0 < j.val),
        (∑ n ∈ univ.filter (fun n : Fin sys.numSlots => j.val ≤ n.val ∧
          n.val < sys.numSlots - 1), dual.theta n) * (alloc.uavFreq j * (sys.numUsers : ℝ) *
          sys.tdmaSlotDuration / sys.cyclesPerBit) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj0 := (Finset.mem_filter.mp hj).2
    congr 2; ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h.2.2, h.1⟩, fun h => ⟨h.2, hj0, h.1⟩⟩
  have hc3_off : (∑ n ∈ univ.filter (fun n : Fin sys.numSlots => n.val < sys.numSlots - 1),
      ∑ k : Fin sys.numUsers, ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val < n.val),
        dual.theta n * alloc.offloadBits k i) =
      ∑ k : Fin sys.numUsers, ∑ i ∈ univ.filter (fun i : Fin sys.numSlots =>
        i.val < sys.numSlots - 1), (∑ n ∈ univ.filter (fun n : Fin sys.numSlots =>
          i.val < n.val ∧ n.val < sys.numSlots - 1), dual.theta n) * alloc.offloadBits k i := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
    simpa only [and_comm] using sum_filter_pair_swap
      (fun n : Fin sys.numSlots => n.val < sys.numSlots - 1)
      (fun i : Fin sys.numSlots => i.val < sys.numSlots - 1)
      (fun n i : Fin sys.numSlots => i.val < n.val) (fun _ _ hn hi => hi.trans hn)
      dual.theta (alloc.offloadBits k)
  simp_rw [hc2_el, hc2_tx, Finset.sum_add_distrib]
  rw [hc3_uav, hc3_uav', hc3_off]
  have hs_uav1 : (∑ j ∈ univ.filter (fun j : Fin sys.numSlots => 0 < j.val),
      (∑ n ∈ univ.filter (fun n : Fin sys.numSlots => j.val ≤ n.val ∧
        n.val < sys.numSlots - 1), dual.theta n) * (alloc.uavFreq j * (sys.numUsers : ℝ) *
        sys.tdmaSlotDuration / sys.cyclesPerBit)) =
      ∑ j ∈ univ.filter (fun j : Fin sys.numSlots => 0 < j.val),
        (∑ n ∈ univ.filter (fun n : Fin sys.numSlots => j.val ≤ n.val ∧
          n.val < sys.numSlots - 1), dual.theta n) * ((sys.numUsers : ℝ) * sys.tdmaSlotDuration /
          sys.cyclesPerBit) * alloc.uavFreq j :=
    Finset.sum_congr rfl fun _ _ => by ring
  have hs_uav2 : (∑ j ∈ univ.filter (fun j : Fin sys.numSlots => 0 < j.val),
      dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩ *
        (alloc.uavFreq j * (sys.numUsers : ℝ) * sys.tdmaSlotDuration / sys.cyclesPerBit)) =
      ∑ j ∈ univ.filter (fun j : Fin sys.numSlots => 0 < j.val),
        dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩ *
          ((sys.numUsers : ℝ) * sys.tdmaSlotDuration / sys.cyclesPerBit) * alloc.uavFreq j :=
    Finset.sum_congr rfl fun _ _ => by ring
  have hs_usr : (∑ k : Fin sys.numUsers, ∑ i : Fin sys.numSlots,
      dual.mu k * (sys.tdmaSlotDuration * (sys.numUsers : ℝ) * alloc.userFreq k i /
        sys.cyclesPerBit)) =
      ∑ k : Fin sys.numUsers, ∑ i : Fin sys.numSlots, dual.mu k * sys.tdmaSlotDuration *
        (sys.numUsers : ℝ) / sys.cyclesPerBit * alloc.userFreq k i :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hs_uav1, hs_uav2, hs_usr]
  simp only [Finset.sum_mul]
  ring

private lemma hasDerivAt_transmitPower (sys : SystemParams) (k : Fin sys.numUsers)
    (q : EuclideanSpace ℝ (Fin 2)) (x : ℝ) :
    HasDerivAt (fun t : ℝ => sys.tdmaSlotDuration * sys.transmitPower k q t)
      (sys.capacityGap * sys.noisePower *
        (2 : ℝ) ^ (x / (sys.bandwidth * sys.tdmaSlotDuration)) * Real.log 2 /
        (sys.bandwidth * sys.channelGain k q)) x := by
  have hlin : HasDerivAt (fun t : ℝ => t / (sys.bandwidth * sys.tdmaSlotDuration))
      (1 / (sys.bandwidth * sys.tdmaSlotDuration)) x := (hasDerivAt_id' x).div_const _
  have hpow := (Real.hasStrictDerivAt_const_rpow (by norm_num : (0 : ℝ) < 2) _).hasDerivAt.comp
    x hlin
  have hscaled := (hpow.sub_const (1 : ℝ)).const_mul
    (sys.tdmaSlotDuration * sys.capacityGap * sys.noisePower / sys.channelGain k q)
  have hlam := sys.tdmaSlotDuration_pos.ne'
  have hB := sys.bandwidth_pos.ne'
  have hh := (sys.channelGain_pos k q).ne'
  refine (hscaled.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
  · rw [SystemParams.transmitPower_def]; dsimp only [Function.comp_def]; ring
  · field_simp [hlam, hB, hh]

private lemma hasDerivAt_cube_scaled (c x : ℝ) :
    HasDerivAt (fun t : ℝ => c * t ^ 3) (3 * c * x ^ 2) x :=
  ((hasDerivAt_pow 3 x).const_mul c).congr_deriv (by simp only [Nat.cast_ofNat]; ring)

private lemma convexOn_cube_nonneg : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ 3) :=
  convexOn_pow 3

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
  refine ((hcomp.add_const (-1 : ℝ)).smul hcoeff).congr fun t _ => ?_
  rw [SystemParams.transmitPower_def]
  simp only [smul_eq_mul, Pi.add_apply, LinearMap.smul_apply, LinearMap.id_apply, L,
    div_eq_inv_mul]
  ring

private lemma le_of_convexOn_hasDerivAt_zero {s : Set ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ s f) {x₀ x₁ : ℝ} (hx₀ : x₀ ∈ s) (hx₁ : x₁ ∈ s)
    (hd : HasDerivAt f 0 x₀) : f x₀ ≤ f x₁ := by
  rcases lt_trichotomy x₀ x₁ with hlt | rfl | hgt
  · have h := hf.le_slope_of_hasDerivAt hx₀ hx₁ hlt hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at h; linarith
  · exact le_rfl
  · have h := hf.slope_le_of_hasDerivAt hx₁ hx₀ hgt hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)] at h; linarith

namespace SystemParams

variable (sys : SystemParams)

/-- Optimal offloading computation bits $l_k^{\mathrm{opt}}[n]$ (`ICC4.tex:132`, Equation (8a))
for $n < N - 1$, and $0$ at the final slot $n = N - 1$. -/
noncomputable def optOffloadBits (q_u : sys.Trajectory) (dual : DualVarsP2 sys)
    (k : Fin sys.numUsers) (n : Fin sys.numSlots) : ℝ :=
  if n.val < sys.numSlots - 1 then
    sys.bandwidth * sys.tdmaSlotDuration *
      (Real.log (sys.bandwidth * sys.channelGain k (q_u n.castSucc) *
        ((∑ j ∈ univ.filter (fun j : Fin sys.numSlots =>
            n.val < j.val ∧ j.val < sys.numSlots - 1), dual.theta j) + dual.mu k -
          dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩) /
        ((∑ j ∈ univ.filter (fun j : Fin sys.numSlots => n.val ≤ j.val), dual.nu k j) *
          sys.capacityGap * sys.noisePower * Real.log 2)) / Real.log 2)
  else 0

theorem optOffloadBits_def (q_u : sys.Trajectory) (dual : DualVarsP2 sys)
    (k : Fin sys.numUsers) (n : Fin sys.numSlots) :
    sys.optOffloadBits q_u dual k n = if n.val < sys.numSlots - 1 then
      sys.bandwidth * sys.tdmaSlotDuration *
        (Real.log (sys.bandwidth * sys.channelGain k (q_u n.castSucc) *
          ((∑ j ∈ univ.filter (fun j : Fin sys.numSlots =>
              n.val < j.val ∧ j.val < sys.numSlots - 1), dual.theta j) + dual.mu k -
            dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩) /
          ((∑ j ∈ univ.filter (fun j : Fin sys.numSlots => n.val ≤ j.val), dual.nu k j) *
            sys.capacityGap * sys.noisePower * Real.log 2)) / Real.log 2) else 0 := by
  rw [optOffloadBits]

/-- Optimal UAV CPU frequency $f_u^{\mathrm{opt}}[n]$ (`ICC4.tex:133-143`, Equation (8b)). -/
noncomputable def optUavFreq (dual : DualVarsP2 sys) (n : Fin sys.numSlots) : ℝ :=
  if n.val = 0 then 0
  else if n.val < sys.numSlots - 1 then
    Real.sqrt ((dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩ -
      ∑ j ∈ univ.filter (fun j : Fin sys.numSlots =>
        n.val ≤ j.val ∧ j.val < sys.numSlots - 1), dual.theta j) /
      (3 * sys.capacitance * sys.cyclesPerBit))
  else
    Real.sqrt (dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩ /
      (3 * sys.capacitance * sys.cyclesPerBit))

theorem optUavFreq_def (dual : DualVarsP2 sys) (n : Fin sys.numSlots) :
    sys.optUavFreq dual n = if n.val = 0 then 0 else if n.val < sys.numSlots - 1 then
      Real.sqrt ((dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩ -
        ∑ j ∈ univ.filter (fun j : Fin sys.numSlots =>
          n.val ≤ j.val ∧ j.val < sys.numSlots - 1), dual.theta j) /
        (3 * sys.capacitance * sys.cyclesPerBit)) else
      Real.sqrt (dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩ /
        (3 * sys.capacitance * sys.cyclesPerBit)) := by rw [optUavFreq]

/-- Repaired optimal user CPU frequency $f_k^{\mathrm{opt}}[n]$ (`ICC4.tex:145`, Equation (8c)),
without the spurious factor $K$ in the denominator. -/
noncomputable def optUserFreq (dual : DualVarsP2 sys)
    (k : Fin sys.numUsers) (n : Fin sys.numSlots) : ℝ :=
  Real.sqrt (dual.mu k / (3 * sys.capacitance * sys.cyclesPerBit *
    ∑ j ∈ univ.filter (fun j : Fin sys.numSlots => n.val ≤ j.val), dual.nu k j))

theorem optUserFreq_def (dual : DualVarsP2 sys) (k : Fin sys.numUsers) (n : Fin sys.numSlots) :
    sys.optUserFreq dual k n = Real.sqrt (dual.mu k / (3 * sys.capacitance * sys.cyclesPerBit *
      ∑ j ∈ univ.filter (fun j : Fin sys.numSlots => n.val ≤ j.val), dual.nu k j)) := by
  rw [optUserFreq]

/-- Literal printed Equation (8c) (`ICC4.tex:145`), carrying the spurious factor $K$ in the
denominator for comparison with the source text. -/
noncomputable def optUserFreqPrinted (dual : DualVarsP2 sys)
    (k : Fin sys.numUsers) (n : Fin sys.numSlots) : ℝ :=
  Real.sqrt (dual.mu k / (3 * sys.capacitance * sys.cyclesPerBit * (sys.numUsers : ℝ) *
    ∑ j ∈ univ.filter (fun j : Fin sys.numSlots => n.val ≤ j.val), dual.nu k j))

theorem optUserFreqPrinted_def (dual : DualVarsP2 sys)
    (k : Fin sys.numUsers) (n : Fin sys.numSlots) :
    sys.optUserFreqPrinted dual k n = Real.sqrt (dual.mu k / (3 * sys.capacitance *
      sys.cyclesPerBit * (sys.numUsers : ℝ) *
      ∑ j ∈ univ.filter (fun j : Fin sys.numSlots => n.val ≤ j.val), dual.nu k j)) := by
  rw [optUserFreqPrinted]

/-- Combined Theorem 1 candidate `Allocation`. -/
noncomputable def optAllocation (q_u : sys.Trajectory) (dual : DualVarsP2 sys) :
    sys.Allocation where
  uavFreq := sys.optUavFreq dual
  offloadBits := sys.optOffloadBits q_u dual
  userFreq := sys.optUserFreq dual

theorem optAllocation_def (q_u : sys.Trajectory) (dual : DualVarsP2 sys) :
    sys.optAllocation q_u dual =
      ⟨sys.optUavFreq dual, sys.optOffloadBits q_u dual, sys.optUserFreq dual⟩ := by
  rw [optAllocation]

@[simp] theorem optAllocation_uavFreq (q_u : sys.Trajectory) (dual : DualVarsP2 sys) :
    (sys.optAllocation q_u dual).uavFreq = sys.optUavFreq dual := by rw [optAllocation_def]

@[simp] theorem optAllocation_offloadBits (q_u : sys.Trajectory) (dual : DualVarsP2 sys) :
    (sys.optAllocation q_u dual).offloadBits = sys.optOffloadBits q_u dual := by
  rw [optAllocation_def]

@[simp] theorem optAllocation_userFreq (q_u : sys.Trajectory) (dual : DualVarsP2 sys) :
    (sys.optAllocation q_u dual).userFreq = sys.optUserFreq dual := by rw [optAllocation_def]

private lemma stationarity_offloadBits_iff (q_u : sys.Trajectory) (dual : DualVarsP2 sys)
    (k : Fin sys.numUsers) (n : Fin sys.numSlots) (hn : n.val < sys.numSlots - 1)
    (hnu_pos : 0 < ∑ j ∈ univ.filter (fun j : Fin sys.numSlots => n.val ≤ j.val), dual.nu k j)
    (hoff_pos : 0 < (∑ j ∈ univ.filter (fun j : Fin sys.numSlots =>
        n.val < j.val ∧ j.val < sys.numSlots - 1), dual.theta j) + dual.mu k -
      dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩) (x : ℝ) :
    (sys.capacityGap * sys.noisePower *
        (2 : ℝ) ^ (x / (sys.bandwidth * sys.tdmaSlotDuration)) * Real.log 2 /
        (sys.bandwidth * sys.channelGain k (q_u n.castSucc))) *
      (∑ j ∈ univ.filter (fun j : Fin sys.numSlots => n.val ≤ j.val), dual.nu k j) -
      ((∑ j ∈ univ.filter (fun j : Fin sys.numSlots =>
          n.val < j.val ∧ j.val < sys.numSlots - 1), dual.theta j) + dual.mu k -
        dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩) = 0 ↔
      x = sys.optOffloadBits q_u dual k n := by
  set Snu := ∑ j ∈ univ.filter (fun j : Fin sys.numSlots => n.val ≤ j.val), dual.nu k j
  set C := (∑ j ∈ univ.filter (fun j : Fin sys.numSlots =>
      n.val < j.val ∧ j.val < sys.numSlots - 1), dual.theta j) + dual.mu k -
    dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩
  have hB := sys.bandwidth_pos; have hlam := sys.tdmaSlotDuration_pos
  have hBlam := mul_pos hB hlam; have hch := sys.channelGain_pos k (q_u n.castSucc)
  have hG := sys.capacityGap_pos; have hsig := sys.noisePower_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hratio : 0 < sys.bandwidth * sys.channelGain k (q_u n.castSucc) * C /
      (Snu * sys.capacityGap * sys.noisePower * Real.log 2) := by positivity
  rw [optOffloadBits_def, ite_eq_left_iff.mpr (fun h => absurd hn h)]
  have h1 :
      (sys.capacityGap * sys.noisePower *
          (2 : ℝ) ^ (x / (sys.bandwidth * sys.tdmaSlotDuration)) * Real.log 2 /
          (sys.bandwidth * sys.channelGain k (q_u n.castSucc))) * Snu - C = 0 ↔
        (2 : ℝ) ^ (x / (sys.bandwidth * sys.tdmaSlotDuration)) =
          sys.bandwidth * sys.channelGain k (q_u n.castSucc) * C /
            (Snu * sys.capacityGap * sys.noisePower * Real.log 2) := by
    rw [sub_eq_zero]
    constructor <;> intro h <;>
    · field_simp [hB.ne', hch.ne', hG.ne', hsig.ne', hlog2.ne', hnu_pos.ne'] at h ⊢; linarith
  have h2 :
      (2 : ℝ) ^ (x / (sys.bandwidth * sys.tdmaSlotDuration)) =
          sys.bandwidth * sys.channelGain k (q_u n.castSucc) * C /
            (Snu * sys.capacityGap * sys.noisePower * Real.log 2) ↔
        x / (sys.bandwidth * sys.tdmaSlotDuration) * Real.log 2 =
          Real.log (sys.bandwidth * sys.channelGain k (q_u n.castSucc) * C /
            (Snu * sys.capacityGap * sys.noisePower * Real.log 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2)]
    conv_lhs => rhs; rw [← Real.exp_log hratio]
    rw [Real.exp_eq_exp]
  rw [h1, h2]
  have harg : sys.bandwidth * sys.channelGain k (q_u n.castSucc) * C /
      (Snu * sys.capacityGap * sys.noisePower * Real.log 2) =
      sys.bandwidth * sys.channelGain k (q_u n.castSucc) *
        ((∑ j ∈ univ.filter (fun j : Fin sys.numSlots =>
            n.val < j.val ∧ j.val < sys.numSlots - 1), dual.theta j) + dual.mu k -
          dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩) /
        ((∑ j ∈ univ.filter (fun j : Fin sys.numSlots => n.val ≤ j.val), dual.nu k j) *
          sys.capacityGap * sys.noisePower * Real.log 2) := rfl
  rw [harg]
  constructor <;> intro h
  · have hdiv := (eq_div_iff hlog2.ne').mpr h
    exact ((div_eq_iff hBlam.ne').mp hdiv).trans (mul_comm _ _)
  · rw [h]; field_simp [hBlam.ne', hlog2.ne']

private lemma mul_sq_sub_eq_zero_iff {a b c x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 ≤ c) (hx : 0 ≤ x) :
    a * (b * x ^ 2 - c) = 0 ↔ x = Real.sqrt (c / b) := by
  rw [mul_eq_zero, or_iff_right ha.ne', sub_eq_zero]
  constructor <;> intro h
  · rw [← Real.sqrt_sq hx, ← h, mul_div_cancel_left₀ _ hb.ne']
  · rw [h, Real.sq_sqrt (div_nonneg hc hb.le), mul_div_cancel₀ _ hb.ne']

private lemma stationarity_uavFreq_mid_iff (dual : DualVarsP2 sys)
    (n : Fin sys.numSlots) (hn0 : 0 < n.val) (hnN : n.val < sys.numSlots - 1)
    (htheta_mid : 0 ≤ dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩ -
      ∑ j ∈ univ.filter (fun j : Fin sys.numSlots =>
        n.val ≤ j.val ∧ j.val < sys.numSlots - 1), dual.theta j)
    {x : ℝ} (hx : 0 ≤ x) :
    (sys.numUsers : ℝ) * sys.tdmaSlotDuration * (3 * sys.capacitance * x ^ 2 +
      ((∑ j ∈ univ.filter (fun j : Fin sys.numSlots =>
          n.val ≤ j.val ∧ j.val < sys.numSlots - 1), dual.theta j) -
        dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩) /
      sys.cyclesPerBit) = 0 ↔ x = sys.optUavFreq dual n := by
  rw [optUavFreq_def, ite_eq_right_iff.mpr (fun h => absurd h (Nat.ne_of_gt hn0)),
    ite_eq_left_iff.mpr (fun h => absurd hnN h)]
  have hb : 0 < 3 * sys.capacitance := by positivity [sys.capacitance_pos]
  have hc := div_nonneg htheta_mid sys.cyclesPerBit_pos.le
  have heq : (sys.numUsers : ℝ) * sys.tdmaSlotDuration * (3 * sys.capacitance * x ^ 2 +
      ((∑ j ∈ univ.filter (fun j : Fin sys.numSlots =>
          n.val ≤ j.val ∧ j.val < sys.numSlots - 1), dual.theta j) -
        dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩) /
      sys.cyclesPerBit) =
    ((sys.numUsers : ℝ) * sys.tdmaSlotDuration) * (3 * sys.capacitance * x ^ 2 -
      (dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩ -
        ∑ j ∈ univ.filter (fun j : Fin sys.numSlots =>
          n.val ≤ j.val ∧ j.val < sys.numSlots - 1), dual.theta j) /
      sys.cyclesPerBit) := by ring
  rw [heq, mul_sq_sub_eq_zero_iff sys.numUsers_mul_tdmaSlotDuration_pos hb hc hx, div_div]
  refine iff_of_eq (congr_arg (x = ·) (congr_arg Real.sqrt ?_))
  ring

private lemma stationarity_uavFreq_last_iff (dual : DualVarsP2 sys)
    (n : Fin sys.numSlots) (hn : n.val = sys.numSlots - 1)
    (htheta_last : 0 ≤ dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩)
    {x : ℝ} (hx : 0 ≤ x) :
    (sys.numUsers : ℝ) * sys.tdmaSlotDuration * (3 * sys.capacitance * x ^ 2 -
      dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩ /
      sys.cyclesPerBit) = 0 ↔ x = sys.optUavFreq dual n := by
  have hn0 : n.val ≠ 0 := by have := sys.two_le_numSlots; omega
  have hnN : ¬ n.val < sys.numSlots - 1 := by omega
  rw [optUavFreq_def, ite_eq_right_iff.mpr (fun h => absurd h hn0),
    ite_eq_right_iff.mpr (fun h => absurd h hnN)]
  have hb : 0 < 3 * sys.capacitance := by positivity [sys.capacitance_pos]
  have hc := div_nonneg htheta_last sys.cyclesPerBit_pos.le
  have heq : (sys.numUsers : ℝ) * sys.tdmaSlotDuration * (3 * sys.capacitance * x ^ 2 -
      dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩ /
      sys.cyclesPerBit) =
    ((sys.numUsers : ℝ) * sys.tdmaSlotDuration) * (3 * sys.capacitance * x ^ 2 -
      (dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩ /
      sys.cyclesPerBit)) := by ring
  rw [heq, mul_sq_sub_eq_zero_iff sys.numUsers_mul_tdmaSlotDuration_pos hb hc hx, div_div]
  refine iff_of_eq (congr_arg (x = ·) (congr_arg Real.sqrt ?_))
  ring

private lemma stationarity_userFreq_iff (dual : DualVarsP2 sys)
    (k : Fin sys.numUsers) (n : Fin sys.numSlots) (hmu : 0 ≤ dual.mu k)
    (hnu_pos : 0 < ∑ j ∈ univ.filter (fun j : Fin sys.numSlots => n.val ≤ j.val), dual.nu k j)
    {x : ℝ} (hx : 0 ≤ x) :
    -dual.mu k * (sys.numUsers : ℝ) * sys.tdmaSlotDuration / sys.cyclesPerBit +
        3 * sys.capacitance * (sys.numUsers : ℝ) * sys.tdmaSlotDuration *
          (∑ j ∈ univ.filter (fun j : Fin sys.numSlots => n.val ≤ j.val), dual.nu k j) *
          x ^ 2 = 0 ↔ x = sys.optUserFreq dual k n := by
  set Snu := ∑ j ∈ univ.filter (fun j : Fin sys.numSlots => n.val ≤ j.val), dual.nu k j
  rw [optUserFreq_def]
  have hb : 0 < 3 * sys.capacitance * Snu := by positivity [sys.capacitance_pos]
  have hc := div_nonneg hmu sys.cyclesPerBit_pos.le
  have heq : -dual.mu k * (sys.numUsers : ℝ) * sys.tdmaSlotDuration / sys.cyclesPerBit +
      3 * sys.capacitance * (sys.numUsers : ℝ) * sys.tdmaSlotDuration * Snu * x ^ 2 =
    ((sys.numUsers : ℝ) * sys.tdmaSlotDuration) *
      (3 * sys.capacitance * Snu * x ^ 2 - dual.mu k / sys.cyclesPerBit) := by ring
  rw [heq, mul_sq_sub_eq_zero_iff sys.numUsers_mul_tdmaSlotDuration_pos hb hc hx, div_div]
  dsimp [Snu]
  refine iff_of_eq (congr_arg (x = ·) (congr_arg Real.sqrt ?_))
  ring

/-- **Theorem 1 (Stationarity equivalence)** (`ICC4.tex:128-149`, Appendix A). -/
theorem theorem1_stationarity_iff (q_u : sys.Trajectory) (dual : DualVarsP2 sys)
    (alloc : sys.Allocation) (hc5 : sys.ConstraintC5 alloc) (hc8 : sys.ConstraintC8 alloc)
    (hmu : ∀ k, 0 ≤ dual.mu k)
    (hnu_pos : ∀ k (n : Fin sys.numSlots),
      0 < ∑ j ∈ univ.filter (fun j : Fin sys.numSlots => n.val ≤ j.val), dual.nu k j)
    (htheta_last : 0 ≤ dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩)
    (htheta_mid : ∀ n : Fin sys.numSlots, 0 < n.val → n.val < sys.numSlots - 1 →
      0 ≤ dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩ -
        ∑ j ∈ univ.filter (fun j : Fin sys.numSlots =>
          n.val ≤ j.val ∧ j.val < sys.numSlots - 1), dual.theta j)
    (hoff_pos : ∀ k (n : Fin sys.numSlots), n.val < sys.numSlots - 1 →
      0 < (∑ j ∈ univ.filter (fun j : Fin sys.numSlots =>
          n.val < j.val ∧ j.val < sys.numSlots - 1), dual.theta j) + dual.mu k -
        dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩) :
    ((∀ k (n : Fin sys.numSlots), n.val < sys.numSlots - 1 →
        HasDerivAt (fun t : ℝ => sys.lagrangianP2 q_u dual
          { alloc with offloadBits := (Function.update alloc.offloadBits k
            (Function.update (alloc.offloadBits k) n t)) }) 0 (alloc.offloadBits k n)) ∧
      (∀ n : Fin sys.numSlots, 0 < n.val → n.val < sys.numSlots - 1 →
        HasDerivAt (fun t : ℝ => sys.lagrangianP2 q_u dual
          { alloc with uavFreq := Function.update alloc.uavFreq n t }) 0 (alloc.uavFreq n)) ∧
      (∀ n : Fin sys.numSlots, n.val = sys.numSlots - 1 →
        HasDerivAt (fun t : ℝ => sys.lagrangianP2 q_u dual
          { alloc with uavFreq := Function.update alloc.uavFreq n t }) 0 (alloc.uavFreq n)) ∧
      (∀ k (n : Fin sys.numSlots),
        HasDerivAt (fun t : ℝ => sys.lagrangianP2 q_u dual
          { alloc with userFreq := (Function.update alloc.userFreq k
            (Function.update (alloc.userFreq k) n t)) }) 0 (alloc.userFreq k n))) ↔
      alloc = sys.optAllocation q_u dual := by
  rw [constraintC5_def] at hc5; rw [constraintC8_def] at hc8
  have hd_off : ∀ k (n : Fin sys.numSlots) (hn : n.val < sys.numSlots - 1),
      HasDerivAt (fun t : ℝ => sys.lagrangianP2 q_u dual { alloc with
        offloadBits := (Function.update alloc.offloadBits k
          (Function.update (alloc.offloadBits k) n t)) }) 0 (alloc.offloadBits k n) ↔
        alloc.offloadBits k n = sys.optOffloadBits q_u dual k n := fun k n hn => by
    have hD := sys.hasDerivAt_lagrangianP2_offloadBits q_u dual alloc k n hn
      (alloc.offloadBits k n)
    rw [← sys.stationarity_offloadBits_iff q_u dual k n hn (hnu_pos k n) (hoff_pos k n hn)
      (alloc.offloadBits k n)]
    exact ⟨fun h0 => hD.unique h0, fun hz => by rwa [hz] at hD⟩
  have hd_umid : ∀ (n : Fin sys.numSlots) (hn0 : 0 < n.val) (hnN : n.val < sys.numSlots - 1),
      HasDerivAt (fun t : ℝ => sys.lagrangianP2 q_u dual
        { alloc with uavFreq := Function.update alloc.uavFreq n t }) 0 (alloc.uavFreq n) ↔
        alloc.uavFreq n = sys.optUavFreq dual n := fun n hn0 hnN => by
    have hD := sys.hasDerivAt_lagrangianP2_uavFreq_mid q_u dual alloc n hn0 hnN (alloc.uavFreq n)
    rw [← sys.stationarity_uavFreq_mid_iff dual n hn0 hnN (htheta_mid n hn0 hnN) (hc8.1 n)]
    exact ⟨fun h0 => hD.unique h0, fun hz => by rwa [hz] at hD⟩
  have hd_ulast : ∀ (n : Fin sys.numSlots) (hn : n.val = sys.numSlots - 1),
      HasDerivAt (fun t : ℝ => sys.lagrangianP2 q_u dual
        { alloc with uavFreq := Function.update alloc.uavFreq n t }) 0 (alloc.uavFreq n) ↔
        alloc.uavFreq n = sys.optUavFreq dual n := fun n hn => by
    have hD := sys.hasDerivAt_lagrangianP2_uavFreq_last q_u dual alloc n hn (alloc.uavFreq n)
    rw [← sys.stationarity_uavFreq_last_iff dual n hn htheta_last (hc8.1 n)]
    exact ⟨fun h0 => hD.unique h0, fun hz => by rwa [hz] at hD⟩
  have hd_user : ∀ k (n : Fin sys.numSlots),
      HasDerivAt (fun t : ℝ => sys.lagrangianP2 q_u dual { alloc with
        userFreq := (Function.update alloc.userFreq k
          (Function.update (alloc.userFreq k) n t)) }) 0 (alloc.userFreq k n) ↔
        alloc.userFreq k n = sys.optUserFreq dual k n := fun k n => by
    have hD := sys.hasDerivAt_lagrangianP2_userFreq q_u dual alloc k n (alloc.userFreq k n)
    rw [← sys.stationarity_userFreq_iff dual k n (hmu k) (hnu_pos k n) (hc8.2 k n)]
    exact ⟨fun h0 => hD.unique h0, fun hz => by rwa [hz] at hD⟩
  constructor
  · rintro ⟨h_off, h_umid, h_ulast, h_user⟩
    ext k n
    · by_cases hk0 : k.val = 0
      · have hk_eq : k = ⟨0, sys.numSlots_pos⟩ := Fin.ext hk0
        rw [hk_eq, hc5.2, optAllocation_uavFreq, optUavFreq_def, ite_eq_left_iff.mpr (by simp)]
      · have hk_pos : 0 < k.val := Nat.pos_of_ne_zero hk0
        by_cases hkN : k.val < sys.numSlots - 1
        · rw [optAllocation_uavFreq]; exact (hd_umid k hk_pos hkN).mp (h_umid k hk_pos hkN)
        · rw [optAllocation_uavFreq]; exact (hd_ulast k (by have := k.isLt; omega)).mp
            (h_ulast k (by have := k.isLt; omega))
    · by_cases hnN : n.val < sys.numSlots - 1
      · rw [optAllocation_offloadBits]; exact (hd_off k n hnN).mp (h_off k n hnN)
      · have hn_last : n = lastSlot sys := by
          apply Fin.ext; dsimp [lastSlot]; have := n.isLt; omega
        rw [hn_last, show lastSlot sys = ⟨sys.numSlots - 1, _⟩ from rfl, hc5.1 k,
          optAllocation_offloadBits, optOffloadBits_def, ite_eq_right_iff.mpr (by simp)]
    · rw [optAllocation_userFreq]; exact (hd_user k n).mp (h_user k n)
  · rintro rfl
    exact ⟨fun k n hn => (hd_off k n hn).mpr (by simp),
      fun n hn0 hnN => (hd_umid n hn0 hnN).mpr (by simp),
      fun n hn => (hd_ulast n hn).mpr (by simp),
      fun k n => (hd_user k n).mpr (by simp)⟩

private lemma lagrangianP2_eq_p2Obj_add_ineq (q_u : sys.Trajectory) (dual : DualVarsP2 sys)
    {alloc : sys.Allocation} (hc1 : sys.ConstraintC1 alloc) (hc4 : sys.ConstraintC4 alloc)
    (hc5 : sys.ConstraintC5 alloc) :
    sys.lagrangianP2 q_u dual alloc = sys.p2Obj alloc +
      (∑ k : Fin sys.numUsers, ∑ n : Fin sys.numSlots, dual.nu k n *
        (sys.c2Lhs q_u alloc k n - sys.harvestedEnergy q_u k n)) +
      (∑ n ∈ univ.filter (fun n : Fin sys.numSlots => n.val < sys.numSlots - 1), dual.theta n *
        ((∑ j ∈ univ.filter (fun j : Fin sys.numSlots => 0 < j.val ∧ j.val ≤ n.val),
            alloc.uavFreq j * (sys.numUsers : ℝ) * sys.tdmaSlotDuration / sys.cyclesPerBit) -
          ∑ k : Fin sys.numUsers, ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val < n.val),
            alloc.offloadBits k i)) := by
  rw [constraintC1_def] at hc1; rw [constraintC4_def] at hc4; rw [constraintC5_def] at hc5
  rw [lagrangianP2_def]
  have h1 : (∑ k : Fin sys.numUsers, dual.mu k * (sys.reqBits k -
      (∑ n : Fin sys.numSlots, sys.tdmaSlotDuration * (sys.numUsers : ℝ) *
        alloc.userFreq k n / sys.cyclesPerBit) -
      (∑ n ∈ univ.filter (fun n : Fin sys.numSlots => n.val < sys.numSlots - 1),
        alloc.offloadBits k n))) = 0 := Finset.sum_eq_zero fun k _ => by rw [← hc1 k]; ring
  have h5 : (∑ k : Fin sys.numUsers, dual.rho k *
      alloc.offloadBits k ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩) = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [hc5.1 k, mul_zero]
  rw [h1, hc4, sub_self, mul_zero, h5, hc5.2, mul_zero]; ring

/-- **Theorem 1 (Global optimality for $\mathrm{P}_2$)** (`ICC4.tex:128-149`):
if `sys.optAllocation q_u dual` is feasible and satisfies dual nonnegativity, complementary
slackness for $C2, C3$, and the positivity conditions, it is globally optimal for $\mathrm{P}_2$. -/
theorem theorem1_isOptimalP2 (q_u : sys.Trajectory) (dual : DualVarsP2 sys)
    (hmu : ∀ k, 0 ≤ dual.mu k) (hnu : ∀ k n, 0 ≤ dual.nu k n)
    (hnu_pos : ∀ k (n : Fin sys.numSlots),
      0 < ∑ j ∈ univ.filter (fun j : Fin sys.numSlots => n.val ≤ j.val), dual.nu k j)
    (htheta : ∀ j : Fin sys.numSlots, j.val < sys.numSlots - 1 → 0 ≤ dual.theta j)
    (htheta_last : 0 ≤ dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩)
    (htheta_mid : ∀ n : Fin sys.numSlots, 0 < n.val → n.val < sys.numSlots - 1 →
      0 ≤ dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩ -
        ∑ j ∈ univ.filter (fun j : Fin sys.numSlots =>
          n.val ≤ j.val ∧ j.val < sys.numSlots - 1), dual.theta j)
    (hoff_pos : ∀ k (n : Fin sys.numSlots), n.val < sys.numSlots - 1 →
      0 < (∑ j ∈ univ.filter (fun j : Fin sys.numSlots =>
          n.val < j.val ∧ j.val < sys.numSlots - 1), dual.theta j) + dual.mu k -
        dual.theta ⟨sys.numSlots - 1, Nat.sub_lt sys.numSlots_pos (by decide)⟩)
    (hfeas : sys.IsFeasibleP2 q_u (sys.optAllocation q_u dual))
    (hcs2 : ∀ k n, dual.nu k n *
      (sys.c2Lhs q_u (sys.optAllocation q_u dual) k n - sys.harvestedEnergy q_u k n) = 0)
    (hcs3 : ∀ n : Fin sys.numSlots, n.val < sys.numSlots - 1 →
      dual.theta n * ((∑ j ∈ univ.filter (fun j : Fin sys.numSlots => 0 < j.val ∧ j.val ≤ n.val),
        (sys.optAllocation q_u dual).uavFreq j * (sys.numUsers : ℝ) *
          sys.tdmaSlotDuration / sys.cyclesPerBit) -
        ∑ k : Fin sys.numUsers, ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val < n.val),
          (sys.optAllocation q_u dual).offloadBits k i) = 0) :
    sys.IsOptimalP2 q_u (sys.optAllocation q_u dual) := by
  rw [isOptimalP2_iff]
  refine ⟨hfeas, fun a' ha' => ?_⟩
  set alloc := sys.optAllocation q_u dual
  obtain ⟨hc1, _, _, hc4, hc5, hc8⟩ := (sys.isFeasibleP2_iff q_u alloc).mp hfeas
  obtain ⟨hc1', hc2', hc3', hc4', hc5', hc8'⟩ := (sys.isFeasibleP2_iff q_u a').mp ha'
  have hL_alloc : sys.lagrangianP2 q_u dual alloc = sys.p2Obj alloc := by
    rw [sys.lagrangianP2_eq_p2Obj_add_ineq q_u dual hc1 hc4 hc5,
      Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun n _ => hcs2 k n,
      Finset.sum_eq_zero fun n hn => hcs3 n (Finset.mem_filter.mp hn).2, add_zero, add_zero]
  have hL_a' : sys.lagrangianP2 q_u dual a' ≤ sys.p2Obj a' := by
    rw [sys.lagrangianP2_eq_p2Obj_add_ineq q_u dual hc1' hc4' hc5']
    rw [constraintC2_iff_c2Lhs] at hc2'; rw [constraintC3_def] at hc3'
    have h2 : (∑ k : Fin sys.numUsers, ∑ n : Fin sys.numSlots,
        dual.nu k n * (sys.c2Lhs q_u a' k n - sys.harvestedEnergy q_u k n)) ≤ 0 :=
      Finset.sum_nonpos fun k _ => Finset.sum_nonpos fun n _ =>
        mul_nonpos_of_nonneg_of_nonpos (hnu k n) (sub_nonpos.mpr (hc2' k n))
    have h3 : (∑ n ∈ univ.filter (fun n : Fin sys.numSlots => n.val < sys.numSlots - 1),
        dual.theta n * ((∑ j ∈ univ.filter (fun j : Fin sys.numSlots =>
          0 < j.val ∧ j.val ≤ n.val), a'.uavFreq j * (sys.numUsers : ℝ) *
          sys.tdmaSlotDuration / sys.cyclesPerBit) - ∑ k : Fin sys.numUsers,
          ∑ i ∈ univ.filter (fun i : Fin sys.numSlots => i.val < n.val),
            a'.offloadBits k i)) ≤ 0 :=
      Finset.sum_nonpos fun n hn => mul_nonpos_of_nonneg_of_nonpos
        (htheta n (Finset.mem_filter.mp hn).2) (sub_nonpos.mpr (hc3' n (Finset.mem_filter.mp hn).2))
    linarith
  rw [constraintC5_def] at hc5 hc5'; rw [constraintC8_def] at hc8 hc8'
  have hc_el : 0 ≤ sys.capacitance * (sys.numUsers : ℝ) * sys.tdmaSlotDuration :=
    mul_nonneg (mul_nonneg sys.capacitance_pos.le (Nat.cast_nonneg _)) sys.tdmaSlotDuration_pos.le
  have hlin_conv : ∀ {s : Set ℝ} (_ : Convex ℝ s) (c : ℝ), ConvexOn ℝ s (fun t : ℝ => c * t) :=
    fun hs c => (c • LinearMap.id).convexOn hs
  have huav_le := Finset.sum_le_sum (s := univ.filter fun j : Fin sys.numSlots => 0 < j.val)
    fun j hj => by
      have hj0 : 0 < j.val := (Finset.mem_filter.mp hj).2
      let c := (thetaGe sys dual j - dual.theta (lastSlot sys)) *
        ((sys.numUsers : ℝ) * sys.tdmaSlotDuration / sys.cyclesPerBit)
      let φ : ℝ → ℝ := fun t => sys.uavOffloadEnergy t + c * t
      have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ := by
        have h1 : ConvexOn ℝ (Set.Ici (0 : ℝ)) sys.uavOffloadEnergy := by
          convert convexOn_cube_nonneg.smul hc_el using 1
          ext t; rw [uavOffloadEnergy_def, smul_eq_mul]
        exact h1.add (hlin_conv (convex_Ici 0) c)
      have hcube : HasDerivAt sys.uavOffloadEnergy (3 * (sys.capacitance * (sys.numUsers : ℝ) *
          sys.tdmaSlotDuration) * (alloc.uavFreq j) ^ 2) (alloc.uavFreq j) := by
        convert hasDerivAt_cube_scaled
          (sys.capacitance * (sys.numUsers : ℝ) * sys.tdmaSlotDuration) (alloc.uavFreq j) using 1
        ext t; rw [uavOffloadEnergy_def]
      have hst : (sys.numUsers : ℝ) * sys.tdmaSlotDuration * (3 * sys.capacitance *
          (alloc.uavFreq j) ^ 2 + (thetaGe sys dual j - dual.theta (lastSlot sys)) /
          sys.cyclesPerBit) = 0 := by
        dsimp [thetaGe, lastSlot]
        by_cases hjN : j.val < sys.numSlots - 1
        · exact (sys.stationarity_uavFreq_mid_iff dual j hj0 hjN (htheta_mid j hj0 hjN)
            (hc8.1 j)).mpr (by simp [alloc])
        · have hempty : (∑ n ∈ univ.filter (fun n : Fin sys.numSlots =>
              j.val ≤ n.val ∧ n.val < sys.numSlots - 1), dual.theta n) = 0 :=
            Finset.sum_eq_zero fun n hn => by have := (Finset.mem_filter.mp hn).2; omega
          rw [hempty, zero_sub, neg_div, ← sub_eq_add_neg]
          exact (sys.stationarity_uavFreq_last_iff dual j (by have := j.isLt; omega)
            htheta_last (hc8.1 j)).mpr (by simp [alloc])
      have hd : HasDerivAt φ 0 (alloc.uavFreq j) :=
        (hcube.fun_add ((hasDerivAt_id' _).const_mul c)).congr_deriv (by
          dsimp [c]; linear_combination hst)
      exact le_of_convexOn_hasDerivAt_zero hconv (hc8.1 j) (hc8'.1 j) hd
  have huser_le := Finset.sum_le_sum (s := (univ : Finset (Fin sys.numUsers))) fun k _ =>
    Finset.sum_le_sum (s := (univ : Finset (Fin sys.numSlots))) fun i _ => by
      let c := -(dual.mu k * sys.tdmaSlotDuration * (sys.numUsers : ℝ) / sys.cyclesPerBit)
      let φ : ℝ → ℝ := fun t => nuTail sys dual k i * sys.userLocalEnergy t -
        (dual.mu k * sys.tdmaSlotDuration * (sys.numUsers : ℝ) / sys.cyclesPerBit) * t
      have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) φ := by
        have hnu_nn : 0 ≤ nuTail sys dual k i := Finset.sum_nonneg fun n _ => hnu k n
        have h1 : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t => nuTail sys dual k i *
            sys.userLocalEnergy t) := by
          convert convexOn_cube_nonneg.smul (mul_nonneg hnu_nn hc_el) using 1
          ext t; rw [userLocalEnergy_def, smul_eq_mul]; ring
        convert h1.add (hlin_conv (convex_Ici 0) c) using 1; ext t; dsimp [φ, c]; ring
      have hcube : HasDerivAt sys.userLocalEnergy (3 * (sys.capacitance * (sys.numUsers : ℝ) *
          sys.tdmaSlotDuration) * (alloc.userFreq k i) ^ 2) (alloc.userFreq k i) := by
        convert hasDerivAt_cube_scaled
          (sys.capacitance * (sys.numUsers : ℝ) * sys.tdmaSlotDuration) (alloc.userFreq k i) using 1
        ext t; rw [userLocalEnergy_def]
      have hst := (sys.stationarity_userFreq_iff dual k i (hmu k) (hnu_pos k i) (hc8.2 k i)).mpr
        (by simp [alloc] : alloc.userFreq k i = sys.optUserFreq dual k i)
      have hd : HasDerivAt φ 0 (alloc.userFreq k i) :=
        ((hcube.const_mul (nuTail sys dual k i)).fun_sub ((hasDerivAt_id' _).const_mul
          (dual.mu k * sys.tdmaSlotDuration * (sys.numUsers : ℝ) / sys.cyclesPerBit))).congr_deriv
          (by dsimp [nuTail]; linear_combination hst)
      exact le_of_convexOn_hasDerivAt_zero hconv (hc8.2 k i) (hc8'.2 k i) hd
  have hoff_le :
      (∑ k : Fin sys.numUsers, ∑ i ∈ univ.filter (fun i : Fin sys.numSlots =>
        i.val < sys.numSlots - 1), (nuTail sys dual k i * (sys.tdmaSlotDuration *
          sys.transmitPower k (q_u i.castSucc) (alloc.offloadBits k i)) -
          (thetaGt sys dual i + dual.mu k - dual.theta (lastSlot sys)) * alloc.offloadBits k i)) ≤
      ∑ k : Fin sys.numUsers, ∑ i ∈ univ.filter (fun i : Fin sys.numSlots =>
        i.val < sys.numSlots - 1), (nuTail sys dual k i * (sys.tdmaSlotDuration *
          sys.transmitPower k (q_u i.castSucc) (a'.offloadBits k i)) -
          (thetaGt sys dual i + dual.mu k - dual.theta (lastSlot sys)) * a'.offloadBits k i) :=
    Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i hi => by
      have hiN : i.val < sys.numSlots - 1 := (Finset.mem_filter.mp hi).2
      let C := thetaGt sys dual i + dual.mu k - dual.theta (lastSlot sys)
      let φ : ℝ → ℝ := fun t => nuTail sys dual k i *
        (sys.tdmaSlotDuration * sys.transmitPower k (q_u i.castSucc) t) - C * t
      have hconv : ConvexOn ℝ Set.univ φ := by
        have hnu_nn : 0 ≤ nuTail sys dual k i := Finset.sum_nonneg fun n _ => hnu k n
        convert (convexOn_transmitPower_1D sys k (q_u i.castSucc) hnu_nn).add
          (hlin_conv convex_univ (-C)) using 1
        ext t; dsimp [φ]; ring
      have hst := (sys.stationarity_offloadBits_iff q_u dual k i hiN (hnu_pos k i)
        (hoff_pos k i hiN) (alloc.offloadBits k i)).mpr (by simp [alloc])
      have hd : HasDerivAt φ 0 (alloc.offloadBits k i) :=
        (((hasDerivAt_transmitPower sys k (q_u i.castSucc) (alloc.offloadBits k i)).const_mul
          (nuTail sys dual k i)).fun_sub ((hasDerivAt_id' _).const_mul C)).congr_deriv
          (by dsimp [C, nuTail, thetaGt, lastSlot]; linear_combination hst)
      exact le_of_convexOn_hasDerivAt_zero hconv (Set.mem_univ _) (Set.mem_univ _) hd
  have hL_le : sys.lagrangianP2 q_u dual alloc ≤ sys.lagrangianP2 q_u dual a' := by
    rw [lagrangianP2_eq_separated, lagrangianP2_eq_separated]; dsimp only [lagrangianP2Sep]
    have hlast_eq : ∀ k, alloc.offloadBits k (lastSlot sys) = a'.offloadBits k (lastSlot sys) :=
      fun k => by dsimp [lastSlot]; rw [hc5.1 k, hc5'.1 k]
    simp_rw [hc5.2, hc5'.2, hlast_eq]; linarith
  linarith

end SystemParams

end Papers.arxiv_1802_03906

end
